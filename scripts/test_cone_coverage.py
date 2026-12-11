#!/usr/bin/env python3
"""test_cone_coverage — regression tests for `scripts/axiom-audit`'s coverage leg.

The audit's coverage leg answers a question the ledger cannot: the ledger only
measures the import cone of `axiom_ledger.lean`, so a tracked module that
nothing in the cone imports contributes no rows and reads as "clean".  The leg
walks the imports of the tracked sources and reports, per sector, how many
modules the cone never reaches, how many of those nothing imports at all, and
what share of the gated namespaces the cone covers (on the ledger's pass line).

The tests do not run Lean.  They copy `scripts/axiom-audit` into a temporary
git repository next to a stub `lake` that reports a ledger and builds nothing,
so the coverage arithmetic is exercised on a graph whose answer is known:

  * fully covered     -> `[pass] all N …`, `(100.0%)`, exit 0
  * partly covered    -> `[warn] … 1 of 3 expected …`, `(66.7%)`
  * nested sector     -> the line names `BookProof/Qym`, not `BookProof/`
  * Qym tally         -> `; BookProof/Qym 2/2` rides on the ledger's pass
                         line, and a shortfall names the unmeasured chapters
                         in its parentheses
  * unreachable       -> counted separately from merely unmeasured
  * not a git repo    -> `[gap]`, exit 0 (never a false pass)

The reviewed parked list (`scripts/parked-route-modules.txt`) is driven the
same way, one branch per case:

  * listed and outside -> `[note]` names it with its reason, excluded from the
                          share, `[pass]` and no warning
  * listed reason      -> a literal `sorry` and `imports a parked proof` are
                          told apart
  * listed but inside  -> `[stale]`, and still counted as covered
  * listed but gone    -> `[stale]` for a module no longer tracked
  * unlisted outside   -> still `[warn]`, named, one over the expected share
  * list absent        -> the old plain-share line, no `comm` on a missing file

The build leg is pinned the same way: the stub `lake` records the modules it is
asked to build, so the tests can require every `axiom_ledger.lean` import (and
every `CONE` entry) to be a target, and `Mathlib` not to be one.  A future edit
that derives the targets from `CONE` alone — the drift that left fourteen
ledger imports unbuilt on a clean clone — then fails here instead of passing on
an `.lake` populated by an earlier full build.

The self-capping guard gets the same treatment, because it is a portability
branch rather than an optimization.  A `systemd-run` on `PATH` that lacks a
usable user scope is the normal case on many hosts: the tests require the audit
to run uncapped in that case (probe fails, or the binary is absent from `PATH`)
and to re-exec exactly once with the remembered cap when the probe succeeds, a
requested cap above half of physical memory being clamped rather than obeyed.

Usage:  python3 scripts/test_cone_coverage.py
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "scripts" / "axiom-audit"

# Stands in for the real lake: the build is a no-op, and the ledger run writes a
# file with more rows than MIN_DECLS so the no-op guard is satisfied.
LAKE_STUB = """#!/usr/bin/env bash
if [[ "${1:-}" == "build" ]]; then
    printf '%s\\n' "${@:2}" > "$(dirname "$0")/lake-args.log"
fi
if [[ "${1:-}" == "env" ]]; then
    out="${AXIOM_LEDGER_OUT:-ledger.tsv}"
    for ((i = 0; i < ${STUB_LEDGER_ROWS:-100}; i++)); do
        printf 'Stub.decl%d\\tpropext\\n' "$i"
    done > "$out"
    echo "LEDGER: wrote ${STUB_LEDGER_ROWS:-100} declarations"
    exit 0
fi
exit 0
"""


class ConeCoverageTest(unittest.TestCase):
    """Each test drives one branch of the coverage report."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="cone-coverage-test-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.repo = self.tmp / "repo"
        (self.repo / "scripts").mkdir(parents=True)
        (self.repo / "evidence").mkdir()
        (self.repo / "bin").mkdir()
        # The audit prepends `$HOME/.elan/...` to PATH when it finds an elan
        # install.  An empty HOME keeps that from shadowing the `lake` stub.
        self.home = self.tmp / "home"
        self.home.mkdir()
        # The audit sources this beside it; a fixture repo without the helper
        # would fail on a missing file instead of on the arithmetic under test.
        for name in ("axiom-audit", "committed-sources.sh"):
            shutil.copy(ROOT / "scripts" / name, self.repo / "scripts" / name)
        (self.repo / "axiom_ledger.lean").write_text("import BookProof.ChapterMassGap\n")
        lake = self.repo / "bin" / "lake"
        lake.write_text(LAKE_STUB)
        lake.chmod(0o755)

    def write_module(self, rel: str, imports: tuple[str, ...] = ()) -> None:
        self.write_source(rel, "".join("import %s\n" % m for m in imports))

    def write_source(self, rel: str, body: str) -> None:
        path = self.repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body)

    def write_parked(self, *modules: str) -> None:
        body = "# reviewed parked route proofs\n" + "".join(m + "\n" for m in modules)
        self.write_source("scripts/parked-route-modules.txt", body)

    def commit(self) -> None:
        self.git("init")
        self.git("add", "-A")

    def git(self, *args: str) -> None:
        subprocess.run(
            ["git", *args],
            cwd=self.repo,
            check=True,
            capture_output=True,
            env={
                **os.environ,
                "GIT_AUTHOR_NAME": "test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            },
        )

    def run_audit(self, path: str | None = None,
                  extra_env: dict[str, str] | None = None) -> tuple[int, str]:
        env = {
            k: v
            for k, v in os.environ.items()
            if not k.startswith(("AXIOM_", "STUB_"))
        }
        env["PATH"] = f"{self.repo / 'bin'}{os.pathsep}{path or os.environ.get('PATH', '')}"
        env["HOME"] = str(self.home)
        env.update(extra_env or {})
        proc = subprocess.run(
            ["bash", str(self.repo / "scripts" / "axiom-audit")],
            capture_output=True,
            text=True,
            env=env,
        )
        return proc.returncode, proc.stdout + proc.stderr

    # -- the self-capping guard ---------------------------------------------

    def systemd_stub(self, body: str) -> None:
        stub = self.repo / "bin" / "systemd-run"
        stub.write_text("#!/usr/bin/env bash\n" + body)
        stub.chmod(0o755)

    def install_reexec_stub(self) -> Path:
        """A `systemd-run` that records calls and executes the command after `--`."""
        log = self.repo / "bin" / "systemd-args.log"
        self.systemd_stub(
            "printf '%s\\n' \"$@\" >> \"$(dirname \"$0\")/systemd-args.log\"\n"
            "for ((i = 0; i < $#; i++)); do\n"
            "    if [[ \"${@:$i:1}\" == \"--\" ]]; then exec \"${@:$((i+1))}\"; fi\n"
            "done\n"
            "exit 1\n"
        )
        return log

    def path_without_systemd_run(self) -> str:
        """A PATH whose search directories do not contain `systemd-run`."""
        bindir = self.tmp / "path-no-systemd"
        bindir.mkdir()
        seen: set[str] = set()
        dirs = os.environ.get("PATH", "").split(os.pathsep) + ["/usr/bin", "/bin"]
        for d in dirs:
            if not d or not os.path.isdir(d):
                continue
            for name in os.listdir(d):
                if name == "systemd-run" or name in seen:
                    continue
                src = os.path.join(d, name)
                if not os.path.isfile(src) or not os.access(src, os.X_OK):
                    continue
                try:
                    os.symlink(src, bindir / name)
                except OSError:
                    continue
                seen.add(name)
        return str(bindir)

    def test_capping_skipped_when_systemd_run_is_absent(self) -> None:
        """No `systemd-run` on PATH must mean uncapped, not a failed gate."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.commit()
        code, out = self.run_audit(path=self.path_without_systemd_run())
        self.assertEqual(code, 0, out)
        self.assertIn("[pass] 100 declarations", out)
        self.assertIn("cone covers 2/2 gated-namespace modules", out)
        self.assertNotIn("systemd-run: command not found", out)

    def test_capping_skipped_when_the_user_scope_probe_fails(self) -> None:
        """A present but unusable `systemd-run` falls back to the plain run."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.commit()
        self.systemd_stub("exit 1\n")
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[pass] 100 declarations", out)
        self.assertIn("cone covers 2/2 gated-namespace modules", out)

    def test_capping_reexecs_once_under_the_memory_cap(self) -> None:
        """A working `systemd-run` gets one re-exec with the default cap."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.commit()
        log = self.install_reexec_stub()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[pass] 100 declarations", out)
        calls = log.read_text().splitlines()
        self.assertEqual(sum("axiom-audit" in line for line in calls), 1, calls)
        self.assertTrue(any("MemoryMax=10G" in line for line in calls), calls)
        self.assertTrue(any("MemorySwapMax=0" in line for line in calls), calls)

    def test_memcap_override_reaches_the_scope(self) -> None:
        """`AXIOM_AUDIT_MEMCAP` is the one knob, and it must reach `systemd-run`."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.commit()
        log = self.install_reexec_stub()
        code, out = self.run_audit(extra_env={"AXIOM_AUDIT_MEMCAP": "7G"})
        self.assertEqual(code, 0, out)
        self.assertIn("MemoryMax=7G", log.read_text())

    def test_memcap_override_above_the_host_ceiling_is_clamped(self) -> None:
        """An oversized override must not become the OOM the cap prevents."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.commit()
        log = self.install_reexec_stub()
        code, out = self.run_audit(extra_env={"AXIOM_AUDIT_MEMCAP": "4096G"})
        self.assertEqual(code, 0, out)
        self.assertIn("[note] AXIOM_AUDIT_MEMCAP=4096G", out)
        self.assertNotIn("MemoryMax=4096G", log.read_text())

    # -- the closed case ----------------------------------------------------

    def test_fully_covered_reports_hundred_percent(self) -> None:
        # `BookProof.ChapterMassGap` is a real CONE entry, so it is a root; the
        # module it imports is reached through it.
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.git("init")
        self.git("add", "-A")
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("cone covers 2/2 gated-namespace modules (100.0%)", out)
        self.assertIn("[pass] all 2 tracked modules", out)
        self.assertNotIn("[warn]", out)

    # -- an unmeasured module is a warning, not a failure -------------------

    def test_uncovered_module_is_warned_and_counted(self) -> None:
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.write_module("BookProof/Gamma.lean")
        self.git("init")
        self.git("add", "-A")
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("cone covers 2/3 gated-namespace modules (66.7%)", out)
        self.assertIn("[warn] unmeasured modules outside the cone", out)
        self.assertIn("1 of 3 expected", out)
        self.assertIn("BookProof.Gamma", out)
        self.assertIn("BookProof/", out)

    def test_sector_line_names_the_subdirectory(self) -> None:
        self.write_module("BookProof/ChapterMassGap.lean")
        # Not a CONE entry, so it is unmeasured; the tally has to name the
        # directory it lives in, not the top-level one.
        self.write_module("BookProof/Qym/ChapterNotInTheCone.lean")
        self.write_module("BookProof/Qym/ChapterAlsoNotInTheCone.lean")
        self.git("init")
        self.git("add", "-A")
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("2 of 3 expected", out)
        self.assertRegex(out, r"BookProof/Qym\s+2 of\s+2 outside")

    def test_qym_tally_rides_on_the_pass_line(self) -> None:
        """A clean Qym sector is stated where the audit says it passed.

        The per-sector table further down is a warning block; a reader who
        takes "[pass] 100 declarations" as "the tree is gated" only sees the
        sector if its tally is on that same line.
        """
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Qym.ChapterFoo",))
        self.write_module("BookProof/Qym/ChapterFoo.lean")
        self.write_module("BookProof/Qym/ChapterBar.lean")
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[pass] 100 declarations", out)
        self.assertIn("; BookProof/Qym 1/2", out)

    def test_qym_shortfall_names_the_unmeasured_chapters(self) -> None:
        """A chapter that landed without an import is named on the pass line."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Qym.ChapterFoo",))
        self.write_module("BookProof/Qym/ChapterFoo.lean")
        self.write_module("BookProof/Qym/ChapterBar.lean")
        self.write_module("BookProof/Qym/ChapterBaz.lean")
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("; BookProof/Qym 1/3 (unmeasured: ChapterBar, ChapterBaz)", out)

    # -- unreachable is not the same finding as unmeasured ------------------

    def test_module_no_import_reaches_is_counted_separately(self) -> None:
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.write_module("BookProof/Gamma.lean")
        self.write_module("BookProof/Gamma1.lean", ("BookProof.Gamma",))
        self.git("init")
        self.git("add", "-A")
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        # Gamma1 is imported by nothing; Gamma is imported only by Gamma1, so it
        # is unreachable from the cone without being unreferenced as well.
        self.assertIn("1 of them are imported by nothing at all", out)

    # -- the reviewed parked exceptions ------------------------------------

    def parked_repo(self) -> None:
        """Two parked modules: one with a literal `sorry`, one importing it."""
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.write_source("UsedRoute/ParkedSorry.lean", "theorem t : True := by sorry\n")
        self.write_module("UsedRoute/ParkedImport.lean", ("UsedRoute.ParkedSorry",))
        self.write_parked("UsedRoute.ParkedImport", "UsedRoute.ParkedSorry")

    def test_parked_modules_are_named_and_excluded_from_the_share(self) -> None:
        self.parked_repo()
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[note] reviewed parked route proofs outside the cone: 2", out)
        self.assertIn("UsedRoute.ParkedSorry", out)
        self.assertIn("literal `sorry`", out)
        self.assertIn("UsedRoute.ParkedImport", out)
        self.assertIn("imports a parked proof", out)
        self.assertIn("cone covers 2/2 expected gated-namespace modules (100.0%)", out)
        self.assertIn(", 2 parked route proofs excluded", out)
        self.assertIn("[pass] every other tracked module", out)
        self.assertNotIn("[warn]", out)

    def test_unlisted_unmeasured_module_still_warns_next_to_parked_ones(self) -> None:
        self.parked_repo()
        self.write_module("UsedRoute/Stray.lean")
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("cone covers 2/3 expected gated-namespace modules (66.7%)", out)
        self.assertIn("1 of 3 expected", out)
        self.assertIn("UsedRoute.Stray", out)
        self.assertNotIn("every other tracked module", out)

    def test_parked_module_the_cone_reaches_is_stale(self) -> None:
        self.parked_repo()
        self.write_parked("BookProof.Alpha", "UsedRoute.ParkedSorry", "UsedRoute.ParkedImport")
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[stale] BookProof.Alpha is listed", out)
        self.assertIn("remove the entry in the change that landed the proof", out)
        self.assertIn("cone covers 2/2 expected", out)

    def test_parked_module_no_longer_tracked_is_stale(self) -> None:
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.write_parked("UsedRoute.Gone")
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[stale] UsedRoute.Gone is listed", out)
        self.assertIn("cone covers 2/2 gated-namespace modules (100.0%)", out)

    def test_absent_list_keeps_plain_coverage_and_does_not_fail(self) -> None:
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Alpha",))
        self.write_module("BookProof/Alpha.lean")
        self.write_module("BookProof/Gamma.lean")
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("cone covers 2/3 gated-namespace modules (66.7%)", out)
        self.assertIn("1 of 3 expected", out)
        self.assertNotIn("No such file or directory", out)
        self.assertNotIn("parked route proofs excluded", out)

    # -- modules are identified by import path, never by namespace ----------

    def test_matching_is_by_import_path_not_namespace(self) -> None:
        """A module whose namespace disagrees with its path is matched by its path.

        Lean derives a module's name from the file's position in the tree, not
        from the `namespace` the file opens — in this corpus
        `BookProof/Qym/ChapterYangMillsSecondQuantizationGraphNorm.lean` opens
        `BookProof.SecondQuantGraphNorm`.  The coverage leg must therefore key on
        the import path: this chapter is reached by
        `import BookProof.Qym.ChapterFoo` however its declarations are
        namespaced, and a regression that matched on namespaces would report it
        as unmeasured (and the share as 2/3 instead of 3/3).
        """
        self.write_module("BookProof/ChapterMassGap.lean", ("BookProof.Qym.ChapterFoo",))
        self.write_module("BookProof/Bar.lean")
        self.write_source(
            "BookProof/Qym/ChapterFoo.lean",
            "import BookProof.Bar\n"
            "\n"
            "namespace BookProof.SomethingElseEntirely\n"
            "\n"
            "theorem foo : True := trivial\n"
            "\n"
            "end BookProof.SomethingElseEntirely\n",
        )
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("cone covers 3/3 gated-namespace modules (100.0%)", out)
        self.assertIn("[pass] all 3 tracked modules", out)
        self.assertNotIn("[warn]", out)

    def test_unmeasured_module_is_named_by_its_import_path(self) -> None:
        """An unmeasured chapter is named by its module path, not its namespace."""
        self.write_module("BookProof/ChapterMassGap.lean")
        self.write_source(
            "BookProof/Qym/ChapterFoo.lean",
            "namespace BookProof.SomethingElseEntirely\n"
            "\n"
            "theorem foo : True := trivial\n"
            "\n"
            "end BookProof.SomethingElseEntirely\n",
        )
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("BookProof.Qym.ChapterFoo", out)
        self.assertNotIn("BookProof.SomethingElseEntirely", out)
        self.assertRegex(out, r"BookProof/Qym\s+1 of\s+1 outside")

    # -- the cone is the ledger's, not `CONE` alone ------------------------

    def test_module_imported_by_the_ledger_counts_as_measured(self) -> None:
        """A chapter wired in only through `axiom_ledger.lean` is measured.

        The ledger's cone is `CONE` plus `axiom_ledger.lean`'s imports, and the
        second half contributes rows too, so a module reached only that way is
        measured and must not be warned about.  Reading `CONE` alone is how the
        two QYM graph-norm chapters, with 148 ledger rows between them, were
        reported as reaching no module.
        """
        self.write_module("BookProof/ChapterMassGap.lean")
        self.write_module("BookProof/Wired.lean")
        self.write_module("BookProof/Unwired.lean")
        self.write_source(
            "axiom_ledger.lean",
            "import BookProof.ChapterMassGap\nimport BookProof.Wired\n",
        )
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("cone covers 2/3 gated-namespace modules (66.7%)", out)
        self.assertIn("BookProof.Unwired", out)
        self.assertNotIn("BookProof.Wired", out)
        self.assertIn("1 of 3 expected", out)

    # -- the build targets are the measurement's own roots ------------------

    def build_args(self) -> list[str]:
        log = self.repo / "bin" / "lake-args.log"
        return log.read_text().split() if log.exists() else []

    def test_build_targets_include_every_ledger_import(self) -> None:
        """`lake build` must be asked for the ledger's imports, not `CONE` alone.

        `BookProof.Wired` is wired in only through `axiom_ledger.lean`; if the
        targets came from `CONE`, the ledger would still run and its rows would
        come from whatever `.olean` happened to be on disk.
        """
        self.write_module("BookProof/ChapterMassGap.lean")
        self.write_module("BookProof/Wired.lean")
        self.write_source(
            "axiom_ledger.lean",
            "import BookProof.ChapterMassGap\nimport BookProof.Wired\n",
        )
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        args = self.build_args()
        self.assertIn("BookProof.ChapterMassGap", args)
        self.assertIn("BookProof.Wired", args)

    def test_build_targets_drop_mathlib_but_keep_the_other_roots(self) -> None:
        """`Mathlib` is a cone root but not a build target; the rest still is."""
        self.write_module("BookProof/ChapterMassGap.lean")
        self.write_source(
            "axiom_ledger.lean",
            "import Mathlib\nimport BookProof.ChapterMassGap\n",
        )
        self.commit()
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        args = self.build_args()
        self.assertIn("BookProof.ChapterMassGap", args)
        self.assertNotIn("Mathlib", args)

    # -- a missing git tree is a gap, never a pass --------------------------

    def test_no_git_repository_is_a_gap(self) -> None:
        self.write_module("BookProof/ChapterMassGap.lean")
        code, out = self.run_audit()
        self.assertEqual(code, 0, out)
        self.assertIn("[gap]  no git work tree; cone coverage not compared", out)
        self.assertIn("cone coverage not compared (no git work tree)", out)


if __name__ == "__main__":
    sys.exit(unittest.main())
