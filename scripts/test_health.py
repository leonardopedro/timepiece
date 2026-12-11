#!/usr/bin/env python3
"""test_health — regression tests for `scripts/health.sh`'s verdicts.

`health.sh` passes only a clean run (exit 0); every finding is `[FAIL]`
(exit 1), since the split-wave and doc-drift baselines were cleared.  A gate
that silently absorbs a finding is the same as no gate at all, and a skipped
check is a `[gap]`, never a pass.

The tests do not run the real checks.  They copy `health.sh` into a temporary
repository next to stub `doc_index.py` / `import_components.py` /
`check-gitbook-drift` scripts whose findings are set by environment variables,
so each test drives exactly one branch of the classification:

  * clean           → three `[pass]`, exit 0
  * any finding     → `[FAIL]`, exit 1 (unnamed components, stale roots,
                      uncited identifiers)
  * hard structural → `[FAIL]`, exit 1
  * stale doc index → `[FAIL]`, exit 1
  * no ../test      → `[gap]`, exit 0 (the drift check is skipped, not passed)

Usage:  python3 scripts/test_health.py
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
HEALTH = ROOT / "scripts" / "health.sh"

DOC_STUB = '''#!/usr/bin/env python3
import os
import sys

if os.environ.get("DOC_STALE") == "1":
    print("[stale] DOC_INDEX.md (0 docs)")
    sys.exit(1)
print("[fresh] DOC_INDEX.md (3 docs)")
sys.exit(0)
'''

IMP_STUB = '''#!/usr/bin/env python3
import os
import sys

names = int(os.environ.get("IMP_NAMES", "0"))
roots = int(os.environ.get("IMP_ROOTS", "0"))
hard = int(os.environ.get("IMP_HARD", "0"))
for i in range(hard):
    print("[hard] component %d: cone of the roots differs" % i)
for i in range(names):
    print("MISSING NAME component%d" % i)
for i in range(roots):
    print("root%d not listed in lakefile.toml" % i)
sys.exit(0)
'''

DRIFT_STUB = '''#!/usr/bin/env bash
lean=${DRIFT_LEAN:-0}
rust=${DRIFT_RUST:-0}
for ((i = 0; i < lean; i++)); do echo "[MISS lean] identifier$i page.md"; done
for ((i = 0; i < rust; i++)); do echo "[MISS rust] suite$i page.md"; done
exit 0
'''


class HealthGateTest(unittest.TestCase):
    """Each test drives one branch of `health.sh`'s classification."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="health-test-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.repo = self.tmp / "repo"
        scripts = self.repo / "scripts"
        scripts.mkdir(parents=True)
        shutil.copy(HEALTH, scripts / "health.sh")
        (scripts / "doc_index.py").write_text(DOC_STUB)
        (scripts / "import_components.py").write_text(IMP_STUB)
        (scripts / "check-gitbook-drift").write_text(DRIFT_STUB)
        # `health.sh` looks for the GitBook at `../test` from the repo root.
        (self.tmp / "test").mkdir()

    def run_health(self, **env_overrides: str) -> tuple[int, str]:
        env = {k: v for k, v in os.environ.items() if not k.startswith(("IMP_", "DOC_", "DRIFT_"))}
        env.update(env_overrides)
        proc = subprocess.run(
            ["bash", str(self.repo / "scripts" / "health.sh")],
            capture_output=True,
            text=True,
            env=env,
        )
        return proc.returncode, proc.stdout + proc.stderr

    # -- the clean case ----------------------------------------------------

    def test_clean_run_passes_and_exits_zero(self) -> None:
        code, out = self.run_health()
        self.assertEqual(code, 0, out)
        self.assertIn("[pass] doc index fresh", out)
        self.assertIn("[pass] import components gate", out)
        self.assertIn("— health: 3 pass, 0 warn, 0 gap, 0 fail —", out)
        self.assertNotIn("baseline", out)

    # -- every finding is a failure ----------------------------------------

    def test_unnamed_component_fails(self) -> None:
        code, out = self.run_health(IMP_NAMES="1")
        self.assertEqual(code, 1, out)
        self.assertIn("[FAIL] import components gate — 1 unnamed comp(s), 0 stale root(s)", out)
        self.assertIn("— health: 2 pass, 0 warn, 0 gap, 1 fail —", out)

    def test_stale_root_fails(self) -> None:
        code, out = self.run_health(IMP_ROOTS="1")
        self.assertEqual(code, 1, out)
        self.assertIn("[FAIL] import components gate — 0 unnamed comp(s), 1 stale root(s)", out)

    def test_uncited_citation_fails(self) -> None:
        code, out = self.run_health(DRIFT_LEAN="1")
        self.assertEqual(code, 1, out)
        self.assertIn("[FAIL] gitbook citation drift — 1 lean, 0 rust uncited citation(s)", out)

    # -- hard errors are reported as such ----------------------------------

    def test_hard_structural_error_fails(self) -> None:
        code, out = self.run_health(IMP_NAMES="1", IMP_HARD="1")
        self.assertEqual(code, 1, out)
        self.assertIn("[FAIL] import components gate — 1 HARD structural error", out)
        self.assertNotIn("unnamed comp", out)

    def test_stale_doc_index_fails(self) -> None:
        code, out = self.run_health(DOC_STALE="1")
        self.assertEqual(code, 1, out)
        self.assertIn("[FAIL] doc index fresh", out)

    # -- a skipped check is a gap, never a pass ----------------------------

    def test_missing_gitbook_is_a_gap_not_a_pass(self) -> None:
        shutil.rmtree(self.tmp / "test")
        code, out = self.run_health()
        self.assertEqual(code, 0, out)
        self.assertIn("[gap]  ../test GitBook not present", out)
        self.assertIn("— health: 2 pass, 0 warn, 1 gap, 0 fail —", out)


if __name__ == "__main__":
    sys.exit(unittest.main())
