# AGENTS.md - Developer Guide for AI Coding Agents

Welcome, Agent. This document contains critical context, guidelines, and commands
to help you navigate and contribute to the Riemann Hypothesis probabilistic
formalization project.

> **Read `CURRENT_WORK_ORDER.md` first.** It holds one row per proof track — the
> current work order, what it supersedes, and flags for the places this corpus
> contradicts itself. `CONSOLIDATED_PLAN.md` is ~30,000 lines of append-only dated
> entries whose own header tracks only some of them; the routing table is the
> maintained index. Two things this file used to assert were **stale** and were corrected
> on 2026-11-28: the Formalization State table's `*Sorry*` marks for the three `RandomMap2`
> items (all proved in `RandomMap/RandomMap2.lean` — see flag F2), and the "Priority Attack
> Order" section that followed from them, which now records that the RH route is parked
> rather than queued.

---

## Workspace Layout & File Map

- **`CURRENT_WORK_ORDER.md`**: the per-track routing table — which plan section is
  current, what it supersedes, and where the corpus disagrees with itself.
  **Read this first** to identify the next development target.
- **`CONSOLIDATED_PLAN.md`**: the single plan. ~30,000 lines, append-only, newest state
  entry at the end. Reached through the routing table above, not read end to end.
- **`DOC_INDEX.md`** (+ `state/doc_index.json`): the generated backlink graph over the
  documentation corpus (`python3 scripts/doc_index.py`). Both are **generated and untracked**
  (`.gitignore`): they are derived entirely from the docs, so a committed copy conflicted on every
  merge that touched a document. Render them on demand; CI checks that two consecutive rebuilds
  are byte-identical rather than that a committed copy is fresh.
- **`/` (repo root)**: The Lean 4 project root. The library entry point is
  `RiemannProof.lean` (root-level aggregator; imports the `UsedRoute.*`,
  `UnusedRoute.*`, `RandomMap.*` modules). The former `RiemannProof/`
  directory layout was consolidated: definitions and theorems now live in
  the area modules — `BookProof/` (the formalization chapters), `RandomMap/`
  (RH/random-map chain), `UsedRoute/` + `UnusedRoute/` (proof routes),
  `PnpProof/` — verified via `lake build BookProof` (see the Formalization
  State table below).
- **`Layout.lean`** (GPU_FEDERATION_PLAN T2.1; formerly `/Layout/Layout.lean`): pure-core-Lean
  certificates for the GPU federation — `StateDictionary` layout bijectivity,
  the `2x + 4y ≡ 0 (mod 32)` bank-conflict / swizzle-impossibility theorem,
  and its generalization to the `(x, y) ↦ a x + b y (mod m)` family composed
  with every bank rotation (12 certificates: ten closed `rfl` computations and
  two general theorems, `row_image_eq` and `grid_image_eq`, over every
  `(a, b, m)` with `0 < m`). Zero imports (kernel `rfl` and core `Nat`
  induction only), registered as the `Layout` lake
  target (`lake build Layout`), exported via official lean4export 3.1.0 on
  the pinned 4.28.0 toolchain to
  `unfer/prob_kernel/tests/fixtures/layout_bijective.ndjson`, where nanoda
  re-verifies it (`layout_proof_verifies_in_nanoda`).

---

## Build and Verification Commands

Lean 4 relies on the `lake` build system. The Lean version manager (`elan`) is
installed under `~/.elan/`, but in this workspace it has **no `bin/` shim** —
`~/.elan` holds only `settings.toml` and `toolchains/`, so the `~/.elan/bin` line
that used to be documented here put nothing on the PATH. Point at the pinned
toolchain directory instead (`lean-toolchain` pins `leanprover/lean4:v4.28.0`).

```bash
# Add the pinned toolchain to path (this is the one that actually contains lake)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"

# The lake project root is the repo root (lakefile.toml + lean-toolchain
# live here; there is no RiemannProof/ subdirectory).
# cd RiemannProof   # NOT a directory — lake root is the repo root

# Fetch precompiled Mathlib binaries (crucial to avoid compiling mathlib from scratch)
lake exe cache get

# Compile and check the package
lake build
```

### Regenerating the axiom ledger (committed HEAD only)

`scripts/axiom-audit` writes one row per declaration in its import cone and
compares that with the committed baseline, `evidence/axiom-ledger.tsv`. The
baseline describes a **commit**, not a working tree: the ledger run reads the
`.lean` files on disk, so a dirty tree credits untracked chapters and records
axiom sets that no commit contains. Generate it from a detached worktree at the
commit the ledger will ship with:

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"
git worktree add --detach /tmp/audit-head HEAD
(cd /tmp/audit-head && lake exe cache get && bash scripts/axiom-audit)
cp /tmp/audit-head/evidence/axiom-ledger.tsv evidence/axiom-ledger.tsv
git worktree remove --force /tmp/audit-head && git worktree prune
```

Let the worktree build its own cone. Pointing it at the main tree's `.lake`
looks like a free warm build, but the ledger reads oleans from there, and a
concurrent build in the working tree overwrites them with the working tree's
semantics — observed as a `[note] new declaration` for a theorem no commit
contains. The cold cone costs ~14 minutes (821 s measured) and buys a baseline
that is actually HEAD's.

Commit the copied ledger together with the `CONE` change it belongs to. A
dirty-tree run is a preview only — never commit its output.

Two environment facts make that cold cone unsafe to launch bare. The elan `cc`
wrapper points at a GC'd Nix store path, so every C object fails with exit 127
unless the run carries `export LEAN_CC="$PWD/.lake/cc-shim.sh"` (the book
wrapper sets this too). And Lake 5 has no `-j`, so `taskset` narrows the CPUs
but not the number of parallel `lean` jobs it spawns — on a 14-core host the
cone runs enough jobs to exhaust a 30 GB machine, which is how a ledger refresh
becomes an OOM kill of the whole session. Cap the run in a cgroup instead:

```bash
export LEAN_CC="$PWD/.lake/cc-shim.sh"
systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- \
  bash scripts/axiom-audit
```

A runaway cone then fails inside the scope instead of taking the session with
it; `MemoryCurrent` under `systemctl --user show` says how close it ran. The
~14 minute figure above assumes the full job set, so expect longer under the cap.

The script does this itself (default `MemoryMax=10G`, `MemorySwapMax=0`), and it
clamps an `AXIOM_AUDIT_MEMCAP` override to half of physical memory with a floor
of `10G` — raising the knob reports a `[note]` and uses the ceiling, because an
override larger than the host can spare is exactly the OOM the cap prevents.
Run the ledger refresh alone, not beside a `lake build` or another cone: the two
share the machine's memory no matter what either scope allows.

### Building the Verso book (single-page HTML)

The root manual `Book.lean` includes 47 chapters. Stock Verso v4.28.0 needs two
small patches (both tracked under `patches/`, applied by `apply-verso-patches.sh`):

1. `verso-0001-annotate-subparts.patch` — annotates the sub-parts array in
   `FinishedPart.toSyntax` so the multi-chapter root `#doc` elaborates (otherwise a
   stuck genre metavariable, `PartMetadata ?m`).
2. `verso-0002-toc-fragment-links.patch` — makes empty-path ToC entries emit
   `#fragment` anchors instead of `href="/"`, so the in-body Table of Contents
   scrolls in place rather than navigating to the output directory's file listing.

Because `.lake/` is gitignored, the patches must be re-applied after any fresh
clone or `lake update`. **Always build the book through the wrapper** — it runs
the Verso patches, `lake build book`, `lake exe book`, and the mandatory HTML
post-processing in the right order. The wrapper also repairs the toolchain's
C-compiler stub: that stub `exec`s the nix GCC wrapper it was built against, and
once that store path is garbage-collected every object file and the final link
fail with `cc: No such file or directory`. When the probe fails, the wrapper
writes `.lake/cc-shim/cc` (system compiler plus the toolchain's own library
directory) and exports `LEAN_CC`; nothing outside `.lake/` is touched:

```bash
# One-shot book build (patches + render + postprocess). Idempotent.
./patches/build-book.sh
# -> _out/html-single/index.html
```

Do **not** call `lake exe book` alone for a final artifact: the postprocess step
is what removes the `<base href="./">` tag Verso emits. With a `<base>` present,
the browser resolves every `#fragment` ToC link against the absolute file://
location, so a printed PDF gets non-portable bookmarks that open a webbrowser.
`patches/build-book.sh` asserts the invariant afterwards (no `<base>`, fragment
links present).

Math in the rendered page is typeset client-side by KaTeX with
`throwOnError: false`, so an unsupported construct is shown in red instead of
failing the build. To check it:

```bash
./patches/check-katex.sh   # after ./patches/build-book.sh
# -> re-renders every math snippet with throwOnError: true; exits non-zero on any failure
```

See `BOOK_PROOF_PLAN.md` Priority 4 for the original 26-chapter elaboration fix.

---

## Repository scripts

Everything below lives under `scripts/`. `python3` is **not** on `PATH` in a
bare NixOS shell, so python entry points carry their `nix-shell -p python3
--run …` wrapper — the wrapper is part of the command, not a precondition.

| script | what it does |
| :--- | :--- |
| `health.sh` | one-command gate (exit 0 ⇔ healthy): doc-index freshness, `import_components --check`, GitBook drift. Calls `python3` itself — run it *through* the wrapper below. |
| `axiom-audit` | per-declaration axiom gate: runs `axiom_ledger.lean` over its import cone, writes `evidence/axiom-ledger.tsv` (one row per theorem), fails on anything outside `propext`/`Classical.choice`/`Quot.sound` **and** on an axiom added to a declaration against the committed ledger; it also tallies, as a `[warn]` and one line per sector, the tracked modules in the gated namespaces that the cone never reaches, counts separately those nothing imports at all (kept, not gated, not deleted — each is the top of a tree), and puts the share it covers on the ledger's pass line. CI runs it in `axiom-gate.yml`. |
| `verify-invariants` | invariant/drift gate; a missing tool is an explained `[gap]`, never a false failure. |
| `check-links` | relative markdown links resolve (CI: `.github/workflows/linkcheck.yml`); the default scan is git-tracked `*.md`, an explicit `FILE` is always checked, and a target outside the repo root (a sibling workspace's `../unfer/…`, `../papers/…`) is out of scope. |
| `test_check_links.py` | the scope tests for `check-links` (tracked vs untracked vs git-ignored vs explicit, in-root `..` vs out-of-root targets, and the no-git fallback); CI runs it in `linkcheck.yml`. |
| `test_health.py` | regression tests for `health.sh`'s verdict rule: any finding is `[FAIL]` (the split-wave and doc-drift baselines were cleared 2026-12-11), a skipped check is `[gap]`, never a pass. Runs stub checks in a temporary repo (stdlib only); CI runs it in `ci.yml`. |
| `check-gitbook-drift` | identifiers cited by `../test`'s GitBook pages still exist here (skips when `../test` is absent). |
| `pending-lemmas.txt` | data, not a script: the reviewed forward-reference ledger the drift gate consults. A MISS listed there is `[pending]` (a planned lemma for the Lean4 specialist, not rot); an unlisted MISS fails; a listed identifier that now resolves is `[stale]` — remove it in the change that lands the lemma. |
| `check-witness-census` | the U5 search census in `BookProof/Sirk/ChapterWitnessCensus.lean` still matches the recorded `../unfer` gauge-fixed campaign fixtures (10 solves / 20 manifest rows / zero certified-positive). Run with `nix-shell -p python3 --run "python3 scripts/check-witness-census"`. |
| `check-finite-model-witness` | the transcribed `g=2, N≤10` finite-model row in `BookProof/Sirk/ChapterFiniteModelWitness.lean` still matches the emitted `../unfer` count-certified fixture. Run with `nix-shell -p python3 --run "python3 scripts/check-finite-model-witness"`. |
| `check-book-sync` | `unfer/`'s synced copy of the LaTeX corpus still matches this repo (the source of record). |
| `sync-book` | one-way sync of that corpus into `../unfer`; `check-book-sync` is its verifier. |
| `workspace-root.sh` | shared workspace discovery, sourced by `sync-book`/`check-book-sync` (not run directly). |
| `committed-sources.sh` | shared worktree + forced-rebuild helper for measuring committed sources, sourced by `verify-invariants` and `axiom-audit --snapshot` (not run directly). |
| `check-todo-ledger` | code files carry no `TODO`/`FIXME`/`HACK`/`XXX` marker unless reviewed in `TODO_LEDGER.md` (markdown prose is out of scan scope by policy). |
| `check_hamiltonian_identities.py` | exact, non-Cadabra checks of the identities behind the three Hamiltonians. |
| `check-mixed-slice-floor.py` | numeric (stdlib) check of the mixed slice's `√δ` volume floor, its SIRK budget identity, a zero-shift SIRK run on the projected Gram, the rank-`k` determinant identity, and random rank-`k` families with a prescribed spectrum over larger mode counts (the `δ^{k/2}` floor, the exact `rankKDensityLoss` against `chartDensityLoss`, the constant-spectrum equality example, the one-eigenvalue gap spectrum, the prescribed-angle diagonal slice, and the prescribed-angle slice's SIRK budget against `chartSirkBudget` at two allocations) (`1026` checks; `python3 scripts/check-mixed-slice-floor.py`). |
| `doc_index.py` | renders the `DOC_INDEX.md` backlink graph; `--check` is the freshness gate. |
| `import_components.py` | computes the independent-parts build graph; `--check` is the consistency gate. |
| `board_rollup.py` (+ `test_board_rollup.py`) | rolls board observations up into `CONSOLIDATED_PLAN.md`; the three safety claims of the script are those tests. |
| `propose_split.py` | proposes a `split_module.py` invocation for a long Lean module. |
| `split_module.py` | splits a long Lean module into sequential parts, keeping the original name as a thin re-export. |

```bash
# copy-pasteable in a clean shell:
nix-shell -p python3 --run "bash scripts/health.sh"
bash scripts/verify-invariants
nix-shell -p python3 --run "python3 scripts/import_components.py BookProof --check"
nix-shell -p python3 --run "python3 scripts/check-links"
```

The former `check-mass-gap-spec-parity` gate is **gone** (deleted 2026-10-12,
S2): it was a byte-identical, cwd-broken fork of `unfer`'s gate of the same
name, and unfer's copy covers the parity — run it from there
(`cd ../unfer && bash ../timepiece/scripts/check-mass-gap-spec-parity`).
Duplicate gates are superseded code.

---

## Formalization State

**Verified 2026-11-28 against the checkout** with `#check` and `#print axioms` (a
scratch `lake env lean` module importing `UnusedRoute.Legacy`,
`UnusedRoute.RandomMap2Phase7` and `RandomMap.RandomMap2`). Read the status column
as:

- **PROVED** — the declaration exists and its axiom closure is inside
  `[propext, Classical.choice, Quot.sound]` (measured, not asserted).
- **PROVED WITH `sorry`** — the declaration exists but its closure contains
  `sorryAx`, so it establishes nothing on its own; it lives in the quarantined
  `UnusedRoute/` spine and is not reachable from the default build targets.
- **ABSENT** — no declaration of that name exists anywhere in the tree.

| Target | Lean 4 Identifier | Status | Notes |
| :--- | :--- | :---: | :--- |
| Finite Sum Linearity | `E_sum` | **ABSENT** | No such declaration (searched 2026-11-28); wishlist remnant |
| Expectation Equivalence | `expected_S_random_eq_S_classical` | **ABSENT** | No such declaration; wishlist remnant |
| Convergence at s₀ | `classical_series_converges_at_s0` | **ABSENT** | No such declaration; wishlist remnant |
| RH Zero-Free Strip (right) | `zeta_no_zeros_right_half_plane` | **PROVED WITH `sorry`** | `UnusedRoute/Legacy.lean`; closure contains `sorryAx` |
| Riemann Zeta Symmetry | `zeta_symm` | **PROVED** | `UsedRoute/Basic.lean`; implication form `riemannZeta s = 0 → riemannZeta (1 − s) = 0` |
| Riemann Hypothesis | `riemann_hypothesis` | **PROVED WITH `sorry`** | `UnusedRoute/Legacy.lean`; closure `[propext, sorryAx, Classical.choice, Quot.sound]` — **not** a proof of RH, it inherits that file's four `sorry`s |
| Dirichlet η definition | `dirichletEta` | **CONCRETE** | `UsedRoute/EtaStrategy.lean`; `(1 − 2^(1−s)) * riemannZeta s`; renamed from `eta` to avoid `Complex.eta` collision |
| η Non-Zero on Real Axis | `eta_non_zero_real_axis` | **PROVED WITH `sorry`** | `UnusedRoute/RandomMap2Phase7.lean`; closure contains `sorryAx` (needs `s.im = 0`) |
| Prime Perturbation Mean | `exp_X_eq_one` | **PROVED** | `RandomMap/RandomMap2.lean`; closure clean |
| Prime Orthogonality | `X_orthogonal` | **PROVED** | `RandomMap/RandomMap2.lean`; closure clean |
| Log Variance Bound | `Var_X_bound` | **PROVED** | `RandomMap/RandomMap2.lean`; closure clean |
| Linearity of Expectation | `E_zero`, `E_add`, `E_smul` | **PROVED** | `RandomMap/RandomMap2.lean`; closures clean |
| Variance under Scaling | `Var_smul` | **PROVED** | `RandomMap/RandomMap2.lean`; closure clean |
| Variance Additivity | `Var_orthogonal_sum` | **PROVED** | `RandomMap/RandomMap2.lean`; closure clean |
| Uniform Variance Bound | `uniform_variance_bound` | **PROVED** | `RandomMap/RandomMap2.lean` on the explicit `omegaMeasure`; the exact second moment `∫ Σ xᵢ² = (N+1)(1 + ε/3)(2√ε)^(N+1)`, not the `Var ≤ ε·log n` inequality this table once planned; closure clean |
| Limit Commutation | `moore_osgood_commutation` | **PROVED** | Follows from `uniform_variance_bound` with `n = N+1`; closure clean |
| Jensen-Bohr | `jensen_bohr` | **PROVED** | Bohr–Cahen boundary via Mathlib `LSeriesSummable.of_re_le_re` (not the Abel summation once planned); closure clean |
| No-Poles | `convergent_series_has_no_poles` | **PROVED** | `LSeriesSummable.abscissaOfAbsConv_le` + `LSeries_differentiableOn`; closure clean |

---

## Mass-Gap Formalization (self-contained in `unfer_contracts/`)

The non-Lean mass-gap inputs are vendored in `unfer_contracts/` so the Lean4
specialist needs no access to `../unfer`. See `unfer_contracts/MASS_GAP_REGENERATION.md`.

### Object of record

The physical object is the 3D gauge-fixed QYM one-particle Hamiltonian `h`
(including inner pair terms). The final nested-Fock Hamiltonian is:

```text
H = Σᵢⱼ hᵢⱼ C†(eᵢ) A(eⱼ)
```

The outer annihilation operator kills the outer vacuum, so the full theory has
exact outer-vacuum ground. Inner squeezed states are one-particle diagnostics.
Lattice code and occupation parity are comparison-only.

### Vendored files

| Path | Contents |
| :--- | :--- |
| `unfer_contracts/MASS_GAP_SPEC.md` | Proof-facing contract and code→math map |
| `unfer_contracts/MASS_GAP_REGENERATION.md` | Self-contained regeneration instructions |
| `unfer_contracts/fock_sirk/src/` | Certificate, SIRK seam, pure spec |
| `unfer_contracts/fock_sirk/tests/` | QYM and certificate regression tests |
| `unfer_contracts/sirk_core_model/` | Aeneas pure SIRK core + generated Lean |
| `unfer_contracts/docs/*.cdb` | Cadabra2 derivation text — **reference only, never run** (no Cadabra2 for the specialist) |
| `unfer_contracts/prob_kernel/tests/fixtures/gap_certificate.ndjson` | Lean4export fixture, nanoda-verified (planner-run) |

### Certification workflow

After any Hamiltonian/solver/certificate change:

1. Run `qym_mass_gap` and `qcd_mass_gap_certified` tests (in `../unfer`).
2. Emit fresh SIRK–Hashimoto NDJSON.
3. Run `sirk_core_model/scripts/aeneas_sirk.sh` to regenerate Aeneas output.
4. Export the Lean certificate instantiation.
5. Rerun nanoda via `prob_kernel::verify::verify_export`.
6. Update fixtures and status only after successful verification.

### Aeneas behavior

Aeneas produces 7 expected errors (f64 arithmetic) and generates `sorry`
for the affected function bodies (`conj`, `gram_entry`, `projection_identity`,
`whitening_transform`, `residual_boundary_component`, `residual_norm2`,
`forward_step`). This is the documented honesty boundary: Aeneas verifies the
algorithm structure; `f64` rounding is enclosed by the T1–T5 theorems.

### Numeric validation suites

| Suite | What it tests |
| :--- | :--- |
| `qym_mass_gap` | Gauge-fixed H_final: nested-Fock structure, reflection Z2, gap positivity/稳定性, abelian gapless limit, squeezed ground, certified enclosure |
| `qcd_mass_gap_certified` | Certified intervals enclose exact truncated gaps, NDJSON emitter output |
| `outer_vacuum_ground_validation` | Outer-vacuum annihilation, Hermiticity, Ritz monotonicity, Rayleigh–Ritz window |
| `sirk_hamiltonian_drive` | SIRK solver: residual decay, gap estimation, abelian/gauge-fixed contrast |
| `qym_lattice_validation` | Comparison-model lattice benchmarks (not the formalization object) |

---

## Priority Attack Order for Next Agent

**Corrected 2026-11-28.** This section used to open with three RandomMap items and the
order "work through them, each unlocks the next": `uniform_variance_bound`, `jensen_bohr`,
`convergent_series_has_no_poles`. **All three are proved** — they are in
`RandomMap/RandomMap2.lean`, the Formalization State table above marks them `PROVED`, and
`FORMALIZATION_ROADMAP.md` lists them as proved — so none of them is an order. Measured
2026-11-28 with `#print axioms`: each depends on `[propext, Classical.choice, Quot.sound]`
and nothing else (same for `moore_osgood_commutation`).

The list is retired, not kept under a warning banner: an agent handed a numbered order
tends to run it, and the banner did not stop this file from being read as the roster it
looked like. What the three items planned also differs from what was proved, which matters
if anyone tries to reuse the old instructions: `uniform_variance_bound` computes the exact
second moment rather than the `Var ≤ ε·log n` inequality, and `jensen_bohr` goes through
Mathlib's `LSeriesSummable.of_re_le_re` rather than `Finset.sum_summation_by_parts`.

**There is no next-agent order on this track.** By the owner decision of 2026-11-28 the RH
analytic route is **parked** — it has no position in any queue and is not waiting behind
QYM. The remaining `sorry`s are alternative `UsedRoute/` sketches, and resumption needs the
authority question (C2: which RandomMap document governs) answered first. Both the decision
and its unpark triggers are in `CURRENT_WORK_ORDER.md`, under flag **F2** and the RandomMap
row.

**What is actually next** is the per-track order in `CURRENT_WORK_ORDER.md`: the QYM rows
today, with QG / NS / SM / book on their recorded orders and SM's remaining analytic row
parked behind QYM (priority decision 2026-11-11). This file carries build instructions and
the proof inventory, not a queue.

---

## Strategic Guidelines

1. **Unfolding `set`-bound variables before `linarith`**:
   When `set α := expr` is used, `linarith` cannot see through the definition.
   Always call `dsimp only [α]` first:
   ```lean
   set α := (s.re - 1 / 2) / 2
   have hα : α > 0 := by dsimp only [α]; linarith
   ```

2. **Scoped Namespace Imports**:
   ```lean
   open scoped ArithmeticFunction ArithmeticFunction.Moebius
   open Topology  -- for 𝓝 notation
   ```

3. **Style and Line Limits**:
   Lines must not exceed 100 characters. No trailing whitespace.
   No extra alignment spaces (e.g. `E   :` should be `E :`).

4. **Sectioning and Variable Scope**:
   There is no `section ProbabilisticRegularization` in the tree (verified
   2026-11-28), and `uniform_variance_bound` never took an explicit `E`
   parameter — both guidelines described an earlier draft of `RandomMap2.lean`.
   The live module scopes its expectation operators inside
   `section UniversalCorrectorRegularization`-style blocks in
   `UnusedRoute/Legacy.lean` and passes the measure explicitly in
   `RandomMap/RandomMap2.lean`. When editing either, keep unused section
   variables out rather than reaching for the old section names.

5. **Measure, not expectation, parameter**:
   The `RandomMap2` lemmas take the probability measure (or `ε` with
   `[Fact (0 < ε)]`) as a parameter rather than a global `Ω`/`E`. `#print
   axioms` on the family is the check that the closure is still
   `[propext, Classical.choice, Quot.sound]`.

6. **Term-mode vs. tactic-mode**:
   When a proof is a direct application of an axiom to a side condition
   provable by `linarith`, prefer a clean term-mode proof:
   ```lean
   theorem foo : ... := someAxiom arg (by linarith)
   ```

7. **Checking Mathlib identifiers**:
   Before using a Mathlib lemma name in a `simp` call, verify it exists:
   ```bash
   lake env lean --stdin <<< '#check Complex.riemannZeta_one_sub'
   ```

