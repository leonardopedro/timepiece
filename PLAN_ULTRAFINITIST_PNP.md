# Ultrafinitist $\mathrm{U\text{-}SMK}_{2M}$ Formalization Plan for $P$ vs. $NP$

**Status:** Design & formalization plan (supersedes the continuum/uncomputability route of [book.tex](book.tex) Chapter 13 and [PNP_IMPLEMENTATION_PLAN.md](PNP_IMPLEMENTATION_PLAN.md); leaves [PnpProof/IMPLEMENTED.md](PnpProof/IMPLEMENTED.md) intact as the historical ZFC-continuum baseline).  
**Object Theory:** Strictly finite $2M$-dimensional $\pm 1$-commutator Mehler–Kopperman–Hashimoto–SIRK formalism ($\mathrm{U\text{-}SMK}_{2M}$) over $\mathbb{N}$ and $\mathbb{Q}$.

---

## Executive Summary & Strict Epistemic Boundary

The earlier formalization in `PnpProof/` ([PnpProof/IMPLEMENTED.md](PnpProof/IMPLEMENTED.md)) faithfully formalized the measure-theoretic separation of [book.tex](book.tex) Chapter 13 (*Selecting events is not rewriting the history of events*), while exposing three foundational obstacles:

1. **T5 disjointness (`model_vs_clay_disjointness` in [PnpProof/Main.lean](PnpProof/Main.lean)):** relying on uncountability (`prior_atomless`) vs. countability (`countable_computable_selections`) pushed the hard function outside *all* computable functions (`EXPTIME`), hence outside `NP`, rather than separating `P` from `NP`.
2. **T4 (`realistic_version`, §7) remained OPEN:** in $C([0,1], \mathbb{R})$ and $L^2([0,1])$, polynomials are uniformly dense (Stone–Weierstrass), so an unconstrained polynomial approximation lower bound is false without explicit *resource bounds* (degree $d$ or circuit size $s$).
3. **Abstract `ComplexityModel` (Deviation 8 in [PnpProof/NPComplete.lean](PnpProof/NPComplete.lean)):** Mathlib's `Nat.Partrec.Code.evaln` fuel bounds input values rather than runtime, forcing the NP-completeness closure (`npc_not_inP`) to remain abstract. Meanwhile, [PnpProof/GeometricTruth.lean](PnpProof/GeometricTruth.lean) and [PnpProof/Skeleton.lean](PnpProof/Skeleton.lean) depended on `Classical.choice` (`okOf`) and noncomputable `Lp` quotients.

This plan replaces that continuum machinery with a **purely finite, constructive, horizon-indexed ($M$-dependent) complexity formalization** inside `BookProof/Ultrafinitism/`:

- **What it DOES establish (all `sorry`-free, zero `Classical.choice`, zero `ℝ`, zero `MeasureTheory` in Phases 1–4):**
  1. **An explicit $M$-dependent Complexity Phase Diagram (W1):** exact characterization of finite lookup-table collapse ($P_M = NP_M$ below exponential size), explicit polynomial-vs.-exponential crossover horizons $n_0(c, k)$, ultrafinitist regime reversals when $n_0(c, k) > M_{\max}$, Mehler/Parikh soundness ceilings $M_{\mathrm{Parikh}}(\beta, \varepsilon)$, and a *faithful* concrete circuit instantiation of `ComplexityModel`.
  2. **Unconditional finite-horizon query/oracle separations $P_M^O \neq NP_M^O$ (W2):** the honest finite counterpart of [book.tex](book.tex) §§3–6, removing the implicit oracle leak in `verifyBits` (`glo, ghi`) and separating $1$-query / $O(\log N)$-gate verification from $\Omega(N)$ deterministic and randomized search.
  3. **Complete resolution of OPEN T4 & §9 ML Safety Gap (W3):** explicit quantitative separation between average-case $L^2$ error ($2^{-M}$) and worst-case $L^\infty$ error ($1$) for bounded-degree Walsh / bounded-size circuits and Mehler-damped channels $T_\rho$.
  4. **Constructive bounded geometric truth in $\mathbb{Q}^{2M}$ (W4):** computable finite encoding of $\Pi^0_2(M, B)$ sentences in the physical $+1$ sector of [BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean), coherent under `tentEmbedHorizon` and certifiable via `decideGram`.
  5. **Explicit non-oracle lower bounds (W5):** immediate spectral separations (`PARITY_M`, `OR_M`), plus optional classical-barrier stretch targets ($\mathrm{AC}^0$ / monotone circuits).
- **Strict Epistemic Fence (what it does NOT claim):**
  - This plan does **not** claim to prove or refute the asymptotic Clay Millennium statement ($\mathrm{P} \neq \mathrm{NP}$ as $n \to \infty$). In a fixed finite horizon $M$, every Boolean function has a finite $O(n \cdot 2^n)$ circuit/lookup table, so asymptotic Turing separation is outside fixed-$M$ decidability (see [Book/UltrafinitistSMK.lean](Book/UltrafinitistSMK.lean), *Polynomial Approximation and the P versus NP Problem*).
  - For non-relativizing, non-oracle $P_n$ vs. $NP_n$ separations above $n_0(c, k)$, the continuum T5 obstacle (*uncomputability*) is replaced by the standard **explicitness / natural-proofs barrier**: Shannon counting proves almost all $n$-bit functions are hard, whereas exhibiting a *single explicit* $NP$-verifiable function matching that hardness remains open classically and is isolated transparently here.

---

## 1. Lessons Learned from Prior Attempts (`book.tex` Ch. 13 & `PnpProof/`)

| Obstacle in [book.tex](book.tex) Ch. 13 / `PnpProof/` | Verified Location / Symbol | Root Mathematical Cause | Remedy in $\mathrm{U\text{-}SMK}_{2M}$ |
| :--- | :--- | :--- | :--- |
| **T5 Disjointness:** hard selection is uncomputable (`∉ EXPTIME`, `∉ NP`) | `model_vs_clay_disjointness` in [PnpProof/Main.lean](PnpProof/Main.lean) | Compares *countable* computable functions against an *atomless* prior on uncountable $C([0,1], \mathbb{R})$ | Replace uncountability with finite **Shannon circuit counting** (`shannon_fraction` in [PnpProof/Counting.lean](PnpProof/Counting.lean)) + **finite query complexity** (W1, W2) |
| **T4 OPEN:** §7 $L^2$-vs.-$L^\infty$ polynomial approximation gap | `realistic_version` (OPEN) in [PnpProof/Main.lean](PnpProof/Main.lean) | Continuous polynomials are uniformly dense in $C([0,1])$ (Stone–Weierstrass) unless degree/runtime is bounded | Bound Walsh degree $d < M$ or circuit size $s$: `pointInd_sq_expect` gives $L^2$ error $2^{-M}$ vs. $L^\infty$ error $1$ (W3) |
| **Abstract `ComplexityModel` (Deviation 8):** no concrete `InP` | `evaln_comp_some`, `ComplexityModel` in [PnpProof/NPComplete.lean](PnpProof/NPComplete.lean) | `Nat.Partrec.Code.evaln_bound` requires fuel $> x$ rather than runtime $\le \mathrm{poly}(\log_2 x)$ | Instantiate `ComplexityModel` concretely with gate-count `Circuit` and explicit `O(m^3)` rational `decideGram` / finite TM step bounds (W1) |
| **Implicit oracle in verifier:** `glo, ghi` passed as inputs | `verifyBits` in [PnpProof/Main.lean](PnpProof/Main.lean), `verify_circuit_cheap` in [PnpProof/Comparator.lean](PnpProof/Comparator.lean) | Passing precomputed CDF bounds `glo, ghi` gives the verifier oracle access to $G$ for free | Make oracle access *explicit* in W2 (`DecisionTree`), separating $1$-query verification from $\Omega(N)$ search, while distinguishing oracle vs. non-oracle W5 |
| **Non-separable $L^\infty$ & singular priors** | `linf_not_separable`, `atomless_mutuallySingular_atomic` ([PnpProof/IMPLEMENTED.md](PnpProof/IMPLEMENTED.md)) | Requires infinite-dimensional spaces and continuous Lebesgue measure | On `BitCube M`, $L^2$ and $L^\infty$ are norm-equivalent up to $\sqrt{2^M}$; qualitative singularity becomes an explicit $2^M$ quantitative ratio (W3) |
| **Noncomputable truth geometry & skeleton** | `okOf` in [PnpProof/GeometricTruth.lean](PnpProof/GeometricTruth.lean); `ratStepFun` in [PnpProof/Skeleton.lean](PnpProof/Skeleton.lean) | Encodes unbounded $\Pi^0_2$ via `Classical.choice` (`atr₀` comprehension) and `Lp` quotients | Replace with computable bounded `boundedPi02 M B p` and rational vectors in `Fin (2*M) → ℚ` (`+1` tent sector) (W4) |
| **ZFC-strength verification dependency** | Lean 4 `Prop`/`Type u` + `Classical.choice` across `PnpProof/` | Relies on Mathlib measure theory, $\mathbb{R}$, and ZFC-strength type universes | Keep Phases 1–4 purely constructive over `ℕ`/`ℚ` (zero `Classical.choice`), enabling direct export to `australVM` / Why3 / DeltaNet / `decideGram` (§5) |

---

## 2. How Complexity Depends on the Horizon $M$ (Instead of an Asymptotic Limit)

Rather than taking $n \to \infty$ inside an unspecified asymptotic limit—the exact ambiguity criticized in [book.tex](book.tex) lines 8739–8751, where an $O(2^n)$ problem and a linear-time problem with huge constant factors cannot be distinguished at finite input sizes—complexity in $\mathrm{U\text{-}SMK}_{2M}$ is an explicit function of the integer horizon $M$ (and error/noise tolerance $\varepsilon, \beta$).

### 2.1 Two Natural Horizon Couplings

Depending on whether $M$ indexes **input bits** or **Hilbert/Krylov states**, two clean couplings relate $M$ to Boolean problems:

1. **Regime A — Bit-Cube / Degree Horizon ($n = M$):**
   - Inputs live on `BitCube M = Fin M → Bool` (cardinality $2^M$, Walsh basis size `card_walsh_basis` $= 2^M$).
   - The underlying $\pm 1$-commutator mirrored-tent algebra lives on `Fin (2*M) → ℚ` (dimension $2M$), while the degree-$d$ symmetric/Hermitian Gram certificates (`decideGram`) scale as $O(m^3)$ on Krylov order $m \le M$ inside the physical $+1$ sector ($0 \le k < M$).
2. **Regime B — State-Table / Search-Space Horizon ($N = 2^n \le M$, so $n = \lfloor \log_2 M \rfloor$):**
   - The physical $+1$ sector $\{0, \dots, M - 1\}$ embeds the full $N$-state oracle truth table or assignment space, while mirror closure modes $\{M, \dots, 2M - 1\}$ fold back via $[a_M, a_M^\dagger] = -1$ and contract as $(1 + M\gamma)^{-1}$ (`tentShiftInvert_mirror_bound` in [BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean)).

### 2.2 Horizon-Indexed Complexity Classes

Every complexity class is a computable predicate parameterized explicitly by $M$ (plus explicit resource budgets):

- **$\mathrm{Circ}(n, s)$:** $n$-bit Boolean functions computed by an explicit acyclic gate circuit of size $\le s$ (reusing `Circuit` / `computableBySize` from [PnpProof/Counting.lean](PnpProof/Counting.lean)).
- **$\mathrm{NPCirc}(n, w, s_v)$:** $n$-bit languages $L(x) \iff \exists y \in \{0,1\}^w,\ V(x, y) = 1$ with $V \in \mathrm{Circ}(n + w, s_v)$.
- **$\mathrm{DetQuery}(N, q)$ / $\mathrm{RandQuery}(N, q, \delta)$ / $\mathrm{NPQuery}(N, q_v)$:** oracle properties over `Fin N → Bool` decidable in $\le q$ adaptive queries (with error $\le \delta$) vs. verifiable in $\le q_v$ queries given an index witness $i \in \mathrm{Fin}\,N$.
- **$\mathrm{Walsh}_{L^2}(M, d, \varepsilon)$ / $\mathrm{Walsh}_{L^\infty}(M, d, \varepsilon)$:** functions $f : \mathrm{BitCube}\,M \to \mathbb{Q}$ approximated within $L^2$ error $\le \varepsilon$ (under `cubeExpect M`) or $L^\infty$ error $\le \varepsilon$ by a multilinear Walsh polynomial of degree $\le d$.
- **$\mathrm{MehlerVis}(M, \beta, \varepsilon)$:** observables surviving the discrete Mehler channel $T_{1-\beta}$ ([BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean](BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean)) above statistical resolution $\varepsilon$ (`discreteMehler_walsh` gives $(1 - \beta)^{|S|} \ge \varepsilon$).
- **$\mathrm{USIRK}(M, m, \tau)$:** rational shift-invert Krylov computations of order $m \le M$ inside the $+1$ sector with rational Schur-complement certification `decideGram G R = true` in $O(m^3)$ operations ([BookProof/Ultrafinitism/ChapterGramPolyDecision.lean](BookProof/Ultrafinitism/ChapterGramPolyDecision.lean), `ChapterUltrafinitistSirk.lean`).

### 2.3 The Horizon Phase Diagram ($M$-Dependence)

Instead of a single binary asymptotic statement, finite complexity passes through **four mathematically sharp, provable zones** as $M$ varies:

```text
  Resource / Complexity
        ^
   2^M  | . . . . . . . . . . . . . /  Lookup-table ceiling C·M·2^M
        |                         /
        |                       /    Zone 2: Exponential Separation Window
        |                     /      c·M^k << 2^M / (4M)  (Shannon: <= 2^{-2^M/4})
        |         crossover /        Mehler damps degree > d_0(β,ε)
        |           n_0   /
  c·M^k | - - - - - - - X - - - - - - - - - - - - - - - - - - - - - - - - - -
        |  Zone 1 & 3 / |            |                               |
        |  2^M < cM^k/  |            |                               |
        +-----------/---+------------+-------------------------------+-------> M
        0           n_0(c,k)     M_Parikh(β,ε)                    M_max
                    (Crossover)  (Proof/Noise Horizon)            (Physical Ceiling)
```

1. **Zone 1 — Small-Horizon Lookup Collapse ($s \ge C \cdot n \cdot 2^n$ or $d \ge M$):**
   Every function on `BitCube n` has a disjunctive normal form / Shannon table circuit of size $O(n \cdot 2^n)$ and an exact Walsh expansion of degree $\le M$ (`walsh_expansion`). Below small $n$ (relative to budget $s$), **finite $P_M = NP_M$ holds constructively**.
2. **Zone 2 — Polynomial-vs.-Exponential Crossover Window ($n_0(c, k) \le n \le M_{\mathrm{Parikh}}$):**
   For any concrete polynomial resource bound $s(n) = c \cdot n^k$, there is an explicit computable crossover $n_0(c, k)$ beyond which $c \cdot n^k \le 2^n / (4n)$ and `shannon_fraction` forces the computable fraction of functions below $2^{-2^n/4}$. Simultaneously, Mehler noise $\beta \in (0,1)$ dissolves correlations of degree $d > \lceil \ln(1/\varepsilon)/\beta \rceil$ (`sorites_consistency_theorem`), separating low-degree tractable observables from high-degree / rare-witness frontiers (`pointInd_sq_expect`, `parity_low_degree_l2_error`).
3. **Zone 3 — Ultrafinitist Regime Reversal ($n_0(c, k) > M_{\max}$):**
   In an ultrafinitist universe bounded by ceiling $M_{\max}$ (e.g. $M_{\max} = 2^{80}$ or hardware gate ceiling), any "polynomial" bound with huge exponent or coefficient satisfying $c \cdot M_{\max}^k > 2^{M_{\max}}$ **never crosses over** below $M_{\max}$. Thus $O(2^n)$ is strictly smaller than $c \cdot n^k$ across the entire physically realizable domain—making precise the observation in [book.tex](book.tex) lines 8740–8751.
4. **Zone 4 — Parikh Proof-Chain & Noise Ceiling ($L \cdot \beta \ge \varepsilon$):**
   By `parikh_proof_chain_drift` ([BookProof/Ultrafinitism/ChapterMehlerFeasibility.lean](BookProof/Ultrafinitism/ChapterMehlerFeasibility.lean)), any verification or solver chain of $L$ approximate steps with per-step drift $\le \beta$ accumulates truth drift up to $L \cdot \beta \cdot \|v\|^2$. This imposes an *upper* soundness horizon $M_{\mathrm{Parikh}}(\beta, \varepsilon) \approx \varepsilon / \beta$ beyond which classical unbounded induction and arbitrary-length verifiers lose meaning.

---

## 3. Modular Formalization Architecture (Five Provable Workstreams)

All new Lean modules live under `BookProof/Ultrafinitism/` as pure `ℕ`/`ℚ` developments (preserving `PnpProof/` untouched as a one-way leaf per `PLAN_LEAN_SPECIALIST_COHERENT.md` and keeping `BookProofUltrafinitism` independent of `MeasureTheory` / `ℝ` in its core).

### Workstream 1: Horizon Phase Diagram & Faithful Concrete `ComplexityModel`
- **Target module:** `BookProof/Ultrafinitism/ChapterHorizonPhaseDiagram.lean`
- **Dependencies:** `Mathlib.Tactic`, `Init` only (or copying/re-exporting the pure-`ℕ` `Gate`/`Circuit` definitions from [PnpProof/Counting.lean](PnpProof/Counting.lean) *without* importing `binDigit`/`null_computable_digits`, so `MeasureTheory` never enters the import cone!).
- **Key definitions & theorems to prove:**
  - `UltraGate`, `UltraCircuit`, `UltraCircuit.eval`, `ultraComputableBySize` (pure `ℕ` / `Bool`, zero `Classical.choice`).
  - `all_bool_in_circ_exp`: explicit lookup-table construction showing every `(Fin n → Bool) → Bool` lies in `ultraComputableBySize n (C * n * 2^n)` (**Zone 1** finite collapse: `finite_P_eq_NP_at_exp_budget`).
  - `exists_poly_exp_crossover (c k : ℕ)`: explicit computable threshold $n_0(c, k)$ such that $\forall n \ge n_0(c, k),\ c \cdot n^k + 1 \le 2^n / (4n)$.
  - `shannon_fraction_beyond_crossover`: for $n \ge n_0(c, k)$, the fraction of $n$-bit functions in `ultraComputableBySize n (c * n^k)` is $\le 2^{-2^n/4}$ (**Zone 2**).
  - `poly_exceeds_exp_below_ceiling`: for any fixed horizon $M_{\max} \ge 1$, explicit $(c, k)$ such that $\forall n \le M_{\max},\ 2^n \le c \cdot n^k$ (**Zone 3** ultrafinitist reversal).
  - `FiniteCircModel`: concrete, faithful instantiation of a bounded-fan-in circuit/program reduction model fixing Deviation 8 (`evaln` fuel bug in [PnpProof/NPComplete.lean](PnpProof/NPComplete.lean)), proving `finite_circ_closed_under_reductions` and `finite_npc_lower_bound`: if *any* finite language inside budget $s_2$ requires circuit size $> s_1$ and reduces to $C$ via size $r$, then $C$ cannot be computed by any circuit of size $\le s_1 - r$.

### Workstream 2: Unconditional Finite-Horizon Query / Oracle Separation ($P_M^O \neq NP_M^O$)
- **Target module:** `BookProof/Ultrafinitism/ChapterUltraQuerySeparation.lean`
- **Purpose:** Provides the mathematically airtight, non-vacuous finite counterpart of [book.tex](book.tex) §§3–6, explicitly factoring out the oracle access that was implicit in `verifyBits` (`glo, ghi` in [PnpProof/Main.lean](PnpProof/Main.lean)).
- **Key definitions & theorems to prove:**
  - `QueryTree (N : ℕ)`: inductive binary decision tree querying `O : Fin N → Bool` (query cost = tree depth `QueryTree.depth`).
  - `det_query_or_lower_bound (N q : ℕ) (hq : q < N)`: adversary theorem—no depth-$q$ `QueryTree` computes `∃ i, O i = true` for all `O : Fin N → Bool`.
  - `rand_query_unique_sat_bound (N q : ℕ)`: over the uniform finite space of $N$ single-witness ("Unique-SAT") oracles `{O_a}`, any depth-$q$ deterministic tree succeeds on at most $q + 1$ of the $N$ oracles (hence randomized expected success probability $\le (q + 1) / N \in \mathbb{Q}$ over any finite coin space `BitCube R`).
  - `verify_oracle_one_query_comparator`: given witness `i : Fin N` (width $\lceil \log_2 N \rceil$ bits) and interval bounds, an explicit `QueryTree` + $O(\log N)$-gate comparator circuit (adapted constructively from [PnpProof/Comparator.lean](PnpProof/Comparator.lean)) verifies membership in **$1$ oracle query and $\le 50 \log_2 N + 50$ gates**.
  - `ultra_oracle_P_ne_NP`: combines the upper bound ($1$ query, $O(\log N)$ gates to verify) with the lower bound ($N$ queries to decide, $\ge \lceil (1 - \varepsilon) N \rceil$ randomized queries for success probability $1 - \varepsilon$).
  - **Quantum / U-SIRK comparison hook (stretch W2.5):** connect `OR_M` on `BitCube M` to exact Walsh degree $M$ (`or_exact_walsh_degree_eq_M`) and compare classical $\Omega(M)$ query depth vs. the quadratic $\Omega(\sqrt{N})$ degree lower bound / [BookProof/PauliGrover/ChapterPauliGrover.lean](BookProof/PauliGrover/ChapterPauliGrover.lean) swap-rotation amplitude amplification on $0 \le k < M$.

### Workstream 3: Quantitative $L^2$ vs. $L^\infty$ & Mehler Separations (Resolving OPEN T4 and §9 AI Safety)
- **Target module:** `BookProof/Ultrafinitism/ChapterUltraL2VsLinf.lean`
- **Dependencies:** [BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean](BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean); pure-`ℚ` rational Mehler lemmas (avoiding `ℝ` from [BookProof/Ultrafinitism/ChapterMehlerFeasibility.lean](BookProof/Ultrafinitism/ChapterMehlerFeasibility.lean) by adding a pure-`ℚ` `one_sub_pow_le_inv_rat` helper).
- **Key definitions & theorems to prove:**
  - `l2ErrSq (M : ℕ) (f g : BitCube M → ℚ) : ℚ := cubeExpect M (fun x => (f x - g x) ^ 2)`.
  - `linfErr (M : ℕ) (f g : BitCube M → ℚ) : ℚ` (computable `Finset.univ.sup'` over `BitCube M`).
  - `pointInd_l2_small_linf_large`: for `pointInd a` (`Unique-SAT` witness indicator on `BitCube M`), `l2ErrSq M (pointInd a) (fun _ => 0) = 1 / 2^M` while `linfErr M (pointInd a) (fun _ => 0) = 1`, yielding an exact quantitative ratio $2^M$ (finite counterpart of `linf_not_separable`). Moreover, *any* polynomial $p$ of degree $\le d < M$ satisfies `2 ^ (-M : ℤ) ≤ l2ErrSq` or fails `linfErr` unless it violates `pointInd_walshCoeff` on $2^M$ basis vectors.
  - `parity_l2_and_linf_lower_bound`: using `parity_low_degree_l2_error`, every degree-$< M$ Walsh polynomial $p$ incurs `1 ≤ l2ErrSq M (parity M) p` and `1 ≤ linfErr M (parity M) p`.
  - `mehler_visibility_horizon`: for rational noise $\beta \in \mathbb{Q} \cap (0,1)$ and threshold $\varepsilon > 0$, any observable supported on degrees $\ge d_0(\beta, \varepsilon)$ has attenuated $L^2$ norm $\|T_{1-\beta} f\|_{L^2}^2 < \varepsilon$.
  - `ml_safety_distance_vs_measure_gap`: formalizes the AI safety thesis of [book.tex](book.tex) §9 (lines 9113–9120) directly without uncountable spaces: small average $L^2$ loss ($\le 2^{-M}$) against safe outputs never bounds worst-case catastrophic failure ($L^\infty$ error $= 1$) on exponentially rare triggers.

### Workstream 4: Constructive Bounded Geometric Truth in $\mathbb{Q}^{2M}$
- **Target module:** `BookProof/Ultrafinitism/ChapterUltraGeometricTruth.lean`
- **Dependencies:** [BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean), [BookProof/Ultrafinitism/ChapterGramPolyDecision.lean](BookProof/Ultrafinitism/ChapterGramPolyDecision.lean).
- **Purpose:** Replaces [PnpProof/GeometricTruth.lean](PnpProof/GeometricTruth.lean) (`okOf`, `Classical.choice`, infinite $\ell^2$) and [PnpProof/Skeleton.lean](PnpProof/Skeleton.lean) (`Lp` quotient) with a strictly constructive rational model inside the physical $+1$ sector $0 \le k < M$ of `Fin (2*M) → ℚ`.
- **Key definitions & theorems to prove:**
  - `BoundedPi02 (M B : ℕ) (p : Fin M → Fin B → Bool) : Prop := ∀ x : Fin M, ∃ y : Fin B, p x y = true` (computably decidable!).
  - `okOfFin (M B : ℕ) (p : Fin M → Fin B → Bool) : Fin M → Bool` (completely computable Boolean search up to $B$, zero `Classical.choice`).
  - `psiOfFin (M : ℕ) (g : Fin M → Bool) : Fin (2 * M) → ℚ`: places `(if g k then 1 else 0) / (k + 1)` on physical $+1$ modes `k < M` and `0` on mirror closure modes `M ≤ k < 2*M`.
  - `tentDot_psiOfFin_sub_eq_zero_iff`: proves `tentDot (psiOfFin M (okOfFin M B p) - psiTrueFin M) (...) = 0 ↔ BoundedPi02 M B p`, using `tentDot_self_eq_zero_iff`.
  - `psiOfFin_horizon_coherent`: enlarging horizon $M_1 \le M_2$ via `tentEmbedHorizon` preserves exact inner products (`tentDot_tentEmbedHorizon`).
  - `psiOfFin_decideGram_cert`: links the truth residual to a $2 \times 2$ rational Gram matrix certified in $O(1)$ steps by `decideGram`.
  - **Honesty Theorem (`geometric_restatement_not_decision`):** explicitly notes in both docstring and statement that evaluating `okOfFin M B p` takes $O(M \cdot B)$ steps—when $M, B$ encode circuits/witnesses of size $2^n$, the geometric vector stores the bounded search result and does *not* decide SAT in polynomial time.

### Workstream 5: Explicit Non-Oracle Separations (Immediate Core + Classical-Barrier Stretch)
- **Target module:** `BookProof/Ultrafinitism/ChapterUltraExplicitLowerBounds.lean`
- **Immediate Deliverable (Phase 4 — purely constructive):**
  - `parity_in_linear_circ`: explicit $O(M)$-gate circuit for `parity M` (`3 * M` gates).
  - `parity_not_in_low_deg_walsh`: combines `parity_low_degree_l2_error` with `parity_in_linear_circ` to separate linear-size circuits from degree-$< M$ rational Walsh polynomials (demonstrating cleanly why rational polynomial degree $\neq$ circuit complexity).
  - `or_witness_cheap_walsh_full`: `OR_M` has a $1$-step NP witness check (`BitCube M` witness $x$, check $x_i = \mathrm{true}$), yet its exact real/rational polynomial representation requires full degree $M$.
- **Research Stretch (Phase 5 — optional, strictly gated behind classical barriers):**
  - Formalize the finite Razborov–Smolensky theorem ($\mathrm{PARITY}_M \notin \mathrm{AC}^0$ for explicit constant depth $d$, finite ceiling $M$): approximate $\mathrm{AC}^0$ gates over $\mathbb{F}_3$ by degree-$O((\log M)^{d})$ polynomials, yielding an unconditional **non-oracle** explicit lower bound cleanly inside `ℕ`/`ℚ`/`ZMod 3` with zero continuum machinery.

---

## 4. Relationship to Clay `P ≠ NP` and the Explicitness Barrier

Through `tentEmbedHorizon` and [BookProof/Ultrafinitism/ChapterKoppermanBridge.lean](BookProof/Ultrafinitism/ChapterKoppermanBridge.lean), increasing horizons $M_1 \le M_2 \le \dots$ recover the classical separable substrate (`PhysMehler.Substrate`) and $\Pi^0_2$ arithmetic invariance (`standard_pi02_truth_invariant`). However, moving from `PnpProof/` to $\mathrm{U\text{-}SMK}_{2M}$ clarifies *exactly* what stands between this program and the classical Clay theorem:

1. **In `PnpProof/`**, the barrier was **T5 (`model_vs_clay_disjointness`)**: the continuum prior forced the hard function to be non-computable, leaving the Clay arena altogether.
2. **In $\mathrm{U\text{-}SMK}_{2M}$**, every finite function is computable, so T5 disappears—and the barrier becomes **explicitness**:
   - Workstream W1 (`shannon_fraction_beyond_crossover`) proves that **almost all** $n$-bit functions are exponentially hard beyond $n_0(c, k)$, without guaranteeing any of them has a $\mathrm{poly}(n)$-size NP verifier.
   - Workstream W2 (`ultra_oracle_P_ne_NP`) proves $1$-query NP verification vs. $\Omega(N)$ deterministic/randomized search **relative to an oracle**.
   - Bridging W1 + W2 to an unconditional non-oracle explicit lower bound for general `Circuit` (beyond bounded-depth $\mathrm{AC}^0$ in W5 or monotone circuits) is precisely the classical explicitness / Razborov–Rudich natural-proofs barrier.

For Physics, Cryptography, Statistics, and AI alignment, however, the $M$-dependent framework delivers what asymptotic `P ≠ NP` alone cannot: **exact, quantitative crossover horizons $n_0(c, k)$, Mehler noise thresholds $d_0(\beta, \varepsilon)$, and computable $L^2$-vs.-$L^\infty$ safety bounds** anchored to real computational budgets.

---

## 5. Beyond Lean/ZFC: Ultrafinitist Reimplementation & Certification Path

Consistent with the foundational discussion in [Book/UltrafinitistSMK.lean](Book/UltrafinitistSMK.lean):

- Lean 4's kernel and standard library rely on ZFC-strength foundations (type universes + `Classical.choice`). Therefore, proving Phases 1–4 inside `BookProof/Ultrafinitism/` serves as an **engineering cross-check and specification prototype**, *not* the final ultrafinitist certificate.
- To make direct external reimplementation straightforward, **Phases 1–4 must enforce a stricter axiom budget than general `BookProof`**:
  1. **Zero `Classical.choice`**, zero `ℝ`, zero `MeasureTheory` across `ChapterHorizonPhaseDiagram`, `ChapterUltraQuerySeparation`, `ChapterUltraL2VsLinf`, `ChapterUltraGeometricTruth`, and `ChapterUltraExplicitLowerBounds` (permitted `#print axioms` footprint: at most `[propext, Quot.sound]`, and empty `[]` for pure `ℕ`/`Bool` combinatorial theorems like `finite_npc_lower_bound` and `det_query_or_lower_bound`).
  2. Every witness (`exists_poly_exp_crossover`, `verify_oracle_one_query_comparator`, `okOfFin`, `decideGram` witnesses) must be a **total computable function** reducible by `decide` / `#eval` on concrete horizons $M$.
- Once checked in Lean, the exact rational arithmetic kernels (`UltraCircuit.eval`, `QueryTree`, `cubeExpect`, `decideGram`, `okOfFin`) can be extracted/reimplemented directly into the `australVM` + Why3/DeltaNet verified pipeline (`../unfer/PLAN_ULTRAFINITIST_LIQUID_COMPILER.md`) and executed as self-contained bounded hardware-certified artifacts without ZFC.

---

## 6. Phased Implementation Plan & Verification Gates

| Phase | Deliverable | Key Theorems / Outcomes | Verification Gate |
| :--- | :--- | :--- | :--- |
| **Phase 1 (W1)** | `ChapterHorizonPhaseDiagram.lean` | `all_bool_in_circ_exp`, `exists_poly_exp_crossover`, `shannon_fraction_beyond_crossover`, `poly_exceeds_exp_below_ceiling`, `FiniteCircModel` | `lake build` + `#print axioms` (zero `Classical.choice`) + `scripts/import_components.py BookProof --check` |
| **Phase 2 (W2)** | `ChapterUltraQuerySeparation.lean` | `det_query_or_lower_bound`, `rand_query_unique_sat_bound`, `verify_oracle_one_query_comparator`, `ultra_oracle_P_ne_NP` | Same + `#eval` smoke check on $N = 8, 16$ |
| **Phase 3 (W3 & W4)** | `ChapterUltraL2VsLinf.lean`, `ChapterUltraGeometricTruth.lean` | `pointInd_l2_small_linf_large`, `parity_l2_and_linf_lower_bound`, `mehler_visibility_horizon`, `tentDot_psiOfFin_sub_eq_zero_iff`, `psiOfFin_decideGram_cert` | Same + zero `ℝ`/`Classical.choice` check + `decideGram` witness test |
| **Phase 4 (W5 + Book)** | `ChapterUltraExplicitLowerBounds.lean` + new subsection in [Book/UltrafinitistSMK.lean](Book/UltrafinitistSMK.lean) | Explicit `parity_in_linear_circ` vs. `parity_not_in_low_deg_walsh`, updated `# Polynomial Approximation and the P versus NP Problem` & `#check` blocks | `./patches/build-book.sh && ./patches/check-katex.sh` + `nix-shell -p python3 --run "python3 scripts/check-links"` |
| **Phase 5 (Stretch & Port)** | Optional $\mathrm{AC}^0$ / Razborov–Smolensky + Grover $\Omega(\sqrt{N})$ degree bound; external reimplementation | Explicit `PARITY_M ∉ AC⁰(d)` in finite $\mathbb{F}_3$; port pure `ℕ`/`ℚ` decision checkers outside Lean/ZFC | Same Lean gates + external `australVM`/DeltaNet extraction checks |

### Stop-and-Report / Hygiene Rules During Execution
- **Preserve component independence:** Never import `BookProof.Toolbox.PhysMehler` or `Mathlib.MeasureTheory` into Phases 1–4 modules so `BookProofUltrafinitism` stays strictly independent of continuous/real measure theory (`scripts/import_components.py BookProof --check`).
- **One-way `PnpProof/` boundary:** Do *not* import from `PnpProof.*` inside `BookProof.*`; keep `PnpProof/` frozen as a leaf (reuse/adapt its finite combinatorics cleanly inside `BookProof/Ultrafinitism/`).
- **Register every new module** in [BookProof.lean](BookProof.lean) and [lakefile.toml](lakefile.toml) (`BookProofUltrafinitism`) only after standalone `lake build` and `#print axioms` pass `sorry`-free and `Classical.choice`-free.
