import Mathlib
import BookProof.BalabanRG.MultiscaleSpace
import BookProof.BalabanRG.BlockOperator

/-!
# Convergence of the effective actions `Ψ_N`

Plan: `cftproof.md`, Phase 2.3 — "Use Balaban's polymer bound `‖Ψ_{N+1} − Ψ_N‖ ≤ C L^{−εN}` …
Show `psiSeq_cauchy`, `psiSeq_has_limit`".

## Contents

* `summable_of_increment_bound` — a geometric bound on the increments makes the telescoping
  series summable (the estimate Phase 2.3 uses);
* `psiSeq_has_limit` — the limit exists, explicitly `Ψ_∞ = Ψ_0 + Σ_n (Ψ_{n+1} − Ψ_n)`;
* `psiSeq_cauchy` — consequently the sequence is Cauchy (redundant mathematically, but it is
  the shape the plan's Phase 2 estimate is stated in, and the shape Phase 3 consumes);
* `balaban_rg_convergence` — the assembled statement: the sequence of effective actions
  converges, with the plan's `C · r^N` decay as the hypothesis;
* `C6Certificate` (+ `summable_increments`, `has_limit`, `cauchy`) — the `cftproof.md` C6
  scale-by-scale split named as data: a summable physical envelope and summable solver
  remainder dominate the increments, and any complete normed space gets a limit;
  `c6Certificate_of_geometric` instantiates it from a geometric physical envelope and
  `balaban_rg_convergence_of_c6` is the `FTotal` Phase-2 limit through it;
* `polymer_bound_envelope`, `c6Certificate_of_polymer`,
  `balaban_rg_convergence_of_polymer` — Balaban's polymer bound `‖Ψ_{N+1} − Ψ_N‖ ≤ C r^N`
  *is* the interactive physical envelope: it makes `C r^q` summable (sum `C/(1-r)`), yields a
  `C6Certificate` with zero solver remainder, and gives the telescoping limit.

The analytic input (Balaban's polymer bound) is a *hypothesis*: it is a hard estimate about the
block-spin effective action, not a consequence of the bookkeeping proved in
`MultiscaleSpace`/`BlockOperator`.  What is proved is that the input is *sufficient* and that
the limit exists in the complete space `F_total`.

## Boundary

Phase 2.4 also claims a non-perturbative bound and renormalon cancellation with the explicit
constants of Balaban's papers; nothing of that is claimed here.  The `L^{−εN}` form of the
decay is carried as the abstract `r^N` with `r = L^{−ε} < 1` (the passage `r = L^{−ε}` is a
rewriting of the exponent, not a mathematical step).
-/

namespace BookProof.BalabanRG

open Filter
open scoped Topology BigOperators

noncomputable section

/-- A geometric bound on the increments of a sequence in a normed group makes the telescoping
series of increments summable. -/
theorem summable_of_increment_bound (u : ℕ → FTotal) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (h : ∀ n : ℕ, ‖u (n + 1) - u n‖ ≤ C * r ^ n) :
    Summable fun n : ℕ => u (n + 1) - u n := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => C * r ^ n) ?_ ?_
  · exact (summable_geometric_of_lt_one hr0 hr1).mul_left C
  · intro n
    exact h n

/-- **The limit of a scale sequence** (plan Phase 2.3 `psiSeq_has_limit`): if the increments
are summable, `Ψ_N` converges, with limit `Ψ_0 + Σ_n (Ψ_{n+1} − Ψ_n)`.  Stated for any
complete normed additive group, so the `C6` certificate below applies to `FTotal` and to
scalar data alike. -/
theorem psiSeq_has_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (u : ℕ → E)
    (h : Summable fun n : ℕ => u (n + 1) - u n) :
    ∃ uLim : E, Tendsto u atTop (𝓝 uLim) := by
  refine ⟨u 0 + tsum (fun n : ℕ => u (n + 1) - u n), ?_⟩
  have htel : ∀ N : ℕ,
      u N = u 0 + Finset.sum (Finset.range N) (fun n : ℕ => u (n + 1) - u n) := by
    intro N
    rw [Finset.sum_range_sub (fun n : ℕ => u n) N]
    abel
  have hsum : Tendsto
      (fun N : ℕ => Finset.sum (Finset.range N) (fun n : ℕ => u (n + 1) - u n)) atTop
      (𝓝 (tsum fun n : ℕ => u (n + 1) - u n)) := h.hasSum.tendsto_sum_nat
  have hshift := hsum.const_add (u 0)
  have hfun : (fun N : ℕ =>
      u 0 + Finset.sum (Finset.range N) (fun n : ℕ => u (n + 1) - u n)) = u := by
    funext N
    exact (htel N).symm
  rwa [hfun] at hshift

/-- Weaker form: the sequence is Cauchy (plan Phase 2.3 `psiSeq_cauchy`). -/
theorem psiSeq_cauchy {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (u : ℕ → E)
    (h : Summable fun n : ℕ => u (n + 1) - u n) : CauchySeq u := by
  obtain ⟨uLim, hu⟩ := psiSeq_has_limit u h
  exact hu.cauchySeq

/-- **Balaban's RG convergence** (plan Phase 2.3 `balaban_rg_convergence`): the effective
actions `Ψ_N = Q_{N−1} ⋯ Q_0 Ψ_0` converge whenever the increments obey the geometric
polymer bound. -/
theorem balaban_rg_convergence (Q : ∀ k : ℕ, Sector k →L[ℝ] Sector (k + 1))
    (hQ : ∀ k, ‖Q k‖ ≤ 1) (ψ0 : FTotal) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdecay : ∀ N : ℕ, ‖psiSeq Q hQ ψ0 (N + 1) - psiSeq Q hQ ψ0 N‖ ≤ C * r ^ N) :
    ∃ psiLim : FTotal, Tendsto (psiSeq Q hQ ψ0) atTop (𝓝 psiLim) :=
  psiSeq_has_limit _ (summable_of_increment_bound _ C r hC hr0 hr1 hdecay)

/-- The Cauchy form of the same statement. -/
theorem balaban_rg_cauchy (Q : ∀ k : ℕ, Sector k →L[ℝ] Sector (k + 1))
    (hQ : ∀ k, ‖Q k‖ ≤ 1) (ψ0 : FTotal) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdecay : ∀ N : ℕ, ‖psiSeq Q hQ ψ0 (N + 1) - psiSeq Q hQ ψ0 N‖ ≤ C * r ^ N) :
    CauchySeq (psiSeq Q hQ ψ0) :=
  psiSeq_cauchy _ (summable_of_increment_bound _ C r hC hr0 hr1 hdecay)

/-! ## The increment estimate for the *concrete* `Q_k` (open item 5 of the plan)

`balaban_rg_convergence` consumes `hdecay : ∀ N, ‖Ψ_{N+1} − Ψ_N‖ ≤ C · r^N`.  The plan asks for
that estimate for the block averaging of `BlockOperator.lean`, and it can be supplied — but for
a reason worth stating plainly, because it is a fact about the *model* and not a proof of
Balaban's polymer bound.

The modelled `Q_k` is `blockConst.starProjection` at every scale: the same orthogonal
projection, hence idempotent (`blockAveraging_idempotent`).  The recursion `Ψ_{N+1} = Q_N Ψ_N`
therefore acts *componentwise at each scale* as `(Q_k)^N`, which is `Q_k` for every `N ≥ 1`.
So `Ψ_N` is constant from `N = 1` on: the whole increment is the single first step, and the
geometric bound holds with `C = ‖ψ₀ − Q ψ₀‖` and any `r < 1` — the terms with `N ≥ 1` being
zero.  Convergence of `Ψ_N` is consequently unconditional in this model.

**What this does and does not say.**  It closes the *bookkeeping* half of the item: the
hypothesis `balaban_rg_convergence` consumes is satisfiable by the concrete `Q_k`, with explicit
constants, so the limit `Ψ_∞` exists as a theorem about `FTotal` rather than as an assumption.
It does **not** prove Balaban's estimate: in Balaban's construction the coarse-graining loses
information at each step (the block lattice genuinely has fewer degrees of freedom than the fine
one), so `Q_k` is *not* idempotent and the increments decay geometrically for analytic reasons —
the polymer bound.  In `MultiscaleSpace` every sector carries the same carrier
`EuclideanSpace ℝ (Fin latticeDim)` by design (see its module docstring), which is exactly what
makes `Q_k` a projection.  The genuinely geometric content of Phase 2.3 therefore remains the
input named in the boundary below; what is added here is that for the operator the corpus
actually defines, the input degenerates to a single-step estimate and nothing more is needed.
-/

variable (Q : ∀ k : ℕ, Sector k →L[ℝ] Sector (k + 1))

/-- With idempotent `Q_k`, the `n`-th iterate at any scale `k` is the single application `Q_k`:
`Ψ_{n+1} k = Q_k (ψ₀ k)` for every `n`. -/
theorem psiSeq_component_eq (hQ : ∀ k, ‖Q k‖ ≤ 1)
    (hQid : ∀ k (x : Sector k), Q k (Q k x) = Q k x) (ψ0 : FTotal) (n k : ℕ) :
    psiSeq Q hQ ψ0 (n + 1) k = Q k (ψ0 k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [psiSeq_succ, rgOnTotal_apply_apply, ih, hQid]

/-- **Idempotence makes the RG iteration stabilise after one step**: `Ψ_{N+2} = Ψ_{N+1}` for
every `N`. -/
theorem psiSeq_succ_eq_of_idempotent (hQ : ∀ k, ‖Q k‖ ≤ 1)
    (hQid : ∀ k (x : Sector k), Q k (Q k x) = Q k x) (ψ0 : FTotal) (n : ℕ) :
    psiSeq Q hQ ψ0 (n + 2) = psiSeq Q hQ ψ0 (n + 1) :=
  FTotal.ext fun k =>
    (psiSeq_component_eq Q hQ hQid ψ0 (n + 1) k).trans (psiSeq_component_eq Q hQ hQid ψ0 n k).symm

/-- **The increment estimate `balaban_rg_convergence` consumes**, for idempotent `Q_k`: every
increment is bounded by `‖ψ₀ − Q ψ₀‖ · r^N`, with the `N = 0` term the whole of it and all the
rest zero. -/
theorem psiSeq_increment_bound_of_idempotent (hQ : ∀ k, ‖Q k‖ ≤ 1)
    (hQid : ∀ k (x : Sector k), Q k (Q k x) = Q k x) (ψ0 : FTotal) {r : ℝ} (hr : 0 ≤ r) :
    ∀ N : ℕ, ‖psiSeq Q hQ ψ0 (N + 1) - psiSeq Q hQ ψ0 N‖
      ≤ ‖ψ0 - rgOnTotal Q hQ ψ0‖ * r ^ N := by
  intro N
  cases N with
  | zero =>
      have h1 : psiSeq Q hQ ψ0 1 = rgOnTotal Q hQ ψ0 := rfl
      simp only [psiSeq_zero, pow_zero, mul_one, h1]
      rw [norm_sub_rev]
  | succ N =>
      rw [psiSeq_succ_eq_of_idempotent Q hQ hQid ψ0 N, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

/-- **Balaban's RG convergence for the concrete block-averaging `Q_k`** (plan Phase 2.3,
open item 5): the increment hypothesis is satisfied by `blockAveraging`, with
`C = ‖ψ₀ − Q ψ₀‖` and `r = 1/2`, so the sequence of effective actions converges in `FTotal`. -/
theorem balaban_rg_convergence_blockAveraging (ψ0 : FTotal) :
    ∃ psiLim : FTotal,
      Tendsto (psiSeq blockAveraging blockAveraging_norm_le ψ0) atTop (𝓝 psiLim) :=
  balaban_rg_convergence blockAveraging blockAveraging_norm_le ψ0
    ‖ψ0 - rgOnTotal blockAveraging blockAveraging_norm_le ψ0‖ (1 / 2 : ℝ)
    (norm_nonneg _) (by norm_num) (by norm_num)
    (psiSeq_increment_bound_of_idempotent blockAveraging blockAveraging_norm_le
      blockAveraging_idempotent ψ0 (by norm_num))

/-! ## The `C6` scale-by-scale Cauchy certificate (`cftproof.md` C3e / C6)

`cftproof.md` C6 asks for a scale-by-scale certificate

```text
|S_{q+1}(F) - S_q(F)| ≤ |Ŝ_{q+1}(F) - Ŝ_q(F)| + ε_{q+1}(F) + ε_q(F)
```

with the solver half summable uniformly (`tent_uSirk_c6_cauchy_increment_bound` gives
`∑ (ε_{q+1} + ε_q) ≤ 1/6` on the `2M` tent space).  The structure below names that
certificate as data and proves that it is exactly what the Phase-2 convergence theorem
consumes: a summable physical envelope (the Riesz–Fischer / Bałaban input, **C3b–C3d**) and
a summable solver remainder give summable increments, hence a limit in a complete space.
-/

/-- The `C6` certificate: a scale sequence `psi` with an absolutely summable physical
envelope `physical` and solver remainder `solver`, dominating the increments by
`‖psi (q+1) - psi q‖ ≤ physical q + solver q` (the norm form of the C6 split). -/
structure C6Certificate (E : Type*) [NormedAddCommGroup E] where
  /-- the scale-indexed partial quantities `S_q` (an effective action or an observable). -/
  psi : ℕ → E
  /-- the physical increment envelope `|Ŝ_{q+1} - Ŝ_q|`. -/
  physical : ℕ → ℝ
  /-- the solver remainder `ε_{q+1} + ε_q`. -/
  solver : ℕ → ℝ
  physical_nonneg : ∀ q, 0 ≤ physical q
  solver_nonneg : ∀ q, 0 ≤ solver q
  /-- the scale-by-scale C6 split. -/
  bound : ∀ q, ‖psi (q + 1) - psi q‖ ≤ physical q + solver q
  /-- the physical half is summable — this is the C3b–C3d input, not a consequence of the
  bookkeeping. -/
  physical_summable : Summable physical
  /-- the solver half is summable (proved for the `2M` tent space in
  `tent_uSirk_c6_cauchy_increment_bound`). -/
  solver_summable : Summable solver

namespace C6Certificate

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A C6 certificate makes the increments absolutely summable. -/
theorem summable_increments (C : C6Certificate E) :
    Summable fun q : ℕ => C.psi (q + 1) - C.psi q := by
  refine Summable.of_norm_bounded (g := fun q => C.physical q + C.solver q)
    (C.physical_summable.add C.solver_summable) ?_
  intro q
  exact C.bound q

/-- A C6 certificate gives a limit of the scale sequence. -/
theorem has_limit (C : C6Certificate E) :
    ∃ psiLim : E, Tendsto C.psi atTop (𝓝 psiLim) :=
  psiSeq_has_limit C.psi C.summable_increments

/-- A C6 certificate makes the scale sequence Cauchy. -/
theorem cauchy (C : C6Certificate E) : CauchySeq C.psi :=
  psiSeq_cauchy C.psi C.summable_increments

end C6Certificate

/-- **A geometric physical envelope instantiates the C6 certificate** (`cftproof.md`
`U-C3`/C6): if the physical increments obey `‖psi (q+1) - psi q‖ ≤ C r^q` with `0 ≤ r < 1`
(the Bałaban polymer shape) and the solver remainder is summable, the certificate exists. -/
def c6Certificate_of_geometric {E : Type*} [NormedAddCommGroup E] (psi : ℕ → E)
    (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hphys : ∀ q, ‖psi (q + 1) - psi q‖ ≤ C * r ^ q)
    (solver : ℕ → ℝ) (hsolver0 : ∀ q, 0 ≤ solver q) (hsolver : Summable solver) :
    C6Certificate E where
  psi := psi
  physical := fun q => C * r ^ q
  solver := solver
  physical_nonneg := fun q => mul_nonneg hC (pow_nonneg hr0 q)
  solver_nonneg := hsolver0
  bound q := by
    have hsum : C * r ^ q ≤ C * r ^ q + solver q := le_add_of_nonneg_right (hsolver0 q)
    exact le_trans (hphys q) hsum
  physical_summable := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  solver_summable := hsolver

/-- **The C6 limit in `FTotal`**: a C6 certificate on the effective actions gives the
Phase-2 limit `Ψ_∞`, with the geometric physical estimate and a summable solver remainder as
the only inputs. -/
theorem balaban_rg_convergence_of_c6 (C : C6Certificate FTotal) :
    ∃ psiLim : FTotal, Tendsto C.psi atTop (𝓝 psiLim) :=
  C.has_limit

/-! ## The interacting physical envelope is the polymer bound

`cftproof.md` C6 splits the increment into a physical part and a solver part, and needs the
physical part summable (**C3b–C3d**).  For the interacting theory that physical part *is*
Balaban's polymer estimate `‖Ψ_{N+1} − Ψ_N‖ ≤ C r^N`: it is the only estimate the corpus has
on the effective actions, and it dominates the increments directly.  The theorems below make
that identification explicit — the polymer bound is consumed as the certificate's physical
envelope with a zero solver remainder, so no separate physical summability hypothesis is left
over. -/

/-- **The polymer bound is the physical increment envelope**: a geometric polymer estimate
`‖Ψ_{N+1} − Ψ_N‖ ≤ C r^N` (with `0 ≤ C`, `0 ≤ r < 1`) makes the envelope `q ↦ C r^q`
nonnegative and summable, with sum `C/(1-r)`, and makes the increments summable. -/
theorem polymer_bound_envelope {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (psi : ℕ → E) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpolymer : ∀ q, ‖psi (q + 1) - psi q‖ ≤ C * r ^ q) :
    (∀ q : ℕ, 0 ≤ C * r ^ q) ∧ Summable (fun q : ℕ => C * r ^ q) ∧
      (∑' q : ℕ, C * r ^ q) = C / (1 - r) ∧
      Summable fun q : ℕ => psi (q + 1) - psi q := by
  have hgeom : Summable fun q : ℕ => C * r ^ q :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have htsum : (∑' q : ℕ, C * r ^ q) = C / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  exact ⟨fun q => mul_nonneg hC (pow_nonneg hr0 q), hgeom, htsum,
    Summable.of_norm_bounded hgeom fun q => hpolymer q⟩

/-- **The C6 certificate of a polymer-bounded scale tower**, with a zero solver remainder: the
physical envelope is Balaban's `C r^q` and nothing else is assumed. -/
def c6Certificate_of_polymer {E : Type*} [NormedAddCommGroup E] (psi : ℕ → E) (C r : ℝ)
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpolymer : ∀ q, ‖psi (q + 1) - psi q‖ ≤ C * r ^ q) : C6Certificate E :=
  c6Certificate_of_geometric psi C r hC hr0 hr1 hpolymer (fun _ => 0) (fun _ => le_refl 0)
    summable_zero

/-- **Phase-2 convergence from the polymer bound, through the C6 certificate**: the
telescoping limit of a polymer-bounded scale tower in any complete normed space, in
particular `FTotal`. -/
theorem balaban_rg_convergence_of_polymer {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (psi : ℕ → E) (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpolymer : ∀ q, ‖psi (q + 1) - psi q‖ ≤ C * r ^ q) :
    ∃ psiLim : E, Tendsto psi atTop (𝓝 psiLim) :=
  (c6Certificate_of_polymer psi C r hC hr0 hr1 hpolymer).has_limit

/-! ## The C6 certificate with explicit CRT finite-precision remainders -/

/-- **The C6 certificate with explicit CRT finite-precision remainders**: separates the physical
increment envelope `physical`, the exact rational `U-SIRK` solver remainder `solver`, and the
arbitrarily large CRT finite-precision quantization remainder `crt`. -/
structure C6CrtCertificate (E : Type*) [NormedAddCommGroup E] where
  /-- the scale-indexed partial quantities `S_q`. -/
  psi : ℕ → E
  /-- the physical increment envelope `|Ŝ_{q+1} - Ŝ_q|`. -/
  physical : ℕ → ℝ
  /-- the exact-rational `U-SIRK` solver remainder `ε_{q+1} + ε_q`. -/
  solver : ℕ → ℝ
  /-- the CRT finite-precision quantization remainder `m_{q+1}/S_{q+1} + m_q/S_q`. -/
  crt : ℕ → ℝ
  physical_nonneg : ∀ q, 0 ≤ physical q
  solver_nonneg : ∀ q, 0 ≤ solver q
  crt_nonneg : ∀ q, 0 ≤ crt q
  /-- the three-term C6 increment split. -/
  bound : ∀ q, ‖psi (q + 1) - psi q‖ ≤ physical q + solver q + crt q
  physical_summable : Summable physical
  solver_summable : Summable solver
  crt_summable : Summable crt

namespace C6CrtCertificate

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Collapse a three-term `C6CrtCertificate` into a `C6Certificate` by bundling solver and CRT
remainders. -/
def toC6Certificate (C : C6CrtCertificate E) : C6Certificate E where
  psi := C.psi
  physical := C.physical
  solver := fun q => C.solver q + C.crt q
  physical_nonneg := C.physical_nonneg
  solver_nonneg q := add_nonneg (C.solver_nonneg q) (C.crt_nonneg q)
  bound q := by
    have hb := C.bound q
    linarith
  physical_summable := C.physical_summable
  solver_summable := C.solver_summable.add C.crt_summable

/-- A `C6CrtCertificate` makes the scale increments absolutely summable. -/
theorem summable_increments (C : C6CrtCertificate E) :
    Summable fun q : ℕ => C.psi (q + 1) - C.psi q :=
  C.toC6Certificate.summable_increments

/-- A `C6CrtCertificate` yields a limit of the scale sequence. -/
theorem has_limit (C : C6CrtCertificate E) :
    ∃ psiLim : E, Tendsto C.psi atTop (𝓝 psiLim) :=
  C.toC6Certificate.has_limit

/-- A `C6CrtCertificate` makes the scale sequence Cauchy. -/
theorem cauchy (C : C6CrtCertificate E) : CauchySeq C.psi :=
  C.toC6Certificate.cauchy

end C6CrtCertificate

/-- **Summability of dyadically scheduled CRT remainders**: if `S q` grows fast enough that
`m q ≤ S q / 4^q` at every scale `q`, then the consecutive CRT error terms `m (q+1)/S (q+1) +
m q/S q` are summable across all scales. -/
theorem dyadic_crt_remainder_summable (m S : ℕ → ℕ) (hS : ∀ q, 0 < S q)
    (hscale : ∀ q, (m q : ℝ) ≤ (S q : ℝ) / (4 : ℝ) ^ q) :
    Summable (fun q : ℕ => (m (q + 1) : ℝ) / (S (q + 1) : ℝ) + (m q : ℝ) / (S q : ℝ)) := by
  have hsingle : Summable (fun q : ℕ => (m q : ℝ) / (S q : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))
    have hSr : (0 : ℝ) < (S q : ℝ) := Nat.cast_pos.mpr (hS q)
    have hdiv : (m q : ℝ) / (S q : ℝ) ≤ ((S q : ℝ) / (4 : ℝ) ^ q) / (S q : ℝ) :=
      div_le_div_of_nonneg_right (hscale q) hSr.le
    have hpow : ((S q : ℝ) / (4 : ℝ) ^ q) / (S q : ℝ) = (1 / 4 : ℝ) ^ q := by
      rw [one_div, inv_pow]
      field_simp [hSr.ne']
    exact hdiv.trans_eq hpow
  exact (hsingle.comp_injective Nat.succ_injective).add hsingle

/-- **Fixed-precision C6 obstruction**: if CRT scale `S` stays fixed while Krylov order
satisfies `1 ≤ m q`, the per-scale CRT rounding remainder `m q / S` is not summable. -/
theorem fixed_crt_scale_not_summable (m : ℕ → ℕ) (hm : ∀ q, 1 ≤ m q)
    {S : ℕ} (hS : 0 < S) :
    ¬ Summable (fun q : ℕ => (m q : ℝ) / (S : ℝ)) := by
  intro hs
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hzero : 0 < 1 / (S : ℝ) := div_pos zero_lt_one hSr
  have ht := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero (1 / (S : ℝ)) hzero
  obtain ⟨N, hN⟩ := ht
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hmN : (1 : ℝ) ≤ (m N : ℝ) := by exact_mod_cast hm N
  have hge : 1 / (S : ℝ) ≤ (m N : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hmN hSr.le
  linarith

end

end BookProof.BalabanRG
