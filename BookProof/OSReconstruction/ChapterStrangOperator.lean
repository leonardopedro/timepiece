import Mathlib
import BookProof.OSReconstruction.ChapterTrotterProduct
import BookProof.OSReconstruction.ChapterTrotterStrong
import BookProof.OSReconstruction.ChapterDuhamelEstimate

/-!
# Chapter StrangOperator — the symmetric Strang step (H2)

`cftproof.md` H2 asks for the symmetric (Strang/midpoint) splitting
`e^{-εa/2} e^{-εb} e^{-εa/2}` in addition to the plain Lie product `e^{-εa} e^{-εb}`.
`ChapterSymmetricTimeStepOrdering` proves that in the Heisenberg model the symmetric step is
*exactly* the exponential of the full generator; `ChapterTrotterProduct` and
`ChapterDuhamelEstimate` give the product formulas with explicit `O(1/N)` rates.  This module
supplies the missing quantitative input for the symmetric ordering: an **operator step
estimate** for `e^{-εa/2} e^{-εb} e^{-εa/2} − e^{-ε(a+b)}`, and the Chernoff instantiation
that turns it into convergence of the sliced symmetric product.

## Contents

* `exp_mul_exp_sub_exp_add_eq` — the **exact** six-term expansion
  `e^P e^Q − e^{P+Q} = PQ + P R_Q + R_P + R_P Q + R_P R_Q − R_{P+Q}`, where
  `R_P = e^P − 1 − P` and `R_{P+Q} = e^{P+Q} − 1 − (P+Q)`.  No scalar coefficients occur, so
  the identity is a pure ring identity and is checked by `noncomm_ring`.
* `norm_exp_mul_exp_sub_exp_add_le` — the resulting estimate
  `‖e^P e^Q − e^{P+Q}‖ ≤ 10 ρ² (1+ρ)² e^{2ρ}` for `‖P‖, ‖Q‖ ≤ ρ`, from the second-order
  remainder `‖e^z − 1 − z‖ ≤ ‖z‖² e^{‖z‖}` of `ChapterTrotterProduct`.
* `strangStepCoefficient` — the explicit constant `K(a, b, T)`.
* `strang_local_le` — **the second-order Strang operator step estimate**:
  `‖e^{-εa/2} e^{-εb} e^{-εa/2} − e^{-ε(a+b)}‖ ≤ K(a,b,T) ε²` for `0 ≤ ε ≤ T`.  The proof
  splits the defect as `Δ(X,Y)e^X + Δ(X+Y,X)` with `X = -(ε/2)a`, `Y = -εb`, and bounds each
  half by `norm_exp_mul_exp_sub_exp_add_le`.
* `norm_exp_sub_quadratic_le` — the third-order exponential remainder
  `‖e^z − 1 − z − ½z²‖ ≤ ‖z‖³ e^{‖z‖}`.
* `exp_mul_exp_sub_exp_add_eq_third` / `norm_exp_mul_exp_sub_exp_add_third_le` — the exact
  expansion of `e^P e^Q − e^{P+Q}` through the second-order commutator term
  `½(PQ − QP)`, with the defect bounded by `20 ρ³ (1+ρ)⁴ e^{2ρ}` for `‖P‖,‖Q‖ ≤ ρ`.
* `strang_decomp_third` / `norm_strang_exp_third_le` — cancellation of the two leading
  commutator terms in the symmetric triple product, giving
  `‖e^P e^Q e^P − e^{P+Q+P}‖ ≤ 4000 ρ³ (1+ρ)⁴ e^{4ρ}`.
* `norm_strang_step_third_le` / `strang_local_third_le` — **the third-order Strang operator
  step estimate**: `‖e^{-εa/2} e^{-εb} e^{-εa/2} − e^{-ε(a+b)}‖ ≤ K₃(a,b,T) ε³` for
  `0 ≤ ε ≤ T`.
* `strang_product_norm_le_third` / `strang_product_expNeg_norm_le_third` — the resulting
  global `O(1/N²)` rate for the `N`-fold symmetric product.
* `strang_product_tendsto` — Chernoff's product formula for the symmetric slicing:
  `(e^{-εa/2} e^{-εb} e^{-εa/2})^n x → e^{-T(a+b)}x` at `ε = T/n`, for non-negative bounded
  `a`, `b`.

## Boundary

One thing is deliberately not claimed: the generators are **bounded**
(`a, b : F →L[ℂ] F` in the Hilbert specialization, or elements of an arbitrary real Banach
algebra in the general lemmas), so no domain or form-sum question arises;
`ChapterDuhamelEstimate` and `ChapterTrotterStrong` record the unbounded boundary.  The
third-order estimate proves the `O(ε³)` one-step cancellation with explicit constants; it
does not construct the form-sum semigroup or identify its generator.

No path measure, reflection positivity or cutoff-removal claim is made.  Axioms are `propext`,
`Classical.choice`, `Quot.sound` only.
-/

noncomputable section

namespace BookProof.StrangOperator

open Filter Topology
open scoped Topology

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-! ## The exact second-order expansion -/

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- **The exact six-term expansion** of `e^P e^Q − e^{P+Q}` in terms of the second-order
remainders `e^z − 1 − z`. -/
theorem exp_mul_exp_sub_exp_add_eq (P Q : A) :
    NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)
      = P * Q + P * (NormedSpace.exp Q - 1 - Q) + (NormedSpace.exp Q - 1 - Q)
        + (NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1 - P) * Q
        + (NormedSpace.exp P - 1 - P) * (NormedSpace.exp Q - 1 - Q)
        - (NormedSpace.exp (P + Q) - 1 - (P + Q)) := by
  set RP : A := NormedSpace.exp P - 1 - P with hRP
  set RQ : A := NormedSpace.exp Q - 1 - Q with hRQ
  set RPQ : A := NormedSpace.exp (P + Q) - 1 - (P + Q) with hRPQ
  have hP : NormedSpace.exp P = 1 + P + RP := by rw [hRP]; abel
  have hQ : NormedSpace.exp Q = 1 + Q + RQ := by rw [hRQ]; abel
  have hPQ : NormedSpace.exp (P + Q) = 1 + (P + Q) + RPQ := by rw [hRPQ]; abel
  rw [hP, hQ, hPQ]
  noncomm_ring

omit [NormOneClass A] in
/-- The one-step defect vanishes when the two generators commute. -/
theorem exp_mul_exp_sub_exp_add_eq_zero_of_commute (P Q : A) (h : Commute P Q) :
    NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q) = 0 := by
  rw [← NormedSpace.exp_add_of_commute h]
  simp

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Triangle inequality for six additions and one subtraction. -/
private lemma norm_six_add_sub_le (a1 a2 a3 a4 a5 a6 a7 : A) :
    ‖a1 + a2 + a3 + a4 + a5 + a6 - a7‖
      ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := by
  have h1 := norm_sub_le (a1 + a2 + a3 + a4 + a5 + a6) a7
  have h2 := norm_add_le (a1 + a2 + a3 + a4 + a5) a6
  have h3 := norm_add_le (a1 + a2 + a3 + a4) a5
  have h4 := norm_add_le (a1 + a2 + a3) a4
  have h5 := norm_add_le (a1 + a2) a3
  have h6 := norm_add_le a1 a2
  linarith

omit [NormOneClass A] in
/-- **Second-order bound for one unsymmetric pair**: for `‖P‖, ‖Q‖ ≤ ρ`,
`‖e^P e^Q − e^{P+Q}‖ ≤ 10 ρ² (1+ρ)² e^{2ρ}`. -/
theorem norm_exp_mul_exp_sub_exp_add_le (P Q : A) {ρ : ℝ} (hP : ‖P‖ ≤ ρ) (hQ : ‖Q‖ ≤ ρ)
    (hρ : 0 ≤ ρ) :
    ‖NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)‖
      ≤ 10 * ρ ^ 2 * (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
  set RP : A := NormedSpace.exp P - 1 - P with hRP
  set RQ : A := NormedSpace.exp Q - 1 - Q with hRQ
  set RPQ : A := NormedSpace.exp (P + Q) - 1 - (P + Q) with hRPQ
  have hRPb : ‖RP‖ ≤ ρ ^ 2 * Real.exp ρ := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le P
    have h1 : ‖P‖ ^ 2 * Real.exp ‖P‖ ≤ ρ ^ 2 * Real.exp ρ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg P) hP 2) (Real.exp_le_exp.mpr hP)
        (Real.exp_pos _).le (by positivity)
    exact h.trans h1
  have hRQb : ‖RQ‖ ≤ ρ ^ 2 * Real.exp ρ := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le Q
    have h1 : ‖Q‖ ^ 2 * Real.exp ‖Q‖ ≤ ρ ^ 2 * Real.exp ρ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg Q) hQ 2) (Real.exp_le_exp.mpr hQ)
        (Real.exp_pos _).le (by positivity)
    exact h.trans h1
  have hPQnorm : ‖P + Q‖ ≤ 2 * ρ := by
    have h1 : ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ := norm_add_le P Q
    linarith
  have hRPQb : ‖RPQ‖ ≤ 4 * ρ ^ 2 * Real.exp (2 * ρ) := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le (P + Q)
    have h2 : (0 : ℝ) ≤ 2 * ρ := by linarith
    have h1 : ‖P + Q‖ ^ 2 * Real.exp ‖P + Q‖
        ≤ (2 * ρ) ^ 2 * Real.exp (2 * ρ) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg (P + Q)) hPQnorm 2)
        (Real.exp_le_exp.mpr hPQnorm) (Real.exp_pos _).le (by positivity)
    calc ‖RPQ‖ ≤ ‖P + Q‖ ^ 2 * Real.exp ‖P + Q‖ := h
      _ ≤ (2 * ρ) ^ 2 * Real.exp (2 * ρ) := h1
      _ = 4 * ρ ^ 2 * Real.exp (2 * ρ) := by ring
  -- the master monomial bound
  have hM1 : (1 : ℝ) ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
    have h1 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (2 * ρ) := Real.one_le_exp (by linarith)
    nlinarith
  have hM0 : (0 : ℝ) ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by positivity
  have hM : (0 : ℝ) ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by positivity
  have hT1 : ‖P * Q‖ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
    have h1 : ‖P * Q‖ ≤ ‖P‖ * ‖Q‖ := norm_mul_le P Q
    have h2 : ‖P‖ * ‖Q‖ ≤ ρ * ρ := mul_le_mul hP hQ (norm_nonneg Q) hρ
    have h3 : ρ * ρ = ρ ^ 2 := by ring
    calc ‖P * Q‖ ≤ ρ * ρ := h1.trans h2
      _ = ρ ^ 2 := h3
      _ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
          nlinarith [hM, sq_nonneg ρ]
  have hT2 : ‖P * RQ‖ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
    have h1 : ‖P * RQ‖ ≤ ‖P‖ * ‖RQ‖ := norm_mul_le P RQ
    have h2 : ‖P‖ * ‖RQ‖ ≤ ρ * (ρ ^ 2 * Real.exp ρ) :=
      mul_le_mul hP hRQb (norm_nonneg _) hρ
    have h3 : ρ * (ρ ^ 2 * Real.exp ρ) = ρ ^ 2 * (ρ * Real.exp ρ) := by ring
    have h4 : ρ * Real.exp ρ ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
      have h5 : ρ ≤ (1 + ρ) ^ 2 := by nlinarith [sq_nonneg ρ, hρ]
      have h6 : Real.exp ρ ≤ Real.exp (2 * ρ) := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul h5 h6 (Real.exp_pos _).le (by positivity)
    calc ‖P * RQ‖ ≤ ρ * (ρ ^ 2 * Real.exp ρ) := h1.trans h2
      _ = ρ ^ 2 * (ρ * Real.exp ρ) := h3
      _ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hT3b : ‖RQ‖ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
    have h4 : Real.exp ρ ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
      have h5 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
      have h6 : Real.exp ρ ≤ Real.exp (2 * ρ) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp ρ ≤ Real.exp (2 * ρ) := h6
        _ ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
            nlinarith [h5, Real.exp_pos (2 * ρ)]
    calc ‖RQ‖ ≤ ρ ^ 2 * Real.exp ρ := hRQb
      _ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hT3 : ‖RP‖ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
    have h4 : Real.exp ρ ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
      have h5 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
      have h6 : Real.exp ρ ≤ Real.exp (2 * ρ) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp ρ ≤ Real.exp (2 * ρ) := h6
        _ ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
            nlinarith [h5, Real.exp_pos (2 * ρ)]
    calc ‖RP‖ ≤ ρ ^ 2 * Real.exp ρ := hRPb
      _ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hT4 : ‖RP * Q‖ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
    have h1 : ‖RP * Q‖ ≤ ‖RP‖ * ‖Q‖ := norm_mul_le RP Q
    have h2 : ‖RP‖ * ‖Q‖ ≤ (ρ ^ 2 * Real.exp ρ) * ρ :=
      mul_le_mul hRPb hQ (norm_nonneg _) (by positivity)
    have h3 : (ρ ^ 2 * Real.exp ρ) * ρ = ρ ^ 2 * (ρ * Real.exp ρ) := by ring
    have h4 : ρ * Real.exp ρ ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
      have h5 : ρ ≤ (1 + ρ) ^ 2 := by nlinarith [sq_nonneg ρ, hρ]
      have h6 : Real.exp ρ ≤ Real.exp (2 * ρ) := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul h5 h6 (Real.exp_pos _).le (by positivity)
    calc ‖RP * Q‖ ≤ (ρ ^ 2 * Real.exp ρ) * ρ := h1.trans h2
      _ = ρ ^ 2 * (ρ * Real.exp ρ) := h3
      _ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hT5 : ‖RP * RQ‖ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) := by
    have h1 : ‖RP * RQ‖ ≤ (ρ ^ 2 * Real.exp ρ) * (ρ ^ 2 * Real.exp ρ) := by
      calc ‖RP * RQ‖ ≤ ‖RP‖ * ‖RQ‖ := norm_mul_le RP RQ
        _ ≤ (ρ ^ 2 * Real.exp ρ) * (ρ ^ 2 * Real.exp ρ) :=
            mul_le_mul hRPb hRQb (norm_nonneg _) (by positivity)
    have h2 : (ρ ^ 2 * Real.exp ρ) * (ρ ^ 2 * Real.exp ρ)
        = ρ ^ 2 * (ρ ^ 2 * Real.exp (2 * ρ)) := by
      have hsplit : (ρ ^ 2 * Real.exp ρ) * (ρ ^ 2 * Real.exp ρ)
          = (ρ ^ 2 * ρ ^ 2) * (Real.exp ρ * Real.exp ρ) := by ring
      rw [hsplit, ← Real.exp_add, show ρ + ρ = 2 * ρ by ring]
      ring
    have h3 : ρ ^ 2 * Real.exp (2 * ρ) ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
      have h5 : ρ ^ 2 ≤ (1 + ρ) ^ 2 := pow_le_pow_left₀ hρ (by linarith) 2
      exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    calc ‖RP * RQ‖ ≤ (ρ ^ 2 * Real.exp ρ) * (ρ ^ 2 * Real.exp ρ) := h1
      _ = ρ ^ 2 * (ρ ^ 2 * Real.exp (2 * ρ)) := h2
      _ ≤ ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hT6 : ‖RPQ‖ ≤ 4 * (ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ))) := by
    have h5 : Real.exp (2 * ρ) ≤ (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
      have h6 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [Real.exp_pos (2 * ρ), h6]
    calc ‖RPQ‖ ≤ 4 * ρ ^ 2 * Real.exp (2 * ρ) := hRPQb
      _ = 4 * (ρ ^ 2 * Real.exp (2 * ρ)) := by ring
      _ ≤ 4 * (ρ ^ 2 * ((1 + ρ) ^ 2 * Real.exp (2 * ρ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
  calc ‖NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)‖
      = ‖P * Q + P * RQ + RQ + RP + RP * Q + RP * RQ - RPQ‖ := by
        rw [exp_mul_exp_sub_exp_add_eq]
    _ ≤ ‖P * Q‖ + ‖P * RQ‖ + ‖RQ‖ + ‖RP‖ + ‖RP * Q‖ + ‖RP * RQ‖ + ‖RPQ‖ :=
        norm_six_add_sub_le _ _ _ _ _ _ _
    _ ≤ 10 * ρ ^ 2 * (1 + ρ) ^ 2 * Real.exp (2 * ρ) := by
        linarith [hT1, hT2, hT3b, hT3, hT4, hT5, hT6]
    _ = 10 * ρ ^ 2 * (1 + ρ) ^ 2 * Real.exp (2 * ρ) := rfl


omit [NormOneClass A] in
lemma norm_exp_sub_quadratic_le (x : A) :
    ‖NormedSpace.exp x - 1 - x - (2⁻¹ : ℝ) • (x ^ 2)‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
  let f : ℕ → A := fun n => ((n.factorial : ℝ))⁻¹ • x ^ n
  have hf : HasSum f (NormedSpace.exp x) := NormedSpace.exp_series_hasSum_exp' x
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = x := by simp [f]
  have h2 : f 2 = (2⁻¹ : ℝ) • (x ^ 2) := by
    simp [f]
  have hshift : HasSum (fun n : ℕ => f (n + 3))
      (NormedSpace.exp x - (f 0 + f 1 + f 2)) := by
    refine (hasSum_nat_add_iff (f := f) 3).2 ?_
    have hsum : (∑ i ∈ Finset.range 3, f i) = f 0 + f 1 + f 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      abel
    rw [hsum, sub_add_cancel]
    exact hf
  have hsummable : Summable (fun n : ℕ => ‖f (n + 3)‖) := by
    have hs : Summable (fun n : ℕ => ‖f n‖) :=
      NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
    exact (summable_nat_add_iff 3).2 hs
  have heq : NormedSpace.exp x - 1 - x - (2⁻¹ : ℝ) • (x ^ 2) = ∑' n : ℕ, f (n + 3) := by
    rw [hshift.tsum_eq, h0, h1, h2]; abel
  have hstep1 : ‖NormedSpace.exp x - 1 - x - (2⁻¹ : ℝ) • (x ^ 2)‖
      ≤ ∑' n : ℕ, ‖f (n + 3)‖ := by
    rw [heq]; exact norm_tsum_le_tsum_norm hsummable
  have hterm : ∀ n : ℕ, ‖f (n + 3)‖ ≤ ‖x‖ ^ 3 * (((n.factorial : ℝ))⁻¹ * ‖x‖ ^ n) := by
    intro n
    have hfac : ((n + 3).factorial : ℝ) =
        ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * n.factorial := by
      have e1 : (n + 3).factorial = (n + 3) * (n + 2).factorial :=
        Nat.factorial_succ (n + 2)
      have e2 : (n + 2).factorial = (n + 2) * (n + 1).factorial :=
        Nat.factorial_succ (n + 1)
      have e3 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      rw [e1, e2, e3]; push_cast; ring
    have hle : (((n + 3).factorial : ℝ))⁻¹ ≤ ((n.factorial : ℝ))⁻¹ := by
      rw [inv_le_inv₀ (a := ((n + 3).factorial : ℝ)) (b := (n.factorial : ℝ))
        (by positivity) (by positivity)]
      rw [hfac]
      have hge : (1:ℝ) ≤ ((n:ℝ) + 3) * ((n:ℝ) + 2) * ((n:ℝ) + 1) := by
        have h3 : (1:ℝ) ≤ (n:ℝ) + 3 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
        have h2' : (1:ℝ) ≤ (n:ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
        have h1' : (1:ℝ) ≤ (n:ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
        calc (1:ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ ((n:ℝ) + 3) * ((n:ℝ) + 2) * ((n:ℝ) + 1) := by gcongr
      have hpos : (0:ℝ) ≤ (n.factorial : ℝ) := by positivity
      calc (n.factorial : ℝ) = 1 * (n.factorial : ℝ) := by ring
        _ ≤ (((n:ℝ) + 3) * ((n:ℝ) + 2) * ((n:ℝ) + 1)) * (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hge hpos
        _ = ((n:ℝ) + 3) * ((n:ℝ) + 2) * ((n:ℝ) + 1) * (n.factorial : ℝ) := by ring
    calc ‖f (n + 3)‖ = (((n + 3).factorial : ℝ))⁻¹ * ‖x ^ (n + 3)‖ := by
          simp [f, norm_smul]
      _ ≤ (((n + 3).factorial : ℝ))⁻¹ * ‖x‖ ^ (n + 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact norm_pow_le' x (by omega)
      _ ≤ ((n.factorial : ℝ))⁻¹ * ‖x‖ ^ (n + 3) := by
          refine mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ‖x‖ ^ 3 * (((n.factorial : ℝ))⁻¹ * ‖x‖ ^ n) := by
          rw [pow_add]; ring
  have hstep2 : (∑' n : ℕ, ‖f (n + 3)‖) ≤
      ∑' n : ℕ, ‖x‖ ^ 3 * (((n.factorial : ℝ))⁻¹ * ‖x‖ ^ n) := by
    refine Summable.tsum_le_tsum hterm hsummable ?_
    simpa [smul_eq_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 3)
  have hstep3 : (∑' n : ℕ, ‖x‖ ^ 3 * (((n.factorial : ℝ))⁻¹ * ‖x‖ ^ n)) =
      ‖x‖ ^ 3 * Real.exp ‖x‖ := by
    rw [tsum_mul_left, (BookProof.TrotterProduct.hasSum_exp_norm x).tsum_eq]
  linarith [hstep1, hstep2, hstep3]

omit [NormOneClass A] [CompleteSpace A] in
theorem exp_mul_exp_sub_exp_add_eq_third (P Q : A) :
    NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)
      = (2⁻¹ : ℝ) • (P * Q - Q * P)
        + (2⁻¹ : ℝ) • (P * (Q * Q))
        + (2⁻¹ : ℝ) • ((P * P) * Q)
        + (4⁻¹ : ℝ) • ((P * P) * (Q * Q))
        + (1 + P + (2⁻¹ : ℝ) • (P * P)) *
            (NormedSpace.exp Q - 1 - Q - (2⁻¹ : ℝ) • (Q * Q))
        + (NormedSpace.exp P - 1 - P - (2⁻¹ : ℝ) • (P * P)) *
            (1 + Q + (2⁻¹ : ℝ) • (Q * Q))
        + (NormedSpace.exp P - 1 - P - (2⁻¹ : ℝ) • (P * P)) *
            (NormedSpace.exp Q - 1 - Q - (2⁻¹ : ℝ) • (Q * Q))
        - (NormedSpace.exp (P + Q) - 1 - (P + Q)
            - (2⁻¹ : ℝ) • ((P + Q) * (P + Q))) := by
  noncomm_ring
  module



omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma norm_seven_add_sub_le (a1 a2 a3 a4 a5 a6 a7 a8 : A) :
    ‖a1 + a2 + a3 + a4 + a5 + a6 + a7 - a8‖
      ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ := by
  have h1 := norm_sub_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8
  have h2 := norm_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7
  have h3 := norm_add_le (a1 + a2 + a3 + a4 + a5) a6
  have h4 := norm_add_le (a1 + a2 + a3 + a4) a5
  have h5 := norm_add_le (a1 + a2 + a3) a4
  have h6 := norm_add_le (a1 + a2) a3
  have h7 := norm_add_le a1 a2
  linarith

omit [CompleteSpace A] in
lemma norm_quad_trunc_le (P : A) {ρ : ℝ} (hP : ‖P‖ ≤ ρ) (hρ : 0 ≤ ρ) :
    ‖1 + P + (2⁻¹ : ℝ) • (P * P)‖ ≤ (1 + ρ) ^ 2 := by
  have h1 : ‖1 + P‖ ≤ 1 + ρ := by
    calc ‖1 + P‖ ≤ ‖(1 : A)‖ + ‖P‖ := norm_add_le 1 P
      _ = 1 + ‖P‖ := by simp
      _ ≤ 1 + ρ := by linarith
  have h2 : ‖(2⁻¹ : ℝ) • (P * P)‖ ≤ (1 / 2) * ρ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsq : ‖P * P‖ ≤ ρ ^ 2 := by
      have := norm_mul_le P P
      calc ‖P * P‖ ≤ ‖P‖ * ‖P‖ := this
        _ ≤ ρ * ρ := mul_le_mul hP hP (norm_nonneg P) hρ
        _ = ρ ^ 2 := by ring
    have habs : |(2⁻¹ : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    exact mul_le_mul_of_nonneg_left hsq (by norm_num)
  calc ‖1 + P + (2⁻¹ : ℝ) • (P * P)‖
      ≤ ‖1 + P‖ + ‖(2⁻¹ : ℝ) • (P * P)‖ := norm_add_le _ _
    _ ≤ (1 + ρ) + (1 / 2) * ρ ^ 2 := add_le_add h1 h2
    _ ≤ (1 + ρ) ^ 2 := by nlinarith [sq_nonneg ρ, hρ]

set_option maxHeartbeats 1000000 in
-- The polynomial expansion has many summands; raise the heartbeat limit.
theorem norm_exp_mul_exp_sub_exp_add_third_le (P Q : A) {ρ : ℝ}
    (hP : ‖P‖ ≤ ρ) (hQ : ‖Q‖ ≤ ρ) (hρ : 0 ≤ ρ) :
    ‖NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)
        - (2⁻¹ : ℝ) • (P * Q - Q * P)‖
      ≤ 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by
  set RP : A := NormedSpace.exp P - 1 - P - (2⁻¹ : ℝ) • (P * P) with hRP
  set RQ : A := NormedSpace.exp Q - 1 - Q - (2⁻¹ : ℝ) • (Q * Q) with hRQ
  set RPQ : A := NormedSpace.exp (P + Q) - 1 - (P + Q)
    - (2⁻¹ : ℝ) • ((P + Q) * (P + Q)) with hRPQ
  have hEQ := exp_mul_exp_sub_exp_add_eq_third P Q
  -- rewrite RP,RQ,RPQ in the identity, then subtract commutator
  have hE : NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)
      - (2⁻¹ : ℝ) • (P * Q - Q * P)
      = (2⁻¹ : ℝ) • (P * (Q * Q)) + (2⁻¹ : ℝ) • ((P * P) * Q)
        + (4⁻¹ : ℝ) • ((P * P) * (Q * Q))
        + (1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ
        + RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q))
        + RP * RQ - RPQ := by
    rw [hEQ]
    simp only [hRP, hRQ, hRPQ]
    abel
  rw [hE]
  have hRPb : ‖RP‖ ≤ ρ ^ 3 * Real.exp ρ := by
    have h := norm_exp_sub_quadratic_le P
    have h1 : ‖P‖ ^ 3 * Real.exp ‖P‖ ≤ ρ ^ 3 * Real.exp ρ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg P) hP 3)
        (Real.exp_le_exp.mpr hP) (Real.exp_pos _).le (by positivity)
    rw [hRP]
    simpa [pow_two] using h.trans h1
  have hRQb : ‖RQ‖ ≤ ρ ^ 3 * Real.exp ρ := by
    have h := norm_exp_sub_quadratic_le Q
    have h1 : ‖Q‖ ^ 3 * Real.exp ‖Q‖ ≤ ρ ^ 3 * Real.exp ρ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg Q) hQ 3)
        (Real.exp_le_exp.mpr hQ) (Real.exp_pos _).le (by positivity)
    rw [hRQ]
    simpa [pow_two] using h.trans h1
  have hPQ : ‖P + Q‖ ≤ 2 * ρ := by
    calc ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ := norm_add_le P Q
      _ ≤ ρ + ρ := add_le_add hP hQ
      _ = 2 * ρ := by ring
  have hRPQb : ‖RPQ‖ ≤ 8 * ρ ^ 3 * Real.exp (2 * ρ) := by
    have h := norm_exp_sub_quadratic_le (P + Q)
    have h1 : ‖P + Q‖ ^ 3 * Real.exp ‖P + Q‖
        ≤ (2 * ρ) ^ 3 * Real.exp (2 * ρ) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg (P + Q)) hPQ 3)
        (Real.exp_le_exp.mpr hPQ) (Real.exp_pos _).le (by positivity)
    calc ‖RPQ‖ ≤ ‖P + Q‖ ^ 3 * Real.exp ‖P + Q‖ := by
          simpa [hRPQ, pow_two] using h
      _ ≤ (2 * ρ) ^ 3 * Real.exp (2 * ρ) := h1
      _ = 8 * ρ ^ 3 * Real.exp (2 * ρ) := by ring
  have hAP : ‖1 + P + (2⁻¹ : ℝ) • (P * P)‖ ≤ (1 + ρ) ^ 2 :=
    norm_quad_trunc_le P hP hρ
  have hAQ : ‖1 + Q + (2⁻¹ : ℝ) • (Q * Q)‖ ≤ (1 + ρ) ^ 2 :=
    norm_quad_trunc_le Q hQ hρ
  have hB0 : 0 ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by positivity
  have hB : ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ)
      ≤ 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by
    nlinarith [hB0]
  set B : ℝ := ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) with hBdef
  have hT1 : ‖(2⁻¹ : ℝ) • (P * (Q * Q))‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |(2⁻¹ : ℝ)| = 1 / 2 := by norm_num
    have hsq : ‖Q * Q‖ ≤ ρ ^ 2 := by
      have := norm_mul_le Q Q
      calc ‖Q * Q‖ ≤ ‖Q‖ * ‖Q‖ := this
        _ ≤ ρ * ρ := mul_le_mul hQ hQ (norm_nonneg Q) hρ
        _ = ρ ^ 2 := by ring
    have hn : ‖P * (Q * Q)‖ ≤ ρ ^ 3 := by
      calc ‖P * (Q * Q)‖ ≤ ‖P‖ * ‖Q * Q‖ := norm_mul_le P (Q * Q)
        _ ≤ ρ * ρ ^ 2 := mul_le_mul hP hsq (norm_nonneg _) hρ
        _ = ρ ^ 3 := by ring
    have hBge : ρ ^ 3 ≤ B := by
      rw [hBdef]
      have h1 : (1 : ℝ) ≤ (1 + ρ) ^ 4 := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ Real.exp (2 * ρ) := Real.one_le_exp (by linarith)
      calc ρ ^ 3 = ρ ^ 3 * 1 * 1 := by ring
        _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by gcongr
    rw [habs]
    nlinarith [hn.trans hBge, hB0]
  have hT2 : ‖(2⁻¹ : ℝ) • ((P * P) * Q)‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |(2⁻¹ : ℝ)| = 1 / 2 := by norm_num
    have hsq : ‖P * P‖ ≤ ρ ^ 2 := by
      have := norm_mul_le P P
      calc ‖P * P‖ ≤ ‖P‖ * ‖P‖ := this
        _ ≤ ρ * ρ := mul_le_mul hP hP (norm_nonneg P) hρ
        _ = ρ ^ 2 := by ring
    have hn : ‖(P * P) * Q‖ ≤ ρ ^ 3 := by
      calc ‖(P * P) * Q‖ ≤ ‖P * P‖ * ‖Q‖ := norm_mul_le (P * P) Q
        _ ≤ ρ ^ 2 * ρ := mul_le_mul hsq hQ (norm_nonneg Q) (by positivity)
        _ = ρ ^ 3 := by ring
    have hBge : ρ ^ 3 ≤ B := by
      rw [hBdef]
      have h1 : (1 : ℝ) ≤ (1 + ρ) ^ 4 := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ Real.exp (2 * ρ) := Real.one_le_exp (by linarith)
      calc ρ ^ 3 = ρ ^ 3 * 1 * 1 := by ring
        _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by gcongr
    rw [habs]
    nlinarith [hn.trans hBge, hB0]
  have hT3 : ‖(4⁻¹ : ℝ) • ((P * P) * (Q * Q))‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |(4⁻¹ : ℝ)| = 1 / 4 := by norm_num
    have hsqP : ‖P * P‖ ≤ ρ ^ 2 := by
      have := norm_mul_le P P
      calc ‖P * P‖ ≤ ‖P‖ * ‖P‖ := this
        _ ≤ ρ * ρ := mul_le_mul hP hP (norm_nonneg P) hρ
        _ = ρ ^ 2 := by ring
    have hsqQ : ‖Q * Q‖ ≤ ρ ^ 2 := by
      have := norm_mul_le Q Q
      calc ‖Q * Q‖ ≤ ‖Q‖ * ‖Q‖ := this
        _ ≤ ρ * ρ := mul_le_mul hQ hQ (norm_nonneg Q) hρ
        _ = ρ ^ 2 := by ring
    have hn : ‖(P * P) * (Q * Q)‖ ≤ ρ ^ 4 := by
      calc ‖(P * P) * (Q * Q)‖ ≤ ‖P * P‖ * ‖Q * Q‖ := norm_mul_le _ _
        _ ≤ ρ ^ 2 * ρ ^ 2 := mul_le_mul hsqP hsqQ (norm_nonneg _) (by positivity)
        _ = ρ ^ 4 := by ring
    have hBge : ρ ^ 4 ≤ 4 * B := by
      rw [hBdef]
      have h1 : ρ ≤ (1 + ρ) ^ 4 := by
        calc ρ ≤ 1 + ρ := by linarith
          _ ≤ (1 + ρ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp (2 * ρ) := Real.one_le_exp (by linarith)
      have hp3 : 0 ≤ ρ ^ 3 := pow_nonneg hρ 3
      have hle : ρ ^ 4 ≤ ρ ^ 3 * (1 + ρ) ^ 4 := by
        calc ρ ^ 4 = ρ ^ 3 * ρ := by ring
          _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 := mul_le_mul_of_nonneg_left h1 hp3
      have hle2 : ρ ^ 3 * (1 + ρ) ^ 4 ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by
        calc ρ ^ 3 * (1 + ρ) ^ 4 = ρ ^ 3 * (1 + ρ) ^ 4 * 1 := by ring
          _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by gcongr
      nlinarith [hle, hle2]
    rw [habs]
    nlinarith [hn.trans hBge, hB0]
  have hT4 : ‖(1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ‖ ≤ B := by
    have h := norm_mul_le (1 + P + (2⁻¹ : ℝ) • (P * P)) RQ
    have hRQe : ρ ^ 3 * Real.exp ρ ≤ ρ ^ 3 * Real.exp (2 * ρ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hρ 3)
    have h1 : (1 + ρ) ^ 2 * (ρ ^ 3 * Real.exp ρ)
        ≤ (1 + ρ) ^ 4 * (ρ ^ 3 * Real.exp (2 * ρ)) := by
      have hpow : (1 + ρ) ^ 2 ≤ (1 + ρ) ^ 4 := by
        have h0 : (1:ℝ) ≤ (1+ρ) := by linarith
        calc (1 + ρ) ^ 2 = (1 + ρ) ^ 2 * 1 := by ring
          _ ≤ (1 + ρ) ^ 2 * (1 + ρ) ^ 2 := by gcongr; exact one_le_pow₀ h0
          _ = (1 + ρ) ^ 4 := by ring
      calc (1 + ρ) ^ 2 * (ρ ^ 3 * Real.exp ρ)
          = ((1 + ρ) ^ 2) * (ρ ^ 3 * Real.exp ρ) := rfl
        _ ≤ ((1 + ρ) ^ 4) * (ρ ^ 3 * Real.exp (2 * ρ)) := by
            exact mul_le_mul hpow hRQe
              (mul_nonneg (pow_nonneg hρ 3) (Real.exp_pos _).le) (by positivity)
    calc ‖(1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ‖
        ≤ ‖1 + P + (2⁻¹ : ℝ) • (P * P)‖ * ‖RQ‖ := h
      _ ≤ (1 + ρ) ^ 2 * (ρ ^ 3 * Real.exp ρ) :=
          mul_le_mul hAP hRQb (norm_nonneg RQ) (by positivity)
      _ ≤ (1 + ρ) ^ 4 * (ρ ^ 3 * Real.exp (2 * ρ)) := h1
      _ = B := by rw [hBdef]; ring
  have hT5 : ‖RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q))‖ ≤ B := by
    have h := norm_mul_le RP (1 + Q + (2⁻¹ : ℝ) • (Q * Q))
    have hRQe : ρ ^ 3 * Real.exp ρ ≤ ρ ^ 3 * Real.exp (2 * ρ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hρ 3)
    have h1 : (ρ ^ 3 * Real.exp ρ) * (1 + ρ) ^ 2
        ≤ (ρ ^ 3 * Real.exp (2 * ρ)) * (1 + ρ) ^ 4 := by
      have hpow : (1 + ρ) ^ 2 ≤ (1 + ρ) ^ 4 := by
        have h0 : (1:ℝ) ≤ (1+ρ) := by linarith
        calc (1 + ρ) ^ 2 = (1 + ρ) ^ 2 * 1 := by ring
          _ ≤ (1 + ρ) ^ 2 * (1 + ρ) ^ 2 := by gcongr; exact one_le_pow₀ h0
          _ = (1 + ρ) ^ 4 := by ring
      exact mul_le_mul hRQe hpow (by positivity)
        (mul_nonneg (pow_nonneg hρ 3) (Real.exp_pos _).le)
    calc ‖RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q))‖
        ≤ ‖RP‖ * ‖1 + Q + (2⁻¹ : ℝ) • (Q * Q)‖ := h
      _ ≤ (ρ ^ 3 * Real.exp ρ) * (1 + ρ) ^ 2 :=
          mul_le_mul hRPb hAQ (norm_nonneg _) (by positivity)
      _ ≤ (ρ ^ 3 * Real.exp (2 * ρ)) * (1 + ρ) ^ 4 := h1
      _ = B := by rw [hBdef]; ring
  have hT6 : ‖RP * RQ‖ ≤ B := by
    have h := norm_mul_le RP RQ
    have hsqrt : ρ ^ 3 * Real.exp ρ ≤ ρ ^ 3 * Real.exp (2 * ρ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hρ 3)
    have h1 : (ρ ^ 3 * Real.exp ρ) * (ρ ^ 3 * Real.exp ρ) ≤ B := by
      have hprod : (ρ ^ 3 * Real.exp ρ) * (ρ ^ 3 * Real.exp ρ)
          = ρ ^ 6 * Real.exp (2 * ρ) := by
        calc (ρ ^ 3 * Real.exp ρ) * (ρ ^ 3 * Real.exp ρ)
            = ρ ^ 6 * (Real.exp ρ * Real.exp ρ) := by ring
          _ = ρ ^ 6 * Real.exp (2 * ρ) := by
              rw [← Real.exp_add]; congr 1; ring
      rw [hprod, hBdef]
      have hrho : ρ ^ 6 ≤ ρ ^ 3 * (1 + ρ) ^ 4 := by
        have h1 : ρ ^ 3 ≤ (1 + ρ) ^ 4 := by
          have h0 : (1:ℝ) ≤ (1 + ρ) := by linarith
          calc ρ ^ 3 ≤ (1 + ρ) ^ 3 := pow_le_pow_left₀ hρ (by linarith) 3
            _ ≤ (1 + ρ) ^ 4 := pow_le_pow_right₀ h0 (by norm_num)
        calc ρ ^ 6 = ρ ^ 3 * ρ ^ 3 := by ring
          _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ 3)
      nlinarith [mul_le_mul_of_nonneg_right hrho (Real.exp_pos (2 * ρ)).le]
    calc ‖RP * RQ‖ ≤ ‖RP‖ * ‖RQ‖ := h
      _ ≤ (ρ ^ 3 * Real.exp ρ) * (ρ ^ 3 * Real.exp ρ) :=
          mul_le_mul hRPb hRQb (norm_nonneg RQ) (by positivity)
      _ ≤ B := h1
  have hT7 : ‖RPQ‖ ≤ 8 * B := by
    have h1 : 8 * ρ ^ 3 * Real.exp (2 * ρ) ≤ 8 * B := by
      rw [hBdef]
      have h0 : 0 ≤ 8 * ρ ^ 3 * Real.exp (2 * ρ) := by positivity
      have hp : (1 : ℝ) ≤ (1 + ρ) ^ 4 := one_le_pow₀ (by linarith)
      calc 8 * ρ ^ 3 * Real.exp (2 * ρ)
          = (8 * ρ ^ 3 * Real.exp (2 * ρ)) * 1 := by ring
        _ ≤ (8 * ρ ^ 3 * Real.exp (2 * ρ)) * (1 + ρ) ^ 4 :=
            mul_le_mul_of_nonneg_left hp h0
        _ = 8 * (ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ)) := by ring
    exact hRPQb.trans h1
  have htri := norm_seven_add_sub_le
    ((2⁻¹ : ℝ) • (P * (Q * Q)))
    ((2⁻¹ : ℝ) • ((P * P) * Q))
    ((4⁻¹ : ℝ) • ((P * P) * (Q * Q)))
    ((1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ)
    (RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q)))
    (RP * RQ)
    (0 : A) RPQ
  -- our expression has 7 summands then minus RPQ; match norm_seven_add_sub_le with zero extra
  simp only [add_zero] at htri
  calc ‖(2⁻¹ : ℝ) • (P * (Q * Q)) + (2⁻¹ : ℝ) • ((P * P) * Q)
        + (4⁻¹ : ℝ) • ((P * P) * (Q * Q))
        + (1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ
        + RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q))
        + RP * RQ - RPQ‖
      ≤ ‖(2⁻¹ : ℝ) • (P * (Q * Q))‖
        + ‖(2⁻¹ : ℝ) • ((P * P) * Q)‖
        + ‖(4⁻¹ : ℝ) • ((P * P) * (Q * Q))‖
        + ‖(1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ‖
        + ‖RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q))‖
        + ‖RP * RQ‖ + ‖RPQ‖ := by
          have h := norm_seven_add_sub_le
            ((2⁻¹ : ℝ) • (P * (Q * Q)))
            ((2⁻¹ : ℝ) • ((P * P) * Q))
            ((4⁻¹ : ℝ) • ((P * P) * (Q * Q)))
            ((1 + P + (2⁻¹ : ℝ) • (P * P)) * RQ)
            (RP * (1 + Q + (2⁻¹ : ℝ) • (Q * Q)))
            (RP * RQ) (0 : A) RPQ
          simpa [add_assoc] using h
    _ ≤ B + B + B + B + B + B + 8 * B := by linarith [hT1,hT2,hT3,hT4,hT5,hT6,hT7]
    _ ≤ 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by
        have hE0 : 0 ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by positivity
        rw [hBdef]; nlinarith [hE0]



omit [NormOneClass A] [CompleteSpace A] in
theorem strang_decomp_third (P Q : A) :
    NormedSpace.exp P * NormedSpace.exp Q * NormedSpace.exp P
        - NormedSpace.exp (P + Q + P)
      = (2⁻¹ : ℝ) • (P * Q - Q * P) * P
        + (2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)
        + (NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)
            - (2⁻¹ : ℝ) • (P * Q - Q * P)) * NormedSpace.exp P
        + (NormedSpace.exp (P + Q) * NormedSpace.exp P - NormedSpace.exp (P + Q + P)
            - (2⁻¹ : ℝ) • ((P + Q) * P - P * (P + Q))) := by
  noncomm_ring
  module

set_option maxHeartbeats 1000000 in
-- The polynomial expansion has many summands; raise the heartbeat limit.
theorem norm_strang_exp_third_le (P Q : A) {ρ : ℝ}
    (hP : ‖P‖ ≤ ρ) (hQ : ‖Q‖ ≤ ρ) (hρ : 0 ≤ ρ) :
    ‖NormedSpace.exp P * NormedSpace.exp Q * NormedSpace.exp P
        - NormedSpace.exp (P + Q + P)‖
      ≤ 4000 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
  set EPQ : A := NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp (P + Q)
    - (2⁻¹ : ℝ) • (P * Q - Q * P) with hEPQ
  set EPQP : A := NormedSpace.exp (P + Q) * NormedSpace.exp P
    - NormedSpace.exp (P + Q + P)
    - (2⁻¹ : ℝ) • ((P + Q) * P - P * (P + Q)) with hEPQP
  have hD := strang_decomp_third P Q
  have hEPQb : ‖EPQ‖ ≤ 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ) := by
    simpa [hEPQ] using norm_exp_mul_exp_sub_exp_add_third_le P Q hP hQ hρ
  have hPQ : ‖P + Q‖ ≤ 2 * ρ := by
    calc ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ := norm_add_le P Q
      _ ≤ ρ + ρ := add_le_add hP hQ
      _ = 2 * ρ := by ring
  have hρ2 : 0 ≤ 2 * ρ := by linarith
  have hEPQPb : ‖EPQP‖ ≤ 20 * (2 * ρ) ^ 3 * (1 + 2 * ρ) ^ 4 * Real.exp (4 * ρ) := by
    have h := norm_exp_mul_exp_sub_exp_add_third_le (P + Q) P hPQ (hP.trans (by linarith)) hρ2
    have heq : (P + Q) + P = P + Q + P := by abel
    have h' : ‖EPQP‖ ≤ 20 * (2 * ρ) ^ 3 * (1 + 2 * ρ) ^ 4 * Real.exp (2 * (2 * ρ)) := by
      have hsub : ‖NormedSpace.exp (P + Q) * NormedSpace.exp P - NormedSpace.exp ((P + Q) + P)
          - (2⁻¹ : ℝ) • ((P + Q) * P - P * (P + Q))‖
          ≤ 20 * (2 * ρ) ^ 3 * (1 + 2 * ρ) ^ 4 * Real.exp (2 * (2 * ρ)) := h
      rw [heq] at hsub
      simpa [hEPQP] using hsub
    have hexp : Real.exp (2 * (2 * ρ)) = Real.exp (4 * ρ) := by ring_nf
    rwa [hexp] at h'
  have hEPQPb2 : ‖EPQP‖ ≤ 2560 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
    have hpow : (1 + 2 * ρ) ^ 4 ≤ 16 * (1 + ρ) ^ 4 := by
      have hb : 1 + 2 * ρ ≤ 2 * (1 + ρ) := by linarith
      have h0 : (0:ℝ) ≤ 1 + 2 * ρ := by linarith
      calc (1 + 2 * ρ) ^ 4 ≤ (2 * (1 + ρ)) ^ 4 := pow_le_pow_left₀ h0 hb 4
        _ = 16 * (1 + ρ) ^ 4 := by ring
    have hρ0 : 0 ≤ ρ ^ 3 := pow_nonneg hρ 3
    have hE0 : 0 ≤ (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by positivity
    have hmul : 20 * (2 * ρ) ^ 3 * (1 + 2 * ρ) ^ 4 * Real.exp (4 * ρ)
        ≤ 20 * (8 * ρ ^ 3) * (16 * (1 + ρ) ^ 4) * Real.exp (4 * ρ) := by
      have h1 : 20 * (2 * ρ) ^ 3 = 160 * ρ ^ 3 := by ring
      rw [h1]
      have hstep : (1 + 2 * ρ) ^ 4 * Real.exp (4 * ρ)
          ≤ (16 * (1 + ρ) ^ 4) * Real.exp (4 * ρ) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      have h160 : 0 ≤ 160 * ρ ^ 3 := by positivity
      calc 160 * ρ ^ 3 * (1 + 2 * ρ) ^ 4 * Real.exp (4 * ρ)
          = (160 * ρ ^ 3) * ((1 + 2 * ρ) ^ 4 * Real.exp (4 * ρ)) := by ring
        _ ≤ (160 * ρ ^ 3) * ((16 * (1 + ρ) ^ 4) * Real.exp (4 * ρ)) :=
            mul_le_mul_of_nonneg_left hstep h160
        _ = 20 * (8 * ρ ^ 3) * (16 * (1 + ρ) ^ 4) * Real.exp (4 * ρ) := by ring
    calc ‖EPQP‖ ≤ 20 * (2 * ρ) ^ 3 * (1 + 2 * ρ) ^ 4 * Real.exp (4 * ρ) := hEPQPb
      _ ≤ 20 * (8 * ρ ^ 3) * (16 * (1 + ρ) ^ 4) * Real.exp (4 * ρ) := hmul
      _ = 2560 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by ring
  -- bound the four terms
  have hT1 : ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * P‖ ≤ ρ ^ 3 := by
    have hcomm : ‖P * Q - Q * P‖ ≤ 2 * ρ ^ 2 := by
      have h1 : ‖P * Q - Q * P‖ ≤ ‖P * Q‖ + ‖Q * P‖ := norm_sub_le _ _
      have h2 : ‖P * Q‖ ≤ ρ ^ 2 := by
        calc ‖P * Q‖ ≤ ‖P‖ * ‖Q‖ := norm_mul_le P Q
          _ ≤ ρ * ρ := mul_le_mul hP hQ (norm_nonneg Q) hρ
          _ = ρ ^ 2 := by ring
      have h3 : ‖Q * P‖ ≤ ρ ^ 2 := by
        calc ‖Q * P‖ ≤ ‖Q‖ * ‖P‖ := norm_mul_le Q P
          _ ≤ ρ * ρ := mul_le_mul hQ hP (norm_nonneg P) hρ
          _ = ρ ^ 2 := by ring
      linarith
    calc ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * P‖
        = ‖(2⁻¹ : ℝ) • ((P * Q - Q * P) * P)‖ := by rw [smul_mul_assoc]
      _ = |(2⁻¹ : ℝ)| * ‖(P * Q - Q * P) * P‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ = (1 / 2) * ‖(P * Q - Q * P) * P‖ := by norm_num
      _ ≤ (1 / 2) * ((2 * ρ ^ 2) * ρ) := by
          have hm := norm_mul_le (P * Q - Q * P) P
          have : ‖(P * Q - Q * P) * P‖ ≤ (2 * ρ ^ 2) * ρ :=
            hm.trans (mul_le_mul hcomm hP (norm_nonneg P) (by positivity))
          nlinarith
      _ = ρ ^ 3 := by ring
  have hR1 : ‖NormedSpace.exp P - 1 - P‖ ≤ ρ ^ 2 * Real.exp ρ := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le P
    have h1 : ‖P‖ ^ 2 * Real.exp ‖P‖ ≤ ρ ^ 2 * Real.exp ρ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg P) hP 2)
        (Real.exp_le_exp.mpr hP) (Real.exp_pos _).le (by positivity)
    exact h.trans h1
  have hT2 : ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)‖
      ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
    have hcomm : ‖P * Q - Q * P‖ ≤ 2 * ρ ^ 2 := by
      have h1 : ‖P * Q - Q * P‖ ≤ ‖P * Q‖ + ‖Q * P‖ := norm_sub_le _ _
      have h2 : ‖P * Q‖ ≤ ρ ^ 2 := by
        calc ‖P * Q‖ ≤ ‖P‖ * ‖Q‖ := norm_mul_le P Q
          _ ≤ ρ * ρ := mul_le_mul hP hQ (norm_nonneg Q) hρ
          _ = ρ ^ 2 := by ring
      have h3 : ‖Q * P‖ ≤ ρ ^ 2 := by
        calc ‖Q * P‖ ≤ ‖Q‖ * ‖P‖ := norm_mul_le Q P
          _ ≤ ρ * ρ := mul_le_mul hQ hP (norm_nonneg P) hρ
          _ = ρ ^ 2 := by ring
      linarith
    have hsm : ‖(2⁻¹ : ℝ) • (P * Q - Q * P)‖ ≤ ρ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |(2⁻¹ : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      nlinarith [hcomm, sq_nonneg ρ]
    have hm := norm_mul_le ((2⁻¹ : ℝ) • (P * Q - Q * P)) (NormedSpace.exp P - 1 - P)
    have hprod : ‖((2⁻¹ : ℝ) • (P * Q - Q * P)) * (NormedSpace.exp P - 1 - P)‖
        ≤ ρ ^ 2 * (ρ ^ 2 * Real.exp ρ) :=
      hm.trans (mul_le_mul hsm hR1 (norm_nonneg _) (by positivity))
    have hpow : (1 : ℝ) ≤ (1 + ρ) ^ 4 := one_le_pow₀ (by linarith)
    have hexp : Real.exp ρ ≤ Real.exp (4 * ρ) := Real.exp_le_exp.mpr (by linarith)
    have h4 : ρ ^ 2 * (ρ ^ 2 * Real.exp ρ) ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
      have hρle : ρ ≤ (1 + ρ) ^ 4 := by
        calc ρ ≤ 1 + ρ := by linarith
          _ ≤ (1 + ρ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      calc ρ ^ 2 * (ρ ^ 2 * Real.exp ρ) = ρ ^ 3 * (ρ * Real.exp ρ) := by ring
        _ ≤ ρ ^ 3 * ((1 + ρ) ^ 4 * Real.exp (4 * ρ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ 3)
            exact mul_le_mul hρle hexp (Real.exp_pos _).le (by positivity)
        _ = ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by ring
    calc ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)‖
        = ‖((2⁻¹ : ℝ) • (P * Q - Q * P)) * (NormedSpace.exp P - 1 - P)‖ := by
          rw [smul_mul_assoc]
      _ ≤ ρ ^ 2 * (ρ ^ 2 * Real.exp ρ) := hprod
      _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := h4
  have hT3 : ‖EPQ * NormedSpace.exp P‖ ≤ 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
    have hExpP : ‖NormedSpace.exp P‖ ≤ Real.exp (ρ) := by
      calc ‖NormedSpace.exp P‖ ≤ Real.exp ‖P‖ := BookProof.TrotterProduct.norm_exp_le P
        _ ≤ Real.exp ρ := Real.exp_le_exp.mpr hP
    have hm := norm_mul_le EPQ (NormedSpace.exp P)
    have hprod : ‖EPQ * NormedSpace.exp P‖
        ≤ (20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ)) * Real.exp ρ :=
      hm.trans (mul_le_mul hEPQb hExpP (norm_nonneg _) (by positivity))
    have hexp : Real.exp (2 * ρ) * Real.exp ρ = Real.exp (3 * ρ) := by
      rw [← Real.exp_add]; ring_nf
    have hle : Real.exp (3 * ρ) ≤ Real.exp (4 * ρ) := Real.exp_le_exp.mpr (by linarith)
    calc ‖EPQ * NormedSpace.exp P‖
        ≤ (20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (2 * ρ)) * Real.exp ρ := hprod
      _ = 20 * ρ ^ 3 * (1 + ρ) ^ 4 * (Real.exp (2 * ρ) * Real.exp ρ) := by ring
      _ = 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (3 * ρ) := by rw [hexp]
      _ ≤ 20 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
          exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hT4 := hEPQPb2
  have hnorm := strang_decomp_third P Q
  set B : ℝ := ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * P‖ ≤ B := by
    have hle : ρ ^ 3 ≤ B := by
      rw [hB]
      have hpow : (1 : ℝ) ≤ (1 + ρ) ^ 4 := one_le_pow₀ (by linarith)
      have hexp : (1 : ℝ) ≤ Real.exp (4 * ρ) := Real.one_le_exp (by linarith)
      calc ρ ^ 3 = ρ ^ 3 * 1 * 1 := by ring
        _ ≤ ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by gcongr
    exact hT1.trans hle
  have h2 : ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)‖ ≤ B := hT2
  have h3 : ‖EPQ * NormedSpace.exp P‖ ≤ 20 * B := by
    rw [hB]; simpa [mul_assoc] using hT3
  have h4 : ‖EPQP‖ ≤ 2560 * B := by
    rw [hB]; simpa [mul_assoc] using hT4
  calc ‖NormedSpace.exp P * NormedSpace.exp Q * NormedSpace.exp P
        - NormedSpace.exp (P + Q + P)‖
      = ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * P
          + (2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)
          + EPQ * NormedSpace.exp P + EPQP‖ := by rw [hnorm]
    _ ≤ ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * P‖
          + ‖(2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)‖
          + ‖EPQ * NormedSpace.exp P‖ + ‖EPQP‖ := by
        have hA := norm_add_le
          ((2⁻¹ : ℝ) • (P * Q - Q * P) * P
            + (2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P)
            + EPQ * NormedSpace.exp P) EPQP
        have hB' := norm_add_le
          ((2⁻¹ : ℝ) • (P * Q - Q * P) * P
            + (2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P))
          (EPQ * NormedSpace.exp P)
        have hC := norm_add_le ((2⁻¹ : ℝ) • (P * Q - Q * P) * P)
          ((2⁻¹ : ℝ) • (P * Q - Q * P) * (NormedSpace.exp P - 1 - P))
        linarith
    _ ≤ B + B + 20 * B + 2560 * B := by linarith [h1,h2,h3,h4]
    _ ≤ 4000 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ) := by
        rw [hB]; nlinarith [hB0]



noncomputable def strangStepThirdCoefficient (a b : A) (T : ℝ) : ℝ :=
  let c := ‖a‖ + ‖b‖ + 1
  4000 * c ^ 3 * (1 + T * c) ^ 4 * Real.exp (4 * (T * c))

noncomputable def strangErrorThirdConstant (a b : A) (T : ℝ) : ℝ :=
  strangStepThirdCoefficient a b T * Real.exp (T * (‖a‖ + ‖b‖ + 1))

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma strangStepThirdCoefficient_nonneg (a b : A) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ strangStepThirdCoefficient a b T := by
  unfold strangStepThirdCoefficient
  have hc : 0 ≤ ‖a‖ + ‖b‖ + 1 := by positivity
  have hTc : 0 ≤ T * (‖a‖ + ‖b‖ + 1) := mul_nonneg hT hc
  positivity

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma strangErrorThirdConstant_nonneg (a b : A) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ strangErrorThirdConstant a b T :=
  mul_nonneg (strangStepThirdCoefficient_nonneg a b hT) (by positivity)

set_option maxHeartbeats 1000000 in
-- The polynomial expansion has many summands; raise the heartbeat limit.
theorem norm_strang_step_third_le (a b : A) {T ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T) :
    ‖NormedSpace.exp ((ε / 2) • a) * NormedSpace.exp (ε • b)
        * NormedSpace.exp ((ε / 2) • a)
        - NormedSpace.exp (ε • (a + b))‖
      ≤ strangStepThirdCoefficient a b T * ε ^ 3 := by
  set c : ℝ := ‖a‖ + ‖b‖ + 1 with hc
  have hcpos : (0 : ℝ) < c := by
    rw [hc]; nlinarith [norm_nonneg a, norm_nonneg b]
  set P : A := (ε / 2) • a with hPdef
  set Q : A := ε • b with hQdef
  set ρ : ℝ := ε * c with hρdef
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hP : ‖P‖ ≤ ρ := by
    rw [hPdef, norm_smul, hρdef, hc, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
    nlinarith [norm_nonneg a, norm_nonneg b, hε0]
  have hQ : ‖Q‖ ≤ ρ := by
    rw [hQdef, norm_smul, hρdef, hc, Real.norm_eq_abs, abs_of_nonneg hε0]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hsum : P + Q + P = ε • (a + b) := by
    rw [hPdef, hQdef, smul_add]
    have h1 : (ε / 2) • a + (ε / 2) • a = ε • a := by
      rw [← add_smul]; congr 1; ring
    calc (ε / 2) • a + ε • b + (ε / 2) • a
        = ((ε / 2) • a + (ε / 2) • a) + ε • b := by abel
      _ = ε • a + ε • b := by rw [h1]
  have hstep := norm_strang_exp_third_le P Q hP hQ hρ0
  rw [hsum] at hstep
  have hle : 4000 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ)
      ≤ strangStepThirdCoefficient a b T * ε ^ 3 := by
    have hc0 : 0 ≤ c := hcpos.le
    have hρle : ρ ≤ T * c := by
      rw [hρdef]; exact mul_le_mul_of_nonneg_right hεT hc0
    have hpow : (1 + ρ) ^ 4 ≤ (1 + T * c) ^ 4 := by
      refine pow_le_pow_left₀ (by linarith) ?_ 4
      linarith
    have hexp : Real.exp (4 * ρ) ≤ Real.exp (4 * (T * c)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hρcube : ρ ^ 3 = ε ^ 3 * c ^ 3 := by rw [hρdef]; ring
    have hbase : 4000 * ρ ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ)
        = ε ^ 3 * (4000 * c ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ)) := by
      rw [hρcube]; ring
    rw [hbase]
    unfold strangStepThirdCoefficient
    change ε ^ 3 * (4000 * c ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ))
        ≤ (4000 * c ^ 3 * (1 + T * c) ^ 4 * Real.exp (4 * (T * c))) * ε ^ 3
    rw [mul_comm _ (ε ^ 3)]
    have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε0 3
    have hmain : 4000 * c ^ 3 * (1 + ρ) ^ 4 * Real.exp (4 * ρ)
        ≤ 4000 * c ^ 3 * (1 + T * c) ^ 4 * Real.exp (4 * (T * c)) := by
      have h40 : 0 ≤ 4000 * c ^ 3 := by positivity
      have hstep1 : 4000 * c ^ 3 * (1 + ρ) ^ 4
          ≤ 4000 * c ^ 3 * (1 + T * c) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow h40
      exact mul_le_mul hstep1 hexp (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left hmain hε3
  exact hstep.trans hle

set_option maxHeartbeats 1000000 in
-- The polynomial expansion has many summands; raise the heartbeat limit.
theorem strang_product_norm_le_third (a b : A) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ‖(NormedSpace.exp ((T / (N : ℝ) / 2) • a) * NormedSpace.exp ((T / (N : ℝ)) • b)
        * NormedSpace.exp ((T / (N : ℝ) / 2) • a)) ^ N
        - NormedSpace.exp (T • (a + b))‖
      ≤ strangErrorThirdConstant a b T * T ^ 3 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set ε : ℝ := T / (N : ℝ) with hεdef
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hεT : ε ≤ T := by
    rw [hεdef, div_le_iff₀ hNpos]
    nlinarith [hT, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  set P : A := (ε / 2) • a with hPdef
  set Q : A := ε • b with hQdef
  set S : A := NormedSpace.exp P * NormedSpace.exp Q * NormedSpace.exp P with hS
  set Y : A := NormedSpace.exp (ε • (a + b)) with hY
  set c : ℝ := ‖a‖ + ‖b‖ + 1 with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hεc0 : 0 ≤ ε * c := mul_nonneg hε0 hc0
  have hPnorm : ‖P‖ ≤ ε * c := by
    rw [hPdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2),
      hc]
    nlinarith [norm_nonneg a, norm_nonneg b, hε0]
  have hQnorm : ‖Q‖ ≤ ε * c := by
    rw [hQdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0, hc]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hPa : ‖P‖ ≤ ε * ‖a‖ / 2 := by
    rw [hPdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
    ring_nf
    exact le_of_eq (by ring)
  have hQb : ‖Q‖ ≤ ε * ‖b‖ := by
    rw [hQdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
  have hExpPa : ‖NormedSpace.exp P‖ ≤ Real.exp (ε * ‖a‖ / 2) :=
    (BookProof.TrotterProduct.norm_exp_le P).trans (Real.exp_le_exp.mpr hPa)
  have hExpQb : ‖NormedSpace.exp Q‖ ≤ Real.exp (ε * ‖b‖) :=
    (BookProof.TrotterProduct.norm_exp_le Q).trans (Real.exp_le_exp.mpr hQb)
  have hSle : ‖S‖ ≤ Real.exp (ε * c) := by
    have h1 : ‖S‖ ≤ ‖NormedSpace.exp P‖ * ‖NormedSpace.exp Q‖ * ‖NormedSpace.exp P‖ := by
      rw [hS]
      calc ‖NormedSpace.exp P * NormedSpace.exp Q * NormedSpace.exp P‖
          ≤ ‖NormedSpace.exp P * NormedSpace.exp Q‖ * ‖NormedSpace.exp P‖ := norm_mul_le _ _
        _ ≤ (‖NormedSpace.exp P‖ * ‖NormedSpace.exp Q‖) * ‖NormedSpace.exp P‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    calc ‖S‖ ≤ Real.exp (ε * ‖a‖ / 2) * Real.exp (ε * ‖b‖)
            * Real.exp (ε * ‖a‖ / 2) := by
          refine h1.trans ?_
          exact mul_le_mul (mul_le_mul hExpPa hExpQb (norm_nonneg _) (Real.exp_pos _).le)
            hExpPa (norm_nonneg _) (by positivity)
      _ = Real.exp (ε * (‖a‖ + ‖b‖)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (ε * c) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hc]
          nlinarith [hε0, norm_nonneg a, norm_nonneg b]
  have hYle : ‖Y‖ ≤ Real.exp (ε * c) := by
    rw [hY]
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have hQ2 : ‖ε • (a + b)‖ ≤ ε * c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0, hc]
      nlinarith [hε0, htri, norm_nonneg a, norm_nonneg b]
    exact (BookProof.TrotterProduct.norm_exp_le _).trans (Real.exp_le_exp.mpr hQ2)
  have hstep : ‖S - Y‖ ≤ strangStepThirdCoefficient a b T * ε ^ 3 := by
    rw [hS, hY, hPdef, hQdef]
    have hsum : (ε / 2) • a + ε • b + (ε / 2) • a = ε • (a + b) := by
      rw [smul_add]
      have h1 : (ε / 2) • a + (ε / 2) • a = ε • a := by
        rw [← add_smul]; congr 1; ring
      calc (ε / 2) • a + ε • b + (ε / 2) • a
          = ((ε / 2) • a + (ε / 2) • a) + ε • b := by abel
        _ = ε • a + ε • b := by rw [h1]
    have h := norm_strang_step_third_le a b hε0 hεT
    -- h has exp((ε/2)•a) * exp(ε•b) * exp((ε/2)•a) - exp(ε•(a+b))
    exact h
  have hYpow : Y ^ N = NormedSpace.exp (T • (a + b)) := by
    rw [hY, ← NormedSpace.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h2 : (N : ℝ) * ε = T := by rw [hεdef]; field_simp
    rw [h2]
  have htelesc := BookProof.TrotterProduct.norm_pow_sub_pow_le hSle hYle N
  have hM : (Real.exp (ε * c)) ^ (N - 1) ≤ Real.exp (T * c) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN]; norm_num
    rw [hNsub]
    have hle : ((N : ℝ) - 1) * ε ≤ T := by
      rw [hεdef]
      rw [show ((N : ℝ) - 1) * (T / (N : ℝ)) = T * (((N : ℝ) - 1) / (N : ℝ)) by ring]
      have hratio : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; linarith
      nlinarith [hT, hratio]
    calc ((N : ℝ) - 1) * (ε * c) = (((N : ℝ) - 1) * ε) * c := by ring
      _ ≤ T * c := mul_le_mul_of_nonneg_right hle hc0
  have hkey : ‖S ^ N - Y ^ N‖ ≤ strangErrorThirdConstant a b T * T ^ 3 / (N : ℝ) ^ 2 := by
    calc ‖S ^ N - Y ^ N‖ ≤ (N : ℝ) * ‖S - Y‖ * (Real.exp (ε * c)) ^ (N - 1) := htelesc
      _ ≤ (N : ℝ) * ‖S - Y‖ * Real.exp (T * c) := by
          refine mul_le_mul_of_nonneg_left hM ?_
          positivity
      _ ≤ (N : ℝ) * (strangStepThirdCoefficient a b T * ε ^ 3) * Real.exp (T * c) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = strangErrorThirdConstant a b T * T ^ 3 / (N : ℝ) ^ 2 := by
          unfold strangErrorThirdConstant
          rw [hεdef, hc]
          field_simp
  rw [hYpow] at hkey
  simpa [hS, hPdef, hQdef, hεdef] using hkey

theorem strang_heat_norm_le_third (a b : A) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ‖(NormedSpace.exp ((-(T / (N : ℝ) / 2)) • a) * NormedSpace.exp ((-(T / (N : ℝ))) • b)
        * NormedSpace.exp ((-(T / (N : ℝ) / 2)) • a)) ^ N
        - NormedSpace.exp ((-T) • (a + b))‖
      ≤ strangErrorThirdConstant (-a) (-b) T * T ^ 3 / (N : ℝ) ^ 2 := by
  have h := strang_product_norm_le_third (-a) (-b) hT hN
  have h1 : ∀ N : ℕ, (-(T / (N : ℝ) / 2)) • (-a) = (T / (N : ℝ) / 2) • a := by
    intro N; rw [neg_smul, smul_neg, neg_neg]
  have h2 : ∀ N : ℕ, (-(T / (N : ℝ))) • (-b) = (T / (N : ℝ)) • b := by
    intro N; rw [neg_smul, smul_neg, neg_neg]
  have h3 : (-T) • (-a + -b) = T • (a + b) := by
    rw [← neg_add, smul_neg, neg_smul, neg_neg]
  simpa [h1, h2, h3] using h


/-! ## The Strang step estimate for the non-negative semigroup -/

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Nontrivial F]

noncomputable local instance : NormedAlgebra ℚ (F →L[ℂ] F) :=
  NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)

/-- The explicit constant in the Strang step estimate. -/
noncomputable def strangStepCoefficient (a b : F →L[ℂ] F) (T : ℝ) : ℝ :=
  let c := ‖a‖ + ‖b‖ + 1
  10 * c ^ 2 * (1 + T * c) ^ 2 * Real.exp (2 * (T * c)) * Real.exp (T * c)
    + 40 * c ^ 2 * (1 + 2 * (T * c)) ^ 2 * Real.exp (4 * (T * c))

omit [CompleteSpace F] [Nontrivial F] in
/-- The explicit Strang step constant is nonnegative for nonnegative total time. -/
theorem strangStepCoefficient_nonneg (a b : F →L[ℂ] F) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ strangStepCoefficient a b T := by
  unfold strangStepCoefficient
  have hc : 0 ≤ ‖a‖ + ‖b‖ + 1 := by positivity
  have hTc : 0 ≤ T * (‖a‖ + ‖b‖ + 1) := mul_nonneg hT hc
  positivity

/-- **The Strang operator step estimate**: for `0 ≤ ε ≤ T`, the symmetric product differs from
the exponential of the full generator by at most `strangStepCoefficient a b T · ε²`. -/
theorem strang_local_le (a b : F →L[ℂ] F) {T ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T) :
    ‖BookProof.NonnegSemigroup.expNeg a (ε / 2) * BookProof.NonnegSemigroup.expNeg b ε
        * BookProof.NonnegSemigroup.expNeg a (ε / 2)
      - BookProof.NonnegSemigroup.expNeg (a + b) ε‖
      ≤ strangStepCoefficient a b T * ε ^ 2 := by
  set c : ℝ := ‖a‖ + ‖b‖ + 1 with hc
  have hcpos : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [norm_nonneg a, norm_nonneg b]
  set X : F →L[ℂ] F := (-(ε / 2)) • a with hX
  set Y : F →L[ℂ] F := (-ε) • b with hY
  set W : F →L[ℂ] F := X + Y with hW
  have hXle : ‖X‖ ≤ ε * c := by
    rw [hX, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2), hc]
    nlinarith [norm_nonneg a, norm_nonneg b, hε0]
  have hYle : ‖Y‖ ≤ ε * c := by
    rw [hY, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hε0, hc]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hWle : ‖W‖ ≤ 2 * (ε * c) := by
    have h1 : ‖W‖ ≤ ‖X‖ + ‖Y‖ := by rw [hW]; exact norm_add_le X Y
    linarith
  have hεc0 : (0 : ℝ) ≤ ε * c := by positivity
  have hEs : BookProof.NonnegSemigroup.expNeg a (ε / 2) = NormedSpace.exp X := by
    rw [hX]
    rfl
  have hEt : BookProof.NonnegSemigroup.expNeg b ε = NormedSpace.exp Y := by
    rw [hY]
    rfl
  have hWX : W + X = (-ε) • (a + b) := by
    rw [hW, hX, hY]
    module
  have hSs : BookProof.NonnegSemigroup.expNeg (a + b) ε = NormedSpace.exp (W + X) := by
    rw [BookProof.NonnegSemigroup.expNeg, hWX]
  have hdecomp : NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X
      - NormedSpace.exp (W + X)
      = (NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp W) * NormedSpace.exp X
        + (NormedSpace.exp W * NormedSpace.exp X - NormedSpace.exp (W + X)) := by
    noncomm_ring
  have h1 : ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp W‖
      ≤ 10 * (ε * c) ^ 2 * (1 + ε * c) ^ 2 * Real.exp (2 * (ε * c)) := by
    have h := norm_exp_mul_exp_sub_exp_add_le X Y hXle hYle hεc0
    rwa [← hW] at h
  have hXabs : ‖NormedSpace.exp X‖ ≤ Real.exp (ε * c) :=
    (BookProof.TrotterProduct.norm_exp_le X).trans (Real.exp_le_exp.mpr hXle)
  have h2 : ‖NormedSpace.exp W * NormedSpace.exp X - NormedSpace.exp (W + X)‖
      ≤ 10 * (2 * (ε * c)) ^ 2 * (1 + 2 * (ε * c)) ^ 2 * Real.exp (2 * (2 * (ε * c))) :=
    norm_exp_mul_exp_sub_exp_add_le W X hWle (hXle.trans (by linarith)) (by linarith)
  have hle : ε * c ≤ T * c := mul_le_mul_of_nonneg_right hεT hcpos.le
  have hcoef1 : 10 * c ^ 2 * (1 + ε * c) ^ 2 * Real.exp (2 * (ε * c)) * Real.exp (ε * c)
      ≤ 10 * c ^ 2 * (1 + T * c) ^ 2 * Real.exp (2 * (T * c)) * Real.exp (T * c) := by
    have hp : (1 + ε * c) ^ 2 ≤ (1 + T * c) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have he1 : Real.exp (2 * (ε * c)) ≤ Real.exp (2 * (T * c)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (ε * c) ≤ Real.exp (T * c) := Real.exp_le_exp.mpr hle
    have h10 : (0 : ℝ) ≤ 10 * c ^ 2 := by positivity
    have hstep1 : 10 * c ^ 2 * (1 + ε * c) ^ 2 ≤ 10 * c ^ 2 * (1 + T * c) ^ 2 :=
      mul_le_mul_of_nonneg_left hp h10
    have hstep2 : 10 * c ^ 2 * (1 + ε * c) ^ 2 * Real.exp (2 * (ε * c))
        ≤ 10 * c ^ 2 * (1 + T * c) ^ 2 * Real.exp (2 * (T * c)) :=
      mul_le_mul hstep1 he1 (Real.exp_pos _).le (by positivity)
    exact mul_le_mul hstep2 he2 (Real.exp_pos _).le (by positivity)
  have hcoef2 : 40 * c ^ 2 * (1 + 2 * (ε * c)) ^ 2 * Real.exp (4 * (ε * c))
      ≤ 40 * c ^ 2 * (1 + 2 * (T * c)) ^ 2 * Real.exp (4 * (T * c)) := by
    have hp : (1 + 2 * (ε * c)) ^ 2 ≤ (1 + 2 * (T * c)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have he : Real.exp (4 * (ε * c)) ≤ Real.exp (4 * (T * c)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h40 : (0 : ℝ) ≤ 40 * c ^ 2 := by positivity
    have hstep : 40 * c ^ 2 * (1 + 2 * (ε * c)) ^ 2 ≤ 40 * c ^ 2 * (1 + 2 * (T * c)) ^ 2 :=
      mul_le_mul_of_nonneg_left hp h40
    exact mul_le_mul hstep he (Real.exp_pos _).le (by positivity)
  have hmid : 10 * (2 * (ε * c)) ^ 2 * (1 + 2 * (ε * c)) ^ 2 * Real.exp (2 * (2 * (ε * c)))
      = 40 * c ^ 2 * (1 + 2 * (ε * c)) ^ 2 * Real.exp (4 * (ε * c)) * ε ^ 2 := by
    rw [show 2 * (2 * (ε * c)) = 4 * (ε * c) by ring]
    ring
  have hmain : ‖BookProof.NonnegSemigroup.expNeg a (ε / 2) * BookProof.NonnegSemigroup.expNeg b ε
      * BookProof.NonnegSemigroup.expNeg a (ε / 2)
      - BookProof.NonnegSemigroup.expNeg (a + b) ε‖
      ≤ strangStepCoefficient a b T * ε ^ 2 := by
    calc ‖BookProof.NonnegSemigroup.expNeg a (ε / 2) * BookProof.NonnegSemigroup.expNeg b ε
          * BookProof.NonnegSemigroup.expNeg a (ε / 2)
          - BookProof.NonnegSemigroup.expNeg (a + b) ε‖
        = ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X
            - NormedSpace.exp (W + X)‖ := by rw [hEs, hEt, hSs]
      _ = ‖(NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp W) * NormedSpace.exp X
            + (NormedSpace.exp W * NormedSpace.exp X - NormedSpace.exp (W + X))‖ := by
          rw [hdecomp]
      _ ≤ ‖(NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp W) * NormedSpace.exp X‖
            + ‖NormedSpace.exp W * NormedSpace.exp X - NormedSpace.exp (W + X)‖ := norm_add_le _ _
      _ ≤ ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp W‖ * ‖NormedSpace.exp X‖
            + ‖NormedSpace.exp W * NormedSpace.exp X - NormedSpace.exp (W + X)‖ := by
          exact add_le_add (norm_mul_le _ _) le_rfl
      _ ≤ 10 * (ε * c) ^ 2 * (1 + ε * c) ^ 2 * Real.exp (2 * (ε * c)) * Real.exp (ε * c)
            + 10 * (2 * (ε * c)) ^ 2 * (1 + 2 * (ε * c)) ^ 2
              * Real.exp (2 * (2 * (ε * c))) := by
          exact add_le_add (mul_le_mul h1 hXabs (norm_nonneg _) (by positivity)) h2
      _ = ε ^ 2 * (10 * c ^ 2 * (1 + ε * c) ^ 2 * Real.exp (2 * (ε * c)) * Real.exp (ε * c)
            + 40 * c ^ 2 * (1 + 2 * (ε * c)) ^ 2 * Real.exp (4 * (ε * c))) := by
          rw [hmid]
          ring
      _ ≤ ε ^ 2 * (10 * c ^ 2 * (1 + T * c) ^ 2 * Real.exp (2 * (T * c)) * Real.exp (T * c)
            + 40 * c ^ 2 * (1 + 2 * (T * c)) ^ 2 * Real.exp (4 * (T * c))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
          exact add_le_add hcoef1 hcoef2
      _ = strangStepCoefficient a b T * ε ^ 2 := by
          unfold strangStepCoefficient
          ring
  exact hmain

/-- **Chernoff's product formula for the symmetric slicing.**  For bounded non-negative `a`,
`b`, the `n`-fold Strang product with `ε = T/n` converges strongly to the non-negative
semigroup of `a + b`. -/
theorem strang_product_tendsto (a b : F →L[ℂ] F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {T : ℝ} (hT : 0 ≤ T) (x : F) :
    Tendsto (fun n : ℕ =>
        ((BookProof.DuhamelEstimate.expNegR a (T / (n : ℝ) / 2)
          * BookProof.DuhamelEstimate.expNegR b (T / (n : ℝ))
          * BookProof.DuhamelEstimate.expNegR a (T / (n : ℝ) / 2)) ^ n) x)
      atTop (𝓝 (BookProof.DuhamelEstimate.expNegR (a + b) T x)) := by
  have hSmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      BookProof.DuhamelEstimate.expNegR (a + b) (s + t)
        = BookProof.DuhamelEstimate.expNegR (a + b) s
          * BookProof.DuhamelEstimate.expNegR (a + b) t :=
    fun s t _ _ => BookProof.DuhamelEstimate.expNegR_add (a + b) s t
  have hS : ∀ t : ℝ, 0 ≤ t → ‖BookProof.DuhamelEstimate.expNegR (a + b) t‖ ≤ 1 :=
    fun t ht => BookProof.DuhamelEstimate.norm_expNegR_le (add_nonneg ha hb) ht
  have hE : ∀ t : ℝ, 0 ≤ t →
      ‖BookProof.DuhamelEstimate.expNegR a (t / 2) * BookProof.DuhamelEstimate.expNegR b t
        * BookProof.DuhamelEstimate.expNegR a (t / 2)‖ ≤ 1 := by
    intro t ht
    have h1 : ‖BookProof.DuhamelEstimate.expNegR a (t / 2)‖ ≤ 1 :=
      BookProof.DuhamelEstimate.norm_expNegR_le ha (by linarith)
    have h2 : ‖BookProof.DuhamelEstimate.expNegR b t‖ ≤ 1 :=
      BookProof.DuhamelEstimate.norm_expNegR_le hb ht
    have h3 : ‖BookProof.DuhamelEstimate.expNegR a (t / 2)
        * BookProof.DuhamelEstimate.expNegR b t‖ ≤ 1 := by
      calc ‖BookProof.DuhamelEstimate.expNegR a (t / 2)
            * BookProof.DuhamelEstimate.expNegR b t‖
          ≤ ‖BookProof.DuhamelEstimate.expNegR a (t / 2)‖
            * ‖BookProof.DuhamelEstimate.expNegR b t‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 1 := mul_one 1
    calc ‖BookProof.DuhamelEstimate.expNegR a (t / 2) * BookProof.DuhamelEstimate.expNegR b t
          * BookProof.DuhamelEstimate.expNegR a (t / 2)‖
        ≤ ‖BookProof.DuhamelEstimate.expNegR a (t / 2)
            * BookProof.DuhamelEstimate.expNegR b t‖
          * ‖BookProof.DuhamelEstimate.expNegR a (t / 2)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul h3 h1 (by positivity) (by norm_num)
      _ = 1 := mul_one 1
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ y : F,
      ‖BookProof.DuhamelEstimate.expNegR (a + b) t y
          - (BookProof.DuhamelEstimate.expNegR a (t / 2)
            * BookProof.DuhamelEstimate.expNegR b t
            * BookProof.DuhamelEstimate.expNegR a (t / 2)) y‖
        ≤ strangStepCoefficient a b T * t ^ 2 * ‖y‖ := by
    intro t ht htT y
    have hpt : BookProof.DuhamelEstimate.expNegR (a + b) t y
          - (BookProof.DuhamelEstimate.expNegR a (t / 2)
            * BookProof.DuhamelEstimate.expNegR b t
            * BookProof.DuhamelEstimate.expNegR a (t / 2)) y
        = -((BookProof.NonnegSemigroup.expNeg a (t / 2) * BookProof.NonnegSemigroup.expNeg b t
            * BookProof.NonnegSemigroup.expNeg a (t / 2)
            - BookProof.NonnegSemigroup.expNeg (a + b) t) y) := by
      simp [BookProof.DuhamelEstimate.expNegR, ContinuousLinearMap.mul_apply, neg_sub]
    have hnorm : ‖BookProof.NonnegSemigroup.expNeg a (t / 2)
        * BookProof.NonnegSemigroup.expNeg b t
        * BookProof.NonnegSemigroup.expNeg a (t / 2)
        - BookProof.NonnegSemigroup.expNeg (a + b) t‖ ≤ strangStepCoefficient a b T * t ^ 2 :=
      strang_local_le a b ht htT
    rw [hpt, norm_neg]
    calc ‖(BookProof.NonnegSemigroup.expNeg a (t / 2) * BookProof.NonnegSemigroup.expNeg b t
          * BookProof.NonnegSemigroup.expNeg a (t / 2)
          - BookProof.NonnegSemigroup.expNeg (a + b) t) y‖
        ≤ ‖BookProof.NonnegSemigroup.expNeg a (t / 2) * BookProof.NonnegSemigroup.expNeg b t
            * BookProof.NonnegSemigroup.expNeg a (t / 2)
            - BookProof.NonnegSemigroup.expNeg (a + b) t‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ strangStepCoefficient a b T * t ^ 2 * ‖y‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg y)
  have hC : (0 : ℝ) ≤ strangStepCoefficient a b T := by
    rw [strangStepCoefficient]
    positivity
  exact BookProof.TrotterStrong.trotter_strong_of_contraction
    (fun t => BookProof.DuhamelEstimate.expNegR (a + b) t)
    (fun t => BookProof.DuhamelEstimate.expNegR a (t / 2)
      * BookProof.DuhamelEstimate.expNegR b t
      * BookProof.DuhamelEstimate.expNegR a (t / 2))
    (BookProof.DuhamelEstimate.expNegR_zero (a + b)) hSmul hS hE hT hC hstep x

end Hilbert

section HilbertThird

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Nontrivial F]

theorem strang_local_third_le (a b : F →L[ℂ] F) {T ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T) :
    ‖BookProof.NonnegSemigroup.expNeg a (ε / 2) * BookProof.NonnegSemigroup.expNeg b ε
        * BookProof.NonnegSemigroup.expNeg a (ε / 2)
      - BookProof.NonnegSemigroup.expNeg (a + b) ε‖
      ≤ strangStepThirdCoefficient (-a) (-b) T * ε ^ 3 := by
  have h := norm_strang_step_third_le (-a) (-b) hε0 hεT
  have h1 : (ε / 2) • (-a) = (-(ε / 2)) • a := by rw [smul_neg, neg_smul]
  have h2 : ε • (-b) = (-ε) • b := by rw [smul_neg, neg_smul]
  have h3 : ε • ((-a) + (-b)) = (-ε) • (a + b) := by
    rw [show -a + -b = -(a + b) by abel, smul_neg, neg_smul]
  have hs : BookProof.NonnegSemigroup.expNeg a (ε / 2)
        * BookProof.NonnegSemigroup.expNeg b ε
        * BookProof.NonnegSemigroup.expNeg a (ε / 2)
      = NormedSpace.exp ((ε / 2) • (-a)) * NormedSpace.exp (ε • (-b))
        * NormedSpace.exp ((ε / 2) • (-a)) := by
    simp only [BookProof.NonnegSemigroup.expNeg, h1, h2]
  have ht : BookProof.NonnegSemigroup.expNeg (a + b) ε
      = NormedSpace.exp (ε • ((-a) + (-b))) := by
    simp only [BookProof.NonnegSemigroup.expNeg, h3]
  simpa [hs, ht] using h

theorem strang_product_expNeg_norm_le_third (a b : F →L[ℂ] F) {T : ℝ} (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(BookProof.NonnegSemigroup.expNeg a (T / (N : ℝ) / 2)
        * BookProof.NonnegSemigroup.expNeg b (T / (N : ℝ))
        * BookProof.NonnegSemigroup.expNeg a (T / (N : ℝ) / 2)) ^ N
      - BookProof.NonnegSemigroup.expNeg (a + b) T‖
      ≤ strangErrorThirdConstant (-a) (-b) T * T ^ 3 / (N : ℝ) ^ 2 := by
  have h := strang_product_norm_le_third (-a) (-b) hT hN
  have h1 : (T / (N : ℝ) / 2) • (-a) = (-(T / (N : ℝ) / 2)) • a := by
    rw [smul_neg, neg_smul]
  have h2 : (T / (N : ℝ)) • (-b) = (-(T / (N : ℝ))) • b := by
    rw [smul_neg, neg_smul]
  have h3 : T • ((-a) + (-b)) = (-T) • (a + b) := by
    rw [show -a + -b = -(a + b) by abel, smul_neg, neg_smul]
  have hs : BookProof.NonnegSemigroup.expNeg a (T / (N : ℝ) / 2)
        * BookProof.NonnegSemigroup.expNeg b (T / (N : ℝ))
        * BookProof.NonnegSemigroup.expNeg a (T / (N : ℝ) / 2)
      = NormedSpace.exp ((T / (N : ℝ) / 2) • (-a))
        * NormedSpace.exp ((T / (N : ℝ)) • (-b))
        * NormedSpace.exp ((T / (N : ℝ) / 2) • (-a)) := by
    simp only [BookProof.NonnegSemigroup.expNeg, h1, h2]
  have ht : BookProof.NonnegSemigroup.expNeg (a + b) T
      = NormedSpace.exp (T • ((-a) + (-b))) := by
    simp only [BookProof.NonnegSemigroup.expNeg, h3]
  simpa [hs, ht] using h

end HilbertThird

end BookProof.StrangOperator
