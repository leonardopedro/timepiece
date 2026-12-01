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
* `strang_local_le` — **the Strang operator step estimate**:
  `‖e^{-εa/2} e^{-εb} e^{-εa/2} − e^{-ε(a+b)}‖ ≤ K(a,b,T) ε²` for `0 ≤ ε ≤ T`.  The proof
  splits the defect as `Δ(X,Y)e^X + Δ(X+Y,X)` with `X = -(ε/2)a`, `Y = -εb`, and bounds each
  half by `norm_exp_mul_exp_sub_exp_add_le`.
* `strang_product_tendsto` — Chernoff's product formula for the symmetric slicing:
  `(e^{-εa/2} e^{-εb} e^{-εa/2})^n x → e^{-T(a+b)}x` at `ε = T/n`, for non-negative bounded
  `a`, `b`.

## Boundary

Two things are deliberately not claimed.

1. **The step estimate is second order (`ε²`), not third order (`ε³`).**  Strang's splitting
   is a second-order scheme: its one-step defect is genuinely `O(ε³)` because the two leading
   commutator terms `½[X,Y]` and `½[X+Y,X] = −½[X,Y]` cancel.  Extracting that cancellation
   requires the expansion `e^z = 1 + z + ½z² + O(z³)` and the algebraic identity
   `PQ + ½P² + ½Q² − ½(P+Q)² = ½[P,Q]`, whose scalar coefficients are distributed over
   products in a way that `noncomm_ring`/`module` do not normalize; that refinement is not
   formalized here.  Consequently the global rate obtained from this estimate is the same
   `O(1/N)` as the unsymmetric product, and the theorem below establishes *consistency* of the
   symmetric slicing, not its second-order global accuracy.
2. The generators are **bounded** (`a, b : F →L[ℂ] F`), so no domain or form-sum question
   arises; `ChapterDuhamelEstimate` records the unbounded boundary.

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

omit [CompleteSpace F] in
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

end BookProof.StrangOperator
