import Mathlib
import BookProof.OSReconstruction.ChapterTrotterProduct
import BookProof.OSReconstruction.ChapterTrotterStrong
import BookProof.ChapterNonnegSemigroup

/-!
# Chapter DuhamelEstimate — the one-step Duhamel estimate and its Chernoff instantiation (H2)

`ChapterTrotterStrong` reduced the unbounded Lie–Trotter problem to a single hypothesis:
a `O(t²)` estimate for one Duhamel step, `‖e^{-t(h₀+V)}x − e^{-th₀}e^{-tV}x‖ ≤ C t² ‖x‖`.
This module supplies that estimate in the case the perturbation is **bounded**, makes the
constant explicit, and then instantiates Chernoff's product formula
(`TrotterStrong.trotter_strong_of_contraction`) with the non-negative semigroup
`NonnegSemigroup.expNeg` of `ChapterNonnegSemigroup`.

## Contents

* `duhamelStepCoefficient` — an explicit constant `K(a, b, T)`.
* `duhamel_bounded_one_step` — **the Duhamel one-step estimate** for bounded `a, b`:
  `‖e^{-ε(a+b)} − e^{-εa}e^{-εb}‖ ≤ K(a, b, T) · ε²` for `0 ≤ ε ≤ T`, with no
  commutativity assumption.  The proof expands both sides through `e^z = 1 + z + R z`
  (the second-order remainder of `ChapterTrotterProduct`) and observes that the `ε¹` terms
  cancel identically and the `ε²` term is the single product `ε²ab`.
* `expNegR` — the non-negative semigroup `e^{-ta}` of `ChapterNonnegSemigroup` read as an
  operator on the real vector space `F`, together with `expNegR_zero`, `expNegR_add`,
  `norm_expNegR_le` (contraction) and `norm_expNegR_duhamel` (the step estimate in the
  Hilbert-space setting).
* `trotter_expNeg_bounded_perturbation` — **Chernoff instantiation**: for bounded
  non-negative `a` and `b`, `(e^{-εa}e^{-εb})^n x → e^{-t(a+b)}x` at `ε = t/n`, i.e. the
  non-negative semigroup of the perturbed generator is the strong limit of the sliced
  product.  `trotter_expNeg_bounded_perturbation_norm_le` states the rate
  `K(a, b, t) t² / n` explicitly.

## Boundary

The perturbation is **bounded** (`b : F →L[ℂ] F`), so `a + b` is again a generator with a
bounded exponential and the form sum coincides with the operator sum.  The genuinely
unbounded statement — `V` an unbounded multiplication operator on the core of `h₀` —
needs two inputs that are not available here: the Duhamel estimate on `dom(h₀)`
(`ChapterNonnegSemigroup`'s Yosida construction gives only the first-order rate
`t·o(1)` on the domain, not a uniform `C t²` bound) and Kato's identification of the
form-sum generator.  Nothing here constructs a path measure or claims reflection
positivity.  Axioms are `propext`, `Classical.choice`, `Quot.sound` only.
-/

noncomputable section

namespace BookProof.DuhamelEstimate

open Filter Topology
open scoped Topology

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- The explicit constant in the one-step Duhamel estimate.  All seven summands are the
`ε²`-coefficients of the seven terms the expansion produces. -/
noncomputable def duhamelStepCoefficient (a b : A) (T : ℝ) : ℝ :=
  ‖a‖ * ‖b‖
    + ‖a‖ ^ 2 * Real.exp (T * ‖a‖)
    + ‖b‖ ^ 2 * Real.exp (T * ‖b‖)
    + ‖a + b‖ ^ 2 * Real.exp (T * ‖a + b‖)
    + T * ‖a‖ ^ 2 * ‖b‖ * Real.exp (T * ‖a‖)
    + T * ‖a‖ * ‖b‖ ^ 2 * Real.exp (T * ‖b‖)
    + T ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖) * (‖b‖ ^ 2 * Real.exp (T * ‖b‖))

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- The Duhamel step constant is non-negative. -/
theorem duhamelStepCoefficient_nonneg (a b : A) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ duhamelStepCoefficient a b T := by
  unfold duhamelStepCoefficient
  repeat' apply add_nonneg
  all_goals positivity

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Triangle inequality for six subtractions and one addition. -/
private lemma norm_sub_six_add_le (a1 a2 a3 a4 a5 a6 a7 : A) :
    ‖a1 - a2 - a3 - a4 - a5 - a6 + a7‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := by
  have h1 := norm_add_le (a1 - a2 - a3 - a4 - a5 - a6) a7
  have h2 := norm_sub_le (a1 - a2 - a3 - a4 - a5) a6
  have h3 := norm_sub_le (a1 - a2 - a3 - a4) a5
  have h4 := norm_sub_le (a1 - a2 - a3) a4
  have h5 := norm_sub_le (a1 - a2) a3
  have h6 := norm_sub_le a1 a2
  linarith

omit [NormOneClass A] in
/-- **The Duhamel one-step estimate.**  For bounded `a`, `b` and `0 ≤ ε ≤ T`, the defect of
one Duhamel step is at most `duhamelStepCoefficient a b T · ε²`.  No commutativity of `a` and
`b` is assumed: the second-order term `ε²ab` is precisely what the formula leaves behind. -/
theorem duhamel_bounded_one_step (a b : A) {T ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T) :
    ‖NormedSpace.exp (ε • (-a) + ε • (-b))
        - NormedSpace.exp (ε • (-a)) * NormedSpace.exp (ε • (-b))‖
      ≤ duhamelStepCoefficient a b T * ε ^ 2 := by
  set x : A := ε • (-a) with hxdef
  set y : A := ε • (-b) with hydef
  change ‖NormedSpace.exp (x + y) - NormedSpace.exp x * NormedSpace.exp y‖ ≤
    duhamelStepCoefficient a b T * ε ^ 2
  have hx : ‖x‖ = ε * ‖a‖ := by
    rw [hxdef, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hε0]
  have hy : ‖y‖ = ε * ‖b‖ := by
    rw [hydef, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hε0]
  have hxy : x + y = ε • (-(a + b)) := by
    rw [hxdef, hydef, ← smul_add, ← neg_add]
  set Rx : A := NormedSpace.exp x - 1 - x with hRxdef
  set Ry : A := NormedSpace.exp y - 1 - y with hRydef
  set Rz : A := NormedSpace.exp (x + y) - 1 - (x + y) with hRzdef
  have hT0 : 0 ≤ T := hε0.trans hεT
  have hRx : ‖Rx‖ ≤ ε ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖) := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le x
    calc ‖Rx‖ = ‖NormedSpace.exp x - 1 - x‖ := rfl
      _ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := h
      _ = (ε * ‖a‖) ^ 2 * Real.exp (ε * ‖a‖) := by rw [hx]
      _ ≤ ε ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖) := by
          have hee : Real.exp (ε * ‖a‖) ≤ Real.exp (T * ‖a‖) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg a])
          have hpos : (0 : ℝ) ≤ ε ^ 2 * ‖a‖ ^ 2 := by positivity
          calc (ε * ‖a‖) ^ 2 * Real.exp (ε * ‖a‖)
              = (ε ^ 2 * ‖a‖ ^ 2) * Real.exp (ε * ‖a‖) := by ring
            _ ≤ (ε ^ 2 * ‖a‖ ^ 2) * Real.exp (T * ‖a‖) :=
                mul_le_mul_of_nonneg_left hee hpos
  have hRy : ‖Ry‖ ≤ ε ^ 2 * ‖b‖ ^ 2 * Real.exp (T * ‖b‖) := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le y
    calc ‖Ry‖ = ‖NormedSpace.exp y - 1 - y‖ := rfl
      _ ≤ ‖y‖ ^ 2 * Real.exp ‖y‖ := h
      _ = (ε * ‖b‖) ^ 2 * Real.exp (ε * ‖b‖) := by rw [hy]
      _ ≤ ε ^ 2 * ‖b‖ ^ 2 * Real.exp (T * ‖b‖) := by
          have hee : Real.exp (ε * ‖b‖) ≤ Real.exp (T * ‖b‖) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg b])
          have hpos : (0 : ℝ) ≤ ε ^ 2 * ‖b‖ ^ 2 := by positivity
          calc (ε * ‖b‖) ^ 2 * Real.exp (ε * ‖b‖)
              = (ε ^ 2 * ‖b‖ ^ 2) * Real.exp (ε * ‖b‖) := by ring
            _ ≤ (ε ^ 2 * ‖b‖ ^ 2) * Real.exp (T * ‖b‖) :=
                mul_le_mul_of_nonneg_left hee hpos
  have hRz : ‖Rz‖ ≤ ε ^ 2 * ‖a + b‖ ^ 2 * Real.exp (T * ‖a + b‖) := by
    have h := BookProof.TrotterProduct.norm_exp_sub_one_sub_id_le (x + y)
    calc ‖Rz‖ = ‖NormedSpace.exp (x + y) - 1 - (x + y)‖ := rfl
      _ ≤ ‖x + y‖ ^ 2 * Real.exp ‖x + y‖ := h
      _ = (ε * ‖a + b‖) ^ 2 * Real.exp (ε * ‖a + b‖) := by
          rw [hxy, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hε0]
      _ ≤ ε ^ 2 * ‖a + b‖ ^ 2 * Real.exp (T * ‖a + b‖) := by
          have hee : Real.exp (ε * ‖a + b‖) ≤ Real.exp (T * ‖a + b‖) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (a + b)])
          have hpos : (0 : ℝ) ≤ ε ^ 2 * ‖a + b‖ ^ 2 := by positivity
          calc (ε * ‖a + b‖) ^ 2 * Real.exp (ε * ‖a + b‖)
              = (ε ^ 2 * ‖a + b‖ ^ 2) * Real.exp (ε * ‖a + b‖) := by ring
            _ ≤ (ε ^ 2 * ‖a + b‖ ^ 2) * Real.exp (T * ‖a + b‖) :=
                mul_le_mul_of_nonneg_left hee hpos
  have hxy_prod : ‖x * y‖ ≤ ε ^ 2 * (‖a‖ * ‖b‖) := by
    have h := norm_mul_le x y
    rw [hx, hy] at h
    have h1 : (ε * ‖a‖) * (ε * ‖b‖) = ε ^ 2 * (‖a‖ * ‖b‖) := by ring
    linarith [h, h1]
  have hxRy : ‖x * Ry‖ ≤ ε ^ 2 * (T * ‖a‖ * ‖b‖ ^ 2 * Real.exp (T * ‖b‖)) := by
    have hxe : ‖x‖ ≤ T * ‖a‖ := by rw [hx]; nlinarith [norm_nonneg a]
    calc ‖x * Ry‖ ≤ ‖x‖ * ‖Ry‖ := norm_mul_le _ _
      _ ≤ (T * ‖a‖) * (ε ^ 2 * ‖b‖ ^ 2 * Real.exp (T * ‖b‖)) :=
          mul_le_mul hxe hRy (norm_nonneg _) (by positivity)
      _ = ε ^ 2 * (T * ‖a‖ * ‖b‖ ^ 2 * Real.exp (T * ‖b‖)) := by ring
  have hRxy : ‖Rx * y‖ ≤ ε ^ 2 * (T * ‖a‖ ^ 2 * ‖b‖ * Real.exp (T * ‖a‖)) := by
    have hye : ‖y‖ ≤ T * ‖b‖ := by rw [hy]; nlinarith [norm_nonneg b]
    calc ‖Rx * y‖ ≤ ‖Rx‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ (ε ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖)) * (T * ‖b‖) :=
          mul_le_mul hRx hye (norm_nonneg _) (by positivity)
      _ = ε ^ 2 * (T * ‖a‖ ^ 2 * ‖b‖ * Real.exp (T * ‖a‖)) := by ring
  have hRxRy : ‖Rx * Ry‖ ≤ ε ^ 2 * (T ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖) *
      (‖b‖ ^ 2 * Real.exp (T * ‖b‖))) := by
    have hε2 : ε ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hε0 hεT 2
    have hpos : (0 : ℝ) ≤ ‖a‖ ^ 2 * Real.exp (T * ‖a‖) *
        (‖b‖ ^ 2 * Real.exp (T * ‖b‖)) := by positivity
    calc ‖Rx * Ry‖ ≤ ‖Rx‖ * ‖Ry‖ := norm_mul_le _ _
      _ ≤ (ε ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖)) *
            (ε ^ 2 * ‖b‖ ^ 2 * Real.exp (T * ‖b‖)) :=
          mul_le_mul hRx hRy (norm_nonneg _) (by positivity)
      _ = ε ^ 2 * ε ^ 2 * (‖a‖ ^ 2 * Real.exp (T * ‖a‖) *
            (‖b‖ ^ 2 * Real.exp (T * ‖b‖))) := by ring
      _ ≤ ε ^ 2 * (T ^ 2 * (‖a‖ ^ 2 * Real.exp (T * ‖a‖) *
            (‖b‖ ^ 2 * Real.exp (T * ‖b‖)))) := by
          rcases eq_or_lt_of_le hε0 with h | h
          · subst h; simp
          · have := mul_le_mul_of_nonneg_right hε2 hpos
            nlinarith
      _ = ε ^ 2 * (T ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖) *
            (‖b‖ ^ 2 * Real.exp (T * ‖b‖))) := by ring
  have hsplit : NormedSpace.exp (x + y) - NormedSpace.exp x * NormedSpace.exp y
      = - (x * y) - Rx - Ry - Rx * y - x * Ry - Rx * Ry + Rz := by
    have hxe : NormedSpace.exp x = 1 + x + Rx := by rw [hRxdef]; abel
    have hye : NormedSpace.exp y = 1 + y + Ry := by rw [hRydef]; abel
    have hze : NormedSpace.exp (x + y) = 1 + (x + y) + Rz := by rw [hRzdef]; abel
    rw [hxe, hye, hze]
    noncomm_ring
  have hK : duhamelStepCoefficient a b T * ε ^ 2
      = ε ^ 2 * (‖a‖ * ‖b‖)
        + ε ^ 2 * (‖a‖ ^ 2 * Real.exp (T * ‖a‖))
        + ε ^ 2 * (‖b‖ ^ 2 * Real.exp (T * ‖b‖))
        + ε ^ 2 * (‖a + b‖ ^ 2 * Real.exp (T * ‖a + b‖))
        + ε ^ 2 * (T * ‖a‖ ^ 2 * ‖b‖ * Real.exp (T * ‖a‖))
        + ε ^ 2 * (T * ‖a‖ * ‖b‖ ^ 2 * Real.exp (T * ‖b‖))
        + ε ^ 2 * (T ^ 2 * ‖a‖ ^ 2 * Real.exp (T * ‖a‖) *
            (‖b‖ ^ 2 * Real.exp (T * ‖b‖))) := by
    unfold duhamelStepCoefficient
    ring
  calc ‖NormedSpace.exp (x + y) - NormedSpace.exp x * NormedSpace.exp y‖
      = ‖- (x * y) - Rx - Ry - Rx * y - x * Ry - Rx * Ry + Rz‖ := by rw [hsplit]
    _ ≤ ‖x * y‖ + ‖Rx‖ + ‖Ry‖ + ‖Rx * y‖ + ‖x * Ry‖ + ‖Rx * Ry‖ + ‖Rz‖ := by
        simpa using norm_sub_six_add_le (- (x * y)) Rx Ry (Rx * y) (x * Ry) (Rx * Ry) Rz
    _ ≤ duhamelStepCoefficient a b T * ε ^ 2 := by
        rw [hK]
        linarith [hxy_prod, hRx, hRy, hRxRy, hRxy, hxRy, hRz]
    _ = duhamelStepCoefficient a b T * ε ^ 2 := rfl

/-! ## The non-negative semigroup as a real operator family -/

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Nontrivial F]

noncomputable local instance : NormedAlgebra ℚ (F →L[ℂ] F) :=
  NormedAlgebra.restrictScalars ℚ ℂ (F →L[ℂ] F)

/-- The non-negative semigroup `e^{-ta}` of `ChapterNonnegSemigroup`, read as an operator on the
real vector space `F`. -/
noncomputable def expNegR (a : F →L[ℂ] F) (t : ℝ) : F →L[ℝ] F :=
  (BookProof.NonnegSemigroup.expNeg a t).restrictScalars ℝ

omit [Nontrivial F] in
@[simp] theorem expNegR_zero (a : F →L[ℂ] F) : expNegR a 0 = 1 := by
  ext x
  simp [expNegR]

omit [Nontrivial F] in
/-- **The semigroup law** for `expNegR`. -/
theorem expNegR_add (a : F →L[ℂ] F) (s t : ℝ) :
    expNegR a (s + t) = expNegR a s * expNegR a t := by
  ext x
  simp [expNegR, BookProof.NonnegSemigroup.expNeg_add]

omit [Nontrivial F] in
/-- **`expNegR` is a contraction** for a non-negative generator. -/
theorem norm_expNegR_le {a : F →L[ℂ] F} (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    ‖expNegR a t‖ ≤ 1 := by
  rw [expNegR, ContinuousLinearMap.norm_restrictScalars]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  simpa using BookProof.NonnegSemigroup.norm_expNeg_le a ha ht x

omit [Nontrivial F] in
/-- **The Duhamel step estimate for the non-negative semigroup**: bounded perturbation by
`b ≥ 0`, one step of width `ε ≤ T`. -/
theorem norm_expNegR_duhamel (a b : F →L[ℂ] F) {T ε : ℝ} (hε0 : 0 ≤ ε) (hεT : ε ≤ T)
    (x : F) :
    ‖expNegR (a + b) ε x - expNegR a ε (expNegR b ε x)‖
      ≤ duhamelStepCoefficient a b T * ε ^ 2 * ‖x‖ := by
  have hpt : expNegR (a + b) ε x - expNegR a ε (expNegR b ε x)
      = (BookProof.NonnegSemigroup.expNeg (a + b) ε
          - BookProof.NonnegSemigroup.expNeg a ε *
            BookProof.NonnegSemigroup.expNeg b ε) x := by
    simp [expNegR]
  have hstep : ‖BookProof.NonnegSemigroup.expNeg (a + b) ε
      - BookProof.NonnegSemigroup.expNeg a ε *
        BookProof.NonnegSemigroup.expNeg b ε‖ ≤ duhamelStepCoefficient a b T * ε ^ 2 := by
    have h := duhamel_bounded_one_step a b hε0 hεT
    simpa [BookProof.NonnegSemigroup.expNeg, smul_neg, neg_smul] using h
  rw [hpt]
  calc ‖(BookProof.NonnegSemigroup.expNeg (a + b) ε
        - BookProof.NonnegSemigroup.expNeg a ε *
          BookProof.NonnegSemigroup.expNeg b ε) x‖
      ≤ ‖BookProof.NonnegSemigroup.expNeg (a + b) ε
          - BookProof.NonnegSemigroup.expNeg a ε *
            BookProof.NonnegSemigroup.expNeg b ε‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ duhamelStepCoefficient a b T * ε ^ 2 * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right hstep (norm_nonneg x)

/-- **Chernoff's product formula instantiated with the non-negative semigroup and a bounded
perturbation.**  For bounded non-negative `a`, `b`, the sliced product
`(e^{-εa}e^{-εb})^n` at `ε = t/n` converges strongly to the non-negative semigroup
`e^{-t(a+b)}` of the perturbed generator, with error `duhamelStepCoefficient a b t · t² / n`. -/
theorem trotter_expNeg_bounded_perturbation (a b : F →L[ℂ] F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {T : ℝ} (hT : 0 ≤ T) (x : F) :
    Tendsto (fun n : ℕ => ((expNegR a (T / (n : ℝ)) * expNegR b (T / (n : ℝ))) ^ n) x)
      atTop (𝓝 (expNegR (a + b) T x)) := by
  have hSmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      expNegR (a + b) (s + t) = expNegR (a + b) s * expNegR (a + b) t :=
    fun s t _ _ => expNegR_add (a + b) s t
  have hS : ∀ t : ℝ, 0 ≤ t → ‖expNegR (a + b) t‖ ≤ 1 :=
    fun t ht => norm_expNegR_le (add_nonneg ha hb) ht
  have hE : ∀ t : ℝ, 0 ≤ t → ‖expNegR a t * expNegR b t‖ ≤ 1 := by
    intro t ht
    calc ‖expNegR a t * expNegR b t‖ ≤ ‖expNegR a t‖ * ‖expNegR b t‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_expNegR_le ha ht) (norm_expNegR_le hb ht)
          (by positivity) (by norm_num)
      _ = 1 := mul_one 1
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ y : F,
      ‖expNegR (a + b) t y - (expNegR a t * expNegR b t) y‖
        ≤ duhamelStepCoefficient a b T * t ^ 2 * ‖y‖ := by
    intro t ht htT y
    simpa [ContinuousLinearMap.mul_apply] using norm_expNegR_duhamel a b ht htT y
  exact BookProof.TrotterStrong.trotter_strong_of_contraction
    (fun t => expNegR (a + b) t) (fun t => expNegR a t * expNegR b t)
    (expNegR_zero (a + b)) hSmul hS hE hT (duhamelStepCoefficient_nonneg a b hT) hstep x

/-- **The explicit rate of the Chernoff instantiation**: the `n`-fold sliced product differs
from the non-negative semigroup of the perturbed generator by at most
`duhamelStepCoefficient a b T · T² / n`. -/
theorem trotter_expNeg_bounded_perturbation_norm_le (a b : F →L[ℂ] F) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) (x : F) :
    ‖((expNegR a (T / (n : ℝ)) * expNegR b (T / (n : ℝ))) ^ n) x
        - expNegR (a + b) T x‖
      ≤ duhamelStepCoefficient a b T * T ^ 2 / (n : ℝ) * ‖x‖ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set ε : ℝ := T / (n : ℝ) with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεT : ε ≤ T := by
    rw [hε]
    exact div_le_self hT (by exact_mod_cast hn)
  have hpow : ∀ m : ℕ, (expNegR (a + b) ε) ^ m = expNegR (a + b) ((m : ℝ) * ε) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih]
        have hsum : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by push_cast; ring
        rw [hsum]
        exact (expNegR_add (a + b) ((k : ℝ) * ε) ε).symm
  have hST : (expNegR (a + b) ε) ^ n = expNegR (a + b) T := by
    rw [hpow]
    congr 1
    rw [hε]
    field_simp
  have hP : ‖expNegR a ε * expNegR b ε‖ ≤ 1 := by
    calc ‖expNegR a ε * expNegR b ε‖ ≤ ‖expNegR a ε‖ * ‖expNegR b ε‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_expNegR_le ha hε0) (norm_expNegR_le hb hε0)
          (by positivity) (by norm_num)
      _ = 1 := mul_one 1
  have hS : ‖expNegR (a + b) ε‖ ≤ 1 := norm_expNegR_le (add_nonneg ha hb) hε0
  have hbase : ‖expNegR (a + b) ε - expNegR a ε * expNegR b ε‖
      ≤ duhamelStepCoefficient a b T * ε ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (duhamelStepCoefficient_nonneg a b hT) (sq_nonneg ε)) fun y => ?_
    simpa [mul_assoc] using norm_expNegR_duhamel a b hε0 hεT y
  have hPS : ‖expNegR a ε * expNegR b ε - expNegR (a + b) ε‖
      ≤ duhamelStepCoefficient a b T * ε ^ 2 := by
    rw [norm_sub_rev]
    exact hbase
  calc ‖((expNegR a ε * expNegR b ε) ^ n) x - expNegR (a + b) T x‖
      = ‖(((expNegR a ε * expNegR b ε) ^ n - (expNegR (a + b) ε) ^ n)) x‖ := by
        rw [hST]; simp
    _ ≤ ‖(expNegR a ε * expNegR b ε) ^ n - (expNegR (a + b) ε) ^ n‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (n * ‖expNegR a ε * expNegR b ε - expNegR (a + b) ε‖) * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        exact BookProof.TrotterStrong.norm_pow_sub_pow_le_of_contraction _ _ hP hS n
    _ ≤ (n * (duhamelStepCoefficient a b T * ε ^ 2)) * ‖x‖ := by gcongr
    _ = duhamelStepCoefficient a b T * T ^ 2 / (n : ℝ) * ‖x‖ := by
        rw [hε]
        field_simp

end Hilbert

end BookProof.DuhamelEstimate
