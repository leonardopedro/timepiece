import BookProof.Phi4.ChapterScalarInInFrgReg
import BookProof.Phi4.ChapterScalarAmplitudeDefect

/-!
# Real-time SIRK error transfer to in-in observables (`IF4`)

This module transfers state and Duhamel defects to real-time in-in
observables without Euclidean continuation.

* For a bounded inner observable `A`, a state error `‖u - v‖ ≤ ε` bounds the
  one-point expectation error by `‖A‖ (‖u‖ + ‖v‖) ε`, hence by
  `2 ‖A‖ r ε` when both states have norm at most `r`.
* For the CS-regulated continuous-momentum model, the exact inner Stone flow is
  `momContRegCSInnerFlow`.  A Duhamel residual path certifies the exact state
  error, and hence the one-point expectation error.
* On real times `0 ≤ s ≤ t ≤ T`, time-ordered Wightman, retarded and Keldysh
  two-point expectations are bounded from vector errors of the exact and
  approximate propagators.

The field operator itself is unbounded on `L²(ℝ⁴)`; this module covers bounded
inner observables.  Unbounded field insertions need a domain/relative treatment
and are not claimed here.
-/

namespace BookProof.Phi4

open MvPolynomial Matrix
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore BookProof.EsaClosure BookProof.FarisLavine
open BookProof.YangMillsNonAbelianEsa BookProof.ChapterSpectralMultiplication
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.SecondQuantizationFriedrichs BookProof.FriedrichsExtension
  YangMillsFriedrichs FriedrichsCanonical
open TensorCore TensorPerm SecondQuantizationCore FockStatistics ReducedEsa
open scoped InnerProductSpace

noncomputable section

/-! ## Abstract bounded-observable error transfer -/

section GenericObservable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded one-point expectation `⟪v, A v⟫`. -/
def boundedExpectation (A : H →L[ℂ] H) (v : H) : ℂ :=
  ⟪v, A v⟫_ℂ

/-- Bounded two-point pairing `⟪u, A v⟫`. -/
def boundedTwoPoint (A : H →L[ℂ] H) (u v : H) : ℂ :=
  ⟪u, A v⟫_ℂ

/-- One-point expectation error from a state error. -/
theorem boundedExpectation_sub_le (A : H →L[ℂ] H) (u v : H) :
    ‖boundedExpectation A u - boundedExpectation A v‖ ≤
      ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  unfold boundedExpectation
  have hsplit : ⟪u, A u⟫_ℂ - ⟪v, A v⟫_ℂ =
      ⟪u - v, A u⟫_ℂ + ⟪v, A (u - v)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [hsplit]
  have hAu : ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
  have hAuv : ‖A (u - v)‖ ≤ ‖A‖ * ‖u - v‖ := A.le_opNorm (u - v)
  have h1 : ‖⟪u - v, A u⟫_ℂ‖ ≤ ‖u - v‖ * (‖A‖ * ‖u‖) :=
    (norm_inner_le_norm (u - v) (A u)).trans
      (mul_le_mul_of_nonneg_left hAu (norm_nonneg _))
  have h2 : ‖⟪v, A (u - v)⟫_ℂ‖ ≤ ‖v‖ * (‖A‖ * ‖u - v‖) :=
    (norm_inner_le_norm v (A (u - v))).trans
      (mul_le_mul_of_nonneg_left hAuv (norm_nonneg _))
  calc ‖⟪u - v, A u⟫_ℂ + ⟪v, A (u - v)⟫_ℂ‖
      ≤ ‖⟪u - v, A u⟫_ℂ‖ + ‖⟪v, A (u - v)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * (‖A‖ * ‖u‖) + ‖v‖ * (‖A‖ * ‖u - v‖) := add_le_add h1 h2
    _ = ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- One-point expectation error with a common norm bound `r`. -/
theorem boundedExpectation_error_le_of_norm_le (A : H →L[ℂ] H) (u v : H)
    {r ε : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (huv : ‖u - v‖ ≤ ε) :
    ‖boundedExpectation A u - boundedExpectation A v‖ ≤ 2 * ‖A‖ * r * ε := by
  have hr : 0 ≤ r := le_trans (norm_nonneg u) hu
  have hmain := boundedExpectation_sub_le A u v
  have hsum : ‖u‖ + ‖v‖ ≤ 2 * r := by linarith
  have hstep : ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖ ≤
      ‖A‖ * (2 * r) * ε := by
    refine mul_le_mul ?_ huv (norm_nonneg _) ?_
    · exact mul_le_mul_of_nonneg_left hsum (norm_nonneg A)
    · positivity
  calc ‖boundedExpectation A u - boundedExpectation A v‖
      ≤ ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := hmain
    _ ≤ ‖A‖ * (2 * r) * ε := hstep
    _ = 2 * ‖A‖ * r * ε := by ring

/-- Two-point pairing error in terms of vector errors. -/
theorem boundedTwoPoint_sub_le (A : H →L[ℂ] H) (u₁ u₂ v₁ v₂ : H) :
    ‖boundedTwoPoint A u₁ u₂ - boundedTwoPoint A v₁ v₂‖ ≤
      ‖A‖ * (‖u₁ - v₁‖ * ‖u₂‖ + ‖v₁‖ * ‖u₂ - v₂‖) := by
  unfold boundedTwoPoint
  have hsplit : ⟪u₁, A u₂⟫_ℂ - ⟪v₁, A v₂⟫_ℂ =
      ⟪u₁ - v₁, A u₂⟫_ℂ + ⟪v₁, A (u₂ - v₂)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [hsplit]
  have hAu₂ : ‖A u₂‖ ≤ ‖A‖ * ‖u₂‖ := A.le_opNorm u₂
  have hAuv : ‖A (u₂ - v₂)‖ ≤ ‖A‖ * ‖u₂ - v₂‖ := A.le_opNorm (u₂ - v₂)
  have h1 : ‖⟪u₁ - v₁, A u₂⟫_ℂ‖ ≤ ‖u₁ - v₁‖ * (‖A‖ * ‖u₂‖) :=
    (norm_inner_le_norm (u₁ - v₁) (A u₂)).trans
      (mul_le_mul_of_nonneg_left hAu₂ (norm_nonneg _))
  have h2 : ‖⟪v₁, A (u₂ - v₂)⟫_ℂ‖ ≤ ‖v₁‖ * (‖A‖ * ‖u₂ - v₂‖) :=
    (norm_inner_le_norm v₁ (A (u₂ - v₂))).trans
      (mul_le_mul_of_nonneg_left hAuv (norm_nonneg _))
  calc ‖⟪u₁ - v₁, A u₂⟫_ℂ + ⟪v₁, A (u₂ - v₂)⟫_ℂ‖
      ≤ ‖⟪u₁ - v₁, A u₂⟫_ℂ‖ + ‖⟪v₁, A (u₂ - v₂)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u₁ - v₁‖ * (‖A‖ * ‖u₂‖) + ‖v₁‖ * (‖A‖ * ‖u₂ - v₂‖) := add_le_add h1 h2
    _ = ‖A‖ * (‖u₁ - v₁‖ * ‖u₂‖ + ‖v₁‖ * ‖u₂ - v₂‖) := by ring

end GenericObservable

/-! ## One-point expectations for the CS-regulated model -/

section RegulatedOnePoint

open intervalIntegral

/-- Exact one-point expectation of a bounded inner observable on the inner
CS-regulated Stone flow. -/
def momContRegCSOnePoint (p : Parameters) (κ t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  boundedExpectation A (momContRegCSInnerFlow p κ t ψ)

/-- SIRK-side one-point expectation from a certified approximate state `ψS`. -/
def momContRegCSOnePointApprox (A : L2d 4 →L[ℂ] L2d 4) (ψS : L2d 4) : ℂ :=
  boundedExpectation A ψS

/-- **One-point SIRK transfer.**  If the approximate state is within `ε` of the
exact regulated inner state and has norm at most `‖ψ‖`, then the one-point
expectation error is at most `2 ‖A‖ ‖ψ‖ ε`. -/
theorem momContRegCS_onePoint_sirk_error_le (p : Parameters) (κ t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4) (ψ ψS : L2d 4) {ε : ℝ}
    (hε : ‖momContRegCSInnerFlow p κ t ψ - ψS‖ ≤ ε)
    (hS : ‖ψS‖ ≤ ‖ψ‖) :
    ‖momContRegCSOnePoint p κ t A ψ - momContRegCSOnePointApprox A ψS‖ ≤
      2 * ‖A‖ * ‖ψ‖ * ε := by
  have hU : ‖momContRegCSInnerFlow p κ t ψ‖ = ‖ψ‖ :=
    (momContRegCS_innerFlow_isStoneFlow p κ).2.2.1 t ψ
  exact boundedExpectation_error_le_of_norm_le A
    (momContRegCSInnerFlow p κ t ψ) ψS (le_of_eq hU) hS hε

/-- **Normalized one-point transfer** matching the plan expression `2 ε`. -/
theorem momContRegCS_onePoint_sirk_error_le_two (p : Parameters) (κ t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4) (ψ ψS : L2d 4) {ε : ℝ}
    (hA : ‖A‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1)
    (hε : ‖momContRegCSInnerFlow p κ t ψ - ψS‖ ≤ ε)
    (hS : ‖ψS‖ ≤ ‖ψ‖) :
    ‖momContRegCSOnePoint p κ t A ψ - momContRegCSOnePointApprox A ψS‖ ≤ 2 * ε := by
  have h := momContRegCS_onePoint_sirk_error_le p κ t A ψ ψS hε hS
  have hcoef : 2 * ‖A‖ * ‖ψ‖ ≤ 2 := by
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
    have hψ0 : 0 ≤ ‖ψ‖ := norm_nonneg ψ
    nlinarith
  calc ‖momContRegCSOnePoint p κ t A ψ - momContRegCSOnePointApprox A ψS‖
      ≤ 2 * ‖A‖ * ‖ψ‖ * ε := h
    _ ≤ 2 * ε := by
      have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hε
      exact mul_le_mul_of_nonneg_right hcoef hε0

/-- **Duhamel defect to one-point expectation.**  A certified residual path
`w` controlling the exact regulated flow gives the state error
`‖ψ - w 0‖ + ∫ ‖r‖`, and hence the one-point expectation error. -/
theorem momContRegCS_onePoint_duhamel_error_le (p : Parameters) (κ t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) {w w' r : ℝ → L2d 4}
    (ht : 0 ≤ t)
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (momContRegCSInnerFriedrichs p κ).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (hw_norm : ‖w t‖ ≤ ‖ψ‖) :
    ‖momContRegCSOnePoint p κ t A ψ - momContRegCSOnePointApprox A (w t)‖ ≤
      2 * ‖A‖ * ‖ψ‖ * (‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖) := by
  let T := momContRegCSInnerFriedrichs p κ
  have herr : ‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ :=
    duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont ψ
  have hε : ‖momContRegCSInnerFlow p κ t ψ - w t‖ ≤
      ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ := by
    simpa [T, momContRegCSInnerFlow, momContRegCSInnerFriedrichs] using herr
  exact momContRegCS_onePoint_sirk_error_le p κ t A ψ (w t) hε hw_norm

end RegulatedOnePoint

/-! ## Retarded and Keldysh two-point propagators on real time -/

section TwoPoint

/-- Real-time time-ordered Wightman function `⟨U(t)ψ, A U(t-s) B U(s)ψ⟩` for
`0 ≤ s ≤ t`. -/
def momContRegCSWightmanAB (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  boundedTwoPoint A
    (momContRegCSInnerFlow p κ t ψ)
    (momContRegCSInnerFlow p κ (t - s)
      (B (momContRegCSInnerFlow p κ s ψ)))

/-- Reversed real-time Wightman function `⟨B(s)A(t)ψ, ψ⟩` in Schrödinger
form, written as `⟨U(s)ψ, B U(s-t) A U(t)ψ⟩`. -/
def momContRegCSWightmanBA (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  boundedTwoPoint B
    (momContRegCSInnerFlow p κ s ψ)
    (momContRegCSInnerFlow p κ (s - t)
      (A (momContRegCSInnerFlow p κ t ψ)))

/-- SIRK-side approximate time-ordered Wightman function from a propagator family
`S : ℝ → L2d 4 →L[ℂ] L2d 4`. -/
def momContRegCSSirkWightmanAB (S : ℝ → L2d 4 →L[ℂ] L2d 4) (t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  boundedTwoPoint A (S t ψ) (S (t - s) (B (S s ψ)))

/-- SIRK-side approximate reversed Wightman function. -/
def momContRegCSSirkWightmanBA (S : ℝ → L2d 4 →L[ℂ] L2d 4) (t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  boundedTwoPoint B (S s ψ) (S (s - t) (A (S t ψ)))

/-- **Wightman AB error transfer.** -/
theorem momContRegCS_wightmanAB_sirk_error_le (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) (S : ℝ → L2d 4 →L[ℂ] L2d 4)
    {εt εts : ℝ}
    (hεt : ‖momContRegCSInnerFlow p κ t ψ - S t ψ‖ ≤ εt)
    (hεts : ‖momContRegCSInnerFlow p κ (t - s)
        (B (momContRegCSInnerFlow p κ s ψ)) -
      S (t - s) (B (S s ψ))‖ ≤ εts)
    (hSt : ‖S t ψ‖ ≤ ‖ψ‖) :
    ‖momContRegCSWightmanAB p κ t s A B ψ -
        momContRegCSSirkWightmanAB S t s A B ψ‖ ≤
      ‖A‖ * (εt * (‖B‖ * ‖ψ‖) + ‖ψ‖ * εts) := by
  have hmain := boundedTwoPoint_sub_le A
    (momContRegCSInnerFlow p κ t ψ)
    (momContRegCSInnerFlow p κ (t - s)
      (B (momContRegCSInnerFlow p κ s ψ)))
    (S t ψ)
    (S (t - s) (B (S s ψ)))
  have hU_norm : ‖momContRegCSInnerFlow p κ t ψ‖ = ‖ψ‖ :=
    (momContRegCS_innerFlow_isStoneFlow p κ).2.2.1 t ψ
  have hU_ts : ‖momContRegCSInnerFlow p κ (t - s)
      (B (momContRegCSInnerFlow p κ s ψ))‖ ≤ ‖B‖ * ‖ψ‖ := by
    have hnorm := (momContRegCS_innerFlow_isStoneFlow p κ).2.2.1 (t - s)
      (B (momContRegCSInnerFlow p κ s ψ))
    have hB : ‖B (momContRegCSInnerFlow p κ s ψ)‖ ≤ ‖B‖ * ‖ψ‖ := by
      have hUs : ‖momContRegCSInnerFlow p κ s ψ‖ = ‖ψ‖ :=
        (momContRegCS_innerFlow_isStoneFlow p κ).2.2.1 s ψ
      calc ‖B (momContRegCSInnerFlow p κ s ψ)‖
          ≤ ‖B‖ * ‖momContRegCSInnerFlow p κ s ψ‖ := B.le_opNorm _
        _ = ‖B‖ * ‖ψ‖ := by rw [hUs]
    rwa [hnorm]
  have h1 : εt * ‖B‖ * ‖ψ‖ = εt * (‖B‖ * ‖ψ‖) := by ring
  have hcoef : ‖A‖ * (‖momContRegCSInnerFlow p κ t ψ - S t ψ‖ *
        ‖momContRegCSInnerFlow p κ (t - s)
          (B (momContRegCSInnerFlow p κ s ψ))‖ +
      ‖S t ψ‖ * ‖momContRegCSInnerFlow p κ (t - s)
          (B (momContRegCSInnerFlow p κ s ψ)) -
        S (t - s) (B (S s ψ))‖) ≤
      ‖A‖ * (εt * (‖B‖ * ‖ψ‖) + ‖ψ‖ * εts) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
    have hεt0 : 0 ≤ εt := le_trans (norm_nonneg _) hεt
    have hεts0 : 0 ≤ εts := le_trans (norm_nonneg _) hεts
    have hB0 : 0 ≤ ‖B‖ * ‖ψ‖ := mul_nonneg (norm_nonneg B) (norm_nonneg ψ)
    have hterm1 : ‖momContRegCSInnerFlow p κ t ψ - S t ψ‖ *
        ‖momContRegCSInnerFlow p κ (t - s)
          (B (momContRegCSInnerFlow p κ s ψ))‖ ≤ εt * (‖B‖ * ‖ψ‖) :=
      mul_le_mul hεt hU_ts (norm_nonneg _) hεt0
    have hterm2 : ‖S t ψ‖ *
        ‖momContRegCSInnerFlow p κ (t - s)
          (B (momContRegCSInnerFlow p κ s ψ)) -
        S (t - s) (B (S s ψ))‖ ≤ ‖ψ‖ * εts :=
      mul_le_mul hSt hεts (norm_nonneg _) (norm_nonneg ψ)
    linarith
  calc ‖momContRegCSWightmanAB p κ t s A B ψ -
        momContRegCSSirkWightmanAB S t s A B ψ‖
      ≤ ‖A‖ * (‖momContRegCSInnerFlow p κ t ψ - S t ψ‖ *
          ‖momContRegCSInnerFlow p κ (t - s)
            (B (momContRegCSInnerFlow p κ s ψ))‖ +
        ‖S t ψ‖ * ‖momContRegCSInnerFlow p κ (t - s)
            (B (momContRegCSInnerFlow p κ s ψ)) -
          S (t - s) (B (S s ψ))‖) := hmain
    _ ≤ ‖A‖ * (εt * (‖B‖ * ‖ψ‖) + ‖ψ‖ * εts) := hcoef

/-- **Wightman BA error transfer.** -/
theorem momContRegCS_wightmanBA_sirk_error_le (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) (S : ℝ → L2d 4 →L[ℂ] L2d 4)
    {εs εst : ℝ}
    (hεs : ‖momContRegCSInnerFlow p κ s ψ - S s ψ‖ ≤ εs)
    (hεst : ‖momContRegCSInnerFlow p κ (s - t)
        (A (momContRegCSInnerFlow p κ t ψ)) -
      S (s - t) (A (S t ψ))‖ ≤ εst)
    (hSs : ‖S s ψ‖ ≤ ‖ψ‖) :
    ‖momContRegCSWightmanBA p κ t s A B ψ -
        momContRegCSSirkWightmanBA S t s A B ψ‖ ≤
      ‖B‖ * (εs * (‖A‖ * ‖ψ‖) + ‖ψ‖ * εst) := by
  have hmain := boundedTwoPoint_sub_le B
    (momContRegCSInnerFlow p κ s ψ)
    (momContRegCSInnerFlow p κ (s - t)
      (A (momContRegCSInnerFlow p κ t ψ)))
    (S s ψ)
    (S (s - t) (A (S t ψ)))
  have hU_st : ‖momContRegCSInnerFlow p κ (s - t)
      (A (momContRegCSInnerFlow p κ t ψ))‖ ≤ ‖A‖ * ‖ψ‖ := by
    have hnorm := (momContRegCS_innerFlow_isStoneFlow p κ).2.2.1 (s - t)
      (A (momContRegCSInnerFlow p κ t ψ))
    have hA : ‖A (momContRegCSInnerFlow p κ t ψ)‖ ≤ ‖A‖ * ‖ψ‖ := by
      have hUt : ‖momContRegCSInnerFlow p κ t ψ‖ = ‖ψ‖ :=
        (momContRegCS_innerFlow_isStoneFlow p κ).2.2.1 t ψ
      calc ‖A (momContRegCSInnerFlow p κ t ψ)‖
          ≤ ‖A‖ * ‖momContRegCSInnerFlow p κ t ψ‖ := A.le_opNorm _
        _ = ‖A‖ * ‖ψ‖ := by rw [hUt]
    rwa [hnorm]
  have hcoef : ‖B‖ * (‖momContRegCSInnerFlow p κ s ψ - S s ψ‖ *
        ‖momContRegCSInnerFlow p κ (s - t)
          (A (momContRegCSInnerFlow p κ t ψ))‖ +
      ‖S s ψ‖ * ‖momContRegCSInnerFlow p κ (s - t)
          (A (momContRegCSInnerFlow p κ t ψ)) -
        S (s - t) (A (S t ψ))‖) ≤
      ‖B‖ * (εs * (‖A‖ * ‖ψ‖) + ‖ψ‖ * εst) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
    have hεs0 : 0 ≤ εs := le_trans (norm_nonneg _) hεs
    have hεst0 : 0 ≤ εst := le_trans (norm_nonneg _) hεst
    have hterm1 : ‖momContRegCSInnerFlow p κ s ψ - S s ψ‖ *
        ‖momContRegCSInnerFlow p κ (s - t)
          (A (momContRegCSInnerFlow p κ t ψ))‖ ≤ εs * (‖A‖ * ‖ψ‖) :=
      mul_le_mul hεs hU_st (norm_nonneg _) hεs0
    have hterm2 : ‖S s ψ‖ *
        ‖momContRegCSInnerFlow p κ (s - t)
          (A (momContRegCSInnerFlow p κ t ψ)) -
        S (s - t) (A (S t ψ))‖ ≤ ‖ψ‖ * εst :=
      mul_le_mul hSs hεst (norm_nonneg _) (norm_nonneg ψ)
    linarith
  calc ‖momContRegCSWightmanBA p κ t s A B ψ -
        momContRegCSSirkWightmanBA S t s A B ψ‖
      ≤ ‖B‖ * (‖momContRegCSInnerFlow p κ s ψ - S s ψ‖ *
          ‖momContRegCSInnerFlow p κ (s - t)
            (A (momContRegCSInnerFlow p κ t ψ))‖ +
        ‖S s ψ‖ * ‖momContRegCSInnerFlow p κ (s - t)
            (A (momContRegCSInnerFlow p κ t ψ)) -
          S (s - t) (A (S t ψ))‖) := hmain
    _ ≤ ‖B‖ * (εs * (‖A‖ * ‖ψ‖) + ‖ψ‖ * εst) := hcoef

/-- Retarded two-point propagator on real times `0 ≤ s ≤ t`:
`G^R(t,s) = -i ⟨[A(t), B(s)]⟩`. -/
def momContRegCSRetarded (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  -Complex.I * (momContRegCSWightmanAB p κ t s A B ψ -
    momContRegCSWightmanBA p κ t s A B ψ)

/-- Keldysh two-point propagator on real times `0 ≤ s ≤ t`:
`G^K(t,s) = -i ⟨{A(t), B(s)}⟩`. -/
def momContRegCSKeldysh (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  -Complex.I * (momContRegCSWightmanAB p κ t s A B ψ +
    momContRegCSWightmanBA p κ t s A B ψ)

/-- SIRK-side retarded propagator. -/
def momContRegCSSirkRetarded (S : ℝ → L2d 4 →L[ℂ] L2d 4) (t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  -Complex.I * (momContRegCSSirkWightmanAB S t s A B ψ -
    momContRegCSSirkWightmanBA S t s A B ψ)

/-- SIRK-side Keldysh propagator. -/
def momContRegCSSirkKeldysh (S : ℝ → L2d 4 →L[ℂ] L2d 4) (t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) : ℂ :=
  -Complex.I * (momContRegCSSirkWightmanAB S t s A B ψ +
    momContRegCSSirkWightmanBA S t s A B ψ)

/-- Retarded propagator error from Wightman errors. -/
theorem momContRegCS_retarded_error_le (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) (S : ℝ → L2d 4 →L[ℂ] L2d 4)
    {δAB δBA : ℝ}
    (hAB : ‖momContRegCSWightmanAB p κ t s A B ψ -
      momContRegCSSirkWightmanAB S t s A B ψ‖ ≤ δAB)
    (hBA : ‖momContRegCSWightmanBA p κ t s A B ψ -
      momContRegCSSirkWightmanBA S t s A B ψ‖ ≤ δBA) :
    ‖momContRegCSRetarded p κ t s A B ψ -
        momContRegCSSirkRetarded S t s A B ψ‖ ≤ δAB + δBA := by
  unfold momContRegCSRetarded momContRegCSSirkRetarded
  have hI : ‖-Complex.I‖ = 1 := by simp
  have hsub : ‖(momContRegCSWightmanAB p κ t s A B ψ -
        momContRegCSWightmanBA p κ t s A B ψ) -
      (momContRegCSSirkWightmanAB S t s A B ψ -
        momContRegCSSirkWightmanBA S t s A B ψ)‖ ≤ δAB + δBA := by
    have hrewrite :
        (momContRegCSWightmanAB p κ t s A B ψ -
          momContRegCSWightmanBA p κ t s A B ψ) -
        (momContRegCSSirkWightmanAB S t s A B ψ -
          momContRegCSSirkWightmanBA S t s A B ψ) =
        (momContRegCSWightmanAB p κ t s A B ψ -
          momContRegCSSirkWightmanAB S t s A B ψ) -
        (momContRegCSWightmanBA p κ t s A B ψ -
          momContRegCSSirkWightmanBA S t s A B ψ) := by ring
    rw [hrewrite]
    exact (norm_sub_le _ _).trans (add_le_add hAB hBA)
  calc ‖-Complex.I * (momContRegCSWightmanAB p κ t s A B ψ -
          momContRegCSWightmanBA p κ t s A B ψ) -
        -Complex.I * (momContRegCSSirkWightmanAB S t s A B ψ -
          momContRegCSSirkWightmanBA S t s A B ψ)‖
      = ‖-Complex.I * ((momContRegCSWightmanAB p κ t s A B ψ -
          momContRegCSWightmanBA p κ t s A B ψ) -
        (momContRegCSSirkWightmanAB S t s A B ψ -
          momContRegCSSirkWightmanBA S t s A B ψ))‖ := by ring_nf
    _ = ‖-Complex.I‖ * ‖(momContRegCSWightmanAB p κ t s A B ψ -
          momContRegCSWightmanBA p κ t s A B ψ) -
        (momContRegCSSirkWightmanAB S t s A B ψ -
          momContRegCSSirkWightmanBA S t s A B ψ)‖ := norm_mul _ _
    _ ≤ δAB + δBA := by simpa [hI] using hsub

/-- Keldysh propagator error from Wightman errors. -/
theorem momContRegCS_keldysh_error_le (p : Parameters) (κ t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) (S : ℝ → L2d 4 →L[ℂ] L2d 4)
    {δAB δBA : ℝ}
    (hAB : ‖momContRegCSWightmanAB p κ t s A B ψ -
      momContRegCSSirkWightmanAB S t s A B ψ‖ ≤ δAB)
    (hBA : ‖momContRegCSWightmanBA p κ t s A B ψ -
      momContRegCSSirkWightmanBA S t s A B ψ‖ ≤ δBA) :
    ‖momContRegCSKeldysh p κ t s A B ψ -
        momContRegCSSirkKeldysh S t s A B ψ‖ ≤ δAB + δBA := by
  unfold momContRegCSKeldysh momContRegCSSirkKeldysh
  have hI : ‖-Complex.I‖ = 1 := by simp
  have hadd : ‖(momContRegCSWightmanAB p κ t s A B ψ +
        momContRegCSWightmanBA p κ t s A B ψ) -
      (momContRegCSSirkWightmanAB S t s A B ψ +
        momContRegCSSirkWightmanBA S t s A B ψ)‖ ≤ δAB + δBA := by
    have hrewrite :
        (momContRegCSWightmanAB p κ t s A B ψ +
          momContRegCSWightmanBA p κ t s A B ψ) -
        (momContRegCSSirkWightmanAB S t s A B ψ +
          momContRegCSSirkWightmanBA S t s A B ψ) =
        (momContRegCSWightmanAB p κ t s A B ψ -
          momContRegCSSirkWightmanAB S t s A B ψ) +
        (momContRegCSWightmanBA p κ t s A B ψ -
          momContRegCSSirkWightmanBA S t s A B ψ) := by ring
    rw [hrewrite]
    exact (norm_add_le _ _).trans (add_le_add hAB hBA)
  calc ‖-Complex.I * (momContRegCSWightmanAB p κ t s A B ψ +
          momContRegCSWightmanBA p κ t s A B ψ) -
        -Complex.I * (momContRegCSSirkWightmanAB S t s A B ψ +
          momContRegCSSirkWightmanBA S t s A B ψ)‖
      = ‖-Complex.I * ((momContRegCSWightmanAB p κ t s A B ψ +
          momContRegCSWightmanBA p κ t s A B ψ) -
        (momContRegCSSirkWightmanAB S t s A B ψ +
          momContRegCSSirkWightmanBA S t s A B ψ))‖ := by ring_nf
    _ = ‖-Complex.I‖ * ‖(momContRegCSWightmanAB p κ t s A B ψ +
          momContRegCSWightmanBA p κ t s A B ψ) -
        (momContRegCSSirkWightmanAB S t s A B ψ +
          momContRegCSSirkWightmanBA S t s A B ψ)‖ := norm_mul _ _
    _ ≤ δAB + δBA := by simpa [hI] using hadd

/-- **Combined real-time retarded and Keldysh error transfer** for
`0 ≤ s ≤ t ≤ T`.  The hypotheses are the Wightman vector error bounds from
`momContRegCS_wightmanAB_sirk_error_le` and `momContRegCS_wightmanBA_sirk_error_le`. -/
theorem momContRegCS_propagators_sirk_error_le (p : Parameters) (κ T t s : ℝ)
    (A B : L2d 4 →L[ℂ] L2d 4) (ψ : L2d 4) (S : ℝ → L2d 4 →L[ℂ] L2d 4)
    (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {δAB δBA : ℝ}
    (hAB : ‖momContRegCSWightmanAB p κ t s A B ψ -
      momContRegCSSirkWightmanAB S t s A B ψ‖ ≤ δAB)
    (hBA : ‖momContRegCSWightmanBA p κ t s A B ψ -
      momContRegCSSirkWightmanBA S t s A B ψ‖ ≤ δBA) :
    ‖momContRegCSRetarded p κ t s A B ψ -
        momContRegCSSirkRetarded S t s A B ψ‖ ≤ δAB + δBA ∧
    ‖momContRegCSKeldysh p κ t s A B ψ -
        momContRegCSSirkKeldysh S t s A B ψ‖ ≤ δAB + δBA := by
  have h0' : 0 ≤ s := h0
  have hst' : s ≤ t := hst
  have ht' : t ≤ T := ht
  -- The time ordering is recorded in the statement; no Euclidean continuation is used.
  exact ⟨momContRegCS_retarded_error_le p κ t s A B ψ S hAB hBA,
    momContRegCS_keldysh_error_le p κ t s A B ψ S hAB hBA⟩

end TwoPoint

end

end BookProof.Phi4
