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

The field operator itself is unbounded on `L²(ℝ⁴)`.  The main bounded-observable
theorems therefore cover bounded inner observables.  A separate
relative-form bound uses the CS regulator form `κ φ`, proves a field
expectation error estimate on the Hermite core, and extends the field norm
bound and the expectation error estimate by form-norm continuity to the full
Friedrichs form domain `formDomain (momContRegCSPosSymOp p κ)`.
-/

namespace BookProof.Phi4

open MvPolynomial Matrix
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore BookProof.EsaClosure BookProof.FarisLavine
open BookProof.YangMillsNonAbelianEsa BookProof.ChapterSpectralMultiplication
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.SecondQuantizationFriedrichs BookProof.FriedrichsExtension
  YangMillsFriedrichs FriedrichsCanonical BookProof.HashimotoShiftInvert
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

/-! ## Unbounded inner field insertion through the CS regulator form -/

section FieldInsertion

/-- The inner field multiplication operator `x₀` on the Hermite core, viewed as a
map `polyGaussCore → L²(ℝ⁴)`. -/
def coreFieldOp : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  (polyGaussCore (d := 4)).subtype ∘ₗ
    (coreRepPoly 4).op (mulOp (X 0 : MvPolynomial (Fin 4) ℂ))

/-- The momentum operators of the CS-regulated model on the core. -/
private def csPi (p : Parameters) (κ : ℝ) :
    Fin 1 → polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  fun m => (coreRepPoly 4).op (momOp ((momContRegCSModel p κ).momentum m))

/-- The form operators of the CS-regulated model on the core. -/
private def csForm (p : Parameters) (κ : ℝ) :
    Fin 5 → polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  fun j => (coreRepPoly 4).op (mulOp ((momContRegCSModel p κ).form j))

private theorem csPi_symmetric (p : Parameters) (κ : ℝ) (m : Fin 1) :
    SymmetricOn (polyGaussCore (d := 4))
      ((polyGaussCore (d := 4)).subtype.comp (csPi p κ m)) :=
  (coreRepPoly 4).symmetricOn_op (momOp_polySym _)

private theorem csForm_symmetric (p : Parameters) (κ : ℝ) (j : Fin 5) :
    SymmetricOn (polyGaussCore (d := 4))
      ((polyGaussCore (d := 4)).subtype.comp (csForm p κ j)) :=
  (coreRepPoly 4).symmetricOn_op (mulOp_polySym ((momContRegCSModel p κ).real_form j))

/-- **Exact sum-of-squares quadratic form** of the CS-regulated inner Hamiltonian
on the Hermite core. -/
theorem momContRegCS_quadForm_eq (p : Parameters) (κ : ℝ)
    (x : polyGaussCore (d := 4)) :
    quadForm (momContRegCSModel p κ).innerHam x =
      1 / 2 * (∑ m, ‖((csPi p κ m x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2) +
      1 / 2 * ∑ j, ‖((csForm p κ j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 := by
  change quadForm (weylOp (csPi p κ) (csForm p κ)) x = _
  exact weylOpDom_quadForm (csPi_symmetric p κ) (csForm_symmetric p κ) x

private theorem csForm_four_eq (p : Parameters) (κ : ℝ) :
    (polyGaussCore (d := 4)).subtype.comp (csForm p κ 4) =
      ((κ : ℂ) • coreFieldOp) := by
  refine LinearMap.ext fun x => ?_
  have hmap : ∀ q : MvPolynomial (Fin 4) ℂ, pgLp q = pgMap (d := 4) q := fun _ => rfl
  dsimp [csForm, coreFieldOp]
  rw [momContRegCSModel_form_four]
  change pgLp (mulOp ((κ : ℂ) • X 0) ((coreRepPoly 4).equiv.symm x)) =
    (κ : ℂ) • pgLp (mulOp (X 0) ((coreRepPoly 4).equiv.symm x))
  have hmul : mulOp ((κ : ℂ) • (X 0 : MvPolynomial (Fin 4) ℂ))
      ((coreRepPoly 4).equiv.symm x) =
      (κ : ℂ) • mulOp (X 0 : MvPolynomial (Fin 4) ℂ)
        ((coreRepPoly 4).equiv.symm x) := by
    rw [mulOp_apply, mulOp_apply]
    simp [smul_eq_C_mul, mul_assoc]
  rw [hmul]
  simp only [hmap, map_smul]

private theorem norm_csForm_four (p : Parameters) (κ : ℝ)
    (x : polyGaussCore (d := 4)) :
    ‖((csForm p κ 4 x : polyGaussCore (d := 4)) : L2d 4)‖ =
      |κ| * ‖coreFieldOp x‖ := by
  have h := congrArg (fun T : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 => T x)
    (csForm_four_eq p κ)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply] at h
  rw [h, norm_smul]
  have hκnorm : ‖(κ : ℂ)‖ = |κ| := by simp
  rw [hκnorm]

/-- **Field form bound from the CS regulator form `κ φ`.**  On the Hermite core,
`‖φ x‖² ≤ (2 / κ²) quadForm(h_κ) x` for `κ ≠ 0`. -/
theorem momContRegCS_field_form_bound (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (x : polyGaussCore (d := 4)) :
    ‖coreFieldOp x‖ ^ 2 ≤
      (2 / κ ^ 2) * quadForm (momContRegCSModel p κ).innerHam x := by
  have hκ2pos : 0 < κ ^ 2 := by positivity
  rw [momContRegCS_quadForm_eq]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      0 ≤ ‖((csForm p κ j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 :=
    fun j _ => sq_nonneg _
  have hsingle : ‖((csForm p κ 4 x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 ≤
      ∑ j, ‖((csForm p κ j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 :=
    Finset.single_le_sum hnonneg (Finset.mem_univ 4)
  have hfour : ‖((csForm p κ 4 x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 =
      κ ^ 2 * ‖coreFieldOp x‖ ^ 2 := by
    rw [norm_csForm_four]
    have habs : |κ| ^ 2 = κ ^ 2 := sq_abs κ
    rw [mul_pow, habs]
  have hsum : κ ^ 2 * ‖coreFieldOp x‖ ^ 2 ≤
      ∑ j, ‖((csForm p κ j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 := by
    rwa [← hfour]
  have hpi : 0 ≤ ∑ m, ‖((csPi p κ m x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  have hmain : κ ^ 2 * ‖coreFieldOp x‖ ^ 2 ≤
      ∑ j, ‖((csForm p κ j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 := hsum
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ2pos]
  nlinarith

/-- Field norm bound in the form norm of the CS-regulated model. -/
theorem momContRegCS_field_norm_le_formNormSq (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (x : polyGaussCore (d := 4)) :
    ‖coreFieldOp x‖ ≤
      (Real.sqrt 2 / |κ|) * Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x) := by
  have hκabs : 0 < |κ| := abs_pos.mpr hκ
  have hκ2pos : 0 < κ ^ 2 := by positivity
  have hq_nonneg : 0 ≤ quadForm (momContRegCSModel p κ).innerHam x :=
    (momContRegCSModel p κ).nonneg x
  have hfn : formNormSq (momContRegCSModel p κ).innerHam x =
      ‖(x : L2d 4)‖ ^ 2 + quadForm (momContRegCSModel p κ).innerHam x :=
    formNormSq_eq _ x
  have hq_le : quadForm (momContRegCSModel p κ).innerHam x ≤
      formNormSq (momContRegCSModel p κ).innerHam x := by
    rw [hfn]; nlinarith [sq_nonneg ‖(x : L2d 4)‖]
  have hsq : ‖coreFieldOp x‖ ^ 2 ≤
      ((Real.sqrt 2 / |κ|) *
        Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x)) ^ 2 := by
    calc ‖coreFieldOp x‖ ^ 2
        ≤ (2 / κ ^ 2) * quadForm (momContRegCSModel p κ).innerHam x :=
          momContRegCS_field_form_bound p κ hκ x
      _ ≤ (2 / κ ^ 2) * formNormSq (momContRegCSModel p κ).innerHam x := by
          exact mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = ((Real.sqrt 2 / |κ|) *
            Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x)) ^ 2 := by
          have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsqrtn : Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x) ^ 2 =
              formNormSq (momContRegCSModel p κ).innerHam x :=
            Real.sq_sqrt (formNormSq_nonneg (momContRegCSModel p κ).nonneg x)
          rw [mul_pow, div_pow, hsqrt2, hsqrtn, sq_abs]
  calc ‖coreFieldOp x‖
      = Real.sqrt (‖coreFieldOp x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((Real.sqrt 2 / |κ|) *
          Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = |(Real.sqrt 2 / |κ|) *
          Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x)| :=
        Real.sqrt_sq_eq_abs _
    _ = (Real.sqrt 2 / |κ|) *
          Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x) := by
        rw [abs_of_nonneg (by positivity)]

set_option maxHeartbeats 1000000 in
/-- **Unbounded field-insertion error transfer on the Hermite core.**

For two core vectors with `L²` error `ε`, form-norm error `δ` and form norm of
`x` at most `R`, the unbounded field expectation `⟨x, φ x⟩` differs by at most
`(√2 / |κ|) (ε R + ‖y‖ δ)`.  This is the relative-form-bound analogue of the
bounded-observable transfer. -/
theorem momContRegCS_coreField_expectation_error_le (p : Parameters) (κ : ℝ)
    (hκ : κ ≠ 0) (x y : polyGaussCore (d := 4)) {ε δ R : ℝ}
    (hε : ‖(x : L2d 4) - (y : L2d 4)‖ ≤ ε) (hε0 : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R)
    (hδ : formNormSq (momContRegCSModel p κ).innerHam (x - y) ≤ δ ^ 2)
    (hR : formNormSq (momContRegCSModel p κ).innerHam x ≤ R ^ 2) :
    ‖(inner ℂ (x : L2d 4) (coreFieldOp x) : ℂ) -
      (inner ℂ (y : L2d 4) (coreFieldOp y) : ℂ)‖ ≤
      (Real.sqrt 2 / |κ|) * (ε * R + ‖(y : L2d 4)‖ * δ) := by
  have hC : 0 ≤ Real.sqrt 2 / |κ| := by positivity
  have hnx : ‖coreFieldOp x‖ ≤
      (Real.sqrt 2 / |κ|) * Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x) :=
    momContRegCS_field_norm_le_formNormSq p κ hκ x
  have hnd : ‖coreFieldOp (x - y)‖ ≤
      (Real.sqrt 2 / |κ|) *
        Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam (x - y)) :=
    momContRegCS_field_norm_le_formNormSq p κ hκ (x - y)
  have hsqrtR : Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x) ≤ R := by
    calc Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam x)
        ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hR
      _ = |R| := Real.sqrt_sq_eq_abs R
      _ = R := abs_of_nonneg hR0
  have hsqrtδ : Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam (x - y)) ≤ δ := by
    calc Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam (x - y))
        ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hδ
      _ = |δ| := Real.sqrt_sq_eq_abs δ
      _ = δ := abs_of_nonneg hδ0
  have hnx' : ‖coreFieldOp x‖ ≤ (Real.sqrt 2 / |κ|) * R :=
    hnx.trans (mul_le_mul_of_nonneg_left hsqrtR hC)
  have hnd' : ‖coreFieldOp (x - y)‖ ≤ (Real.sqrt 2 / |κ|) * δ :=
    hnd.trans (mul_le_mul_of_nonneg_left hsqrtδ hC)
  have hsplit : (inner ℂ (x : L2d 4) (coreFieldOp x) : ℂ) -
      (inner ℂ (y : L2d 4) (coreFieldOp y) : ℂ) =
      inner ℂ ((x : L2d 4) - (y : L2d 4)) (coreFieldOp x) +
        inner ℂ (y : L2d 4) (coreFieldOp (x - y)) := by
    have hlin : coreFieldOp (x - y) = coreFieldOp x - coreFieldOp y := map_sub _ _ _
    have hA : (inner ℂ (x : L2d 4) (coreFieldOp x) : ℂ) -
        (inner ℂ (y : L2d 4) (coreFieldOp x) : ℂ) =
        inner ℂ ((x : L2d 4) - (y : L2d 4)) (coreFieldOp x) := by
      rw [inner_sub_left]
    have hB : (inner ℂ (y : L2d 4) (coreFieldOp x) : ℂ) -
        (inner ℂ (y : L2d 4) (coreFieldOp y) : ℂ) =
        inner ℂ (y : L2d 4) (coreFieldOp (x - y)) := by
      rw [hlin, inner_sub_right]
    calc (inner ℂ (x : L2d 4) (coreFieldOp x) : ℂ) -
          (inner ℂ (y : L2d 4) (coreFieldOp y) : ℂ)
        = ((inner ℂ (x : L2d 4) (coreFieldOp x) : ℂ) -
            (inner ℂ (y : L2d 4) (coreFieldOp x) : ℂ)) +
          ((inner ℂ (y : L2d 4) (coreFieldOp x) : ℂ) -
            (inner ℂ (y : L2d 4) (coreFieldOp y) : ℂ)) := by ring
      _ = inner ℂ ((x : L2d 4) - (y : L2d 4)) (coreFieldOp x) +
            inner ℂ (y : L2d 4) (coreFieldOp (x - y)) := by rw [hA, hB]
  rw [hsplit]
  calc ‖inner ℂ ((x : L2d 4) - (y : L2d 4)) (coreFieldOp x) +
        inner ℂ (y : L2d 4) (coreFieldOp (x - y))‖
      ≤ ‖inner ℂ ((x : L2d 4) - (y : L2d 4)) (coreFieldOp x)‖ +
        ‖inner ℂ (y : L2d 4) (coreFieldOp (x - y))‖ := norm_add_le _ _
    _ ≤ ‖(x : L2d 4) - (y : L2d 4)‖ * ‖coreFieldOp x‖ +
        ‖(y : L2d 4)‖ * ‖coreFieldOp (x - y)‖ := by
        exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ε * ((Real.sqrt 2 / |κ|) * R) +
        ‖(y : L2d 4)‖ * ((Real.sqrt 2 / |κ|) * δ) := by
        have h1 : ‖(x : L2d 4) - (y : L2d 4)‖ * ‖coreFieldOp x‖ ≤
            ε * ((Real.sqrt 2 / |κ|) * R) :=
          mul_le_mul hε hnx' (norm_nonneg _) hε0
        have h2 : ‖(y : L2d 4)‖ * ‖coreFieldOp (x - y)‖ ≤
            ‖(y : L2d 4)‖ * ((Real.sqrt 2 / |κ|) * δ) :=
          mul_le_mul_of_nonneg_left hnd' (norm_nonneg _)
        exact add_le_add h1 h2
    _ = (Real.sqrt 2 / |κ|) * (ε * R + ‖(y : L2d 4)‖ * δ) := by ring

/-- **Graph defect to form-norm error on the Hermite core.**  If `x` and `y` have
ambient error `ε` and graph error `‖H x - H y‖ ≤ η`, then the form-norm squared
of `x - y` is at most `ε² + ε η`.  This gives the form-norm error `δ` used by
the unbounded field-insertion transfer from a certified ambient and graph
defect. -/
theorem momContRegCS_formNormSq_sub_le_graph
    (p : Parameters) (κ : ℝ) (x y : polyGaussCore (d := 4)) {ε η : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ‖(x : L2d 4) - (y : L2d 4)‖ ≤ ε)
    (hη : ‖(momContRegCSModel p κ).innerHam x -
      (momContRegCSModel p κ).innerHam y‖ ≤ η) :
    formNormSq (momContRegCSModel p κ).innerHam (x - y) ≤ ε ^ 2 + ε * η := by
  have hformdiff :
      formNormSq (momContRegCSModel p κ).innerHam (x - y) =
        ‖((x - y : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 +
          quadForm (momContRegCSModel p κ).innerHam (x - y) :=
    formNormSq_eq _ (x - y)
  have hsub_ambient :
      ‖((x - y : polyGaussCore (d := 4)) : L2d 4)‖ =
        ‖(x : L2d 4) - (y : L2d 4)‖ := rfl
  have hHsub : (momContRegCSModel p κ).innerHam (x - y) =
      (momContRegCSModel p κ).innerHam x -
        (momContRegCSModel p κ).innerHam y :=
    map_sub (momContRegCSModel p κ).innerHam x y
  have hquad : quadForm (momContRegCSModel p κ).innerHam (x - y) ≤
      ‖(x : L2d 4) - (y : L2d 4)‖ *
        ‖(momContRegCSModel p κ).innerHam x -
          (momContRegCSModel p κ).innerHam y‖ := by
    unfold quadForm
    calc (((inner ℂ ((x - y : polyGaussCore (d := 4)) : L2d 4)
            ((momContRegCSModel p κ).innerHam (x - y))) : ℂ).re)
        ≤ ‖inner ℂ ((x - y : polyGaussCore (d := 4)) : L2d 4)
            ((momContRegCSModel p κ).innerHam (x - y))‖ := Complex.re_le_norm _
      _ ≤ ‖((x - y : polyGaussCore (d := 4)) : L2d 4)‖ *
            ‖(momContRegCSModel p κ).innerHam (x - y)‖ := norm_inner_le_norm _ _
      _ = ‖(x : L2d 4) - (y : L2d 4)‖ *
            ‖(momContRegCSModel p κ).innerHam x -
              (momContRegCSModel p κ).innerHam y‖ := by rw [hHsub]; rfl
  rw [hformdiff, hsub_ambient]
  have h1 : ‖(x : L2d 4) - (y : L2d 4)‖ ^ 2 ≤ ε ^ 2 := by
    nlinarith [norm_nonneg ((x : L2d 4) - (y : L2d 4)), hε]
  have h2 : ‖(x : L2d 4) - (y : L2d 4)‖ *
        ‖(momContRegCSModel p κ).innerHam x -
          (momContRegCSModel p κ).innerHam y‖ ≤ ε * η :=
    mul_le_mul hε hη (norm_nonneg _) hε0
  exact add_le_add h1 (hquad.trans h2)

/-- **Unbounded field-insertion error from ambient and graph defects.**  The
SIRK defect enters as an ambient state error `ε` and an operator-graph error
`η`; the graph bound supplies `δ = √(ε² + ε η)` to the core field transfer. -/
theorem momContRegCS_coreField_expectation_error_le_graph
    (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) (x y : polyGaussCore (d := 4))
    {ε η R : ℝ} (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hR0 : 0 ≤ R)
    (hε : ‖(x : L2d 4) - (y : L2d 4)‖ ≤ ε)
    (hη : ‖(momContRegCSModel p κ).innerHam x -
      (momContRegCSModel p κ).innerHam y‖ ≤ η)
    (hR : formNormSq (momContRegCSModel p κ).innerHam x ≤ R ^ 2) :
    ‖(inner ℂ (x : L2d 4) (coreFieldOp x) : ℂ) -
      (inner ℂ (y : L2d 4) (coreFieldOp y) : ℂ)‖ ≤
      (Real.sqrt 2 / |κ|) * (ε * R + ‖(y : L2d 4)‖ *
        Real.sqrt (ε ^ 2 + ε * η)) := by
  have hδsq_nonneg : 0 ≤ ε ^ 2 + ε * η := by positivity
  have hδ0 : 0 ≤ Real.sqrt (ε ^ 2 + ε * η) := Real.sqrt_nonneg _
  have hδ : formNormSq (momContRegCSModel p κ).innerHam (x - y) ≤
      (Real.sqrt (ε ^ 2 + ε * η)) ^ 2 := by
    rw [Real.sq_sqrt hδsq_nonneg]
    exact momContRegCS_formNormSq_sub_le_graph p κ x y hε0 hε hη
  exact momContRegCS_coreField_expectation_error_le p κ hκ x y hε hε0
    hδ0 hR0 hδ hR

/-- Coefficient of the unregulated field form bound at `κ = 0`. -/
noncomputable def momContFieldCoeff (p : Parameters) : ℝ :=
  Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4)

theorem momContFieldCoeff_nonneg (p : Parameters) : 0 ≤ momContFieldCoeff p :=
  Real.sqrt_nonneg _

/-- **Field form bound at `κ = 0`.**  The quartic wall controls `φ²`, so the
unregulated field insertion is bounded by the form norm with the finite
coefficient `momContFieldCoeff p` (independent of `κ`). -/
theorem momContRegCS_zero_field_norm_le_formNormSq (p : Parameters)
    (x : polyGaussCore (d := 4)) :
    ‖coreFieldOp x‖ ≤ momContFieldCoeff p *
      Real.sqrt (formNormSq (momContRegCSModel p 0).innerHam x) := by
  have h := momCont_coreField_norm_le_formNormSq p x
  have hxop : coreFieldOp x =
      (((coreRepPoly 4).op (mulOp (X 0 : MvPolynomial (Fin 4) ℂ)) x :
        polyGaussCore (d := 4)) : L2d 4) := rfl
  rw [hxop]
  have heq : formNormSq (momContRegCSModel p 0).innerHam x =
      formNormSq (momContModel p).innerHam x := by
    rw [momContRegCSModel_zero_innerHam p]
  rw [heq]
  simpa [momContFieldCoeff] using h

/-! ### Extension to the Friedrichs form domain -/

open BookProof.FriedrichsExtension.FormDom

private theorem csFieldFormNorm_eq (p : Parameters) (κ : ℝ)
    (x : FormDom (momContRegCSPosSymOp p κ)) :
    ‖x‖ ^ 2 = formNormSq (momContRegCSModel p κ).innerHam
      (show polyGaussCore (d := 4) from x) := by
  rw [FormDom.norm_sq_eq (P := momContRegCSPosSymOp p κ), formNormSq_eq]
  simp [quadForm, toAmbient, toDom, momContRegCSPosSymOp]
  rfl

/-- The Hermite-core field insertion as a continuous map from the form domain
of the CS-regulated positive operator (with the form norm) to `L²`. -/
noncomputable def csFieldFormCLM (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) :
    FormDom (momContRegCSPosSymOp p κ) →L[ℂ] L2d 4 := by
  let f : FormDom (momContRegCSPosSymOp p κ) →ₗ[ℂ] L2d 4 :=
    { toFun := fun x => coreFieldOp (show polyGaussCore (d := 4) from x)
      map_add' := fun x y => by
        change coreFieldOp (show polyGaussCore (d := 4) from x + y) =
          coreFieldOp (show polyGaussCore (d := 4) from x) +
            coreFieldOp (show polyGaussCore (d := 4) from y)
        exact map_add coreFieldOp _ _
      map_smul' := fun r x => by
        change coreFieldOp (r • (show polyGaussCore (d := 4) from x)) =
          r • coreFieldOp (show polyGaussCore (d := 4) from x)
        exact map_smul coreFieldOp r _ }
  refine f.mkContinuous (Real.sqrt 2 / |κ|) fun x => ?_
  have hns := csFieldFormNorm_eq p κ x
  have hsqrt : ‖x‖ =
      Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam
        (show polyGaussCore (d := 4) from x)) := by
    rw [← hns]
    exact (Real.sqrt_sq (norm_nonneg x)).symm
  change ‖coreFieldOp (show polyGaussCore (d := 4) from x)‖ ≤
    (Real.sqrt 2 / |κ|) * ‖x‖
  rw [hsqrt]
  exact momContRegCS_field_norm_le_formNormSq p κ hκ
    (show polyGaussCore (d := 4) from x)

theorem csFieldFormCLM_apply (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (x : FormDom (momContRegCSPosSymOp p κ)) :
    csFieldFormCLM p κ hκ x =
      coreFieldOp (show polyGaussCore (d := 4) from x) := rfl

/-- Continuous extension of the field insertion to the form completion. -/
noncomputable def csFieldFormSpace (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) :
    FormSpace (momContRegCSPosSymOp p κ) →L[ℂ] L2d 4 :=
  (csFieldFormCLM p κ hκ).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ)
      (E := FormDom (momContRegCSPosSymOp p κ)))

theorem csFieldFormSpace_coe (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (x : FormDom (momContRegCSPosSymOp p κ)) :
    csFieldFormSpace p κ hκ (x : FormSpace (momContRegCSPosSymOp p κ)) =
      coreFieldOp (show polyGaussCore (d := 4) from x) := by
  unfold csFieldFormSpace
  change ((csFieldFormCLM p κ hκ).extend (UniformSpace.Completion.toComplL
      (𝕜 := ℂ) (E := FormDom (momContRegCSPosSymOp p κ))))
        (UniformSpace.Completion.toComplL (𝕜 := ℂ)
          (E := FormDom (momContRegCSPosSymOp p κ)) x) = _
  rw [ContinuousLinearMap.extend_eq (csFieldFormCLM p κ hκ)
    (denseRange_toComplL (momContRegCSPosSymOp p κ))
    (isUniformInducing_toComplL (momContRegCSPosSymOp p κ)) x]
  exact csFieldFormCLM_apply p κ hκ x

theorem csFieldFormSpace_norm_le (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) :
    ‖csFieldFormSpace p κ hκ‖ ≤ Real.sqrt 2 / |κ| := by
  have hCLM : ‖csFieldFormCLM p κ hκ‖ ≤ Real.sqrt 2 / |κ| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [csFieldFormCLM_apply]
    have hns := csFieldFormNorm_eq p κ x
    have hsqrt : ‖x‖ =
        Real.sqrt (formNormSq (momContRegCSModel p κ).innerHam
          (show polyGaussCore (d := 4) from x)) := by
      rw [← hns]
      exact (Real.sqrt_sq (norm_nonneg x)).symm
    rw [hsqrt]
    exact momContRegCS_field_norm_le_formNormSq p κ hκ
      (show polyGaussCore (d := 4) from x)
  have hext : ‖csFieldFormSpace p κ hκ‖ ≤
      (1 : NNReal) * ‖csFieldFormCLM p κ hκ‖ := by
    unfold csFieldFormSpace
    exact ContinuousLinearMap.opNorm_extend_le (csFieldFormCLM p κ hκ)
      (denseRange_toComplL (momContRegCSPosSymOp p κ))
      (fun x => by simp [UniformSpace.Completion.coe_toComplL])
  simpa using hext.trans (by simpa using hCLM)

theorem csFieldFormSpace_norm_apply_le (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (k : FormSpace (momContRegCSPosSymOp p κ)) :
    ‖csFieldFormSpace p κ hκ k‖ ≤ (Real.sqrt 2 / |κ|) * ‖k‖ :=
  (csFieldFormSpace p κ hκ).le_opNorm k |>.trans
    (mul_le_mul_of_nonneg_right (csFieldFormSpace_norm_le p κ hκ) (norm_nonneg k))

/-- The linear equivalence between the form completion and its image form domain. -/
noncomputable def csFormExtEquiv (p : Parameters) (κ : ℝ) :
    FormSpace (momContRegCSPosSymOp p κ) ≃ₗ[ℂ]
      formDomain (momContRegCSPosSymOp p κ) :=
  (LinearEquiv.ofInjective (formExt (momContRegCSPosSymOp p κ)).toLinearMap
      (formExt_injective (momContRegCSPosSymOp p κ))).trans
    (LinearEquiv.ofEq _ _ rfl)

/-- The field insertion on the Friedrichs form domain. -/
noncomputable def csFieldFormDomain (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) :
    formDomain (momContRegCSPosSymOp p κ) →ₗ[ℂ] L2d 4 :=
  (csFieldFormSpace p κ hκ).toLinearMap.comp
    (csFormExtEquiv p κ).symm.toLinearMap

theorem csFieldFormDomain_apply (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (v : formDomain (momContRegCSPosSymOp p κ)) :
    csFieldFormDomain p κ hκ v =
      csFieldFormSpace p κ hκ ((csFormExtEquiv p κ).symm v) := rfl

theorem csFieldFormDomain_norm_le (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (v : formDomain (momContRegCSPosSymOp p κ)) :
    ‖csFieldFormDomain p κ hκ v‖ ≤
      (Real.sqrt 2 / |κ|) * ‖(csFormExtEquiv p κ).symm v‖ := by
  rw [csFieldFormDomain_apply]
  exact csFieldFormSpace_norm_apply_le p κ hκ _

theorem csFieldFormDomain_apply_core (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (x : FormDom (momContRegCSPosSymOp p κ)) :
    csFieldFormDomain p κ hκ
      ⟨toAmbient x, dom_le_formDomain (momContRegCSPosSymOp p κ) x.2⟩ =
      coreFieldOp (show polyGaussCore (d := 4) from x) := by
  have heq : csFormExtEquiv p κ (x : FormSpace (momContRegCSPosSymOp p κ)) =
      ⟨toAmbient x, dom_le_formDomain (momContRegCSPosSymOp p κ) x.2⟩ := by
    apply Subtype.ext
    simp [csFormExtEquiv, formExt_coe]
  rw [csFieldFormDomain_apply, ← heq, LinearEquiv.symm_apply_apply]
  exact csFieldFormSpace_coe p κ hκ x

set_option maxHeartbeats 1000000 in
/-- **Field-insertion error transfer on the Friedrichs form domain.**  The
core bound extends by form-norm continuity to all vectors in `formDomain`.
The error is stated in the ambient `L²` error `ε`, the form-norm error `δ`,
and the form norm `R` of `x`. -/
theorem momContRegCS_field_expectation_error_le_formDomain
    (p : Parameters) (κ : ℝ)     (hκ : κ ≠ 0)
    (x y : formDomain (momContRegCSPosSymOp p κ)) {ε δ R : ℝ}
    (hε : ‖x.1 - y.1‖ ≤ ε) (hε0 : 0 ≤ ε)
    (hδ : ‖(csFormExtEquiv p κ).symm x - (csFormExtEquiv p κ).symm y‖ ≤ δ)
    (hR : ‖(csFormExtEquiv p κ).symm x‖ ≤ R) :
    ‖(inner ℂ x.1 (csFieldFormDomain p κ hκ x) : ℂ) -
      (inner ℂ y.1 (csFieldFormDomain p κ hκ y) : ℂ)‖ ≤
      (Real.sqrt 2 / |κ|) * (ε * R + ‖y.1‖ * δ) := by
  have hC : 0 ≤ Real.sqrt 2 / |κ| := by positivity
  have hΦx : ‖csFieldFormDomain p κ hκ x‖ ≤ (Real.sqrt 2 / |κ|) * R :=
    (csFieldFormDomain_norm_le p κ hκ x).trans
      (mul_le_mul_of_nonneg_left hR hC)
  have hlin : csFieldFormDomain p κ hκ (x - y) =
      csFieldFormDomain p κ hκ x - csFieldFormDomain p κ hκ y := map_sub _ _ _
  have hΦd : ‖csFieldFormDomain p κ hκ (x - y)‖ ≤
      (Real.sqrt 2 / |κ|) * δ := by
    have hnorm : ‖(csFormExtEquiv p κ).symm (x - y)‖ ≤ δ := by
      simpa using hδ
    exact (csFieldFormDomain_norm_le p κ hκ (x - y)).trans
      (mul_le_mul_of_nonneg_left hnorm hC)
  have hxy : (x - y).1 = x.1 - y.1 := rfl
  have hsplit : (inner ℂ x.1 (csFieldFormDomain p κ hκ x) : ℂ) -
      (inner ℂ y.1 (csFieldFormDomain p κ hκ y) : ℂ) =
      inner ℂ (x.1 - y.1) (csFieldFormDomain p κ hκ x) +
      inner ℂ y.1 (csFieldFormDomain p κ hκ (x - y)) := by
    have hA : (inner ℂ x.1 (csFieldFormDomain p κ hκ x) : ℂ) -
        (inner ℂ y.1 (csFieldFormDomain p κ hκ x) : ℂ) =
        inner ℂ (x.1 - y.1) (csFieldFormDomain p κ hκ x) := by
      rw [inner_sub_left]
    have hB : (inner ℂ y.1 (csFieldFormDomain p κ hκ x) : ℂ) -
        (inner ℂ y.1 (csFieldFormDomain p κ hκ y) : ℂ) =
        inner ℂ y.1 (csFieldFormDomain p κ hκ (x - y)) := by
      rw [hlin, inner_sub_right]
    calc (inner ℂ x.1 (csFieldFormDomain p κ hκ x) : ℂ) -
          (inner ℂ y.1 (csFieldFormDomain p κ hκ y) : ℂ)
        = ((inner ℂ x.1 (csFieldFormDomain p κ hκ x) : ℂ) -
            (inner ℂ y.1 (csFieldFormDomain p κ hκ x) : ℂ)) +
          ((inner ℂ y.1 (csFieldFormDomain p κ hκ x) : ℂ) -
            (inner ℂ y.1 (csFieldFormDomain p κ hκ y) : ℂ)) := by ring
      _ = inner ℂ (x.1 - y.1) (csFieldFormDomain p κ hκ x) +
          inner ℂ y.1 (csFieldFormDomain p κ hκ (x - y)) := by rw [hA, hB]
  rw [hsplit]
  calc ‖inner ℂ (x.1 - y.1) (csFieldFormDomain p κ hκ x) +
        inner ℂ y.1 (csFieldFormDomain p κ hκ (x - y))‖
      ≤ ‖inner ℂ (x.1 - y.1) (csFieldFormDomain p κ hκ x)‖ +
        ‖inner ℂ y.1 (csFieldFormDomain p κ hκ (x - y))‖ :=
        norm_add_le _ _
    _ ≤ ‖x.1 - y.1‖ * ‖csFieldFormDomain p κ hκ x‖ +
        ‖y.1‖ * ‖csFieldFormDomain p κ hκ (x - y)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ε * ((Real.sqrt 2 / |κ|) * R) +
        ‖y.1‖ * ((Real.sqrt 2 / |κ|) * δ) :=
        add_le_add
          (mul_le_mul hε hΦx (norm_nonneg _) hε0)
          (mul_le_mul_of_nonneg_left hΦd (norm_nonneg _))
    _ = (Real.sqrt 2 / |κ|) * (ε * R + ‖y.1‖ * δ) := by ring

/-! ### Graph-defect certification from a SIRK residual path -/

/-- The form-completion inverse of a resolvent image is `formRiesz`. -/
private theorem csFormExtEquiv_symm_resolvent (p : Parameters) (κ : ℝ) (u : L2d 4) :
    (csFormExtEquiv p κ).symm
      ⟨friedrichsResolvent (momContRegCSPosSymOp p κ) u,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
          (resolvent_mem_friedrichsDomain (momContRegCSPosSymOp p κ) u)⟩ =
      formRiesz (momContRegCSPosSymOp p κ) u := by
  have heq : csFormExtEquiv p κ (formRiesz (momContRegCSPosSymOp p κ) u) =
      ⟨friedrichsResolvent (momContRegCSPosSymOp p κ) u,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
          (resolvent_mem_friedrichsDomain (momContRegCSPosSymOp p κ) u)⟩ := by
    apply Subtype.ext
    simp [csFormExtEquiv, friedrichsResolvent_apply]
  rw [← heq, LinearEquiv.symm_apply_apply]

-- reason: the graph-defect proof unfolds the Friedrichs extension and Riesz map
-- several times, so the default heartbeat limit is too small.
set_option maxHeartbeats 2000000 in
/-- **Form-norm difference bound from ambient and graph errors.**  For two
Friedrichs-domain vectors, the form-completion error is bounded by the ambient
error plus the operator-graph error. -/
private theorem csFormExtEquiv_symm_sub_le_graph (p : Parameters) (κ : ℝ)
    (x y : (momContRegCSInnerFriedrichs p κ).domain) :
    ‖(csFormExtEquiv p κ).symm
          ⟨(x : L2d 4), friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
            (by simpa [momContRegCSInnerFriedrichs] using x.2)⟩ -
        (csFormExtEquiv p κ).symm
          ⟨(y : L2d 4), friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
            (by simpa [momContRegCSInnerFriedrichs] using y.2)⟩‖ ≤
      ‖(momContRegCSInnerFriedrichs p κ).op x -
        (momContRegCSInnerFriedrichs p κ).op y‖ +
        ‖(x : L2d 4) - (y : L2d 4)‖ := by
  let P : PosSymOp (L2d 4) := momContRegCSPosSymOp p κ
  have hdense : Dense (P.dom : Set (L2d 4)) := polyGaussCore_dense (d := 4)
  have hxdom : (x : L2d 4) ∈ friedrichsDomain P := by
    simpa [P, momContRegCSInnerFriedrichs] using x.2
  have hydom : (y : L2d 4) ∈ friedrichsDomain P := by
    simpa [P, momContRegCSInnerFriedrichs] using y.2
  let u : L2d 4 := preim (friedrichsResolvent P) ⟨(x : L2d 4), hxdom⟩
  let v : L2d 4 := preim (friedrichsResolvent P) ⟨(y : L2d 4), hydom⟩
  have hxu : friedrichsResolvent P u = (x : L2d 4) := preim_spec _ _
  have hyv : friedrichsResolvent P v = (y : L2d 4) := preim_spec _ _
  have hT_x : (momContRegCSInnerFriedrichs p κ).op x =
      u - friedrichsResolvent P u := by
    have hxeq : x = (⟨friedrichsResolvent P u,
        resolvent_mem_friedrichsDomain P u⟩ :
        (momContRegCSInnerFriedrichs p κ).domain) := by
      apply Subtype.ext
      exact hxu.symm
    calc (momContRegCSInnerFriedrichs p κ).op x
        = (momContRegCSInnerFriedrichs p κ).op
            ⟨friedrichsResolvent P u, resolvent_mem_friedrichsDomain P u⟩ := by
            rw [hxeq]
      _ = friedrichsOp P hdense ⟨friedrichsResolvent P u,
            resolvent_mem_friedrichsDomain P u⟩ := by
            rfl
      _ = u - friedrichsResolvent P u := friedrichsOp_resolvent P hdense u
  have hT_y : (momContRegCSInnerFriedrichs p κ).op y =
      v - friedrichsResolvent P v := by
    have hyeq : y = (⟨friedrichsResolvent P v,
        resolvent_mem_friedrichsDomain P v⟩ :
        (momContRegCSInnerFriedrichs p κ).domain) := by
      apply Subtype.ext
      exact hyv.symm
    calc (momContRegCSInnerFriedrichs p κ).op y
        = (momContRegCSInnerFriedrichs p κ).op
            ⟨friedrichsResolvent P v, resolvent_mem_friedrichsDomain P v⟩ := by
            rw [hyeq]
      _ = friedrichsOp P hdense ⟨friedrichsResolvent P v,
            resolvent_mem_friedrichsDomain P v⟩ := by
            rfl
      _ = v - friedrichsResolvent P v := friedrichsOp_resolvent P hdense v
  have hsymm_x : (csFormExtEquiv p κ).symm
      ⟨(x : L2d 4), friedrichsDomain_le_formDomain P
        (by simpa [P, momContRegCSInnerFriedrichs] using x.2)⟩ =
      formRiesz P u := by
    have hxform : (⟨(x : L2d 4), friedrichsDomain_le_formDomain P
        (by simpa [P, momContRegCSInnerFriedrichs] using x.2)⟩ :
          formDomain P) =
        ⟨friedrichsResolvent P u,
          friedrichsDomain_le_formDomain P
            (resolvent_mem_friedrichsDomain P u)⟩ := by
      apply Subtype.ext
      exact hxu.symm
    rw [hxform]
    exact csFormExtEquiv_symm_resolvent p κ u
  have hsymm_y : (csFormExtEquiv p κ).symm
      ⟨(y : L2d 4), friedrichsDomain_le_formDomain P
        (by simpa [P, momContRegCSInnerFriedrichs] using y.2)⟩ =
      formRiesz P v := by
    have hyform : (⟨(y : L2d 4), friedrichsDomain_le_formDomain P
        (by simpa [P, momContRegCSInnerFriedrichs] using y.2)⟩ :
          formDomain P) =
        ⟨friedrichsResolvent P v,
          friedrichsDomain_le_formDomain P
            (resolvent_mem_friedrichsDomain P v)⟩ := by
      apply Subtype.ext
      exact hyv.symm
    rw [hyform]
    exact csFormExtEquiv_symm_resolvent p κ v
  have hsub : formRiesz P u - formRiesz P v = formRiesz P (u - v) := by
    have hzero : formRiesz P (0 : L2d 4) = 0 := by
      have h : (inner ℂ (formRiesz P (0 : L2d 4))
          (formRiesz P (0 : L2d 4)) : ℂ) = 0 := by
        rw [formRiesz_spec]
        simp
      exact inner_self_eq_zero.mp h
    have hneg : formRiesz P (-v) = -formRiesz P v := by
      have h0 : formRiesz P v + formRiesz P (-v) = 0 := by
        rw [← formRiesz_add, add_neg_cancel, hzero]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h0
    rw [sub_eq_add_neg, ← hneg, ← formRiesz_add, sub_eq_add_neg]
  have hsymm_goal : (csFormExtEquiv p κ).symm
          ⟨(x : L2d 4), friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
            (by simpa [momContRegCSInnerFriedrichs] using x.2)⟩ -
        (csFormExtEquiv p κ).symm
          ⟨(y : L2d 4), friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
            (by simpa [momContRegCSInnerFriedrichs] using y.2)⟩ =
      formRiesz P (u - v) := by
    rw [hsymm_x, hsymm_y, hsub]
  rw [hsymm_goal]
  have huv : u - v = ((momContRegCSInnerFriedrichs p κ).op x -
      (momContRegCSInnerFriedrichs p κ).op y) + ((x : L2d 4) - (y : L2d 4)) := by
    have hu : u = (momContRegCSInnerFriedrichs p κ).op x + (x : L2d 4) := by
      rw [hT_x, hxu]; abel
    have hv : v = (momContRegCSInnerFriedrichs p κ).op y + (y : L2d 4) := by
      rw [hT_y, hyv]; abel
    rw [hu, hv]; abel
  calc ‖formRiesz P (u - v)‖
      ≤ ‖u - v‖ := norm_formRiesz_le P (u - v)
    _ ≤ ‖(momContRegCSInnerFriedrichs p κ).op x -
          (momContRegCSInnerFriedrichs p κ).op y‖ +
        ‖(x : L2d 4) - (y : L2d 4)‖ := by
        rw [huv]
        exact norm_add_le _ _

/-- **CS-regulated graph-defect certification from a SIRK residual path.**
A residual path `w` in the Friedrichs domain with residual `r` in the domain and
continuous `T r` bounds `‖H w(t) - H e^{-itT} ψ‖` by the initial graph defect
plus the integrated graph norm of the residual. -/
theorem momContRegCS_graphDefect_sirk_error_le (p : Parameters) (κ t : ℝ)
    (ψ : L2d 4) {w w' r : ℝ → L2d 4}
    (ht : 0 ≤ t)
    (hψ : ψ ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (momContRegCSInnerFriedrichs p κ).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (hr_dom : ∀ s, r s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hTr_cont : ContinuousOn
      (fun s => (momContRegCSInnerFriedrichs p κ).op ⟨r s, hr_dom s⟩) (Set.uIcc 0 t)) :
    ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨w t, hw_dom t Set.right_mem_uIcc⟩ -
      (momContRegCSInnerFriedrichs p κ).op
        ⟨momContRegCSInnerFlow p κ t ψ,
          (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ, hψ⟩⟩‖ ≤
      ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨w 0 - ψ,
          (momContRegCSInnerFriedrichs p κ).domain.sub_mem
            (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
        ∫ s in (0 : ℝ)..t,
          ‖(momContRegCSInnerFriedrichs p κ).op ⟨r s, hr_dom s⟩‖ := by
  simpa [momContRegCSInnerFlow] using
    duhamel_graph_error_bound (momContRegCSInnerFriedrichs p κ) ht hw_dom hw_deriv
      hr_eq hr_cont hr_dom hTr_cont ψ hψ

-- reason: the combined residual-to-field proof elaborates several dependent
-- subtype coercions across the Friedrichs domain and form completion.
set_option maxHeartbeats 1000000 in
/-- **Unbounded field-insertion error from a certified SIRK residual path on the
form domain.**  The Duhamel state error gives the ambient error `ε`; the
graph-defect theorem gives `η`; together they give the form-norm error
`δ ≤ η + ε`, which feeds the Friedrichs form-domain field transfer. -/
theorem momContRegCS_field_expectation_error_le_residual
    (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (ψ : L2d 4) {w w' r : ℝ → L2d 4}
    (hψ : ψ ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (momContRegCSInnerFriedrichs p κ).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (hr_dom : ∀ s, r s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hTr_cont : ContinuousOn
      (fun s => (momContRegCSInnerFriedrichs p κ).op ⟨r s, hr_dom s⟩) (Set.uIcc 0 t))
    {R : ℝ}
    (hR : ‖(csFormExtEquiv p κ).symm
      ⟨momContRegCSInnerFlow p κ t ψ,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
          (by simpa [momContRegCSInnerFriedrichs] using
            (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ, hψ⟩)⟩‖ ≤ R) :
    ‖(inner ℂ (momContRegCSInnerFlow p κ t ψ)
          (csFieldFormDomain p κ hκ
            ⟨momContRegCSInnerFlow p κ t ψ,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ, hψ⟩)⟩) : ℂ) -
        (inner ℂ (w t)
          (csFieldFormDomain p κ hκ
            ⟨w t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw_dom t Set.right_mem_uIcc)⟩) : ℂ)‖ ≤
      (Real.sqrt 2 / |κ|) *
        ((‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖) * R +
          ‖w t‖ * ((‖(momContRegCSInnerFriedrichs p κ).op
              ⟨w 0 - ψ,
                (momContRegCSInnerFriedrichs p κ).domain.sub_mem
                  (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
            ∫ s in (0 : ℝ)..t,
              ‖(momContRegCSInnerFriedrichs p κ).op ⟨r s, hr_dom s⟩‖) +
            (‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖))) := by
  let T := momContRegCSInnerFriedrichs p κ
  let P := momContRegCSPosSymOp p κ
  let xd : T.domain := ⟨momContRegCSInnerFlow p κ t ψ,
    T.stoneU_mem_domain t ⟨ψ, hψ⟩⟩
  let yd : T.domain := ⟨w t, hw_dom t Set.right_mem_uIcc⟩
  let ε : ℝ := ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖
  let η : ℝ := ‖T.op ⟨w 0 - ψ,
      T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
    ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖
  have hε0 : 0 ≤ ε := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _))
  have hη0 : 0 ≤ η := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _))
  have hamb : ‖(xd : L2d 4) - (yd : L2d 4)‖ ≤ ε := by
    have h := duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont ψ
    have hTs : T.stoneU t ψ = momContRegCSInnerFlow p κ t ψ := by
      simp [T, momContRegCSInnerFlow]
    simpa [xd, yd, ε] using h
  have hgraph : ‖T.op yd - T.op xd‖ ≤ η := by
    have h := momContRegCS_graphDefect_sirk_error_le p κ t ψ ht hψ hw_dom
      hw_deriv hr_eq hr_cont hr_dom hTr_cont
    simpa [T, xd, yd, η, momContRegCSInnerFlow] using h
  have hδ : ‖(csFormExtEquiv p κ).symm
        ⟨(xd : L2d 4), friedrichsDomain_le_formDomain P
          (by simpa [P, T, momContRegCSInnerFriedrichs] using xd.2)⟩ -
      (csFormExtEquiv p κ).symm
        ⟨(yd : L2d 4), friedrichsDomain_le_formDomain P
          (by simpa [P, T, momContRegCSInnerFriedrichs] using yd.2)⟩‖ ≤ η + ε := by
    have hform := csFormExtEquiv_symm_sub_le_graph p κ xd yd
    have hg : ‖T.op xd - T.op yd‖ ≤ η := by
      rwa [norm_sub_rev] at hgraph
    have ha := hamb
    calc ‖(csFormExtEquiv p κ).symm _ - (csFormExtEquiv p κ).symm _‖
        ≤ ‖T.op xd - T.op yd‖ + ‖(xd : L2d 4) - (yd : L2d 4)‖ := hform
      _ ≤ η + ε := add_le_add hg ha
  have hR' : ‖(csFormExtEquiv p κ).symm
      ⟨(xd : L2d 4), friedrichsDomain_le_formDomain P
        (by simpa [P, T, momContRegCSInnerFriedrichs] using xd.2)⟩‖ ≤ R := by
    simpa [P, T, xd] using hR
  have hfield := momContRegCS_field_expectation_error_le_formDomain p κ hκ
    ⟨(xd : L2d 4), friedrichsDomain_le_formDomain P
      (by simpa [P, T, momContRegCSInnerFriedrichs] using xd.2)⟩
    ⟨(yd : L2d 4), friedrichsDomain_le_formDomain P
      (by simpa [P, T, momContRegCSInnerFriedrichs] using yd.2)⟩
    hamb hε0 hδ hR'
  have hδ' : ‖(csFormExtEquiv p κ).symm _ - (csFormExtEquiv p κ).symm _‖ ≤ η + ε := hδ
  calc ‖(inner ℂ (momContRegCSInnerFlow p κ t ψ) (csFieldFormDomain p κ hκ _) : ℂ) -
        (inner ℂ (w t) (csFieldFormDomain p κ hκ _) : ℂ)‖
      ≤ (Real.sqrt 2 / |κ|) * (ε * R + ‖w t‖ * (η + ε)) := by
        simpa [xd, yd, ε, η, T] using hfield
    _ = (Real.sqrt 2 / |κ|) *
        ((‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖) * R +
          ‖w t‖ * ((‖T.op ⟨w 0 - ψ,
              T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
            ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖) +
            (‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖))) := by
        simp only [ε, η, T]

/-! ### Form-domain field insertion at `κ = 0` -/

/-- The Hermite-core field insertion as a continuous map from the form domain
of the `κ = 0` CS model to `L²`, with the finite coefficient `momContFieldCoeff`.
-/
noncomputable def zeroFieldFormCLM (p : Parameters) :
    FormDom (momContRegCSPosSymOp p 0) →L[ℂ] L2d 4 := by
  let f : FormDom (momContRegCSPosSymOp p 0) →ₗ[ℂ] L2d 4 :=
    { toFun := fun x => coreFieldOp (show polyGaussCore (d := 4) from x)
      map_add' := fun x y => by
        change coreFieldOp (show polyGaussCore (d := 4) from x + y) =
          coreFieldOp (show polyGaussCore (d := 4) from x) +
            coreFieldOp (show polyGaussCore (d := 4) from y)
        exact map_add coreFieldOp _ _
      map_smul' := fun r x => by
        change coreFieldOp (r • (show polyGaussCore (d := 4) from x)) =
          r • coreFieldOp (show polyGaussCore (d := 4) from x)
        exact map_smul coreFieldOp r _ }
  refine f.mkContinuous (momContFieldCoeff p) fun x => ?_
  have hns := csFieldFormNorm_eq p 0 x
  have hsqrt : ‖x‖ =
      Real.sqrt (formNormSq (momContRegCSModel p 0).innerHam
        (show polyGaussCore (d := 4) from x)) := by
    rw [← hns]
    exact (Real.sqrt_sq (norm_nonneg x)).symm
  change ‖coreFieldOp (show polyGaussCore (d := 4) from x)‖ ≤
    momContFieldCoeff p * ‖x‖
  rw [hsqrt]
  exact momContRegCS_zero_field_norm_le_formNormSq p _

theorem zeroFieldFormCLM_apply (p : Parameters)
    (x : FormDom (momContRegCSPosSymOp p 0)) :
    zeroFieldFormCLM p x =
      coreFieldOp (show polyGaussCore (d := 4) from x) := rfl

/-- Continuous extension of the `κ = 0` field insertion to the form completion. -/
noncomputable def zeroFieldFormSpace (p : Parameters) :
    FormSpace (momContRegCSPosSymOp p 0) →L[ℂ] L2d 4 :=
  (zeroFieldFormCLM p).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ)
      (E := FormDom (momContRegCSPosSymOp p 0)))

theorem zeroFieldFormSpace_coe (p : Parameters)
    (x : FormDom (momContRegCSPosSymOp p 0)) :
    zeroFieldFormSpace p (x : FormSpace (momContRegCSPosSymOp p 0)) =
      coreFieldOp (show polyGaussCore (d := 4) from x) := by
  unfold zeroFieldFormSpace
  change ((zeroFieldFormCLM p).extend (UniformSpace.Completion.toComplL
      (𝕜 := ℂ) (E := FormDom (momContRegCSPosSymOp p 0))))
        (UniformSpace.Completion.toComplL (𝕜 := ℂ)
          (E := FormDom (momContRegCSPosSymOp p 0)) x) = _
  rw [ContinuousLinearMap.extend_eq (zeroFieldFormCLM p)
    (denseRange_toComplL (momContRegCSPosSymOp p 0))
    (isUniformInducing_toComplL (momContRegCSPosSymOp p 0)) x]
  exact zeroFieldFormCLM_apply p x

theorem zeroFieldFormSpace_norm_le (p : Parameters) :
    ‖zeroFieldFormSpace p‖ ≤ momContFieldCoeff p := by
  have hCLM : ‖zeroFieldFormCLM p‖ ≤ momContFieldCoeff p := by
    refine ContinuousLinearMap.opNorm_le_bound _ (momContFieldCoeff_nonneg p) fun x => ?_
    rw [zeroFieldFormCLM_apply]
    have hns := csFieldFormNorm_eq p 0 x
    have hsqrt : ‖x‖ =
        Real.sqrt (formNormSq (momContRegCSModel p 0).innerHam
          (show polyGaussCore (d := 4) from x)) := by
      rw [← hns]
      exact (Real.sqrt_sq (norm_nonneg x)).symm
    rw [hsqrt]
    exact momContRegCS_zero_field_norm_le_formNormSq p _
  have hext : ‖zeroFieldFormSpace p‖ ≤ (1 : NNReal) * ‖zeroFieldFormCLM p‖ := by
    unfold zeroFieldFormSpace
    exact ContinuousLinearMap.opNorm_extend_le (zeroFieldFormCLM p)
      (denseRange_toComplL (momContRegCSPosSymOp p 0))
      (fun x => by simp [UniformSpace.Completion.coe_toComplL])
  simpa using hext.trans (by simpa using hCLM)

theorem zeroFieldFormSpace_norm_apply_le (p : Parameters)
    (k : FormSpace (momContRegCSPosSymOp p 0)) :
    ‖zeroFieldFormSpace p k‖ ≤ momContFieldCoeff p * ‖k‖ :=
  (zeroFieldFormSpace p).le_opNorm k |>.trans
    (mul_le_mul_of_nonneg_right (zeroFieldFormSpace_norm_le p) (norm_nonneg k))

/-- The field insertion on the `κ = 0` Friedrichs form domain. -/
noncomputable def zeroFieldFormDomain (p : Parameters) :
    formDomain (momContRegCSPosSymOp p 0) →ₗ[ℂ] L2d 4 :=
  (zeroFieldFormSpace p).toLinearMap.comp
    (csFormExtEquiv p 0).symm.toLinearMap

theorem zeroFieldFormDomain_apply (p : Parameters)
    (v : formDomain (momContRegCSPosSymOp p 0)) :
    zeroFieldFormDomain p v =
      zeroFieldFormSpace p ((csFormExtEquiv p 0).symm v) := rfl

theorem zeroFieldFormDomain_norm_le (p : Parameters)
    (v : formDomain (momContRegCSPosSymOp p 0)) :
    ‖zeroFieldFormDomain p v‖ ≤
      momContFieldCoeff p * ‖(csFormExtEquiv p 0).symm v‖ := by
  rw [zeroFieldFormDomain_apply]
  exact zeroFieldFormSpace_norm_apply_le p _

theorem zeroFieldFormDomain_apply_core (p : Parameters)
    (x : FormDom (momContRegCSPosSymOp p 0)) :
    zeroFieldFormDomain p
      ⟨toAmbient x, dom_le_formDomain (momContRegCSPosSymOp p 0) x.2⟩ =
      coreFieldOp (show polyGaussCore (d := 4) from x) := by
  have heq : csFormExtEquiv p 0 (x : FormSpace (momContRegCSPosSymOp p 0)) =
      ⟨toAmbient x, dom_le_formDomain (momContRegCSPosSymOp p 0) x.2⟩ := by
    apply Subtype.ext
    simp [csFormExtEquiv, formExt_coe]
  rw [zeroFieldFormDomain_apply, ← heq, LinearEquiv.symm_apply_apply]
  exact zeroFieldFormSpace_coe p x

set_option maxHeartbeats 1000000 in
/-- **Field-insertion error transfer on the form domain at `κ = 0`.**  The
unregulated quartic field bound `momContRegCS_zero_field_norm_le_formNormSq`
extends by form-norm continuity to the full Friedrichs form domain, with
coefficient `momContFieldCoeff p`. -/
theorem momContRegCS_zero_field_expectation_error_le_formDomain
    (p : Parameters)
    (x y : formDomain (momContRegCSPosSymOp p 0)) {ε δ R : ℝ}
    (hε : ‖x.1 - y.1‖ ≤ ε) (hε0 : 0 ≤ ε)
    (hδ : ‖(csFormExtEquiv p 0).symm x - (csFormExtEquiv p 0).symm y‖ ≤ δ)
    (hR : ‖(csFormExtEquiv p 0).symm x‖ ≤ R) :
    ‖(inner ℂ x.1 (zeroFieldFormDomain p x) : ℂ) -
      (inner ℂ y.1 (zeroFieldFormDomain p y) : ℂ)‖ ≤
      momContFieldCoeff p * (ε * R + ‖y.1‖ * δ) := by
  have hC : 0 ≤ momContFieldCoeff p := momContFieldCoeff_nonneg p
  have hΦx : ‖zeroFieldFormDomain p x‖ ≤ momContFieldCoeff p * R :=
    (zeroFieldFormDomain_norm_le p x).trans
      (mul_le_mul_of_nonneg_left hR hC)
  have hlin : zeroFieldFormDomain p (x - y) =
      zeroFieldFormDomain p x - zeroFieldFormDomain p y := map_sub _ _ _
  have hΦd : ‖zeroFieldFormDomain p (x - y)‖ ≤
      momContFieldCoeff p * δ := by
    have hnorm : ‖(csFormExtEquiv p 0).symm (x - y)‖ ≤ δ := by
      simpa using hδ
    exact (zeroFieldFormDomain_norm_le p (x - y)).trans
      (mul_le_mul_of_nonneg_left hnorm hC)
  have hsplit : (inner ℂ x.1 (zeroFieldFormDomain p x) : ℂ) -
      (inner ℂ y.1 (zeroFieldFormDomain p y) : ℂ) =
      inner ℂ (x.1 - y.1) (zeroFieldFormDomain p x) +
      inner ℂ y.1 (zeroFieldFormDomain p (x - y)) := by
    have hA : (inner ℂ x.1 (zeroFieldFormDomain p x) : ℂ) -
        (inner ℂ y.1 (zeroFieldFormDomain p x) : ℂ) =
        inner ℂ (x.1 - y.1) (zeroFieldFormDomain p x) := by
      rw [inner_sub_left]
    have hB : (inner ℂ y.1 (zeroFieldFormDomain p x) : ℂ) -
        (inner ℂ y.1 (zeroFieldFormDomain p y) : ℂ) =
        inner ℂ y.1 (zeroFieldFormDomain p (x - y)) := by
      rw [hlin, inner_sub_right]
    calc (inner ℂ x.1 (zeroFieldFormDomain p x) : ℂ) -
          (inner ℂ y.1 (zeroFieldFormDomain p y) : ℂ)
        = ((inner ℂ x.1 (zeroFieldFormDomain p x) : ℂ) -
            (inner ℂ y.1 (zeroFieldFormDomain p x) : ℂ)) +
          ((inner ℂ y.1 (zeroFieldFormDomain p x) : ℂ) -
            (inner ℂ y.1 (zeroFieldFormDomain p y) : ℂ)) := by ring
      _ = inner ℂ (x.1 - y.1) (zeroFieldFormDomain p x) +
          inner ℂ y.1 (zeroFieldFormDomain p (x - y)) := by rw [hA, hB]
  rw [hsplit]
  calc ‖inner ℂ (x.1 - y.1) (zeroFieldFormDomain p x) +
        inner ℂ y.1 (zeroFieldFormDomain p (x - y))‖
      ≤ ‖inner ℂ (x.1 - y.1) (zeroFieldFormDomain p x)‖ +
        ‖inner ℂ y.1 (zeroFieldFormDomain p (x - y))‖ := norm_add_le _ _
    _ ≤ ‖x.1 - y.1‖ * ‖zeroFieldFormDomain p x‖ +
        ‖y.1‖ * ‖zeroFieldFormDomain p (x - y)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ε * (momContFieldCoeff p * R) +
        ‖y.1‖ * (momContFieldCoeff p * δ) :=
        add_le_add
          (mul_le_mul hε hΦx (norm_nonneg _) hε0)
          (mul_le_mul_of_nonneg_left hΦd (norm_nonneg _))
    _ = momContFieldCoeff p * (ε * R + ‖y.1‖ * δ) := by ring

-- reason: the combined residual-to-field proof elaborates several dependent
-- subtype coercions across the Friedrichs domain and form completion.
set_option maxHeartbeats 1000000 in
/-- **Field-insertion error from a certified SIRK residual path at `κ = 0`.**
The Duhamel state error gives the ambient error `ε`; the graph-defect theorem
gives `η`; together they give the form-norm error `δ ≤ η + ε`, which feeds the
unregulated form-domain field transfer with coefficient `momContFieldCoeff p`. -/
theorem momContRegCS_zero_field_expectation_error_le_residual
    (p : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (ψ : L2d 4) {w w' r : ℝ → L2d 4}
    (hψ : ψ ∈ (momContRegCSInnerFriedrichs p 0).domain)
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (momContRegCSInnerFriedrichs p 0).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (momContRegCSInnerFriedrichs p 0).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (hr_dom : ∀ s, r s ∈ (momContRegCSInnerFriedrichs p 0).domain)
    (hTr_cont : ContinuousOn
      (fun s => (momContRegCSInnerFriedrichs p 0).op ⟨r s, hr_dom s⟩) (Set.uIcc 0 t))
    {R : ℝ}
    (hR : ‖(csFormExtEquiv p 0).symm
      ⟨momContRegCSInnerFlow p 0 t ψ,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
          (by simpa [momContRegCSInnerFriedrichs] using
            (momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t ⟨ψ, hψ⟩)⟩‖ ≤ R) :
    ‖(inner ℂ (momContRegCSInnerFlow p 0 t ψ)
          (zeroFieldFormDomain p
            ⟨momContRegCSInnerFlow p 0 t ψ,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t ⟨ψ, hψ⟩)⟩) : ℂ) -
        (inner ℂ (w t)
          (zeroFieldFormDomain p
            ⟨w t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw_dom t Set.right_mem_uIcc)⟩) : ℂ)‖ ≤
      momContFieldCoeff p *
        ((‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖) * R +
          ‖w t‖ * ((‖(momContRegCSInnerFriedrichs p 0).op
              ⟨w 0 - ψ,
                (momContRegCSInnerFriedrichs p 0).domain.sub_mem
                  (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
            ∫ s in (0 : ℝ)..t,
              ‖(momContRegCSInnerFriedrichs p 0).op ⟨r s, hr_dom s⟩‖) +
            (‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖))) := by
  let T := momContRegCSInnerFriedrichs p 0
  let P := momContRegCSPosSymOp p 0
  let xd : T.domain := ⟨momContRegCSInnerFlow p 0 t ψ,
    T.stoneU_mem_domain t ⟨ψ, hψ⟩⟩
  let yd : T.domain := ⟨w t, hw_dom t Set.right_mem_uIcc⟩
  let ε : ℝ := ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖
  let η : ℝ := ‖T.op ⟨w 0 - ψ,
      T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
    ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖
  have hε0 : 0 ≤ ε := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _))
  have hη0 : 0 ≤ η := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _))
  have hamb : ‖(xd : L2d 4) - (yd : L2d 4)‖ ≤ ε := by
    have h := duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont ψ
    have hTs : T.stoneU t ψ = momContRegCSInnerFlow p 0 t ψ := by
      simp [T, momContRegCSInnerFlow]
    simpa [xd, yd, ε] using h
  have hgraph : ‖T.op yd - T.op xd‖ ≤ η := by
    have h := momContRegCS_graphDefect_sirk_error_le p 0 t ψ ht hψ hw_dom
      hw_deriv hr_eq hr_cont hr_dom hTr_cont
    simpa [T, xd, yd, η, momContRegCSInnerFlow] using h
  have hδ : ‖(csFormExtEquiv p 0).symm
        ⟨(xd : L2d 4), friedrichsDomain_le_formDomain P
          (by simpa [P, T, momContRegCSInnerFriedrichs] using xd.2)⟩ -
      (csFormExtEquiv p 0).symm
        ⟨(yd : L2d 4), friedrichsDomain_le_formDomain P
          (by simpa [P, T, momContRegCSInnerFriedrichs] using yd.2)⟩‖ ≤ η + ε := by
    have hform := csFormExtEquiv_symm_sub_le_graph p 0 xd yd
    have hg : ‖T.op xd - T.op yd‖ ≤ η := by
      rwa [norm_sub_rev] at hgraph
    have ha := hamb
    calc ‖(csFormExtEquiv p 0).symm _ - (csFormExtEquiv p 0).symm _‖
        ≤ ‖T.op xd - T.op yd‖ + ‖(xd : L2d 4) - (yd : L2d 4)‖ := hform
      _ ≤ η + ε := add_le_add hg ha
  have hR' : ‖(csFormExtEquiv p 0).symm
      ⟨(xd : L2d 4), friedrichsDomain_le_formDomain P
        (by simpa [P, T, momContRegCSInnerFriedrichs] using xd.2)⟩‖ ≤ R := by
    simpa [P, T, xd] using hR
  have hfield := momContRegCS_zero_field_expectation_error_le_formDomain p
    ⟨(xd : L2d 4), friedrichsDomain_le_formDomain P
      (by simpa [P, T, momContRegCSInnerFriedrichs] using xd.2)⟩
    ⟨(yd : L2d 4), friedrichsDomain_le_formDomain P
      (by simpa [P, T, momContRegCSInnerFriedrichs] using yd.2)⟩
    hamb hε0 hδ hR'
  have hδ' : ‖(csFormExtEquiv p 0).symm _ - (csFormExtEquiv p 0).symm _‖ ≤ η + ε := hδ
  calc ‖(inner ℂ (momContRegCSInnerFlow p 0 t ψ) (zeroFieldFormDomain p _) : ℂ) -
        (inner ℂ (w t) (zeroFieldFormDomain p _) : ℂ)‖
      ≤ momContFieldCoeff p * (ε * R + ‖w t‖ * (η + ε)) := by
        simpa [xd, yd, ε, η, T] using hfield
    _ = momContFieldCoeff p *
        ((‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖) * R +
          ‖w t‖ * ((‖T.op ⟨w 0 - ψ,
              T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
            ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖) +
            (‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖))) := by
        simp only [ε, η, T]

-- reason: the combined shift wrapper carries both regulator residual paths
-- and unfolds the dependent form-domain coercions.
set_option maxHeartbeats 1000000 in
/-- **Field-insertion shift error from certified SIRK residual paths.**
Combines the positive-regulator residual bound and the unregulated residual
bound to discharge the state-error hypotheses of
`momContRegCS_field_shift_formDomain_zero_error_le`: the ambient and form-norm
errors `ε₁, δ₁, ε₀, δ₀` are replaced by the residual-path quantities on both
sides, and only the residual paths and the exact-flow form-norm bounds remain. -/
theorem momContRegCS_field_shift_formDomain_zero_error_le_residual
    (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (ψ₁ : L2d 4) {w₁ w₁' r₁ : ℝ → L2d 4}
    (hψ₁ : ψ₁ ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw₁_dom : ∀ s ∈ Set.uIcc 0 t, w₁ s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hw₁_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w₁ (w₁' s) s)
    (hr₁_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r₁ s = w₁' s +
        Complex.I • (momContRegCSInnerFriedrichs p κ).op ⟨w₁ s, hw₁_dom s hs⟩)
    (hr₁_cont : ContinuousOn r₁ (Set.uIcc 0 t))
    (hr₁_dom : ∀ s, r₁ s ∈ (momContRegCSInnerFriedrichs p κ).domain)
    (hTr₁_cont : ContinuousOn
      (fun s => (momContRegCSInnerFriedrichs p κ).op ⟨r₁ s, hr₁_dom s⟩)
      (Set.uIcc 0 t))
    {R₁ : ℝ}
    (hR₁ : ‖(csFormExtEquiv p κ).symm
      ⟨momContRegCSInnerFlow p κ t ψ₁,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
          (by simpa [momContRegCSInnerFriedrichs] using
            (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ₁, hψ₁⟩)⟩‖ ≤ R₁)
    (ψ₀ : L2d 4) {w₀ w₀' r₀ : ℝ → L2d 4}
    (hψ₀ : ψ₀ ∈ (momContRegCSInnerFriedrichs p 0).domain)
    (hw₀_dom : ∀ s ∈ Set.uIcc 0 t, w₀ s ∈ (momContRegCSInnerFriedrichs p 0).domain)
    (hw₀_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w₀ (w₀' s) s)
    (hr₀_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r₀ s = w₀' s +
        Complex.I • (momContRegCSInnerFriedrichs p 0).op ⟨w₀ s, hw₀_dom s hs⟩)
    (hr₀_cont : ContinuousOn r₀ (Set.uIcc 0 t))
    (hr₀_dom : ∀ s, r₀ s ∈ (momContRegCSInnerFriedrichs p 0).domain)
    (hTr₀_cont : ContinuousOn
      (fun s => (momContRegCSInnerFriedrichs p 0).op ⟨r₀ s, hr₀_dom s⟩)
      (Set.uIcc 0 t))
    {R₀ : ℝ}
    (hR₀ : ‖(csFormExtEquiv p 0).symm
      ⟨momContRegCSInnerFlow p 0 t ψ₀,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
          (by simpa [momContRegCSInnerFriedrichs] using
            (momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t ⟨ψ₀, hψ₀⟩)⟩‖ ≤ R₀) :
    ‖((inner ℂ (momContRegCSInnerFlow p κ t ψ₁)
          (csFieldFormDomain p κ hκ
            ⟨momContRegCSInnerFlow p κ t ψ₁,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ₁, hψ₁⟩)⟩) : ℂ) -
        (inner ℂ (momContRegCSInnerFlow p 0 t ψ₀)
          (zeroFieldFormDomain p
            ⟨momContRegCSInnerFlow p 0 t ψ₀,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t ⟨ψ₀, hψ₀⟩)⟩) : ℂ)) -
      ((inner ℂ (w₁ t)
          (csFieldFormDomain p κ hκ
            ⟨w₁ t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw₁_dom t Set.right_mem_uIcc)⟩) : ℂ) -
        (inner ℂ (w₀ t)
          (zeroFieldFormDomain p
            ⟨w₀ t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw₀_dom t Set.right_mem_uIcc)⟩) : ℂ))‖ ≤
      (Real.sqrt 2 / |κ|) *
        ((‖ψ₁ - w₁ 0‖ + ∫ s in (0 : ℝ)..t, ‖r₁ s‖) * R₁ +
          ‖w₁ t‖ * ((‖(momContRegCSInnerFriedrichs p κ).op
              ⟨w₁ 0 - ψ₁,
                (momContRegCSInnerFriedrichs p κ).domain.sub_mem
                  (hw₁_dom 0 Set.left_mem_uIcc) hψ₁⟩‖ +
            ∫ s in (0 : ℝ)..t,
              ‖(momContRegCSInnerFriedrichs p κ).op ⟨r₁ s, hr₁_dom s⟩‖) +
            (‖ψ₁ - w₁ 0‖ + ∫ s in (0 : ℝ)..t, ‖r₁ s‖))) +
        momContFieldCoeff p *
        ((‖ψ₀ - w₀ 0‖ + ∫ s in (0 : ℝ)..t, ‖r₀ s‖) * R₀ +
          ‖w₀ t‖ * ((‖(momContRegCSInnerFriedrichs p 0).op
              ⟨w₀ 0 - ψ₀,
                (momContRegCSInnerFriedrichs p 0).domain.sub_mem
                  (hw₀_dom 0 Set.left_mem_uIcc) hψ₀⟩‖ +
            ∫ s in (0 : ℝ)..t,
              ‖(momContRegCSInnerFriedrichs p 0).op ⟨r₀ s, hr₀_dom s⟩‖) +
            (‖ψ₀ - w₀ 0‖ + ∫ s in (0 : ℝ)..t, ‖r₀ s‖))) := by
  have h1 := momContRegCS_field_expectation_error_le_residual p κ hκ t ht ψ₁
    hψ₁ hw₁_dom hw₁_deriv hr₁_eq hr₁_cont hr₁_dom hTr₁_cont hR₁
  have h0 := momContRegCS_zero_field_expectation_error_le_residual p t ht ψ₀
    hψ₀ hw₀_dom hw₀_deriv hr₀_eq hr₀_cont hr₀_dom hTr₀_cont hR₀
  have hsplit :
      ((inner ℂ (momContRegCSInnerFlow p κ t ψ₁)
          (csFieldFormDomain p κ hκ
            ⟨momContRegCSInnerFlow p κ t ψ₁,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ₁, hψ₁⟩)⟩) : ℂ) -
        (inner ℂ (momContRegCSInnerFlow p 0 t ψ₀)
          (zeroFieldFormDomain p
            ⟨momContRegCSInnerFlow p 0 t ψ₀,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t ⟨ψ₀, hψ₀⟩)⟩) : ℂ)) -
      ((inner ℂ (w₁ t)
          (csFieldFormDomain p κ hκ
            ⟨w₁ t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw₁_dom t Set.right_mem_uIcc)⟩) : ℂ) -
        (inner ℂ (w₀ t)
          (zeroFieldFormDomain p
            ⟨w₀ t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw₀_dom t Set.right_mem_uIcc)⟩) : ℂ)) =
      ((inner ℂ (momContRegCSInnerFlow p κ t ψ₁)
          (csFieldFormDomain p κ hκ
            ⟨momContRegCSInnerFlow p κ t ψ₁,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t ⟨ψ₁, hψ₁⟩)⟩) : ℂ) -
        (inner ℂ (w₁ t)
          (csFieldFormDomain p κ hκ
            ⟨w₁ t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw₁_dom t Set.right_mem_uIcc)⟩) : ℂ)) -
      ((inner ℂ (momContRegCSInnerFlow p 0 t ψ₀)
          (zeroFieldFormDomain p
            ⟨momContRegCSInnerFlow p 0 t ψ₀,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t ⟨ψ₀, hψ₀⟩)⟩) : ℂ) -
        (inner ℂ (w₀ t)
          (zeroFieldFormDomain p
            ⟨w₀ t, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
              (by simpa [momContRegCSInnerFriedrichs] using
                hw₀_dom t Set.right_mem_uIcc)⟩) : ℂ)) := by ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add h1 h0)

end FieldInsertion

end

end BookProof.Phi4
