import BookProof.Phi4.ChapterScalarWindows
import BookProof.Sirk.ChapterSirkSingleTimeShift
import BookProof.Sirk.ChapterSirkSpectralGeometry
import BookProof.Sirk.ChapterSirkPerSystemFlowBound

/-!
# Wiring the continuous-momentum scalar model into `BookProof.Sirk`

`ChapterScalarWindows.window_solve_convergence` gives strong convergence of the
finite-window Hamiltonians' resolvents and locally uniform convergence of their
Stone flows.  This chapter records the single-time consequence through
`BookProof.SirkSingleTime.singleTime_flow_tendsto_of_strongResAt`, so the SIRK
single-time framework applies to the continuous-momentum scalar model.
-/

namespace BookProof.Phi4

open Filter Topology
open BookProof.HermiteProductCore BookProof.EsaClosure BookProof.FarisLavine
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.SirkSingleTime
open BookProof.ChapterSirkSpectralGeometry BookProof.HashimotoShiftInvert
open BookProof.YangMillsFriedrichs BookProof.ChapterH9 BookProof.ChapterH4 BookProof.ChapterH6
open BookProof.ChapterSirkPerSystemFlowBound BookProof.ChapterSirkEndToEnd

noncomputable section

variable {d k r : ℕ} (M : Model d k r) (hd : 0 < d)
  {T : UnboundedSelfAdjoint (L2d d)} (ext : IsSelfAdjointExtension M.innerHam T.op)

/-- **Single-time flow convergence of the finite-window scalar Hamiltonians.** -/
theorem window_flow_tendsto (x : L2d d) (t : ℝ) :
    Tendsto (fun n => (M.windowHam hd ext n).stoneU t x) atTop
      (𝓝 (T.stoneU t x)) := by
  have h := (M.window_solve_convergence hd ext).2 x |t| (abs_nonneg t)
  exact h.tendsto_at ⟨neg_abs_le t, le_abs_self t⟩

/-- **Single-time flow convergence from one shift.**  The window flow convergence
is also obtained from the single fixed shift `ℓ = 1` via
`singleTime_flow_tendsto_of_strongResAt`. -/
theorem window_flow_tendsto_of_strongResAt (x : L2d d) (t : ℝ) :
    Tendsto (fun n => (M.windowHam hd ext n).stoneU t x) atTop
      (𝓝 (T.stoneU t x)) := by
  have hconv := (M.window_solve_convergence hd ext).1 1 one_ne_zero
  have hres : StrongResAt T (M.windowHam hd ext) 1 := fun y => hconv y
  exact singleTime_flow_tendsto_of_strongResAt (T := T) (S := M.windowHam hd ext)
    one_ne_zero hres x t

/-- **Positive real-shift Crouzeix domain of the scalar model.**  The Friedrichs
shift-invert `R = (A + γ)⁻¹` of the inner Hamiltonian has numerical range in the
real segment `[0, γ⁻¹]`, and every isometric Krylov compression inherits that
segment. -/
theorem phi4_sirk_crouzeix_domain (M : Model d k r) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d d)) (A : Dom →ₗ[ℂ] L2d d)
      (R : L2d d →L[ℂ] L2d d),
      IsPositiveSelfAdjointExtension M.innerHam A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d d),
          (∀ x, ‖V x‖ = ‖x‖) →
            convexHull ℝ (numRange (compress V R)) ⊆ realSegment 0 γ⁻¹ := by
  obtain ⟨Dom, A, hpsa⟩ := M.positive_extension
  have hsym : SymmetricOn Dom A := hpsa.2.1
  have hpos : ∀ y : Dom, 0 ≤ quadForm A y := hpsa.2.2.1
  have hsa := hpsa.2.2.2
  obtain ⟨R, hR⟩ := exists_isShiftInvert hpos hγ (shiftMap_surjective hsym hpos hsa hγ)
  have hRsa : IsSelfAdjoint R := hR.isSelfAdjoint hsym
  refine ⟨Dom, A, R, hpsa, hR, hRsa,
    numRange_subset_realSegment_of_shiftInvert hR hsym hpos hγ, ?_⟩
  intro m V hViso
  exact crouzeix_domain_shiftInvert hR hsym hpos hγ V hViso

/-- **End-to-end SIRK bound for the scalar model at a positive real shift.**
The shift-invert of the Friedrichs extension has Crouzeix domain `[0, γ⁻¹]`, so
every order-`m` rational scheme satisfying the two Crouzeix estimates on that
segment is within `sirkBound` of the exact propagator at the seed. -/
theorem phi4_sirk_flow_error_bound (M : Model d k r) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d d)) (A : Dom →ₗ[ℂ] L2d d)
      (R : L2d d →L[ℂ] L2d d),
      IsPositiveSelfAdjointExtension M.innerHam A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d d)
          (s : RationalScheme (L2d d) (EuclideanSpace ℂ (Fin m))) (C Dmin h : ℝ),
          IsSirkScheme R V (realSegment 0 γ⁻¹) C Dmin h m s →
          ∀ (flow : L2d d →L[ℂ] L2d d), flow = s.psiX →
          ∀ v : L2d d, V (V.adjoint v) = v →
            ‖flow v - sirkApprox V s.psiB v‖ ≤ sirkBound C Dmin h ‖v‖ m := by
  obtain ⟨Dom, A, R, hpsa, hR, hsa, hseg, -⟩ := phi4_sirk_crouzeix_domain M hγ
  exact ⟨Dom, A, R, hpsa, hR, hsa, hseg,
    fun _ _ _ _ _ _ hs flow hflow v hv => sirk_scheme_bound hs hseg flow hflow v hv⟩

/-- **Convergence of the scalar reduced flows.**  With the Crouzeix constants
fixed on `[0, γ⁻¹]` and `h > 0`, the order-`m` SIRK approximants converge to the
exact propagator at every seed in the retained subspace. -/
theorem phi4_sirk_flow_error_tendsto_zero (M : Model d k r) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d d)) (A : Dom →ₗ[ℂ] L2d d)
      (R : L2d d →L[ℂ] L2d d),
      IsPositiveSelfAdjointExtension M.innerHam A ∧
        IsShiftInvert A γ R ∧ numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (V : ∀ m : ℕ, EuclideanSpace ℂ (Fin m) →L[ℂ] L2d d)
          (s : ∀ m : ℕ, RationalScheme (L2d d) (EuclideanSpace ℂ (Fin m)))
          (C Dmin h : ℝ), 0 < h →
          (∀ m, IsSirkScheme R (V m) (realSegment 0 γ⁻¹) C Dmin h m (s m)) →
          ∀ (flow : L2d d →L[ℂ] L2d d), (∀ m, flow = (s m).psiX) →
          ∀ v : L2d d, (∀ m, V m ((V m).adjoint v) = v) →
            Tendsto (fun m => ‖flow v - sirkApprox (V m) (s m).psiB v‖) atTop (𝓝 0) := by
  obtain ⟨Dom, A, R, hpsa, hR, -, hseg, -⟩ := phi4_sirk_crouzeix_domain M hγ
  exact ⟨Dom, A, R, hpsa, hR, hseg,
    fun V s _ _ _ hh hs flow hflow v hv => sirk_scheme_tendsto hh hseg V s hs flow hflow v hv⟩

/-- **Complex-shift Crouzeix domain of the scalar model.**  From
`Model.mehler_sirk`, every non-real shift `z j` gives a shift-invert `R j` whose
numerical range, and that of each isometric compression, lies in the disc of
radius `|Im (z j)|⁻¹`. -/
theorem phi4_sirk_crouzeix_domain_complex (M : Model d k r)
    (e : ℕ ≃ (Fin d →₀ ℕ)) (z : ℕ → ℂ) (hz : ∀ j, (z j).im ≠ 0) :
    ∃ (Dom : Submodule ℂ (L2d d)) (A : Dom →ₗ[ℂ] L2d d)
      (R : ℕ → L2d d →L[ℂ] L2d d),
      IsSelfAdjointExtension M.innerHam A ∧
        (∀ j, IsShiftInvertC A (z j) (R j)) ∧
        (∀ j, numRange (R j) ⊆ Metric.closedBall (0 : ℂ) |(z j).im|⁻¹) ∧
        ∀ (j m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d d),
          (∀ x, ‖V x‖ = ‖x‖) →
            convexHull ℝ (numRange (compress V (R j))) ⊆
              Metric.closedBall (0 : ℂ) |(z j).im|⁻¹ := by
  obtain ⟨Dom, A, R, hext, hR, -, -, -⟩ := M.mehler_sirk e z hz
  have hsym : SymmetricOn Dom A := hext.2.1
  refine ⟨Dom, A, R, hext, hR, fun j =>
    numRange_subset_closedBall_of_shiftInvertC (hR j) hsym (hz j), ?_⟩
  intro j m V hViso
  exact crouzeix_domain_shiftInvertC (hR j) hsym (hz j) V hViso

end

end BookProof.Phi4
