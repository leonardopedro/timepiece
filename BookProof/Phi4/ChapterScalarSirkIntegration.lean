import BookProof.Phi4.ChapterScalarWindows
import BookProof.Phi4.ChapterScalarSpectralPvm
import BookProof.Phi4.ChapterScalarParityL2
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Sirk.ChapterSirkSingleTimeShift
import BookProof.Sirk.ChapterSirkSpectralGeometry
import BookProof.Sirk.ChapterSirkPerSystemFlowBound
import BookProof.Sirk.ChapterCrouzeixSelfAdjoint
import BookProof.Sirk.ChapterSirkTruncation
import BookProof.Sirk.ChapterSirkCrouzeixNumericalRange
import BookProof.Sirk.ChapterBudgetEnvelope
import BookProof.Sirk.ChapterSirkRestart
import BookProof.ChapterBrstUnboundedLeakage
import BookProof.ChapterSecondQuantizationFriedrichs

/-!
# Wiring the continuous-momentum scalar model into `BookProof.Sirk`

`ChapterScalarWindows.window_solve_convergence` gives strong convergence of the
finite-window Hamiltonians' resolvents and locally uniform convergence of their
Stone flows.  This chapter records the single-time consequence through
`BookProof.SirkSingleTime.singleTime_flow_tendsto_of_strongResAt`, so the SIRK
single-time framework applies to the continuous-momentum scalar model.
-/

namespace BookProof.Phi4

open Filter Topology MeasureTheory
open BookProof.HermiteProductCore BookProof.EsaClosure BookProof.FarisLavine
open BookProof.YangMillsNonAbelianEsa BookProof.ChapterSpectralMultiplication
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato StoneBridge
open BookProof.ChapterCrouzeixSelfAdjoint BookProof.ChapterSirkTruncation
open BookProof.SecondQuantizationFriedrichs BookProof.FriedrichsExtension
  YangMillsFriedrichs FriedrichsCanonical
open TensorCore TensorPerm SecondQuantizationCore FockStatistics ReducedEsa
open scoped InnerProductSpace ENNReal
open BookProof.SirkSingleTime BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterPvmMeasure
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

/-! ## Crouzeix-free `C = 1` and leaky SIRK error bounds on `φ⁴` -/

private noncomputable instance hbosonicCLMCStar :
    CStarAlgebra (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)) :=
  inferInstance

set_option maxHeartbeats 1000000 in
-- `hbosonicFock` typeclass resolution for `ContinuousFunctionalCalculus` needs extra heartbeats.
/-- **Crouzeix-free `C = 1` SIRK error bound for self-adjoint operators on
`hbosonicFock (L2dSpace 4)`**:
on any self-adjoint pair `(X, B)`, the prefactor is `2 * D` directly (avoiding the generic
Crouzeix constant). -/
theorem phi4_sirk_error_bound_selfAdjoint {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 4))
    {X : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)}
    {B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hX : IsSelfAdjoint X) (hB : IsSelfAdjoint B)
    (psi r : ℂ → ℂ) {S : Set ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hSX : spectrum ℂ X ⊆ S) (hSB : spectrum ℂ B ⊆ S)
    (hpsiX : ContinuousOn psi (spectrum ℂ X)) (hrX : ContinuousOn r (spectrum ℂ X))
    (hpsiB : ContinuousOn psi (spectrum ℂ B)) (hrB : ContinuousOn r (spectrum ℂ B))
    (hbound : ∀ z ∈ S, ‖psi z - r z‖ ≤ D)
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hrt : ∀ v, cfc (p := IsStarNormal) r X v = V (cfc (p := IsStarNormal) r B (V.adjoint v)))
    (v : hbosonicFock (L2dSpace 4)) :
    ‖cfc (p := IsStarNormal) psi X v - V (cfc (p := IsStarNormal) psi B (V.adjoint v))‖ ≤
      2 * D * ‖v‖ :=
  sirk_error_bound_selfAdjoint V hX hB psi r hD hSX hSB hpsiX hrX hpsiB hrB hbound
    hViso hVadj hrt v

/-- **Leaky finite-rank SIRK error bound for `φ⁴`**: when the truncated subspace is only
approximately invariant (`‖rX v - V (rB (V∗ v))‖ ≤ ρ`), the SIRK approximation error picks up
an additive leakage term `ρ`. -/
theorem phi4_sirk_error_bound_leaky {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 4))
    (phiA psiX rX : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (C D rho : ℝ)
    (hphi : phiA = psiX)
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hcx1 : ‖psiX - rX‖ ≤ C * D)
    (hcx2 : ‖psiB - rB‖ ≤ C * D)
    (v : hbosonicFock (L2dSpace 4))
    (hrt : ‖rX v - V (rB (V.adjoint v))‖ ≤ rho) :
    ‖phiA v - sirkApprox V psiB v‖ ≤ 2 * C * D * ‖v‖ + rho :=
  sirk_error_bound_at_leaky V phiA psiX rX psiB rB C D rho hphi hViso hVadj hcx1 hcx2 v hrt

/-! ## Specialization of `Γ(e^{-ith}) = e^{-it (dΓ(h))_F}` and `n`-particle amplitudes -/

/-- The positive symmetric one-particle operator of `(momContModel p).innerHam`. -/
def momContPosSymOp (p : Parameters) : PosSymOp (L2dSpace 4).carrier where
  dom := polyGaussCore (d := 4)
  op := (momContModel p).innerHam
  sym := (momContModel p).symmetric
  pos := fun x =>
    le_trans (mul_nonneg (contGap_pos p).le (sq_nonneg _)) (momCont_inner_gap p x)

/-- The inner Stone flow agrees with the Friedrichs Stone flow of `momContPosSymOp p`. -/
theorem momCont_innerStoneFlow_eq_friedrichs (p : Parameters) (t : ℝ) :
    innerStoneFlow p t =
      (friedrichsUSA (momContPosSymOp p) (polyGaussCore_dense (d := 4))).stoneU t := by
  let T_F := friedrichsUSA (momContPosSymOp p) (polyGaussCore_dense (d := 4))
  have hext₁ := innerStoneFlow_isSelfAdjointExtension p
  have hext₂ : IsSelfAdjointExtension (momContModel p).innerHam T_F.op :=
    isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension (momContPosSymOp p)
        (polyGaussCore_dense (d := 4)))
  obtain ⟨hdom, hval⟩ :=
    isSelfAdjointExtension_unique_of_esa (momContModel p).inner_esa hext₁ hext₂
  have hflow := innerStoneFlow_isStoneFlow p
  refine eq_stoneU_of_dense_core (T := T_F) (D := polyGaussCore (d := 4))
    (polyGaussCore_dense (d := 4)) (U := innerStoneFlow p) hflow.1 ?_ t
  intro x s
  obtain ⟨hx_dom, _⟩ := hext₁.1 x
  obtain ⟨h_ut, hder⟩ := hflow.2.2.2 x.val hx_dom s
  have hx_F : innerStoneFlow p s x.val ∈ T_F.domain := hdom ▸ h_ut
  refine ⟨hx_F, ?_⟩
  have hop_eq : (innerSelfAdjoint p).op ⟨innerStoneFlow p s x.val, h_ut⟩ =
      T_F.op ⟨innerStoneFlow p s x.val, hx_F⟩ :=
    hval _ h_ut hx_F
  simpa only [hop_eq] using hder

private theorem gammaBosonicCompleteCLM_congr {Hs : IPSpace}
    {U₁ U₂ : Hs.carrier →L[ℂ] Hs.carrier}
    {h₁ : ∀ x, ‖U₁ x‖ = ‖x‖} {h₂ : ∀ x, ‖U₂ x‖ = ‖x‖} (h : U₁ = U₂) :
    gammaBosonicCompleteCLM Hs U₁ h₁ = gammaBosonicCompleteCLM Hs U₂ h₂ := by
  subst h
  rfl

set_option maxHeartbeats 1000000 in
-- Unifying `outerHam` and `hbosonicDGammaPosSymOp` through `hbosonicFock` uses extra heartbeats.
/-- **Specialization of `Γ(e^{-it h}) = e^{-it dΓ(h)}` to the continuous-momentum `φ⁴` model**:
`outerStoneFlow p t = Γ(innerStoneFlow p t)`. -/
theorem momCont_outerStoneFlow_eq_gammaBosonic (p : Parameters) (t : ℝ) :
    outerStoneFlow p t =
      gammaBosonicCompleteCLM (L2dSpace 4) (innerStoneFlow p t)
        (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) := by
  let P := momContPosSymOp p
  have hdense := polyGaussCore_dense (d := 4)
  let T_G := hbosonicFriedrichsUSA P hdense
  have hext₁ := outerStoneFlow_isSelfAdjointExtension p
  have hext₂ : IsSelfAdjointExtension (momContModel p).outerHam T_G.op :=
    isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension (hbosonicDGammaPosSymOp P)
        (dense_hbosonicDGammaDom P hdense))
  obtain ⟨hdom, hval⟩ :=
    isSelfAdjointExtension_unique_of_esa (momContModel p).outer_esa hext₁ hext₂
  have hflow := outerStoneFlow_isStoneFlow p
  have houter_eq : outerStoneFlow p t = T_G.stoneU t := by
    refine eq_stoneU_of_dense_core (T := T_G)
      (D := hbosonicFockDom (L2dSpace 4) polyGaussCore)
      (Model.outerCore_dense 4) (U := outerStoneFlow p) hflow.1 ?_ t
    intro x s
    obtain ⟨hx_dom, _⟩ := hext₁.1 x
    obtain ⟨hx_ut, hder⟩ := hflow.2.2.2 (x : hbosonicFock (L2dSpace 4)) hx_dom s
    have hx_G : outerStoneFlow p s (x : hbosonicFock (L2dSpace 4)) ∈ T_G.domain :=
      hdom ▸ hx_ut
    refine ⟨hx_G, ?_⟩
    have hop_eq : (outerSelfAdjoint p).op ⟨outerStoneFlow p s _, hx_ut⟩ =
        T_G.op ⟨outerStoneFlow p s _, hx_G⟩ :=
      hval _ hx_ut hx_G
    simpa only [hop_eq] using hder
  have hgamma := (gammaBosonic_stoneU_eq_friedrichs_stoneU P hdense t).symm
  have hinner : (friedrichsUSA P hdense).stoneU t = innerStoneFlow p t :=
    (momCont_innerStoneFlow_eq_friedrichs p t).symm
  rw [houter_eq, hgamma]
  exact gammaBosonicCompleteCLM_congr hinner

private theorem mem_cbosonic_purePow (n : ℕ) (ψ : L2d 4) :
    sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ)) ∈
      sector (cbosonicProj (L2dSpace 4) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 4) n]
  intro σ
  rw [show (cpermRep (L2dSpace 4) n).act σ
        (sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ))) =
      sectorEmb (L2dSpace 4) n
        ((permRep (L2dSpace 4) n).act σ (purePow (L2dSpace 4) n (fun _ => ψ))) from
      (permRep (L2dSpace 4) n).completionRep_act_coe σ _,
    permRep_act, permOp_purePow]
  rfl

/-- Symmetric `n`-particle pure product state `ψ^{⊗ n}` in sector `n` of
`hbosonicFock (L2dSpace 4)`. -/
def purePowBosonicState (n : ℕ) (ψ : L2d 4) : hbosonicFock (L2dSpace 4) :=
  lp.single (E := fun k => ↥(sector (cbosonicProj (L2dSpace 4) k))) 2 n
    ⟨sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ)),
      mem_cbosonic_purePow n ψ⟩

theorem gammaSectorCLM_sectorEmb_purePow (U : L2d 4 →L[ℂ] L2d 4)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (n : ℕ) (ψ : L2d 4) :
    gammaSectorCLM (L2dSpace 4) U hU n
        (sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ))) =
      sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => U ψ)) := by
  rw [gammaSectorCLM_coe]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [purePow_succ, purePow_succ, gammaPowIsometry_tmul]
      exact congrArg (U ψ ⊗ₜ[ℂ] ·) ih

theorem gammaBosonicCompleteCLM_purePowBosonicState (U : L2d 4 →L[ℂ] L2d 4)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (n : ℕ) (ψ : L2d 4) :
    gammaBosonicCompleteCLM (L2dSpace 4) U hU (purePowBosonicState n ψ) =
      purePowBosonicState n (U ψ) := by
  unfold purePowBosonicState
  rw [gammaBosonicCompleteCLM_single]
  congr 1
  apply Subtype.ext
  exact gammaSectorCLM_sectorEmb_purePow U hU n ψ

/-- **Tensor-power factorization of the outer `φ⁴` return amplitude**:
for any one-particle state `ψ : L2d 4` and any time `t : ℝ`,
`⟪ψ^{⊗ n}, e^{-it H_out} ψ^{⊗ n}⟫ = ⟪ψ, e^{-it H_in} ψ⟫^n`. -/
theorem momCont_outer_purePow_return_amplitude (p : Parameters) (t : ℝ) (n : ℕ) (ψ : L2d 4) :
    ⟪purePowBosonicState n ψ, outerStoneFlow p t (purePowBosonicState n ψ)⟫_ℂ =
      (⟪ψ, innerStoneFlow p t ψ⟫_ℂ) ^ n := by
  rw [momCont_outerStoneFlow_eq_gammaBosonic p t,
    gammaBosonicCompleteCLM_purePowBosonicState]
  unfold purePowBosonicState
  rw [lp.inner_single_left, lp.single_apply_self]
  change ⟪sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ)),
      sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => innerStoneFlow p t ψ))⟫_ℂ =
    (⟪ψ, innerStoneFlow p t ψ⟫_ℂ) ^ n
  rw [(sectorEmb (L2dSpace 4) n).inner_map_map, inner_purePow]
  simp

private theorem pow_sub_pow_norm_le (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
      have ih := pow_sub_pow_norm_le a b ha hb n
      have hsplit : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
        ring
      have hbn : ‖b ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg b) hb
      rw [hsplit]
      calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
          ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
        _ = ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * ((n : ℝ) * ‖a - b‖) + ‖a - b‖ * 1 := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by
            push_cast
            ring

/-- **`n`-particle outer return-probability error from one-particle amplitude error**:
if `‖ψ‖ ≤ 1` and `b` approximates `⟪ψ, e^{-it H_in} ψ⟫` within `η` with `‖b‖ ≤ 1`, then
the `n`-particle outer return probability `|⟪ψ^{⊗ n}, e^{-it H_out} ψ^{⊗ n}⟫|²` is
approximated by `|b^n|²` within `2 * (n * η) + (n * η)^2`. -/
theorem momCont_outer_return_prob_error (p : Parameters) (t : ℝ) (n : ℕ) (ψ : L2d 4)
    (hψ : ‖ψ‖ ≤ 1) (b : ℂ) (hb : ‖b‖ ≤ 1) {η : ℝ}
    (hamp : ‖⟪ψ, innerStoneFlow p t ψ⟫_ℂ - b‖ ≤ η) :
    |‖⟪purePowBosonicState n ψ, outerStoneFlow p t (purePowBosonicState n ψ)⟫_ℂ‖ ^ 2 -
        ‖b ^ n‖ ^ 2| ≤
      2 * ((n : ℝ) * η) + ((n : ℝ) * η) ^ 2 := by
  rw [momCont_outer_purePow_return_amplitude p t n ψ]
  set a : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
  have ha : ‖a‖ ≤ 1 := by
    calc ‖a‖ = ‖⟪ψ, innerStoneFlow p t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖innerStoneFlow p t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [(innerStoneFlow_isStoneFlow p).2.2.1 t ψ]
      _ ≤ 1 * 1 := mul_le_mul hψ hψ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have han : ‖a ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg a) ha
  have hret := return_prob_error_of_amplitude_error (b := b ^ n) han
  have hpow : ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * η :=
    (pow_sub_pow_norm_le a b ha hb n).trans
      (mul_le_mul_of_nonneg_left hamp (Nat.cast_nonneg n))
  have hnn : 0 ≤ ‖a ^ n - b ^ n‖ := norm_nonneg _
  have hsq : ‖a ^ n - b ^ n‖ ^ 2 ≤ ((n : ℝ) * η) ^ 2 := pow_le_pow_left₀ hnn hpow 2
  linarith

/-! ## Outer `Γ(P)` parity commutation on `hbosonicFock (L2dSpace 4)` -/

/-- The lifted `ℤ₂` field-reflection parity operator `Γ(fieldParityL2)` on the outer Fock space. -/
def outerFieldParity : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  gammaBosonicCompleteCLM (L2dSpace 4) fieldParityL2.toContinuousLinearMap
    fieldParityL2.norm_map

/-- The lifted spatial parity `Γ(spatialParityL2)` on the outer Fock space. -/
def outerSpatialParity : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  gammaBosonicCompleteCLM (L2dSpace 4) spatialParityL2.toContinuousLinearMap
    spatialParityL2.norm_map

private theorem gammaPowIsometry_comp (Hs : IPSpace) (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    ∀ (n : ℕ) (y : (Hs.pow n).carrier),
      gammaPowIsometry Hs (U.comp V) hUV n y =
        gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n y)
  | 0, _ => rfl
  | n + 1, y => by
      have ih : ∀ z : (Hs.pow n).carrier,
          gammaPowIsometry Hs (U.comp V) hUV n z =
            gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n z) :=
        fun z => gammaPowIsometry_comp Hs U V hU hV hUV n z
      refine TensorProduct.induction_on y (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
      · rw [gammaPowIsometry_tmul, gammaPowIsometry_tmul, gammaPowIsometry_tmul, ih b]
        rfl
      · simp [map_add, hx, hy]

private theorem gammaSectorCLM_comp (Hs : IPSpace) (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) (n : ℕ) :
    gammaSectorCLM Hs (U.comp V) hUV n =
      (gammaSectorCLM Hs U hU n).comp (gammaSectorCLM Hs V hV n) := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (gammaSectorCLM Hs _ _ n).continuous
      ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
    fun y => ?_
  change gammaSectorCLM Hs (U.comp V) hUV n (sectorEmb Hs n y) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (sectorEmb Hs n y))
  rw [gammaSectorCLM_coe, gammaSectorCLM_coe, gammaSectorCLM_coe,
    gammaPowIsometry_comp Hs U V hU hV hUV n y]

private theorem gammaBosonicCompleteCLM_comp (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  change gammaSectorCLM Hs (U.comp V) hUV n (x n : fockSector Hs n) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (x n : fockSector Hs n))
  rw [gammaSectorCLM_comp Hs U V hU hV hUV n]
  rfl

private theorem isStoneFlow_eq_stoneU {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : UnboundedSelfAdjoint H}
    {U : ℝ → H →L[ℂ] H} (hflow : IsStoneFlow T U) (t : ℝ) :
    U t = T.stoneU t :=
  eq_stoneU_of_dense_core (T := T) T.denseDomain hflow.1
    (fun x s => hflow.2.2.2 (x : H) x.2 s) t

set_option maxHeartbeats 1000000 in
-- Unifying `innerStoneFlow` and `fieldParityL2` closure domains uses extra heartbeats.
/-- **`L²` field reflection commutes with the inner Stone flow**:
`fieldParityL2 ∘ e^{-it H_in} = e^{-it H_in} ∘ fieldParityL2`. -/
theorem fieldParityL2_comm_innerStoneFlow (p : Parameters) (t : ℝ) :
    fieldParityL2.toContinuousLinearMap.comp (innerStoneFlow p t) =
      (innerStoneFlow p t).comp fieldParityL2.toContinuousLinearMap := by
  let P := fieldParityL2.toContinuousLinearMap
  have hPP : P.comp P = 1 :=
    ContinuousLinearMap.ext fun x => fieldParityL2_involutive x
  have hflow := innerStoneFlow_isStoneFlow p
  have hext₁ := innerStoneFlow_isSelfAdjointExtension p
  let U : ℝ → L2d 4 →L[ℂ] L2d 4 := fun s => P.comp ((innerStoneFlow p s).comp P)
  have hU_eq : ∀ s, U s = (innerSelfAdjoint p).stoneU s := by
    refine eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (D := polyGaussCore (d := 4))
      (polyGaussCore_dense (d := 4)) ?_ ?_
    · change P * (innerStoneFlow p 0 * P) = 1
      rw [hflow.1, one_mul]
      exact hPP
    · intro x s
      let Px : polyGaussCore (d := 4) := fieldParity x
      have hPx_coe : (Px : L2d 4) = P (x : L2d 4) := (fieldParityL2_extends x).symm
      obtain ⟨hPx_dom, _⟩ := hext₁.1 Px
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Px : L2d 4) hPx_dom s
      have hU_val : U s (x : L2d 4) = P (innerStoneFlow p s (Px : L2d 4)) := by
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).inner_esa
        hext₁ (⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
          clExt_symmetricOn _ _ _,
          clExt_selfAdjointCriterion _ _ _ (momContModel p).inner_esa⟩)
      have hut_cl : innerStoneFlow p s (Px : L2d 4) ∈ clDom (momContModel p).innerHam :=
        hdom ▸ h_ut
      have hPU_cl : P (innerStoneFlow p s (Px : L2d 4)) ∈ clDom (momContModel p).innerHam :=
        fieldParityL2_mem_clDom p hut_cl
      have hPU_dom : U s (x : L2d 4) ∈ (innerSelfAdjoint p).domain :=
        hU_val ▸ (hdom.symm ▸ hPU_cl)
      refine ⟨hPU_dom, ?_⟩
      have hderiv_P : HasDerivAt (fun r => P (innerStoneFlow p r (Px : L2d 4)))
          (P ((-Complex.I) • (innerSelfAdjoint p).op ⟨innerStoneFlow p s (Px : L2d 4), h_ut⟩))
          s := by
        exact (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
      have hcurve : (fun r => U r (x : L2d 4)) = fun r => P (innerStoneFlow p r (Px : L2d 4)) := by
        funext r
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      rw [hcurve]
      have hval_ut : (innerSelfAdjoint p).op ⟨innerStoneFlow p s (Px : L2d 4), h_ut⟩ =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨innerStoneFlow p s (Px : L2d 4), hut_cl⟩ :=
        hval _ h_ut hut_cl
      have hval_PU : (innerSelfAdjoint p).op ⟨U s (x : L2d 4), hPU_dom⟩ =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨P (innerStoneFlow p s (Px : L2d 4)), hPU_cl⟩ := by
        have := hval (U s (x : L2d 4)) hPU_dom (hdom ▸ hPU_dom)
        simpa [hU_val] using this
      have hcomm := fieldParityL2_clExt p ⟨innerStoneFlow p s (Px : L2d 4), hut_cl⟩
      have hop_P : P ((-Complex.I) • (innerSelfAdjoint p).op
            ⟨innerStoneFlow p s (Px : L2d 4), h_ut⟩) =
          (-Complex.I) • (innerSelfAdjoint p).op ⟨U s (x : L2d 4), hPU_dom⟩ := by
        rw [map_smul, hval_ut, hval_PU]
        exact congrArg ((-Complex.I) • ·) hcomm.symm
      rwa [← hop_P]
  have heq : U t = innerStoneFlow p t := (hU_eq t).trans (isStoneFlow_eq_stoneU hflow t).symm
  change P * innerStoneFlow p t = innerStoneFlow p t * P
  calc P * innerStoneFlow p t
      = (P * innerStoneFlow p t) * 1 := (mul_one _).symm
    _ = (P * innerStoneFlow p t) * (P * P) := by rw [show P * P = 1 from hPP]
    _ = U t * P := by simp only [U, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = innerStoneFlow p t * P := by rw [heq]

set_option maxHeartbeats 1000000 in
-- Unifying `innerStoneFlow` and `spatialParityL2` closure domains uses extra heartbeats.
/-- **`L²` spatial parity `k ↦ -k` commutes with the inner Stone flow**:
`spatialParityL2 ∘ e^{-it H_in} = e^{-it H_in} ∘ spatialParityL2`. -/
theorem spatialParityL2_comm_innerStoneFlow (p : Parameters) (t : ℝ) :
    spatialParityL2.toContinuousLinearMap.comp (innerStoneFlow p t) =
      (innerStoneFlow p t).comp spatialParityL2.toContinuousLinearMap := by
  let P := spatialParityL2.toContinuousLinearMap
  have hPP : P.comp P = 1 :=
    ContinuousLinearMap.ext fun x => spatialParityL2_involutive x
  have hflow := innerStoneFlow_isStoneFlow p
  have hext₁ := innerStoneFlow_isSelfAdjointExtension p
  let U : ℝ → L2d 4 →L[ℂ] L2d 4 := fun s => P.comp ((innerStoneFlow p s).comp P)
  have hU_eq : ∀ s, U s = (innerSelfAdjoint p).stoneU s := by
    refine eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (D := polyGaussCore (d := 4))
      (polyGaussCore_dense (d := 4)) ?_ ?_
    · change P * (innerStoneFlow p 0 * P) = 1
      rw [hflow.1, one_mul]
      exact hPP
    · intro x s
      let Px : polyGaussCore (d := 4) := spatialParity x
      have hPx_coe : (Px : L2d 4) = P (x : L2d 4) := (spatialParityL2_extends x).symm
      obtain ⟨hPx_dom, _⟩ := hext₁.1 Px
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Px : L2d 4) hPx_dom s
      have hU_val : U s (x : L2d 4) = P (innerStoneFlow p s (Px : L2d 4)) := by
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).inner_esa
        hext₁ (⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
          clExt_symmetricOn _ _ _,
          clExt_selfAdjointCriterion _ _ _ (momContModel p).inner_esa⟩)
      have hut_cl : innerStoneFlow p s (Px : L2d 4) ∈ clDom (momContModel p).innerHam :=
        hdom ▸ h_ut
      have hPU_cl : P (innerStoneFlow p s (Px : L2d 4)) ∈ clDom (momContModel p).innerHam :=
        spatialParityL2_mem_clDom p hut_cl
      have hPU_dom : U s (x : L2d 4) ∈ (innerSelfAdjoint p).domain :=
        hU_val ▸ (hdom.symm ▸ hPU_cl)
      refine ⟨hPU_dom, ?_⟩
      have hderiv_P : HasDerivAt (fun r => P (innerStoneFlow p r (Px : L2d 4)))
          (P ((-Complex.I) • (innerSelfAdjoint p).op ⟨innerStoneFlow p s (Px : L2d 4), h_ut⟩))
          s := by
        exact (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
      have hcurve : (fun r => U r (x : L2d 4)) = fun r => P (innerStoneFlow p r (Px : L2d 4)) := by
        funext r
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      rw [hcurve]
      have hval_ut : (innerSelfAdjoint p).op ⟨innerStoneFlow p s (Px : L2d 4), h_ut⟩ =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨innerStoneFlow p s (Px : L2d 4), hut_cl⟩ :=
        hval _ h_ut hut_cl
      have hval_PU : (innerSelfAdjoint p).op ⟨U s (x : L2d 4), hPU_dom⟩ =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨P (innerStoneFlow p s (Px : L2d 4)), hPU_cl⟩ := by
        have := hval (U s (x : L2d 4)) hPU_dom (hdom ▸ hPU_dom)
        simpa [hU_val] using this
      have hcomm := spatialParityL2_clExt p ⟨innerStoneFlow p s (Px : L2d 4), hut_cl⟩
      have hop_P : P ((-Complex.I) • (innerSelfAdjoint p).op
            ⟨innerStoneFlow p s (Px : L2d 4), h_ut⟩) =
          (-Complex.I) • (innerSelfAdjoint p).op ⟨U s (x : L2d 4), hPU_dom⟩ := by
        rw [map_smul, hval_ut, hval_PU]
        exact congrArg ((-Complex.I) • ·) hcomm.symm
      rwa [← hop_P]
  have heq : U t = innerStoneFlow p t := (hU_eq t).trans (isStoneFlow_eq_stoneU hflow t).symm
  change P * innerStoneFlow p t = innerStoneFlow p t * P
  calc P * innerStoneFlow p t
      = (P * innerStoneFlow p t) * 1 := (mul_one _).symm
    _ = (P * innerStoneFlow p t) * (P * P) := by rw [show P * P = 1 from hPP]
    _ = U t * P := by simp only [U, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = innerStoneFlow p t * P := by rw [heq]

set_option maxHeartbeats 1000000 in
-- Composition of second-quantized maps on `hbosonicFock` uses extra heartbeats.
/-- **Outer `ℤ₂` field reflection `Γ(fieldParityL2)` commutes with the outer `φ⁴` Stone flow.** -/
theorem outerFieldParity_comm_outerStoneFlow (p : Parameters) (t : ℝ) :
    outerFieldParity.comp (outerStoneFlow p t) =
      (outerStoneFlow p t).comp outerFieldParity := by
  rw [momCont_outerStoneFlow_eq_gammaBosonic p t, outerFieldParity]
  have hPU : ∀ x, ‖(fieldParityL2.toContinuousLinearMap.comp (innerStoneFlow p t)) x‖ = ‖x‖ :=
    fun x => by simp [(innerStoneFlow_isStoneFlow p).2.2.1 t x]
  have hUP : ∀ x, ‖((innerStoneFlow p t).comp fieldParityL2.toContinuousLinearMap) x‖ = ‖x‖ :=
    fun x => by simp [(innerStoneFlow_isStoneFlow p).2.2.1 t _]
  rw [← gammaBosonicCompleteCLM_comp (L2dSpace 4) fieldParityL2.toContinuousLinearMap
      (innerStoneFlow p t) fieldParityL2.norm_map
      (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) hPU,
    ← gammaBosonicCompleteCLM_comp (L2dSpace 4) (innerStoneFlow p t)
      fieldParityL2.toContinuousLinearMap
      (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) fieldParityL2.norm_map hUP]
  exact gammaBosonicCompleteCLM_congr (fieldParityL2_comm_innerStoneFlow p t)

set_option maxHeartbeats 1000000 in
-- Composition of second-quantized maps on `hbosonicFock` uses extra heartbeats.
/-- **Outer spatial parity `Γ(spatialParityL2)` commutes with the outer `φ⁴` Stone flow.** -/
theorem outerSpatialParity_comm_outerStoneFlow (p : Parameters) (t : ℝ) :
    outerSpatialParity.comp (outerStoneFlow p t) =
      (outerStoneFlow p t).comp outerSpatialParity := by
  rw [momCont_outerStoneFlow_eq_gammaBosonic p t, outerSpatialParity]
  have hPU : ∀ x, ‖(spatialParityL2.toContinuousLinearMap.comp (innerStoneFlow p t)) x‖ = ‖x‖ :=
    fun x => by simp [(innerStoneFlow_isStoneFlow p).2.2.1 t x]
  have hUP : ∀ x, ‖((innerStoneFlow p t).comp spatialParityL2.toContinuousLinearMap) x‖ = ‖x‖ :=
    fun x => by simp [(innerStoneFlow_isStoneFlow p).2.2.1 t _]
  rw [← gammaBosonicCompleteCLM_comp (L2dSpace 4) spatialParityL2.toContinuousLinearMap
      (innerStoneFlow p t) spatialParityL2.norm_map
      (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) hPU,
    ← gammaBosonicCompleteCLM_comp (L2dSpace 4) (innerStoneFlow p t)
      spatialParityL2.toContinuousLinearMap
      (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) spatialParityL2.norm_map hUP]
  exact gammaBosonicCompleteCLM_congr (spatialParityL2_comm_innerStoneFlow p t)

/-! ## PVM parity commutation (`U2c`) -/

section PvmParityComm

open BookProof.ChapterCayleySpectralModel
open BookProof.ChapterPvmMeasure

private theorem inner_stoneU_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) (s : ℝ) (a b : H) :
    ⟪T.stoneU s a, b⟫_ℂ = ⟪a, T.stoneU (-s) b⟫_ℂ := by
  let V : H →ₗᵢ[ℂ] H := ⟨(T.stoneU (-s)).toLinearMap, T.norm_stoneU_apply (-s)⟩
  have hL : V (T.stoneU s a) = a := by
    change (T.stoneU (-s) * T.stoneU s) a = a
    rw [← T.stoneU_add (-s) s, neg_add_cancel, T.stoneU_zero]
    rfl
  have hinv := (V.inner_map_map (T.stoneU s a) b).symm
  rw [hL] at hinv
  exact hinv

/-- **Unitary Stone-flow commutation implies Cayley-transform commutation.**  If a
unitary `U` commutes with every `T.stoneU t`, then it preserves `T.domain`, commutes
with `T.op`, commutes with `T.resCLM (-1)`, and commutes with `cayleyCLM T`. -/
theorem unitary_comm_cayley_of_comm_stoneU {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedSelfAdjoint H) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp (T.stoneU t) =
        (T.stoneU t).comp U.toLinearIsometry.toContinuousLinearMap) :
    U.toLinearIsometry.toContinuousLinearMap.comp (cayleyCLM T) =
      (cayleyCLM T).comp U.toLinearIsometry.toContinuousLinearMap := by
  let UC : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  have hdom_op : ∀ x : T.domain, ∃ hx : UC (x : H) ∈ T.domain,
      T.op ⟨UC (x : H), hx⟩ = UC (T.op x) := by
    intro x
    have hinner : ∀ psi : T.domain,
        ⟪T.op psi, UC (x : H)⟫_ℂ = ⟪(psi : H), UC (T.op x)⟫_ℂ := by
      intro psi
      let f : ℝ → ℂ := fun t => ⟪T.stoneU t (psi : H), UC (x : H)⟫_ℂ
      have hf1 : HasDerivAt f (Complex.I * ⟪T.op psi, UC (x : H)⟫_ℂ) 0 := by
        have hd := (T.hasDerivAt_stoneU_zero psi).inner ℂ (hasDerivAt_const (0 : ℝ) (UC (x : H)))
        have h0 : T.stoneU 0 (psi : H) = (psi : H) := by rw [T.stoneU_zero]; rfl
        have hval : ⟪T.stoneU 0 (psi : H), (0 : H)⟫_ℂ +
            ⟪(-Complex.I) • T.op psi, UC (x : H)⟫_ℂ =
            Complex.I * ⟪T.op psi, UC (x : H)⟫_ℂ := by
          rw [h0, inner_zero_right, zero_add, inner_smul_left]
          simp [Complex.conj_I]
        exact hval ▸ hd
      have hfeq : f = fun t : ℝ => ⟪(psi : H), UC (T.stoneU (-t) (x : H))⟫_ℂ := by
        funext t
        dsimp only [f]
        rw [inner_stoneU_left T t (psi : H) (UC (x : H))]
        congr 1
        exact (congrArg (fun L : H →L[ℂ] H => L (x : H)) (hcomm (-t))).symm
      have hf2 : HasDerivAt f (Complex.I * ⟪(psi : H), UC (T.op x)⟫_ℂ) 0 := by
        have hneg : HasDerivAt (fun t : ℝ => T.stoneU (-t) (x : H))
            (Complex.I • T.op x) 0 := by
          have hg : HasDerivAt (fun s : ℝ => T.stoneU s (x : H))
              (-Complex.I • T.op x) (-0) := by
            simpa [neg_zero] using T.hasDerivAt_stoneU_zero x
          have hc := hg.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
          simpa [smul_smul, Complex.real_smul] using hc
        have hUC : HasDerivAt (fun t : ℝ => UC (T.stoneU (-t) (x : H)))
            (Complex.I • UC (T.op x)) 0 := by
          have h1 := (UC.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hneg
          simpa [map_smul] using h1
        have hd := (hasDerivAt_const (0 : ℝ) (psi : H)).inner ℂ hUC
        have hval : ⟪(psi : H), Complex.I • UC (T.op x)⟫_ℂ +
            ⟪(0 : H), UC (T.stoneU (-0) (x : H))⟫_ℂ =
            Complex.I * ⟪(psi : H), UC (T.op x)⟫_ℂ := by
          rw [inner_zero_left, add_zero, inner_smul_right]
        rw [hfeq]
        exact hval ▸ hd
      exact mul_left_cancel₀ Complex.I_ne_zero (hf1.unique hf2)
    have hxU : UC (x : H) ∈ T.domain := T.mem_domain_of_inner hinner
    exact ⟨hxU, T.op_eq_of_inner hxU hinner⟩
  have hres : ∀ z : H, UC (T.resCLM (-1) z) = T.resCLM (-1) (UC z) := by
    intro z
    let x : T.domain := T.res (-1) z
    obtain ⟨hxU, hop⟩ := hdom_op x
    have hshift_x : T.shift (-1) x = z := T.shift_res (by norm_num : (-1 : ℝ) ≠ 0) z
    have hshift_U : T.shift (-1) ⟨UC (x : H), hxU⟩ = UC z := by
      rw [T.shift_apply, hop, ← hshift_x, T.shift_apply, map_sub, map_smul]
    have happly := congrArg (fun w : T.domain => (w : H))
      (T.res_shift (by norm_num : (-1 : ℝ) ≠ 0) ⟨UC (x : H), hxU⟩)
    rw [hshift_U] at happly
    exact happly.symm
  refine ContinuousLinearMap.ext fun z => ?_
  have h1 := res_neg_one_eq_cayley T z
  have h2 := res_neg_one_eq_cayley T (UC z)
  have h4 : (2 * Complex.I) • (T.resCLM (-1) (UC z)) = UC z - cayleyCLM T (UC z) := by
    change (2 * Complex.I) • ((T.res (-1) (UC z) : T.domain) : H) = _
    rw [h2, smul_smul]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    rw [mul_inv_cancel₀ hne, one_smul]
    rfl
  have h5 : (2 * Complex.I) • (T.resCLM (-1) z) = z - cayleyCLM T z := by
    change (2 * Complex.I) • ((T.res (-1) z : T.domain) : H) = _
    rw [h1, smul_smul]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    rw [mul_inv_cancel₀ hne, one_smul]
    rfl
  have h6 : (2 * Complex.I) • (T.resCLM (-1) (UC z)) = UC z - UC (cayleyCLM T z) := by
    rw [← hres z, ← map_smul, h5, map_sub]
  have hsub : UC z - UC (cayleyCLM T z) = UC z - cayleyCLM T (UC z) := h6.symm.trans h4
  exact sub_right_inj.mp hsub

private noncomputable def involutiveEquivOfIsom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : H →L[ℂ] H) (hnorm : ∀ x, ‖P x‖ = ‖x‖)
    (hinv : ∀ x, P (P x) = x) : H ≃ₗᵢ[ℂ] H :=
  { toLinearEquiv :=
      { toFun := P
        invFun := P
        left_inv := hinv
        right_inv := hinv
        map_add' := P.map_add
        map_smul' := P.map_smul }
    norm_map' := hnorm }

private theorem outerFieldParity_involutive (x : hbosonicFock (L2dSpace 4)) :
    outerFieldParity (outerFieldParity x) = x := by
  have h1 : ∀ y : L2d 4,
      ‖(fieldParityL2.toContinuousLinearMap.comp fieldParityL2.toContinuousLinearMap) y‖ =
        ‖y‖ := fun y => by simp [fieldParityL2.norm_map]
  have hcomp := (gammaBosonicCompleteCLM_comp (L2dSpace 4)
    fieldParityL2.toContinuousLinearMap fieldParityL2.toContinuousLinearMap
    fieldParityL2.norm_map fieldParityL2.norm_map h1).symm
  have hid : fieldParityL2.toContinuousLinearMap.comp fieldParityL2.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun y => fieldParityL2_involutive y
  have hdone : outerFieldParity.comp outerFieldParity = 1 := by
    rw [outerFieldParity, hcomp]
    refine (gammaBosonicCompleteCLM_congr hid).trans (gammaBosonicCompleteCLM_one (L2dSpace 4))
  exact congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) => L x) hdone

private theorem outerSpatialParity_involutive (x : hbosonicFock (L2dSpace 4)) :
    outerSpatialParity (outerSpatialParity x) = x := by
  have h1 : ∀ y : L2d 4,
      ‖(spatialParityL2.toContinuousLinearMap.comp spatialParityL2.toContinuousLinearMap) y‖ =
        ‖y‖ := fun y => by simp [spatialParityL2.norm_map]
  have hcomp := (gammaBosonicCompleteCLM_comp (L2dSpace 4)
    spatialParityL2.toContinuousLinearMap spatialParityL2.toContinuousLinearMap
    spatialParityL2.norm_map spatialParityL2.norm_map h1).symm
  have hid : spatialParityL2.toContinuousLinearMap.comp spatialParityL2.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun y => spatialParityL2_involutive y
  have hdone : outerSpatialParity.comp outerSpatialParity = 1 := by
    rw [outerSpatialParity, hcomp]
    refine (gammaBosonicCompleteCLM_congr hid).trans (gammaBosonicCompleteCLM_one (L2dSpace 4))
  exact congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) => L x) hdone

private theorem norm_gammaBosonicCompleteCLM (U : L2d 4 →L[ℂ] L2d 4)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (x : hbosonicFock (L2dSpace 4)) :
    ‖gammaBosonicCompleteCLM (L2dSpace 4) U hU x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact (gammaBosonicCompleteCLM (L2dSpace 4) U hU).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg x)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
          rw [one_mul]
          refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg y) ?_
          have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
          rw [hy]
          exact le_of_eq (tsum_congr fun n => by
            change ‖gammaBosonicSectorCLM (L2dSpace 4) U hU n (y n)‖ ^ (2 : ℝ≥0∞).toReal =
              ‖y n‖ ^ (2 : ℝ≥0∞).toReal
            rw [norm_gammaBosonicSectorCLM])))
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
    have hLHS := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (gammaBosonicCompleteCLM (L2dSpace 4) U hU x)
    rw [hLHS]
    exact le_of_eq (tsum_congr fun n => by
      change ‖x n‖ ^ (2 : ℝ≥0∞).toReal =
        ‖gammaBosonicSectorCLM (L2dSpace 4) U hU n (x n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_gammaBosonicSectorCLM])

/-- **`fieldParityL2` commutes with the inner Borel spectral PVM `innerPvm p`.** -/
theorem fieldParityL2_comm_innerPvm (p : Parameters) {E : Set ℝ} (hE : MeasurableSet E) :
    fieldParityL2.toContinuousLinearMap.comp ((innerPvm p).p E) =
      ((innerPvm p).p E).comp fieldParityL2.toContinuousLinearMap := by
  let U := involutiveEquivOfIsom fieldParityL2.toContinuousLinearMap
    fieldParityL2.norm_map fieldParityL2_involutive
  have hstone : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp ((innerSelfAdjoint p).stoneU t) =
        ((innerSelfAdjoint p).stoneU t).comp U.toLinearIsometry.toContinuousLinearMap := by
    intro t
    have hs := isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) t
    simpa [U, involutiveEquivOfIsom, hs] using fieldParityL2_comm_innerStoneFlow p t
  have hcay := unitary_comm_cayley_of_comm_stoneU (innerSelfAdjoint p) U hstone
  change U.toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
        (innerEnergy p ⁻¹' E)) =
    ((spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
      (innerEnergy p ⁻¹' E)).comp U.toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (innerCayleyCLM p) (innerCayley_isStarNormal p) U hcay
    ((measurable_innerEnergy p) hE)

/-- **`spatialParityL2` commutes with the inner Borel spectral PVM `innerPvm p`.** -/
theorem spatialParityL2_comm_innerPvm (p : Parameters) {E : Set ℝ} (hE : MeasurableSet E) :
    spatialParityL2.toContinuousLinearMap.comp ((innerPvm p).p E) =
      ((innerPvm p).p E).comp spatialParityL2.toContinuousLinearMap := by
  let U := involutiveEquivOfIsom spatialParityL2.toContinuousLinearMap
    spatialParityL2.norm_map spatialParityL2_involutive
  have hstone : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp ((innerSelfAdjoint p).stoneU t) =
        ((innerSelfAdjoint p).stoneU t).comp U.toLinearIsometry.toContinuousLinearMap := by
    intro t
    have hs := isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) t
    simpa [U, involutiveEquivOfIsom, hs] using spatialParityL2_comm_innerStoneFlow p t
  have hcay := unitary_comm_cayley_of_comm_stoneU (innerSelfAdjoint p) U hstone
  change U.toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
        (innerEnergy p ⁻¹' E)) =
    ((spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
      (innerEnergy p ⁻¹' E)).comp U.toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (innerCayleyCLM p) (innerCayley_isStarNormal p) U hcay
    ((measurable_innerEnergy p) hE)

/-- **Outer field parity `outerFieldParity` commutes with the outer Borel PVM `outerPvm p`.** -/
theorem outerFieldParity_comm_outerPvm (p : Parameters) {E : Set ℝ} (hE : MeasurableSet E) :
    outerFieldParity.comp ((outerPvm p).p E) = ((outerPvm p).p E).comp outerFieldParity := by
  let U := involutiveEquivOfIsom outerFieldParity
    (norm_gammaBosonicCompleteCLM fieldParityL2.toContinuousLinearMap fieldParityL2.norm_map)
    outerFieldParity_involutive
  have hstone : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp ((outerSelfAdjoint p).stoneU t) =
        ((outerSelfAdjoint p).stoneU t).comp U.toLinearIsometry.toContinuousLinearMap := by
    intro t
    have hs := isStoneFlow_eq_stoneU (outerStoneFlow_isStoneFlow p) t
    simpa [U, involutiveEquivOfIsom, hs] using outerFieldParity_comm_outerStoneFlow p t
  have hcay := unitary_comm_cayley_of_comm_stoneU (outerSelfAdjoint p) U hstone
  change U.toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
        (outerEnergy p ⁻¹' E)) =
    ((spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
      (outerEnergy p ⁻¹' E)).comp U.toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (outerCayleyCLM p) (outerCayley_isStarNormal p) U hcay
    ((measurable_outerEnergy p) hE)

/-- **Outer spatial parity `outerSpatialParity` commutes with the outer Borel PVM `outerPvm p`.** -/
theorem outerSpatialParity_comm_outerPvm (p : Parameters) {E : Set ℝ} (hE : MeasurableSet E) :
    outerSpatialParity.comp ((outerPvm p).p E) = ((outerPvm p).p E).comp outerSpatialParity := by
  let U := involutiveEquivOfIsom outerSpatialParity
    (norm_gammaBosonicCompleteCLM spatialParityL2.toContinuousLinearMap spatialParityL2.norm_map)
    outerSpatialParity_involutive
  have hstone : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp ((outerSelfAdjoint p).stoneU t) =
        ((outerSelfAdjoint p).stoneU t).comp U.toLinearIsometry.toContinuousLinearMap := by
    intro t
    have hs := isStoneFlow_eq_stoneU (outerStoneFlow_isStoneFlow p) t
    simpa [U, involutiveEquivOfIsom, hs] using outerSpatialParity_comm_outerStoneFlow p t
  have hcay := unitary_comm_cayley_of_comm_stoneU (outerSelfAdjoint p) U hstone
  change U.toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
        (outerEnergy p ⁻¹' E)) =
    ((spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
      (outerEnergy p ⁻¹' E)).comp U.toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (outerCayleyCLM p) (outerCayley_isStarNormal p) U hcay
    ((measurable_outerEnergy p) hE)

end PvmParityComm

/-! ## Outer antilinear time reversal `outerConj = Γ(conjL2)` (`U2c`) -/

section OuterConj

open scoped TensorProduct

private structure ConjMod (M : Type*) where
  val : M

private instance (M : Type*) [AddCommGroup M] : AddCommGroup (ConjMod M) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg ConjMod.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg ConjMod.mk (zero_add a.val)
  add_zero a := congrArg ConjMod.mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg ConjMod.mk (zero_smul ℕ a.val)
  nsmul_succ n a := congrArg ConjMod.mk (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := congrArg ConjMod.mk (zero_smul ℤ a.val)
  zsmul_succ' n a := congrArg ConjMod.mk (by simp [Nat.cast_succ, add_zsmul])
  zsmul_neg' n a := congrArg ConjMod.mk (by
    simp [Int.negSucc_eq, Nat.cast_succ, add_zsmul])
  neg_add_cancel a := congrArg ConjMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg ConjMod.mk (add_comm a.val b.val)

private instance (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℂ (ConjMod M) where
  smul c a := ⟨starRingEnd ℂ c • a.val⟩
  one_smul a := congrArg ConjMod.mk (by simp)
  mul_smul c d a := congrArg ConjMod.mk (by
    change starRingEnd ℂ (c * d) • a.val = starRingEnd ℂ c • (starRingEnd ℂ d • a.val)
    rw [map_mul, mul_smul])
  smul_zero c := congrArg ConjMod.mk (smul_zero _)
  smul_add c a b := congrArg ConjMod.mk (smul_add _ a.val b.val)
  add_smul c d a := congrArg ConjMod.mk (by
    change starRingEnd ℂ (c + d) • a.val = starRingEnd ℂ c • a.val + starRingEnd ℂ d • a.val
    rw [map_add, add_smul])
  zero_smul a := congrArg ConjMod.mk (by simp)

private theorem sl_map_add {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) (x y : E) : f (x + y) = f x + f y := f.map_add' x y

private theorem sl_map_smul {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) (c : ℂ) (x : E) :
    f (c • x) = starRingEnd ℂ c • f x := f.map_smul' c x

private def toConjLinear {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) : E →ₗ[ℂ] ConjMod F where
  toFun x := ⟨f x⟩
  map_add' x y := congrArg ConjMod.mk (sl_map_add f x y)
  map_smul' c x := congrArg ConjMod.mk (sl_map_smul f c x)

private def antilinearTensorLift {E₁ E₂ F₁ F₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup F₁] [Module ℂ F₁]
    [AddCommGroup F₂] [Module ℂ F₂] (f₁ : E₁ →ₗ⋆[ℂ] F₁) (f₂ : E₂ →ₗ⋆[ℂ] F₂) :
    E₁ ⊗[ℂ] E₂ →ₗ⋆[ℂ] F₁ ⊗[ℂ] F₂ :=
  let b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] ConjMod (F₁ ⊗[ℂ] F₂) :=
    { toFun := fun a =>
        { toFun := fun b => ⟨f₁ a ⊗ₜ[ℂ] f₂ b⟩
          map_add' := fun b₁ b₂ => congrArg ConjMod.mk (by
            change f₁ a ⊗ₜ[ℂ] f₂ (b₁ + b₂) = f₁ a ⊗ₜ[ℂ] f₂ b₁ + f₁ a ⊗ₜ[ℂ] f₂ b₂
            rw [sl_map_add f₂, TensorProduct.tmul_add])
          map_smul' := fun c b => congrArg ConjMod.mk (by
            change f₁ a ⊗ₜ[ℂ] f₂ (c • b) = starRingEnd ℂ c • (f₁ a ⊗ₜ[ℂ] f₂ b)
            rw [sl_map_smul f₂, TensorProduct.tmul_smul]) }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => congrArg ConjMod.mk (by
        change f₁ (a₁ + a₂) ⊗ₜ[ℂ] f₂ b = f₁ a₁ ⊗ₜ[ℂ] f₂ b + f₁ a₂ ⊗ₜ[ℂ] f₂ b
        rw [sl_map_add f₁, TensorProduct.add_tmul])
      map_smul' := fun c a => LinearMap.ext fun b => congrArg ConjMod.mk (by
        change f₁ (c • a) ⊗ₜ[ℂ] f₂ b = starRingEnd ℂ c • (f₁ a ⊗ₜ[ℂ] f₂ b)
        rw [sl_map_smul f₁, TensorProduct.smul_tmul, TensorProduct.tmul_smul]) }
  { toFun := fun z => (TensorProduct.lift b z).val
    map_add' := fun z₁ z₂ => by
      change ((TensorProduct.lift b (z₁ + z₂)).val) = _
      rw [map_add]; rfl
    map_smul' := fun c z => by
      change ((TensorProduct.lift b (c • z)).val) = _
      rw [map_smul]; rfl }

private noncomputable def powConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier) :
    ∀ n : ℕ, (Hs.pow n).carrier →ₗ⋆[ℂ] (Hs.pow n).carrier
  | 0 =>
      { toFun := starRingEnd ℂ
        map_add' := map_add _
        map_smul' := fun c z => by simp [smul_eq_mul, map_mul] }
  | n + 1 => antilinearTensorLift J (powConj Hs J n)

private theorem powConj_succ_tmul (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (n : ℕ) (a : Hs.carrier) (b : (Hs.pow n).carrier) :
    powConj Hs J (n + 1) (a ⊗ₜ[ℂ] b) = J a ⊗ₜ[ℂ] powConj Hs J n b := rfl

private theorem powConj_purePow (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      powConj Hs J n (purePow Hs n f) = purePow Hs n (fun i => J (f i))
  | 0, _ => by simp [powConj, purePow]
  | n + 1, f => by
      rw [purePow_succ, purePow_succ, powConj_succ_tmul, powConj_purePow Hs J n (Fin.tail f)]
      rfl

private theorem inner_powConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ) :
    ∀ (n : ℕ) (u v : (Hs.pow n).carrier),
      ⟪powConj Hs J n u, powConj Hs J n v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ
  | 0, u, v => by
      simp [powConj, mul_comm]
  | n + 1, u, v => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul c d =>
              rw [powConj_succ_tmul, powConj_succ_tmul,
                inner_tmul_pow, inner_tmul_pow, hJ a c, inner_powConj Hs J hJ n b d, map_mul]
          | add x y hx hy =>
              simp only [map_add, inner_add_right, hx, hy]
      | add x y hx hy =>
          simp only [map_add, inner_add_left, hx, hy]

private theorem norm_powConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (u : (Hs.pow n).carrier) : ‖powConj Hs J n u‖ = ‖u‖ := by
  have hsq : ‖powConj Hs J n u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_powConj Hs J hJ n u u]
    simp
  nlinarith [norm_nonneg (powConj Hs J n u), norm_nonneg u]

private theorem powConj_comm_permOp (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (y : (Hs.pow n).carrier) :
    powConj Hs J n (permOp Hs n σ y) = permOp Hs n σ (powConj Hs J n y) := by
  let f₁ : (Hs.pow n).carrier →ₗ[ℂ] ConjMod ((Hs.pow n).carrier) :=
    (toConjLinear (powConj Hs J n)).comp (permOp Hs n σ).toLinearEquiv.toLinearMap
  let f₂ : (Hs.pow n).carrier →ₗ[ℂ] ConjMod ((Hs.pow n).carrier) :=
    { toFun := fun z => ⟨permOp Hs n σ (powConj Hs J n z)⟩
      map_add' := fun a b => congrArg ConjMod.mk (by simp [map_add])
      map_smul' := fun c a => congrArg ConjMod.mk (by
        change (permOp Hs n σ) ((powConj Hs J n) (c • a)) =
          starRingEnd ℂ c • (permOp Hs n σ) ((powConj Hs J n) a)
        rw [sl_map_smul (powConj Hs J n)]
        exact (permOp Hs n σ).map_smul (starRingEnd ℂ c) (powConj Hs J n a) ) }
  have heq : f₁ = f₂ := linearMap_ext_purePow Hs fun f => by
    change ConjMod.mk (powConj Hs J n (permOp Hs n σ (purePow Hs n f))) =
      ConjMod.mk (permOp Hs n σ (powConj Hs J n (purePow Hs n f)))
    rw [permOp_purePow, powConj_purePow, powConj_purePow, permOp_purePow]
    rfl
  exact congrArg ConjMod.val (congrArg (fun L : _ →ₗ[ℂ] _ => L y) heq)

private theorem powConj_involutive (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hinv : ∀ x, J (J x) = x) (n : ℕ) (y : (Hs.pow n).carrier) :
    powConj Hs J n (powConj Hs J n y) = y := by
  have heq :
      ((powConj Hs J n).comp (powConj Hs J n) : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier) =
        LinearMap.id := by
    refine linearMap_ext_purePow Hs fun f => ?_
    simp [powConj_purePow, hinv]
  exact congrArg (fun L : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier => L y) heq

private theorem gammaPowIsometry_purePow' (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      gammaPowIsometry Hs U hU n (purePow Hs n f) = purePow Hs n (fun i => U (f i))
  | 0, _ => rfl
  | n + 1, f => by
      rw [purePow_succ, gammaPowIsometry_tmul, gammaPowIsometry_purePow' Hs U hU n (Fin.tail f)]
      symm
      rw [purePow_succ]
      rfl

private theorem powConj_gammaPowIsometry (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hJV : ∀ x, J (U x) = V (J x)) (n : ℕ) (y : (Hs.pow n).carrier) :
    powConj Hs J n (gammaPowIsometry Hs U hU n y) =
      gammaPowIsometry Hs V hV n (powConj Hs J n y) := by
  let f₁ : (Hs.pow n).carrier →ₗ[ℂ] ConjMod ((Hs.pow n).carrier) :=
    (toConjLinear (powConj Hs J n)).comp (gammaPowIsometry Hs U hU n).toLinearMap
  let f₂ : (Hs.pow n).carrier →ₗ[ℂ] ConjMod ((Hs.pow n).carrier) :=
    toConjLinear (LinearMap.comp (gammaPowIsometry Hs V hV n).toLinearMap (powConj Hs J n))
  have heq : f₁ = f₂ := linearMap_ext_purePow Hs fun f => by
    dsimp only [f₁, f₂, toConjLinear, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
    rw [gammaPowIsometry_purePow']
    change ConjMod.mk (powConj Hs J n (purePow Hs n fun i => U (f i))) =
      ConjMod.mk (gammaPowIsometry Hs V hV n (powConj Hs J n (purePow Hs n f)))
    rw [powConj_purePow, powConj_purePow, gammaPowIsometry_purePow']
    simp [hJV]
  exact congrArg ConjMod.val (congrArg (fun L : _ →ₗ[ℂ] _ => L y) heq)

private noncomputable def sectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ) (n : ℕ) :
    fockSector Hs n →L[ℝ] fockSector Hs n :=
  let fRLin : (Hs.pow n).carrier →ₗ[ℝ] (Hs.pow n).carrier :=
    { toFun := powConj Hs J n
      map_add' := sl_map_add (powConj Hs J n)
      map_smul' := fun c y => by
        change powConj Hs J n ((c : ℂ) • y) = (c : ℂ) • powConj Hs J n y
        rw [sl_map_smul (powConj Hs J n), Complex.conj_ofReal] }
  let fR : (Hs.pow n).carrier →L[ℝ] (Hs.pow n).carrier :=
    fRLin.mkContinuous 1 fun y => by
      change ‖powConj Hs J n y‖ ≤ 1 * ‖y‖
      rw [norm_powConj Hs J hJ n y, one_mul]
  fR.completion

private theorem sectorConjRealCLM_coe (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (y : (Hs.pow n).carrier) :
    sectorConjRealCLM Hs J hJ n (sectorEmb Hs n y) = sectorEmb Hs n (powConj Hs J n y) := by
  simp only [sectorConjRealCLM, sectorEmb_apply]
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

private theorem sectorConjRealCLM_smul (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (c : ℂ) (x : fockSector Hs n) :
    sectorConjRealCLM Hs J hJ n (c • x) = starRingEnd ℂ c • sectorConjRealCLM Hs J hJ n x := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((sectorConjRealCLM Hs J hJ n).continuous.comp (continuous_const_smul c))
      ((continuous_const_smul (starRingEnd ℂ c)).comp (sectorConjRealCLM Hs J hJ n).continuous)
  · rw [← sectorEmb_apply, ← (sectorEmb Hs n).map_smul, sectorConjRealCLM_coe,
      sectorConjRealCLM_coe, ← (sectorEmb Hs n).map_smul]
    exact congrArg (sectorEmb Hs n) ((powConj Hs J n).map_smul' c y)

private theorem norm_sectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (x : fockSector Hs n) :
    ‖sectorConjRealCLM Hs J hJ n x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((sectorConjRealCLM Hs J hJ n).continuous.norm) continuous_norm
  · change ‖sectorConjRealCLM Hs J hJ n (sectorEmb Hs n y)‖ = ‖sectorEmb Hs n y‖
    rw [sectorConjRealCLM_coe, (sectorEmb Hs n).norm_map, (sectorEmb Hs n).norm_map,
      norm_powConj Hs J hJ n y]

private theorem inner_sectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (x y : fockSector Hs n) :
    ⟪sectorConjRealCLM Hs J hJ n x, sectorConjRealCLM Hs J hJ n y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  refine UniformSpace.Completion.induction_on x ?_ fun a => ?_
  · exact isClosed_eq
      (Continuous.inner (sectorConjRealCLM Hs J hJ n).continuous continuous_const)
      (Complex.continuous_conj.comp (Continuous.inner continuous_id continuous_const))
  · refine UniformSpace.Completion.induction_on y ?_ fun b => ?_
    · exact isClosed_eq
        (Continuous.inner continuous_const (sectorConjRealCLM Hs J hJ n).continuous)
        (Complex.continuous_conj.comp (Continuous.inner continuous_const continuous_id))
    · change ⟪sectorConjRealCLM Hs J hJ n (sectorEmb Hs n a),
          sectorConjRealCLM Hs J hJ n (sectorEmb Hs n b)⟫_ℂ =
        starRingEnd ℂ ⟪sectorEmb Hs n a, sectorEmb Hs n b⟫_ℂ
      rw [sectorConjRealCLM_coe, sectorConjRealCLM_coe, (sectorEmb Hs n).inner_map_map,
        (sectorEmb Hs n).inner_map_map, inner_powConj Hs J hJ n a b]

private theorem sectorConjRealCLM_involutive (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (hinv : ∀ x, J (J x) = x) (n : ℕ) (x : fockSector Hs n) :
    sectorConjRealCLM Hs J hJ n (sectorConjRealCLM Hs J hJ n x) = x := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((sectorConjRealCLM Hs J hJ n).continuous.comp (sectorConjRealCLM Hs J hJ n).continuous)
      continuous_id
  · change sectorConjRealCLM Hs J hJ n (sectorConjRealCLM Hs J hJ n (sectorEmb Hs n y)) =
      sectorEmb Hs n y
    rw [sectorConjRealCLM_coe, sectorConjRealCLM_coe, powConj_involutive Hs J hinv n y]

private theorem sectorConjRealCLM_cpermRep (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : fockSector Hs n) :
    sectorConjRealCLM Hs J hJ n ((cpermRep Hs n).act σ x) =
      (cpermRep Hs n).act σ (sectorConjRealCLM Hs J hJ n x) := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((sectorConjRealCLM Hs J hJ n).continuous.comp
        (ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion))
      ((ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion).comp
        (sectorConjRealCLM Hs J hJ n).continuous)
  · change sectorConjRealCLM Hs J hJ n ((cpermRep Hs n).act σ (sectorEmb Hs n y)) =
      (cpermRep Hs n).act σ (sectorConjRealCLM Hs J hJ n (sectorEmb Hs n y))
    rw [show (cpermRep Hs n).act σ (sectorEmb Hs n y) =
        sectorEmb Hs n ((permRep Hs n).act σ y) from
        (permRep Hs n).completionRep_act_coe σ y,
      sectorConjRealCLM_coe, sectorConjRealCLM_coe,
      show (cpermRep Hs n).act σ (sectorEmb Hs n (powConj Hs J n y)) =
        sectorEmb Hs n ((permRep Hs n).act σ (powConj Hs J n y)) from
        (permRep Hs n).completionRep_act_coe σ _,
      permRep_act, permRep_act, powConj_comm_permOp]

private theorem sectorConjRealCLM_gammaSectorCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hJV : ∀ x, J (U x) = V (J x)) (n : ℕ) (x : fockSector Hs n) :
    sectorConjRealCLM Hs J hJ n (gammaSectorCLM Hs U hU n x) =
      gammaSectorCLM Hs V hV n (sectorConjRealCLM Hs J hJ n x) := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((sectorConjRealCLM Hs J hJ n).continuous.comp (gammaSectorCLM Hs U hU n).continuous)
      ((gammaSectorCLM Hs V hV n).continuous.comp (sectorConjRealCLM Hs J hJ n).continuous)
  · change sectorConjRealCLM Hs J hJ n (gammaSectorCLM Hs U hU n (sectorEmb Hs n y)) =
      gammaSectorCLM Hs V hV n (sectorConjRealCLM Hs J hJ n (sectorEmb Hs n y))
    rw [gammaSectorCLM_coe, sectorConjRealCLM_coe, sectorConjRealCLM_coe, gammaSectorCLM_coe,
      powConj_gammaPowIsometry Hs J U V hU hV hJV n y]

private theorem inner_conjL2 (d : ℕ) (x y : L2d d) :
    ⟪conjL2 d x, conjL2 d y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  change (∫ a : Vd d, inner ℂ ((conjL2 d x : Vd d → ℂ) a) ((conjL2 d y : Vd d → ℂ) a)) =
    starRingEnd ℂ (∫ a : Vd d, inner ℂ ((x : Vd d → ℂ) a) ((y : Vd d → ℂ) a))
  rw [← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star x, Lp.coeFn_star y] with z hx hy
  simp only [conjL2_def]
  rw [hx, hy, RCLike.inner_apply', RCLike.inner_apply']
  simp only [starRingEnd_apply, star_mul', Pi.star_apply, star_star]

private noncomputable def conjL2SL (d : ℕ) : L2d d →ₗ⋆[ℂ] L2d d where
  toFun := conjL2 d
  map_add' := conjL2_add d
  map_smul' := conjL2_smul d

private theorem mem_cbosonic_sectorConj (n : ℕ) {v : fockSector (L2dSpace 4) n}
    (hv : v ∈ sector (cbosonicProj (L2dSpace 4) n)) :
    sectorConjRealCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n v ∈
      sector (cbosonicProj (L2dSpace 4) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 4) n] at hv ⊢
  intro σ
  rw [← sectorConjRealCLM_cpermRep, hv σ]

/-- **Outer antilinear time reversal `Γ(conjL2)`** lifting `conjL2 4` from `L²(ℝ⁴)` to
the symmetric bosonic Fock space `hbosonicFock (L2dSpace 4)`. -/
noncomputable def outerConj : hbosonicFock (L2dSpace 4) →L⋆[ℂ] hbosonicFock (L2dSpace 4) :=
  let toFun : hbosonicFock (L2dSpace 4) → hbosonicFock (L2dSpace 4) := fun x =>
    ⟨fun n => ⟨sectorConjRealCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n (x n),
        mem_cbosonic_sectorConj n (x n).2⟩, by
      refine memℓp_gen ?_
      have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      exact hx.congr fun n => by
        change ‖(x n : fockSector (L2dSpace 4) n)‖ ^ (2 : ℝ≥0∞).toReal =
          ‖sectorConjRealCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n (x n)‖ ^
            (2 : ℝ≥0∞).toReal
        rw [norm_sectorConjRealCLM]⟩
  let map_add : ∀ x y, toFun (x + y) = toFun x + toFun y := fun x y => by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    exact (sectorConjRealCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n).map_add _ _
  let map_smul : ∀ (c : ℂ) x, toFun (c • x) = starRingEnd ℂ c • toFun x := fun c x => by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    exact sectorConjRealCLM_smul (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n c (x n : _)
  { toFun := toFun
    map_add' := map_add
    map_smul' := map_smul
    cont := by
      refine AddMonoidHomClass.continuous_of_bound
        ({ toFun := toFun
           map_zero' := by refine lp.ext (funext fun n => Subtype.ext ?_); simp [toFun]
           map_add' := map_add } :
          hbosonicFock (L2dSpace 4) →+ hbosonicFock (L2dSpace 4)) 1 fun x => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
        have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
        rw [hx]
        exact le_of_eq (tsum_congr fun n => by
          change ‖sectorConjRealCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n (x n)‖ ^
              (2 : ℝ≥0∞).toReal = ‖(x n : fockSector (L2dSpace 4) n)‖ ^ (2 : ℝ≥0∞).toReal
          rw [norm_sectorConjRealCLM]) }

@[simp] theorem outerConj_apply (x : hbosonicFock (L2dSpace 4)) (n : ℕ) :
    ((outerConj x n : ↥(sector (cbosonicProj (L2dSpace 4) n))) : fockSector (L2dSpace 4) n) =
      sectorConjRealCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) n (x n) := rfl

/-- `outerConj` is an involution: `outerConj (outerConj x) = x`. -/
@[simp] theorem outerConj_involutive (x : hbosonicFock (L2dSpace 4)) :
    outerConj (outerConj x) = x := by
  refine lp.ext (funext fun n => Subtype.ext ?_)
  exact sectorConjRealCLM_involutive (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4)
    (conjL2_involutive 4) n (x n)

/-- `outerConj` preserves norm. -/
theorem norm_outerConj (x : hbosonicFock (L2dSpace 4)) : ‖outerConj x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    rw [hx]
    exact le_of_eq (tsum_congr fun n => by
      change ‖((outerConj x n : ↥(sector (cbosonicProj (L2dSpace 4) n))) :
          fockSector (L2dSpace 4) n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖(x n : fockSector (L2dSpace 4) n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [outerConj_apply, norm_sectorConjRealCLM])
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
    have hL := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (outerConj x)
    rw [hL]
    exact le_of_eq (tsum_congr fun n => by
      change ‖(x n : fockSector (L2dSpace 4) n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖((outerConj x n : ↥(sector (cbosonicProj (L2dSpace 4) n))) :
          fockSector (L2dSpace 4) n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [outerConj_apply, norm_sectorConjRealCLM])

/-- `outerConj` conjugates complex inner products. -/
theorem inner_outerConj (x y : hbosonicFock (L2dSpace 4)) :
    ⟪outerConj x, outerConj y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : (∑' n : ℕ, ⟪outerConj x n, outerConj y n⟫_ℂ) =
      starRingEnd ℂ (∑' n : ℕ, ⟪x n, y n⟫_ℂ) := by
    have hfg : ∀ n : ℕ, ⟪outerConj x n, outerConj y n⟫_ℂ = starRingEnd ℂ ⟪x n, y n⟫_ℂ := fun n => by
      change ⟪((outerConj x n : ↥(sector (cbosonicProj (L2dSpace 4) n))) :
            fockSector (L2dSpace 4) n),
          ((outerConj y n : ↥(sector (cbosonicProj (L2dSpace 4) n))) :
            fockSector (L2dSpace 4) n)⟫_ℂ =
        starRingEnd ℂ ⟪(x n : fockSector (L2dSpace 4) n), (y n : fockSector (L2dSpace 4) n)⟫_ℂ
      rw [outerConj_apply, outerConj_apply, inner_sectorConjRealCLM]
    simp_rw [hfg]
    exact (Complex.conj_tsum _).symm
  exact hsum

/-- Action of `outerConj` on pure `n`-particle bosonic tensor powers. -/
theorem outerConj_purePowBosonicState (n : ℕ) (ψ : L2d 4) :
    outerConj (purePowBosonicState n ψ) = purePowBosonicState n (conjL2 4 ψ) := by
  refine lp.ext (funext fun k => Subtype.ext ?_)
  rw [outerConj_apply]
  by_cases hk : k = n
  · subst hk
    simp only [purePowBosonicState, lp.single_apply_self]
    exact (sectorConjRealCLM_coe (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4) k _).trans
      (congrArg (sectorEmb (L2dSpace 4) k) (powConj_purePow (L2dSpace 4) (conjL2SL 4) k _))
  · simp only [purePowBosonicState]
    rw [lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    simp only [ZeroMemClass.coe_zero, map_zero]

private theorem innerStoneFlow_time_reversal (p : Parameters) (t : ℝ) (ψ : L2d 4) :
    conjL2 4 (innerStoneFlow p t ψ) = innerStoneFlow p (-t) (conjL2 4 ψ) := by
  have ht := isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) t
  have hnt := isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) (-t)
  rw [ht, hnt, innerHam_time_reversal p (-t)]
  simp [conjTimeFlowCLM_apply]

set_option maxHeartbeats 1500000 in
-- reason: unifying outerStoneFlow and gammaBosonicCompleteCLM needs extra beats.
/-- **Outer time-reversal intertwiner `Γ(conjL2) e^{-it H_out} = e^{+it H_out} Γ(conjL2)`.** -/
theorem outerConj_outerStoneFlow (p : Parameters) (t : ℝ) (x : hbosonicFock (L2dSpace 4)) :
    outerConj (outerStoneFlow p t x) = outerStoneFlow p (-t) (outerConj x) := by
  rw [momCont_outerStoneFlow_eq_gammaBosonic p t, momCont_outerStoneFlow_eq_gammaBosonic p (-t)]
  refine lp.ext (funext fun n => Subtype.ext ?_)
  have hlhs := sectorConjRealCLM_gammaSectorCLM (L2dSpace 4) (conjL2SL 4) (inner_conjL2 4)
    (innerStoneFlow p t) (innerStoneFlow p (-t))
    (fun y => (innerStoneFlow_isStoneFlow p).2.2.1 t y)
    (fun y => (innerStoneFlow_isStoneFlow p).2.2.1 (-t) y)
    (innerStoneFlow_time_reversal p t) n (x n)
  simpa only [outerConj_apply, gammaBosonicCompleteCLM_apply, gammaBosonicSectorCLM_coe]
    using hlhs

end OuterConj

/-! ## Corpus SIRK wiring & quantitative cutoff defect (`U3`) -/

section CorpusSirkAndWindowError

open BookProof.ChapterSirkCrouzeixNumericalRange BookProof.ChapterNumericalRangeCrouzeix
open BookProof.BudgetEnvelope BookProof.ChapterSirkRestart BookProof.SirkSingleTime
open BookProof.BrstUnboundedLeakage BookProof.BrstLeakage BookProof.ChapterH4

/-- **Crouzeix numerical-ball SIRK error bound specialized to `hbosonicFock (L2dSpace 4)`.** -/
theorem phi4_sirk_numericalBall_error_bound {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 4))
    (phiA psiX rX : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {X : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)}
    {B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    {c : ℂ} {r D R : ℝ} {a : ℕ → ℂ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hR : r < R)
    (hX : NumBallLE X c r) (hB : NumBallLE B c r)
    (ha : ∀ n, ‖a n‖ ≤ D / R ^ n)
    (hdiffX : psiX - rX = analyticFC a (X - c • 1))
    (hdiffB : psiB - rB = analyticFC a (B - c • 1))
    (hphi : phiA = psiX) (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hrt : ∀ v, rX v = V (rB (V.adjoint v)))
    (v : hbosonicFock (L2dSpace 4)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤ 2 * (1 + 2 * r / (R - r)) * D * ‖v‖ :=
  sirk_error_bound_numericalBall V phiA psiX rX psiB rB hr hD hR hX hB ha hdiffX hdiffB
    hphi hViso hVadj hrt v

/-- **Complex-shift exponential rank-decay SIRK bound (`e^{-hm}`) on
`hbosonicFock (L2dSpace 4)`.** -/
theorem phi4_sirk_numericalRange_decay_bound {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 4))
    (phiA psiX rX : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {X : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)}
    {B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    {r D R Dmin h k : ℝ} {a : ℕ → ℂ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hR : r < R)
    (hX : NumRadiusLE X r) (hB : NumRadiusLE B r)
    (ha : ∀ n, ‖a n‖ ≤ D / R ^ n)
    (hdiffX : psiX - rX = analyticFC a X)
    (hdiffB : psiB - rB = analyticFC a B)
    (hphi : phiA = psiX) (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hrt : ∀ v, rX v = V (rB (V.adjoint v)))
    (hdecay : D ≤ Real.exp (-(h * k)) * Dmin)
    (v : hbosonicFock (L2dSpace 4)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * r / (R - r)) * Real.exp (-(h * k)) * Dmin * ‖v‖ :=
  sirk_error_bound_numericalRange_decay V phiA psiX rX psiB rB hr hD hR hX hB ha hdiffX hdiffB
    hphi hViso hVadj hrt hdecay v

/-- **Non-growth of the `φ⁴` SIRK error budget under nondecreasing Krylov rank.** -/
theorem phi4_sirk_budget_nonGrowth {q : ℕ → ℝ} (hqmono : Monotone q)
    {Cbar Dbar a T S O F : ℝ} (hC : 0 ≤ Cbar) (hD : 0 ≤ Dbar) (ha : 0 < a)
    {m₀ m : ℕ} (hm : m₀ ≤ m) :
    errorBudget Cbar Dbar a T S O F (q m) ≤ errorBudget Cbar Dbar a T S O F (q m₀) :=
  errorBudget_nonGrowth hqmono hC hD ha hm

/-- **Admissible rational shift orders keep every Hashimoto shift positive.** -/
theorem phi4_sirk_shifts_positive {N s : ℝ} (hs : 0 < s) {q : ℕ} (hq : (q : ℝ) < N / s) :
    ∀ j : ℕ, j < q → 0 < N - s * j :=
  shift_positive_of_lt_div hs hq

/-- **Accumulated restart SIRK error for `innerStoneFlow p t`.**  Across `n` restart
cycles of duration `t`, contractions `S` satisfying the single-step `sirkBound` accumulate
error at most `n * sirkBound C Dmin h 1 m * ‖v‖`. -/
theorem phi4_sirk_restart_accumulation (p : Parameters) (t : ℝ)
    (S : L2d 4 →L[ℂ] L2d 4) (C Dmin h : ℝ) (m : ℕ)
    (hS : ∀ w : L2d 4, ‖S w‖ ≤ ‖w‖)
    (hstep : ∀ w : L2d 4,
      ‖innerStoneFlow p t w - S w‖ ≤ BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖w‖)
    (n : ℕ) (v : L2d 4) :
    ‖((innerStoneFlow p t) ^ n) v - (S ^ n) v‖ ≤
      n * BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖v‖ :=
  restart_error_accumulation_sirk (innerStoneFlow p t) S C Dmin h m
    (fun w => ((innerStoneFlow_isStoneFlow p).2.2.1 t w).le) hS hstep n v

/-- **Single-time shift-invert convergence at every nonzero imaginary shift `l`.**
On `momContModel p`, every finite-window Hamiltonian has Hashimoto shift-invert
`-(windowHam l) = (H_n - i l)⁻¹`, and they converge strongly to the continuous shift-invert
`-(innerSelfAdjoint p).resCLM l`. -/
theorem phi4_window_singleTime_shiftInvert_tendsto (p : Parameters) {l : ℝ} (hl : l ≠ 0) :
    IsShiftInvertC (innerSelfAdjoint p).op ((l : ℂ) * Complex.I)
        (-((innerSelfAdjoint p).resCLM l)) ∧
      (∀ n : ℕ,
        IsShiftInvertC
          ((momContModel p).windowHam (by decide : 0 < 4)
            (innerStoneFlow_isSelfAdjointExtension p) n).op
          ((l : ℂ) * Complex.I)
          (-(((momContModel p).windowHam (by decide : 0 < 4)
            (innerStoneFlow_isSelfAdjointExtension p) n).resCLM l))) ∧
      ∀ u : L2d 4,
        Tendsto (fun n : ℕ =>
          -(((momContModel p).windowHam (by decide : 0 < 4)
            (innerStoneFlow_isSelfAdjointExtension p) n).resCLM l u))
          atTop (𝓝 (-((innerSelfAdjoint p).resCLM l u))) := by
  have hres1 : StrongResAt (innerSelfAdjoint p)
      ((momContModel p).windowHam (by decide : 0 < 4)
        (innerStoneFlow_isSelfAdjointExtension p)) 1 :=
    fun y => ((momContModel p).window_solve_convergence (by decide : 0 < 4)
      (innerStoneFlow_isSelfAdjointExtension p)).1 1 one_ne_zero y
  have hresL := strongResAt_of_ne_zero one_ne_zero hl hres1
  refine ⟨isShiftInvertC_neg_resCLM_shift (innerSelfAdjoint p) hl,
    fun n => isShiftInvertC_neg_resCLM_shift _ hl,
    fun u => (hresL u).neg⟩

/-- **Quantitative finite-window cutoff flow error bound (`ε_win`).**  For any finite
window `V ≤ (innerSelfAdjoint p).domain` (in particular `window (by decide : 0 < 4) n`),
the compressed finite-window flow tracks `innerStoneFlow p t` with error bounded linearly
by `‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ * t`. -/
theorem phi4_window_flow_error_bound (p : Parameters) (V : Submodule ℂ (L2d 4))
    [FiniteDimensional ℂ V] (hV : V ≤ (innerSelfAdjoint p).domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ V) :
    ‖BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p) V hV) t x - innerStoneFlow p t x‖ ≤
      ‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ * t := by
  rw [isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) t]
  exact norm_flow_truncGen_sub_stoneU_le (innerSelfAdjoint p) V hV t ht hx

/-- **Quantitative finite-window cutoff return-probability error bound.**  Converts
`phi4_window_flow_error_bound` into the physical observable error between the finite
window propagator and the exact continuous `innerStoneFlow p t`. -/
theorem phi4_window_return_prob_error_bound (p : Parameters) (V : Submodule ℂ (L2d 4))
    [FiniteDimensional ℂ V] (hV : V ≤ (innerSelfAdjoint p).domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ V) :
    |‖⟪x, BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) V hV) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ ^ 4 * t := by
  let w := BookProof.BrstLeakage.flow (truncGen (innerSelfAdjoint p) V hV) t x
  let u := innerStoneFlow p t x
  have hflow := phi4_window_flow_error_bound p V hV ht hx
  have hw_norm : ‖w‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint (innerSelfAdjoint p) V hV) t x
  have hu_norm : ‖u‖ = ‖x‖ := (innerStoneFlow_isStoneFlow p).2.2.1 t x
  have hdiff : |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| ≤
      ‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ ^ 2 * t := by
    calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖|
        ≤ ‖⟪x, w⟫_ℂ - ⟪x, u⟫_ℂ‖ := abs_norm_sub_norm_le _ _
      _ = ‖⟪x, w - u⟫_ℂ‖ := by rw [← inner_sub_right]
      _ ≤ ‖x‖ * ‖w - u‖ := norm_inner_le_norm x (w - u)
      _ ≤ ‖x‖ * (‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ * t) :=
          mul_le_mul_of_nonneg_left hflow (norm_nonneg x)
      _ = ‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ ^ 2 * t := by ring
  have hsum : |‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖| ≤ 2 * ‖x‖ ^ 2 := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have ha : ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm x w
        _ = ‖x‖ ^ 2 := by rw [hw_norm, sq]
    have hb : ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ * ‖u‖ := norm_inner_le_norm x u
        _ = ‖x‖ ^ 2 := by rw [hu_norm, sq]
    linarith
  calc |‖⟪x, w⟫_ℂ‖ ^ 2 - ‖⟪x, u⟫_ℂ‖ ^ 2|
      = |(‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖) * (‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖)| := by ring_nf
    _ = |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| * |‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖| := abs_mul _ _
    _ ≤ (‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ ^ 2 * t) * (2 * ‖x‖ ^ 2) :=
        mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 2 * ‖truncDefect (innerSelfAdjoint p) V hV‖ * ‖x‖ ^ 4 * t := by ring

/-- **Exact invariance implies zero cutoff error.**  If `(innerSelfAdjoint p).op` maps
every vector of `V` back into `V`, then `truncDefect = 0` and the finite-window flow agrees
identically with `innerStoneFlow p t` on `V`. -/
theorem phi4_window_zero_leakage_of_mem_window (p : Parameters) (V : Submodule ℂ (L2d 4))
    [FiniteDimensional ℂ V] (hV : V ≤ (innerSelfAdjoint p).domain)
    (hinv : ∀ y : V, (innerSelfAdjoint p).op ⟨(y : L2d 4), hV y.2⟩ ∈ V) :
    truncDefect (innerSelfAdjoint p) V hV = 0 ∧
      ∀ {t : ℝ} {x : L2d 4}, 0 ≤ t → x ∈ V →
        BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) V hV) t x = innerStoneFlow p t x := by
  have hdef0 : truncDefect (innerSelfAdjoint p) V hV = 0 := by
    refine ContinuousLinearMap.ext fun y => ?_
    have hop : opProj (innerSelfAdjoint p) V hV y ∈ V := by
      exact hinv (V.orthogonalProjection y)
    have hproj : projOp V (opProj (innerSelfAdjoint p) V hV y) =
        opProj (innerSelfAdjoint p) V hV y :=
      Submodule.starProjection_eq_self_iff.mpr hop
    simp [truncDefect, ContinuousLinearMap.sub_apply, hproj]
  refine ⟨hdef0, fun ht hx => ?_⟩
  have hb := phi4_window_flow_error_bound p V hV ht hx
  rw [hdef0, norm_zero, zero_mul, zero_mul] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

set_option maxHeartbeats 800000 in
-- reason: instantiating the Duhamel state bound on the scalar self-adjoint operator
-- needs extra elaboration beats.
/-- **Vector-specific finite-window Duhamel tail (`V1`/`V2` bridge).**  Applying the
finite-rank Duhamel state estimate to the compressed flow `w(s) = flow (truncGen T V) s x`
replaces the worst-case operator norm `‖truncDefect T V hV‖` by the actual state residual
`‖(1 - projOp V) (T.op (w s))‖` integrated over `[0,t]`. -/
theorem phi4_window_duhamel_vector_tail (p : Parameters) (V : Submodule ℂ (L2d 4))
    [FiniteDimensional ℂ V] (hV : V ≤ (innerSelfAdjoint p).domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ V) :
    ‖BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p) V hV) t x - innerStoneFlow p t x‖ ≤
      ∫ s in (0 : ℝ)..t,
        ‖(1 - projOp V) ((innerSelfAdjoint p).op
          ⟨BookProof.BrstLeakage.flow (truncGen (innerSelfAdjoint p) V hV) s x,
            flow_truncGen_mem_domain (innerSelfAdjoint p) V hV s hx⟩)‖ := by
  set T := innerSelfAdjoint p
  set B := truncGen T V hV
  let w : ℝ → L2d 4 := fun s => BookProof.BrstLeakage.flow B s x
  have hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain :=
    fun s _ => flow_truncGen_mem_domain T V hV s hx
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt w ((-Complex.I) • B (w s)) s :=
    fun s _ => hasDerivAt_flow B x s
  let r : ℝ → L2d 4 := fun s => Complex.I • truncDefect T V hV (w s)
  have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = ((-Complex.I) • B (w s)) + Complex.I • T.op ⟨w s, hw_dom s hs⟩ := by
    intro s hs
    have hmem : w s ∈ V := flow_truncGen_mem T V hV s hx
    have hop : T.op ⟨w s, hw_dom s hs⟩ = opProj T V hV (w s) :=
      (opProj_apply_of_mem T V hV hmem).symm
    have hdef : T.op ⟨w s, hw_dom s hs⟩ - B (w s) =
        truncDefect T V hV (w s) :=
      defect_eq_truncDefect T V hV hmem
    simp only [r]
    calc Complex.I • truncDefect T V hV (w s)
        = Complex.I • (T.op ⟨w s, hw_dom s hs⟩ - B (w s)) := by rw [hdef]
      _ = Complex.I • T.op ⟨w s, hw_dom s hs⟩ + (-Complex.I) • B (w s) := by
          rw [smul_sub, neg_smul, sub_eq_add_neg]
      _ = ((-Complex.I) • B (w s)) + Complex.I • T.op ⟨w s, hw_dom s hs⟩ := by
          rw [add_comm]
  have hr_cont : ContinuousOn r (Set.uIcc 0 t) := by
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_flow B x s).continuousAt
    exact (continuous_const.smul
      ((truncDefect T V hV).continuous.comp hw_cont)).continuousOn
  have hduh := duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont x
  -- `w 0 = x`, and `‖T.stoneU t x - w t‖ = ‖w t - T.stoneU t x‖`.
  have hw0 : w 0 = x := by simp [w, BookProof.BrstLeakage.flow]
  rw [hw0, sub_self, norm_zero, zero_add, norm_sub_rev] at hduh
  rw [isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) t]
  refine hduh.trans_eq ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hmem : w s ∈ V := flow_truncGen_mem T V hV s hx
  have hs' : s ∈ Set.uIcc 0 t := by
    simpa [Set.uIcc_of_le ht] using hs
  have hop : T.op ⟨w s, hw_dom s hs'⟩ = opProj T V hV (w s) :=
    (opProj_apply_of_mem T V hV hmem).symm
  have hRn : ‖r s‖ = ‖(1 - projOp V) (T.op ⟨w s, hw_dom s hs'⟩)‖ := by
    simp only [r, norm_smul, Complex.norm_I, one_mul, truncDefect,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, hop]
  exact hRn

end CorpusSirkAndWindowError

/-! ## V1 a-priori SIRK rank-decay bounds -/

section AprioriSirkDecay

open BookProof.SirkSingleTime BookProof.ChapterSirkCrouzeixNumericalRange
open BookProof.ChapterNumericalRangeCrouzeix BookProof.YangMillsFriedrichs

/-! ## V1 generic lemmas -/

private lemma norm_sq_real_add_I_real (r s : ℝ) :
    ‖((r:ℝ):ℂ) + Complex.I * ((s:ℝ):ℂ)‖^2 = r^2 + s^2 := by
  rw [show ((r:ℝ):ℂ) + Complex.I * ((s:ℝ):ℂ) = (r:ℂ) + (s:ℂ) * Complex.I by ring]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **Sharp numerical ball for the complex shift-invert.**  For a symmetric operator `A`
and positive shift `l`, the Hashimoto resolvent `X = (i l - A)⁻¹` has numerical range in the
closed disc with centre `-i/(2 l)` and radius `1/(2 l)` (the circle with diameter `[0, -i/l]`). -/
theorem numBallLE_shiftInvertC {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F} {l : ℝ} (hl : 0 < l)
    (hsym : SymmetricOn Dom A) {X : F →L[ℂ] F}
    (hX : IsShiftInvertC A ((l : ℂ) * Complex.I) X) :
    NumBallLE X (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) (1 / (2 * l)) := by
  rw [NumBallLE, NumRadiusLE]
  intro x
  set y : Dom := ⟨X x, hX.mem x⟩
  have hy_eq : (y : F) = X x := rfl
  have hx_eq : x = ((l : ℂ) * Complex.I) • (y : F) - A y := by
    simpa [cshiftMap_apply, y] using (hX.shift_apply x).symm
  have hquad : (inner ℂ (y : F) (A y) : ℂ) = ((quadForm A y : ℝ) : ℂ) := by
    have him := quadForm_im A hsym y
    apply Complex.ext
    · simp [quadForm]
    · simpa [quadForm] using him
  have hAy : (inner ℂ (A y) (y : F) : ℂ) = ((quadForm A y : ℝ) : ℂ) := by
    rw [hsym y y, hquad]
  have hinner_y : (inner ℂ (y : F) (y : F) : ℂ) = ((‖(y : F)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hinner : (inner ℂ x (X x) : ℂ) =
      -((quadForm A y : ℝ) : ℂ) - Complex.I * ((l * ‖(y : F)‖ ^ 2 : ℝ) : ℂ) := by
    have hXx : X x = (y : F) := rfl
    rw [hXx, hx_eq, inner_sub_left, inner_smul_left, hinner_y, hAy]
    simp only [Complex.conj_I, Complex.conj_ofReal, map_mul, Complex.ofReal_mul]
    ring
  -- norm identity for x
  have hnorm_x : ‖x‖ ^ 2 = l ^ 2 * ‖(y : F)‖ ^ 2 + ‖A y‖ ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ‖((l : ℂ) * Complex.I) • (y : F) - A y‖ ^ 2 := by rw [← hx_eq]
    rw [h1]
    have hcross : (inner ℂ (((l : ℂ) * Complex.I) • (y : F)) (A y) : ℂ) =
        -Complex.I * l * ((quadForm A y : ℝ) : ℂ) := by
      rw [inner_smul_left, hquad]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hcross_re : (inner ℂ (((l : ℂ) * Complex.I) • (y : F)) (A y) : ℂ).re = 0 := by
      rw [hcross]
      simp
    have hpy : ‖((l : ℂ) * Complex.I) • (y : F)‖ = l * ‖(y : F)‖ := by
      rw [norm_smul]
      have h : ‖(l : ℂ) * Complex.I‖ = l := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl, Complex.norm_I, mul_one]
      rw [h]
    have hsq := norm_sub_sq (𝕜 := ℂ) (((l : ℂ) * Complex.I) • (y : F)) (A y)
    rw [hsq, show RCLike.re ⟪((l : ℂ) * Complex.I) • (y : F), A y⟫_ℂ = 0 from hcross_re,
      hpy, mul_pow]
    ring
  -- Cauchy-Schwarz for the quadratic form
  have hcauchy : (quadForm A y : ℝ) ^ 2 ≤ ‖A y‖ ^ 2 * ‖(y : F)‖ ^ 2 := by
    have hle : |(quadForm A y : ℝ)| ≤ ‖(inner ℂ (A y) (y : F) : ℂ)‖ := by
      have : (quadForm A y : ℝ) = (inner ℂ (A y) (y : F) : ℂ).re := by
        rw [hAy]; simp
      rw [this]
      exact Complex.abs_re_le_norm _
    have h2 : ‖(inner ℂ (A y) (y : F) : ℂ)‖ ≤ ‖A y‖ * ‖(y : F)‖ :=
      norm_inner_le_norm _ _
    have habs : (quadForm A y : ℝ) ^ 2 = |(quadForm A y : ℝ)| ^ 2 := (sq_abs _).symm
    rw [habs]
    calc |(quadForm A y : ℝ)| ^ 2 ≤ ‖(inner ℂ (A y) (y : F) : ℂ)‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ ≤ (‖A y‖ * ‖(y : F)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ‖A y‖ ^ 2 * ‖(y : F)‖ ^ 2 := by ring
  -- main algebraic inequality: l * (a^2 + b^2) ≤ b * ‖x‖^2 with b = l * ‖y‖^2
  set a : ℝ := quadForm A y
  set b : ℝ := l * ‖(y : F)‖ ^ 2
  set n : ℝ := ‖x‖ ^ 2
  have hbn : l * (a ^ 2 + b ^ 2) ≤ b * n := by
    have hn' : n = l ^ 2 * ‖(y : F)‖ ^ 2 + ‖A y‖ ^ 2 := hnorm_x
    rw [hn']
    have hb_def : b = l * ‖(y : F)‖ ^ 2 := rfl
    have h1 : l * a ^ 2 ≤ l * (‖A y‖ ^ 2 * ‖(y : F)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcauchy hl.le
    have h2 : l * a ^ 2 ≤ b * ‖A y‖ ^ 2 := by
      calc l * a ^ 2 ≤ l * (‖A y‖ ^ 2 * ‖(y : F)‖ ^ 2) := h1
        _ = (l * ‖(y : F)‖ ^ 2) * ‖A y‖ ^ 2 := by ring
        _ = b * ‖A y‖ ^ 2 := by rw [hb_def]
    have h3 : l * b ^ 2 = b * (l ^ 2 * ‖(y : F)‖ ^ 2) := by
      rw [hb_def]; ring
    have hsum : l * (a ^ 2 + b ^ 2) = l * a ^ 2 + l * b ^ 2 := by ring
    rw [hsum, h3]
    calc l * a ^ 2 + b * (l ^ 2 * ‖(y : F)‖ ^ 2)
        ≤ b * ‖A y‖ ^ 2 + b * (l ^ 2 * ‖(y : F)‖ ^ 2) := by linarith
      _ = b * (l ^ 2 * ‖(y : F)‖ ^ 2 + ‖A y‖ ^ 2) := by ring
  -- conclude via squared norms
  have hcval : (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) =
      -(Complex.I * ((1 / (2 * l) : ℝ) : ℂ)) := by
    ring
  have hsub : (X - (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) • (1 : F →L[ℂ] F)) x =
      X x - (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) • x := by
    simp [ContinuousLinearMap.smul_apply]
  rw [hsub]
  have hinner_sub : (inner ℂ x (X x - (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) • x) : ℂ) =
      (inner ℂ x (X x) : ℂ) -
        (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) * ((n : ℝ) : ℂ) := by
    rw [inner_sub_right, inner_smul_right]
    congr 1
    -- n = ‖x‖^2
    have : (inner ℂ x x : ℂ) = ((n : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [n]
    rw [this]
  rw [hinner_sub, hinner]
  -- express as -a + I * (n/(2l) - b)
  have hcomplex : -((a : ℝ) : ℂ) - Complex.I * ((b : ℝ) : ℂ) -
      (-(Complex.I) * ((1 / (2 * l) : ℝ) : ℂ)) * ((n : ℝ) : ℂ) =
      ((-a : ℝ) : ℂ) + Complex.I * ((n / (2 * l) - b : ℝ) : ℂ) := by
    push_cast
    have hlne : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp
    ring
  rw [hcomplex]
  -- norm squared equals...
  have hnorm_sq : ‖((-a : ℝ) : ℂ) + Complex.I * ((n / (2 * l) - b : ℝ) : ℂ)‖ ^ 2 =
      a ^ 2 + (n / (2 * l) - b) ^ 2 := by
    rw [show ((-a : ℝ) : ℂ) + Complex.I * ((n / (2 * l) - b : ℝ) : ℂ) =
        (((-a : ℝ) : ℂ)) + Complex.I * ((n / (2 * l) - b : ℝ) : ℂ) by rfl]
    rw [show ((-a : ℝ) : ℂ) = ((-a : ℝ) : ℂ) by rfl]
    rw [show ‖((-a : ℝ) : ℂ) + Complex.I * ((n / (2 * l) - b : ℝ) : ℂ)‖ ^ 2 =
        ‖((-a : ℝ) : ℂ) + ((n / (2 * l) - b : ℝ) : ℂ) * Complex.I‖ ^ 2 by ring_nf]
    rw [show ‖((-a : ℝ) : ℂ) + ((n / (2 * l) - b : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        ‖(((-a : ℝ) : ℂ)) + Complex.I * (((n / (2 * l) - b : ℝ) : ℂ))‖ ^ 2 by ring_nf]
    have := norm_sq_real_add_I_real (-a) (n / (2 * l) - b)
    rw [this]
    ring
  have hsqle : ‖((-a : ℝ) : ℂ) + Complex.I * ((n / (2 * l) - b : ℝ) : ℂ)‖ ^ 2 ≤
      ((1 / (2 * l)) * n) ^ 2 := by
    rw [hnorm_sq]
    have h2 : a ^ 2 + (n / (2 * l) - b) ^ 2 ≤ (n / (2 * l)) ^ 2 := by
      have hlpos : 0 < l := hl
      have hbn' : l * (a ^ 2 + b ^ 2) ≤ b * n := hbn
      have hrewrite : a ^ 2 + (n / (2 * l) - b) ^ 2 = a ^ 2 + b ^ 2 - b * n / l +
          (n / (2 * l)) ^ 2 := by
        field_simp
        ring
      rw [hrewrite]
      have hdiv : b * n / l ≥ a ^ 2 + b ^ 2 := by
        rw [ge_iff_le, ← sub_nonneg]
        have : b * n / l - (a ^ 2 + b ^ 2) = (b * n - l * (a ^ 2 + b ^ 2)) / l := by
          field_simp
        rw [this]
        exact div_nonneg (by linarith) hl.le
      linarith
    calc a ^ 2 + (n / (2 * l) - b) ^ 2 ≤ (n / (2 * l)) ^ 2 := h2
      _ = ((1 / (2 * l)) * n) ^ 2 := by field_simp
  have hnonneg_lhs : 0 ≤ ‖((-a : ℝ) : ℂ) +
      Complex.I * ((n / (2 * l) - b : ℝ) : ℂ)‖ := norm_nonneg _
  have hnonneg_rhs : 0 ≤ (1 / (2 * l)) * n := by positivity
  exact (sq_le_sq₀ hnonneg_lhs hnonneg_rhs).mp hsqle

/-- **Real-shift segment with a ground-state floor.**  If `R = (A + γ)⁻¹` is the
shift-invert of a positive symmetric operator with `quadForm A ≥ μ ‖·‖²`, then the
numerical range of `R` lies in the real segment `[0, (γ + μ)⁻¹]`. -/
theorem numRange_subset_realSegment_shiftInvert_edge {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {Dom : Submodule ℂ F}
    {A : Dom →ₗ[ℂ] F} {γ μ : ℝ}
    {R : F →L[ℂ] F} (hR : IsShiftInvert A γ R) (hsym : SymmetricOn Dom A)
    (hbot : ∀ x : Dom, μ * ‖(x : F)‖ ^ 2 ≤ quadForm A x) (hγ : 0 < γ) (hμ : 0 ≤ μ) :
    numRange R ⊆ realSegment 0 (γ + μ)⁻¹ := by
  have hpos : ∀ x : Dom, 0 ≤ quadForm A x := fun x =>
    le_trans (mul_nonneg hμ (sq_nonneg _)) (hbot x)
  rintro c ⟨x, hx, rfl⟩
  have hsa : IsSelfAdjoint R := hR.isSelfAdjoint hsym
  have hsymm : ∀ u v : F, (inner ℂ (R u) v : ℂ) = inner ℂ u (R v) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (starRingEnd ℂ) (inner ℂ x (R x) : ℂ) = (inner ℂ x (R x) : ℂ) := by
      rw [inner_conj_symm, hsymm x x]
    have := Complex.conj_eq_iff_im.mp h1
    simpa using this
  · simpa using hR.inner_nonneg hpos hγ x
  · set y : Dom := ⟨R x, hR.mem x⟩
    have hxy : (inner ℂ x (R x) : ℂ) = (inner ℂ (A y) (y : F) : ℂ) +
        (γ : ℂ) * (inner ℂ (y : F) (y : F) : ℂ) := by
      have hshift : A y + (γ : ℂ) • R x = x := hR.shift_apply x
      nth_rewrite 1 [← hshift]
      rw [inner_add_left, inner_smul_left]
      simp [y]
    have hAy : (inner ℂ (A y) (y : F) : ℂ) = ((quadForm A y : ℝ) : ℂ) := by
      rw [hsym y y]
      have him := quadForm_im A hsym y
      apply Complex.ext
      · simp [quadForm]
      · simpa [quadForm] using him
    have hyy : (inner ℂ (y : F) (y : F) : ℂ) = ((‖(y : F)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hre : (inner ℂ x (R x) : ℂ).re = quadForm A y + γ * ‖(y : F)‖ ^ 2 := by
      rw [hxy, hAy, hyy]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have hfloor : (γ + μ) * ‖(y : F)‖ ^ 2 ≤ (inner ℂ x (R x) : ℂ).re := by
      rw [hre]
      nlinarith [hbot y]
    have hnorm : (inner ℂ x (R x) : ℂ).re ≤ ‖(y : F)‖ := by
      have h1 : (inner ℂ x (R x) : ℂ).re ≤ ‖(inner ℂ x (R x) : ℂ)‖ :=
        Complex.re_le_norm _
      have h2 : ‖(inner ℂ x (R x) : ℂ)‖ ≤ ‖x‖ * ‖R x‖ := norm_inner_le_norm _ _
      have h3 : ‖R x‖ = ‖(y : F)‖ := rfl
      rw [hx, one_mul, h3] at h2
      exact le_trans h1 h2
    have hposg : 0 < γ + μ := by linarith
    have hy_nonneg : 0 ≤ ‖(y : F)‖ := norm_nonneg _
    have hle : (γ + μ) * ‖(y : F)‖ ^ 2 ≤ ‖(y : F)‖ := le_trans hfloor hnorm
    have hy_le : ‖(y : F)‖ ≤ (γ + μ)⁻¹ := by
      rcases eq_or_lt_of_le hy_nonneg with h0 | hposy
      · rw [← h0]; positivity
      · have h1 : (γ + μ) * ‖(y : F)‖ ≤ 1 := by
          nlinarith [hle, hposy]
        rw [inv_eq_one_div, le_div_iff₀ hposg]
        linarith
    exact le_trans hnorm hy_le

/-- **Inner gap floor on the domain of `innerSelfAdjoint p`.** -/
theorem innerSelfAdjoint_floor (p : Parameters) (x : (innerSelfAdjoint p).domain) :
    contGap p * ‖(x : L2d 4)‖ ^ 2 ≤ quadForm (innerSelfAdjoint p).op x := by
  let T_F := friedrichsUSA (momContPosSymOp p) (polyGaussCore_dense (d := 4))
  have hpos := friedrichsOp_isPositiveSelfAdjointExtension (momContPosSymOp p)
    (polyGaussCore_dense (d := 4))
  have hextF : IsSelfAdjointExtension (momContModel p).innerHam T_F.op :=
    isSelfAdjointExtension_of_positive hpos
  have hextI := innerStoneFlow_isSelfAdjointExtension p
  obtain ⟨hdom, hval⟩ :=
    isSelfAdjointExtension_unique_of_esa (momContModel p).inner_esa hextI hextF
  obtain ⟨hdomC, hvalC⟩ := positiveExtension_eq_closure_of_esa (polyGaussCore_dense (d := 4))
    (momContModel p).symmetric (momContModel p).inner_esa hpos
  have hxT : (x : L2d 4) ∈ T_F.domain := by
    rw [← hdom]
    exact x.2
  have hx_cl : (x : L2d 4) ∈ clDom (momContModel p).innerHam := by
    have hxF : (x : L2d 4) ∈ friedrichsDomain (momContPosSymOp p) := hxT
    rw [hdomC] at hxF
    exact hxF
  have hcl := momCont_closure_floor p ⟨(x : L2d 4), hx_cl⟩
  have hopI : (innerSelfAdjoint p).op x =
      clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric ⟨(x : L2d 4), hx_cl⟩ := by
    have h1 := hval (x : L2d 4) x.2 hxT
    have h2 := hvalC (x : L2d 4) hxT hx_cl
    exact h1.trans h2
  rw [quadForm, hopI]
  exact hcl

/-- **V1: a-priori numerical-ball and real-segment bounds for the `φ⁴` shift-inverts.** -/
theorem phi4_shiftInvert_numBall (p : Parameters) {γ : ℝ} (hγ : 0 < γ) {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d 4)
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) :
    NumBallLE (-((innerSelfAdjoint p).resCLM γ))
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) ∧
      NumBallLE (V.adjoint.comp ((-((innerSelfAdjoint p).resCLM γ)).comp V))
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) ∧
      ∃ R : L2d 4 →L[ℂ] L2d 4,
        IsShiftInvert (innerSelfAdjoint p).op γ R ∧
        numRange R ⊆ realSegment 0 (1 / (γ + contGap p)) ∧
        convexHull ℝ (numRange (compress V R)) ⊆ realSegment 0 (1 / (γ + contGap p)) := by
  have hX : IsShiftInvertC (innerSelfAdjoint p).op ((γ : ℂ) * Complex.I)
      (-((innerSelfAdjoint p).resCLM γ)) :=
    isShiftInvertC_neg_resCLM_shift (innerSelfAdjoint p) hγ.ne'
  have hball := numBallLE_shiftInvertC hγ (innerSelfAdjoint p).symmetric hX
  have hballB := numBallLE_compress V hViso hVV hball
  refine ⟨hball, hballB, ?_⟩
  have hfloor := innerSelfAdjoint_floor p
  have hpos : ∀ x : (innerSelfAdjoint p).domain, 0 ≤ quadForm (innerSelfAdjoint p).op x :=
    fun x => le_trans (mul_nonneg (contGap_pos p).le (sq_nonneg _)) (hfloor x)
  have hsa : ∀ w u : L2d 4,
      (∀ v : (innerSelfAdjoint p).domain,
        (inner ℂ ((innerSelfAdjoint p).op v) w : ℂ) = inner ℂ (v : L2d 4) u) →
      ∃ h : w ∈ (innerSelfAdjoint p).domain, (innerSelfAdjoint p).op ⟨w, h⟩ = u := by
    intro w u hwu
    have hw' : w ∈ (innerSelfAdjoint p).domain :=
      (innerSelfAdjoint p).mem_domain_of_inner (phi := w) (eta := u) hwu
    exact ⟨hw', (innerSelfAdjoint p).op_eq_of_inner hw' hwu⟩
  obtain ⟨R, hR⟩ := exists_isShiftInvert hpos hγ
    (shiftMap_surjective (innerSelfAdjoint p).symmetric hpos hsa hγ)
  have hseg := numRange_subset_realSegment_shiftInvert_edge hR (innerSelfAdjoint p).symmetric
    hfloor hγ (contGap_pos p).le
  have hseg' : numRange R ⊆ realSegment 0 (1 / (γ + contGap p)) := by
    simpa [one_div] using hseg
  refine ⟨R, hR, hseg', ?_⟩
  exact crouzeix_domain_transfer V R hViso _ (convex_realSegment 0 (1 / (γ + contGap p))) hseg'

/-- **V1: a-priori real-shift geometric decay.**  With the sharpened segment
`[0, 1/(γ + contGap p)]`, the scalar marker error is bounded by `ρ^q` and hence by the
explicit exponential `exp(-(-log ρ) q)` with `ρ = 1/(γ + contGap p)`. -/
theorem phi4_sirk_apriori_realShift_decay (p : Parameters) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d 4)) (A : Dom →ₗ[ℂ] L2d 4) (R : L2d 4 →L[ℂ] L2d 4),
      IsPositiveSelfAdjointExtension (momContModel p).innerHam A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 (1 / (γ + contGap p)) ∧
        ∀ (q : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 / (γ + contGap p) →
          |1 / (1 + t) - geomMarker q t| ≤
            Real.exp (-((-Real.log (1 / (γ + contGap p))) * q)) := by
  obtain ⟨Dom, A, hA⟩ := (momContModel p).positive_extension
  obtain ⟨hdomC, hvalC⟩ := positiveExtension_eq_closure_of_esa (polyGaussCore_dense (d := 4))
    (momContModel p).symmetric (momContModel p).inner_esa hA
  have hfloor : ∀ x : Dom, contGap p * ‖(x : L2d 4)‖ ^ 2 ≤ quadForm A x := by
    intro x
    have hx_cl : (x : L2d 4) ∈ clDom (momContModel p).innerHam := hdomC ▸ x.2
    have hcl := momCont_closure_floor p ⟨(x : L2d 4), hx_cl⟩
    have hop : A x = clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric ⟨(x : L2d 4), hx_cl⟩ := hvalC (x : L2d 4) x.2 hx_cl
    rw [quadForm, hop]
    exact hcl
  have hpos : ∀ x : Dom, 0 ≤ quadForm A x := fun x =>
    le_trans (mul_nonneg (contGap_pos p).le (sq_nonneg _)) (hfloor x)
  have hsym : SymmetricOn Dom A := hA.2.1
  have hsa : ∀ w u : L2d 4,
      (∀ v : Dom, (inner ℂ (A v) w : ℂ) = inner ℂ (v : L2d 4) u) →
      ∃ h : w ∈ Dom, A ⟨w, h⟩ = u := hA.2.2.2
  obtain ⟨R, hR⟩ := exists_isShiftInvert hpos hγ (shiftMap_surjective hsym hpos hsa hγ)
  have hRsa : IsSelfAdjoint R := hR.isSelfAdjoint hsym
  have hseg := numRange_subset_realSegment_shiftInvert_edge hR hsym hfloor hγ (contGap_pos p).le
  have hseg' : numRange R ⊆ realSegment 0 (1 / (γ + contGap p)) := by
    simpa [one_div] using hseg
  have hρpos : 0 < 1 / (γ + contGap p) :=
    one_div_pos.mpr (by linarith [contGap_pos p, hγ])
  refine ⟨Dom, A, R, hA, hR, hRsa, hseg', ?_⟩
  intro q t ht htρ
  have h1 := geomMarker_error_le q t (1 / (γ + contGap p)) ht htρ
  have h2 := geomMarker_rate (1 / (γ + contGap p)) hρpos q
  rw [h2] at h1
  exact h1

/-! ## V1 complex-shift Taylor majorant -/

/-- **Cauchy coefficient bound** for an analytic function bounded by `M` on the closed
ball of radius `R` about `c`. -/
theorem cauchy_coeff_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hf : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f c / (n.factorial : ℂ)‖ ≤ M / R ^ n := by
  have hformula := hd.circleIntegral_one_div_sub_center_pow_smul hR n
  have hC : ∀ z ∈ Metric.sphere c R,
      ‖(1 / (z - c) ^ (n + 1)) • f z‖ ≤ M / R ^ (n + 1) := by
    intro z hz
    have hzc : ‖z - c‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzn : z - c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hzc
      linarith
    rw [norm_smul, norm_div, norm_one, norm_pow, hzc]
    have hfz : ‖f z‖ ≤ M := hf z (Metric.sphere_subset_closedBall hz)
    have hRpow : 0 < R ^ (n + 1) := pow_pos hR _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hRpow hRpow]
    nlinarith [norm_nonneg (f z), pow_pos hR n, hfz]
  have hint := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hC
  have hsmul : (2 * (Real.pi : ℂ) * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R),
      (1 / (z - c) ^ (n + 1)) • f z = iteratedDeriv n f c / (n.factorial : ℂ) := by
    rw [hformula]
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [smul_smul]
    have hcoef : (2 * (Real.pi : ℂ) * Complex.I : ℂ)⁻¹ *
        (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) =
        ((n.factorial : ℂ))⁻¹ := by
      field_simp
    rw [hcoef, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hsmul] at hint
  have hval : R * (M / R ^ (n + 1)) = M / R ^ n := by
    have hRne : R ≠ 0 := hR.ne'
    field_simp
    ring
  rwa [hval] at hint

/-- The unitary evolution symbol as a function of the complex shift-invert `z`. -/
def phi4_euclideanFlowSymbol (t γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (Complex.I / z - Complex.I * (γ : ℂ)))

/-- **Simplified exponential form of `phi4_euclideanFlowSymbol`.** -/
theorem phi4_euclideanFlowSymbol_eq_exp (t γ : ℝ) (z : ℂ) :
    phi4_euclideanFlowSymbol t γ z =
      Complex.exp ((t : ℂ) / z - (t : ℂ) * (γ : ℂ)) := by
  unfold phi4_euclideanFlowSymbol
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

/-- **Unboundedness of `phi4_euclideanFlowSymbol` near `z = 0`.**  For every positive time
and every threshold `B`, the symbol exceeds `B` in norm at a positive real point
arbitrarily close to `0`.  This formalizes the essential-singularity obstruction
that the remaining `W1` tail cannot be covered by a single Taylor disc. -/
theorem phi4_euclideanFlowSymbol_unbounded_near_zero
    {t γ : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ B : ℝ, ∃ x : ℝ, 0 < x ∧ x < ε ∧ B < ‖phi4_euclideanFlowSymbol t γ (x : ℂ)‖ := by
  intro B
  let L : ℝ := Real.log (max B 1)
  let D : ℝ := max 0 (L + t * γ) + max 1 (t / ε + 1) + 1
  let x : ℝ := t / D
  have hDpos : 0 < D := by
    have h1 : 0 < max 1 (t / ε + 1) := by positivity
    dsimp [D]
    nlinarith [le_max_left (0 : ℝ) (L + t * γ)]
  have hxpos : 0 < x := div_pos ht hDpos
  have hDlarge' : t / ε < D := by
    have hle : t / ε + 1 ≤ max 1 (t / ε + 1) := le_max_right _ _
    have h0 : 0 ≤ max 0 (L + t * γ) := le_max_left _ _
    have : t / ε + 1 ≤ D := by
      dsimp [D]
      linarith
    linarith
  have hxlt : x < ε := by
    rw [div_lt_iff₀ hDpos]
    have h1 : t / ε < D := hDlarge'
    have := (div_lt_iff₀ hε).mp h1
    linarith
  refine ⟨x, hxpos, hxlt, ?_⟩
  have hre : ((t : ℂ) / (x : ℂ) - (t : ℂ) * (γ : ℂ)) =
      ((t / x - t * γ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [phi4_euclideanFlowSymbol_eq_exp, hre, Complex.norm_exp, Complex.ofReal_re]
  have hxval : t / x = D := by
    dsimp [x]
    field_simp [ht.ne', hDpos.ne']
  have hDgt : Real.log (max B 1) < D - t * γ := by
    have hmax : L + t * γ ≤ max 0 (L + t * γ) := le_max_right _ _
    have hbig : 0 ≤ max 1 (t / ε + 1) := by positivity
    dsimp [D] at *
    linarith
  have hDpos' : 0 < D - t * γ := by
    have hlog1 : 0 ≤ Real.log (max B 1) := by
      apply Real.log_nonneg
      exact le_max_right B 1
    linarith
  have hExp : B < Real.exp (D - t * γ) := by
    rcases le_or_gt B 1 with hB | hB
    · have h1 : Real.exp 0 < Real.exp (D - t * γ) := Real.exp_lt_exp.mpr hDpos'
      rw [Real.exp_zero] at h1
      linarith
    · have hmaxB : B ≤ max B 1 := le_max_left _ _
      have hlog : Real.log B < D - t * γ := by
        have hlog_le : Real.log B ≤ Real.log (max B 1) :=
          Real.log_le_log (by linarith) hmaxB
        exact lt_of_le_of_lt hlog_le hDgt
      rw [← Real.exp_log (by linarith : 0 < B)]
      exact Real.exp_lt_exp.mpr hlog
  simpa [hxval] using hExp

/-- **No holomorphic extension of `phi4_euclideanFlowSymbol` through `z = 0`.**  There is
no function differentiable on a ball around `0` that agrees with the symbol on
the punctured ball.  Together with `phi4_euclideanFlowSymbol_unbounded_near_zero`, this
shows why a single Taylor disc about a nonzero center cannot cover the tail at
`z = 0`. -/
theorem phi4_euclideanFlowSymbol_no_holomorphic_extension
    {t γ ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ε) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε, z ≠ 0 →
        g z = phi4_euclideanFlowSymbol t γ z := by
  rintro ⟨g, hg, hagree⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  have hclosed_subset : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) ε := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [r] at hz
    linarith
  have hcont : ContinuousOn g (Metric.closedBall (0 : ℂ) r) :=
    hg.continuousOn.mono hclosed_subset
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont
  obtain ⟨x, hxpos, hxlt, hbig⟩ :=
    phi4_euclideanFlowSymbol_unbounded_near_zero ht hr (max M 0)
  have hxclosed : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hxpos]
    linarith
  have hxball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ε := hclosed_subset hxclosed
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have heq : g (x : ℂ) = phi4_euclideanFlowSymbol t γ (x : ℂ) := hagree _ hxball hxne
  have hgx : ‖g (x : ℂ)‖ ≤ M := hM _ hxclosed
  have hMle : M ≤ max M 0 := le_max_left _ _
  have : max M 0 < ‖g (x : ℂ)‖ := by
    rw [heq]
    exact hbig
  linarith

/-- The Hashimoto spectral point `z(E) = (i γ - E)⁻¹` of the complex shift-invert
`X = (i γ - A)⁻¹` at energy `E` on the nonnegative spectral halfline. -/
noncomputable def phi4_spectralPoint (γ E : ℝ) : ℂ :=
  1 / (Complex.I * (γ : ℂ) - (E : ℂ))

/-- The spectral point `phi4_spectralPoint γ E` is nonzero when `γ ≠ 0`. -/
theorem phi4_spectralPoint_ne_zero {γ E : ℝ} (hγ : γ ≠ 0) :
    phi4_spectralPoint γ E ≠ 0 := by
  unfold phi4_spectralPoint
  refine one_div_ne_zero ?_
  intro h
  have him := congrArg Complex.im h
  simp at him
  exact hγ him

/-- The reciprocal of the spectral point is `i γ - E`. -/
theorem phi4_spectralPoint_inv (γ E : ℝ) :
    1 / phi4_spectralPoint γ E = Complex.I * (γ : ℂ) - (E : ℂ) := by
  unfold phi4_spectralPoint
  rw [one_div_one_div]

/-- **Positive spectral tail boundary.**  Along the complex shift-invert spectral point
`z(E) = (i γ - E)⁻¹`, the flow symbol is exactly `exp(-t E - t γ + i t γ)`; its norm
is `exp(-t (E + γ))`.  Hence on the high-energy tail `E ≥ M` the symbol is uniformly
small, even though it is unbounded in other directions near `z = 0`. -/
theorem phi4_euclideanFlowSymbol_spectralPoint {t γ E : ℝ} :
    phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) =
      Complex.exp (((-(t * (E + γ)) : ℝ) : ℂ) + Complex.I * ((t * γ : ℝ) : ℂ)) := by
  rw [phi4_euclideanFlowSymbol_eq_exp]
  congr 1
  rw [div_eq_mul_one_div, phi4_spectralPoint_inv]
  push_cast
  ring

/-- **Norm of the symbol on the shift-invert spectral arc.** -/
theorem phi4_euclideanFlowSymbol_spectral_tail_norm {t γ E : ℝ} :
    ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ =
      Real.exp (-(t * (E + γ))) := by
  rw [phi4_euclideanFlowSymbol_spectralPoint, Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- **Uniform smallness on the nonnegative spectral tail.**  For `0 ≤ t` and `0 ≤ E`,
the symbol at the spectral point is bounded by `exp(-t γ)`. -/
theorem phi4_euclideanFlowSymbol_spectral_tail_le {t γ E : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E) :
    ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ ≤ Real.exp (-(t * γ)) := by
  rw [phi4_euclideanFlowSymbol_spectral_tail_norm]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ht hE]

/-- **Tail vanishing along the spectral arc.**  For positive time, the symbol norm at the
spectral point tends to `0` as `E → ∞`; the unbounded near-zero behavior does not occur
on the physical spectral arc. -/
theorem phi4_euclideanFlowSymbol_spectral_tail_small {t γ : ℝ} (ht : 0 < t)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ E : ℝ, M ≤ E →
      ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ < η := by
  let M : ℝ := max 0 (Real.log (1 / η) / t - γ + 1)
  refine ⟨M, fun E hE => ?_⟩
  have hMle : Real.log (1 / η) / t - γ + 1 ≤ E := by
    have h := le_max_right (0 : ℝ) (Real.log (1 / η) / t - γ + 1)
    linarith
  have hlog : Real.log (1 / η) < t * (E + γ) := by
    have h1 : Real.log (1 / η) / t < E + γ := by linarith
    have h2 : Real.log (1 / η) < (E + γ) * t :=
      (div_lt_iff₀ ht).mp h1
    linarith
  have hlt : 1 / η < Real.exp (t * (E + γ)) := by
    rw [← Real.exp_log (one_div_pos.mpr hη)]
    exact Real.exp_lt_exp.mpr hlog
  have hmult : 1 < η * Real.exp (t * (E + γ)) := by
    have := (div_lt_iff₀ hη).mp hlt
    linarith
  rw [phi4_euclideanFlowSymbol_spectral_tail_norm, Real.exp_neg]
  simpa [one_div] using (div_lt_iff₀ (Real.exp_pos _)).mpr hmult

/-- **Vector-dependent spectral-tail integral estimate.**  For positive time and a
nonnegative shift, the squared symbol norm integrated against the inner spectral
measure of any vector `x` over a sufficiently high spectral tail is bounded by
`η² ‖x‖²`.  This turns the scalar spectral-arc tail into a vector-dependent
measure estimate, the tail half of the `W1` spectral split. -/
theorem phi4_spectral_tail_integral_le (p : Parameters) (x : L2d 4)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ M' : ℝ, M ≤ M' →
      ∫ E in Set.Ici M',
        ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ ^ 2
          ∂(pvmMeasure (innerPvm p) x) ≤ η ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := phi4_euclideanFlowSymbol_spectral_tail_small (t := t) (γ := γ) ht hη
  refine ⟨max M 0, fun M' hM' => ?_⟩
  let μ := pvmMeasure (innerPvm p) x
  let g : ℝ → ℝ := fun E =>
    ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ ^ 2
  have hg_meas : Measurable g := by
    have hg_eq : g = fun E => Real.exp (-(2 * (t * (E + γ)))) := by
      funext E
      dsimp [g]
      rw [phi4_euclideanFlowSymbol_spectral_tail_norm, pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hg_eq]
    fun_prop
  have hM'0 : 0 ≤ M' := le_trans (le_max_right M 0) hM'
  have hg_bd : ∀ E, ‖(Set.Ici M').indicator g E‖ ≤ 1 := by
    intro E
    by_cases hE : E ∈ Set.Ici M'
    · rw [Set.indicator_of_mem hE, Real.norm_of_nonneg (sq_nonneg _)]
      rw [phi4_euclideanFlowSymbol_spectral_tail_norm]
      have hE0 : 0 ≤ E := le_trans hM'0 hE
      have hprod : 0 ≤ t * (E + γ) := mul_nonneg ht.le (by linarith)
      have hexp : Real.exp (-(t * (E + γ))) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      exact pow_le_one₀ (Real.exp_nonneg _) hexp
    · rw [Set.indicator_of_notMem hE]
      simp
  have hg_ind : Integrable ((Set.Ici M').indicator g) μ :=
    Integrable.of_bound (hg_meas.indicator measurableSet_Ici).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hg_bd)
  have hg_int : IntegrableOn g (Set.Ici M') μ :=
    (integrable_indicator_iff measurableSet_Ici).mp hg_ind
  have hconst_int : IntegrableOn (fun _ : ℝ => (η ^ 2 : ℝ)) (Set.Ici M') μ :=
    (integrable_const (η ^ 2 : ℝ)).integrableOn
  have hpoint : ∀ E ∈ Set.Ici M', g E ≤ η ^ 2 := by
    intro E hE
    have hEge : M ≤ E := le_trans (le_trans (le_max_left M 0) hM') hE
    have hlt : ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ < η := hM E hEge
    change ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)‖ ^ 2 ≤ η ^ 2
    exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  have hint_le : ∫ E in Set.Ici M', g E ∂μ ≤
      ∫ E in Set.Ici M', (η ^ 2 : ℝ) ∂μ :=
    setIntegral_mono_on hg_int hconst_int measurableSet_Ici hpoint
  have hμ_univ : μ.real Set.univ = ‖x‖ ^ 2 := by
    rw [Measure.real_def,
      show μ Set.univ = ENNReal.ofReal (‖x‖ ^ 2) from
        pvmMeasure_univ (P := innerPvm p) (ψ := x)]
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have hμ_le : μ.real (Set.Ici M') ≤ ‖x‖ ^ 2 := by
    rw [← hμ_univ]
    exact measureReal_mono (Set.subset_univ _)
  calc
    ∫ E in Set.Ici M', g E ∂μ ≤ ∫ E in Set.Ici M', (η ^ 2 : ℝ) ∂μ := hint_le
    _ = μ.real (Set.Ici M') * η ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ‖x‖ ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
    _ = η ^ 2 * ‖x‖ ^ 2 := by ring

/-- Real part of the shift-invert spectral point. -/
theorem phi4_spectralPoint_re (γ E : ℝ) :
    (phi4_spectralPoint γ E).re = -E / (E ^ 2 + γ ^ 2) := by
  unfold phi4_spectralPoint
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

/-- Squared norm of the shift-invert spectral point. -/
theorem phi4_spectralPoint_norm_sq (γ E : ℝ) :
    ‖phi4_spectralPoint γ E‖ ^ 2 = 1 / (E ^ 2 + γ ^ 2) := by
  unfold phi4_spectralPoint
  rw [Complex.sq_norm, map_div₀, map_one, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

/-- The shift-invert spectral point has negative real part for positive energy. -/
theorem phi4_spectralPoint_re_neg {γ E : ℝ} (hE : 0 < E) :
    (phi4_spectralPoint γ E).re < 0 := by
  rw [phi4_spectralPoint_re]
  have hden : 0 < E ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg γ, sq_pos_of_pos hE]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- **Explicit Taylor majorant for `phi4_euclideanFlowSymbol`** on any closed disc in `ℂ \\ {0}`. -/
theorem phi4_euclideanFlowSymbol_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hRc : R < ‖c‖) (n : ℕ) :
    ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t / (‖c‖ - R) - t * γ) / R ^ n := by
  have hdist : 0 < ‖c‖ - R := by linarith
  have hne : ∀ z ∈ Metric.closedBall c R, z ≠ 0 := by
    intro z hz h0
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [h0] at hz'
    have hc : ‖c‖ ≤ R := by simpa using hz'
    linarith
  have hdiff : DifferentiableOn ℂ (phi4_euclideanFlowSymbol t γ) (Metric.closedBall c R) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    unfold phi4_euclideanFlowSymbol
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w - Complex.I * (γ : ℂ)) z := by
      have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w) z :=
        (differentiableAt_const _).div differentiableAt_id hz0
      exact hdiv.sub (differentiableAt_const _)
    exact (h1.const_mul (-Complex.I * (t : ℂ))).cexp.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.closedBall c R, ‖phi4_euclideanFlowSymbol t γ z‖ ≤
      Real.exp (t / (‖c‖ - R) - t * γ) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzn : ‖c‖ - R ≤ ‖z‖ := by
      have hc : ‖c‖ ≤ ‖z - c‖ + ‖z‖ := by
        calc ‖c‖ = ‖(c - z) + z‖ := by ring_nf
          _ ≤ ‖c - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - c‖ + ‖z‖ := by rw [norm_sub_rev]
      linarith
    have hznpos : 0 < ‖z‖ := lt_of_lt_of_le hdist hzn
    have hre : (-Complex.I * (t : ℂ) * (Complex.I / z - Complex.I * (γ : ℂ))).re =
        t * (1 / z).re - t * γ := by
      have hcomplex : -Complex.I * (t : ℂ) * (Complex.I / z - Complex.I * (γ : ℂ)) =
          (t : ℂ) * (1 / z) - (t : ℂ) * (γ : ℂ) := by
        have hz0c : (z : ℂ) ≠ 0 := hz0
        field_simp
        simp only [Complex.I_sq]
        ring
      rw [hcomplex]
      simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [phi4_euclideanFlowSymbol, Complex.norm_exp, hre]
    have hre_le : (1 / z).re ≤ 1 / ‖z‖ := by
      have h1 : (1 / z).re ≤ |(1 / z).re| := le_abs_self _
      have h2 : |(1 / z).re| ≤ ‖1 / z‖ := Complex.abs_re_le_norm _
      have h3 : ‖1 / z‖ = 1 / ‖z‖ := by
        rw [norm_div, norm_one]
      linarith
    have h1 : t * (1 / z).re ≤ t * (1 / ‖z‖) :=
      mul_le_mul_of_nonneg_left hre_le ht
    have h2 : 1 / ‖z‖ ≤ 1 / (‖c‖ - R) := by
      exact one_div_le_one_div_of_le hdist hzn
    have h3 : t * (1 / ‖z‖) ≤ t * (1 / (‖c‖ - R)) :=
      mul_le_mul_of_nonneg_left h2 ht
    have h4 : t * (1 / (‖c‖ - R)) = t / (‖c‖ - R) := by ring
    have hexp : t * (1 / z).re - t * γ ≤ t / (‖c‖ - R) - t * γ := by
      linarith
    exact Real.exp_le_exp.mpr hexp
  exact cauchy_coeff_bound hR hdiff hbound n

/-- **V1: a-priori complex-shift decay** feeding the explicit Taylor majorant of
`phi4_euclideanFlowSymbol` into the numerical-ball SIRK error bound.  The disc `closedBall c R`
must stay inside `ℂ \ {0}` (`R < ‖c‖`), so the Möbius pole at `z = 0` is outside. -/
theorem phi4_sirk_apriori_complexShift_decay {m : ℕ} {t γ : ℝ} (ht : 0 ≤ t)
    {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hRr : r < R) (hRc : R < ‖c‖)
    {X : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)}
    (hX : NumBallLE X c r)
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 4))
    (phiA psiX rX : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hphi : phiA = psiX) (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hrt : ∀ v, rX v = V (rB (V.adjoint v)))
    (hdiffX : psiX - rX = analyticFC
      (fun n => iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ))
      (X - c • (1 : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))))
    (hdiffB : psiB - rB = analyticFC
      (fun n => iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ))
      (compress V X - c • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))))
    (v : hbosonicFock (L2dSpace 4)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * r / (R - r)) * Real.exp (t / (‖c‖ - R) - t * γ) * ‖v‖ := by
  have hR0 : 0 < R := lt_of_le_of_lt hr hRr
  have hD : 0 ≤ Real.exp (t / (‖c‖ - R) - t * γ) := Real.exp_nonneg _
  have hB : NumBallLE (compress V X) c r := numBallLE_compress V hViso hVV hX
  have ha : ∀ n, ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t / (‖c‖ - R) - t * γ) / R ^ n :=
    fun n => phi4_euclideanFlowSymbol_taylor_bound ht hR0 hRc n
  exact phi4_sirk_numericalBall_error_bound V phiA psiX rX psiB rB hr hD hRr hX hB ha
    hdiffX hdiffB hphi hViso hVadj hrt v

/-- **Left-half-plane Taylor majorant for `phi4_euclideanFlowSymbol`.**  If the closed disc
`closedBall c R` stays inside the open left half-plane `Re z < 0` (`R < -Re c`), then on
that disc `Re(1/z) ≤ 0`, so the flow symbol is bounded by `exp(-t γ)` and its Taylor
coefficients at `c` satisfy `‖aₙ‖ ≤ exp(-t γ) / R^n`.  This removes the
`t / (‖c‖ - R)` blow-up of `phi4_euclideanFlowSymbol_taylor_bound` on left-half-plane discs. -/
theorem phi4_euclideanFlowSymbol_leftHalfPlane_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hRc : R < -c.re) (n : ℕ) :
    ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (-t * γ) / R ^ n := by
  have hleft : ∀ z ∈ Metric.closedBall c R, z.re < 0 := by
    intro z hz
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsub : (z - c).re ≤ ‖z - c‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hre : z.re ≤ c.re + R := by
      have hzc : (z - c).re = z.re - c.re := Complex.sub_re z c
      linarith
    linarith
  have hne : ∀ z ∈ Metric.closedBall c R, z ≠ 0 := by
    intro z hz h0
    have hre := hleft z hz
    rw [h0] at hre
    simp at hre
  have hdiff : DifferentiableOn ℂ (phi4_euclideanFlowSymbol t γ) (Metric.closedBall c R) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    unfold phi4_euclideanFlowSymbol
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w - Complex.I * (γ : ℂ)) z := by
      have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w) z :=
        (differentiableAt_const _).div differentiableAt_id hz0
      exact hdiv.sub (differentiableAt_const _)
    exact (h1.const_mul (-Complex.I * (t : ℂ))).cexp.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.closedBall c R, ‖phi4_euclideanFlowSymbol t γ z‖ ≤
      Real.exp (-t * γ) := by
    intro z hz
    have hzre : z.re < 0 := hleft z hz
    have hz0 : z ≠ 0 := hne z hz
    have hinv_re : (1 / z).re ≤ 0 := by
      rw [one_div, Complex.inv_re]
      have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
      exact div_nonpos_of_nonpos_of_nonneg hzre.le hns.le
    have hcomplex : -Complex.I * (t : ℂ) * (Complex.I / z - Complex.I * (γ : ℂ)) =
        (t : ℂ) * (1 / z) - (t : ℂ) * (γ : ℂ) := by
      have hz0c : (z : ℂ) ≠ 0 := hz0
      field_simp
      simp only [Complex.I_sq]
      ring
    have hre : (-Complex.I * (t : ℂ) * (Complex.I / z - Complex.I * (γ : ℂ))).re =
        t * (1 / z).re - t * γ := by
      rw [hcomplex]
      simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [phi4_euclideanFlowSymbol, Complex.norm_exp, hre]
    have h1 : t * (1 / z).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht hinv_re
    exact Real.exp_le_exp.mpr (by linarith)
  exact cauchy_coeff_bound hR hdiff hbound n

/-- **Left-half-plane a-priori complex-shift decay.**  The counterpart of
`phi4_sirk_apriori_complexShift_decay` for discs inside `Re z < 0`: the coefficient
majorant is `exp(-t γ) / R^n`, so the factor `exp(t / (‖c‖ - R))` disappears. -/
theorem phi4_sirk_apriori_leftHalfPlane_decay {m : ℕ} {t γ : ℝ} (ht : 0 ≤ t)
    {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hRr : r < R) (hRc : R < -c.re)
    {X : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)}
    (hX : NumBallLE X c r)
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 4))
    (phiA psiX rX : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hphi : phiA = psiX) (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hrt : ∀ v, rX v = V (rB (V.adjoint v)))
    (hdiffX : psiX - rX = analyticFC
      (fun n => iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ))
      (X - c • (1 : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))))
    (hdiffB : psiB - rB = analyticFC
      (fun n => iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ))
      (compress V X - c • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))))
    (v : hbosonicFock (L2dSpace 4)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * r / (R - r)) * Real.exp (-t * γ) * ‖v‖ := by
  have hR0 : 0 < R := lt_of_le_of_lt hr hRr
  have hD : 0 ≤ Real.exp (-t * γ) := Real.exp_nonneg _
  have hB : NumBallLE (compress V X) c r := numBallLE_compress V hViso hVV hX
  have ha : ∀ n, ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (-t * γ) / R ^ n :=
    fun n => phi4_euclideanFlowSymbol_leftHalfPlane_taylor_bound ht hR0 hRc n
  exact phi4_sirk_numericalBall_error_bound V phiA psiX rX psiB rB hr hD hRr hX hB ha
    hdiffX hdiffB hphi hViso hVadj hrt v

/-- **Compact-window spectral arc lies in a left-half-plane disc.**  On an energy
window `[μ, M]` with `0 < μ ≤ M`, every shift-invert spectral point
`z(E) = (i γ - E)⁻¹` lies in the disc centered at `-A` with radius
`R = A - 1 / (2 A μ²)`, where `A = (M² + γ² + 1) / μ³`.  Since `0 < R < A`, this
disc lies in the left half-plane `Re z < 0`. -/
theorem phi4_spectralPoint_window_disc (γ : ℝ) {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) :
    let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / μ ^ 3
    let R : ℝ := A - 1 / (2 * A * μ ^ 2)
    0 < R ∧ R < A ∧
      ∀ E : ℝ, μ ≤ E → E ≤ M →
        phi4_spectralPoint γ E ∈ Metric.ball (-(A : ℂ)) R := by
  intro A R
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 :=
      by nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hμ 3)
  have hAe : A * μ ^ 3 = M ^ 2 + γ ^ 2 + 1 := by
    dsimp [A]
    field_simp [hμ.ne']
  have hAμ : 1 < A * μ := by
    have h1 : (A * μ) * μ ^ 2 = M ^ 2 + γ ^ 2 + 1 := by
      calc (A * μ) * μ ^ 2 = A * μ ^ 3 := by ring
        _ = M ^ 2 + γ ^ 2 + 1 := hAe
    have h2 : μ ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg γ, h1, h2, hμ]
  have hsq : 1 < 2 * (A * μ) ^ 2 := by nlinarith [hAμ, sq_nonneg (A * μ)]
  have hRpos : 0 < R := by
    dsimp [R]
    rw [sub_pos, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * A * μ ^ 2)]
    nlinarith [hsq]
  have hfracpos : 0 < 1 / (2 * A * μ ^ 2) := by positivity
  refine ⟨hRpos, by dsimp [R]; linarith, ?_⟩
  intro E hEμ hEM
  have hEpos : 0 < E := lt_of_lt_of_le hμ hEμ
  have hden_pos : 0 < E ^ 2 + γ ^ 2 :=
    by nlinarith [sq_nonneg γ, sq_pos_of_pos hEpos]
  have hden_le : E ^ 2 + γ ^ 2 ≤ M ^ 2 + γ ^ 2 := by
    have : E ^ 2 ≤ M ^ 2 := by nlinarith
    linarith
  have hns : Complex.normSq (phi4_spectralPoint γ E + (A : ℂ)) =
      Complex.normSq (phi4_spectralPoint γ E)
        + 2 * A * (phi4_spectralPoint γ E).re + A ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hbound :
      Complex.normSq (phi4_spectralPoint γ E + (A : ℂ)) ≤ A ^ 2 - 1 / μ ^ 2 := by
    rw [hns, Complex.normSq_eq_norm_sq, phi4_spectralPoint_norm_sq,
      phi4_spectralPoint_re]
    have hbig : 2 * A * μ - 1 ≥ (M ^ 2 + γ ^ 2) / μ ^ 2 := by
      have h1 : (2 * A * μ - 1) * μ ^ 2 = 2 * M ^ 2 + 2 * γ ^ 2 + 2 - μ ^ 2 := by
        have : A * μ ^ 3 = M ^ 2 + γ ^ 2 + 1 := hAe
        field_simp [hμ.ne']
        nlinarith [hAe]
      have h2 : μ ^ 2 ≤ M ^ 2 := by nlinarith
      rw [ge_iff_le, div_le_iff₀ (by positivity : (0 : ℝ) < μ ^ 2), h1]
      nlinarith [sq_nonneg γ, h2]
    have hfrac : (1 - 2 * A * E) / (E ^ 2 + γ ^ 2) ≤ -1 / μ ^ 2 := by
      rw [div_le_div_iff₀ hden_pos (by positivity : (0 : ℝ) < μ ^ 2)]
      have hx : (2 * A * E - 1) * μ ^ 2 ≥ M ^ 2 + γ ^ 2 := by
        have h1 : 2 * A * E - 1 ≥ 2 * A * μ - 1 := by nlinarith [hApos]
        have h2 : (2 * A * E - 1) * μ ^ 2 ≥ (2 * A * μ - 1) * μ ^ 2 := by
          gcongr
        have h3 : ((M ^ 2 + γ ^ 2) / μ ^ 2) * μ ^ 2 = M ^ 2 + γ ^ 2 := by
          field_simp [hμ.ne']
        nlinarith [hbig, h2, h3]
      have h4 : E ^ 2 + γ ^ 2 ≤ M ^ 2 + γ ^ 2 := hden_le
      nlinarith [hx, h4]
    have hcomb : 1 / (E ^ 2 + γ ^ 2) + 2 * A * (-E / (E ^ 2 + γ ^ 2)) + A ^ 2 =
        A ^ 2 + (1 - 2 * A * E) / (E ^ 2 + γ ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    rw [hcomb]
    calc A ^ 2 + (1 - 2 * A * E) / (E ^ 2 + γ ^ 2)
        = (1 - 2 * A * E) / (E ^ 2 + γ ^ 2) + A ^ 2 := by ring
      _ ≤ -1 / μ ^ 2 + A ^ 2 := add_le_add_left hfrac (A ^ 2)
      _ = A ^ 2 - 1 / μ ^ 2 := by ring
  have hR2 : A ^ 2 - 1 / μ ^ 2 < R ^ 2 := by
    dsimp [R]
    have hexp : (A - 1 / (2 * A * μ ^ 2)) ^ 2 =
        A ^ 2 - 1 / μ ^ 2 + 1 / (4 * A ^ 2 * μ ^ 4) := by
      field_simp [hApos.ne', hμ.ne']
      ring
    rw [hexp]
    have hpos : 0 < 1 / (4 * A ^ 2 * μ ^ 4) := by positivity
    linarith
  have hnsR : Complex.normSq (phi4_spectralPoint γ E + (A : ℂ)) < R ^ 2 :=
    lt_of_le_of_lt hbound hR2
  have hnorm : ‖phi4_spectralPoint γ E + (A : ℂ)‖ < R := by
    have hsq2 : ‖phi4_spectralPoint γ E + (A : ℂ)‖ ^ 2 < R ^ 2 := by
      rwa [Complex.sq_norm]
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (‖phi4_spectralPoint γ E + (A : ℂ)‖ - R), hRpos, hsq2, h]
  rw [Metric.mem_ball, dist_eq_norm]
  have heq : phi4_spectralPoint γ E - (-(A : ℂ)) =
      phi4_spectralPoint γ E + (A : ℂ) := by
    ring
  rw [heq]
  exact hnorm

/-- **Compact-window left-half-plane Taylor majorant.**  On the compact energy
window `[μ, M]` (`0 < μ ≤ M`), every shift-invert spectral point lies in one disc
in `Re z < 0`, and the Taylor coefficients of the flow symbol at its center satisfy
the left-half-plane bound `exp(-t γ) / R^n` with no shift blow-up. -/
theorem phi4_spectralPoint_window_taylor_bound (γ : ℝ) {t μ M : ℝ} (ht : 0 ≤ t)
    (hμ : 0 < μ) (hμM : μ ≤ M) :
    let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / μ ^ 3
    let R : ℝ := A - 1 / (2 * A * μ ^ 2)
    0 < R ∧ R < A ∧
      (∀ E : ℝ, μ ≤ E → E ≤ M →
        phi4_spectralPoint γ E ∈ Metric.ball (-(A : ℂ)) R) ∧
      (∀ n : ℕ, ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)‖
        ≤ Real.exp (-t * γ) / R ^ n) := by
  intro A R
  obtain ⟨hR, hRA, hcover⟩ := phi4_spectralPoint_window_disc γ hμ hμM
  refine ⟨hR, hRA, hcover, fun n => ?_⟩
  have hRc : R < -(-(A : ℂ)).re := by
    have hAeq : -(-(A : ℂ)).re = A := by simp
    rw [hAeq]
    exact hRA
  exact phi4_euclideanFlowSymbol_leftHalfPlane_taylor_bound ht hR hRc n

/-- **General Taylor remainder bound on a disc.**  If `f` is holomorphic on `ball c R`
and its Taylor coefficients at `c` obey `‖aₙ‖ ≤ M / Rⁿ`, then on the smaller closed
disc `‖z - c‖ ≤ r < R` the `N`-term Taylor remainder is bounded by
`M (r / R)^N / (1 - r / R)`. -/
theorem analytic_taylor_remainder_le {f : ℂ → ℂ} {c : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ f (Metric.ball c R))
    (ha : ∀ n : ℕ, ‖iteratedDeriv n f c / (n.factorial : ℂ)‖ ≤ M / R ^ n) :
    ∀ z : ℂ, ‖z - c‖ ≤ r → ∀ N : ℕ,
      ‖f z - ∑ n ∈ Finset.range N,
        (iteratedDeriv n f c / (n.factorial : ℂ)) * (z - c) ^ n‖ ≤
        M * (r / R) ^ N / (1 - r / R) := by
  intro z hz N
  have hzball : z ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  let a : ℕ → ℂ := fun n => iteratedDeriv n f c / (n.factorial : ℂ)
  let w : ℂ := z - c
  have hsum0 := Complex.hasSum_taylorSeries_on_ball hdiff hzball
  have hsum : HasSum (fun n : ℕ => a n * w ^ n) (f z) := by
    convert hsum0 using 2 with n
    simp only [a, w, smul_eq_mul]
    ring
  have htail_has : HasSum (fun n : ℕ => a (n + N) * w ^ (n + N))
      (f z - ∑ i ∈ Finset.range N, a i * w ^ i) :=
    (hasSum_nat_add_iff' N).mpr hsum
  have hq0 : 0 ≤ r / R := div_nonneg hr0 hR.le
  have hq1 : r / R < 1 := (div_lt_one hR).mpr hrR
  let q : ℝ := r / R
  have hgeom : HasSum (fun n : ℕ => M * q ^ N * q ^ n) (M * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * q ^ N)
  have hbound : ∀ n : ℕ, ‖a (n + N) * w ^ (n + N)‖ ≤ M * q ^ N * q ^ n := by
    intro n
    have h1 : ‖a (n + N)‖ ≤ M / R ^ (n + N) := ha (n + N)
    have h2 : ‖w‖ ^ (n + N) ≤ r ^ (n + N) :=
      pow_le_pow_left₀ (norm_nonneg _) hz (n + N)
    have hRpow : 0 < R ^ (n + N) := pow_pos hR _
    have h3 : ‖a (n + N)‖ * ‖w‖ ^ (n + N) ≤
        (M / R ^ (n + N)) * r ^ (n + N) :=
      mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (div_nonneg hM hRpow.le)
    have h4 : (M / R ^ (n + N)) * r ^ (n + N) =
        M * q ^ N * q ^ n := by
      dsimp [q]
      calc (M / R ^ (n + N)) * r ^ (n + N)
          = M * (r ^ (n + N) / R ^ (n + N)) := by
            field_simp [hR.ne']
        _ = M * (r / R) ^ (n + N) := by rw [← div_pow]
        _ = M * ((r / R) ^ N * (r / R) ^ n) := by rw [pow_add]; ring
        _ = M * (r / R) ^ N * (r / R) ^ n := by ring
    calc ‖a (n + N) * w ^ (n + N)‖
        = ‖a (n + N)‖ * ‖w ^ (n + N)‖ := norm_mul _ _
      _ = ‖a (n + N)‖ * ‖w‖ ^ (n + N) := by rw [norm_pow]
      _ ≤ M * q ^ N * q ^ n := by rw [← h4]; exact h3
  have hnorm_tail : ‖f z - ∑ i ∈ Finset.range N, a i * w ^ i‖ ≤
      M * q ^ N * (1 - q)⁻¹ := by
    have hts := tsum_of_norm_bounded hgeom hbound
    rw [← htail_has.tsum_eq]
    simpa using hts
  calc ‖f z - ∑ n ∈ Finset.range N,
        (iteratedDeriv n f c / (n.factorial : ℂ)) * (z - c) ^ n‖
      = ‖f z - ∑ i ∈ Finset.range N, a i * w ^ i‖ := by rfl
    _ ≤ M * q ^ N * (1 - q)⁻¹ := hnorm_tail
    _ = M * (r / R) ^ N / (1 - r / R) := by
      dsimp [q]
      rw [div_eq_mul_inv]
      ring

private theorem phi4_euclideanFlowSymbol_diff_ball {t γ : ℝ} {c : ℂ} {R : ℝ}
    (hRc : R < -c.re) :
    DifferentiableOn ℂ (phi4_euclideanFlowSymbol t γ) (Metric.ball c R) := by
  intro z hz
  have hzre : z.re < 0 := by
    have hz' : ‖z - c‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsub : (z - c).re ≤ ‖z - c‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hre : z.re ≤ c.re + R := by
      have hzc : (z - c).re = z.re - c.re := Complex.sub_re z c
      linarith
    linarith
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hzre
    simp at hzre
  unfold phi4_euclideanFlowSymbol
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w - Complex.I * (γ : ℂ)) z := by
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w) z :=
      (differentiableAt_const _).div differentiableAt_id hz0
    exact hdiv.sub (differentiableAt_const _)
  exact (h1.const_mul (-Complex.I * (t : ℂ))).cexp.differentiableWithinAt

set_option maxHeartbeats 800000 in
/-- **Uniform inner radius of the compact-window spectral disc.**  For `0 < μ ≤ M`,
all spectral points over `[μ, M]` lie in the closed disc of radius
`R0 = A - 1/(2Aμ²) - 1/(16A³μ⁴)`, strictly inside the Taylor disc radius
`R = A - 1/(2Aμ²)`.  This gives the uniform `r < R` needed for a Taylor remainder. -/
theorem phi4_spectralPoint_window_inner_radius (γ : ℝ) {μ M : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) :
    let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / μ ^ 3
    let R : ℝ := A - 1 / (2 * A * μ ^ 2)
    let R0 : ℝ := A - 1 / (2 * A * μ ^ 2) - 1 / (16 * A ^ 3 * μ ^ 4)
    0 < R0 ∧ R0 < R ∧
      ∀ E : ℝ, μ ≤ E → E ≤ M →
        ‖phi4_spectralPoint γ E + (A : ℂ)‖ ≤ R0 := by
  intro A R R0
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 := by
      nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hμ 3)
  have hAe : A * μ ^ 3 = M ^ 2 + γ ^ 2 + 1 := by
    dsimp [A]
    field_simp [hμ.ne']
  have hAμ : 1 < A * μ := by
    have h1 : (A * μ) * μ ^ 2 = M ^ 2 + γ ^ 2 + 1 := by
      calc (A * μ) * μ ^ 2 = A * μ ^ 3 := by ring
        _ = M ^ 2 + γ ^ 2 + 1 := hAe
    have h2 : μ ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg γ, h1, h2, sq_pos_of_pos hμ]
  have hδpos : 0 < 1 / (16 * A ^ 3 * μ ^ 4) := by positivity
  have hR0pos : 0 < R0 := by
    dsimp [R0, R]
    have hq : 1 / (2 * A * μ ^ 2) < A / 2 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * A * μ ^ 2)
        (by norm_num : (0 : ℝ) < 2)]
      have hsq : 1 < (A * μ) ^ 2 := by nlinarith
      nlinarith [hsq, hApos, sq_pos_of_pos hμ]
    have hδ : 1 / (16 * A ^ 3 * μ ^ 4) < A / 2 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * A ^ 3 * μ ^ 4)
        (by norm_num : (0 : ℝ) < 2)]
      have h4 : 1 < (A * μ) ^ 4 := by
        have hsq : 1 < (A * μ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((A * μ) ^ 2 - 1)]
      nlinarith [h4, hApos, sq_pos_of_pos hμ]
    linarith
  have hR0ltR : R0 < R := by
    dsimp [R0, R]
    linarith [hδpos]
  refine ⟨hR0pos, hR0ltR, fun E hEμ hEM => ?_⟩
  have hEpos : 0 < E := lt_of_lt_of_le hμ hEμ
  have hden_pos : 0 < E ^ 2 + γ ^ 2 :=
    by nlinarith [sq_nonneg γ, sq_pos_of_pos hEpos]
  have hden_le : E ^ 2 + γ ^ 2 ≤ M ^ 2 + γ ^ 2 := by
    have : E ^ 2 ≤ M ^ 2 := by nlinarith
    linarith
  have hns : Complex.normSq (phi4_spectralPoint γ E + (A : ℂ)) =
      Complex.normSq (phi4_spectralPoint γ E)
        + 2 * A * (phi4_spectralPoint γ E).re + A ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hbound :
      Complex.normSq (phi4_spectralPoint γ E + (A : ℂ)) ≤ A ^ 2 - 1 / μ ^ 2 := by
    rw [hns, Complex.normSq_eq_norm_sq, phi4_spectralPoint_norm_sq,
      phi4_spectralPoint_re]
    have hbig : 2 * A * μ - 1 ≥ (M ^ 2 + γ ^ 2) / μ ^ 2 := by
      have h1 : (2 * A * μ - 1) * μ ^ 2 = 2 * M ^ 2 + 2 * γ ^ 2 + 2 - μ ^ 2 := by
        field_simp [hμ.ne']
        nlinarith [hAe]
      have h2 : μ ^ 2 ≤ M ^ 2 := by nlinarith
      rw [ge_iff_le, div_le_iff₀ (by positivity : (0 : ℝ) < μ ^ 2), h1]
      nlinarith [sq_nonneg γ, h2]
    have hfrac : (1 - 2 * A * E) / (E ^ 2 + γ ^ 2) ≤ -1 / μ ^ 2 := by
      rw [div_le_div_iff₀ hden_pos (by positivity : (0 : ℝ) < μ ^ 2)]
      have hx : (2 * A * E - 1) * μ ^ 2 ≥ M ^ 2 + γ ^ 2 := by
        have h1 : 2 * A * E - 1 ≥ 2 * A * μ - 1 := by nlinarith [hApos]
        have h2 : (2 * A * E - 1) * μ ^ 2 ≥ (2 * A * μ - 1) * μ ^ 2 := by gcongr
        have h3 : ((M ^ 2 + γ ^ 2) / μ ^ 2) * μ ^ 2 = M ^ 2 + γ ^ 2 := by
          field_simp [hμ.ne']
        nlinarith [hbig, h2, h3]
      have h4 : E ^ 2 + γ ^ 2 ≤ M ^ 2 + γ ^ 2 := hden_le
      nlinarith [hx, h4]
    have hcomb : 1 / (E ^ 2 + γ ^ 2) + 2 * A * (-E / (E ^ 2 + γ ^ 2)) + A ^ 2 =
        A ^ 2 + (1 - 2 * A * E) / (E ^ 2 + γ ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    rw [hcomb]
    calc A ^ 2 + (1 - 2 * A * E) / (E ^ 2 + γ ^ 2)
        = (1 - 2 * A * E) / (E ^ 2 + γ ^ 2) + A ^ 2 := by ring
      _ ≤ -1 / μ ^ 2 + A ^ 2 := add_le_add_left hfrac (A ^ 2)
      _ = A ^ 2 - 1 / μ ^ 2 := by ring
  have hR0sq : A ^ 2 - 1 / μ ^ 2 ≤ R0 ^ 2 := by
    let δ : ℝ := 1 / (16 * A ^ 3 * μ ^ 4)
    have hR2 : R ^ 2 = A ^ 2 - 1 / μ ^ 2 + 1 / (4 * A ^ 2 * μ ^ 4) := by
      dsimp [R]
      field_simp [hApos.ne', hμ.ne']
      ring
    have hR0eq : R0 = R - δ := by
      dsimp [R0, R, δ]
    have hδR : 0 < δ := by dsimp [δ]; positivity
    have hRA : R < A := by
      dsimp [R]
      have hq : 0 < 1 / (2 * A * μ ^ 2) := by positivity
      linarith
    have h2Rδ : 2 * R * δ ≤ 1 / (8 * A ^ 2 * μ ^ 4) := by
      have h2Aδ : 2 * A * δ = 1 / (8 * A ^ 2 * μ ^ 4) := by
        dsimp [δ]
        field_simp [hApos.ne', hμ.ne']
        ring
      have hle : 2 * R * δ ≤ 2 * A * δ := by nlinarith [hδR, hRA]
      linarith
    have hexpand : (R - δ) ^ 2 = R ^ 2 - 2 * R * δ + δ ^ 2 := by ring
    have hfrac : 1 / (4 * A ^ 2 * μ ^ 4) - 1 / (8 * A ^ 2 * μ ^ 4) =
        1 / (8 * A ^ 2 * μ ^ 4) := by
      field_simp [hApos.ne', hμ.ne']
      ring
    have hfracpos : 0 < 1 / (8 * A ^ 2 * μ ^ 4) := by positivity
    have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    rw [hR0eq, hexpand, hR2]
    linarith [h2Rδ, hfrac, hfracpos, hδsq]
  have hnorm_sq_le : ‖phi4_spectralPoint γ E + (A : ℂ)‖ ^ 2 ≤ R0 ^ 2 := by
    rw [Complex.sq_norm]
    exact le_trans hbound hR0sq
  exact (sq_le_sq₀ (norm_nonneg _) hR0pos.le).mp hnorm_sq_le

set_option maxHeartbeats 800000 in
/-- **Compact-window Taylor remainder bound for `phi4_euclideanFlowSymbol`.**  On the energy
window `[μ, M]` (`0 < μ ≤ M`), the Taylor polynomial of `phi4_euclideanFlowSymbol` at `-A`
approximates the symbol at the spectral point with uniform error at most
`exp(-t γ) (R0/R)^N / (1 - R0/R)`, where `R0 < R` is the uniform inner radius. -/
theorem phi4_spectralPoint_window_taylor_remainder (γ : ℝ) {t μ M : ℝ} (ht : 0 ≤ t)
    (hμ : 0 < μ) (hμM : μ ≤ M) :
    let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / μ ^ 3
    let R : ℝ := A - 1 / (2 * A * μ ^ 2)
    let R0 : ℝ := A - 1 / (2 * A * μ ^ 2) - 1 / (16 * A ^ 3 * μ ^ 4)
    ∀ E : ℝ, μ ≤ E → E ≤ M → ∀ N : ℕ,
      ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) -
        ∑ n ∈ Finset.range N,
          (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
            (phi4_spectralPoint γ E + (A : ℂ)) ^ n‖
        ≤ Real.exp (-t * γ) * (R0 / R) ^ N / (1 - R0 / R) := by
  intro A R R0 E hEμ hEM N
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 := by
      nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hμ 3)
  obtain ⟨hR0pos, hR0ltR, hcover⟩ :=
    phi4_spectralPoint_window_inner_radius γ hμ hμM
  have hRpos : 0 < R := lt_trans hR0pos hR0ltR
  have hRA : R < A := by
    dsimp [R]
    have hq : 0 < 1 / (2 * A * μ ^ 2) := by positivity
    linarith
  have hRc : R < -(-(A : ℂ)).re := by
    have hAeq : -(-(A : ℂ)).re = A := by simp
    rw [hAeq]
    exact hRA
  have hdiff : DifferentiableOn ℂ (phi4_euclideanFlowSymbol t γ) (Metric.ball (-(A : ℂ)) R) :=
    phi4_euclideanFlowSymbol_diff_ball hRc
  have ha : ∀ n : ℕ,
      ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)‖ ≤
        Real.exp (-t * γ) / R ^ n :=
    fun n => phi4_euclideanFlowSymbol_leftHalfPlane_taylor_bound ht hRpos hRc n
  have hz : ‖phi4_spectralPoint γ E - (-(A : ℂ))‖ ≤ R0 := by
    have h := hcover E hEμ hEM
    simpa [A, R0] using h
  have hrem := analytic_taylor_remainder_le hRpos hR0pos.le hR0ltR
    (Real.exp_nonneg (-t * γ)) hdiff ha (phi4_spectralPoint γ E) hz N
  simpa [A, R0] using hrem

set_option maxHeartbeats 800000 in
/-- **Operator-level spectral flow-error split.**  For positive time, nonnegative shift,
and any error level `η > 0`, there is a threshold `M > contGap p` such that for every
Taylor order `N` the full inner spectral measure integral of the squared error between
`phi4_euclideanFlowSymbol` at the spectral point and its `N`-term Taylor polynomial at `-A` is
bounded by the compact-window remainder plus the tail measure estimate, with the
polynomial on the tail controlled by `exp(-tγ) ∑_{n<N} ((A + 1/M)/R)^n`. -/
theorem phi4_spectral_flow_error_split (p : Parameters) (x : L2d 4)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ contGap p < M ∧
      ∀ N : ℕ,
        let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
        let R : ℝ := A - 1 / (2 * A * (contGap p) ^ 2)
        let R0 : ℝ := A - 1 / (2 * A * (contGap p) ^ 2) -
          1 / (16 * A ^ 3 * (contGap p) ^ 4)
        (∫ E in Set.Ici (contGap p),
          ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) -
            ∑ n ∈ Finset.range N,
              (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) /
                (n.factorial : ℂ)) *
                (phi4_spectralPoint γ E + (A : ℂ)) ^ n‖ ^ 2
          ∂(pvmMeasure (innerPvm p) x))
          ≤ ((Real.exp (-t * γ) * (R0 / R) ^ N / (1 - R0 / R)) ^ 2 +
            2 * η ^ 2 +
            2 * (Real.exp (-t * γ) *
              ∑ n ∈ Finset.range N, ((A + 1 / M) / R) ^ n) ^ 2) * ‖x‖ ^ 2 := by
  obtain ⟨M0, hM0⟩ := phi4_spectral_tail_integral_le p x ht hγ hη
  let M : ℝ := max M0 (contGap p + 1)
  have hcgpos : 0 < contGap p := contGap_pos p
  have hMpos : 0 < M := by
    have h : contGap p + 1 ≤ M := le_max_right _ _
    linarith
  have hMcg : contGap p < M := by
    have h : contGap p + 1 ≤ M := le_max_right _ _
    linarith
  have hcgM : contGap p ≤ M := le_of_lt hMcg
  refine ⟨M, hMpos, hMcg, fun N => ?_⟩
  intro A R R0
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 := by
      nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hcgpos 3)
  obtain ⟨hR0pos, hR0ltR, hcover⟩ :=
    phi4_spectralPoint_window_inner_radius γ hcgpos hcgM
  have hRpos : 0 < R := lt_trans hR0pos hR0ltR
  have hRA : R < A := by
    dsimp [R]
    have hq : 0 < 1 / (2 * A * (contGap p) ^ 2) := by positivity
    linarith
  have hR0R_lt : R0 / R < 1 := (div_lt_one hRpos).mpr hR0ltR
  have hR0R_nonneg : 0 ≤ R0 / R := div_nonneg hR0pos.le hRpos.le
  have hden_pos : 0 < 1 - R0 / R := by linarith
  let δ : ℝ := Real.exp (-t * γ) * (R0 / R) ^ N / (1 - R0 / R)
  have hδ_nonneg : 0 ≤ δ := by
    apply div_nonneg
    · exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg hR0R_nonneg N)
    · exact hden_pos.le
  let P : ℝ := Real.exp (-t * γ) *
    ∑ n ∈ Finset.range N, ((A + 1 / M) / R) ^ n
  have hP_nonneg : 0 ≤ P := by
    apply mul_nonneg (Real.exp_nonneg _)
    apply Finset.sum_nonneg
    intro n _
    have hbase : 0 ≤ (A + 1 / M) / R := by
      apply div_nonneg
      · have : 0 < 1 / M := one_div_pos.mpr hMpos
        linarith
      · exact hRpos.le
    exact pow_nonneg hbase n
  let μ := pvmMeasure (innerPvm p) x
  let z : ℝ → ℂ := fun E => phi4_spectralPoint γ E
  let f : ℝ → ℂ := fun E => phi4_euclideanFlowSymbol t γ (z E)
  let poly : ℝ → ℂ := fun E =>
    ∑ n ∈ Finset.range N,
      (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
        (z E + (A : ℂ)) ^ n
  let g : ℝ → ℝ := fun E => ‖f E - poly E‖ ^ 2
  -- window remainder bound
  have hwin := phi4_spectralPoint_window_taylor_remainder γ ht.le hcgpos hcgM
  have hrem : ∀ E, contGap p ≤ E → E ≤ M → ‖f E - poly E‖ ≤ δ := by
    intro E hE1 hE2
    have h := hwin E hE1 hE2 N
    simpa [f, poly, z, A, R, R0, δ] using h
  -- measurability of the spectral arc
  have hz_meas : Measurable z := by
    have h1 : Measurable (fun E : ℝ => Complex.I * (γ : ℂ) - (E : ℂ)) := by fun_prop
    have h2 : Measurable (fun E : ℝ =>
        (Complex.I * (γ : ℂ) - (E : ℂ))⁻¹) := measurable_inv.comp h1
    simpa [z, phi4_spectralPoint, one_div] using h2
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun E : ℝ => Complex.I / z E) := by
      have h2 : Measurable (fun E : ℝ => (z E)⁻¹) := measurable_inv.comp hz_meas
      simpa [div_eq_mul_inv] using measurable_const.mul h2
    have h3 : Measurable (fun E : ℝ =>
        (-Complex.I * (t : ℂ)) * (Complex.I / z E - Complex.I * (γ : ℂ))) :=
      measurable_const.mul (h1.sub measurable_const)
    have h4 : Measurable (fun E : ℝ => Complex.exp
        ((-Complex.I * (t : ℂ)) * (Complex.I / z E - Complex.I * (γ : ℂ)))) :=
      Complex.continuous_exp.measurable.comp h3
    simpa [f, phi4_euclideanFlowSymbol] using h4
  have hpoly_meas : Measurable poly := by
    unfold poly
    apply Finset.measurable_sum
    intro n _
    exact measurable_const.mul ((hz_meas.add_const _).pow_const n)
  have hg_meas : Measurable g := by
    unfold g
    exact ((hf_meas.sub hpoly_meas).norm).pow_const 2
  -- tail bound for the Taylor polynomial
  have hpoly_tail : ∀ E, M ≤ E → ‖poly E‖ ≤ P := by
    intro E hE
    have hEpos : 0 < E := lt_of_lt_of_le hMpos hE
    have hzE : ‖z E‖ ≤ 1 / M := by
      have hsq : ‖z E‖ ^ 2 ≤ 1 / M ^ 2 := by
        rw [show z E = phi4_spectralPoint γ E from rfl, phi4_spectralPoint_norm_sq]
        have h1 : E ^ 2 ≤ E ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg γ]
        have h2 : 1 / (E ^ 2 + γ ^ 2) ≤ 1 / E ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hEpos) h1
        have h3 : 1 / E ^ 2 ≤ 1 / M ^ 2 := by
          apply one_div_le_one_div_of_le (sq_pos_of_pos hMpos)
          nlinarith [hMpos, hEpos, hE]
        exact le_trans h2 h3
      have hsq' : ‖z E‖ ^ 2 ≤ (1 / M) ^ 2 := by
        simpa [div_pow] using hsq
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
    have hzA : ‖z E + (A : ℂ)‖ ≤ A + 1 / M := by
      calc ‖z E + (A : ℂ)‖ ≤ ‖z E‖ + ‖(A : ℂ)‖ := norm_add_le _ _
        _ = ‖z E‖ + A := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
        _ ≤ 1 / M + A := by linarith
        _ = A + 1 / M := by ring
    have hcoeff : ∀ n : ℕ,
        ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)‖ ≤
          Real.exp (-t * γ) / R ^ n := by
      intro n
      have hRc : R < -(-(A : ℂ)).re := by
        have hAeq : -(-(A : ℂ)).re = A := by simp
        rw [hAeq]
        exact hRA
      exact phi4_euclideanFlowSymbol_leftHalfPlane_taylor_bound ht.le hRpos hRc n
    calc ‖poly E‖
        = ‖∑ n ∈ Finset.range N,
            (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
              (z E + (A : ℂ)) ^ n‖ := rfl
      _ ≤ ∑ n ∈ Finset.range N,
            ‖(iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
              (z E + (A : ℂ)) ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N,
            (Real.exp (-t * γ) / R ^ n) * (A + 1 / M) ^ n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, norm_pow]
        apply mul_le_mul (hcoeff n) (pow_le_pow_left₀ (norm_nonneg _) hzA n)
          (pow_nonneg (norm_nonneg _) n)
          (div_nonneg (Real.exp_nonneg _) (pow_nonneg hRpos.le n))
      _ = Real.exp (-t * γ) *
            ∑ n ∈ Finset.range N, ((A + 1 / M) / R) ^ n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [div_pow]
        field_simp [hRpos.ne']
  -- window integrability and bound
  have hg_win_int : IntegrableOn g (Set.Ico (contGap p) M) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) ?_ (δ ^ 2) ?_
    · exact hg_meas.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun E hE => by
        have hle : ‖f E - poly E‖ ≤ δ := hrem E hE.1 (le_of_lt hE.2)
        have hgle : g E ≤ δ ^ 2 := by
          change ‖f E - poly E‖ ^ 2 ≤ δ ^ 2
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        change ‖g E‖ ≤ δ ^ 2
        rw [show ‖g E‖ = g E from Real.norm_of_nonneg (sq_nonneg _)]
        exact hgle
  have hwin_le : ∫ E in Set.Ico (contGap p) M, g E ∂μ ≤ δ ^ 2 * ‖x‖ ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => (δ ^ 2 : ℝ))
        (Set.Ico (contGap p) M) μ :=
      (integrable_const (δ ^ 2 : ℝ)).integrableOn
    have hpoint : ∀ E ∈ Set.Ico (contGap p) M, g E ≤ δ ^ 2 := by
      intro E hE
      have hle : ‖f E - poly E‖ ≤ δ := hrem E hE.1 (le_of_lt hE.2)
      change ‖f E - poly E‖ ^ 2 ≤ δ ^ 2
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmono := setIntegral_mono_on hg_win_int hconst_int measurableSet_Ico hpoint
    have hμ_le : μ.real (Set.Ico (contGap p) M) ≤ ‖x‖ ^ 2 := by
      have hμ_univ : μ.real Set.univ = ‖x‖ ^ 2 := by
        rw [Measure.real_def,
          show μ Set.univ = ENNReal.ofReal (‖x‖ ^ 2) from
            pvmMeasure_univ (P := innerPvm p) (ψ := x)]
        exact ENNReal.toReal_ofReal (sq_nonneg _)
      rw [← hμ_univ]
      exact measureReal_mono (Set.subset_univ _)
    calc ∫ E in Set.Ico (contGap p) M, g E ∂μ
        ≤ ∫ E in Set.Ico (contGap p) M, (δ ^ 2 : ℝ) ∂μ := hmono
      _ = μ.real (Set.Ico (contGap p) M) * δ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ‖x‖ ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
      _ = δ ^ 2 * ‖x‖ ^ 2 := by ring
  -- tail integrability
  have hf_tail_int : IntegrableOn (fun E : ℝ => ‖f E‖ ^ 2) (Set.Ici M) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) ?_
      (Real.exp (-(t * γ)) ^ 2) ?_
    · exact ((hf_meas.norm).pow_const 2).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun E hE => by
        have hE0 : 0 ≤ E := le_trans hMpos.le hE
        have hle := phi4_euclideanFlowSymbol_spectral_tail_le (t := t) (γ := γ) (E := E) ht.le hE0
        change ‖‖f E‖ ^ 2‖ ≤ Real.exp (-(t * γ)) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hpoly2_tail_int : IntegrableOn (fun E : ℝ => ‖poly E‖ ^ 2) (Set.Ici M) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) ?_ (P ^ 2) ?_
    · exact ((hpoly_meas.norm).pow_const 2).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun E hE => by
        have hle := hpoly_tail E hE
        change ‖‖poly E‖ ^ 2‖ ≤ P ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hg_tail_int : IntegrableOn g (Set.Ici M) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) ?_
      ((Real.exp (-(t * γ)) + P) ^ 2) ?_
    · exact hg_meas.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun E hE => by
        have hE0 : 0 ≤ E := le_trans hMpos.le hE
        have hfE := phi4_euclideanFlowSymbol_spectral_tail_le (t := t) (γ := γ) (E := E) ht.le hE0
        have hpE := hpoly_tail E hE
        have hsub : ‖f E - poly E‖ ≤ Real.exp (-(t * γ)) + P := by
          calc ‖f E - poly E‖ ≤ ‖f E‖ + ‖poly E‖ := norm_sub_le _ _
            _ ≤ Real.exp (-(t * γ)) + P := add_le_add hfE hpE
        have hnonneg : 0 ≤ Real.exp (-(t * γ)) + P := by
          linarith [Real.exp_pos (-(t * γ))]
        have hgle : g E ≤ (Real.exp (-(t * γ)) + P) ^ 2 := by
          change ‖f E - poly E‖ ^ 2 ≤ (Real.exp (-(t * γ)) + P) ^ 2
          exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
        change ‖g E‖ ≤ (Real.exp (-(t * γ)) + P) ^ 2
        rw [show ‖g E‖ = g E from Real.norm_of_nonneg (sq_nonneg _)]
        exact hgle
  -- tail estimate
  have hμ_le : μ.real (Set.Ici M) ≤ ‖x‖ ^ 2 := by
    have hμ_univ : μ.real Set.univ = ‖x‖ ^ 2 := by
      rw [Measure.real_def,
        show μ Set.univ = ENNReal.ofReal (‖x‖ ^ 2) from
          pvmMeasure_univ (P := innerPvm p) (ψ := x)]
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    rw [← hμ_univ]
    exact measureReal_mono (Set.subset_univ _)
  have hftail : ∫ E in Set.Ici M, ‖f E‖ ^ 2 ∂μ ≤ η ^ 2 * ‖x‖ ^ 2 := by
    have hMge : M0 ≤ M := le_max_left _ _
    simpa [f, z, μ] using hM0 M hMge
  have hpoly2_ineq : ∫ E in Set.Ici M, ‖poly E‖ ^ 2 ∂μ ≤ P ^ 2 * ‖x‖ ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => (P ^ 2 : ℝ)) (Set.Ici M) μ :=
      (integrable_const (P ^ 2 : ℝ)).integrableOn
    have hpoint : ∀ E ∈ Set.Ici M, ‖poly E‖ ^ 2 ≤ P ^ 2 := by
      intro E hE
      exact pow_le_pow_left₀ (norm_nonneg _) (hpoly_tail E hE) 2
    have hmono := setIntegral_mono_on hpoly2_tail_int hconst_int measurableSet_Ici hpoint
    calc ∫ E in Set.Ici M, ‖poly E‖ ^ 2 ∂μ
        ≤ ∫ E in Set.Ici M, (P ^ 2 : ℝ) ∂μ := hmono
      _ = μ.real (Set.Ici M) * P ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ‖x‖ ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
      _ = P ^ 2 * ‖x‖ ^ 2 := by ring
  have hg_tail_le : ∫ E in Set.Ici M, g E ∂μ ≤ (2 * η ^ 2 + 2 * P ^ 2) * ‖x‖ ^ 2 := by
    have hrhs_int : IntegrableOn (fun E : ℝ => 2 * ‖f E‖ ^ 2 + 2 * ‖poly E‖ ^ 2)
        (Set.Ici M) μ := by
      have h1 : IntegrableOn (fun E : ℝ => 2 * ‖f E‖ ^ 2) (Set.Ici M) μ := by
        simpa [mul_comm] using hf_tail_int.const_mul (2 : ℝ)
      have h2 : IntegrableOn (fun E : ℝ => 2 * ‖poly E‖ ^ 2) (Set.Ici M) μ := by
        simpa [mul_comm] using hpoly2_tail_int.const_mul (2 : ℝ)
      exact h1.add h2
    have hpoint : ∀ E ∈ Set.Ici M,
        g E ≤ 2 * ‖f E‖ ^ 2 + 2 * ‖poly E‖ ^ 2 := by
      intro E _
      have h1 : ‖f E - poly E‖ ≤ ‖f E‖ + ‖poly E‖ := norm_sub_le _ _
      have hsq : ‖f E - poly E‖ ^ 2 ≤ (‖f E‖ + ‖poly E‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcross : (‖f E‖ + ‖poly E‖) ^ 2 ≤
          2 * ‖f E‖ ^ 2 + 2 * ‖poly E‖ ^ 2 := by
        nlinarith [sq_nonneg (‖f E‖ - ‖poly E‖)]
      exact le_trans hsq hcross
    have hmono := setIntegral_mono_on hg_tail_int hrhs_int measurableSet_Ici hpoint
    have hsum_eq : ∫ E in Set.Ici M, (2 * ‖f E‖ ^ 2 + 2 * ‖poly E‖ ^ 2) ∂μ
        = 2 * ∫ E in Set.Ici M, ‖f E‖ ^ 2 ∂μ +
            2 * ∫ E in Set.Ici M, ‖poly E‖ ^ 2 ∂μ := by
      have h1 : IntegrableOn (fun E : ℝ => 2 * ‖f E‖ ^ 2) (Set.Ici M) μ := by
        simpa [mul_comm] using hf_tail_int.const_mul (2 : ℝ)
      have h2 : IntegrableOn (fun E : ℝ => 2 * ‖poly E‖ ^ 2) (Set.Ici M) μ := by
        simpa [mul_comm] using hpoly2_tail_int.const_mul (2 : ℝ)
      rw [integral_add h1 h2]
      simp [integral_const_mul]
    calc ∫ E in Set.Ici M, g E ∂μ
        ≤ ∫ E in Set.Ici M, (2 * ‖f E‖ ^ 2 + 2 * ‖poly E‖ ^ 2) ∂μ := hmono
      _ = 2 * ∫ E in Set.Ici M, ‖f E‖ ^ 2 ∂μ +
            2 * ∫ E in Set.Ici M, ‖poly E‖ ^ 2 ∂μ := hsum_eq
      _ ≤ 2 * (η ^ 2 * ‖x‖ ^ 2) + 2 * (P ^ 2 * ‖x‖ ^ 2) := by
        have h2 := mul_le_mul_of_nonneg_left hftail (by norm_num : (0 : ℝ) ≤ 2)
        have h3 := mul_le_mul_of_nonneg_left hpoly2_ineq (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      _ = (2 * η ^ 2 + 2 * P ^ 2) * ‖x‖ ^ 2 := by ring
  -- combine window and tail
  have hsplit : Set.Ici (contGap p) = Set.Ico (contGap p) M ∪ Set.Ici M := by
    ext E
    constructor
    · intro hE
      by_cases h : E < M
      · exact Or.inl ⟨hE, h⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact le_trans hMcg.le h2
  have hdisj : Disjoint (Set.Ico (contGap p) M) (Set.Ici M) := by
    rw [Set.disjoint_left]
    intro E h1 h2
    exact (not_le_of_gt h1.2) h2
  calc ∫ E in Set.Ici (contGap p), g E ∂μ
      = ∫ E in Set.Ico (contGap p) M, g E ∂μ + ∫ E in Set.Ici M, g E ∂μ := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ici hg_win_int hg_tail_int]
    _ ≤ δ ^ 2 * ‖x‖ ^ 2 + (2 * η ^ 2 + 2 * P ^ 2) * ‖x‖ ^ 2 :=
        add_le_add hwin_le hg_tail_le
    _ = (δ ^ 2 + 2 * η ^ 2 + 2 * P ^ 2) * ‖x‖ ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- **Tail-truncated spectral approximation.**  Replace the Taylor polynomial by zero
the tail `{E ≥ M}`, keeping it only on the compact window `[contGap p, M)`.  Then the
`N`-dependent polynomial blow-up `P` of `phi4_spectral_flow_error_split` disappears and
the integrated squared error is at most `(δ² + η²) ‖x‖²`.  For fixed `M`, the window
term `δ = exp(-t γ) (R0/R)^N / (1 - R0/R)` decays geometrically in the Taylor order `N`. -/
theorem phi4_spectral_flow_error_truncated (p : Parameters) (x : L2d 4)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ contGap p < M ∧
      ∀ N : ℕ,
        let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
        let R : ℝ := A - 1 / (2 * A * (contGap p) ^ 2)
        let R0 : ℝ := A - 1 / (2 * A * (contGap p) ^ 2) -
          1 / (16 * A ^ 3 * (contGap p) ^ 4)
        let δ : ℝ := Real.exp (-t * γ) * (R0 / R) ^ N / (1 - R0 / R)
        (∫ E in Set.Ici (contGap p),
          ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) -
            (Set.Ico (contGap p) M).indicator
              (fun E => ∑ n ∈ Finset.range N,
                (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) /
                  (n.factorial : ℂ)) * (phi4_spectralPoint γ E + (A : ℂ)) ^ n) E‖ ^ 2
          ∂(pvmMeasure (innerPvm p) x))
          ≤ (δ ^ 2 + η ^ 2) * ‖x‖ ^ 2 := by
  obtain ⟨M0, hM0⟩ := phi4_spectral_tail_integral_le p x ht hγ hη
  let M : ℝ := max M0 (contGap p + 1)
  have hcgpos : 0 < contGap p := contGap_pos p
  have hMpos : 0 < M := by
    have h : contGap p + 1 ≤ M := le_max_right _ _
    linarith
  have hMcg : contGap p < M := by
    have h : contGap p + 1 ≤ M := le_max_right _ _
    linarith
  have hcgM : contGap p ≤ M := le_of_lt hMcg
  refine ⟨M, hMpos, hMcg, fun N => ?_⟩
  intro A R R0 δ
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 := by
      nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hcgpos 3)
  obtain ⟨hR0pos, hR0ltR, hcover⟩ :=
    phi4_spectralPoint_window_inner_radius γ hcgpos hcgM
  have hRpos : 0 < R := lt_trans hR0pos hR0ltR
  have hRA : R < A := by
    dsimp [R]
    have hq : 0 < 1 / (2 * A * (contGap p) ^ 2) := by positivity
    linarith
  have hR0R_lt : R0 / R < 1 := (div_lt_one hRpos).mpr hR0ltR
  have hR0R_nonneg : 0 ≤ R0 / R := div_nonneg hR0pos.le hRpos.le
  have hden_pos : 0 < 1 - R0 / R := by linarith
  have hδ_nonneg : 0 ≤ δ := by
    apply div_nonneg
    · exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg hR0R_nonneg N)
    · exact hden_pos.le
  let μ := pvmMeasure (innerPvm p) x
  let z : ℝ → ℂ := fun E => phi4_spectralPoint γ E
  let f : ℝ → ℂ := fun E => phi4_euclideanFlowSymbol t γ (z E)
  let poly : ℝ → ℂ := fun E =>
    ∑ n ∈ Finset.range N,
      (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
        (z E + (A : ℂ)) ^ n
  let ind : ℝ → ℂ := (Set.Ico (contGap p) M).indicator poly
  let g : ℝ → ℝ := fun E => ‖f E - ind E‖ ^ 2
  -- window remainder bound
  have hwin := phi4_spectralPoint_window_taylor_remainder γ ht.le hcgpos hcgM
  have hrem : ∀ E, contGap p ≤ E → E ≤ M → ‖f E - poly E‖ ≤ δ := by
    intro E hE1 hE2
    have h := hwin E hE1 hE2 N
    simpa [f, poly, z, A, R, R0, δ] using h
  -- measurability
  have hz_meas : Measurable z := by
    have h1 : Measurable (fun E : ℝ => Complex.I * (γ : ℂ) - (E : ℂ)) := by fun_prop
    have h2 : Measurable (fun E : ℝ =>
        (Complex.I * (γ : ℂ) - (E : ℂ))⁻¹) := measurable_inv.comp h1
    simpa [z, phi4_spectralPoint, one_div] using h2
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun E : ℝ => Complex.I / z E) := by
      have h2 : Measurable (fun E : ℝ => (z E)⁻¹) := measurable_inv.comp hz_meas
      simpa [div_eq_mul_inv] using measurable_const.mul h2
    have h3 : Measurable (fun E : ℝ =>
        (-Complex.I * (t : ℂ)) * (Complex.I / z E - Complex.I * (γ : ℂ))) :=
      measurable_const.mul (h1.sub measurable_const)
    have h4 : Measurable (fun E : ℝ => Complex.exp
        ((-Complex.I * (t : ℂ)) * (Complex.I / z E - Complex.I * (γ : ℂ)))) :=
      Complex.continuous_exp.measurable.comp h3
    simpa [f, phi4_euclideanFlowSymbol] using h4
  have hpoly_meas : Measurable poly := by
    unfold poly
    apply Finset.measurable_sum
    intro n _
    exact measurable_const.mul ((hz_meas.add_const _).pow_const n)
  have hind_meas : Measurable ind :=
    hpoly_meas.indicator measurableSet_Ico
  have hg_meas : Measurable g := by
    unfold g
    exact ((hf_meas.sub hind_meas).norm).pow_const 2
  -- window piece
  have hg_win_int : IntegrableOn g (Set.Ico (contGap p) M) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) ?_ (δ ^ 2) ?_
    · exact hg_meas.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun E hE => by
        have hind : ind E = poly E := Set.indicator_of_mem hE poly
        have hle : ‖f E - ind E‖ ≤ δ := by
          rw [hind]
          exact hrem E hE.1 (le_of_lt hE.2)
        have hgle : g E ≤ δ ^ 2 := by
          change ‖f E - ind E‖ ^ 2 ≤ δ ^ 2
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        change ‖g E‖ ≤ δ ^ 2
        rw [show ‖g E‖ = g E from Real.norm_of_nonneg (sq_nonneg _)]
        exact hgle
  have hwin_le : ∫ E in Set.Ico (contGap p) M, g E ∂μ ≤ δ ^ 2 * ‖x‖ ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => (δ ^ 2 : ℝ))
        (Set.Ico (contGap p) M) μ :=
      (integrable_const (δ ^ 2 : ℝ)).integrableOn
    have hpoint : ∀ E ∈ Set.Ico (contGap p) M, g E ≤ δ ^ 2 := by
      intro E hE
      have hind : ind E = poly E := Set.indicator_of_mem hE poly
      have hle : ‖f E - ind E‖ ≤ δ := by
        rw [hind]
        exact hrem E hE.1 (le_of_lt hE.2)
      change ‖f E - ind E‖ ^ 2 ≤ δ ^ 2
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmono := setIntegral_mono_on hg_win_int hconst_int measurableSet_Ico hpoint
    have hμ_le : μ.real (Set.Ico (contGap p) M) ≤ ‖x‖ ^ 2 := by
      have hμ_univ : μ.real Set.univ = ‖x‖ ^ 2 := by
        rw [Measure.real_def,
          show μ Set.univ = ENNReal.ofReal (‖x‖ ^ 2) from
            pvmMeasure_univ (P := innerPvm p) (ψ := x)]
        exact ENNReal.toReal_ofReal (sq_nonneg _)
      rw [← hμ_univ]
      exact measureReal_mono (Set.subset_univ _)
    calc ∫ E in Set.Ico (contGap p) M, g E ∂μ
        ≤ ∫ E in Set.Ico (contGap p) M, (δ ^ 2 : ℝ) ∂μ := hmono
      _ = μ.real (Set.Ico (contGap p) M) * δ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ‖x‖ ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
      _ = δ ^ 2 * ‖x‖ ^ 2 := by ring
  -- tail piece
  have hg_tail_int : IntegrableOn g (Set.Ici M) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) ?_
      (Real.exp (-(t * γ)) ^ 2) ?_
    · exact hg_meas.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun E hE => by
        have hE0 : 0 ≤ E := le_trans hMpos.le hE
        have hnotIco : E ∉ Set.Ico (contGap p) M := fun h =>
          (not_le_of_gt h.2) hE
        have hind : ind E = 0 := Set.indicator_of_notMem hnotIco poly
        have hfE := phi4_euclideanFlowSymbol_spectral_tail_le (t := t) (γ := γ) (E := E) ht.le hE0
        have hsub : ‖f E - ind E‖ ≤ Real.exp (-(t * γ)) := by
          rw [hind, sub_zero]
          exact hfE
        have hgle : g E ≤ Real.exp (-(t * γ)) ^ 2 := by
          change ‖f E - ind E‖ ^ 2 ≤ Real.exp (-(t * γ)) ^ 2
          exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
        change ‖g E‖ ≤ Real.exp (-(t * γ)) ^ 2
        rw [show ‖g E‖ = g E from Real.norm_of_nonneg (sq_nonneg _)]
        exact hgle
  have htail_le : ∫ E in Set.Ici M, g E ∂μ ≤ η ^ 2 * ‖x‖ ^ 2 := by
    have hcongr : ∫ E in Set.Ici M, g E ∂μ =
        ∫ E in Set.Ici M, ‖f E‖ ^ 2 ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro E hE
      have hnotIco : E ∉ Set.Ico (contGap p) M := fun h =>
        (not_le_of_gt h.2) hE
      have hind : ind E = 0 := Set.indicator_of_notMem hnotIco poly
      change ‖f E - ind E‖ ^ 2 = ‖f E‖ ^ 2
      rw [hind, sub_zero]
    rw [hcongr]
    have hMge : M0 ≤ M := le_max_left _ _
    simpa [f, z, μ] using hM0 M hMge
  -- combine
  have hsplit : Set.Ici (contGap p) = Set.Ico (contGap p) M ∪ Set.Ici M := by
    ext E
    constructor
    · intro hE
      by_cases h : E < M
      · exact Or.inl ⟨hE, h⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact le_trans hMcg.le h2
  have hdisj : Disjoint (Set.Ico (contGap p) M) (Set.Ici M) := by
    rw [Set.disjoint_left]
    intro E h1 h2
    exact (not_le_of_gt h1.2) h2
  calc ∫ E in Set.Ici (contGap p), g E ∂μ
      = ∫ E in Set.Ico (contGap p) M, g E ∂μ + ∫ E in Set.Ici M, g E ∂μ := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ici hg_win_int hg_tail_int]
    _ ≤ δ ^ 2 * ‖x‖ ^ 2 + η ^ 2 * ‖x‖ ^ 2 := add_le_add hwin_le htail_le
    _ = (δ ^ 2 + η ^ 2) * ‖x‖ ^ 2 := by ring

/-- **Tail-truncated spectral approximation rate.**  For every target error level
`ε > 0` there is a truncation threshold `M > contGap p` and a Taylor order `N` such
that the tail-truncated Taylor polynomial approximates `phi4_euclideanFlowSymbol` on the inner
spectral measure in `L²` to error `ε ‖x‖`.  The polynomial grows with `N` only inside
the compact window; on the tail it is set to zero. -/
theorem phi4_spectral_flow_error_rate (p : Parameters) (x : L2d 4)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ contGap p < M ∧ ∃ N : ℕ,
      let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
      (∫ E in Set.Ici (contGap p),
        ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) -
          (Set.Ico (contGap p) M).indicator
            (fun E => ∑ n ∈ Finset.range N,
              (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) /
                (n.factorial : ℂ)) * (phi4_spectralPoint γ E + (A : ℂ)) ^ n) E‖ ^ 2
        ∂(pvmMeasure (innerPvm p) x))
        ≤ ε ^ 2 * ‖x‖ ^ 2 := by
  have hη : 0 < ε / 2 := by linarith
  obtain ⟨M, hMpos, hMcg, hM⟩ :=
    phi4_spectral_flow_error_truncated p x ht hγ hη
  let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
  let R : ℝ := A - 1 / (2 * A * (contGap p) ^ 2)
  let R0 : ℝ := A - 1 / (2 * A * (contGap p) ^ 2) -
    1 / (16 * A ^ 3 * (contGap p) ^ 4)
  obtain ⟨hR0pos, hR0ltR, -⟩ :=
    phi4_spectralPoint_window_inner_radius γ (contGap_pos p) hMcg.le
  have hRpos : 0 < R := lt_trans hR0pos hR0ltR
  have hR0R_nonneg : 0 ≤ R0 / R := div_nonneg hR0pos.le hRpos.le
  have hR0R_lt : R0 / R < 1 := (div_lt_one hRpos).mpr hR0ltR
  have hR0R_abs : |R0 / R| < 1 := by
    rwa [abs_of_nonneg hR0R_nonneg]
  have hden_pos : 0 < 1 - R0 / R := by linarith
  have hlim : Filter.Tendsto
      (fun N : ℕ => Real.exp (-t * γ) * (R0 / R) ^ N / (1 - R0 / R))
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hR0R_abs
    have h1 := (tendsto_const_nhds (x := Real.exp (-t * γ))).mul hpow
    simpa using h1.div_const (1 - R0 / R)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      Real.exp (-t * γ) * (R0 / R) ^ N / (1 - R0 / R) < ε / 2 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, hMpos, hMcg, ⟨N0, ?_⟩⟩
  have hle := hM N0
  have hδlt : Real.exp (-t * γ) * (R0 / R) ^ N0 / (1 - R0 / R) < ε / 2 :=
    hN0 N0 le_rfl
  have hδ_nonneg : 0 ≤ Real.exp (-t * γ) * (R0 / R) ^ N0 / (1 - R0 / R) :=
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hR0R_nonneg _))
      hden_pos.le
  have hsum : (Real.exp (-t * γ) * (R0 / R) ^ N0 / (1 - R0 / R)) ^ 2 +
      (ε / 2) ^ 2 ≤ ε ^ 2 := by
    have h1 : (Real.exp (-t * γ) * (R0 / R) ^ N0 / (1 - R0 / R)) ^ 2 ≤ (ε / 2) ^ 2 :=
      pow_le_pow_left₀ hδ_nonneg hδlt.le 2
    nlinarith [sq_nonneg ε]
  have hmul := mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖x‖)
  calc ∫ E in Set.Ici (contGap p),
        ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) -
          (Set.Ico (contGap p) M).indicator
            (fun E => ∑ n ∈ Finset.range N0,
              (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) /
                (n.factorial : ℂ)) * (phi4_spectralPoint γ E + (A : ℂ)) ^ n) E‖ ^ 2
        ∂(pvmMeasure (innerPvm p) x)
      ≤ ((Real.exp (-t * γ) * (R0 / R) ^ N0 / (1 - R0 / R)) ^ 2 +
          (ε / 2) ^ 2) * ‖x‖ ^ 2 := by
        simpa [A, R, R0] using hle
    _ ≤ ε ^ 2 * ‖x‖ ^ 2 := hmul

/-- The bounded spectral functional calculus of the inner fibre Hamiltonian on
energy symbols. -/
noncomputable def phi4_innerEnergyCLM (p : Parameters) {f : ℝ → ℂ} (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ E, ‖f E‖ ≤ C) : L2d 4 →L[ℂ] L2d 4 :=
  BookProof.ChapterBorelFunctionalCalculus.borelCalculus (innerCayleyCLM p)
    (innerCayley_isStarNormal p) (hf.comp (measurable_innerEnergy p)) C hC
    (fun z => hb (innerEnergy p z))

/-- **Spectral multiplier norm formula** for the inner fibre Hamiltonian:
`‖f(A) x‖² = ∫ ‖f E‖² dμ_x(E)`. -/
theorem phi4_norm_sq_innerEnergyCLM (p : Parameters) {f : ℝ → ℂ} (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ E, ‖f E‖ ≤ C) (x : L2d 4) :
    ‖phi4_innerEnergyCLM p hf C hC hb x‖ ^ 2 =
      ∫ E, ‖f E‖ ^ 2 ∂(pvmMeasure (innerPvm p) x) := by
  have h := BookProof.ChapterBorelFunctionalCalculus.norm_borelCalculus_apply_sq
    (innerCayleyCLM p) (innerCayley_isStarNormal p)
    (f := fun z => f (innerEnergy p z)) (hf.comp (measurable_innerEnergy p)) hC
    (fun z => hb (innerEnergy p z)) x
  unfold phi4_innerEnergyCLM
  rw [h, pvmMeasure_innerPvm p x, integral_map (measurable_innerEnergy p).aemeasurable
    ((hf.norm.pow_const 2).aestronglyMeasurable)]

/-- Measurability of the shift-invert spectral point `E ↦ (i γ - E)⁻¹`. -/
theorem phi4_spectralPoint_measurable (γ : ℝ) :
    Measurable fun E : ℝ => phi4_spectralPoint γ E := by
  have h1 : Measurable fun E : ℝ => Complex.I * (γ : ℂ) - (E : ℂ) := by fun_prop
  have h2 : Measurable fun E : ℝ => (Complex.I * (γ : ℂ) - (E : ℂ))⁻¹ :=
    measurable_inv.comp h1
  simpa [phi4_spectralPoint, one_div] using h2

/-- Measurability of `E ↦ phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)`. -/
theorem phi4_spectralSymbol_measurable (t γ : ℝ) :
    Measurable fun E : ℝ => phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) := by
  have hz : Measurable fun E : ℝ => phi4_spectralPoint γ E :=
    phi4_spectralPoint_measurable γ
  have h1 : Measurable fun E : ℝ => Complex.I / phi4_spectralPoint γ E := by
    have h2 : Measurable fun E : ℝ => (phi4_spectralPoint γ E)⁻¹ :=
      measurable_inv.comp hz
    simpa [div_eq_mul_inv] using measurable_const.mul h2
  have h3 : Measurable fun E : ℝ =>
      (-Complex.I * (t : ℂ)) *
        (Complex.I / phi4_spectralPoint γ E - Complex.I * (γ : ℂ)) :=
    measurable_const.mul (h1.sub measurable_const)
  have h4 : Measurable fun E : ℝ => Complex.exp
      ((-Complex.I * (t : ℂ)) *
        (Complex.I / phi4_spectralPoint γ E - Complex.I * (γ : ℂ))) :=
    Complex.continuous_exp.measurable.comp h3
  simpa [phi4_euclideanFlowSymbol] using h4

/-- The target spectral symbol: the flow symbol on the physical energy halfline
`E ≥ contGap p`, and zero below the gap. -/
noncomputable def phi4_targetSymbol (p : Parameters) (t γ : ℝ) : ℝ → ℂ :=
  (Set.Ici (contGap p)).indicator
    fun E => phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E)

/-- Measurability of the target spectral symbol. -/
theorem phi4_targetSymbol_measurable (p : Parameters) (t γ : ℝ) :
    Measurable (phi4_targetSymbol p t γ) :=
  (phi4_spectralSymbol_measurable t γ).indicator measurableSet_Ici

/-- Uniform bound by `1` of the target spectral symbol for positive time and
nonnegative shift. -/
theorem phi4_targetSymbol_bound (p : Parameters) {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) :
    ∀ E, ‖phi4_targetSymbol p t γ E‖ ≤ 1 := by
  intro E
  by_cases hE : E ∈ Set.Ici (contGap p)
  · rw [phi4_targetSymbol, Set.indicator_of_mem hE]
    have hE0 : 0 < E := lt_of_lt_of_le (contGap_pos p) hE
    rw [phi4_euclideanFlowSymbol_spectral_tail_norm]
    have hprod : 0 ≤ t * (E + γ) := mul_nonneg ht.le (by linarith)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [phi4_targetSymbol, Set.indicator_of_notMem hE, norm_zero]
    norm_num

/-- The truncated `N`-term Taylor spectral symbol at `-A(M)` on the compact energy
window `[contGap p, M)`, and zero outside that window. -/
noncomputable def phi4_taylorSymbol (p : Parameters) (t γ M : ℝ) (N : ℕ) : ℝ → ℂ :=
  let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
  (Set.Ico (contGap p) M).indicator fun E =>
    ∑ n ∈ Finset.range N,
      (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
        (phi4_spectralPoint γ E + (A : ℂ)) ^ n

/-- Measurability of the truncated Taylor spectral symbol. -/
theorem phi4_taylorSymbol_measurable (p : Parameters) (t γ M : ℝ) (N : ℕ) :
    Measurable (phi4_taylorSymbol p t γ M N) := by
  dsimp only [phi4_taylorSymbol]
  apply Measurable.indicator _ measurableSet_Ico
  apply Finset.measurable_sum
  intro n _
  apply measurable_const.mul
  have hz : Measurable fun E : ℝ => phi4_spectralPoint γ E :=
    phi4_spectralPoint_measurable γ
  exact (hz.add_const _).pow_const n

/-- Uniform bound of the truncated Taylor spectral symbol on `[contGap p, M)`
by the left-half-plane coefficient majorant. -/
theorem phi4_taylorSymbol_bound (p : Parameters) {t γ M : ℝ} (ht : 0 ≤ t)
    (hM : contGap p < M) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E, ‖phi4_taylorSymbol p t γ M N E‖ ≤ C := by
  let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
  let R : ℝ := A - 1 / (2 * A * (contGap p) ^ 2)
  let C : ℝ := Real.exp (-t * γ) *
    ∑ n ∈ Finset.range N, ((A + 1 / contGap p) / R) ^ n
  have hcgpos : 0 < contGap p := contGap_pos p
  have hcgM : contGap p ≤ M := le_of_lt hM
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 := by
      nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hcgpos 3)
  obtain ⟨hRpos, hRA, -⟩ := phi4_spectralPoint_window_disc γ hcgpos hcgM
  have hC0 : 0 ≤ C := by
    apply mul_nonneg (Real.exp_nonneg _)
    apply Finset.sum_nonneg
    intro n _
    apply pow_nonneg
    apply div_nonneg _ hRpos.le
    have h1 : 0 < 1 / contGap p := one_div_pos.mpr hcgpos
    linarith
  refine ⟨C, hC0, fun E => ?_⟩
  by_cases hE : E ∈ Set.Ico (contGap p) M
  · have hEpos : 0 < E := lt_of_lt_of_le hcgpos hE.1
    have hpoly : phi4_taylorSymbol p t γ M N E =
        ∑ n ∈ Finset.range N,
          (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
            (phi4_spectralPoint γ E + (A : ℂ)) ^ n := by
      dsimp only [phi4_taylorSymbol]
      exact Set.indicator_of_mem hE _
    rw [hpoly]
    have hcoeff : ∀ n : ℕ,
        ‖iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)‖ ≤
          Real.exp (-t * γ) / R ^ n := by
      intro n
      have hRc : R < -(-(A : ℂ)).re := by
        have hAeq : -(-(A : ℂ)).re = A := by simp
        rw [hAeq]
        exact hRA
      exact phi4_euclideanFlowSymbol_leftHalfPlane_taylor_bound ht hRpos hRc n
    have hz_bound : ‖phi4_spectralPoint γ E‖ ≤ 1 / contGap p := by
      have hsq : ‖phi4_spectralPoint γ E‖ ^ 2 ≤ (1 / contGap p) ^ 2 := by
        rw [phi4_spectralPoint_norm_sq]
        have h1 : E ^ 2 ≤ E ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg γ]
        have h2 : 1 / (E ^ 2 + γ ^ 2) ≤ 1 / E ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hEpos) h1
        have h3 : 1 / E ^ 2 ≤ 1 / (contGap p) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hcgpos) (by nlinarith [hcgpos, hE.1])
        simpa [div_pow] using le_trans h2 h3
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hzA : ‖phi4_spectralPoint γ E + (A : ℂ)‖ ≤ A + 1 / contGap p := by
      calc ‖phi4_spectralPoint γ E + (A : ℂ)‖
          ≤ ‖phi4_spectralPoint γ E‖ + ‖(A : ℂ)‖ := norm_add_le _ _
        _ = ‖phi4_spectralPoint γ E‖ + A := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
        _ ≤ 1 / contGap p + A := by linarith
        _ = A + 1 / contGap p := by ring
    calc ‖∑ n ∈ Finset.range N,
            (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
              (phi4_spectralPoint γ E + (A : ℂ)) ^ n‖
        ≤ ∑ n ∈ Finset.range N,
            ‖(iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
              (phi4_spectralPoint γ E + (A : ℂ)) ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N,
            (Real.exp (-t * γ) / R ^ n) * (A + 1 / contGap p) ^ n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, norm_pow]
        apply mul_le_mul (hcoeff n) (pow_le_pow_left₀ (norm_nonneg _) hzA n)
          (pow_nonneg (norm_nonneg _) n)
          (div_nonneg (Real.exp_nonneg _) (pow_nonneg hRpos.le n))
      _ = C := by
        dsimp only [C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [div_pow]
        field_simp [hRpos.ne']
  · have hpoly0 : phi4_taylorSymbol p t γ M N E = 0 := by
      dsimp only [phi4_taylorSymbol]
      exact Set.indicator_of_notMem hE _
    rw [hpoly0, norm_zero]
    exact hC0

/-- **Operator-level spectral approximation rate.**  For every vector `x`, positive
time, nonnegative shift, and target error `ε > 0`, there are a truncation
threshold `M > contGap p` and a Taylor order `N` such that the bounded Borel
functional calculus of the inner Hamiltonian sends the tail-truncated Taylor
symbol within distance `ε ‖x‖` of the flow symbol on the physical halfline. -/
theorem phi4_spectral_operator_rate (p : Parameters) (x : L2d 4)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ contGap p < M ∧ ∃ N : ℕ, ∃ (C : ℝ) (hC : 0 ≤ C)
      (hCb : ∀ E, ‖phi4_taylorSymbol p t γ M N E‖ ≤ C),
      ‖phi4_innerEnergyCLM p (phi4_targetSymbol_measurable p t γ) 1 zero_le_one
          (phi4_targetSymbol_bound p ht hγ) x -
        phi4_innerEnergyCLM p (phi4_taylorSymbol_measurable p t γ M N) C hC hCb x‖ ≤
        ε * ‖x‖ := by
  obtain ⟨M, hMpos, hMcg, N, hN⟩ := phi4_spectral_flow_error_rate p x ht hγ hε
  obtain ⟨C, hC, hCb⟩ := phi4_taylorSymbol_bound p ht.le hMcg N
  refine ⟨M, hMpos, hMcg, N, C, hC, hCb, ?_⟩
  let μ := pvmMeasure (innerPvm p) x
  let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / (contGap p) ^ 3
  let err : ℝ → ℂ := fun E =>
    phi4_targetSymbol p t γ E - phi4_taylorSymbol p t γ M N E
  have herr_meas : Measurable err :=
    (phi4_targetSymbol_measurable p t γ).sub
      (phi4_taylorSymbol_measurable p t γ M N)
  have herr_bound : ∀ E, ‖err E‖ ≤ 1 + C := fun E =>
    (norm_sub_le _ _).trans
      (add_le_add (phi4_targetSymbol_bound p ht hγ E) (hCb E))
  have hlin := borelCalculus_sub (innerCayleyCLM p) (innerCayley_isStarNormal p)
    (f := fun z => phi4_targetSymbol p t γ (innerEnergy p z)) (Cf := 1)
    ((phi4_targetSymbol_measurable p t γ).comp (measurable_innerEnergy p))
    zero_le_one
    (fun z => phi4_targetSymbol_bound p ht hγ (innerEnergy p z))
    (g := fun z => phi4_taylorSymbol p t γ M N (innerEnergy p z)) (Cg := C)
    ((phi4_taylorSymbol_measurable p t γ M N).comp (measurable_innerEnergy p))
    hC (fun z => hCb (innerEnergy p z))
  have hnorm_sq : ‖phi4_innerEnergyCLM p herr_meas (1 + C)
      (by linarith) herr_bound x‖ ^ 2 =
      ∫ E, ‖err E‖ ^ 2 ∂ μ :=
    phi4_norm_sq_innerEnergyCLM p herr_meas (1 + C) (by linarith) herr_bound x
  have hcompl : ∀ E, E ∉ Set.Ici (contGap p) → ‖err E‖ ^ 2 = 0 := by
    intro E hE
    have h1 : phi4_targetSymbol p t γ E = 0 := by
      rw [phi4_targetSymbol, Set.indicator_of_notMem hE]
    have h2 : phi4_taylorSymbol p t γ M N E = 0 := by
      have hnot : E ∉ Set.Ico (contGap p) M := fun h => hE h.1
      dsimp only [phi4_taylorSymbol]
      exact Set.indicator_of_notMem hnot _
    have h3 : err E = 0 := by
      dsimp only [err]
      rw [h1, h2, sub_zero]
    rw [h3, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hIci : ∫ E in Set.Ici (contGap p), ‖err E‖ ^ 2 ∂ μ =
      ∫ E in Set.Ici (contGap p),
        ‖phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) -
          (Set.Ico (contGap p) M).indicator
            (fun E => ∑ n ∈ Finset.range N,
              (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) /
                (n.factorial : ℂ)) * (phi4_spectralPoint γ E + (A : ℂ)) ^ n) E‖ ^ 2
          ∂ μ := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro E hE
    have htarget : phi4_targetSymbol p t γ E =
        phi4_euclideanFlowSymbol t γ (phi4_spectralPoint γ E) :=
      Set.indicator_of_mem hE _
    have htaylor : phi4_taylorSymbol p t γ M N E =
        (Set.Ico (contGap p) M).indicator
          (fun E => ∑ n ∈ Finset.range N,
            (iteratedDeriv n (phi4_euclideanFlowSymbol t γ) (-(A : ℂ)) /
              (n.factorial : ℂ)) * (phi4_spectralPoint γ E + (A : ℂ)) ^ n) E := by
      dsimp only [phi4_taylorSymbol]
    dsimp only [err]
    rw [htarget, htaylor]
  have herr_int_le : ∫ E, ‖err E‖ ^ 2 ∂ μ ≤ ε ^ 2 * ‖x‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hIci]
    simpa [A, μ] using hN
  have hsq_le : ‖phi4_innerEnergyCLM p herr_meas (1 + C)
      (by linarith) herr_bound x‖ ^ 2 ≤ ε ^ 2 * ‖x‖ ^ 2 := by
    rw [hnorm_sq]
    exact herr_int_le
  have hdiff : phi4_innerEnergyCLM p (phi4_targetSymbol_measurable p t γ)
      1 zero_le_one (phi4_targetSymbol_bound p ht hγ) x -
      phi4_innerEnergyCLM p (phi4_taylorSymbol_measurable p t γ M N) C hC hCb x =
      phi4_innerEnergyCLM p herr_meas (1 + C) (by linarith) herr_bound x := by
    dsimp only [phi4_innerEnergyCLM]
    simpa using congrArg (fun T : L2d 4 →L[ℂ] L2d 4 => T x) hlin.symm
  have hnorm_le : ‖phi4_innerEnergyCLM p herr_meas (1 + C)
      (by linarith) herr_bound x‖ ≤ ε * ‖x‖ := by
    have hεx : 0 ≤ ε * ‖x‖ := mul_nonneg hε.le (norm_nonneg x)
    have hsq2 : ‖phi4_innerEnergyCLM p herr_meas (1 + C)
        (by linarith) herr_bound x‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
      rw [mul_pow]
      exact hsq_le
    exact (sq_le_sq₀ (norm_nonneg _) hεx).mp hsq2
  rw [hdiff]
  exact hnorm_le


open BookProof.ChapterBorelFunctionalCalculus

theorem phi4_resolventSymbol_measurable (γ : ℝ) :
    Measurable fun E : ℝ => ((E : ℂ) - Complex.I * (γ : ℂ))⁻¹ := by
  have h1 : Measurable fun E : ℝ => (E : ℂ) - Complex.I * (γ : ℂ) :=
    (Complex.continuous_ofReal.sub continuous_const).measurable
  exact measurable_inv.comp h1

theorem phi4_resolventSymbol_bound {γ : ℝ} (hγ : 0 < γ) :
    ∀ E : ℝ, ‖((E : ℂ) - Complex.I * (γ : ℂ))⁻¹‖ ≤ 1 / γ := by
  intro E
  rw [norm_inv]
  have hnorm : γ ≤ ‖(E : ℂ) - Complex.I * (γ : ℂ)‖ := by
    have him := Complex.abs_im_le_norm ((E : ℂ) - Complex.I * (γ : ℂ))
    have him_eq : (((E : ℂ) - Complex.I * (γ : ℂ)).im) = -γ := by
      simp [Complex.sub_im, Complex.mul_im]
    have h1 : |(-γ : ℝ)| ≤ ‖(E : ℂ) - Complex.I * (γ : ℂ)‖ := by
      simpa [him_eq] using him
    rwa [abs_neg, abs_of_pos hγ] at h1
  simpa [one_div] using inv_anti₀ hγ hnorm

theorem phi4_addISymbol_measurable :
    Measurable fun E : ℝ => ((E : ℂ) + Complex.I)⁻¹ := by
  have h1 : Measurable fun E : ℝ => (E : ℂ) + Complex.I :=
    (Complex.continuous_ofReal.add continuous_const).measurable
  exact measurable_inv.comp h1

theorem phi4_addISymbol_bound :
    ∀ E : ℝ, ‖((E : ℂ) + Complex.I)⁻¹‖ ≤ 1 := by
  intro E
  rw [norm_inv]
  have hnorm : 1 ≤ ‖(E : ℂ) + Complex.I‖ := by
    have him := Complex.abs_im_le_norm ((E : ℂ) + Complex.I)
    have him_eq : (((E : ℂ) + Complex.I).im) = 1 := by
      simp [Complex.add_im]
    have h1 : |(1 : ℝ)| ≤ ‖(E : ℂ) + Complex.I‖ := by
      simpa [him_eq] using him
    rwa [abs_one] at h1
  simpa using inv_anti₀ zero_lt_one hnorm

set_option maxHeartbeats 1000000 in
theorem phi4_resolventSymbol_innerEnergyCLM (p : Parameters) {γ : ℝ} (hγ : 0 < γ) :
    phi4_innerEnergyCLM p (phi4_resolventSymbol_measurable γ) (1 / γ)
      (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ) =
      (innerSelfAdjoint p).resCLM γ := by
  let sZ : spectrum ℂ (innerCayleyCLM p) → ℂ := fun z =>
    ((innerEnergy p z : ℂ) - Complex.I * (γ : ℂ))⁻¹
  let baseZ : spectrum ℂ (innerCayleyCLM p) → ℂ := fun z =>
    ((innerEnergy p z : ℂ) + Complex.I)⁻¹
  let c : ℂ := Complex.I * ((1 + γ : ℝ) : ℂ)
  let oneZ : spectrum ℂ (innerCayleyCLM p) → ℂ := fun _ => 1
  let csZ : spectrum ℂ (innerCayleyCLM p) → ℂ := fun z => c * sZ z
  let wZ : spectrum ℂ (innerCayleyCLM p) → ℂ := fun z => oneZ z + csZ z
  let Cw : ℝ := 1 + ‖c‖ * (1 / γ)
  have hs_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace sZ :=
    (phi4_resolventSymbol_measurable γ).comp (measurable_innerEnergy p)
  have hbase_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace baseZ :=
    phi4_addISymbol_measurable.comp (measurable_innerEnergy p)
  have hone_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace oneZ :=
    measurable_const
  have hcs_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace csZ :=
    measurable_const.mul hs_meas
  have hw_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace wZ :=
    hone_meas.add hcs_meas
  have hs_bd : ∀ z, ‖sZ z‖ ≤ 1 / γ := fun z =>
    phi4_resolventSymbol_bound hγ (innerEnergy p z)
  have hbase_bd : ∀ z, ‖baseZ z‖ ≤ 1 := fun z =>
    phi4_addISymbol_bound (innerEnergy p z)
  have hcs_bd : ∀ z, ‖csZ z‖ ≤ ‖c‖ * (1 / γ) := by
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hs_bd z) (norm_nonneg c)
  have hw_bd : ∀ z, ‖wZ z‖ ≤ Cw := by
    intro z
    exact (norm_add_le (oneZ z) (csZ z)).trans
      (add_le_add (by dsimp only [oneZ]; norm_num) (hcs_bd z))
  have hCw0 : 0 ≤ Cw := add_nonneg zero_le_one (mul_nonneg (norm_nonneg c) (by positivity))
  have hmul_point : ∀ z, sZ z = baseZ z * wZ z := by
    intro z
    have hbase_ne : ((innerEnergy p z : ℂ) + Complex.I) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp [Complex.add_im] at him
    have hres_ne : ((innerEnergy p z : ℂ) - Complex.I * (γ : ℂ)) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp [Complex.sub_im, Complex.mul_im] at him
      linarith
    dsimp [sZ, baseZ, wZ, oneZ, csZ, c]
    field_simp [hbase_ne, hres_ne]
    push_cast
    ring
  have hprod_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace
      (fun z => baseZ z * wZ z) := hbase_meas.mul hw_meas
  have hprod_bd : ∀ z, ‖baseZ z * wZ z‖ ≤ 1 * Cw := by
    intro z
    rw [norm_mul]
    exact mul_le_mul (hbase_bd z) (hw_bd z) (norm_nonneg _) zero_le_one
  have hs_eq_prod : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hs_meas (1 / γ) (one_div_nonneg.mpr hγ.le) hs_bd =
      borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        hprod_meas (1 * Cw) (by positivity) hprod_bd := by
    refine (borelCalculus_eq_iff_independent (T := innerCayleyCLM p)
      (hT := innerCayley_isStarNormal p) hs_meas (1 / γ)
      (one_div_nonneg.mpr hγ.le) hs_bd hprod_meas (1 * Cw) (by positivity)
      hprod_bd).mpr ?_
    intro ξ
    exact Filter.Eventually.of_forall fun z => by
      dsimp only [hprod_meas]
      exact hmul_point z
  have hsmul := borelCalculus_smul (innerCayleyCLM p) (innerCayley_isStarNormal p)
    c hs_meas (by positivity) hs_bd
  have hcs_sym : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hcs_meas (‖c‖ * (1 / γ))
      (mul_nonneg (norm_nonneg c) (by positivity)) hcs_bd =
      c • borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        hs_meas (1 / γ) (one_div_nonneg.mpr hγ.le) hs_bd := by
    simpa [hcs_meas, hcs_bd] using hsmul
  have hsum_eq : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hw_meas Cw hCw0 hw_bd =
      borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
          hone_meas 1 zero_le_one (fun z => by dsimp only [oneZ]; norm_num) +
        borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
          hcs_meas (‖c‖ * (1 / γ))
          (mul_nonneg (norm_nonneg c) (by positivity)) hcs_bd := by
    have hadd := borelCalculus_add (innerCayleyCLM p) (innerCayley_isStarNormal p)
      (f := oneZ) (g := csZ) (Cf := 1) (Cg := ‖c‖ * (1 / γ))
      hone_meas zero_le_one
      (fun z => by dsimp only [oneZ]; norm_num) hcs_meas
      (mul_nonneg (norm_nonneg c) (by positivity)) hcs_bd
    simpa [hw_meas, hw_bd, hCw0, Cw, wZ, oneZ, csZ] using hadd
  have hone_eq : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hone_meas 1 zero_le_one (fun z => by dsimp only [oneZ]; norm_num) = 1 := by
    simpa [hone_meas, oneZ] using
      (borelCalculus_one (T := innerCayleyCLM p) (hT := innerCayley_isStarNormal p))
  have hbase_eq : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hbase_meas 1 zero_le_one hbase_bd = (innerSelfAdjoint p).resCLM (-1) := by
    simpa [baseZ] using borelCalculus_inv_energy_add_I (innerSelfAdjoint p)
  have hL_eq_prod : (phi4_innerEnergyCLM p (phi4_resolventSymbol_measurable γ)
      (1 / γ) (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ)) =
      borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        hprod_meas (1 * Cw) (by positivity) hprod_bd := by
    simp only [phi4_innerEnergyCLM]
    exact hs_eq_prod
  have hL_eq_base : (phi4_innerEnergyCLM p (phi4_resolventSymbol_measurable γ)
      (1 / γ) (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ)) =
      (borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
          hbase_meas 1 zero_le_one hbase_bd).comp
        (borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
          hw_meas Cw hCw0 hw_bd) := by
    rw [hL_eq_prod]
    apply ContinuousLinearMap.ext
    intro y
    exact borelCalculus_mul (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hbase_meas hbase_bd zero_le_one hw_meas hw_bd hCw0 hprod_bd y
  have hW_op : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hw_meas Cw hCw0 hw_bd =
      1 + c • borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        hs_meas (1 / γ) (one_div_nonneg.mpr hγ.le) hs_bd := by
    rw [hsum_eq, hone_eq, hcs_sym]
  have hbaseOp : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hbase_meas 1 zero_le_one hbase_bd = (innerSelfAdjoint p).resCLM (-1) := hbase_eq
  apply ContinuousLinearMap.ext
  intro y
  let W : L2d 4 := borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
    hw_meas Cw hCw0 hw_bd y
  have hLy : (phi4_innerEnergyCLM p (phi4_resolventSymbol_measurable γ)
      (1 / γ) (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ)) y =
      (innerSelfAdjoint p).resCLM (-1) W := by
    rw [hL_eq_base]
    simp only [ContinuousLinearMap.comp_apply, hbaseOp, W]
  have hW_apply : W = y + c • ((phi4_innerEnergyCLM p
      (phi4_resolventSymbol_measurable γ) (1 / γ)
      (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ)) y) := by
    dsimp only [W]
    rw [hW_op]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply]
    rfl
  have hLdom : (phi4_innerEnergyCLM p (phi4_resolventSymbol_measurable γ)
      (1 / γ) (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ)) y ∈
      (innerSelfAdjoint p).domain := by
    rw [hLy]
    exact (innerSelfAdjoint p).resCLM_mem (-1) W
  let Ly : L2d 4 := (phi4_innerEnergyCLM p (phi4_resolventSymbol_measurable γ)
      (1 / γ) (one_div_nonneg.mpr hγ.le) (phi4_resolventSymbol_bound hγ)) y
  have hW_apply' : W = y + c • Ly := hW_apply
  have htop : (innerSelfAdjoint p).op ⟨Ly, hLdom⟩ =
      y + c • Ly + (-Complex.I) • Ly := by
    have hres : ⟨Ly, hLdom⟩ = (innerSelfAdjoint p).res (-1) W := by
      apply Subtype.ext
      change Ly = ((innerSelfAdjoint p).res (-1) W : L2d 4)
      rw [show Ly = (innerSelfAdjoint p).resCLM (-1) W from hLy]
      rfl
    rw [hres]
    have hop := (innerSelfAdjoint p).op_res (by norm_num : (-1 : ℝ) ≠ 0) W
    have hresval : (((innerSelfAdjoint p).res (-1) W : (innerSelfAdjoint p).domain) : L2d 4)
        = Ly := by
      have := congrArg (fun x : (innerSelfAdjoint p).domain => (x : L2d 4)) hres
      exact this.symm
    rw [hop, hresval, hW_apply']
    have hcoef : ((((-1 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
      push_cast; ring
    rw [hcoef]
  have htop2 : (innerSelfAdjoint p).op ⟨Ly, hLdom⟩ =
      y + (Complex.I * (γ : ℂ)) • Ly := by
    rw [htop]
    have hc : c = Complex.I * ((1 + γ : ℝ) : ℂ) := rfl
    rw [hc, add_assoc]
    congr 1
    have hsc : (Complex.I * ((1 + γ : ℝ) : ℂ)) • Ly + (-Complex.I) • Ly =
        (Complex.I * (γ : ℂ)) • Ly := by
      rw [← add_smul]
      congr 1
      push_cast
      ring
    exact hsc
  have hshift : (innerSelfAdjoint p).shift γ ⟨Ly, hLdom⟩ = y := by
    rw [UnboundedSelfAdjoint.shift_apply, htop2]
    have hcoef : ((γ : ℂ) * Complex.I) = Complex.I * (γ : ℂ) := by ring
    rw [hcoef, add_sub_cancel_right]
  have hshift2 : (innerSelfAdjoint p).shift γ ((innerSelfAdjoint p).res γ y) = y :=
    (innerSelfAdjoint p).shift_res hγ.ne' y
  have hdom_eq : ⟨Ly, hLdom⟩ = (innerSelfAdjoint p).res γ y :=
    (innerSelfAdjoint p).shift_injective hγ.ne' (by rw [hshift, hshift2])
  have hval : Ly = (innerSelfAdjoint p).resCLM γ y := by
    have := congrArg (fun x : (innerSelfAdjoint p).domain => (x : L2d 4)) hdom_eq
    simpa using this
  exact hval


theorem phi4_spectralPoint_bound {γ : ℝ} (hγ : 0 < γ) :
    ∀ E : ℝ, ‖phi4_spectralPoint γ E‖ ≤ 1 / γ := by
  intro E
  have hEq : phi4_spectralPoint γ E = -((E : ℂ) - Complex.I * (γ : ℂ))⁻¹ := by
    unfold phi4_spectralPoint
    have h : Complex.I * (γ : ℂ) - (E : ℂ) =
        -((E : ℂ) - Complex.I * (γ : ℂ)) := by ring
    rw [one_div, h, inv_neg]
  rw [hEq, norm_neg]
  exact phi4_resolventSymbol_bound hγ E

set_option maxHeartbeats 1000000 in
theorem phi4_spectralPoint_innerEnergyCLM (p : Parameters) {γ : ℝ} (hγ : 0 < γ) :
    phi4_innerEnergyCLM p (phi4_spectralPoint_measurable γ) (1 / γ)
      (one_div_nonneg.mpr hγ.le) (phi4_spectralPoint_bound hγ) =
      - (innerSelfAdjoint p).resCLM γ := by
  let sZ : spectrum ℂ (innerCayleyCLM p) → ℂ := fun z =>
    ((innerEnergy p z : ℂ) - Complex.I * (γ : ℂ))⁻¹
  have hs_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace
      (fun z => phi4_spectralPoint γ (innerEnergy p z)) :=
    (phi4_spectralPoint_measurable γ).comp (measurable_innerEnergy p)
  have hr_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace sZ :=
    (phi4_resolventSymbol_measurable γ).comp (measurable_innerEnergy p)
  have hneg_meas : @Measurable (spectrum ℂ (innerCayleyCLM p)) ℂ
      (BookProof.ChapterSpectralMultiplication.instMeasurableSpaceSpectrum
        (innerCayleyCLM p)) Complex.measurableSpace
      (fun z => (-1 : ℂ) * sZ z) := hr_meas.const_mul (-1)
  have hpoint_bound : ∀ E : ℝ, ‖phi4_spectralPoint γ E‖ ≤ 1 / γ :=
    phi4_spectralPoint_bound hγ
  have hem : ∀ z, phi4_spectralPoint γ (innerEnergy p z) = (-1 : ℂ) * sZ z := by
    intro z
    dsimp only [sZ]
    unfold phi4_spectralPoint
    have h : Complex.I * (γ : ℂ) - (innerEnergy p z : ℂ) =
        -((innerEnergy p z : ℂ) - Complex.I * (γ : ℂ)) := by ring
    rw [one_div, h, inv_neg]
    ring
  have hneg_bd : ∀ z, ‖(-1 : ℂ) * sZ z‖ ≤ 1 / γ := by
    intro z
    rw [norm_mul]
    have h1 : ‖(-1 : ℂ)‖ = 1 := by norm_num
    rw [h1, one_mul]
    exact phi4_resolventSymbol_bound hγ (innerEnergy p z)
  have hL_eq_neg : phi4_innerEnergyCLM p (phi4_spectralPoint_measurable γ)
      (1 / γ) (one_div_nonneg.mpr hγ.le) (phi4_spectralPoint_bound hγ) =
      borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        hneg_meas (1 / γ) (one_div_nonneg.mpr hγ.le) hneg_bd := by
    simp only [phi4_innerEnergyCLM]
    refine (borelCalculus_eq_iff_independent (T := innerCayleyCLM p)
      (hT := innerCayley_isStarNormal p) hs_meas (1 / γ)
      (one_div_nonneg.mpr hγ.le)
      (fun z => hpoint_bound (innerEnergy p z)) hneg_meas (1 / γ)
      (one_div_nonneg.mpr hγ.le) hneg_bd).mpr ?_
    intro ξ
    exact Filter.Eventually.of_forall fun z => hem z
  have hneg_eq_mul : borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
      hneg_meas (1 / γ) (one_div_nonneg.mpr hγ.le) hneg_bd =
      (-1 : ℂ) • borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        hr_meas (1 / γ) (one_div_nonneg.mpr hγ.le)
        (fun z => phi4_resolventSymbol_bound hγ (innerEnergy p z)) := by
    have hsmul := borelCalculus_smul (innerCayleyCLM p) (innerCayley_isStarNormal p)
      (-1 : ℂ) hr_meas (by positivity) (fun z => phi4_resolventSymbol_bound hγ (innerEnergy p z))
    simpa [hneg_meas, hneg_bd] using hsmul
  rw [hL_eq_neg, hneg_eq_mul]
  have hres := phi4_resolventSymbol_innerEnergyCLM p hγ
  simp only [phi4_innerEnergyCLM] at hres
  rw [hres]
  simp

end AprioriSirkDecay

/-! ## X1 unitary flow symbol and true spectral tail -/

section UnitaryFlowSymbol

open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterNumericalRangeCrouzeix
open BookProof.ChapterSirkCrouzeixNumericalRange
open BookProof.ChapterH4
open scoped BookProof.ChapterSpectralMultiplication

/-- The unitary evolution symbol as a function of the complex shift-invert `z`. -/
noncomputable def phi4_flowSymbol (t γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((t * γ : ℂ) + Complex.I * (t : ℂ) / z)

/-- On the shift-invert spectral arc `z(E) = (i γ - E)⁻¹`, the unitary flow
symbol is exactly `exp(-i t E)`. -/
theorem phi4_flowSymbol_spectralPoint (t γ E : ℝ) :
    phi4_flowSymbol t γ (phi4_spectralPoint γ E) =
      Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) := by
  unfold phi4_flowSymbol
  have hdiv : Complex.I * (t : ℂ) / phi4_spectralPoint γ E =
      Complex.I * (t : ℂ) * (1 / phi4_spectralPoint γ E) := by
    rw [div_eq_mul_one_div]
  rw [hdiv, phi4_spectralPoint_inv]
  congr 1
  rw [mul_sub]
  have h1 : Complex.I * (t : ℂ) * (Complex.I * (γ : ℂ)) = -((t : ℂ) * (γ : ℂ)) := by
    rw [show Complex.I * (t : ℂ) * (Complex.I * (γ : ℂ)) =
      (Complex.I * Complex.I) * ((t : ℂ) * (γ : ℂ)) by ring, Complex.I_mul_I]
    ring
  rw [h1]
  ring

/-- The unitary flow symbol has unit norm on the shift-invert spectral arc. -/
theorem phi4_flowSymbol_spectralPoint_norm (t γ E : ℝ) :
    ‖phi4_flowSymbol t γ (phi4_spectralPoint γ E)‖ = 1 := by
  rw [phi4_flowSymbol_spectralPoint]
  have heq : -Complex.I * (t : ℂ) * (E : ℂ) =
      ((-(t * E) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Lower-half-plane bound: for `Im z < 0` and `0 ≤ t`, the unitary flow symbol
is bounded by `exp(t γ)`. -/
theorem phi4_flowSymbol_lowerHalfPlane_bound {t γ : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z.im < 0) :
    ‖phi4_flowSymbol t γ z‖ ≤ Real.exp (t * γ) := by
  unfold phi4_flowSymbol
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0] at hz; simp at hz
  have hre : ((t * γ : ℂ) + Complex.I * (t : ℂ) / z).re =
      t * γ + t * z.im / Complex.normSq z := by
    have hsplit : (t * γ : ℂ) + Complex.I * (t : ℂ) / z =
        (t * γ : ℂ) + Complex.I * ((t : ℂ) * z⁻¹) := by
      rw [div_eq_mul_inv]; ring
    rw [hsplit, Complex.add_re]
    have hcast : (t * γ : ℂ).re = t * γ := by simp
    have hstep1 : (Complex.I * ((t : ℂ) * z⁻¹)).re = -((t : ℂ) * z⁻¹).im := by
      rw [Complex.mul_re]; simp
    have hstep2 : ((t : ℂ) * z⁻¹).im = t * (-z.im / Complex.normSq z) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im]
      ring
    rw [hcast, hstep1, hstep2]
    ring
  rw [hre]
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have h1 : t * z.im / Complex.normSq z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht hz.le) hns.le
  linarith

/-- Imaginary part of the shift-invert spectral point. -/
theorem phi4_spectralPoint_im (γ E : ℝ) :
    (phi4_spectralPoint γ E).im = -γ / (E ^ 2 + γ ^ 2) := by
  unfold phi4_spectralPoint
  rw [one_div, Complex.inv_im, Complex.normSq_apply]
  have hre : (Complex.I * (γ : ℂ) - (E : ℂ)).re = -E := by
    simp [Complex.sub_re, Complex.mul_re]
  have him : (Complex.I * (γ : ℂ) - (E : ℂ)).im = γ := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [hre, him]
  ring

/-- The shift-invert spectral point lies in the lower half-plane for `γ > 0`. -/
theorem phi4_spectralPoint_im_neg {γ : ℝ} (hγ : 0 < γ) (E : ℝ) :
    (phi4_spectralPoint γ E).im < 0 := by
  rw [phi4_spectralPoint_im]
  have hden : 0 < E ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg E, sq_pos_of_pos hγ]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- On the physical spectral arc, the lower-half-plane bound gives
`‖exp(-i t E)‖ ≤ exp(t γ)` for `0 ≤ t`, `0 ≤ γ`. -/
theorem phi4_flowSymbol_spectralPoint_le_exp {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ) (E : ℝ) :
    ‖phi4_flowSymbol t γ (phi4_spectralPoint γ E)‖ ≤ Real.exp (t * γ) := by
  rw [phi4_flowSymbol_spectralPoint_norm]
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonneg ht hγ)

/-- Measurability of `E ↦ phi4_flowSymbol t γ (phi4_spectralPoint γ E)`. -/
theorem phi4_flowSymbol_spectralPoint_measurable (t γ : ℝ) :
    Measurable fun E : ℝ => phi4_flowSymbol t γ (phi4_spectralPoint γ E) := by
  have heq : (fun E : ℝ => phi4_flowSymbol t γ (phi4_spectralPoint γ E)) =
      fun E : ℝ => Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) := by
    funext E; exact phi4_flowSymbol_spectralPoint t γ E
  rw [heq]
  fun_prop

/-- Uniform bound by `1` of the arc-restricted unitary flow symbol. -/
theorem phi4_flowSymbol_spectralPoint_bound (t γ : ℝ) :
    ∀ E : ℝ, ‖phi4_flowSymbol t γ (phi4_spectralPoint γ E)‖ ≤ 1 := by
  intro E; rw [phi4_flowSymbol_spectralPoint_norm]

set_option maxHeartbeats 800000 in
-- reason: the Borel functional calculus comparison needs extra elaboration beats.
/-- The bounded Borel functional calculus of the arc-restricted unitary flow
symbol is exactly the inner Stone flow `innerStoneFlow p t`. -/
theorem phi4_flowSymbol_innerEnergyCLM (p : Parameters) (t γ : ℝ) :
    phi4_innerEnergyCLM p (phi4_flowSymbol_spectralPoint_measurable t γ) 1 zero_le_one
        (phi4_flowSymbol_spectralPoint_bound t γ) =
      innerStoneFlow p t := by
  unfold phi4_innerEnergyCLM
  let f : ↑(spectrum ℂ (innerCayleyCLM p)) → ℂ :=
    fun z => phi4_flowSymbol t γ (phi4_spectralPoint γ (innerEnergy p z))
  let g : ↑(spectrum ℂ (innerCayleyCLM p)) → ℂ :=
    fun z => Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley (innerSelfAdjoint p) z : ℂ))
  have hf_meas : Measurable f :=
    (phi4_flowSymbol_spectralPoint_measurable t γ).comp (measurable_innerEnergy p)
  have hf_bd : ∀ z, ‖f z‖ ≤ 1 := fun z =>
    phi4_flowSymbol_spectralPoint_bound t γ (innerEnergy p z)
  have hg_meas : Measurable g := by
    have h1 : Measurable fun z : ↑(spectrum ℂ (innerCayleyCLM p)) =>
        (energyOfCayley (innerSelfAdjoint p) z : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_energyOfCayley _)
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul h1)
  have hg_bd : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    dsimp only [g]
    have h : -Complex.I * (t : ℂ) * (energyOfCayley (innerSelfAdjoint p) z : ℂ) =
        ((-(t * energyOfCayley (innerSelfAdjoint p) z) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hfun : f = g := by
    funext z
    exact phi4_flowSymbol_spectralPoint t γ (innerEnergy p z)
  change borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
    hf_meas 1 zero_le_one hf_bd = innerStoneFlow p t
  have heq := (borelCalculus_eq_iff_independent (T := innerCayleyCLM p)
    (hT := innerCayley_isStarNormal p) hf_meas 1 zero_le_one hf_bd hg_meas 1 zero_le_one
    hg_bd).mpr (fun _ => Filter.Eventually.of_forall fun z => congrFun hfun z)
  rw [heq]
  exact innerBorelCalculus_exp_eq_innerStoneFlow p t

/-- **True vector spectral-measure tail.**  For any inner vector `x`, the inner
spectral measure of the energy tail `[M, ∞)` tends to `0` as `M → ∞`.  This
replaces the spurious `exp(-t E)` damping tail of the Euclidean symbol. -/
theorem phi4_innerPvm_tail_tendsto_zero (p : Parameters) (x : L2d 4) :
    Tendsto (fun M : ℝ => (pvmMeasure (innerPvm p) x).real (Set.Ici M)) atTop (𝓝 0) := by
  let μ := pvmMeasure (innerPvm p) x
  haveI : IsFiniteMeasure μ := by infer_instance
  have hs : ∀ M : ℝ, NullMeasurableSet (Set.Ici M) μ :=
    fun M => measurableSet_Ici.nullMeasurableSet
  have hm : Antitone (fun M : ℝ => Set.Ici M) :=
    fun a b hab => Set.Ici_subset_Ici.mpr hab
  have hf : ∃ M : ℝ, μ (Set.Ici M) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) hs hm hf
  have hinter : (⋂ M : ℝ, Set.Ici M) = ∅ := by
    ext E
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨E + 1, by linarith⟩
  rw [hinter, measure_empty] at hlim
  have hreal : Tendsto (fun M : ℝ => ENNReal.toReal (μ (Set.Ici M))) atTop (nhds 0) := by
    simpa using (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hlim
  change Tendsto (fun M : ℝ => μ.real (Set.Ici M)) atTop (𝓝 0)
  simpa only [Measure.real_def] using hreal

/-- The energy coordinate `innerEnergy p` agrees with `energyOfCayley`. -/
theorem innerEnergy_eq_energyOfCayley (p : Parameters)
    (z : spectrum ℂ (innerCayleyCLM p)) :
    innerEnergy p z = energyOfCayley (innerSelfAdjoint p) z := rfl

/-- **The power domain `D(H^k)` of the inner Hamiltonian**: the maximal domain of
the unbounded Borel symbol `E ↦ E^k`. -/
noncomputable def innerPowDomain (p : Parameters) (k : ℕ) : Submodule ℂ (L2d 4) :=
  unboundedBorelDom (innerSelfAdjoint p) (fun r : ℝ => (r : ℂ) ^ k)

/-- Measurability of the power symbol `r ↦ (r : ℂ)^k`. -/
theorem measurable_innerPowSymbol (k : ℕ) :
    Measurable fun r : ℝ => (r : ℂ) ^ k := by
  fun_prop

/-- The unbounded Borel calculus of the power symbol, i.e. `H^k x` on `D(H^k)`. -/
noncomputable def innerPowApply (p : Parameters) (k : ℕ) (x : innerPowDomain p k) :
    L2d 4 :=
  unboundedBorelApply (innerSelfAdjoint p) (measurable_innerPowSymbol k) x

/-- **Spectral multiplier norm identity for the inner power domain.**  On `D(H^k)`,
`‖H^k x‖² = ∫ E^{2k} dμ_x(E)`. -/
theorem phi4_innerPowApply_norm_sq (p : Parameters) (k : ℕ)
    (x : innerPowDomain p k) :
    ‖innerPowApply p k x‖ ^ 2 =
      ∫ E : ℝ, ‖((E : ℝ) : ℂ) ^ k‖ ^ 2 ∂(pvmMeasure (innerPvm p) (x : L2d 4)) := by
  let T := innerSelfAdjoint p
  let μspec := spectralMeasure (innerCayleyCLM p) (innerCayley_isStarNormal p) (x : L2d 4)
  have hnorm : ‖innerPowApply p k x‖ ^ 2 =
      ∫ z : spectrum ℂ (innerCayleyCLM p),
        ‖((energyOfCayley T z : ℝ) : ℂ) ^ k‖ ^ 2 ∂μspec := by
    dsimp only [innerPowApply, μspec]
    exact norm_sq_unboundedBorelApply T (measurable_innerPowSymbol k) x
  have hmeas : Measurable fun E : ℝ => ‖((E : ℝ) : ℂ) ^ k‖ ^ 2 := by
    fun_prop
  calc ‖innerPowApply p k x‖ ^ 2
      = ∫ z : spectrum ℂ (innerCayleyCLM p),
          ‖((energyOfCayley T z : ℝ) : ℂ) ^ k‖ ^ 2 ∂μspec := hnorm
    _ = ∫ z : spectrum ℂ (innerCayleyCLM p),
          ‖((innerEnergy p z : ℝ) : ℂ) ^ k‖ ^ 2 ∂μspec := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change ‖((energyOfCayley T z : ℝ) : ℂ) ^ k‖ ^ 2 =
          ‖((innerEnergy p z : ℝ) : ℂ) ^ k‖ ^ 2
        rfl
    _ = ∫ E : ℝ, ‖((E : ℝ) : ℂ) ^ k‖ ^ 2 ∂(pvmMeasure (innerPvm p) (x : L2d 4)) := by
        rw [pvmMeasure_innerPvm p (x : L2d 4)]
        exact (integral_map (measurable_innerEnergy p).aemeasurable
          hmeas.aestronglyMeasurable).symm

/-- **Chebyshev spectral tail bound on `D(H^k)`**: for the inner spectral PVM and
`M > 0`, `μ_x([M, ∞)) ≤ ‖H^k x‖² / M^{2k}`. -/
theorem phi4_innerPvm_chebyshev_tail (p : Parameters) (k : ℕ) {x : L2d 4}
    (hx : x ∈ innerPowDomain p k) {M : ℝ} (hM : 0 < M) :
    (pvmMeasure (innerPvm p) x).real (Set.Ici M) ≤
      ‖innerPowApply p k ⟨x, hx⟩‖ ^ 2 / M ^ (2 * k) := by
  let μ := pvmMeasure (innerPvm p) x
  let g : ℝ → ℝ := fun E => ‖((E : ℝ) : ℂ) ^ k‖ ^ 2
  have hg_meas : Measurable g := by
    dsimp only [g]
    fun_prop
  have hx_int : Integrable (fun z : spectrum ℂ (innerCayleyCLM p) =>
      ‖((energyOfCayley (innerSelfAdjoint p) z : ℝ) : ℂ) ^ k‖ ^ 2)
      (spectralMeasure (innerCayleyCLM p) (innerCayley_isStarNormal p) x) := by
    change x ∈ unboundedBorelDom (innerSelfAdjoint p) (fun r : ℝ => (r : ℂ) ^ k) at hx
    exact hx
  have hint : Integrable g μ := by
    dsimp only [μ, g]
    rw [pvmMeasure_innerPvm p x]
    refine (integrable_map_measure hg_meas.aestronglyMeasurable
      (measurable_innerEnergy p).aemeasurable).2 ?_
    refine hx_int.congr (Filter.Eventually.of_forall fun z => ?_)
    change ‖((energyOfCayley (innerSelfAdjoint p) z : ℝ) : ℂ) ^ k‖ ^ 2 =
      ‖((innerEnergy p z : ℝ) : ℂ) ^ k‖ ^ 2
    simp only [innerEnergy_eq_energyOfCayley]
  have hnorm := phi4_innerPowApply_norm_sq p k ⟨x, hx⟩
  have hmono : ∫ E in Set.Ici M, (M ^ (2 * k) : ℝ) ∂μ ≤
      ∫ E in Set.Ici M, g E ∂μ := by
    refine setIntegral_mono_on (integrable_const _) (hint.restrict) measurableSet_Ici ?_
    intro E hEM
    have hEpos : 0 < E := lt_of_lt_of_le hM hEM
    have hgval : g E = E ^ (2 * k) := by
      dsimp only [g]
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEpos]
      have h2 : 2 * k = k + k := by omega
      rw [h2, pow_add, sq]
    rw [hgval]
    exact pow_le_pow_left₀ hM.le hEM (2 * k)
  have hle_total : ∫ E in Set.Ici M, g E ∂μ ≤ ∫ E, g E ∂μ :=
    setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun E => by dsimp only [g]; positivity)
  have hkey : M ^ (2 * k) * μ.real (Set.Ici M) ≤
      ‖innerPowApply p k ⟨x, hx⟩‖ ^ 2 := by
    calc M ^ (2 * k) * μ.real (Set.Ici M)
        = ∫ E in Set.Ici M, (M ^ (2 * k) : ℝ) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
          ring
      _ ≤ ∫ E in Set.Ici M, g E ∂μ := hmono
      _ ≤ ∫ E, g E ∂μ := hle_total
      _ = ‖innerPowApply p k ⟨x, hx⟩‖ ^ 2 := hnorm.symm
  rw [le_div_iff₀ (pow_pos hM (2 * k))]
  simpa [mul_comm] using hkey

/-! ### X1 multi-shift Hashimoto–SIRK rational family and Crouzeix compression -/

/-- The φ⁴ Hashimoto resolvent at shift `γ`: `X_γ = (i γ - H)⁻¹ = -(H - i γ)⁻¹`. -/
noncomputable def phi4_hashimotoResolvent (p : Parameters) (γ : ℝ) :
    L2d 4 →L[ℂ] L2d 4 :=
  -((innerSelfAdjoint p).resCLM γ)

/-- Each Hashimoto resolvent is the complex shift-invert at `i γ`. -/
theorem phi4_hashimotoResolvent_isShiftInvertC (p : Parameters) {γ : ℝ} (hγ : γ ≠ 0) :
    IsShiftInvertC (innerSelfAdjoint p).op (((γ : ℝ) : ℂ) * Complex.I)
      (phi4_hashimotoResolvent p γ) :=
  isShiftInvertC_neg_resCLM_shift (innerSelfAdjoint p) hγ

/-- The sharp Crouzeix disc of the Hashimoto resolvent at a positive shift. -/
theorem phi4_hashimotoResolvent_numBallLE (p : Parameters) {γ : ℝ} (hγ : 0 < γ) :
    NumBallLE (phi4_hashimotoResolvent p γ)
      (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) :=
  numBallLE_shiftInvertC hγ (innerSelfAdjoint p).symmetric
    (phi4_hashimotoResolvent_isShiftInvertC p hγ.ne')

/-- The Borel calculus of the shift-invert spectral point equals the Hashimoto
resolvent `X_γ`. -/
theorem phi4_hashimotoResolvent_eq_spectralPointCLM (p : Parameters) {γ : ℝ}
    (hγ : 0 < γ) :
    phi4_innerEnergyCLM p (phi4_spectralPoint_measurable γ) (1 / γ)
        (one_div_nonneg.mpr hγ.le) (phi4_spectralPoint_bound hγ) =
      phi4_hashimotoResolvent p γ :=
  phi4_spectralPoint_innerEnergyCLM p hγ

/-- Multi-shift Hashimoto–SIRK resolvent family `X_j = (i γ_j - H)⁻¹`. -/
noncomputable def phi4_multiShiftResolvent (p : Parameters) (γ : ℕ → ℝ) (j : ℕ) :
    L2d 4 →L[ℂ] L2d 4 :=
  phi4_hashimotoResolvent p (γ j)

/-- First resolvent identity for two shifts of the φ⁴ Hashimoto family. -/
theorem phi4_multiShift_resolvent_identity (p : Parameters) (γ : ℕ → ℝ)
    (hγ : ∀ j, γ j ≠ 0) (j k : ℕ) (u : L2d 4) :
    phi4_multiShiftResolvent p γ j u - phi4_multiShiftResolvent p γ k u =
      (((γ k : ℝ) : ℂ) * Complex.I - ((γ j : ℝ) : ℂ) * Complex.I) •
        phi4_multiShiftResolvent p γ j (phi4_multiShiftResolvent p γ k u) :=
  shiftInvertC_resolvent_identity
    (phi4_hashimotoResolvent_isShiftInvertC p (hγ j))
    (phi4_hashimotoResolvent_isShiftInvertC p (hγ k)) u

/-- Resolvents at different shifts commute. -/
theorem phi4_multiShift_commute (p : Parameters) (γ : ℕ → ℝ)
    (hγ : ∀ j, γ j ≠ 0) (j k : ℕ) :
    phi4_multiShiftResolvent p γ j ∘L phi4_multiShiftResolvent p γ k =
      phi4_multiShiftResolvent p γ k ∘L phi4_multiShiftResolvent p γ j :=
  shiftInvertC_commute
    (phi4_hashimotoResolvent_isShiftInvertC p (hγ j))
    (phi4_hashimotoResolvent_isShiftInvertC p (hγ k))

/-- **Multi-shift rational Krylov denominator identity** for the φ⁴ Hashimoto
resolvents: the rational Krylov subspace built from many shifts is a space of
rational functions of the last resolvent. -/
theorem phi4_multiShift_sirkDen_rkVec (p : Parameters) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ≠ 0) (v : L2d 4) (m k : ℕ) :
    sirkDen (phi4_multiShiftResolvent p γ m)
      (fun i => ((γ m : ℝ) : ℂ) * Complex.I - ((γ i : ℝ) : ℂ) * Complex.I) k
      (rkVec (phi4_multiShiftResolvent p γ) v k) =
    ((phi4_multiShiftResolvent p γ m) ^ k) v := by
  have h := sirkDen_rkVec m (fun j =>
    phi4_hashimotoResolvent_isShiftInvertC p (hγ j)) v k
  simpa [phi4_multiShiftResolvent] using h

/-- The multi-shift rational Krylov projection onto `rkSpan`. -/
noncomputable def phi4_multiShiftProjection (p : Parameters) (γ : ℕ → ℝ)
    (v : L2d 4) (m : ℕ) : L2d 4 →L[ℂ] L2d 4 :=
  (rkSpan (phi4_multiShiftResolvent p γ) v m).starProjection

/-- The multi-shift rational Krylov compression of the `j`-th resolvent. -/
noncomputable def phi4_multiShiftCompression (p : Parameters) (γ : ℕ → ℝ)
    (v : L2d 4) (m j : ℕ) : L2d 4 →L[ℂ] L2d 4 :=
  rkCompression (phi4_multiShiftResolvent p γ j) (phi4_multiShiftResolvent p γ) v m

/-- **Crouzeix compressed SIRK error bound for the φ⁴ Hashimoto resolvent.**
The compressed operator inherits the sharp numerical-range disc automatically from
`numBallLE_compress`, so the bound has no remaining Crouzeix hypothesis. -/
theorem phi4_multiShift_crouzeix_compressed_bound (p : Parameters) {γ : ℝ} (hγ : 0 < γ)
    {m : ℕ} (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d 4)
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (phiA psiX rX : L2d 4 →L[ℂ] L2d 4)
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {R D : ℝ} {a : ℕ → ℂ} (hD : 0 ≤ D) (hRr : 1 / (2 * γ) < R)
    (ha : ∀ n, ‖a n‖ ≤ D / R ^ n)
    (hdiffX : psiX - rX = analyticFC a
      (phi4_hashimotoResolvent p γ -
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) • (1 : L2d 4 →L[ℂ] L2d 4)))
    (hdiffB : psiB - rB = analyticFC a
      (compress V (phi4_hashimotoResolvent p γ) -
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) •
          (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))))
    (hphi : phiA = psiX)
    (hVadj : ∀ v : L2d 4, ‖V.adjoint v‖ ≤ ‖v‖)
    (hrt : ∀ v : L2d 4, rX v = V (rB (V.adjoint v)))
    (v : L2d 4) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * (1 / (2 * γ)) / (R - 1 / (2 * γ))) * D * ‖v‖ := by
  have hX : NumBallLE (phi4_hashimotoResolvent p γ)
      (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) :=
    phi4_hashimotoResolvent_numBallLE p hγ
  have hB := numBallLE_compress V hViso hVV hX
  exact sirk_error_bound_numericalBall V phiA psiX rX psiB rB
    (by positivity) hD hRr hX hB ha hdiffX hdiffB hphi hViso hVadj hrt v

/-- The degree-`< N` Taylor polynomial of the unitary φ⁴ flow symbol at `-A`,
evaluated at the shift-invert spectral point `z(E) = (iγ - E)⁻¹`. -/
noncomputable def phi4_unitaryTaylorSymbol (t γ A : ℝ) (N : ℕ) (E : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (iteratedDeriv n (phi4_flowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
      (phi4_spectralPoint γ E + (A : ℂ)) ^ n

/-- The truncated Taylor polynomial assembled as an explicit polynomial in the
Hashimoto shift-invert resolvent `X_γ = (iγ - H)⁻¹`. -/
noncomputable def phi4_hashimotoTaylorOperator (p : Parameters) (t γ A : ℝ) (N : ℕ) :
    L2d 4 →L[ℂ] L2d 4 :=
  ∑ n ∈ Finset.range N,
    (iteratedDeriv n (phi4_flowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) •
      (((A : ℂ) • (1 : L2d 4 →L[ℂ] L2d 4) + phi4_hashimotoResolvent p γ) ^ n)

end UnitaryFlowSymbol

/-! ## V2 vector-specific cutoff rate -/

section WindowCutoffRate

open BookProof.BrstUnboundedLeakage BookProof.BrstLeakage

set_option maxHeartbeats 800000 in
-- reason: instantiating the Duhamel vector tail and the continuous residual integrand
-- needs extra elaboration beats.
theorem phi4_window_cutoff_rate_of_moment_bound
    (p : Parameters) (V : Submodule ℂ (L2d 4)) [FiniteDimensional ℂ V]
    (hV : V ≤ (innerSelfAdjoint p).domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ V)
    {C K M : ℝ} {k : ℕ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 2 < C)
    (hres : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(1 - projOp V) ((innerSelfAdjoint p).op
        ⟨BookProof.BrstLeakage.flow (truncGen (innerSelfAdjoint p) V hV) s x,
          flow_truncGen_mem_domain (innerSelfAdjoint p) V hV s hx⟩)‖ ≤
        K * (C + 4) ^ 2 * (M / (C - 2) ^ k)) :
    ‖BookProof.BrstLeakage.flow (truncGen (innerSelfAdjoint p) V hV) t x -
        innerStoneFlow p t x‖ ≤
      K * (C + 4) ^ 2 * (M / (C - 2) ^ k) * t := by
  set T := innerSelfAdjoint p
  set B := truncGen T V hV
  let w : ℝ → L2d 4 := fun s => BookProof.BrstLeakage.flow B s x
  let R : ℝ → ℝ := fun s => ‖(1 - projOp V) (T.op ⟨w s,
    flow_truncGen_mem_domain T V hV s hx⟩)‖
  have htail := phi4_window_duhamel_vector_tail p V hV ht hx
  refine htail.trans ?_
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_flow B x s).continuousAt
  have hR_eq : ∀ s, R s = ‖(1 - projOp V) (opProj T V hV (w s))‖ := by
    intro s
    have hmem : w s ∈ V := flow_truncGen_mem T V hV s hx
    have hop : T.op ⟨w s, flow_truncGen_mem_domain T V hV s hx⟩ =
        opProj T V hV (w s) := (opProj_apply_of_mem T V hV hmem).symm
    simp only [R, hop]
  have hR_cont : ContinuousOn R (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun s => ‖(1 - projOp V) (opProj T V hV (w s))‖) :=
      ((1 - projOp V).continuous.comp ((opProj T V hV).continuous.comp hw_cont)).norm
    exact hc.continuousOn.congr (fun s _ => hR_eq s)
  have hconst_nonneg : 0 ≤ K * (C + 4) ^ 2 * (M / (C - 2) ^ k) := by
    have hCpos : 0 < C - 2 := by linarith
    have hpowpos : 0 < (C - 2) ^ k := pow_pos hCpos k
    have hdiv : 0 ≤ M / (C - 2) ^ k := div_nonneg hM hpowpos.le
    positivity
  have hint : ∫ s in (0 : ℝ)..t, R s ≤
      ∫ _s in (0 : ℝ)..t, K * (C + 4) ^ 2 * (M / (C - 2) ^ k) := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ ?_
    · exact hR_cont.intervalIntegrable
    · exact intervalIntegrable_const
    · intro s hs
      simpa [R, w, B, T] using hres s hs
  have hconst_int : ∫ _s in (0 : ℝ)..t, K * (C + 4) ^ 2 * (M / (C - 2) ^ k) =
      K * (C + 4) ^ 2 * (M / (C - 2) ^ k) * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rwa [hconst_int] at hint


end WindowCutoffRate

/-! ## V2 number-moment cutoff rate and Hermite Chebyshev passage -/

section NumberMomentCutoffRate

open BookProof.BrstUnboundedLeakage BookProof.BrstLeakage BookProof.HermiteLadder
open BookProof.QuadFockEsa BookProof.YangMillsHermite
open BookProof.DegSchrodinger BookProof.QgHermiteFriedrichs
open scoped ENNReal

noncomputable def phi4PolyHam (p : Parameters) :
    MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • hamPolyL
    (Finset.univ.image (momContModel p).momentum)
    (∑ j : Fin 4, (momContModel p).form j * (momContModel p).form j)

set_option maxHeartbeats 800000 in
-- reason: expanding the polynomial action of the continuous-momentum Hamiltonian.
lemma phi4PolyHam_apply (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    phi4PolyHam p q =
      ((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p).momentum i)
        (momOp ((momContModel p).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q)) := by
  simp only [phi4PolyHam, LinearMap.smul_apply, hamPolyL_apply, kinPolyS,
    smul_add, momOp_momOp_d]
  congr 1
  · have himg : Finset.univ.image (momContModel p).momentum = ({0} : Finset (Fin 4)) := by
      ext i
      simp [momContModel]
    rw [himg, Fin.sum_univ_one]
    simp [momContModel]
  · simp [Finset.sum_mul, mul_assoc]

lemma phi4PolyHam_ladderOrd (p : Parameters) :
    ∃ n, LadderOrd (phi4PolyHam p) n := by
  obtain ⟨n, hn⟩ := exists_ladderOrd_hamPolyL
    (Finset.univ.image (momContModel p).momentum)
    (∑ j : Fin 4, (momContModel p).form j * (momContModel p).form j)
  exact ⟨n, hn.smul _⟩

noncomputable def phi4LadderOrder (p : Parameters) : ℕ :=
  Classical.choose (phi4PolyHam_ladderOrd p)

lemma phi4LadderOrder_spec (p : Parameters) :
    LadderOrd (phi4PolyHam p) (phi4LadderOrder p) :=
  Classical.choose_spec (phi4PolyHam_ladderOrd p)

noncomputable def phi4LadderConst (p : Parameters) (m : ℕ) : ℝ :=
  (Classical.choose (phi4LadderOrder_spec p m)).toReal

lemma phi4LadderConst_nonneg (p : Parameters) (m : ℕ) :
    0 ≤ phi4LadderConst p m := ENNReal.toReal_nonneg

lemma hn_phi4PolyHam_le (p : Parameters) (m : ℕ) (q : MvPolynomial (Fin 4) ℂ) :
    hn m (pgLp (phi4PolyHam p q)) ≤
      ENNReal.ofReal (phi4LadderConst p m) *
        hn (m + phi4LadderOrder p) (pgLp q) := by
  have hspec := Classical.choose_spec (phi4LadderOrder_spec p m)
  have hne := hspec.1
  have hle := hspec.2 q
  have hof : ENNReal.ofReal (phi4LadderConst p m) =
      Classical.choose (phi4LadderOrder_spec p m) := by
    rw [phi4LadderConst, ENNReal.ofReal_toReal hne]
  rwa [hof]

lemma phi4PolyHam_agree (p : Parameters) (q : MvPolynomial (Fin 4) ℂ)
    (hq : pgLp q ∈ (innerSelfAdjoint p).domain) :
    (innerSelfAdjoint p).op ⟨pgLp q, hq⟩ = pgLp (phi4PolyHam p q) := by
  have hcore : pgLp q ∈ polyGaussCore (d := 4) := pgLp_mem_core q
  obtain ⟨hdom, hval⟩ := (innerStoneFlow_isSelfAdjointExtension p).1 ⟨pgLp q, hcore⟩
  have hsub : (⟨pgLp q, hq⟩ : (innerSelfAdjoint p).domain) = ⟨pgLp q, hdom⟩ :=
    Subtype.ext rfl
  rw [hsub, hval, Model.innerHam_pgLp]
  congr 1
  exact (phi4PolyHam_apply p q).symm

set_option maxHeartbeats 800000 in
-- reason: rewriting the compressed generator through the polynomial representation.
/-- The compressed window generator increases the Hermite number moment by one ladder
step, with the same constant as the full polynomial Hamiltonian. -/
lemma hn_truncGen_le_ladder (p : Parameters) (C m : ℕ) {w : L2d 4}
    (hw : w ∈ polyWindow 4 C) :
    hn m (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C) w) ≤
      ENNReal.ofReal (phi4LadderConst p m) *
        hn (m + phi4LadderOrder p) w := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  have hwV : w ∈ V := hw
  have hop : BookProof.BrstUnboundedLeakage.opProj T V hV w =
      T.op ⟨w, hV hwV⟩ :=
    BookProof.BrstUnboundedLeakage.opProj_apply_of_mem T V hV hwV
  have htrunc : BookProof.BrstUnboundedLeakage.truncGen T V hV w =
      projOp V (T.op ⟨w, hV hwV⟩) := by
    simp only [BookProof.BrstUnboundedLeakage.truncGen,
      ContinuousLinearMap.comp_apply]
    rw [hop]
  have hvcore : w ∈ polyGaussCore (d := 4) := polyWindow_le_core C hw
  let q : MvPolynomial (Fin 4) ℂ :=
    (coreRepPoly (d := 4)).equiv.symm ⟨w, hvcore⟩
  have hqval : w = pgLp q := (coreRepPoly (d := 4)).coe_symm ⟨w, hvcore⟩
  have hTw : T.op ⟨w, hV hwV⟩ = pgLp (phi4PolyHam p q) := by
    have hdom : pgLp q ∈ T.domain := by rw [← hqval]; exact hV hwV
    have hsub : (⟨w, hV hwV⟩ : T.domain) = ⟨pgLp q, hdom⟩ := by
      apply Subtype.ext
      exact hqval
    rw [hsub]
    exact phi4PolyHam_agree p q hdom
  rw [htrunc, hTw]
  calc hn m (projOp V (pgLp (phi4PolyHam p q)))
      ≤ hn m (pgLp (phi4PolyHam p q)) :=
        hn_projOp_polyWindow_le (d := 4) (by norm_num) m C _
    _ ≤ ENNReal.ofReal (phi4LadderConst p m) *
        hn (m + phi4LadderOrder p) (pgLp q) := hn_phi4PolyHam_le p m q
    _ = ENNReal.ofReal (phi4LadderConst p m) *
        hn (m + phi4LadderOrder p) w := by rw [← hqval]

private lemma truncGen_pow_mem (p : Parameters) (C : ℕ) {x : L2d 4}
    (hx : x ∈ polyWindow 4 C) (n : ℕ) :
    ((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C)) ^ n) x ∈ polyWindow 4 C := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  let hV : V ≤ T.domain := polyWindow_le_domain p C
  let A : L2d 4 →L[ℂ] L2d 4 := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hA_mem : ∀ y : L2d 4, A y ∈ V := by
    intro y
    change projOp V (BookProof.BrstUnboundedLeakage.opProj T V hV y) ∈ V
    exact projOp_apply_mem V _
  have hstep : ∀ n : ℕ, ((A ^ (n + 1)) x) = A ((A ^ n) x) := by
    intro n
    simp [pow_succ']
  have h := hA_mem ((A ^ n) x)
  have hgoal : ((A ^ n) x) ∈ V := by
    induction n with
    | zero => simpa [A] using hx
    | succ n ih =>
        rw [hstep n]
        exact hA_mem _
  simpa [A, T, V, hV] using hgoal

set_option maxHeartbeats 1000000 in
-- reason: iterating the one-step ladder estimate over generator powers.
/-- The `n`-th power of the compressed window generator obeys a `C`-uniform Hermite
moment bound: only the initial moment at the shifted index and the ladder constants
appear. -/
lemma hn_truncGen_pow_le (p : Parameters) (C m n : ℕ) {x : L2d 4}
    (hx : x ∈ polyWindow 4 C) :
    hn m (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C)) ^ n) x) ≤
      (∏ j ∈ Finset.range n,
        ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
        hn (m + n * phi4LadderOrder p) x := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  let hV : V ≤ T.domain := polyWindow_le_domain p C
  let A : L2d 4 →L[ℂ] L2d 4 := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hstep : ∀ n : ℕ, ((A ^ (n + 1)) x) = A ((A ^ n) x) := by
    intro n
    simp [pow_succ']
  have hmain : ∀ n m, hn m ((A ^ n) x) ≤
      (∏ j ∈ Finset.range n,
        ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
        hn (m + n * phi4LadderOrder p) x := by
    intro n
    induction n with
    | zero =>
        intro m
        simp
    | succ n ih =>
        intro m
        have hmem : (A ^ n) x ∈ V := by
          simpa [A, T, V, hV] using truncGen_pow_mem (p := p) (C := C) (x := x) hx n
        have h1 : hn m (A ((A ^ n) x)) ≤
            ENNReal.ofReal (phi4LadderConst p m) *
              hn (m + phi4LadderOrder p) ((A ^ n) x) :=
          hn_truncGen_le_ladder p C m hmem
        have h2 := ih (m + phi4LadderOrder p)
        have hprod : ENNReal.ofReal (phi4LadderConst p m) *
            (∏ j ∈ Finset.range n,
              ENNReal.ofReal (phi4LadderConst p (m + phi4LadderOrder p +
                j * phi4LadderOrder p))) =
            ∏ j ∈ Finset.range (n + 1),
              ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p)) := by
          rw [Finset.prod_range_succ']
          have h0 : ENNReal.ofReal (phi4LadderConst p (m + 0 * phi4LadderOrder p)) =
              ENNReal.ofReal (phi4LadderConst p m) := by
            congr 1
            simp
          rw [h0]
          have hshift : (∏ j ∈ Finset.range n,
              ENNReal.ofReal (phi4LadderConst p (m + phi4LadderOrder p +
                j * phi4LadderOrder p))) =
              ∏ j ∈ Finset.range n,
                ENNReal.ofReal (phi4LadderConst p
                  (m + (j + 1) * phi4LadderOrder p)) := by
            apply Finset.prod_congr rfl
            intro j hj
            congr 1
            ring_nf
          rw [hshift, mul_comm]
        have hexp : m + phi4LadderOrder p + n * phi4LadderOrder p =
            m + (n + 1) * phi4LadderOrder p := by ring
        rw [hstep n]
        calc hn m (A ((A ^ n) x))
            ≤ ENNReal.ofReal (phi4LadderConst p m) *
                hn (m + phi4LadderOrder p) ((A ^ n) x) := h1
          _ ≤ ENNReal.ofReal (phi4LadderConst p m) *
                ((∏ j ∈ Finset.range n,
                  ENNReal.ofReal (phi4LadderConst p (m + phi4LadderOrder p +
                    j * phi4LadderOrder p))) *
                  hn (m + phi4LadderOrder p + n * phi4LadderOrder p) x) := by
                gcongr
          _ = (ENNReal.ofReal (phi4LadderConst p m) *
                ∏ j ∈ Finset.range n,
                  ENNReal.ofReal (phi4LadderConst p (m + phi4LadderOrder p +
                    j * phi4LadderOrder p))) *
                hn (m + phi4LadderOrder p + n * phi4LadderOrder p) x := by
                rw [mul_assoc]
          _ = (∏ j ∈ Finset.range (n + 1),
                ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
                hn (m + (n + 1) * phi4LadderOrder p) x := by
                rw [hprod, hexp]
  have hmain' := hmain n m
  simpa [A, T, V, hV] using hmain'

set_option maxHeartbeats 1000000 in
-- reason: combining the finite Taylor partial sum with the C-uniform power bound.
/-- Every finite Taylor partial sum of the windowed trajectory has a `C`-uniform
Hermite moment bound, expressed through the initial moments at shifted indices and
the ladder constants. -/
lemma phi4_window_taylorPartial_hn_le (p : Parameters) (C m N : ℕ) {x : L2d 4}
    (hx : x ∈ polyWindow 4 C) (s : ℝ) :
    Real.sqrt (hn m (∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) •
          (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ n) x))).toReal ≤
      ∑ n ∈ Finset.range N, (|s| ^ n / (n.factorial : ℝ)) *
        Real.sqrt ((∏ j ∈ Finset.range n,
          ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
          hn (m + n * phi4LadderOrder p) x).toReal := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  let hV : V ≤ T.domain := polyWindow_le_domain p C
  let A : L2d 4 →L[ℂ] L2d 4 := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hmem : ∀ n ∈ Finset.range N, ((A ^ n) x) ∈ V := by
    intro n hnN
    simpa [A, T, V, hV] using truncGen_pow_mem (p := p) (C := C) (x := x) hx n
  have hlin := sqrt_hn_sum_smul_le (d := 4) (by norm_num) m C
    (Finset.range N)
    (fun n => ((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ))
    (fun n => ((A ^ n) x)) hmem
  have hterm : ∀ n ∈ Finset.range N,
      ‖((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)‖ *
          Real.sqrt (hn m ((A ^ n) x)).toReal ≤
        (|s| ^ n / (n.factorial : ℝ)) *
          Real.sqrt ((∏ j ∈ Finset.range n,
            ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
            hn (m + n * phi4LadderOrder p) x).toReal := by
    intro n hnN
    have hpow := hn_truncGen_pow_le p C m n hx
    have hpow' : hn m ((A ^ n) x) ≤
        (∏ j ∈ Finset.range n,
          ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
          hn (m + n * phi4LadderOrder p) x := by
      simpa [A, T, V, hV] using hpow
    have hfinprod : (∏ j ∈ Finset.range n,
        ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) ≠ ⊤ :=
      ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
    have hfinx : hn (m + n * phi4LadderOrder p) x ≠ ⊤ :=
      hn_ne_top_of_mem_polyWindow (d := 4) (by norm_num) _ C hx
    have hfin : (∏ j ∈ Finset.range n,
        ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
        hn (m + n * phi4LadderOrder p) x ≠ ⊤ :=
      ENNReal.mul_ne_top hfinprod hfinx
    have hsqrt : Real.sqrt (hn m ((A ^ n) x)).toReal ≤
        Real.sqrt ((∏ j ∈ Finset.range n,
          ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
          hn (m + n * phi4LadderOrder p) x).toReal :=
      Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin hpow')
    have hnormc : ‖((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)‖ =
        |s| ^ n / (n.factorial : ℝ) := by
      rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    simpa [hnormc] using
      mul_le_mul_of_nonneg_left hsqrt (norm_nonneg
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)))
  refine hlin.trans ?_
  exact Finset.sum_le_sum hterm

set_option maxHeartbeats 2000000 in
-- reason: combining the boundary-band cutoff with the Hermite moment tail.
lemma phi4_window_residual_le_of_hn_moment (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {w : L2d 4} (hw : w ∈ polyWindow 4 C) {M : ℝ} (hM : 0 ≤ M)
    (hbound : hn (2 * k + phi4LadderOrder p) w ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(1 - projOp (polyWindow 4 C)) ((innerSelfAdjoint p).op
        ⟨w, polyWindow_le_domain p C hw⟩)‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  set W := polyWindow 4 (C - 4)
  let low : L2d 4 := projOp W w
  have hlowW : low ∈ W := projOp_apply_mem W w
  have hlowV : low ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hlowW
  let v : L2d 4 := w - low
  have hvV : v ∈ V := Submodule.sub_mem _ hw hlowV
  have hw_dom : w ∈ T.domain := polyWindow_le_domain p C hw
  have hlow_dom : low ∈ T.domain := polyWindow_le_domain p (C - 4) hlowW
  have hv_dom : v ∈ T.domain := polyWindow_le_domain p C hvV
  have hlow_bound : T.op ⟨low, hlow_dom⟩ ∈ V :=
    phi4_window_boundary_band_bound p C hC low hlowW
  have hproj_low : projOp V (T.op ⟨low, hlow_dom⟩) = T.op ⟨low, hlow_dom⟩ :=
    projOp_eq_self_of_mem V hlow_bound
  have hTw : T.op ⟨w, hw_dom⟩ = T.op ⟨low, hlow_dom⟩ + T.op ⟨v, hv_dom⟩ := by
    have hw_sub : (⟨w, hw_dom⟩ : T.domain) =
        (⟨low, hlow_dom⟩ : T.domain) + ⟨v, hv_dom⟩ := by
      apply Subtype.ext
      simp [v, low]
    rw [hw_sub, T.op.map_add]
  have hres_eq : (1 - projOp V) (T.op ⟨w, hw_dom⟩) =
      (1 - projOp V) (T.op ⟨v, hv_dom⟩) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    rw [hTw, map_add, hproj_low]
    abel
  have hvcore : v ∈ polyGaussCore (d := 4) := polyWindow_le_core C hvV
  let q : MvPolynomial (Fin 4) ℂ :=
    (coreRepPoly (d := 4)).equiv.symm ⟨v, hvcore⟩
  have hqval : v = pgLp q := (coreRepPoly (d := 4)).coe_symm ⟨v, hvcore⟩
  have hq_dom : pgLp q ∈ T.domain := by
    rw [← hqval]
    exact hv_dom
  have hTv : T.op ⟨v, hv_dom⟩ = pgLp (phi4PolyHam p q) := by
    have hsubT : (⟨v, hv_dom⟩ : T.domain) = ⟨pgLp q, hq_dom⟩ := by
      apply Subtype.ext
      exact hqval
    rw [hsubT]
    exact phi4PolyHam_agree p q hq_dom
  have hcle' : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (phi4LadderConst p (2 * k)) *
        hn (2 * k + phi4LadderOrder p) v := by
    rw [hTv]
    have h := hn_phi4PolyHam_le p (2 * k) q
    rwa [← hqval] at h
  have htail : hn (2 * k + phi4LadderOrder p) v ≤
      hn (2 * k + phi4LadderOrder p) w := by
    simpa [v, low, W] using hn_sub_projOp_polyWindow_le (d := 4) (by norm_num)
      (2 * k + phi4LadderOrder p) (C - 4) w
  have hTbound : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (phi4LadderConst p (2 * k) * M ^ 2) := by
    calc hn (2 * k) (T.op ⟨v, hv_dom⟩)
        ≤ ENNReal.ofReal (phi4LadderConst p (2 * k)) *
            hn (2 * k + phi4LadderOrder p) v := hcle'
      _ ≤ ENNReal.ofReal (phi4LadderConst p (2 * k)) *
            hn (2 * k + phi4LadderOrder p) w := by
          gcongr
      _ ≤ ENNReal.ofReal (phi4LadderConst p (2 * k)) * ENNReal.ofReal (M ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (phi4LadderConst p (2 * k) * M ^ 2) := by
          rw [ENNReal.ofReal_mul (phi4LadderConst_nonneg p (2 * k))]
  have hB : 0 ≤ phi4LadderConst p (2 * k) * M ^ 2 :=
    mul_nonneg (phi4LadderConst_nonneg p (2 * k)) (sq_nonneg M)
  have hcheb := norm_sq_sub_projOp_polyWindow_le (d := 4) (by norm_num) C (2 * k)
    hB hTbound
  set RHS : ℝ := phi4LadderConst p (2 * k) * M ^ 2 / (C + 1 : ℝ) ^ (2 * k)
  set D : ℝ := Real.sqrt RHS
  have hDsq : D ^ 2 = RHS := Real.sq_sqrt (by positivity)
  have hnormSq : ‖(1 - projOp V) (T.op ⟨w, hw_dom⟩)‖ ^ 2 ≤ D ^ 2 := by
    rw [hDsq, hres_eq]
    simpa [V, ContinuousLinearMap.sub_apply] using hcheb
  have hsq := Real.sqrt_le_sqrt hnormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg RHS)] at hsq
  have htarget : D = Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k := by
    have hDnonneg : 0 ≤ D := Real.sqrt_nonneg _
    have htarget_nonneg : 0 ≤
        Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k := by positivity
    have hD2 : D ^ 2 = (Real.sqrt (phi4LadderConst p (2 * k)) * M /
        (C + 1 : ℝ) ^ k) ^ 2 := by
      rw [hDsq]
      simp only [RHS]
      have hpow : (C + 1 : ℝ) ^ (2 * k) = ((C + 1 : ℝ) ^ k) ^ 2 := by
        rw [show 2 * k = k * 2 by omega, pow_mul]
      rw [hpow, div_pow]
      congr 1
      rw [mul_pow, Real.sq_sqrt (phi4LadderConst_nonneg p (2 * k))]
    have hroot := congrArg Real.sqrt hD2
    rwa [Real.sqrt_sq hDnonneg, Real.sqrt_sq htarget_nonneg] at hroot
  exact hsq.trans_eq htarget

set_option maxHeartbeats 1000000 in
-- reason: instantiating the Duhamel vector tail and a time-dependent moment integrand.
theorem phi4_window_cutoff_rate_of_hn_moment_integral
    (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Mf : ℝ → ℝ} (hMint : IntervalIntegrable Mf volume (0 : ℝ) t)
    (hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ Mf s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (Mf s ^ 2)) :
    ‖BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
          (polyWindow_le_domain p C)) t x - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k *
        ∫ s in (0 : ℝ)..t, Mf s := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  have hxV : x ∈ V := by simpa [V] using hx
  let w : ℝ → L2d 4 := fun s =>
    BookProof.BrstLeakage.flow (truncGen T V hV) s x
  let R : ℝ → ℝ := fun s =>
    ‖(1 - projOp V) (T.op ⟨w s, flow_truncGen_mem_domain T V hV s hxV⟩)‖
  have htail := phi4_window_duhamel_vector_tail p V hV ht hxV
  refine htail.trans ?_
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_flow (truncGen T V hV) x s).continuousAt
  have hR_eq : ∀ s,
      R s = ‖(1 - projOp V) (opProj T V hV (w s))‖ := by
    intro s
    have hmem : w s ∈ V := flow_truncGen_mem T V hV s hxV
    have hop : T.op ⟨w s, flow_truncGen_mem_domain T V hV s hxV⟩ =
        opProj T V hV (w s) := (opProj_apply_of_mem T V hV hmem).symm
    simp only [R, hop]
  have hR_cont : ContinuousOn R (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun s =>
        ‖(1 - projOp V) (opProj T V hV (w s))‖) :=
      ((1 - projOp V).continuous.comp ((opProj T V hV).continuous.comp hw_cont)).norm
    exact hc.continuousOn.congr (fun s _ => hR_eq s)
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      R s ≤ (Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    intro s hs
    have hws : w s ∈ V := flow_truncGen_mem T V hV s hxV
    have hres := phi4_window_residual_le_of_hn_moment p C k hC hws
      (hMnonneg s hs) (hbound s hs)
    calc R s ≤ Real.sqrt (phi4LadderConst p (2 * k)) * Mf s / (C + 1 : ℝ) ^ k :=
          by simpa [R, w, T, V] using hres
      _ = (Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by ring
  have hint : ∫ s in (0 : ℝ)..t, R s ≤
      ∫ s in (0 : ℝ)..t,
        (Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ ?_
    · exact hR_cont.intervalIntegrable
    · exact hMint.const_mul _
    · exact hpt
  have hconst : ∫ s in (0 : ℝ)..t,
      (Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s =
      (Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k) *
        ∫ s in (0 : ℝ)..t, Mf s := by
    rw [intervalIntegral.integral_const_mul]
  rwa [hconst] at hint

set_option maxHeartbeats 1000000 in
-- reason: instantiating the time-dependent moment cutoff bound and the observable estimate.
theorem phi4_window_return_prob_error_of_hn_moment_integral
    (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Mf : ℝ → ℝ} (hMint : IntervalIntegrable Mf volume (0 : ℝ) t)
    (hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ Mf s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (Mf s ^ 2)) :
    |‖⟪x, BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) /
        (C + 1 : ℝ) ^ k * ∫ s in (0 : ℝ)..t, Mf s) := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  have hxV : x ∈ V := by simpa [V] using hx
  let w := BookProof.BrstLeakage.flow (truncGen T V hV) t x
  let u := innerStoneFlow p t x
  let E : ℝ := Real.sqrt (phi4LadderConst p (2 * k)) /
    (C + 1 : ℝ) ^ k * ∫ s in (0 : ℝ)..t, Mf s
  have hflow : ‖w - u‖ ≤ E :=
    phi4_window_cutoff_rate_of_hn_moment_integral p C k hC ht hx hMint hMnonneg hbound
  have hE : 0 ≤ E := (norm_nonneg (w - u)).trans hflow
  have hw_norm : ‖w‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) t x
  have hu_norm : ‖u‖ = ‖x‖ := (innerStoneFlow_isStoneFlow p).2.2.1 t x
  have hdiff : |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| ≤ ‖x‖ * E := by
    calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖|
        ≤ ‖⟪x, w⟫_ℂ - ⟪x, u⟫_ℂ‖ := abs_norm_sub_norm_le _ _
      _ = ‖⟪x, w - u⟫_ℂ‖ := by rw [← inner_sub_right]
      _ ≤ ‖x‖ * ‖w - u‖ := norm_inner_le_norm x (w - u)
      _ ≤ ‖x‖ * E := mul_le_mul_of_nonneg_left hflow (norm_nonneg x)
  have hsum : ‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖ ≤ 2 * ‖x‖ ^ 2 := by
    have ha : ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm x w
        _ = ‖x‖ ^ 2 := by rw [hw_norm, sq]
    have hb : ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ * ‖u‖ := norm_inner_le_norm x u
        _ = ‖x‖ ^ 2 := by rw [hu_norm, sq]
    linarith
  have hfactor : ‖⟪x, w⟫_ℂ‖ ^ 2 - ‖⟪x, u⟫_ℂ‖ ^ 2 =
      (‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖) * (‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| *
        (‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖)
      ≤ (‖x‖ * E) * (2 * ‖x‖ ^ 2) :=
        mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg x) hE)
    _ = 2 * ‖x‖ ^ 3 * E := by ring

set_option maxHeartbeats 1000000 in
-- reason: instantiating the Duhamel vector tail and the Hermite moment integrand.
theorem phi4_window_cutoff_rate_of_hn_moment_bound
    (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    ‖BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
          (polyWindow_le_domain p C)) t x - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
  have hMint : IntervalIntegrable (fun _ : ℝ => M) volume (0 : ℝ) t :=
    intervalIntegrable_const
  have hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ (fun _ : ℝ => M) s :=
    fun _ _ => hM
  have h := phi4_window_cutoff_rate_of_hn_moment_integral p C k hC ht hx
    (Mf := fun _ : ℝ => M) hMint hMnonneg hbound
  have hInt : ∫ s in (0 : ℝ)..t, (fun _ : ℝ => M) s = M * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hInt] at h
  calc ‖BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
          (polyWindow_le_domain p C)) t x - innerStoneFlow p t x‖
      ≤ Real.sqrt (phi4LadderConst p (2 * k)) / (C + 1 : ℝ) ^ k * (M * t) := h
    _ = Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
      ring

set_option maxHeartbeats 1000000 in
-- reason: instantiating the Hermite moment cutoff bound and the observable estimate.
theorem phi4_window_return_prob_error_of_hn_moment_bound
    (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    |‖⟪x, BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by
  have hMint : IntervalIntegrable (fun _ : ℝ => M) volume (0 : ℝ) t :=
    intervalIntegrable_const
  have hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ (fun _ : ℝ => M) s :=
    fun _ _ => hM
  have h := phi4_window_return_prob_error_of_hn_moment_integral p C k hC ht hx
    (Mf := fun _ : ℝ => M) hMint hMnonneg hbound
  have hInt : ∫ s in (0 : ℝ)..t, (fun _ : ℝ => M) s = M * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hInt] at h
  have hgoal : 2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) /
        (C + 1 : ℝ) ^ k * (M * t)) =
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by ring
  rwa [hgoal] at h

set_option maxHeartbeats 1000000 in
-- reason: combining the polynomial-window Hermite bound with flow norm conservation.
theorem phi4_window_hn_moment_bound (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x) ≤
      ENNReal.ofReal (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2) := by
  intro s hs
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  have hws : BookProof.BrstLeakage.flow (truncGen T V hV) s x ∈ V :=
    flow_truncGen_mem T V hV s hx
  have hb := hn_polyWindow_le (d := 4) (by norm_num)
    (2 * k + phi4LadderOrder p) C hws
  have hnorm : ‖BookProof.BrstLeakage.flow (truncGen T V hV) s x‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) s x
  have h0 : hn 0 (BookProof.BrstLeakage.flow (truncGen T V hV) s x) =
      ENNReal.ofReal (‖x‖ ^ 2) := by rw [hn_zero_eq, hnorm]
  refine hb.trans ?_
  rw [h0]
  have hcast : (((C + 1 : ℕ) : ℝ≥0∞) ^ (2 * k + phi4LadderOrder p)) =
      ENNReal.ofReal ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) := by
    have hbase : ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) :=
      (ENNReal.ofReal_natCast (C + 1)).symm
    rw [hbase, ← ENNReal.ofReal_pow (Nat.cast_nonneg (C + 1))]
    congr 1
    push_cast
    rfl
  rw [hcast, ← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 1000000 in
-- reason: instantiating the unconditional window moment bound.
theorem phi4_window_return_prob_error_unconditional
    (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    |‖⟪x, BookProof.BrstLeakage.flow
            (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
              (polyWindow_le_domain p C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2) /
        (C + 1 : ℝ) ^ k * t) := by
  let M : ℝ := Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hbound := phi4_window_hn_moment_bound p C k hC ht hx
  have hMsq : M ^ 2 =
      ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2 := by
    dsimp only [M]
    exact Real.sq_sqrt (by positivity)
  have hbound' : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x) ≤ ENNReal.ofReal (M ^ 2) := by
    intro s hs
    rw [hMsq]
    exact hbound s hs
  exact phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound'

/-! ## X2 projected-error route to the uniform moment bound -/

/-- The windowed Hermite trajectory `w_C(s) = exp(-i s P_C H P_C) x` in `polyWindow 4 C`. -/
noncomputable def phi4WindowTrajectory (p : Parameters) (x : L2d 4) (C : ℕ) (s : ℝ) :
    L2d 4 :=
  BookProof.BrstLeakage.flow
    (truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)) s x

/-- The windowed trajectory stays in its finite polynomial window. -/
theorem phi4WindowTrajectory_mem (p : Parameters) (x : L2d 4) (C : ℕ) (s : ℝ)
    (hx : x ∈ polyWindow 4 C) :
    phi4WindowTrajectory p x C s ∈ polyWindow 4 C :=
  flow_truncGen_mem (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C) s hx

/-- The **`C`-uniform weighted Hermite moment condition** on the windowed trajectory
family `s ↦ phi4WindowTrajectory p x C s`: the constant `M` does not depend on `C`. -/
def IsUniformWindowMomentBound (p : Parameters) (x : L2d 4) (k : ℕ) (t M : ℝ) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
    hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
      ENNReal.ofReal (M ^ 2)

/-- The remaining X2 analytic input (`G-X2-1`): a `C`-independent full Stone-flow
Hermite moment bound at order `2 k + 2 L` on `[0, t]`. -/
def IsFullStoneFlowMomentBound (p : Parameters) (x : L2d 4) (k : ℕ) (t M : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) t,
    hn (2 * k + 2 * phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
      ENNReal.ofReal (M ^ 2)

/-- The named full-moment predicate holds at `t = 0` for every core seed. -/
theorem isFullStoneFlowMomentBound_zero_of_mem_polyWindow
    (p : Parameters) {x : L2d 4} {k C : ℕ} (hx : x ∈ polyWindow 4 C) :
    IsFullStoneFlowMomentBound p x k 0
      (Real.sqrt (hn (2 * k + 2 * phi4LadderOrder p) x).toReal) := by
  dsimp only [IsFullStoneFlowMomentBound]
  intro s hs
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  have hstone : (innerSelfAdjoint p).stoneU 0 x = x := by
    rw [(innerSelfAdjoint p).stoneU_zero]
    rfl
  rw [hs0, hstone]
  have hfin : hn (2 * k + 2 * phi4LadderOrder p) x ≠ ⊤ :=
    hn_ne_top_of_mem_polyWindow (d := 4) (by norm_num) _ C hx
  apply le_of_eq
  calc hn (2 * k + 2 * phi4LadderOrder p) x
      = ENNReal.ofReal (hn (2 * k + 2 * phi4LadderOrder p) x).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
    _ = ENNReal.ofReal ((Real.sqrt
          (hn (2 * k + 2 * phi4LadderOrder p) x).toReal) ^ 2) := by
        rw [Real.sq_sqrt ENNReal.toReal_nonneg]

/-- **X2 `C`-uniform decaying cutoff rate.**  If the windowed trajectories obey a
`C`-independent weighted Hermite moment bound `M`, then the cutoff flow error decays
as `O((C + 1)^{-k} t)` with no hidden `C`-dependence in `M`. -/
theorem phi4_window_cutoff_rate_uniform (p : Parameters) (x : L2d 4) {k : ℕ} {t M : ℝ}
    (hM : 0 ≤ M) (ht : 0 ≤ t)
    (huniform : IsUniformWindowMomentBound p x k t M)
    {C : ℕ} (hC : 4 ≤ C) (hx : x ∈ polyWindow 4 C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x) ≤ ENNReal.ofReal (M ^ 2) :=
    fun s hs => huniform C hC s hs
  have h := phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound
  simpa [phi4WindowTrajectory] using h

/-! ### Unconditional convergence of the windowed trajectories -/

private lemma truncGen_congr_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : UnboundedSelfAdjoint H)
    {V W : Submodule ℂ H} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hV : V ≤ T.domain) (hW : W ≤ T.domain) (h : V = W) :
    BookProof.BrstUnboundedLeakage.truncGen T V hV =
      BookProof.BrstUnboundedLeakage.truncGen T W hW := by
  subst h
  rfl

private lemma stoneU_ofBounded_eq_flow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (t : ℝ) :
    (BookProof.ChapterSirkTrotterKato.ofBounded A hA).stoneU t =
      BookProof.BrstLeakage.flow A t := by
  have hderiv : ∀ (x : (⊤ : Submodule ℂ H)), ∀ t : ℝ,
      ∃ h : BookProof.BrstLeakage.flow A t (x : H) ∈
          (BookProof.ChapterSirkTrotterKato.ofBounded A hA).domain,
        HasDerivAt (fun s : ℝ => BookProof.BrstLeakage.flow A s (x : H))
          ((-Complex.I) • (BookProof.ChapterSirkTrotterKato.ofBounded A hA).op
            ⟨BookProof.BrstLeakage.flow A t (x : H), h⟩) t := by
    intro x t
    refine ⟨trivial, ?_⟩
    simpa using hasDerivAt_flow A (x : H) t
  have h := eq_stoneU_of_dense_core
    (T := BookProof.ChapterSirkTrotterKato.ofBounded A hA) (D := ⊤)
    (by simpa using (dense_univ : Dense (Set.univ : Set H)))
    (BookProof.BrstLeakage.flow_zero A) hderiv t
  exact h.symm

private lemma offset_tendsto_atTop (d : ℕ) (hd : 0 < d) :
    Tendsto (fun C : ℕ => BookProof.DegreeEnumeration.offset d (C + 1)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  refine Filter.eventually_atTop.mpr ⟨b, fun C hC => ?_⟩
  exact (hC.trans (Nat.le_succ C)).trans
    (BookProof.DegreeEnumeration.offset_le hd (C + 1))

private lemma tendstoUniformlyOn_comp_atTop {α β : Type*} [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} {s : Set α} {n : ℕ → ℕ}
    (h : TendstoUniformlyOn F f atTop s) (hn : Tendsto n atTop atTop) :
    TendstoUniformlyOn (fun C => F (n C)) f atTop s := by
  intro u hu
  exact hn.eventually (h u hu)

private lemma window_offset_eq_polyWindow (C : ℕ) :
    Model.window (d := 4) (hd := by decide)
      (BookProof.DegreeEnumeration.offset 4 (C + 1)) = polyWindow 4 C := by
  rw [Model.window, polyWindow_eq_galerkinSpan (d := 4) (by norm_num) C]

private lemma windowHam_offset_stoneU_eq (p : Parameters) (x : L2d 4) (C : ℕ) (s : ℝ) :
    ((momContModel p).windowHam (by decide : 0 < 4)
      (innerStoneFlow_isSelfAdjointExtension p)
      (BookProof.DegreeEnumeration.offset 4 (C + 1))).stoneU s x =
    phi4WindowTrajectory p x C s := by
  have hW : Model.window (d := 4) (hd := by decide)
      (BookProof.DegreeEnumeration.offset 4 (C + 1)) = polyWindow 4 C :=
    window_offset_eq_polyWindow C
  have hA : BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (Model.window (d := 4) (hd := by decide)
        (BookProof.DegreeEnumeration.offset 4 (C + 1)))
      ((momContModel p).window_le_domain (by decide : 0 < 4)
        (innerStoneFlow_isSelfAdjointExtension p)
        (BookProof.DegreeEnumeration.offset 4 (C + 1))) =
      BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p) (polyWindow 4 C)
        (polyWindow_le_domain p C) := by
    refine truncGen_congr_submodule (innerSelfAdjoint p) ?_ ?_ hW
  simp only [Model.windowHam, stoneU_ofBounded_eq_flow, hA, phi4WindowTrajectory]

/-- **Unconditional uniform convergence of the finite-window trajectories.**  For every
seed `x` and finite time horizon, `phi4WindowTrajectory p x C s` converges to the exact
Stone flow `innerStoneFlow p s x` uniformly on `[-t, t]` as the window cutoff `C → ∞`. -/
theorem phi4_window_trajectory_tendsto
    (p : Parameters) (x : L2d 4) {t : ℝ} (ht : 0 ≤ t) :
    TendstoUniformlyOn (fun C s => phi4WindowTrajectory p x C s)
      (fun s => innerStoneFlow p s x) atTop (Set.Icc (-t) t) := by
  have hconv := ((momContModel p).window_solve_convergence (by decide : 0 < 4)
    (innerStoneFlow_isSelfAdjointExtension p)).2 x t ht
  have hrewrite := tendstoUniformlyOn_comp_atTop hconv
    (offset_tendsto_atTop 4 (by decide : 0 < 4))
  have hfun : (fun C s => ((momContModel p).windowHam (by decide : 0 < 4)
      (innerStoneFlow_isSelfAdjointExtension p)
      (BookProof.DegreeEnumeration.offset 4 (C + 1))).stoneU s x) =
      fun C s => phi4WindowTrajectory p x C s := by
    funext C s
    exact windowHam_offset_stoneU_eq p x C s
  have hlim : (fun s => (innerSelfAdjoint p).stoneU s x) =
      fun s => innerStoneFlow p s x := by
    funext s
    exact congrArg (fun f : L2d 4 →L[ℂ] L2d 4 => f x)
      (isStoneFlow_eq_stoneU (innerStoneFlow_isStoneFlow p) s).symm
  rwa [hfun, hlim] at hrewrite

/-- **Converse moment bound from a uniform window moment bound.**  A `C`-uniform
weighted Hermite moment bound on the windowed trajectories implies the same bound on
the exact Stone flow along the time interval. -/
theorem phi4_stoneFlow_hn_moment_bound_of_uniform_window
    (p : Parameters) (x : L2d 4) {m : ℕ} {t M : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ C : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn m (phi4WindowTrajectory p x C s) ≤ ENNReal.ofReal (M ^ 2)) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn m (innerStoneFlow p s x) ≤ ENNReal.ofReal (M ^ 2) := by
  intro s hs
  have hs' : s ∈ Set.Icc (-t) t := ⟨by linarith [hs.1], hs.2⟩
  have hconv := (phi4_window_trajectory_tendsto p x ht).tendsto_at hs'
  refine hn_le_of_tendsto hconv fun C => hbound C s hs

set_option maxHeartbeats 800000 in
-- reason: the little-o product rule for the bounded flow needs extra elaboration beats.
/-- Weak product rule for the bounded flow: differentiating a moving vector
under the backwards bounded flow. -/
private lemma hasDerivAt_flow_const_sub_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsSelfAdjoint B)
    {y : ℝ → E} {y' : E} {t u : ℝ} (hy : HasDerivAt y y' u) :
    HasDerivAt (fun r : ℝ => BookProof.BrstLeakage.flow B (t - r) (y r))
      (Complex.I • B (BookProof.BrstLeakage.flow B (t - u) (y u)) +
        BookProof.BrstLeakage.flow B (t - u) y') u := by
  have h1 : HasDerivAt (fun r : ℝ => BookProof.BrstLeakage.flow B (t - r) (y u))
      (Complex.I • B (BookProof.BrstLeakage.flow B (t - u) (y u))) u := by
    have h := hasDerivAt_flow B (y u) (t - u)
    have h2 := h.comp_const_sub t u
    simpa using h2
  have h2 : HasDerivAt (fun r : ℝ => BookProof.BrstLeakage.flow B (t - r) (y r - y u))
      (BookProof.BrstLeakage.flow B (t - u) y') u := by
    rw [hasDerivAt_iff_isLittleO]
    have hA : (fun r : ℝ => BookProof.BrstLeakage.flow B (t - r)
        (y r - y u - (r - u) • y')) =o[𝓝 u] fun r : ℝ => r - u := by
      have h := hasDerivAt_iff_isLittleO.mp hy
      rw [Asymptotics.isLittleO_iff] at h ⊢
      intro c hc
      filter_upwards [h hc] with r hr
      calc ‖BookProof.BrstLeakage.flow B (t - r) (y r - y u - (r - u) • y')‖
          = ‖y r - y u - (r - u) • y'‖ := by rw [norm_flow_apply hB]
        _ ≤ c * ‖r - u‖ := hr
    have hB' : (fun r : ℝ => (r - u) •
        (BookProof.BrstLeakage.flow B (t - r) y' -
          BookProof.BrstLeakage.flow B (t - u) y')) =o[𝓝 u] fun r : ℝ => r - u := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hcty : Continuous fun r : ℝ =>
          BookProof.BrstLeakage.flow B (t - r) y' :=
        continuous_iff_continuousAt.mpr fun s =>
          ((hasDerivAt_flow B y' (t - s)).comp_const_sub t s).continuousAt
      have hc0 : Tendsto (fun r : ℝ =>
          BookProof.BrstLeakage.flow B (t - r) y' -
            BookProof.BrstLeakage.flow B (t - u) y') (𝓝 u) (𝓝 0) := by
        have h1 := hcty.tendsto u
        have h3 := h1.sub (tendsto_const_nhds
          (x := BookProof.BrstLeakage.flow B (t - u) y') (f := 𝓝 u))
        simpa using h3
      have hev : ∀ᶠ r in 𝓝 u, ‖BookProof.BrstLeakage.flow B (t - r) y' -
          BookProof.BrstLeakage.flow B (t - u) y'‖ ≤ c := by
        have h4 := hc0.norm
        simp only [norm_zero] at h4
        exact h4.eventually_le_const hc
      filter_upwards [hev] with r hr
      rw [norm_smul]
      simp only [Real.norm_eq_abs]
      calc |r - u| * ‖BookProof.BrstLeakage.flow B (t - r) y' -
            BookProof.BrstLeakage.flow B (t - u) y'‖ ≤ |r - u| * c :=
            mul_le_mul_of_nonneg_left hr (abs_nonneg _)
        _ = c * ‖r - u‖ := by rw [Real.norm_eq_abs]; ring
    have heq : (fun r : ℝ =>
          BookProof.BrstLeakage.flow B (t - r) (y r - y u) -
            BookProof.BrstLeakage.flow B (t - u) (y u - y u) -
            (r - u) • BookProof.BrstLeakage.flow B (t - u) y')
        = fun r : ℝ => BookProof.BrstLeakage.flow B (t - r)
            (y r - y u - (r - u) • y') +
          (r - u) • (BookProof.BrstLeakage.flow B (t - r) y' -
            BookProof.BrstLeakage.flow B (t - u) y') := by
      funext r
      have h5 : BookProof.BrstLeakage.flow B (t - r)
          (y r - y u - (r - u) • y')
          = BookProof.BrstLeakage.flow B (t - r) (y r - y u) -
              (r - u) • BookProof.BrstLeakage.flow B (t - r) y' := by
        rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
      simp only [sub_self, map_zero, sub_zero, h5, smul_sub]
      abel
    rw [heq]
    exact hA.add hB'
  have hsum := h1.add h2
  have hfun : (fun r : ℝ => BookProof.BrstLeakage.flow B (t - r) (y u)) +
      (fun r : ℝ => BookProof.BrstLeakage.flow B (t - r) (y r - y u)) =
      fun r : ℝ => BookProof.BrstLeakage.flow B (t - r) (y r) := by
    funext r
    simp only [Pi.add_apply, map_sub]
    abel
  rwa [hfun] at hsum

set_option maxHeartbeats 1200000 in
-- reason: combining the projected Duhamel derivative, isometry, and interval bound.
/-- **Projected-error forcing bound.**  The error between the windowed flow and
the projected exact flow obeys the Duhamel bound from the projected generator
defect along the exact orbit. -/
private lemma norm_flow_sub_proj_stoneU_le
    (T : UnboundedSelfAdjoint (L2d 4)) (V : Submodule ℂ (L2d 4))
    [FiniteDimensional ℂ V] (hV : V ≤ T.domain)
    {x : L2d 4} (hx : x ∈ V) {t K : ℝ} (ht : 0 ≤ t)
    (hforce : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp V (T.op ⟨T.stoneU s x, T.stoneU_mem_domain s ⟨x, hV hx⟩⟩) -
        truncGen T V hV (projOp V (T.stoneU s x))‖ ≤ K) :
    ‖BookProof.BrstLeakage.flow (truncGen T V hV) t x -
        projOp V (T.stoneU t x)‖ ≤ K * t := by
  set B : L2d 4 →L[ℂ] L2d 4 := truncGen T V hV
  set P : L2d 4 →L[ℂ] L2d 4 := projOp V
  let u : ℝ → L2d 4 := fun s => T.stoneU s x
  have hB : IsSelfAdjoint B := truncGen_isSelfAdjoint T V hV
  have hxdom : x ∈ T.domain := hV hx
  have hu_dom : ∀ s : ℝ, u s ∈ T.domain :=
    fun s => T.stoneU_mem_domain s ⟨x, hxdom⟩
  have hPu_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => P (u r))
      ((-Complex.I) • P (T.op ⟨u s, hu_dom s⟩)) s := by
    intro s
    have h := T.hasDerivAt_stoneU_op ⟨x, hxdom⟩ s
    have hP := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
    have hsm : P ((-Complex.I) • T.op ⟨T.stoneU s x,
        T.stoneU_mem_domain s ⟨x, hxdom⟩⟩) =
        (-Complex.I) • P (T.op ⟨u s, hu_dom s⟩) := by
      exact map_smul P (-Complex.I) (T.op ⟨u s, hu_dom s⟩)
    simpa [u, hsm] using hP
  let r : ℝ → L2d 4 := fun s =>
    P (T.op ⟨u s, hu_dom s⟩) - B (P (u s))
  let v : ℝ → L2d 4 := fun s =>
    BookProof.BrstLeakage.flow B (t - s) (P (u s))
  have hv_deriv : ∀ s : ℝ,
      HasDerivAt v ((-Complex.I) •
        BookProof.BrstLeakage.flow B (t - s) (r s)) s := by
    intro s
    have h0 := hasDerivAt_flow_const_sub_apply (B := B) hB
      (y := fun r => P (u r)) (y' := (-Complex.I) • P (T.op ⟨u s, hu_dom s⟩))
      (t := t) (u := s) (hPu_deriv s)
    have hBcomm : B (BookProof.BrstLeakage.flow B (t - s) (P (u s))) =
        BookProof.BrstLeakage.flow B (t - s) (B (P (u s))) :=
      BookProof.BrstLeakage.omega_flow_apply (Commute.refl B) (t - s) (P (u s))
    have hsm : BookProof.BrstLeakage.flow B (t - s)
        ((-Complex.I) • P (T.op ⟨u s, hu_dom s⟩)) =
        (-Complex.I) • BookProof.BrstLeakage.flow B (t - s)
          (P (T.op ⟨u s, hu_dom s⟩)) :=
      map_smul (BookProof.BrstLeakage.flow B (t - s)) (-Complex.I)
        (P (T.op ⟨u s, hu_dom s⟩))
    refine h0.congr_deriv ?_
    rw [hsm, hBcomm]
    simp only [r, map_sub, smul_sub]
    module
  let h : ℝ → L2d 4 := fun s =>
    BookProof.BrstLeakage.flow B t x - v s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt h
        (Complex.I • BookProof.BrstLeakage.flow B (t - s) (r s))
        (Set.Icc 0 t) s :=
    fun s _ => by
      have hh := (hasDerivAt_const s (BookProof.BrstLeakage.flow B t x)).sub
        (hv_deriv s)
      have hval : (0 : L2d 4) - ((-Complex.I) •
          BookProof.BrstLeakage.flow B (t - s) (r s)) =
          Complex.I • BookProof.BrstLeakage.flow B (t - s) (r s) := by
        simp
      simpa [h, hval] using hh.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖Complex.I • BookProof.BrstLeakage.flow B (t - s) (r s)‖ ≤ K := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1, hs.2.le⟩
    rw [norm_smul, Complex.norm_I, one_mul, norm_flow_apply hB]
    exact hforce s hs'
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound t
    (Set.right_mem_Icc.mpr ht)
  have hPx : P x = x := projOp_eq_self_of_mem V hx
  have h0 : h 0 = 0 := by
    have hu0 : u 0 = x := by
      change T.stoneU 0 x = x
      rw [T.stoneU_zero]
      rfl
    simp [h, v, hu0, hPx]
  have hgt : h t = BookProof.BrstLeakage.flow B t x - projOp V (T.stoneU t x) := by
    simp [h, v, u, P]
  rw [hgt, h0, sub_zero] at hmvt
  simpa using hmvt

set_option maxHeartbeats 1000000 in
-- reason: converting the polynomial representation of the generator into a moment bound.
private lemma hn_op_le_ladder_of_mem_polyWindow
    (p : Parameters) {K : ℕ} {w : L2d 4} (hw : w ∈ polyWindow 4 K) :
    hn 0 ((innerSelfAdjoint p).op
        ⟨w, polyWindow_le_domain p K hw⟩) ≤
      ENNReal.ofReal (phi4LadderConst p 0) *
        hn (phi4LadderOrder p) w := by
  set T := innerSelfAdjoint p
  have hwcore : w ∈ polyGaussCore (d := 4) := polyWindow_le_core K hw
  let q : MvPolynomial (Fin 4) ℂ :=
    (coreRepPoly (d := 4)).equiv.symm ⟨w, hwcore⟩
  have hqval : w = pgLp q := (coreRepPoly (d := 4)).coe_symm ⟨w, hwcore⟩
  have hwdom : w ∈ T.domain := polyWindow_le_domain p K hw
  have hqdom : pgLp q ∈ T.domain := by rw [← hqval]; exact hwdom
  have hTw : T.op ⟨w, polyWindow_le_domain p K hw⟩ =
      pgLp (phi4PolyHam p q) := by
    have hsub : (⟨w, polyWindow_le_domain p K hw⟩ : T.domain) =
        ⟨pgLp q, hqdom⟩ := by
      apply Subtype.ext
      exact hqval
    rw [hsub]
    exact phi4PolyHam_agree p q hqdom
  rw [hTw]
  have h := hn_phi4PolyHam_le p 0 q
  rw [← hqval] at h
  simpa using h

set_option maxHeartbeats 1000000 in
-- reason: dual boundary-band argument for the projected generator defect.
private lemma projOp_op_eq_zero_of_mem_orthogonal
    (p : Parameters) (C : ℕ) {w : L2d 4}
    (hw : w ∈ (innerSelfAdjoint p).domain)
    (hw_orth : w ∈ (polyWindow 4 (C + 4))ᗮ) :
    projOp (polyWindow 4 C) ((innerSelfAdjoint p).op ⟨w, hw⟩) = 0 := by
  set T := innerSelfAdjoint p
  set VC := polyWindow 4 C
  set VK := polyWindow 4 (C + 4)
  set z : L2d 4 := projOp VC (T.op ⟨w, hw⟩)
  have hzV : z ∈ VC := projOp_apply_mem VC _
  have hzdom : z ∈ T.domain := polyWindow_le_domain p C hzV
  have hzK : z ∈ VK := polyWindow_mono (by omega : C ≤ C + 4) hzV
  have hHzK : T.op ⟨z, hzdom⟩ ∈ VK := by
    have h := phi4_window_boundary_band_bound p (C + 4) (by omega) z
      (by simpa [VC] using hzV)
    simpa [VK] using h
  have horth := hw_orth
  rw [Submodule.mem_orthogonal'] at horth
  have h1 : ⟪w, T.op ⟨z, hzdom⟩⟫_ℂ = 0 := horth _ hHzK
  have hsymm : ⟪T.op ⟨w, hw⟩, z⟫_ℂ = 0 := by
    rw [T.symmetric ⟨w, hw⟩ ⟨z, hzdom⟩]
    exact h1
  have hinner : ⟪z, z⟫_ℂ = 0 := by
    have hzself : projOp VC z = z := projOp_eq_self_of_mem VC hzV
    calc ⟪z, z⟫_ℂ
        = ⟪projOp VC (T.op ⟨w, hw⟩), z⟫_ℂ := by rfl
      _ = ⟪T.op ⟨w, hw⟩, projOp VC z⟫_ℂ := by rw [projOp_inner]
      _ = ⟪T.op ⟨w, hw⟩, z⟫_ℂ := by rw [hzself]
      _ = 0 := hsymm
  have hnorm : ‖z‖ ^ 2 = 0 := by
    have hre := inner_self_eq_norm_sq (𝕜 := ℂ) z
    rw [hinner] at hre
    simpa using hre.symm
  have hz0 : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
  exact norm_eq_zero.mp hz0

set_option maxHeartbeats 1000000 in
-- reason: linear decomposition of the projected generator defect into the boundary band.
private lemma projOp_op_sub_projWindow_eq_projOp_op_band
    (p : Parameters) (C : ℕ) {u : L2d 4}
    (hu : u ∈ (innerSelfAdjoint p).domain) :
    projOp (polyWindow 4 C)
      ((innerSelfAdjoint p).op
        ⟨u - projOp (polyWindow 4 C) u, Submodule.sub_mem _ hu
          (polyWindow_le_domain p C
            (projOp_apply_mem (polyWindow 4 C) u))⟩) =
    projOp (polyWindow 4 C)
      ((innerSelfAdjoint p).op
        ⟨projOp (polyWindow 4 (C + 4)) u - projOp (polyWindow 4 C) u,
          Submodule.sub_mem _
            (polyWindow_le_domain p (C + 4)
              (projOp_apply_mem (polyWindow 4 (C + 4)) u))
            (polyWindow_le_domain p C
              (projOp_apply_mem (polyWindow 4 C) u))⟩) := by
  set T := innerSelfAdjoint p
  set VC := polyWindow 4 C
  set VK := polyWindow 4 (C + 4)
  let PCu := projOp VC u
  let PKu := projOp VK u
  let w := u - PKu
  let vb := PKu - PCu
  have hPCuV : PCu ∈ VC := projOp_apply_mem VC u
  have hPKuV : PKu ∈ VK := projOp_apply_mem VK u
  have hPCuDom : PCu ∈ T.domain := polyWindow_le_domain p C hPCuV
  have hPKuDom : PKu ∈ T.domain := polyWindow_le_domain p (C + 4) hPKuV
  have hwDom : w ∈ T.domain := Submodule.sub_mem _ hu hPKuDom
  have hvbDom : vb ∈ T.domain := Submodule.sub_mem _ hPKuDom hPCuDom
  have hwOrth : w ∈ VKᗮ := by
    change u - VK.starProjection u ∈ VKᗮ
    exact Submodule.sub_starProjection_mem_orthogonal u
  have hzero : projOp VC (T.op ⟨w, hwDom⟩) = 0 :=
    projOp_op_eq_zero_of_mem_orthogonal p C hwDom hwOrth
  have hsubDom : u - projOp VC u ∈ T.domain :=
    Submodule.sub_mem _ hu hPCuDom
  have hdomEq : (⟨u - projOp VC u, hsubDom⟩ : T.domain) =
      (⟨w, hwDom⟩ : T.domain) + (⟨vb, hvbDom⟩ : T.domain) := by
    apply Subtype.ext
    simp [w, vb, PCu, PKu]
  have hTop : T.op ⟨u - projOp VC u, hsubDom⟩ =
      T.op ⟨w, hwDom⟩ + T.op ⟨vb, hvbDom⟩ := by
    rw [← T.op.map_add]
    exact congrArg T.op hdomEq
  calc projOp VC (T.op ⟨u - projOp VC u, hsubDom⟩)
      = projOp VC (T.op ⟨w, hwDom⟩ + T.op ⟨vb, hvbDom⟩) := by rw [hTop]
    _ = projOp VC (T.op ⟨w, hwDom⟩) + projOp VC (T.op ⟨vb, hvbDom⟩) := by
          rw [map_add]
    _ = 0 + projOp VC (T.op ⟨vb, hvbDom⟩) := by rw [hzero]
    _ = projOp VC (T.op ⟨vb, hvbDom⟩) := zero_add _

set_option maxHeartbeats 3000000 in
-- reason: combining the boundary-band decomposition with the moment tail estimate.
/-- The projected generator defect along a state `u` is bounded by the weighted
Hermite moment of `u` at order `2k + 2 L`. -/
private lemma projected_defect_le_of_hn_moment
    (p : Parameters) (C k : ℕ) (hC : 4 ≤ C) {u : L2d 4}
    (hu : u ∈ (innerSelfAdjoint p).domain) {M : ℝ} (hM : 0 ≤ M)
    (hbound : hn (2 * k + 2 * phi4LadderOrder p) u ≤ ENNReal.ofReal (M ^ 2)) :
    ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op ⟨u, hu⟩) -
        BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) u)‖ ≤
      Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0 * M ^ 2 /
          (C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) := by
  set T := innerSelfAdjoint p
  set VC := polyWindow 4 C
  set VK := polyWindow 4 (C + 4)
  set L := phi4LadderOrder p
  set m := 2 * k + L
  set B : ℝ := 4 * (M ^ 2 / (C + 1 : ℝ) ^ (m + L))
  have hB_nonneg : 0 ≤ B := by positivity
  let PCu := projOp VC u
  let PKu := projOp VK u
  let vb := PKu - PCu
  have hPCuV : PCu ∈ VC := projOp_apply_mem VC u
  have hPKuV : PKu ∈ VK := projOp_apply_mem VK u
  have hPCuDom : PCu ∈ T.domain := polyWindow_le_domain p C hPCuV
  have hPKuDom : PKu ∈ T.domain := polyWindow_le_domain p (C + 4) hPKuV
  have hvbV : vb ∈ VK :=
    Submodule.sub_mem _ hPKuV (polyWindow_mono (by omega : C ≤ C + 4) hPCuV)
  have hvbDom : vb ∈ T.domain := polyWindow_le_domain p (C + 4) hvbV
  have huSubDom : u - projOp VC u ∈ T.domain :=
    Submodule.sub_mem _ hu hPCuDom
  have hBPC : BookProof.BrstUnboundedLeakage.truncGen T VC
        (polyWindow_le_domain p C) (projOp VC u) =
      projOp VC (T.op ⟨projOp VC u, hPCuDom⟩) := by
    unfold BookProof.BrstUnboundedLeakage.truncGen
    change projOp VC (opProj T VC (polyWindow_le_domain p C) (projOp VC u)) = _
    rw [opProj_apply_of_mem T VC (polyWindow_le_domain p C) hPCuV]
  have hTsub : T.op ⟨u, hu⟩ - T.op ⟨PCu, hPCuDom⟩ =
      T.op ⟨u - projOp VC u, huSubDom⟩ := by
    have hsub : (⟨u - projOp VC u, huSubDom⟩ : T.domain) =
        (⟨u, hu⟩ : T.domain) - ⟨PCu, hPCuDom⟩ := by
      apply Subtype.ext
      rfl
    rw [hsub, map_sub]
  have hdefEq : projOp VC (T.op ⟨u, hu⟩) -
      BookProof.BrstUnboundedLeakage.truncGen T VC
        (polyWindow_le_domain p C) (projOp VC u) =
      projOp VC (T.op ⟨u - projOp VC u, huSubDom⟩) := by
    rw [hBPC, ← map_sub]
    exact congrArg (projOp VC) hTsub
  have hband := projOp_op_sub_projWindow_eq_projOp_op_band p C hu
  have hdefBand : projOp VC (T.op ⟨u - projOp VC u, huSubDom⟩) =
      projOp VC (T.op ⟨vb, hvbDom⟩) := by
    simpa [VC, VK, vb, PCu, PKu, T] using hband
  have hbound' : hn (m + L) u ≤ ENNReal.ofReal (M ^ 2) := by
    have hmL : m + L = 2 * k + 2 * phi4LadderOrder p := by
      simp [m, L, two_mul, Nat.add_assoc]
    rw [hmL]
    exact hbound
  have htailC := norm_sq_sub_projOp_polyWindow_le (d := 4) (by norm_num) C (m + L)
    (sq_nonneg M) hbound'
  have htailK := norm_sq_sub_projOp_polyWindow_le (d := 4) (by norm_num) (C + 4) (m + L)
    (sq_nonneg M) hbound'
  have htailK' : ‖u - projOp VK u‖ ^ 2 ≤
      M ^ 2 / (C + 1 : ℝ) ^ (m + L) := by
    have hcle : (C : ℝ) + 1 ≤ ((C + 4 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hden : (C + 1 : ℝ) ^ (m + L) ≤
        (((C + 4 : ℕ) : ℝ) + 1) ^ (m + L) :=
      pow_le_pow_left₀ (by positivity) hcle (m + L)
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg M)
      (by positivity : (0 : ℝ) < (C + 1 : ℝ) ^ (m + L)) hden
    exact htailK.trans (by simpa [VK] using hdiv)
  have hvb_sq : ‖vb‖ ^ 2 ≤ B := by
    have hvbRep : vb = (u - PCu) - (u - PKu) := by
      simp only [vb, PCu, PKu]
      abel
    have hPC_sq : ‖u - PCu‖ ^ 2 ≤ M ^ 2 / (C + 1 : ℝ) ^ (m + L) := by
      simpa [PCu, VC] using htailC
    have hPK_sq : ‖u - PKu‖ ^ 2 ≤ M ^ 2 / (C + 1 : ℝ) ^ (m + L) := by
      simpa [PKu, VK] using htailK'
    have htri := norm_sub_le (u - PCu) (u - PKu)
    have hsq : ‖(u - PCu) - (u - PKu)‖ ^ 2 ≤
        (‖u - PCu‖ + ‖u - PKu‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcross : (‖u - PCu‖ + ‖u - PKu‖) ^ 2 ≤
        2 * ‖u - PCu‖ ^ 2 + 2 * ‖u - PKu‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u - PCu‖ - ‖u - PKu‖)]
    have hsum : 2 * ‖u - PCu‖ ^ 2 + 2 * ‖u - PKu‖ ^ 2 ≤
        4 * (M ^ 2 / (C + 1 : ℝ) ^ (m + L)) := by
      linarith
    calc ‖vb‖ ^ 2 = ‖(u - PCu) - (u - PKu)‖ ^ 2 := by rw [hvbRep]
      _ ≤ (‖u - PCu‖ + ‖u - PKu‖) ^ 2 := hsq
      _ ≤ 2 * ‖u - PCu‖ ^ 2 + 2 * ‖u - PKu‖ ^ 2 := hcross
      _ ≤ 4 * (M ^ 2 / (C + 1 : ℝ) ^ (m + L)) := hsum
      _ = B := by rfl
  have hvbVK : vb ∈ polyWindow 4 (C + 4) := hvbV
  have hhnL : hn L vb ≤ ENNReal.ofReal (((C + 5 : ℝ) ^ L) * B) := by
    have hpw := hn_polyWindow_le (d := 4) (by norm_num) L (C + 4) hvbVK
    rw [hn_zero_eq] at hpw
    have hcast : (((C + 5 : ℕ) : ℝ≥0∞) ^ L) =
        ENNReal.ofReal ((C + 5 : ℝ) ^ L) := by
      have hbase : ((C + 5 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 5 : ℕ) : ℝ) :=
        (ENNReal.ofReal_natCast (C + 5)).symm
      rw [hbase, ← ENNReal.ofReal_pow (Nat.cast_nonneg (C + 5))]
      push_cast
      rfl
    have hcast' : (C + 4 + 1 : ℕ) = C + 5 := by omega
    rw [hcast'] at hpw
    rw [hcast] at hpw
    refine hpw.trans ?_
    calc ENNReal.ofReal ((C + 5 : ℝ) ^ L) * ENNReal.ofReal (‖vb‖ ^ 2)
        ≤ ENNReal.ofReal ((C + 5 : ℝ) ^ L) * ENNReal.ofReal B := by
          gcongr
      _ = ENNReal.ofReal (((C + 5 : ℝ) ^ L) * B) := by
          exact (ENNReal.ofReal_mul
            (by positivity : (0 : ℝ) ≤ (C + 5 : ℝ) ^ L)).symm
  have hpow_le : ((C + 5 : ℝ) ^ L) * B ≤
      4 * (2 : ℝ) ^ L * M ^ 2 / (C + 1 : ℝ) ^ m := by
    have hC4 : (4 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hle : ((C : ℝ) + 5) ≤ 2 * ((C : ℝ) + 1) := by linarith
    have hpow : ((C : ℝ) + 5) ^ L ≤ (2 * ((C : ℝ) + 1)) ^ L :=
      pow_le_pow_left₀ (by positivity) hle L
    have hpow2 : (2 * ((C : ℝ) + 1)) ^ L =
        (2 : ℝ) ^ L * ((C : ℝ) + 1) ^ L := mul_pow _ _ _
    have hsmall : ((C + 5 : ℝ) ^ L) ≤ (2 : ℝ) ^ L * ((C + 1 : ℝ) ^ L) := by
      rw [← hpow2]
      exact hpow
    calc ((C + 5 : ℝ) ^ L) * B
        = ((C + 5 : ℝ) ^ L) * (4 * (M ^ 2 / (C + 1 : ℝ) ^ (m + L))) := rfl
      _ ≤ ((2 : ℝ) ^ L * ((C + 1 : ℝ) ^ L)) *
            (4 * (M ^ 2 / (C + 1 : ℝ) ^ (m + L))) := by
          exact mul_le_mul_of_nonneg_right hsmall hB_nonneg
      _ = 4 * (2 : ℝ) ^ L * M ^ 2 / (C + 1 : ℝ) ^ m := by
          rw [pow_add]
          have hr : (C + 1 : ℝ) ≠ 0 := by positivity
          have hrL : (C + 1 : ℝ) ^ L ≠ 0 := by positivity
          field_simp [hr, hrL]
  have hhnL' : hn L vb ≤ ENNReal.ofReal
      (4 * (2 : ℝ) ^ L * M ^ 2 / (C + 1 : ℝ) ^ m) :=
    hhnL.trans (ENNReal.ofReal_le_ofReal hpow_le)
  have hTvb_hn : hn 0 (T.op ⟨vb, hvbDom⟩) ≤ ENNReal.ofReal
      (phi4LadderConst p 0 *
        (4 * (2 : ℝ) ^ L * M ^ 2 / (C + 1 : ℝ) ^ m)) := by
    have hlad := hn_op_le_ladder_of_mem_polyWindow p hvbV
    have hlad' : hn 0 (T.op ⟨vb, hvbDom⟩) ≤
        ENNReal.ofReal (phi4LadderConst p 0) * hn L vb := by
      simpa [T, L] using hlad
    refine hlad'.trans ?_
    calc ENNReal.ofReal (phi4LadderConst p 0) * hn L vb
        ≤ ENNReal.ofReal (phi4LadderConst p 0) *
            ENNReal.ofReal (4 * (2 : ℝ) ^ L * M ^ 2 /
              (C + 1 : ℝ) ^ m) := by
          gcongr
      _ = ENNReal.ofReal (phi4LadderConst p 0 *
            (4 * (2 : ℝ) ^ L * M ^ 2 / (C + 1 : ℝ) ^ m)) := by
          rw [ENNReal.ofReal_mul (phi4LadderConst_nonneg p 0)]
  set D : ℝ := 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * M ^ 2 /
    (C + 1 : ℝ) ^ m
  have hD_nonneg : 0 ≤ D := by
    have hL0 := phi4LadderConst_nonneg p 0
    unfold D
    positivity
  have hTvb_sq : ‖T.op ⟨vb, hvbDom⟩‖ ^ 2 ≤ D := by
    have hTvb_hn' : hn 0 (T.op ⟨vb, hvbDom⟩) ≤ ENNReal.ofReal D := by
      have hD_eq : 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * M ^ 2 /
          (C + 1 : ℝ) ^ m =
          phi4LadderConst p 0 *
            (4 * (2 : ℝ) ^ L * M ^ 2 / (C + 1 : ℝ) ^ m) := by
        ring
      simpa [D, hD_eq] using hTvb_hn
    have hof : ENNReal.ofReal (‖T.op ⟨vb, hvbDom⟩‖ ^ 2) ≤ ENNReal.ofReal D := by
      rw [← hn_zero_eq]
      exact hTvb_hn'
    exact (ENNReal.ofReal_le_ofReal_iff hD_nonneg).mp hof
  have hnormT : ‖T.op ⟨vb, hvbDom⟩‖ ≤ Real.sqrt D := by
    calc ‖T.op ⟨vb, hvbDom⟩‖ = Real.sqrt (‖T.op ⟨vb, hvbDom⟩‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hTvb_sq
  have hPnorm : ‖projOp VC (T.op ⟨vb, hvbDom⟩)‖ ≤
      ‖T.op ⟨vb, hvbDom⟩‖ := by
    have hop : ‖VC.starProjection‖ ≤ 1 :=
      Submodule.starProjection_norm_le (K := VC)
    calc ‖projOp VC (T.op ⟨vb, hvbDom⟩)‖
        = ‖VC.starProjection (T.op ⟨vb, hvbDom⟩)‖ := rfl
      _ ≤ ‖VC.starProjection‖ * ‖T.op ⟨vb, hvbDom⟩‖ :=
          VC.starProjection.le_opNorm _
      _ ≤ 1 * ‖T.op ⟨vb, hvbDom⟩‖ :=
          mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ = ‖T.op ⟨vb, hvbDom⟩‖ := one_mul _
  calc ‖projOp VC (T.op ⟨u, hu⟩) -
        BookProof.BrstUnboundedLeakage.truncGen T VC
          (polyWindow_le_domain p C) (projOp VC u)‖
      = ‖projOp VC (T.op ⟨vb, hvbDom⟩)‖ := by
        rw [hdefEq, hdefBand]
    _ ≤ ‖T.op ⟨vb, hvbDom⟩‖ := hPnorm
    _ ≤ Real.sqrt D := hnormT
    _ = Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0 * M ^ 2 /
          (C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) := by
        simp [D, L, m]

set_option maxHeartbeats 1000000 in
-- reason: combining the projected Duhamel bound with the window moment estimate.
/-- **Projected-defect reduction (fixed window).**  If the exact Stone flow has a
weighted Hermite moment bound and the projected generator defect along the exact
orbit is at most `F`, then the windowed trajectory has an explicit moment bound
whose `C`-dependent part is `2 (C + 1)^m (F t)^2`. -/
theorem phi4_window_hn_moment_bound_at_of_projected_defect
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t Mfull F : ℝ}
    (hMfull : 0 ≤ Mfull) (hF : 0 ≤ F) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2))
    (hforce : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C hx⟩⟩) -
        truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal (2 * Mfull ^ 2 +
          2 * ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F * t) ^ 2)) := by
  intro s hs
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  set B : L2d 4 →L[ℂ] L2d 4 := truncGen T V hV
  set P : L2d 4 →L[ℂ] L2d 4 := projOp V
  set m := 2 * k + phi4LadderOrder p
  set u : ℝ → L2d 4 := fun r => T.stoneU r x
  have hforce_s : ∀ r ∈ Set.Icc (0 : ℝ) s,
      ‖P (T.op ⟨u r, T.stoneU_mem_domain r ⟨x, hV hx⟩⟩) -
        B (P (u r))‖ ≤ F := by
    intro r hr
    have hrt : r ∈ Set.Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans hs.2⟩
    simpa [T, V, P, B, u] using hforce r hrt
  have hD_bound : ‖BookProof.BrstLeakage.flow B s x - P (u s)‖ ≤ F * t := by
    have h := norm_flow_sub_proj_stoneU_le T V hV hx hs.1 hforce_s
    exact h.trans (mul_le_mul_of_nonneg_left hs.2 hF)
  set D : L2d 4 := BookProof.BrstLeakage.flow B s x - P (u s)
  have hDV : D ∈ V := by
    have h1 : BookProof.BrstLeakage.flow B s x ∈ V := flow_truncGen_mem T V hV s hx
    have h2 : P (u s) ∈ V := projOp_apply_mem V (u s)
    exact Submodule.sub_mem _ h1 h2
  have hw_eq : phi4WindowTrajectory p x C s = P (u s) + D := by
    simp [phi4WindowTrajectory, D, T, V, P, B]
  have hPu_le : hn m (P (u s)) ≤ ENNReal.ofReal (Mfull ^ 2) :=
    (hn_projOp_polyWindow_le (d := 4) (by norm_num) m C (u s)).trans
      (by simpa [T, u] using hfull s hs)
  have hD_le : hn m D ≤ ENNReal.ofReal
      (((C + 1 : ℝ) ^ m) * (F * t) ^ 2) := by
    have hb := hn_polyWindow_le (d := 4) (by norm_num) m C hDV
    rw [hn_zero_eq] at hb
    have hcast : (((C + 1 : ℕ) : ℝ≥0∞) ^ m) =
        ENNReal.ofReal ((C + 1 : ℝ) ^ m) := by
      have hbase : ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) :=
        (ENNReal.ofReal_natCast (C + 1)).symm
      rw [hbase, ← ENNReal.ofReal_pow (Nat.cast_nonneg (C + 1))]
      congr 1
      push_cast
      rfl
    have hnorm_sq : ‖D‖ ^ 2 ≤ (F * t) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg D) hD_bound 2
    refine hb.trans ?_
    rw [hcast]
    calc ENNReal.ofReal ((C + 1 : ℝ) ^ m) * ENNReal.ofReal (‖D‖ ^ 2)
        ≤ ENNReal.ofReal ((C + 1 : ℝ) ^ m) * ENNReal.ofReal ((F * t) ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (((C + 1 : ℝ) ^ m) * (F * t) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity)]
  have hw_le : hn m (phi4WindowTrajectory p x C s) ≤
      2 * hn m (P (u s)) + 2 * hn m D := by
    rw [hw_eq]
    exact hn_add_le m (P (u s)) D
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc hn m (phi4WindowTrajectory p x C s)
      ≤ 2 * hn m (P (u s)) + 2 * hn m D := hw_le
    _ ≤ 2 * ENNReal.ofReal (Mfull ^ 2) +
        2 * ENNReal.ofReal (((C + 1 : ℝ) ^ m) * (F * t) ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (2 * Mfull ^ 2 +
        2 * ((C + 1 : ℝ) ^ m * (F * t) ^ 2)) := by
        rw [htwo]
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

set_option maxHeartbeats 1000000 in
-- reason: assembling the uniform window moment bound from the projected defect.
/-- **Projected-defect reduction (`C`-uniform).**  A uniform full-flow moment
bound and projected-defect forces `F C` with uniform weighted size
`(C + 1)^m (F C t)^2 ≤ Mtail^2` imply `IsUniformWindowMomentBound` with
`M^2 = 2 Mfull^2 + 2 Mtail^2`. -/
theorem phi4_window_hn_moment_bound_of_projected_defect
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull Mtail : ℝ}
    (hMfull : 0 ≤ Mfull) (hMtail : 0 ≤ Mtail) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2))
    (F : ℕ → ℝ) (hF : ∀ C : ℕ, 0 ≤ F C)
    (hforce : ∀ (C : ℕ) (hC : 4 ≤ C), ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C (hx C hC)⟩⟩) -
        truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F C)
    (htail : ∀ (C : ℕ) (hC : 4 ≤ C),
      (C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F C * t) ^ 2 ≤ Mtail ^ 2) :
    IsUniformWindowMomentBound p x k t
      (Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2)) := by
  intro C hC s hs
  set m := 2 * k + phi4LadderOrder p
  have hCbound := phi4_window_hn_moment_bound_at_of_projected_defect p x
    hMfull (hF C) ht (hx C hC) hfull (hforce C hC) s hs
  refine hCbound.trans ?_
  have hsum_nonneg : 0 ≤ 2 * Mfull ^ 2 + 2 * Mtail ^ 2 := by positivity
  have hwei : ((C + 1 : ℝ) ^ m) * (F C * t) ^ 2 ≤ Mtail ^ 2 := by
    simpa [m] using htail C hC
  have hle : 2 * Mfull ^ 2 + 2 * (((C + 1 : ℝ) ^ m) * (F C * t) ^ 2) ≤
      2 * Mfull ^ 2 + 2 * Mtail ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hwei (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have hle' : 2 * Mfull ^ 2 +
      2 * ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F C * t) ^ 2) ≤
      Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hsum_nonneg]
    simpa [m] using hle
  exact ENNReal.ofReal_le_ofReal hle'

/-- **Projected-defect cutoff corollary.** -/
theorem phi4_window_cutoff_rate_of_projected_defect
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull Mtail : ℝ}
    (hMfull : 0 ≤ Mfull) (hMtail : 0 ≤ Mtail) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2))
    (F : ℕ → ℝ) (hF : ∀ C : ℕ, 0 ≤ F C)
    (hforce : ∀ (C : ℕ) (hC : 4 ≤ C), ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C (hx C hC)⟩⟩) -
        truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F C)
    (htail : ∀ (C : ℕ) (hC : 4 ≤ C),
      (C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F C * t) ^ 2 ≤ Mtail ^ 2)
    {C : ℕ} (hC : 4 ≤ C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2) / (C + 1 : ℝ) ^ k * t := by
  have huniform := phi4_window_hn_moment_bound_of_projected_defect p x
    hMfull hMtail ht hx hfull F hF hforce htail
  have hM : 0 ≤ Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2) :=
    Real.sqrt_nonneg _
  exact phi4_window_cutoff_rate_uniform p x hM ht huniform hC (hx C hC)

/-- **Projected-defect return-probability corollary.** -/
theorem phi4_window_return_prob_error_of_projected_defect
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull Mtail : ℝ}
    (hMfull : 0 ≤ Mfull) (hMtail : 0 ≤ Mtail) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2))
    (F : ℕ → ℝ) (hF : ∀ C : ℕ, 0 ≤ F C)
    (hforce : ∀ (C : ℕ) (hC : 4 ≤ C), ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C (hx C hC)⟩⟩) -
        truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F C)
    (htail : ∀ (C : ℕ) (hC : 4 ≤ C),
      (C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F C * t) ^ 2 ≤ Mtail ^ 2)
    {C : ℕ} (hC : 4 ≤ C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2) /
        (C + 1 : ℝ) ^ k * t) := by
  have huniform := phi4_window_hn_moment_bound_of_projected_defect p x
    hMfull hMtail ht hx hfull F hF hforce htail
  have hM : 0 ≤ Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2) :=
    Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x) ≤
        ENNReal.ofReal ((Real.sqrt (2 * Mfull ^ 2 + 2 * Mtail ^ 2)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using huniform C hC s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht (hx C hC) hM hbound

set_option maxHeartbeats 1000000 in
-- reason: composing the projected-defect tail estimate with the projected Duhamel bound.
/-- **X2 reduction to a full Stone-flow moment bound.**  If the exact Stone flow
obeys a weighted Hermite moment bound at order `2k + 2 L`, then the windowed
family satisfies `IsUniformWindowMomentBound` with an explicit constant, and the
separate projected-defect decay hypothesis is not needed. -/
theorem phi4_window_hn_moment_bound_of_full_moment
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2)) :
    IsUniformWindowMomentBound p x k t
      (Real.sqrt (2 * Mfull ^ 2 +
        2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
          phi4LadderConst p 0) * Mfull * t) ^ 2)) := by
  set L := phi4LadderOrder p
  set m := 2 * k + L
  set K : ℝ := Real.sqrt (4 * (2 : ℝ) ^ L * phi4LadderConst p 0)
  set Mtail : ℝ := K * Mfull * t
  have hMtail : 0 ≤ Mtail := by
    unfold Mtail
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hMfull) ht
  let F : ℕ → ℝ := fun C =>
    Real.sqrt (4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 /
      (C + 1 : ℝ) ^ m)
  have hF : ∀ C : ℕ, 0 ≤ F C := fun C => Real.sqrt_nonneg _
  have hforce : ∀ (C : ℕ) (hC : 4 ≤ C), ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C (hx C hC)⟩⟩) -
        BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F C := by
    intro C hC s hs
    have hu_dom : (innerSelfAdjoint p).stoneU s x ∈
        (innerSelfAdjoint p).domain :=
      (innerSelfAdjoint p).stoneU_mem_domain s
        ⟨x, polyWindow_le_domain p C (hx C hC)⟩
    have h := projected_defect_le_of_hn_moment p C k hC hu_dom hMfull (hfull s hs)
    simpa [F, L, m] using h
  have htail : ∀ (C : ℕ) (hC : 4 ≤ C),
      (C + 1 : ℝ) ^ m * (F C * t) ^ 2 ≤ Mtail ^ 2 := by
    intro C hC
    have hrad : 0 ≤
        4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 /
          (C + 1 : ℝ) ^ m := by
      apply div_nonneg
      · have h1 : 0 ≤ 4 * (2 : ℝ) ^ L := by positivity
        have h2 : 0 ≤ 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 :=
          mul_nonneg h1 (phi4LadderConst_nonneg p 0)
        exact mul_nonneg h2 (sq_nonneg Mfull)
      · positivity
    have hF_sq : (F C) ^ 2 =
        4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 /
          (C + 1 : ℝ) ^ m := by
      dsimp only [F]
      rw [Real.sq_sqrt hrad]
    have hpos : (C + 1 : ℝ) ≠ 0 := by positivity
    have hEq : (C + 1 : ℝ) ^ m * (F C * t) ^ 2 = Mtail ^ 2 := by
      calc (C + 1 : ℝ) ^ m * (F C * t) ^ 2
          = (C + 1 : ℝ) ^ m * ((F C) ^ 2 * t ^ 2) := by ring
        _ = (C + 1 : ℝ) ^ m *
              ((4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 /
                (C + 1 : ℝ) ^ m) * t ^ 2) := by rw [hF_sq]
        _ = 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2 := by
              field_simp [hpos]
        _ = Mtail ^ 2 := by
              have hrad0 : 0 ≤ 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 :=
                mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by norm_num) L))
                  (phi4LadderConst_nonneg p 0)
              simp only [Mtail, K]
              rw [mul_pow, mul_pow, Real.sq_sqrt hrad0]
    exact le_of_eq hEq
  have hfull_low : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2) := by
    intro s hs
    exact (hn_mono (by omega : 2 * k + phi4LadderOrder p ≤
      2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x)).trans (hfull s hs)
  have huniform := phi4_window_hn_moment_bound_of_projected_defect p x
    hMfull hMtail ht hx hfull_low F hF hforce htail
  simpa [Mtail, K, L] using huniform

/-- **X2 uniform window moment bound from the named full-moment input.** -/
theorem phi4_window_hn_moment_bound_of_fullStoneFlowMomentBound
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : IsFullStoneFlowMomentBound p x k t Mfull) :
    IsUniformWindowMomentBound p x k t
      (Real.sqrt (2 * Mfull ^ 2 +
        2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
          phi4LadderConst p 0) * Mfull * t) ^ 2)) :=
  phi4_window_hn_moment_bound_of_full_moment p x hMfull ht hx hfull

/-- **X2 decaying cutoff rate from a full Stone-flow moment bound.** -/
theorem phi4_window_cutoff_rate_of_full_moment
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2))
    {C : ℕ} (hC : 4 ≤ C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
            phi4LadderConst p 0) * Mfull * t) ^ 2) /
        (C + 1 : ℝ) ^ k * t := by
  have huniform := phi4_window_hn_moment_bound_of_full_moment p x
    hMfull ht hx hfull
  have hM : 0 ≤ Real.sqrt (2 * Mfull ^ 2 +
      2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0) * Mfull * t) ^ 2) := Real.sqrt_nonneg _
  exact phi4_window_cutoff_rate_uniform p x hM ht huniform hC (hx C hC)

/-- **X2 cutoff rate from the named full Stone-flow moment input (`G-X2-1`).** -/
theorem phi4_window_cutoff_rate_of_fullStoneFlowMomentBound
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : IsFullStoneFlowMomentBound p x k t Mfull)
    {C : ℕ} (hC : 4 ≤ C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
            phi4LadderConst p 0) * Mfull * t) ^ 2) /
        (C + 1 : ℝ) ^ k * t :=
  phi4_window_cutoff_rate_of_full_moment p x hMfull ht hx hfull hC

set_option maxHeartbeats 1000000 in
-- reason: composing the fixed-window projected-defect tail estimate with Duhamel.
/-- **X2 reduction to a full Stone-flow moment bound (fixed window).** -/
theorem phi4_window_hn_moment_bound_at_of_full_moment
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t) (hC : 4 ≤ C)
    (hx : x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2)) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s) ≤
          ENNReal.ofReal (2 * Mfull ^ 2 +
            2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
              phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2)) := by
  set L := phi4LadderOrder p
  set m := 2 * k + L
  let F : ℝ := Real.sqrt (4 * (2 : ℝ) ^ L * phi4LadderConst p 0 *
    Mfull ^ 2 / (C + 1 : ℝ) ^ m)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hforce : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C hx⟩⟩) -
        BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F := by
    intro s hs
    have hu_dom : (innerSelfAdjoint p).stoneU s x ∈
        (innerSelfAdjoint p).domain :=
      (innerSelfAdjoint p).stoneU_mem_domain s
        ⟨x, polyWindow_le_domain p C hx⟩
    have h := projected_defect_le_of_hn_moment p C k hC hu_dom hMfull (hfull s hs)
    simpa [F, L, m] using h
  have hfull_low : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2) := by
    intro s hs
    exact (hn_mono (by omega : 2 * k + phi4LadderOrder p ≤
      2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x)).trans (hfull s hs)
  have hbound := phi4_window_hn_moment_bound_at_of_projected_defect p x
    hMfull hF ht hx hfull_low hforce
  have hrad : 0 ≤ 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 /
      (C + 1 : ℝ) ^ m := by
    apply div_nonneg
    · have h1 : 0 ≤ 4 * (2 : ℝ) ^ L := by positivity
      have h2 : 0 ≤ 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 :=
        mul_nonneg h1 (phi4LadderConst_nonneg p 0)
      exact mul_nonneg h2 (sq_nonneg Mfull)
    · positivity
  have hF_sq : F ^ 2 = 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 *
      Mfull ^ 2 / (C + 1 : ℝ) ^ m := by
    dsimp only [F]
    rw [Real.sq_sqrt hrad]
  have hterm : (C + 1 : ℝ) ^ m * (F * t) ^ 2 =
      4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2 := by
    have hpos : (C + 1 : ℝ) ≠ 0 := by positivity
    calc (C + 1 : ℝ) ^ m * (F * t) ^ 2
        = (C + 1 : ℝ) ^ m * (F ^ 2 * t ^ 2) := by ring
      _ = (C + 1 : ℝ) ^ m *
            ((4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 /
              (C + 1 : ℝ) ^ m) * t ^ 2) := by rw [hF_sq]
      _ = 4 * (2 : ℝ) ^ L * phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2 := by
            field_simp [hpos]
  intro s hs
  have h := hbound s hs
  simpa [m, L, hterm] using h

/-- **X2 `C`-uniform return-probability error.**  The observable error inherits the
decaying rate `O((C + 1)^{-k} t)` from `phi4_window_cutoff_rate_uniform`. -/
theorem phi4_window_return_prob_error_uniform (p : Parameters) (x : L2d 4) {k : ℕ}
    {t M : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (huniform : IsUniformWindowMomentBound p x k t M)
    {C : ℕ} (hC : 4 ≤ C) (hx : x ∈ polyWindow 4 C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x) ≤ ENNReal.ofReal (M ^ 2) :=
    fun s hs => huniform C hC s hs
  have h := phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound
  simpa [phi4WindowTrajectory] using h

/-- **X2 return-probability error from a full Stone-flow moment bound.** -/
theorem phi4_window_return_prob_error_of_full_moment
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2))
    {C : ℕ} (hC : 4 ≤ C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
            phi4LadderConst p 0) * Mfull * t) ^ 2) /
        (C + 1 : ℝ) ^ k * t) := by
  have huniform := phi4_window_hn_moment_bound_of_full_moment p x
    hMfull ht hx hfull
  have hM : 0 ≤ Real.sqrt (2 * Mfull ^ 2 +
      2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0) * Mfull * t) ^ 2) := Real.sqrt_nonneg _
  exact phi4_window_return_prob_error_uniform p x hM ht huniform hC (hx C hC)

/-- **X2 return-probability error from the named full-moment input (`G-X2-1`).** -/
theorem phi4_window_return_prob_error_of_fullStoneFlowMomentBound
    (p : Parameters) (x : L2d 4) {k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hfull : IsFullStoneFlowMomentBound p x k t Mfull)
    {C : ℕ} (hC : 4 ≤ C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (Real.sqrt (4 * (2 : ℝ) ^ phi4LadderOrder p *
            phi4LadderConst p 0) * Mfull * t) ^ 2) /
        (C + 1 : ℝ) ^ k * t) :=
  phi4_window_return_prob_error_of_full_moment p x hMfull ht hx hfull hC

set_option maxHeartbeats 1000000 in
-- reason: combining the exponential Taylor series with the bounded window generator.
/-- The finite Taylor partial sums of the compressed window generator converge to the
windowed flow. -/
theorem phi4_window_taylorPartial_tendsto_flow
    (p : Parameters) (x : L2d 4) (C : ℕ) (s : ℝ) :
    Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) •
          (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ n) x))
      atTop (𝓝 (phi4WindowTrajectory p x C s)) := by
  set B : L2d 4 →L[ℂ] L2d 4 :=
    BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C)
  let A : L2d 4 →L[ℂ] L2d 4 := (-Complex.I * (s : ℂ)) • B
  have hA : (s : ℂ) • ((-Complex.I) • B) = A := by
    dsimp only [A]
    rw [smul_smul]
    congr 1
    ring
  have hflow : phi4WindowTrajectory p x C s = NormedSpace.exp A x := by
    unfold phi4WindowTrajectory BookProof.BrstLeakage.flow
    change NormedSpace.exp ((s : ℂ) • ((-Complex.I) • B)) x = NormedSpace.exp A x
    rw [hA]
  have hsumCLM : Summable (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n)) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := L2d 4 →L[ℂ] L2d 4) A
  let f : ℕ → L2d 4 := fun n => ((((n.factorial : ℂ)⁻¹) • A ^ n) x)
  have hsumF : Summable f :=
    hsumCLM.mapL (ContinuousLinearMap.apply ℂ (L2d 4) x)
  have hspace : NormedSpace.exp A x = ∑' n : ℕ, f n := by
    have hexp : NormedSpace.exp A =
        ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n) := by
      simpa using congrFun (NormedSpace.exp_eq_tsum ℂ) A
    rw [hexp]
    exact (ContinuousLinearMap.apply ℂ (L2d 4) x).map_tsum hsumCLM
  have hterm : ∀ n : ℕ, f n =
      (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((B ^ n) x) := by
    intro n
    dsimp only [f, A]
    rw [smul_pow]
    simp only [ContinuousLinearMap.smul_apply, smul_smul, div_eq_mul_inv]
    rw [mul_comm]
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, f n) =
      ∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((B ^ n) x) := by
    intro N
    exact Finset.sum_congr rfl fun n _ => hterm n
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n)
      atTop (𝓝 (NormedSpace.exp A x)) := by
    rw [hspace]
    exact hsumF.hasSum.tendsto_sum_nat
  have hfun : (fun N : ℕ =>
      ∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) •
          (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ n) x)) =
      fun N : ℕ => ∑ n ∈ Finset.range N, f n := by
    funext N
    rw [← hpartial N]
  rw [hflow, hfun]
  exact htend

/-- The scalar Taylor majorant for the windowed Hermite moment at degree `2*k`. -/
noncomputable def phi4WindowTaylorMajorant
    (p : Parameters) (x : L2d 4) (k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (t ^ n / (n.factorial : ℝ)) *
    Real.sqrt ((∏ j ∈ Finset.range n,
      ENNReal.ofReal (phi4LadderConst p
        (2 * k + phi4LadderOrder p + j * phi4LadderOrder p))) *
      hn (2 * k + phi4LadderOrder p + n * phi4LadderOrder p) x).toReal

private lemma phi4WindowTaylorMajorant_nonneg
    (p : Parameters) (x : L2d 4) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ phi4WindowTaylorMajorant p x k t n := by
  unfold phi4WindowTaylorMajorant
  refine mul_nonneg (div_nonneg (pow_nonneg ht n) ?_) (Real.sqrt_nonneg _)
  positivity

set_option maxHeartbeats 1000000 in
-- reason: combining the Taylor partial-sum bound, convergence, and scalar summability.
/-- **X2 Taylor majorant reduction on a fixed window.**  If the scalar Taylor majorant
at time `t` is summable, then the windowed trajectory on `polyWindow 4 C` obeys the
weighted Hermite moment bound with constant equal to the majorant sum. -/
theorem phi4_window_hn_moment_bound_at_of_taylor_majorant
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hmaj : Summable (phi4WindowTaylorMajorant p x k t)) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal ((∑' n : ℕ, phi4WindowTaylorMajorant p x k t n) ^ 2) := by
  set m := 2 * k + phi4LadderOrder p
  set S : ℝ := ∑' n : ℕ, phi4WindowTaylorMajorant p x k t n
  let B : L2d 4 →L[ℂ] L2d 4 :=
    BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C)
  intro s hs
  let approx : ℕ → L2d 4 := fun N =>
    ∑ n ∈ Finset.range N,
      (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((B ^ n) x)
  have hmem : ∀ N, approx N ∈ polyWindow 4 C := by
    intro N
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    exact truncGen_pow_mem p C hx n
  have hconv : Tendsto approx atTop (𝓝 (phi4WindowTrajectory p x C s)) := by
    simpa [approx, B] using phi4_window_taylorPartial_tendsto_flow p x C s
  have hcont : Tendsto (fun N => Real.sqrt (hn m (approx N)).toReal) atTop
      (𝓝 (Real.sqrt (hn m (phi4WindowTrajectory p x C s)).toReal)) :=
    tendsto_sqrt_hn_of_polyWindow (d := 4) (by norm_num) m C hmem
      (phi4WindowTrajectory_mem p x C s hx) hconv
  have hpartial : ∀ N : ℕ,
      Real.sqrt (hn m (approx N)).toReal ≤ S := by
    intro N
    have h1 := phi4_window_taylorPartial_hn_le p C m N hx s
    have h1' : Real.sqrt (hn m (approx N)).toReal ≤
        ∑ n ∈ Finset.range N,
          (|s| ^ n / (n.factorial : ℝ)) *
            Real.sqrt ((∏ j ∈ Finset.range n,
              ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
              hn (m + n * phi4LadderOrder p) x).toReal := by
      simpa [approx, B] using h1
    have h2 : (∑ n ∈ Finset.range N,
          (|s| ^ n / (n.factorial : ℝ)) *
            Real.sqrt ((∏ j ∈ Finset.range n,
              ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
              hn (m + n * phi4LadderOrder p) x).toReal) ≤
        ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k s n := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold phi4WindowTaylorMajorant
      rw [abs_of_nonneg hs.1]
    have h2' : ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k s n ≤
        ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k t n := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold phi4WindowTaylorMajorant
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      refine div_le_div_of_nonneg_right ?_ ?_
      · exact pow_le_pow_left₀ hs.1 hs.2 n
      · positivity
    have h3 : ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k t n ≤ S :=
      hmaj.sum_le_tsum (Finset.range N)
        (fun n _ => phi4WindowTaylorMajorant_nonneg p x k ht n)
    exact h1'.trans (h2.trans (h2'.trans h3))
  have hle : Real.sqrt (hn m (phi4WindowTrajectory p x C s)).toReal ≤ S :=
    le_of_tendsto hcont (Filter.eventually_atTop.mpr ⟨0, fun N _ => hpartial N⟩)
  have hsq : Real.sqrt (hn m (phi4WindowTrajectory p x C s)).toReal ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hof := ENNReal.ofReal_le_ofReal hsq
  rw [ofReal_sq_sqrt_hn (d := 4) (by norm_num) m C
    (phi4WindowTrajectory_mem p x C s hx)] at hof
  simpa [m] using hof

set_option maxHeartbeats 1000000 in
-- reason: combining the Taylor partial-sum bound, convergence, and scalar summability.
/-- **X2 Taylor majorant reduction.**  If the scalar Taylor majorant at time `t` is
summable, then the windowed trajectory obeys a `C`-uniform weighted Hermite moment
bound, with constant equal to the majorant sum. -/
theorem phi4_window_hn_moment_bound_of_taylor_majorant
    (p : Parameters) (x : L2d 4) {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hmaj : Summable (phi4WindowTaylorMajorant p x k t)) :
    IsUniformWindowMomentBound p x k t
      (∑' n : ℕ, phi4WindowTaylorMajorant p x k t n) := by
  intro C hC s hs
  set m := 2 * k + phi4LadderOrder p
  set S : ℝ := ∑' n : ℕ, phi4WindowTaylorMajorant p x k t n
  have hSnonneg : 0 ≤ S :=
    tsum_nonneg fun n => phi4WindowTaylorMajorant_nonneg p x k ht n
  let B : L2d 4 →L[ℂ] L2d 4 :=
    BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C)
  let approx : ℕ → L2d 4 := fun N =>
    ∑ n ∈ Finset.range N,
      (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((B ^ n) x)
  have hmem : ∀ N, approx N ∈ polyWindow 4 C := by
    intro N
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    exact truncGen_pow_mem p C (hx C hC) n
  have hconv : Tendsto approx atTop (𝓝 (phi4WindowTrajectory p x C s)) := by
    simpa [approx, B] using phi4_window_taylorPartial_tendsto_flow p x C s
  have hcont : Tendsto (fun N => Real.sqrt (hn m (approx N)).toReal) atTop
      (𝓝 (Real.sqrt (hn m (phi4WindowTrajectory p x C s)).toReal)) :=
    tendsto_sqrt_hn_of_polyWindow (d := 4) (by norm_num) m C hmem
      (phi4WindowTrajectory_mem p x C s (hx C hC)) hconv
  have hpartial : ∀ N : ℕ,
      Real.sqrt (hn m (approx N)).toReal ≤ S := by
    intro N
    have h1 := phi4_window_taylorPartial_hn_le p C m N (hx C hC) s
    have h1' : Real.sqrt (hn m (approx N)).toReal ≤
        ∑ n ∈ Finset.range N,
          (|s| ^ n / (n.factorial : ℝ)) *
            Real.sqrt ((∏ j ∈ Finset.range n,
              ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
              hn (m + n * phi4LadderOrder p) x).toReal := by
      simpa [approx, B] using h1
    have h2 : (∑ n ∈ Finset.range N,
          (|s| ^ n / (n.factorial : ℝ)) *
            Real.sqrt ((∏ j ∈ Finset.range n,
              ENNReal.ofReal (phi4LadderConst p (m + j * phi4LadderOrder p))) *
              hn (m + n * phi4LadderOrder p) x).toReal) ≤
        ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k s n := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold phi4WindowTaylorMajorant
      rw [abs_of_nonneg hs.1]
    have h2' : ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k s n ≤
        ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k t n := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold phi4WindowTaylorMajorant
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      refine div_le_div_of_nonneg_right ?_ ?_
      · exact pow_le_pow_left₀ hs.1 hs.2 n
      · positivity
    have h3 : ∑ n ∈ Finset.range N, phi4WindowTaylorMajorant p x k t n ≤ S :=
      hmaj.sum_le_tsum (Finset.range N)
        (fun n _ => phi4WindowTaylorMajorant_nonneg p x k ht n)
    exact h1'.trans (h2.trans (h2'.trans h3))
  have hle : Real.sqrt (hn m (phi4WindowTrajectory p x C s)).toReal ≤ S :=
    le_of_tendsto hcont (Filter.eventually_atTop.mpr ⟨0, fun N _ => hpartial N⟩)
  have hsq : Real.sqrt (hn m (phi4WindowTrajectory p x C s)).toReal ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hof := ENNReal.ofReal_le_ofReal hsq
  rw [ofReal_sq_sqrt_hn (d := 4) (by norm_num) m C
    (phi4WindowTrajectory_mem p x C s (hx C hC))] at hof
  simpa [m] using hof

/-- **X2 Taylor majorant cutoff corollary.** -/
theorem phi4_window_cutoff_rate_of_taylor_majorant
    (p : Parameters) (x : L2d 4) {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hmaj : Summable (phi4WindowTaylorMajorant p x k t))
    {C : ℕ} (hC : 4 ≤ C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        (∑' n : ℕ, phi4WindowTaylorMajorant p x k t n) /
        (C + 1 : ℝ) ^ k * t := by
  have huniform := phi4_window_hn_moment_bound_of_taylor_majorant p x ht hx hmaj
  have hM : 0 ≤ ∑' n : ℕ, phi4WindowTaylorMajorant p x k t n :=
    tsum_nonneg fun n => phi4WindowTaylorMajorant_nonneg p x k ht n
  exact phi4_window_cutoff_rate_uniform p x hM ht huniform hC (hx C hC)

/-- **X2 Taylor majorant return-probability corollary.** -/
theorem phi4_window_return_prob_error_of_taylor_majorant
    (p : Parameters) (x : L2d 4) {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hmaj : Summable (phi4WindowTaylorMajorant p x k t))
    {C : ℕ} (hC : 4 ≤ C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        (∑' n : ℕ, phi4WindowTaylorMajorant p x k t n) /
        (C + 1 : ℝ) ^ k * t) := by
  have huniform := phi4_window_hn_moment_bound_of_taylor_majorant p x ht hx hmaj
  have hM : 0 ≤ ∑' n : ℕ, phi4WindowTaylorMajorant p x k t n :=
    tsum_nonneg fun n => phi4WindowTaylorMajorant_nonneg p x k ht n
  exact phi4_window_return_prob_error_uniform p x hM ht huniform hC (hx C hC)

set_option maxHeartbeats 1000000 in
-- reason: composing the window-flow derivative with the weighted Hermite Gronwall estimate.
/-- **X2 Grönwall reduction.**  If the compressed window generator satisfies the
same-index weighted Hermite estimate `√(hn m (T_C w_C s)) ≤ K √(hn m (w_C s))`
with a constant `K` independent of `C`, then the windowed trajectory obeys the
`C`-uniform moment bound `M = √(hn m x) exp (K t)`. -/
theorem phi4_window_hn_moment_bound_at_generator_estimate
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t K : ℝ}
    (hK : 0 ≤ K) (hx : x ∈ polyWindow 4 C)
    (hgen : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (phi4WindowTrajectory p x C s))).toReal ≤
      K * Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s)).toReal) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal ((Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
          Real.exp (K * t)) ^ 2) := by
  intro s hs
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  let hV : V ≤ T.domain := polyWindow_le_domain p C
  let B : L2d 4 →L[ℂ] L2d 4 := BookProof.BrstUnboundedLeakage.truncGen T V hV
  let w : ℝ → L2d 4 := fun r => phi4WindowTrajectory p x C r
  have hxV : x ∈ V := hx
  have hwV : ∀ r, w r ∈ V := fun r => phi4WindowTrajectory_mem p x C r hxV
  have hBV : ∀ r, B (w r) ∈ V := by
    intro r
    change BookProof.BrstUnboundedLeakage.projOp V
      (BookProof.BrstUnboundedLeakage.opProj T V hV (w r)) ∈ V
    exact BookProof.BrstUnboundedLeakage.projOp_apply_mem V _
  have hderiv : ∀ r, HasDerivAt w ((-Complex.I) • B (w r)) r := by
    intro r
    have hflow := hasDerivAt_flow B x r
    simpa [w, phi4WindowTrajectory, B, T, V, hV] using hflow
  have hgen' : ∀ r ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p) (B (w r))).toReal ≤
        K * Real.sqrt (hn (2 * k + phi4LadderOrder p) (w r)).toReal :=
    fun r hr => hgen r hr
  have hgron := sqrt_hn_trajectory_le_exp (d := 4) (by norm_num)
    (2 * k + phi4LadderOrder p) C
    (T := B) (w := w) (w' := fun r => (-Complex.I) • B (w r))
    (t := t) (K := K) hwV hBV hderiv (fun r => rfl) hgen' s hs
  have hw0 : w 0 = x := by simp [w, phi4WindowTrajectory, BookProof.BrstLeakage.flow]
  have hexp_le : Real.exp (K * s) ≤ Real.exp (K * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK)
  have hle : Real.sqrt (hn (2 * k + phi4LadderOrder p) (w s)).toReal ≤
      Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal * Real.exp (K * t) := by
    calc Real.sqrt (hn (2 * k + phi4LadderOrder p) (w s)).toReal
        ≤ Real.sqrt (hn (2 * k + phi4LadderOrder p) (w 0)).toReal *
            Real.exp (K * s) := hgron
      _ = Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
            Real.exp (K * s) := by rw [hw0]
      _ ≤ Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
            Real.exp (K * t) := by
          exact mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hof := ENNReal.ofReal_le_ofReal hsq
  rw [ofReal_sq_sqrt_hn (d := 4) (by norm_num) (2 * k + phi4LadderOrder p) C
    (hwV s)] at hof
  simpa [w] using hof

/-- **X2 Grönwall reduction (all windows).** -/
theorem phi4_window_hn_moment_bound_of_generator_estimate
    (p : Parameters) (x : L2d 4) {k : ℕ} {t K : ℝ}
    (hK : 0 ≤ K)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hgen : ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (phi4WindowTrajectory p x C s))).toReal ≤
      K * Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s)).toReal) :
    IsUniformWindowMomentBound p x k t
      (Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal * Real.exp (K * t)) := by
  intro C hC s hs
  exact phi4_window_hn_moment_bound_at_generator_estimate p x hK (hx C hC)
    (fun r hr => hgen C hC r hr) s hs

/-- The `j`-th power of the window generator has a constant `hn 0` moment along the
windowed trajectory: it equals the `hn 0` moment of the initial vector. -/
theorem phi4_window_generator_power_moment_eq (p : Parameters) (x : L2d 4) (C j : ℕ) (s : ℝ) :
    hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
      (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
        (phi4WindowTrajectory p x C s)) =
      hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
        (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) x) := by
  set T := innerSelfAdjoint p
  set V := polyWindow 4 C
  let hV : V ≤ T.domain := polyWindow_le_domain p C
  let B : L2d 4 →L[ℂ] L2d 4 := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hself : IsSelfAdjoint B :=
    BookProof.BrstUnboundedLeakage.truncGen_isSelfAdjoint T V hV
  have hcomm : Commute B (B ^ j) := (Commute.refl B).pow_right j
  have hflow : phi4WindowTrajectory p x C s = BookProof.BrstLeakage.flow B s x := by
    simp [phi4WindowTrajectory, B, T, V]
  have hnorm : ‖(B ^ j) (phi4WindowTrajectory p x C s)‖ = ‖(B ^ j) x‖ := by
    rw [hflow]
    exact BookProof.BrstLeakage.norm_omega_flow_eq hself hcomm s x
  have hcongr : hn 0 ((B ^ j) (phi4WindowTrajectory p x C s)) =
      hn 0 ((B ^ j) x) := by
    rw [hn_zero_eq, hn_zero_eq]
    exact congrArg (fun r : ℝ => ENNReal.ofReal (r ^ 2)) hnorm
  simpa [B, T, V, hV] using hcongr

set_option maxHeartbeats 1000000 in
-- reason: combining the C-uniform power bound with flow norm conservation and window
-- coercivity.
/-- Fixed-vector coercivity step: if the weighted Hermite moment is bounded by finitely
many truncated-generator moments at one trajectory point, then the same uniform moment
bound holds at that point. -/
private theorem phi4_window_hn_moment_bound_at_of_coercive_value
    (p : Parameters) (x : L2d 4) {C k : ℕ} {A : ℝ} {q : ℕ}
    (hA : 0 ≤ A) (hx : x ∈ polyWindow 4 C) (s : ℝ)
    (hcoerc_s : hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s) ≤
      ENNReal.ofReal A * ∑ j ∈ Finset.range q,
        hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
            (phi4WindowTrajectory p x C s))) :
    hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
      ENNReal.ofReal ((Real.sqrt (A * ∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) := by
  set T := innerSelfAdjoint p
  set m := 2 * k + phi4LadderOrder p
  have hHj : ∀ j : ℕ, hn (j * phi4LadderOrder p) x ≠ ⊤ :=
    fun j => hn_ne_top_of_mem_polyWindow (d := 4) (by norm_num) _ C hx
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal := by
    refine Finset.sum_nonneg fun j hj => ?_
    refine mul_nonneg ?_ ENNReal.toReal_nonneg
    exact Finset.prod_nonneg fun i hi => phi4LadderConst_nonneg p _
  have hsq : (Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal)) ^ 2 =
      A * ∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal :=
    Real.sq_sqrt (mul_nonneg hA hsum_nonneg)
  set V := polyWindow 4 C
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  let B : L2d 4 →L[ℂ] L2d 4 := BookProof.BrstUnboundedLeakage.truncGen T V hV
  let w : ℝ → L2d 4 := fun r => phi4WindowTrajectory p x C r
  have hxV : x ∈ V := hx
  have hself : IsSelfAdjoint B :=
    BookProof.BrstUnboundedLeakage.truncGen_isSelfAdjoint T V hV
  have h1 : hn m (w s) ≤
      ENNReal.ofReal A * ∑ j ∈ Finset.range q, hn 0 ((B ^ j) (w s)) :=
    by simpa [m, B, T, V, hV] using hcoerc_s
  have hnorm_j : ∀ j ∈ Finset.range q,
      hn 0 ((B ^ j) (w s)) = ENNReal.ofReal (‖(B ^ j) x‖ ^ 2) := by
    intro j hj
    have hcomm : Commute B (B ^ j) := (Commute.refl B).pow_right j
    have hfloww : w s = BookProof.BrstLeakage.flow B s x := by
      simp [w, phi4WindowTrajectory, B, T, V]
    have hnorm : ‖(B ^ j) (w s)‖ = ‖(B ^ j) x‖ := by
      rw [hfloww]
      exact BookProof.BrstLeakage.norm_omega_flow_eq hself hcomm s x
    rw [hn_zero_eq, hnorm]
  have hpow_j : ∀ j ∈ Finset.range q,
      hn 0 ((B ^ j) (w s)) ≤ ENNReal.ofReal
        ((∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal) :=
    by
    intro j hj
    have hpow := hn_truncGen_pow_le p C 0 j hxV
    have hpow' : hn 0 ((B ^ j) x) ≤
        (∏ i ∈ Finset.range j,
          ENNReal.ofReal (phi4LadderConst p (i * phi4LadderOrder p))) *
          hn (j * phi4LadderOrder p) x := by
      simpa [B, T, V, hV] using hpow
    have hP : (∏ i ∈ Finset.range j,
        ENNReal.ofReal (phi4LadderConst p (i * phi4LadderOrder p))) =
        ENNReal.ofReal (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) := by
      rw [ENNReal.ofReal_prod_of_nonneg]
      intro i hi
      exact phi4LadderConst_nonneg p _
    have hH : hn (j * phi4LadderOrder p) x =
        ENNReal.ofReal ((hn (j * phi4LadderOrder p) x).toReal) :=
      (ENNReal.ofReal_toReal (hHj j)).symm
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p) :=
      Finset.prod_nonneg fun i hi => phi4LadderConst_nonneg p _
    rw [hnorm_j j hj, ← hn_zero_eq ((B ^ j) x)]
    calc hn 0 ((B ^ j) x)
        ≤ (∏ i ∈ Finset.range j,
            ENNReal.ofReal (phi4LadderConst p (i * phi4LadderOrder p))) *
            hn (j * phi4LadderOrder p) x := hpow'
      _ = ENNReal.ofReal (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            hn (j * phi4LadderOrder p) x := by rw [hP]
      _ = ENNReal.ofReal (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            ENNReal.ofReal ((hn (j * phi4LadderOrder p) x).toReal) :=
          congrArg (fun z => ENNReal.ofReal (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) * z) hH
      _ = ENNReal.ofReal ((∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal) := by
          rw [← ENNReal.ofReal_mul hprod_nonneg]
  have hsum_le : ∑ j ∈ Finset.range q, hn 0 ((B ^ j) (w s)) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal) := by
    have hnn : ∀ j ∈ Finset.range q,
        0 ≤ (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal := by
      intro j hj
      refine mul_nonneg ?_ ENNReal.toReal_nonneg
      exact Finset.prod_nonneg fun i hi => phi4LadderConst_nonneg p _
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_le_sum hpow_j
  have h2 : hn m (w s) ≤ ENNReal.ofReal A * ENNReal.ofReal
      (∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal) := by
    calc hn m (w s)
        ≤ ENNReal.ofReal A * ∑ j ∈ Finset.range q, hn 0 ((B ^ j) (w s)) := h1
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (∑ j ∈ Finset.range q,
            (∏ i ∈ Finset.range j,
              phi4LadderConst p (i * phi4LadderOrder p)) *
              (hn (j * phi4LadderOrder p) x).toReal) := by
          gcongr
  rw [← ENNReal.ofReal_mul hA] at h2
  simpa [m, w, hsq] using h2

/-- **X2 coercivity reduction.**  If a `C`-uniform static window inequality bounds the
weighted Hermite moment by finitely many truncated-generator moments of the same vector,
then the windowed trajectory obeys the `C`-uniform moment bound.  The proof keeps the
finitely many generator moments along the orbit by norm conservation of the unitary
truncated flow, and bounds the initial generator moments uniformly in `C` by
`hn_truncGen_pow_le`. -/
theorem phi4_window_hn_moment_bound_at_of_coercive
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t A : ℝ} {q : ℕ}
    (hA : 0 ≤ A) (hx : x ∈ polyWindow 4 C)
    (hcoerc : ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) v)) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal ((Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) :=
  fun s _ => phi4_window_hn_moment_bound_at_of_coercive_value p x hA hx s
    (hcoerc (phi4WindowTrajectory p x C s)
      (phi4WindowTrajectory_mem p x C s hx))

/-- **X2 trajectory coercivity reduction.**  It is enough to assume the coercivity
inequality along the windowed trajectory itself; no uniform bound over the whole window
is needed.  The generator-power moments along the trajectory are still replaced by the
initial generator moments. -/
theorem phi4_window_hn_moment_bound_at_of_trajectory_coercive
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t A : ℝ} {q : ℕ}
    (hA : 0 ≤ A) (hx : x ∈ polyWindow 4 C)
    (hcoerc : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
              (phi4WindowTrajectory p x C s))) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal ((Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) := by
  intro s hs
  refine phi4_window_hn_moment_bound_at_of_coercive_value p x hA hx s ?_
  have hsum : ∑ j ∈ Finset.range q,
      hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
        (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
          (phi4WindowTrajectory p x C s)) =
      ∑ j ∈ Finset.range q,
        hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) x) := by
    apply Finset.sum_congr rfl
    intro j _
    exact phi4_window_generator_power_moment_eq p x C j s
  exact hsum ▸ hcoerc s hs

/-- **X2 coercivity reduction (all windows).** -/
theorem phi4_window_hn_moment_bound_of_coercive
    (p : Parameters) (x : L2d 4) {k : ℕ} {t A : ℝ} {q : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hcoerc : ∀ C : ℕ, 4 ≤ C → ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) v)) :
    IsUniformWindowMomentBound p x k t
      (Real.sqrt (A * ∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal)) := by
  intro C hC s hs
  exact phi4_window_hn_moment_bound_at_of_coercive p x hA (hx C hC)
    (fun v hv => hcoerc C hC v hv) s hs

/-- **X2 trajectory coercivity reduction (all windows).**  The coercivity inequality
is assumed only at the trajectory points `w_C(s)` for every window `C`. -/
theorem phi4_window_hn_moment_bound_of_trajectory_coercive
    (p : Parameters) (x : L2d 4) {k : ℕ} {t A : ℝ} {q : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hcoerc : ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
              (phi4WindowTrajectory p x C s))) :
    IsUniformWindowMomentBound p x k t
      (Real.sqrt (A * ∑ j ∈ Finset.range q,
        (∏ i ∈ Finset.range j,
          phi4LadderConst p (i * phi4LadderOrder p)) *
          (hn (j * phi4LadderOrder p) x).toReal)) := by
  intro C hC s hs
  exact phi4_window_hn_moment_bound_at_of_trajectory_coercive p x hA (hx C hC)
    (fun r hr => hcoerc C hC r hr) s hs

/-- **X2 Grönwall cutoff corollary.**  From a `C`-uniform instantaneous generator
estimate along the window trajectory, the cutoff flow error decays as
`O((C + 1)^{-k} t)` with `M = √(hn m x) exp (K t)`. -/
theorem phi4_window_cutoff_rate_of_generator_estimate
    (p : Parameters) (x : L2d 4) {k : ℕ} {t K : ℝ}
    (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hgen : ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (phi4WindowTrajectory p x C s))).toReal ≤
      K * Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s)).toReal)
    {C : ℕ} (hC : 4 ≤ C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal * Real.exp (K * t)) /
        (C + 1 : ℝ) ^ k * t := by
  have huniform := phi4_window_hn_moment_bound_of_generator_estimate p x hK hx hgen
  have hM : 0 ≤ Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
      Real.exp (K * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  exact phi4_window_cutoff_rate_uniform p x hM ht huniform hC (hx C hC)

/-- **X2 Grönwall return-probability corollary.**  From a `C`-uniform instantaneous
generator estimate along the window trajectory, the return-probability error
decays as `O((C + 1)^{-k} t)` with `M = √(hn m x) exp (K t)`. -/
theorem phi4_window_return_prob_error_of_generator_estimate
    (p : Parameters) (x : L2d 4) {k : ℕ} {t K : ℝ}
    (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hgen : ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (phi4WindowTrajectory p x C s))).toReal ≤
      K * Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s)).toReal)
    {C : ℕ} (hC : 4 ≤ C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal * Real.exp (K * t)) /
        (C + 1 : ℝ) ^ k * t) := by
  have huniform := phi4_window_hn_moment_bound_of_generator_estimate p x hK hx hgen
  have hM : 0 ≤ Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
      Real.exp (K * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  exact phi4_window_return_prob_error_uniform p x hM ht huniform hC (hx C hC)

/-- **X2 coercivity cutoff corollary.**  From a `C`-uniform static window coercivity
inequality, the cutoff flow error decays as `O((C + 1)^{-k} t)`. -/
theorem phi4_window_cutoff_rate_of_coercive
    (p : Parameters) (x : L2d 4) {k : ℕ} {t A : ℝ} {q : ℕ}
    (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hcoerc : ∀ C : ℕ, 4 ≤ C → ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) v))
    {C : ℕ} (hC : 4 ≤ C) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) /
        (C + 1 : ℝ) ^ k * t := by
  have huniform := phi4_window_hn_moment_bound_of_coercive (t := t) p x hA hx hcoerc
  have hM : 0 ≤ Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal) := Real.sqrt_nonneg _
  exact phi4_window_cutoff_rate_uniform p x hM ht huniform hC (hx C hC)

/-- **X2 coercivity return-probability corollary.**  From a `C`-uniform static window
coercivity inequality, the return-probability error decays as `O((C + 1)^{-k} t)`. -/
theorem phi4_window_return_prob_error_of_coercive
    (p : Parameters) (x : L2d 4) {k : ℕ} {t A : ℝ} {q : ℕ}
    (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : ∀ C : ℕ, 4 ≤ C → x ∈ polyWindow 4 C)
    (hcoerc : ∀ C : ℕ, 4 ≤ C → ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) v))
    {C : ℕ} (hC : 4 ≤ C) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) /
        (C + 1 : ℝ) ^ k * t) := by
  have huniform := phi4_window_hn_moment_bound_of_coercive (t := t) p x hA hx hcoerc
  have hM : 0 ≤ Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal) := Real.sqrt_nonneg _
  exact phi4_window_return_prob_error_uniform p x hM ht huniform hC (hx C hC)

/-- **Fixed-window Grönwall cutoff corollary.** -/
theorem phi4_window_cutoff_rate_at_generator_estimate
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t K : ℝ}
    (hC : 4 ≤ C) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hgen : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (phi4WindowTrajectory p x C s))).toReal ≤
      K * Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s)).toReal) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal * Real.exp (K * t)) /
        (C + 1 : ℝ) ^ k * t := by
  have hloc := phi4_window_hn_moment_bound_at_generator_estimate p x hK hx hgen
  have hM : 0 ≤ Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
      Real.exp (K * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
            Real.exp (K * t)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window Grönwall return-probability corollary.** -/
theorem phi4_window_return_prob_error_at_generator_estimate
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t K : ℝ}
    (hC : 4 ≤ C) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hgen : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
          (polyWindow 4 C) (polyWindow_le_domain p C)
          (phi4WindowTrajectory p x C s))).toReal ≤
      K * Real.sqrt (hn (2 * k + phi4LadderOrder p)
        (phi4WindowTrajectory p x C s)).toReal) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal * Real.exp (K * t)) /
        (C + 1 : ℝ) ^ k * t) := by
  have hloc := phi4_window_hn_moment_bound_at_generator_estimate p x hK hx hgen
  have hM : 0 ≤ Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
      Real.exp (K * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (hn (2 * k + phi4LadderOrder p) x).toReal *
            Real.exp (K * t)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window static coercivity cutoff corollary.** -/
theorem phi4_window_cutoff_rate_at_of_coercive
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t A : ℝ} {q : ℕ}
    (hC : 4 ≤ C) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hcoerc : ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) v)) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) /
        (C + 1 : ℝ) ^ k * t := by
  have hloc := phi4_window_hn_moment_bound_at_of_coercive (t := t) p x hA hx hcoerc
  have hM : 0 ≤ Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal) := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (A * ∑ j ∈ Finset.range q,
            (∏ i ∈ Finset.range j,
              phi4LadderConst p (i * phi4LadderOrder p)) *
              (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound

set_option maxHeartbeats 1000000 in
-- reason: instantiating the trajectory coercivity reduction in the cutoff bound.
/-- **Fixed-window trajectory coercivity cutoff corollary.** -/
theorem phi4_window_cutoff_rate_at_of_trajectory_coercive
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t A : ℝ} {q : ℕ}
    (hC : 4 ≤ C) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hcoerc : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
              (phi4WindowTrajectory p x C s))) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) /
        (C + 1 : ℝ) ^ k * t := by
  have hloc := phi4_window_hn_moment_bound_at_of_trajectory_coercive (t := t)
    p x hA hx hcoerc
  have hM : 0 ≤ Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal) := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (A * ∑ j ∈ Finset.range q,
            (∏ i ∈ Finset.range j,
              phi4LadderConst p (i * phi4LadderOrder p)) *
              (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound

set_option maxHeartbeats 1000000 in
-- reason: instantiating the trajectory coercivity reduction in the observable bound.
/-- **Fixed-window trajectory coercivity return-probability corollary.** -/
theorem phi4_window_return_prob_error_at_of_trajectory_coercive
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t A : ℝ} {q : ℕ}
    (hC : 4 ≤ C) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hcoerc : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j)
              (phi4WindowTrajectory p x C s))) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) /
        (C + 1 : ℝ) ^ k * t) := by
  have hloc := phi4_window_hn_moment_bound_at_of_trajectory_coercive (t := t)
    p x hA hx hcoerc
  have hM : 0 ≤ Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal) := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (A * ∑ j ∈ Finset.range q,
            (∏ i ∈ Finset.range j,
              phi4LadderConst p (i * phi4LadderOrder p)) *
              (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window static coercivity return-probability corollary.** -/
theorem phi4_window_return_prob_error_at_of_coercive
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t A : ℝ} {q : ℕ}
    (hC : 4 ≤ C) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : x ∈ polyWindow 4 C)
    (hcoerc : ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p)
            (polyWindow 4 C) (polyWindow_le_domain p C)) ^ j) v)) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        (Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p (i * phi4LadderOrder p)) *
            (hn (j * phi4LadderOrder p) x).toReal)) /
        (C + 1 : ℝ) ^ k * t) := by
  have hloc := phi4_window_hn_moment_bound_at_of_coercive (t := t) p x hA hx hcoerc
  have hM : 0 ≤ Real.sqrt (A * ∑ j ∈ Finset.range q,
      (∏ i ∈ Finset.range j,
        phi4LadderConst p (i * phi4LadderOrder p)) *
        (hn (j * phi4LadderOrder p) x).toReal) := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (A * ∑ j ∈ Finset.range q,
            (∏ i ∈ Finset.range j,
              phi4LadderConst p (i * phi4LadderOrder p)) *
              (hn (j * phi4LadderOrder p) x).toReal)) ^ 2) :=
    fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window full-moment cutoff corollary.** -/
theorem phi4_window_cutoff_rate_at_of_full_moment
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t) (hC : 4 ≤ C)
    (hx : x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2)) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
            phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2)) /
        (C + 1 : ℝ) ^ k * t := by
  have hloc := phi4_window_hn_moment_bound_at_of_full_moment p x
    hMfull ht hC hx hfull
  have hL := phi4LadderConst_nonneg p 0
  have hX : 0 ≤ 2 * Mfull ^ 2 +
      2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2) := by positivity
  have hM : 0 ≤ Real.sqrt (2 * Mfull ^ 2 +
      2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2)) := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (2 * Mfull ^ 2 +
            2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
              phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2))) ^ 2) := by
    intro s hs
    rw [Real.sq_sqrt hX]
    simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window full-moment return-probability corollary.** -/
theorem phi4_window_return_prob_error_at_of_full_moment
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t Mfull : ℝ}
    (hMfull : 0 ≤ Mfull) (ht : 0 ≤ t) (hC : 4 ≤ C)
    (hx : x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p)
        ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2)) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
            phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2)) /
        (C + 1 : ℝ) ^ k * t) := by
  have hloc := phi4_window_hn_moment_bound_at_of_full_moment p x
    hMfull ht hC hx hfull
  have hL := phi4LadderConst_nonneg p 0
  have hX : 0 ≤ 2 * Mfull ^ 2 +
      2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2) := by positivity
  have hM : 0 ≤ Real.sqrt (2 * Mfull ^ 2 +
      2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
        phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2)) := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal
          ((Real.sqrt (2 * Mfull ^ 2 +
            2 * (4 * (2 : ℝ) ^ phi4LadderOrder p *
              phi4LadderConst p 0 * Mfull ^ 2 * t ^ 2))) ^ 2) := by
    intro s hs
    rw [Real.sq_sqrt hX]
    simpa only [phi4WindowTrajectory] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window projected-defect cutoff corollary.** -/
theorem phi4_window_cutoff_rate_at_of_projected_defect
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t Mfull F : ℝ}
    (hMfull : 0 ≤ Mfull) (hF : 0 ≤ F) (ht : 0 ≤ t) (hC : 4 ≤ C)
    (hx : x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2))
    (hforce : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C hx⟩⟩) -
        truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F) :
    ‖phi4WindowTrajectory p x C t - innerStoneFlow p t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F * t) ^ 2)) /
        (C + 1 : ℝ) ^ k * t := by
  have hloc := phi4_window_hn_moment_bound_at_of_projected_defect p x
    hMfull hF ht hx hfull hforce
  set B := 2 * Mfull ^ 2 +
    2 * ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F * t) ^ 2)
  have hB : 0 ≤ B := by positivity
  have hM : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal ((Real.sqrt B) ^ 2) := by
    intro s hs
    rw [Real.sq_sqrt hB]
    simpa only [phi4WindowTrajectory, B] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound

/-- **Fixed-window projected-defect return-probability corollary.** -/
theorem phi4_window_return_prob_error_at_of_projected_defect
    (p : Parameters) (x : L2d 4) {C k : ℕ} {t Mfull F : ℝ}
    (hMfull : 0 ≤ Mfull) (hF : 0 ≤ F) (ht : 0 ≤ t) (hC : 4 ≤ C)
    (hx : x ∈ polyWindow 4 C)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤
        ENNReal.ofReal (Mfull ^ 2))
    (hforce : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖projOp (polyWindow 4 C) ((innerSelfAdjoint p).op
          ⟨(innerSelfAdjoint p).stoneU s x,
            (innerSelfAdjoint p).stoneU_mem_domain s
              ⟨x, polyWindow_le_domain p C hx⟩⟩) -
        truncGen (innerSelfAdjoint p) (polyWindow 4 C) (polyWindow_le_domain p C)
          (projOp (polyWindow 4 C) ((innerSelfAdjoint p).stoneU s x))‖ ≤ F) :
    |‖⟪x, phi4WindowTrajectory p x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, innerStoneFlow p t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F * t) ^ 2)) /
        (C + 1 : ℝ) ^ k * t) := by
  have hloc := phi4_window_hn_moment_bound_at_of_projected_defect p x
    hMfull hF ht hx hfull hforce
  set B := 2 * Mfull ^ 2 +
    2 * ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p) * (F * t) ^ 2)
  have hB : 0 ≤ B := by positivity
  have hM : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal ((Real.sqrt B) ^ 2) := by
    intro s hs
    rw [Real.sq_sqrt hB]
    simpa only [phi4WindowTrajectory, B] using hloc s hs
  simpa only [phi4WindowTrajectory] using
    phi4_window_return_prob_error_of_hn_moment_bound p C k hC ht hx hM hbound

end NumberMomentCutoffRate

end

end BookProof.Phi4
