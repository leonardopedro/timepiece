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

private theorem gammaSectorCLM_sectorEmb_purePow (U : L2d 4 →L[ℂ] L2d 4)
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

private theorem gammaBosonicCompleteCLM_purePowBosonicState (U : L2d 4 →L[ℂ] L2d 4)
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
def phi4_flowSymbol (t γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (Complex.I / z - Complex.I * (γ : ℂ)))

/-- **Explicit Taylor majorant for `phi4_flowSymbol`** on any closed disc in `ℂ \ {0}`. -/
theorem phi4_flowSymbol_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hRc : R < ‖c‖) (n : ℕ) :
    ‖iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t / (‖c‖ - R) - t * γ) / R ^ n := by
  have hdist : 0 < ‖c‖ - R := by linarith
  have hne : ∀ z ∈ Metric.closedBall c R, z ≠ 0 := by
    intro z hz h0
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [h0] at hz'
    have hc : ‖c‖ ≤ R := by simpa using hz'
    linarith
  have hdiff : DifferentiableOn ℂ (phi4_flowSymbol t γ) (Metric.closedBall c R) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    unfold phi4_flowSymbol
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w - Complex.I * (γ : ℂ)) z := by
      have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w) z :=
        (differentiableAt_const _).div differentiableAt_id hz0
      exact hdiv.sub (differentiableAt_const _)
    exact (h1.const_mul (-Complex.I * (t : ℂ))).cexp.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.closedBall c R, ‖phi4_flowSymbol t γ z‖ ≤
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
    rw [phi4_flowSymbol, Complex.norm_exp, hre]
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
`phi4_flowSymbol` into the numerical-ball SIRK error bound.  The disc `closedBall c R`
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
      (fun n => iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ))
      (X - c • (1 : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))))
    (hdiffB : psiB - rB = analyticFC
      (fun n => iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ))
      (compress V X - c • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))))
    (v : hbosonicFock (L2dSpace 4)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * r / (R - r)) * Real.exp (t / (‖c‖ - R) - t * γ) * ‖v‖ := by
  have hR0 : 0 < R := lt_of_le_of_lt hr hRr
  have hD : 0 ≤ Real.exp (t / (‖c‖ - R) - t * γ) := Real.exp_nonneg _
  have hB : NumBallLE (compress V X) c r := numBallLE_compress V hViso hVV hX
  have ha : ∀ n, ‖iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t / (‖c‖ - R) - t * γ) / R ^ n :=
    fun n => phi4_flowSymbol_taylor_bound ht hR0 hRc n
  exact phi4_sirk_numericalBall_error_bound V phiA psiX rX psiB rB hr hD hRr hX hB ha
    hdiffX hdiffB hphi hViso hVadj hrt v

/-- **Left-half-plane Taylor majorant for `phi4_flowSymbol`.**  If the closed disc
`closedBall c R` stays inside the open left half-plane `Re z < 0` (`R < -Re c`), then on
that disc `Re(1/z) ≤ 0`, so the flow symbol is bounded by `exp(-t γ)` and its Taylor
coefficients at `c` satisfy `‖aₙ‖ ≤ exp(-t γ) / R^n`.  This removes the
`t / (‖c‖ - R)` blow-up of `phi4_flowSymbol_taylor_bound` on left-half-plane discs. -/
theorem phi4_flowSymbol_leftHalfPlane_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hRc : R < -c.re) (n : ℕ) :
    ‖iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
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
  have hdiff : DifferentiableOn ℂ (phi4_flowSymbol t γ) (Metric.closedBall c R) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    unfold phi4_flowSymbol
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w - Complex.I * (γ : ℂ)) z := by
      have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I / w) z :=
        (differentiableAt_const _).div differentiableAt_id hz0
      exact hdiv.sub (differentiableAt_const _)
    exact (h1.const_mul (-Complex.I * (t : ℂ))).cexp.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.closedBall c R, ‖phi4_flowSymbol t γ z‖ ≤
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
    rw [phi4_flowSymbol, Complex.norm_exp, hre]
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
      (fun n => iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ))
      (X - c • (1 : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))))
    (hdiffB : psiB - rB = analyticFC
      (fun n => iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ))
      (compress V X - c • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))))
    (v : hbosonicFock (L2dSpace 4)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * r / (R - r)) * Real.exp (-t * γ) * ‖v‖ := by
  have hR0 : 0 < R := lt_of_le_of_lt hr hRr
  have hD : 0 ≤ Real.exp (-t * γ) := Real.exp_nonneg _
  have hB : NumBallLE (compress V X) c r := numBallLE_compress V hViso hVV hX
  have ha : ∀ n, ‖iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (-t * γ) / R ^ n :=
    fun n => phi4_flowSymbol_leftHalfPlane_taylor_bound ht hR0 hRc n
  exact phi4_sirk_numericalBall_error_bound V phiA psiX rX psiB rB hr hD hRr hX hB ha
    hdiffX hdiffB hphi hViso hVadj hrt v

end AprioriSirkDecay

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

end NumberMomentCutoffRate

end

end BookProof.Phi4
