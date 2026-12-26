import BookProof.Qym.ChapterYangMillsMomContDynamic
import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.ChapterNonnegSemigroup
import BookProof.Toolbox.ChapterEsaClosureCore

/-!
# Continuous-momentum Yang–Mills SIRK and contraction ports (`Y16c` continued)

This module continues the `Y16c` port of `ChapterYangMillsDynamicOps` to the
continuous-momentum fibre `ymMomContModel`.  It adds:

* the Crouzeix real- and complex-shift domains of the finite-window
  approximations and the end-to-end SIRK error bounds;
* the real-shift geometric decay rate;
* the positive-shift numerical ball for the complex Hashimoto resolvent;
* the SIRK restart error accumulation;
* the real-shift `C = 1` Euclidean contraction semigroup.

All results are conditional on the stated extension/operator hypotheses or are
instantiations of the generic rectangular-model theorems.  No continuum limit,
mass gap, or global existence statement is claimed here.
-/

namespace BookProof.YangMillsMomContSirk

open Complex MvPolynomial
open scoped InnerProductSpace ENNReal
open BookProof.HermiteProductCore
open BookProof.HermiteGalerkin
open BookProof.HermiteProductBasis
open BookProof.DegreeEnumeration
open BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.StoneBridge
open BookProof.YangMillsHermite
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsMomCont
open BookProof.YangMillsMomContDynamic
open BookProof.ChapterSirkEndToEnd
open BookProof.BrstUnboundedLeakage
open BookProof.NonnegSemigroup
open BookProof.PositiveSquareRoot
open BookProof.FarisLavine
open BookProof.Phi4
open BookProof.Phi4.Model
open BookProof.HashimotoShiftInvert
open BookProof.SirkSingleTime
open BookProof.ChapterSirkCrouzeixNumericalRange
open BookProof.ChapterNumericalRangeCrouzeix
open BookProof.ChapterSirkSpectralGeometry
open BookProof.ChapterSirkPerSystemFlowBound
open BookProof.ChapterH9
open BookProof.ChapterH6
open BookProof.ChapterH4
open Filter Topology

noncomputable section

/-! ## Real- and complex-shift Crouzeix domains -/

/-- Real-shift Crouzeix domain for the continuous-momentum Hamiltonian. -/
theorem ymMomCont_sirk_crouzeix_domain (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d (3 + 3 * Nc)))
      (A : Dom →ₗ[ℂ] L2d (3 + 3 * Nc))
      (R : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)),
      IsPositiveSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d (3 + 3 * Nc)),
          (∀ x, ‖V x‖ = ‖x‖) →
            convexHull ℝ (numRange (compress V R)) ⊆ realSegment 0 γ⁻¹ :=
  phi4_sirk_crouzeix_domain (M := ymMomContModel Nc g fabc) hγ

/-- End-to-end SIRK bound at a positive real shift for the continuous-momentum
Hamiltonian. -/
theorem ymMomCont_sirk_flow_error_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d (3 + 3 * Nc)))
      (A : Dom →ₗ[ℂ] L2d (3 + 3 * Nc))
      (R : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)),
      IsPositiveSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d (3 + 3 * Nc))
          (s : RationalScheme (L2d (3 + 3 * Nc)) (EuclideanSpace ℂ (Fin m)))
          (C Dmin h : ℝ),
          IsSirkScheme R V (realSegment 0 γ⁻¹) C Dmin h m s →
          ∀ (flow : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)), flow = s.psiX →
          ∀ v : L2d (3 + 3 * Nc), V (V.adjoint v) = v →
            ‖flow v - sirkApprox V s.psiB v‖ ≤ sirkBound C Dmin h ‖v‖ m :=
  phi4_sirk_flow_error_bound (M := ymMomContModel Nc g fabc) hγ

/-- Convergence of the real-shift SIRK reduced flows for the continuous-momentum
Hamiltonian. -/
theorem ymMomCont_sirk_flow_error_tendsto_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d (3 + 3 * Nc)))
      (A : Dom →ₗ[ℂ] L2d (3 + 3 * Nc))
      (R : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)),
      IsPositiveSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A ∧
        IsShiftInvert A γ R ∧ numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (V : ∀ m : ℕ, EuclideanSpace ℂ (Fin m) →L[ℂ] L2d (3 + 3 * Nc))
          (s : ∀ m : ℕ, RationalScheme (L2d (3 + 3 * Nc)) (EuclideanSpace ℂ (Fin m)))
          (C Dmin h : ℝ), 0 < h →
          (∀ m, IsSirkScheme R (V m) (realSegment 0 γ⁻¹) C Dmin h m (s m)) →
          ∀ (flow : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)),
            (∀ m, flow = (s m).psiX) →
          ∀ v : L2d (3 + 3 * Nc), (∀ m, V m ((V m).adjoint v) = v) →
            Tendsto (fun m => ‖flow v - sirkApprox (V m) (s m).psiB v‖) atTop (𝓝 0) :=
  phi4_sirk_flow_error_tendsto_zero (M := ymMomContModel Nc g fabc) hγ

/-- Complex-shift Crouzeix domains for the continuous-momentum Hamiltonian. -/
theorem ymMomCont_sirk_crouzeix_domain_complex (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (e : ℕ ≃ (Fin (3 + 3 * Nc) →₀ ℕ)) (z : ℕ → ℂ) (hz : ∀ j, (z j).im ≠ 0) :
    ∃ (Dom : Submodule ℂ (L2d (3 + 3 * Nc)))
      (A : Dom →ₗ[ℂ] L2d (3 + 3 * Nc))
      (R : ℕ → L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)),
      IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A ∧
        (∀ j, IsShiftInvertC A (z j) (R j)) ∧
        (∀ j, numRange (R j) ⊆ Metric.closedBall (0 : ℂ) |(z j).im|⁻¹) ∧
        ∀ (j m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d (3 + 3 * Nc)),
          (∀ x, ‖V x‖ = ‖x‖) →
            convexHull ℝ (numRange (compress V (R j))) ⊆
              Metric.closedBall (0 : ℂ) |(z j).im|⁻¹ :=
  phi4_sirk_crouzeix_domain_complex (M := ymMomContModel Nc g fabc) e z hz

/-- Real-shift geometric decay for the continuous-momentum Hamiltonian. -/
theorem ymMomCont_sirk_apriori_realShift_decay (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d (3 + 3 * Nc)))
      (A : Dom →ₗ[ℂ] L2d (3 + 3 * Nc))
      (R : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)),
      IsPositiveSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 γ⁻¹ ∧
        ∀ (q : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 / γ →
          |1 / (1 + t) - geomMarker q t| ≤
            Real.exp (-((-Real.log (1 / γ)) * q)) := by
  obtain ⟨Dom, A, R, hpsa, hR, hRsa, hseg, -⟩ :=
    phi4_sirk_crouzeix_domain (M := ymMomContModel Nc g fabc) hγ
  have hρpos : 0 < 1 / γ := one_div_pos.mpr hγ
  refine ⟨Dom, A, R, hpsa, hR, hRsa, hseg, ?_⟩
  intro q t ht htρ
  have h1 := geomMarker_error_le q t (1 / γ) ht htρ
  have h2 := geomMarker_rate (1 / γ) hρpos q
  rw [h2] at h1
  exact h1

/-! ## Positive-shift numerical ball -/

/-- The positive-shift numerical ball of the continuous-momentum complex
Hashimoto resolvent and of its isometric compression. -/
theorem ymMomCont_shiftInvert_numBall (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (_hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    {γ : ℝ} (hγ : 0 < γ) {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d (3 + 3 * Nc))
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) :
    NumBallLE (-(T.resCLM γ))
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) ∧
      NumBallLE (V.adjoint.comp ((-(T.resCLM γ)).comp V))
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) := by
  have hX : IsShiftInvertC T.op ((γ : ℂ) * Complex.I) (-(T.resCLM γ)) :=
    isShiftInvertC_neg_resCLM_shift T hγ.ne'
  have hball := numBallLE_shiftInvertC hγ T.symmetric hX
  have hballB := numBallLE_compress V hViso hVV hball
  exact ⟨hball, hballB⟩

/-! ## SIRK restart accumulation -/

/-- SIRK restart error accumulation for any rectangular scalar model extension. -/
theorem model_sirk_restart_accumulation {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (_hext : IsSelfAdjointExtension M.innerHam T.op) (t : ℝ)
    (S : L2d d →L[ℂ] L2d d) (C Dmin h : ℝ) (m : ℕ)
    (hS : ∀ w : L2d d, ‖S w‖ ≤ ‖w‖)
    (hstep : ∀ w : L2d d,
      ‖T.stoneU t w - S w‖ ≤ BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖w‖)
    (n : ℕ) (v : L2d d) :
    ‖((T.stoneU t) ^ n) v - (S ^ n) v‖ ≤
      n * BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖v‖ :=
  BookProof.ChapterSirkRestart.restart_error_accumulation_sirk
    (T.stoneU t) S C Dmin h m
    (fun w => (T.norm_stoneU_apply t w).le) hS hstep n v

/-- SIRK restart error accumulation for the continuous-momentum Hamiltonian. -/
theorem ymMomCont_sirk_restart_accumulation (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (t : ℝ) (S : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc))
    (C Dmin h : ℝ) (m : ℕ)
    (hS : ∀ w : L2d (3 + 3 * Nc), ‖S w‖ ≤ ‖w‖)
    (hstep : ∀ w : L2d (3 + 3 * Nc),
      ‖T.stoneU t w - S w‖ ≤ BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖w‖)
    (n : ℕ) (v : L2d (3 + 3 * Nc)) :
    ‖((T.stoneU t) ^ n) v - (S ^ n) v‖ ≤
      n * BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖v‖ :=
  model_sirk_restart_accumulation (M := ymMomContModel Nc g fabc) T hext t S
    C Dmin h m hS hstep n v

/-! ## Real-shift `C = 1` Euclidean contraction -/

/-- A positive self-adjoint extension has a non-negative graph relation. -/
theorem isNonnegSelfAdjoint_opGraph_of_positive {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D Dom : Submodule ℂ F} {H : D →ₗ[ℂ] F}
    {A : Dom →ₗ[ℂ] F} (hpos : IsPositiveSelfAdjointExtension H A) :
    IsNonnegSelfAdjoint (opGraph A) := by
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · intro p hp
      have hrel : ∀ v : Dom, (inner ℂ (A v) p.1 : ℂ) = inner ℂ (v : F) p.2 := by
        intro v
        exact hp ((v : F), A v) (mem_opGraph A v)
      obtain ⟨hdom, hA⟩ := hpos.2.2.2 p.1 p.2 hrel
      refine ⟨⟨p.1, hdom⟩, ?_⟩
      exact Prod.ext rfl (by simpa using hA)
    · intro p hp q hq
      rcases hp with ⟨v, rfl⟩
      rcases hq with ⟨w, rfl⟩
      exact hpos.2.1 w v
  · intro p hp
    rcases hp with ⟨v, rfl⟩
    simpa [quadForm] using hpos.2.2.1 v

theorem opGraph_zero_snd_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F}
    {w : F} (hw : ((0 : F), w) ∈ opGraph A) : w = 0 := by
  rcases hw with ⟨x, hx⟩
  have hx0 : (x : F) = 0 := congrArg Prod.fst hx
  have hxzero : x = 0 := Subtype.ext hx0
  subst hxzero
  have hAx : A 0 = w := congrArg Prod.snd hx
  simpa using hAx.symm

/-- A chosen positive self-adjoint extension of a rectangular scalar model. -/
noncomputable def modelPosDom {d k r : ℕ} (M : Model d k r) : Submodule ℂ (L2d d) :=
  Classical.choose M.positive_extension

noncomputable def modelPosOp {d k r : ℕ} (M : Model d k r) :
    modelPosDom M →ₗ[ℂ] L2d d :=
  Classical.choose (Classical.choose_spec M.positive_extension)

theorem modelPosOp_spec {d k r : ℕ} (M : Model d k r) :
    IsPositiveSelfAdjointExtension M.innerHam (modelPosOp M) :=
  Classical.choose_spec (Classical.choose_spec M.positive_extension)

/-- The real-shift `C = 1` Euclidean contraction `e^{-τ H}` of a rectangular
scalar model, built from the chosen positive self-adjoint extension. -/
noncomputable def modelInnerEuclideanFlow {d k r : ℕ} (M : Model d k r) (τ : ℝ) :
    L2d d →L[ℂ] L2d d :=
  if hτ : 0 ≤ τ then
    semigroupS (isNonnegSelfAdjoint_opGraph_of_positive (modelPosOp_spec M))
      (fun _ hw => opGraph_zero_snd_eq_zero hw) hτ
  else 0

theorem norm_modelInnerEuclideanFlow_le {d k r : ℕ} (M : Model d k r)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : L2d d) :
    ‖modelInnerEuclideanFlow M τ x‖ ≤ ‖x‖ := by
  unfold modelInnerEuclideanFlow
  rw [dif_pos hτ]
  exact norm_semigroupS_apply_le _ _ hτ x

/-- The real-shift `C = 1` Euclidean contraction for `ymMomContModel`. -/
noncomputable def ymMomContInnerEuclideanFlow (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (τ : ℝ) :
    L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) :=
  modelInnerEuclideanFlow (ymMomContModel Nc g fabc) τ

theorem norm_ymMomContInnerEuclideanFlow_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : L2d (3 + 3 * Nc)) :
    ‖ymMomContInnerEuclideanFlow Nc g fabc τ x‖ ≤ ‖x‖ :=
  norm_modelInnerEuclideanFlow_le (ymMomContModel Nc g fabc) hτ x

end

end BookProof.YangMillsMomContSirk
