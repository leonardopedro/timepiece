import Mathlib
import BookProof.Qg.ChapterScalaronEdge
import BookProof.Toolbox.ChapterTensorSumEsa
import BookProof.Sm.ChapterSmExistenceUniqueness
import BookProof.Ns.ChapterNsCompressibleLagrangian
import BookProof.ChapterSecondQuantizationFriedrichs

/-!
# Continuum Starobinsky Quantum Gravity (`QG-1`, `QG-2`, `QG-4`)

This module lifts the unmodified Einstein-frame Starobinsky scalaron operator
`ScalaronEdge.starobinskyEdgeHam M alpha` to the full bosonic nested Fock space, constructs a
direct-Fourier continuum triad/torsion model on `L²(ℝ³_k × ℝ⁹_e)` coupled via `TensorSumEsa`,
records the honest Fourier-convolution obstruction for a dynamical non-frozen volume element
`e = det e_i^a`, and instantiates the center-of-mass translation constraint and global spatial
`SO(3)` rotation invariance.

1. **`QG-1` — Full-Fock Starobinsky scalaron outer lift & PVM:**
   * `scalaronIPSpace`, `scalaronPosSymOp`, `scalaronInnerFriedrichsUSA`,
     `scalaronOuterFriedrichsUSA`, `scalaronInnerStoneFlow`, `scalaronOuterStoneFlow`.
   * `scalaron_dGamma_friedrichs_eq_closure` (exact `hbosonic_dGamma_friedrichs_eq_closure` on
     unmodified `ScalaronEdge.starobinskyEdgeHam M alpha`).
   * `scalaron_outerStoneFlow_eq_gammaBosonic` (exact `gammaBosonic_stoneU_eq_friedrichs_stoneU`).
   * `qgScalaronInnerPvm`, `qgScalaronOuterPvm`, and `qgScalaronOuterPvm_vacuum_fixed`.
2. **`QG-2` — Direct-Fourier continuum triad/torsion sector on `L²(ℝ³_k × ℝ⁹_e)`:**
   * `QgParams`, `qgKCoord`, `qgECoord`, `qgTorsionCross`, `qgTorsionMass`, `qgTorsionWall`.
   * `qgTorsionMomContModel P : Model 12 9 19` (zero `ℤ³` box, zero finite-jet truncation).
   * `qgTorsionMomCont_inner_esa`, `qgTorsionMomCont_outer_esa`,
     `qgTorsionMomCont_inner_flow`, `qgTorsionMomCont_outerStoneFlow_eq_gammaBosonic`.
   * `qgJoint_cpairDom_esa` and `qgJoint_stone_flow`: tensor sum of unmodified
     `starobinskyEdgeHam M alpha` and `qgTorsionMomContModel P` on
     `ctensor scalaronIPSpace (L2dSpace 12)` via `TensorSumEsa.tensorSum_stone_flow_esa`.
   * `qg_dynamical_e_fourier_convolution`: honest structural bridge reusing
     `NsCompressibleLagrangian.{fourier_densityWeightedPressure_convolution,
     fourier_gradProd_convolution}`.
3. **`QG-4` — Translation/momentum constraint & global spatial `SO(3)` invariance:**
   * `qgMomContTranslationU`, `qgMomContOuterTranslationCLM`,
     `qgMomContTranslationU_comm_innerStoneFlow`,
     `qgMomContOuterTranslationU_comm_outerStoneFlow`,
     `qgMomCont_no_translation_invariant_nonzero_vector`,
     `qgMomCont_pure_projector_not_translation_invariant`,
     `qgMomCont_const_k_not_square_integrable`,
     `qgTranslationMix_return_amplitude_eq`,
     `qgMomCont_k0_bounded_continuous_observable_limit`.
   * `qgSpatialRot_k_normSq_eq`, `qgSpatialRot_triad_normSq_eq`,
     `qgSpatialRot_torsionCross_normSq_eq` (global `SO(3)` invariance of the direct-Fourier
     momentum and triad kinetic/torsion invariants).

## Honest boundary

The direct-Fourier triad/torsion model treats the spatial exterior derivative `(k × e^a)_l` at
frozen background metric factor (quadratic in momentum, zero convolution). A dynamical
non-frozen volume element `e = det e_i^a` introduces momentum-space convolution
(`qg_dynamical_e_fourier_convolution`). No concrete `W` intertwiner onto `qgFlatCore n`, no
indefinite-signature BRST spectral theorem, and no full 4D non-perturbative quantum gravity
existence theorem are claimed.
-/

namespace BookProof.QgMomCont

open MeasureTheory Complex MvPolynomial Filter Topology SchwartzMap FourierTransform LineDeriv
open BookProof.Starobinsky BookProof.ScalaronEdge BookProof.ScalaronWallEsa
open BookProof.ScalaronEsa BookProof.TensorPerm BookProof.DirectSumEsa BookProof.GraphCore
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa
open BookProof.FarisLavine BookProof.Phi4 BookProof.Phi4.Model
open BookProof.SmHamiltonian BookProof.SmMomCont
open BookProof.SmExistenceUniqueness
open BookProof.NsCompressibleLagrangian
open BookProof.FriedrichsExtension BookProof.FriedrichsCanonical
open BookProof.SecondQuantizationFriedrichs BookProof.TensorCore BookProof.TensorSumEsa
open BookProof.FockStatistics BookProof.SecondQuantizationCore BookProof.ReducedEsa
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.ChapterPvmMeasure BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterCayleyTransform BookProof.ChapterCayleySpectralModel
open BookProof.ChapterSpectralMultiplication BookProof.ChapterBorelFunctionalCalculus
open BookProof.YangMillsK0ExcitationGap BookProof.YangMillsExistenceUniqueness
open scoped BigOperators InnerProductSpace ComplexOrder ENNReal Matrix

noncomputable section

/-! ## Part 1 — Full-Fock Starobinsky scalaron outer lift & PVM (`QG-1`) -/

/-- `IPSpace` wrapper for the one-variable scalaron fiber `L²(ℝ)`. -/
def scalaronIPSpace : IPSpace where
  carrier := Lp ℂ 2 (volume : Measure ℝ)

instance : CompleteSpace scalaronIPSpace.carrier := by
  dsimp [scalaronIPSpace]; infer_instance

/-- Positive symmetric operator for the unmodified Starobinsky scalaron Hamiltonian
`ScalaronEdge.starobinskyEdgeHam M alpha` on `ccDomain ℝ`. -/
def scalaronPosSymOp (M alpha : ℝ) (halpha : 0 < alpha) : PosSymOp scalaronIPSpace.carrier where
  dom := ccDomain ℝ
  op := starobinskyEdgeHam M alpha
  sym := starobinskyEdgeHam_symmetricOn M alpha
  pos ψ := by
    obtain ⟨f, rfl⟩ := (ccEquiv ℝ).surjective ψ
    rw [starobinskyEdge_quadForm_eq]
    have h1 : 0 ≤ ∫ x : ℝ, ‖deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ x : ℝ, scalV M alpha x * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (scalV_nonneg M alpha halpha x) (sq_nonneg _)
    linarith

theorem scalaronPosSymOp_dense (M alpha : ℝ) (halpha : 0 < alpha) :
    Dense ((scalaronPosSymOp M alpha halpha).dom : Set scalaronIPSpace.carrier) :=
  ccDomain_dense

/-- Bundled Friedrichs extension of `starobinskyEdgeHam M alpha`. -/
def scalaronInnerFriedrichsUSA (M alpha : ℝ) (halpha : 0 < alpha) :
    UnboundedSelfAdjoint scalaronIPSpace.carrier :=
  friedrichsUSA (scalaronPosSymOp M alpha halpha) (scalaronPosSymOp_dense M alpha halpha)

/-- Bundled Friedrichs extension of `dΓ(starobinskyEdgeHam M alpha)` on `hbosonicFock`. -/
def scalaronOuterFriedrichsUSA (M alpha : ℝ) (halpha : 0 < alpha) :
    UnboundedSelfAdjoint (hbosonicFock scalaronIPSpace) :=
  hbosonicFriedrichsUSA (scalaronPosSymOp M alpha halpha) (scalaronPosSymOp_dense M alpha halpha)

/-- Inner Friedrichs Stone flow `e^{-it h_ψ,F}`. -/
def scalaronInnerStoneFlow (M alpha : ℝ) (halpha : 0 < alpha) (t : ℝ) :
    scalaronIPSpace.carrier →L[ℂ] scalaronIPSpace.carrier :=
  (scalaronInnerFriedrichsUSA M alpha halpha).stoneU t

/-- Outer Friedrichs Stone flow `e^{-it (dΓ(h_ψ))_F}`. -/
def scalaronOuterStoneFlow (M alpha : ℝ) (halpha : 0 < alpha) (t : ℝ) :
    hbosonicFock scalaronIPSpace →L[ℂ] hbosonicFock scalaronIPSpace :=
  (scalaronOuterFriedrichsUSA M alpha halpha).stoneU t

/-- **Full-Fock Friedrichs conservation for the unmodified Starobinsky scalaron (`QG-1`):**
`(dΓ(h_ψ))_F = clExt(dΓ(h_ψ,F))`. -/
theorem scalaron_dGamma_friedrichs_eq_closure (M alpha : ℝ) (halpha : 0 < alpha) :
    let P := scalaronPosSymOp M alpha halpha
    let hd := scalaronPosSymOp_dense M alpha halpha
    friedrichsDomain (hbosonicDGammaPosSymOp P) =
        clDom (hbosonicFockOp scalaronIPSpace (friedrichsDomain P) (friedrichsOp P hd)) ∧
      ∀ (x : hbosonicFock scalaronIPSpace)
        (hx : x ∈ friedrichsDomain (hbosonicDGammaPosSymOp P))
        (hx' : x ∈ clDom (hbosonicFockOp scalaronIPSpace (friedrichsDomain P) (friedrichsOp P hd))),
        friedrichsOp (hbosonicDGammaPosSymOp P) (dense_hbosonicDGammaDom P hd) ⟨x, hx⟩ =
          clExt (hbosonicFockOp scalaronIPSpace (friedrichsDomain P) (friedrichsOp P hd))
            (dense_hbosonicDGammaFDom P hd)
            (hbosonicFock_symmetricOn (friedrichsOp P hd) (friedrichsOp_symmetricOn P hd))
            ⟨x, hx'⟩ :=
  hbosonic_dGamma_friedrichs_eq_closure (scalaronPosSymOp M alpha halpha)
    (scalaronPosSymOp_dense M alpha halpha)

/-- **Full-Fock unitary flow conservation for the unmodified Starobinsky scalaron (`QG-1`):**
`Γ(e^{-it h_ψ,F}) = e^{-it (dΓ(h_ψ))_F}`. -/
theorem scalaron_outerStoneFlow_eq_gammaBosonic (M alpha : ℝ) (halpha : 0 < alpha) (t : ℝ) :
    scalaronOuterStoneFlow M alpha halpha t =
      gammaBosonicCompleteCLM scalaronIPSpace (scalaronInnerStoneFlow M alpha halpha t)
        ((scalaronInnerFriedrichsUSA M alpha halpha).norm_stoneU_apply t) := by
  unfold scalaronOuterStoneFlow scalaronInnerStoneFlow
    scalaronOuterFriedrichsUSA scalaronInnerFriedrichsUSA
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (scalaronPosSymOp M alpha halpha)
    (scalaronPosSymOp_dense M alpha halpha) t).symm

/-- Degree-zero unit scalar component in the completed symmetric scalaron Fock core. -/
private def scalaronVacComponent :
    redDom (cbosonicProj scalaronIPSpace 0) (fockSectorDom scalaronIPSpace (ccDomain ℝ) 0) := by
  let one : ((domSpace scalaronIPSpace (ccDomain ℝ)).pow 0).carrier := (1 : ℂ)
  let z := inclPow scalaronIPSpace (ccDomain ℝ) 0 one
  have hz : z ∈ sectorDom scalaronIPSpace (ccDomain ℝ) 0 := ⟨one, rfl⟩
  refine ⟨⟨sectorEmb scalaronIPSpace 0 z, (mem_cbosonicSector_iff scalaronIPSpace 0).mpr ?_⟩,
    mem_pushDom (sectorEmb scalaronIPSpace 0) (⟨z, hz⟩ : sectorDom scalaronIPSpace (ccDomain ℝ) 0)⟩
  intro σ
  rw [Subsingleton.elim σ 1, (cpermRep scalaronIPSpace 0).act_one]

/-- Empty outer bosonic vacuum `Ω_out` for the Starobinsky scalaron Fock space. -/
def scalaronOuterVac : hbosonicFockDom scalaronIPSpace (ccDomain ℝ) :=
  ⟨lp.single (E := fun n => ↥(sector (cbosonicProj scalaronIPSpace n))) 2 0
      scalaronVacComponent.val,
    single_mem_dsCore (D := fun n =>
      redDom (cbosonicProj scalaronIPSpace n) (fockSectorDom scalaronIPSpace (ccDomain ℝ) n))
      0 scalaronVacComponent⟩

private theorem scalaronOuterVac_energy_zero (M alpha : ℝ) :
    hbosonicFockOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha)
      scalaronOuterVac = 0 := by
  apply lp.ext
  funext n
  apply Subtype.ext
  rw [lp.coeFn_zero, Pi.zero_apply]
  change (cbosonicSectorOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha) n
      ⟨((scalaronOuterVac : hbosonicFock scalaronIPSpace) n),
        scalaronOuterVac.2.2 n⟩).val = (0 : ↥(sector (cbosonicProj scalaronIPSpace n))).val
  by_cases h0 : n = 0
  · subst h0
    have hzero : cbosonicSectorOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha) 0
        ⟨((scalaronOuterVac : hbosonicFock scalaronIPSpace) 0),
          scalaronOuterVac.2.2 0⟩ = 0 := by
      apply Subtype.ext
      change fockSectorOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha) 0 _ = 0
      let hdom0 := scalaronOuterVac.2.2 0
      let v : sectorDom scalaronIPSpace (ccDomain ℝ) 0 := ⟨hdom0.choose, hdom0.choose_spec.1⟩
      have hv : ((redIncl (cbosonicProj scalaronIPSpace 0)
            (fockSectorDom scalaronIPSpace (ccDomain ℝ) 0))
            ⟨((scalaronOuterVac : hbosonicFock scalaronIPSpace) 0), hdom0⟩ :
            fockSector scalaronIPSpace 0) =
          sectorEmb scalaronIPSpace 0 v.1 :=
        hdom0.choose_spec.2.symm
      have hpa := pushOp_apply (sectorEmb scalaronIPSpace 0)
        (sectorOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha) 0)
        ((redIncl (cbosonicProj scalaronIPSpace 0)
          (fockSectorDom scalaronIPSpace (ccDomain ℝ) 0))
          ⟨((scalaronOuterVac : hbosonicFock scalaronIPSpace) 0), hdom0⟩) v hv
      have hsec0 : sectorOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha) 0 v = 0 := by
        simp [sectorOp, derPow_zero]
      exact hpa.trans (by rw [hsec0, map_zero])
    exact congrArg Subtype.val hzero
  · have hz : ((scalaronOuterVac : hbosonicFock scalaronIPSpace) n) = 0 := by
      change (lp.single (E := fun m => ↥(sector (cbosonicProj scalaronIPSpace m))) 2 0
        scalaronVacComponent.val) n = 0
      rw [lp.single_apply, Pi.single_eq_of_ne h0]
    have hsub : (⟨((scalaronOuterVac : hbosonicFock scalaronIPSpace) n),
        scalaronOuterVac.2.2 n⟩ :
        redDom (cbosonicProj scalaronIPSpace n)
          (fockSectorDom scalaronIPSpace (ccDomain ℝ) n)) = 0 :=
      Subtype.ext hz
    rw [hsub, map_zero]

private theorem measurable_cayleyInv_re_qg : Measurable (fun z : ℂ => (cayleyInv z).re) :=
  Complex.continuous_re.measurable.comp
    ((measurable_const.mul (measurable_const.add measurable_id)).div
      (measurable_const.sub measurable_id))

/-- Borel PVM of the inner Starobinsky scalaron Friedrichs extension. -/
def qgScalaronInnerPvm (M alpha : ℝ) (halpha : 0 < alpha) : Pvm ℝ scalaronIPSpace.carrier :=
  (spectralPvmGeneral (cayleyCLM (scalaronInnerFriedrichsUSA M alpha halpha))
    (isStarNormal_cayleyCLM _)).map
    (measurable_cayleyInv_re_qg.comp continuous_subtype_val.measurable)

/-- Borel PVM of the outer bosonic Starobinsky scalaron Friedrichs extension. -/
def qgScalaronOuterPvm (M alpha : ℝ) (halpha : 0 < alpha) :
    Pvm ℝ (hbosonicFock scalaronIPSpace) :=
  (spectralPvmGeneral (cayleyCLM (scalaronOuterFriedrichsUSA M alpha halpha))
    (isStarNormal_cayleyCLM _)).map
    (measurable_cayleyInv_re_qg.comp continuous_subtype_val.measurable)

set_option maxHeartbeats 800000 in
-- reason: mirrors `nsAcousticOuterPvm_vacuum_fixed` Borel functional calculus evaluation.
/-- **The empty outer vacuum `Ω_out` is fixed at energy `0` by `qgScalaronOuterPvm`.** -/
theorem qgScalaronOuterPvm_vacuum_fixed (M alpha : ℝ) (halpha : 0 < alpha) :
    (qgScalaronOuterPvm M alpha halpha).p ({0} : Set ℝ)
      (scalaronOuterVac : hbosonicFock scalaronIPSpace) =
      (scalaronOuterVac : hbosonicFock scalaronIPSpace) := by
  have hmeas0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hmeasC : MeasurableSet ({0} : Set ℝ)ᶜ := hmeas0.compl
  let P := scalaronPosSymOp M alpha halpha
  let hd := scalaronPosSymOp_dense M alpha halpha
  let T := scalaronOuterFriedrichsUSA M alpha halpha
  let C := cayleyCLM T
  let vac : hbosonicFock scalaronIPSpace := scalaronOuterVac
  have hCnorm : IsStarNormal C := isStarNormal_cayleyCLM T
  have hF_ext : IsSelfAdjointExtension
      (hbosonicFockOp scalaronIPSpace (ccDomain ℝ) (starobinskyEdgeHam M alpha)) T.op :=
    isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension (hbosonicDGammaPosSymOp P)
        (dense_hbosonicDGammaDom P hd))
  obtain ⟨hdom, hval⟩ := hF_ext.1 scalaronOuterVac
  have hvac_op : T.op ⟨vac, hdom⟩ = 0 := hval.trans (scalaronOuterVac_energy_zero M alpha)
  have hVvac_c : C vac = -vac := by
    have hshift := BookProof.ChapterCayleyTransform.cayley_shift T ⟨vac, hdom⟩
    change C (T.shift (-1) ⟨vac, hdom⟩) = T.shift 1 ⟨vac, hdom⟩ at hshift
    rw [T.shift_apply, T.shift_apply, hvac_op] at hshift
    have hcay : Complex.I • C vac = -(Complex.I • vac) := by simpa using hshift
    have h := congrArg (fun v => (-Complex.I) • v) hcay
    dsimp only at h
    have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [smul_smul, hII, one_smul, smul_neg, smul_smul, hII, one_smul] at h
    exact h
  have hVvac : ((2 : ℂ)⁻¹ • (1 + C)) vac = 0 := by simp [hVvac_c]
  have hop_bound : ∀ z : spectrum ℂ C, ‖opSymbol T z‖ ≤ 1 := fun z => by
    have h1 : ‖(1 : ℂ) + (z : ℂ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) + (z : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, cayley_spectrum_norm T z]; norm_num
    calc ‖opSymbol T z‖ = ‖((1 : ℂ) + (z : ℂ)) / 2‖ := by rw [opSymbol_apply]
      _ = ‖(1 : ℂ) + (z : ℂ)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ 2 / 2 := by gcongr
      _ = 1 := by norm_num
  have hcalc : borelCalculus C hCnorm (opSymbol T).continuous.measurable 1 zero_le_one hop_bound =
      (2 : ℂ)⁻¹ • (1 + C) := by
    let g := opSymbol T
    have heq := (borelCalculus_eq_iff_independent C hCnorm
      g.continuous.measurable 1 zero_le_one hop_bound
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z)).mpr
      fun _ => Filter.Eventually.of_forall fun _ => rfl
    rw [heq]
    change borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z) =
      (2 : ℂ)⁻¹ • (1 + cayleyCLM T)
    rw [borelCalculus_cfc]
    exact cfcHom_opSymbol_eq T
  have hnorm0 : ∫ z : spectrum ℂ C, ‖opSymbol T z‖ ^ 2 ∂(spectralMeasure C hCnorm vac) = 0 := by
    have h := norm_borelCalculus_apply_sq (T := C) (hT := hCnorm) (C := 1)
      (opSymbol T).continuous.measurable zero_le_one hop_bound vac
    rw [hcalc, hVvac, norm_zero, sq, mul_zero] at h
    exact h.symm
  have hae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hCnorm vac), (z : ℂ) = -1 := by
    have hint : Integrable (fun z : spectrum ℂ C => ‖opSymbol T z‖ ^ 2)
        (spectralMeasure C hCnorm vac) := by
      refine Integrable.of_bound
        ((continuous_norm.comp (opSymbol T).continuous).pow 2).measurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => ?_)
      have hle := hop_bound z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (opSymbol T z)]
    have h0ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hnorm0
    filter_upwards [h0ae] with z hz
    have hn : opSymbol T z = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    rw [opSymbol_apply] at hn
    have h2ne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    exact eq_neg_of_add_eq_zero_right (by simpa [h2ne] using hn)
  have hmC : pvmMeasure (qgScalaronOuterPvm M alpha halpha) vac ({0} : Set ℝ)ᶜ = 0 := by
    rw [qgScalaronOuterPvm, Pvm.pvmMeasure_map, pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]
    rw [Measure.map_apply (measurable_cayleyInv_re_qg.comp continuous_subtype_val.measurable)
      hmeasC]
    refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hae)
    intro hneg1
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff,
      cayleyInv, hneg1] at hz
    apply hz; norm_num
  have hPc0 : (qgScalaronOuterPvm M alpha halpha).p ({0} : Set ℝ)ᶜ vac = 0 :=
    (pvmMeasure_eq_zero_iff (qgScalaronOuterPvm M alpha halpha) vac hmeasC).mp hmC
  have hsplit : (qgScalaronOuterPvm M alpha halpha).p ({0} : Set ℝ) vac +
      (qgScalaronOuterPvm M alpha halpha).p ({0} : Set ℝ)ᶜ vac = vac := by
    rw [← Pvm.add_of_disjoint (qgScalaronOuterPvm M alpha halpha) hmeas0 hmeasC
      disjoint_compl_right, Set.union_compl_self, (qgScalaronOuterPvm M alpha halpha).univ]
  rw [hPc0, add_zero] at hsplit
  exact hsplit

/-! ## Part 2 — Direct-Fourier continuum triad/torsion sector (`QG-2`) -/

/-- Real couplings for the direct-Fourier continuum triad/torsion sector on
`L²(ℝ³_k × ℝ⁹_e)`. -/
structure QgParams where
  /-- Torsion curl coupling `κ`. -/
  kappa : ℝ
  /-- Triad stiffness/mass parameter `m_e`. -/
  mE : ℝ
  /-- Non-negative quartic self-interaction parameter `λ_e ≥ 0`. -/
  lamE : ℝ
  lamE_nonneg : 0 ≤ lamE

/-- Continuous 3-momentum coordinates `k_0, k_1, k_2 ∈ Fin 12`. -/
def qgKCoord (j : Fin 3) : Fin 12 := ⟨j.val, by omega⟩

/-- Spatial triad/tetrad coordinates `e_i^a ∈ Fin 12` (`i` spatial, `a` internal `SO(3)`). -/
def qgECoord (i a : Fin 3) : Fin 12 := ⟨3 + 3 * i.val + a.val, by omega⟩

theorem qgECoord_injective : Function.Injective (fun p : Fin 3 × Fin 3 => qgECoord p.1 p.2) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  have hv := congrArg Fin.val h
  dsimp [qgECoord] at hv
  have hi : i₁.val = i₂.val := by omega
  have ha : a₁.val = a₂.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext ha)

/-- Linearized triad index `m : Fin 9 ↦ qgECoord (m/3) (m%3)`. -/
def qgEMom (m : Fin 9) : Fin 12 := ⟨3 + m.val, by omega⟩

theorem qgEMom_injective : Function.Injective qgEMom := fun m₁ m₂ h => by
  have := congrArg Fin.val h; dsimp [qgEMom] at this; exact Fin.ext (by omega)

/-- Direct-Fourier spatial torsion/exterior-derivative symbol `κ (k × e^a)_l`
(quadratic in `(k, e)`, zero convolution). -/
def qgTorsionCross (P : QgParams) (a l : Fin 3) : MvPolynomial (Fin 12) ℂ :=
  ((P.kappa : ℝ) : ℂ) • ∑ j : Fin 3, ∑ m : Fin 3,
    ((levi l j m : ℝ) : ℂ) • (X (qgKCoord j) * X (qgECoord m a))

/-- Triad mass/stiffness symbol `m_e e_i^a`. -/
def qgTorsionMass (P : QgParams) (i a : Fin 3) : MvPolynomial (Fin 12) ℂ :=
  ((P.mE : ℝ) : ℂ) • X (qgECoord i a)

/-- Non-negative quartic triad self-interaction symbol `√(2 λ_e) ∑_{i,a} (e_i^a)²`. -/
def qgTorsionWall (P : QgParams) : MvPolynomial (Fin 12) ℂ :=
  ((Real.sqrt (2 * P.lamE) : ℝ) : ℂ) •
    ∑ i : Fin 3, ∑ a : Fin 3, X (qgECoord i a) * X (qgECoord i a)

theorem realCoeff_qgTorsionCross (P : QgParams) (a l : Fin 3) :
    RealCoeff (qgTorsionCross P a l) :=
  RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _)))

theorem realCoeff_qgTorsionMass (P : QgParams) (i a : Fin 3) :
    RealCoeff (qgTorsionMass P i a) :=
  RealCoeff.smul (realCoeff_X _)

theorem realCoeff_qgTorsionWall (P : QgParams) : RealCoeff (qgTorsionWall P) :=
  RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    (realCoeff_X _).mul (realCoeff_X _))

/-- The `19` real squared forms: `9` torsion curls + `9` mass terms + `1` quartic wall. -/
def qgTorsionForm (P : QgParams) (r : Fin 19) : MvPolynomial (Fin 12) ℂ :=
  if h1 : r.val < 9 then
    qgTorsionCross P ⟨r.val / 3, by omega⟩ ⟨r.val % 3, by omega⟩
  else if h2 : r.val < 18 then
    qgTorsionMass P ⟨(r.val - 9) / 3, by omega⟩ ⟨(r.val - 9) % 3, by omega⟩
  else
    qgTorsionWall P

/-- **Direct-Fourier continuum triad/torsion model on `L²(ℝ³_k × ℝ⁹_e)` (`QG-2`):**
zero `ℤ³` box, zero finite-jet truncation. -/
def qgTorsionMomContModel (P : QgParams) : Model 12 9 19 where
  momentum := qgEMom
  distinct := qgEMom_injective
  form := qgTorsionForm P
  real_form r := by
    unfold qgTorsionForm
    split_ifs
    · exact realCoeff_qgTorsionCross P _ _
    · exact realCoeff_qgTorsionMass P _ _
    · exact realCoeff_qgTorsionWall P

theorem qgTorsionMomCont_inner_esa (P : QgParams) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 12)) (qgTorsionMomContModel P).innerHam :=
  Model.inner_esa _

theorem qgTorsionMomCont_outer_esa (P : QgParams) :
    EssentiallySelfAdjointOn _ (qgTorsionMomContModel P).outerHam :=
  Model.outer_esa _

theorem qgTorsionMomCont_inner_flow (P : QgParams) :
    ∃ (T : UnboundedSelfAdjoint (L2d 12)) (U : ℝ → (L2d 12 →L[ℂ] L2d 12)),
      IsSelfAdjointExtension (qgTorsionMomContModel P).innerHam T.op ∧ IsStoneFlow T U :=
  Model.inner_flow _

/-- Positive symmetric inner operator for `qgTorsionMomContModel P`. -/
def qgTorsionPosSymOp (P : QgParams) : PosSymOp (L2dSpace 12).carrier where
  dom := polyGaussCore (d := 12)
  op := (qgTorsionMomContModel P).innerHam
  sym := Model.symmetric _
  pos := Model.nonneg _

theorem qgTorsionPosSymOp_dense (P : QgParams) :
    Dense ((qgTorsionPosSymOp P).dom : Set (L2dSpace 12).carrier) :=
  polyGaussCore_dense (d := 12)

/-- Inner Friedrichs extension of the triad/torsion continuum Hamiltonian. -/
def qgTorsionInnerFriedrichsUSA (P : QgParams) : UnboundedSelfAdjoint (L2d 12) :=
  friedrichsUSA (Hs := L2dSpace 12) (qgTorsionPosSymOp P) (qgTorsionPosSymOp_dense P)

/-- Outer Friedrichs extension of `dΓ(h_torsion^cont)`. -/
def qgTorsionOuterFriedrichsUSA (P : QgParams) :
    UnboundedSelfAdjoint (hbosonicFock (L2dSpace 12)) :=
  hbosonicFriedrichsUSA (Hs := L2dSpace 12) (qgTorsionPosSymOp P) (qgTorsionPosSymOp_dense P)

/-- Inner Friedrichs Stone flow `e^{-it h_torsion,F}`. -/
def qgTorsionInnerStoneFlow (P : QgParams) (t : ℝ) : L2d 12 →L[ℂ] L2d 12 :=
  (qgTorsionInnerFriedrichsUSA P).stoneU t

/-- Outer Friedrichs Stone flow `e^{-it (dΓ(h_torsion))_F}`. -/
def qgTorsionOuterStoneFlow (P : QgParams) (t : ℝ) :
    hbosonicFock (L2dSpace 12) →L[ℂ] hbosonicFock (L2dSpace 12) :=
  (qgTorsionOuterFriedrichsUSA P).stoneU t

/-- **Unconditional Friedrichs conservation for the continuum triad/torsion sector:**
`Γ(e^{-it h_torsion,F}) = e^{-it (dΓ(h_torsion))_F}`. -/
theorem qgTorsion_outerStoneFlow_eq_gammaBosonic (P : QgParams) (t : ℝ) :
    qgTorsionOuterStoneFlow P t =
      gammaBosonicCompleteCLM (L2dSpace 12) (qgTorsionInnerStoneFlow P t)
        ((qgTorsionInnerFriedrichsUSA P).norm_stoneU_apply t) := by
  unfold qgTorsionOuterStoneFlow qgTorsionInnerStoneFlow
    qgTorsionOuterFriedrichsUSA qgTorsionInnerFriedrichsUSA
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (qgTorsionPosSymOp P)
    (qgTorsionPosSymOp_dense P) t).symm

private theorem gen_cpairDom_esa
    {H1 H2 : IPSpace} [CompleteSpace H1.carrier] [CompleteSpace H2.carrier]
    {D1 : Submodule ℂ H1.carrier} {D2 : Submodule ℂ H2.carrier}
    (A1 : D1 →ₗ[ℂ] H1.carrier) (A2 : D2 →ₗ[ℂ] H2.carrier)
    (hd1 : Dense (D1 : Set H1.carrier)) (hd2 : Dense (D2 : Set H2.carrier))
    (hs1 : SymmetricOn D1 A1) (hs2 : SymmetricOn D2 A2)
    (he1 : EssentiallySelfAdjointOn D1 A1) (he2 : EssentiallySelfAdjointOn D2 A2) :
    EssentiallySelfAdjointOn
      (cpairDom H1 H2 D1 D2)
      (cpairOp H1 H2 D1 D2 A1 A2) :=
  essentiallySelfAdjointOn_cpairDom_esa A1 A2 hd1 hd2 hs1 hs2 he1 he2

private theorem gen_cpairDom_stone_flow
    {H1 H2 : IPSpace} [CompleteSpace H1.carrier] [CompleteSpace H2.carrier]
    {D1 : Submodule ℂ H1.carrier} {D2 : Submodule ℂ H2.carrier}
    (A1 : D1 →ₗ[ℂ] H1.carrier) (A2 : D2 →ₗ[ℂ] H2.carrier)
    (hd1 : Dense (D1 : Set H1.carrier)) (hd2 : Dense (D2 : Set H2.carrier))
    (hs1 : SymmetricOn D1 A1) (hs2 : SymmetricOn D2 A2)
    (he1 : EssentiallySelfAdjointOn D1 A1) (he2 : EssentiallySelfAdjointOn D2 A2) :
    ∃ (G : UnboundedSelfAdjoint (ctensor H1 H2))
      (U : ℝ → (ctensor H1 H2 →L[ℂ] ctensor H1 H2)),
      IsSelfAdjointExtension (cpairOp H1 H2 D1 D2 A1 A2) G.op ∧
      IsStoneFlow G U :=
  tensorSum_stone_flow_esa A1 A2 hd1 hd2 hs1 hs2 he1 he2

private theorem starobinskyEdgeHam_esa (M alpha : ℝ) (halpha : 0 < alpha) :
    EssentiallySelfAdjointOn (ccDomain ℝ) (starobinskyEdgeHam M alpha) :=
  wallHam_essentiallySelfAdjoint (scalV M alpha) (scalV_smooth M alpha)
    (scalV_nonneg M alpha halpha)

/-- **Joint continuum Starobinsky scalaron + triad/torsion ESA (`QG-2`):**
the tensor sum `starobinskyEdgeHam M alpha ⊗ 1 + 1 ⊗ (qgTorsionMomContModel P).innerHam` is
essentially self-adjoint on `ccDomain ℝ ⊗ polyGaussCore (d := 12)` in the completed tensor
product `L²(ℝ) ⊗̂ L²(ℝ³_k × ℝ⁹_e)`. -/
theorem qgJoint_cpairDom_esa (M alpha : ℝ) (halpha : 0 < alpha) (P : QgParams) :
    EssentiallySelfAdjointOn
      (cpairDom scalaronIPSpace (L2dSpace 12) (ccDomain ℝ) (polyGaussCore (d := 12)))
      (cpairOp scalaronIPSpace (L2dSpace 12) (ccDomain ℝ) (polyGaussCore (d := 12))
        (starobinskyEdgeHam M alpha) (qgTorsionMomContModel P).innerHam) :=
  gen_cpairDom_esa (H1 := scalaronIPSpace) (H2 := L2dSpace 12)
    (starobinskyEdgeHam M alpha) (qgTorsionMomContModel P).innerHam
    ccDomain_dense (polyGaussCore_dense (d := 12))
    (starobinskyEdgeHam_symmetricOn M alpha) (Model.symmetric (qgTorsionMomContModel P))
    (starobinskyEdgeHam_esa M alpha halpha) (qgTorsionMomCont_inner_esa P)

/-- **Joint continuum Starobinsky scalaron + triad/torsion unitary Stone flow (`QG-2`).** -/
theorem qgJoint_stone_flow (M alpha : ℝ) (halpha : 0 < alpha) (P : QgParams) :
    ∃ (G : UnboundedSelfAdjoint (ctensor scalaronIPSpace (L2dSpace 12)))
      (U : ℝ → (ctensor scalaronIPSpace (L2dSpace 12) →L[ℂ]
        ctensor scalaronIPSpace (L2dSpace 12))),
      IsSelfAdjointExtension
        (cpairOp scalaronIPSpace (L2dSpace 12) (ccDomain ℝ) (polyGaussCore (d := 12))
          (starobinskyEdgeHam M alpha) (qgTorsionMomContModel P).innerHam) G.op ∧
      IsStoneFlow G U :=
  gen_cpairDom_stone_flow (H1 := scalaronIPSpace) (H2 := L2dSpace 12)
    (starobinskyEdgeHam M alpha) (qgTorsionMomContModel P).innerHam
    ccDomain_dense (polyGaussCore_dense (d := 12))
    (starobinskyEdgeHam_symmetricOn M alpha) (Model.symmetric (qgTorsionMomContModel P))
    (starobinskyEdgeHam_esa M alpha halpha) (qgTorsionMomCont_inner_esa P)

/-- **Honest dynamical-volume convolution boundary (`QG-2`):**
unlike the frozen-`e` direct-Fourier torsion symbol `qgTorsionCross`, a dynamical inverse
volume factor `r = e⁻¹` multiplying a spatial derivative `∂_m f` or a product of spatial
derivatives `(∂_m f)(∂_n g)` becomes a momentum-space convolution integral (exact parallel
to compressible Lagrangian NS `J`). -/
theorem qg_dynamical_e_fourier_convolution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (r f g : 𝓢(V, ℂ)) (m n Q : V) :
    𝓕 (fun x => r x * (∂_{m} f : 𝓢(V, ℂ)) x) Q =
      ∫ q, (2 * Real.pi * Complex.I * ((inner ℝ q m : ℝ) : ℂ)) *
        ((𝓕 (f : V → ℂ)) q * (𝓕 (r : V → ℂ)) (Q - q)) ∧
    𝓕 (fun x => (∂_{m} f : 𝓢(V, ℂ)) x * (∂_{n} g : 𝓢(V, ℂ)) x) Q =
      ∫ q, (2 * Real.pi * Complex.I * ((inner ℝ q m : ℝ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((inner ℝ (Q - q) n : ℝ) : ℂ)) *
        ((𝓕 (f : V → ℂ)) q * (𝓕 (g : V → ℂ)) (Q - q)) :=
  ⟨fourier_densityWeightedPressure_convolution r f m Q,
    fourier_gradProd_convolution f g m n Q⟩

/-! ## Part 3 — Translation constraint, `k → 0` limit & global `SO(3)` invariance (`QG-4`) -/

/-- QG momentum-space spatial translation unitary on `L²(ℝ³_k × ℝ⁹_e)`. -/
def qgMomContTranslationU (a : Fin 3 → ℝ) : L2d 12 ≃ₗᵢ[ℂ] L2d 12 :=
  genTranslationU 12 (by norm_num) a

/-- Continuous linear map form of `qgMomContTranslationU a`. -/
abbrev qgMomContTranslationCLM (a : Fin 3 → ℝ) : L2d 12 →L[ℂ] L2d 12 :=
  genTranslationCLM 12 (by norm_num) a

/-- Outer bosonic Fock-space lift `Γ(U(a))` of `qgMomContTranslationU a`. -/
def qgMomContOuterTranslationCLM (a : Fin 3 → ℝ) :
    hbosonicFock (L2dSpace 12) →L[ℂ] hbosonicFock (L2dSpace 12) :=
  gammaBosonicCompleteCLM (L2dSpace 12) (qgMomContTranslationCLM a)
    (fun x => (qgMomContTranslationU a).norm_map x)

/-- **QG inner triad/torsion Stone flow commutes unconditionally with spatial translations.** -/
theorem qgMomContTranslationU_comm_innerStoneFlow (P : QgParams) (a : Fin 3 → ℝ) (t : ℝ) :
    (qgMomContTranslationCLM a).comp (qgTorsionInnerStoneFlow P t) =
      (qgTorsionInnerStoneFlow P t).comp (qgMomContTranslationCLM a) := by
  have hM : ∀ m : Fin 9, 3 ≤ ((qgTorsionMomContModel P).momentum m).val := fun m => by
    change 3 ≤ (qgEMom m).val; dsimp [qgEMom]; omega
  unfold qgTorsionInnerStoneFlow qgTorsionInnerFriedrichsUSA qgMomContTranslationCLM
  exact genTranslationU_comm_innerStoneFlow (d := 12) (by norm_num) (qgTorsionMomContModel P) hM
    (qgTorsionPosSymOp P) (qgTorsionPosSymOp_dense P) rfl (fun ⟨_, _⟩ => rfl)
    (qgTorsionMomCont_inner_esa P) a t

private theorem qg_gammaPow_comp (Hs : BookProof.TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    ∀ (n : ℕ) (w : (Hs.pow n).carrier),
      gammaPowIsometry Hs (U.comp V) hUV n w =
        gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n w)
  | 0, w => by simp [gammaPowIsometry]
  | n + 1, w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change (U (V a)) ⊗ₜ[ℂ] gammaPowIsometry Hs (U.comp V) hUV n b =
          (U (V a)) ⊗ₜ[ℂ] gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n b)
        rw [qg_gammaPow_comp Hs U V hU hV hUV n b]
      | add x y hx hy => simp [hx, hy]

private theorem qg_gammaBosonic_comp (Hs : BookProof.TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  have hsec : ∀ (n : ℕ) (z : fockSector Hs n),
      gammaSectorCLM Hs (U.comp V) hUV n z =
        gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n z) := by
    intro n z
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (gammaSectorCLM Hs (U.comp V) hUV n).continuous
        ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
      fun w => ?_
    change (gammaPowIsometry Hs (U.comp V) hUV n).toContinuousLinearMap.completion (w : _) =
      (gammaPowIsometry Hs U hU n).toContinuousLinearMap.completion
        ((gammaPowIsometry Hs V hV n).toContinuousLinearMap.completion (w : _))
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe]
    exact congrArg (fun u : (Hs.pow n).carrier => (u : fockSector Hs n))
      (qg_gammaPow_comp Hs U V hU hV hUV n w)
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  exact hsec n (x n : fockSector Hs n)

private theorem qg_gammaBosonicCompleteCLM_congr (Hs : BookProof.TensorCore.IPSpace)
    {U V : Hs.carrier →L[ℂ] Hs.carrier} (hUV : U = V)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs U hU = gammaBosonicCompleteCLM Hs V hV := by
  subst hUV; rfl

/-- **QG outer bosonic Stone flow commutes unconditionally with `Γ(U(a))`.** -/
theorem qgMomContOuterTranslationU_comm_outerStoneFlow (P : QgParams) (a : Fin 3 → ℝ) (t : ℝ) :
    (qgMomContOuterTranslationCLM a).comp (qgTorsionOuterStoneFlow P t) =
      (qgTorsionOuterStoneFlow P t).comp (qgMomContOuterTranslationCLM a) := by
  rw [qgTorsion_outerStoneFlow_eq_gammaBosonic]
  unfold qgMomContOuterTranslationCLM
  have hU : ∀ x, ‖qgMomContTranslationCLM a x‖ = ‖x‖ := fun x =>
    (qgMomContTranslationU a).norm_map x
  have hV : ∀ x, ‖qgTorsionInnerStoneFlow P t x‖ = ‖x‖ :=
    (qgTorsionInnerFriedrichsUSA P).norm_stoneU_apply t
  have hPU : ∀ x,
      ‖((qgMomContTranslationCLM a).comp (qgTorsionInnerStoneFlow P t)) x‖ = ‖x‖ := fun x => by
    change ‖qgMomContTranslationCLM a (qgTorsionInnerStoneFlow P t x)‖ = ‖x‖
    rw [hU, hV]
  have hUP : ∀ x,
      ‖((qgTorsionInnerStoneFlow P t).comp (qgMomContTranslationCLM a)) x‖ = ‖x‖ := fun x => by
    change ‖qgTorsionInnerStoneFlow P t (qgMomContTranslationCLM a x)‖ = ‖x‖
    rw [hV, hU]
  rw [← qg_gammaBosonic_comp (L2dSpace 12)
      (qgMomContTranslationCLM a) (qgTorsionInnerStoneFlow P t) hU hV hPU,
    ← qg_gammaBosonic_comp (L2dSpace 12)
      (qgTorsionInnerStoneFlow P t) (qgMomContTranslationCLM a) hV hU hUP]
  exact qg_gammaBosonicCompleteCLM_congr (L2dSpace 12)
    (qgMomContTranslationU_comm_innerStoneFlow P a t) hPU hUP

/-- No nonzero vector in `L²(ℝ¹²)` is invariant under all spatial translations. -/
theorem qgMomCont_no_translation_invariant_nonzero_vector (ψ : L2d 12)
    (hinv : ∀ a : Fin 3 → ℝ, qgMomContTranslationU a ψ = ψ) : ψ = 0 :=
  gen_no_translation_invariant_nonzero_vector (by norm_num) ψ hinv

/-- No pure rank-one projector `|ψ⟩⟨ψ|` (`ψ ≠ 0`) on `L²(ℝ¹²)` is translation-invariant. -/
theorem qgMomCont_pure_projector_not_translation_invariant {ψ : L2d 12} (hψ : ψ ≠ 0) :
    ¬ ∀ a : Fin 3 → ℝ,
      (qgMomContTranslationCLM a).comp (rankOneProj ψ) =
        (rankOneProj ψ).comp (qgMomContTranslationCLM a) :=
  gen_pure_projector_not_translation_invariant (by norm_num) hψ

/-- No nonzero `k`-independent function is square-integrable on `ℝ¹²`. -/
theorem qgMomCont_const_k_not_square_integrable (f : Vd 12 → ℂ)
    (hdep : ∀ x y : Vd 12, (∀ j : Fin 12, 3 ≤ j.val → x j = y j) → f x = f y)
    (hmem : MemLp f 2 (volume : Measure (Vd 12))) : f =ᵐ[volume] 0 :=
  gen_const_k_not_square_integrable (by norm_num) f hdep hmem

/-- Translation-invariant mixed density operator on `L²(ℝ¹²)`. -/
def qgTranslationMix (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → Fin 3 → ℝ) (ψ : L2d 12) : DensityMix (L2d 12) where
  size := n
  weight := w
  state j := qgMomContTranslationU (a j) ψ
  weight_nonneg := hw0
  weight_sum := hw1

/-- **Return-amplitude invariance for translation-mixed QG triad/torsion states.** -/
theorem qgTranslationMix_return_amplitude_eq (P : QgParams) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → Fin 3 → ℝ) (ψ : L2d 12) :
    (qgTranslationMix n w hw0 hw1 a ψ).exp (qgTorsionInnerStoneFlow P t) =
      inner ℂ ψ (qgTorsionInnerStoneFlow P t ψ) := by
  unfold DensityMix.exp qgTranslationMix
  have hterm : ∀ j : Fin n,
      inner ℂ (qgMomContTranslationU (a j) ψ)
          (qgTorsionInnerStoneFlow P t (qgMomContTranslationU (a j) ψ)) =
        inner ℂ ψ (qgTorsionInnerStoneFlow P t ψ) := fun j => by
    have hcomm := congrArg (fun L : L2d 12 →L[ℂ] L2d 12 => L ψ)
      (qgMomContTranslationU_comm_innerStoneFlow P (a j) t)
    change qgMomContTranslationU (a j) (qgTorsionInnerStoneFlow P t ψ) =
      qgTorsionInnerStoneFlow P t (qgMomContTranslationU (a j) ψ) at hcomm
    rw [← hcomm]
    exact (qgMomContTranslationU (a j)).inner_map_map ψ (qgTorsionInnerStoneFlow P t ψ)
  simp_rw [hterm]
  rw [← Finset.sum_mul, show (∑ j : Fin n, ((w j : ℝ) : ℂ)) = ((∑ j : Fin n, w j : ℝ) : ℂ) by
    push_cast; rfl, hw1, Complex.ofReal_one, one_mul]

/-- **Global `k → 0` bounded continuous observable limit on `L²(ℝ³_k × ℝ⁹_e)`.** -/
theorem qgMomCont_k0_bounded_continuous_observable_limit
    (f : (Fin 3 → ℝ) → ℂ) (hf_meas : StronglyMeasurable f) (M : ℝ)
    (hM : ∀ k : Fin 3 → ℝ, ‖f k‖ ≤ M) (hf_cont : ContinuousAt f 0) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (nhds 0) ∧
      Tendsto (fun n =>
        ∫ k : Fin 3 → ℝ, f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ))
        atTop (nhds (f 0)) := by
  obtain ⟨K, hK, -, -, hS⟩ := ymMomCont_k0_constrained_sequence 3 0 (fun _ _ _ => 0) 1
  refine ⟨K, hK, hS, ?_⟩
  exact tendsto_integral_mul_pgLp_sq_of_secondMoment_zero K hK hS f hf_meas M hM hf_cont

/-- **Global spatial `SO(3)` invariance of the momentum norm squared:**
any orthogonal matrix `R : Matrix (Fin 3) (Fin 3) ℝ` with `Rᵀ * R = 1` preserves `∑ k_j²`. -/
theorem qgSpatialRot_k_normSq_eq (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (k : Fin 3 → ℝ) :
    ∑ i : Fin 3, (∑ j : Fin 3, R i j * k j) ^ 2 = ∑ j : Fin 3, k j ^ 2 := by
  have h1 : ∀ j l : Fin 3, ∑ i : Fin 3, R i j * R i l = if j = l then 1 else 0 := fun j l => by
    have := congrFun (congrFun hR j) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  calc ∑ i : Fin 3, (∑ j : Fin 3, R i j * k j) ^ 2
      = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, (R i j * R i l) * (k j * k l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ j : Fin 3, ∑ l : Fin 3, (∑ i : Fin 3, R i j * R i l) * (k j * k l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin 3, ∑ l : Fin 3, (if j = l then (1 : ℝ) else 0) * (k j * k l) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [h1 j l]
    _ = ∑ j : Fin 3, k j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [sq]

/-- **Global spatial `SO(3)` invariance of the triad quartic/mass invariant `∑_{i,a} (e_i^a)²`.** -/
theorem qgSpatialRot_triad_normSq_eq (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (e : Fin 3 → Fin 3 → ℝ) :
    ∑ a : Fin 3, ∑ i : Fin 3, (∑ j : Fin 3, R i j * e j a) ^ 2 =
      ∑ a : Fin 3, ∑ j : Fin 3, e j a ^ 2 :=
  Finset.sum_congr rfl fun a _ => qgSpatialRot_k_normSq_eq R hR (fun j => e j a)

/-- **Global spatial `SO(3)` invariance of the torsion-curl energy `∑_{l,a} ((k × e^a)_l)²`:**
by Lagrange's identity `‖k × e‖² = ‖k‖² ‖e‖² - (k · e)²`, every orthogonal `R` preserves
`‖k × e^a‖²` identically. -/
theorem qgSpatialRot_torsionCross_normSq_eq (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (k : Fin 3 → ℝ) (e : Fin 3 → ℝ) :
    let cross (u v : Fin 3 → ℝ) (l : Fin 3) : ℝ :=
      ∑ j : Fin 3, ∑ m : Fin 3, levi l j m * u j * v m
    let rk (i : Fin 3) : ℝ := ∑ j : Fin 3, R i j * k j
    let re (i : Fin 3) : ℝ := ∑ j : Fin 3, R i j * e j
    ∑ l : Fin 3, (cross rk re l) ^ 2 = ∑ l : Fin 3, (cross k e l) ^ 2 := by
  intro cross rk re
  have hlag : ∀ u v : Fin 3 → ℝ,
      ∑ l : Fin 3, (cross u v l) ^ 2 =
        (∑ j : Fin 3, u j ^ 2) * (∑ j : Fin 3, v j ^ 2) - (∑ j : Fin 3, u j * v j) ^ 2 := by
    intro u v
    simp only [cross, Fin.sum_univ_three, levi, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  have hdot : ∑ i : Fin 3, rk i * re i = ∑ j : Fin 3, k j * e j := by
    have h1 : ∀ j l : Fin 3, ∑ i : Fin 3, R i j * R i l = if j = l then 1 else 0 := fun j l => by
      have := congrFun (congrFun hR j) l
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    calc ∑ i : Fin 3, (∑ j : Fin 3, R i j * k j) * (∑ l : Fin 3, R i l * e l)
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, (R i j * R i l) * (k j * e l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j : Fin 3, ∑ l : Fin 3, (∑ i : Fin 3, R i j * R i l) * (k j * e l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin 3, ∑ l : Fin 3, (if j = l then (1 : ℝ) else 0) * (k j * e l) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [h1 j l]
      _ = ∑ j : Fin 3, k j * e j := by
            refine Finset.sum_congr rfl fun j _ => by simp
  rw [hlag rk re, hlag k e, qgSpatialRot_k_normSq_eq R hR k,
    qgSpatialRot_k_normSq_eq R hR e, hdot]

end

end BookProof.QgMomCont
