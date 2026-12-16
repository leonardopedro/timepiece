import BookProof.Phi4.ChapterScalarSpectralMeasure
import BookProof.Phi4.ChapterScalarResolventIntegral
import BookProof.Phi4.ChapterScalarInnerSpectral
import BookProof.InducedSystems.ChapterBorelFunctionalCalculus

/-!
# Projection-valued measures for the continuous-momentum scalar model

The scalar spectral measure of `ChapterScalarSpectralMeasure` is upgraded to a
projection-valued measure on `ℝ` by pushing forward the general non-cyclic spectral
PVM of `ChapterSpectralPvmGeneral` along the real energy coordinate.  The scalar
measure of the resulting PVM agrees with `outerSpectralMeasure`.  The same
construction is carried out for the inner fibre Hamiltonian (`innerPvm`).
-/

namespace BookProof.Phi4

open MeasureTheory Complex
open BookProof.ChapterPvmMeasure
open BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform BookProof.ChapterCayleySpectralModel
open BookProof.ChapterSpectralMultiplication BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa BookProof.FarisLavine
open FockStatistics SecondQuantizationCore ReducedEsa
open scoped InnerProductSpace

noncomputable section

variable (p : Parameters)

/-! ## Outer PVM -/

/-- **The outer spectral PVM on `ℝ`**: the general spectral PVM of the Cayley
transform of the outer self-adjoint operator, pushed forward along the real
energy coordinate. -/
noncomputable def outerPvm (p : Parameters) :
    Pvm ℝ (hbosonicFock (L2dSpace 4)) :=
  (spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).map
    (measurable_outerEnergy p)

@[simp] theorem outerPvm_p_apply (E : Set ℝ) :
    (outerPvm p).p E =
      (spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
        (outerEnergy p ⁻¹' E) := rfl

/-- The scalar measure of `outerPvm` is the outer spectral measure of
`ChapterScalarSpectralMeasure`. -/
theorem pvmMeasure_outerPvm (ξ : hbosonicFock (L2dSpace 4)) :
    pvmMeasure (outerPvm p) ξ = outerSpectralMeasure p ξ := by
  rw [outerPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]
  rfl

/-- **Independence of the value at the point at infinity `z = 1`.**  Two bounded
Borel symbols on the Cayley spectrum that agree off the singleton `{z | z = 1}`
have the same bounded Borel functional calculus, because that point carries no
spectral mass for any vector. -/
theorem outerBorelCalculus_indep_at_one
    {f g : spectrum ℂ (outerCayleyCLM p) → ℂ}
    (hf : Measurable f) (Cf : ℝ) (hCf : 0 ≤ Cf) (hbf : ∀ z, ‖f z‖ ≤ Cf)
    (hg : Measurable g) (Cg : ℝ) (hCg : 0 ≤ Cg) (hbg : ∀ z, ‖g z‖ ≤ Cg)
    (hfg : ∀ z : spectrum ℂ (outerCayleyCLM p), (z : ℂ) ≠ 1 → f z = g z) :
    borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p) hf Cf hCf hbf =
      borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p) hg Cg hCg hbg := by
  rw [borelCalculus_eq_iff_independent]
  intro ξ
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (outerCayleyCLM p)
  · have hnull : spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ
        {z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | (z : ℂ) = 1} = 0 :=
      outerCayley_spectralMeasure_singleton_one_eq_zero p ξ h1
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    exact hfg z hz
  · have hEq : {z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact h1 (hz ▸ z.2)
    have hnull : spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ
        {z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | (z : ℂ) = 1} = 0 := by
      rw [hEq, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    exact hfg z hz

/-! ## Inner PVM -/

/-- The bundled self-adjoint extension of the inner fibre Hamiltonian. -/
noncomputable def innerSelfAdjoint (p : Parameters) : UnboundedSelfAdjoint (L2d 4) :=
  ((momContModel p).inner_flow).choose

/-- The Stone flow of `innerSelfAdjoint`. -/
noncomputable def innerStoneFlow (p : Parameters) :
    ℝ → (L2d 4 →L[ℂ] L2d 4) :=
  ((momContModel p).inner_flow).choose_spec.choose

/-- The flow's generator extends the inner Hamiltonian. -/
theorem innerStoneFlow_isSelfAdjointExtension :
    IsSelfAdjointExtension (momContModel p).innerHam (innerSelfAdjoint p).op :=
  ((momContModel p).inner_flow).choose_spec.choose_spec.1

/-- The flow is a Stone flow. -/
theorem innerStoneFlow_isStoneFlow :
    IsStoneFlow (innerSelfAdjoint p) (innerStoneFlow p) :=
  ((momContModel p).inner_flow).choose_spec.choose_spec.2

/-- The Cayley transform of the inner generator, as a bounded operator. -/
noncomputable def innerCayleyCLM : L2d 4 →L[ℂ] L2d 4 :=
  cayleyCLM (innerSelfAdjoint p)

/-- The inner Cayley transform is normal. -/
theorem innerCayley_isStarNormal : IsStarNormal (innerCayleyCLM p) :=
  isStarNormal_cayleyCLM _

/-- The adjoint of the inner Cayley transform is its inverse isometry. -/
theorem star_innerCayleyCLM :
    star (innerCayleyCLM p) =
      (((cayley (innerSelfAdjoint p)).symm).toContinuousLinearEquiv :
        L2d 4 →L[ℂ] L2d 4) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪((cayley (innerSelfAdjoint p)).symm) x, y⟫_ℂ =
    ⟪x, cayley (innerSelfAdjoint p) y⟫_ℂ
  rw [← (cayley (innerSelfAdjoint p)).inner_map_map
    (((cayley (innerSelfAdjoint p)).symm) x) y,
    LinearIsometryEquiv.apply_symm_apply]

/-- The inner Cayley transform is unitary. -/
theorem innerCayley_mem_unitary :
    innerCayleyCLM p ∈ unitary (L2d 4 →L[ℂ] L2d 4) := by
  have hstar := star_innerCayleyCLM p
  constructor
  · rw [hstar]
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [innerCayleyCLM, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using
      LinearIsometryEquiv.symm_apply_apply (cayley (innerSelfAdjoint p)) x
  · rw [hstar]
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [innerCayleyCLM, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using
      LinearIsometryEquiv.apply_symm_apply (cayley (innerSelfAdjoint p)) x

/-- The inner Cayley spectrum lies on the unit circle. -/
theorem innerCayley_spectrum_norm (z : spectrum ℂ (innerCayleyCLM p)) :
    ‖(z : ℂ)‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (innerCayley_mem_unitary p) z.2

/-- The real energy coordinate of the inner Cayley spectrum. -/
def innerEnergy (z : spectrum ℂ (innerCayleyCLM p)) : ℝ :=
  (cayleyInv (z : ℂ)).re

/-- The inner energy coordinate is Borel. -/
theorem measurable_innerEnergy : Measurable (innerEnergy p) := by
  unfold innerEnergy cayleyInv
  measurability

/-- **The inner spectral PVM on `ℝ`**. -/
noncomputable def innerPvm (p : Parameters) : Pvm ℝ (L2d 4) :=
  (spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).map
    (measurable_innerEnergy p)

@[simp] theorem innerPvm_p_apply (E : Set ℝ) :
    (innerPvm p).p E =
      (spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
        (innerEnergy p ⁻¹' E) := rfl

/-- The scalar measure of `innerPvm` is the energy push-forward of the inner Cayley
spectral measure. -/
theorem pvmMeasure_innerPvm (ξ : L2d 4) :
    pvmMeasure (innerPvm p) ξ =
      (spectralMeasure (innerCayleyCLM p) (innerCayley_isStarNormal p) ξ).map
        (innerEnergy p) := by
  rw [innerPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

end

end BookProof.Phi4
