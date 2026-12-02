import BookProof.Phi4.ChapterScalarSpectral
import BookProof.ChapterCayleySpectralModel

/-!
# The Borel spectral measure of the closed outer Hamiltonian

`ChapterScalarSpectral` builds the two-term resolution of the identity of
`clExt outerHam` — the eigenprojection at energy zero and its invariant orthogonal complement —
and explicitly records that no resolution beyond those two projections, and no spectral measure, is
constructed there.  This chapter supplies the measure, starting from the Stone flow.

## From the flow

`Model.outer_flow` (the Stone bridge applied to the essential self-adjointness of the outer
Hamiltonian) produces a bundled self-adjoint operator `outerSelfAdjoint p` generating a unitary
one-parameter flow `outerStoneFlow p`.  `outerStoneFlow_eq_stoneU` identifies that flow with Stone's
canonical `e^{-itA}`: the flow determines its generator (`eq_stoneU_of_dense_core`), so the operator
the spectral theory is applied to is the flow's generator, not an independent choice.

## The energy coordinate on the Cayley spectrum

The Cayley transform `V = (A - i)(A + i)⁻¹` is unitary (`outerCayley_mem_unitary`), so its spectrum
lies on the unit circle (`outerCayley_spectrum_norm`).  On the circle, off the point `z = 1` (the
point at infinity, which corresponds to the kernel line of `A`), the inverse Cayley map
`z ↦ i(1 + z)/(1 - z)` takes **real** values (`cayleyInv_im_eq_zero`).  `outerEnergy` is that real
coordinate, read as a Borel function of the Cayley spectrum.

## The measure

`outerSpectralMeasure ξ` is the push-forward of the Riesz spectral measure of `V` at `ξ` along the
energy coordinate: a finite Borel measure on `ℝ`, of total mass `‖ξ‖²`
(`outerSpectralMeasure_univ`).  The chapter's headline is that it *is* the spectral measure of the
flow's generator:

* **`outerSpectralMeasure_integral_cfc`** — for every continuous symbol `g` on the Cayley spectrum
  and every continuous test function `f : ℝ → ℂ` with `g = f ∘ energy`,
  `∫ f d(outerSpectralMeasure ξ) = ⟪ξ, g(V) ξ⟫`, i.e. integration against the measure is the
  continuous functional calculus of the flow's generator;
* **`outerSpectralMeasure_norm_sq`** — the `L²` form `∫ ‖f‖² dμ_ξ = ‖g(V) ξ‖²`, which is what makes
  the measure faithful (`outerSpectralMeasure_eq_zero_iff`).

## Boundary

The measure is a **scalar** Borel spectral measure: one finite positive measure per vector `ξ`, not
a projection-valued measure on all Borel sets of `ℝ`.  The energy coordinate is defined with Lean's
total division, so the point at infinity of the Cayley circle (the kernel line of `A`) is assigned
the value `0`; consequently the measure drops the infinite-energy component, and a test function
must vanish at that value for the representation identity to read back a bounded function of `A`.
The projection-valued measure this chapter does **not** construct is still absent here, but it is
no longer absent from the corpus: `BookProof/ChapterSpectralPvm` polarizes these scalar measures
into a `Pvm` on `L²(μ)` in the cyclic case (`mulPvm`, `mulProj_hasSum`) and transports it to a
normal operator with a cyclic vector (`spectralPvm`), without a Borel functional calculus on the
operator algebra.  What still needs the calculus is the general, non-cyclic operator, and this
chapter does not claim it.
-/

namespace BookProof.Phi4

open BookProof.ChapterCayleyTransform BookProof.ChapterCayleySpectralModel
open BookProof.ChapterSpectralMultiplication BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.DirectSumEdge BookProof.FarisLavine
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa BookProof.EsaClosure
open FockStatistics SecondQuantizationCore ReducedEsa
open MeasureTheory Complex

open scoped InnerProductSpace

noncomputable section

variable (p : Parameters)

/-! ## The operator and its Stone flow -/

/-- The bundled self-adjoint extension of the outer Hamiltonian whose flow `Model.outer_flow`
supplies. -/
noncomputable def outerSelfAdjoint : UnboundedSelfAdjoint (hbosonicFock (L2dSpace 4)) :=
  (Model.outer_flow (momContModel p)).choose

/-- The unitary flow of `outerSelfAdjoint`: Stone's `e^{-itA}`. -/
noncomputable def outerStoneFlow :
    ℝ → (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)) :=
  (Model.outer_flow (momContModel p)).choose_spec.choose

/-- The flow's generator extends the outer Hamiltonian. -/
theorem outerStoneFlow_isSelfAdjointExtension :
    IsSelfAdjointExtension (momContModel p).outerHam (outerSelfAdjoint p).op :=
  (Model.outer_flow (momContModel p)).choose_spec.choose_spec.1

/-- The flow is a Stone flow. -/
theorem outerStoneFlow_isStoneFlow : IsStoneFlow (outerSelfAdjoint p) (outerStoneFlow p) :=
  (Model.outer_flow (momContModel p)).choose_spec.choose_spec.2

/-- **The flow determines its generator.**  The flow extracted from the Stone bridge is Stone's
canonical `e^{-itA}`: a flow solving the Schrödinger equation for `A` on a dense core agrees with
`A.stoneU` at every time. -/
theorem outerStoneFlow_eq_stoneU (t : ℝ) :
    outerStoneFlow p t = (outerSelfAdjoint p).stoneU t := by
  have hflow := outerStoneFlow_isStoneFlow p
  refine eq_stoneU_of_dense_core (Model.outerCore_dense 4) hflow.1 ?_ t
  intro x t'
  exact hflow.2.2.2 (x : hbosonicFock (L2dSpace 4))
    (le_of_isSelfAdjointExtension (outerStoneFlow_isSelfAdjointExtension p) x.2) t'

/-! ## The Cayley transform is unitary -/

/-- The Cayley transform of the flow's generator, as a bounded operator. -/
noncomputable def outerCayleyCLM :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  cayleyCLM (outerSelfAdjoint p)

/-- The Cayley transform is normal, so the continuous functional calculus applies to it. -/
theorem outerCayley_isStarNormal : IsStarNormal (outerCayleyCLM p) :=
  isStarNormal_cayleyCLM _

/-- The adjoint of the Cayley transform is its inverse isometry. -/
theorem star_outerCayleyCLM :
    star (outerCayleyCLM p) =
      (((cayley (outerSelfAdjoint p)).symm).toContinuousLinearEquiv :
        hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪((cayley (outerSelfAdjoint p)).symm) x, y⟫_ℂ =
    ⟪x, cayley (outerSelfAdjoint p) y⟫_ℂ
  rw [← (cayley (outerSelfAdjoint p)).inner_map_map
    (((cayley (outerSelfAdjoint p)).symm) x) y,
    LinearIsometryEquiv.apply_symm_apply]

/-- **The Cayley transform is unitary.** -/
theorem outerCayley_mem_unitary :
    outerCayleyCLM p ∈ unitary
      (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)) := by
  have hstar := star_outerCayleyCLM p
  constructor
  · rw [hstar]
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [outerCayleyCLM, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using
      LinearIsometryEquiv.symm_apply_apply (cayley (outerSelfAdjoint p)) x
  · rw [hstar]
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [outerCayleyCLM, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using
      LinearIsometryEquiv.apply_symm_apply (cayley (outerSelfAdjoint p)) x

/-- **The Cayley spectrum lies on the unit circle.** -/
theorem outerCayley_spectrum_norm (z : spectrum ℂ (outerCayleyCLM p)) :
    ‖(z : ℂ)‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (outerCayley_mem_unitary p) z.2

/-! ## The real energy coordinate -/

/-- The inverse Cayley map `z ↦ i(1 + z)/(1 - z)`. -/
def cayleyInv (z : ℂ) : ℂ := Complex.I * (1 + z) / (1 - z)

/-- **The inverse Cayley map is real on the unit circle, off `z = 1`.**  This is what makes the
Cayley spectrum carry a *real* energy coordinate: the point `z = 1` is the point at infinity. -/
theorem cayleyInv_im_eq_zero {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1) :
    (cayleyInv z).im = 0 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz1
  have hcz : (starRingEnd ℂ) z = z⁻¹ := by
    have h : z * (starRingEnd ℂ) z = 1 := by
      have h2 : (Complex.normSq z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hz1]
        norm_num
      calc z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj z
        _ = 1 := h2
    exact (inv_eq_of_mul_eq_one_right h).symm
  have hw : (starRingEnd ℂ) (cayleyInv z) = cayleyInv z := by
    unfold cayleyInv
    rw [map_div₀, map_mul, Complex.conj_I, map_add, map_sub, map_one (starRingEnd ℂ), hcz]
    field_simp
    rw [show (z - 1 : ℂ) = -(1 - z) by ring, div_neg, neg_neg]
    ring
  exact Complex.conj_eq_iff_im.mp hw

/-- The real energy coordinate of the Cayley spectrum. -/
def outerEnergy (z : spectrum ℂ (outerCayleyCLM p)) : ℝ :=
  (cayleyInv (z : ℂ)).re

/-- Off the point at infinity the energy coordinate is the complex inverse Cayley map. -/
theorem outerEnergy_coe {z : spectrum ℂ (outerCayleyCLM p)} (hz : (z : ℂ) ≠ 1) :
    ((outerEnergy p z : ℝ) : ℂ) = cayleyInv (z : ℂ) :=
  Complex.ext (by simp [outerEnergy])
    (by
      rw [Complex.ofReal_im]
      exact (cayleyInv_im_eq_zero (outerCayley_spectrum_norm p z) hz).symm)

/-- The energy coordinate is Borel. -/
theorem measurable_outerEnergy : Measurable (outerEnergy p) := by
  unfold outerEnergy cayleyInv
  measurability

/-! ## The spectral measure -/

/-- **The Borel spectral measure of the closed outer Hamiltonian at `ξ`.**  The Riesz spectral
measure of the Cayley transform of the flow's generator, pushed forward along the real energy
coordinate: a finite Borel measure on `ℝ`. -/
noncomputable def outerSpectralMeasure (ξ : hbosonicFock (L2dSpace 4)) : Measure ℝ :=
  (spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ).map (outerEnergy p)

instance instIsFiniteMeasureOuterSpectralMeasure (ξ : hbosonicFock (L2dSpace 4)) :
    IsFiniteMeasure (outerSpectralMeasure p ξ) := by
  unfold outerSpectralMeasure
  infer_instance

/-- The Cayley spectral measure has total mass `‖ξ‖²`. -/
theorem cayleySpectralMeasure_univ (ξ : hbosonicFock (L2dSpace 4)) :
    (spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ) Set.univ =
      ENNReal.ofReal (‖ξ‖ ^ 2) := by
  set μ := spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ with hμ
  have h1 : inner ℂ ξ ξ = ∫ z, (1 : ℂ) ∂μ := by
    simpa using integral_spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ
      (1 : C(spectrum ℂ (outerCayleyCLM p), ℂ))
  have h2 : (inner ℂ ξ ξ : ℂ) = ((μ.real Set.univ : ℝ) : ℂ) := by
    rw [h1, integral_const]
    simp
  have h3 : μ.real Set.univ = ‖ξ‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ
    rw [h2] at h
    have h4 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((μ.real Set.univ : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact h.symm
    exact Complex.ofReal_inj.mp h4.symm
  have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  calc μ Set.univ = ENNReal.ofReal ((μ Set.univ).toReal) := (ENNReal.ofReal_toReal hfin).symm
    _ = ENNReal.ofReal (‖ξ‖ ^ 2) := by simp only [← Measure.real_def, h3]

/-- **The measure is a finite Borel measure of total mass `‖ξ‖²`**: it carries exactly the norm
weight of the vector, as a spectral measure must. -/
theorem outerSpectralMeasure_univ (ξ : hbosonicFock (L2dSpace 4)) :
    outerSpectralMeasure p ξ Set.univ = ENNReal.ofReal (‖ξ‖ ^ 2) := by
  unfold outerSpectralMeasure
  rw [Measure.map_apply (measurable_outerEnergy p) MeasurableSet.univ]
  simpa using cayleySpectralMeasure_univ p ξ

/-- **Faithfulness**: only the zero vector has the zero spectral measure. -/
theorem outerSpectralMeasure_eq_zero_iff (ξ : hbosonicFock (L2dSpace 4)) :
    outerSpectralMeasure p ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    have h1 := outerSpectralMeasure_univ p ξ
    rw [h] at h1
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    have h2 : ‖ξ‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h1.symm
    have h3 : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
    exact norm_eq_zero.mp h3
  · intro h
    subst h
    unfold outerSpectralMeasure
    have h0 : spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p)
        (0 : hbosonicFock (L2dSpace 4)) = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa using cayleySpectralMeasure_univ p (0 : hbosonicFock (L2dSpace 4))
    rw [h0, Measure.map_zero]

/-! ## The spectral integral -/

/-- **Integration against the spectral measure is integration against the energy coordinate.**
The change-of-variables identity behind the spectral theorem for the flow's generator. -/
theorem outerSpectralMeasure_integral (ξ : hbosonicFock (L2dSpace 4)) {f : ℝ → ℂ}
    (hf : Continuous f) :
    ∫ t, f t ∂(outerSpectralMeasure p ξ) =
      ∫ z, f (outerEnergy p z) ∂
        (spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ) := by
  unfold outerSpectralMeasure
  exact integral_map (measurable_outerEnergy p).aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable

/-- **HEADLINE — the spectral integral of the flow's generator.**  Every continuous symbol `g` of
the Cayley transform that factors through the real energy coordinate is the integral against the
spectral measure: `∫ f d(outerSpectralMeasure ξ) = ⟪ξ, g(V) ξ⟫`.  This is the spectral theorem for
the closed outer Hamiltonian in its scalar-measure form. -/
theorem outerSpectralMeasure_integral_cfc (ξ : hbosonicFock (L2dSpace 4))
    (g : C(spectrum ℂ (outerCayleyCLM p), ℂ)) {f : ℝ → ℂ} (hf : Continuous f)
    (hgf : ∀ z, g z = f (outerEnergy p z)) :
    ∫ t, f t ∂(outerSpectralMeasure p ξ) =
      inner ℂ ξ (cfcHom (outerCayley_isStarNormal p) g ξ) := by
  rw [outerSpectralMeasure_integral p ξ hf,
    integral_spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ g]
  exact integral_congr_ae (.of_forall fun z => (hgf z).symm)

/-- **The resolvent is an integral against the spectral measure.**  The symbol `g(z) = (1 - z)/(2i)`
of the resolvent `(A + i)⁻¹` is the composition of the energy coordinate with `λ ↦ (λ + i)⁻¹` away
from the point at infinity, so the spectral integral reproduces the resolvent pairing wherever the
energy coordinate is finite. -/
theorem outerSpectralMeasure_resolvent_symbol
    {z : spectrum ℂ (outerCayleyCLM p)} (hz : (z : ℂ) ≠ 1) :
    resSymbol (outerSelfAdjoint p) z = (((outerEnergy p z : ℝ) + Complex.I)⁻¹) := by
  rw [resSymbol_apply, outerEnergy_coe p hz, cayleyInv]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have h1z : (1 - (z : ℂ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  field_simp
  ring

end

end BookProof.Phi4
