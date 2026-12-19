import BookProof.Qym.ChapterYangMillsFriedrichsFlow
import BookProof.Qym.ChapterYangMillsMehlerBridge
import BookProof.Qym.ChapterYangMillsGaussParity
import BookProof.Qym.ChapterYangMillsGaussRotationFlow
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Toolbox.ChapterFriedrichsFormGap

/-!
# Borel PVMs, symmetries, and time reversal for the Yang–Mills Friedrichs flow

Workstream `Y7` of `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`.  The abstract spectral-PVM
machinery of `ChapterScalarSpectralPvm` is applied to the one-particle and bosonic
Yang–Mills Friedrichs extensions of `Y6`.

* `ymInnerPvm` / `ymOuterPvm` — pushforward Borel PVMs on `ℝ` via `Pvm.map`.
* `ymInner_borelCalculus_exp_eq_stoneFlow` / `ymOuter_borelCalculus_exp_eq_stoneFlow`
  and the resolvent Borel identities.
* `ymInnerPvm_Ioo_zero_gap_eq_zero` — conditional gap projection from a one-particle
  form gap `HasOneParticleFormGapPoly fabc μ`.
* `ymOuterPvm_Ioo_zero_gap_eq_zero` — conditional gap projection on the outer Fock
  PVM, from an explicit outer zero-vacuum form gap.  The transfer of the
  one-particle form gap to this outer gap is not proved here.
* `ym_pvm_comm_of_comm_stoneFlow` — the PVM commutation criterion from a Stone-flow
  symmetry, plus concrete definitions for the colour rotation and field parity.
* `ymOuterConj` and `ymOuterConj_purePowBosonicState` — the antilinear lift
  `Γ(conjL2)` on `hbosonicFock (L²(ℝ⁹⁹))`.

No mass gap, continuum limit, or global existence is claimed.  The module is
`sorry`-free and `axiom`-free.
-/

namespace BookProof.YangMillsSpectralPvm

open MeasureTheory Complex
open scoped InnerProductSpace ENNReal

open BookProof.YangMillsFriedrichsFlow
open BookProof.YangMillsMehlerBridge
open BookProof.YangMillsNonAbelianEsa
open BookProof.FarisLavine
open BookProof.ChapterSpectralMultiplication
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical
open BookProof.FriedrichsFormGap
open BookProof.SecondQuantizationFriedrichs
open BookProof.ChapterStoneResolvent
open BookProof.ChapterPvmMeasure
open BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleySpectralModel
open BookProof.StoneBridge
open BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.ReducedEsa
open BookProof.TensorCore
open BookProof.TensorPerm
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore
open BookProof.Phi4
open BookProof.Qym.GaussParity
open BookProof.Qym.GaussRotationFlow
open BookProof.BookBrstYangMills

noncomputable section

/-! ## Inner and outer Cayley transforms and PVMs -/

/-- The Cayley transform of the one-particle Yang–Mills Friedrichs extension. -/
noncomputable def ymInnerCayleyCLM (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    L2d 99 →L[ℂ] L2d 99 :=
  cayleyCLM (ymInnerFriedrichsUSA fabc)

/-- The inner Cayley transform is normal. -/
theorem ymInnerCayley_isStarNormal (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    IsStarNormal (ymInnerCayleyCLM fabc) :=
  isStarNormal_cayleyCLM _

/-- The real energy coordinate of the inner Cayley spectrum. -/
def ymInnerEnergy {fabc : Fin 8 → Fin 8 → Fin 8 → ℝ}
    (z : spectrum ℂ (ymInnerCayleyCLM fabc)) : ℝ :=
  (cayleyInv (z : ℂ)).re

/-- The inner energy coordinate is Borel. -/
theorem measurable_ymInnerEnergy (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Measurable (ymInnerEnergy (fabc := fabc)) := by
  unfold ymInnerEnergy cayleyInv
  measurability

/-- **The inner spectral PVM on `ℝ`.** -/
noncomputable def ymInnerPvm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Pvm ℝ (L2d 99) :=
  (spectralPvmGeneral (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)).map
    (measurable_ymInnerEnergy fabc)

@[simp] theorem ymInnerPvm_p_apply (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (E : Set ℝ) :
    (ymInnerPvm fabc).p E =
      (spectralPvmGeneral (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)).p
        (ymInnerEnergy (fabc := fabc) ⁻¹' E) := rfl

/-- The scalar measure of `ymInnerPvm` is the pushforward of the inner Cayley
spectral measure. -/
theorem pvmMeasure_ymInnerPvm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (ξ : L2d 99) :
    pvmMeasure (ymInnerPvm fabc) ξ =
      (spectralMeasure (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc) ξ).map
        (ymInnerEnergy (fabc := fabc)) := by
  rw [ymInnerPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

/-- The Cayley transform of the outer Yang–Mills Friedrichs extension. -/
noncomputable def ymOuterCayleyCLM (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99) :=
  cayleyCLM (ymOuterFriedrichsUSA fabc)

/-- The outer Cayley transform is normal. -/
theorem ymOuterCayley_isStarNormal (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    IsStarNormal (ymOuterCayleyCLM fabc) :=
  isStarNormal_cayleyCLM _

/-- The real energy coordinate of the outer Cayley spectrum. -/
def ymOuterEnergy {fabc : Fin 8 → Fin 8 → Fin 8 → ℝ}
    (z : spectrum ℂ (ymOuterCayleyCLM fabc)) : ℝ :=
  (cayleyInv (z : ℂ)).re

/-- The outer energy coordinate is Borel. -/
theorem measurable_ymOuterEnergy (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Measurable (ymOuterEnergy (fabc := fabc)) := by
  unfold ymOuterEnergy cayleyInv
  measurability

/-- **The outer spectral PVM on `ℝ`.** -/
noncomputable def ymOuterPvm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Pvm ℝ (hbosonicFock (L2dSpace 99)) :=
  (spectralPvmGeneral (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc)).map
    (measurable_ymOuterEnergy fabc)

@[simp] theorem ymOuterPvm_p_apply (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (E : Set ℝ) :
    (ymOuterPvm fabc).p E =
      (spectralPvmGeneral (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc)).p
        (ymOuterEnergy (fabc := fabc) ⁻¹' E) := rfl

/-- The scalar measure of `ymOuterPvm` is the pushforward of the outer Cayley
spectral measure. -/
theorem pvmMeasure_ymOuterPvm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (ξ : hbosonicFock (L2dSpace 99)) :
    pvmMeasure (ymOuterPvm fabc) ξ =
      (spectralMeasure (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc) ξ).map
        (ymOuterEnergy (fabc := fabc)) := by
  rw [ymOuterPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

/-! ## Borel functional calculus identities -/

private theorem meas_ymExpEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) (t : ℝ) :
    Measurable fun z : spectrum ℂ (cayleyCLM T) =>
      Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ)) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_energyOfCayley T)))

private theorem norm_ymExpEnergy_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : UnboundedSelfAdjoint H) (t : ℝ)
    (z : spectrum ℂ (cayleyCLM T)) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ))‖ ≤ 1 := by
  have heq : -Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ) =
      ((-(t * energyOfCayley T z) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- **Inner Stone flow via the Borel functional calculus.** -/
theorem ymInner_borelCalculus_exp_eq_stoneFlow
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) :
    borelCalculus (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
        (meas_ymExpEnergy (ymInnerFriedrichsUSA fabc) t) 1 zero_le_one
        (norm_ymExpEnergy_le (ymInnerFriedrichsUSA fabc) t) =
      ymInnerStoneFlow fabc t := by
  simpa only [ymInnerStoneFlow, ymInnerCayleyCLM, ymInnerCayley_isStarNormal] using
    borelCalculus_exp_eq_stoneU (ymInnerFriedrichsUSA fabc) t

/-- **Outer Stone flow via the Borel functional calculus.** -/
theorem ymOuter_borelCalculus_exp_eq_stoneFlow
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) :
    borelCalculus (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc)
        (meas_ymExpEnergy (ymOuterFriedrichsUSA fabc) t) 1 zero_le_one
        (norm_ymExpEnergy_le (ymOuterFriedrichsUSA fabc) t) =
      ymOuterStoneFlow fabc t := by
  simpa only [ymOuterStoneFlow, ymOuterCayleyCLM, ymOuterCayley_isStarNormal] using
    borelCalculus_exp_eq_stoneU (ymOuterFriedrichsUSA fabc) t

/-- **Inner resolvent `(H₁ + i)⁻¹` via the Borel calculus.** -/
theorem ymInner_borelCalculus_res_neg_one_eq
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    borelCalculus (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley (ymInnerFriedrichsUSA fabc))).add
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_add_I_inv_le (ymInnerFriedrichsUSA fabc)) =
      (ymInnerFriedrichsUSA fabc).resCLM (-1) := by
  simpa only [ymInnerCayleyCLM, ymInnerCayley_isStarNormal] using
    borelCalculus_inv_energy_add_I (ymInnerFriedrichsUSA fabc)

/-- **Inner resolvent `(H₁ - i)⁻¹` via the Borel calculus.** -/
theorem ymInner_borelCalculus_res_one_eq
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    borelCalculus (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley (ymInnerFriedrichsUSA fabc))).sub
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_sub_I_inv_le (ymInnerFriedrichsUSA fabc)) =
      (ymInnerFriedrichsUSA fabc).resCLM 1 := by
  simpa only [ymInnerCayleyCLM, ymInnerCayley_isStarNormal] using
    borelCalculus_inv_energy_sub_I (ymInnerFriedrichsUSA fabc)

/-- **Outer resolvent `(H_out + i)⁻¹` via the Borel calculus.** -/
theorem ymOuter_borelCalculus_res_neg_one_eq
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    borelCalculus (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley (ymOuterFriedrichsUSA fabc))).add
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_add_I_inv_le (ymOuterFriedrichsUSA fabc)) =
      (ymOuterFriedrichsUSA fabc).resCLM (-1) := by
  simpa only [ymOuterCayleyCLM, ymOuterCayley_isStarNormal] using
    borelCalculus_inv_energy_add_I (ymOuterFriedrichsUSA fabc)

/-- **Outer resolvent `(H_out - i)⁻¹` via the Borel calculus.** -/
theorem ymOuter_borelCalculus_res_one_eq
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    borelCalculus (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley (ymOuterFriedrichsUSA fabc))).sub
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_sub_I_inv_le (ymOuterFriedrichsUSA fabc)) =
      (ymOuterFriedrichsUSA fabc).resCLM 1 := by
  simpa only [ymOuterCayleyCLM, ymOuterCayley_isStarNormal] using
    borelCalculus_inv_energy_sub_I (ymOuterFriedrichsUSA fabc)

/-! ## Conditional inner gap projection -/

private theorem cayleyInv_eq_of_norm_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz1 : z ≠ 1) :
    z = (((cayleyInv z).re : ℂ) - Complex.I) / (((cayleyInv z).re : ℂ) + Complex.I) := by
  have hz_im : (cayleyInv z).im = 0 := cayleyInv_im_eq_zero hnorm hz1
  have hz_eq : z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    unfold cayleyInv at hne ⊢
    field_simp [hne]
    ring
  have hc : cayleyInv z = ((cayleyInv z).re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  calc z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := hz_eq
    _ = (((cayleyInv z).re : ℂ) - Complex.I) /
        (((cayleyInv z).re : ℂ) + Complex.I) := by conv_lhs => rw [hc]

/-- **The inner Friedrichs extension inherits a one-particle form gap.** -/
theorem ymInner_quadForm_lower_bound_of_formGap
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ}
    (hgap : HasOneParticleFormGapPoly fabc μ) :
    ∀ y : (ymInnerFriedrichsUSA fabc).domain,
      μ * ‖(y : L2d 99)‖ ^ 2 ≤ quadForm (ymInnerFriedrichsUSA fabc).op y := by
  intro y
  have hgap' : ∀ x : (ymPosSymOp fabc).dom,
      μ * ‖x‖ ^ 2 ≤ quadForm (ymPosSymOp fabc).op x := by
    intro x
    simpa [ymPosSymOp] using hgap x
  have hinj : Function.Injective
      (friedrichsResolvent (ymPosSymOp fabc) : (L2dSpace 99).carrier →ₗ[ℂ]
        (L2dSpace 99).carrier) :=
    friedrichsResolvent_injective (ymPosSymOp fabc) (ymPosSymOp_dense fabc)
  have hy : ((y : L2d 99) : (L2dSpace 99).carrier) ∈ LinearMap.range
      (friedrichsResolvent (ymPosSymOp fabc) : (L2dSpace 99).carrier →ₗ[ℂ]
        (L2dSpace 99).carrier) := by
    simpa only [ymInnerFriedrichsUSA, friedrichsUSA_domain,
      friedrichsDomain] using y.2
  have hbound := friedrichs_quadForm_lower_bound (ymPosSymOp fabc) hinj hgap'
    ⟨((y : L2d 99) : (L2dSpace 99).carrier), hy⟩
  simpa only [ymInnerFriedrichsUSA, friedrichsUSA_op, friedrichsUSA_domain,
    friedrichsOp, ymPosSymOp] using hbound

set_option maxHeartbeats 1000000 in
-- the coercivity estimate unfolds nested product/Gaussian inner products
/-- **Coercivity of the inner Friedrichs extension from a form gap.** -/
theorem ymInner_coercive_of_formGap
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ}
    (hgap : HasOneParticleFormGapPoly fabc μ) {lam : ℝ} (hlam : lam < μ) :
    ∀ y : (ymInnerFriedrichsUSA fabc).domain,
      (μ - lam) * ‖(y : L2d 99)‖ ≤
        ‖(ymInnerFriedrichsUSA fabc).op y - (lam : ℂ) • (y : L2d 99)‖ := by
  intro y
  have hpos : 0 < μ - lam := sub_pos.mpr hlam
  have hfloor := ymInner_quadForm_lower_bound_of_formGap fabc hgap y
  have hquad : quadForm (ymInnerFriedrichsUSA fabc).op y =
      (⟪(y : L2d 99), (ymInnerFriedrichsUSA fabc).op y⟫_ℂ).re := rfl
  rw [hquad] at hfloor
  have hre_sub : (μ - lam) * ‖(y : L2d 99)‖ ^ 2 ≤
      (⟪(y : L2d 99), (ymInnerFriedrichsUSA fabc).op y -
        (lam : ℂ) • (y : L2d 99)⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (⟪(y : L2d 99), (y : L2d 99)⟫_ℂ).re = ‖(y : L2d 99)‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith
  have hcs : (⟪(y : L2d 99), (ymInnerFriedrichsUSA fabc).op y -
        (lam : ℂ) • (y : L2d 99)⟫_ℂ).re ≤
      ‖(y : L2d 99)‖ *
        ‖(ymInnerFriedrichsUSA fabc).op y - (lam : ℂ) • (y : L2d 99)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy0 : ‖(y : L2d 99)‖ = 0
  · simp [hy0]
  · have hypos : 0 < ‖(y : L2d 99)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    nlinarith

set_option maxHeartbeats 1000000 in
-- the projection estimate instantiates the Cayley spectral model on the Yang-Mills space
/-- **Conditional inner gap projection.**  If `HasOneParticleFormGapPoly fabc μ` holds,
then `ymInnerPvm` has no spectral mass on `(0, μ)` (indeed none below `μ`). -/
theorem ymInnerPvm_Ioo_zero_gap_eq_zero
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasOneParticleFormGapPoly fabc μ) :
    (ymInnerPvm fabc).p (Set.Ioo 0 μ) = 0 := by
  have hμpos : 0 < μ := hμ
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymInnerPvm fabc).p (Set.Ioo 0 μ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymInnerPvm fabc) ξ measurableSet_Ioo,
    pvmMeasure_ymInnerPvm, Measure.map_apply (measurable_ymInnerEnergy fabc)
      measurableSet_Ioo]
  have hsub : ymInnerEnergy (fabc := fabc) ⁻¹' Set.Ioo 0 μ ⊆
      {z : spectrum ℂ (ymInnerCayleyCLM fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymInnerCayleyCLM] using
        cayley_spectrum_norm (ymInnerFriedrichsUSA fabc) z
    have hlam0 : 0 < ymInnerEnergy (fabc := fabc) z := hz.1
    have hlam1 : ymInnerEnergy (fabc := fabc) z < μ := hz.2
    let c : ℝ := min (ymInnerEnergy (fabc := fabc) z)
      (μ - ymInnerEnergy (fabc := fabc) z)
    have hc : 0 < c := lt_min hlam0 (sub_pos.mpr hlam1)
    have hcoer := ymInner_coercive_of_formGap fabc hgap hlam1
    have hnot := not_mem_spectrum_cayley_of_coercive (ymInnerFriedrichsUSA fabc)
      (ymInnerEnergy (fabc := fabc) z)
      (min (ymInnerEnergy (fabc := fabc) z) (μ - ymInnerEnergy (fabc := fabc) z))
      hc (fun x => by
        refine le_trans ?_ (hcoer x)
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have hz_eq := cayleyInv_eq_of_norm_one hnorm (by simpa using hz1)
    have hz_eq' : (z : ℂ) =
        (((ymInnerEnergy (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymInnerEnergy (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymInnerEnergy] using hz_eq
    exact hnot (hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  have hker : ∀ x : L2d 99,
      cayleyCLM (ymInnerFriedrichsUSA fabc) x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx0
    have hx' : x - cayleyCLM (ymInnerFriedrichsUSA fabc) x = 0 := by
      have h := sub_eq_zero.mp hx0
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : (((ymInnerFriedrichsUSA fabc).res (-1)) x : L2d 99) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley (ymInnerFriedrichsUSA fabc) x = 0 := by
        simpa only [cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : (ymInnerFriedrichsUSA fabc).shift (-1)
        ((ymInnerFriedrichsUSA fabc).res (-1) x) = x :=
      (ymInnerFriedrichsUSA fabc).shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : (ymInnerFriedrichsUSA fabc).res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  have hinj : Function.Injective fun x : L2d 99 =>
      cayleyCLM (ymInnerFriedrichsUSA fabc) x - (1 : ℂ) • x := by
    intro x y hxy
    have hdiff : cayleyCLM (ymInnerFriedrichsUSA fabc) (x - y) -
        (1 : ℂ) • (x - y) = 0 := by
      rw [map_sub, smul_sub, sub_sub_sub_comm]
      rw [show cayleyCLM (ymInnerFriedrichsUSA fabc) x - (1 : ℂ) • x -
          (cayleyCLM (ymInnerFriedrichsUSA fabc) y - (1 : ℂ) • y) = 0 from
        sub_eq_zero.mpr hxy]
    exact sub_eq_zero.mp (hker (x - y) hdiff)
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (ymInnerCayleyCLM fabc)
  · have h1' : (1 : ℂ) ∈ spectrum ℂ (cayleyCLM (ymInnerFriedrichsUSA fabc)) :=
      by simpa only [ymInnerCayleyCLM] using h1
    have hnull : spectralMeasure (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
        ξ {z : spectrum ℂ (ymInnerCayleyCLM fabc) | (z : ℂ) = 1} = 0 := by
      simpa only [ymInnerCayleyCLM, ymInnerCayley_isStarNormal] using
        spectralMeasure_singleton_eq_zero_of_injective
          (cayleyCLM (ymInnerFriedrichsUSA fabc))
          (isStarNormal_cayleyCLM (ymInnerFriedrichsUSA fabc)) ξ h1' hinj
    exact hnull
  · have hEq : {z : spectrum ℂ (ymInnerCayleyCLM fabc) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      have hzmem : (1 : ℂ) ∈ spectrum ℂ (ymInnerCayleyCLM fabc) := by
        rw [← hz]
        exact z.2
      exact h1 hzmem
    rw [hEq, measure_empty]

/-! ## Conditional outer gap projection -/

/-- **Outer zero-vacuum form gap hypothesis.**  This is an explicit hypothesis on the
outer bosonic Friedrichs extension; the transfer from `HasOneParticleFormGapPoly` to this
outer form gap is not proved in this module. -/
def HasOuterZeroVacuumFormGap (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (μ : ℝ) : Prop :=
  ∀ y : (ymOuterFriedrichsUSA fabc).domain,
    μ * ‖(y : hbosonicFock (L2dSpace 99))‖ ^ 2 ≤
      quadForm (ymOuterFriedrichsUSA fabc).op y

set_option maxHeartbeats 1000000 in
-- the outer coercivity estimate instantiated on the bosonic Fock space
/-- **Coercivity of the outer Friedrichs extension from its form gap.** -/
theorem ymOuter_coercive_of_formGap
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ}
    (hgap : HasOuterZeroVacuumFormGap fabc μ) {lam : ℝ} (hlam : lam < μ) :
    ∀ y : (ymOuterFriedrichsUSA fabc).domain,
      (μ - lam) * ‖(y : hbosonicFock (L2dSpace 99))‖ ≤
        ‖(ymOuterFriedrichsUSA fabc).op y -
          (lam : ℂ) • (y : hbosonicFock (L2dSpace 99))‖ := by
  intro y
  have hpos : 0 < μ - lam := sub_pos.mpr hlam
  have hfloor := hgap y
  have hquad : quadForm (ymOuterFriedrichsUSA fabc).op y =
      (⟪(y : hbosonicFock (L2dSpace 99)),
        (ymOuterFriedrichsUSA fabc).op y⟫_ℂ).re := rfl
  rw [hquad] at hfloor
  have hre_sub : (μ - lam) * ‖(y : hbosonicFock (L2dSpace 99))‖ ^ 2 ≤
      (⟪(y : hbosonicFock (L2dSpace 99)),
        (ymOuterFriedrichsUSA fabc).op y -
          (lam : ℂ) • (y : hbosonicFock (L2dSpace 99))⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (⟪(y : hbosonicFock (L2dSpace 99)),
          (y : hbosonicFock (L2dSpace 99))⟫_ℂ).re =
        ‖(y : hbosonicFock (L2dSpace 99))‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith
  have hcs : (⟪(y : hbosonicFock (L2dSpace 99)),
        (ymOuterFriedrichsUSA fabc).op y -
          (lam : ℂ) • (y : hbosonicFock (L2dSpace 99))⟫_ℂ).re ≤
      ‖(y : hbosonicFock (L2dSpace 99))‖ *
        ‖(ymOuterFriedrichsUSA fabc).op y -
          (lam : ℂ) • (y : hbosonicFock (L2dSpace 99))‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy0 : ‖(y : hbosonicFock (L2dSpace 99))‖ = 0
  · simp [hy0]
  · have hypos : 0 < ‖(y : hbosonicFock (L2dSpace 99))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    nlinarith

set_option maxHeartbeats 1000000 in
-- unfolding the outer Cayley transform on the Fock space needs extra elaboration
private theorem outer_pvm_Ioo_zero_gap_aux
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (ξ : hbosonicFock (L2dSpace 99)) :
    spectralMeasure (ymOuterCayleyCLM fabc) (ymOuterCayley_isStarNormal fabc) ξ
      {z : spectrum ℂ (ymOuterCayleyCLM fabc) | (z : ℂ) = 1} = 0 := by
  have hker : ∀ x : hbosonicFock (L2dSpace 99),
      cayleyCLM (ymOuterFriedrichsUSA fabc) x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx0
    have hx' : x - cayleyCLM (ymOuterFriedrichsUSA fabc) x = 0 := by
      have h := sub_eq_zero.mp hx0
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : (((ymOuterFriedrichsUSA fabc).res (-1)) x :
        hbosonicFock (L2dSpace 99)) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley (ymOuterFriedrichsUSA fabc) x = 0 := by
        simpa only [cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : (ymOuterFriedrichsUSA fabc).shift (-1)
        ((ymOuterFriedrichsUSA fabc).res (-1) x) = x :=
      (ymOuterFriedrichsUSA fabc).shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : (ymOuterFriedrichsUSA fabc).res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  have hinj : Function.Injective fun x : hbosonicFock (L2dSpace 99) =>
      cayleyCLM (ymOuterFriedrichsUSA fabc) x - (1 : ℂ) • x := by
    intro x y hxy
    have hdiff : cayleyCLM (ymOuterFriedrichsUSA fabc) (x - y) -
        (1 : ℂ) • (x - y) = 0 := by
      rw [map_sub, smul_sub, sub_sub_sub_comm]
      rw [show cayleyCLM (ymOuterFriedrichsUSA fabc) x - (1 : ℂ) • x -
          (cayleyCLM (ymOuterFriedrichsUSA fabc) y - (1 : ℂ) • y) = 0 from
        sub_eq_zero.mpr hxy]
    exact sub_eq_zero.mp (hker (x - y) hdiff)
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (ymOuterCayleyCLM fabc)
  · have h1' : (1 : ℂ) ∈ spectrum ℂ (cayleyCLM (ymOuterFriedrichsUSA fabc)) :=
      by simpa only [ymOuterCayleyCLM] using h1
    simpa only [ymOuterCayleyCLM, ymOuterCayley_isStarNormal] using
      spectralMeasure_singleton_eq_zero_of_injective
        (cayleyCLM (ymOuterFriedrichsUSA fabc))
        (isStarNormal_cayleyCLM (ymOuterFriedrichsUSA fabc)) ξ h1' hinj
  · have hEq : {z : spectrum ℂ (ymOuterCayleyCLM fabc) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      have hzmem : (1 : ℂ) ∈ spectrum ℂ (ymOuterCayleyCLM fabc) := by
        rw [← hz]
        exact z.2
      exact h1 hzmem
    rw [hEq, measure_empty]

set_option maxHeartbeats 1000000 in
-- the outer projection estimate instantiates the Cayley spectral model on Fock space
/-- **Conditional outer gap projection.**  Under the explicit outer zero-vacuum form gap,
`ymOuterPvm` has no spectral mass on `(0, μ)`.  This does not assume `μ > 0` without proof:
the caller supplies `hμ`. -/
theorem ymOuterPvm_Ioo_zero_gap_eq_zero
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasOuterZeroVacuumFormGap fabc μ) :
    (ymOuterPvm fabc).p (Set.Ioo 0 μ) = 0 := by
  have hμpos : 0 < μ := hμ
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymOuterPvm fabc).p (Set.Ioo 0 μ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymOuterPvm fabc) ξ measurableSet_Ioo,
    pvmMeasure_ymOuterPvm, Measure.map_apply (measurable_ymOuterEnergy fabc)
      measurableSet_Ioo]
  have hsub : ymOuterEnergy (fabc := fabc) ⁻¹' Set.Ioo 0 μ ⊆
      {z : spectrum ℂ (ymOuterCayleyCLM fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymOuterCayleyCLM] using
        cayley_spectrum_norm (ymOuterFriedrichsUSA fabc) z
    have hlam0 : 0 < ymOuterEnergy (fabc := fabc) z := hz.1
    have hlam1 : ymOuterEnergy (fabc := fabc) z < μ := hz.2
    let c : ℝ := min (ymOuterEnergy (fabc := fabc) z)
      (μ - ymOuterEnergy (fabc := fabc) z)
    have hc : 0 < c := lt_min hlam0 (sub_pos.mpr hlam1)
    have hcoer := ymOuter_coercive_of_formGap fabc hgap hlam1
    have hnot := not_mem_spectrum_cayley_of_coercive (ymOuterFriedrichsUSA fabc)
      (ymOuterEnergy (fabc := fabc) z)
      (min (ymOuterEnergy (fabc := fabc) z) (μ - ymOuterEnergy (fabc := fabc) z))
      hc (fun x => by
        refine le_trans ?_ (hcoer x)
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have hz_eq := cayleyInv_eq_of_norm_one hnorm (by simpa using hz1)
    have hz_eq' : (z : ℂ) =
        (((ymOuterEnergy (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymOuterEnergy (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymOuterEnergy] using hz_eq
    exact hnot (hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  exact outer_pvm_Ioo_zero_gap_aux fabc ξ

/-! ## Symmetry commutation of the spectral PVMs -/

/-- **Generic Stone-flow symmetry criterion.**  If a unitary `U` commutes with every member
of the Stone flow of a self-adjoint operator `T`, then it commutes with every projection of
the energy PVM obtained by pushing forward the Cayley spectral PVM. -/
theorem ym_pvm_comm_of_comm_stoneFlow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedSelfAdjoint H) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp (T.stoneU t) =
        (T.stoneU t).comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp
        (((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).map
          (measurable_energyOfCayley T)).p E) =
      (((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).map
          (measurable_energyOfCayley T)).p E).comp
        U.toLinearIsometry.toContinuousLinearMap := by
  have hcay := unitary_comm_cayley_of_comm_stoneU T U hcomm
  change U.toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).p
        (energyOfCayley T ⁻¹' E)) =
    ((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).p
      (energyOfCayley T ⁻¹' E)).comp U.toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (cayleyCLM T) (isStarNormal_cayleyCLM T) U hcay
    ((measurable_energyOfCayley T) hE)

/-- Inner Yang–Mills PVM commutation from a symmetry of the one-particle Stone flow. -/
theorem ymInnerPvm_comm_of_comm_stoneFlow
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (U : L2d 99 ≃ₗᵢ[ℂ] L2d 99)
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp (ymInnerStoneFlow fabc t) =
        (ymInnerStoneFlow fabc t).comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp ((ymInnerPvm fabc).p E) =
      ((ymInnerPvm fabc).p E).comp U.toLinearIsometry.toContinuousLinearMap := by
  have h := ym_pvm_comm_of_comm_stoneFlow (ymInnerFriedrichsUSA fabc) U
    (fun t => by simpa only [ymInnerStoneFlow] using hcomm t) hE
  simpa only [ymInnerPvm, ymInnerCayleyCLM, ymInnerCayley_isStarNormal,
    ymInnerEnergy, energyOfCayley] using h

/-- Outer bosonic Yang–Mills PVM commutation from a symmetry of the outer Stone flow. -/
theorem ymOuterPvm_comm_of_comm_stoneFlow
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (U : hbosonicFock (L2dSpace 99) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 99))
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp (ymOuterStoneFlow fabc t) =
        (ymOuterStoneFlow fabc t).comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp ((ymOuterPvm fabc).p E) =
      ((ymOuterPvm fabc).p E).comp U.toLinearIsometry.toContinuousLinearMap := by
  have h := ym_pvm_comm_of_comm_stoneFlow (ymOuterFriedrichsUSA fabc) U
    (fun t => by simpa only [ymOuterStoneFlow] using hcomm t) hE
  simpa only [ymOuterPvm, ymOuterCayleyCLM, ymOuterCayley_isStarNormal,
    ymOuterEnergy, energyOfCayley] using h

/-- Field parity is an involution on `L²(ℝ⁹⁹)`. -/
private theorem parityU_involutive_ym (f : L2d 99) : parityU (parityU f) = f := by
  refine Lp.ext ?_
  have h2comp := measurePreserving_negMap.quasiMeasurePreserving.ae_eq_comp
    (parityU_coeFn f)
  filter_upwards [parityU_coeFn (parityU f), h2comp] with x h1 h2x
  rw [h1, h2x]
  simp [negMap]

/-- The field-parity isometry as a linear isometry equivalence. -/
noncomputable def ymReflectionU : L2d 99 ≃ₗᵢ[ℂ] L2d 99 where
  toFun := parityU
  invFun := parityU
  map_add' := parityU.map_add
  map_smul' := parityU.map_smul
  norm_map' := norm_parityU
  left_inv := parityU_involutive_ym
  right_inv := parityU_involutive_ym

/-- Conditional field-parity/reflection PVM commutation. -/
theorem ymReflectionU_comm_ymInnerPvm_of_comm_stoneFlow
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hcomm : ∀ t : ℝ,
      ymReflectionU.toLinearIsometry.toContinuousLinearMap.comp
          (ymInnerStoneFlow fabc t) =
        (ymInnerStoneFlow fabc t).comp ymReflectionU.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ymReflectionU.toLinearIsometry.toContinuousLinearMap.comp ((ymInnerPvm fabc).p E) =
      ((ymInnerPvm fabc).p E).comp ymReflectionU.toLinearIsometry.toContinuousLinearMap :=
  ymInnerPvm_comm_of_comm_stoneFlow fabc ymReflectionU hcomm hE

private theorem gaussFlowOp_zero_apply (G : GaugeAlgebra 8) (d : Fin 8) (x : L2d 99) :
    gaussFlowOp G d 0 x = x := by
  have h := congrArg (fun L : L2d 99 →L[ℂ] L2d 99 => L x) (gaussFlowOp_zero G d)
  simpa using h

/-- The one-parameter color-rotation flow as a linear isometry equivalence. -/
noncomputable def ymColourRotationU (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) :
    L2d 99 ≃ₗᵢ[ℂ] L2d 99 where
  toFun := gaussFlowOp G d t
  invFun := gaussFlowOp G d (-t)
  map_add' := (gaussFlowOp G d t).map_add
  map_smul' := (gaussFlowOp G d t).map_smul
  norm_map' := (gaussFlowOp G d t).norm_map
  left_inv x := by
    rw [gaussFlowOp_add, neg_add_cancel]
    exact gaussFlowOp_zero_apply G d x
  right_inv x := by
    rw [gaussFlowOp_add, add_neg_cancel]
    exact gaussFlowOp_zero_apply G d x

/-- Conditional color-rotation PVM commutation. -/
theorem ymColourRotationU_comm_ymInnerPvm_of_comm_stoneFlow
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (hcomm : ∀ s : ℝ,
      (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
          (ymInnerStoneFlow fabc s) =
        (ymInnerStoneFlow fabc s).comp
          (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymInnerPvm fabc).p E) =
      ((ymInnerPvm fabc).p E).comp
        (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap :=
  ymInnerPvm_comm_of_comm_stoneFlow fabc (ymColourRotationU G d t) hcomm hE

private theorem ymMem_cbosonic_purePow (n : ℕ) (ψ : L2d 99) :
    sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ)) ∈
      sector (cbosonicProj (L2dSpace 99) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 99) n]
  intro σ
  rw [show (cpermRep (L2dSpace 99) n).act σ
        (sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ))) =
      sectorEmb (L2dSpace 99) n
        ((permRep (L2dSpace 99) n).act σ (purePow (L2dSpace 99) n (fun _ => ψ))) from
      (permRep (L2dSpace 99) n).completionRep_act_coe σ _,
    permRep_act, permOp_purePow]
  rfl

/-- Symmetric `n`-particle pure product state `ψ^{⊗ n}` in sector `n` of
`hbosonicFock (L2dSpace 99)`. -/
def ymPurePowBosonicState (n : ℕ) (ψ : L2d 99) : hbosonicFock (L2dSpace 99) :=
  lp.single (E := fun k => ↥(sector (cbosonicProj (L2dSpace 99) k))) 2 n
    ⟨sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ)),
      ymMem_cbosonic_purePow n ψ⟩

section YmOuterConjSection

open scoped TensorProduct

private structure YmConjMod (M : Type*) where
  val : M

private instance (M : Type*) [AddCommGroup M] : AddCommGroup (YmConjMod M) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg YmConjMod.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg YmConjMod.mk (zero_add a.val)
  add_zero a := congrArg YmConjMod.mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg YmConjMod.mk (zero_smul ℕ a.val)
  nsmul_succ n a := congrArg YmConjMod.mk (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := congrArg YmConjMod.mk (zero_smul ℤ a.val)
  zsmul_succ' n a := congrArg YmConjMod.mk (by simp [Nat.cast_succ, add_zsmul])
  zsmul_neg' n a := congrArg YmConjMod.mk (by
    simp [Int.negSucc_eq, Nat.cast_succ, add_zsmul])
  neg_add_cancel a := congrArg YmConjMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg YmConjMod.mk (add_comm a.val b.val)

private instance (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℂ (YmConjMod M) where
  smul c a := ⟨starRingEnd ℂ c • a.val⟩
  one_smul a := congrArg YmConjMod.mk (by simp)
  mul_smul c d a := congrArg YmConjMod.mk (by
    change starRingEnd ℂ (c * d) • a.val = starRingEnd ℂ c • (starRingEnd ℂ d • a.val)
    rw [map_mul, mul_smul])
  smul_zero c := congrArg YmConjMod.mk (smul_zero _)
  smul_add c a b := congrArg YmConjMod.mk (smul_add _ a.val b.val)
  add_smul c d a := congrArg YmConjMod.mk (by
    change starRingEnd ℂ (c + d) • a.val = starRingEnd ℂ c • a.val + starRingEnd ℂ d • a.val
    rw [map_add, add_smul])
  zero_smul a := congrArg YmConjMod.mk (by simp)

private theorem ym_sl_map_add {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) (x y : E) : f (x + y) = f x + f y := f.map_add' x y

private theorem ym_sl_map_smul {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) (c : ℂ) (x : E) :
    f (c • x) = starRingEnd ℂ c • f x := f.map_smul' c x

private def ym_toConjLinear {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) : E →ₗ[ℂ] YmConjMod F where
  toFun x := ⟨f x⟩
  map_add' x y := congrArg YmConjMod.mk (ym_sl_map_add f x y)
  map_smul' c x := congrArg YmConjMod.mk (ym_sl_map_smul f c x)

private def ym_antilinearTensorLift {E₁ E₂ F₁ F₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup F₁] [Module ℂ F₁]
    [AddCommGroup F₂] [Module ℂ F₂] (f₁ : E₁ →ₗ⋆[ℂ] F₁) (f₂ : E₂ →ₗ⋆[ℂ] F₂) :
    E₁ ⊗[ℂ] E₂ →ₗ⋆[ℂ] F₁ ⊗[ℂ] F₂ :=
  let b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] YmConjMod (F₁ ⊗[ℂ] F₂) :=
    { toFun := fun a =>
        { toFun := fun b => ⟨f₁ a ⊗ₜ[ℂ] f₂ b⟩
          map_add' := fun b₁ b₂ => congrArg YmConjMod.mk (by
            change f₁ a ⊗ₜ[ℂ] f₂ (b₁ + b₂) = f₁ a ⊗ₜ[ℂ] f₂ b₁ + f₁ a ⊗ₜ[ℂ] f₂ b₂
            rw [ym_sl_map_add f₂, TensorProduct.tmul_add])
          map_smul' := fun c b => congrArg YmConjMod.mk (by
            change f₁ a ⊗ₜ[ℂ] f₂ (c • b) = starRingEnd ℂ c • (f₁ a ⊗ₜ[ℂ] f₂ b)
            rw [ym_sl_map_smul f₂, TensorProduct.tmul_smul]) }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => congrArg YmConjMod.mk (by
        change f₁ (a₁ + a₂) ⊗ₜ[ℂ] f₂ b = f₁ a₁ ⊗ₜ[ℂ] f₂ b + f₁ a₂ ⊗ₜ[ℂ] f₂ b
        rw [ym_sl_map_add f₁, TensorProduct.add_tmul])
      map_smul' := fun c a => LinearMap.ext fun b => congrArg YmConjMod.mk (by
        change f₁ (c • a) ⊗ₜ[ℂ] f₂ b = starRingEnd ℂ c • (f₁ a ⊗ₜ[ℂ] f₂ b)
        rw [ym_sl_map_smul f₁, TensorProduct.smul_tmul, TensorProduct.tmul_smul]) }
  { toFun := fun z => (TensorProduct.lift b z).val
    map_add' := fun z₁ z₂ => by
      change ((TensorProduct.lift b (z₁ + z₂)).val) = _
      rw [map_add]; rfl
    map_smul' := fun c z => by
      change ((TensorProduct.lift b (c • z)).val) = _
      rw [map_smul]; rfl }

private noncomputable def ymPowConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier) :
    ∀ n : ℕ, (Hs.pow n).carrier →ₗ⋆[ℂ] (Hs.pow n).carrier
  | 0 =>
      { toFun := starRingEnd ℂ
        map_add' := map_add _
        map_smul' := fun c z => by simp [smul_eq_mul, map_mul] }
  | n + 1 => ym_antilinearTensorLift J (ymPowConj Hs J n)

private theorem ymPowConj_succ_tmul (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (n : ℕ) (a : Hs.carrier) (b : (Hs.pow n).carrier) :
    ymPowConj Hs J (n + 1) (a ⊗ₜ[ℂ] b) = J a ⊗ₜ[ℂ] ymPowConj Hs J n b := rfl

private theorem ymPowConj_purePow (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      ymPowConj Hs J n (purePow Hs n f) = purePow Hs n (fun i => J (f i))
  | 0, _ => by simp [ymPowConj, purePow]
  | n + 1, f => by
      rw [purePow_succ, purePow_succ, ymPowConj_succ_tmul, ymPowConj_purePow Hs J n (Fin.tail f)]
      rfl

private theorem ymInnerPowConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ) :
    ∀ (n : ℕ) (u v : (Hs.pow n).carrier),
      ⟪ymPowConj Hs J n u, ymPowConj Hs J n v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ
  | 0, u, v => by
      simp [ymPowConj, mul_comm]
  | n + 1, u, v => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul c d =>
              rw [ymPowConj_succ_tmul, ymPowConj_succ_tmul,
                inner_tmul_pow, inner_tmul_pow, hJ a c, ymInnerPowConj Hs J hJ n b d, map_mul]
          | add x y hx hy =>
              simp only [map_add, inner_add_right, hx, hy]
      | add x y hx hy =>
          simp only [map_add, inner_add_left, hx, hy]

private theorem ymNormPowConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (u : (Hs.pow n).carrier) : ‖ymPowConj Hs J n u‖ = ‖u‖ := by
  have hsq : ‖ymPowConj Hs J n u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ymInnerPowConj Hs J hJ n u u]
    simp
  nlinarith [norm_nonneg (ymPowConj Hs J n u), norm_nonneg u]

private theorem ymPowConj_comm_permOp (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (y : (Hs.pow n).carrier) :
    ymPowConj Hs J n (permOp Hs n σ y) = permOp Hs n σ (ymPowConj Hs J n y) := by
  let f₁ : (Hs.pow n).carrier →ₗ[ℂ] YmConjMod ((Hs.pow n).carrier) :=
    (ym_toConjLinear (ymPowConj Hs J n)).comp (permOp Hs n σ).toLinearEquiv.toLinearMap
  let f₂ : (Hs.pow n).carrier →ₗ[ℂ] YmConjMod ((Hs.pow n).carrier) :=
    { toFun := fun z => ⟨permOp Hs n σ (ymPowConj Hs J n z)⟩
      map_add' := fun a b => congrArg YmConjMod.mk (by simp [map_add])
      map_smul' := fun c a => congrArg YmConjMod.mk (by
        change (permOp Hs n σ) ((ymPowConj Hs J n) (c • a)) =
          starRingEnd ℂ c • (permOp Hs n σ) ((ymPowConj Hs J n) a)
        rw [ym_sl_map_smul (ymPowConj Hs J n)]
        exact (permOp Hs n σ).map_smul (starRingEnd ℂ c) (ymPowConj Hs J n a) ) }
  have heq : f₁ = f₂ := linearMap_ext_purePow Hs fun f => by
    change YmConjMod.mk (ymPowConj Hs J n (permOp Hs n σ (purePow Hs n f))) =
      YmConjMod.mk (permOp Hs n σ (ymPowConj Hs J n (purePow Hs n f)))
    rw [permOp_purePow, ymPowConj_purePow, ymPowConj_purePow, permOp_purePow]
    rfl
  exact congrArg YmConjMod.val (congrArg (fun L : _ →ₗ[ℂ] _ => L y) heq)

private theorem ymPowConj_involutive (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hinv : ∀ x, J (J x) = x) (n : ℕ) (y : (Hs.pow n).carrier) :
    ymPowConj Hs J n (ymPowConj Hs J n y) = y := by
  have heq :
      ((ymPowConj Hs J n).comp (ymPowConj Hs J n) : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier) =
        LinearMap.id := by
    refine linearMap_ext_purePow Hs fun f => ?_
    simp [ymPowConj_purePow, hinv]
  exact congrArg (fun L : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier => L y) heq

private theorem ymGammaPowIsometry_purePow' (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      gammaPowIsometry Hs U hU n (purePow Hs n f) = purePow Hs n (fun i => U (f i))
  | 0, _ => rfl
  | n + 1, f => by
      rw [purePow_succ, gammaPowIsometry_tmul, ymGammaPowIsometry_purePow' Hs U hU n (Fin.tail f)]
      symm
      rw [purePow_succ]
      rfl

private theorem ymPowConj_gammaPowIsometry (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hJV : ∀ x, J (U x) = V (J x)) (n : ℕ) (y : (Hs.pow n).carrier) :
    ymPowConj Hs J n (gammaPowIsometry Hs U hU n y) =
      gammaPowIsometry Hs V hV n (ymPowConj Hs J n y) := by
  let f₁ : (Hs.pow n).carrier →ₗ[ℂ] YmConjMod ((Hs.pow n).carrier) :=
    (ym_toConjLinear (ymPowConj Hs J n)).comp (gammaPowIsometry Hs U hU n).toLinearMap
  let f₂ : (Hs.pow n).carrier →ₗ[ℂ] YmConjMod ((Hs.pow n).carrier) :=
    ym_toConjLinear (LinearMap.comp (gammaPowIsometry Hs V hV n).toLinearMap (ymPowConj Hs J n))
  have heq : f₁ = f₂ := linearMap_ext_purePow Hs fun f => by
    dsimp only [f₁, f₂, ym_toConjLinear, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
    rw [ymGammaPowIsometry_purePow']
    change YmConjMod.mk (ymPowConj Hs J n (purePow Hs n fun i => U (f i))) =
      YmConjMod.mk (gammaPowIsometry Hs V hV n (ymPowConj Hs J n (purePow Hs n f)))
    rw [ymPowConj_purePow, ymPowConj_purePow, ymGammaPowIsometry_purePow']
    simp [hJV]
  exact congrArg YmConjMod.val (congrArg (fun L : _ →ₗ[ℂ] _ => L y) heq)

private noncomputable def ymSectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ) (n : ℕ) :
    fockSector Hs n →L[ℝ] fockSector Hs n :=
  let fRLin : (Hs.pow n).carrier →ₗ[ℝ] (Hs.pow n).carrier :=
    { toFun := ymPowConj Hs J n
      map_add' := ym_sl_map_add (ymPowConj Hs J n)
      map_smul' := fun c y => by
        change ymPowConj Hs J n ((c : ℂ) • y) = (c : ℂ) • ymPowConj Hs J n y
        rw [ym_sl_map_smul (ymPowConj Hs J n), Complex.conj_ofReal] }
  let fR : (Hs.pow n).carrier →L[ℝ] (Hs.pow n).carrier :=
    fRLin.mkContinuous 1 fun y => by
      change ‖ymPowConj Hs J n y‖ ≤ 1 * ‖y‖
      rw [ymNormPowConj Hs J hJ n y, one_mul]
  fR.completion

private theorem ymSectorConjRealCLM_coe (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (y : (Hs.pow n).carrier) :
    ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y) = sectorEmb Hs n (ymPowConj Hs J n y) := by
  simp only [ymSectorConjRealCLM, sectorEmb_apply]
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

private theorem ymSectorConjRealCLM_smul (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (c : ℂ) (x : fockSector Hs n) :
    ymSectorConjRealCLM Hs J hJ n (c • x) = starRingEnd ℂ c • ymSectorConjRealCLM Hs J hJ n x := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((ymSectorConjRealCLM Hs J hJ n).continuous.comp (continuous_const_smul c))
      ((continuous_const_smul (starRingEnd ℂ c)).comp (ymSectorConjRealCLM Hs J hJ n).continuous)
  · rw [← sectorEmb_apply, ← (sectorEmb Hs n).map_smul, ymSectorConjRealCLM_coe,
      ymSectorConjRealCLM_coe, ← (sectorEmb Hs n).map_smul]
    exact congrArg (sectorEmb Hs n) ((ymPowConj Hs J n).map_smul' c y)

private theorem norm_ymSectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (x : fockSector Hs n) :
    ‖ymSectorConjRealCLM Hs J hJ n x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((ymSectorConjRealCLM Hs J hJ n).continuous.norm) continuous_norm
  · change ‖ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y)‖ = ‖sectorEmb Hs n y‖
    rw [ymSectorConjRealCLM_coe, (sectorEmb Hs n).norm_map, (sectorEmb Hs n).norm_map,
      ymNormPowConj Hs J hJ n y]

private theorem inner_ymSectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (x y : fockSector Hs n) :
    ⟪ymSectorConjRealCLM Hs J hJ n x,
      ymSectorConjRealCLM Hs J hJ n y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  refine UniformSpace.Completion.induction_on x ?_ fun a => ?_
  · exact isClosed_eq
      (Continuous.inner (ymSectorConjRealCLM Hs J hJ n).continuous continuous_const)
      (Complex.continuous_conj.comp (Continuous.inner continuous_id continuous_const))
  · refine UniformSpace.Completion.induction_on y ?_ fun b => ?_
    · exact isClosed_eq
        (Continuous.inner continuous_const (ymSectorConjRealCLM Hs J hJ n).continuous)
        (Complex.continuous_conj.comp (Continuous.inner continuous_const continuous_id))
    · change ⟪ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n a),
          ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n b)⟫_ℂ =
        starRingEnd ℂ ⟪sectorEmb Hs n a, sectorEmb Hs n b⟫_ℂ
      rw [ymSectorConjRealCLM_coe, ymSectorConjRealCLM_coe, (sectorEmb Hs n).inner_map_map,
        (sectorEmb Hs n).inner_map_map, ymInnerPowConj Hs J hJ n a b]

private theorem ymSectorConjRealCLM_involutive (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (hinv : ∀ x, J (J x) = x) (n : ℕ) (x : fockSector Hs n) :
    ymSectorConjRealCLM Hs J hJ n (ymSectorConjRealCLM Hs J hJ n x) = x := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((ymSectorConjRealCLM Hs J hJ n).continuous.comp (ymSectorConjRealCLM Hs J hJ n).continuous)
      continuous_id
  · change ymSectorConjRealCLM Hs J hJ n (ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y)) =
      sectorEmb Hs n y
    rw [ymSectorConjRealCLM_coe, ymSectorConjRealCLM_coe, ymPowConj_involutive Hs J hinv n y]

private theorem ymSectorConjRealCLM_cpermRep (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : fockSector Hs n) :
    ymSectorConjRealCLM Hs J hJ n ((cpermRep Hs n).act σ x) =
      (cpermRep Hs n).act σ (ymSectorConjRealCLM Hs J hJ n x) := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((ymSectorConjRealCLM Hs J hJ n).continuous.comp
        (ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion))
      ((ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion).comp
        (ymSectorConjRealCLM Hs J hJ n).continuous)
  · change ymSectorConjRealCLM Hs J hJ n ((cpermRep Hs n).act σ (sectorEmb Hs n y)) =
      (cpermRep Hs n).act σ (ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y))
    rw [show (cpermRep Hs n).act σ (sectorEmb Hs n y) =
        sectorEmb Hs n ((permRep Hs n).act σ y) from
        (permRep Hs n).completionRep_act_coe σ y,
      ymSectorConjRealCLM_coe, ymSectorConjRealCLM_coe,
      show (cpermRep Hs n).act σ (sectorEmb Hs n (ymPowConj Hs J n y)) =
        sectorEmb Hs n ((permRep Hs n).act σ (ymPowConj Hs J n y)) from
        (permRep Hs n).completionRep_act_coe σ _,
      permRep_act, permRep_act, ymPowConj_comm_permOp]

private theorem ymSectorConjRealCLM_gammaSectorCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hJV : ∀ x, J (U x) = V (J x)) (n : ℕ) (x : fockSector Hs n) :
    ymSectorConjRealCLM Hs J hJ n (gammaSectorCLM Hs U hU n x) =
      gammaSectorCLM Hs V hV n (ymSectorConjRealCLM Hs J hJ n x) := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((ymSectorConjRealCLM Hs J hJ n).continuous.comp (gammaSectorCLM Hs U hU n).continuous)
      ((gammaSectorCLM Hs V hV n).continuous.comp (ymSectorConjRealCLM Hs J hJ n).continuous)
  · change ymSectorConjRealCLM Hs J hJ n (gammaSectorCLM Hs U hU n (sectorEmb Hs n y)) =
      gammaSectorCLM Hs V hV n (ymSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y))
    rw [gammaSectorCLM_coe, ymSectorConjRealCLM_coe, ymSectorConjRealCLM_coe, gammaSectorCLM_coe,
      ymPowConj_gammaPowIsometry Hs J U V hU hV hJV n y]

private theorem ymInnerConjL2 (d : ℕ) (x y : L2d d) :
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

private noncomputable def ymConjL2SL (d : ℕ) : L2d d →ₗ⋆[ℂ] L2d d where
  toFun := conjL2 d
  map_add' := conjL2_add d
  map_smul' := conjL2_smul d

private theorem ymMem_cbosonic_sectorConj (n : ℕ) {v : fockSector (L2dSpace 99) n}
    (hv : v ∈ sector (cbosonicProj (L2dSpace 99) n)) :
    ymSectorConjRealCLM (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n v ∈
      sector (cbosonicProj (L2dSpace 99) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 99) n] at hv ⊢
  intro σ
  rw [← ymSectorConjRealCLM_cpermRep, hv σ]

/-- **Outer antilinear time reversal `Γ(conjL2)`** lifting `conjL2 99` from `L²(ℝ⁴)` to
the symmetric bosonic Fock space `hbosonicFock (L2dSpace 99)`. -/
noncomputable def ymOuterConj : hbosonicFock (L2dSpace 99) →L⋆[ℂ] hbosonicFock (L2dSpace 99) :=
  let toFun : hbosonicFock (L2dSpace 99) → hbosonicFock (L2dSpace 99) := fun x =>
    ⟨fun n => ⟨ymSectorConjRealCLM (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n (x n),
        ymMem_cbosonic_sectorConj n (x n).2⟩, by
      refine memℓp_gen ?_
      have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      exact hx.congr fun n => by
        change ‖(x n : fockSector (L2dSpace 99) n)‖ ^ (2 : ℝ≥0∞).toReal =
          ‖ymSectorConjRealCLM (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n (x n)‖ ^
            (2 : ℝ≥0∞).toReal
        rw [norm_ymSectorConjRealCLM]⟩
  let map_add : ∀ x y, toFun (x + y) = toFun x + toFun y := fun x y => by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    exact (ymSectorConjRealCLM (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n).map_add _ _
  let map_smul : ∀ (c : ℂ) x, toFun (c • x) = starRingEnd ℂ c • toFun x := fun c x => by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    exact ymSectorConjRealCLM_smul (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n c (x n : _)
  { toFun := toFun
    map_add' := map_add
    map_smul' := map_smul
    cont := by
      refine AddMonoidHomClass.continuous_of_bound
        ({ toFun := toFun
           map_zero' := by refine lp.ext (funext fun n => Subtype.ext ?_); simp [toFun]
           map_add' := map_add } :
          hbosonicFock (L2dSpace 99) →+ hbosonicFock (L2dSpace 99)) 1 fun x => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
        have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
        rw [hx]
        exact le_of_eq (tsum_congr fun n => by
          change ‖ymSectorConjRealCLM (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n (x n)‖ ^
              (2 : ℝ≥0∞).toReal = ‖(x n : fockSector (L2dSpace 99) n)‖ ^ (2 : ℝ≥0∞).toReal
          rw [norm_ymSectorConjRealCLM]) }

@[simp] theorem ymOuterConj_apply (x : hbosonicFock (L2dSpace 99)) (n : ℕ) :
    ((ymOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 99) n))) : fockSector (L2dSpace 99) n) =
      ymSectorConjRealCLM (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) n (x n) := rfl

/-- `ymOuterConj` is an involution: `ymOuterConj (ymOuterConj x) = x`. -/
@[simp] theorem ymOuterConj_involutive (x : hbosonicFock (L2dSpace 99)) :
    ymOuterConj (ymOuterConj x) = x := by
  refine lp.ext (funext fun n => Subtype.ext ?_)
  exact ymSectorConjRealCLM_involutive (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99)
    (fun z => by simpa only [ymConjL2SL] using conjL2_involutive 99 z) n (x n)

/-- `ymOuterConj` preserves norm. -/
theorem norm_ymOuterConj (x : hbosonicFock (L2dSpace 99)) : ‖ymOuterConj x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    rw [hx]
    exact le_of_eq (tsum_congr fun n => by
      change ‖((ymOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 99) n))) :
          fockSector (L2dSpace 99) n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖(x n : fockSector (L2dSpace 99) n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [ymOuterConj_apply, norm_ymSectorConjRealCLM])
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
    have hL := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (ymOuterConj x)
    rw [hL]
    exact le_of_eq (tsum_congr fun n => by
      change ‖(x n : fockSector (L2dSpace 99) n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖((ymOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 99) n))) :
          fockSector (L2dSpace 99) n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [ymOuterConj_apply, norm_ymSectorConjRealCLM])

/-- `ymOuterConj` conjugates complex inner products. -/
theorem inner_ymOuterConj (x y : hbosonicFock (L2dSpace 99)) :
    ⟪ymOuterConj x, ymOuterConj y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : (∑' n : ℕ, ⟪ymOuterConj x n, ymOuterConj y n⟫_ℂ) =
      starRingEnd ℂ (∑' n : ℕ, ⟪x n, y n⟫_ℂ) := by
    have hfg : ∀ n : ℕ,
        ⟪ymOuterConj x n, ymOuterConj y n⟫_ℂ = starRingEnd ℂ ⟪x n, y n⟫_ℂ := fun n => by
      change ⟪((ymOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 99) n))) :
            fockSector (L2dSpace 99) n),
          ((ymOuterConj y n : ↥(sector (cbosonicProj (L2dSpace 99) n))) :
            fockSector (L2dSpace 99) n)⟫_ℂ =
        starRingEnd ℂ ⟪(x n : fockSector (L2dSpace 99) n), (y n : fockSector (L2dSpace 99) n)⟫_ℂ
      rw [ymOuterConj_apply, ymOuterConj_apply, inner_ymSectorConjRealCLM]
    simp_rw [hfg]
    exact (Complex.conj_tsum _).symm
  exact hsum

/-- Action of `ymOuterConj` on pure `n`-particle bosonic tensor powers. -/
theorem ymOuterConj_purePowBosonicState (n : ℕ) (ψ : L2d 99) :
    ymOuterConj (ymPurePowBosonicState n ψ) = ymPurePowBosonicState n (conjL2 99 ψ) := by
  refine lp.ext (funext fun k => Subtype.ext ?_)
  rw [ymOuterConj_apply]
  by_cases hk : k = n
  · subst hk
    simp only [ymPurePowBosonicState, lp.single_apply_self]
    exact (ymSectorConjRealCLM_coe (L2dSpace 99) (ymConjL2SL 99) (ymInnerConjL2 99) k _).trans
      (congrArg (sectorEmb (L2dSpace 99) k) (ymPowConj_purePow (L2dSpace 99) (ymConjL2SL 99) k _))
  · simp only [ymPurePowBosonicState]
    rw [lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    simp only [ZeroMemClass.coe_zero, map_zero]

end YmOuterConjSection

set_option maxHeartbeats 1500000 in
-- unifying outerStoneFlow and gammaBosonicCompleteCLM needs extra beats
/-- **Conditional outer time reversal.**  If the one-particle flow is intertwined with
complex conjugation by `conjL2`, then the bosonic lift `Γ(conjL2)` reverses the outer
Stone flow.  The one-particle hypothesis is explicit here. -/
theorem ymOuterConj_outerStoneFlow_of_oneParticle
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (hrev : ∀ ψ : L2d 99,
      conjL2 99 (ymInnerStoneFlow fabc t ψ) =
        ymInnerStoneFlow fabc (-t) (conjL2 99 ψ))
    (x : hbosonicFock (L2dSpace 99)) :
    ymOuterConj (ymOuterStoneFlow fabc t x) =
      ymOuterStoneFlow fabc (-t) (ymOuterConj x) := by
  rw [ym_outerStoneFlow_eq_gammaBosonic fabc t,
    ym_outerStoneFlow_eq_gammaBosonic fabc (-t)]
  refine lp.ext (funext fun n => Subtype.ext ?_)
  have hU : ∀ ψ : L2d 99, ‖ymInnerStoneFlow fabc t ψ‖ = ‖ψ‖ := fun ψ =>
    (ymInnerFriedrichsUSA fabc).norm_stoneU_apply t ψ
  have hV : ∀ ψ : L2d 99, ‖ymInnerStoneFlow fabc (-t) ψ‖ = ‖ψ‖ := fun ψ =>
    (ymInnerFriedrichsUSA fabc).norm_stoneU_apply (-t) ψ
  have hlhs := ymSectorConjRealCLM_gammaSectorCLM (L2dSpace 99) (ymConjL2SL 99)
    (ymInnerConjL2 99) (ymInnerStoneFlow fabc t) (ymInnerStoneFlow fabc (-t))
    hU hV hrev n (x n)
  simpa only [ymOuterConj_apply, gammaBosonicCompleteCLM_apply,
    gammaBosonicSectorCLM_coe] using hlhs


end

end BookProof.YangMillsSpectralPvm
