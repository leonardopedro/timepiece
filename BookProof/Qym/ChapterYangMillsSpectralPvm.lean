import BookProof.Qym.ChapterYangMillsFriedrichsFlow
import BookProof.Qym.ChapterYangMillsMehlerBridge
import BookProof.Phi4.ChapterScalarAmplitudeDefect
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
  rw [hz_eq, hc]

/-- **The inner Friedrichs extension inherits a one-particle form gap.** -/
theorem ymInner_quadForm_lower_bound_of_formGap
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ}
    (hgap : HasOneParticleFormGapPoly fabc μ) :
    ∀ y : (ymInnerFriedrichsUSA fabc).domain,
      μ * ‖(y : L2d 99)‖ ^ 2 ≤ quadForm (ymInnerFriedrichsUSA fabc).op y := by
  intro y
  have hgap' : ∀ x : (ymPosSymOp fabc).dom,
      μ * ‖(x : L2d 99)‖ ^ 2 ≤ quadForm (ymPosSymOp fabc).op x := by
    intro x
    simpa [ymPosSymOp] using hgap x
  have hinj : Function.Injective
      (friedrichsResolvent (ymPosSymOp fabc) : L2d 99 →ₗ[ℂ] L2d 99) :=
    friedrichsResolvent_injective (ymPosSymOp fabc) (ymPosSymOp_dense fabc)
  have hy : y ∈ LinearMap.range
      (friedrichsResolvent (ymPosSymOp fabc) : L2d 99 →ₗ[ℂ] L2d 99) := y.2
  simpa only [ymInnerFriedrichsUSA, friedrichsUSA_op, friedrichsOp] using
    friedrichs_quadForm_lower_bound (ymPosSymOp fabc) hinj hgap' hy

/-- **Coercivity of the inner Friedrichs extension from a form gap.** -/
theorem ymInner_coercive_of_formGap
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ}
    (hgap : HasOneParticleFormGapPoly fabc μ) {lam : ℝ} (hlam : lam < μ) :
    ∀ y : (ymInnerFriedrichsUSA fabc).domain,
      (μ - lam) * ‖(y : L2d 99)‖ ≤
        ‖(ymInnerFriedrichsUSA fabc).op y - (lam : ℂ) • (y : L2d 99)‖ :=
  intro y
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

/-- **Conditional inner gap projection.**  If `HasOneParticleFormGapPoly fabc μ` holds,
then `ymInnerPvm` has no spectral mass on `(0, μ)` (indeed none below `μ`). -/
theorem ymInnerPvm_Ioo_zero_gap_eq_zero
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasOneParticleFormGapPoly fabc μ) :
    (ymInnerPvm fabc).p (Set.Ioo 0 μ) = 0 := by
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
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (ymInnerCayleyCLM fabc)
  · have hnull : spectralMeasure (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
        ξ {z : spectrum ℂ (ymInnerCayleyCLM fabc) | (z : ℂ) = 1} = 0 := by
      have hsub_one : {z : spectrum ℂ (ymInnerCayleyCLM fabc) | (z : ℂ) = 1} =
          {w : spectrum ℂ (cayleyCLM (ymInnerFriedrichsUSA fabc)) |
            (w : ℂ) = 1} := rfl
      rw [hsub_one]
      exact spectralMeasure_singleton_eq_zero_of_injective
        (cayleyCLM (ymInnerFriedrichsUSA fabc))
        (isStarNormal_cayleyCLM (ymInnerFriedrichsUSA fabc)) ξ h1
        (by
          -- the inner Friedrichs operator has no eigenvector at `-i`
          intro x hx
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
          intro x y hxy
          have hdiff : cayleyCLM (ymInnerFriedrichsUSA fabc) (x - y) -
              (1 : ℂ) • (x - y) = 0 := by
            rw [map_sub, smul_sub, sub_sub_sub_comm]
            rw [show cayleyCLM (ymInnerFriedrichsUSA fabc) x - (1 : ℂ) • x -
                (cayleyCLM (ymInnerFriedrichsUSA fabc) y - (1 : ℂ) • y) = 0 from
              sub_eq_zero.mpr hxy]
          exact sub_eq_zero.mp (hker (x - y) hdiff))
    exact hnull
  · have hEq : {z : spectrum ℂ (ymInnerCayleyCLM fabc) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact h1 (by simpa [ymInnerCayleyCLM] using hz ▸ z.2)
    rw [hEq, measure_empty]

end

end BookProof.YangMillsSpectralPvm
