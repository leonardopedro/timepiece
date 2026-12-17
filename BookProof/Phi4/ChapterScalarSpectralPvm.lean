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

/-- `V_in - I` is injective on `L²(ℝ⁴)`. -/
theorem innerCayley_sub_one_injective :
    Function.Injective fun x : L2d 4 =>
      innerCayleyCLM p x - (1 : ℂ) • x := by
  have hker : ∀ x : L2d 4, innerCayleyCLM p x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx
    have hx' : x - innerCayleyCLM p x = 0 := by
      have h := sub_eq_zero.mp hx
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : (((innerSelfAdjoint p).res (-1)) x : L2d 4) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley (innerSelfAdjoint p) x = 0 := by
        simpa only [innerCayleyCLM, cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : (innerSelfAdjoint p).shift (-1) ((innerSelfAdjoint p).res (-1) x) = x :=
      (innerSelfAdjoint p).shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : (innerSelfAdjoint p).res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  intro x y hxy
  have hdiff : innerCayleyCLM p (x - y) - (1 : ℂ) • (x - y) = 0 := by
    rw [map_sub, smul_sub, sub_sub_sub_comm]
    rw [show innerCayleyCLM p x - (1 : ℂ) • x - (innerCayleyCLM p y - (1 : ℂ) • y) = 0 from
      sub_eq_zero.mpr hxy]
  exact sub_eq_zero.mp (hker (x - y) hdiff)

/-- **The inner point at infinity carries no spectral mass**: the Cayley spectral measure of
`innerSelfAdjoint p` assigns measure `0` to `{z | z = 1}`. -/
theorem innerCayley_spectralMeasure_singleton_one_eq_zero
    (ξ : L2d 4) (h1 : (1 : ℂ) ∈ spectrum ℂ (innerCayleyCLM p)) :
    spectralMeasure (innerCayleyCLM p) (innerCayley_isStarNormal p) ξ
      {z : {x // x ∈ spectrum ℂ (innerCayleyCLM p)} | (z : ℂ) = 1} = 0 :=
  spectralMeasure_singleton_eq_zero_of_injective (innerCayleyCLM p)
    (innerCayley_isStarNormal p) ξ h1 (innerCayley_sub_one_injective p)

set_option maxHeartbeats 800000 in
/-- **Inner independence of the value at infinity `z = 1`**: two bounded Borel symbols on the
inner Cayley spectrum that agree away from `{z | z = 1}` have the same Borel functional
calculus. -/
theorem innerBorelCalculus_indep_at_one
    {f g : spectrum ℂ (innerCayleyCLM p) → ℂ}
    (hf : Measurable f) (Cf : ℝ) (hCf : 0 ≤ Cf) (hbf : ∀ z, ‖f z‖ ≤ Cf)
    (hg : Measurable g) (Cg : ℝ) (hCg : 0 ≤ Cg) (hbg : ∀ z, ‖g z‖ ≤ Cg)
    (hfg : ∀ z : spectrum ℂ (innerCayleyCLM p), (z : ℂ) ≠ 1 → f z = g z) :
    borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p) hf Cf hCf hbf =
      borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p) hg Cg hCg hbg := by
  refine (borelCalculus_eq_iff_independent (innerCayleyCLM p) (innerCayley_isStarNormal p)
    hf Cf hCf hbf hg Cg hCg hbg).mpr fun ξ => ?_
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (innerCayleyCLM p)
  · have hnull : spectralMeasure (innerCayleyCLM p) (innerCayley_isStarNormal p) ξ
        {z : {x // x ∈ spectrum ℂ (innerCayleyCLM p)} | (z : ℂ) = 1} = 0 :=
      innerCayley_spectralMeasure_singleton_one_eq_zero p ξ h1
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    exact hfg z hz
  · have hEq : {z : {x // x ∈ spectrum ℂ (innerCayleyCLM p)} | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact h1 (hz ▸ z.2)
    have hnull : spectralMeasure (innerCayleyCLM p) (innerCayley_isStarNormal p) ξ
        {z : {x // x ∈ spectrum ℂ (innerCayleyCLM p)} | (z : ℂ) = 1} = 0 := by
      rw [hEq, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    exact hfg z hz

/-! ## Spectral gap PVM vanishing and zero-energy vacuum projection -/

private theorem cayley_shift_neg_one_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : UnboundedSelfAdjoint H) (x : A.domain) :
    A.shift (-1) x = A.op x + Complex.I • (x : H) := by
  have h1 := add_cayley_shift A x
  have h2 := sub_cayley_shift A x
  have hsum : (2 : ℂ) • A.shift (-1) x = (2 : ℂ) • (A.op x + Complex.I • (x : H)) := by
    calc (2 : ℂ) • A.shift (-1) x
        = (A.shift (-1) x + cayley A (A.shift (-1) x)) +
            (A.shift (-1) x - cayley A (A.shift (-1) x)) := by module
      _ = (2 : ℂ) • A.op x + (2 * Complex.I) • (x : H) := by rw [h1, h2]
      _ = (2 : ℂ) • (A.op x + Complex.I • (x : H)) := by module
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have := congrArg (fun v => (2 : ℂ)⁻¹ • v) hsum
  simpa [smul_smul, inv_mul_cancel₀ h2ne] using this

private theorem cayley_shift_neg_one_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : UnboundedSelfAdjoint H) (x : A.domain) :
    cayley A (A.shift (-1) x) = A.op x - Complex.I • (x : H) := by
  have h1 := add_cayley_shift A x
  have h2 := sub_cayley_shift A x
  have hdiff : (2 : ℂ) • cayley A (A.shift (-1) x) =
      (2 : ℂ) • (A.op x - Complex.I • (x : H)) := by
    calc (2 : ℂ) • cayley A (A.shift (-1) x)
        = (A.shift (-1) x + cayley A (A.shift (-1) x)) -
            (A.shift (-1) x - cayley A (A.shift (-1) x)) := by module
      _ = (2 : ℂ) • A.op x - (2 * Complex.I) • (x : H) := by rw [h1, h2]
      _ = (2 : ℂ) • (A.op x - Complex.I • (x : H)) := by module
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have := congrArg (fun v => (2 : ℂ)⁻¹ • v) hdiff
  simpa [smul_smul, inv_mul_cancel₀ h2ne] using this

/-- **Cayley resolvent exclusion from coercivity**: if `‖(A - λ) x‖ ≥ c ‖x‖` (`c > 0`) on
`A.domain`, then `(λ - i) / (λ + i) ∉ spectrum ℂ (cayleyCLM A)`. -/
theorem not_mem_spectrum_cayley_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : UnboundedSelfAdjoint H)
    (lam c : ℝ) (hc : 0 < c)
    (hcoer : ∀ x : A.domain, c * ‖(x : H)‖ ≤ ‖A.op x - (lam : ℂ) • (x : H)‖) :
    ((lam : ℂ) - Complex.I) / ((lam : ℂ) + Complex.I) ∉ spectrum ℂ (cayleyCLM A) := by
  let opLam : A.domain →ₗ[ℂ] H := A.op - (lam : ℂ) • A.domain.subtype
  have hopLam : ∀ x : A.domain, opLam x = A.op x - (lam : ℂ) • (x : H) := fun _ => rfl
  have hinj : Function.Injective opLam := by
    intro x y hxy
    have h0 : c * ‖((x - y : A.domain) : H)‖ ≤ 0 := by
      have hsub := hcoer (x - y)
      have heq : A.op (x - y) - (lam : ℂ) • ((x - y : A.domain) : H) = 0 := by
        calc A.op (x - y) - (lam : ℂ) • ((x - y : A.domain) : H)
            = opLam (x - y) := rfl
          _ = opLam x - opLam y := map_sub opLam x y
          _ = 0 := by rw [hxy, sub_self]
      rwa [heq, norm_zero] at hsub
    have hnx : ‖((x - y : A.domain) : H)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hnx))
  let R : Submodule ℂ H := LinearMap.range opLam
  have hR_orth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hinner : ∀ x : A.domain, ⟪A.op x, v⟫_ℂ = ⟪(x : H), (lam : ℂ) • v⟫_ℂ := by
      intro x
      have h0 : ⟪opLam x, v⟫_ℂ = 0 := hv (opLam x) ⟨x, rfl⟩
      rw [hopLam, inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h0
      simpa [inner_smul_right] using h0
    have hv_dom : v ∈ A.domain := A.mem_domain_of_inner hinner
    have hv_op : A.op ⟨v, hv_dom⟩ = (lam : ℂ) • v := A.op_eq_of_inner hv_dom hinner
    have h0 : c * ‖v‖ ≤ 0 := by
      have := hcoer ⟨v, hv_dom⟩
      rwa [hv_op, sub_self, norm_zero] at this
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _))
  have hR_closed : IsClosed (R : Set H) := by
    refine IsSeqClosed.isClosed fun {u} {y} hu hy => ?_
    choose xs hxs using fun n => hu n
    have hCauchy : CauchySeq fun n => ((xs n : A.domain) : H) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hsub := hcoer (xs m - xs n)
      have hop : A.op (xs m - xs n) - (lam : ℂ) • ((xs m - xs n : A.domain) : H) =
          u m - u n := by
        calc A.op (xs m - xs n) - (lam : ℂ) • ((xs m - xs n : A.domain) : H)
            = opLam (xs m - xs n) := rfl
          _ = opLam (xs m) - opLam (xs n) := map_sub opLam (xs m) (xs n)
          _ = u m - u n := by rw [hxs m, hxs n]
      rw [hop] at hsub
      have hlt : dist (u m) (u n) < c * ε := hN m hm n hn
      rw [dist_eq_norm] at hlt ⊢
      change ‖(xs m : H) - (xs n : H)‖ < ε
      have hmul : c * ‖(xs m : H) - (xs n : H)‖ < c * ε := lt_of_le_of_lt hsub hlt
      exact lt_of_mul_lt_mul_left hmul hc.le
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hx_op : Filter.Tendsto (fun n => A.op (xs n)) Filter.atTop
        (nhds (y + (lam : ℂ) • x)) := by
      have heq : (fun n => A.op (xs n)) = fun n => u n + (lam : ℂ) • (xs n : H) := by
        funext n
        have hn := hxs n
        rw [hopLam] at hn
        rw [← hn]
        abel
      rw [heq]
      exact hy.add (tendsto_const_nhds.smul hx)
    obtain ⟨hx_dom, hx_val⟩ := A.closed_graph hx hx_op
    exact ⟨⟨x, hx_dom⟩, by rw [hopLam, hx_val]; abel⟩
  have hR_top : R = ⊤ := by
    haveI : CompleteSpace R := hR_closed.completeSpace_coe
    have h1 := R.orthogonal_orthogonal
    rw [hR_orth, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  have hsurj : Function.Surjective opLam := fun y => by
    have hy : y ∈ R := hR_top ▸ Submodule.mem_top
    exact hy
  choose sFun hsFun using hsurj
  let sLin : H →ₗ[ℂ] H :=
    { toFun := fun y => (sFun y : H)
      map_add' := fun y₁ y₂ => by
        have hinj' : sFun (y₁ + y₂) = sFun y₁ + sFun y₂ := hinj (by
          rw [map_add, hsFun, hsFun, hsFun])
        exact congrArg Subtype.val hinj'
      map_smul' := fun a y => by
        have hinj' : sFun (a • y) = a • sFun y := hinj (by
          rw [map_smul, hsFun, hsFun])
        exact congrArg Subtype.val hinj' }
  let S : H →L[ℂ] H := LinearMap.mkContinuous sLin c⁻¹ fun y => by
    have hle := hcoer (sFun y)
    rw [← hopLam, hsFun y] at hle
    calc ‖(sFun y : H)‖ = c⁻¹ * (c * ‖(sFun y : H)‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  have hS_apply : ∀ y, S y = (sFun y : H) := fun _ => rfl
  have hS_op : ∀ y, A.op (sFun y) = y + (lam : ℂ) • S y := fun y => by
    have h := hsFun y
    rw [hopLam] at h
    rw [hS_apply]
    exact eq_add_of_sub_eq h
  have hS_left : ∀ x : A.domain, S (opLam x) = (x : H) := fun x => by
    have hinj' : sFun (opLam x) = x := hinj (hsFun (opLam x))
    exact congrArg Subtype.val hinj'
  let z_lam : ℂ := ((lam : ℂ) - Complex.I) / ((lam : ℂ) + Complex.I)
  have hlam_ne : (lam : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  let c0 : ℂ := (2 * Complex.I) / ((lam : ℂ) + Complex.I)
  let c0Inv : ℂ := ((lam : ℂ) + Complex.I) / (2 * Complex.I)
  have hc0_mul : c0 * c0Inv = 1 := by
    simp only [c0, c0Inv]
    field_simp [hlam_ne, h2I_ne]
  have hc0Inv_mul : c0Inv * c0 = 1 := by rw [mul_comm, hc0_mul]
  let W : H →L[ℂ] H := c0Inv • (1 + ((lam : ℂ) + Complex.I) • S)
  have hRW : (cayleyCLM A - z_lam • 1).comp W = 1 := by
    refine ContinuousLinearMap.ext fun y => ?_
    change (cayleyCLM A - z_lam • 1) (c0Inv • (y + ((lam : ℂ) + Complex.I) • S y)) = y
    have hshift : A.shift (-1) (sFun y) = y + ((lam : ℂ) + Complex.I) • S y := by
      rw [cayley_shift_neg_one_eq, hS_op y, hS_apply]
      module
    have hstep : (cayleyCLM A - z_lam • 1) (A.shift (-1) (sFun y)) = c0 • y := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, cayleyCLM_apply, cayley_shift_neg_one_apply, hshift,
        hS_op y, hS_apply]
      have h1_sub : (1 : ℂ) - z_lam = c0 := by
        simp only [z_lam, c0]
        field_simp [hlam_ne]
        ring
      have hcoeffs : ((lam : ℂ) - Complex.I) - z_lam * ((lam : ℂ) + Complex.I) = 0 := by
        simp only [z_lam]
        field_simp [hlam_ne]
        ring
      calc (y + (lam : ℂ) • S y - Complex.I • S y) -
              z_lam • (y + ((lam : ℂ) + Complex.I) • S y)
          = (1 - z_lam) • y +
              (((lam : ℂ) - Complex.I) - z_lam * ((lam : ℂ) + Complex.I)) • S y := by
            module
        _ = c0 • y := by rw [h1_sub, hcoeffs, zero_smul, add_zero]
    rw [map_smul, ← hshift, hstep, smul_smul, hc0Inv_mul, one_smul]
  have hLW : W.comp (cayleyCLM A - z_lam • 1) = 1 := by
    refine ContinuousLinearMap.ext fun u => ?_
    let x : A.domain := A.res (-1) u
    have hxu : A.shift (-1) x = u := A.shift_res (by norm_num) u
    have hstep : (cayleyCLM A - z_lam • 1) u = c0 • opLam x := by
      rw [← hxu, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, cayleyCLM_apply, cayley_shift_neg_one_apply,
        cayley_shift_neg_one_eq, hopLam]
      have h1_sub : (1 : ℂ) - z_lam = c0 := by
        simp only [z_lam, c0]
        field_simp [hlam_ne]
        ring
      have hneg : (-Complex.I) - z_lam * Complex.I = c0 * (-(lam : ℂ)) := by
        simp only [z_lam, c0]
        field_simp [hlam_ne]
        ring_nf
      calc (A.op x - Complex.I • (x : H)) - z_lam • (A.op x + Complex.I • (x : H))
          = (1 - z_lam) • A.op x + (-Complex.I - z_lam * Complex.I) • (x : H) := by module
        _ = c0 • A.op x + (c0 * (-(lam : ℂ))) • (x : H) := by rw [h1_sub, hneg]
        _ = c0 • (A.op x - (lam : ℂ) • (x : H)) := by module
    have hWu : (1 + ((lam : ℂ) + Complex.I) • S) (opLam x) = u := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, hS_left x]
      rw [hopLam, ← hxu, cayley_shift_neg_one_eq]
      module
    change W ((cayleyCLM A - z_lam • 1) u) = u
    rw [hstep, map_smul]
    change c0 • (c0Inv • (1 + ((lam : ℂ) + Complex.I) • S) (opLam x)) = u
    rw [hWu, smul_smul, hc0_mul, one_smul]
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) z_lam - cayleyCLM A) := by
    have hunit' : IsUnit (cayleyCLM A - z_lam • 1) :=
      ⟨⟨cayleyCLM A - z_lam • 1, W, hRW, hLW⟩, rfl⟩
    have heq : algebraMap ℂ (H →L[ℂ] H) z_lam - cayleyCLM A =
        -(cayleyCLM A - z_lam • 1) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    rw [heq]
    exact hunit'.neg
  rw [spectrum.mem_iff]
  exact not_not.mpr hunit

private theorem cayleyInv_eq_of_norm_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz1 : z ≠ 1) :
    z = (((cayleyInv z).re : ℂ) - Complex.I) / (((cayleyInv z).re : ℂ) + Complex.I) := by
  have hz_im : (cayleyInv z).im = 0 := by
    have hnormSq : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hstar_ne : starRingEnd ℂ (1 - z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h1z_ne
    have hden_real : (1 - z) * starRingEnd ℂ (1 - z) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnum_real : Complex.I * (1 + z) * starRingEnd ℂ (1 - z) =
        ((-2 * z.im : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ (1 - z) = 1 - starRingEnd ℂ z := by simp
      rw [hconj]
      calc Complex.I * (1 + z) * (1 - starRingEnd ℂ z)
          = Complex.I * (1 - z * starRingEnd ℂ z + (z - starRingEnd ℂ z)) := by ring
        _ = Complex.I * (1 - 1 + ((2 * z.im : ℝ) : ℂ) * Complex.I) := by
            rw [hnormSq, Complex.sub_conj]
        _ = ((-2 * z.im : ℝ) : ℂ) := by
            push_cast
            ring_nf
            rw [Complex.I_sq]
            ring
    have hc : cayleyInv z = (((-2 * z.im / ‖1 - z‖ ^ 2 : ℝ)) : ℂ) := by
      unfold cayleyInv
      have h1 : Complex.I * (1 + z) / (1 - z) =
          (Complex.I * (1 + z) * starRingEnd ℂ (1 - z)) /
            ((1 - z) * starRingEnd ℂ (1 - z)) := by
        field_simp [h1z_ne, hstar_ne]
      rw [h1, hnum_real, hden_real]
      push_cast
      rfl
    rw [hc, Complex.ofReal_im]
  have hc_real : cayleyInv z = ((cayleyInv z).re : ℂ) :=
    Complex.ext rfl (by simp [hz_im])
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hlam_ne : ((cayleyInv z).re : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have heq : Complex.I * (1 + z) = ((cayleyInv z).re : ℂ) * (1 - z) := by
    have h := congrArg (fun w => w * (1 - z)) hc_real
    unfold cayleyInv at h
    dsimp only at h
    rwa [div_mul_cancel₀ _ h1z_ne] at h
  have heq2 : z * (((cayleyInv z).re : ℂ) + Complex.I) =
      ((cayleyInv z).re : ℂ) - Complex.I := by
    linear_combination heq
  exact eq_div_of_mul_eq hlam_ne heq2

private theorem isSelfAdjointExtension_clExt_inner (p : Parameters) :
    IsSelfAdjointExtension (momContModel p).innerHam
      (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric) :=
  ⟨fun v => ⟨coe_mem_clDom (momContModel p).innerHam v,
      clExt_extends (momContModel p).innerHam _ (momContModel p).symmetric v⟩,
    clExt_symmetricOn (momContModel p).innerHam _ (momContModel p).symmetric,
    clExt_selfAdjointCriterion (momContModel p).innerHam _ (momContModel p).symmetric
      (momContModel p).inner_esa⟩

private theorem isSelfAdjointExtension_clExt_outer (p : Parameters) :
    IsSelfAdjointExtension (momContModel p).outerHam
      (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric) :=
  ⟨fun v => ⟨coe_mem_clDom (momContModel p).outerHam v,
      clExt_extends (momContModel p).outerHam _ (momContModel p).outer_symmetric v⟩,
    clExt_symmetricOn (momContModel p).outerHam _ (momContModel p).outer_symmetric,
    clExt_selfAdjointCriterion (momContModel p).outerHam _ (momContModel p).outer_symmetric
      (momContModel p).outer_esa⟩

set_option maxHeartbeats 1000000 in
-- reason: spectral measure pushforward along innerEnergy uses extra beats.
/-- **Inner spectral PVM vanishes below the gap `contGap p`**:
`(innerPvm p).p (-∞, contGap p) = 0`. -/
theorem innerPvm_Iio_contGap_eq_zero (p : Parameters) :
    (innerPvm p).p (Set.Iio (contGap p)) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (innerPvm p).p (Set.Iio (contGap p)) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (innerPvm p) ξ measurableSet_Iio, pvmMeasure_innerPvm,
    Measure.map_apply (measurable_innerEnergy p) measurableSet_Iio]
  have hsub : innerEnergy p ⁻¹' Set.Iio (contGap p) ⊆
      {z : spectrum ℂ (innerCayleyCLM p) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := innerCayley_spectrum_norm p z
    have hlam : (innerEnergy p z : ℝ) < contGap p := hz
    have hc : 0 < contGap p - innerEnergy p z := sub_pos.mpr hlam
    obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).inner_esa
      (innerStoneFlow_isSelfAdjointExtension p) (isSelfAdjointExtension_clExt_inner p)
    have hcoer : ∀ x : (innerSelfAdjoint p).domain,
        (contGap p - innerEnergy p z) * ‖(x : L2d 4)‖ ≤
          ‖(innerSelfAdjoint p).op x - (innerEnergy p z : ℂ) • (x : L2d 4)‖ := by
      intro x
      have hx_cl : (x : L2d 4) ∈ clDom (momContModel p).innerHam := hdom ▸ x.2
      have hop_eq : (innerSelfAdjoint p).op x =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨(x : L2d 4), hx_cl⟩ :=
        hval (x : L2d 4) x.2 hx_cl
      have hfloor : contGap p * ‖(x : L2d 4)‖ ^ 2 ≤
          (⟪(x : L2d 4), (innerSelfAdjoint p).op x⟫_ℂ).re := by
        simpa only [hop_eq] using momCont_closure_floor p ⟨(x : L2d 4), hx_cl⟩
      have hre_sub : (contGap p - innerEnergy p z) * ‖(x : L2d 4)‖ ^ 2 ≤
          (⟪(x : L2d 4), (innerSelfAdjoint p).op x -
            (innerEnergy p z : ℂ) • (x : L2d 4)⟫_ℂ).re := by
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          show (⟪(x : L2d 4), (x : L2d 4)⟫_ℂ).re = ‖(x : L2d 4)‖ ^ 2 from
            inner_self_eq_norm_sq (𝕜 := ℂ) _]
        linarith
      have hcs : (⟪(x : L2d 4), (innerSelfAdjoint p).op x -
            (innerEnergy p z : ℂ) • (x : L2d 4)⟫_ℂ).re ≤
          ‖(x : L2d 4)‖ * ‖(innerSelfAdjoint p).op x -
            (innerEnergy p z : ℂ) • (x : L2d 4)‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      by_cases hx0 : ‖(x : L2d 4)‖ = 0
      · simp [hx0]
      · have hxpos : 0 < ‖(x : L2d 4)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        nlinarith
    have hnot := not_mem_spectrum_cayley_of_coercive (innerSelfAdjoint p)
      (innerEnergy p z) (contGap p - innerEnergy p z) hc hcoer
    have hz_eq : (z : ℂ) = (((cayleyInv (z : ℂ)).re : ℂ) - Complex.I) /
        (((cayleyInv (z : ℂ)).re : ℂ) + Complex.I) := cayleyInv_eq_of_norm_one hnorm hz1
    change (z : ℂ) = ((innerEnergy p z : ℂ) - Complex.I) /
        ((innerEnergy p z : ℂ) + Complex.I) at hz_eq
    exact hnot (hz_eq ▸ z.2)
  refine measure_mono_null hsub ?_
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (innerCayleyCLM p)
  · exact innerCayley_spectralMeasure_singleton_one_eq_zero p ξ h1
  · have hEq : {z : spectrum ℂ (innerCayleyCLM p) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hz => h1 (hz ▸ z.2)
    rw [hEq, measure_empty]

set_option maxHeartbeats 1000000 in
/-- **Outer spectral PVM vanishes on negative energies**: `(outerPvm p).p (-∞, 0) = 0`. -/
theorem outerPvm_Iio_zero_eq_zero (p : Parameters) :
    (outerPvm p).p (Set.Iio 0) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (outerPvm p).p (Set.Iio 0) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (outerPvm p) ξ measurableSet_Iio, pvmMeasure_outerPvm,
    outerSpectralMeasure, Measure.map_apply (measurable_outerEnergy p) measurableSet_Iio]
  have hsub : outerEnergy p ⁻¹' Set.Iio 0 ⊆
      {z : spectrum ℂ (outerCayleyCLM p) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := outerCayley_spectrum_norm p z
    have hlam : (outerEnergy p z : ℝ) < 0 := hz
    have hc : 0 < -outerEnergy p z := neg_pos.mpr hlam
    obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).outer_esa
      (outerStoneFlow_isSelfAdjointExtension p) (isSelfAdjointExtension_clExt_outer p)
    have hcoer : ∀ x : (outerSelfAdjoint p).domain,
        (-outerEnergy p z) * ‖(x : hbosonicFock (L2dSpace 4))‖ ≤
          ‖(outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))‖ := by
      intro x
      have hx_cl : (x : hbosonicFock (L2dSpace 4)) ∈ clDom (momContModel p).outerHam :=
        hdom ▸ x.2
      have hop_eq : (outerSelfAdjoint p).op x =
          clExt (momContModel p).outerHam (Model.outerCore_dense 4)
            (momContModel p).outer_symmetric ⟨(x : hbosonicFock (L2dSpace 4)), hx_cl⟩ :=
        hval (x : hbosonicFock (L2dSpace 4)) x.2 hx_cl
      have hnn : 0 ≤ (⟪(x : hbosonicFock (L2dSpace 4)), (outerSelfAdjoint p).op x⟫_ℂ).re := by
        simpa only [hop_eq] using Model.outer_closure_nonneg (momContModel p) ⟨_, hx_cl⟩
      have hre_sub : (-outerEnergy p z) * ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 ≤
          (⟪(x : hbosonicFock (L2dSpace 4)), (outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))⟫_ℂ).re := by
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          show (⟪(x : hbosonicFock (L2dSpace 4)),
            (x : hbosonicFock (L2dSpace 4))⟫_ℂ).re =
            ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 from
            inner_self_eq_norm_sq (𝕜 := ℂ) _]
        linarith
      have hcs : (⟪(x : hbosonicFock (L2dSpace 4)), (outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))⟫_ℂ).re ≤
          ‖(x : hbosonicFock (L2dSpace 4))‖ *
            ‖(outerSelfAdjoint p).op x -
              (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      by_cases hx0 : ‖(x : hbosonicFock (L2dSpace 4))‖ = 0
      · simp [hx0]
      · have hxpos : 0 < ‖(x : hbosonicFock (L2dSpace 4))‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        nlinarith
    have hnot := not_mem_spectrum_cayley_of_coercive (outerSelfAdjoint p)
      (outerEnergy p z) (-outerEnergy p z) hc hcoer
    have hz_eq : (z : ℂ) = (((cayleyInv (z : ℂ)).re : ℂ) - Complex.I) /
        (((cayleyInv (z : ℂ)).re : ℂ) + Complex.I) := cayleyInv_eq_of_norm_one hnorm hz1
    change (z : ℂ) = ((outerEnergy p z : ℂ) - Complex.I) /
        ((outerEnergy p z : ℂ) + Complex.I) at hz_eq
    exact hnot (hz_eq ▸ z.2)
  refine measure_mono_null hsub ?_
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (outerCayleyCLM p)
  · exact outerCayley_spectralMeasure_singleton_one_eq_zero p ξ h1
  · have hEq : {z : spectrum ℂ (outerCayleyCLM p) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hz => h1 (hz ▸ z.2)
    rw [hEq, measure_empty]

set_option maxHeartbeats 1000000 in
/-- **Outer spectral PVM vanishes in the open mass-gap interval `(0, contGap p)`**:
`(outerPvm p).p (Set.Ioo 0 (contGap p)) = 0`. -/
theorem outerPvm_Ioo_zero_contGap_eq_zero (p : Parameters) :
    (outerPvm p).p (Set.Ioo 0 (contGap p)) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (outerPvm p).p (Set.Ioo 0 (contGap p)) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (outerPvm p) ξ measurableSet_Ioo, pvmMeasure_outerPvm,
    outerSpectralMeasure, Measure.map_apply (measurable_outerEnergy p) measurableSet_Ioo]
  have hsub : outerEnergy p ⁻¹' Set.Ioo 0 (contGap p) ⊆
      {z : spectrum ℂ (outerCayleyCLM p) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := outerCayley_spectrum_norm p z
    have hlam0 : 0 < outerEnergy p z := hz.1
    have hlam1 : outerEnergy p z < contGap p := hz.2
    let c : ℝ := min (outerEnergy p z) (contGap p - outerEnergy p z)
    have hc : 0 < c := lt_min hlam0 (sub_pos.mpr hlam1)
    obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).outer_esa
      (outerStoneFlow_isSelfAdjointExtension p) (isSelfAdjointExtension_clExt_outer p)
    have hcoer : ∀ x : (outerSelfAdjoint p).domain,
        c * ‖(x : hbosonicFock (L2dSpace 4))‖ ≤
          ‖(outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))‖ := by
      intro x
      have hx_cl : (x : hbosonicFock (L2dSpace 4)) ∈ clDom (momContModel p).outerHam :=
        hdom ▸ x.2
      have hop_eq : (outerSelfAdjoint p).op x =
          clExt (momContModel p).outerHam (Model.outerCore_dense 4)
            (momContModel p).outer_symmetric ⟨(x : hbosonicFock (L2dSpace 4)), hx_cl⟩ :=
        hval (x : hbosonicFock (L2dSpace 4)) x.2 hx_cl
      let xcl : clDom (momContModel p).outerHam := ⟨(x : hbosonicFock (L2dSpace 4)), hx_cl⟩
      obtain ⟨w, hw_orth, hsplit, _⟩ := momCont_orthogonal_spectral_split p xcl
      let u := vacuumProjClm p xcl
      have hx_uw : (x : hbosonicFock (L2dSpace 4)) = (w : hbosonicFock (L2dSpace 4)) + (u : _) :=
        congrArg Subtype.val hsplit
      have hu_mem : (u : hbosonicFock (L2dSpace 4)) ∈ vacuumLine := vacuumProj_mem xcl
      have horth_uw : ⟪(w : hbosonicFock (L2dSpace 4)), (u : hbosonicFock (L2dSpace 4))⟫_ℂ = 0 :=
        inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal vacuumLine _).mp hw_orth _ hu_mem)
      have hx_sq : ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 =
          ‖(w : hbosonicFock (L2dSpace 4))‖ ^ 2 + ‖(u : hbosonicFock (L2dSpace 4))‖ ^ 2 := by
        rw [hx_uw]
        simpa only [sq] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_uw
      have hAu : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
          (momContModel p).outer_symmetric u = 0 := clExt_vacuumProjClm p xcl
      have hAx_split : (outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4)) =
          (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric w -
            (outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4))) +
          (-(outerEnergy p z : ℂ) • (u : hbosonicFock (L2dSpace 4))) := by
        have hsplit' : xcl = w + u := hsplit
        rw [hop_eq]
        change clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric xcl -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4)) = _
        rw [hsplit', map_add, hAu, add_zero, hx_uw, smul_add]
        module
      have hAw_orth : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
          (momContModel p).outer_symmetric w ∈ (vacuumLine)ᗮ :=
        orthogonal_clExt_mem p w
      have hdiff_orth : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
          (momContModel p).outer_symmetric w -
            (outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4)) ∈ (vacuumLine)ᗮ := by
        rw [Submodule.mem_orthogonal] at hAw_orth hw_orth ⊢
        intro v hv
        rw [inner_sub_right, inner_smul_right, hAw_orth v hv, hw_orth v hv, mul_zero, sub_zero]
      have hneg_u_mem : (-(outerEnergy p z : ℂ)) • (u : hbosonicFock (L2dSpace 4)) ∈ vacuumLine :=
        vacuumLine.smul_mem _ hu_mem
      have horth_diff : ⟪clExt (momContModel p).outerHam (Model.outerCore_dense 4)
            (momContModel p).outer_symmetric w -
              (outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4)),
            (-(outerEnergy p z : ℂ)) • (u : hbosonicFock (L2dSpace 4))⟫_ℂ = 0 :=
        inner_eq_zero_symm.mpr
          ((Submodule.mem_orthogonal vacuumLine _).mp hdiff_orth _ hneg_u_mem)
      have hAx_sq : ‖(outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))‖ ^ 2 =
          ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric w -
            (outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4))‖ ^ 2 +
          ‖(-(outerEnergy p z : ℂ)) • (u : hbosonicFock (L2dSpace 4))‖ ^ 2 := by
        rw [hAx_split]
        simpa only [sq] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_diff
      have hw_gap : c * ‖(w : hbosonicFock (L2dSpace 4))‖ ≤
          ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric w -
            (outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4))‖ := by
        have h1 := momCont_orthogonal_norm_gap p w hw_orth
        have htri : ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric w‖ -
            ‖(outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4))‖ ≤
          ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric w -
            (outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4))‖ :=
          norm_sub_norm_le _ _
        have hnorm_lam : ‖(outerEnergy p z : ℂ) • (w : hbosonicFock (L2dSpace 4))‖ =
            outerEnergy p z * ‖(w : hbosonicFock (L2dSpace 4))‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
        have hc_le : c ≤ contGap p - outerEnergy p z := min_le_right _ _
        nlinarith [norm_nonneg (w : hbosonicFock (L2dSpace 4))]
      have hu_gap : c * ‖(u : hbosonicFock (L2dSpace 4))‖ ≤
          ‖(-(outerEnergy p z : ℂ)) • (u : hbosonicFock (L2dSpace 4))‖ := by
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have hsq_le : (c * ‖(x : hbosonicFock (L2dSpace 4))‖) ^ 2 ≤
          ‖(outerSelfAdjoint p).op x -
            (outerEnergy p z : ℂ) • (x : hbosonicFock (L2dSpace 4))‖ ^ 2 := by
        rw [mul_pow, hx_sq, mul_add, hAx_sq]
        exact add_le_add
          (by simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hw_gap 2)
          (by simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hu_gap 2)
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_le
    have hnot := not_mem_spectrum_cayley_of_coercive (outerSelfAdjoint p)
      (outerEnergy p z) c hc hcoer
    have hz_eq : (z : ℂ) = (((cayleyInv (z : ℂ)).re : ℂ) - Complex.I) /
        (((cayleyInv (z : ℂ)).re : ℂ) + Complex.I) := cayleyInv_eq_of_norm_one hnorm hz1
    change (z : ℂ) = ((outerEnergy p z : ℂ) - Complex.I) /
        ((outerEnergy p z : ℂ) + Complex.I) at hz_eq
    exact hnot (hz_eq ▸ z.2)
  refine measure_mono_null hsub ?_
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (outerCayleyCLM p)
  · exact outerCayley_spectralMeasure_singleton_one_eq_zero p ξ h1
  · have hEq : {z : spectrum ℂ (outerCayleyCLM p) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hz => h1 (hz ▸ z.2)
    rw [hEq, measure_empty]

private theorem opSymbol_outer_bound (p : Parameters)
    (z : spectrum ℂ (outerCayleyCLM p)) :
    ‖opSymbol (outerSelfAdjoint p) z‖ ≤ 1 := by
  have h1 : ‖(1 : ℂ) + (z : ℂ)‖ ≤ 2 := by
    calc ‖(1 : ℂ) + (z : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, outerCayley_spectrum_norm p z]; norm_num
  calc ‖opSymbol (outerSelfAdjoint p) z‖
      = ‖((1 : ℂ) + (z : ℂ)) / 2‖ := by rw [opSymbol_apply]
    _ = ‖(1 : ℂ) + (z : ℂ)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    _ ≤ 2 / 2 := by gcongr
    _ = 1 := by norm_num

set_option maxHeartbeats 800000 in
private theorem borelCalculus_opSymbol_outer_eq (p : Parameters) :
    borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p)
      (opSymbol (outerSelfAdjoint p)).continuous.measurable 1 zero_le_one
      (opSymbol_outer_bound p) =
      (2 : ℂ)⁻¹ • (1 + outerCayleyCLM p) := by
  let g := opSymbol (outerSelfAdjoint p)
  have heq : borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p)
      g.continuous.measurable 1 zero_le_one (opSymbol_outer_bound p) =
      borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p)
        g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z) :=
    (borelCalculus_eq_iff_independent (outerCayleyCLM p) (outerCayley_isStarNormal p)
      g.continuous.measurable 1 zero_le_one (opSymbol_outer_bound p)
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z)).mpr
      fun _ => Filter.Eventually.of_forall fun _ => rfl
  rw [heq]
  change borelCalculus (cayleyCLM (outerSelfAdjoint p))
      (isStarNormal_cayleyCLM (outerSelfAdjoint p))
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z) =
      (2 : ℂ)⁻¹ • (1 + cayleyCLM (outerSelfAdjoint p))
  rw [borelCalculus_cfc]
  exact cfcHom_opSymbol_eq (outerSelfAdjoint p)

set_option maxHeartbeats 800000 in
private theorem outerCayley_vacuum_eq_neg (p : Parameters) :
    outerCayleyCLM p (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) =
      -(Model.vacuum 4 : hbosonicFock (L2dSpace 4)) := by
  obtain ⟨hdom, hval⟩ := (outerStoneFlow_isSelfAdjointExtension p).1 (Model.vacuum 4)
  have hvac_op : (outerSelfAdjoint p).op ⟨(Model.vacuum 4 : _), hdom⟩ = 0 :=
    hval.trans (Model.vacuum_energy_zero (momContModel p))
  have hshift := cayley_shift_neg_one_eq (outerSelfAdjoint p) ⟨(Model.vacuum 4 : _), hdom⟩
  have hcay := cayley_shift_neg_one_apply (outerSelfAdjoint p) ⟨(Model.vacuum 4 : _), hdom⟩
  rw [hvac_op, zero_add] at hshift
  rw [hvac_op, zero_sub] at hcay
  rw [hshift, map_smul] at hcay
  have h := congrArg (fun v => (-Complex.I) • v) hcay
  have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  change (-Complex.I) • (Complex.I • outerCayleyCLM p (Model.vacuum 4 : _)) =
      (-Complex.I) • (-(Complex.I • (Model.vacuum 4 : hbosonicFock (L2dSpace 4)))) at h
  rw [smul_smul, hII, one_smul, smul_neg, smul_smul, hII, one_smul] at h
  exact h

-- Boundedness / measure-integration proofs over spectral projections require a 2M heartbeat cap.
set_option maxHeartbeats 2000000 in
/-- **Zero-energy eigenprojection equals the rank-one vacuum projection**:
`(outerPvm p).p {0} = vacuumProj`. -/
theorem outerPvm_singleton_zero_eq_vacuumProj (p : Parameters) :
    (outerPvm p).p ({0} : Set ℝ) = vacuumProj := by
  have hmeas0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hmeasC : MeasurableSet ({0} : Set ℝ)ᶜ := hmeas0.compl
  have hcont_sq : Continuous fun z : spectrum ℂ (outerCayleyCLM p) =>
      ‖opSymbol (outerSelfAdjoint p) z‖ ^ 2 :=
    (continuous_norm.comp (opSymbol (outerSelfAdjoint p)).continuous).pow 2
  have hvac_fix : (outerPvm p).p ({0} : Set ℝ)
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) =
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) := by
    let vac : hbosonicFock (L2dSpace 4) := Model.vacuum 4
    have hVvac : ((2 : ℂ)⁻¹ • (1 + outerCayleyCLM p)) vac = 0 := by
      simp [vac, outerCayley_vacuum_eq_neg p]
    have hnorm0 : ∫ z : spectrum ℂ (outerCayleyCLM p),
        ‖opSymbol (outerSelfAdjoint p) z‖ ^ 2 ∂(spectralMeasure (outerCayleyCLM p)
          (outerCayley_isStarNormal p) vac) = 0 := by
      have h := norm_borelCalculus_apply_sq (T := outerCayleyCLM p)
        (hT := outerCayley_isStarNormal p) (C := 1)
        (opSymbol (outerSelfAdjoint p)).continuous.measurable zero_le_one
        (opSymbol_outer_bound p) vac
      rw [borelCalculus_opSymbol_outer_eq p, hVvac, norm_zero, sq, mul_zero] at h
      exact h.symm
    have hae : ∀ᵐ z : spectrum ℂ (outerCayleyCLM p)
        ∂(spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) vac),
        (z : ℂ) = -1 := by
      have hint : MeasureTheory.Integrable
          (fun z : spectrum ℂ (outerCayleyCLM p) => ‖opSymbol (outerSelfAdjoint p) z‖ ^ 2)
          (spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) vac) := by
        refine MeasureTheory.Integrable.of_bound hcont_sq.measurable.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun z => ?_)
        have hle := opSymbol_outer_bound p z
        have hnn : 0 ≤ ‖opSymbol (outerSelfAdjoint p) z‖ ^ 2 := sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        nlinarith [norm_nonneg (opSymbol (outerSelfAdjoint p) z)]
      have h0ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mp hnorm0
      filter_upwards [h0ae] with z hz
      have hn : opSymbol (outerSelfAdjoint p) z = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
      rw [opSymbol_apply] at hn
      have h1z : (1 : ℂ) + (z : ℂ) = 0 := by
        have h2ne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
        simpa [h2ne] using hn
      exact eq_neg_of_add_eq_zero_right h1z
    have hmC : pvmMeasure (outerPvm p) vac ({0} : Set ℝ)ᶜ = 0 := by
      rw [pvmMeasure_outerPvm, outerSpectralMeasure,
        Measure.map_apply (measurable_outerEnergy p) hmeasC]
      refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hae)
      intro hneg1
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        outerEnergy, cayleyInv, hneg1] at hz
      apply hz
      norm_num
    have hPc0 : (outerPvm p).p ({0} : Set ℝ)ᶜ vac = 0 :=
      (pvmMeasure_eq_zero_iff (outerPvm p) vac hmeasC).mp hmC
    change (outerPvm p).p ({0} : Set ℝ) vac = vac
    have hsplit : (outerPvm p).p ({0} : Set ℝ) vac + (outerPvm p).p ({0} : Set ℝ)ᶜ vac = vac := by
      rw [← Pvm.add_of_disjoint (outerPvm p) hmeas0 hmeasC disjoint_compl_right,
        Set.union_compl_self, (outerPvm p).univ]
    change (outerPvm p).p ({0} : Set ℝ) vac = vac
    rw [hPc0, add_zero] at hsplit
    exact hsplit
  refine ContinuousLinearMap.ext fun x => ?_
  let u := (outerPvm p).p ({0} : Set ℝ) x
  have hu_compl : (outerPvm p).p ({0} : Set ℝ)ᶜ u = 0 := by
    change (outerPvm p).p ({0} : Set ℝ)ᶜ ((outerPvm p).p ({0} : Set ℝ) x) = 0
    exact Pvm.orthogonal (outerPvm p) hmeasC hmeas0 disjoint_compl_left x
  have hmC : spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) u
      (outerEnergy p ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := by
    have hpvm : pvmMeasure (outerPvm p) u ({0} : Set ℝ)ᶜ = 0 :=
      (pvmMeasure_eq_zero_iff (outerPvm p) u hmeasC).mpr hu_compl
    rw [pvmMeasure_outerPvm, outerSpectralMeasure,
      Measure.map_apply (measurable_outerEnergy p) hmeasC] at hpvm
    exact hpvm
  have hm1 : spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) u
      {z : spectrum ℂ (outerCayleyCLM p) | (z : ℂ) = 1} = 0 := by
    by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (outerCayleyCLM p)
    · exact outerCayley_spectralMeasure_singleton_one_eq_zero p u h1
    · have hEq : {z : spectrum ℂ (outerCayleyCLM p) | (z : ℂ) = 1} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hz => h1 (hz ▸ z.2)
      rw [hEq, measure_empty]
  have hae : ∀ᵐ z : spectrum ℂ (outerCayleyCLM p)
      ∂(spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) u),
      (z : ℂ) = -1 := by
    have h0 : ∀ᵐ z : spectrum ℂ (outerCayleyCLM p)
        ∂(spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) u),
        z ∉ outerEnergy p ⁻¹' ({0} : Set ℝ)ᶜ := ae_iff.mpr (by simpa using hmC)
    have h1 : ∀ᵐ z : spectrum ℂ (outerCayleyCLM p)
        ∂(spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) u),
        (z : ℂ) ≠ 1 := ae_iff.mpr (by simpa using hm1)
    filter_upwards [h0, h1] with z hz0 hz1
    have hE0 : outerEnergy p z = 0 := by simpa using hz0
    have hz_eq := cayleyInv_eq_of_norm_one (outerCayley_spectrum_norm p z) hz1
    change (z : ℂ) = ((outerEnergy p z : ℂ) - Complex.I) /
        ((outerEnergy p z : ℂ) + Complex.I) at hz_eq
    rw [hE0] at hz_eq
    simpa [Complex.I_ne_zero] using hz_eq
  have hnorm_Vu : ‖((2 : ℂ)⁻¹ • (1 + outerCayleyCLM p)) u‖ ^ 2 = 0 := by
    have h := norm_borelCalculus_apply_sq (T := outerCayleyCLM p)
      (hT := outerCayley_isStarNormal p) (C := 1)
      (opSymbol (outerSelfAdjoint p)).continuous.measurable zero_le_one
      (opSymbol_outer_bound p) u
    rw [borelCalculus_opSymbol_outer_eq p] at h
    rw [h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with z hz
    simp [opSymbol_apply, hz]
  have hVu : outerCayleyCLM p u = -u := by
    have h0 : ((2 : ℂ)⁻¹ • (1 + outerCayleyCLM p)) u = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_Vu)
    have h2 : (1 + outerCayleyCLM p) u = 0 := by
      have := congrArg (fun v => (2 : ℂ) • v) h0
      simpa [smul_smul] using this
    exact eq_neg_of_add_eq_zero_right (by simpa using h2)
  let r := (outerSelfAdjoint p).res (-1) u
  have hr_coe : (r : hbosonicFock (L2dSpace 4)) = (-Complex.I) • u := by
    rw [res_neg_one_eq_cayley]
    change (2 * Complex.I)⁻¹ • (u - outerCayleyCLM p u) = (-Complex.I) • u
    rw [hVu, sub_neg_eq_add, ← two_smul ℂ u, smul_smul]
    have hinv : (2 * Complex.I)⁻¹ * (2 : ℂ) = -Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hinv]
  have hu_dom : u ∈ (outerSelfAdjoint p).domain := by
    have : u = Complex.I • (r : hbosonicFock (L2dSpace 4)) := by
      rw [hr_coe, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [this]
    exact (outerSelfAdjoint p).domain.smul_mem _ r.2
  have hop_r : (outerSelfAdjoint p).op r = 0 := by
    have hadd := add_cayley_shift (outerSelfAdjoint p) r
    have hsh : (outerSelfAdjoint p).shift (-1) r = u :=
      (outerSelfAdjoint p).shift_res (by norm_num) u
    rw [hsh] at hadd
    change u + outerCayleyCLM p u = (2 : ℂ) • (outerSelfAdjoint p).op r at hadd
    rw [hVu, add_neg_cancel] at hadd
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun v => (2 : ℂ)⁻¹ • v) hadd
    simpa [smul_smul, inv_mul_cancel₀ h2] using this.symm
  have hop_u : (outerSelfAdjoint p).op ⟨u, hu_dom⟩ = 0 := by
    have hur : (⟨u, hu_dom⟩ : (outerSelfAdjoint p).domain) = Complex.I • r :=
      Subtype.ext (by rw [Submodule.coe_smul, hr_coe, smul_smul, mul_neg, Complex.I_mul_I,
        neg_neg, one_smul])
    rw [hur, map_smul, hop_r, smul_zero]
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).outer_esa
    (outerStoneFlow_isSelfAdjointExtension p) (isSelfAdjointExtension_clExt_outer p)
  have hu_cl : u ∈ clDom (momContModel p).outerHam := hdom ▸ hu_dom
  have hu_cl_op : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric ⟨u, hu_cl⟩ = 0 :=
    (hval u hu_dom hu_cl).symm.trans hop_u
  have hu_vacLine : u ∈ vacuumLine := (momCont_clExt_eq_zero_iff p ⟨u, hu_cl⟩).mp hu_cl_op
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_vacLine
  have hc_inner : c = ⟪(Model.vacuum 4 : hbosonicFock (L2dSpace 4)), u⟫_ℂ := by
    rw [← hc, inner_smul_right, inner_vacuum_vacuum, mul_one]
  have hc_eq : c = ⟪(Model.vacuum 4 : hbosonicFock (L2dSpace 4)), x⟫_ℂ := by
    rw [hc_inner]
    change ⟪(Model.vacuum 4 : hbosonicFock (L2dSpace 4)), (outerPvm p).p ({0} : Set ℝ) x⟫_ℂ = _
    rw [← (outerPvm p).symm hmeas0, hvac_fix]
  change u = vacuumProj x
  rw [← hc, hc_eq, vacuumProj_apply]

/-! ## Borel-calculus algebra, Stone flow, resolvents, and unbounded functional calculus -/

section GeneralBorelCalculus

open Filter Topology
open scoped ComplexOrder ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem isStoneFlow_eq_stoneU_gen {T : UnboundedSelfAdjoint H}
    {U : ℝ → H →L[ℂ] H} (hflow : IsStoneFlow T U) (t : ℝ) :
    U t = T.stoneU t :=
  eq_stoneU_of_dense_core T.denseDomain hflow.1 (fun x s => hflow.2.2.2 x.1 x.2 s) t

/-- **Linearity (addition) of the bounded Borel functional calculus.** -/
theorem borelCalculus_add (B : H →L[ℂ] H) (hB : IsStarNormal B)
    {f g : spectrum ℂ B → ℂ}
    (hf : Measurable f) {Cf : ℝ} (hCf : 0 ≤ Cf) (hbf : ∀ z, ‖f z‖ ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hCg : 0 ≤ Cg) (hbg : ∀ z, ‖g z‖ ≤ Cg) :
    borelCalculus B hB (hf.add hg) (Cf + Cg) (add_nonneg hCf hCg)
        (fun z => (norm_add_le (f z) (g z)).trans (add_le_add (hbf z) (hbg z))) =
      borelCalculus B hB hf Cf hCf hbf + borelCalculus B hB hg Cg hCg hbg := by
  let hbSum : ∀ z, ‖f z + g z‖ ≤ Cf + Cg := fun z =>
    (norm_add_le (f z) (g z)).trans (add_le_add (hbf z) (hbg z))
  let A := borelCalculus B hB (hf.add hg) (Cf + Cg) (add_nonneg hCf hCg) hbSum
  let A1 := borelCalculus B hB hf Cf hCf hbf
  let A2 := borelCalculus B hB hg Cg hCg hbg
  have hlin : (A - (A1 + A2) : H →L[ℂ] H) = 0 := by
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.coe_zero]
    refine (inner_map_self_eq_zero ((A - (A1 + A2) : H →L[ℂ] H) : H →ₗ[ℂ] H)).mp fun x => ?_
    have hinner : ⟪x, A x⟫_ℂ = ⟪x, A1 x⟫_ℂ + ⟪x, A2 x⟫_ℂ := by
      have hA : ⟪x, A x⟫_ℂ = ∫ z, (f z + g z) ∂(spectralMeasure B hB x) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB (hf.add hg)
          (Cf + Cg) (add_nonneg hCf hCg) hbSum x]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB (hf.add hg)
          (add_nonneg hCf hCg) hbSum x).symm
      have h1 : ⟪x, A1 x⟫_ℂ = ∫ z, f z ∂(spectralMeasure B hB x) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB hf Cf hCf hbf x]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB hf hCf hbf x).symm
      have h2 : ⟪x, A2 x⟫_ℂ = ∫ z, g z ∂(spectralMeasure B hB x) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB hg Cg hCg hbg x]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB hg hCg hbg x).symm
      have hint1 : Integrable f (spectralMeasure B hB x) :=
        Integrable.of_bound hf.aestronglyMeasurable Cf (Filter.Eventually.of_forall hbf)
      have hint2 : Integrable g (spectralMeasure B hB x) :=
        Integrable.of_bound hg.aestronglyMeasurable Cg (Filter.Eventually.of_forall hbg)
      rw [hA, h1, h2, integral_add hint1 hint2]
    have hconj := congrArg (starRingEnd ℂ) hinner
    rw [map_add, inner_conj_symm, inner_conj_symm, inner_conj_symm] at hconj
    change ⟪A x - (A1 x + A2 x), x⟫_ℂ = 0
    rw [inner_sub_left, inner_add_left, hconj, sub_self]
  exact sub_eq_zero.mp hlin

/-- **Linearity (scalar multiplication) of the bounded Borel functional calculus.** -/
theorem borelCalculus_smul (B : H →L[ℂ] H) (hB : IsStarNormal B) (c : ℂ)
    {f : spectrum ℂ B → ℂ} (hf : Measurable f) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hbf : ∀ z, ‖f z‖ ≤ Cf) :
    borelCalculus B hB (hf.const_mul c) (‖c‖ * Cf) (mul_nonneg (norm_nonneg c) hCf)
        (fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbf z) (norm_nonneg c)) =
      c • borelCalculus B hB hf Cf hCf hbf := by
  let hbSm : ∀ z, ‖c * f z‖ ≤ ‖c‖ * Cf := fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbf z) (norm_nonneg c)
  let A := borelCalculus B hB (hf.const_mul c) (‖c‖ * Cf) (mul_nonneg (norm_nonneg c) hCf) hbSm
  let A1 := c • borelCalculus B hB hf Cf hCf hbf
  have hlin : (A - A1 : H →L[ℂ] H) = 0 := by
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.coe_zero]
    refine (inner_map_self_eq_zero ((A - A1 : H →L[ℂ] H) : H →ₗ[ℂ] H)).mp fun x => ?_
    have hinner : ⟪x, A x⟫_ℂ = ⟪x, c • borelCalculus B hB hf Cf hCf hbf x⟫_ℂ := by
      have hA : ⟪x, A x⟫_ℂ = ∫ z, (c * f z) ∂(spectralMeasure B hB x) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB (hf.const_mul c)
          (‖c‖ * Cf) (mul_nonneg (norm_nonneg c) hCf) hbSm x]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB (hf.const_mul c)
          (mul_nonneg (norm_nonneg c) hCf) hbSm x).symm
      have h1 : ⟪x, borelCalculus B hB hf Cf hCf hbf x⟫_ℂ =
          ∫ z, f z ∂(spectralMeasure B hB x) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB hf Cf hCf hbf x]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB hf hCf hbf x).symm
      rw [inner_smul_right, hA, h1, integral_const_mul]
    have hconj := congrArg (starRingEnd ℂ) hinner
    rw [inner_conj_symm, inner_conj_symm] at hconj
    change ⟪A x - c • borelCalculus B hB hf Cf hCf hbf x, x⟫_ℂ = 0
    rw [inner_sub_left, hconj, sub_self]
  exact sub_eq_zero.mp hlin

/-- **Linearity (subtraction) of the bounded Borel functional calculus.** -/
theorem borelCalculus_sub (B : H →L[ℂ] H) (hB : IsStarNormal B)
    {f g : spectrum ℂ B → ℂ}
    (hf : Measurable f) {Cf : ℝ} (hCf : 0 ≤ Cf) (hbf : ∀ z, ‖f z‖ ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hCg : 0 ≤ Cg) (hbg : ∀ z, ‖g z‖ ≤ Cg) :
    borelCalculus B hB (hf.sub hg) (Cf + Cg) (add_nonneg hCf hCg)
        (fun z => (norm_sub_le (f z) (g z)).trans (add_le_add (hbf z) (hbg z))) =
      borelCalculus B hB hf Cf hCf hbf - borelCalculus B hB hg Cg hCg hbg := by
  let hbNeg : ∀ z, ‖-g z‖ ≤ Cg := fun z => by simpa using hbg z
  let hbMul : ∀ z, ‖(-1 : ℂ) * g z‖ ≤ ‖(-1 : ℂ)‖ * Cg := fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbg z) (norm_nonneg (-1 : ℂ))
  let hbAdd : ∀ z, ‖f z + (-g z)‖ ≤ Cf + Cg := fun z =>
    (norm_add_le (f z) (-g z)).trans (add_le_add (hbf z) (hbNeg z))
  let hbSub : ∀ z, ‖f z - g z‖ ≤ Cf + Cg := fun z =>
    (norm_sub_le (f z) (g z)).trans (add_le_add (hbf z) (hbg z))
  have hneg : borelCalculus B hB hg.neg Cg hCg hbNeg =
      -borelCalculus B hB hg Cg hCg hbg := by
    have hs := borelCalculus_smul B hB (-1 : ℂ) hg hCg hbg
    have heq := (borelCalculus_eq_iff_independent B hB hg.neg Cg hCg hbNeg
      (hg.const_mul (-1)) (‖(-1 : ℂ)‖ * Cg) (mul_nonneg (norm_nonneg _) hCg) hbMul).mpr
      fun _ => Filter.Eventually.of_forall fun z => by simp [neg_mul, one_mul]
    rw [heq, hs]
    simp
  have heq := (borelCalculus_eq_iff_independent B hB (hf.sub hg) (Cf + Cg)
    (add_nonneg hCf hCg) hbSub (hf.add hg.neg) (Cf + Cg) (add_nonneg hCf hCg) hbAdd).mpr fun _ =>
    Filter.Eventually.of_forall fun z => by simp [sub_eq_add_neg]
  rw [heq, borelCalculus_add B hB hf hCf hbf hg.neg hCg hbNeg, hneg, ← sub_eq_add_neg]

/-- `star (cayleyCLM T)` is the inverse Cayley isometry for any unbounded self-adjoint `T`. -/
theorem star_cayleyCLM (T : UnboundedSelfAdjoint H) :
    star (cayleyCLM T) =
      (((cayley T).symm).toContinuousLinearEquiv : H →L[ℂ] H) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪(cayley T).symm x, y⟫_ℂ = ⟪x, cayley T y⟫_ℂ
  rw [← (cayley T).inner_map_map ((cayley T).symm x) y, LinearIsometryEquiv.apply_symm_apply]

/-- The Cayley transform of any unbounded self-adjoint `T` is unitary. -/
theorem cayley_mem_unitary (T : UnboundedSelfAdjoint H) :
    cayleyCLM T ∈ unitary (H →L[ℂ] H) := by
  have hstar := star_cayleyCLM T
  constructor
  · rw [hstar]
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, cayleyCLM_apply] using
      LinearIsometryEquiv.symm_apply_apply (cayley T) x
  · rw [hstar]
    refine ContinuousLinearMap.ext fun x => ?_
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, cayleyCLM_apply] using
      LinearIsometryEquiv.apply_symm_apply (cayley T) x

/-- The spectrum of `cayleyCLM T` lies on the unit circle. -/
theorem cayley_spectrum_norm (T : UnboundedSelfAdjoint H)
    (z : spectrum ℂ (cayleyCLM T)) : ‖(z : ℂ)‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (cayley_mem_unitary T) z.2

/-- `cayleyCLM T - 1` is injective for every unbounded self-adjoint `T`. -/
theorem cayley_sub_one_injective (T : UnboundedSelfAdjoint H) :
    Function.Injective fun x : H => cayleyCLM T x - (1 : ℂ) • x := by
  have hker : ∀ x : H, cayleyCLM T x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx
    have hx' : x - cayleyCLM T x = 0 := by
      have h := sub_eq_zero.mp hx
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : ((T.res (-1) x : T.domain) : H) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley T x = 0 := by simpa only [cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : T.shift (-1) (T.res (-1) x) = x := T.shift_res (by norm_num) x
    have hres' : T.res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  intro x y hxy
  have hdiff : cayleyCLM T (x - y) - (1 : ℂ) • (x - y) = 0 := by
    rw [map_sub, smul_sub, sub_sub_sub_comm,
      show cayleyCLM T x - (1 : ℂ) • x - (cayleyCLM T y - (1 : ℂ) • y) = 0 from
        sub_eq_zero.mpr hxy]
  exact sub_eq_zero.mp (hker (x - y) hdiff)

/-- For every unbounded self-adjoint `T`, the point at infinity `z = 1` carries zero mass. -/
theorem cayley_spectralMeasure_singleton_one_eq_zero (T : UnboundedSelfAdjoint H) (ξ : H) :
    spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) ξ
      {z : spectrum ℂ (cayleyCLM T) | (z : ℂ) = 1} = 0 := by
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (cayleyCLM T)
  · exact spectralMeasure_singleton_eq_zero_of_injective (cayleyCLM T)
      (isStarNormal_cayleyCLM T) ξ h1 (cayley_sub_one_injective T)
  · have hEq : {z : spectrum ℂ (cayleyCLM T) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hz => h1 (hz ▸ z.2)
    rw [hEq, measure_empty]

/-- Independence of the symbol value at `z = 1` for general `T : UnboundedSelfAdjoint H`. -/
theorem cayley_borelCalculus_indep_at_one (T : UnboundedSelfAdjoint H)
    {f g : spectrum ℂ (cayleyCLM T) → ℂ}
    (hf : Measurable f) (Cf : ℝ) (hCf : 0 ≤ Cf) (hbf : ∀ z, ‖f z‖ ≤ Cf)
    (hg : Measurable g) (Cg : ℝ) (hCg : 0 ≤ Cg) (hbg : ∀ z, ‖g z‖ ≤ Cg)
    (hfg : ∀ z : spectrum ℂ (cayleyCLM T), (z : ℂ) ≠ 1 → f z = g z) :
    borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) hf Cf hCf hbf =
      borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) hg Cg hCg hbg := by
  rw [borelCalculus_eq_iff_independent]
  intro ξ
  have hnull := cayley_spectralMeasure_singleton_one_eq_zero T ξ
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  exact hfg z hz

/-- The real energy coordinate on the Cayley spectrum of any unbounded self-adjoint `T`. -/
def energyOfCayley (T : UnboundedSelfAdjoint H) (z : spectrum ℂ (cayleyCLM T)) : ℝ :=
  (cayleyInv (z : ℂ)).re

theorem measurable_energyOfCayley (T : UnboundedSelfAdjoint H) :
    Measurable (energyOfCayley T) := by
  unfold energyOfCayley cayleyInv
  measurability

theorem energyOfCayley_coe (T : UnboundedSelfAdjoint H)
    {z : spectrum ℂ (cayleyCLM T)} (hz : (z : ℂ) ≠ 1) :
    ((energyOfCayley T z : ℝ) : ℂ) = cayleyInv (z : ℂ) :=
  Complex.ext (by simp [energyOfCayley])
    (by
      rw [Complex.ofReal_im]
      exact (cayleyInv_im_eq_zero (cayley_spectrum_norm T z) hz).symm)

theorem energyOfCayley_add_I_inv {T : UnboundedSelfAdjoint H}
    {z : spectrum ℂ (cayleyCLM T)} (hz : (z : ℂ) ≠ 1) :
    ((energyOfCayley T z : ℂ) + Complex.I)⁻¹ = (1 - (z : ℂ)) / (2 * Complex.I) := by
  rw [energyOfCayley_coe T hz]
  have h1z : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  unfold cayleyInv
  field_simp [h1z, h2I]
  ring

theorem energyOfCayley_sub_I_inv {T : UnboundedSelfAdjoint H}
    {z : spectrum ℂ (cayleyCLM T)} (hz : (z : ℂ) ≠ 1) :
    ((energyOfCayley T z : ℂ) - Complex.I)⁻¹ =
      (2 * Complex.I)⁻¹ * ((starRingEnd ℂ) (z : ℂ) - 1) := by
  rw [energyOfCayley_coe T hz]
  have h1z : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hz0 : (z : ℂ) ≠ 0 := by
    intro h0
    have hnorm := cayley_spectrum_norm T z
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hconj : (starRingEnd ℂ) (z : ℂ) = (z : ℂ)⁻¹ := by
    have h : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
      have h2 : (Complex.normSq (z : ℂ) : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, cayley_spectrum_norm T z]
        norm_num
      exact (Complex.mul_conj (z : ℂ)).trans h2
    exact (inv_eq_of_mul_eq_one_right h).symm
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  rw [hconj]
  unfold cayleyInv
  field_simp [h1z, hz0, h2I]
  ring

theorem norm_energyOfCayley_add_I_inv_le (T : UnboundedSelfAdjoint H)
    (z : spectrum ℂ (cayleyCLM T)) :
    ‖((energyOfCayley T z : ℂ) + Complex.I)⁻¹‖ ≤ 1 := by
  have h : 1 ≤ ‖(energyOfCayley T z : ℂ) + Complex.I‖ := by
    have him : |(1 : ℝ)| ≤ ‖(energyOfCayley T z : ℂ) + Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((energyOfCayley T z : ℂ) + Complex.I)
    simpa using him
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

theorem norm_energyOfCayley_sub_I_inv_le (T : UnboundedSelfAdjoint H)
    (z : spectrum ℂ (cayleyCLM T)) :
    ‖((energyOfCayley T z : ℂ) - Complex.I)⁻¹‖ ≤ 1 := by
  have h : 1 ≤ ‖(energyOfCayley T z : ℂ) - Complex.I‖ := by
    have him : |(-1 : ℝ)| ≤ ‖(energyOfCayley T z : ℂ) - Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((energyOfCayley T z : ℂ) - Complex.I)
    simpa using him
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

/-- **Borel-calculus identification of the resolvent `(T + i)⁻¹`**. -/
theorem borelCalculus_inv_energy_add_I (T : UnboundedSelfAdjoint H) :
    borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley T)).add measurable_const).inv)
        1 zero_le_one (norm_energyOfCayley_add_I_inv_le T) = T.resCLM (-1) := by
  have heq := cayley_borelCalculus_indep_at_one T
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_energyOfCayley T)).add measurable_const).inv)
    1 zero_le_one (norm_energyOfCayley_add_I_inv_le T)
    (resSymbol T).continuous.measurable ‖resSymbol T‖ (norm_nonneg _)
    (fun z => (resSymbol T).norm_coe_le_norm z)
    (fun z hz => by
      rw [resSymbol_apply]
      exact energyOfCayley_add_I_inv hz)
  rw [heq, borelCalculus_cfc]
  ext x
  exact cfcHom_resSymbol T x

/-- **Borel-calculus identification of the resolvent `(T - i)⁻¹`**. -/
theorem borelCalculus_inv_energy_sub_I (T : UnboundedSelfAdjoint H) :
    borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley T)).sub measurable_const).inv)
        1 zero_le_one (norm_energyOfCayley_sub_I_inv_le T) = T.resCLM 1 := by
  have hstar_bd : ∀ z : spectrum ℂ (cayleyCLM T), ‖(starRingEnd ℂ) (z : ℂ)‖ ≤ 1 := fun z => by
    rw [Complex.norm_conj, cayley_spectrum_norm T z]
  have h1_bd : ∀ z : spectrum ℂ (cayleyCLM T), ‖(1 : ℂ)‖ ≤ 1 := fun _ => by simp
  have hdiff_bd : ∀ z : spectrum ℂ (cayleyCLM T),
      ‖(starRingEnd ℂ) (z : ℂ) - 1‖ ≤ 1 + 1 := fun z =>
    (norm_sub_le _ _).trans (add_le_add (hstar_bd z) (h1_bd z))
  have hm_z : Measurable fun z : spectrum ℂ (cayleyCLM T) => (z : ℂ) :=
    continuous_subtype_val.measurable
  have hm_conj : Measurable fun z : spectrum ℂ (cayleyCLM T) => (starRingEnd ℂ) (z : ℂ) :=
    Complex.continuous_conj.measurable.comp hm_z
  let c2I := (2 * Complex.I)⁻¹
  have hfull_bd : ∀ z : spectrum ℂ (cayleyCLM T),
      ‖c2I * ((starRingEnd ℂ) (z : ℂ) - 1)‖ ≤ ‖c2I‖ * (1 + 1) := fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdiff_bd z) (norm_nonneg c2I)
  have heq := cayley_borelCalculus_indep_at_one T
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_energyOfCayley T)).sub measurable_const).inv)
    1 zero_le_one (norm_energyOfCayley_sub_I_inv_le T)
    ((hm_conj.sub measurable_const).const_mul c2I) (‖c2I‖ * (1 + 1))
    (mul_nonneg (norm_nonneg c2I) (by norm_num)) hfull_bd
    (fun z hz => energyOfCayley_sub_I_inv hz)
  rw [heq, borelCalculus_smul _ _ c2I (hm_conj.sub measurable_const) (by norm_num) hdiff_bd,
    borelCalculus_sub _ _ hm_conj zero_le_one hstar_bd measurable_const zero_le_one h1_bd,
    borelCalculus_one]
  have hcoord : borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) hm_conj 1 zero_le_one
      hstar_bd = star (cayleyCLM T) := by
    have hz_bd : ∀ z : spectrum ℂ (cayleyCLM T), ‖(z : ℂ)‖ ≤ 1 := fun z =>
      (cayley_spectrum_norm T z).le
    have hid := (borelCalculus_eq_iff_independent (cayleyCLM T) (isStarNormal_cayleyCLM T)
      hm_z 1 zero_le_one hz_bd (coordFn (cayleyCLM T)).continuous.measurable
      ‖coordFn (cayleyCLM T)‖ (norm_nonneg _)
      (fun z => (coordFn (cayleyCLM T)).norm_coe_le_norm z)).mpr fun _ =>
        Filter.Eventually.of_forall fun _ => rfl
    have hconj := borelCalculus_conj_adjoint (cayleyCLM T) (isStarNormal_cayleyCLM T)
      hm_z zero_le_one hz_bd hstar_bd
    have hcoord' := borelCalculus_coordFn (cayleyCLM T) (isStarNormal_cayleyCLM T)
    rw [← hid] at hcoord'
    rw [hconj, hcoord', ContinuousLinearMap.star_eq_adjoint]
  rw [hcoord, star_cayleyCLM]
  ext y
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, UnboundedSelfAdjoint.resCLM_apply]
  exact (res_one_eq_cayley T y).symm

/-- Inner resolvent identification via the Borel calculus of `innerCayleyCLM`. -/
theorem innerBorelCalculus_res_neg_one_eq (p : Parameters) :
    borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley (innerSelfAdjoint p))).add measurable_const).inv)
        1 zero_le_one (norm_energyOfCayley_add_I_inv_le (innerSelfAdjoint p)) =
      (innerSelfAdjoint p).resCLM (-1) :=
  borelCalculus_inv_energy_add_I (innerSelfAdjoint p)

/-- Outer resolvent identification via the Borel calculus of `outerCayleyCLM`. -/
theorem outerBorelCalculus_res_neg_one_eq (p : Parameters) :
    borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p)
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley (outerSelfAdjoint p))).add measurable_const).inv)
        1 zero_le_one (norm_energyOfCayley_add_I_inv_le (outerSelfAdjoint p)) =
      (outerSelfAdjoint p).resCLM (-1) :=
  borelCalculus_inv_energy_add_I (outerSelfAdjoint p)

private theorem measurable_exp_energy (T : UnboundedSelfAdjoint H) (t : ℝ) :
    Measurable fun z : spectrum ℂ (cayleyCLM T) =>
      Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ)) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_energyOfCayley T)))

private theorem norm_exp_energy_le (T : UnboundedSelfAdjoint H) (t : ℝ)
    (z : spectrum ℂ (cayleyCLM T)) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ))‖ ≤ 1 := by
  have heq : -Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ) =
      ((-(t * energyOfCayley T z) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_I_mul_sub_one_sub_I_mul_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  let g : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ)) - 1
  have hFTC1 : ∀ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) - 1 =
      ∫ s in (0 : ℝ)..u, Complex.I * Complex.exp (Complex.I * (s : ℂ)) := fun u => by
    have hderiv : ∀ s ∈ Set.uIcc 0 u,
        HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s _ => by
      have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    have hint : IntervalIntegrable (fun s => Complex.I * Complex.exp (Complex.I * (s : ℂ)))
        volume 0 u :=
      (Continuous.intervalIntegrable (by fun_prop) 0 u)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using hftc.symm
  have hg_le : ∀ s : ℝ, ‖g s‖ ≤ |s| := fun s => by
    change ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ ≤ |s|
    rw [hFTC1 s]
    calc ‖∫ r in (0 : ℝ)..s, Complex.I * Complex.exp (Complex.I * (r : ℂ))‖
        ≤ 1 * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => by
          rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      _ = |s| := by simp
  have hFTC2 : Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) =
      ∫ s in (0 : ℝ)..θ, Complex.I * g s := by
    have hderiv : ∀ s ∈ Set.uIcc 0 θ,
        HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) - 1 - Complex.I * (r : ℂ))
          (Complex.I * g s) s := fun s _ => by
      have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      have h2 := (h1.cexp.sub_const 1).sub h1
      convert h2 using 1
      simp only [g]
      ring
    have hint : IntervalIntegrable (fun s => Complex.I * g s) volume 0 θ :=
      (Continuous.intervalIntegrable (by fun_prop) 0 θ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using hftc.symm
  rw [hFTC2]
  calc ‖∫ s in (0 : ℝ)..θ, Complex.I * g s‖
      ≤ |θ| * |θ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hs' : |s| ≤ |θ| := by
          rcases Set.mem_uIoc.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            exact abs_le.mpr ⟨by linarith [abs_nonneg θ, le_abs_self θ, neg_abs_le θ],
              by linarith [abs_nonneg θ, le_abs_self θ, neg_abs_le θ]⟩
        exact (hg_le s).trans hs'
    _ = θ ^ 2 := by simp [← sq]

private def chiCutoff (T : UnboundedSelfAdjoint H) (N : ℕ) (z : spectrum ℂ (cayleyCLM T)) : ℂ :=
  if (z : ℂ) ≠ 1 ∧ |energyOfCayley T z| ≤ (N : ℝ) then 1 else 0

private theorem measurable_chiCutoff (T : UnboundedSelfAdjoint H) (N : ℕ) :
    Measurable (chiCutoff T N) := by
  have h1 : MeasurableSet {z : spectrum ℂ (cayleyCLM T) | (z : ℂ) ≠ 1} :=
    ((measurableSet_singleton (1 : ℂ)).preimage continuous_subtype_val.measurable).compl
  have hm : MeasurableSet
      {z : spectrum ℂ (cayleyCLM T) | (z : ℂ) ≠ 1 ∧ |energyOfCayley T z| ≤ (N : ℝ)} :=
    h1.inter
      (measurableSet_le ((continuous_abs.measurable).comp (measurable_energyOfCayley T))
        measurable_const)
  exact Measurable.ite hm measurable_const measurable_const

private theorem norm_chiCutoff_le (T : UnboundedSelfAdjoint H) (N : ℕ)
    (z : spectrum ℂ (cayleyCLM T)) : ‖chiCutoff T N z‖ ≤ 1 := by
  unfold chiCutoff
  split_ifs <;> simp

set_option maxHeartbeats 800000 in
-- reason: Borel functional calculus exponential identity uses extra beats.
/-- **Stone flow as the bounded Borel functional calculus of `t ↦ exp (-i t E)`.** -/
theorem borelCalculus_exp_eq_stoneU (T : UnboundedSelfAdjoint H) (t : ℝ) :
    borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
        (measurable_exp_energy T t) 1 zero_le_one (norm_exp_energy_le T t) = T.stoneU t := by
  let V := cayleyCLM T
  let hV := isStarNormal_cayleyCLM T
  let expSym : ℝ → spectrum ℂ V → ℂ :=
    fun s z => Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ))
  let U : ℝ → H →L[ℂ] H := fun s =>
    borelCalculus V hV (measurable_exp_energy T s) 1 zero_le_one (norm_exp_energy_le T s)
  let P_cut : ℕ → H →L[ℂ] H := fun N =>
    borelCalculus V hV (measurable_chiCutoff T N) 1 zero_le_one (norm_chiCutoff_le T N)
  let D_bdd : Submodule ℂ H := ⨆ N : ℕ, LinearMap.range (P_cut N).toLinearMap
  have hP_mono : Monotone fun N : ℕ => LinearMap.range (P_cut N).toLinearMap := by
    intro m n hmn v hv
    rcases hv with ⟨w, rfl⟩
    refine ⟨P_cut m w, ?_⟩
    change P_cut n (P_cut m w) = P_cut m w
    have hmul_bd : ∀ z, ‖chiCutoff T n z * chiCutoff T m z‖ ≤ 1 * 1 := fun z => by
      rw [norm_mul]
      exact mul_le_mul (norm_chiCutoff_le T n z) (norm_chiCutoff_le T m z)
        (norm_nonneg _) zero_le_one
    rw [← borelCalculus_mul V hV (measurable_chiCutoff T n) (norm_chiCutoff_le T n) zero_le_one
      (measurable_chiCutoff T m) (norm_chiCutoff_le T m) zero_le_one hmul_bd]
    have heq := (borelCalculus_eq_iff_independent V hV
      ((measurable_chiCutoff T n).mul (measurable_chiCutoff T m)) (1 * 1)
      (mul_nonneg zero_le_one zero_le_one) hmul_bd
      (measurable_chiCutoff T m) 1 zero_le_one (norm_chiCutoff_le T m)).mpr fun _ =>
        Filter.Eventually.of_forall fun z => by
          simp only [chiCutoff]
          by_cases hzm : (z : ℂ) ≠ 1 ∧ |energyOfCayley T z| ≤ (m : ℝ)
          · have hzn : (z : ℂ) ≠ 1 ∧ |energyOfCayley T z| ≤ (n : ℝ) :=
              ⟨hzm.1, hzm.2.trans (Nat.cast_le.mpr hmn)⟩
            simp [hzm, hzn]
          · simp [hzm]
    exact congrArg (fun A : H →L[ℂ] H => A w) heq
  have hD_dense : Dense (D_bdd : Set H) := by
    rw [Metric.dense_iff]
    intro x ε hε
    have hdiff_tendsto : Tendsto (fun N : ℕ => ‖x - P_cut N x‖ ^ 2) atTop (𝓝 0) := by
      have h1_bd : ∀ _z : spectrum ℂ V, ‖(1 : ℂ)‖ ≤ 1 := fun _ => by simp
      have hdiff_bd : ∀ N : ℕ, ∀ z : spectrum ℂ V, ‖(1 : ℂ) - chiCutoff T N z‖ ≤ 1 + 1 :=
        fun N z => (norm_sub_le (1 : ℂ) (chiCutoff T N z)).trans
          (add_le_add (h1_bd z) (norm_chiCutoff_le T N z))
      have hm1 : Measurable (fun _ : spectrum ℂ V => (1 : ℂ)) := measurable_const
      have hsub_eq : ∀ N : ℕ, x - P_cut N x =
          borelCalculus V hV (hm1.sub (measurable_chiCutoff T N)) (1 + 1)
            (by norm_num) (hdiff_bd N) x := fun N => by
        have hb := borelCalculus_sub V hV hm1 zero_le_one h1_bd
          (measurable_chiCutoff T N) zero_le_one (norm_chiCutoff_le T N)
        rw [borelCalculus_one] at hb
        have hx1 := congrArg (fun A : H →L[ℂ] H => A x) hb
        simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] using hx1.symm
      have hint_eq : ∀ N : ℕ, ‖x - P_cut N x‖ ^ 2 =
          ∫ z, ‖(1 : ℂ) - chiCutoff T N z‖ ^ 2 ∂(spectralMeasure V hV x) := fun N => by
        rw [hsub_eq N]
        exact norm_borelCalculus_apply_sq V hV (hm1.sub (measurable_chiCutoff T N))
          (by norm_num) (hdiff_bd N) x
      simp_rw [hint_eq]
      have hlim :=
        tendsto_integral_of_dominated_convergence (f := fun _ : spectrum ℂ V => (0 : ℝ))
          (fun _ => (4 : ℝ))
          (fun N => (((hm1.sub (measurable_chiCutoff T N)).norm.pow_const 2).aestronglyMeasurable))
          (integrable_const (μ := spectralMeasure V hV x) (4 : ℝ))
          (fun N => Filter.Eventually.of_forall fun z => by
            have h1 : ‖(1 : ℂ) - chiCutoff T N z‖ ≤ 2 := (hdiff_bd N z).trans (by norm_num)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [norm_nonneg ((1 : ℂ) - chiCutoff T N z)]) ?_
      simpa only [integral_zero] using hlim
      have hnull := cayley_spectralMeasure_singleton_one_eq_zero T x
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
      obtain ⟨N0, hN0⟩ := exists_nat_ge |energyOfCayley T z|
      refine tendsto_atTop_of_eventually_const (i₀ := N0) fun N hN => ?_
      have hleN : |energyOfCayley T z| ≤ (N : ℝ) := hN0.trans (Nat.cast_le.mpr hN)
      have hz1 : (z : ℂ) ≠ 1 := hz
      simp [chiCutoff, hz1, hleN]
    have hnorm_tendsto : Tendsto (fun N : ℕ => ‖x - P_cut N x‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdiff_tendsto
      simp only [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_tendsto) ε hε
    have hxPN : P_cut N x ∈ (D_bdd : Set H) := by
      refine Submodule.mem_iSup_of_mem N ?_
      exact ⟨x, rfl⟩
    refine ⟨P_cut N x, ?_, hxPN⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    simpa using hN N le_rfl
  have hU0 : U 0 = 1 := by
    have heq := (borelCalculus_eq_iff_independent V hV (measurable_exp_energy T 0) 1 zero_le_one
      (norm_exp_energy_le T 0) measurable_const 1 zero_le_one (fun _ => by rw [norm_one])).mpr
        fun _ => Filter.Eventually.of_forall fun z => by
          change Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (energyOfCayley T z : ℂ)) = 1
          simp
    rw [show U 0 = borelCalculus V hV (measurable_exp_energy T 0) 1 zero_le_one
      (norm_exp_energy_le T 0) from rfl, heq, borelCalculus_one]
  refine eq_stoneU_of_dense_core hD_dense hU0 (fun x s => ?_) t
  have hx_range : ∃ N : ℕ, (x : H) ∈ LinearMap.range (P_cut N).toLinearMap := by
    have hmem : (x : H) ∈ ⨆ N : ℕ, LinearMap.range (P_cut N).toLinearMap := x.2
    rw [Submodule.mem_iSup_of_directed _ hP_mono.directed_le] at hmem
    exact hmem
  obtain ⟨N, y0, hy0⟩ := hx_range
  have hxP : P_cut N (x : H) = (x : H) := by
    have hmul_bd : ∀ z, ‖chiCutoff T N z * chiCutoff T N z‖ ≤ 1 * 1 := fun z => by
      rw [norm_mul]
      exact mul_le_mul (norm_chiCutoff_le T N z) (norm_chiCutoff_le T N z)
        (norm_nonneg _) zero_le_one
    have h1 := borelCalculus_mul V hV (measurable_chiCutoff T N) (norm_chiCutoff_le T N) zero_le_one
      (measurable_chiCutoff T N) (norm_chiCutoff_le T N) zero_le_one hmul_bd y0
    have h2 : (fun z => chiCutoff T N z * chiCutoff T N z) = chiCutoff T N := by
      funext z
      unfold chiCutoff
      split_ifs <;> simp
    have h3 := (borelCalculus_eq_iff_independent V hV
      ((measurable_chiCutoff T N).mul (measurable_chiCutoff T N)) (1 * 1)
      (mul_nonneg zero_le_one zero_le_one) hmul_bd
      (measurable_chiCutoff T N) 1 zero_le_one (norm_chiCutoff_le T N)).mpr fun _ =>
        Filter.Eventually.of_forall fun z => congrFun h2 z
    rw [← hy0]
    change P_cut N (P_cut N y0) = P_cut N y0
    rw [← h1]
    exact congrArg (fun A : H →L[ℂ] H => A y0) h3
  let E_trunc : spectrum ℂ V → ℂ := fun z => (energyOfCayley T z : ℂ) * chiCutoff T N z
  have hm_E : Measurable E_trunc :=
    (Complex.continuous_ofReal.measurable.comp (measurable_energyOfCayley T)).mul
      (measurable_chiCutoff T N)
  have hb_E : ∀ z, ‖E_trunc z‖ ≤ (N : ℝ) := fun z => by
    simp only [E_trunc, chiCutoff]
    split_ifs with h
    · simpa [Complex.norm_real] using h.2
    · simp
  let sym_trunc : ℝ → spectrum ℂ V → ℂ := fun r z => chiCutoff T N z * expSym r z
  have hm_sym : ∀ r, Measurable (sym_trunc r) := fun r =>
    (measurable_chiCutoff T N).mul (measurable_exp_energy T r)
  have hb_sym : ∀ r z, ‖sym_trunc r z‖ ≤ 1 := fun r z => by
    rw [norm_mul]
    have h1 := norm_chiCutoff_le T N z
    have h2 := norm_exp_energy_le T r z
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    linarith
  have hU_eq : ∀ r : ℝ, U r (x : H) =
      borelCalculus V hV (hm_sym r) 1 zero_le_one (hb_sym r) (x : H) := fun r => by
    conv_lhs => rw [← hxP]
    change U r (P_cut N (x : H)) = _
    have hmul_bd : ∀ z, ‖expSym r z * chiCutoff T N z‖ ≤ 1 * 1 := fun z => by
      rw [norm_mul]
      exact mul_le_mul (norm_exp_energy_le T r z) (norm_chiCutoff_le T N z)
        (norm_nonneg _) zero_le_one
    rw [← borelCalculus_mul V hV (measurable_exp_energy T r) (norm_exp_energy_le T r) zero_le_one
      (measurable_chiCutoff T N) (norm_chiCutoff_le T N) zero_le_one hmul_bd]
    have heq := (borelCalculus_eq_iff_independent V hV
      ((measurable_exp_energy T r).mul (measurable_chiCutoff T N)) (1 * 1)
      (mul_nonneg zero_le_one zero_le_one) hmul_bd
      (hm_sym r) 1 zero_le_one (hb_sym r)).mpr fun _ =>
        Filter.Eventually.of_forall fun z => mul_comm (expSym r z) (chiCutoff T N z)
    exact congrArg (fun A : H →L[ℂ] H => A (x : H)) heq
  let q_sym : spectrum ℂ V → ℂ := fun z =>
    ((energyOfCayley T z : ℂ) + Complex.I) * sym_trunc s z
  have hm_q : Measurable q_sym :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_energyOfCayley T)).add measurable_const).mul (hm_sym s)
  have hb_q : ∀ z, ‖q_sym z‖ ≤ (N : ℝ) + 1 := fun z => by
    simp only [q_sym, sym_trunc, chiCutoff]
    split_ifs with h
    · rw [norm_mul, norm_mul, norm_one, one_mul]
      calc ‖(energyOfCayley T z : ℂ) + Complex.I‖ * ‖expSym s z‖
          ≤ (‖(energyOfCayley T z : ℂ)‖ + ‖Complex.I‖) * 1 := by
            refine mul_le_mul ?_ (norm_exp_energy_le T s z) (norm_nonneg _) (by positivity)
            exact norm_add_le _ _
        _ ≤ ((N : ℝ) + 1) * 1 := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le_one
            have hE : ‖(energyOfCayley T z : ℂ)‖ ≤ (N : ℝ) := by
              simpa [Complex.norm_real] using h.2
            have hI : ‖Complex.I‖ = 1 := Complex.norm_I
            linarith
        _ = (N : ℝ) + 1 := mul_one _
    · simp only [zero_mul, mul_zero, norm_zero]
      positivity
  let invSym := fun z : spectrum ℂ V => ((energyOfCayley T z : ℂ) + Complex.I)⁻¹
  have hm_inv : Measurable invSym :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_energyOfCayley T)).add measurable_const).inv
  have hmul_sym : ∀ z : spectrum ℂ V, invSym z * q_sym z = sym_trunc s z := fun z => by
    have hne : (energyOfCayley T z : ℂ) + Complex.I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    simp only [q_sym, invSym, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hU_res : U s (x : H) =
      T.resCLM (-1) (borelCalculus V hV hm_q ((N : ℝ) + 1) (by positivity) hb_q (x : H)) := by
    rw [hU_eq s, ← borelCalculus_inv_energy_add_I T]
    change borelCalculus V hV (hm_sym s) 1 zero_le_one (hb_sym s) (x : H) =
      borelCalculus V hV hm_inv 1 zero_le_one (norm_energyOfCayley_add_I_inv_le T)
        (borelCalculus V hV hm_q ((N : ℝ) + 1) (by positivity) hb_q (x : H))
    have hmul_bd : ∀ z, ‖invSym z * q_sym z‖ ≤ 1 * ((N : ℝ) + 1) := fun z => by
      rw [norm_mul]
      exact mul_le_mul (norm_energyOfCayley_add_I_inv_le T z) (hb_q z)
        (norm_nonneg _) zero_le_one
    rw [← borelCalculus_mul V hV hm_inv (norm_energyOfCayley_add_I_inv_le T) zero_le_one
      hm_q hb_q (by positivity) hmul_bd]
    have heq := (borelCalculus_eq_iff_independent V hV (hm_sym s) 1 zero_le_one (hb_sym s)
      (hm_inv.mul hm_q) (1 * ((N : ℝ) + 1)) (by positivity) hmul_bd).mpr fun _ =>
        Filter.Eventually.of_forall fun z => (hmul_sym z).symm
    exact congrArg (fun A : H →L[ℂ] H => A (x : H)) heq
  have hUs_dom : U s (x : H) ∈ T.domain := by
    rw [hU_res]
    exact T.resCLM_mem (-1) _
  refine ⟨hUs_dom, ?_⟩
  let w0 : H := borelCalculus V hV hm_q ((N : ℝ) + 1) (by positivity) hb_q (x : H)
  have hE_exp_bd : ∀ z, ‖E_trunc z * expSym s z‖ ≤ (N : ℝ) := fun z => by
    rw [norm_mul]
    have h1 := hb_E z
    have h2 := norm_exp_energy_le T s z
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
    linarith
  have hop_eq : T.op ⟨U s (x : H), hUs_dom⟩ =
      borelCalculus V hV (hm_E.mul (measurable_exp_energy T s)) (N : ℝ) (Nat.cast_nonneg N)
        hE_exp_bd (x : H) := by
    have hsub : (⟨U s (x : H), hUs_dom⟩ : T.domain) = T.res (-1) w0 := Subtype.ext hU_res
    rw [hsub]
    have hres_eq : (T.res (-1) w0 : H) = U s (x : H) := hU_res.symm
    have hres1 := T.op_res (l := -1) (by norm_num) w0
    have hop_id : T.op (T.res (-1) w0) = w0 - Complex.I • U s (x : H) := by
      convert hres1 using 1
      rw [← hres_eq]
      simp [Complex.ofReal_neg, neg_smul]
      module
    rw [hop_id, hU_eq s]
    let hbI : ∀ z, ‖Complex.I * sym_trunc s z‖ ≤ ‖Complex.I‖ * 1 := fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb_sym s z) (norm_nonneg _)
    have hsm : Complex.I •
        borelCalculus V hV (hm_sym s) 1 zero_le_one (hb_sym s) =
        borelCalculus V hV ((hm_sym s).const_mul Complex.I) (‖Complex.I‖ * 1)
          (mul_nonneg (norm_nonneg _) zero_le_one) hbI :=
      (borelCalculus_smul V hV Complex.I (hm_sym s) zero_le_one (hb_sym s)).symm
    have hsub_op := borelCalculus_sub V hV hm_q (by positivity) hb_q
      ((hm_sym s).const_mul Complex.I) (mul_nonneg (norm_nonneg _) zero_le_one) hbI
    have hsub_apply := congrArg (fun A : H →L[ℂ] H => A (x : H)) hsub_op
    simp only [ContinuousLinearMap.sub_apply] at hsub_apply
    rw [← ContinuousLinearMap.smul_apply, hsm]
    rw [← hsub_apply]
    have hdiff_bd : ∀ z, ‖q_sym z - Complex.I * sym_trunc s z‖ ≤
        ((N : ℝ) + 1) + ‖Complex.I‖ * 1 := fun z =>
      (norm_sub_le _ _).trans (add_le_add (hb_q z) (hbI z))
    have heq := (borelCalculus_eq_iff_independent V hV
      (hm_q.sub ((hm_sym s).const_mul Complex.I)) (((N : ℝ) + 1) + ‖Complex.I‖ * 1)
      (by positivity) hdiff_bd (hm_E.mul (measurable_exp_energy T s)) (N : ℝ)
      (Nat.cast_nonneg N) hE_exp_bd).mpr fun _ => Filter.Eventually.of_forall fun z => by
        simp only [q_sym, E_trunc, sym_trunc]
        ring
    exact congrArg (fun A : H →L[ℂ] H => A (x : H)) heq
  rw [hasDerivAt_iff_tendsto_slope]
  have hnorm_tendsto :
      Tendsto (fun r : ℝ =>
        ‖slope (fun u => U u (x : H)) s r - (-Complex.I) • T.op ⟨U s (x : H), hUs_dom⟩‖)
        (𝓝[≠] s) (𝓝 0) := by
    have hbound : ∀ r : ℝ, r ≠ s →
        ‖slope (fun u => U u (x : H)) s r - (-Complex.I) • T.op ⟨U s (x : H), hUs_dom⟩‖ ≤
          ((N : ℝ) ^ 2 * ‖x‖) * |r - s| := fun r hrs => by
      let h : ℝ := r - s
      have hh : h ≠ 0 := sub_ne_zero.mpr hrs
      have hr : r = s + h := by ring
      rw [slope_def_module, hr]
      have hsub_u : U (s + h) (x : H) - U s (x : H) =
          borelCalculus V hV ((hm_sym (s + h)).sub (hm_sym s)) (1 + 1) (by norm_num)
            (fun z => (norm_sub_le _ _).trans (add_le_add (hb_sym (s + h) z) (hb_sym s z)))
            (x : H) := by
        rw [hU_eq (s + h), hU_eq s]
        have hb := borelCalculus_sub V hV (hm_sym (s + h)) zero_le_one (hb_sym (s + h))
          (hm_sym s) zero_le_one (hb_sym s)
        exact (congrArg (fun A : H →L[ℂ] H => A (x : H)) hb).symm
      have hderiv_op : (-Complex.I) • T.op ⟨U s (x : H), hUs_dom⟩ =
          borelCalculus V hV ((hm_E.mul (measurable_exp_energy T s)).const_mul (-Complex.I))
            (‖-Complex.I‖ * (N : ℝ)) (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N))
            (fun z => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hE_exp_bd z) (norm_nonneg _)) (x : H) := by
        rw [hop_eq]
        exact (congrArg (fun A : H →L[ℂ] H => A (x : H))
          (borelCalculus_smul V hV (-Complex.I) (hm_E.mul (measurable_exp_energy T s))
            (Nat.cast_nonneg N) hE_exp_bd)).symm
      have hsym_sub_bd : ∀ z, ‖sym_trunc (s + h) z - sym_trunc s z‖ ≤ 1 + 1 := fun z =>
        (norm_sub_le _ _).trans (add_le_add (hb_sym (s + h) z) (hb_sym s z))
      have hsm_h : ((h⁻¹ : ℝ) •
          borelCalculus V hV ((hm_sym (s + h)).sub (hm_sym s)) (1 + 1) (by norm_num)
            hsym_sub_bd (x : H)) =
          borelCalculus V hV (((hm_sym (s + h)).sub (hm_sym s)).const_mul (h⁻¹ : ℂ))
            (‖(h⁻¹ : ℂ)‖ * (1 + 1)) (mul_nonneg (norm_nonneg _) (by norm_num))
            (fun z => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hsym_sub_bd z) (norm_nonneg _)) (x : H) := by
        rw [show ((h⁻¹ : ℝ) •
            borelCalculus V hV ((hm_sym (s + h)).sub (hm_sym s)) (1 + 1) (by norm_num)
              hsym_sub_bd (x : H)) =
            ((h⁻¹ : ℂ) •
              borelCalculus V hV ((hm_sym (s + h)).sub (hm_sym s)) (1 + 1) (by norm_num)
                hsym_sub_bd) (x : H) from by rw [ContinuousLinearMap.smul_apply]; norm_cast,
          ← borelCalculus_smul V hV (h⁻¹ : ℂ) ((hm_sym (s + h)).sub (hm_sym s)) (by norm_num)
            hsym_sub_bd]
      rw [show (s + h) - s = h by ring, hsub_u, hderiv_op, hsm_h]
      let errSym : spectrum ℂ V → ℂ := fun z =>
        (h⁻¹ : ℂ) * (sym_trunc (s + h) z - sym_trunc s z) -
          (-Complex.I) * (E_trunc z * expSym s z)
      have herr_bd : ∀ z, ‖errSym z‖ ≤ (N : ℝ) ^ 2 * |h| := fun z => by
        simp only [errSym, sym_trunc, E_trunc, expSym]
        by_cases hcut : (z : ℂ) ≠ 1 ∧ |energyOfCayley T z| ≤ (N : ℝ)
        · have hchi : chiCutoff T N z = 1 := if_pos hcut
          have hexp_fac :
              Complex.exp (-Complex.I * ((s + h : ℝ) : ℂ) * (energyOfCayley T z : ℂ)) -
                Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ)) =
                Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ)) *
                  (Complex.exp (Complex.I * (-(h * energyOfCayley T z) : ℝ)) - 1) := by
            have hsum_arg : (-Complex.I * ((s + h : ℝ) : ℂ) * (energyOfCayley T z : ℂ)) =
                (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ)) +
                  (Complex.I * (-(h * energyOfCayley T z) : ℝ)) := by
              push_cast
              ring
            rw [hsum_arg, Complex.exp_add]
            ring
          have halg : (h⁻¹ : ℂ) * (1 * Complex.exp (-Complex.I * ((s + h : ℝ) : ℂ) *
                (energyOfCayley T z : ℂ)) -
                1 * Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ))) -
                (-Complex.I) * ((energyOfCayley T z : ℂ) * 1 *
                  Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ))) =
              Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ)) * (h⁻¹ : ℂ) *
                (Complex.exp (Complex.I * (-(h * energyOfCayley T z) : ℝ)) - 1 -
                  Complex.I * (-(h * energyOfCayley T z) : ℝ)) := by
            rw [one_mul, one_mul, hexp_fac]
            have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
            field_simp [hhc]
            push_cast
            ring
          rw [hchi, halg, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have h2 := norm_exp_I_mul_sub_one_sub_I_mul_le (-(h * energyOfCayley T z))
          have hsq : (-(h * energyOfCayley T z)) ^ 2 ≤ |h| ^ 2 * (N : ℝ) ^ 2 := by
            rw [neg_sq, mul_pow, ← sq_abs h, ← sq_abs (energyOfCayley T z)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcut.2 2)
              (sq_nonneg _)
          calc ‖Complex.exp (-Complex.I * (s : ℂ) * (energyOfCayley T z : ℂ))‖ * |h|⁻¹ *
                ‖Complex.exp (Complex.I * (-(h * energyOfCayley T z) : ℝ)) - 1 -
                  Complex.I * (-(h * energyOfCayley T z) : ℝ)‖
              ≤ 1 * |h|⁻¹ * (|h| ^ 2 * (N : ℝ) ^ 2) := by
                gcongr
                · exact norm_exp_energy_le T s z
                · exact h2.trans hsq
            _ = (N : ℝ) ^ 2 * |h| := by
                have hpos : |h| ≠ 0 := abs_ne_zero.mpr hh
                rw [one_mul, sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul,
                  mul_comm]
        · have hchi : chiCutoff T N z = 0 := if_neg hcut
          simp [hchi]
          positivity
      let C1 := ‖(h⁻¹ : ℂ)‖ * (1 + 1)
      let C2 := ‖-Complex.I‖ * (N : ℝ)
      let hbL : ∀ z, ‖(h⁻¹ : ℂ) * (sym_trunc (s + h) z - sym_trunc s z)‖ ≤ C1 := fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hsym_sub_bd z) (norm_nonneg _)
      let hbR : ∀ z, ‖-Complex.I * (E_trunc z * expSym s z)‖ ≤ C2 := fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hE_exp_bd z) (norm_nonneg _)
      let hmL : Measurable (fun z : spectrum ℂ V =>
          (h⁻¹ : ℂ) * (sym_trunc (s + h) z - sym_trunc s z)) :=
        ((hm_sym (s + h)).sub (hm_sym s)).const_mul (h⁻¹ : ℂ)
      let hmR : Measurable (fun z : spectrum ℂ V => -Complex.I * (E_trunc z * expSym s z)) :=
        (hm_E.mul (measurable_exp_energy T s)).const_mul (-Complex.I)
      have hLHS_eq :
          borelCalculus V hV hmL (‖(h⁻¹ : ℂ)‖ * (1 + 1))
            (mul_nonneg (norm_nonneg _) (by norm_num))
            (fun z => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hsym_sub_bd z) (norm_nonneg _)) =
          borelCalculus V hV hmL C1 (mul_nonneg (norm_nonneg _) (by norm_num)) hbL :=
        (borelCalculus_eq_iff_independent V hV hmL
          (‖(h⁻¹ : ℂ)‖ * (1 + 1)) (mul_nonneg (norm_nonneg _) (by norm_num))
          (fun z => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hsym_sub_bd z) (norm_nonneg _))
          hmL C1 (mul_nonneg (norm_nonneg _) (by norm_num)) hbL).mpr
          fun _ => Filter.Eventually.of_forall fun _ => rfl
      have hRHS_eq :
          borelCalculus V hV hmR (‖-Complex.I‖ * (N : ℝ))
            (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N))
            (fun z => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hE_exp_bd z) (norm_nonneg _)) =
          borelCalculus V hV hmR C2 (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N)) hbR :=
        (borelCalculus_eq_iff_independent V hV hmR
          (‖-Complex.I‖ * (N : ℝ)) (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N))
          (fun z => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hE_exp_bd z) (norm_nonneg _))
          hmR C2 (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N)) hbR).mpr
          fun _ => Filter.Eventually.of_forall fun _ => rfl
      have hsub_bd := borelCalculus_sub V hV hmL
        (mul_nonneg (norm_nonneg _) (by norm_num)) hbL
        hmR (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N)) hbR
      have herr_bd_sub : ∀ z, ‖((h⁻¹ : ℂ) * (sym_trunc (s + h) z - sym_trunc s z)) -
          ((-Complex.I) * (E_trunc z * expSym s z))‖ ≤ C1 + C2 := fun z =>
        (norm_sub_le _ _).trans (add_le_add (hbL z) (hbR z))
      have hm_err : Measurable errSym := hmL.sub hmR
      have heq_err :
          borelCalculus V hV hm_err (C1 + C2)
            (add_nonneg (mul_nonneg (norm_nonneg _) (by norm_num))
              (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N))) herr_bd_sub =
          borelCalculus V hV hm_err ((N : ℝ) ^ 2 * |h|) (by positivity) herr_bd :=
        (borelCalculus_eq_iff_independent V hV hm_err (C1 + C2)
          (add_nonneg (mul_nonneg (norm_nonneg _) (by norm_num))
            (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg N))) herr_bd_sub
          hm_err ((N : ℝ) ^ 2 * |h|) (by positivity) herr_bd).mpr fun _ =>
            Filter.Eventually.of_forall fun _ => rfl
      have hdiff_eq := congrArg (fun A : H →L[ℂ] H => A (x : H)) hsub_bd
      simp only [ContinuousLinearMap.sub_apply] at hdiff_eq
      have hbc_eq := congrArg (fun A : H →L[ℂ] H => A (x : H)) heq_err
      have hL_x := congrArg (fun A : H →L[ℂ] H => A (x : H)) hLHS_eq
      have hR_x := congrArg (fun A : H →L[ℂ] H => A (x : H)) hRHS_eq
      dsimp only at hL_x hR_x hbc_eq
      erw [hL_x, hR_x, ← hdiff_eq, hbc_eq]
      have hnorm_sq := norm_borelCalculus_apply_sq V hV hm_err
        (by positivity) herr_bd (x : H)
      have hsq_le :
          ‖borelCalculus V hV hm_err ((N : ℝ) ^ 2 * |h|) (by positivity) herr_bd (x : H)‖ ^ 2 ≤
            (((N : ℝ) ^ 2 * |h|) * ‖x‖) ^ 2 := by
        rw [hnorm_sq]
        have hint : ∫ z, ‖errSym z‖ ^ 2 ∂(spectralMeasure V hV (x : H)) ≤
            ∫ _z, ((N : ℝ) ^ 2 * |h|) ^ 2 ∂(spectralMeasure V hV (x : H)) :=
          integral_mono (Integrable.of_bound (by fun_prop) (((N : ℝ) ^ 2 * |h|) ^ 2)
            (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (herr_bd z) 2))
            (integrable_const _) (fun z => pow_le_pow_left₀ (norm_nonneg _) (herr_bd z) 2)
        have hmass : (spectralMeasure V hV (x : H)).real Set.univ = ‖(x : H)‖ ^ 2 := by
          have h1 := integral_spectralMeasure V hV (x : H) (1 : C(spectrum ℂ V, ℂ))
          have h2 : (⟪(x : H), (x : H)⟫_ℂ : ℂ) =
              (((spectralMeasure V hV (x : H)).real Set.univ : ℝ) : ℂ) := by
            simpa [integral_const] using h1
          have h3 : RCLike.re (⟪(x : H), (x : H)⟫_ℂ : ℂ) = ‖(x : H)‖ ^ 2 :=
            inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
          rw [h2] at h3
          simpa using h3
        calc ∫ z, ‖errSym z‖ ^ 2 ∂(spectralMeasure V hV (x : H))
            ≤ ∫ _z, ((N : ℝ) ^ 2 * |h|) ^ 2 ∂(spectralMeasure V hV (x : H)) := hint
          _ = ((N : ℝ) ^ 2 * |h|) ^ 2 * ‖(x : H)‖ ^ 2 := by
            rw [integral_const, smul_eq_mul, hmass, mul_comm]
          _ = (((N : ℝ) ^ 2 * |h|) * ‖x‖) ^ 2 := by
            rw [show ‖(x : H)‖ = ‖x‖ from rfl]
            ring
      have hnorm_le := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
      simpa only [show h = r - s from rfl, mul_assoc] using hnorm_le.trans_eq (by ring)
    have hzero : Tendsto (fun r : ℝ => ((N : ℝ) ^ 2 * ‖x‖) * |r - s|) (𝓝[≠] s) (𝓝 0) := by
      have hc : Tendsto (fun r : ℝ => ((N : ℝ) ^ 2 * ‖x‖) * |r - s|) (𝓝 s) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => |r - s|) (𝓝 s) (𝓝 0) := by
          simpa using (continuous_sub_right s).abs.tendsto s
        simpa using h1.const_mul ((N : ℝ) ^ 2 * ‖x‖)
      exact hc.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun r hr => hbound r hr))
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto)

/-- **Inner Stone flow via the Borel functional calculus.** -/
theorem innerBorelCalculus_exp_eq_innerStoneFlow (p : Parameters) (t : ℝ) :
    borelCalculus (innerCayleyCLM p) (innerCayley_isStarNormal p)
        (measurable_exp_energy (innerSelfAdjoint p) t) 1 zero_le_one
        (norm_exp_energy_le (innerSelfAdjoint p) t) = innerStoneFlow p t :=
  (borelCalculus_exp_eq_stoneU (innerSelfAdjoint p) t).trans
    (isStoneFlow_eq_stoneU_gen (innerStoneFlow_isStoneFlow p) t).symm

/-- **Outer Stone flow via the Borel functional calculus.** -/
theorem outerBorelCalculus_exp_eq_outerStoneFlow (p : Parameters) (t : ℝ) :
    borelCalculus (outerCayleyCLM p) (outerCayley_isStarNormal p)
        (measurable_exp_energy (outerSelfAdjoint p) t) 1 zero_le_one
        (norm_exp_energy_le (outerSelfAdjoint p) t) = outerStoneFlow p t :=
  (borelCalculus_exp_eq_stoneU (outerSelfAdjoint p) t).trans (outerStoneFlow_eq_stoneU p t).symm

/-! ### Unbounded Borel functional calculus -/

private def truncSym (T : UnboundedSelfAdjoint H) (f : ℝ → ℂ) (n : ℕ)
    (z : spectrum ℂ (cayleyCLM T)) : ℂ :=
  if ‖f (energyOfCayley T z)‖ ≤ (n : ℝ) then f (energyOfCayley T z) else 0

private theorem measurable_truncSym (T : UnboundedSelfAdjoint H) {f : ℝ → ℂ} (hf : Measurable f)
    (n : ℕ) : Measurable (truncSym T f n) := by
  have hcomp : Measurable fun z : spectrum ℂ (cayleyCLM T) => f (energyOfCayley T z) :=
    hf.comp (measurable_energyOfCayley T)
  have hs : MeasurableSet {z : spectrum ℂ (cayleyCLM T) | ‖f (energyOfCayley T z)‖ ≤ (n : ℝ)} :=
    measurableSet_le hcomp.norm measurable_const
  exact hcomp.indicator hs

private theorem norm_truncSym_le (T : UnboundedSelfAdjoint H) (f : ℝ → ℂ) (n : ℕ)
    (z : spectrum ℂ (cayleyCLM T)) : ‖truncSym T f n z‖ ≤ (n : ℝ) := by
  unfold truncSym
  split_ifs with h
  · exact h
  · simp

set_option maxHeartbeats 800000 in -- PVM norm-square elaboration
private theorem spectralMeasure_add_le (B : H →L[ℂ] H) (hB : IsStarNormal B) (x y : H) :
    spectralMeasure B hB (x + y) ≤
      (2 : ℝ≥0∞) • spectralMeasure B hB x + (2 : ℝ≥0∞) • spectralMeasure B hB y := by
  refine Measure.le_iff.2 fun E hE => ?_
  have hx : spectralMeasure B hB x E = ENNReal.ofReal (‖(spectralPvmGeneral B hB).p E x‖ ^ 2) := by
    rw [← pvmMeasure_spectralPvmGeneral_apply B hB x E,
      pvmMeasure_apply (spectralPvmGeneral B hB) x hE]
  have hy : spectralMeasure B hB y E = ENNReal.ofReal (‖(spectralPvmGeneral B hB).p E y‖ ^ 2) := by
    rw [← pvmMeasure_spectralPvmGeneral_apply B hB y E,
      pvmMeasure_apply (spectralPvmGeneral B hB) y hE]
  have hxy : spectralMeasure B hB (x + y) E =
      ENNReal.ofReal (‖(spectralPvmGeneral B hB).p E (x + y)‖ ^ 2) := by
    rw [← pvmMeasure_spectralPvmGeneral_apply B hB (x + y) E,
      pvmMeasure_apply (spectralPvmGeneral B hB) (x + y) hE]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hxy, hx, hy]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [map_add]
  have htri : ‖(spectralPvmGeneral B hB).p E x + (spectralPvmGeneral B hB).p E y‖ ≤
      ‖(spectralPvmGeneral B hB).p E x‖ + ‖(spectralPvmGeneral B hB).p E y‖ := norm_add_le _ _
  nlinarith [sq_nonneg (‖(spectralPvmGeneral B hB).p E x‖ - ‖(spectralPvmGeneral B hB).p E y‖),
    norm_nonneg ((spectralPvmGeneral B hB).p E x + (spectralPvmGeneral B hB).p E y), htri]

private theorem spectralMeasure_smul_le (B : H →L[ℂ] H) (hB : IsStarNormal B) (c : ℂ) (x : H) :
    spectralMeasure B hB (c • x) = ENNReal.ofReal (‖c‖ ^ 2) • spectralMeasure B hB x := by
  ext E hE
  have hx : spectralMeasure B hB x E = ENNReal.ofReal (‖(spectralPvmGeneral B hB).p E x‖ ^ 2) := by
    rw [← pvmMeasure_spectralPvmGeneral_apply B hB x E,
      pvmMeasure_apply (spectralPvmGeneral B hB) x hE]
  have hcx : spectralMeasure B hB (c • x) E =
      ENNReal.ofReal (‖(spectralPvmGeneral B hB).p E (c • x)‖ ^ 2) := by
    rw [← pvmMeasure_spectralPvmGeneral_apply B hB (c • x) E,
      pvmMeasure_apply (spectralPvmGeneral B hB) (c • x) hE]
  simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, hcx, hx]
  rw [map_smul, norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

private theorem spectralMeasure_zero_eq (B : H →L[ℂ] H) (hB : IsStarNormal B) :
    spectralMeasure B hB 0 = 0 := by
  ext E hE
  rw [← pvmMeasure_spectralPvmGeneral_apply B hB 0 E,
    pvmMeasure_apply (spectralPvmGeneral B hB) 0 hE]
  simp

set_option maxHeartbeats 800000 in -- Integrable and measure smul/add instances
/-- **The maximal domain of an unbounded Borel symbol `f` for `T`**:
vectors `x` with `∫ ‖f(E(z))‖² dμ_x < ∞`. -/
def unboundedBorelDom (T : UnboundedSelfAdjoint H) (f : ℝ → ℂ) : Submodule ℂ H where
  carrier := {x | Integrable (fun z => ‖f (energyOfCayley T z)‖ ^ 2)
    (spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) x)}
  zero_mem' := by
    change Integrable _ (spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) 0)
    rw [spectralMeasure_zero_eq]
    exact integrable_zero_measure
  add_mem' {x y} hx hy := by
    have hx' : Integrable (fun z => ‖f (energyOfCayley T z)‖ ^ 2)
        ((2 : ℝ≥0∞) • spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) x) :=
      hx.smul_measure (by norm_num)
    have hy' : Integrable (fun z => ‖f (energyOfCayley T z)‖ ^ 2)
        ((2 : ℝ≥0∞) • spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) y) :=
      hy.smul_measure (by norm_num)
    exact (hx'.add_measure hy').mono_measure (spectralMeasure_add_le _ _ x y)
  smul_mem' c {x} hx := by
    change Integrable (fun z => ‖f (energyOfCayley T z)‖ ^ 2)
      (spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) (c • x))
    rw [spectralMeasure_smul_le]
    exact hx.smul_measure ENNReal.ofReal_lt_top.ne

private theorem unboundedBorel_cauchy (T : UnboundedSelfAdjoint H) {f : ℝ → ℂ} (hf : Measurable f)
    {x : H} (hx : x ∈ unboundedBorelDom T f) :
    CauchySeq fun n : ℕ =>
      borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) (measurable_truncSym T hf n)
        (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n) x := by
  let V := cayleyCLM T
  let hV := isStarNormal_cayleyCLM T
  let μ := spectralMeasure V hV x
  let seq := fun n : ℕ =>
    borelCalculus V hV (measurable_truncSym T hf n) (n : ℝ) (Nat.cast_nonneg n)
      (norm_truncSym_le T f n) x
  have hnorm_sq : ∀ m n : ℕ, ‖seq m - seq n‖ ^ 2 =
      ∫ z, ‖truncSym T f m z - truncSym T f n z‖ ^ 2 ∂μ := fun m n => by
    have hsub := borelCalculus_sub V hV (measurable_truncSym T hf m) (Nat.cast_nonneg m)
      (norm_truncSym_le T f m) (measurable_truncSym T hf n) (Nat.cast_nonneg n)
      (norm_truncSym_le T f n)
    have happly := congrArg (fun A : H →L[ℂ] H => A x) hsub
    simp only [ContinuousLinearMap.sub_apply] at happly
    have hnorm_sub : ‖seq m - seq n‖ ^ 2 =
        ∫ z, ‖truncSym T f m z - truncSym T f n z‖ ^ 2 ∂μ := by
      have hm_bd : ∀ z, ‖truncSym T f m z - truncSym T f n z‖ ≤ (m : ℝ) + (n : ℝ) := fun z =>
        (norm_sub_le _ _).trans (add_le_add (norm_truncSym_le T f m z) (norm_truncSym_le T f n z))
      have hsq_eq := norm_borelCalculus_apply_sq V hV
        ((measurable_truncSym T hf m).sub (measurable_truncSym T hf n))
        (add_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) hm_bd x
      change ‖seq m - seq n‖ ^ 2 = _
      rw [← happly]
      exact hsq_eq
    exact hnorm_sub
  have htail : Tendsto (fun n : ℕ => ∫ z,
      Set.indicator {z | (n : ℝ) < ‖f (energyOfCayley T z)‖}
        (fun z => ‖f (energyOfCayley T z)‖ ^ 2) z ∂μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => ∫ z,
        Set.indicator {z | (n : ℝ) < ‖f (energyOfCayley T z)‖}
          (fun z => ‖f (energyOfCayley T z)‖ ^ 2) z ∂μ) atTop
        (𝓝 (∫ _z, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖f (energyOfCayley T z)‖ ^ 2)
        (fun n => (hx.aestronglyMeasurable.indicator
          (measurableSet_lt measurable_const (hf.comp (measurable_energyOfCayley T)).norm)))
        hx (fun n => Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) z) ?_
      filter_upwards with z
      obtain ⟨N0, hN0⟩ := exists_nat_ge ‖f (energyOfCayley T z)‖
      refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn => ?_
      have hnot : ¬ (n : ℝ) < ‖f (energyOfCayley T z)‖ :=
        not_lt.mpr (hN0.trans (Nat.cast_le.mpr hn))
      exact Set.indicator_of_notMem
        (show z ∉ {z | (n : ℝ) < ‖f (energyOfCayley T z)‖} from hnot) _
    simpa using hlim
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  let S_N : Set (spectrum ℂ V) := {z | (N : ℝ) < ‖f (energyOfCayley T z)‖}
  have hS_N : MeasurableSet S_N :=
    measurableSet_lt measurable_const (hf.comp (measurable_energyOfCayley T)).norm
  have hpoint : ∀ z : spectrum ℂ V,
      ‖truncSym T f m z - truncSym T f n z‖ ^ 2 ≤
        S_N.indicator (fun z => ‖f (energyOfCayley T z)‖ ^ 2) z := fun z => by
    by_cases hzN : (N : ℝ) < ‖f (energyOfCayley T z)‖
    · rw [Set.indicator_of_mem (show z ∈ S_N from hzN)]
      simp only [truncSym]
      split_ifs with h1 h2
      · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg _
      · rw [sub_zero]
      · rw [zero_sub, norm_neg]
      · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg _
    · have hleN : ‖f (energyOfCayley T z)‖ ≤ (N : ℝ) := not_lt.mp hzN
      have hlem : ‖f (energyOfCayley T z)‖ ≤ (m : ℝ) := hleN.trans (Nat.cast_le.mpr hm)
      have hlen : ‖f (energyOfCayley T z)‖ ≤ (n : ℝ) := hleN.trans (Nat.cast_le.mpr hn)
      rw [Set.indicator_of_notMem (show z ∉ S_N from hzN)]
      simp [truncSym, hlem, hlen]
  have hle_int : ∫ z, ‖truncSym T f m z - truncSym T f n z‖ ^ 2 ∂μ ≤
      ∫ z, S_N.indicator (fun z => ‖f (energyOfCayley T z)‖ ^ 2) z ∂μ :=
    integral_mono
      (Integrable.of_bound
        (((measurable_truncSym T hf m).sub (measurable_truncSym T hf n)).norm.pow_const
          2).aestronglyMeasurable (((m : ℝ) + (n : ℝ)) ^ 2)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb1 := norm_truncSym_le T f m z
          have hb2 := norm_truncSym_le T f n z
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) 2))
      (hx.indicator hS_N) hpoint
  have hN_bd := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)] at hN_bd
  have hsq : ‖seq m - seq n‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq m n]
    have he2 : ε ^ 2 / 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
    exact (hle_int.trans_lt hN_bd).trans he2
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- **Unbounded Borel functional calculus `f(T)` on `unboundedBorelDom T f`.** -/
noncomputable def unboundedBorelApply (T : UnboundedSelfAdjoint H) {f : ℝ → ℂ} (hf : Measurable f) :
    unboundedBorelDom T f →ₗ[ℂ] H where
  toFun x := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf x.2)).choose
  map_add' x y := by
    let lx := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf x.2)).choose
    let ly := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf y.2)).choose
    have hx := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf x.2)).choose_spec
    have hy := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf y.2)).choose_spec
    have hxy := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf (x + y).2)).choose_spec
    have hsum : Tendsto (fun n : ℕ =>
        borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) (measurable_truncSym T hf n)
          (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n)
          (((x + y : unboundedBorelDom T f) : H))) atTop (𝓝 (lx + ly)) := by
      simpa only [Submodule.coe_add, map_add] using hx.add hy
    exact tendsto_nhds_unique hxy hsum
  map_smul' c x := by
    let lx := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf x.2)).choose
    have hx := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf x.2)).choose_spec
    have hcx := (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf (c • x).2)).choose_spec
    have hsm : Tendsto (fun n : ℕ =>
        borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) (measurable_truncSym T hf n)
          (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n)
          (((c • x : unboundedBorelDom T f) : H))) atTop (𝓝 (c • lx)) := by
      simpa only [Submodule.coe_smul, map_smul] using hx.const_smul c
    exact tendsto_nhds_unique hcx hsm

theorem tendsto_unboundedBorelApply (T : UnboundedSelfAdjoint H) {f : ℝ → ℂ} (hf : Measurable f)
    (x : unboundedBorelDom T f) :
    Tendsto (fun n : ℕ =>
      borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) (measurable_truncSym T hf n)
        (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n) (x : H)) atTop
      (𝓝 (unboundedBorelApply T hf x)) :=
  (cauchySeq_tendsto_of_complete (unboundedBorel_cauchy T hf x.2)).choose_spec

/-- **The spectral multiplier `L²`-norm identity for the unbounded Borel calculus.** -/
theorem norm_sq_unboundedBorelApply (T : UnboundedSelfAdjoint H) {f : ℝ → ℂ} (hf : Measurable f)
    (x : unboundedBorelDom T f) :
    ‖unboundedBorelApply T hf x‖ ^ 2 =
      ∫ z, ‖f (energyOfCayley T z)‖ ^ 2
        ∂(spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) (x : H)) := by
  have h1 := ((tendsto_unboundedBorelApply T hf x).norm.pow 2)
  have h2 : Tendsto (fun n : ℕ =>
      ∫ z, ‖truncSym T f n z‖ ^ 2
        ∂(spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) (x : H))) atTop
      (𝓝 (∫ z, ‖f (energyOfCayley T z)‖ ^ 2
        ∂(spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) (x : H)))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f (energyOfCayley T z)‖ ^ 2)
      (fun n => ((measurable_truncSym T hf n).norm.pow_const 2).aestronglyMeasurable) x.2
      (fun n => Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases h : ‖f (energyOfCayley T z)‖ ≤ (n : ℝ)
        · simp [truncSym, h]
        · simp [truncSym, h]) ?_
    filter_upwards with z
    obtain ⟨N0, hN0⟩ := exists_nat_ge ‖f (energyOfCayley T z)‖
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn => ?_
    simp [truncSym, hN0.trans (Nat.cast_le.mpr hn)]
  have hnorm_eq : ∀ n : ℕ, ‖borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
      (measurable_truncSym T hf n) (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n)
      (x : H)‖ ^ 2 =
      ∫ z, ‖truncSym T f n z‖ ^ 2
        ∂(spectralMeasure (cayleyCLM T) (isStarNormal_cayleyCLM T) (x : H)) := fun n =>
    norm_borelCalculus_apply_sq _ _ (measurable_truncSym T hf n) (Nat.cast_nonneg n)
      (norm_truncSym_le T f n) (x : H)
  simp_rw [hnorm_eq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Agreement with the bounded Borel calculus when `‖f‖ ≤ C`. -/
theorem unboundedBorelApply_of_bounded (T : UnboundedSelfAdjoint H) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, ‖f r‖ ≤ C) (x : H) :
    ∃ hx : x ∈ unboundedBorelDom T f,
      unboundedBorelApply T hf ⟨x, hx⟩ =
        borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
          (hf.comp (measurable_energyOfCayley T))
          C hC (fun z => hb (energyOfCayley T z)) x := by
  have hx : x ∈ unboundedBorelDom T f :=
    Integrable.of_bound ((hf.comp (measurable_energyOfCayley T)).norm.pow_const
      2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb (energyOfCayley T z)) 2)
  refine ⟨hx, ?_⟩
  obtain ⟨N0, hN0⟩ := exists_nat_ge C
  have hconst : Tendsto (fun n : ℕ =>
      borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T) (measurable_truncSym T hf n)
        (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n) x) atTop
      (𝓝 (borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
        (hf.comp (measurable_energyOfCayley T)) C hC (fun z => hb (energyOfCayley T z)) x)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn => ?_
    have heq := (borelCalculus_eq_iff_independent (cayleyCLM T) (isStarNormal_cayleyCLM T)
      (measurable_truncSym T hf n) (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T f n)
      (hf.comp (measurable_energyOfCayley T)) C hC (fun z => hb (energyOfCayley T z))).mpr
      fun _ => Filter.Eventually.of_forall fun z => by
        have hle : ‖f (energyOfCayley T z)‖ ≤ (n : ℝ) :=
          (hb _).trans (hN0.trans (Nat.cast_le.mpr hn))
        simp [truncSym, hle]
    exact congrArg (fun A : H →L[ℂ] H => A x) heq
  exact tendsto_nhds_unique (tendsto_unboundedBorelApply T hf ⟨x, hx⟩) hconst

set_option maxHeartbeats 800000 in -- Cayley transform resolvent and measure change-of-variables
/-- **The unbounded Borel calculus of `r ↦ (r : ℂ)` recovers `T` on `T.domain`.** -/
theorem unboundedBorelApply_id (T : UnboundedSelfAdjoint H) {x : H} (hx : x ∈ T.domain) :
    ∃ hx' : x ∈ unboundedBorelDom T (fun r : ℝ => (r : ℂ)),
      unboundedBorelApply T Complex.continuous_ofReal.measurable ⟨x, hx'⟩ = T.op ⟨x, hx⟩ := by
  let V := cayleyCLM T
  let hV := isStarNormal_cayleyCLM T
  let y : H := T.shift (-1) ⟨x, hx⟩
  have hres_x : T.resCLM (-1) y = x := by
    have h := T.res_shift (l := -1) (by norm_num) ⟨x, hx⟩
    exact congrArg Subtype.val h
  have hres_y : borelCalculus V hV (resSymbol T).continuous.measurable ‖resSymbol T‖
      (norm_nonneg _) (fun z => (resSymbol T).norm_coe_le_norm z) y = x := by
    rw [borelCalculus_cfc]
    calc cfcHom hV (resSymbol T) y = T.resCLM (-1) y := cfcHom_resSymbol T y
      _ = x := hres_x
  have hop_y : borelCalculus V hV (opSymbol T).continuous.measurable ‖opSymbol T‖
      (norm_nonneg _) (fun z => (opSymbol T).norm_coe_le_norm z) y = T.op ⟨x, hx⟩ := by
    rw [borelCalculus_cfc]
    have h := cfcHom_opSymbol T y
    have hsub : T.res (-1) y = ⟨x, hx⟩ := Subtype.ext hres_x
    rw [hsub] at h
    exact h
  have hmeas_mu : ∀ E : Set (spectrum ℂ V), MeasurableSet E →
      spectralMeasure V hV x E =
        ENNReal.ofReal (∫ z in E, ‖resSymbol T z‖ ^ 2 ∂(spectralMeasure V hV y)) := by
    intro E hE
    rw [← pvmMeasure_spectralPvmGeneral_apply V hV x E,
      pvmMeasure_apply (spectralPvmGeneral V hV) x hE]
    have hP : (spectralPvmGeneral V hV).p E x =
        borelCalculus V hV ((measurable_const.indicator hE).mul (resSymbol T).continuous.measurable)
          (1 * ‖resSymbol T‖) (mul_nonneg zero_le_one (norm_nonneg _))
          (fun z => by
            rw [norm_mul]
            exact mul_le_mul (norm_indicator_one_le V E z) ((resSymbol T).norm_coe_le_norm z)
              (norm_nonneg _) zero_le_one) y := by
      rw [← hres_y, ← borelCalculus_indicator_eq_p V hV E hE]
      exact (borelCalculus_mul V hV (measurable_const.indicator hE) (norm_indicator_one_le V E)
        zero_le_one (resSymbol T).continuous.measurable (fun z => (resSymbol T).norm_coe_le_norm z)
        (norm_nonneg _) _ y).symm
    have hns := norm_borelCalculus_apply_sq V hV
      ((measurable_const.indicator hE).mul (resSymbol T).continuous.measurable)
      (mul_nonneg zero_le_one (norm_nonneg _))
      (fun z => by
        rw [norm_mul]
        exact mul_le_mul (norm_indicator_one_le V E z) ((resSymbol T).norm_coe_le_norm z)
          (norm_nonneg _) zero_le_one) y
    rw [hP, hns]
    congr 1
    rw [← integral_indicator hE]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ E <;> simp [hz]
  have hdom : x ∈ unboundedBorelDom T (fun r : ℝ => (r : ℂ)) := by
    change Integrable (fun z => ‖(energyOfCayley T z : ℂ)‖ ^ 2) (spectralMeasure V hV x)
    have hres_int : Integrable (fun z => ‖resSymbol T z‖ ^ 2) (spectralMeasure V hV y) :=
      Integrable.of_bound
        ((resSymbol T).continuous.measurable.norm.pow_const 2).aestronglyMeasurable
        (‖resSymbol T‖ ^ 2)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((resSymbol T).norm_coe_le_norm z) 2)
    let g : spectrum ℂ V → NNReal := fun z => Real.toNNReal (‖resSymbol T z‖ ^ 2)
    have hg_meas : Measurable g :=
      continuous_real_toNNReal.measurable.comp
        ((resSymbol T).continuous.measurable.norm.pow_const 2)
    have hμ_eq : spectralMeasure V hV x =
        (spectralMeasure V hV y).withDensity (fun z => (g z : ℝ≥0∞)) := by
      ext E hE
      rw [withDensity_apply _ hE, hmeas_mu E hE,
        ofReal_integral_eq_lintegral_ofReal hres_int.restrict
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine setLIntegral_congr_fun hE fun z _ => ?_
      dsimp only [g]
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
      congr 1
      ext
      exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
    have hm_prod : Measurable fun z : spectrum ℂ V =>
        g z • ‖(energyOfCayley T z : ℂ)‖ ^ 2 :=
      hg_meas.smul
        ((Complex.continuous_ofReal.measurable.comp (measurable_energyOfCayley T)).norm.pow_const
          2)
    rw [hμ_eq, integrable_withDensity_iff_integrable_smul hg_meas]
    refine Integrable.of_bound hm_prod.aestronglyMeasurable 1 ?_
    have hnull := cayley_spectralMeasure_singleton_one_eq_zero T y
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    have hres_inv : ‖resSymbol T z‖ ^ 2 = ((energyOfCayley T z) ^ 2 + 1)⁻¹ := by
      have hinv_eq : resSymbol T z = ((energyOfCayley T z : ℂ) + Complex.I)⁻¹ := by
        rw [resSymbol_apply]
        exact (energyOfCayley_add_I_inv hz).symm
      rw [hinv_eq, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
      have hns : Complex.normSq ((energyOfCayley T z : ℂ) + Complex.I) =
          (energyOfCayley T z) ^ 2 + 1 := by
        simp [Complex.normSq_apply, sq]
      rw [hns]
    rw [NNReal.smul_def, smul_eq_mul]
    simp only [g, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      Complex.norm_real, Real.norm_eq_abs, hres_inv, sq_abs, mul_comm, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  refine ⟨hdom, ?_⟩
  have hdiff_tendsto : Tendsto (fun n : ℕ =>
      ‖borelCalculus V hV (measurable_truncSym T Complex.continuous_ofReal.measurable n)
          (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T (fun r : ℝ => (r : ℂ)) n) x -
        T.op ⟨x, hx⟩‖ ^ 2) atTop (𝓝 0) := by
    have hint_eq : ∀ n : ℕ,
        ‖borelCalculus V hV (measurable_truncSym T Complex.continuous_ofReal.measurable n)
            (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T (fun r : ℝ => (r : ℂ)) n) x -
          T.op ⟨x, hx⟩‖ ^ 2 =
          ∫ z, ‖truncSym T (fun r : ℝ => (r : ℂ)) n z * resSymbol T z - opSymbol T z‖ ^ 2
            ∂(spectralMeasure V hV y) := fun n => by
      have hm1 := borelCalculus_mul V hV
        (measurable_truncSym T Complex.continuous_ofReal.measurable n)
        (norm_truncSym_le T (fun r : ℝ => (r : ℂ)) n) (Nat.cast_nonneg n)
        (resSymbol T).continuous.measurable (fun z => (resSymbol T).norm_coe_le_norm z)
        (norm_nonneg _) (fun z => by
          rw [norm_mul]
          exact mul_le_mul (norm_truncSym_le _ _ n z) ((resSymbol T).norm_coe_le_norm z)
            (norm_nonneg _) (Nat.cast_nonneg n)) y
      rw [hres_y] at hm1
      have hmul_bd : ∀ z, ‖truncSym T (fun r : ℝ => (r : ℂ)) n z * resSymbol T z‖ ≤
          (n : ℝ) * ‖resSymbol T‖ := fun z => by
        rw [norm_mul]
        exact mul_le_mul (norm_truncSym_le _ _ n z) ((resSymbol T).norm_coe_le_norm z)
          (norm_nonneg _) (Nat.cast_nonneg n)
      have hsub := borelCalculus_sub V hV
        ((measurable_truncSym T Complex.continuous_ofReal.measurable n).mul
          (resSymbol T).continuous.measurable)
        (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) hmul_bd
        (opSymbol T).continuous.measurable (norm_nonneg _)
        (fun z => (opSymbol T).norm_coe_le_norm z)
      have happly := congrArg (fun A : H →L[ℂ] H => A y) hsub
      simp only [ContinuousLinearMap.sub_apply] at happly
      rw [hm1, hop_y] at happly
      rw [← happly]
      exact norm_borelCalculus_apply_sq V hV _ _ _ y
    have hpt_bd : ∀ n : ℕ, ∀ z : spectrum ℂ V, (z : ℂ) ≠ 1 →
        ‖truncSym T (fun r : ℝ => (r : ℂ)) n z * resSymbol T z - opSymbol T z‖ ≤ 1 := by
      intro n z hz
      have hop_z : opSymbol T z = (energyOfCayley T z : ℂ) * resSymbol T z := by
        rw [opSymbol_apply, resSymbol_apply, energyOfCayley_coe T hz]
        have h1z : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        unfold cayleyInv
        field_simp [h1z, h2I]
      rw [hop_z, ← sub_mul]
      simp only [truncSym]
      split_ifs with h
      · simp
      · rw [zero_sub, norm_mul, norm_neg, resSymbol_apply,
          show (1 - (z : ℂ)) / (2 * Complex.I) =
            ((energyOfCayley T z : ℂ) + Complex.I)⁻¹ from (energyOfCayley_add_I_inv hz).symm,
          norm_inv, Complex.norm_real]
        have hle : |energyOfCayley T z| ≤ ‖(energyOfCayley T z : ℂ) + Complex.I‖ := by
          have hre := Complex.abs_re_le_norm ((energyOfCayley T z : ℂ) + Complex.I)
          simpa using hre
        have hpos : 0 < ‖(energyOfCayley T z : ℂ) + Complex.I‖ := by
          have h1 : (1 : ℝ) ≤ ‖(energyOfCayley T z : ℂ) + Complex.I‖ := by
            simpa using Complex.abs_im_le_norm ((energyOfCayley T z : ℂ) + Complex.I)
          linarith
        rw [← div_eq_mul_inv]
        exact div_le_one_of_le₀ hle hpos.le
    simp_rw [hint_eq]
    have hlim :=
      tendsto_integral_of_dominated_convergence (f := fun _ : spectrum ℂ V => (0 : ℝ))
        (fun _ => (1 : ℝ))
        (fun n =>
          (((measurable_truncSym T Complex.continuous_ofReal.measurable n).mul
            (resSymbol T).continuous.measurable).sub
            (opSymbol T).continuous.measurable).norm.pow_const 2 |>.aestronglyMeasurable)
        (integrable_const (μ := spectralMeasure V hV y) (1 : ℝ)) (fun n => by
          have hnull := cayley_spectralMeasure_singleton_one_eq_zero T y
          filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hpt_bd n z hz
          nlinarith [norm_nonneg
            (truncSym T (fun r : ℝ => (r : ℂ)) n z * resSymbol T z - opSymbol T z)])
        (by
          have hnull := cayley_spectralMeasure_singleton_one_eq_zero T y
          filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
          have hop_z : opSymbol T z = (energyOfCayley T z : ℂ) * resSymbol T z := by
            rw [opSymbol_apply, resSymbol_apply, energyOfCayley_coe T hz]
            have h1z : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
            have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
            unfold cayleyInv
            field_simp [h1z, h2I]
          obtain ⟨N0, hN0⟩ := exists_nat_ge ‖(energyOfCayley T z : ℂ)‖
          refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn => ?_
          have hle : |energyOfCayley T z| ≤ (n : ℝ) := by
            simpa [Complex.norm_real] using hN0.trans (Nat.cast_le.mpr hn)
          simp [truncSym, hle, hop_z])
    simpa only [integral_zero] using hlim
  have hval_tendsto : Tendsto (fun n : ℕ =>
      borelCalculus V hV (measurable_truncSym T Complex.continuous_ofReal.measurable n)
        (n : ℝ) (Nat.cast_nonneg n) (norm_truncSym_le T (fun r : ℝ => (r : ℂ)) n) x) atTop
      (𝓝 (T.op ⟨x, hx⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdiff_tendsto
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => (Real.sqrt_sq (norm_nonneg _))
  exact tendsto_nhds_unique (tendsto_unboundedBorelApply T _ ⟨x, hdom⟩) hval_tendsto

/-- **Unbounded Borel functional calculus for the inner Hamiltonian.** -/
noncomputable def innerUnboundedBorel (p : Parameters) {f : ℝ → ℂ} (hf : Measurable f) :
    unboundedBorelDom (innerSelfAdjoint p) f →ₗ[ℂ] L2d 4 :=
  unboundedBorelApply (innerSelfAdjoint p) hf

/-- **Unbounded Borel functional calculus for the outer Hamiltonian.** -/
noncomputable def outerUnboundedBorel (p : Parameters) {f : ℝ → ℂ} (hf : Measurable f) :
    unboundedBorelDom (outerSelfAdjoint p) f →ₗ[ℂ] hbosonicFock (L2dSpace 4) :=
  unboundedBorelApply (outerSelfAdjoint p) hf

/-! ### Unitary symmetries commuting with the Borel calculus and PVM -/

/-- If a unitary `U` commutes with a normal operator `B`, it commutes with the continuous
functional calculus of `B`. -/
theorem cfcHom_comm_of_comm_unitary (B : H →L[ℂ] H) (hB : IsStarNormal B) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : U.toLinearIsometry.toContinuousLinearMap.comp B =
      B.comp U.toLinearIsometry.toContinuousLinearMap)
    (g : C(spectrum ℂ B, ℂ)) :
    U.toLinearIsometry.toContinuousLinearMap.comp (cfcHom hB g) =
      (cfcHom hB g).comp U.toLinearIsometry.toContinuousLinearMap := by
  let Uclm : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let Uinv : H →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  have hUadj : star Uclm = Uinv := by
    symm
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
    rw [← U.inner_map_map (U.symm x) y, LinearIsometryEquiv.apply_symm_apply]
  have hUI : Uclm * Uinv = 1 := ContinuousLinearMap.ext fun x => by
    change U (U.symm x) = x
    exact U.apply_symm_apply x
  have hIU : Uinv * Uclm = 1 := ContinuousLinearMap.ext fun x => by
    change U.symm (U x) = x
    exact U.symm_apply_apply x
  let conjAut : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun A => Uclm * A * Uinv
      map_one' := by simp [hUI]
      map_mul' := fun A₁ A₂ => by
        calc Uclm * (A₁ * A₂) * Uinv
            = Uclm * A₁ * 1 * A₂ * Uinv := by simp only [mul_one, mul_assoc]
          _ = Uclm * A₁ * (Uinv * Uclm) * A₂ * Uinv := by rw [hIU]
          _ = (Uclm * A₁ * Uinv) * (Uclm * A₂ * Uinv) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun A₁ A₂ => by simp only [mul_add, add_mul]
      commutes' := fun c => by
        calc Uclm * algebraMap ℂ (H →L[ℂ] H) c * Uinv
            = Uclm * (c • (1 : H →L[ℂ] H)) * Uinv := by rw [Algebra.algebraMap_eq_smul_one]
          _ = c • (Uclm * 1 * Uinv) := by
              simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
          _ = c • (1 : H →L[ℂ] H) := by rw [mul_one, hUI]
          _ = algebraMap ℂ (H →L[ℂ] H) c := (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun A => by
        simp only [star_mul, hUadj]
        have hUstar : star Uinv = Uclm := by rw [← hUadj, star_star]
        rw [hUstar, mul_assoc] }
  let φ : C(spectrum ℂ B, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := conjAut.comp (cfcHom hB)
  have hφ_cont : Continuous φ := by
    change Continuous fun h : C(spectrum ℂ B, ℂ) => Uclm * cfcHom hB h * Uinv
    fun_prop
  have hφ_id : φ (ContinuousMap.restrict (spectrum ℂ B) (ContinuousMap.id ℂ)) = B := by
    change Uclm * cfcHom hB (coordFn B) * Uinv = B
    rw [cfcHom_coordFn]
    have hcomm' : Uclm * B = B * Uclm := hcomm
    calc Uclm * B * Uinv = (B * Uclm) * Uinv := by rw [hcomm']
      _ = B * (Uclm * Uinv) := mul_assoc _ _ _
      _ = B := by rw [hUI, mul_one]
  have hφ_eq : φ = cfcHom hB := (cfcHom_eq_of_continuous_of_map_id hB φ hφ_cont hφ_id).symm
  have hg_eq : Uclm * cfcHom hB g * Uinv = cfcHom hB g :=
    congrArg (fun ψ : C(spectrum ℂ B, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) => ψ g) hφ_eq
  calc Uclm.comp (cfcHom hB g) = Uclm * cfcHom hB g := rfl
    _ = (Uclm * cfcHom hB g * Uinv) * Uclm := by rw [mul_assoc, hIU, mul_one]
    _ = cfcHom hB g * Uclm := by rw [hg_eq]

/-- A unitary commuting with `B` preserves all Riesz spectral measures of `B`. -/
theorem spectralMeasure_unitary_eq (B : H →L[ℂ] H) (hB : IsStarNormal B) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : U.toLinearIsometry.toContinuousLinearMap.comp B =
      B.comp U.toLinearIsometry.toContinuousLinearMap)
    (x : H) :
    spectralMeasure B hB (U x) = spectralMeasure B hB x := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  let gC : C(spectrum ℂ B, ℂ) :=
    { toFun := fun z => (g z : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp g.continuous }
  have hc : ∫ z, (gC z : ℂ) ∂(spectralMeasure B hB (U x)) =
      ∫ z, (gC z : ℂ) ∂(spectralMeasure B hB x) := by
    rw [← integral_spectralMeasure B hB (U x) gC, ← integral_spectralMeasure B hB x gC]
    have hU : U (cfcHom hB gC x) = cfcHom hB gC (U x) := by
      have h := congrArg (fun A : H →L[ℂ] H => A x) (cfcHom_comm_of_comm_unitary B hB U hcomm gC)
      simpa [ContinuousLinearMap.comp_apply] using h
    change ⟪U x, cfcHom hB gC (U x)⟫_ℂ = ⟪x, cfcHom hB gC x⟫_ℂ
    rw [← hU]
    exact U.inner_map_map x (cfcHom hB gC x)
  have hr : ((∫ z, g z ∂(spectralMeasure B hB (U x)) : ℝ) : ℂ) =
      ((∫ z, g z ∂(spectralMeasure B hB x) : ℝ) : ℂ) := by
    calc ((∫ z, g z ∂(spectralMeasure B hB (U x)) : ℝ) : ℂ)
        = ∫ z, (gC z : ℂ) ∂(spectralMeasure B hB (U x)) :=
          (integral_ofReal (f := g) (𝕜 := ℂ) (μ := spectralMeasure B hB (U x))).symm
      _ = ∫ z, (gC z : ℂ) ∂(spectralMeasure B hB x) := hc
      _ = ((∫ z, g z ∂(spectralMeasure B hB x) : ℝ) : ℂ) :=
          integral_ofReal (f := g) (𝕜 := ℂ) (μ := spectralMeasure B hB x)
  exact Complex.ofReal_injective hr

/-- **A unitary commuting with a normal operator commutes with its entire Borel calculus.** -/
theorem borelCalculus_comm_of_comm_unitary (B : H →L[ℂ] H) (hB : IsStarNormal B) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : U.toLinearIsometry.toContinuousLinearMap.comp B =
      B.comp U.toLinearIsometry.toContinuousLinearMap)
    {f : spectrum ℂ B → ℂ} (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C) :
    U.toLinearIsometry.toContinuousLinearMap.comp (borelCalculus B hB hf C hC hb) =
      (borelCalculus B hB hf C hC hb).comp U.toLinearIsometry.toContinuousLinearMap := by
  let A := borelCalculus B hB hf C hC hb
  let Uclm := U.toLinearIsometry.toContinuousLinearMap
  let Uinv := U.symm.toLinearIsometry.toContinuousLinearMap
  have hdiff : Uinv.comp (A.comp Uclm) - A = 0 := by
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.coe_zero]
    refine (inner_map_self_eq_zero ((Uinv.comp (A.comp Uclm) - A : H →L[ℂ] H) : H →ₗ[ℂ] H)).mp
      fun x => ?_
    have hinner : ⟪x, U.symm (A (U x))⟫_ℂ = ⟪x, A x⟫_ℂ := by
      have h1 : ⟪x, U.symm (A (U x))⟫_ℂ = ⟪U x, A (U x)⟫_ℂ := by
        simpa using (U.inner_map_map x (U.symm (A (U x)))).symm
      rw [h1]
      have hL : ⟪U x, A (U x)⟫_ℂ = ∫ z, f z ∂(spectralMeasure B hB (U x)) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB hf C hC hb (U x)]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB hf hC hb (U x)).symm
      have hR : ⟪x, A x⟫_ℂ = ∫ z, f z ∂(spectralMeasure B hB x) := by
        rw [← integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable B hB hf C hC hb x]
        exact (integral_pvmMeasure_spectralPvmGeneral B hB hf hC hb x).symm
      rw [hL, hR, spectralMeasure_unitary_eq B hB U hcomm x]
    have hconj := congrArg (starRingEnd ℂ) hinner
    rw [inner_conj_symm, inner_conj_symm] at hconj
    change ⟪U.symm (A (U x)) - A x, x⟫_ℂ = 0
    rw [inner_sub_left, hconj, sub_self]
  have hconj : Uinv.comp (A.comp Uclm) = A := sub_eq_zero.mp hdiff
  ext x
  calc Uclm (A x) = Uclm ((Uinv.comp (A.comp Uclm)) x) := by rw [hconj]
    _ = U (U.symm (A (U x))) := rfl
    _ = A (U x) := U.apply_symm_apply _

/-- **A unitary commuting with `B` commutes with every spectral projection of
`spectralPvmGeneral`.** -/
theorem pvm_comm_of_comm_unitary (B : H →L[ℂ] H) (hB : IsStarNormal B) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : U.toLinearIsometry.toContinuousLinearMap.comp B =
      B.comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set (spectrum ℂ B)} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp ((spectralPvmGeneral B hB).p E) =
      ((spectralPvmGeneral B hB).p E).comp U.toLinearIsometry.toContinuousLinearMap := by
  rw [← borelCalculus_indicator_eq_p B hB E hE]
  exact borelCalculus_comm_of_comm_unitary B hB U hcomm (measurable_const.indicator hE) 1
    zero_le_one (norm_indicator_one_le B E)

end GeneralBorelCalculus

end

end BookProof.Phi4
