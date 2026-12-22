import BookProof.Phi4.ChapterScalarLiveMatrixImageF

/-! ## W3 image-mismatch certificate for the `c2` and `c8` cells -/

namespace BookProof.Phi4.LiveMatrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

lemma c8Ddiff_frob_le : frobSq c8Ddiff ≤ 1 / 100000000000000 := by
  have hfrob : frobSq c8Ddiff = ∑ i : Fin 182, c8DdiffRowSq i := rfl
  rw [hfrob]
  calc ∑ i : Fin 182, c8DdiffRowSq i
      ≤ ∑ _i : Fin 182, (1 / 18200000000000000 : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        exact c8DdiffRowSq_le i
    _ = 1 / 100000000000000 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num


lemma c8_action_base_err_le (r : Fin 70) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩ -
      normApproxTerms (c8SupportFun r) (hamTerms (c8SupportFun r))‖ ≤
      (1 / 1000000 : ℝ) := by
  rw [innerSelfAdjoint_hermiteMvLp (c8SupportFun r)]
  have hOK := c8_hamTermLookupOK r
  have hterm : ∀ x ∈ hamTerms (c8SupportFun r),
      (sqrtLookup (termRad (c8SupportFun r) x.1)).isSome = true :=
    fun x hx => List.all_eq_true.mp hOK x hx
  have h := norm_normSumTerms_sub_normApproxTerms_le (c8SupportFun r)
    (hamTerms (c8SupportFun r)) hterm
  calc ‖normSumTerms (c8SupportFun r) (hamTerms (c8SupportFun r)) -
        normApproxTerms (c8SupportFun r) (hamTerms (c8SupportFun r))‖
      ≤ List.sum ((hamTerms (c8SupportFun r)).map
          (fun x => |(x.2 : ℝ)| * ((sqrtErr (termRad (c8SupportFun r) x.1) : ℚ) : ℝ))) := h
    _ = (c8TermErrQ r : ℝ) := by
        rw [list_sum_termErr_eq]
        rfl
    _ ≤ (1 / 1000000 : ℝ) := by
        have hq := c8TermErrQ_le r
        have hq' : (c8TermErrQ r : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := by
          exact_mod_cast hq
        calc (c8TermErrQ r : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := hq'
          _ = (1 / 1000000 : ℝ) := by norm_num

lemma c8_action_col_err_le (r : Fin 70) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩ -
      c8FullCLM (fun i => toCMat c8BmidQI i r)‖ ≤ (1 / 1000000 : ℝ) := by
  rw [← c8_approx_action_col r]
  exact c8_action_base_err_le r

set_option maxRecDepth 10000 in
lemma c8_H_J_eq_sum (v : Fin 4 → ℂ) :
    (innerSelfAdjoint unitParams).op ⟨c8JCLM v, c8JCLM_mem_domain v⟩ =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) •
        (innerSelfAdjoint unitParams).op
          ⟨hermiteMvLp (toF (c8SupportFun r)),
            hermiteMvLp_mem_domain (c8SupportFun r)⟩ := by
  let D := (innerSelfAdjoint unitParams).domain
  let e : Fin 70 → D := fun r =>
    ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩
  have hD : (⟨c8JCLM v, c8JCLM_mem_domain v⟩ : D) =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) • e r := by
    apply Subtype.ext
    change c8Jlin v = ((∑ r : Fin 70,
      ((toCMat c8V *ᵥ v) (c8SupportRow r)) • e r : D) : L2d 4)
    rw [c8Jlin_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, e]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    exact congrArg hermiteMvLp (congrFun c8SupportOcc_eq r).symm
  rw [hD, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]

lemma c8_mid_eq_sum (v : Fin 4 → ℂ) :
    c8FullCLM (toCMat c8Mmid *ᵥ v) =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) •
        c8FullCLM (fun i => toCMat c8BmidQI i r) := by
  have hmm : c8Mmid = c8BmidQI * c8Vs := by
    funext i j
    exact c8Mmid_eq_mul i j
  have hmul : toCMat c8Mmid = toCMat c8BmidQI * toCMat c8Vs := by
    rw [hmm]
    exact BookProof.Phi4.MomRankTwo.toCMat_mul c8BmidQI c8Vs
  have hVs : toCMat c8Vs = fun r j => toCMat c8V (c8SupportRow r) j := by
    rfl
  rw [hmul, ← Matrix.mulVec_mulVec]
  have hvec : (toCMat c8BmidQI *ᵥ (toCMat c8Vs *ᵥ v)) =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) •
        (fun i => toCMat c8BmidQI i r) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hVs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
  rw [hvec, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]

lemma c8Ddiff_toCMat :
    toCMat c8Ddiff = (-Complex.I) • (toCMat c8Mmid - toCMat c8HV) := by
  ext i j
  change BookProof.Phi4.MomRankTwo.toComplex (c8Ddiff i j) =
    -Complex.I * (BookProof.Phi4.MomRankTwo.toComplex (c8Mmid i j) -
      BookProof.Phi4.MomRankTwo.toComplex (c8HV i j))
  unfold c8Ddiff
  rw [map_mul]
  have hneg : BookProof.Phi4.MomRankTwo.toComplex c8NegI = -Complex.I := by
    simp [c8NegI, qi, BookProof.Phi4.MomRankTwo.toComplex]
  rw [hneg]
  simp only [Matrix.sub_apply, map_sub]

lemma c8_H_minus_mid_le (v : Fin 4 → ℂ) :
    ‖(innerSelfAdjoint unitParams).op ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM (toCMat c8Mmid *ᵥ v)‖ ≤ (7 / 25000 : ℝ) * ‖v‖ := by
  let A : Fin 70 → L2d 4 := fun r =>
    (innerSelfAdjoint unitParams).op
      ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩
  let B : Fin 70 → L2d 4 := fun r => c8FullCLM (fun i => toCMat c8BmidQI i r)
  let w : Fin 70 → ℂ := fun r => (toCMat c8V *ᵥ v) (c8SupportRow r)
  have hdiff : (innerSelfAdjoint unitParams).op
        ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM (toCMat c8Mmid *ᵥ v) = ∑ r : Fin 70, w r • (A r - B r) := by
    rw [c8_H_J_eq_sum v, c8_mid_eq_sum v]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_sub]
  rw [hdiff]
  calc ‖∑ r : Fin 70, w r • (A r - B r)‖
      ≤ ∑ r : Fin 70, ‖w r • (A r - B r)‖ := norm_sum_le _ _
    _ = ∑ r : Fin 70, ‖w r‖ * ‖A r - B r‖ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [norm_smul]
    _ ≤ ∑ r : Fin 70, (4 * ‖v‖) * (1 / 1000000 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul
        · exact row_mulVec_le_two (toCMat c8V) c8V_entry_norm_le v (c8SupportRow r)
        · simpa [A, B] using c8_action_col_err_le r
        · exact norm_nonneg _
        · exact mul_nonneg (by norm_num) (norm_nonneg v)
    _ = (7 / 25000 : ℝ) * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma c8Ddiff_norm_le (v : Fin 4 → ℂ) :
    ‖c8FullCLM (toCMat c8Ddiff *ᵥ v)‖ ≤ (1 / 1000000 : ℝ) * ‖v‖ := by
  have h := hermiteSpanCLM_mulVec_norm_le c8FullOcc c8FullOcc_injective c8Ddiff v
  have hF : (frobSq c8Ddiff : ℝ) ≤ ((1 / 100000000000000 : ℚ) : ℝ) := by
    exact_mod_cast c8Ddiff_frob_le
  have hF' : (frobSq c8Ddiff : ℝ) ≤ 1 / 100000000000000 := by
    calc (frobSq c8Ddiff : ℝ) ≤ ((1 / 100000000000000 : ℚ) : ℝ) := hF
      _ = (1 / 100000000000000 : ℝ) := by norm_num
  have hsqrt : Real.sqrt ((4 : ℝ) * (frobSq c8Ddiff : ℝ)) ≤ 1 / 1000000 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · calc (4 : ℝ) * (frobSq c8Ddiff : ℝ)
          ≤ 4 * (1 / 100000000000000 : ℝ) := by linarith
        _ ≤ (1 / 1000000 : ℝ) ^ 2 := by norm_num
  change ‖hermiteSpanCLM c8FullOcc (toCMat c8Ddiff *ᵥ v)‖ ≤ (1 / 1000000 : ℝ) * ‖v‖
  calc ‖hermiteSpanCLM c8FullOcc (toCMat c8Ddiff *ᵥ v)‖
      ≤ Real.sqrt ((4 : ℝ) * (frobSq c8Ddiff : ℝ)) * ‖v‖ := h
    _ ≤ (1 / 1000000 : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v)

end BookProof.Phi4.LiveMatrix
