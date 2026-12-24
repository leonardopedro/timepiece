import BookProof.Phi4.ChapterScalarChargeAlgebra

namespace BookProof.Phi4.LiveMatrix

open Finset BigOperators Matrix MeasureTheory
open BookProof.Phi4
open scoped InnerProductSpace

/-! ## Norm bounds for truncated orbit coefficients -/

lemma norm_toCVec_le_sqrt_frobSqVec {m : ℕ} (v : Fin m → QI) :
    ‖toCVec v‖ ≤ Real.sqrt (frobSqVec v : ℝ) := by
  have hF0 : (0 : ℝ) ≤ (frobSqVec v : ℝ) := by
    unfold frobSqVec normSqQI
    positivity
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have hmem : (normSqQI (v i) : ℝ) ≤ (frobSqVec v : ℝ) := by
    unfold frobSqVec
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ normSqQI (v j) := fun j _ => by unfold normSqQI; positivity
    have hs := Finset.single_le_sum hnonneg (Finset.mem_univ i)
    exact_mod_cast hs
  have hsq : ‖toCVec v i‖ ^ 2 ≤ (Real.sqrt (frobSqVec v : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hF0]
    change ‖BookProof.Phi4.MomRankTwo.toComplex (v i)‖ ^ 2 ≤
      (frobSqVec v : ℝ)
    rw [norm_toCMat_entry_sq]
    exact hmem
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

lemma c2UcoeffBound_nonneg (k : ℕ) : 0 ≤ c2UcoeffBound k := by
  unfold c2UcoeffBound
  split <;> norm_num

lemma c8UcoeffBound_nonneg (k : ℕ) : 0 ≤ c8UcoeffBound k := by
  unfold c8UcoeffBound
  split <;> norm_num

lemma c2_Ucoeff_sum_le :
    (∑ k : Fin (c2ChargeDeg + 1), c2UcoeffBound (k : ℕ)) ≤ 6 / 5 := by
  decide +kernel

lemma c8_Ucoeff_sum_le :
    (∑ k : Fin (c8ChargeDeg + 1), c8UcoeffBound (k : ℕ)) ≤ 3 / 2 := by
  decide +kernel

lemma norm_toCVec_c2Ut_le (k : Fin (c2ChargeDeg + 1)) :
    ‖toCVec (c2Ut (k : ℕ))‖ ≤ (c2UcoeffBound (k : ℕ) : ℝ) := by
  have h := norm_toCVec_le_sqrt_frobSqVec (c2Ut (k : ℕ))
  have hb := c2_U_frob_bound k
  have hb0 := c2UcoeffBound_nonneg (k : ℕ)
  refine h.trans ?_
  rw [Real.sqrt_le_iff]
  constructor
  · exact_mod_cast hb0
  · have hb' : (frobSqVec (c2Ut (k : ℕ)) : ℝ) ≤
        ((c2UcoeffBound (k : ℕ) : ℚ) ^ 2 : ℚ) := by exact_mod_cast hb
    simpa [Rat.cast_pow] using hb'

lemma norm_toCVec_c8Ut_le (k : Fin (c8ChargeDeg + 1)) :
    ‖toCVec (c8Ut (k : ℕ))‖ ≤ (c8UcoeffBound (k : ℕ) : ℝ) := by
  have h := norm_toCVec_le_sqrt_frobSqVec (c8Ut (k : ℕ))
  have hb := c8_U_frob_bound k
  have hb0 := c8UcoeffBound_nonneg (k : ℕ)
  refine h.trans ?_
  rw [Real.sqrt_le_iff]
  constructor
  · exact_mod_cast hb0
  · have hb' : (frobSqVec (c8Ut (k : ℕ)) : ℝ) ≤
        ((c8UcoeffBound (k : ℕ) : ℚ) ^ 2 : ℚ) := by exact_mod_cast hb
    simpa [Rat.cast_pow] using hb'

lemma c2PolyVec_norm_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2PolyVec x‖ ≤ 6 / 5 := by
  unfold c2PolyVec
  have hsum : ‖∑ k : Fin (c2ChargeDeg + 1),
      ((x : ℂ) ^ (k : ℕ)) • toCVec (c2Ut (k : ℕ))‖ ≤
      ∑ k : Fin (c2ChargeDeg + 1), (c2UcoeffBound (k : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_smul, norm_pow, Complex.norm_real]
    have hxk : |x| ^ (k : ℕ) ≤ 1 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_one₀ hx0 hx1
    calc |x| ^ (k : ℕ) * ‖toCVec (c2Ut (k : ℕ))‖
        ≤ 1 * (c2UcoeffBound (k : ℕ) : ℝ) := by
          exact mul_le_mul hxk (norm_toCVec_c2Ut_le k) (norm_nonneg _) zero_le_one
      _ = (c2UcoeffBound (k : ℕ) : ℝ) := one_mul _
  refine hsum.trans ?_
  have hsumQ := c2_Ucoeff_sum_le
  have hcast : (∑ k : Fin (c2ChargeDeg + 1), (c2UcoeffBound (k : ℕ) : ℝ)) ≤
      ((6 / 5 : ℚ) : ℝ) := by
    exact_mod_cast hsumQ
  simpa using hcast

lemma c8PolyVec_norm_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8PolyVec x‖ ≤ 3 / 2 := by
  unfold c8PolyVec
  have hsum : ‖∑ k : Fin (c8ChargeDeg + 1),
      ((x : ℂ) ^ (k : ℕ)) • toCVec (c8Ut (k : ℕ))‖ ≤
      ∑ k : Fin (c8ChargeDeg + 1), (c8UcoeffBound (k : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_smul, norm_pow, Complex.norm_real]
    have hxk : |x| ^ (k : ℕ) ≤ 1 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_one₀ hx0 hx1
    calc |x| ^ (k : ℕ) * ‖toCVec (c8Ut (k : ℕ))‖
        ≤ 1 * (c8UcoeffBound (k : ℕ) : ℝ) := by
          exact mul_le_mul hxk (norm_toCVec_c8Ut_le k) (norm_nonneg _) zero_le_one
      _ = (c8UcoeffBound (k : ℕ) : ℝ) := one_mul _
  refine hsum.trans ?_
  have hsumQ := c8_Ucoeff_sum_le
  have hcast : (∑ k : Fin (c8ChargeDeg + 1), (c8UcoeffBound (k : ℕ) : ℝ)) ≤
      ((3 / 2 : ℚ) : ℝ) := by
    exact_mod_cast hsumQ
  simpa using hcast

/-! ## Polynomial Taylor remainder bounds on `[0,1]` -/

lemma exp_one_fifth_le_three' : Real.exp (1 / 5 : ℝ) ≤ 3 :=
  exp_one_fifth_le_three

lemma c2_taylor_err_x {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖matrixExpVec c2G c2c (1 / 100 * x) - c2PolyVec x‖ ≤
      (1 / 50000000 : ℝ) * x ^ 7 := by
  rw [c2PolyVec_eq_taylor x]
  have hrem := BookProof.Phi4.norm_apply_exp_sub_taylor_le
    (toCLin c2G) (1 / 100 * x) 6 (toCVec c2c)
  have hnormG : ‖toCLin c2G‖ ≤ 20 := by
    rw [toCLin_norm_eq]
    exact c2G_linfty_le
  have hxabs : |(1 / 100 * x : ℝ)| = 1 / 100 * x := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 100 * x)]
  have hRle : ‖toCLin c2G‖ * |(1 / 100 * x : ℝ)| ≤ (1 / 5) * x := by
    rw [hxabs]
    calc ‖toCLin c2G‖ * (1 / 100 * x) ≤ 20 * (1 / 100 * x) := by gcongr
      _ = (1 / 5) * x := by ring
  have hRle' : ‖toCLin c2G‖ * |(1 / 100 * x : ℝ)| ≤ 1 / 5 := by
    refine hRle.trans ?_
    nlinarith
  have hpow : (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ^ 7 ≤
      (1 / 5 : ℝ) ^ 7 * x ^ 7 := by
    calc (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ^ 7
        ≤ ((1 / 5) * x) ^ 7 := pow_le_pow_left₀
          (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hRle 7
      _ = (1 / 5 : ℝ) ^ 7 * x ^ 7 := by rw [mul_pow]
  have hexp : Real.exp (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ≤ 3 :=
    (Real.exp_le_exp.mpr hRle').trans exp_one_fifth_le_three'
  have hpow' : (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ^ 7 /
      ((6 + 1).factorial : ℝ) ≤ (1 / 5 : ℝ) ^ 7 * x ^ 7 / ((6 + 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hstep : (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ^ 7 /
      ((6 + 1).factorial : ℝ) *
      Real.exp (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) * ‖toCVec c2c‖ ≤
      ((1 / 5 : ℝ) ^ 7 * x ^ 7 / ((6 + 1).factorial : ℝ) * 3) * 2 := by
    have h1 : (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ^ 7 /
        ((6 + 1).factorial : ℝ) *
        Real.exp (‖toCLin c2G‖ * |(1 / 100 * x : ℝ)|) ≤
        (1 / 5 : ℝ) ^ 7 * x ^ 7 / ((6 + 1).factorial : ℝ) * 3 :=
      mul_le_mul hpow' hexp (Real.exp_nonneg _) (by positivity)
    exact mul_le_mul h1 c2c_norm_le (norm_nonneg _) (by positivity)
  refine hrem.trans (hstep.trans ?_)
  have hx7 : 0 ≤ x ^ 7 := pow_nonneg hx0 7
  calc ((1 / 5 : ℝ) ^ 7 * x ^ 7 / ((6 + 1).factorial : ℝ) * 3) * 2
      = (((1 / 5 : ℝ) ^ 7 / ((6 + 1).factorial : ℝ) * 3) * 2) * x ^ 7 := by ring
    _ ≤ (1 / 50000000 : ℝ) * x ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ hx7
        norm_num

lemma c8_taylor_err_x {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖matrixExpVec c8G c8c (1 / 20 * x) - c8PolyVec x‖ ≤
      (1 / 50000 : ℝ) * x ^ 11 := by
  rw [c8PolyVec_eq_taylor x]
  have hrem := BookProof.Phi4.norm_apply_exp_sub_taylor_le
    (toCLin c8G) (1 / 20 * x) 10 (toCVec c8c)
  have hnormG : ‖toCLin c8G‖ ≤ 30 := by
    rw [toCLin_norm_eq]
    exact c8G_linfty_le
  have hxabs : |(1 / 20 * x : ℝ)| = 1 / 20 * x := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 20 * x)]
  have hRle : ‖toCLin c8G‖ * |(1 / 20 * x : ℝ)| ≤ (3 / 2) * x := by
    rw [hxabs]
    calc ‖toCLin c8G‖ * (1 / 20 * x) ≤ 30 * (1 / 20 * x) := by gcongr
      _ = (3 / 2) * x := by ring
  have hRle' : ‖toCLin c8G‖ * |(1 / 20 * x : ℝ)| ≤ 3 / 2 := by
    refine hRle.trans ?_
    nlinarith
  have hpow : (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ^ 11 ≤
      (3 / 2 : ℝ) ^ 11 * x ^ 11 := by
    calc (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ^ 11
        ≤ ((3 / 2) * x) ^ 11 := pow_le_pow_left₀
          (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hRle 11
      _ = (3 / 2 : ℝ) ^ 11 * x ^ 11 := by rw [mul_pow]
  have hexp : Real.exp (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ≤ 5 :=
    (Real.exp_le_exp.mpr hRle').trans exp_three_halves_le_five
  have hpow' : (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ^ 11 /
      ((10 + 1).factorial : ℝ) ≤
      (3 / 2 : ℝ) ^ 11 * x ^ 11 / ((10 + 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hstep : (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ^ 11 /
      ((10 + 1).factorial : ℝ) *
      Real.exp (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) * ‖toCVec c8c‖ ≤
      ((3 / 2 : ℝ) ^ 11 * x ^ 11 / ((10 + 1).factorial : ℝ) * 5) * (3 / 2) := by
    have h1 : (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ^ 11 /
        ((10 + 1).factorial : ℝ) *
        Real.exp (‖toCLin c8G‖ * |(1 / 20 * x : ℝ)|) ≤
        (3 / 2 : ℝ) ^ 11 * x ^ 11 / ((10 + 1).factorial : ℝ) * 5 :=
      mul_le_mul hpow' hexp (Real.exp_nonneg _) (by positivity)
    exact mul_le_mul h1 c8c_norm_le (norm_nonneg _) (by positivity)
  refine hrem.trans (hstep.trans ?_)
  have hx11 : 0 ≤ x ^ 11 := pow_nonneg hx0 11
  calc ((3 / 2 : ℝ) ^ 11 * x ^ 11 / ((10 + 1).factorial : ℝ) * 5) * (3 / 2)
      = (((3 / 2 : ℝ) ^ 11 / ((10 + 1).factorial : ℝ) * 5) * (3 / 2)) * x ^ 11 := by
        ring
    _ ≤ (1 / 50000 : ℝ) * x ^ 11 := by
        apply mul_le_mul_of_nonneg_right _ hx11
        norm_num

end BookProof.Phi4.LiveMatrix

namespace BookProof.Phi4.LiveMatrix

open Finset BigOperators Matrix MeasureTheory
open BookProof.Phi4
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open scoped InnerProductSpace

/-! ## Sharp residual decomposition -/

noncomputable def c2SharpEta : ℝ := 3 / 250000
noncomputable def c8SharpEta : ℝ := 281 / 1000000
noncomputable def c2SharpU : ℝ := 7 / 5
noncomputable def c8SharpU : ℝ := 151 / 100
noncomputable def c2SharpV : ℝ := 2
noncomputable def c8SharpV : ℝ := 3
noncomputable def c2SharpPolyU : ℝ := 6 / 5
noncomputable def c8SharpPolyU : ℝ := 3 / 2
noncomputable def c2SharpD : ℝ := 25
noncomputable def c8SharpD : ℝ := 81
noncomputable def c2SharpDelta : ℝ := 1 / 50000000
noncomputable def c8SharpDelta : ℝ := 1 / 50000
noncomputable def c2SharpCres : ℝ := c2SharpEta * c2SharpU + c2SharpD * c2SharpDelta
noncomputable def c8SharpCres : ℝ := c8SharpEta * c8SharpU + c8SharpD * c8SharpDelta

lemma norm_neg_sub_eq_add (A E : L2d 4) : ‖-A - E‖ = ‖A + E‖ := by
  have h : -A - E = -(A + E) := by
    rw [neg_add, sub_eq_add_neg]
  rw [h, norm_neg]

set_option maxHeartbeats 1000000 in
lemma c2_residual_decomp (s : ℝ) :
    c2MatrixResidual s =
      - c2FullCLM (toCMat c2IntertwineDefect *ᵥ matrixExpVec c2G c2c s) -
        ((-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c2JCLM (matrixExpVec c2G c2c s),
              c2JCLM_mem_domain (matrixExpVec c2G c2c s)⟩ -
          c2FullCLM ((-Complex.I) •
            (toCMat c2HV *ᵥ matrixExpVec c2G c2c s))) := by
  let u : Fin 2 → ℂ := matrixExpVec c2G c2c s
  let H : L2d 4 := (innerSelfAdjoint unitParams).op
    ⟨c2JCLM u, c2JCLM_mem_domain u⟩
  have hJ : c2JCLM (toCLin c2G u) =
      c2FullCLM (toCMat c2V *ᵥ (toCMat c2G *ᵥ u)) := by
    rw [toCLin_apply]
    exact c2JCLM_eq_full _
  have hD : toCMat c2IntertwineDefect *ᵥ u =
      (-Complex.I) • (toCMat c2HV *ᵥ u) -
        toCMat c2V *ᵥ (toCMat c2G *ᵥ u) := by
    rw [c2IntertwineDefect_toCMat, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
  have hmapD : c2FullCLM (toCMat c2IntertwineDefect *ᵥ u) =
      (-Complex.I) • c2FullCLM (toCMat c2HV *ᵥ u) -
        c2FullCLM (toCMat c2V *ᵥ (toCMat c2G *ᵥ u)) := by
    rw [hD, map_sub, map_smul]
  have hneg : -((-Complex.I) • H) = Complex.I • H := by
    rw [neg_smul, neg_neg]
  change c2JCLM (toCLin c2G u) + Complex.I • H = _
  rw [hJ, hmapD]
  have hrhs : - ((-Complex.I) • c2FullCLM (toCMat c2HV *ᵥ u) -
        c2FullCLM (toCMat c2V *ᵥ (toCMat c2G *ᵥ u))) -
      ((-Complex.I) • H - c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u))) =
      c2FullCLM (toCMat c2V *ᵥ (toCMat c2G *ᵥ u)) + Complex.I • H := by
    have hB : c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u)) =
        (-Complex.I) • c2FullCLM (toCMat c2HV *ᵥ u) := by rw [map_smul]
    rw [hB, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_sub,
      sub_eq_add_neg, hneg]
    abel
  exact hrhs.symm

set_option maxHeartbeats 1000000 in
lemma c8_residual_decomp (s : ℝ) :
    c8MatrixResidual s =
      - c8FullCLM (toCMat c8IntertwineDefect *ᵥ matrixExpVec c8G c8c s) -
        ((-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c8JCLM (matrixExpVec c8G c8c s),
              c8JCLM_mem_domain (matrixExpVec c8G c8c s)⟩ -
          c8FullCLM ((-Complex.I) •
            (toCMat c8HV *ᵥ matrixExpVec c8G c8c s))) := by
  let u : Fin 4 → ℂ := matrixExpVec c8G c8c s
  let H : L2d 4 := (innerSelfAdjoint unitParams).op
    ⟨c8JCLM u, c8JCLM_mem_domain u⟩
  have hJ : c8JCLM (toCLin c8G u) =
      c8FullCLM (toCMat c8V *ᵥ (toCMat c8G *ᵥ u)) := by
    rw [toCLin_apply]
    exact c8JCLM_eq_full _
  have hD : toCMat c8IntertwineDefect *ᵥ u =
      (-Complex.I) • (toCMat c8HV *ᵥ u) -
        toCMat c8V *ᵥ (toCMat c8G *ᵥ u) := by
    rw [c8IntertwineDefect_toCMat, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
  have hmapD : c8FullCLM (toCMat c8IntertwineDefect *ᵥ u) =
      (-Complex.I) • c8FullCLM (toCMat c8HV *ᵥ u) -
        c8FullCLM (toCMat c8V *ᵥ (toCMat c8G *ᵥ u)) := by
    rw [hD, map_sub, map_smul]
  have hneg : -((-Complex.I) • H) = Complex.I • H := by
    rw [neg_smul, neg_neg]
  change c8JCLM (toCLin c8G u) + Complex.I • H = _
  rw [hJ, hmapD]
  have hrhs : - ((-Complex.I) • c8FullCLM (toCMat c8HV *ᵥ u) -
        c8FullCLM (toCMat c8V *ᵥ (toCMat c8G *ᵥ u))) -
      ((-Complex.I) • H - c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u))) =
      c8FullCLM (toCMat c8V *ᵥ (toCMat c8G *ᵥ u)) + Complex.I • H := by
    have hB : c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u)) =
        (-Complex.I) • c8FullCLM (toCMat c8HV *ᵥ u) := by rw [map_smul]
    rw [hB, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_sub,
      sub_eq_add_neg, hneg]
    abel
  exact hrhs.symm

lemma c2_orbit_norm_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖matrixExpVec c2G c2c (1 / 100 * x)‖ ≤ c2SharpU := by
  have hpoly := c2PolyVec_norm_le hx0 hx1
  have herr := c2_taylor_err_x hx0 hx1
  have hx7 : x ^ 7 ≤ 1 := pow_le_one₀ hx0 hx1
  have herr' : ‖matrixExpVec c2G c2c (1 / 100 * x) - c2PolyVec x‖ ≤
      (1 / 50000000 : ℝ) := by
    refine herr.trans ?_
    have hc : (0 : ℝ) ≤ 1 / 50000000 := by norm_num
    calc (1 / 50000000 : ℝ) * x ^ 7 ≤ (1 / 50000000 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hx7 hc
      _ = 1 / 50000000 := mul_one _
  have hsplit : matrixExpVec c2G c2c (1 / 100 * x) =
      c2PolyVec x + (matrixExpVec c2G c2c (1 / 100 * x) - c2PolyVec x) := by
    abel
  rw [hsplit]
  calc ‖c2PolyVec x + (matrixExpVec c2G c2c (1 / 100 * x) - c2PolyVec x)‖
      ≤ ‖c2PolyVec x‖ +
        ‖matrixExpVec c2G c2c (1 / 100 * x) - c2PolyVec x‖ := norm_add_le _ _
    _ ≤ 6 / 5 + 1 / 50000000 := add_le_add hpoly herr'
    _ ≤ 7 / 5 := by norm_num

lemma c8_orbit_norm_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖matrixExpVec c8G c8c (1 / 20 * x)‖ ≤ c8SharpU := by
  have hpoly := c8PolyVec_norm_le hx0 hx1
  have herr := c8_taylor_err_x hx0 hx1
  have hx11 : x ^ 11 ≤ 1 := pow_le_one₀ hx0 hx1
  have herr' : ‖matrixExpVec c8G c8c (1 / 20 * x) - c8PolyVec x‖ ≤
      (1 / 50000 : ℝ) := by
    refine herr.trans ?_
    have hc : (0 : ℝ) ≤ 1 / 50000 := by norm_num
    calc (1 / 50000 : ℝ) * x ^ 11 ≤ (1 / 50000 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hx11 hc
      _ = 1 / 50000 := mul_one _
  have hsplit : matrixExpVec c8G c8c (1 / 20 * x) =
      c8PolyVec x + (matrixExpVec c8G c8c (1 / 20 * x) - c8PolyVec x) := by
    abel
  rw [hsplit]
  calc ‖c8PolyVec x + (matrixExpVec c8G c8c (1 / 20 * x) - c8PolyVec x)‖
      ≤ ‖c8PolyVec x‖ +
        ‖matrixExpVec c8G c8c (1 / 20 * x) - c8PolyVec x‖ := norm_add_le _ _
    _ ≤ 3 / 2 + 1 / 50000 := add_le_add hpoly herr'
    _ ≤ 151 / 100 := by norm_num

lemma c2_fullD_le (w : Fin 2 → ℂ) :
    ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ w)‖ ≤ c2SharpD * ‖w‖ := by
  have h := hermiteSpanCLM_mulVec_norm_le c2FullOcc c2FullOcc_injective
    c2IntertwineDefect w
  have hfrob : (frobSq c2IntertwineDefect : ℝ) ≤ 311 := by
    exact_mod_cast c2IntertwineDefect_frob_bound
  have hsqrt : Real.sqrt ((2 : ℝ) * (frobSq c2IntertwineDefect : ℝ)) ≤ 25 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith⟩
  change ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ w)‖ ≤ 25 * ‖w‖
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg w)

lemma c8_fullD_le (w : Fin 4 → ℂ) :
    ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ w)‖ ≤ c8SharpD * ‖w‖ := by
  have h := hermiteSpanCLM_mulVec_norm_le c8FullOcc c8FullOcc_injective
    c8IntertwineDefect w
  have hfrob : (frobSq c8IntertwineDefect : ℝ) ≤ 1623 := by
    exact_mod_cast c8IntertwineDefect_frob_bound
  have hsqrt : Real.sqrt ((4 : ℝ) * (frobSq c8IntertwineDefect : ℝ)) ≤ 81 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith⟩
  change ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ w)‖ ≤ 81 * ‖w‖
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg w)

lemma c2_mismatch_le (v : Fin 2 → ℂ) :
    ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
        ⟨c2JCLM v, c2JCLM_mem_domain v⟩ -
      c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ v))‖ ≤ c2SharpEta * ‖v‖ :=
  c2_image_mismatch_le v

lemma c8_mismatch_le (v : Fin 4 → ℂ) :
    ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
        ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v))‖ ≤ c8SharpEta * ‖v‖ :=
  c8_image_mismatch_le v

lemma c2_residual_norm_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2MatrixResidual (1 / 100 * x)‖ ≤
      polyEval4 c2Mr x + c2SharpCres := by
  let u := matrixExpVec c2G c2c (1 / 100 * x)
  let e := u - c2PolyVec x
  have hu : ‖u‖ ≤ c2SharpU := c2_orbit_norm_at hx0 hx1
  have he : ‖e‖ ≤ c2SharpDelta * x ^ 7 := c2_taylor_err_x hx0 hx1
  have hsplitD : c2FullCLM (toCMat c2IntertwineDefect *ᵥ u) =
      c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x) +
        c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) := by
    rw [← map_add, ← Matrix.mulVec_add, show c2PolyVec x + e = u from by
      simp [e]]
  have hDpoly := c2_fullD_norm_le_Mr hx0 hx1
  have hDe : ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ e)‖ ≤
      c2SharpD * (c2SharpDelta * x ^ 7) := by
    have h := c2_fullD_le e
    exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num [c2SharpD]))
  have hE : ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
      ⟨c2JCLM u, c2JCLM_mem_domain u⟩ -
      c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u))‖ ≤
      c2SharpEta * c2SharpU := by
    exact (c2_mismatch_le u).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num [c2SharpEta]))
  rw [c2_residual_decomp]
  calc ‖- c2FullCLM (toCMat c2IntertwineDefect *ᵥ u) -
        ((-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c2JCLM u, c2JCLM_mem_domain u⟩ -
          c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u)))‖
      = ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ u) +
          ((-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c2JCLM u, c2JCLM_mem_domain u⟩ -
          c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u)))‖ :=
        norm_neg_sub_eq_add _ _
    _ ≤ ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ u)‖ +
        ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c2JCLM u, c2JCLM_mem_domain u⟩ -
          c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u))‖ := norm_add_le _ _
    _ ≤ (‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)‖ +
          ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ e)‖) +
        c2SharpEta * c2SharpU := by
        rw [hsplitD]
        exact add_le_add (norm_add_le _ _) hE
    _ ≤ (polyEval4 c2Mr x + c2SharpD * c2SharpDelta) +
        c2SharpEta * c2SharpU := by
        have hx7 : x ^ 7 ≤ 1 := pow_le_one₀ hx0 hx1
        have hdelta0 : 0 ≤ c2SharpDelta := by unfold c2SharpDelta; norm_num
        have hD0 : 0 ≤ c2SharpD := by unfold c2SharpD; norm_num
        have hx' : c2SharpDelta * x ^ 7 ≤ c2SharpDelta := by
          calc c2SharpDelta * x ^ 7 ≤ c2SharpDelta * 1 :=
                mul_le_mul_of_nonneg_left hx7 hdelta0
            _ = c2SharpDelta := mul_one _
        have hDe' : c2SharpD * (c2SharpDelta * x ^ 7) ≤
            c2SharpD * c2SharpDelta := mul_le_mul_of_nonneg_left hx' hD0
        exact add_le_add (add_le_add hDpoly (hDe.trans hDe')) le_rfl
    _ = polyEval4 c2Mr x + c2SharpCres := by
        unfold c2SharpCres; ring

lemma c8_residual_norm_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8MatrixResidual (1 / 20 * x)‖ ≤
      polyEval4 c8Mr x + c8SharpCres := by
  let u := matrixExpVec c8G c8c (1 / 20 * x)
  let e := u - c8PolyVec x
  have hu : ‖u‖ ≤ c8SharpU := c8_orbit_norm_at hx0 hx1
  have he : ‖e‖ ≤ c8SharpDelta * x ^ 11 := c8_taylor_err_x hx0 hx1
  have hsplitD : c8FullCLM (toCMat c8IntertwineDefect *ᵥ u) =
      c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x) +
        c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) := by
    rw [← map_add, ← Matrix.mulVec_add, show c8PolyVec x + e = u from by
      simp [e]]
  have hDpoly := c8_fullD_norm_le_Mr hx0 hx1
  have hDe : ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ e)‖ ≤
      c8SharpD * (c8SharpDelta * x ^ 11) := by
    have h := c8_fullD_le e
    exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num [c8SharpD]))
  have hE : ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
      ⟨c8JCLM u, c8JCLM_mem_domain u⟩ -
      c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u))‖ ≤
      c8SharpEta * c8SharpU := by
    exact (c8_mismatch_le u).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num [c8SharpEta]))
  rw [c8_residual_decomp]
  calc ‖- c8FullCLM (toCMat c8IntertwineDefect *ᵥ u) -
        ((-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c8JCLM u, c8JCLM_mem_domain u⟩ -
          c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u)))‖
      = ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ u) +
          ((-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c8JCLM u, c8JCLM_mem_domain u⟩ -
          c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u)))‖ :=
        norm_neg_sub_eq_add _ _
    _ ≤ ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ u)‖ +
        ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
            ⟨c8JCLM u, c8JCLM_mem_domain u⟩ -
          c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u))‖ := norm_add_le _ _
    _ ≤ (‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)‖ +
          ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ e)‖) +
        c8SharpEta * c8SharpU := by
        rw [hsplitD]
        exact add_le_add (norm_add_le _ _) hE
    _ ≤ (polyEval4 c8Mr x + c8SharpD * c8SharpDelta) +
        c8SharpEta * c8SharpU := by
        have hx11 : x ^ 11 ≤ 1 := pow_le_one₀ hx0 hx1
        have hdelta0 : 0 ≤ c8SharpDelta := by unfold c8SharpDelta; norm_num
        have hD0 : 0 ≤ c8SharpD := by unfold c8SharpD; norm_num
        have hx' : c8SharpDelta * x ^ 11 ≤ c8SharpDelta := by
          calc c8SharpDelta * x ^ 11 ≤ c8SharpDelta * 1 :=
                mul_le_mul_of_nonneg_left hx11 hdelta0
            _ = c8SharpDelta := mul_one _
        have hDe' : c8SharpD * (c8SharpDelta * x ^ 11) ≤
            c8SharpD * c8SharpDelta := mul_le_mul_of_nonneg_left hx' hD0
        exact add_le_add (add_le_add hDpoly (hDe.trans hDe')) le_rfl
    _ = polyEval4 c8Mr x + c8SharpCres := by
        unfold c8SharpCres; ring

lemma c2_residual_split_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2MatrixResidual (1 / 100 * x) -
        (- c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x))‖ ≤
      c2SharpD * (c2SharpDelta * x ^ 7) + c2SharpEta * c2SharpU := by
  let u := matrixExpVec c2G c2c (1 / 100 * x)
  let e := u - c2PolyVec x
  let E : L2d 4 := (-Complex.I) • (innerSelfAdjoint unitParams).op
      ⟨c2JCLM u, c2JCLM_mem_domain u⟩ -
    c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ u))
  have hu : u = c2PolyVec x + e := by simp [e]
  have hsplitD : c2FullCLM (toCMat c2IntertwineDefect *ᵥ u) =
      c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x) +
        c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) := by
    rw [hu, Matrix.mulVec_add, map_add]
  have hdiff : c2MatrixResidual (1 / 100 * x) -
      (- c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)) =
      - c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) - E := by
    rw [c2_residual_decomp]
    change _ = - c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) - E
    rw [hsplitD]
    have h1 : - (c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x) +
          c2FullCLM (toCMat c2IntertwineDefect *ᵥ e)) - E -
        (- c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)) =
        - c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) - E := by
      abel
    exact h1
  have he : ‖e‖ ≤ c2SharpDelta * x ^ 7 := c2_taylor_err_x hx0 hx1
  have hDe : ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ e)‖ ≤
      c2SharpD * (c2SharpDelta * x ^ 7) := by
    exact (c2_fullD_le e).trans
      (mul_le_mul_of_nonneg_left he (by norm_num [c2SharpD]))
  have hE : ‖E‖ ≤ c2SharpEta * c2SharpU := by
    have hu' : ‖u‖ ≤ c2SharpU := c2_orbit_norm_at hx0 hx1
    exact (c2_mismatch_le u).trans
      (mul_le_mul_of_nonneg_left hu' (by norm_num [c2SharpEta]))
  rw [hdiff]
  calc ‖- c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) - E‖
      = ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ e) + E‖ :=
        norm_neg_sub_eq_add _ _
    _ ≤ ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ e)‖ + ‖E‖ := norm_add_le _ _
    _ ≤ c2SharpD * (c2SharpDelta * x ^ 7) + c2SharpEta * c2SharpU :=
        add_le_add hDe hE

lemma c8_residual_split_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8MatrixResidual (1 / 20 * x) -
        (- c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x))‖ ≤
      c8SharpD * (c8SharpDelta * x ^ 11) + c8SharpEta * c8SharpU := by
  let u := matrixExpVec c8G c8c (1 / 20 * x)
  let e := u - c8PolyVec x
  let E : L2d 4 := (-Complex.I) • (innerSelfAdjoint unitParams).op
      ⟨c8JCLM u, c8JCLM_mem_domain u⟩ -
    c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ u))
  have hu : u = c8PolyVec x + e := by simp [e]
  have hsplitD : c8FullCLM (toCMat c8IntertwineDefect *ᵥ u) =
      c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x) +
        c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) := by
    rw [hu, Matrix.mulVec_add, map_add]
  have hdiff : c8MatrixResidual (1 / 20 * x) -
      (- c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)) =
      - c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) - E := by
    rw [c8_residual_decomp]
    change _ = - c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) - E
    rw [hsplitD]
    have h1 : - (c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x) +
          c8FullCLM (toCMat c8IntertwineDefect *ᵥ e)) - E -
        (- c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)) =
        - c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) - E := by
      abel
    exact h1
  have he : ‖e‖ ≤ c8SharpDelta * x ^ 11 := c8_taylor_err_x hx0 hx1
  have hDe : ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ e)‖ ≤
      c8SharpD * (c8SharpDelta * x ^ 11) := by
    exact (c8_fullD_le e).trans
      (mul_le_mul_of_nonneg_left he (by norm_num [c8SharpD]))
  have hE : ‖E‖ ≤ c8SharpEta * c8SharpU := by
    have hu' : ‖u‖ ≤ c8SharpU := c8_orbit_norm_at hx0 hx1
    exact (c8_mismatch_le u).trans
      (mul_le_mul_of_nonneg_left hu' (by norm_num [c8SharpEta]))
  rw [hdiff]
  calc ‖- c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) - E‖
      = ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ e) + E‖ :=
        norm_neg_sub_eq_add _ _
    _ ≤ ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ e)‖ + ‖E‖ := norm_add_le _ _
    _ ≤ c8SharpD * (c8SharpDelta * x ^ 11) + c8SharpEta * c8SharpU :=
        add_le_add hDe hE

lemma c2_poly_path_norm (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2FullCLM (toCMat c2V *ᵥ c2PolyVec x)‖ ≤
      c2SharpV * c2SharpPolyU := by
  have hJ : c2FullCLM (toCMat c2V *ᵥ c2PolyVec x) = c2JCLM (c2PolyVec x) :=
    (c2JCLM_eq_full (c2PolyVec x)).symm
  rw [hJ]
  calc ‖c2JCLM (c2PolyVec x)‖ ≤ 2 * ‖c2PolyVec x‖ :=
        c2JCLM_norm_le_two _
    _ ≤ 2 * (6 / 5) := by
        exact mul_le_mul_of_nonneg_left (c2PolyVec_norm_le hx0 hx1) (by norm_num)
    _ = c2SharpV * c2SharpPolyU := by norm_num [c2SharpV, c2SharpPolyU]

lemma c8_poly_path_norm (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8FullCLM (toCMat c8V *ᵥ c8PolyVec x)‖ ≤
      c8SharpV * c8SharpPolyU := by
  have hJ : c8FullCLM (toCMat c8V *ᵥ c8PolyVec x) = c8JCLM (c8PolyVec x) :=
    (c8JCLM_eq_full (c8PolyVec x)).symm
  rw [hJ]
  calc ‖c8JCLM (c8PolyVec x)‖ ≤ 3 * ‖c8PolyVec x‖ :=
        c8JCLM_norm_le_three _
    _ ≤ 3 * (3 / 2) := by
        exact mul_le_mul_of_nonneg_left (c8PolyVec_norm_le hx0 hx1) (by norm_num)
    _ = c8SharpV * c8SharpPolyU := by norm_num [c8SharpV, c8SharpPolyU]

set_option maxHeartbeats 1000000 in
lemma c2_path_diff_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖conjL2 4 (c2MatrixPath (1 / 100 * (1 - x))) -
        conjL2 4 (c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x)))‖ ≤
      c2SharpV * (c2SharpDelta * (1 - x) ^ 7) := by
  let u := matrixExpVec c2G c2c (1 / 100 * (1 - x))
  let e := u - c2PolyVec (1 - x)
  have hJ : c2JCLM u = c2FullCLM (toCMat c2V *ᵥ u) := c2JCLM_eq_full u
  have hsub : c2FullCLM (toCMat c2V *ᵥ u) -
      c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x)) =
      c2FullCLM (toCMat c2V *ᵥ e) := by
    rw [← map_sub, ← Matrix.mulVec_sub]
  have hdiff : conjL2 4 (c2MatrixPath (1 / 100 * (1 - x))) -
      conjL2 4 (c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x))) =
      conjL2 4 (c2FullCLM (toCMat c2V *ᵥ e)) := by
    rw [← conjL2_sub]
    apply congrArg (conjL2 4)
    change c2JCLM u - c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x)) = _
    rw [hJ]
    exact hsub
  rw [hdiff, norm_conjL2]
  have hJ' : c2FullCLM (toCMat c2V *ᵥ e) = c2JCLM e :=
    (c2JCLM_eq_full e).symm
  rw [hJ']
  have h1x0 : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have he : ‖e‖ ≤ c2SharpDelta * (1 - x) ^ 7 :=
    c2_taylor_err_x h1x0 h1x1
  calc ‖c2JCLM e‖ ≤ 2 * ‖e‖ := c2JCLM_norm_le_two e
    _ ≤ 2 * (c2SharpDelta * (1 - x) ^ 7) :=
        mul_le_mul_of_nonneg_left he (by norm_num)
    _ = c2SharpV * (c2SharpDelta * (1 - x) ^ 7) := by
        norm_num [c2SharpV]

set_option maxHeartbeats 1000000 in
lemma c8_path_diff_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖conjL2 4 (c8MatrixPath (1 / 20 * (1 - x))) -
        conjL2 4 (c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x)))‖ ≤
      c8SharpV * (c8SharpDelta * (1 - x) ^ 11) := by
  let u := matrixExpVec c8G c8c (1 / 20 * (1 - x))
  let e := u - c8PolyVec (1 - x)
  have hJ : c8JCLM u = c8FullCLM (toCMat c8V *ᵥ u) := c8JCLM_eq_full u
  have hsub : c8FullCLM (toCMat c8V *ᵥ u) -
      c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x)) =
      c8FullCLM (toCMat c8V *ᵥ e) := by
    rw [← map_sub, ← Matrix.mulVec_sub]
  have hdiff : conjL2 4 (c8MatrixPath (1 / 20 * (1 - x))) -
      conjL2 4 (c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x))) =
      conjL2 4 (c8FullCLM (toCMat c8V *ᵥ e)) := by
    rw [← conjL2_sub]
    apply congrArg (conjL2 4)
    change c8JCLM u - c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x)) = _
    rw [hJ]
    exact hsub
  rw [hdiff, norm_conjL2]
  have hJ' : c8FullCLM (toCMat c8V *ᵥ e) = c8JCLM e :=
    (c8JCLM_eq_full e).symm
  rw [hJ']
  have h1x0 : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have he : ‖e‖ ≤ c8SharpDelta * (1 - x) ^ 11 :=
    c8_taylor_err_x h1x0 h1x1
  calc ‖c8JCLM e‖ ≤ 3 * ‖e‖ := c8JCLM_norm_le_three e
    _ ≤ 3 * (c8SharpDelta * (1 - x) ^ 11) :=
        mul_le_mul_of_nonneg_left he (by norm_num)
    _ = c8SharpV * (c8SharpDelta * (1 - x) ^ 11) := by
        norm_num [c8SharpV]

/-! ## Polynomial integration on the unit interval -/

lemma integral_pow_zero_left (n : ℕ) (a : ℝ) :
    ∫ x in (0 : ℝ)..a, x ^ n = a ^ (n + 1) / ((n : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
    intro x hx
    have h := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    have hval : ((↑(n + 1) : ℝ) * x ^ (n + 1 - 1)) / ((n : ℝ) + 1) = x ^ n := by
      have hn : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hn]
      have hcast : ((↑(n + 1) : ℝ) = (n : ℝ) + 1) := by push_cast; ring
      rw [hcast]
      field_simp
    convert h using 1
    exact hval.symm
  have hint : IntervalIntegrable (fun x : ℝ => x ^ n) MeasureTheory.volume 0 a :=
    (continuous_pow n).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) = 0 := by
    rw [zero_pow (Nat.succ_ne_zero n), zero_div]
  rw [h0, sub_zero]

lemma integral_pow_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n = (1 : ℝ) / ((n : ℝ) + 1) := by
  simpa using integral_pow_zero_left n 1

lemma integral_polyEval4 (m : Fin 4 → ℚ) :
    ∫ x in (0 : ℝ)..1, polyEval4 m x =
      ∑ i : Fin 4, (m i : ℝ) / ((i : ℝ) + 1) := by
  unfold polyEval4
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul, integral_pow_zero_one]
    ring
  · intro i hi
    exact (continuous_const.mul (continuous_pow (i : ℕ))).intervalIntegrable 0 1

lemma integral_polyEval4_one_sub (m : Fin 4 → ℚ) :
    ∫ x in (0 : ℝ)..1, polyEval4 m x * (1 - x) =
      ∑ i : Fin 4, (m i : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  have hfun : (fun x : ℝ => polyEval4 m x * (1 - x)) =
      fun x : ℝ => ∑ i : Fin 4,
        (m i : ℝ) * (x ^ (i : ℕ) * (1 - x)) := by
    funext x
    unfold polyEval4
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hfun, intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul]
    have hsub : (fun x : ℝ => x ^ (i : ℕ) * (1 - x)) =
        fun x : ℝ => x ^ (i : ℕ) - x ^ ((i : ℕ) + 1) := by
      funext x; rw [pow_succ]; ring
    rw [hsub, intervalIntegral.integral_sub]
    · rw [integral_pow_zero_one, integral_pow_zero_one]
      have hcast : ((i : ℕ) + 1 : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((↑((i : ℕ) + 1) : ℝ) + 1) = (i : ℝ) + 2 := by push_cast; ring
      rw [hcast, hcast2]
      field_simp
      ring
    · exact (continuous_pow _).intervalIntegrable 0 1
    · exact (continuous_pow _).intervalIntegrable 0 1
  · intro i hi
    have hci : Continuous (fun x : ℝ => (m i : ℝ) * (x ^ (i : ℕ) * (1 - x))) := by
      fun_prop
    exact hci.intervalIntegrable 0 1

lemma integral_pow_mul_one_sub_pow (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ j =
      ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) /
        (Nat.factorial (i + j + 1) : ℝ) := by
  induction j generalizing i with
  | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [integral_pow_zero_one]
      have hsucc : (Nat.factorial (i + 1) : ℝ) = ((i : ℝ) + 1) * (Nat.factorial i : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hsucc]
      field_simp
  | succ j ih =>
      let F : ℝ → ℝ := fun x => x ^ (i + 1) * (1 - x) ^ (j + 1)
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (((i : ℝ) + 1) * (x ^ i * (1 - x) ^ (j + 1)) -
            ((j : ℝ) + 1) * (x ^ (i + 1) * (1 - x) ^ j)) x := by
        intro x hx
        have hp1 : HasDerivAt (fun y : ℝ => y ^ (i + 1)) (((i : ℝ) + 1) * x ^ i) x := by
          simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
            (hasDerivAt_pow (i + 1) x)
        have hq : HasDerivAt (fun y : ℝ => (1 - y) ^ (j + 1))
            (-((j : ℝ) + 1) * (1 - x) ^ j) x := by
          have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
          have h2 := (hasDerivAt_pow (j + 1) (1 - x)).comp x h1
          convert h2 using 1
          have hj : j + 1 - 1 = j := Nat.add_sub_cancel j 1
          rw [hj]
          push_cast
          ring
        have hprod := hp1.mul hq
        have hF : HasDerivAt F
            (((i : ℝ) + 1) * x ^ i * (1 - x) ^ (j + 1) +
              x ^ (i + 1) * (-((j : ℝ) + 1) * (1 - x) ^ j)) x := by
          change HasDerivAt (fun y : ℝ => y ^ (i + 1) * (1 - y) ^ (j + 1)) _ x
          exact hprod
        convert hF using 1
        ring
      have hc1 : Continuous (fun x : ℝ => ((i : ℝ) + 1) *
          (x ^ i * (1 - x) ^ (j + 1))) := by
        fun_prop
      have hc2 : Continuous (fun x : ℝ => ((j : ℝ) + 1) *
          (x ^ (i + 1) * (1 - x) ^ j)) := by
        fun_prop
      have hint : IntervalIntegrable
          (fun x : ℝ => ((i : ℝ) + 1) * (x ^ i * (1 - x) ^ (j + 1)) -
            ((j : ℝ) + 1) * (x ^ (i + 1) * (1 - x) ^ j))
          MeasureTheory.volume 0 1 := by
        exact (hc1.sub hc2).intervalIntegrable 0 1
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hzero_val : F 1 - F 0 = 0 := by
        unfold F
        have h1 : (1 : ℝ) ^ (i + 1) * (1 - 1) ^ (j + 1) = 0 := by
          rw [sub_self, zero_pow (Nat.succ_ne_zero j), mul_zero]
        have h0 : (0 : ℝ) ^ (i + 1) * (1 - 0) ^ (j + 1) = 0 := by
          rw [zero_pow (Nat.succ_ne_zero i), zero_mul]
        rw [h1, h0, sub_zero]
      rw [hzero_val] at hFTC
      have hsplit : ∫ x in (0 : ℝ)..1,
            (((i : ℝ) + 1) * (x ^ i * (1 - x) ^ (j + 1)) -
              ((j : ℝ) + 1) * (x ^ (i + 1) * (1 - x) ^ j)) =
          ((i : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ (j + 1)) -
            ((j : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ (i + 1) * (1 - x) ^ j) := by
        rw [intervalIntegral.integral_sub]
        · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        · exact hc1.intervalIntegrable 0 1
        · exact hc2.intervalIntegrable 0 1
      rw [hsplit] at hFTC
      have hrec : ((i : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ (j + 1)) =
          ((j : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ (i + 1) * (1 - x) ^ j) := by
        linarith
      have hden : (Nat.factorial (i + j + 2) : ℝ) ≠ 0 := by positivity
      have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hi1
      rw [hrec, ih (i + 1)]
      have hgoal : ((i : ℝ) + 1) *
            (((Nat.factorial i : ℝ) * (Nat.factorial (j + 1) : ℝ)) /
              (Nat.factorial (i + (j + 1) + 1) : ℝ)) =
          ((j : ℝ) + 1) *
            (((Nat.factorial (i + 1) : ℝ) * (Nat.factorial j : ℝ)) /
              (Nat.factorial ((i + 1) + j + 1) : ℝ)) := by
        have hden_eq : i + (j + 1) + 1 = (i + 1) + j + 1 := by omega
        have hfi : (Nat.factorial (i + 1) : ℝ) =
            ((i : ℝ) + 1) * (Nat.factorial i : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfj : (Nat.factorial (j + 1) : ℝ) =
            ((j : ℝ) + 1) * (Nat.factorial j : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hden_eq, hfi, hfj]
        field_simp
      exact hgoal.symm

lemma integral_polyEval4_tri (p q : Fin 4 → ℚ) :
    ∫ x in (0 : ℝ)..1,
      (∫ y in (0 : ℝ)..(1 - x), polyEval4 q y) * polyEval4 p x =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (p i : ℝ) * (q j : ℝ) *
          ((Nat.factorial (i : ℕ) : ℝ) * (Nat.factorial (j : ℕ) : ℝ)) /
            (Nat.factorial ((i : ℕ) + (j : ℕ) + 2) : ℝ) := by
  rw [Finset.sum_comm]
  -- rewrite inner integral using `integral_pow_mul_one_sub_pow`
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..(1 - x), polyEval4 q y =
        ∑ j : Fin 4, (q j : ℝ) * (1 - x) ^ ((j : ℕ) + 1) / ((j : ℝ) + 1) := by
    intro x
    unfold polyEval4
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      have h1 : (∫ y in (0 : ℝ)..(1 - x), y ^ (j : ℕ)) =
          (1 - x) ^ ((j : ℕ) + 1) / ((j : ℝ) + 1) := by
        simpa using integral_pow_zero_left (j : ℕ) (1 - x)
      rw [h1]
      ring
    · intro j hj
      exact (continuous_const.mul (continuous_pow (j : ℕ))).intervalIntegrable 0 (1 - x)
  simp_rw [hinner]
  have hprod : ∀ x : ℝ,
      (∑ j : Fin 4, (q j : ℝ) * (1 - x) ^ ((j : ℕ) + 1) / ((j : ℝ) + 1)) *
        polyEval4 p x =
      ∑ j : Fin 4, ∑ i : Fin 4,
        (p i : ℝ) * (q j : ℝ) / ((j : ℝ) + 1) *
          (x ^ (i : ℕ) * (1 - x) ^ ((j : ℕ) + 1)) := by
    intro x
    unfold polyEval4
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp_rw [hprod]
  have hsumfun : (fun x : ℝ => ∑ j : Fin 4, ∑ i : Fin 4,
        (p i : ℝ) * (q j : ℝ) / ((j : ℝ) + 1) *
          (x ^ (i : ℕ) * (1 - x) ^ ((j : ℕ) + 1))) =
      fun x : ℝ => ∑ j : Fin 4, ∑ i : Fin 4,
        ((p i : ℝ) * (q j : ℝ) / ((j : ℝ) + 1)) *
          (x ^ (i : ℕ) * (1 - x) ^ ((j : ℕ) + 1)) := by
    funext x; rfl
  rw [hsumfun]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_const_mul,
        integral_pow_mul_one_sub_pow (i : ℕ) ((j : ℕ) + 1)]
      have hfact : (Nat.factorial ((j : ℕ) + 1) : ℝ) =
          ((j : ℝ) + 1) * (Nat.factorial (j : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hden_eq : (i : ℕ) + ((j : ℕ) + 1) + 1 = (i : ℕ) + (j : ℕ) + 2 := by omega
      rw [hfact, hden_eq]
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hj1]
    · intro i hi
      have hci : Continuous (fun x : ℝ =>
          ((p i : ℝ) * (q j : ℝ) / ((j : ℝ) + 1)) *
            (x ^ (i : ℕ) * (1 - x) ^ ((j : ℕ) + 1))) := by fun_prop
      exact hci.intervalIntegrable 0 1
  · intro j hj
    have hterm : ∀ i : Fin 4, IntervalIntegrable (fun x : ℝ =>
        ((p i : ℝ) * (q j : ℝ) / ((j : ℝ) + 1)) *
          (x ^ (i : ℕ) * (1 - x) ^ ((j : ℕ) + 1))) MeasureTheory.volume 0 1 := by
      intro i
      have hci : Continuous (fun x : ℝ =>
          ((p i : ℝ) * (q j : ℝ) / ((j : ℝ) + 1)) *
            (x ^ (i : ℕ) * (1 - x) ^ ((j : ℕ) + 1))) := by fun_prop
      exact hci.intervalIntegrable 0 1
    have hsum := IntervalIntegrable.sum (s := (Finset.univ : Finset (Fin 4)))
      (fun i hi => hterm i)
    simpa [Finset.sum_apply] using hsum

/-! ## Sharp pointwise signed-charge majorants -/

noncomputable def c2MainBound (x : ℝ) : ℝ :=
  polyEval4 c2Mh x +
    ((c2SharpV * c2SharpDelta) * polyEval4 c2Mr x +
      ((c2SharpV * c2SharpDelta * c2SharpCres) +
        ((c2SharpV * c2SharpPolyU * c2SharpD * c2SharpDelta) * x ^ 7 +
          (c2SharpV * c2SharpPolyU * c2SharpEta * c2SharpU))))

noncomputable def c8MainBound (x : ℝ) : ℝ :=
  polyEval4 c8Mh x +
    ((c8SharpV * c8SharpDelta) * polyEval4 c8Mr x +
      ((c8SharpV * c8SharpDelta * c8SharpCres) +
        ((c8SharpV * c8SharpPolyU * c8SharpD * c8SharpDelta) * x ^ 11 +
          (c8SharpV * c8SharpPolyU * c8SharpEta * c8SharpU))))

lemma c2_inner_poly_eq (x : ℝ) :
    ⟪conjL2 4 (c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x))),
      - c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)⟫_ℂ =
      c2HPoly x := by
  rw [show - c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x) =
      c2FullCLM (-(toCMat c2IntertwineDefect *ᵥ c2PolyVec x)) by rw [map_neg]]
  change ⟪conjL2 4 (hermiteSpanCLM c2FullOcc
      (toCMat c2V *ᵥ c2PolyVec (1 - x))),
    hermiteSpanCLM c2FullOcc
      (-(toCMat c2IntertwineDefect *ᵥ c2PolyVec x))⟫_ℂ = c2HPoly x
  rw [inner_conjL2_hermiteSpan c2FullOcc c2FullOcc_injective]
  have hneg : -(toCMat c2IntertwineDefect *ᵥ c2PolyVec x) =
      (-toCMat c2IntertwineDefect) *ᵥ c2PolyVec x := by
    rw [Matrix.neg_mulVec]
  rw [hneg]
  exact c2_main_poly_eq_HPoly x

lemma c8_inner_poly_eq (x : ℝ) :
    ⟪conjL2 4 (c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x))),
      - c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)⟫_ℂ =
      c8HPoly x := by
  rw [show - c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x) =
      c8FullCLM (-(toCMat c8IntertwineDefect *ᵥ c8PolyVec x)) by rw [map_neg]]
  change ⟪conjL2 4 (hermiteSpanCLM c8FullOcc
      (toCMat c8V *ᵥ c8PolyVec (1 - x))),
    hermiteSpanCLM c8FullOcc
      (-(toCMat c8IntertwineDefect *ᵥ c8PolyVec x))⟫_ℂ = c8HPoly x
  rw [inner_conjL2_hermiteSpan c8FullOcc c8FullOcc_injective]
  have hneg : -(toCMat c8IntertwineDefect *ᵥ c8PolyVec x) =
      (-toCMat c8IntertwineDefect) *ᵥ c8PolyVec x := by
    rw [Matrix.neg_mulVec]
  rw [hneg]
  exact c8_main_poly_eq_HPoly x

set_option maxHeartbeats 1000000 in
lemma c2_inner_norm_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖⟪conjL2 4 (c2MatrixPath (1 / 100 * (1 - x))),
      c2MatrixResidual (1 / 100 * x)⟫_ℂ‖ ≤ c2MainBound x := by
  let A : L2d 4 := conjL2 4 (c2MatrixPath (1 / 100 * (1 - x)))
  let B : L2d 4 := c2MatrixResidual (1 / 100 * x)
  let A0 : L2d 4 := conjL2 4
    (c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x)))
  let B0 : L2d 4 := - c2FullCLM
    (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)
  have hsplit : ⟪A, B⟫_ℂ = ⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ + ⟪A - A0, B⟫_ℂ := by
    have hA : A0 + (A - A0) = A := by abel
    have hB : B0 + (B - B0) = B := by abel
    calc ⟪A, B⟫_ℂ = ⟪A0 + (A - A0), B⟫_ℂ := by rw [hA]
      _ = ⟪A0, B⟫_ℂ + ⟪A - A0, B⟫_ℂ := inner_add_left _ _ _
      _ = ⟪A0, B0 + (B - B0)⟫_ℂ + ⟪A - A0, B⟫_ℂ := by rw [hB]
      _ = (⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ) + ⟪A - A0, B⟫_ℂ := by
          rw [inner_add_right]
  have hpoly : ⟪A0, B0⟫_ℂ = c2HPoly x := c2_inner_poly_eq x
  have hMh : ‖⟪A0, B0⟫_ℂ‖ ≤ polyEval4 c2Mh x := by
    rw [hpoly]
    exact c2_norm_HPoly_le_Mh hx0 hx1
  have hpathdiff : ‖A - A0‖ ≤ c2SharpV * c2SharpDelta := by
    have h := c2_path_diff_at hx0 hx1
    have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x7 : (1 - x) ^ 7 ≤ 1 := pow_le_one₀ h1x0 (by linarith)
    have hδ0 : 0 ≤ c2SharpDelta := by unfold c2SharpDelta; norm_num
    have hV0 : 0 ≤ c2SharpV := by unfold c2SharpV; norm_num
    calc ‖A - A0‖ ≤ c2SharpV * (c2SharpDelta * (1 - x) ^ 7) := h
      _ = c2SharpV * c2SharpDelta * (1 - x) ^ 7 := by ring
      _ ≤ c2SharpV * c2SharpDelta * 1 := by
          exact mul_le_mul_of_nonneg_left h1x7 (mul_nonneg hV0 hδ0)
      _ = c2SharpV * c2SharpDelta := mul_one _
  have hres : ‖B‖ ≤ polyEval4 c2Mr x + c2SharpCres :=
    c2_residual_norm_at hx0 hx1
  have hterm1 : ‖⟪A - A0, B⟫_ℂ‖ ≤
      c2SharpV * c2SharpDelta * (polyEval4 c2Mr x + c2SharpCres) := by
    calc ‖⟪A - A0, B⟫_ℂ‖ ≤ ‖A - A0‖ * ‖B‖ := norm_inner_le_norm _ _
      _ ≤ (c2SharpV * c2SharpDelta) *
          (polyEval4 c2Mr x + c2SharpCres) :=
        mul_le_mul hpathdiff hres (norm_nonneg _)
          (mul_nonneg (by norm_num [c2SharpV]) (by norm_num [c2SharpDelta]))
  have hA0 : ‖A0‖ ≤ c2SharpV * c2SharpPolyU := by
    change ‖conjL2 4 (c2FullCLM (toCMat c2V *ᵥ c2PolyVec (1 - x)))‖ ≤ _
    rw [norm_conjL2]
    exact c2_poly_path_norm (1 - x) (by linarith) (by linarith)
  have hsplitB : ‖B - B0‖ ≤
      c2SharpD * (c2SharpDelta * x ^ 7) + c2SharpEta * c2SharpU :=
    c2_residual_split_at hx0 hx1
  have hterm2 : ‖⟪A0, B - B0⟫_ℂ‖ ≤
      c2SharpV * c2SharpPolyU *
        (c2SharpD * c2SharpDelta * x ^ 7 + c2SharpEta * c2SharpU) := by
    calc ‖⟪A0, B - B0⟫_ℂ‖ ≤ ‖A0‖ * ‖B - B0‖ := norm_inner_le_norm _ _
      _ ≤ (c2SharpV * c2SharpPolyU) *
          (c2SharpD * (c2SharpDelta * x ^ 7) + c2SharpEta * c2SharpU) :=
        mul_le_mul hA0 hsplitB (norm_nonneg _)
          (mul_nonneg (by norm_num [c2SharpV]) (by norm_num [c2SharpPolyU]))
      _ = c2SharpV * c2SharpPolyU *
          (c2SharpD * c2SharpDelta * x ^ 7 + c2SharpEta * c2SharpU) := by ring
  calc ‖⟪A, B⟫_ℂ‖
      = ‖⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ + ⟪A - A0, B⟫_ℂ‖ := by rw [hsplit]
    _ ≤ ‖⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ‖ + ‖⟪A - A0, B⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖⟪A0, B0⟫_ℂ‖ + ‖⟪A0, B - B0⟫_ℂ‖ + ‖⟪A - A0, B⟫_ℂ‖ := by
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ polyEval4 c2Mh x +
          c2SharpV * c2SharpPolyU *
            (c2SharpD * c2SharpDelta * x ^ 7 + c2SharpEta * c2SharpU) +
          c2SharpV * c2SharpDelta * (polyEval4 c2Mr x + c2SharpCres) := by
        exact add_le_add (add_le_add hMh hterm2) hterm1
    _ = c2MainBound x := by
        unfold c2MainBound; ring

set_option maxHeartbeats 1000000 in
lemma c8_inner_norm_at {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖⟪conjL2 4 (c8MatrixPath (1 / 20 * (1 - x))),
      c8MatrixResidual (1 / 20 * x)⟫_ℂ‖ ≤ c8MainBound x := by
  let A : L2d 4 := conjL2 4 (c8MatrixPath (1 / 20 * (1 - x)))
  let B : L2d 4 := c8MatrixResidual (1 / 20 * x)
  let A0 : L2d 4 := conjL2 4
    (c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x)))
  let B0 : L2d 4 := - c8FullCLM
    (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)
  have hsplit : ⟪A, B⟫_ℂ = ⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ + ⟪A - A0, B⟫_ℂ := by
    have hA : A0 + (A - A0) = A := by abel
    have hB : B0 + (B - B0) = B := by abel
    calc ⟪A, B⟫_ℂ = ⟪A0 + (A - A0), B⟫_ℂ := by rw [hA]
      _ = ⟪A0, B⟫_ℂ + ⟪A - A0, B⟫_ℂ := inner_add_left _ _ _
      _ = ⟪A0, B0 + (B - B0)⟫_ℂ + ⟪A - A0, B⟫_ℂ := by rw [hB]
      _ = (⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ) + ⟪A - A0, B⟫_ℂ := by
          rw [inner_add_right]
  have hpoly : ⟪A0, B0⟫_ℂ = c8HPoly x := c8_inner_poly_eq x
  have hMh : ‖⟪A0, B0⟫_ℂ‖ ≤ polyEval4 c8Mh x := by
    rw [hpoly]
    exact c8_norm_HPoly_le_Mh hx0 hx1
  have hpathdiff : ‖A - A0‖ ≤ c8SharpV * c8SharpDelta := by
    have h := c8_path_diff_at hx0 hx1
    have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x11 : (1 - x) ^ 11 ≤ 1 := pow_le_one₀ h1x0 (by linarith)
    have hδ0 : 0 ≤ c8SharpDelta := by unfold c8SharpDelta; norm_num
    have hV0 : 0 ≤ c8SharpV := by unfold c8SharpV; norm_num
    calc ‖A - A0‖ ≤ c8SharpV * (c8SharpDelta * (1 - x) ^ 11) := h
      _ = c8SharpV * c8SharpDelta * (1 - x) ^ 11 := by ring
      _ ≤ c8SharpV * c8SharpDelta * 1 := by
          exact mul_le_mul_of_nonneg_left h1x11 (mul_nonneg hV0 hδ0)
      _ = c8SharpV * c8SharpDelta := mul_one _
  have hres : ‖B‖ ≤ polyEval4 c8Mr x + c8SharpCres :=
    c8_residual_norm_at hx0 hx1
  have hterm1 : ‖⟪A - A0, B⟫_ℂ‖ ≤
      c8SharpV * c8SharpDelta * (polyEval4 c8Mr x + c8SharpCres) := by
    calc ‖⟪A - A0, B⟫_ℂ‖ ≤ ‖A - A0‖ * ‖B‖ := norm_inner_le_norm _ _
      _ ≤ (c8SharpV * c8SharpDelta) *
          (polyEval4 c8Mr x + c8SharpCres) :=
        mul_le_mul hpathdiff hres (norm_nonneg _)
          (mul_nonneg (by norm_num [c8SharpV]) (by norm_num [c8SharpDelta]))
  have hA0 : ‖A0‖ ≤ c8SharpV * c8SharpPolyU := by
    change ‖conjL2 4 (c8FullCLM (toCMat c8V *ᵥ c8PolyVec (1 - x)))‖ ≤ _
    rw [norm_conjL2]
    exact c8_poly_path_norm (1 - x) (by linarith) (by linarith)
  have hsplitB : ‖B - B0‖ ≤
      c8SharpD * (c8SharpDelta * x ^ 11) + c8SharpEta * c8SharpU :=
    c8_residual_split_at hx0 hx1
  have hterm2 : ‖⟪A0, B - B0⟫_ℂ‖ ≤
      c8SharpV * c8SharpPolyU *
        (c8SharpD * c8SharpDelta * x ^ 11 + c8SharpEta * c8SharpU) := by
    calc ‖⟪A0, B - B0⟫_ℂ‖ ≤ ‖A0‖ * ‖B - B0‖ := norm_inner_le_norm _ _
      _ ≤ (c8SharpV * c8SharpPolyU) *
          (c8SharpD * (c8SharpDelta * x ^ 11) + c8SharpEta * c8SharpU) :=
        mul_le_mul hA0 hsplitB (norm_nonneg _)
          (mul_nonneg (by norm_num [c8SharpV]) (by norm_num [c8SharpPolyU]))
      _ = c8SharpV * c8SharpPolyU *
          (c8SharpD * c8SharpDelta * x ^ 11 + c8SharpEta * c8SharpU) := by ring
  calc ‖⟪A, B⟫_ℂ‖
      = ‖⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ + ⟪A - A0, B⟫_ℂ‖ := by rw [hsplit]
    _ ≤ ‖⟪A0, B0⟫_ℂ + ⟪A0, B - B0⟫_ℂ‖ + ‖⟪A - A0, B⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖⟪A0, B0⟫_ℂ‖ + ‖⟪A0, B - B0⟫_ℂ‖ + ‖⟪A - A0, B⟫_ℂ‖ := by
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ polyEval4 c8Mh x +
          c8SharpV * c8SharpPolyU *
            (c8SharpD * c8SharpDelta * x ^ 11 + c8SharpEta * c8SharpU) +
          c8SharpV * c8SharpDelta * (polyEval4 c8Mr x + c8SharpCres) := by
        exact add_le_add (add_le_add hMh hterm2) hterm1
    _ = c8MainBound x := by
        unfold c8MainBound; ring

/-! ## Evaluating the majorant integrals -/

lemma continuous_polyEval4 (m : Fin 4 → ℚ) : Continuous (polyEval4 m) := by
  unfold polyEval4
  exact continuous_finset_sum _ fun i hi =>
    continuous_const.mul (continuous_pow (i : ℕ))

lemma integral_polyEval4_c2Mr :
    ∫ x in (0 : ℝ)..1, polyEval4 c2Mr x = 2263 / 1000 := by
  rw [integral_polyEval4, Fin.sum_univ_four]
  simp [c2Mr, Matrix.cons_val_two]
  norm_num

lemma integral_polyEval4_c2Mh :
    ∫ x in (0 : ℝ)..1, polyEval4 c2Mh x = 3699 / 50000 := by
  rw [integral_polyEval4, Fin.sum_univ_four]
  simp [c2Mh, Matrix.cons_val_two]
  norm_num

lemma integral_polyEval4_c8Mr :
    ∫ x in (0 : ℝ)..1, polyEval4 c8Mr x = 153548381 / 120000000 := by
  rw [integral_polyEval4, Fin.sum_univ_four]
  simp [c8Mr, Matrix.cons_val_two]
  norm_num

lemma integral_polyEval4_c8Mh :
    ∫ x in (0 : ℝ)..1, polyEval4 c8Mh x = 7587649 / 240000000 := by
  rw [integral_polyEval4, Fin.sum_univ_four]
  simp [c8Mh, Matrix.cons_val_two]
  norm_num

lemma integral_pow_seven_zero_one :
    ∫ x in (0 : ℝ)..1, x ^ 7 = (1 : ℝ) / 8 := by
  have h := integral_pow_zero_one 7
  have h7 : ((7 : ℕ) : ℝ) + 1 = 8 := by norm_num
  rw [h7] at h
  exact h

lemma integral_pow_eleven_zero_one :
    ∫ x in (0 : ℝ)..1, x ^ 11 = (1 : ℝ) / 12 := by
  have h := integral_pow_zero_one 11
  have h11 : ((11 : ℕ) : ℝ) + 1 = 12 := by norm_num
  rw [h11] at h
  exact h

lemma integral_c2MainBound :
    ∫ x in (0 : ℝ)..1, c2MainBound x =
      18505140130173 / 250000000000000 := by
  unfold c2MainBound
  have hcMh : Continuous (fun x : ℝ => polyEval4 c2Mh x) := continuous_polyEval4 c2Mh
  have hcMr : Continuous (fun x : ℝ => polyEval4 c2Mr x) := continuous_polyEval4 c2Mr
  have hcE : Continuous (fun x : ℝ => x ^ 7) := continuous_pow 7
  have hiMh : IntervalIntegrable (fun x : ℝ => polyEval4 c2Mh x)
      MeasureTheory.volume 0 1 := hcMh.intervalIntegrable 0 1
  have hiMr : IntervalIntegrable (fun x : ℝ =>
      (c2SharpV * c2SharpDelta) * polyEval4 c2Mr x)
      MeasureTheory.volume 0 1 :=
    (Continuous.mul (continuous_const : Continuous fun _ : ℝ => c2SharpV * c2SharpDelta)
      hcMr).intervalIntegrable 0 1
  have hiCres : IntervalIntegrable (fun _ : ℝ =>
      c2SharpV * c2SharpDelta * c2SharpCres) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hiE : IntervalIntegrable (fun x : ℝ =>
      (c2SharpV * c2SharpPolyU * c2SharpD * c2SharpDelta) * x ^ 7)
      MeasureTheory.volume 0 1 :=
    (Continuous.mul (continuous_const :
      Continuous fun _ : ℝ => c2SharpV * c2SharpPolyU * c2SharpD * c2SharpDelta)
      hcE).intervalIntegrable 0 1
  have hiEta : IntervalIntegrable (fun _ : ℝ =>
      c2SharpV * c2SharpPolyU * c2SharpEta * c2SharpU)
      MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hiSub2 : IntervalIntegrable (fun x : ℝ =>
      (c2SharpV * c2SharpPolyU * c2SharpD * c2SharpDelta) * x ^ 7 +
        (c2SharpV * c2SharpPolyU * c2SharpEta * c2SharpU))
      MeasureTheory.volume 0 1 := hiE.add hiEta
  have hiSub : IntervalIntegrable (fun x : ℝ =>
      (c2SharpV * c2SharpDelta * c2SharpCres) +
        ((c2SharpV * c2SharpPolyU * c2SharpD * c2SharpDelta) * x ^ 7 +
          (c2SharpV * c2SharpPolyU * c2SharpEta * c2SharpU)))
      MeasureTheory.volume 0 1 := hiCres.add hiSub2
  have hiRest : IntervalIntegrable (fun x : ℝ =>
      (c2SharpV * c2SharpDelta) * polyEval4 c2Mr x +
        ((c2SharpV * c2SharpDelta * c2SharpCres) +
          ((c2SharpV * c2SharpPolyU * c2SharpD * c2SharpDelta) * x ^ 7 +
            (c2SharpV * c2SharpPolyU * c2SharpEta * c2SharpU))))
      MeasureTheory.volume 0 1 := hiMr.add hiSub
  rw [intervalIntegral.integral_add hiMh hiRest]
  rw [intervalIntegral.integral_add hiMr hiSub]
  rw [intervalIntegral.integral_add hiCres hiSub2]
  rw [intervalIntegral.integral_add hiE hiEta]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  rw [integral_polyEval4_c2Mh, integral_polyEval4_c2Mr,
    integral_pow_seven_zero_one]
  norm_num [c2SharpV, c2SharpDelta, c2SharpCres, c2SharpPolyU,
    c2SharpD, c2SharpEta, c2SharpU]

lemma integral_c8MainBound :
    ∫ x in (0 : ℝ)..1, c8MainBound x =
      1026269880473 / 30000000000000 := by
  unfold c8MainBound
  have hcMh : Continuous (fun x : ℝ => polyEval4 c8Mh x) := continuous_polyEval4 c8Mh
  have hcMr : Continuous (fun x : ℝ => polyEval4 c8Mr x) := continuous_polyEval4 c8Mr
  have hcE : Continuous (fun x : ℝ => x ^ 11) := continuous_pow 11
  have hiMh : IntervalIntegrable (fun x : ℝ => polyEval4 c8Mh x)
      MeasureTheory.volume 0 1 := hcMh.intervalIntegrable 0 1
  have hiMr : IntervalIntegrable (fun x : ℝ =>
      (c8SharpV * c8SharpDelta) * polyEval4 c8Mr x)
      MeasureTheory.volume 0 1 :=
    (Continuous.mul (continuous_const : Continuous fun _ : ℝ => c8SharpV * c8SharpDelta)
      hcMr).intervalIntegrable 0 1
  have hiCres : IntervalIntegrable (fun _ : ℝ =>
      c8SharpV * c8SharpDelta * c8SharpCres) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hiE : IntervalIntegrable (fun x : ℝ =>
      (c8SharpV * c8SharpPolyU * c8SharpD * c8SharpDelta) * x ^ 11)
      MeasureTheory.volume 0 1 :=
    (Continuous.mul (continuous_const :
      Continuous fun _ : ℝ => c8SharpV * c8SharpPolyU * c8SharpD * c8SharpDelta)
      hcE).intervalIntegrable 0 1
  have hiEta : IntervalIntegrable (fun _ : ℝ =>
      c8SharpV * c8SharpPolyU * c8SharpEta * c8SharpU)
      MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hiSub2 : IntervalIntegrable (fun x : ℝ =>
      (c8SharpV * c8SharpPolyU * c8SharpD * c8SharpDelta) * x ^ 11 +
        (c8SharpV * c8SharpPolyU * c8SharpEta * c8SharpU))
      MeasureTheory.volume 0 1 := hiE.add hiEta
  have hiSub : IntervalIntegrable (fun x : ℝ =>
      (c8SharpV * c8SharpDelta * c8SharpCres) +
        ((c8SharpV * c8SharpPolyU * c8SharpD * c8SharpDelta) * x ^ 11 +
          (c8SharpV * c8SharpPolyU * c8SharpEta * c8SharpU)))
      MeasureTheory.volume 0 1 := hiCres.add hiSub2
  have hiRest : IntervalIntegrable (fun x : ℝ =>
      (c8SharpV * c8SharpDelta) * polyEval4 c8Mr x +
        ((c8SharpV * c8SharpDelta * c8SharpCres) +
          ((c8SharpV * c8SharpPolyU * c8SharpD * c8SharpDelta) * x ^ 11 +
            (c8SharpV * c8SharpPolyU * c8SharpEta * c8SharpU))))
      MeasureTheory.volume 0 1 := hiMr.add hiSub
  rw [intervalIntegral.integral_add hiMh hiRest]
  rw [intervalIntegral.integral_add hiMr hiSub]
  rw [intervalIntegral.integral_add hiCres hiSub2]
  rw [intervalIntegral.integral_add hiE hiEta]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  rw [integral_polyEval4_c8Mh, integral_polyEval4_c8Mr,
    integral_pow_eleven_zero_one]
  norm_num [c8SharpV, c8SharpDelta, c8SharpCres, c8SharpPolyU,
    c8SharpD, c8SharpEta, c8SharpU]

/-! ## Residual polynomial majorants with the mismatch constant -/

def c2CresQ : ℚ := 173 / 10000000
def c8CresQ : ℚ := 204431 / 100000000

def c2Rpoly : Fin 4 → ℚ :=
  ![ (2291 : ℚ) / 1000 + c2CresQ, (-9 : ℚ) / 100, (51 : ℚ) / 1000, 0 ]

def c8Rpoly : Fin 4 → ℚ :=
  ![ (155573 * 101 : ℚ) / 10 ^ 7 + c8CresQ,
     (-271419 * 101 : ℚ) / 10 ^ 7,
     (412594 * 101 : ℚ) / 10 ^ 7,
     (-122819 * 101 : ℚ) / 10 ^ 7 ]

lemma c2SharpCres_eq : c2SharpCres = (c2CresQ : ℝ) := by
  unfold c2SharpCres c2SharpEta c2SharpU c2SharpD c2SharpDelta c2CresQ
  norm_num

lemma c8SharpCres_eq : c8SharpCres = (c8CresQ : ℝ) := by
  unfold c8SharpCres c8SharpEta c8SharpU c8SharpD c8SharpDelta c8CresQ
  norm_num

lemma c2Rpoly_eval (x : ℝ) :
    polyEval4 c2Rpoly x = polyEval4 c2Mr x + c2SharpCres := by
  unfold polyEval4 c2Rpoly c2Mr
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Matrix.cons_val_two, c2SharpCres_eq]
  ring

lemma c8Rpoly_eval (x : ℝ) :
    polyEval4 c8Rpoly x = polyEval4 c8Mr x + c8SharpCres := by
  unfold polyEval4 c8Rpoly c8Mr
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Matrix.cons_val_two, c8SharpCres_eq]
  ring

lemma c2_residual_norm_at' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2MatrixResidual (1 / 100 * x)‖ ≤ polyEval4 c2Rpoly x := by
  rw [c2Rpoly_eval]
  exact c2_residual_norm_at hx0 hx1

lemma c8_residual_norm_at' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8MatrixResidual (1 / 20 * x)‖ ≤ polyEval4 c8Rpoly x := by
  rw [c8Rpoly_eval]
  exact c8_residual_norm_at hx0 hx1

lemma integral_polyEval4_c2Rpoly :
    ∫ x in (0 : ℝ)..1, polyEval4 c2Rpoly x =
      2263 / 1000 + 173 / 10000000 := by
  rw [integral_polyEval4, Fin.sum_univ_four]
  simp [c2Rpoly, Matrix.cons_val_two]
  norm_num [c2CresQ]

lemma integral_polyEval4_c8Rpoly :
    ∫ x in (0 : ℝ)..1, polyEval4 c8Rpoly x =
      153548381 / 120000000 + 204431 / 100000000 := by
  rw [integral_polyEval4, Fin.sum_univ_four]
  simp [c8Rpoly, Matrix.cons_val_two]
  norm_num [c8CresQ]

lemma integral_zero_t_eq_mul {t : ℝ} (ht : t ≠ 0) (G : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..t, G s = t * ∫ x in (0 : ℝ)..1, G (t * x) := by
  have h := intervalIntegral.integral_comp_mul_left
    (f := G) (a := 0) (b := 1) (c := t) ht
  rw [show t * 0 = 0 by ring, show t * 1 = t by ring] at h
  rw [h, smul_eq_mul]
  have htne : t ≠ 0 := ht
  field_simp [htne]

lemma double_integral_eq {t : ℝ} (ht : t ≠ 0) (R : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..(t - s), R (u / t)) * R (s / t) =
      t ^ 2 * ∫ x in (0 : ℝ)..1,
        (∫ y in (0 : ℝ)..(1 - x), R y) * R x := by
  rw [integral_zero_t_eq_mul ht
    (fun s : ℝ => (∫ u in (0 : ℝ)..(t - s), R (u / t)) * R (s / t))]
  have hinner : ∀ x : ℝ,
      (∫ u in (0 : ℝ)..(t - t * x), R (u / t)) * R ((t * x) / t) =
        t * ((∫ y in (0 : ℝ)..(1 - x), R y) * R x) := by
    intro x
    have hb : t - t * x = t * (1 - x) := by ring
    rw [hb]
    have h := intervalIntegral.integral_comp_div
      (f := R) (a := 0) (b := t * (1 - x)) (c := t) ht
    rw [h]
    have h0 : (0 : ℝ) / t = 0 := by simp
    have h1 : (t * (1 - x)) / t = 1 - x := by field_simp
    have hs : (t * x) / t = x := by field_simp
    rw [h0, h1, hs, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma integral_tri_c2Rpoly :
    ∫ x in (0 : ℝ)..1,
      (∫ y in (0 : ℝ)..(1 - x), polyEval4 c2Rpoly y) * polyEval4 c2Rpoly x =
      515064442499929 / 200000000000000 := by
  rw [integral_polyEval4_tri]
  simp [Fin.sum_univ_four, c2Rpoly, Matrix.cons_val_two]
  norm_num [c2CresQ, Nat.factorial]

lemma integral_tri_c8Rpoly :
    ∫ x in (0 : ℝ)..1,
      (∫ y in (0 : ℝ)..(1 - x), polyEval4 c8Rpoly y) * polyEval4 c8Rpoly x =
      3829473050263788541 / 5040000000000000000 := by
  rw [integral_polyEval4_tri]
  simp [Fin.sum_univ_four, c8Rpoly, Matrix.cons_val_two]
  norm_num [c8CresQ, Nat.factorial]

lemma c2_Rpoly_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polyEval4 c2Rpoly x := by
  rw [c2Rpoly_eval]
  have hC : 0 ≤ c2SharpCres := by
    rw [c2SharpCres_eq]; norm_num [c2CresQ]
  exact add_nonneg (c2_Mr_nonneg hx0 hx1) hC

lemma c8_Rpoly_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polyEval4 c8Rpoly x := by
  rw [c8Rpoly_eval]
  have hC : 0 ≤ c8SharpCres := by
    rw [c8SharpCres_eq]; norm_num [c8CresQ]
  exact add_nonneg (c8_Mr_nonneg hx0 hx1) hC

lemma c2_residual_integral_le :
    ∫ s in (0 : ℝ)..(1 / 100), ‖c2MatrixResidual s‖ ≤
      (1 / 100) * (2263 / 1000 + 173 / 10000000) := by
  have ht : (1 / 100 : ℝ) ≠ 0 := by norm_num
  rw [integral_zero_t_eq_mul ht (fun s : ℝ => ‖c2MatrixResidual s‖)]
  have hleft : IntervalIntegrable
      (fun x : ℝ => ‖c2MatrixResidual ((1 / 100 : ℝ) * x)‖)
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x : ℝ =>
        ‖c2MatrixResidual ((1 / 100 : ℝ) * x)‖) :=
      (c2MatrixResidual_continuous.comp
        (continuous_const.mul continuous_id)).norm
    exact hcont.intervalIntegrable 0 1
  have hright : IntervalIntegrable
      (fun x : ℝ => polyEval4 c2Rpoly x) MeasureTheory.volume 0 1 :=
    (continuous_polyEval4 c2Rpoly).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hleft hright (fun x hx => c2_residual_norm_at' hx.1 hx.2)
  calc (1 / 100 : ℝ) * ∫ x in (0 : ℝ)..1, ‖c2MatrixResidual ((1 / 100 : ℝ) * x)‖
      ≤ (1 / 100 : ℝ) * ∫ x in (0 : ℝ)..1, polyEval4 c2Rpoly x :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (1 / 100) * (2263 / 1000 + 173 / 10000000) := by
        rw [integral_polyEval4_c2Rpoly]

lemma c8_residual_integral_le :
    ∫ s in (0 : ℝ)..(1 / 20), ‖c8MatrixResidual s‖ ≤
      (1 / 20) * (153548381 / 120000000 + 204431 / 100000000) := by
  have ht : (1 / 20 : ℝ) ≠ 0 := by norm_num
  rw [integral_zero_t_eq_mul ht (fun s : ℝ => ‖c8MatrixResidual s‖)]
  have hleft : IntervalIntegrable
      (fun x : ℝ => ‖c8MatrixResidual ((1 / 20 : ℝ) * x)‖)
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x : ℝ =>
        ‖c8MatrixResidual ((1 / 20 : ℝ) * x)‖) :=
      (c8MatrixResidual_continuous.comp
        (continuous_const.mul continuous_id)).norm
    exact hcont.intervalIntegrable 0 1
  have hright : IntervalIntegrable
      (fun x : ℝ => polyEval4 c8Rpoly x) MeasureTheory.volume 0 1 :=
    (continuous_polyEval4 c8Rpoly).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hleft hright (fun x hx => c8_residual_norm_at' hx.1 hx.2)
  calc (1 / 20 : ℝ) * ∫ x in (0 : ℝ)..1, ‖c8MatrixResidual ((1 / 20 : ℝ) * x)‖
      ≤ (1 / 20 : ℝ) * ∫ x in (0 : ℝ)..1, polyEval4 c8Rpoly x :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (1 / 20) * (153548381 / 120000000 + 204431 / 100000000) := by
        rw [integral_polyEval4_c8Rpoly]

lemma c2_double_integral_le :
    ∫ s in (0 : ℝ)..(1 / 100),
      (∫ u in (0 : ℝ)..(1 / 100 - s), ‖c2MatrixResidual u‖) *
        ‖c2MatrixResidual s‖ ≤
      (1 / 100) ^ 2 * (515064442499929 / 200000000000000) := by
  let t : ℝ := 1 / 100
  change ∫ s in (0 : ℝ)..t,
      (∫ u in (0 : ℝ)..(t - s), ‖c2MatrixResidual u‖) *
        ‖c2MatrixResidual s‖ ≤
      t ^ 2 * (515064442499929 / 200000000000000)
  have ht : t ≠ 0 := by norm_num [t]
  have htpos : 0 < t := by norm_num [t]
  have hres_cont : Continuous (fun u : ℝ => ‖c2MatrixResidual u‖) :=
    c2MatrixResidual_continuous.norm
  have hRcont : Continuous (fun u : ℝ => polyEval4 c2Rpoly (u / t)) :=
    (continuous_polyEval4 c2Rpoly).comp (continuous_id.div_const t)
  have hres_point : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖c2MatrixResidual s‖ ≤ polyEval4 c2Rpoly (s / t) := by
    intro s hs
    have hx0 : 0 ≤ s / t := div_nonneg hs.1 htpos.le
    have hx1 : s / t ≤ 1 := (div_le_one htpos).mpr hs.2
    have htx : t * (s / t) = s := by field_simp [ht]
    have h := c2_residual_norm_at' (x := s / t) hx0 hx1
    have ht' : t = 1 / 100 := rfl
    rw [ht'] at h
    rw [htx] at h
    exact h
  have hinner_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∫ u in (0 : ℝ)..(t - s), ‖c2MatrixResidual u‖ ≤
        ∫ u in (0 : ℝ)..(t - s), polyEval4 c2Rpoly (u / t) := by
    intro s hs
    have hsub : 0 ≤ t - s := by linarith [hs.2]
    apply intervalIntegral.integral_mono_on hsub
    · exact hres_cont.intervalIntegrable 0 (t - s)
    · exact hRcont.intervalIntegrable 0 (t - s)
    · intro u hu
      have hu_t : u ∈ Set.Icc (0 : ℝ) t := by
        constructor
        · exact hu.1
        · have hle : t - s ≤ t := by linarith [hs.1]
          exact le_trans hu.2 hle
      exact hres_point u hu_t
  have hleft : IntervalIntegrable (fun s : ℝ =>
      (∫ u in (0 : ℝ)..(t - s), ‖c2MatrixResidual u‖) *
        ‖c2MatrixResidual s‖) MeasureTheory.volume 0 t := by
    have hprim : Continuous (fun s : ℝ =>
        ∫ u in (0 : ℝ)..(t - s), ‖c2MatrixResidual u‖) :=
      (intervalIntegral.continuous_primitive
        (fun a b => hres_cont.intervalIntegrable a b) 0).comp
        (continuous_const.sub continuous_id)
    exact (hprim.mul hres_cont).intervalIntegrable 0 t
  have hright : IntervalIntegrable (fun s : ℝ =>
      (∫ u in (0 : ℝ)..(t - s), polyEval4 c2Rpoly (u / t)) *
        polyEval4 c2Rpoly (s / t)) MeasureTheory.volume 0 t := by
    have hprim : Continuous (fun s : ℝ =>
        ∫ u in (0 : ℝ)..(t - s), polyEval4 c2Rpoly (u / t)) :=
      (intervalIntegral.continuous_primitive
        (fun a b => hRcont.intervalIntegrable a b) 0).comp
        (continuous_const.sub continuous_id)
    exact (hprim.mul hRcont).intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on htpos.le hleft hright
    (fun s hs => by
      have h1 := hinner_le s hs
      have h2 := hres_point s hs
      have hinnerR_nonneg :
          0 ≤ ∫ u in (0 : ℝ)..(t - s), polyEval4 c2Rpoly (u / t) := by
        refine intervalIntegral.integral_nonneg (by linarith [hs.2]) ?_
        intro u hu
        have hu0 : 0 ≤ u := hu.1
        have hu1 : u ≤ t := by
          have hle : t - s ≤ t := by linarith [hs.1]
          exact le_trans hu.2 hle
        exact c2_Rpoly_nonneg (div_nonneg hu0 htpos.le)
          ((div_le_one htpos).mpr hu1)
      exact mul_le_mul h1 h2 (norm_nonneg _) hinnerR_nonneg)
  have heq := double_integral_eq (t := t) ht (fun x : ℝ => polyEval4 c2Rpoly x)
  have htri := integral_tri_c2Rpoly
  calc ∫ s in (0 : ℝ)..t,
        (∫ u in (0 : ℝ)..(t - s), ‖c2MatrixResidual u‖) *
          ‖c2MatrixResidual s‖
      ≤ ∫ s in (0 : ℝ)..t,
        (∫ u in (0 : ℝ)..(t - s), polyEval4 c2Rpoly (u / t)) *
          polyEval4 c2Rpoly (s / t) := hmono
    _ = t ^ 2 * ∫ x in (0 : ℝ)..1,
        (∫ y in (0 : ℝ)..(1 - x), polyEval4 c2Rpoly y) *
          polyEval4 c2Rpoly x := heq
    _ = (1 / 100) ^ 2 * (515064442499929 / 200000000000000) := by
        rw [htri]

lemma c8_double_integral_le :
    ∫ s in (0 : ℝ)..(1 / 20),
      (∫ u in (0 : ℝ)..(1 / 20 - s), ‖c8MatrixResidual u‖) *
        ‖c8MatrixResidual s‖ ≤
      (1 / 20) ^ 2 * (3829473050263788541 / 5040000000000000000) := by
  let t : ℝ := 1 / 20
  change ∫ s in (0 : ℝ)..t,
      (∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖) *
        ‖c8MatrixResidual s‖ ≤
      t ^ 2 * (3829473050263788541 / 5040000000000000000)
  have ht : t ≠ 0 := by norm_num [t]
  have htpos : 0 < t := by norm_num [t]
  have hres_cont : Continuous (fun u : ℝ => ‖c8MatrixResidual u‖) :=
    c8MatrixResidual_continuous.norm
  have hRcont : Continuous (fun u : ℝ => polyEval4 c8Rpoly (u / t)) :=
    (continuous_polyEval4 c8Rpoly).comp (continuous_id.div_const t)
  have hres_point : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖c8MatrixResidual s‖ ≤ polyEval4 c8Rpoly (s / t) := by
    intro s hs
    have hx0 : 0 ≤ s / t := div_nonneg hs.1 htpos.le
    have hx1 : s / t ≤ 1 := (div_le_one htpos).mpr hs.2
    have htx : t * (s / t) = s := by field_simp [ht]
    have h := c8_residual_norm_at' (x := s / t) hx0 hx1
    have ht' : t = 1 / 20 := rfl
    rw [ht'] at h
    rw [htx] at h
    exact h
  have hinner_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖ ≤
        ∫ u in (0 : ℝ)..(t - s), polyEval4 c8Rpoly (u / t) := by
    intro s hs
    have hsub : 0 ≤ t - s := by linarith [hs.2]
    apply intervalIntegral.integral_mono_on hsub
    · exact hres_cont.intervalIntegrable 0 (t - s)
    · exact hRcont.intervalIntegrable 0 (t - s)
    · intro u hu
      have hu_t : u ∈ Set.Icc (0 : ℝ) t := by
        constructor
        · exact hu.1
        · have hle : t - s ≤ t := by linarith [hs.1]
          exact le_trans hu.2 hle
      exact hres_point u hu_t
  have hleft : IntervalIntegrable (fun s : ℝ =>
      (∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖) *
        ‖c8MatrixResidual s‖) MeasureTheory.volume 0 t := by
    have hprim : Continuous (fun s : ℝ =>
        ∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖) :=
      (intervalIntegral.continuous_primitive
        (fun a b => hres_cont.intervalIntegrable a b) 0).comp
        (continuous_const.sub continuous_id)
    exact (hprim.mul hres_cont).intervalIntegrable 0 t
  have hright : IntervalIntegrable (fun s : ℝ =>
      (∫ u in (0 : ℝ)..(t - s), polyEval4 c8Rpoly (u / t)) *
        polyEval4 c8Rpoly (s / t)) MeasureTheory.volume 0 t := by
    have hprim : Continuous (fun s : ℝ =>
        ∫ u in (0 : ℝ)..(t - s), polyEval4 c8Rpoly (u / t)) :=
      (intervalIntegral.continuous_primitive
        (fun a b => hRcont.intervalIntegrable a b) 0).comp
        (continuous_const.sub continuous_id)
    exact (hprim.mul hRcont).intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on htpos.le hleft hright
    (fun s hs => by
      have h1 := hinner_le s hs
      have h2 := hres_point s hs
      have hinnerR_nonneg :
          0 ≤ ∫ u in (0 : ℝ)..(t - s), polyEval4 c8Rpoly (u / t) := by
        refine intervalIntegral.integral_nonneg (by linarith [hs.2]) ?_
        intro u hu
        have hu0 : 0 ≤ u := hu.1
        have hu1 : u ≤ t := by
          have hle : t - s ≤ t := by linarith [hs.1]
          exact le_trans hu.2 hle
        exact c8_Rpoly_nonneg (div_nonneg hu0 htpos.le)
          ((div_le_one htpos).mpr hu1)
      exact mul_le_mul h1 h2 (norm_nonneg _) hinnerR_nonneg)
  have heq := double_integral_eq (t := t) ht (fun x : ℝ => polyEval4 c8Rpoly x)
  have htri := integral_tri_c8Rpoly
  calc ∫ s in (0 : ℝ)..t,
        (∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖) *
          ‖c8MatrixResidual s‖
      ≤ ∫ s in (0 : ℝ)..t,
        (∫ u in (0 : ℝ)..(t - s), polyEval4 c8Rpoly (u / t)) *
          polyEval4 c8Rpoly (s / t) := hmono
    _ = t ^ 2 * ∫ x in (0 : ℝ)..1,
        (∫ y in (0 : ℝ)..(1 - x), polyEval4 c8Rpoly y) *
          polyEval4 c8Rpoly x := heq
    _ = (1 / 20) ^ 2 * (3829473050263788541 / 5040000000000000000) := by
        rw [htri]

lemma c2MatrixPath_continuous : Continuous c2MatrixPath := by
  have hu : Continuous (fun s : ℝ => matrixExpVec c2G c2c s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (matrixExpVec_hasDerivAt c2G c2c s).continuousAt
  exact c2JCLM.continuous.comp hu

lemma c8MatrixPath_continuous : Continuous c8MatrixPath := by
  have hu : Continuous (fun s : ℝ => matrixExpVec c8G c8c s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (matrixExpVec_hasDerivAt c8G c8c s).continuousAt
  exact c8JCLM.continuous.comp hu

lemma c2MainBound_continuous : Continuous c2MainBound := by
  unfold c2MainBound
  exact (continuous_polyEval4 c2Mh).add
    ((continuous_const.mul (continuous_polyEval4 c2Mr)).add
      (continuous_const.add
        ((continuous_const.mul (continuous_pow 7)).add continuous_const)))

lemma c8MainBound_continuous : Continuous c8MainBound := by
  unfold c8MainBound
  exact (continuous_polyEval4 c8Mh).add
    ((continuous_const.mul (continuous_polyEval4 c8Mr)).add
      (continuous_const.add
        ((continuous_const.mul (continuous_pow 11)).add continuous_const)))

lemma c2_main_integral_le :
    ‖∫ s in (0 : ℝ)..(1 / 100),
      ⟪conjL2 4 (c2MatrixPath (1 / 100 - s)), c2MatrixResidual s⟫_ℂ‖ ≤
      (1 / 100) * (18505140130173 / 250000000000000) := by
  let t : ℝ := 1 / 100
  have ht : t ≠ 0 := by norm_num [t]
  have htpos : 0 < t := by norm_num [t]
  have hinner_cont : Continuous (fun s : ℝ =>
      ⟪conjL2 4 (c2MatrixPath (t - s)), c2MatrixResidual s⟫_ℂ) := by
    have hA : Continuous (fun s : ℝ => conjL2 4 (c2MatrixPath (t - s))) :=
      (conjL2CLM 4).continuous.comp
        (c2MatrixPath_continuous.comp (continuous_const.sub continuous_id))
    exact hA.inner c2MatrixResidual_continuous
  have hleft : IntervalIntegrable (fun s : ℝ =>
      ‖⟪conjL2 4 (c2MatrixPath (t - s)), c2MatrixResidual s⟫_ℂ‖)
      MeasureTheory.volume 0 t :=
    hinner_cont.norm.intervalIntegrable 0 t
  have hmain_cont : Continuous (fun s : ℝ => c2MainBound (s / t)) :=
    c2MainBound_continuous.comp (continuous_id.div_const t)
  have hright : IntervalIntegrable (fun s : ℝ => c2MainBound (s / t))
      MeasureTheory.volume 0 t := hmain_cont.intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t,
      ‖⟪conjL2 4 (c2MatrixPath (t - s)), c2MatrixResidual s⟫_ℂ‖ ≤
      ∫ s in (0 : ℝ)..t, c2MainBound (s / t) := by
    apply intervalIntegral.integral_mono_on htpos.le hleft hright
    intro s hs
    have hx0 : 0 ≤ s / t := div_nonneg hs.1 htpos.le
    have hx1 : s / t ≤ 1 := (div_le_one htpos).mpr hs.2
    have h := c2_inner_norm_at (x := s / t) hx0 hx1
    have ht' : t = 1 / 100 := rfl
    rw [ht'] at h
    have harg1 : (1 / 100 : ℝ) * (1 - s / t) = t - s := by
      rw [show (1 / 100 : ℝ) = t from rfl]
      field_simp [ht]
    have harg2 : (1 / 100 : ℝ) * (s / t) = s := by
      rw [show (1 / 100 : ℝ) = t from rfl]
      field_simp [ht]
    rw [harg1, harg2] at h
    exact h
  have hscale : ∫ s in (0 : ℝ)..t, c2MainBound (s / t) =
      t * ∫ x in (0 : ℝ)..1, c2MainBound x := by
    have h := integral_zero_t_eq_mul ht (fun x : ℝ => c2MainBound (x / t))
    have hfun : (fun x : ℝ => c2MainBound (t * x / t)) = c2MainBound := by
      funext x
      rw [mul_div_cancel_left₀ x ht]
    simpa [hfun] using h
  calc ‖∫ s in (0 : ℝ)..(1 / 100),
        ⟪conjL2 4 (c2MatrixPath (1 / 100 - s)), c2MatrixResidual s⟫_ℂ‖
      = ‖∫ s in (0 : ℝ)..t,
        ⟪conjL2 4 (c2MatrixPath (t - s)), c2MatrixResidual s⟫_ℂ‖ := by
          rfl
    _ ≤ ∫ s in (0 : ℝ)..t,
        ‖⟪conjL2 4 (c2MatrixPath (t - s)), c2MatrixResidual s⟫_ℂ‖ :=
          intervalIntegral.norm_integral_le_integral_norm htpos.le
    _ ≤ ∫ s in (0 : ℝ)..t, c2MainBound (s / t) := hmono
    _ = t * ∫ x in (0 : ℝ)..1, c2MainBound x := hscale
    _ = (1 / 100) * (18505140130173 / 250000000000000) := by
        rw [integral_c2MainBound]

lemma c8_main_integral_le :
    ‖∫ s in (0 : ℝ)..(1 / 20),
      ⟪conjL2 4 (c8MatrixPath (1 / 20 - s)), c8MatrixResidual s⟫_ℂ‖ ≤
      (1 / 20) * (1026269880473 / 30000000000000) := by
  let t : ℝ := 1 / 20
  have ht : t ≠ 0 := by norm_num [t]
  have htpos : 0 < t := by norm_num [t]
  have hinner_cont : Continuous (fun s : ℝ =>
      ⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ) := by
    have hA : Continuous (fun s : ℝ => conjL2 4 (c8MatrixPath (t - s))) :=
      (conjL2CLM 4).continuous.comp
        (c8MatrixPath_continuous.comp (continuous_const.sub continuous_id))
    exact hA.inner c8MatrixResidual_continuous
  have hleft : IntervalIntegrable (fun s : ℝ =>
      ‖⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ‖)
      MeasureTheory.volume 0 t :=
    hinner_cont.norm.intervalIntegrable 0 t
  have hmain_cont : Continuous (fun s : ℝ => c8MainBound (s / t)) :=
    c8MainBound_continuous.comp (continuous_id.div_const t)
  have hright : IntervalIntegrable (fun s : ℝ => c8MainBound (s / t))
      MeasureTheory.volume 0 t := hmain_cont.intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t,
      ‖⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ‖ ≤
      ∫ s in (0 : ℝ)..t, c8MainBound (s / t) := by
    apply intervalIntegral.integral_mono_on htpos.le hleft hright
    intro s hs
    have hx0 : 0 ≤ s / t := div_nonneg hs.1 htpos.le
    have hx1 : s / t ≤ 1 := (div_le_one htpos).mpr hs.2
    have h := c8_inner_norm_at (x := s / t) hx0 hx1
    have ht' : t = 1 / 20 := rfl
    rw [ht'] at h
    have harg1 : (1 / 20 : ℝ) * (1 - s / t) = t - s := by
      rw [show (1 / 20 : ℝ) = t from rfl]
      field_simp [ht]
    have harg2 : (1 / 20 : ℝ) * (s / t) = s := by
      rw [show (1 / 20 : ℝ) = t from rfl]
      field_simp [ht]
    rw [harg1, harg2] at h
    exact h
  have hscale : ∫ s in (0 : ℝ)..t, c8MainBound (s / t) =
      t * ∫ x in (0 : ℝ)..1, c8MainBound x := by
    have h := integral_zero_t_eq_mul ht (fun x : ℝ => c8MainBound (x / t))
    have hfun : (fun x : ℝ => c8MainBound (t * x / t)) = c8MainBound := by
      funext x
      rw [mul_div_cancel_left₀ x ht]
    simpa [hfun] using h
  calc ‖∫ s in (0 : ℝ)..(1 / 20),
        ⟪conjL2 4 (c8MatrixPath (1 / 20 - s)), c8MatrixResidual s⟫_ℂ‖
      = ‖∫ s in (0 : ℝ)..t,
        ⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ‖ := by
          rfl
    _ ≤ ∫ s in (0 : ℝ)..t,
        ‖⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ‖ :=
          intervalIntegral.norm_integral_le_integral_norm htpos.le
    _ ≤ ∫ s in (0 : ℝ)..t, c8MainBound (s / t) := hmono
    _ = t * ∫ x in (0 : ℝ)..1, c8MainBound x := hscale
    _ = (1 / 20) * (1026269880473 / 30000000000000) := by
        rw [integral_c8MainBound]

lemma c2MatrixCharge_le_sharp {ε : ℝ} (hε : 0 ≤ ε) :
    c2MatrixCharge (1 / 100) ε ≤
      (1 / 100) * (18505140130173 / 250000000000000) +
        (1 / 100) ^ 2 * (515064442499929 / 200000000000000) +
        ε * ((1 / 100) * (2263 / 1000 + 173 / 10000000)) := by
  have hmain := c2_main_integral_le
  have hdouble' := c2_double_integral_le
  have hsingle : ε * ∫ s in (0 : ℝ)..(1 / 100), ‖c2MatrixResidual s‖ ≤
      ε * ((1 / 100) * (2263 / 1000 + 173 / 10000000)) :=
    mul_le_mul_of_nonneg_left c2_residual_integral_le hε
  simp only [c2MatrixCharge, c2MatrixPath_zero, sub_self, norm_zero, zero_mul,
    zero_add]
  linarith

lemma c8MatrixCharge_le_sharp {ε : ℝ} (hε : 0 ≤ ε) :
    c8MatrixCharge (1 / 20) ε ≤
      (1 / 20) * (1026269880473 / 30000000000000) +
        (1 / 20) ^ 2 * (3829473050263788541 / 5040000000000000000) +
        ε * ((1 / 20) * (153548381 / 120000000 + 204431 / 100000000)) := by
  have hmain := c8_main_integral_le
  have hdouble' := c8_double_integral_le
  have hsingle : ε * ∫ s in (0 : ℝ)..(1 / 20), ‖c8MatrixResidual s‖ ≤
      ε * ((1 / 20) * (153548381 / 120000000 + 204431 / 100000000)) :=
    mul_le_mul_of_nonneg_left c8_residual_integral_le hε
  simp only [c8MatrixCharge, c8MatrixPath_zero, sub_self, norm_zero, zero_mul,
    zero_add]
  linarith

theorem c8_taylor_amp_export_bound10 :
    |(taylorAmp c8G c8c (1 / 20) 10).re - BookProof.Phi4.c8_amp_re| ≤ 6 / 10 ^ 10 ∧
      |(taylorAmp c8G c8c (1 / 20) 10).im - BookProof.Phi4.c8_amp_im| ≤ 6 / 10 ^ 10 := by
  decide +kernel

lemma c8_matrix_taylor_vec_remainder_bound10 :
    ‖matrixExpVec c8G c8c (1 / 20 : ℝ) -
      matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10‖ ≤ 1 / 50000 := by
  have h := c8_taylor_err_x (x := 1) (by norm_num) (by norm_num)
  have hpoly : c8PolyVec 1 = matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10 := by
    simpa using c8PolyVec_eq_taylor (x := 1)
  simpa [hpoly] using h

lemma c8_matrixTaylorVec_norm_le10 :
    ‖matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10‖ ≤ 13 := by
  have hrem := c8_matrix_taylor_vec_remainder_bound10
  have hexp := matrixExpVec_norm_le c8G c8c (1 / 20 : ℝ)
  have hnormG : ‖toCLin c8G‖ ≤ 30 := by
    rw [toCLin_norm_eq]
    exact c8G_linfty_le
  have hR : ‖toCLin c8G‖ * |(1 / 20 : ℝ)| ≤ 3 / 2 := by
    have h1 : |(1 / 20 : ℝ)| = 1 / 20 := by norm_num
    rw [h1]
    calc ‖toCLin c8G‖ * (1 / 20) ≤ 30 * (1 / 20) := by gcongr
      _ = 3 / 2 := by norm_num
  have hexpbound : Real.exp (‖toCLin c8G‖ * |(1 / 20 : ℝ)|) ≤ 5 :=
    (Real.exp_le_exp.mpr hR).trans exp_three_halves_le_five
  have hfac : (1 + ‖toCLin c8G‖ * |(1 / 20 : ℝ)| *
      Real.exp (‖toCLin c8G‖ * |(1 / 20 : ℝ)|)) * ‖toCVec c8c‖ ≤ 51 / 4 := by
    have h1 : ‖toCLin c8G‖ * |(1 / 20 : ℝ)| *
        Real.exp (‖toCLin c8G‖ * |(1 / 20 : ℝ)|) ≤ (3 / 2) * 5 := by
      exact mul_le_mul hR hexpbound (Real.exp_nonneg _) (by norm_num)
    have h2 : 1 + ‖toCLin c8G‖ * |(1 / 20 : ℝ)| *
        Real.exp (‖toCLin c8G‖ * |(1 / 20 : ℝ)|) ≤ 17 / 2 := by linarith
    calc (1 + ‖toCLin c8G‖ * |(1 / 20 : ℝ)| *
          Real.exp (‖toCLin c8G‖ * |(1 / 20 : ℝ)|)) * ‖toCVec c8c‖
        ≤ (17 / 2) * (3 / 2) := by
          exact mul_le_mul h2 c8c_norm_le (norm_nonneg _) (by norm_num)
      _ = 51 / 4 := by norm_num
  have hsplit : matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10 =
      (matrixExpVec c8G c8c (1 / 20 : ℝ) -
        (matrixExpVec c8G c8c (1 / 20 : ℝ) -
          matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)) := by abel
  rw [hsplit]
  calc ‖matrixExpVec c8G c8c (1 / 20 : ℝ) -
        (matrixExpVec c8G c8c (1 / 20 : ℝ) -
          matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)‖
      ≤ ‖matrixExpVec c8G c8c (1 / 20 : ℝ)‖ +
        ‖matrixExpVec c8G c8c (1 / 20 : ℝ) -
          matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10‖ := norm_sub_le _ _
    _ ≤ 51 / 4 + 1 / 50000 := add_le_add (hexp.trans hfac) hrem
    _ ≤ 13 := by norm_num

lemma c8JCLM_matrixTaylor_inner_export_bound10 :
    ‖⟪c8JCLM (toCVec c8c),
        c8JCLM (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)⟫_ℂ -
      exportAmpC c8_amp_re c8_amp_im‖ ≤ 2 / 10 ^ 9 := by
  have hgram := c8JCLM_inner_close (toCVec c8c)
    (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)
  have hma : star (toCVec c8c) ⬝ᵥ matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10 =
      BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10) := by
    have ht : (((1 / 20 : ℝ) : ℂ)) = (((1 / 20 : ℚ) : ℂ)) := by norm_num
    unfold matrixTaylorVec
    rw [ht]
    exact taylorAmpC_eq c8G c8c (1 / 20 : ℚ) 10
  have hgram' : ‖⟪c8JCLM (toCVec c8c),
        c8JCLM (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)⟫_ℂ -
      BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10)‖ ≤
      16 * (1 / 10 ^ 14) * (3 / 2) * 13 := by
    rw [← hma]
    calc _ ≤ 16 * (1 / 10 ^ 14) * ‖toCVec c8c‖ *
          ‖matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10‖ := hgram
      _ ≤ 16 * (1 / 10 ^ 14) * (3 / 2) * 13 := by
        gcongr <;> [exact c8c_norm_le; exact c8_matrixTaylorVec_norm_le10]
  have hexp := c8_taylor_amp_export_bound10
  have hexp' : ‖BookProof.Phi4.MomRankTwo.toComplex
        (taylorAmp c8G c8c (1 / 20 : ℚ) 10) -
      exportAmpC c8_amp_re c8_amp_im‖ ≤ 2 * ((6 / 10 ^ 10 : ℚ) : ℝ) :=
    norm_toComplex_sub_exportAmpC_le _ hexp.1 hexp.2
  have hsplit : ⟪c8JCLM (toCVec c8c),
        c8JCLM (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)⟫_ℂ -
      exportAmpC c8_amp_re c8_amp_im =
      (⟪c8JCLM (toCVec c8c),
        c8JCLM (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)⟫_ℂ -
        BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10)) +
      (BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10) -
        exportAmpC c8_amp_re c8_amp_im) := by ring
  rw [hsplit]
  calc ‖(⟪c8JCLM (toCVec c8c),
          c8JCLM (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)⟫_ℂ -
          BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10)) +
        (BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10) -
          exportAmpC c8_amp_re c8_amp_im)‖
      ≤ ‖⟪c8JCLM (toCVec c8c),
          c8JCLM (matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10)⟫_ℂ -
          BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10)‖ +
        ‖BookProof.Phi4.MomRankTwo.toComplex (taylorAmp c8G c8c (1 / 20 : ℚ) 10) -
          exportAmpC c8_amp_re c8_amp_im‖ := norm_add_le _ _
    _ ≤ 16 * (1 / 10 ^ 14) * (3 / 2) * 13 +
        2 * ((6 / 10 ^ 10 : ℚ) : ℝ) := add_le_add hgram' hexp'
    _ ≤ 2 / 10 ^ 9 := by norm_num

lemma c2V_seed_row_norm_sq (i : Fin 5) :
    ‖(toCMat c2V *ᵥ toCVec c2c) (c2SupportRow i)‖ ^ 2 =
      (normSqQI ((c2V *ᵥ c2c) (c2SupportRow i)) : ℝ) := by
  rw [toCMat_mulVec_toCVec]
  simpa [toCVec] using
    norm_toCMat_entry_sq ((c2V *ᵥ c2c) (c2SupportRow i))

lemma c8V_seed_row_norm_sq (i : Fin 70) :
    ‖(toCMat c8V *ᵥ toCVec c8c) (c8SupportRow i)‖ ^ 2 =
      (normSqQI ((c8V *ᵥ c8c) (c8SupportRow i)) : ℝ) := by
  rw [toCMat_mulVec_toCVec]
  simpa [toCVec] using
    norm_toCMat_entry_sq ((c8V *ᵥ c8c) (c8SupportRow i))

lemma c2JCLM_seed_norm_le_two : ‖c2JCLM (toCVec c2c)‖ ≤ 2 := by
  let w : Fin 5 → ℂ :=
    fun i => (toCMat c2V *ᵥ toCVec c2c) (c2SupportRow i)
  have hψ : c2JCLM (toCVec c2c) = hermiteSpanCLM c2SupportOcc w := by
    simp [c2JCLM, c2Jlin, hermiteSpanCLM, w]
  have hnorm_sq : ‖c2JCLM (toCVec c2c)‖ ^ 2 =
      ((∑ i : Fin 5,
        normSqQI ((c2V *ᵥ c2c) (c2SupportRow i)) : ℚ) : ℝ) := by
    rw [hψ, hermiteSpanCLM_norm_sq c2SupportOcc_injective]
    push_cast
    exact Finset.sum_congr rfl fun i _ => c2V_seed_row_norm_sq i
  have hQ : (∑ i : Fin 5,
      normSqQI ((c2V *ᵥ c2c) (c2SupportRow i))) ≤ 4 := by
    decide +kernel
  have hQ' : ((∑ i : Fin 5,
      normSqQI ((c2V *ᵥ c2c) (c2SupportRow i)) : ℚ) : ℝ) ≤ (4 : ℝ) := by
    exact_mod_cast hQ
  have hsq : ‖c2JCLM (toCVec c2c)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [hnorm_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hQ'
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

lemma c8JCLM_seed_norm_le : ‖c8JCLM (toCVec c8c)‖ ≤ 1 := by
  let w : Fin 70 → ℂ :=
    fun i => (toCMat c8V *ᵥ toCVec c8c) (c8SupportRow i)
  have hψ : c8JCLM (toCVec c8c) = hermiteSpanCLM c8SupportOcc w := by
    simp [c8JCLM, c8Jlin, hermiteSpanCLM, w]
  have hnorm_sq : ‖c8JCLM (toCVec c8c)‖ ^ 2 =
      ((∑ i : Fin 70,
        normSqQI ((c8V *ᵥ c8c) (c8SupportRow i)) : ℚ) : ℝ) := by
    rw [hψ, hermiteSpanCLM_norm_sq c8SupportOcc_injective]
    push_cast
    exact Finset.sum_congr rfl fun i _ => c8V_seed_row_norm_sq i
  have hQ : (∑ i : Fin 70,
      normSqQI ((c8V *ᵥ c8c) (c8SupportRow i))) ≤ 1 := by
    decide +kernel
  have hQ' : ((∑ i : Fin 70,
      normSqQI ((c8V *ᵥ c8c) (c8SupportRow i)) : ℚ) : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast hQ
  have hsq : ‖c8JCLM (toCVec c8c)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [hnorm_sq, show (1 : ℝ) ^ 2 = 1 by norm_num]
    exact hQ'
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

theorem live_cell_return_interval_near_approx_norm (p : Parameters)
    (ψ : L2d 4) {ε : ℝ} (hψ : ‖conjL2 4 ψ - ψ‖ ≤ ε)
    {M : ℝ} (hM0 : 0 ≤ M) (hnorm : ‖ψ‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem δ : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (a_ref : ℂ) {B amp_lo amp_hi prob_lo prob_hi : ℚ}
    (hδ : ‖⟪ψ, p_d t⟫_ℂ - a_ref‖ ≤ δ)
    (hA_lo_nn : 0 ≤ (amp_lo : ℝ) - (B : ℝ))
    (hA_lo_ref : (amp_lo : ℝ) ≤ ‖a_ref‖) (hA_hi_ref : ‖a_ref‖ ≤ (amp_hi : ℝ))
    (hprob_lo : (prob_lo : ℝ) ≤ ((amp_lo : ℝ) - (B : ℝ)) ^ 2)
    (hprob_hi : ((amp_hi : ℝ) + (B : ℝ)) ^ 2 ≤ (prob_hi : ℝ))
    (hcharge :
      (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖r s‖)) + M * rem + δ ≤ (B : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    (prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (prob_hi : ℝ) := by
  intro a_exact
  let η_duh : ℝ :=
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
      (∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
      ε * (∫ s in (0 : ℝ)..t, ‖r s‖)
  have hduh := duhamel_signed_amplitude_bound_near p hψ ht
    hw_dom hw_deriv hr_eq hr_cont
  have heqflow : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t := by
    have hflow := innerStoneFlow_isStoneFlow p
    exact BookProof.StoneBridge.eq_stoneU_of_dense_core
      (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
      (U := innerStoneFlow p) hflow.1
      (fun x s => hflow.2.2.2 (x : L2d 4) x.2 s) t
  have hduh' : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    simpa only [a_exact, η_duh, heqflow] using hduh
  have hrem_inner : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ M * rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ M * rem := mul_le_mul hnorm hrem (norm_nonneg _) hM0
  have hsplit1 : a_exact - ⟪ψ, p_d t⟫_ℂ =
      (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by ring
  have hend : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ η_duh + M * rem := by
    rw [hsplit1]
    exact (norm_add_le _ _).trans (add_le_add hduh' hrem_inner)
  have hcharge' : (η_duh + M * rem) + δ ≤ (B : ℝ) := by
    simpa only [η_duh, add_assoc] using hcharge
  have hq_bound : ‖a_exact - a_ref‖ ≤ (B : ℝ) := by
    have hsplit2 : a_exact - a_ref =
        (a_exact - ⟪ψ, p_d t⟫_ℂ) + (⟪ψ, p_d t⟫_ℂ - a_ref) := by ring
    rw [hsplit2]
    calc ‖(a_exact - ⟪ψ, p_d t⟫_ℂ) + (⟪ψ, p_d t⟫_ℂ - a_ref)‖
        ≤ ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ + ‖⟪ψ, p_d t⟫_ℂ - a_ref‖ :=
          norm_add_le _ _
      _ ≤ (η_duh + M * rem) + δ := add_le_add hend hδ
      _ ≤ (B : ℝ) := hcharge'
  have hA_lo : (amp_lo : ℝ) - (B : ℝ) ≤ ‖a_exact‖ := by
    have htri : ‖a_ref‖ - ‖a_exact‖ ≤ ‖a_ref - a_exact‖ :=
      norm_sub_norm_le a_ref a_exact
    have hrev : ‖a_ref - a_exact‖ = ‖a_exact - a_ref‖ := norm_sub_rev _ _
    linarith
  have hA_hi : ‖a_exact‖ ≤ (amp_hi : ℝ) + (B : ℝ) := by
    have hsplit : a_exact = a_ref + (a_exact - a_ref) := by ring
    rw [hsplit]
    calc ‖a_ref + (a_exact - a_ref)‖
        ≤ ‖a_ref‖ + ‖a_exact - a_ref‖ :=
          norm_add_le _ _
      _ ≤ (amp_hi : ℝ) + (B : ℝ) := add_le_add hA_hi_ref hq_bound
  have hsq_lower : ((amp_lo : ℝ) - (B : ℝ)) ^ 2 ≤ ‖a_exact‖ ^ 2 :=
    pow_le_pow_left₀ hA_lo_nn hA_lo 2
  have hsq_upper : ‖a_exact‖ ^ 2 ≤ ((amp_hi : ℝ) + (B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_hi 2
  exact ⟨le_trans hprob_lo hsq_lower, le_trans hsq_upper hprob_hi⟩

theorem live_c2m2_return_certificate_of_matrixTaylor_near_norm
    {ε : ℝ}
    (hψ : ‖conjL2 4 (c2JCLM (toCVec c2c)) -
      c2JCLM (toCVec c2c)‖ ≤ ε)
    (hnorm : ‖c2JCLM (toCVec c2c)‖ ≤ 2)
    (hcharge : c2MatrixCharge (1 / 100 : ℝ) ε +
      2 * (2 * (1 / 50000000)) + 3 / 10 ^ 10 ≤ (c2_duh : ℝ)) :
    let a_exact : ℂ := ⟪c2JCLM (toCVec c2c),
      innerStoneFlow unitParams (1 / 100) (c2JCLM (toCVec c2c))⟫_ℂ
    (c2_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c2_prob_hi : ℝ) := by
  intro a_exact
  let ψ : L2d 4 := c2JCLM (toCVec c2c)
  let t : ℝ := 1 / 100
  let y : Fin 2 → ℂ := matrixTaylorVec c2G c2c (1 / 100 : ℝ) 6
  let p_d : ℝ → L2d 4 := fun _ => c2JCLM y
  have ht : 0 ≤ t := by norm_num [t]
  have hψ' : ‖conjL2 4 ψ - ψ‖ ≤ ε := by simpa [ψ] using hψ
  have hrem : ‖c2MatrixPath t - p_d t‖ ≤ 2 * (1 / 50000000) := by
    have hnorm := c2ApproxEmbedding.norm_le
      (matrixExpVec c2G c2c t - matrixTaylorVec c2G c2c t 6)
    have hrem0 := c2_matrix_taylor_vec_remainder_bound
    have hmap : c2MatrixPath t - p_d t =
        c2JCLM (matrixExpVec c2G c2c t - matrixTaylorVec c2G c2c t 6) := by
      simp [c2MatrixPath, p_d, y, t, map_sub]
    rw [hmap]
    calc ‖c2JCLM (matrixExpVec c2G c2c t -
          matrixTaylorVec c2G c2c t 6)‖
        ≤ 2 * ‖matrixExpVec c2G c2c t -
            matrixTaylorVec c2G c2c t 6‖ := by
          simpa [c2ApproxEmbedding] using hnorm
      _ ≤ 2 * (1 / 50000000) := by
        exact mul_le_mul_of_nonneg_left (by simpa [t] using hrem0) (by norm_num)
  have hδ : ‖⟪ψ, p_d t⟫_ℂ - exportAmpC c2_amp_re c2_amp_im‖ ≤
      3 / 10 ^ 10 := by
    simpa [ψ, p_d, y, t] using c2JCLM_matrixTaylor_inner_export_bound
  rcases c2_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  have hq_sq : ‖exportAmpC c2_amp_re c2_amp_im‖ ^ 2 =
      (c2_amp_re : ℝ) ^ 2 + (c2_amp_im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [exportAmpC]
    ring
  have hA_lo_ref : (c2_amp_lo : ℝ) ≤ ‖exportAmpC c2_amp_re c2_amp_im‖ := by
    have hsq : (c2_amp_lo : ℝ) ^ 2 ≤
        ‖exportAmpC c2_amp_re c2_amp_im‖ ^ 2 := by rwa [hq_sq]
    have habs := sq_le_sq.mp hsq
    have hnonneg : 0 ≤ (c2_amp_lo : ℝ) := by linarith
    rwa [abs_of_nonneg hnonneg, abs_of_nonneg (norm_nonneg _)] at habs
  have hA_hi_ref : ‖exportAmpC c2_amp_re c2_amp_im‖ ≤ (c2_amp_hi : ℝ) := by
    have hsq : ‖exportAmpC c2_amp_re c2_amp_im‖ ^ 2 ≤
        (c2_amp_hi : ℝ) ^ 2 := by rwa [hq_sq]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hhinn] at habs
  have hA_lo_nn : 0 ≤ (c2_amp_lo : ℝ) - (c2_duh : ℝ) := by linarith
  have hw_dom : ∀ s ∈ Set.uIcc 0 t,
      c2MatrixPath s ∈ (innerSelfAdjoint unitParams).domain :=
    fun s _ => c2JCLM_mem_domain (matrixExpVec c2G c2c s)
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt c2MatrixPath
        (c2JCLM (toCLin c2G (matrixExpVec c2G c2c s))) s :=
    fun s _ => c2MatrixPath_hasDerivAt s
  have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      c2MatrixResidual s =
        c2JCLM (toCLin c2G (matrixExpVec c2G c2c s)) +
          Complex.I • (innerSelfAdjoint unitParams).op
            ⟨c2MatrixPath s,
              c2JCLM_mem_domain (matrixExpVec c2G c2c s)⟩ := by
    intro s hs
    rfl
  have hr_cont : ContinuousOn c2MatrixResidual (Set.uIcc 0 t) :=
    c2MatrixResidual_continuous.continuousOn
  have hcharge' :
      (‖ψ - c2MatrixPath 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t,
          ⟪conjL2 4 (c2MatrixPath (t - s)), c2MatrixResidual s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψ - c2MatrixPath 0‖ +
            (∫ u in (0 : ℝ)..(t - s), ‖c2MatrixResidual u‖)) *
            ‖c2MatrixResidual s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖c2MatrixResidual s‖)) +
        2 * (2 * (1 / 50000000)) + 3 / 10 ^ 10 ≤ (c2_duh : ℝ) := by
    simpa [c2MatrixCharge, ψ, t] using hcharge
  exact live_cell_return_interval_near_approx_norm (M := 2) unitParams ψ hψ'
    (by norm_num) hnorm ht
    hw_dom hw_deriv hr_eq hr_cont p_d (2 * (1 / 50000000)) (3 / 10 ^ 10)
    hrem (exportAmpC c2_amp_re c2_amp_im) hδ hA_lo_nn hA_lo_ref hA_hi_ref
    hplo hphi hcharge'

theorem live_c2m2_return_certificate_sharp_norm
    {ε : ℝ}
    (hψ : ‖conjL2 4 (c2JCLM (toCVec c2c)) -
      c2JCLM (toCVec c2c)‖ ≤ ε)
    (hnorm : ‖c2JCLM (toCVec c2c)‖ ≤ 2)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) :
    let a_exact : ℂ := ⟪c2JCLM (toCVec c2c),
      innerStoneFlow unitParams (1 / 100) (c2JCLM (toCVec c2c))⟫_ℂ
    (c2_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c2_prob_hi : ℝ) := by
  refine live_c2m2_return_certificate_of_matrixTaylor_near_norm hψ hnorm ?_
  have hch := c2MatrixCharge_le_sharp (ε := ε) hε0
  have hnum :
      (1 / 100) * (18505140130173 / 250000000000000) +
        (1 / 100) ^ 2 * (515064442499929 / 200000000000000) +
        (1 / 100) * ((1 / 100) * (2263 / 1000 + 173 / 10000000)) +
        2 * (2 * (1 / 50000000)) + 3 / 10 ^ 10 ≤ (c2_duh : ℝ) := by
    norm_num [c2_duh]
  nlinarith [hch, hε, hnum]

theorem live_c2m2_return_certificate_sharp
    {ε : ℝ}
    (hψ : ‖conjL2 4 (c2JCLM (toCVec c2c)) -
      c2JCLM (toCVec c2c)‖ ≤ ε)
    (hnorm : ‖c2JCLM (toCVec c2c)‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) :
    let a_exact : ℂ := ⟪c2JCLM (toCVec c2c),
      innerStoneFlow unitParams (1 / 100) (c2JCLM (toCVec c2c))⟫_ℂ
    (c2_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c2_prob_hi : ℝ) := by
  refine live_c2m2_return_certificate_of_matrixTaylor_near hψ hnorm ?_
  have hch := c2MatrixCharge_le_sharp (ε := ε) hε0
  have hnum :
      (1 / 100) * (18505140130173 / 250000000000000) +
        (1 / 100) ^ 2 * (515064442499929 / 200000000000000) +
        (1 / 100) * ((1 / 100) * (2263 / 1000 + 173 / 10000000)) +
        2 * (1 / 50000000) + 3 / 10 ^ 10 ≤ (c2_duh : ℝ) := by
    norm_num [c2_duh]
  nlinarith [hch, hε, hnum]

theorem live_c8m4_return_certificate_degree10
    {ε : ℝ}
    (hψ : ‖conjL2 4 (c8JCLM (toCVec c8c)) -
      c8JCLM (toCVec c8c)‖ ≤ ε)
    (hnorm : ‖c8JCLM (toCVec c8c)‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 250) :
    let a_exact : ℂ := ⟪c8JCLM (toCVec c8c),
      innerStoneFlow unitParams (1 / 20) (c8JCLM (toCVec c8c))⟫_ℂ
    (c8_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c8_prob_hi : ℝ) := by
  intro a_exact
  let ψ : L2d 4 := c8JCLM (toCVec c8c)
  let t : ℝ := 1 / 20
  let y : Fin 4 → ℂ := matrixTaylorVec c8G c8c (1 / 20 : ℝ) 10
  let p_d : ℝ → L2d 4 := fun _ => c8JCLM y
  have ht : 0 ≤ t := by norm_num [t]
  have hψ' : ‖conjL2 4 ψ - ψ‖ ≤ ε := by simpa [ψ] using hψ
  have hrem : ‖c8MatrixPath t - p_d t‖ ≤ 3 * (1 / 50000) := by
    have hnorm3 := c8JCLM_norm_le_three
      (matrixExpVec c8G c8c t - matrixTaylorVec c8G c8c t 10)
    have hrem0 := c8_matrix_taylor_vec_remainder_bound10
    have hmap : c8MatrixPath t - p_d t =
        c8JCLM (matrixExpVec c8G c8c t - matrixTaylorVec c8G c8c t 10) := by
      simp [c8MatrixPath, p_d, y, t, map_sub]
    rw [hmap]
    calc ‖c8JCLM (matrixExpVec c8G c8c t - matrixTaylorVec c8G c8c t 10)‖
        ≤ 3 * ‖matrixExpVec c8G c8c t - matrixTaylorVec c8G c8c t 10‖ := hnorm3
      _ ≤ 3 * (1 / 50000) := by
        exact mul_le_mul_of_nonneg_left (by simpa [t] using hrem0) (by norm_num)
  have hδ : ‖⟪ψ, p_d t⟫_ℂ - exportAmpC c8_amp_re c8_amp_im‖ ≤
      2 / 10 ^ 9 := by
    simpa [ψ, p_d, y, t] using c8JCLM_matrixTaylor_inner_export_bound10
  rcases c8_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  have hq_sq : ‖exportAmpC c8_amp_re c8_amp_im‖ ^ 2 =
      (c8_amp_re : ℝ) ^ 2 + (c8_amp_im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [exportAmpC]
    ring
  have hA_lo_ref : (c8_amp_lo : ℝ) ≤ ‖exportAmpC c8_amp_re c8_amp_im‖ := by
    have hsq : (c8_amp_lo : ℝ) ^ 2 ≤
        ‖exportAmpC c8_amp_re c8_amp_im‖ ^ 2 := by rwa [hq_sq]
    have habs := sq_le_sq.mp hsq
    have hnonneg : 0 ≤ (c8_amp_lo : ℝ) := by linarith
    rwa [abs_of_nonneg hnonneg, abs_of_nonneg (norm_nonneg _)] at habs
  have hA_hi_ref : ‖exportAmpC c8_amp_re c8_amp_im‖ ≤ (c8_amp_hi : ℝ) := by
    have hsq : ‖exportAmpC c8_amp_re c8_amp_im‖ ^ 2 ≤
        (c8_amp_hi : ℝ) ^ 2 := by rwa [hq_sq]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hhinn] at habs
  have hA_lo_nn : 0 ≤ (c8_amp_lo : ℝ) - (c8_duh : ℝ) := by linarith
  have hw_dom : ∀ s ∈ Set.uIcc 0 t,
      c8MatrixPath s ∈ (innerSelfAdjoint unitParams).domain :=
    fun s _ => c8JCLM_mem_domain (matrixExpVec c8G c8c s)
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt c8MatrixPath
        (c8JCLM (toCLin c8G (matrixExpVec c8G c8c s))) s :=
    fun s _ => c8MatrixPath_hasDerivAt s
  have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      c8MatrixResidual s =
        c8JCLM (toCLin c8G (matrixExpVec c8G c8c s)) +
          Complex.I • (innerSelfAdjoint unitParams).op
            ⟨c8MatrixPath s,
              c8JCLM_mem_domain (matrixExpVec c8G c8c s)⟩ := by
    intro s hs
    rfl
  have hr_cont : ContinuousOn c8MatrixResidual (Set.uIcc 0 t) :=
    c8MatrixResidual_continuous.continuousOn
  have hcharge_sharp :
      c8MatrixCharge (1 / 20) ε + 3 * (1 / 50000) + 2 / 10 ^ 9 ≤ (c8_duh : ℝ) := by
    have hch := c8MatrixCharge_le_sharp (ε := ε) hε0
    have hnum :
        (1 / 20) * (1026269880473 / 30000000000000) +
          (1 / 20) ^ 2 * (3829473050263788541 / 5040000000000000000) +
          (1 / 250) * ((1 / 20) * (153548381 / 120000000 + 204431 / 100000000)) +
          3 * (1 / 50000) + 2 / 10 ^ 9 ≤ (c8_duh : ℝ) := by
      norm_num [c8_duh]
    nlinarith [hch, hε, hnum]
  have hcharge' :
      (‖ψ - c8MatrixPath 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t,
          ⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψ - c8MatrixPath 0‖ +
            (∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖)) *
            ‖c8MatrixResidual s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖c8MatrixResidual s‖)) +
        3 * (1 / 50000) + 2 / 10 ^ 9 ≤ (c8_duh : ℝ) := by
    have hc : c8MatrixCharge t ε =
        (‖ψ - c8MatrixPath 0‖ * ‖ψ‖ +
          ‖∫ s in (0 : ℝ)..t,
            ⟪conjL2 4 (c8MatrixPath (t - s)), c8MatrixResidual s⟫_ℂ‖ +
          (∫ s in (0 : ℝ)..t,
            (‖ψ - c8MatrixPath 0‖ +
              (∫ u in (0 : ℝ)..(t - s), ‖c8MatrixResidual u‖)) *
              ‖c8MatrixResidual s‖) +
          ε * (∫ s in (0 : ℝ)..t, ‖c8MatrixResidual s‖)) := by
      rfl
    rw [← hc]
    dsimp only [t] at hcharge_sharp ⊢
    linarith
  exact live_cell_return_interval_near_approx unitParams ψ hψ' hnorm ht
    hw_dom hw_deriv hr_eq hr_cont p_d (3 * (1 / 50000)) (2 / 10 ^ 9)
    hrem (exportAmpC c8_amp_re c8_amp_im) hδ hA_lo_nn hA_lo_ref hA_hi_ref
    hplo hphi hcharge'

lemma norm_star_sub_self_sq (a : ℂ) : ‖star a - a‖ ^ 2 = 4 * a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

lemma c2_seed_near_real :
    ‖conjL2 4 (c2JCLM (toCVec c2c)) - c2JCLM (toCVec c2c)‖ ≤ 1 / 100 := by
  let w : Fin 5 → ℂ := fun i => (toCMat c2V *ᵥ toCVec c2c) (c2SupportRow i)
  have hψ : c2JCLM (toCVec c2c) = hermiteSpanCLM c2SupportOcc w := by
    simp [c2JCLM, c2Jlin, hermiteSpanCLM, w]
  have hconj : conjL2 4 (c2JCLM (toCVec c2c)) =
      hermiteSpanCLM c2SupportOcc (star w) := by
    rw [hψ]
    exact conjL2_hermiteSpanCLM c2SupportOcc w
  have hdiff : conjL2 4 (c2JCLM (toCVec c2c)) - c2JCLM (toCVec c2c) =
      hermiteSpanCLM c2SupportOcc (star w - w) := by
    rw [hconj, hψ, map_sub]
  have hw_im : ∀ i : Fin 5,
      (w i).im = (((c2V *ᵥ c2c) (c2SupportRow i)).im : ℝ) := by
    intro i
    simp [w, toCMat_mulVec_toCVec, toCVec, BookProof.Phi4.MomRankTwo.toComplex]
  have hnorm_sq : ‖conjL2 4 (c2JCLM (toCVec c2c)) -
      c2JCLM (toCVec c2c)‖ ^ 2 =
      4 * ∑ i : Fin 5, (((c2V *ᵥ c2c) (c2SupportRow i)).im : ℝ) ^ 2 := by
    rw [hdiff, hermiteSpanCLM_norm_sq c2SupportOcc_injective]
    simp_rw [Pi.sub_apply, Pi.star_apply, norm_star_sub_self_sq]
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw_im i]
  have hQ : (∑ i : Fin 5, ((c2V *ᵥ c2c) (c2SupportRow i)).im ^ 2) ≤
      (1 / 100000 : ℚ) := by
    decide +kernel
  have hQ' : ((∑ i : Fin 5, ((c2V *ᵥ c2c) (c2SupportRow i)).im ^ 2 : ℚ) : ℝ) ≤
      ((1 / 100000 : ℚ) : ℝ) := by exact_mod_cast hQ
  have hsum_cast : (∑ i : Fin 5,
      (((c2V *ᵥ c2c) (c2SupportRow i)).im : ℝ) ^ 2) =
      ((∑ i : Fin 5, ((c2V *ᵥ c2c) (c2SupportRow i)).im ^ 2 : ℚ) : ℝ) := by
    push_cast
    rfl
  have hsq : ‖conjL2 4 (c2JCLM (toCVec c2c)) - c2JCLM (toCVec c2c)‖ ^ 2 ≤
      (1 / 100 : ℝ) ^ 2 := by
    rw [hnorm_sq, hsum_cast]
    nlinarith [hQ']
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

lemma c8_seed_near_real :
    ‖conjL2 4 (c8JCLM (toCVec c8c)) - c8JCLM (toCVec c8c)‖ ≤ 1 / 250 := by
  let w : Fin 70 → ℂ := fun i => (toCMat c8V *ᵥ toCVec c8c) (c8SupportRow i)
  have hψ : c8JCLM (toCVec c8c) = hermiteSpanCLM c8SupportOcc w := by
    simp [c8JCLM, c8Jlin, hermiteSpanCLM, w]
  have hconj : conjL2 4 (c8JCLM (toCVec c8c)) =
      hermiteSpanCLM c8SupportOcc (star w) := by
    rw [hψ]
    exact conjL2_hermiteSpanCLM c8SupportOcc w
  have hdiff : conjL2 4 (c8JCLM (toCVec c8c)) - c8JCLM (toCVec c8c) =
      hermiteSpanCLM c8SupportOcc (star w - w) := by
    rw [hconj, hψ, map_sub]
  have hw_im : ∀ i : Fin 70,
      (w i).im = (((c8V *ᵥ c8c) (c8SupportRow i)).im : ℝ) := by
    intro i
    simp [w, toCMat_mulVec_toCVec, toCVec, BookProof.Phi4.MomRankTwo.toComplex]
  have hnorm_sq : ‖conjL2 4 (c8JCLM (toCVec c8c)) -
      c8JCLM (toCVec c8c)‖ ^ 2 =
      4 * ∑ i : Fin 70, (((c8V *ᵥ c8c) (c8SupportRow i)).im : ℝ) ^ 2 := by
    rw [hdiff, hermiteSpanCLM_norm_sq c8SupportOcc_injective]
    simp_rw [Pi.sub_apply, Pi.star_apply, norm_star_sub_self_sq]
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw_im i]
  have hQ : (∑ i : Fin 70, ((c8V *ᵥ c8c) (c8SupportRow i)).im ^ 2) ≤
      (1 / 1000000 : ℚ) := by
    decide +kernel
  have hQ' : ((∑ i : Fin 70, ((c8V *ᵥ c8c) (c8SupportRow i)).im ^ 2 : ℚ) : ℝ) ≤
      ((1 / 1000000 : ℚ) : ℝ) := by exact_mod_cast hQ
  have hsum_cast : (∑ i : Fin 70,
      (((c8V *ᵥ c8c) (c8SupportRow i)).im : ℝ) ^ 2) =
      ((∑ i : Fin 70, ((c8V *ᵥ c8c) (c8SupportRow i)).im ^ 2 : ℚ) : ℝ) := by
    push_cast
    rfl
  have hsq : ‖conjL2 4 (c8JCLM (toCVec c8c)) - c8JCLM (toCVec c8c)‖ ^ 2 ≤
      (1 / 250 : ℝ) ^ 2 := by
    rw [hnorm_sq, hsum_cast]
    nlinarith [hQ']
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

theorem live_c2m2_return_certificate_seed :
    let a_exact : ℂ := ⟪c2JCLM (toCVec c2c),
      innerStoneFlow unitParams (1 / 100) (c2JCLM (toCVec c2c))⟫_ℂ
    (c2_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c2_prob_hi : ℝ) := by
  exact live_c2m2_return_certificate_sharp_norm c2_seed_near_real
    c2JCLM_seed_norm_le_two (by norm_num) (by norm_num)

theorem live_c8m4_return_certificate_seed :
    let a_exact : ℂ := ⟪c8JCLM (toCVec c8c),
      innerStoneFlow unitParams (1 / 20) (c8JCLM (toCVec c8c))⟫_ℂ
    (c8_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c8_prob_hi : ℝ) := by
  exact live_c8m4_return_certificate_degree10 c8_seed_near_real
    c8JCLM_seed_norm_le (by norm_num) (by norm_num)

end BookProof.Phi4.LiveMatrix
