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
      ring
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

end BookProof.Phi4.LiveMatrix


