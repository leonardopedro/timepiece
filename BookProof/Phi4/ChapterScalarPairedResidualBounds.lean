import BookProof.Phi4.ChapterScalarPairedGram
import BookProof.Phi4.ChapterScalarPairedPathMismatch
import BookProof.Phi4.ChapterScalarPairedMatrixFinal

/-!
# Gram-form bounds for the continuous paired residuals

This module rewrites the finite-window part of each continuous residual through
the Gram matrix `R†R`, and adds the finite mismatch error.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponsePath
open BookProof.Phi4.PairedResponse
open BookProof.Phi4.PairedResponseWide
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open MvPolynomial Matrix
open scoped InnerProductSpace

lemma pairedWindowBasisCLM_eq_span_mulVec (V : Fin 5 → Fin 450 → QI)
    (v : Fin 5 → ℂ) :
    pairedWindowBasisCLM V v =
      pairedWindowSpan (toCMat (pairedVMat V) *ᵥ v) := by
  change pairedWindowSpan (pairedWindowCoordsLM V v) =
    pairedWindowSpan (toCMat (pairedVMat V) *ᵥ v)
  congr 1
  funext i
  simp only [pairedWindowCoordsLM, LinearMap.coe_mk, AddHom.coe_mk,
    pairedVMat, toCMat, BookProof.Phi4.MomRankTwo.toCMat, Matrix.map_apply,
    Matrix.mulVec, dotProduct, toCVec]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pairedWindowSpan_R_norm_sq_le (R : Mat 450 5) (y : Fin 5 → ℂ) :
    ‖pairedWindowSpan (toCMat R *ᵥ y)‖ ^ 2 =
      (star y ⬝ᵥ (toCMat (pairedRLitS R) *ᵥ y)).re :=
  pairedWindowSpan_norm_sq_mulVec R y

lemma pairedWindowSpan_R_norm_le (R : Mat 450 5) (y : Fin 5 → ℂ) :
    ‖pairedWindowSpan (toCMat R *ᵥ y)‖ ≤
      Real.sqrt ((star y ⬝ᵥ (toCMat (pairedRLitS R) *ᵥ y)).re) := by
  rw [← pairedWindowSpan_R_norm_sq_le R y]
  exact Real.le_sqrt_of_sq_le (by simp)

lemma pairedBaseResidual_norm_le_span (s : ℝ) :
    ‖pairedBaseContinuousResidual s‖ ≤
      Real.sqrt
        ((star (matrixExpVec pairedBaseG pairedBasec s) ⬝ᵥ
          (toCMat pairedBaseS *ᵥ matrixExpVec pairedBaseG pairedBasec s)).re) +
        (2100 / 10 ^ 12 : ℝ) * ‖matrixExpVec pairedBaseG pairedBasec s‖ := by
  have hm := pairedWindowResidual_sub_span_le pairedBase_colZeroOff
    (fun j => (paired_base_col_normSq_bounds j).2)
    (fun a => pairedMom_hermiteMvLp_mem_domain (p := unitParams) a)
    pairedBase_action_col_err_le pairedBaseBasis_mem_operatorDomain
    (G := pairedBaseG) (c := pairedBasec) s
  have hrew : pairedRmat 1 1 pairedBaseBasis pairedBaseG = pairedBaseRLit :=
    pairedBaseRmat_eq_lit
  rw [hrew] at hm
  rw [pairedBaseContinuousResidual]
  calc ‖pairedWindowResidual (innerSelfAdjoint unitParams) pairedBaseBasis
        pairedBaseBasis_mem_operatorDomain pairedBaseG pairedBasec s‖
      ≤ ‖pairedWindowResidual (innerSelfAdjoint unitParams) pairedBaseBasis
          pairedBaseBasis_mem_operatorDomain pairedBaseG pairedBasec s -
          pairedWindowSpan (toCMat pairedBaseRLit *ᵥ
            matrixExpVec pairedBaseG pairedBasec s)‖ +
        ‖pairedWindowSpan (toCMat pairedBaseRLit *ᵥ
            matrixExpVec pairedBaseG pairedBasec s)‖ := by
        let a : L2d 4 := pairedWindowResidual (innerSelfAdjoint unitParams)
          pairedBaseBasis pairedBaseBasis_mem_operatorDomain
          pairedBaseG pairedBasec s
        let b : L2d 4 := pairedWindowSpan (toCMat pairedBaseRLit *ᵥ
          matrixExpVec pairedBaseG pairedBasec s)
        have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
          have h := norm_add_le (a - b) b
          have heq : (a - b) + b = a := sub_add_cancel a b
          rw [heq] at h
          exact h
        exact htri
      _ ≤ (2100 / 10 ^ 12 : ℝ) * ‖matrixExpVec pairedBaseG pairedBasec s‖ +
        Real.sqrt ((star (matrixExpVec pairedBaseG pairedBasec s) ⬝ᵥ
          (toCMat pairedBaseS *ᵥ matrixExpVec pairedBaseG pairedBasec s)).re) := by
        have hspan := pairedWindowSpan_R_norm_le pairedBaseRLit
          (matrixExpVec pairedBaseG pairedBasec s)
        exact add_le_add hm hspan
      _ = Real.sqrt ((star (matrixExpVec pairedBaseG pairedBasec s) ⬝ᵥ
          (toCMat pairedBaseS *ᵥ matrixExpVec pairedBaseG pairedBasec s)).re) +
        (2100 / 10 ^ 12 : ℝ) * ‖matrixExpVec pairedBaseG pairedBasec s‖ := by
        ring

lemma pairedCoupledResidual_norm_le_span (s : ℝ) :
    ‖pairedCoupledContinuousResidual s‖ ≤
      Real.sqrt
        ((star (matrixExpVec pairedCoupledG pairedCoupledc s) ⬝ᵥ
          (toCMat pairedCoupledS *ᵥ
            matrixExpVec pairedCoupledG pairedCoupledc s)).re) +
        (2100 / 10 ^ 12 : ℝ) *
          ‖matrixExpVec pairedCoupledG pairedCoupledc s‖ := by
  have hm := pairedWindowResidual_sub_span_le pairedCoupled_colZeroOff
    (fun j => (paired_coupled_col_normSq_bounds j).2)
    (fun a => pairedMom_hermiteMvLp_mem_domain (p := pairedCoupledParams) a)
    pairedCoupled_action_col_err_le pairedCoupledBasis_mem_operatorDomain
    (G := pairedCoupledG) (c := pairedCoupledc) s
  have hrew : pairedRmat (11 / 10) 1 pairedCoupledBasis pairedCoupledG =
      pairedCoupledRLit := pairedCoupledRmat_eq_lit
  rw [hrew] at hm
  rw [pairedCoupledContinuousResidual]
  calc ‖pairedWindowResidual (innerSelfAdjoint pairedCoupledParams)
        pairedCoupledBasis pairedCoupledBasis_mem_operatorDomain
        pairedCoupledG pairedCoupledc s‖
      ≤ ‖pairedWindowResidual (innerSelfAdjoint pairedCoupledParams)
          pairedCoupledBasis pairedCoupledBasis_mem_operatorDomain
          pairedCoupledG pairedCoupledc s -
          pairedWindowSpan (toCMat pairedCoupledRLit *ᵥ
            matrixExpVec pairedCoupledG pairedCoupledc s)‖ +
        ‖pairedWindowSpan (toCMat pairedCoupledRLit *ᵥ
            matrixExpVec pairedCoupledG pairedCoupledc s)‖ := by
        let a : L2d 4 := pairedWindowResidual (innerSelfAdjoint pairedCoupledParams) pairedCoupledBasis
          pairedCoupledBasis_mem_operatorDomain pairedCoupledG pairedCoupledc s
        let b : L2d 4 := pairedWindowSpan (toCMat pairedCoupledRLit *ᵥ
          matrixExpVec pairedCoupledG pairedCoupledc s)
        have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
          have h := norm_add_le (a - b) b
          have heq : (a - b) + b = a := sub_add_cancel a b
          rw [heq] at h
          exact h
        exact htri
      _ ≤ (2100 / 10 ^ 12 : ℝ) *
          ‖matrixExpVec pairedCoupledG pairedCoupledc s‖ +
        Real.sqrt ((star (matrixExpVec pairedCoupledG pairedCoupledc s) ⬝ᵥ
          (toCMat pairedCoupledS *ᵥ
            matrixExpVec pairedCoupledG pairedCoupledc s)).re) := by
        have hspan := pairedWindowSpan_R_norm_le pairedCoupledRLit
          (matrixExpVec pairedCoupledG pairedCoupledc s)
        exact add_le_add hm hspan
      _ = Real.sqrt ((star (matrixExpVec pairedCoupledG pairedCoupledc s) ⬝ᵥ
          (toCMat pairedCoupledS *ᵥ
            matrixExpVec pairedCoupledG pairedCoupledc s)).re) +
        (2100 / 10 ^ 12 : ℝ) *
          ‖matrixExpVec pairedCoupledG pairedCoupledc s‖ := by ring

lemma pairedSpreadResidual_norm_le_span (s : ℝ) :
    ‖pairedSpreadContinuousResidual s‖ ≤
      Real.sqrt
        ((star (matrixExpVec pairedSpreadG pairedSpreadc s) ⬝ᵥ
          (toCMat pairedSpreadS *ᵥ
            matrixExpVec pairedSpreadG pairedSpreadc s)).re) +
        (2100 / 10 ^ 12 : ℝ) *
          ‖matrixExpVec pairedSpreadG pairedSpreadc s‖ := by
  have hm := pairedWindowResidual_sub_span_le pairedSpread_colZeroOff
    (fun j => (paired_spread_col_normSq_bounds j).2)
    (fun a => paired_hermiteMvLp_mem_domain (p := unitParams) (3 / 2) a)
    pairedSpread_action_col_err_le pairedSpreadBasis_mem_operatorDomain
    (G := pairedSpreadG) (c := pairedSpreadc) s
  have hrew : pairedRmat 1 (3 / 2) pairedSpreadBasis pairedSpreadG =
      pairedSpreadRLit := pairedSpreadRmat_eq_lit
  rw [hrew] at hm
  rw [pairedSpreadContinuousResidual]
  calc ‖pairedWindowResidual (pairedWideSelfAdjoint unitParams (3 / 2))
        pairedSpreadBasis pairedSpreadBasis_mem_operatorDomain
        pairedSpreadG pairedSpreadc s‖
      ≤ ‖pairedWindowResidual (pairedWideSelfAdjoint unitParams (3 / 2))
          pairedSpreadBasis pairedSpreadBasis_mem_operatorDomain
          pairedSpreadG pairedSpreadc s -
          pairedWindowSpan (toCMat pairedSpreadRLit *ᵥ
            matrixExpVec pairedSpreadG pairedSpreadc s)‖ +
        ‖pairedWindowSpan (toCMat pairedSpreadRLit *ᵥ
            matrixExpVec pairedSpreadG pairedSpreadc s)‖ := by
        let a : L2d 4 := pairedWindowResidual (pairedWideSelfAdjoint unitParams (3 / 2)) pairedSpreadBasis
          pairedSpreadBasis_mem_operatorDomain pairedSpreadG pairedSpreadc s
        let b : L2d 4 := pairedWindowSpan (toCMat pairedSpreadRLit *ᵥ
          matrixExpVec pairedSpreadG pairedSpreadc s)
        have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
          have h := norm_add_le (a - b) b
          have heq : (a - b) + b = a := sub_add_cancel a b
          rw [heq] at h
          exact h
        exact htri
      _ ≤ (2100 / 10 ^ 12 : ℝ) *
          ‖matrixExpVec pairedSpreadG pairedSpreadc s‖ +
        Real.sqrt ((star (matrixExpVec pairedSpreadG pairedSpreadc s) ⬝ᵥ
          (toCMat pairedSpreadS *ᵥ
            matrixExpVec pairedSpreadG pairedSpreadc s)).re) := by
        have hspan := pairedWindowSpan_R_norm_le pairedSpreadRLit
          (matrixExpVec pairedSpreadG pairedSpreadc s)
        exact add_le_add hm hspan
      _ = Real.sqrt ((star (matrixExpVec pairedSpreadG pairedSpreadc s) ⬝ᵥ
          (toCMat pairedSpreadS *ᵥ
            matrixExpVec pairedSpreadG pairedSpreadc s)).re) +
        (2100 / 10 ^ 12 : ℝ) *
          ‖matrixExpVec pairedSpreadG pairedSpreadc s‖ := by ring


lemma inner_conjL2_pairedWindowSpan (u v : Fin 450 → ℂ) :
    ⟪conjL2 4 (pairedWindowSpan u), pairedWindowSpan v⟫_ℂ =
      u ⬝ᵥ v := by
  change ⟪conjL2 4 (hermiteSpanCLM pairedWindowOcc u),
    hermiteSpanCLM pairedWindowOcc v⟫_ℂ = u ⬝ᵥ v
  exact inner_conjL2_hermiteSpan pairedWindowOcc pairedWindowOcc_injective u v

lemma inner_conj_pairedPathResidual (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5)
    (y z : Fin 5 → ℂ) :
    ⟪conjL2 4 (pairedWindowSpan (toCMat (pairedVMat V) *ᵥ y)),
      pairedWindowSpan (toCMat R *ᵥ z)⟫_ℂ =
      y ⬝ᵥ (toCMat (pairedRLitPT V R) *ᵥ z) := by
  rw [inner_conjL2_pairedWindowSpan]
  rw [dot_mulVec_transpose (toCMat (pairedVMat V)) y (toCMat R *ᵥ z)]
  rw [toCMat_pairedRLitPT_eq]
  rw [← Matrix.mulVec_mulVec]


lemma pairedWindowSpan_norm_le_sqrt_card (u : Fin 450 → ℂ) :
    ‖pairedWindowSpan u‖ ≤ Real.sqrt 450 * ‖u‖ := by
  have hsq := pairedWindowSpan_norm_sq u
  have hle : (∑ i : Fin 450, ‖u i‖ ^ 2) ≤ (450 : ℝ) * ‖u‖ ^ 2 := by
    calc (∑ i : Fin 450, ‖u i‖ ^ 2)
        ≤ ∑ _i : Fin 450, ‖u‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
      _ = (450 : ℝ) * ‖u‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]
  have hsqrt : ‖pairedWindowSpan u‖ ≤ Real.sqrt ((450 : ℝ) * ‖u‖ ^ 2) := by
    calc ‖pairedWindowSpan u‖
        = Real.sqrt (‖pairedWindowSpan u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((450 : ℝ) * ‖u‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hsq]
          exact hle
  calc ‖pairedWindowSpan u‖
      ≤ Real.sqrt ((450 : ℝ) * ‖u‖ ^ 2) := hsqrt
    _ = Real.sqrt 450 * ‖u‖ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 450),
          Real.sqrt_sq (norm_nonneg _)]

lemma pairedInner_diff_gram_le
    (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5)
    (G : Mat 5 5) (c : Fin 5 → QI)
    {path res : ℝ → L2d 4} {leak t s : ℝ}
    (hleak : 0 ≤ leak)
    (hpath : ∀ u : ℝ, path u =
      pairedWindowSpan (toCMat (pairedVMat V) *ᵥ matrixExpVec G c u))
    (hres : ‖res s - pairedWindowSpan
        (toCMat R *ᵥ matrixExpVec G c s)‖ ≤ leak * ‖matrixExpVec G c s‖) :
    ‖⟪conjL2 4 (path (t - s)), res s⟫_ℂ -
      matrixExpVec G c (t - s) ⬝ᵥ
        (toCMat (pairedRLitPT V R) *ᵥ matrixExpVec G c s)‖ ≤
      Real.sqrt 450 * leak *
        ‖toCMat (pairedVMat V) *ᵥ matrixExpVec G c (t - s)‖ *
        ‖matrixExpVec G c s‖ := by
  let y1 : Fin 5 → ℂ := matrixExpVec G c (t - s)
  let y2 : Fin 5 → ℂ := matrixExpVec G c s
  let span1 : L2d 4 := pairedWindowSpan (toCMat (pairedVMat V) *ᵥ y1)
  let span2 : L2d 4 := pairedWindowSpan (toCMat R *ᵥ y2)
  let e : L2d 4 := res s - span2
  have hpath1 : path (t - s) = span1 := hpath (t - s)
  have hres_eq : res s = span2 + e := by
    dsimp [e]
    abel
  have hgram : y1 ⬝ᵥ (toCMat (pairedRLitPT V R) *ᵥ y2) =
      ⟪conjL2 4 span1, span2⟫_ℂ := by
    dsimp [span1, span2, y1, y2]
    exact (inner_conj_pairedPathResidual V R y1 y2).symm
  have hident : ⟪conjL2 4 (path (t - s)), res s⟫_ℂ -
      y1 ⬝ᵥ (toCMat (pairedRLitPT V R) *ᵥ y2) =
      ⟪conjL2 4 span1, e⟫_ℂ := by
    rw [hpath1, hres_eq, inner_add_right, hgram]
    abel
  rw [hident]
  calc ‖⟪conjL2 4 span1, e⟫_ℂ‖
      ≤ ‖conjL2 4 span1‖ * ‖e‖ := norm_inner_le_norm _ _
    _ = ‖span1‖ * ‖e‖ := by rw [norm_conjL2]
    _ ≤ ‖span1‖ * (leak * ‖y2‖) := by
        gcongr
    _ ≤ (Real.sqrt 450 * ‖toCMat (pairedVMat V) *ᵥ y1‖) * (leak * ‖y2‖) := by
        have hspannorm := pairedWindowSpan_norm_le_sqrt_card
          (toCMat (pairedVMat V) *ᵥ y1)
        have hnn : 0 ≤ leak * ‖y2‖ := mul_nonneg hleak (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right hspannorm hnn
    _ = Real.sqrt 450 * leak * ‖toCMat (pairedVMat V) *ᵥ y1‖ * ‖y2‖ := by ring

end BookProof.Phi4.PairedAction
