import BookProof.Phi4.ChapterScalarPairedSupport
import BookProof.Phi4.ChapterScalarPairedResponseWide

/-!
# Hermite action of the paired-response models (`X3c`)

This module extends the `c2`/`c8` Hamiltonian-term calculus to the two
parameter changes of the paired-response cells:

* `coupled`: `λ = 11 / 10`, `w = 1`,
* `spread`:  `λ = 1`, `w = 3 / 2`,

and proves the matching occupation action for the wide model.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.ModeQuadratic
open BookProof.Phi4.PairedResponseWide
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix

/-- Generalized action terms on the occupation `a` in dimension `4`. -/
def pairedHamTerms (lam w : ℚ) (a : Occ) : List (Occ × ℚ) :=
  scaleTerms (-(1 / 8)) (lop2Terms (-1) 0 a) ++
    scaleTerms (lam / 4) (wallTerms a) ++
    scaleTerms (w * w / 2) (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a)

lemma pairedHamTerms_sumTerms (lam w : ℚ) (a : Occ) :
    sumTerms (pairedHamTerms lam w a) =
      ((-(1 / 8) : ℚ) : ℂ) • sumTerms (lop2Terms (-1) 0 a) +
        ((lam / 4 : ℚ) : ℂ) • sumTerms (wallTerms a) +
        ((w * w / 2 : ℚ) : ℂ) •
          sumTerms (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a) := by
  simp only [pairedHamTerms, sumTerms_append, sumTerms_scaleTerms]

/-- Polynomial action of the wide model on a product Hermite occupation. -/
lemma pairedWideModel_hermite_action (lam wq : ℚ) {p : Parameters}
    (hlam : p.coupling = (lam : ℝ)) (hv : p.vev = 1) (hlam0 : 0 ≤ (lam : ℝ))
    (w : ℝ) (hw : w = (wq : ℝ)) (a : Occ) :
    (pairedWideModel p w).innerHam
        ⟨pgLp (hermiteMv (toF a)), pgLp_mem_core _⟩ =
      pgLp (sumTerms (pairedHamTerms lam wq a)) := by
  rw [Model.innerHam_pgLp]
  simp only [Fin.sum_univ_one, Fin.sum_univ_four]
  have hmom : (pairedWideModel p w).momentum 0 = 0 := rfl
  rw [hmom, momOp_sq_hermiteMv]
  have hform0 : (pairedWideModel p w).form 0 =
      C (Real.sqrt (p.coupling / 2) : ℂ) * (X 0 * X 0 - C (p.vev ^ 2 : ℂ)) := by
    change wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2) = _
    simp only [wall, hv]
    norm_num
    rw [MvPolynomial.smul_eq_C_mul]
  have hform1 : (pairedWideModel p w).form 1 =
      (w : ℂ) • (X 1 * X 0 : MvPolynomial (Fin 4) ℂ) := rfl
  have hform2 : (pairedWideModel p w).form 2 =
      (w : ℂ) • (X 2 * X 0 : MvPolynomial (Fin 4) ℂ) := rfl
  have hform3 : (pairedWideModel p w).form 3 =
      (w : ℂ) • (X 3 * X 0 : MvPolynomial (Fin 4) ℂ) := rfl
  have hlam0' : 0 ≤ p.coupling / 2 := by
    rw [hlam]
    exact div_nonneg hlam0 (by norm_num)
  have hsqrt2 : (Real.sqrt (p.coupling / 2) : ℂ) *
      (Real.sqrt (p.coupling / 2) : ℂ) = ((lam / 2 : ℚ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam0']
    rw [hlam]
    norm_num
  have hwallSquare :
      C (Real.sqrt (p.coupling / 2) : ℂ) * (X 0 * X 0 - C (p.vev ^ 2 : ℂ)) *
          ((C (Real.sqrt (p.coupling / 2) : ℂ) *
              (X 0 * X 0 - C (p.vev ^ 2 : ℂ))) * hermiteMv (toF a)) =
        ((lam / 2 : ℚ) : ℂ) •
          ((X 0 ^ 2 - 1) * ((X 0 ^ 2 - 1) * hermiteMv (toF a))) := by
    have hpoly : (X 0 * X 0 - C (p.vev ^ 2 : ℂ) : MvPolynomial (Fin 4) ℂ) =
        X 0 ^ 2 - 1 := by
      rw [hv]
      norm_num
      ring
    rw [hpoly]
    simp only [MvPolynomial.smul_eq_C_mul]
    calc C (Real.sqrt (p.coupling / 2) : ℂ) * (X 0 ^ 2 - 1) *
            ((C (Real.sqrt (p.coupling / 2) : ℂ) * (X 0 ^ 2 - 1)) *
              hermiteMv (toF a))
        = (C (Real.sqrt (p.coupling / 2) : ℂ) *
            C (Real.sqrt (p.coupling / 2) : ℂ)) *
              ((X 0 ^ 2 - 1) * ((X 0 ^ 2 - 1) * hermiteMv (toF a))) := by ring
      _ = _ := by rw [← C_mul, hsqrt2]
  have hcrossSquare : ∀ i : Fin 4,
      (w : ℂ) • (X i * X 0 : MvPolynomial (Fin 4) ℂ) *
          (((w : ℂ) • (X i * X 0 : MvPolynomial (Fin 4) ℂ)) * hermiteMv (toF a)) =
        ((wq * wq : ℚ) : ℂ) •
          ((X i * X 0) * ((X i * X 0) * hermiteMv (toF a))) := by
    intro i
    have hwcast : ((w : ℂ) * (w : ℂ)) = ((wq * wq : ℚ) : ℂ) := by
      rw [hw]
      norm_num
    simp only [MvPolynomial.smul_eq_C_mul]
    calc C (w : ℂ) * (X i * X 0) * ((C (w : ℂ) * (X i * X 0)) * hermiteMv (toF a))
        = (C (w : ℂ) * C (w : ℂ)) *
            ((X i * X 0) * ((X i * X 0) * hermiteMv (toF a))) := by ring
      _ = C ((wq * wq : ℚ) : ℂ) *
            ((X i * X 0) * ((X i * X 0) * hermiteMv (toF a))) := by
          rw [← C_mul, hwcast]
  have hwallPoly : ((X 0 ^ 2 - 1) * ((X 0 ^ 2 - 1) * hermiteMv (toF a)) :
      MvPolynomial (Fin 4) ℂ) = sumTerms (wallTerms a) := by
    rw [← x2m1Op_apply, ← x2m1Op_apply]
    exact wall_eval a
  have hcrossPoly : ∀ i : Fin 4,
      ((X i * X 0) * ((X i * X 0) * hermiteMv (toF a)) :
        MvPolynomial (Fin 4) ℂ) = sumTerms (crossTerms i a) := by
    intro i
    rw [cross_poly_eq]
    exact cross_eval i a
  have hlop : lop (-1 : ℂ) 0 (lop (-1 : ℂ) 0 (hermiteMv (toF a))) =
      sumTerms (lop2Terms (-1) 0 a) := by
    simpa using lop2_hermiteMv (-1 : ℚ) 0 a
  rw [hform0, hform1, hform2, hform3]
  rw [hwallSquare]
  rw [hcrossSquare 1, hcrossSquare 2, hcrossSquare 3]
  rw [hwallPoly, hcrossPoly 1, hcrossPoly 2, hcrossPoly 3]
  rw [hlop]
  rw [pairedHamTerms_sumTerms]
  simp only [sumTerms_append, smul_add, smul_smul]
  apply congrArg pgLp
  have hmom : (((1 / 2 : ℝ) : ℂ) * (-(1 / 4 : ℚ) : ℂ)) =
      ((-(1 / 8) : ℚ) : ℂ) := by norm_num
  have hwallc : (((1 / 2 : ℝ) : ℂ) * ((lam / 2 : ℚ) : ℂ)) =
      ((lam / 4 : ℚ) : ℂ) := by push_cast; ring
  have hcrossc : (((1 / 2 : ℝ) : ℂ) * ((wq * wq : ℚ) : ℂ)) =
      ((wq * wq / 2 : ℚ) : ℂ) := by push_cast; ring
  rw [hmom, hwallc, hcrossc]
  module

lemma paired_hermiteMvLp_mem_domain {p : Parameters} (w : ℝ) (a : Occ) :
    hermiteMvLp (toF a) ∈ (pairedWideSelfAdjoint p w).domain := by
  have hp_core : pgLp (hermiteMv (toF a)) ∈ polyGaussCore (d := 4) :=
    pgLp_mem_core _
  obtain ⟨hdom, _⟩ := (pairedWideStoneFlow_isSelfAdjointExtension p w).1
    ⟨pgLp (hermiteMv (toF a)), hp_core⟩
  change (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) •
    pgLp (hermiteMv (toF a)) ∈ (pairedWideSelfAdjoint p w).domain
  exact Submodule.smul_mem _ _ hdom

lemma pairedWide_op_hermiteMvLp (lam wq : ℚ) {p : Parameters}
    (hlam : p.coupling = (lam : ℝ)) (hv : p.vev = 1) (hlam0 : 0 ≤ (lam : ℝ))
    (w : ℝ) (hw : w = (wq : ℝ)) (a : Occ) :
    (pairedWideSelfAdjoint p w).op
        ⟨hermiteMvLp (toF a), paired_hermiteMvLp_mem_domain w a⟩ =
      normSumTerms a (pairedHamTerms lam wq a) := by
  set q := hermiteMv (toF a)
  obtain ⟨hdom_q, hval⟩ := (pairedWideStoneFlow_isSelfAdjointExtension p w).1
    ⟨pgLp q, pgLp_mem_core q⟩
  have hsub : (⟨hermiteMvLp (toF a), paired_hermiteMvLp_mem_domain w a⟩ :
      (pairedWideSelfAdjoint p w).domain) =
      (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) • ⟨pgLp q, hdom_q⟩ := by
    apply Subtype.ext
    simp [q, hermiteMvLp]
  rw [hsub, map_smul]
  have hH : (pairedWideSelfAdjoint p w).op ⟨pgLp q, hdom_q⟩ =
      pgLp (sumTerms (pairedHamTerms lam wq a)) :=
    hval.trans (pairedWideModel_hermite_action lam wq hlam hv hlam0 w hw a)
  rw [hH]
  exact scale_pgLp_sumTerms a (pairedHamTerms lam wq a)

lemma pairedMom_hermiteMvLp_mem_domain {p : Parameters} (a : Occ) :
    hermiteMvLp (toF a) ∈ (innerSelfAdjoint p).domain := by
  have hp_core : pgLp (hermiteMv (toF a)) ∈ polyGaussCore (d := 4) :=
    pgLp_mem_core _
  obtain ⟨hdom, _⟩ := (innerStoneFlow_isSelfAdjointExtension p).1
    ⟨pgLp (hermiteMv (toF a)), hp_core⟩
  change (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) •
    pgLp (hermiteMv (toF a)) ∈ (innerSelfAdjoint p).domain
  exact Submodule.smul_mem _ _ hdom

lemma pairedMom_op_hermiteMvLp (lam wq : ℚ) {p : Parameters}
    (hlam : p.coupling = (lam : ℝ)) (hv : p.vev = 1) (hlam0 : 0 ≤ (lam : ℝ))
    (hw : wq = 1) (a : Occ) :
    (innerSelfAdjoint p).op
        ⟨hermiteMvLp (toF a), pairedMom_hermiteMvLp_mem_domain a⟩ =
      normSumTerms a (pairedHamTerms lam wq a) := by
  set q := hermiteMv (toF a)
  obtain ⟨hdom_q, hval⟩ := (innerStoneFlow_isSelfAdjointExtension p).1
    ⟨pgLp q, pgLp_mem_core q⟩
  have hsub : (⟨hermiteMvLp (toF a), pairedMom_hermiteMvLp_mem_domain a⟩ :
      (innerSelfAdjoint p).domain) =
      (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) • ⟨pgLp q, hdom_q⟩ := by
    apply Subtype.ext
    simp [q, hermiteMvLp]
  rw [hsub, map_smul]
  have hmodel : (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ =
      pgLp (sumTerms (pairedHamTerms lam wq a)) := by
    rw [← pairedWideModel_one_innerHam p]
    exact pairedWideModel_hermite_action lam wq hlam hv hlam0 1
      (by rw [hw]; norm_num) a
  have hH : (innerSelfAdjoint p).op ⟨pgLp q, hdom_q⟩ =
      pgLp (sumTerms (pairedHamTerms lam wq a)) := by
    simpa [innerSelfAdjoint] using hval.trans hmodel
  rw [hH]
  exact scale_pgLp_sumTerms a (pairedHamTerms lam wq a)

end BookProof.Phi4.PairedAction
