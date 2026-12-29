import BookProof.Phi4.ChapterScalarPairedPathMismatch

/-!
# Finite-window residual representation for the paired-response paths (`X3c`)

This module identifies the derivative of an embedded Krylov path with the
window span of `pairedVG V G *ᵥ y`, and shows that the continuous residual
differs from the finite window residual `pairedRmat *ᵥ y` by at most
`(2100 / 10^12) * ‖y‖`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseWide
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponsePath
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix
open scoped InnerProductSpace

/-- The `450 × 5` derivative action matrix `V G`. -/
def pairedVG (V : Fin 5 → Fin 450 → QI) (G : Mat 5 5) : Mat 450 5 :=
  fun i j => ∑ k : Fin 5, V k i * G k j

/-- The `450 × 5` rational residual matrix `V G + i M`. -/
noncomputable def pairedRmat (lam wq : ℚ)
    (V : Fin 5 → Fin 450 → QI) (G : Mat 5 5) : Mat 450 5 :=
  pairedVG V G + (qi 0 1) • pairedMmid lam wq V

lemma pairedWindowSpan_add (u v : Fin 450 → ℂ) :
    pairedWindowSpan (u + v) = pairedWindowSpan u + pairedWindowSpan v := by
  unfold pairedWindowSpan
  rw [map_add]

lemma pairedWindowSpan_smul (a : ℂ) (u : Fin 450 → ℂ) :
    pairedWindowSpan (a • u) = a • pairedWindowSpan u := by
  unfold pairedWindowSpan
  rw [map_smul]

lemma toCMat_pairedVG_apply (V : Fin 5 → Fin 450 → QI) (G : Mat 5 5)
    (i : Fin 450) (k : Fin 5) :
    toCMat (pairedVG V G) i k =
      ∑ j : Fin 5, toCMat G j k * toCVec (V j) i := by
  simp only [pairedVG, toCVec, toCMat, BookProof.Phi4.MomRankTwo.toCMat,
    Matrix.map_apply, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pairedVG_mulVec_eq {V : Fin 5 → Fin 450 → QI} {G : Mat 5 5}
    (v : Fin 5 → ℂ) :
    pairedWindowCoordsLM V (toCLin G v) =
      toCMat (pairedVG V G) *ᵥ v := by
  funext i
  simp only [pairedWindowCoordsLM, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVec, dotProduct, toCLin_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [toCMat_pairedVG_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pairedWindowPathDeriv_eq_span {V : Fin 5 → Fin 450 → QI}
    {G : Mat 5 5} {c : Fin 5 → QI} (s : ℝ) :
    pairedWindowPathDeriv V G c s =
      pairedWindowSpan (toCMat (pairedVG V G) *ᵥ matrixExpVec G c s) := by
  unfold pairedWindowPathDeriv pairedWindowBasisCLM pairedWindowSpan
  change hermiteSpanCLM pairedWindowOcc
      (pairedWindowCoordsLM V (toCLin G (matrixExpVec G c s))) =
    hermiteSpanCLM pairedWindowOcc
      (toCMat (pairedVG V G) *ᵥ matrixExpVec G c s)
  rw [pairedVG_mulVec_eq]

lemma pairedRmat_mulVec_eq (lam wq : ℚ) (V : Fin 5 → Fin 450 → QI)
    (G : Mat 5 5) (v : Fin 5 → ℂ) :
    toCMat (pairedRmat lam wq V G) *ᵥ v =
      toCMat (pairedVG V G) *ᵥ v +
        Complex.I • (toCMat (pairedMmid lam wq V) *ᵥ v) := by
  change BookProof.Phi4.MomRankTwo.toCMat
      (pairedVG V G + qi 0 1 • pairedMmid lam wq V) *ᵥ v =
    BookProof.Phi4.MomRankTwo.toCMat (pairedVG V G) *ᵥ v +
      Complex.I • (BookProof.Phi4.MomRankTwo.toCMat (pairedMmid lam wq V) *ᵥ v)
  rw [BookProof.Phi4.MomRankTwo.toCMat_add,
    BookProof.Phi4.MomRankTwo.toCMat_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
  congr 1
  have hq : BookProof.Phi4.MomRankTwo.toComplex (qi 0 1) = Complex.I := by
    simp [qi, BookProof.Phi4.MomRankTwo.toComplex]
  rw [hq]

set_option maxHeartbeats 1000000 in
lemma pairedWindowResidual_eq_span_add
    {V : Fin 5 → Fin 450 → QI} (hzero : pairedColZeroOffOK V = true)
    (hVnorm : ∀ j : Fin 5, frobSqVec (V j) ≤ (1 : ℚ) + 1 / 10 ^ 12)
    {T : UnboundedSelfAdjoint (L2d 4)} {lam wq : ℚ}
    (hdom : ∀ a : Occ, hermiteMvLp (toF a) ∈ T.domain)
    (hcol : ∀ r : Fin 210,
      ‖T.op ⟨hermiteMvLp (toF (pairedSupportFun r)), hdom (pairedSupportFun r)⟩ -
        pairedWindowSpan (fun i : Fin 450 =>
          BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r))‖ ≤
        (1 / 10 ^ 12 : ℝ))
    (hdomW : ∀ v : Fin 5 → ℂ, pairedWindowBasisCLM V v ∈ T.domain)
    {G : Mat 5 5} {c : Fin 5 → QI} (s : ℝ) :
    pairedWindowResidual T V hdomW G c s =
      pairedWindowSpan (toCMat (pairedRmat lam wq V G) *ᵥ
        matrixExpVec G c s) +
      Complex.I • (T.op ⟨pairedWindowBasisCLM V (matrixExpVec G c s),
          hdomW (matrixExpVec G c s)⟩ -
        pairedWindowSpan (toCMat (pairedMmid lam wq V) *ᵥ
          matrixExpVec G c s)) := by
  let y : Fin 5 → ℂ := matrixExpVec G c s
  have hM : toCMat (pairedRmat lam wq V G) *ᵥ y =
      toCMat (pairedVG V G) *ᵥ y +
        Complex.I • (toCMat (pairedMmid lam wq V) *ᵥ y) :=
    pairedRmat_mulVec_eq lam wq V G y
  change pairedWindowPathDeriv V G c s +
      Complex.I • T.op ⟨pairedWindowBasisCLM V (matrixExpVec G c s),
        hdomW (matrixExpVec G c s)⟩ =
    pairedWindowSpan (toCMat (pairedRmat lam wq V G) *ᵥ
        matrixExpVec G c s) +
      Complex.I • (T.op ⟨pairedWindowBasisCLM V (matrixExpVec G c s),
          hdomW (matrixExpVec G c s)⟩ -
        pairedWindowSpan (toCMat (pairedMmid lam wq V) *ᵥ
          matrixExpVec G c s))
  rw [hM, pairedWindowSpan_add, pairedWindowSpan_smul,
    pairedWindowPathDeriv_eq_span (V := V) (G := G) (c := c) s]
  simp only [smul_sub]
  abel

set_option maxHeartbeats 1000000 in
lemma pairedWindowResidual_sub_span_le
    {V : Fin 5 → Fin 450 → QI} (hzero : pairedColZeroOffOK V = true)
    (hVnorm : ∀ j : Fin 5, frobSqVec (V j) ≤ (1 : ℚ) + 1 / 10 ^ 12)
    {T : UnboundedSelfAdjoint (L2d 4)} {lam wq : ℚ}
    (hdom : ∀ a : Occ, hermiteMvLp (toF a) ∈ T.domain)
    (hcol : ∀ r : Fin 210,
      ‖T.op ⟨hermiteMvLp (toF (pairedSupportFun r)), hdom (pairedSupportFun r)⟩ -
        pairedWindowSpan (fun i : Fin 450 =>
          BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r))‖ ≤
        (1 / 10 ^ 12 : ℝ))
    (hdomW : ∀ v : Fin 5 → ℂ, pairedWindowBasisCLM V v ∈ T.domain)
    {G : Mat 5 5} {c : Fin 5 → QI} (s : ℝ) :
    ‖pairedWindowResidual T V hdomW G c s -
      pairedWindowSpan (toCMat (pairedRmat lam wq V G) *ᵥ
        matrixExpVec G c s)‖ ≤
      (2100 / 10 ^ 12 : ℝ) * ‖matrixExpVec G c s‖ := by
  rw [pairedWindowResidual_eq_span_add hzero hVnorm hdom hcol hdomW s]
  have hdomEq : (⟨pairedWindowBasisCLM V (matrixExpVec G c s),
      hdomW (matrixExpVec G c s)⟩ : T.domain) =
      (⟨pairedWindowBasisCLM V (matrixExpVec G c s),
        pairedWindowBasisCLM_mem_domain_of_occ hzero hdom
          (matrixExpVec G c s)⟩ : T.domain) := Subtype.ext rfl
  have hdiff : (pairedWindowSpan (toCMat (pairedRmat lam wq V G) *ᵥ
        matrixExpVec G c s) +
      Complex.I • (T.op ⟨pairedWindowBasisCLM V (matrixExpVec G c s),
          hdomW (matrixExpVec G c s)⟩ -
        pairedWindowSpan (toCMat (pairedMmid lam wq V) *ᵥ
          matrixExpVec G c s))) -
      pairedWindowSpan (toCMat (pairedRmat lam wq V G) *ᵥ
        matrixExpVec G c s) =
      Complex.I • (T.op ⟨pairedWindowBasisCLM V (matrixExpVec G c s),
          hdomW (matrixExpVec G c s)⟩ -
        pairedWindowSpan (toCMat (pairedMmid lam wq V) *ᵥ
          matrixExpVec G c s)) := by
    abel
  rw [hdiff, norm_smul, Complex.norm_I, one_mul]
  have hm := pairedWindowOp_sub_pairedMmid_le hzero hVnorm hdom hcol
    (matrixExpVec G c s)
  rw [hdomEq] at hm
  exact hm

end BookProof.Phi4.PairedAction
