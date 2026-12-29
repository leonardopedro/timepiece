import BookProof.Phi4.ChapterScalarPairedBase
import BookProof.Phi4.ChapterScalarPairedCheckTerms
import BookProof.Phi4.ChapterScalarPairedCheckLookup
import BookProof.Phi4.ChapterScalarPairedCheckCoeffBase
import BookProof.Phi4.ChapterScalarPairedCheckCoeffCoupled
import BookProof.Phi4.ChapterScalarPairedCheckCoeffSpread
import BookProof.Phi4.ChapterScalarPairedResponsePath

/-!
# Rational action matrix of the paired-response cells (`X3c`)

This module combines the support-window, lookup and coefficient certificates
with the rational matrix identification proved in
`ChapterScalarPairedBase.lean`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseWide
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponsePath
open BookProof.Phi4.PairedResponsePath
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4.PairedAction
open MvPolynomial Matrix
open scoped InnerProductSpace

lemma paired_terms_mem_window (lam wq : ℚ) (r : Fin 210) :
    ∀ x ∈ pairedHamTerms lam wq (pairedSupportFun r),
      ∃ i : Fin 450, x.1 = pairedFullFun i := by
  intro x hx
  have hmemOcc : x.1 ∈ pairedHamOccs (pairedSupportFun r) := by
    have hmap := pairedHamTerms_map_fst lam wq (pairedSupportFun r)
    have : x.1 ∈ (pairedHamTerms lam wq (pairedSupportFun r)).map Prod.fst :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rwa [hmap] at this
  have htree : pairedFullKeyTree.mem (occKey x.1) = true :=
    List.all_eq_true.mp (pairedTermsInWindowKey_support r) x.1 hmemOcc
  have hkey : occKey x.1 ∈ pairedFullKeys := pairedFullKeyTree_mem_keys htree
  rw [pairedFullKeys_eq, List.mem_map] at hkey
  obtain ⟨i, _, hi⟩ := hkey
  exact ⟨i, occKey_inj hi.symm⟩

lemma paired_approx_action_col (lam wq : ℚ) (r : Fin 210) :
    pairedNormApproxTerms (pairedSupportFun r)
        (pairedHamTerms lam wq (pairedSupportFun r)) =
      pairedWindowSpan (fun i =>
        BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r)) := by
  rw [pairedNormApproxTerms_eq_span (pairedSupportFun r)
    (pairedHamTerms lam wq (pairedSupportFun r))
    (paired_terms_mem_window lam wq r)]
  congr 1
  funext i
  rw [pairedApproxVec_eq, pairedBmid_eq_toCMat]

lemma pairedBase_check : pairedCellCheckOK 1 1 = true := by
  unfold pairedCellCheckOK
  apply List.all_eq_true.mpr
  intro i _
  rw [pairedTermLookupTreeOK_support i, pairedTermCoeffOK_support_base i]
  rfl

lemma pairedCoupled_check : pairedCellCheckOK (11 / 10) 1 = true := by
  unfold pairedCellCheckOK
  apply List.all_eq_true.mpr
  intro i _
  rw [pairedTermLookupTreeOK_support i, pairedTermCoeffOK_support_coupled i]
  rfl

lemma pairedSpread_check : pairedCellCheckOK 1 (3 / 2) = true := by
  unfold pairedCellCheckOK
  apply List.all_eq_true.mpr
  intro i _
  rw [pairedTermLookupTreeOK_support i, pairedTermCoeffOK_support_spread i]
  rfl

lemma paired_action_col_mid_err_le (lam wq : ℚ)
    {T : UnboundedSelfAdjoint (L2d 4)}
    (hdom : ∀ a : Occ, hermiteMvLp (toF a) ∈ T.domain)
    (hact : ∀ a : Occ, T.op ⟨hermiteMvLp (toF a), hdom a⟩ =
      normSumTerms a (pairedHamTerms lam wq a))
    (hcheck : pairedCellCheckOK lam wq = true) (r : Fin 210) :
    ‖T.op ⟨hermiteMvLp (toF (pairedSupportFun r)), hdom (pairedSupportFun r)⟩ -
      pairedWindowSpan (fun i =>
        BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r))‖ ≤
      (1 / 10 ^ 12 : ℝ) := by
  have hc := pairedCellCheckOK_apply hcheck r
  have hOK := pairedHamTermLookupOK_of_tree (lam := lam) (wq := wq) hc.1
  have h := paired_action_col_err_le lam wq hdom hact r hOK
    (pairedTermErrQ_le lam wq (pairedSupportFun r) hc.2)
  rwa [paired_approx_action_col] at h

lemma pairedBase_action_col_err_le (r : Fin 210) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (pairedSupportFun r)),
          pairedMom_hermiteMvLp_mem_domain (p := unitParams) _⟩ -
      pairedWindowSpan (fun i =>
        BookProof.Phi4.MomRankTwo.toComplex
          (pairedBmidQI 1 1 i r))‖ ≤ (1 / 10 ^ 12 : ℝ) :=
  paired_action_col_mid_err_le 1 1
    (fun a => pairedMom_hermiteMvLp_mem_domain (p := unitParams) a)
    (fun a => pairedMom_op_hermiteMvLp 1 1 (by simp [unitParams]) (by simp [unitParams])
      (by norm_num) (by norm_num) a)
    pairedBase_check r

lemma pairedCoupled_action_col_err_le (r : Fin 210) :
    ‖(innerSelfAdjoint pairedCoupledParams).op
        ⟨hermiteMvLp (toF (pairedSupportFun r)),
          pairedMom_hermiteMvLp_mem_domain (p := pairedCoupledParams) _⟩ -
      pairedWindowSpan (fun i =>
        BookProof.Phi4.MomRankTwo.toComplex
          (pairedBmidQI (11 / 10) 1 i r))‖ ≤ (1 / 10 ^ 12 : ℝ) :=
  paired_action_col_mid_err_le (11 / 10) 1
    (fun a => pairedMom_hermiteMvLp_mem_domain (p := pairedCoupledParams) a)
    (fun a => pairedMom_op_hermiteMvLp (11 / 10) 1 (by simp [pairedCoupledParams])
      (by simp [pairedCoupledParams]) (by norm_num) (by norm_num) a)
    pairedCoupled_check r

lemma pairedSpread_action_col_err_le (r : Fin 210) :
    ‖(pairedWideSelfAdjoint unitParams (3 / 2)).op
        ⟨hermiteMvLp (toF (pairedSupportFun r)),
          paired_hermiteMvLp_mem_domain (p := unitParams) (3 / 2) _⟩ -
      pairedWindowSpan (fun i =>
        BookProof.Phi4.MomRankTwo.toComplex
          (pairedBmidQI 1 (3 / 2) i r))‖ ≤ (1 / 10 ^ 12 : ℝ) :=
  paired_action_col_mid_err_le 1 (3 / 2)
    (fun a => paired_hermiteMvLp_mem_domain (p := unitParams) (3 / 2) a)
    (fun a => pairedWide_op_hermiteMvLp 1 (3 / 2) (by simp [unitParams]) (by simp [unitParams])
      (by norm_num) (3 / 2 : ℝ) (by norm_num) a)
    pairedSpread_check r

end BookProof.Phi4.PairedAction
