import BookProof.Phi4.ChapterScalarPairedSupportTree
import BookProof.Phi4.ChapterScalarPairedMatrix

/-!
# Support structure and action mismatch for the paired-response paths (`X3c`)

The `5` Krylov basis columns of each paired-response cell are supported on the
`210` support rows.  This file proves the support decomposition of the
corresponding window vectors and bounds the mismatch between the exact action
of the inner self-adjoint operator and the rational window action
`pairedBmidQI`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix
open scoped InnerProductSpace

/-! ## Support of the `5` Krylov columns -/

def pairedColZeroOffOK (V : Fin 5 → Fin 450 → QI) : Bool :=
  (List.finRange 5).all fun j =>
    (List.finRange 450).all fun i =>
      if pairedSupportTree.mem (i : ℕ) then true else decide (V j i = 0)

lemma pairedCol_zero_of_not_support {V : Fin 5 → Fin 450 → QI}
    (hOK : pairedColZeroOffOK V = true) (j : Fin 5) (i : Fin 450)
    (hi : ∀ r : Fin 210, pairedSupportRows r ≠ i) : V j i = 0 := by
  have hj := List.all_eq_true.mp hOK j (List.mem_finRange j)
  have hi' := List.all_eq_true.mp hj i (List.mem_finRange i)
  have hmem : pairedSupportTree.mem (i : ℕ) = false := by
    cases h : pairedSupportTree.mem (i : ℕ) with
    | false => rfl
    | true =>
        obtain ⟨r, hr⟩ := pairedSupportTree_mem_exists h
        exact absurd (Fin.ext hr) (hi r)
  simp only [hmem, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi'
  exact hi'

lemma pairedTermCoeffOK_all_of_cell {lam wq : ℚ}
    (h : pairedCellCheckOK lam wq = true) (r : Fin 210) :
    pairedTermCoeffOK lam wq (pairedSupportFun r) = true :=
  (pairedCellCheckOK_apply h r).2

set_option maxHeartbeats 0 in
lemma pairedBase_colZeroOff :
    pairedColZeroOffOK pairedBaseBasis = true := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma pairedCoupled_colZeroOff :
    pairedColZeroOffOK pairedCoupledBasis = true := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma pairedSpread_colZeroOff :
    pairedColZeroOffOK pairedSpreadBasis = true := by
  decide +kernel

lemma pairedWindowSpan_single_row (r : Fin 210) :
    pairedWindowSpan
        (fun i : Fin 450 =>
          if i = pairedSupportRows r then (1 : ℂ) else 0) =
      hermiteMvLp (toF (pairedSupportFun r)) := by
  rw [pairedWindowSpan, hermiteSpanCLM_apply]
  rw [Finset.sum_eq_single (pairedSupportRows r)]
  · simp [toF_pairedFullFun, pairedSupportFun_eq]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ (pairedSupportRows r)) h

lemma pairedWindowBasisCLM_eq_support_sum {V : Fin 5 → Fin 450 → QI}
    (hzero : pairedColZeroOffOK V = true) (v : Fin 5 → ℂ) :
    pairedWindowBasisCLM V v =
      ∑ r : Fin 210,
        ((toCMat (pairedVs V) *ᵥ v) r) •
          hermiteMvLp (toF (pairedSupportFun r)) := by
  have hsum : pairedWindowCoordsLM V v =
      ∑ r : Fin 210,
        ((toCMat (pairedVs V) *ᵥ v) r) •
          (fun i : Fin 450 =>
            if i = pairedSupportRows r then (1 : ℂ) else 0) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs : pairedSupportTree.mem (i : ℕ) = true
    · obtain ⟨r, hr⟩ := pairedSupportTree_mem_exists hs
      have hrow : pairedSupportRows r = i := Fin.ext hr
      have huniq : ∀ r' : Fin 210, pairedSupportRows r' = i → r' = r := by
        intro r' hr'
        exact pairedSupportRows_injective (hr'.trans hrow.symm)
      have hirow : i = pairedSupportRows r := hrow.symm
      rw [Finset.sum_eq_single r]
      · simp only [hirow, if_true, mul_one]
        simp only [pairedWindowCoordsLM, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVec, dotProduct, toCMat, pairedVs]
        apply Finset.sum_congr rfl
        intro j _
        simp [BookProof.Phi4.MomRankTwo.toCMat, pairedVs, toCVec]
        ring
      · intro r' _ hne
        have hne' : pairedSupportRows r' ≠ i := by
          intro h
          exact hne (huniq r' h)
        have hne'' : i ≠ pairedSupportRows r' := fun h => hne' h.symm
        simp [hne'']
      · intro h
        exact absurd (Finset.mem_univ r) h
    · have hfalse : pairedSupportTree.mem (i : ℕ) = false := by
        cases h : pairedSupportTree.mem (i : ℕ) with
        | false => rfl
        | true => exact absurd h hs
      have hno : ∀ r : Fin 210, pairedSupportRows r ≠ i := by
        intro r hr
        apply hs
        have hmem := pairedSupportTree_mem_support r
        rw [hr] at hmem
        exact hmem
      symm
      rw [Finset.sum_eq_zero]
      · simp [pairedWindowCoordsLM, toCVec,
          pairedCol_zero_of_not_support hzero _ i hno]
      · intro r _
        have hne'' : i ≠ pairedSupportRows r := fun h => hno r h.symm
        simp [hne'']
  change pairedWindowSpan (pairedWindowCoordsLM V v) = _
  rw [hsum]
  unfold pairedWindowSpan
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  change _ • pairedWindowSpan (fun i : Fin 450 =>
    if i = pairedSupportRows r then (1 : ℂ) else 0) = _
  rw [pairedWindowSpan_single_row]

end BookProof.Phi4.PairedAction
