import BookProof.Phi4.ChapterScalarPairedBase

/-!
# Computable key-based copy of the paired action matrix

This file replaces the Finsupp equality in `pairedBmidQ` by a comparison of
natural occupation keys.  The result is a computable rational matrix that is
proved equal to `pairedBmidQI`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

lemma pairedFullKeys_getD (i : Fin 450) :
    pairedFullKeys.getD i.val 0 = occKey (pairedFullFun i) := by
  rw [pairedFullKeys_eq]
  have hfin : i.val < 450 := i.isLt
  rw [List.getD_eq_getElem?_getD]
  have hmap : ((List.finRange 450).map (fun i => occKey (pairedFullFun i)))[i.val]? =
      some (occKey (pairedFullFun i)) := by
    rw [List.getElem?_map]
    have hlen : i.val < (List.finRange 450).length := by simp [hfin]
    rw [List.getElem?_eq_getElem hlen]
    have hfi : (List.finRange 450)[i.val] = i := by
      rw [List.getElem_finRange hlen]
      rfl
    rw [hfi]
    rfl
  rw [hmap]
  rfl

lemma paired_filter_congr_bool {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : p x = q x := h x (by simp)
      have hxs : ∀ y ∈ xs, p y = q y := fun y hy => h y (by simp [hy])
      simp [List.filter_cons, hx, ih hxs]

lemma pairedApproxVec_eq_keyVec (a : Occ) (terms : List (Occ × ℚ))
    (i : Fin 450) :
    pairedApproxVec a terms i =
      List.sum ((terms.filter
        (fun x => decide (occKey x.1 = pairedFullKeys.getD i.val 0))).map
        (fun x => pairedApproxCoeff a x.1 x.2)) := by
  unfold pairedApproxVec
  have hf := paired_filter_congr_bool terms
    (fun x : Occ × ℚ => decide (x.1 = pairedFullFun i))
    (fun x : Occ × ℚ => decide (occKey x.1 = pairedFullKeys.getD i.val 0))
    (by
      intro x _
      rw [pairedFullKeys_getD]
      by_cases h : x.1 = pairedFullFun i
      · simp [h]
      · have hk : occKey x.1 ≠ occKey (pairedFullFun i) := by
          intro hk'
          exact h (occKey_inj hk')
        simp [h, hk])
  rw [hf]

/-- Computable rational entry using the explicit occupation-key list. -/
def pairedBmidKey (lam wq : ℚ) (i : Fin 450) (r : Fin 210) : ℚ :=
  List.sum ((pairedHamTerms lam wq (pairedSupportFun r)).filter
    (fun x => decide (occKey x.1 = pairedFullKeys.getD i.val 0)) |>.map
      (fun x => x.2 * pairedSqrtMid (pairedSupportFun r) x.1))

lemma rat_cast_list_sum_map {α : Type*} (l : List α) (f : α → ℚ) :
    ((List.map f l).sum : ℂ) = (List.map (fun x => (f x : ℂ)) l).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      push_cast
      rw [List.map_map]
      rfl

set_option maxHeartbeats 1000000 in
lemma pairedBmidKey_eq (lam wq : ℚ) (i : Fin 450) (r : Fin 210) :
    pairedBmidKey lam wq i r = pairedBmidQ lam wq i r := by
  unfold pairedBmidKey
  have h := pairedApproxVec_eq_keyVec (pairedSupportFun r)
    (pairedHamTerms lam wq (pairedSupportFun r)) i
  rw [pairedApproxVec_eq] at h
  simp only [pairedApproxCoeff] at h
  rw [← rat_cast_list_sum_map] at h
  exact Rat.cast_injective h.symm

/-- Key-based rational action matrix. -/
def pairedBmidQIKey (lam wq : ℚ) : Mat 450 210 :=
  fun i r => qi (pairedBmidKey lam wq i r) 0

lemma pairedBmidQIKey_eq (lam wq : ℚ) :
    pairedBmidQIKey lam wq = pairedBmidQI lam wq := by
  funext i r
  unfold pairedBmidQIKey pairedBmidQI
  rw [pairedBmidKey_eq]

end BookProof.Phi4.PairedAction
