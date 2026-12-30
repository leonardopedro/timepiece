import BookProof.Phi4.ChapterScalarPairedTargetBase
import BookProof.Phi4.ChapterScalarPairedTargetCoupled
import BookProof.Phi4.ChapterScalarPairedTargetSpread
import BookProof.Phi4.ChapterScalarPairedTargetCoupledScaled
import BookProof.Phi4.ChapterScalarPairedBmidMat

/-!
# Sparse target-row action certificates for the paired-response cells

The literal component rows are grouped by target occupation in the
`pairedTarget*` tables.  This module identifies the resulting action matrices
with `pairedBmidLit*`, using permutation invariance of a finite sum and one
kernel sorting check per cell.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

/-- Sum over a keyed finite list, for an arbitrary finite index type. -/
def sumKeyN {n : ℕ} (i : Fin n) : List (Fin n × ℚ) → ℚ
  | [] => 0
  | (k, v) :: xs => (if k = i then v else 0) + sumKeyN i xs

lemma sumKeyN_append {n : ℕ} (i : Fin n) (l m : List (Fin n × ℚ)) :
    sumKeyN i (l ++ m) = sumKeyN i l + sumKeyN i m := by
  induction l with
  | nil => simp [sumKeyN]
  | cons x xs ih =>
      cases x with
      | mk k v =>
          simp only [List.cons_append, sumKeyN]
          rw [ih]
          ring

lemma sumKeyN_cons {n : ℕ} (i : Fin n) (k : Fin n) (v : ℚ) (l : List (Fin n × ℚ)) :
    sumKeyN i ((k, v) :: l) = (if k = i then v else 0) + sumKeyN i l := rfl

lemma sumKeyN_scaleTerms {n : ℕ} (c : ℚ) (i : Fin n) (l : List (Fin n × ℚ)) :
    sumKeyN i (l.map fun p => (p.1, c * p.2)) = c * sumKeyN i l := by
  induction l with
  | nil => simp [sumKeyN]
  | cons x xs ih =>
      cases x with
      | mk k v =>
          simp only [List.map_cons, sumKeyN]
          rw [ih]
          by_cases h : k = i <;> simp [h]
          · ring

lemma sumKeyN_eq_sumKey (i : Fin 450) (l : List (Fin 450 × ℚ)) :
    sumKeyN i l = sumKey i l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | mk k v => simp only [sumKeyN, sumKey, ih]

@[simp] lemma sumKey_scaleTerms (c : ℚ) (i : Fin 450) (l : List (Fin 450 × ℚ)) :
    sumKey i (l.map fun p => (p.1, c * p.2)) = c * sumKey i l := by
  rw [← sumKeyN_eq_sumKey, sumKeyN_scaleTerms, sumKeyN_eq_sumKey]

/-- Weighted component rows for the three paired-response cells. -/
def weightedRowBase (r : Fin 210) : List (Fin 450 × ℚ) :=
  let t := pairedCompRows r
  t.1 ++ t.2.1 ++ t.2.2

def weightedRowCoupled (r : Fin 210) : List (Fin 450 × ℚ) :=
  let t := pairedCompRows r
  t.1 ++ (t.2.1.map fun p => (p.1, (11 / 10 : ℚ) * p.2)) ++ t.2.2

def weightedRowSpread (r : Fin 210) : List (Fin 450 × ℚ) :=
  let t := pairedCompRows r
  t.1 ++ t.2.1 ++ (t.2.2.map fun p => (p.1, (9 / 4 : ℚ) * p.2))

/-- Ten times the coupled weighted row (all dyadic). -/
def weightedRowCoupledScaled (r : Fin 210) : List (Fin 450 × ℚ) :=
  let t := pairedCompRows r
  (t.1.map fun p => (p.1, (10 : ℚ) * p.2)) ++
    (t.2.1.map fun p => (p.1, (11 : ℚ) * p.2)) ++
    (t.2.2.map fun p => (p.1, (10 : ℚ) * p.2))

/-- Flatten support-indexed rows into target-keyed triples. -/
def flatOfRows (rows : Fin 210 → List (Fin 450 × ℚ)) :
    List (Fin 450 × Fin 210 × ℚ) :=
  (List.finRange 210).flatMap fun r =>
    (rows r).map fun p => (p.1, r, p.2)

/-- Flatten target-indexed rows into target-keyed triples. -/
def flatOfTarget (target : Fin 450 → List (Fin 210 × ℚ)) :
    List (Fin 450 × Fin 210 × ℚ) :=
  (List.finRange 450).flatMap fun i =>
    (target i).map fun p => (i, p.1, p.2)

/-- Stable comparison by target index for sparse entries. -/
def entryLE (a b : Fin 450 × Fin 210 × ℚ) : Bool :=
  decide (a.1.val ≤ b.1.val)

/-- Fueled merge inside the computable sparse sort. -/
def mergeEntryFuel : ℕ → List (Fin 450 × Fin 210 × ℚ) →
    List (Fin 450 × Fin 210 × ℚ) → List (Fin 450 × Fin 210 × ℚ)
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | n + 1, a :: as, b :: bs =>
      if entryLE a b then a :: mergeEntryFuel n as (b :: bs)
      else b :: mergeEntryFuel n (a :: as) bs

lemma mergeEntryFuel_perm : ∀ (n : ℕ) (a b : List (Fin 450 × Fin 210 × ℚ)),
    (mergeEntryFuel n a b).Perm (a ++ b) := by
  intro n
  induction n with
  | zero => intro a b; simp [mergeEntryFuel]
  | succ n ih =>
      intro a b
      cases a with
      | nil => simp [mergeEntryFuel]
      | cons x xs =>
          cases b with
          | nil => simp [mergeEntryFuel]
          | cons y ys =>
              simp only [mergeEntryFuel]
              split
              · apply List.Perm.cons
                exact ih xs (y :: ys)
              · have h1 := List.Perm.cons y (ih (x :: xs) ys)
                have h2 : (y :: ((x :: xs) ++ ys)).Perm
                    ((x :: xs) ++ (y :: ys)) := by
                  simpa [List.append_assoc] using
                    (List.Perm.append_right ys
                      (List.perm_append_comm (l₁ := [y]) (l₂ := x :: xs)))
                exact h1.trans h2

/-- One bottom-up merge pass with chunk size `chunk`. -/
def mergePass (chunk : ℕ) : ℕ → List (Fin 450 × Fin 210 × ℚ) →
    List (Fin 450 × Fin 210 × ℚ)
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, l =>
      let left := List.take chunk l
      let rest := List.drop chunk l
      let right := List.take chunk rest
      let rest2 := List.drop chunk rest
      mergeEntryFuel (left.length + right.length + 1) left right ++
        mergePass chunk n rest2

lemma mergePass_perm (chunk : ℕ) (n : ℕ)
    (l : List (Fin 450 × Fin 210 × ℚ)) :
    (mergePass chunk n l).Perm l := by
  induction n generalizing l with
  | zero => simp [mergePass]
  | succ n ih =>
      cases l with
      | nil => simp [mergePass]
      | cons a t =>
          simp only [mergePass]
          let left := List.take chunk (a :: t)
          let rest := List.drop chunk (a :: t)
          let right := List.take chunk rest
          let rest2 := List.drop chunk rest
          have hsplit1 : left ++ rest = a :: t :=
            List.take_append_drop chunk (a :: t)
          have hsplit2 : right ++ rest2 = rest :=
            List.take_append_drop chunk rest
          have hm := mergeEntryFuel_perm
            (left.length + right.length + 1) left right
          have ht := ih rest2
          have h1 : (mergeEntryFuel (left.length + right.length + 1) left right ++
              mergePass chunk n rest2).Perm
              ((left ++ right) ++ rest2) :=
            List.Perm.append hm ht
          have h2 : ((left ++ right) ++ rest2) = a :: t := by
            rw [List.append_assoc, hsplit2, hsplit1]
          rw [h2] at h1
          exact h1

/-- Repeated bottom-up merge passes. -/
def mergeSortPasses : ℕ → ℕ → List (Fin 450 × Fin 210 × ℚ) →
    List (Fin 450 × Fin 210 × ℚ)
  | 0, _, l => l
  | n + 1, chunk, l =>
      mergeSortPasses n (chunk * 2) (mergePass chunk (l.length + 1) l)

lemma mergeSortPasses_perm (n chunk : ℕ)
    (l : List (Fin 450 × Fin 210 × ℚ)) :
    (mergeSortPasses n chunk l).Perm l := by
  induction n generalizing chunk l with
  | zero => rfl
  | succ n ih =>
      simp only [mergeSortPasses]
      exact (ih (chunk * 2) (mergePass chunk (l.length + 1) l)).trans
        (mergePass_perm chunk (l.length + 1) l)

/-- Thirteen bottom-up merge passes sort any list of length at most `2^13`. -/
def sortEntries (l : List (Fin 450 × Fin 210 × ℚ)) :
    List (Fin 450 × Fin 210 × ℚ) :=
  mergeSortPasses 13 1 l

lemma sortEntries_perm (l : List (Fin 450 × Fin 210 × ℚ)) :
    (sortEntries l).Perm l :=
  mergeSortPasses_perm 13 1 l

/-- The additive value of a flattened sparse list at one coordinate. -/
def flatSum (flat : List (Fin 450 × Fin 210 × ℚ))
    (i : Fin 450) (r : Fin 210) : ℚ :=
  (flat.map fun e => if e.1 = i ∧ e.2.1 = r then e.2.2 else 0).sum

lemma flatSum_perm {l₁ l₂ : List (Fin 450 × Fin 210 × ℚ)}
    (h : l₁.Perm l₂) (i : Fin 450) (r : Fin 210) :
    flatSum l₁ i r = flatSum l₂ i r := by
  unfold flatSum
  exact List.Perm.sum_eq (h.map fun e =>
    if e.1 = i ∧ e.2.1 = r then e.2.2 else 0)

lemma sum_flatMap_list {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons,
        List.sum_cons, ih]

lemma sum_indicator_fin {n : ℕ} (l : List (Fin n)) (r : Fin n)
    (g : Fin n → ℚ) (hnd : l.Nodup) (hmem : r ∈ l) :
    (l.map fun x => if x = r then g x else 0).sum = g r := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
      by_cases har : a = r
      · subst har
        have hzero : ∀ x ∈ t, (if x = a then g x else 0) = (0 : ℚ) := by
          intro x hx
          have hne : x ≠ a := fun h => ha_not (h ▸ hx)
          simp [hne]
        have hmap : (t.map fun x => if x = a then g x else 0) =
            t.map (fun _ => (0 : ℚ)) := by
          exact List.map_congr_left hzero
        rw [List.map_cons, List.sum_cons, hmap]
        simp
      · have hr_t : r ∈ t := by
          cases hmem with
          | head => contradiction
          | tail _ h => exact h
        have hrec := ih hnd_t hr_t
        rw [List.map_cons, List.sum_cons, if_neg har, zero_add, hrec]


lemma sum_rowFlatValue (l : List (Fin 450 × ℚ)) (i : Fin 450)
    (r r₀ : Fin 210) :
    ((l.map fun p => (p.1, r, p.2)).map fun e =>
      if e.1 = i ∧ e.2.1 = r₀ then e.2.2 else 0).sum =
    if r = r₀ then sumKeyN i l else 0 := by
  induction l with
  | nil =>
      by_cases hrr : r = r₀ <;> simp [hrr, sumKeyN]
  | cons x xs ih =>
      cases x with
      | mk k v =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          by_cases hrr : r = r₀
          · subst hrr
            by_cases hki : k = i
            · simp [hki, sumKeyN]
            · simp [hki, sumKeyN]
          · simp [hrr]

lemma flatSum_flatOfRows (rows : Fin 210 → List (Fin 450 × ℚ))
    (i : Fin 450) (r : Fin 210) :
    flatSum (flatOfRows rows) i r = sumKeyN i (rows r) := by
  unfold flatSum flatOfRows
  rw [List.map_flatMap, sum_flatMap_list]
  have hmap : (List.finRange 210).map (fun r' =>
      (((rows r').map fun p => (p.1, r', p.2)).map fun e =>
        if e.1 = i ∧ e.2.1 = r then e.2.2 else 0).sum) =
      (List.finRange 210).map fun r' =>
        if r' = r then sumKeyN i (rows r') else 0 := by
    apply List.map_congr_left
    intro r' _
    exact sum_rowFlatValue (rows r') i r' r
  rw [hmap]
  exact sum_indicator_fin (List.finRange 210) r
    (fun r' => sumKeyN i (rows r')) (List.nodup_finRange 210)
    (List.mem_finRange r)

lemma sum_targetRowValue (l : List (Fin 210 × ℚ)) (i₀ i : Fin 450)
    (r : Fin 210) :
    ((l.map fun p => (i, p.1, p.2)).map fun e =>
      if e.1 = i₀ ∧ e.2.1 = r then e.2.2 else 0).sum =
    if i = i₀ then sumKeyN r l else 0 := by
  induction l with
  | nil =>
      by_cases hii : i = i₀ <;> simp [hii, sumKeyN]
  | cons x xs ih =>
      cases x with
      | mk k v =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          by_cases hii : i = i₀
          · subst hii
            by_cases hkr : k = r
            · simp [hkr, sumKeyN]
            · simp [hkr, sumKeyN]
          · simp [hii]

lemma flatSum_flatOfTarget (target : Fin 450 → List (Fin 210 × ℚ))
    (i : Fin 450) (r : Fin 210) :
    flatSum (flatOfTarget target) i r = sumKeyN r (target i) := by
  unfold flatSum flatOfTarget
  rw [List.map_flatMap, sum_flatMap_list]
  have hmap : (List.finRange 450).map (fun i' =>
      (((target i').map fun p => (i', p.1, p.2)).map fun e =>
        if e.1 = i ∧ e.2.1 = r then e.2.2 else 0).sum) =
      (List.finRange 450).map fun i' =>
        if i' = i then sumKeyN r (target i') else 0 := by
    apply List.map_congr_left
    intro i' _
    exact sum_targetRowValue (target i') i i' r
  rw [hmap]
  exact sum_indicator_fin (List.finRange 450) i
    (fun i' => sumKeyN r (target i')) (List.nodup_finRange 450)
    (List.mem_finRange i)

lemma flatRows_base_sorted :
    sortEntries (flatOfRows weightedRowBase) =
      flatOfTarget pairedTargetBase := by
  decide +kernel

lemma flatSum_base_eq_target (i : Fin 450) (r : Fin 210) :
    flatSum (flatOfRows weightedRowBase) i r =
      sumKeyN r (pairedTargetBase i) := by
  have hperm : (flatOfRows weightedRowBase).Perm
      (flatOfTarget pairedTargetBase) := by
    have h := sortEntries_perm (flatOfRows weightedRowBase)
    rw [flatRows_base_sorted] at h
    exact h.symm
  exact (flatSum_perm hperm i r).trans (flatSum_flatOfTarget pairedTargetBase i r)

lemma sumKeyN_weightedRowBase_eq_target (i : Fin 450) (r : Fin 210) :
    sumKey i (weightedRowBase r) = sumKeyN r (pairedTargetBase i) := by
  rw [← sumKeyN_eq_sumKey, ← flatSum_flatOfRows weightedRowBase i r]
  exact flatSum_base_eq_target i r


lemma flatRows_coupled_sorted :
    sortEntries (flatOfRows weightedRowCoupled) =
      flatOfTarget pairedTargetCoupled := by
  decide +kernel

lemma flatRows_spread_sorted :
    sortEntries (flatOfRows weightedRowSpread) =
      flatOfTarget pairedTargetSpread := by
  decide +kernel

lemma flatSum_coupled_eq_target (i : Fin 450) (r : Fin 210) :
    flatSum (flatOfRows weightedRowCoupled) i r =
      sumKeyN r (pairedTargetCoupled i) := by
  have hperm : (flatOfRows weightedRowCoupled).Perm
      (flatOfTarget pairedTargetCoupled) := by
    have h := sortEntries_perm (flatOfRows weightedRowCoupled)
    rw [flatRows_coupled_sorted] at h
    exact h.symm
  exact (flatSum_perm hperm i r).trans
    (flatSum_flatOfTarget pairedTargetCoupled i r)

lemma flatSum_spread_eq_target (i : Fin 450) (r : Fin 210) :
    flatSum (flatOfRows weightedRowSpread) i r =
      sumKeyN r (pairedTargetSpread i) := by
  have hperm : (flatOfRows weightedRowSpread).Perm
      (flatOfTarget pairedTargetSpread) := by
    have h := sortEntries_perm (flatOfRows weightedRowSpread)
    rw [flatRows_spread_sorted] at h
    exact h.symm
  exact (flatSum_perm hperm i r).trans
    (flatSum_flatOfTarget pairedTargetSpread i r)

lemma sumKeyN_weightedRowCoupled_eq_target (i : Fin 450) (r : Fin 210) :
    sumKey i (weightedRowCoupled r) = sumKeyN r (pairedTargetCoupled i) := by
  rw [← sumKeyN_eq_sumKey, ← flatSum_flatOfRows weightedRowCoupled i r]
  exact flatSum_coupled_eq_target i r

lemma sumKeyN_weightedRowSpread_eq_target (i : Fin 450) (r : Fin 210) :
    sumKey i (weightedRowSpread r) = sumKeyN r (pairedTargetSpread i) := by
  rw [← sumKeyN_eq_sumKey, ← flatSum_flatOfRows weightedRowSpread i r]
  exact flatSum_spread_eq_target i r

lemma flatRows_coupledScaled_sorted :
    sortEntries (flatOfRows weightedRowCoupledScaled) =
      flatOfTarget pairedTargetCoupledScaled := by
  decide +kernel

lemma flatSum_coupledScaled_eq_target (i : Fin 450) (r : Fin 210) :
    flatSum (flatOfRows weightedRowCoupledScaled) i r =
      sumKeyN r (pairedTargetCoupledScaled i) := by
  have hperm : (flatOfRows weightedRowCoupledScaled).Perm
      (flatOfTarget pairedTargetCoupledScaled) := by
    have h := sortEntries_perm (flatOfRows weightedRowCoupledScaled)
    rw [flatRows_coupledScaled_sorted] at h
    exact h.symm
  exact (flatSum_perm hperm i r).trans
    (flatSum_flatOfTarget pairedTargetCoupledScaled i r)

lemma sumKeyN_weightedRowCoupledScaled_eq_target (i : Fin 450) (r : Fin 210) :
    sumKey i (weightedRowCoupledScaled r) =
      sumKeyN r (pairedTargetCoupledScaled i) := by
  rw [← sumKeyN_eq_sumKey, ← flatSum_flatOfRows weightedRowCoupledScaled i r]
  exact flatSum_coupledScaled_eq_target i r

end BookProof.Phi4.PairedAction
