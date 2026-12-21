import Mathlib

def addToSparse (l : List (ℕ × ℚ)) (y : ℕ × ℚ) : List (ℕ × ℚ) :=
  match l with
  | [] => [y]
  | z :: zs =>
      if z.1 = y.1 then (z.1, z.2 + y.2) :: zs
      else z :: addToSparse zs y

def aggregateSparse : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => []
  | y :: ys => addToSparse (aggregateSparse ys) y

def sumByKey (l : List (ℕ × ℚ)) (k : ℕ) : ℚ :=
  l.foldr (fun y acc => if y.1 = k then y.2 + acc else acc) 0

@[simp] lemma sumByKey_nil (k : ℕ) : sumByKey [] k = 0 := rfl

@[simp] lemma sumByKey_cons (y : ℕ × ℚ) (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey (y :: l) k =
      if y.1 = k then y.2 + sumByKey l k else sumByKey l k := rfl

lemma sumByKey_eq_filter (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey l k =
      List.sum ((l.filter (fun y => decide (y.1 = k))).map (fun y => y.2)) := by
  induction l with
  | nil => simp [sumByKey]
  | cons y ys ih =>
      by_cases h : y.1 = k
      · have hd : decide (y.1 = k) = true := decide_eq_true h
        simp only [sumByKey_cons, if_pos h, List.filter_cons, hd,
          if_true, List.map_cons, List.sum_cons]
        rw [ih, add_comm]
      · have hd : decide (y.1 = k) = false := decide_eq_false h
        simp only [sumByKey_cons, if_neg h, List.filter_cons, hd,
          Bool.false_eq_true, if_false]
        exact ih

lemma sumByKey_addToSparse (l : List (ℕ × ℚ)) (y : ℕ × ℚ) (k : ℕ) :
    sumByKey (addToSparse l y) k =
      sumByKey l k + (if y.1 = k then y.2 else 0) := by
  induction l with
  | nil =>
      by_cases hy : y.1 = k <;> simp [addToSparse, sumByKey, hy]
  | cons z zs ih =>
      by_cases h : z.1 = y.1
      · simp only [addToSparse, if_pos h]
        simp [sumByKey_cons]
        split_ifs <;> simp_all [add_assoc, add_comm, add_left_comm]
      · simp only [addToSparse, if_neg h]
        rw [sumByKey_cons]
        simp only [sumByKey_cons]
        rw [ih]
        split_ifs <;> simp_all [add_assoc, add_comm, add_left_comm]

lemma sumByKey_aggregateSparse (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey (aggregateSparse l) k = sumByKey l k := by
  induction l with
  | nil => simp [aggregateSparse]
  | cons y ys ih =>
      simp only [aggregateSparse, sumByKey_addToSparse, ih, sumByKey_cons]
      by_cases h : y.1 = k
      · simp [h, add_comm]
      · simp [h]

lemma sparse_row_foldr_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (l : List (ι × R)) (V : ι → R) :
    l.foldr (fun p acc => p.2 * V p.1 + acc) 0 =
      ∑ r : ι, (l.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0) * V r := by
  induction l with
  | nil =>
      simp
  | cons y ys ih =>
      rw [List.foldr_cons]
      rw [ih]
      simp only [List.foldr_cons]
      have hsplit : ∀ r : ι,
          (if y.1 = r then y.2 + ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0
            else ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0) =
          ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0 +
            (if y.1 = r then y.2 else 0) := by
        intro r; by_cases h : y.1 = r <;> simp [h, add_comm]
      simp only [hsplit]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have hs : (∑ r : ι, (if y.1 = r then y.2 else 0) * V r) = y.2 * V y.1 := by
        simp [Finset.sum_ite_eq]
      rw [hs, add_comm]

def colsForKey {ι : Type*} (L : List ι) (g : ι → ℚ) : List (ι × ℚ) :=
  L.filterMap (fun s => if g s = 0 then none else some (s, g s))

def rowSumList {ι : Type*} [DecidableEq ι] (l : List (ι × ℚ)) (r : ι) : ℚ :=
  l.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0

@[simp] lemma rowSumList_cons {ι : Type*} [DecidableEq ι]
    (y : ι × ℚ) (l : List (ι × ℚ)) (r : ι) :
    rowSumList (y :: l) r =
      if y.1 = r then y.2 + rowSumList l r else rowSumList l r := rfl


lemma rowSumList_zero_of_forall_ne {ι : Type*} [DecidableEq ι]
    (l : List (ι × ℚ)) (r : ι) (h : ∀ p ∈ l, p.1 ≠ r) :
    rowSumList l r = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      have hy : y.1 ≠ r := h y (by simp)
      have hys : ∀ p ∈ ys, p.1 ≠ r := fun p hp => h p (by simp [hp])
      rw [rowSumList, List.foldr_cons, if_neg hy]
      exact ih hys

lemma rowSumList_colsForKey_of_mem {ι : Type*} [DecidableEq ι]
    (L : List ι) (g : ι → ℚ) (hnd : L.Nodup) (r : ι) (hr : r ∈ L) :
    rowSumList (colsForKey L g) r = g r := by
  induction L with
  | nil => cases hr
  | cons a as ih =>
      have hnd' := hnd
      rw [List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hr with h | hmem
      · subst r
        have hnotmem : a ∉ as := hnd'.1
        have hfor : ∀ p ∈ colsForKey as g, p.1 ≠ a := by
          intro p hp
          rw [colsForKey] at hp
          rcases List.mem_filterMap.mp hp with ⟨s, hs, hfs⟩
          by_cases hv : g s = 0
          · simp [hv] at hfs
          · simp [hv] at hfs
            have hsp : s = p.1 := by
              have hsome : some (s, g s) = some p := by simpa [hv] using hfs
              exact congrArg Prod.fst (Option.some.inj hsome)
            intro hpa
            apply hnotmem
            have hsa : s = a := by rw [hsp, hpa]
            rwa [hsa] at hs
        have hzero : rowSumList (colsForKey as g) a = 0 :=
          rowSumList_zero_of_forall_ne _ _ hfor
        simp only [colsForKey, List.filterMap_cons] at hzero ⊢
        by_cases hg : g a = 0
        · simp only [if_pos hg]
          rw [hg]
          exact hzero
        · simp only [if_neg hg]
          have h0 : List.foldr
              (fun p acc => if p.1 = a then p.2 + acc else acc) 0
              (List.filterMap
                (fun s => if g s = 0 then none else some (s, g s)) as) = 0 := by
            simpa [rowSumList] using hzero
          rw [rowSumList, List.foldr_cons, if_pos rfl, h0, add_zero]
      · have ha : a ≠ r := by
          intro h
          apply hnd'.1
          rw [h]
          exact hmem
        have ih' := ih hnd'.2 hmem
        simp only [colsForKey, List.filterMap_cons] at ih' ⊢
        by_cases hg : g a = 0
        · simp only [if_pos hg]
          exact ih'
        · simp only [if_neg hg]
          have ha' : ¬ a = r := ha
          have ih0 : List.foldr
              (fun p acc => if p.1 = r then p.2 + acc else acc) 0
              (List.filterMap
                (fun s => if g s = 0 then none else some (s, g s)) as) = g r := by
            simpa [rowSumList] using ih'
          rw [rowSumList, List.foldr_cons, if_neg ha']
          exact ih0

lemma sumByKey_ne_zero_exists (l : List (ℕ × ℚ)) (k : ℕ)
    (h : sumByKey l k ≠ 0) :
    ∃ y ∈ l, y.1 = k ∧ y.2 ≠ 0 := by
  induction l with
  | nil => simp [sumByKey] at h
  | cons y ys ih =>
      rw [sumByKey_cons] at h
      by_cases hy : y.1 = k
      · simp only [if_pos hy] at h
        by_cases hv : y.2 = 0
        · have hys : sumByKey ys k ≠ 0 := by
            intro hz; apply h; rw [hv, hz, add_zero]
          obtain ⟨z, hzmem, hzk, hzv⟩ := ih hys
          exact ⟨z, by simp [hzmem], hzk, hzv⟩
        · exact ⟨y, by simp, hy, hv⟩
      · simp only [if_neg hy] at h
        obtain ⟨z, hzmem, hzk, hzv⟩ := ih h
        exact ⟨z, by simp [hzmem], hzk, hzv⟩

lemma rowSumList_eq_zero_or_single {ι : Type*} [DecidableEq ι]
    (l : List (ι × ℚ)) (r : ι) (hnd : (l.map Prod.fst).Nodup) :
    rowSumList l r = 0 ∨ ∃ p ∈ l, p.1 = r ∧ rowSumList l r = p.2 := by
  induction l with
  | nil => left; rfl
  | cons y ys ih =>
      have hnd' := hnd
      rw [List.map_cons, List.nodup_cons] at hnd'
      rw [rowSumList_cons]
      by_cases hy : y.1 = r
      · rw [if_pos hy]
        have hnone : ∀ p ∈ ys, p.1 ≠ r := by
          intro p hp hpr
          apply hnd'.1
          apply List.mem_map.mpr
          exact ⟨p, hp, hpr.trans hy.symm⟩
        have hz : rowSumList ys r = 0 :=
          rowSumList_zero_of_forall_ne _ _ hnone
        rw [hz, add_zero]
        right
        exact ⟨y, by simp, hy, rfl⟩
      · rw [if_neg hy]
        rcases ih hnd'.2 with hz | ⟨p, hp, hp1, hsum⟩
        · left; exact hz
        · right
          exact ⟨p, by simp [hp], hp1, by simpa [rowSumList_cons, if_neg hy] using hsum⟩
