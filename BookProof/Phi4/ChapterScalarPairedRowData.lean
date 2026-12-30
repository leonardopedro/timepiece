import BookProof.Phi4.ChapterScalarPairedFastData
import BookProof.Phi4.ChapterScalarPairedKeyMatrix

/-!
# Fast-row soundness lemmas for the paired-response matrices

This module proves the generic list-grouping and key-lookup lemmas that let
literal sparse row checks replace the noncomputable `pairedBmidQ` definition.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

/-! ## Soundness of the full-key lookup tree -/

namespace FastIdxTree

def check (getKey : ℕ → ℕ) : FastIdxTree → Bool
  | leaf => true
  | node k i l r =>
      decide (i < 450) && decide (getKey i = k) && check getKey l && check getKey r

lemma check_eq_true {getKey : ℕ → ℕ} {t : FastIdxTree}
    (h : t.check getKey = true) {k i : ℕ} (hl : t.lookup k = some i) :
    getKey i = k := by
  induction t generalizing k i with
  | leaf => cases hl
  | node v j l r ihL ihR =>
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hlt, hget⟩, hlcheck⟩, hrcheck⟩ := h
      unfold lookup at hl
      by_cases hkv : k = v
      · subst hkv
        rw [if_pos rfl] at hl
        have hji : j = i := Option.some.inj hl
        subst hji
        exact of_decide_eq_true hget
      · rw [if_neg hkv] at hl
        by_cases hkl : k < v
        · rw [if_pos hkl] at hl
          exact ihL hlcheck hl
        · rw [if_neg hkl] at hl
          exact ihR hrcheck hl

end FastIdxTree

set_option maxHeartbeats 0 in
lemma fastIdxTree_check :
    fastIdxTree.check (fun i => pairedFullKeys.getD i 0) = true := by
  decide +kernel

lemma fastPairIdx?_sound {b : Occ} {i : Fin 450}
    (h : fastPairIdx? (occKey b) = some i) :
    b = pairedFullFun i := by
  unfold fastPairIdx? at h
  cases hl : fastIdxTree.lookup (occKey b) with
  | none => simp [hl] at h
  | some n =>
      by_cases hn : n < 450
      · simp only [hl, dif_pos hn] at h
        have hni : (⟨n, hn⟩ : Fin 450) = i := Option.some.inj h
        subst hni
        have hk := FastIdxTree.check_eq_true fastIdxTree_check hl
        have hkey : occKey b = pairedFullKeys.getD n 0 := hk.symm
        have hbase : pairedFullKeys.getD n 0 =
            occKey (pairedFullFun ⟨n, hn⟩) := by
          simpa using pairedFullKeys_getD (⟨n, hn⟩ : Fin 450)
        rw [hbase] at hkey
        exact occKey_inj hkey
      · simp [hl, hn] at h

lemma fastPairIdx?_some_of_eq_fullFun {b : Occ} {i : Fin 450}
    (h : b = pairedFullFun i) : fastPairIdx? (occKey b) = some i := by
  unfold fastPairIdx?
  rw [h]
  have hk : pairedFullKeys.getD i.val 0 = occKey (pairedFullFun i) :=
    pairedFullKeys_getD i
  rw [← hk, fastIdx_lookup_getD i]
  simp [i.isLt]

/-! ## Sparse row grouping -/

def sumKey (i : Fin 450) : List (Fin 450 × ℚ) → ℚ
  | [] => 0
  | (k, v) :: xs => (if k = i then v else 0) + sumKey i xs

@[simp] lemma sumKey_nil (i : Fin 450) : sumKey i [] = 0 := rfl

lemma sumKey_cons (i : Fin 450) (x : Fin 450 × ℚ) (xs : List (Fin 450 × ℚ)) :
    sumKey i (x :: xs) =
      (if x.1 = i then x.2 else 0) + sumKey i xs := rfl

lemma sumKey_append (i : Fin 450) (l m : List (Fin 450 × ℚ)) :
    sumKey i (l ++ m) = sumKey i l + sumKey i m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.cons_append, sumKey_cons, sumKey_cons, ih]
      ring

lemma sumKey_insertSortedFin (i : Fin 450) (l : List (Fin 450 × ℚ))
    (p : Fin 450 × ℚ) :
    sumKey i (insertSortedFin l p) =
      sumKey i l + (if p.1 = i then p.2 else 0) := by
  induction l with
  | nil =>
      cases p with
      | mk k v => simp [insertSortedFin, sumKey]
  | cons x xs ih =>
      obtain ⟨k, v⟩ := x
      unfold insertSortedFin
      by_cases hpk : p.1.val < k.val
      · simp only [if_pos hpk]
        rw [sumKey_cons, sumKey_cons]
        ring
      · simp only [if_neg hpk]
        by_cases hkp : k.val < p.1.val
        · simp only [if_pos hkp]
          rw [sumKey_cons, sumKey_cons, ih]
          ring
        · simp only [if_neg hkp]
          have hkeq : k = p.1 := Fin.ext (by omega)
          rw [← hkeq, sumKey_cons, sumKey_cons]
          by_cases hki : k = i <;> simp [hki] <;> ring

lemma sumKey_foldl_insert (i : Fin 450) (l acc : List (Fin 450 × ℚ)) :
    sumKey i (l.foldl insertSortedFin acc) =
      sumKey i acc + sumKey i l := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih, sumKey_insertSortedFin, sumKey_cons]
      ring

lemma sumKey_groupPairsFin (i : Fin 450) (l : List (Fin 450 × ℚ)) :
    sumKey i (groupPairsFin l) = sumKey i l := by
  unfold groupPairsFin
  rw [sumKey_foldl_insert]
  simp

/-! ## Component terms and fast row sums -/

def pairedLTerms (a : Occ) : List (Occ × ℚ) :=
  scaleTerms (-(1 / 8)) (lop2Terms (-1) 0 a)

def pairedWTerms (a : Occ) : List (Occ × ℚ) :=
  scaleTerms (1 / 4) (wallTerms a)

def pairedCTerms (a : Occ) : List (Occ × ℚ) :=
  scaleTerms (1 / 2) (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a)

lemma scaleTerms_scale (c d : ℚ) (l : List (Occ × ℚ)) :
    scaleTerms c (scaleTerms d l) = scaleTerms (c * d) l := by
  unfold scaleTerms
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp [mul_assoc]

lemma pairedHamTerms_eq_components (lam wq : ℚ) (a : Occ) :
    pairedHamTerms lam wq a =
      pairedLTerms a ++ scaleTerms lam (pairedWTerms a) ++
        scaleTerms (wq * wq) (pairedCTerms a) := by
  unfold pairedHamTerms pairedLTerms pairedWTerms pairedCTerms
  have hW : scaleTerms (lam / 4) (wallTerms a) =
      scaleTerms lam (scaleTerms (1 / 4) (wallTerms a)) := by
    rw [scaleTerms_scale]
    congr 1
    ring
  have hC : scaleTerms (wq * wq / 2)
        (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a) =
      scaleTerms (wq * wq) (scaleTerms (1 / 2)
        (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a)) := by
    rw [scaleTerms_scale]
    congr 1
    ring
  rw [hW, hC]

def rowFastTerms (comp : Occ → List (Occ × ℚ)) (r : Fin 210) :
    List (Fin 450 × ℚ) :=
  (comp (pairedSupportFun r)).filterMap (fun x =>
    match fastPairIdx? (occKey x.1) with
    | some i => some (i, x.2 * fastSqrtMid (pairedSupportFun r) x.1)
    | none => none)

lemma sumKey_rowFastTerms_eq (i : Fin 450) (r : Fin 210)
    (comp : Occ → List (Occ × ℚ)) :
    sumKey i (rowFastTerms comp r) =
      List.sum ((comp (pairedSupportFun r)).filter
        (fun x => decide (x.1 = pairedFullFun i)) |>.map
          (fun x => x.2 * fastSqrtMid (pairedSupportFun r) x.1)) := by
  have hgen : ∀ (l : List (Occ × ℚ)),
      sumKey i (l.filterMap (fun x =>
        match fastPairIdx? (occKey x.1) with
        | some j => some (j, x.2 * fastSqrtMid (pairedSupportFun r) x.1)
        | none => none)) =
      List.sum (l.filter (fun x => decide (x.1 = pairedFullFun i)) |>.map
        (fun x => x.2 * fastSqrtMid (pairedSupportFun r) x.1)) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        cases hlook : fastPairIdx? (occKey x.1) with
        | none =>
            have hx : decide (x.1 = pairedFullFun i) = false := by
              apply decide_eq_false
              intro hxeq
              have hs := fastPairIdx?_some_of_eq_fullFun hxeq
              rw [hlook] at hs
              cases hs
            simp [List.filterMap, hlook, List.filter, hx, sumKey_cons, ih]
        | some j =>
            have hxfun : x.1 = pairedFullFun j := fastPairIdx?_sound hlook
            have hcond : decide (x.1 = pairedFullFun i) = decide (j = i) := by
              by_cases hji : j = i
              · subst hji; simp [hxfun]
              · have hxne : x.1 ≠ pairedFullFun i := by
                  intro h
                  rw [hxfun] at h
                  exact hji (pairedFullFun_injective h)
                simp [hji, hxne]
            simp only [List.filterMap, hlook, List.filter, hcond,
              sumKey_cons, ih]
            by_cases hji : j = i
            · subst hji
              simp
            · simp [hji]
  unfold rowFastTerms
  exact hgen (comp (pairedSupportFun r))

lemma fastSqrtMid_eq_of_tree {a b : Occ}
    (h : pairedTermLookupTreeOK a = true)
    (hb : b ∈ pairedHamOccs a) :
    fastSqrtMid a b = pairedSqrtMid a b := by
  have hmem := List.all_eq_true.mp h b hb
  have hsome : (pairedSqrtLookup a b).isSome = true :=
    pairedSqrtLookup_isSome_of_tree hmem
  exact fastSqrtMid_eq_of_lookup_some hsome

lemma pairedLTerms_map_fst (a : Occ) :
    (pairedLTerms a).map Prod.fst = lop2Occs 0 a := by
  simp [pairedLTerms, scaleTerms_map_fst, lop2Terms_map_fst]

lemma pairedWTerms_map_fst (a : Occ) :
    (pairedWTerms a).map Prod.fst = wallOccs a := by
  unfold pairedWTerms
  rw [scaleTerms_map_fst, wallTerms_map_fst]

lemma pairedCTerms_map_fst (a : Occ) :
    (pairedCTerms a).map Prod.fst =
      crossOccs 1 a ++ crossOccs 2 a ++ crossOccs 3 a := by
  unfold pairedCTerms
  rw [scaleTerms_map_fst]
  simp [crossTerms_map_fst, List.map_append]

lemma pairedLTerms_occ_mem {a : Occ} {x : Occ × ℚ}
    (hx : x ∈ pairedLTerms a) : x.1 ∈ pairedHamOccs a := by
  have hm := List.mem_map_of_mem (f := Prod.fst) hx
  rw [pairedLTerms_map_fst] at hm
  simp [pairedHamOccs, hm]

lemma pairedWTerms_occ_mem {a : Occ} {x : Occ × ℚ}
    (hx : x ∈ pairedWTerms a) : x.1 ∈ pairedHamOccs a := by
  have hm := List.mem_map_of_mem (f := Prod.fst) hx
  rw [pairedWTerms_map_fst] at hm
  simp [pairedHamOccs, hm]

lemma pairedCTerms_occ_mem {a : Occ} {x : Occ × ℚ}
    (hx : x ∈ pairedCTerms a) : x.1 ∈ pairedHamOccs a := by
  have hm := List.mem_map_of_mem (f := Prod.fst) hx
  rw [pairedCTerms_map_fst] at hm
  simp only [List.mem_append] at hm
  simp only [pairedHamOccs, List.mem_append]
  tauto

noncomputable def compSum (comp : Occ → List (Occ × ℚ)) (i : Fin 450) (r : Fin 210) : ℚ :=
  List.sum (((comp (pairedSupportFun r)).filter
    (fun x => decide (x.1 = pairedFullFun i))).map
      (fun x => x.2 * pairedSqrtMid (pairedSupportFun r) x.1))

lemma list_sum_map_congr {α : Type*} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : f x = g x := h x (by simp)
      have hxs : ∀ y ∈ xs, f y = g y := fun y hy => h y (by simp [hy])
      simp [List.map_cons, List.sum_cons, hx, ih hxs]

lemma sumKey_rowFastTerms_eq_compSum {comp : Occ → List (Occ × ℚ)}
    (hmem : ∀ a x, x ∈ comp a → x.1 ∈ pairedHamOccs a)
    {r : Fin 210} (hTree : pairedTermLookupTreeOK (pairedSupportFun r) = true)
    (i : Fin 450) :
    sumKey i (rowFastTerms comp r) = compSum comp i r := by
  rw [sumKey_rowFastTerms_eq]
  unfold compSum
  apply list_sum_map_congr
  intro x hx
  have hx' : x ∈ comp (pairedSupportFun r) := (List.mem_filter.mp hx).1
  rw [fastSqrtMid_eq_of_tree hTree (hmem _ x hx')]

@[simp] lemma scaleTerms_cons (c : ℚ) (x : Occ × ℚ) (xs : List (Occ × ℚ)) :
    scaleTerms c (x :: xs) = (x.1, c * x.2) :: scaleTerms c xs := rfl

lemma sum_scaleTerms_filter (c : ℚ) (l : List (Occ × ℚ))
    (q : Occ → Bool) (f : Occ → ℚ) :
    List.sum (((scaleTerms c l).filter
        (fun x => q x.1)).map (fun x => x.2 * f x.1)) =
      c * List.sum ((l.filter (fun x => q x.1)).map
        (fun x => x.2 * f x.1)) := by
  induction l with
  | nil => simp [scaleTerms]
  | cons x xs ih =>
      obtain ⟨k, v⟩ := x
      rw [scaleTerms_cons]
      simp only [List.filter_cons]
      by_cases hq : q k = true
      · simp [hq, List.map_cons, List.sum_cons, ih]
        ring
      · have hq' : q k = false := by
          cases h : q k <;> simp_all
        simp [hq', List.map_cons, List.sum_cons, ih]

lemma filter_occKey_eq_fullFun (l : List (Occ × ℚ)) (i : Fin 450) :
    l.filter (fun x => decide (occKey x.1 = pairedFullKeys.getD i.val 0)) =
      l.filter (fun x => decide (x.1 = pairedFullFun i)) := by
  apply paired_filter_congr_bool
  intro x _
  rw [pairedFullKeys_getD]
  by_cases h : x.1 = pairedFullFun i
  · simp [h]
  · have hk : occKey x.1 ≠ occKey (pairedFullFun i) := by
      intro hk'
      exact h (occKey_inj hk')
    simp [h, hk]

lemma pairedBmidKey_eq_compSums (lam wq : ℚ) (i : Fin 450) (r : Fin 210) :
    pairedBmidKey lam wq i r =
      compSum pairedLTerms i r + lam * compSum pairedWTerms i r +
        (wq * wq) * compSum pairedCTerms i r := by
  unfold pairedBmidKey compSum
  rw [pairedHamTerms_eq_components]
  simp only [List.filter_append, filter_occKey_eq_fullFun,
    List.map_append, List.sum_append]
  have hW := sum_scaleTerms_filter lam
    (pairedWTerms (pairedSupportFun r))
    (fun b => decide (b = pairedFullFun i))
    (fun b => pairedSqrtMid (pairedSupportFun r) b)
  have hC := sum_scaleTerms_filter (wq * wq)
    (pairedCTerms (pairedSupportFun r))
    (fun b => decide (b = pairedFullFun i))
    (fun b => pairedSqrtMid (pairedSupportFun r) b)
  rw [hW, hC]

end BookProof.Phi4.PairedAction
