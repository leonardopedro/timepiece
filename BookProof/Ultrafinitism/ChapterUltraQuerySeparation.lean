import BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram
import Mathlib.Data.Fintype.BigOperators

/-!
# Chapter UltraQuerySeparation — Finite-Horizon Query / Oracle Separation

This module is Workstream 2 of `PLAN_ULTRAFINITIST_PNP.md`.  It gives the
strictly finite counterpart of `book.tex` §§3–6, with oracle access made
explicit as a binary decision tree.

Everything here is computable over `ℕ`/`Bool` (zero `ℝ`, zero `MeasureTheory`,
zero `sorry`).  On this Mathlib toolchain, `#print axioms` reports no axioms at
all for the pure query core `orOracle`, `QueryTree.eval`, `QueryTree.depth`, and
`det_query_or_lower_bound`.  The remaining results
`rand_query_unique_sat_bound`, `randomized_expected_success_le`,
`verify_oracle_one_query_comparator`, and `ultra_oracle_P_ne_NP` report at most
`[propext, Quot.sound]`.

## Main results

* `QueryTree`, `QueryTree.depth`, `QueryTree.eval` — finite decision trees.
* `det_query_or_lower_bound` — no decision tree of depth `< N` computes `OR_N`.
* `rand_query_unique_sat_bound`, `randomized_expected_success_le` — a depth-`q`
  tree rejects at most `q + 1` of the `N` unique-witness oracles; the randomized
  expected success probability is at most `(q + 1) / N`.
* `verifyTree`, `verifyTree_eval`, `verifyTree_depth` — `1`-query verification
  of a witness index.
* `bitEqCircuit`, `bitEqCircuit_eval`, `bitEqCircuit_size_le` — an explicit
  `O(w)`-gate comparator circuit for `w`-bit vectors.
* `ultra_oracle_P_ne_NP` — combines the `1`-query NP witness check with the
  `Ω(N)` deterministic and randomized search lower bounds.
-/

namespace BookProof.Ultrafinitism.ChapterUltraQuerySeparation

open scoped BigOperators

open BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram

/-! ## 1. Decision trees -/

/-- A finite binary decision tree querying the oracle `O : Fin N → Bool`. -/
inductive QueryTree (N : ℕ) where
  | leaf (b : Bool)
  | query (i : Fin N) (yes no : QueryTree N)

/-- Query depth (number of oracle queries along the longest path). -/
def QueryTree.depth {N : ℕ} : QueryTree N → ℕ
  | .leaf _ => 0
  | .query _ y n => 1 + max y.depth n.depth

/-- Evaluation of a decision tree against an oracle. -/
def QueryTree.eval {N : ℕ} : QueryTree N → (Fin N → Bool) → Bool
  | .leaf b, _ => b
  | .query i y n, O => if O i then y.eval O else n.eval O

/-- Set of indices queried along the evaluation path. -/
def QueryTree.queried {N : ℕ} : QueryTree N → (Fin N → Bool) → Finset (Fin N)
  | .leaf _, _ => ∅
  | .query i y n, O => insert i (if O i then y.queried O else n.queried O)

theorem card_insert_le_clean {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    (insert a s).card ≤ s.card + 1 := by
  induction s using Finset.induction_on with
  | empty =>
      rw [← Finset.cons_eq_insert a ∅ (Finset.notMem_empty a), Finset.card_cons,
        Finset.card_empty]
  | insert b s hb ih =>
      rw [← Finset.cons_eq_insert b s hb]
      by_cases hab : a = b
      · subst hab
        rw [Finset.insert_eq_of_mem (Finset.mem_cons_self a s)]
        exact Nat.le_succ _
      · have hb' : b ∉ insert a s := by
          intro h
          rw [Finset.mem_insert] at h
          rcases h with h | h
          · exact hab h.symm
          · exact hb h
        have hcons : insert a (Finset.cons b s hb) = Finset.cons b (insert a s) hb' := by
          apply Finset.ext
          intro x
          simp only [Finset.mem_insert, Finset.mem_cons]
          constructor
          · intro h
            rcases h with rfl | h
            · exact Or.inr (Or.inl rfl)
            · rcases h with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)
          · intro h
            rcases h with rfl | h
            · exact Or.inr (Or.inl rfl)
            · rcases h with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)
        rw [hcons, Finset.card_cons hb', Finset.card_cons hb]
        exact Nat.succ_le_succ ih

theorem exists_notMem_of_ssubset_clean {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s ⊂ t) : ∃ x, x ∈ t ∧ x ∉ s := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
      have hsub : s ⊆ ∅ := (Finset.ssubset_iff_subset_ne.mp h).1
      have hne : s ≠ ∅ := (Finset.ssubset_iff_subset_ne.mp h).2
      exfalso
      apply hne
      apply Finset.ext
      intro x
      constructor
      · intro hx
        exact absurd (hsub hx) (Finset.notMem_empty x)
      · intro hx
        exact absurd hx (Finset.notMem_empty x)
  | insert a t' ha ih =>
      by_cases has : a ∈ s
      · let s' : Finset α := s.filter (fun x => x ≠ a)
        have hs'sub : s' ⊆ t' := by
          intro x hx
          rw [Finset.mem_filter] at hx
          obtain ⟨hxs, hxa⟩ := hx
          have hxins : x ∈ insert a t' := (Finset.ssubset_iff_subset_ne.mp h).1 hxs
          rw [Finset.mem_insert] at hxins
          rcases hxins with rfl | hxt
          · exact absurd rfl hxa
          · exact hxt
        have hs'ne : s' ≠ t' := by
          intro heq
          have hseq : s = insert a t' := by
            apply Finset.ext
            intro x
            constructor
            · intro hxs
              exact (Finset.ssubset_iff_subset_ne.mp h).1 hxs
            · intro hx
              rw [Finset.mem_insert] at hx
              rcases hx with rfl | hxt
              · exact has
              · have hxs' : x ∈ s' := by rw [heq]; exact hxt
                rw [Finset.mem_filter] at hxs'
                exact hxs'.1
          exact (Finset.ssubset_iff_subset_ne.mp h).2 hseq
        have hs'ssub : s' ⊂ t' := Finset.ssubset_iff_subset_ne.mpr ⟨hs'sub, hs'ne⟩
        obtain ⟨x, hxt, hxs'⟩ := ih hs'ssub
        refine ⟨x, Finset.mem_insert_of_mem hxt, ?_⟩
        intro hxs
        have hxa : x ≠ a := by
          intro hxa
          subst hxa
          exact ha hxt
        have hxmem : x ∈ s' := by
          rw [Finset.mem_filter]
          exact ⟨hxs, hxa⟩
        exact hxs' hxmem
      · refine ⟨a, Finset.mem_insert_self a t', has⟩

theorem exists_notMem_of_card_lt_card_clean {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s.card < t.card) : ∃ x, x ∈ t ∧ x ∉ s := by
  let u : Finset α := s.filter (fun x => x ∈ t)
  have husub : u ⊆ t := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact hx.2
  have hucard : u.card ≤ s.card := Finset.card_filter_le s (fun x => x ∈ t)
  have hune : u ≠ t := by
    intro heq
    have hcardeq : u.card = t.card := by rw [heq]
    omega
  have hussub : u ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨husub, hune⟩
  obtain ⟨x, hxt, hxu⟩ := exists_notMem_of_ssubset_clean hussub
  refine ⟨x, hxt, ?_⟩
  intro hxs
  have hxmem : x ∈ u := by
    rw [Finset.mem_filter]
    exact ⟨hxs, hxt⟩
  exact hxu hxmem

def allFin : (N : ℕ) → Finset (Fin N)
  | 0 => ∅
  | N + 1 =>
      Finset.cons (Fin.last N) ((allFin N).map Fin.castSuccEmb) (by
        intro h
        rw [Finset.mem_map] at h
        obtain ⟨x, _, hx⟩ := h
        exact (Fin.castSucc_ne_last x) hx)

theorem allFin_card : ∀ N : ℕ, (allFin N).card = N
  | 0 => rfl
  | N + 1 => by
      rw [allFin, Finset.card_cons, Finset.card_map, allFin_card N]

theorem mem_allFin : ∀ {N : ℕ} (i : Fin N), i ∈ allFin N
  | 0, i => Fin.elim0 i
  | N + 1, i => by
      refine Fin.lastCases ?_ ?_ i
      · rw [allFin]
        exact Finset.mem_cons_self _ _
      · intro j
        rw [allFin, Finset.mem_cons]
        right
        rw [Finset.mem_map]
        exact ⟨j, mem_allFin j, rfl⟩

theorem exists_notMem_of_card_lt_fin {N : ℕ} (s : Finset (Fin N)) (h : s.card < N) :
    ∃ i : Fin N, i ∉ s := by
  have hlt : s.card < (allFin N).card := by
    rw [allFin_card]
    exact h
  obtain ⟨i, _, hi⟩ := exists_notMem_of_card_lt_card_clean hlt
  exact ⟨i, hi⟩

theorem QueryTree.card_queried_le {N : ℕ} (T : QueryTree N) (O : Fin N → Bool) :
    (T.queried O).card ≤ T.depth := by
  induction T with
  | leaf b => exact Nat.le_refl 0
  | query i yes no ihy ihn =>
    simp only [QueryTree.queried, QueryTree.depth]
    have hcard := card_insert_le_clean i (if O i then yes.queried O else no.queried O)
    by_cases h : O i = true
    · have hbranch : (if O i then yes.queried O else no.queried O) = yes.queried O := by
        rw [if_pos h]
      rw [hbranch] at hcard ⊢
      omega
    · have hbranch : (if O i then yes.queried O else no.queried O) = no.queried O := by
        rw [if_neg h]
      rw [hbranch] at hcard ⊢
      omega

/-- Changing an oracle outside the queried set does not change the answer. -/
theorem QueryTree.eval_update_of_not_mem {N : ℕ} (T : QueryTree N) (O : Fin N → Bool)
    {i : Fin N} (hi : i ∉ T.queried O) (b : Bool) :
    T.eval (Function.update O i b) = T.eval O := by
  induction T with
  | leaf c => rfl
  | query j yes no ihy ihn =>
    simp only [QueryTree.queried, Finset.mem_insert, not_or] at hi
    obtain ⟨hij, hiBranch⟩ := hi
    have hji : j ≠ i := fun h => hij h.symm
    have hupd : Function.update O i b j = O j := by
      simp [Function.update, hji]
    simp only [QueryTree.eval, hupd]
    by_cases hOj : O j = true
    · have hiff : (if O j = true then yes.eval (Function.update O i b) else
          no.eval (Function.update O i b)) = yes.eval (Function.update O i b) := by
        simp [hOj]
      have hiff2 : (if O j = true then yes.eval O else no.eval O) = yes.eval O := by
        simp [hOj]
      rw [hiff, hiff2]
      have hb : i ∉ yes.queried O := by
        have := hiBranch
        simp [hOj] at this
        exact this
      exact ihy hb
    · have hOf : O j = false := by cases h' : O j <;> simp_all
      have hiff : (if O j = true then yes.eval (Function.update O i b) else
          no.eval (Function.update O i b)) = no.eval (Function.update O i b) := by
        simp [hOf]
      have hiff2 : (if O j = true then yes.eval O else no.eval O) = no.eval O := by
        simp [hOf]
      rw [hiff, hiff2]
      have hb : i ∉ no.queried O := by
        have := hiBranch
        simp [hOf] at this
        exact this
      exact ihn hb

/-! ## 2. Unconditional finite-horizon lower bounds -/

private theorem any_map_pure {α β : Type*} (f : α → β) (p : β → Bool) :
    ∀ l : List α, (l.map f).any p = l.any (fun a => p (f a))
  | [] => rfl
  | a :: l => by
      change (p (f a) || (l.map f).any p) = (p (f a) || l.any (fun a => p (f a)))
      rw [any_map_pure f p l]

private theorem any_const_false_pure {α : Type*} :
    ∀ l : List α, l.any (fun _ => false) = false
  | [] => rfl
  | a :: l => by
      change (false || l.any (fun _ => false)) = false
      rw [any_const_false_pure l]
      rfl

private theorem true_or_pure : ∀ b : Bool, (true || b) = true
  | false => rfl
  | true => rfl

private theorem or_true_pure : ∀ b : Bool, (b || true) = true
  | false => rfl
  | true => rfl

private theorem allFinList_any_true_pure : ∀ {N : ℕ} (O : Fin N → Bool) (i : Fin N),
    O i = true → (allFinList N).any O = true
  | 0, _, i, _ => Fin.elim0 i
  | N + 1, O, i, hi => by
      rw [allFinList]
      change (O ⟨0, Nat.succ_pos N⟩ || (List.map Fin.succ (allFinList N)).any O) = true
      rw [any_map_pure Fin.succ O (allFinList N)]
      cases i with
      | mk v hv =>
        cases v with
        | zero =>
            have h0 : O ⟨0, Nat.succ_pos N⟩ = true := hi
            rw [h0]
            exact true_or_pure _
        | succ m =>
            have hm : m < N := Nat.lt_of_succ_lt_succ hv
            have hj : O (Fin.succ (⟨m, hm⟩ : Fin N)) = true := hi
            have hrec := allFinList_any_true_pure (fun k : Fin N => O (Fin.succ k)) ⟨m, hm⟩ hj
            rw [hrec]
            exact or_true_pure _

private theorem update_self_pure {α β : Type*} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    Function.update f a b a = b := by
  unfold Function.update
  exact if_pos rfl

private theorem update_ne_pure {α β : Type*} [DecidableEq α] (f : α → β) (a : α) (b : β)
    {j : α} (h : j ≠ a) : Function.update f a b j = f j := by
  unfold Function.update
  exact dif_neg h

private theorem succ_ne_zero_clean (n : Nat) : n + 1 ≠ 0 := by
  intro h
  cases h

private theorem pred_lt_clean {N v : ℕ} (hv : v < N + 1) (h : v ≠ 0) : v - 1 < N := by
  cases v with
  | zero => exact absurd rfl h
  | succ m =>
      change m < N
      exact Nat.lt_of_succ_lt_succ hv

private def shiftList {N : ℕ} : List (Fin (N + 1)) → List (Fin N)
  | [] => []
  | i :: rest =>
      if h : i.val = 0 then shiftList rest
      else ⟨i.val - 1, pred_lt_clean i.isLt h⟩ :: shiftList rest

private def listContains {α : Type*} [DecidableEq α] (l : List α) (a : α) : Bool :=
  l.any (fun b => decide (b = a))

private theorem shiftList_contains_succ {N : ℕ} :
    ∀ (l : List (Fin (N + 1))) (j : Fin N),
      listContains l (Fin.succ j) = true → listContains (shiftList l) j = true
  | [], j, h => by
      exact Bool.noConfusion h
  | i :: rest, j, h => by
      change (decide (i = Fin.succ j) || listContains rest (Fin.succ j)) = true at h
      by_cases hz : i.val = 0
      · have hne : i ≠ Fin.succ j := by
          intro heq
          have hv : i.val = (Fin.succ j).val := congrArg Fin.val heq
          have hz2 : (Fin.succ j).val = 0 := hv.symm.trans hz
          exact succ_ne_zero_clean j.val hz2
        have hdec : decide (i = Fin.succ j) = false := by
          cases hb : decide (i = Fin.succ j) with
          | false => rfl
          | true => exact absurd (of_decide_eq_true hb) hne
        rw [hdec] at h
        rw [shiftList]
        rw [dif_pos hz]
        exact shiftList_contains_succ rest j h
      · by_cases heq : i = Fin.succ j
        · have hhead : (⟨i.val - 1, pred_lt_clean i.isLt hz⟩ : Fin N) = j := by
            apply Fin.ext
            have hv : i.val = (Fin.succ j).val := congrArg Fin.val heq
            change i.val - 1 = j.val
            rw [hv]
            rfl
          rw [shiftList]
          rw [dif_neg hz]
          change (decide ((⟨i.val - 1, pred_lt_clean i.isLt hz⟩ : Fin N) = j) ||
            listContains (shiftList rest) j) = true
          rw [hhead]
          cases hb : decide (j = j) with
          | true => rfl
          | false => exact absurd rfl (of_decide_eq_false hb)
        · have hdec : decide (i = Fin.succ j) = false := by
            cases hb : decide (i = Fin.succ j) with
            | false => rfl
            | true => exact absurd (of_decide_eq_true hb) heq
          have hrest : listContains rest (Fin.succ j) = true := by
            rw [hdec] at h
            exact h
          rw [shiftList]
          rw [dif_neg hz]
          change (decide ((⟨i.val - 1, pred_lt_clean i.isLt hz⟩ : Fin N) = j) ||
            listContains (shiftList rest) j) = true
          have hhead_ne : decide ((⟨i.val - 1, pred_lt_clean i.isLt hz⟩ : Fin N) = j) = false := by
            cases hb : decide ((⟨i.val - 1, pred_lt_clean i.isLt hz⟩ : Fin N) = j) with
            | false => rfl
            | true =>
                have hsh : (⟨i.val - 1, pred_lt_clean i.isLt hz⟩ : Fin N) = j :=
                  of_decide_eq_true hb
                have hi_eq : i = Fin.succ j := by
                  apply Fin.ext
                  have hv : i.val - 1 = j.val := congrArg Fin.val hsh
                  cases hiv : i.val with
                  | zero => exact absurd hiv hz
                  | succ m =>
                      rw [hiv] at hv
                      change m = j.val at hv
                      change m + 1 = j.val + 1
                      rw [hv]
                exact absurd hi_eq heq
          rw [hhead_ne]
          have hrec := shiftList_contains_succ rest j hrest
          rw [hrec]
          rfl

private theorem shiftList_length_le {N : ℕ} :
    ∀ l : List (Fin (N + 1)), (shiftList l).length ≤ l.length
  | [] => Nat.le_refl 0
  | i :: rest => by
      by_cases hz : i.val = 0
      · rw [shiftList]
        rw [dif_pos hz]
        have h := shiftList_length_le rest
        exact Nat.le_trans h (Nat.le_succ _)
      · rw [shiftList]
        rw [dif_neg hz]
        change (shiftList rest).length + 1 ≤ rest.length + 1
        exact Nat.succ_le_succ (shiftList_length_le rest)

private theorem shiftList_length_lt_of_contains_zero {N : ℕ} :
    ∀ l : List (Fin (N + 1)),
      listContains l (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = true →
        (shiftList l).length < l.length
  | [], h => by
      exact Bool.noConfusion h
  | i :: rest, h => by
      change (decide (i = (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))) ||
        listContains rest (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))) = true at h
      by_cases hz : i.val = 0
      · rw [shiftList]
        rw [dif_pos hz]
        have hle := shiftList_length_le rest
        exact Nat.lt_of_le_of_lt hle (Nat.lt_succ_self _)
      · rw [shiftList]
        rw [dif_neg hz]
        have hdec : decide (i = (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))) = false := by
          cases hb : decide (i = (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))) with
          | false => rfl
          | true =>
              have heq := of_decide_eq_true hb
              have hv : i.val = 0 := congrArg Fin.val heq
              exact absurd hv hz
        have hrest : listContains rest (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = true := by
          rw [hdec] at h
          exact h
        have hih := shiftList_length_lt_of_contains_zero rest hrest
        exact Nat.succ_lt_succ hih

private theorem exists_contains_false : ∀ {N : ℕ} (l : List (Fin N)),
    l.length < N → ∃ i : Fin N, listContains l i = false
  | 0, l, h => by
      exact absurd h (Nat.not_lt_zero l.length)
  | N + 1, l, h => by
      cases h0 : listContains l (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))
      · refine ⟨⟨0, Nat.succ_pos N⟩, h0⟩
      · have hlt : (shiftList l).length < N := by
          have h1 := shiftList_length_lt_of_contains_zero l h0
          have hlN : l.length < N + 1 := h
          exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hlN)
        obtain ⟨j, hj⟩ := exists_contains_false (shiftList l) hlt
        refine ⟨Fin.succ j, ?_⟩
        cases hc : listContains l (Fin.succ j)
        · rfl
        · have hcontra := shiftList_contains_succ l j hc
          rw [hj] at hcontra
          exact Bool.noConfusion hcontra

private theorem le_max_left_pure (a b : ℕ) : a ≤ max a b := by
  by_cases h : a ≤ b
  · change a ≤ (if a ≤ b then b else a)
    rw [if_pos h]
    exact h
  · change a ≤ (if a ≤ b then b else a)
    rw [if_neg h]

private theorem le_max_right_pure (a b : ℕ) : b ≤ max a b := by
  by_cases h : a ≤ b
  · change b ≤ (if a ≤ b then b else a)
    rw [if_pos h]
  · change b ≤ (if a ≤ b then b else a)
    rw [if_neg h]
    exact Nat.le_of_lt (Nat.lt_of_not_le h)

private def QueryTree.queriedList {N : ℕ} : QueryTree N → (Fin N → Bool) → List (Fin N)
  | .leaf _, _ => []
  | .query i yes no, O =>
      i :: (if O i = true then yes.queriedList O else no.queriedList O)

private theorem QueryTree.queriedList_length_le_depth {N : ℕ} (T : QueryTree N) (O : Fin N → Bool) :
    (T.queriedList O).length ≤ T.depth := by
  induction T with
  | leaf b => exact Nat.le_refl 0
  | query i yes no ihy ihn =>
      change ((i :: (if O i = true then yes.queriedList O else no.queriedList O)).length ≤
        1 + max yes.depth no.depth)
      by_cases h : O i = true
      · rw [if_pos h]
        change (yes.queriedList O).length + 1 ≤ 1 + max yes.depth no.depth
        have h1 : (yes.queriedList O).length + 1 ≤ yes.depth + 1 :=
          Nat.succ_le_succ ihy
        have h2 : yes.depth + 1 ≤ max yes.depth no.depth + 1 :=
          Nat.succ_le_succ (le_max_left_pure yes.depth no.depth)
        have h3 : max yes.depth no.depth + 1 = 1 + max yes.depth no.depth :=
          Nat.add_comm (max yes.depth no.depth) 1
        rw [h3] at h2
        exact Nat.le_trans h1 h2
      · rw [if_neg h]
        change (no.queriedList O).length + 1 ≤ 1 + max yes.depth no.depth
        have h1 : (no.queriedList O).length + 1 ≤ no.depth + 1 :=
          Nat.succ_le_succ ihn
        have h2 : no.depth + 1 ≤ max yes.depth no.depth + 1 :=
          Nat.succ_le_succ (le_max_right_pure yes.depth no.depth)
        have h3 : max yes.depth no.depth + 1 = 1 + max yes.depth no.depth :=
          Nat.add_comm (max yes.depth no.depth) 1
        rw [h3] at h2
        exact Nat.le_trans h1 h2

private theorem QueryTree.eval_update_of_contains_false {N : ℕ} (T : QueryTree N)
    (O : Fin N → Bool) {i : Fin N}
    (hi : listContains (T.queriedList O) i = false) (b : Bool) :
    T.eval (Function.update O i b) = T.eval O := by
  induction T with
  | leaf c => rfl
  | query j yes no ihy ihn =>
      change ((decide (j = i) ||
        listContains (if O j = true then yes.queriedList O else no.queriedList O) i) = false) at hi
      have hparts : decide (j = i) = false ∧
          listContains (if O j = true then yes.queriedList O else no.queriedList O) i = false := by
        cases h1 : decide (j = i) with
        | false =>
            rw [h1] at hi
            exact ⟨rfl, hi⟩
        | true =>
            rw [h1] at hi
            exact Bool.noConfusion hi
      have hdec : decide (j = i) = false := hparts.1
      have hbranch := hparts.2
      have hji : j ≠ i := of_decide_eq_false hdec
      change (if (Function.update O i b) j = true then
          yes.eval (Function.update O i b) else no.eval (Function.update O i b)) =
        (if O j = true then yes.eval O else no.eval O)
      rw [update_ne_pure O i b hji]
      by_cases hOj : O j = true
      · rw [if_pos hOj]
        rw [if_pos hOj]
        rw [if_pos hOj] at hbranch
        exact ihy hbranch
      · rw [if_neg hOj]
        rw [if_neg hOj]
        rw [if_neg hOj] at hbranch
        exact ihn hbranch

/-- The `OR` oracle language on `N` bits, evaluated by a constructive scan of
`allFinList N`.  This pure definition avoids `Fintype`/`decide` on
`∃ i, O i = true`, and hence carries no axioms. -/
def orOracle {N : ℕ} (O : Fin N → Bool) : Bool :=
  (allFinList N).any (fun i => O i)

/-- **Deterministic query lower bound:** no decision tree of depth `< N`
computes `OR_N` on all oracles. -/
theorem det_query_or_lower_bound (N q : ℕ) (hq : q < N)
    (T : QueryTree N) (hT : T.depth ≤ q) :
    ∃ O : Fin N → Bool, T.eval O ≠ orOracle O := by
  let O0 : Fin N → Bool := fun _ => false
  by_cases h0 : T.eval O0 = true
  · refine ⟨O0, ?_⟩
    have hor : orOracle O0 = false := by
      unfold orOracle O0
      exact any_const_false_pure (allFinList N)
    rw [h0, hor]
    intro h
    exact Bool.noConfusion h
  · have h0f : T.eval O0 = false := by
      cases h : T.eval O0 with
      | false => rfl
      | true => exact absurd h h0
    have hcard : (T.queriedList O0).length ≤ q :=
      le_trans (T.queriedList_length_le_depth O0) hT
    have hlt : (T.queriedList O0).length < N := lt_of_le_of_lt hcard hq
    obtain ⟨i, hi⟩ := exists_contains_false (T.queriedList O0) hlt
    let O1 : Fin N → Bool := Function.update O0 i true
    refine ⟨O1, ?_⟩
    have heval : T.eval O1 = false := by
      rw [show O1 = Function.update O0 i true from rfl]
      rw [T.eval_update_of_contains_false O0 hi true, h0f]
    have hor : orOracle O1 = true := by
      have hi_true : O1 i = true := by
        change Function.update O0 i true i = true
        exact update_self_pure O0 i true
      unfold orOracle
      exact allFinList_any_true_pure O1 i hi_true
    rw [heval, hor]
    intro h
    exact Bool.noConfusion h

/-- The unique-witness oracle with its single `true` entry at `a`. -/
def uniqueOracle {N : ℕ} (a : Fin N) : Fin N → Bool := fun i => decide (i = a)

theorem uniqueOracle_eq_update {N : ℕ} (a : Fin N) :
    uniqueOracle a = Function.update (fun _ : Fin N => false) a true := by
  funext i
  by_cases h : i = a <;> simp [uniqueOracle, Function.update, h]

/-- **Unique-SAT counting bound:** a depth-`q` tree that rejects the all-false
oracle accepts at most `q + 1` of the `N` unique-witness oracles. -/
theorem rand_query_unique_sat_bound (N q : ℕ) (T : QueryTree N) (hT : T.depth ≤ q)
    (hfalse : T.eval (fun _ : Fin N => false) = false) :
    ((allFin N).filter (fun a : Fin N => T.eval (uniqueOracle a) = true)).card ≤ q + 1 := by
  let O0 : Fin N → Bool := fun _ => false
  have hQ : (T.queried O0).card ≤ q := le_trans (T.card_queried_le O0) hT
  have hsub : (allFin N).filter (fun a : Fin N => T.eval (uniqueOracle a) = true) ⊆
      T.queried O0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨_, hevala⟩ := ha
    by_cases hnot : a ∈ T.queried O0
    · exact hnot
    · have heval : T.eval (uniqueOracle a) = T.eval O0 := by
        rw [uniqueOracle_eq_update a]
        exact T.eval_update_of_not_mem O0 hnot true
      rw [heval, hfalse] at hevala
      exact Bool.noConfusion hevala
  have hle := Finset.card_le_card hsub
  omega

theorem list_map_sum_le {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ a, f a ≤ b) : (l.map f).sum ≤ (l.map (fun _ => b)).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
      change f a + (l.map f).sum ≤ b + (l.map (fun _ => b)).sum
      exact Nat.add_le_add (h a) ih

theorem list_map_const_sum {α : Type*} (l : List α) (b : ℕ) :
    (l.map (fun _ => b)).sum = l.length * b := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
  | cons a l ih =>
      change b + (l.map (fun _ => b)).sum = (l.length + 1) * b
      rw [ih]
      ring

/-- **Randomized expected success bound:** over any finite coin space
`BitCube R = Fin R → Bool`, the average number of accepted unique-witness oracles
is at most `(q + 1) / N`. -/
theorem randomized_expected_success_le (N R q : ℕ) (T : (Fin R → Bool) → QueryTree N)
    (hT : ∀ r, (T r).depth ≤ q)
    (hfalse : ∀ r, (T r).eval (fun _ : Fin N => false) = false) :
    ((allInputs R).map (fun r => ((allFin N).filter
      (fun a : Fin N => (T r).eval (uniqueOracle a) = true)).card)).sum ≤
      2 ^ R * (q + 1) := by
  have hbound : ∀ r : Fin R → Bool,
      ((allFin N).filter (fun a : Fin N => (T r).eval (uniqueOracle a) = true)).card ≤ q + 1 :=
    fun r => rand_query_unique_sat_bound N q (T r) (hT r) (hfalse r)
  calc ((allInputs R).map (fun r => ((allFin N).filter
        (fun a : Fin N => (T r).eval (uniqueOracle a) = true)).card)).sum
      ≤ ((allInputs R).map (fun _ => q + 1)).sum :=
        list_map_sum_le (allInputs R) _ (q + 1) hbound
    _ = (allInputs R).length * (q + 1) := list_map_const_sum _ _
    _ = 2 ^ R * (q + 1) := by rw [allInputs_length]

/-! ## 3. One-query witness verification and the comparator circuit -/

/-- A `1`-query verifier tree: query the witness index `i` and accept iff
`O i = true`. -/
def verifyTree {N : ℕ} (i : Fin N) : QueryTree N :=
  .query i (.leaf true) (.leaf false)

theorem verifyTree_depth {N : ℕ} (i : Fin N) : (verifyTree i).depth ≤ 1 := by
  change 1 + max 0 0 ≤ 1
  omega

theorem verifyTree_eval {N : ℕ} (i : Fin N) (O : Fin N → Bool) :
    (verifyTree i).eval O = O i := by
  cases h : O i <;> simp [verifyTree, QueryTree.eval, h]

@[simp] theorem fin_mk_eq {n a : ℕ} (h1 h2 : a < n) :
    (⟨a, h1⟩ : Fin n) = ⟨a, h2⟩ := Fin.ext rfl

theorem boolEqForm_eval (p q : Bool) :
    ((p && q) || !(p || q)) = decide (p = q) := by
  cases p <;> cases q <;> rfl

/-- Interleaved pair-equality predicate on a `2 * w`-bit vector. -/
def pairEq {w : ℕ} (x : Fin (2 * w) → Bool) : Bool :=
  decide (∀ j : Fin w, x ⟨2 * j.val, by omega⟩ = x ⟨2 * j.val + 1, by omega⟩)

/-- Explicit comparator circuit: `w` interleaved bit pairs `(a_j, b_j)` are
compared for equality with `O(w)` gates. -/
def bitEqCircuit : (w : ℕ) → UltraCircuit (2 * w)
  | 0 => .const true
  | w + 1 =>
      let old : UltraCircuit (2 * (w + 1)) :=
        (bitEqCircuit w).subst (fun i : Fin (2 * w) => .var ⟨i.val, by omega⟩)
      let a : UltraCircuit (2 * (w + 1)) := .var ⟨2 * w, by omega⟩
      let b : UltraCircuit (2 * (w + 1)) := .var ⟨2 * w + 1, by omega⟩
      .and old (.or (.and a b) (.not (.or a b)))

theorem bitEqCircuit_eval : ∀ w : ℕ, ∀ x : Fin (2 * w) → Bool,
    (bitEqCircuit w).eval x = pairEq x := by
  intro w
  induction w with
  | zero =>
    intro x
    rfl
  | succ w ih =>
    intro x
    let x' : Fin (2 * w) → Bool := fun i => x ⟨i.val, by omega⟩
    let old : UltraCircuit (2 * (w + 1)) :=
      (bitEqCircuit w).subst (fun i : Fin (2 * w) => .var ⟨i.val, by omega⟩)
    let last : UltraCircuit (2 * (w + 1)) :=
      .or (.and (.var ⟨2 * w, by omega⟩) (.var ⟨2 * w + 1, by omega⟩))
        (.not (.or (.var ⟨2 * w, by omega⟩) (.var ⟨2 * w + 1, by omega⟩)))
    have hdef : bitEqCircuit (w + 1) = .and old last := rfl
    have hold : old.eval x = pairEq x' := by
      dsimp only [old]
      rw [UltraCircuit.subst_eval]
      have hfun : (fun i : Fin (2 * w) =>
          (UltraCircuit.var ⟨i.val, by omega⟩ : UltraCircuit (2 * (w + 1))).eval x) = x' := by
        funext i
        rfl
      rw [hfun, ih x']
    have hpair : pairEq x' =
        decide (∀ j : Fin w, x ⟨2 * j.val, by omega⟩ = x ⟨2 * j.val + 1, by omega⟩) := by
      simp only [pairEq, x']
    have hlast : last.eval x =
        decide (x ⟨2 * w, by omega⟩ = x ⟨2 * w + 1, by omega⟩) := by
      dsimp only [last]
      simp only [UltraCircuit.eval]
      exact boolEqForm_eval _ _
    rw [hdef]
    simp only [UltraCircuit.eval]
    change (old.eval x && last.eval x) = pairEq x
    rw [hold, hpair, hlast]
    simp only [pairEq]
    rw [← Bool.decide_and]
    rw [decide_eq_decide, Fin.forall_fin_succ']
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨fun j => ?_, ?_⟩
      · exact ha j
      · exact hb
    · rintro ⟨ha, hb⟩
      refine ⟨fun j => ?_, ?_⟩
      · exact ha j
      · exact hb

theorem bitEqCircuit_size_le : ∀ w : ℕ, (bitEqCircuit w).size ≤ 5 * w + 5 := by
  intro w
  induction w with
  | zero => simp [bitEqCircuit, UltraCircuit.size]
  | succ w ih =>
    let old : UltraCircuit (2 * (w + 1)) :=
      (bitEqCircuit w).subst (fun i : Fin (2 * w) => .var ⟨i.val, by omega⟩)
    let last : UltraCircuit (2 * (w + 1)) :=
      .or (.and (.var ⟨2 * w, by omega⟩) (.var ⟨2 * w + 1, by omega⟩))
        (.not (.or (.var ⟨2 * w, by omega⟩) (.var ⟨2 * w + 1, by omega⟩)))
    have hdef : bitEqCircuit (w + 1) = .and old last := rfl
    rw [hdef]
    have hsize : (UltraCircuit.and old last).size = old.size + last.size + 1 := rfl
    rw [hsize]
    have hold : old.size ≤ 5 * w + 5 := by
      have hsub : old.size ≤ (bitEqCircuit w).size := by
        dsimp only [old]
        have h := UltraCircuit.subst_size_le (r := 0)
          (fun i : Fin (2 * w) =>
            (UltraCircuit.var ⟨i.val, by omega⟩ : UltraCircuit (2 * (w + 1))))
          (fun i => by simp [UltraCircuit.size]) (bitEqCircuit w)
        simpa using h
      omega
    have hlast : last.size ≤ 4 := by
      dsimp only [last]
      simp [UltraCircuit.size]
    omega

/-! ## 4. Interleaved comparator and one-query verification -/

/-- Interleave two `w`-bit vectors into their `2 * w`-bit paired layout. -/
def interleave {w : ℕ} (a b : Fin w → Bool) : Fin (2 * w) → Bool :=
  fun p =>
    if p.val % 2 = 0 then
      a ⟨p.val / 2, by
        have h := Nat.mul_div_le p.val 2
        omega⟩
    else
      b ⟨p.val / 2, by
        have h := Nat.mul_div_le p.val 2
        omega⟩

theorem interleave_even {w : ℕ} (a b : Fin w → Bool) (j : Fin w) :
    interleave a b ⟨2 * j.val, by omega⟩ = a j := by
  have h1 : (2 * j.val) % 2 = 0 := by omega
  have h2 : (2 * j.val) / 2 = j.val := by omega
  simp only [interleave, h1, if_true, h2]

theorem interleave_odd {w : ℕ} (a b : Fin w → Bool) (j : Fin w) :
    interleave a b ⟨2 * j.val + 1, by omega⟩ = b j := by
  have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [interleave, h1, if_false, h2]

/-- The explicit comparator circuit decides equality of two `w`-bit vectors. -/
theorem bitEqCircuit_eq_of_interleave {w : ℕ} (a b : Fin w → Bool) :
    (bitEqCircuit w).eval (interleave a b) = decide (∀ j : Fin w, a j = b j) := by
  rw [bitEqCircuit_eval]
  simp only [pairEq]
  rw [decide_eq_decide]
  constructor
  · intro h j
    rw [← interleave_even a b j, ← interleave_odd a b j]
    exact h j
  · intro h j
    rw [interleave_even a b j, interleave_odd a b j]
    exact h j

theorem ultra_comparator_correct {w : ℕ} (a b : Fin w → Bool) :
    (bitEqCircuit w).eval (interleave a b) = true ↔ a = b := by
  rw [bitEqCircuit_eq_of_interleave, decide_eq_true_iff]
  constructor
  · intro h
    funext j
    exact h j
  · intro h j
    exact congrFun h j

/-- **One-query verifier plus `O(log N)` comparator:** the membership verifier
uses a `1`-query `QueryTree`, and the index comparator is an explicit circuit of
size `≤ 5 * w + 5` gates deciding equality of `w`-bit strings. -/
theorem verify_oracle_one_query_comparator (N w : ℕ) (i : Fin N) :
    ∃ (T : QueryTree N) (C : UltraCircuit (2 * w)),
      T.depth ≤ 1 ∧
      (∀ O : Fin N → Bool, T.eval O = true ↔ O i = true) ∧
      C.size ≤ 5 * w + 5 ∧
      (∀ a b : Fin w → Bool, C.eval (interleave a b) = true ↔ a = b) := by
  refine ⟨verifyTree i, bitEqCircuit w, verifyTree_depth i, ?_, bitEqCircuit_size_le w,
    fun a b => ultra_comparator_correct a b⟩
  intro O
  rw [verifyTree_eval]

/-! ## 5. Combining the upper and lower bounds -/

/-- **Finite-horizon oracle separation `P^O ≠ NP^O`:** OR on `N` bits has a
`1`-query witness-verifier, while any decision tree that decides it on all
oracles has depth at least `N`. -/
theorem ultra_oracle_P_ne_NP (N : ℕ) (hN : 1 ≤ N) :
    (∀ O : Fin N → Bool, (∃ i : Fin N, O i = true) →
        ∃ i : Fin N, O i = true ∧ (verifyTree i).depth ≤ 1 ∧ (verifyTree i).eval O = true) ∧
    (∀ q : ℕ, q < N → ∀ T : QueryTree N, T.depth ≤ q →
        ∃ O : Fin N → Bool, T.eval O ≠ orOracle O) := by
  constructor
  · intro O ⟨i, hi⟩
    exact ⟨i, hi, verifyTree_depth i, by rw [verifyTree_eval]; exact hi⟩
  · intro q hq T hT
    exact det_query_or_lower_bound N q hq T hT

end BookProof.Ultrafinitism.ChapterUltraQuerySeparation
