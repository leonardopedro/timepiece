import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Chapter HorizonPhaseDiagram — Horizon-Indexed Complexity Phase Diagram

This module is Workstream 1 of `PLAN_ULTRAFINITIST_PNP.md`.  It replaces the
continuum/uncomputability route of `PnpProof/` with a strictly finite,
constructive, horizon-indexed complexity theory over `ℕ` and `Bool`.

Everything here is computable over `ℕ`/`Bool`, with zero `ℝ`, zero
`MeasureTheory` and zero `sorry`.  On this Mathlib toolchain, `#print axioms`
reports no axioms at all for the core reduction results
`UltraCircuit.subst_eval`, `UltraCircuit.subst_size_le`,
`finite_circ_closed_under_reductions`, `finite_npc_lower_bound`, and the
`FiniteCircModel` wrappers.  The broader horizon results
`all_bool_in_circ_exp`, `finite_P_eq_NP_at_exp_budget`,
`exists_poly_exp_crossover`, `shannon_fraction_beyond_crossover`, and
`poly_exceeds_exp_below_ceiling` report at most `[propext, Quot.sound]`.
The auxiliary `Nat.card`-based `card_ultraComputableBySize_le` still reports
`Classical.choice` through `Fintype.card` on `Fin`/function types; the
choice-free counting used by `shannon_fraction_beyond_crossover` is
`ultraCount`.

## Main results

* `UltraGate`, `UltraCircuit`, `UltraCircuit.eval`, `UltraCircuit.size`,
  `ultraComputableBySize` — a pure-`ℕ`/`Bool` formula-circuit model.
* `all_bool_in_circ_exp` — every `n`-bit Boolean function has a circuit of size
  at most `8 * 2 ^ n` (Zone 1 finite lookup collapse).
* `inFiniteP`, `inFiniteNP`, `finite_P_eq_NP_at_exp_budget` — finite `P`/`NP`
  collapse at the exponential lookup budget `8 * 2 ^ n`.
* `exists_poly_exp_crossover` — an explicit computable threshold `n0(c, k)`
  beyond which `c * n ^ k + 1 ≤ 2 ^ n / (4 * n)`.
* `ultraCount`, `ultraCount_le` — constructive list-based cardinality of the
  functions computable by size `≤ s`, with the bound `(n + 6) ^ (2 * s + 1)`.
* `shannon_fraction_beyond_crossover` — beyond that threshold, at most a
  `2 ^ (-(2 ^ n / 4))` fraction of `n`-bit functions fit in size `c * n ^ k`
  (Zone 2 exponential separation window).
* `poly_exceeds_exp_below_ceiling` — for any fixed ceiling `M_max`, an explicit
  polynomial bound dominates `2 ^ n` on `1 ≤ n ≤ M_max` (Zone 3 reversal).
* `Reduction`, `Reduction.apply`, `finite_circ_closed_under_reductions`,
  `finite_npc_lower_bound` — a concrete, faithful finite circuit reduction model
  fixing Deviation 8 of `PnpProof/NPComplete.lean`.
-/

namespace BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram

open scoped BigOperators

/-! ## 1. Pure-`ℕ`/`Bool` circuits -/

/-- A finite Boolean formula circuit on `n` inputs.  Leaves are variables and
constants; internal nodes are binary `and`/`or` and unary `not`. -/
inductive UltraCircuit (n : ℕ) where
  | var (i : Fin n)
  | const (b : Bool)
  | and (a b : UltraCircuit n)
  | or (a b : UltraCircuit n)
  | not (a : UltraCircuit n)
  deriving DecidableEq

/-- Evaluation of a circuit on an `n`-bit input. -/
def UltraCircuit.eval {n : ℕ} : UltraCircuit n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .const b, _ => b
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x
  | .not a, x => !(a.eval x)

/-- Number of internal gates of a circuit. -/
def UltraCircuit.size {n : ℕ} : UltraCircuit n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .and a b => a.size + b.size + 1
  | .or a b => a.size + b.size + 1
  | .not a => a.size + 1

/-- A single gate in the formula-circuit model.  The circuit is a tree of
`UltraGate` nodes, so `UltraGate n` is an alias for `UltraCircuit n`. -/
abbrev UltraGate (n : ℕ) := UltraCircuit n

/-- The set of `n`-bit Boolean functions computable by a circuit of size `≤ s`.
Pointwise agreement is used deliberately so that membership proofs do not
require `funext` (and hence carry no `Quot.sound`). -/
def ultraComputableBySize (n s : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {f | ∃ C : UltraCircuit n, C.size ≤ s ∧ ∀ x, C.eval x = f x}

theorem ultraComputableBySize_mono (n : ℕ) {s t : ℕ} (h : s ≤ t) :
    ultraComputableBySize n s ⊆ ultraComputableBySize n t := by
  rintro f ⟨C, hC, hf⟩
  exact ⟨C, le_trans hC h, hf⟩

/-- Reindex a circuit on `n` inputs into `n + 1` inputs by shifting every
variable one step up. -/
def UltraCircuit.lift {n : ℕ} : UltraCircuit n → UltraCircuit (n + 1)
  | .var i => .var i.succ
  | .const b => .const b
  | .and a b => .and a.lift b.lift
  | .or a b => .or a.lift b.lift
  | .not a => .not a.lift

theorem UltraCircuit.lift_eval {n : ℕ} (C : UltraCircuit n) (x : Fin (n + 1) → Bool) :
    C.lift.eval x = C.eval (fun i => x i.succ) := by
  induction C with
  | var i => rfl
  | const b => rfl
  | and a b iha ihb => simp [UltraCircuit.lift, UltraCircuit.eval, iha, ihb]
  | or a b iha ihb => simp [UltraCircuit.lift, UltraCircuit.eval, iha, ihb]
  | not a ih => simp [UltraCircuit.lift, UltraCircuit.eval, ih]

theorem UltraCircuit.lift_size {n : ℕ} (C : UltraCircuit n) :
    C.lift.size = C.size := by
  induction C with
  | var i => rfl
  | const b => rfl
  | and a b iha ihb => simp [UltraCircuit.lift, UltraCircuit.size, iha, ihb]
  | or a b iha ihb => simp [UltraCircuit.lift, UltraCircuit.size, iha, ihb]
  | not a ih => simp [UltraCircuit.lift, UltraCircuit.size, ih]

/-- **Zone 1 finite collapse:** every `n`-bit Boolean function is computed by a
circuit of size at most `8 * 2 ^ n` (Shannon expansion). -/
theorem all_bool_in_circ_exp (n : ℕ) (f : (Fin n → Bool) → Bool) :
    f ∈ ultraComputableBySize n (8 * 2 ^ n) := by
  suffices h : ∃ C : UltraCircuit n, C.size + 4 ≤ 8 * 2 ^ n ∧ ∀ x, C.eval x = f x by
    obtain ⟨C, hC, hf⟩ := h
    exact ⟨C, by omega, hf⟩
  induction n with
  | zero =>
    refine ⟨.const (f Fin.elim0), ?_, ?_⟩
    · simp [UltraCircuit.size]
    · intro x
      have hx : x = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      subst hx
      rfl
  | succ n ih =>
    let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    obtain ⟨C0, hC0, hf0⟩ := ih f0
    obtain ⟨C1, hC1, hf1⟩ := ih f1
    let C : UltraCircuit (n + 1) :=
      .or (.and (.var 0) C1.lift) (.and (.not (.var 0)) C0.lift)
    refine ⟨C, ?_, ?_⟩
    · have hs : C.size = C1.size + C0.size + 4 := by
        simp [C, UltraCircuit.size, UltraCircuit.lift_size]
        ring
      rw [hs]
      have hpow : 8 * 2 ^ (n + 1) = 2 * (8 * 2 ^ n) := by ring
      omega
    · intro x
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      simp only [C, UltraCircuit.eval, UltraCircuit.lift_eval]
      rw [hx]
      cases h : x 0
      · simp [hf0, f0]
      · simp [hf1, f1]

/-- Finite polynomial-time class at input horizon `n` and budget `s`: functions
computable by an `UltraCircuit n` of size at most `s`. -/
def inFiniteP (n s : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  f ∈ ultraComputableBySize n s

/-- Finite nondeterministic class at input horizon `n` and budget `s`: a
function is accepted when some `UltraCircuit (n + w)` of size at most `s`
accepts it for a witness `Fin w → Bool`. -/
def inFiniteNP (n s : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (w : ℕ) (C : UltraCircuit (n + w)),
    C.size ≤ s ∧
    ∀ x : Fin n → Bool, f x = true ↔
      ∃ y : Fin w → Bool, C.eval (Fin.append x y) = true

/-- **Zone 1 finite collapse:** at the exponential lookup budget `8 * 2 ^ n`,
every `n`-bit function is in both `inFiniteP` and `inFiniteNP`. -/
theorem finite_P_eq_NP_at_exp_budget (n : ℕ) (f : (Fin n → Bool) → Bool) :
    inFiniteP n (8 * 2 ^ n) f ↔ inFiniteNP n (8 * 2 ^ n) f := by
  have hP : inFiniteP n (8 * 2 ^ n) f := all_bool_in_circ_exp n f
  constructor
  · intro _
    obtain ⟨C, hC, hf⟩ := hP
    refine ⟨0, C, hC, fun x => ?_⟩
    have happ : Fin.append x Fin.elim0 = x := by
      rw [Fin.append_elim0]
      rfl
    constructor
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      rw [happ, hf x]
      exact hx
    · rintro ⟨y, hy⟩
      have hy' : y = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      rw [hy', happ] at hy
      rw [← hf x]
      exact hy
  · intro _
    exact hP

/-! ## 2. Counting circuits and the Shannon fraction -/

/-- Alphabet of circuit symbols on `n` inputs. -/
inductive Sym (n : ℕ) where
  | var (i : Fin n)
  | const (b : Bool)
  | and
  | or
  | not
  deriving DecidableEq, Fintype

/-- Explicit equivalence `Sym n ≃ (Fin n ⊕ Bool) ⊕ Fin 3`, used for counting. -/
def symEquiv (n : ℕ) : Sym n ≃ (Fin n ⊕ Bool) ⊕ Fin 3 where
  toFun
    | .var i => .inl (.inl i)
    | .const b => .inl (.inr b)
    | .and => .inr 0
    | .or => .inr 1
    | .not => .inr 2
  invFun
    | .inl (.inl i) => .var i
    | .inl (.inr b) => .const b
    | .inr 0 => .and
    | .inr 1 => .or
    | .inr 2 => .not
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro x
    rcases x with (i | b) | j
    · rfl
    · rfl
    · fin_cases j <;> rfl

/-- Prefix encoding of a circuit as a list of symbols. -/
def encode {n : ℕ} : UltraCircuit n → List (Sym n)
  | .var i => [.var i]
  | .const b => [.const b]
  | .not a => .not :: encode a
  | .and a b => .and :: (encode a ++ encode b)
  | .or a b => .or :: (encode a ++ encode b)

theorem encode_length_le {n : ℕ} (C : UltraCircuit n) :
    (encode C).length ≤ 2 * C.size + 1 := by
  induction C with
  | var i => rfl
  | const b => rfl
  | not a ih =>
    have h1 : (encode (.not a)).length = (encode a).length + 1 := by simp [encode]
    rw [h1]
    show (encode a).length + 1 ≤ 2 * (a.size + 1) + 1
    omega
  | and a b iha ihb =>
    have h1 : (encode (.and a b)).length = (encode a).length + (encode b).length + 1 := by
      simp [encode, List.length_append]
    rw [h1]
    show (encode a).length + (encode b).length + 1 ≤ 2 * (a.size + b.size + 1) + 1
    omega
  | or a b iha ihb =>
    have h1 : (encode (.or a b)).length = (encode a).length + (encode b).length + 1 := by
      simp [encode, List.length_append]
    rw [h1]
    show (encode a).length + (encode b).length + 1 ≤ 2 * (a.size + b.size + 1) + 1
    omega

/-- Prefix decoder with an explicit fuel bound. -/
def parseFuel {n : ℕ} : ℕ → List (Sym n) → Option (UltraCircuit n × List (Sym n))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, .var i :: rest => some (.var i, rest)
  | _ + 1, .const b :: rest => some (.const b, rest)
  | f + 1, .not :: rest =>
      match parseFuel f rest with
      | some (a, r) => some (.not a, r)
      | none => none
  | f + 1, .and :: rest =>
      match parseFuel f rest with
      | some (a, r1) =>
          match parseFuel f r1 with
          | some (b, r2) => some (.and a b, r2)
          | none => none
      | none => none
  | f + 1, .or :: rest =>
      match parseFuel f rest with
      | some (a, r1) =>
          match parseFuel f r1 with
          | some (b, r2) => some (.or a b, r2)
          | none => none
      | none => none

theorem parseFuel_mono {n : ℕ} :
    ∀ (f : ℕ) (l : List (Sym n)) (p : UltraCircuit n × List (Sym n)),
      parseFuel f l = some p → ∀ g : ℕ, parseFuel (f + g) l = some p := by
  intro f
  induction f with
  | zero => intro l p h; simp [parseFuel] at h
  | succ f ih =>
    intro l p h g
    have hfg : f + 1 + g = (f + g) + 1 := by omega
    cases l with
    | nil => simp [parseFuel] at h
    | cons s rest =>
      cases s with
      | var i =>
        simp [parseFuel] at h
        subst h
        rw [hfg]; simp [parseFuel]
      | const b =>
        simp [parseFuel] at h
        subst h
        rw [hfg]; simp [parseFuel]
      | not =>
        simp only [parseFuel] at h
        cases hf : parseFuel f rest with
        | none => simp [hf] at h
        | some q =>
          rw [hf] at h
          simp only at h
          rcases q with ⟨a, r⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h1 := ih rest (a, r) hf g
          rw [hfg]
          simp only [parseFuel]
          rw [h1]
      | and =>
        simp only [parseFuel] at h
        cases hf : parseFuel f rest with
        | none => simp [hf] at h
        | some q =>
          rw [hf] at h
          simp only at h
          rcases q with ⟨a, r1⟩
          cases hf2 : parseFuel f r1 with
          | none => simp [hf2] at h
          | some q2 =>
            rw [hf2] at h
            simp only at h
            rcases q2 with ⟨b, r2⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have h1 := ih rest (a, r1) hf g
            have h2 := ih r1 (b, r2) hf2 g
            rw [hfg]
            simp only [parseFuel]
            rw [h1]
            dsimp only
            rw [h2]
      | or =>
        simp only [parseFuel] at h
        cases hf : parseFuel f rest with
        | none => simp [hf] at h
        | some q =>
          rw [hf] at h
          simp only at h
          rcases q with ⟨a, r1⟩
          cases hf2 : parseFuel f r1 with
          | none => simp [hf2] at h
          | some q2 =>
            rw [hf2] at h
            simp only at h
            rcases q2 with ⟨b, r2⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have h1 := ih rest (a, r1) hf g
            have h2 := ih r1 (b, r2) hf2 g
            rw [hfg]
            simp only [parseFuel]
            rw [h1]
            dsimp only
            rw [h2]

theorem parseFuel_encode_append {n : ℕ} (C : UltraCircuit n) (rest : List (Sym n)) :
    parseFuel (encode C).length (encode C ++ rest) = some (C, rest) := by
  induction C generalizing rest with
  | var i => simp [encode, parseFuel]
  | const b => simp [encode, parseFuel]
  | not a ih =>
    have hlen : (encode (.not a)).length = (encode a).length + 1 := by
      simp [encode]
    rw [hlen]
    simp only [encode, List.cons_append]
    show parseFuel ((encode a).length + 1) (Sym.not :: (encode a ++ rest)) =
      some (.not a, rest)
    simp only [parseFuel]
    rw [ih rest]
  | and a b iha ihb =>
    have hlen : (encode (.and a b)).length = (encode a).length + (encode b).length + 1 := by
      simp [encode, List.length_append]
    rw [hlen]
    simp only [encode, List.cons_append, List.append_assoc]
    show parseFuel ((encode a).length + (encode b).length + 1)
      (Sym.and :: (encode a ++ (encode b ++ rest))) = some (.and a b, rest)
    simp only [parseFuel]
    have h1 := iha (encode b ++ rest)
    have h1' := parseFuel_mono (encode a).length (encode a ++ (encode b ++ rest))
      (a, encode b ++ rest) h1 (encode b).length
    rw [h1']
    dsimp only
    have h2 := ihb rest
    have h2' : parseFuel ((encode a).length + (encode b).length) (encode b ++ rest) =
        some (b, rest) := by
      have h := parseFuel_mono (encode b).length (encode b ++ rest) (b, rest) h2 (encode a).length
      rwa [Nat.add_comm] at h
    rw [h2']
  | or a b iha ihb =>
    have hlen : (encode (.or a b)).length = (encode a).length + (encode b).length + 1 := by
      simp [encode, List.length_append]
    rw [hlen]
    simp only [encode, List.cons_append, List.append_assoc]
    show parseFuel ((encode a).length + (encode b).length + 1)
      (Sym.or :: (encode a ++ (encode b ++ rest))) = some (.or a b, rest)
    simp only [parseFuel]
    have h1 := iha (encode b ++ rest)
    have h1' := parseFuel_mono (encode a).length (encode a ++ (encode b ++ rest))
      (a, encode b ++ rest) h1 (encode b).length
    rw [h1']
    dsimp only
    have h2 := ihb rest
    have h2' : parseFuel ((encode a).length + (encode b).length) (encode b ++ rest) =
        some (b, rest) := by
      have h := parseFuel_mono (encode b).length (encode b ++ rest) (b, rest) h2 (encode a).length
      rwa [Nat.add_comm] at h
    rw [h2']

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro C D h
  have hC := parseFuel_encode_append C []
  have hD := parseFuel_encode_append D []
  rw [List.append_nil] at hC hD
  rw [h] at hC
  rw [hD] at hC
  exact (congrArg Prod.fst (Option.some.inj hC)).symm

/-- Pad the prefix encoding of a circuit of size `≤ s` into a fixed-length
vector of `2 * s + 1` optional symbols. -/
def encodePad {n s : ℕ} (C : UltraCircuit n) : Fin (2 * s + 1) → Option (Sym n) :=
  fun i => (encode C)[i.val]?

theorem encodePad_injective {n s : ℕ} :
    Function.Injective
      (fun C : {C : UltraCircuit n // C.size ≤ s} => @encodePad n s C.1) := by
  intro C D h
  apply Subtype.ext
  apply encode_injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * s + 1
  · have := congrFun h ⟨i, hi⟩
    simpa [encodePad] using this
  · have hC : (encode C.1).length ≤ 2 * s + 1 := by
      have h1 := encode_length_le C.1
      have h2 := C.2
      omega
    have hD : (encode D.1).length ≤ 2 * s + 1 := by
      have h1 := encode_length_le D.1
      have h2 := D.2
      omega
    have h1 : (encode C.1)[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : (encode D.1)[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2]

theorem card_sym (n : ℕ) : Fintype.card (Sym n) = n + 5 := by
  rw [Fintype.card_congr (symEquiv n)]
  simp [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

/-- Number of circuits of size `≤ s` on `n` inputs is at most `(n + 6) ^ (2 * s + 1)`. -/
theorem card_bounded_circuits_le (n s : ℕ) :
    Nat.card {C : UltraCircuit n // C.size ≤ s} ≤ (n + 6) ^ (2 * s + 1) := by
  haveI : Fintype {C : UltraCircuit n // C.size ≤ s} :=
    Fintype.ofInjective
      (fun C : {C : UltraCircuit n // C.size ≤ s} => @encodePad n s C.1)
      encodePad_injective
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {C : UltraCircuit n // C.size ≤ s} ≤
      Fintype.card (Fin (2 * s + 1) → Option (Sym n)) :=
    Fintype.card_le_of_injective _ encodePad_injective
  refine le_trans hcard ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  have hopt : Fintype.card (Option (Sym n)) = n + 6 := by
    rw [Fintype.card_option, card_sym]
  rw [hopt]

/-- The number of `n`-bit functions computable by size `≤ s` is at most
`(n + 6) ^ (2 * s + 1)`. -/
theorem card_ultraComputableBySize_le (n s : ℕ) :
    Nat.card (ultraComputableBySize n s) ≤ (n + 6) ^ (2 * s + 1) := by
  haveI : Fintype {C : UltraCircuit n // C.size ≤ s} :=
    Fintype.ofInjective
      (fun C : {C : UltraCircuit n // C.size ≤ s} => @encodePad n s C.1)
      encodePad_injective
  have hsurj : Function.Surjective
      (fun C : {C : UltraCircuit n // C.size ≤ s} =>
        (⟨C.1.eval, C.1, C.2, fun x => rfl⟩ : ultraComputableBySize n s)) := by
    rintro ⟨f, C, hC, hf⟩
    refine ⟨⟨C, hC⟩, ?_⟩
    exact Subtype.ext (funext fun x => hf x)
  have h1 : Nat.card (ultraComputableBySize n s) ≤
      Nat.card {C : UltraCircuit n // C.size ≤ s} :=
    Nat.card_le_card_of_surjective _ hsurj
  exact le_trans h1 (card_bounded_circuits_le n s)

/-! ## 2b. Constructive list-based counting (choice-free) -/

/-- Enumerate `Fin N` as a list. -/
def allFinList : (N : ℕ) → List (Fin N)
  | 0 => []
  | N + 1 => ⟨0, Nat.succ_pos N⟩ :: (allFinList N).map Fin.succ

theorem allFinList_length : ∀ N : ℕ, (allFinList N).length = N
  | 0 => rfl
  | N + 1 => by
      rw [allFinList, List.length_cons, List.length_map, allFinList_length N]

theorem mem_allFinList : ∀ {N : ℕ} (i : Fin N), i ∈ allFinList N
  | 0, i => Fin.elim0 i
  | N + 1, i => by
      refine Fin.cases ?_ ?_ i
      · rw [allFinList]
        exact List.mem_cons_self
      · intro j
        rw [allFinList, List.mem_cons]
        right
        rw [List.mem_map]
        exact ⟨j, mem_allFinList j, rfl⟩

/-- Enumerate the circuit alphabet `Sym n` as a list of length `n + 5`. -/
def allSymList (n : ℕ) : List (Sym n) :=
  (allFinList n).map Sym.var ++
    [Sym.const false, Sym.const true, Sym.and, Sym.or, Sym.not]

theorem allSymList_length (n : ℕ) : (allSymList n).length = n + 5 := by
  rw [allSymList, List.length_append, List.length_map, allFinList_length]
  rfl

theorem mem_allSymList : ∀ {n : ℕ} (s : Sym n), s ∈ allSymList n
  | n, .var i => by
      rw [allSymList]
      apply List.mem_append_left
      rw [List.mem_map]
      exact ⟨i, mem_allFinList i, rfl⟩
  | n, .const false => by
      rw [allSymList]
      apply List.mem_append_right
      exact List.mem_cons_self
  | n, .const true => by
      rw [allSymList]
      apply List.mem_append_right
      exact List.mem_cons_of_mem _ List.mem_cons_self
  | n, .and => by
      rw [allSymList]
      apply List.mem_append_right
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | n, .or => by
      rw [allSymList]
      apply List.mem_append_right
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
  | n, .not => by
      rw [allSymList]
      apply List.mem_append_right
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Enumerate `Option (Sym n)` as a list of length `n + 6`. -/
def allOptionsList (n : ℕ) : List (Option (Sym n)) :=
  none :: (allSymList n).map some

theorem allOptionsList_length (n : ℕ) : (allOptionsList n).length = n + 6 := by
  rw [allOptionsList, List.length_cons, List.length_map, allSymList_length]

theorem mem_allOptionsList : ∀ {n : ℕ} (o : Option (Sym n)), o ∈ allOptionsList n
  | n, none => by
      rw [allOptionsList]
      exact List.mem_cons_self
  | n, some s => by
      rw [allOptionsList, List.mem_cons]
      right
      rw [List.mem_map]
      exact ⟨s, mem_allSymList s, rfl⟩

/-- Enumerate all lists of `k` optional symbols. -/
def allPadLists (n : ℕ) : (k : ℕ) → List (List (Option (Sym n)))
  | 0 => [[]]
  | k + 1 =>
      (allOptionsList n).flatMap
        (fun o => (allPadLists n k).map (fun tail => o :: tail))

theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => rw [List.flatMap_nil, List.length_nil, List.length_nil, Nat.zero_mul]
  | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, hf a, ih, List.length_cons]
      ring

theorem allPadLists_length (n : ℕ) : ∀ k : ℕ, (allPadLists n k).length = (n + 6) ^ k
  | 0 => rfl
  | k + 1 => by
      rw [allPadLists]
      have hf : ∀ o : Option (Sym n),
          ((allPadLists n k).map (fun tail => o :: tail)).length =
            (allPadLists n k).length := by
        intro o
        rw [List.length_map]
      rw [length_flatMap_const (allOptionsList n)
        (fun o => (allPadLists n k).map (fun tail => o :: tail))
        ((allPadLists n k).length) hf]
      rw [allOptionsList_length, allPadLists_length n k, pow_succ]
      ring

theorem mem_allPadLists_of_length {n : ℕ} :
    ∀ {k : ℕ} {l : List (Option (Sym n))}, l.length = k → l ∈ allPadLists n k
  | 0, l, hl => by
      have hnil : l = [] := List.length_eq_zero_iff.mp hl
      subst hnil
      rw [allPadLists]
      exact List.mem_cons_self
  | k + 1, l, hl => by
      cases l with
      | nil =>
          exfalso
          rw [List.length_nil] at hl
          omega
      | cons o tail =>
          have htail : tail.length = k := by
            rw [List.length_cons] at hl
            omega
          have ho : o ∈ allOptionsList n := mem_allOptionsList o
          have ht : tail ∈ allPadLists n k := mem_allPadLists_of_length htail
          rw [allPadLists, List.mem_flatMap]
          refine ⟨o, ho, ?_⟩
          rw [List.mem_map]
          exact ⟨tail, ht, rfl⟩

/-- Pad the encoding of `C` to a list of length `2 * s + 1` of optional symbols. -/
def encodePadList {n : ℕ} (s : ℕ) (C : UltraCircuit n) : List (Option (Sym n)) :=
  (encode C).map some ++
    List.replicate (2 * s + 1 - (encode C).length) none

theorem encodePadList_length {n s : ℕ} (C : UltraCircuit n) (hC : C.size ≤ s) :
    (encodePadList s C).length = 2 * s + 1 := by
  rw [encodePadList, List.length_append, List.length_map, List.length_replicate]
  have h := encode_length_le C
  omega

def stripOptions {n : ℕ} (l : List (Option (Sym n))) : List (Sym n) :=
  l.filterMap (fun o => o)

theorem stripOptions_encodePadList {n s : ℕ} (C : UltraCircuit n) :
    stripOptions (encodePadList s C) = encode C := by
  have h1 : List.filterMap (fun o : Option (Sym n) => o) ((encode C).map some) =
      encode C := by
    rw [List.filterMap_map]
    change List.filterMap some (encode C) = encode C
    exact List.filterMap_some
  have h2 : List.filterMap (fun o : Option (Sym n) => o)
      (List.replicate (2 * s + 1 - (encode C).length) none) = [] := by
    rw [List.filterMap_replicate]
  rw [encodePadList, stripOptions, List.filterMap_append, h1, h2, List.append_nil]

/-- Decode a padded symbol list and evaluate the circuit if it has size `≤ s`;
otherwise return the constant-false function. -/
def decodePadEval (n s : ℕ) (l : List (Option (Sym n))) : (Fin n → Bool) → Bool :=
  match parseFuel (2 * s + 1) (stripOptions l) with
  | some (C, _) => if C.size ≤ s then C.eval else fun _ => false
  | none => fun _ => false

theorem decodePadEval_mem (n s : ℕ) (l : List (Option (Sym n))) :
    decodePadEval n s l ∈ ultraComputableBySize n s := by
  unfold decodePadEval
  split
  · rename_i C rest hparse
    split
    · rename_i hsize
      exact ⟨C, hsize, fun x => rfl⟩
    · exact ⟨.const false, by change 0 ≤ s; exact Nat.zero_le s, fun x => rfl⟩
  · exact ⟨.const false, by change 0 ≤ s; exact Nat.zero_le s, fun x => rfl⟩

theorem decodePadEval_encodePadList {n s : ℕ} (C : UltraCircuit n) (hC : C.size ≤ s) :
    decodePadEval n s (encodePadList s C) = C.eval := by
  unfold decodePadEval
  rw [stripOptions_encodePadList]
  have h0 : parseFuel (encode C).length (encode C) = some (C, []) := by
    have h := parseFuel_encode_append C []
    rwa [List.append_nil] at h
  have hlen : (encode C).length ≤ 2 * s + 1 := by
    have h := encode_length_le C
    omega
  have hmono := parseFuel_mono (encode C).length (encode C) (C, []) h0
    (2 * s + 1 - (encode C).length)
  have hfuel : (encode C).length + (2 * s + 1 - (encode C).length) = 2 * s + 1 := by omega
  rw [hfuel] at hmono
  rw [hmono]
  dsimp only
  rw [if_pos hC]

/-- Enumerate all Boolean inputs on `n` bits. -/
def allInputs : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allInputs n).map (fun f => fun i => Fin.cases false (fun j => f j) i) ++
      (allInputs n).map (fun f => fun i => Fin.cases true (fun j => f j) i)

theorem allInputs_length : ∀ n : ℕ, (allInputs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [allInputs, List.length_append, List.length_map, List.length_map,
        allInputs_length n, pow_succ]
      ring

theorem mem_allInputs : ∀ {n : ℕ} (x : Fin n → Bool), x ∈ allInputs n
  | 0, x => by
      rw [allInputs]
      have hx : x = (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [hx]
      exact List.mem_cons_self
  | n + 1, x => by
      let y : Fin n → Bool := fun j => x j.succ
      have hy : y ∈ allInputs n := mem_allInputs y
      cases hhead : x 0 with
      | false =>
          have hx : x = (fun i => Fin.cases false (fun j => y j) i) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [Fin.cases_zero]
              exact hhead
            · intro j
              rw [Fin.cases_succ]
          rw [allInputs, hx]
          apply List.mem_append_left
          rw [List.mem_map]
          exact ⟨y, hy, rfl⟩
      | true =>
          have hx : x = (fun i => Fin.cases true (fun j => y j) i) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [Fin.cases_zero]
              exact hhead
            · intro j
              rw [Fin.cases_succ]
          rw [allInputs, hx]
          apply List.mem_append_right
          rw [List.mem_map]
          exact ⟨y, hy, rfl⟩

/-- Computable equality of Boolean functions on `n` bits. -/
def eqFun (n : ℕ) (f g : (Fin n → Bool) → Bool) : Bool :=
  (allInputs n).all (fun x => f x == g x)

theorem eqFun_eq_true_iff (n : ℕ) (f g : (Fin n → Bool) → Bool) :
    eqFun n f g = true ↔ f = g := by
  unfold eqFun
  rw [List.all_eq_true]
  constructor
  · intro h
    funext x
    exact beq_iff_eq.mp (h x (mem_allInputs x))
  · intro h x _
    rw [h]
    exact beq_iff_eq.mpr rfl

theorem eqFun_eq_of_eq_true {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (h : eqFun n f g = true) : f = g :=
  (eqFun_eq_true_iff n f g).mp h

/-- Remove duplicates using a Boolean equality test, keeping the rightmost copy. -/
def dedupBy {α : Type*} (eq : α → α → Bool) (l : List α) : List α :=
  l.foldr (fun a acc => if acc.any (fun b => eq a b) then acc else a :: acc) []

theorem dedupBy_cons {α : Type*} (eq : α → α → Bool) (a : α) (l : List α) :
    dedupBy eq (a :: l) =
      if (dedupBy eq l).any (fun b => eq a b) then dedupBy eq l
      else a :: dedupBy eq l := by
  rw [dedupBy, List.foldr_cons, dedupBy]

theorem length_dedupBy_le {α : Type*} (eq : α → α → Bool) :
    ∀ l : List α, (dedupBy eq l).length ≤ l.length
  | [] => by rw [dedupBy, List.foldr_nil]
  | a :: l => by
      rw [dedupBy_cons, List.length_cons]
      split_ifs with h
      · have ih := length_dedupBy_le eq l
        omega
      · have ih := length_dedupBy_le eq l
        rw [List.length_cons]
        omega

theorem mem_of_mem_dedupBy {α : Type*} (eq : α → α → Bool) :
    ∀ {a : α} {l : List α}, a ∈ dedupBy eq l → a ∈ l
  | a, [], h => by
      rw [dedupBy, List.foldr_nil] at h
      cases h
  | a, b :: l, h => by
      rw [dedupBy_cons] at h
      split_ifs at h with hany
      · exact List.mem_cons_of_mem b (mem_of_mem_dedupBy eq h)
      · rw [List.mem_cons] at h
        rcases h with h | h
        · rw [h]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (mem_of_mem_dedupBy eq h)

theorem mem_dedupBy_of_mem {α : Type*} (eq : α → α → Bool)
    (heq : ∀ a b, eq a b = true → a = b) :
    ∀ {a : α} {l : List α}, a ∈ l → a ∈ dedupBy eq l
  | a, [], h => by cases h
  | a, b :: l, h => by
      rw [List.mem_cons] at h
      rw [dedupBy_cons]
      split_ifs with hany
      · rcases h with h | h
        · rw [List.any_eq_true] at hany
          obtain ⟨c, hc, hbc⟩ := hany
          have hbc' : b = c := heq b c hbc
          have hac : a = c := h.trans hbc'
          rw [hac]
          exact hc
        · exact mem_dedupBy_of_mem eq heq h
      · rw [List.mem_cons]
        rcases h with h | h
        · left; exact h
        · right; exact mem_dedupBy_of_mem eq heq h

/-- The list of functions computed by circuits of size `≤ s`, with duplicates
removed. -/
def ultraFunctions (n s : ℕ) : List ((Fin n → Bool) → Bool) :=
  dedupBy (eqFun n) ((allPadLists n (2 * s + 1)).map (decodePadEval n s))

/-- Constructive cardinality of `ultraComputableBySize n s`: the length of the
list of its distinct functions. -/
def ultraCount (n s : ℕ) : ℕ := (ultraFunctions n s).length

theorem ultraCount_le (n s : ℕ) : ultraCount n s ≤ (n + 6) ^ (2 * s + 1) := by
  unfold ultraCount ultraFunctions
  have h1 : (dedupBy (eqFun n)
      ((allPadLists n (2 * s + 1)).map (decodePadEval n s))).length ≤
      ((allPadLists n (2 * s + 1)).map (decodePadEval n s)).length :=
    length_dedupBy_le _ _
  rw [List.length_map, allPadLists_length] at h1
  exact h1

theorem mem_ultraFunctions_iff (n s : ℕ) (f : (Fin n → Bool) → Bool) :
    f ∈ ultraFunctions n s ↔ f ∈ ultraComputableBySize n s := by
  constructor
  · intro hf
    have hmem : f ∈ (allPadLists n (2 * s + 1)).map (decodePadEval n s) :=
      mem_of_mem_dedupBy (eqFun n) hf
    rw [List.mem_map] at hmem
    obtain ⟨l, _, rfl⟩ := hmem
    exact decodePadEval_mem n s l
  · rintro ⟨C, hC, hf⟩
    have hfeq : f = C.eval := funext fun x => (hf x).symm
    rw [hfeq]
    have hlen : (encodePadList s C).length = 2 * s + 1 := encodePadList_length C hC
    have hmem : encodePadList s C ∈ allPadLists n (2 * s + 1) :=
      mem_allPadLists_of_length hlen
    have hmap : C.eval ∈ (allPadLists n (2 * s + 1)).map (decodePadEval n s) := by
      rw [List.mem_map]
      refine ⟨encodePadList s C, hmem, ?_⟩
      exact decodePadEval_encodePadList C hC
    exact mem_dedupBy_of_mem (eqFun n) (fun _ _ h => eqFun_eq_of_eq_true h) hmap

/-! ## 3. Explicit polynomial-vs.-exponential crossover -/

theorem le_max_left_clean (a b : ℕ) : a ≤ max a b := by omega

theorem le_max_right_clean (a b : ℕ) : b ≤ max a b := by omega

/-- Explicit threshold sequence: `powThreshold k` is a computable horizon beyond
which `n ^ k` is dominated by `2 ^ n`. -/
def powThreshold : ℕ → ℕ
  | 0 => 1
  | k + 1 => max 256 (max (16 * (k + 1)) (2 * powThreshold k))

theorem sixteen_mul_add_fifteen_le_two_pow :
    ∀ m : ℕ, 16 ≤ m → 16 * m + 15 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 16 * (m + 1) + 15 ≤ 2 * (16 * m + 15) := by omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

theorem le_two_pow_sixteenth (n : ℕ) (hn : 256 ≤ n) : n ≤ 2 ^ (n / 16) := by
  have hm : 16 ≤ n / 16 := by omega
  have h1 : 16 * (n / 16) + 15 ≤ 2 ^ (n / 16) :=
    sixteen_mul_add_fifteen_le_two_pow (n / 16) hm
  have h2 : n ≤ 16 * (n / 16) + 15 := by omega
  omega

/-- **Sharp polynomial bound:** for `n ≥ powThreshold k` and `k ≥ 1`,
`n ^ k ≤ 2 ^ (3 * n / 4 - 1)`. -/
theorem pow_le_two_pow_three_quarter :
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      powThreshold k ≤ n → n ^ k ≤ 2 ^ (3 * n / 4 - 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ n hn
    rcases k with _ | k
    · have hn256 : 256 ≤ n := le_trans (le_max_left_clean _ _) hn
      have hle : n ≤ 2 ^ (n / 16) := le_two_pow_sixteenth n hn256
      have hexp : n / 16 ≤ 3 * n / 4 - 1 := by omega
      calc n ^ 1 = n := pow_one n
        _ ≤ 2 ^ (n / 16) := hle
        _ ≤ 2 ^ (3 * n / 4 - 1) := Nat.pow_le_pow_right (by decide) hexp
    · have hn256 : 256 ≤ n := le_trans (le_max_left_clean _ _) hn
      have hn16 : 16 * (k + 1 + 1) ≤ n :=
        le_trans (le_trans (le_max_left_clean _ _) (le_max_right_clean _ _)) hn
      have hn2 : 2 * powThreshold (k + 1) ≤ n :=
        le_trans (le_trans (le_max_right_clean _ _) (le_max_right_clean _ _)) hn
      let m := (n + 1) / 2
      have hm : powThreshold (k + 1) ≤ m := by omega
      have ihm : m ^ (k + 1) ≤ 2 ^ (3 * m / 4 - 1) := ih (by omega) m hm
      have hn_le : n ≤ 2 * m := by omega
      have hk_le : k + 1 ≤ n / 16 := by omega
      have h2k : 2 ^ (k + 1) ≤ 2 ^ (n / 16) :=
        Nat.pow_le_pow_right (by decide) hk_le
      have hnpow : n ≤ 2 ^ (n / 16) := le_two_pow_sixteenth n hn256
      have hprod : n * 2 ^ (k + 1) ≤ 2 ^ (n / 8) := by
        calc n * 2 ^ (k + 1) ≤ 2 ^ (n / 16) * 2 ^ (n / 16) :=
              Nat.mul_le_mul hnpow h2k
          _ = 2 ^ (n / 16 + n / 16) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ (n / 8) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : n ^ (k + 2) = n * n ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
      have hn_pow_le : n ^ (k + 1) ≤ (2 * m) ^ (k + 1) :=
        Nat.pow_le_pow_left hn_le _
      have hmul : (2 * m) ^ (k + 1) = 2 ^ (k + 1) * m ^ (k + 1) := by rw [mul_pow]
      have hbound : n ^ (k + 2) ≤ 2 ^ (n / 8) * 2 ^ (3 * m / 4 - 1) := by
        calc n ^ (k + 2) = n * n ^ (k + 1) := hpow
          _ ≤ n * (2 ^ (k + 1) * m ^ (k + 1)) := by
              rw [← hmul]; exact Nat.mul_le_mul_left n hn_pow_le
          _ = (n * 2 ^ (k + 1)) * m ^ (k + 1) := by ring
          _ ≤ 2 ^ (n / 8) * 2 ^ (3 * m / 4 - 1) :=
              Nat.mul_le_mul hprod ihm
      have hexp : n / 8 + (3 * m / 4 - 1) ≤ 3 * n / 4 - 1 := by omega
      calc n ^ (k + 2) ≤ 2 ^ (n / 8) * 2 ^ (3 * m / 4 - 1) := hbound
        _ = 2 ^ (n / 8 + (3 * m / 4 - 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (3 * n / 4 - 1) := Nat.pow_le_pow_right (by decide) hexp

theorem four_mul_le_two_pow_pred : ∀ n : ℕ, 8 ≤ n → 4 * n ≤ 2 ^ (n - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : 4 * (n + 1) ≤ 2 * (4 * n) := by omega
    have hpow : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; ring
    omega

/-- **Explicit computable crossover:** for every `(c, k)` there is a computable
threshold `n0(c, k)` such that for all `n ≥ n0(c, k)`,
`c * n ^ k + 1 ≤ 2 ^ n / (4 * n)`. -/
theorem exists_poly_exp_crossover (c k : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, c * n ^ k + 1 ≤ 2 ^ n / (4 * n) := by
  refine ⟨max (powThreshold (k + 1)) (max (4 * c) 8), fun n hn => ?_⟩
  have h1 : powThreshold (k + 1) ≤ n := le_trans (le_max_left_clean _ _) hn
  have h2 : 4 * c ≤ n := le_trans (le_trans (le_max_left_clean _ _) (le_max_right_clean _ _)) hn
  have h3 : 8 ≤ n := le_trans (le_trans (le_max_right_clean _ _) (le_max_right_clean _ _)) hn
  have hn256 : 256 ≤ n := le_trans (le_max_left_clean _ _) h1
  have hpow : n ^ (k + 1) ≤ 2 ^ (3 * n / 4 - 1) :=
    pow_le_two_pow_three_quarter (k + 1) (by omega) n h1
  have hnpow : n ≤ 2 ^ (n / 16) := le_two_pow_sixteenth n hn256
  have h4c : 4 * c ≤ 2 ^ (n / 16) := le_trans h2 hnpow
  have hprod : 4 * c * n ^ (k + 1) ≤ 2 ^ (n - 1) := by
    calc 4 * c * n ^ (k + 1) ≤ 2 ^ (n / 16) * 2 ^ (3 * n / 4 - 1) :=
          Nat.mul_le_mul h4c hpow
      _ = 2 ^ (n / 16 + (3 * n / 4 - 1)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4n : 4 * n ≤ 2 ^ (n - 1) := four_mul_le_two_pow_pred n h3
  have hsum : 4 * c * n ^ (k + 1) + 4 * n ≤ 2 ^ n := by
    have hsplit : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := by
        rw [show (n - 1) + 1 = n by omega]
      rw [h1, pow_succ]; ring
    omega
  have hmul : (c * n ^ k + 1) * (4 * n) = 4 * c * n ^ (k + 1) + 4 * n := by
    rw [pow_succ]; ring
  rw [← hmul] at hsum
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hsum

theorem add_six_le_two_pow : ∀ n : ℕ, 4 ≤ n → n + 6 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : n + 1 + 6 ≤ 2 * (n + 6) := by omega
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- **Zone 2 Shannon fraction beyond the crossover:** for `n ≥ n0(c, k)`, the
number of `n`-bit functions computable by size `c * n ^ k`, times `2 ^ (2 ^ n / 4)`,
is at most `2 ^ (2 ^ n)` (the total number of `n`-bit functions). -/
theorem shannon_fraction_beyond_crossover (c k : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0,
      ultraCount n (c * n ^ k) * 2 ^ (2 ^ n / 4) ≤ 2 ^ (2 ^ n) := by
  obtain ⟨n0, hn0⟩ := exists_poly_exp_crossover c k
  refine ⟨max n0 8, fun n hn => ?_⟩
  have hcross : c * n ^ k + 1 ≤ 2 ^ n / (4 * n) :=
    hn0 n (le_trans (le_max_left_clean _ _) hn)
  have hn8 : 8 ≤ n := le_trans (le_max_right_clean _ _) hn
  have hcard := ultraCount_le n (c * n ^ k)
  have hbase : n + 6 ≤ 2 ^ n := add_six_le_two_pow n (by omega)
  have h4 : (c * n ^ k + 1) * (4 * n) ≤ 2 ^ n :=
    (Nat.le_div_iff_mul_le (by omega)).mp hcross
  have hpow_le : (n + 6) ^ (2 * (c * n ^ k) + 1) ≤ 2 ^ (2 ^ n / 2) := by
    calc (n + 6) ^ (2 * (c * n ^ k) + 1) ≤ (2 ^ n) ^ (2 * (c * n ^ k) + 1) :=
          Nat.pow_le_pow_left hbase _
      _ = 2 ^ (n * (2 * (c * n ^ k) + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ n / 2) := by
          apply Nat.pow_le_pow_right (by decide)
          have h2 : n * (2 * (c * n ^ k) + 1) * 2 ≤ 2 ^ n := by
            have hle : n * (2 * (c * n ^ k) + 1) * 2 ≤ 4 * n * (c * n ^ k + 1) := by
              have h1 : n * (2 * (c * n ^ k) + 1) * 2 =
                  4 * n * (c * n ^ k) + 2 * n := by ring
              have h2' : 4 * n * (c * n ^ k + 1) =
                  4 * n * (c * n ^ k) + 4 * n := by ring
              rw [h1, h2']
              omega
            have hcomm : 4 * n * (c * n ^ k + 1) = (c * n ^ k + 1) * (4 * n) := by ring
            omega
          exact (Nat.le_div_iff_mul_le (by decide)).mpr h2
  calc ultraCount n (c * n ^ k) * 2 ^ (2 ^ n / 4)
      ≤ (n + 6) ^ (2 * (c * n ^ k) + 1) * 2 ^ (2 ^ n / 4) :=
        Nat.mul_le_mul_right _ hcard
    _ ≤ 2 ^ (2 ^ n / 2) * 2 ^ (2 ^ n / 4) := Nat.mul_le_mul_right _ hpow_le
    _ = 2 ^ (2 ^ n / 2 + 2 ^ n / 4) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (by omega)

/-! ## 4. Zone 3 reversal and the concrete reduction model -/

/-- **Zone 3 ultrafinitist reversal:** for any fixed ceiling `M_max`, there
is an explicit polynomial bound `c * n ^ k` that dominates `2 ^ n` on the whole
physically realizable range `1 ≤ n ≤ M_max`. -/
theorem poly_exceeds_exp_below_ceiling (M_max : ℕ) :
    ∃ c k : ℕ, ∀ n : ℕ, 1 ≤ n → n ≤ M_max → 2 ^ n ≤ c * n ^ k := by
  refine ⟨2 ^ M_max, 1, fun n hn1 hnM => ?_⟩
  have hle : 2 ^ n ≤ 2 ^ M_max := Nat.pow_le_pow_right (by decide) hnM
  calc 2 ^ n ≤ 2 ^ M_max := hle
    _ = 2 ^ M_max * 1 := (mul_one _).symm
    _ ≤ 2 ^ M_max * n := Nat.mul_le_mul_left _ hn1
    _ = 2 ^ M_max * n ^ 1 := by ring

/-- Substitute circuits for the variables of a circuit. -/
def UltraCircuit.subst {m n : ℕ} (D : Fin m → UltraCircuit n) :
    UltraCircuit m → UltraCircuit n
  | .var i => D i
  | .const b => .const b
  | .and a b => .and (a.subst D) (b.subst D)
  | .or a b => .or (a.subst D) (b.subst D)
  | .not a => .not (a.subst D)

theorem UltraCircuit.subst_eval {m n : ℕ} (D : Fin m → UltraCircuit n)
    (C : UltraCircuit m) (x : Fin n → Bool) :
    (C.subst D).eval x = C.eval (fun i => (D i).eval x) := by
  induction C with
  | var i => rfl
  | const b => rfl
  | and a b iha ihb =>
      change ((a.subst D).eval x && (b.subst D).eval x) =
        (a.eval (fun i => (D i).eval x) && b.eval (fun i => (D i).eval x))
      rw [iha, ihb]
  | or a b iha ihb =>
      change ((a.subst D).eval x || (b.subst D).eval x) =
        (a.eval (fun i => (D i).eval x) || b.eval (fun i => (D i).eval x))
      rw [iha, ihb]
  | not a ih =>
      change (!((a.subst D).eval x)) = (!(a.eval (fun i => (D i).eval x)))
      rw [ih]

private theorem add_swap_clean (a b c : ℕ) : a + b + c = a + c + b := by
  rw [Nat.add_assoc a b c, Nat.add_comm b c, ← Nat.add_assoc a c b]

private theorem add_mul_clean (a b c : ℕ) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_succ]
      rw [← Nat.add_assoc (a * c + b * c) a b]
      rw [Nat.add_assoc (a * c) (b * c) a]
      rw [Nat.add_comm (b * c) a]
      rw [← Nat.add_assoc (a * c) a (b * c)]
      rw [Nat.add_assoc (a * c + a) (b * c) b]

private theorem one_add_mul_clean (A r : ℕ) : (A + 1) * r = A * r + r := by
  rw [add_mul_clean A 1 r, Nat.one_mul]

private theorem inner_rearr (A B r : ℕ) :
    A * r + r + (B + (B * r + r)) = B + (A * r + B * r + r + r) := by
  rw [Nat.add_assoc (A * r) r (B + (B * r + r))]
  rw [← Nat.add_assoc r B (B * r + r)]
  rw [Nat.add_comm r B]
  rw [Nat.add_assoc B r (B * r + r)]
  rw [Nat.add_left_comm (A * r) B (r + (B * r + r))]
  rw [← Nat.add_assoc r (B * r) r]
  rw [Nat.add_comm r (B * r)]
  rw [← Nat.add_assoc (A * r) (B * r + r) r]
  rw [← Nat.add_assoc (A * r) (B * r) r]

private theorem subst_size_and_arith (A B r : ℕ) :
    (A + (A + 1) * r) + (B + (B + 1) * r) + 1 =
    (A + B + 1) + (A + B + 2) * r := by
  rw [one_add_mul_clean A r, one_add_mul_clean B r]
  rw [add_mul_clean (A + B + 1) 1 r, Nat.one_mul]
  rw [show A + B + 1 = (A + B) + 1 by rfl]
  rw [add_mul_clean (A + B) 1 r, Nat.one_mul]
  rw [add_mul_clean A B r]
  rw [Nat.add_assoc A (A * r + r) (B + (B * r + r))]
  rw [inner_rearr A B r]
  rw [← Nat.add_assoc A B (A * r + B * r + r + r)]
  rw [add_swap_clean (A + B) (A * r + B * r + r + r) 1]

private theorem subst_size_not_arith (A r : ℕ) :
    (A + (A + 1) * r) + 1 ≤ (A + 1) + (A + 2) * r := by
  change (A + (A + 1) * r) + 1 ≤ (A + 1) + ((A + 1) + 1) * r
  rw [one_add_mul_clean (A + 1) r]
  rw [← Nat.add_assoc (A + 1) ((A + 1) * r) r]
  change (A + (A + 1) * r) + 1 ≤ ((A + 1) + (A + 1) * r) + r
  rw [← add_swap_clean A 1 ((A + 1) * r)]
  exact Nat.le_add_right _ r

theorem UltraCircuit.subst_size_le {m n r : ℕ} (D : Fin m → UltraCircuit n)
    (hD : ∀ i, (D i).size ≤ r) (C : UltraCircuit m) :
    (C.subst D).size ≤ C.size + (C.size + 1) * r := by
  induction C with
  | var i =>
      change (D i).size ≤ 0 + (0 + 1) * r
      rw [Nat.zero_add, Nat.one_mul]
      exact hD i
  | const b =>
      exact Nat.zero_le _
  | and a b iha ihb =>
      change (a.subst D).size + (b.subst D).size + 1 ≤
        (a.size + b.size + 1) + (a.size + b.size + 1 + 1) * r
      have hsum := Nat.add_le_add iha ihb
      have h1 := Nat.add_le_add_right hsum 1
      rw [subst_size_and_arith a.size b.size r] at h1
      exact h1
  | or a b iha ihb =>
      change (a.subst D).size + (b.subst D).size + 1 ≤
        (a.size + b.size + 1) + (a.size + b.size + 1 + 1) * r
      have hsum := Nat.add_le_add iha ihb
      have h1 := Nat.add_le_add_right hsum 1
      rw [subst_size_and_arith a.size b.size r] at h1
      exact h1
  | not a ih =>
      change (a.subst D).size + 1 ≤
        (a.size + 1) + (a.size + 1 + 1) * r
      exact Nat.le_trans (Nat.add_le_add_right ih 1) (subst_size_not_arith a.size r)

/-- A concrete finite circuit reduction: `m` output wires, each a circuit on `n`
inputs of size at most `r`. -/
structure Reduction (n m r : ℕ) where
  wire : Fin m → UltraCircuit n
  size_le : ∀ j, (wire j).size ≤ r

/-- Apply a reduction to an `m`-bit function, producing an `n`-bit function. -/
def Reduction.apply {n m r : ℕ} (R : Reduction n m r)
    (g : (Fin m → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => g (fun j => (R.wire j).eval x)

/-- **Closure under reductions:** if `g` is computable by size `s`, then its
reduction is computable by size `s + (s + 1) * r`. -/
theorem finite_circ_closed_under_reductions {n m r : ℕ} (R : Reduction n m r)
    {g : (Fin m → Bool) → Bool} {s : ℕ}
    (hg : g ∈ ultraComputableBySize m s) :
    R.apply g ∈ ultraComputableBySize n (s + (s + 1) * r) := by
  obtain ⟨C, hC, hCg⟩ := hg
  refine ⟨C.subst R.wire, ?_, ?_⟩
  · calc (C.subst R.wire).size ≤ C.size + (C.size + 1) * r :=
          UltraCircuit.subst_size_le R.wire R.size_le C
      _ ≤ s + (s + 1) * r :=
          Nat.add_le_add hC (Nat.mul_le_mul_right r (Nat.add_le_add hC (le_refl 1)))
  · intro x
    rw [UltraCircuit.subst_eval]
    exact hCg _

/-- **Finite NP-completeness lower bound:** if a hard function `f` (not computable
by size `s1`) reduces to `g` via a reduction of overhead `r`, then `g` cannot be
computed by any size `s2` with `s2 + (s2 + 1) * r ≤ s1`. -/
theorem finite_npc_lower_bound {n m r : ℕ} (R : Reduction n m r)
    {f : (Fin n → Bool) → Bool} {g : (Fin m → Bool) → Bool} (hf : f = R.apply g)
    {s1 : ℕ} (hhard : f ∉ ultraComputableBySize n s1)
    {s2 : ℕ} (hbudget : s2 + (s2 + 1) * r ≤ s1) :
    g ∉ ultraComputableBySize m s2 := by
  intro hg
  have hmem := finite_circ_closed_under_reductions R hg
  rw [← hf] at hmem
  exact hhard (ultraComputableBySize_mono n hbudget hmem)

/-- Concrete finite bounded-fan-in circuit reduction model.  This is the faithful
instantiation that fixes Deviation 8 (`evaln` fuel bug) of
`PnpProof/NPComplete.lean`: a finite list of output circuits of size at most `r`
on the `n` input wires. -/
structure FiniteCircModel (n m r : ℕ) where
  reduction : Reduction n m r

/-- Apply a `FiniteCircModel` reduction to an `m`-bit function. -/
def FiniteCircModel.apply {n m r : ℕ} (M : FiniteCircModel n m r)
    (g : (Fin m → Bool) → Bool) : (Fin n → Bool) → Bool :=
  M.reduction.apply g

/-- A `FiniteCircModel` is closed under its own reductions. -/
theorem FiniteCircModel.closed_under_reductions {n m r : ℕ} (M : FiniteCircModel n m r)
    {g : (Fin m → Bool) → Bool} {s : ℕ} (hg : g ∈ ultraComputableBySize m s) :
    M.apply g ∈ ultraComputableBySize n (s + (s + 1) * r) :=
  finite_circ_closed_under_reductions M.reduction hg

/-- A `FiniteCircModel` yields the finite NP-completeness lower bound. -/
theorem FiniteCircModel.npc_lower_bound {n m r : ℕ} (M : FiniteCircModel n m r)
    {f : (Fin n → Bool) → Bool} {g : (Fin m → Bool) → Bool} (hf : f = M.apply g)
    {s1 : ℕ} (hhard : f ∉ ultraComputableBySize n s1)
    {s2 : ℕ} (hbudget : s2 + (s2 + 1) * r ≤ s1) :
    g ∉ ultraComputableBySize m s2 :=
  finite_npc_lower_bound M.reduction hf hhard hbudget

end BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram
