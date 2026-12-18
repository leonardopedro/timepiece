import BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram
import BookProof.Ultrafinitism.ChapterUltraL2VsLinf

/-!
# Chapter UltraExplicitLowerBounds — Explicit Non-Oracle Separations

Workstream 5 (immediate deliverable) of `PLAN_ULTRAFINITIST_PNP.md`.  It gives
strictly constructive, `ℕ`/`ℚ`-only separations between linear-size circuits and
low-degree rational Walsh polynomials.

All statements are over `ℕ`/`Bool`/`ℚ` with zero `sorry`.  On this Mathlib
toolchain, `Rat` arithmetic and `Fintype`/`Finset` API carry `Classical.choice`
in their proofs, so `#print axioms` reports `[propext, Classical.choice,
Quot.sound]` for the `ℚ`-valued Walsh results and for `parity_in_linear_circ`
(through `parity`'s `ℚ`/Walsh definition).  The pure `ℕ`/`Bool` gate-count
bounds `parityLinearCircuit_gateCount`, `parityOpsAux_length`, and
`runOps_xorStepOps` are choice-free (`[propext, Quot.sound]` or less); no
custom axioms or `sorry` are used.

## Main results

* `LinearCircuit`, `LinearCircuit.eval`, `LinearCircuit.gateCount` — a linear-size
  straight-line Boolean circuit model with wire sharing.
* `parity_in_linear_circ` — an explicit circuit with `≤ 4 * M + 1` gates
  computing `PARITY_M` (equivalently `decide (parity M x = 1)`).
* `parity_not_in_low_deg_walsh` — combines `parity_low_degree_l2_error` with
  the linear circuit to separate linear-size circuits from degree-`< M`
  rational Walsh polynomials.
* `or_witness_cheap_walsh_full` — `OR_M` has a one-step witness check, yet its
  exact Walsh polynomial representation has a nonzero full-degree `M`
  coefficient, so no degree-`< M` polynomial represents it.
* `or_exact_walsh_degree_eq_M` — the exact Walsh degree of `OR_M` is `M`.
-/

namespace BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds

open scoped BigOperators

open BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram
open BookProof.Ultrafinitism.ChapterKrawtchoukTail

/-! ## 1. Linear-size straight-line circuits -/

/-- A single instruction of a straight-line circuit: a constant, a binary
gate reading two wire indices, or a unary `not` gate. -/
inductive WireOp where
  | const (b : Bool)
  | and (a b : ℕ)
  | or (a b : ℕ)
  | not (a : ℕ)
  deriving DecidableEq

/-- Evaluate one instruction on the current wire list.  Out-of-range indices
default to `false`. -/
def WireOp.eval (op : WireOp) (wires : List Bool) : Bool :=
  match op with
  | .const b => b
  | .and a b => wires.getD a false && wires.getD b false
  | .or a b => wires.getD a false || wires.getD b false
  | .not a => !(wires.getD a false)

/-- A straight-line Boolean circuit on `n` inputs: input wires are `0, …, n-1`,
each operation appends one new wire, and `out` selects the output wire. -/
structure LinearCircuit (n : ℕ) where
  ops : List WireOp
  out : ℕ

/-- Run a list of operations, appending each computed wire to the wire list. -/
def runOps {n : ℕ} (x : Fin n → Bool) : List WireOp → List Bool → List Bool
  | [], wires => wires
  | op :: ops, wires => runOps x ops (wires ++ [op.eval wires])

/-- Run a linear circuit on the given input. -/
def LinearCircuit.run {n : ℕ} (C : LinearCircuit n) (x : Fin n → Bool) : List Bool :=
  runOps x C.ops (List.ofFn x)

/-- Evaluate the output wire of a linear circuit. -/
def LinearCircuit.eval {n : ℕ} (C : LinearCircuit n) (x : Fin n → Bool) : Bool :=
  (C.run x).getD C.out false

/-- Number of gates (operations) in a linear circuit. -/
def LinearCircuit.gateCount {n : ℕ} (C : LinearCircuit n) : ℕ := C.ops.length

/-! ### List helpers -/

theorem getD_snoc_length (l : List Bool) (v : Bool) :
    (l ++ [v]).getD l.length false = v := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem getD_snoc_lt (l : List Bool) (v : Bool) {i : ℕ} (hi : i < l.length) :
    (l ++ [v]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem runOps_length {n : ℕ} (x : Fin n → Bool) (ops : List WireOp) (wires : List Bool) :
    (runOps x ops wires).length = wires.length + ops.length := by
  induction ops generalizing wires with
  | nil => rfl
  | cons op ops ih =>
    simp only [runOps, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

theorem runOps_getD_lt {n : ℕ} (x : Fin n → Bool) (ops : List WireOp) (wires : List Bool)
    {i : ℕ} (hi : i < wires.length) :
    (runOps x ops wires).getD i false = wires.getD i false := by
  induction ops generalizing wires with
  | nil => rfl
  | cons op ops ih =>
    simp only [runOps]
    rw [ih (wires := wires ++ [op.eval wires])]
    · exact getD_snoc_lt wires (op.eval wires) hi
    · rw [List.length_append, List.length_singleton]
      omega

theorem runOps_append {n : ℕ} (x : Fin n → Bool) (ops₁ ops₂ : List WireOp)
    (wires : List Bool) :
    runOps x (ops₁ ++ ops₂) wires = runOps x ops₂ (runOps x ops₁ wires) := by
  induction ops₁ generalizing wires with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, runOps]
    rw [ih]

theorem runOps_single {n : ℕ} (x : Fin n → Bool) (op : WireOp) (wires : List Bool) :
    runOps x [op] wires = wires ++ [op.eval wires] := rfl

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) {k : ℕ} (hk : k < n) :
    (List.ofFn x).getD k false = x ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

/-! ### The `XOR` gadget and the linear parity circuit -/

/-- Four-gate XOR gadget reading wires `a`, `b` and writing its result to
wire `w + 3` (starting from a wire list of length `w`). -/
def xorStepOps (a b w : ℕ) : List WireOp :=
  [.or a b, .and a b, .not (w + 1), .and w (w + 2)]

theorem runOps_xorStepOps {n : ℕ} (x : Fin n → Bool) (wires : List Bool) (a b w : ℕ)
    (hw : wires.length = w) (ha : a < w) (hb : b < w) :
    (runOps x (xorStepOps a b w) wires).length = w + 4 ∧
    (runOps x (xorStepOps a b w) wires).getD (w + 3) false =
      (wires.getD a false ^^ wires.getD b false) ∧
    (∀ i, i < w → (runOps x (xorStepOps a b w) wires).getD i false =
      wires.getD i false) := by
  let v1 : Bool := wires.getD a false || wires.getD b false
  let wires1 : List Bool := wires ++ [v1]
  let wires2 : List Bool := wires1 ++ [wires1.getD a false && wires1.getD b false]
  let wires3 : List Bool := wires2 ++ [!wires2.getD (w + 1) false]
  let wires4 : List Bool := wires3 ++ [wires3.getD w false && wires3.getD (w + 2) false]
  have hrun : runOps x (xorStepOps a b w) wires = wires4 := rfl
  have hlen1 : wires1.length = w + 1 := by
    change (wires ++ [v1]).length = w + 1
    rw [List.length_append, List.length_singleton, hw]
  have hlen2 : wires2.length = w + 2 := by
    change (wires1 ++ [wires1.getD a false && wires1.getD b false]).length = w + 2
    rw [List.length_append, List.length_singleton, hlen1]
  have hlen3 : wires3.length = w + 3 := by
    change (wires2 ++ [!wires2.getD (w + 1) false]).length = w + 3
    rw [List.length_append, List.length_singleton, hlen2]
  have hlen4 : wires4.length = w + 4 := by
    change (wires3 ++ [wires3.getD w false && wires3.getD (w + 2) false]).length = w + 4
    rw [List.length_append, List.length_singleton, hlen3]
  have hw1a : wires1.getD a false = wires.getD a false :=
    getD_snoc_lt wires v1 (by omega)
  have hw1b : wires1.getD b false = wires.getD b false :=
    getD_snoc_lt wires v1 (by omega)
  have hw2w : wires2.getD w false = v1 := by
    have h1 : wires2.getD w false = wires1.getD w false :=
      getD_snoc_lt wires1 _ (by omega)
    rw [h1]
    have h2 : wires1.getD w false = v1 := by
      change (wires ++ [v1]).getD w false = v1
      rw [← hw]
      exact getD_snoc_length wires v1
    exact h2
  have hw2wh : wires2.getD (w + 1) false =
      (wires1.getD a false && wires1.getD b false) := by
    change (wires1 ++ [wires1.getD a false && wires1.getD b false]).getD (w + 1) false = _
    rw [← hlen1]
    exact getD_snoc_length wires1 _
  have hw3w : wires3.getD w false = v1 := by
    have h1 : wires3.getD w false = wires2.getD w false :=
      getD_snoc_lt wires2 _ (by omega)
    rw [h1, hw2w]
  have hw3wh : wires3.getD (w + 2) false =
      !(wires1.getD a false && wires1.getD b false) := by
    have h' : wires3.getD (w + 2) false = !wires2.getD (w + 1) false := by
      change (wires2 ++ [!wires2.getD (w + 1) false]).getD (w + 2) false = _
      rw [← hlen2]
      exact getD_snoc_length wires2 _
    rw [h', hw2wh]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]
    exact hlen4
  · rw [hrun]
    have hlast : wires4.getD (w + 3) false =
        (wires3.getD w false && wires3.getD (w + 2) false) := by
      change (wires3 ++ [wires3.getD w false && wires3.getD (w + 2) false]).getD
        (w + 3) false = _
      rw [← hlen3]
      exact getD_snoc_length wires3 _
    rw [hlast, hw3w, hw3wh, hw1a, hw1b]
    simp only [v1]
    cases wires.getD a false <;> cases wires.getD b false <;> rfl
  · intro i hi
    rw [hrun]
    have h4 : wires4.getD i false = wires3.getD i false :=
      getD_snoc_lt wires3 _ (by omega)
    have h3 : wires3.getD i false = wires2.getD i false :=
      getD_snoc_lt wires2 _ (by omega)
    have h2 : wires2.getD i false = wires1.getD i false :=
      getD_snoc_lt wires1 _ (by omega)
    have h1 : wires1.getD i false = wires.getD i false :=
      getD_snoc_lt wires v1 (by omega)
    rw [h4, h3, h2, h1]

/-- Auxiliary gate list: starting with current parity wire `cur` and wire list
length `w`, XOR in the next `r` input wires `next, next+1, …, next+r-1`.
Returns the operation list and the final parity wire. -/
def parityOpsAux : ℕ → ℕ → ℕ → ℕ → List WireOp × ℕ
  | 0, cur, _, _ => ([], cur)
  | r + 1, cur, w, next =>
      let tail := parityOpsAux r (w + 3) (w + 4) (next + 1)
      (xorStepOps cur next w ++ tail.1, tail.2)

theorem parityOpsAux_length : ∀ (r cur w next : ℕ),
    (parityOpsAux r cur w next).1.length = 4 * r
  | 0, _, _, _ => rfl
  | r + 1, cur, w, next => by
    simp only [parityOpsAux, List.length_append, xorStepOps, List.length_cons,
      List.length_nil]
    rw [parityOpsAux_length r (w + 3) (w + 4) (next + 1)]
    omega

/-- XOR of the `r` Boolean entries `xs[start], …, xs[start+r-1]`. -/
def xorRange (xs : List Bool) (start : ℕ) : ℕ → Bool
  | 0 => false
  | r + 1 => xs.getD start false ^^ xorRange xs (start + 1) r

/-- XOR of all entries of the input vector `x`. -/
def xorAll {M : ℕ} (x : BitCube M) : Bool :=
  xorRange (List.ofFn x) 0 M

theorem xorRange_ofFn_succ {M : ℕ} (x : BitCube (M + 1)) :
    ∀ (r offset : ℕ), offset + r ≤ M →
      xorRange (List.ofFn x) (1 + offset) r =
        xorRange (List.ofFn (fun i : Fin M => x i.succ)) offset r
  | 0, _, _ => rfl
  | r + 1, offset, h => by
    change ((List.ofFn x).getD (1 + offset) false ^^
        xorRange (List.ofFn x) ((1 + offset) + 1) r) =
      ((List.ofFn (fun i : Fin M => x i.succ)).getD offset false ^^
        xorRange (List.ofFn (fun i : Fin M => x i.succ)) (offset + 1) r)
    have h1 : (List.ofFn x).getD (1 + offset) false =
        x ⟨1 + offset, by omega⟩ := getD_ofFn x (by omega)
    have h2 : (List.ofFn (fun i : Fin M => x i.succ)).getD offset false =
        x ⟨1 + offset, by omega⟩ := by
      rw [getD_ofFn (fun i : Fin M => x i.succ) (by omega)]
      congr 1
      exact Fin.ext (by simp [Fin.val_succ]; omega)
    have harith : (1 + offset) + 1 = 1 + (offset + 1) := by omega
    rw [h1, h2, harith, xorRange_ofFn_succ x r (offset + 1) (by omega)]

theorem xorAll_succ {M : ℕ} (x : BitCube (M + 1)) :
    xorAll x = (x 0 ^^ xorAll (fun i : Fin M => x i.succ)) := by
  unfold xorAll
  change ((List.ofFn x).getD 0 false ^^ xorRange (List.ofFn x) 1 M) =
    (x 0 ^^ xorRange (List.ofFn (fun i : Fin M => x i.succ)) 0 M)
  have h0 : (List.ofFn x).getD 0 false = x 0 := by
    rw [getD_ofFn x (Nat.succ_pos M)]
    rfl
  rw [h0]
  congr 1
  simpa using xorRange_ofFn_succ x M 0 (by omega)

/-- **Circuit correctness for the parity loop:** running the auxiliary loop on
an input list of length `w ≥ n` computes the XOR of the `r` remaining inputs
combined with the current wire. -/
theorem parityOpsAux_spec {n : ℕ} (x : Fin n → Bool) :
    ∀ (r cur w next : ℕ) (wires : List Bool),
      wires.length = w →
      cur < w →
      next + r ≤ n →
      n ≤ w →
      (∀ j, j < n → wires.getD j false = (List.ofFn x).getD j false) →
      (parityOpsAux r cur w next).2 < w + 4 * r ∧
      (runOps x (parityOpsAux r cur w next).1 wires).length = w + 4 * r ∧
      (runOps x (parityOpsAux r cur w next).1 wires).getD
        (parityOpsAux r cur w next).2 false =
        (wires.getD cur false ^^ xorRange (List.ofFn x) next r) := by
  intro r
  induction r with
  | zero =>
    intro cur w next wires hw hcur hnext hn hinput
    simp [parityOpsAux, runOps, xorRange, hcur, hw]
  | succ r ih =>
    intro cur w next wires hw hcur hnext hn hinput
    have hnextw : next < w := by omega
    obtain ⟨hlen1, hval1, hpres1⟩ :=
      runOps_xorStepOps x wires cur next w hw hcur hnextw
    have hinput1 : ∀ j, j < n →
        (runOps x (xorStepOps cur next w) wires).getD j false =
          (List.ofFn x).getD j false := by
      intro j hj
      rw [hpres1 j (by omega)]
      exact hinput j hj
    have hnext1 : next + 1 + r ≤ n := by omega
    have hw1 : (runOps x (xorStepOps cur next w) wires).length = w + 4 := hlen1
    obtain ⟨hout_lt, hlen_tail, hval_tail⟩ :=
      ih (w + 3) (w + 4) (next + 1) (runOps x (xorStepOps cur next w) wires)
        hw1 (by omega) hnext1 (by omega) hinput1
    dsimp only [parityOpsAux]
    refine ⟨by omega, ?_, ?_⟩
    · rw [runOps_append, hlen_tail]
      omega
    · rw [runOps_append, hval_tail, hval1]
      have hnextn : next < n := by omega
      rw [hinput next hnextn]
      have hxr : xorRange (List.ofFn x) next (r + 1) =
          ((List.ofFn x).getD next false ^^ xorRange (List.ofFn x) (next + 1) r) := rfl
      rw [hxr, Bool.xor_assoc]

/-- The explicit linear-size parity circuit.  For `n = 0` it outputs `true`
(`PARITY_0 = 1`); for `n ≥ 1` it XORs the inputs and negates when `n` is even. -/
def parityLinearCircuit : (n : ℕ) → LinearCircuit n
  | 0 => ⟨[.const true], 0⟩
  | m + 1 =>
      let r := parityOpsAux m 0 (m + 1) 1
      if (m + 1) % 2 = 0 then
        ⟨r.1 ++ [.not r.2], (m + 1) + 4 * m⟩
      else
        ⟨r.1, r.2⟩

theorem bitSign_cases (b : Bool) : bitSign b = 1 ∨ bitSign b = -1 := by
  cases b <;> simp [bitSign]

theorem parity_val_cases (M : ℕ) (x : BitCube M) :
    parity M x = 1 ∨ parity M x = -1 := by
  unfold parity walsh
  have h : ∀ t : Finset (Fin M),
      ∏ i ∈ t, bitSign (x i) = 1 ∨ ∏ i ∈ t, bitSign (x i) = -1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => left; simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      rcases bitSign_cases (x a) with h1 | h1 <;> rcases ih with h2 | h2 <;>
        simp [h1, h2]
  exact h Finset.univ

theorem parity_succ (M : ℕ) (x : BitCube (M + 1)) :
    parity (M + 1) x = bitSign (x 0) * parity M (fun i : Fin M => x i.succ) := by
  unfold parity walsh
  rw [Fin.prod_univ_succ]

/-- **Parity–XOR identity:** `PARITY_M(x) = 1` iff `xorAll x` equals the parity
of `M`. -/
theorem decide_parity_eq_xorAll : ∀ (M : ℕ) (x : BitCube M),
    decide (parity M x = 1) = (xorAll x == decide (M % 2 = 1)) := by
  intro M
  induction M with
  | zero =>
    intro x
    simp [parity, walsh, xorAll, xorRange]
  | succ M ih =>
    intro x
    have hp := parity_val_cases M (fun i : Fin M => x i.succ)
    have hih := ih (fun i : Fin M => x i.succ)
    have hmod : decide ((M + 1) % 2 = 1) = !decide (M % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one M with h | h
      · rw [Nat.add_mod]; simp [h]
      · rw [Nat.add_mod]; simp [h]
    have hq : x 0 = true ∨ x 0 = false := by cases x 0 <;> simp
    rw [parity_succ, xorAll_succ]
    have htail : decide ((parity M fun i : Fin M => x i.succ) = 1) =
        (xorAll (fun i : Fin M => x i.succ) == decide (M % 2 = 1)) := hih
    rw [hmod]
    rcases hq with hq | hq <;> rcases hp with hp | hp <;>
      cases hd : decide (M % 2 = 1) <;>
      (rw [hq]
       rw [hp] at htail ⊢
       simp [bitSign] at htail ⊢
       norm_num at htail ⊢ <;> simp_all)

theorem parityLinearCircuit_gateCount : ∀ n : ℕ,
    (parityLinearCircuit n).gateCount ≤ 4 * n + 1 := by
  intro n
  cases n with
  | zero => decide
  | succ m =>
    have hlen_aux := parityOpsAux_length m 0 (m + 1) 1
    by_cases h : (m + 1) % 2 = 0
    · dsimp only [parityLinearCircuit, LinearCircuit.gateCount]
      rw [if_pos h]
      change List.length ((parityOpsAux m 0 (m + 1) 1).1 ++
        [WireOp.not (parityOpsAux m 0 (m + 1) 1).2]) ≤ 4 * (m + 1) + 1
      rw [List.length_append, List.length_singleton, hlen_aux]
      omega
    · dsimp only [parityLinearCircuit, LinearCircuit.gateCount]
      rw [if_neg h]
      change (parityOpsAux m 0 (m + 1) 1).1.length ≤ 4 * (m + 1) + 1
      rw [hlen_aux]
      omega

theorem parityLinearCircuit_eval : ∀ M : ℕ, ∀ x : BitCube M,
    (parityLinearCircuit M).eval x = decide (parity M x = 1) := by
  intro M
  cases M with
  | zero =>
    intro x
    simp [parityLinearCircuit, LinearCircuit.eval, LinearCircuit.run, runOps,
      WireOp.eval, parity, walsh]
  | succ M =>
    intro x
    obtain ⟨hout_lt, hlen, hval⟩ :=
      parityOpsAux_spec (n := M + 1) x M 0 (M + 1) 1 (List.ofFn x)
        (by simp) (by omega) (by omega) (by omega) (by intro j hj; rfl)
    have h0 : (List.ofFn x).getD 0 false = x 0 := by
      rw [getD_ofFn x (Nat.succ_pos M)]
      rfl
    have haux : (runOps x (parityOpsAux M 0 (M + 1) 1).1 (List.ofFn x)).getD
        (parityOpsAux M 0 (M + 1) 1).2 false = xorAll x := by
      rw [hval, h0]
      unfold xorAll
      change (x 0 ^^ xorRange (List.ofFn x) 1 M) =
        ((List.ofFn x).getD 0 false ^^ xorRange (List.ofFn x) 1 M)
      rw [h0]
    have hdec := decide_parity_eq_xorAll (M + 1) x
    dsimp only [parityLinearCircuit]
    by_cases hpar : (M + 1) % 2 = 0
    · simp only [hpar, if_true]
      -- even number of inputs: a final `not` gate flips the XOR
      have hrun : runOps x
          ((parityOpsAux M 0 (M + 1) 1).1 ++
            [WireOp.not (parityOpsAux M 0 (M + 1) 1).2]) (List.ofFn x) =
          (runOps x (parityOpsAux M 0 (M + 1) 1).1 (List.ofFn x)) ++
            [!((runOps x (parityOpsAux M 0 (M + 1) 1).1 (List.ofFn x)).getD
              (parityOpsAux M 0 (M + 1) 1).2 false)] := by
        rw [runOps_append, runOps_single]
        rfl
      simp only [LinearCircuit.eval, LinearCircuit.run]
      rw [hrun]
      have hlast := getD_snoc_length
        (runOps x (parityOpsAux M 0 (M + 1) 1).1 (List.ofFn x))
        (!((runOps x (parityOpsAux M 0 (M + 1) 1).1 (List.ofFn x)).getD
          (parityOpsAux M 0 (M + 1) 1).2 false))
      have hidx : (runOps x (parityOpsAux M 0 (M + 1) 1).1 (List.ofFn x)).length =
          (M + 1) + 4 * M := by
        simpa using hlen
      rw [← hidx]
      rw [hlast]
      rw [haux, hdec]
      have hmod1 : decide ((M + 1) % 2 = 1) = false := by simp [hpar]
      rw [hmod1]
      simp
    · simp only [hpar, if_false]
      simp only [LinearCircuit.eval, LinearCircuit.run]
      rw [haux, hdec]
      have hmod1 : decide ((M + 1) % 2 = 1) = true := by
        rcases Nat.mod_two_eq_zero_or_one (M + 1) with h0' | h1'
        · exact absurd h0' hpar
        · simp [h1']
      rw [hmod1]
      simp

/-! ## 2. Linear circuits versus low-degree Walsh polynomials -/

/-- **Parity is computable by a linear-size circuit** (at most `4 * M + 1` gates). -/
theorem parity_in_linear_circ (M : ℕ) :
    ∃ C : LinearCircuit M,
      C.gateCount ≤ 4 * M + 1 ∧
      ∀ x : BitCube M, C.eval x = true ↔ parity M x = 1 := by
  refine ⟨parityLinearCircuit M, parityLinearCircuit_gateCount M, fun x => ?_⟩
  rw [parityLinearCircuit_eval M x, decide_eq_true_iff]

/-- **Linear circuits versus low-degree Walsh polynomials:** `PARITY_M` is
computed by a `≤ 4M + 1`-gate circuit, yet every degree-`< M` rational Walsh
polynomial has squared `L²` error at least `1` against it. -/
theorem parity_not_in_low_deg_walsh (M : ℕ) (c : Finset (Fin M) → ℚ)
    (hc : ∀ S, M ≤ S.card → c S = 0) :
    (∃ C : LinearCircuit M,
      C.gateCount ≤ 4 * M + 1 ∧
      ∀ x : BitCube M, C.eval x = true ↔ parity M x = 1) ∧
    1 ≤ cubeExpect M (fun x =>
      (parity M x - ∑ S : Finset (Fin M), c S * walsh S x) ^ 2) := by
  exact ⟨parity_in_linear_circ M, parity_low_degree_l2_error M c hc⟩

/-! ## 3. `OR_M`: cheap witness check but full Walsh degree -/

/-- Boolean evaluation of `OR_M`. -/
def orBool (M : ℕ) (x : BitCube M) : Bool :=
  decide (∃ i : Fin M, x i = true)

/-- Rational indicator of `OR_M` (one-step witness check value). -/
def orRat (M : ℕ) (x : BitCube M) : ℚ :=
  if orBool M x then 1 else 0

theorem orBool_eq_true_iff {M : ℕ} (x : BitCube M) :
    orBool M x = true ↔ x ≠ (fun _ : Fin M => false) := by
  unfold orBool
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩ h
    have h' := congrFun h i
    simp [h'] at hi
  · intro h
    by_contra hall
    push_neg at hall
    apply h
    funext i
    have hi := hall i
    cases hx : x i <;> simp_all

theorem orRat_eq_one_sub_pointInd {M : ℕ} (x : BitCube M) :
    orRat M x = 1 - pointInd (fun _ : Fin M => false) x := by
  unfold orRat pointInd
  by_cases h : orBool M x = true
  · have hx : x ≠ (fun _ : Fin M => false) := (orBool_eq_true_iff x).mp h
    simp [h, hx]
  · have hf : orBool M x = false := by
      cases h' : orBool M x <;> simp_all
    have hx : x = (fun _ : Fin M => false) := by
      by_contra hne
      exact h ((orBool_eq_true_iff x).mpr hne)
    subst hx
    simp [orBool]

theorem cubeExpect_pointInd_mul {M : ℕ} (a : BitCube M) (S : Finset (Fin M)) :
    cubeExpect M (fun x => pointInd a x * walsh S x) =
      walsh S a / ((2 ^ M : ℕ) : ℚ) := by
  unfold cubeExpect pointInd
  have hsum : (∑ x : BitCube M, (if x = a then (1 : ℚ) else 0) * walsh S x) =
      walsh S a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [hba]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [hsum]

/-- The full-degree Walsh coefficient of `OR_M` is nonzero. -/
theorem or_full_degree_coeff (M : ℕ) (hM : 1 ≤ M) :
    walshCoeff (orRat M) (Finset.univ : Finset (Fin M)) =
      (-1 : ℚ) ^ (M + 1) / ((2 ^ M : ℕ) : ℚ) := by
  unfold walshCoeff
  have hfun : (fun x : BitCube M =>
        orRat M x * walsh (Finset.univ : Finset (Fin M)) x) =
      fun x => walsh (Finset.univ : Finset (Fin M)) x -
        pointInd (fun _ : Fin M => false) x *
          walsh (Finset.univ : Finset (Fin M)) x := by
    funext x
    rw [orRat_eq_one_sub_pointInd]
    ring
  rw [hfun, cubeExpect_sub, walsh_expect, cubeExpect_pointInd_mul]
  have hne : (Finset.univ : Finset (Fin M)) ≠ (∅ : Finset (Fin M)) := by
    intro h
    have hc := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hc
    omega
  simp only [hne, if_false]
  have hw0 : walsh (Finset.univ : Finset (Fin M)) (fun _ : Fin M => false) =
      (-1 : ℚ) ^ M := by
    unfold walsh
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbs : bitSign false = (-1 : ℚ) := by simp [bitSign]
    rw [hbs]
  rw [hw0]
  have hD : (((2 ^ M : ℕ) : ℚ)) ≠ 0 := two_pow_ne_zero_rat M
  rw [pow_succ]
  field_simp [hD]
  ring

/-- **Exact Walsh degree of `OR_M`:** for `M ≥ 1`, the full-degree coefficient is
nonzero, so the exact Walsh degree is `M`. -/
theorem or_exact_walsh_degree_eq_M (M : ℕ) (hM : 1 ≤ M) :
    (∃ S : Finset (Fin M), S.card = M ∧ walshCoeff (orRat M) S ≠ 0) ∧
    (∀ S : Finset (Fin M), M < S.card → walshCoeff (orRat M) S = 0) := by
  constructor
  · refine ⟨Finset.univ, ?_, ?_⟩
    · simp
    · rw [or_full_degree_coeff M hM]
      have hD : (((2 ^ M : ℕ) : ℚ)) ≠ 0 := two_pow_ne_zero_rat M
      have hnum : ((-1 : ℚ) ^ (M + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact div_ne_zero hnum hD
  · intro S hS
    have hle : S.card ≤ M := by
      simpa using Finset.card_le_univ S
    omega

/-- Uniqueness of Walsh coefficients: matching all values fixes every coefficient. -/
theorem walshCoeff_eq_of_rep {M : ℕ} (f : BitCube M → ℚ)
    (c : Finset (Fin M) → ℚ)
    (hrep : ∀ x : BitCube M, f x = ∑ S : Finset (Fin M), c S * walsh S x)
    (T : Finset (Fin M)) : walshCoeff f T = c T := by
  unfold walshCoeff
  have hf : (fun x : BitCube M => f x * walsh T x) =
      fun x => ∑ S : Finset (Fin M), c S * (walsh S x * walsh T x) := by
    funext x
    rw [hrep x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hf, cubeExpect_sum]
  simp_rw [cubeExpect_smul, walsh_inner]
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    simp [hST]
  · intro hT
    exact absurd (Finset.mem_univ T) hT

/-- No degree-`< M` Walsh polynomial represents `OR_M`. -/
theorem or_requires_full_degree (M : ℕ) (hM : 1 ≤ M)
    (c : Finset (Fin M) → ℚ) (hc : ∀ S, M ≤ S.card → c S = 0)
    (hrep : ∀ x : BitCube M, orRat M x =
      ∑ S : Finset (Fin M), c S * walsh S x) : False := by
  have h1 := or_full_degree_coeff M hM
  have huniq := walshCoeff_eq_of_rep (orRat M) c hrep Finset.univ
  have hzero : c (Finset.univ : Finset (Fin M)) = 0 := by
    apply hc
    simp
  rw [huniq, hzero] at h1
  have hD : (((2 ^ M : ℕ) : ℚ)) ≠ 0 := two_pow_ne_zero_rat M
  have hnum : ((-1 : ℚ) ^ (M + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := congrArg (fun q : ℚ => q * ((2 ^ M : ℕ) : ℚ)) h1.symm
  field_simp [hD] at hmul
  rw [mul_zero] at hmul
  exact hnum hmul

/-- **`OR_M` has a one-step witness check but full Walsh degree:** a single
`true` bit certifies acceptance, while no degree-`< M` rational Walsh polynomial
represents the OR indicator. -/
theorem or_witness_cheap_walsh_full (M : ℕ) (hM : 1 ≤ M) :
    (∀ x : BitCube M, orBool M x = true ↔ ∃ i : Fin M, x i = true) ∧
    (∀ (x : BitCube M) (i : Fin M), x i = true → orBool M x = true) ∧
    (∀ c : Finset (Fin M) → ℚ, (∀ S, M ≤ S.card → c S = 0) →
      ¬ (∀ x : BitCube M, orRat M x =
        ∑ S : Finset (Fin M), c S * walsh S x)) := by
  refine ⟨fun x => ?_, fun x i hi => ?_, fun c hc hrep => ?_⟩
  · simp [orBool]
  · unfold orBool
    rw [decide_eq_true_iff]
    exact ⟨i, hi⟩
  · exact or_requires_full_degree M hM c hc hrep

end BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds
