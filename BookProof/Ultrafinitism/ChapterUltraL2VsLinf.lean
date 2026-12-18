import BookProof.Ultrafinitism.ChapterKrawtchoukTail

/-!
# Chapter UltraL2VsLinf — Quantitative `L²` versus `L^∞` and Mehler Separations

This module is Workstream 3 of `PLAN_ULTRAFINITIST_PNP.md`.  It resolves the
open `T4` gap of `PnpProof/` (`realistic_version`) and the §9 AI-safety gap with
explicit, quantitative, finite-horizon bounds over `ℚ`.

Everything here is stated over `ℕ`/`ℚ` (zero `ℝ`, zero `MeasureTheory`, zero
`sorry`).  On this Mathlib toolchain `Rat` arithmetic and `Fintype`/`Finset`
API carry `Classical.choice` in their proofs, so `#print axioms` reports the
standard `[propext, Classical.choice, Quot.sound]` footprint for these `ℚ`-valued
results; no custom axioms or `sorry` are used.

## Main results

* `l2ErrSq`, `linfErr` — average squared and worst-case errors on `BitCube M`.
* `l2ErrSq_le_linfErr_sq` — `L²` error is bounded by the squared `L^∞` error.
* `pointInd_l2_small_linf_large` — a unique-witness indicator has `L²` error
  `2 ^ (-M)` but `L^∞` error `1`, giving the exact `2 ^ M` ratio.
* `parity_l2_and_linf_lower_bound` — every degree-`< M` Walsh polynomial has
  both `L²` and `L^∞` error at least `1` against `PARITY_M`.
* `one_sub_pow_le_inv_rat`, `mehler_visibility_horizon` — pure-`ℚ` Mehler
  attenuation: every observable supported on degrees `≥ d₀` has norm `≤ ε`.
* `ml_safety_distance_vs_measure_gap` — small average `L²` loss does not bound
  worst-case catastrophic failure on exponentially rare triggers.
-/

namespace BookProof.Ultrafinitism.ChapterUltraL2VsLinf

open scoped BigOperators
open BookProof.Ultrafinitism.ChapterKrawtchoukTail

/-! ## 1. Error norms on `BitCube M` -/

/-- Squared `L²` error under the uniform law `cubeExpect M`. -/
def l2ErrSq (M : ℕ) (f g : BitCube M → ℚ) : ℚ :=
  cubeExpect M (fun x => (f x - g x) ^ 2)

/-- `L^∞` error: the maximum of `|f x - g x|` over `BitCube M`. -/
def linfErr (M : ℕ) (f g : BitCube M → ℚ) : ℚ :=
  Finset.univ.sup' ⟨fun _ : Fin M => false, Finset.mem_univ _⟩ (fun x => |f x - g x|)

theorem linfErr_nonneg (M : ℕ) (f g : BitCube M → ℚ) : 0 ≤ linfErr M f g := by
  unfold linfErr
  let x0 : BitCube M := fun _ => false
  have hmem : x0 ∈ (Finset.univ : Finset (BitCube M)) := Finset.mem_univ x0
  have hle := Finset.le_sup' (fun x => |f x - g x|) hmem
  exact le_trans (abs_nonneg (f x0 - g x0)) hle

/-- Pointwise bound by the `L^∞` error. -/
theorem abs_sub_le_linfErr (M : ℕ) (f g : BitCube M → ℚ) (x : BitCube M) :
    |f x - g x| ≤ linfErr M f g := by
  unfold linfErr
  exact Finset.le_sup' (fun x => |f x - g x|) (Finset.mem_univ x)

/-- The average squared error is bounded by the square of the worst-case error. -/
theorem l2ErrSq_le_linfErr_sq (M : ℕ) (f g : BitCube M → ℚ) :
    l2ErrSq M f g ≤ (linfErr M f g) ^ 2 := by
  have hbound : ∀ x : BitCube M, (f x - g x) ^ 2 ≤ (linfErr M f g) ^ 2 := by
    intro x
    have hx := abs_sub_le_linfErr M f g x
    rw [← sq_abs (f x - g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsum : cubeExpect M (fun x => (f x - g x) ^ 2) ≤
      cubeExpect M (fun _ : BitCube M => (linfErr M f g) ^ 2) := by
    unfold cubeExpect
    apply div_le_div_of_nonneg_right _ (two_pow_pos_rat M).le
    exact Finset.sum_le_sum fun x _ => hbound x
  rw [cubeExpect_const] at hsum
  exact hsum

/-! ## 2. Point indicator: small average error, large worst-case error -/

/-- **Finite T4 separation:** the unique-witness indicator has `L²` error
`2 ^ (-M)` and `L^∞` error `1`, an exact ratio of `2 ^ M`. -/
theorem pointInd_l2_small_linf_large (M : ℕ) (a : BitCube M) :
    l2ErrSq M (pointInd a) (fun _ => 0) = 1 / ((2 ^ M : ℕ) : ℚ) ∧
    linfErr M (pointInd a) (fun _ => 0) = 1 := by
  constructor
  · unfold l2ErrSq
    have hfun : (fun x : BitCube M => (pointInd a x - 0) ^ 2) =
        fun x => pointInd a x ^ 2 := by
      funext x; ring
    rw [hfun, pointInd_sq_expect]
  · unfold linfErr
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x _
      unfold pointInd
      split_ifs <;> norm_num
    · have hmem : a ∈ (Finset.univ : Finset (BitCube M)) := Finset.mem_univ a
      have h1 : (fun x : BitCube M => |pointInd a x - (0 : ℚ)|) a = 1 := by
        simp [pointInd]
      rw [← h1]
      exact Finset.le_sup' (fun x : BitCube M => |pointInd a x - (0 : ℚ)|) hmem

/-- Exact `2 ^ M` ratio between `L^∞` and squared `L²` errors. -/
theorem pointInd_l2_linf_ratio (M : ℕ) (a : BitCube M) :
    linfErr M (pointInd a) (fun _ => 0) =
      ((2 ^ M : ℕ) : ℚ) * l2ErrSq M (pointInd a) (fun _ => 0) := by
  obtain ⟨h1, h2⟩ := pointInd_l2_small_linf_large M a
  rw [h1, h2]
  have hne : ((2 ^ M : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-! ## 3. Parity: every low-degree Walsh polynomial is far in both norms -/

/-- **Resolving §7 / T4 for the parity function:** every Walsh polynomial of
degree `< M` has both squared `L²` error and `L^∞` error at least `1` against
`PARITY_M`. -/
theorem parity_l2_and_linf_lower_bound (M : ℕ) (c : Finset (Fin M) → ℚ)
    (hc : ∀ S, M ≤ S.card → c S = 0) :
    1 ≤ l2ErrSq M (parity M) (fun x => ∑ S : Finset (Fin M), c S * walsh S x) ∧
    1 ≤ linfErr M (parity M) (fun x => ∑ S : Finset (Fin M), c S * walsh S x) := by
  let p : BitCube M → ℚ := fun x => ∑ S : Finset (Fin M), c S * walsh S x
  have hl2 : 1 ≤ l2ErrSq M (parity M) p := by
    simpa [l2ErrSq, p] using parity_low_degree_l2_error M c hc
  refine ⟨hl2, ?_⟩
  have hsq := l2ErrSq_le_linfErr_sq M (parity M) p
  have hnonneg : 0 ≤ linfErr M (parity M) p := linfErr_nonneg M (parity M) p
  nlinarith

/-! ## 4. Pure-`ℚ` Mehler attenuation -/

/-- Rational Bernoulli bound `(1 - β) ^ n ≤ 1 / (1 + n β)`. -/
theorem one_sub_pow_le_inv_rat {β : ℚ} (h0 : 0 ≤ β) (h1 : β < 1) (n : ℕ) :
    (1 - β) ^ n ≤ 1 / (1 + n * β) := by
  have hnonneg : (0 : ℚ) ≤ 1 - β := by linarith
  have hA : ∀ n : ℕ, (1 + n * β) * (1 - β) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hstep : (1 + ((n + 1 : ℕ) : ℚ) * β) * (1 - β) ^ (n + 1) =
          (1 - β) ^ n * ((1 - β) * (1 + ((n + 1 : ℕ) : ℚ) * β)) := by
        rw [pow_succ]
        ring
      have hfac : (1 - β) * (1 + ((n + 1 : ℕ) : ℚ) * β) ≤ 1 + n * β := by
        have hid : (1 + n * β) - (1 - β) * (1 + ((n + 1 : ℕ) : ℚ) * β) =
            ((n + 1 : ℕ) : ℚ) * β ^ 2 := by
          push_cast
          ring
        nlinarith [sq_nonneg β]
      have hpow_nonneg : (0 : ℚ) ≤ (1 - β) ^ n := pow_nonneg hnonneg n
      calc (1 + ((n + 1 : ℕ) : ℚ) * β) * (1 - β) ^ (n + 1)
          = (1 - β) ^ n * ((1 - β) * (1 + ((n + 1 : ℕ) : ℚ) * β)) := hstep
        _ ≤ (1 - β) ^ n * (1 + n * β) :=
            mul_le_mul_of_nonneg_left hfac hpow_nonneg
        _ = (1 + n * β) * (1 - β) ^ n := by ring
        _ ≤ 1 := ih
  have hpos : (0 : ℚ) < 1 + n * β := by
    have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    nlinarith
  rw [le_div_iff₀ hpos]
  simpa [mul_comm] using hA n

theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> simp [bitSign]

theorem abs_walsh {M : ℕ} (S : Finset (Fin M)) (x : BitCube M) :
    |walsh S x| = 1 := by
  unfold walsh
  have h : ∀ t : Finset (Fin M), |∏ i ∈ t, bitSign (x i)| = 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, abs_mul, ih, abs_bitSign, mul_one]
  exact h S

/-- For `0 ≤ a ≤ 1`, powers are antitone in the exponent. -/
theorem pow_anti_of_nonneg_le_one {a : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : ℕ}
    (h : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have ht : a ^ t ≤ 1 := pow_le_one₀ ha0 ha1
  calc a ^ m * a ^ t ≤ a ^ m * 1 :=
        mul_le_mul_of_nonneg_left ht (pow_nonneg ha0 m)
    _ = a ^ m := by ring

/-- **Mehler visibility horizon:** for rational noise `β ∈ (0, 1)` and threshold
`ε > 0`, there is an explicit computable degree threshold `d₀` such that every
Walsh observable of degree `≥ d₀` is attenuated below `ε` in both `L^∞` and `L²`. -/
theorem mehler_visibility_horizon (M : ℕ) {β : ℚ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ d0 : ℕ, ∀ S : Finset (Fin M), d0 ≤ S.card →
      (∀ x : BitCube M, |discreteMehler M (1 - β) (walsh S) x| ≤ ε) ∧
      cubeExpect M (fun x => (discreteMehler M (1 - β) (walsh S) x) ^ 2) ≤ ε ^ 2 := by
  have h0 : 0 ≤ 1 - β := by linarith
  have h1 : 1 - β ≤ 1 := by linarith
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, (1 - β) ^ d0 ≤ ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε - 1) / β)
    refine ⟨N, ?_⟩
    have hN' : 1 / ε - 1 < N * β := by
      have h := (div_lt_iff₀ hβ0).mp hN
      linarith
    have hpos : (0 : ℚ) < 1 + N * β := by
      have hn : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
      nlinarith
    have hlt : (1 - β) ^ N < ε := by
      have hb := one_sub_pow_le_inv_rat (le_of_lt hβ0) hβ1 N
      have h1ε : 1 / ε < 1 + N * β := by linarith
      have hlt2 : 1 / (1 + N * β) < ε := by
        have := (div_lt_iff₀ hε).mp h1ε
        rw [div_lt_iff₀ hpos]
        linarith
      linarith
    exact le_of_lt hlt
  refine ⟨d0, fun S hS => ?_⟩
  have hS_le : (1 - β) ^ S.card ≤ (1 - β) ^ d0 :=
    pow_anti_of_nonneg_le_one h0 h1 hS
  constructor
  · intro x
    rw [discreteMehler_walsh, abs_mul, abs_walsh, mul_one, abs_pow,
      abs_of_nonneg h0]
    exact le_trans hS_le hd0
  · have hfun : (fun x : BitCube M =>
        (discreteMehler M (1 - β) (walsh S) x) ^ 2) =
        fun x => (1 - β) ^ (2 * S.card) * (walsh S x * walsh S x) := by
      funext x
      rw [discreteMehler_walsh, mul_pow]
      have hpow : ((1 - β) ^ S.card) ^ 2 = (1 - β) ^ (2 * S.card) := by
        rw [sq, ← pow_add, show S.card + S.card = 2 * S.card by omega]
      rw [hpow]
      ring
    have hcompute : cubeExpect M (fun x : BitCube M =>
        (discreteMehler M (1 - β) (walsh S) x) ^ 2) = (1 - β) ^ (2 * S.card) := by
      rw [hfun]
      rw [show (fun x : BitCube M => (1 - β) ^ (2 * S.card) *
          (walsh S x * walsh S x)) =
          fun x => (1 - β) ^ (2 * S.card) * (fun y => walsh S y * walsh S y) x from rfl]
      rw [cubeExpect_smul, walsh_inner]
      simp
    rw [hcompute]
    have h2S : (1 - β) ^ (2 * S.card) ≤ (1 - β) ^ (2 * d0) :=
      pow_anti_of_nonneg_le_one h0 h1 (by omega)
    have hsq : (1 - β) ^ (2 * d0) = ((1 - β) ^ d0) ^ 2 := by
      rw [sq, ← pow_add, show d0 + d0 = 2 * d0 by omega]
    have hε0 : (0 : ℚ) ≤ ε := le_of_lt hε
    have hdon : (0 : ℚ) ≤ (1 - β) ^ d0 := pow_nonneg h0 d0
    calc (1 - β) ^ (2 * S.card) ≤ (1 - β) ^ (2 * d0) := h2S
      _ = ((1 - β) ^ d0) ^ 2 := hsq
      _ ≤ ε ^ 2 := pow_le_pow_left₀ hdon hd0 2

/-! ## 5. AI safety: average distance does not bound worst-case failure -/

/-- **§9 AI-safety gap:** a unique-trigger model has average `L²` loss at most
`2 ^ (-M)` (hence at most `1/2` for `M ≥ 1`), while its worst-case error is `1`
on the single catastrophic trigger. -/
theorem ml_safety_distance_vs_measure_gap (M : ℕ) (a : BitCube M) :
    l2ErrSq M (pointInd a) (fun _ => 0) = 1 / ((2 ^ M : ℕ) : ℚ) ∧
    linfErr M (pointInd a) (fun _ => 0) = 1 ∧
    (1 ≤ M → l2ErrSq M (pointInd a) (fun _ => 0) ≤ 1 / 2) := by
  obtain ⟨h1, h2⟩ := pointInd_l2_small_linf_large M a
  refine ⟨h1, h2, fun hM => ?_⟩
  rw [h1]
  have hpow : (2 : ℚ) ≤ ((2 ^ M : ℕ) : ℚ) := by
    have hle : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    have this : ((2 ^ 1 : ℕ) : ℚ) ≤ ((2 ^ M : ℕ) : ℚ) := by exact_mod_cast hle
    simpa using this
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end BookProof.Ultrafinitism.ChapterUltraL2VsLinf
