import Mathlib

/-!
# Chapter TrotterStrong — the strong (Chernoff) product formula for contraction semigroups (H2)

`cftproof.md` H2's second stage asks for the **unbounded** nonnegative form-sum Lie–Trotter
formula: for `h₀ ≥ 0` and `V ≥ 0` on a common core,
`(e^{-(T/N)h₀} e^{-(T/N)V})^N ψ → e^{-T(h₀ \dot+ V)} ψ`.  That statement needs two inputs: a
strongly continuous contraction semigroup `S` for the form sum, and a second-order estimate on
one step.  This module proves the second half in complete generality, for an arbitrary real
Banach space and an arbitrary contraction semigroup, so that the form-sum instance is exactly
the analytic estimate and nothing else.

## Contents

* `norm_pow_sub_pow_le_of_contraction` — for contractions `P, Q` on a real Banach space,
  `‖P^n − Q^n‖ ≤ n ‖P − Q‖`.  This is the operator-norm telescoping that replaces the
  Banach-algebra `norm_pow_sub_pow_le` in the strong setting.
* `trotter_strong_of_contraction` — **Chernoff's product formula**: if `S` is a contraction
  semigroup (`S 0 = 1`, `S (s+t) = S s * S t`, `‖S t‖ ≤ 1`) and `E` is any family with
  `‖E t‖ ≤ 1` and `‖S s x − E s x‖ ≤ C s² ‖x‖` for `0 ≤ s ≤ T`, then
  `(E (T/N))^N x → S T x` in norm for every `x` and every `T ≥ 0`.

The `O(T²/N)` rate is explicit in the proof: the `N`-step error is bounded by
`N · C (T/N)² · ‖x‖ = C T²/N ‖x‖`.  Note what is *not* used: `S` need not be the exponential of
a bounded operator, so the theorem applies to the semigroup of an unbounded generator
(`ChapterNonnegSemigroup.semigroupS`) once the one-step estimate is available.

## Boundary

This is a reduction, not the form-sum theorem.  The one-step hypothesis `hstep` is exactly the
Duhamel estimate
`‖e^{-s(h₀+V)}x − e^{-sh₀}e^{-sV}x‖ ≤ C s² ‖x‖`,
which for nonnegative `h₀` and `V` follows from writing the difference as an integral of
commutators along the interpolation `u ↦ e^{-(s-u)h₀} e^{-u(h₀+V)}` and bounding it on the
domain of `h₀`.  That estimate — and the construction of the form-sum semigroup and the
identification of its generator with the form sum (Kato's theorem) — is **not** proved here.
The bounded case is fully covered by `ChapterTrotterProduct`; no midpoint/Weyl ordering,
measure or reflection-positivity claim is made.  Axioms are `propext`, `Classical.choice`,
`Quot.sound` only.
-/

noncomputable section

namespace BookProof.TrotterStrong

open Filter Topology
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- Powers of two contractions telescope in operator norm: `‖P^n − Q^n‖ ≤ n ‖P − Q‖`. -/
theorem norm_pow_sub_pow_le_of_contraction (P Q : X →L[ℝ] X) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (n : ℕ) : ‖P ^ n - Q ^ n‖ ≤ n * ‖P - Q‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hp : P ^ (k + 1) = P ^ k * P := pow_succ P k
      have hq : Q ^ (k + 1) = Q ^ k * Q := pow_succ Q k
      have hsplit : P ^ (k + 1) - Q ^ (k + 1) = P ^ k * (P - Q) + (P ^ k - Q ^ k) * Q := by
        rw [hp, hq]; noncomm_ring
      have hPk : ‖P ^ k‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp
        · exact (norm_pow_le' P h).trans (pow_le_one₀ (norm_nonneg P) hP)
      calc ‖P ^ (k + 1) - Q ^ (k + 1)‖
          = ‖P ^ k * (P - Q) + (P ^ k - Q ^ k) * Q‖ := by rw [hsplit]
        _ ≤ ‖P ^ k * (P - Q)‖ + ‖(P ^ k - Q ^ k) * Q‖ := norm_add_le _ _
        _ ≤ ‖P ^ k‖ * ‖P - Q‖ + ‖P ^ k - Q ^ k‖ * ‖Q‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ 1 * ‖P - Q‖ + (k * ‖P - Q‖) * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hPk le_rfl (norm_nonneg _) (by positivity)
            · exact mul_le_mul ih hQ (norm_nonneg _) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * ‖P - Q‖ := by push_cast; ring

/-- **Chernoff's product formula** (strong form, with the `O(1/N)` rate).  A contraction
semigroup is recovered as the strong limit of the `N`-fold product of any second-order
approximation to one step. -/
theorem trotter_strong_of_contraction (S E : ℝ → X →L[ℝ] X)
    (hS0 : S 0 = 1)
    (hmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hS : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ 1)
    (hE : ∀ t : ℝ, 0 ≤ t → ‖E t‖ ≤ 1)
    {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x : X, ‖S t x - E t x‖ ≤ C * t ^ 2 * ‖x‖)
    (x : X) :
    Tendsto (fun n : ℕ => ((E (T / (n : ℝ))) ^ n) x) atTop (𝓝 (S T x)) := by
  set ε : ℕ → ℝ := fun n => T / (n : ℝ) with hε
  have hTendsto : Tendsto (fun n : ℕ => C * T ^ 2 / (n : ℝ) * ‖x‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C * T ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * T ^ 2))
    simpa using h1.mul_const ‖x‖
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖S T x - ((E (ε n)) ^ n) x‖ ≤ C * T ^ 2 / (n : ℝ) * ‖x‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hε0 : 0 ≤ ε n := by rw [hε]; positivity
    have hSpow : (S (ε n)) ^ n = S T := by
      have hpow : ∀ m : ℕ, (S (ε n)) ^ m = S (m * ε n) := by
        intro m
        induction m with
        | zero => simpa using hS0.symm
        | succ k ih =>
            rw [pow_succ, ih]
            have hsum : ((k + 1 : ℕ) : ℝ) * ε n = (k : ℝ) * ε n + ε n := by
              push_cast; ring
            rw [hsum]
            exact (hmul ((k : ℝ) * ε n) (ε n) (by positivity) hε0).symm
      rw [hpow]
      congr 1
      rw [hε]
      field_simp
    have hεT : ε n ≤ T := by
      rw [hε]
      exact div_le_self hT (by exact_mod_cast hn)
    have hstepn : ‖S (ε n) - E (ε n)‖ ≤ C * (ε n) ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      simpa [mul_assoc] using hstep (ε n) hε0 hεT y
    calc ‖S T x - ((E (ε n)) ^ n) x‖
        = ‖(((S (ε n)) ^ n) - ((E (ε n)) ^ n)) x‖ := by rw [hSpow]; simp
      _ ≤ ‖((S (ε n)) ^ n) - ((E (ε n)) ^ n)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (n * ‖S (ε n) - E (ε n)‖) * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
          exact norm_pow_sub_pow_le_of_contraction _ _ (hS _ hε0) (hE _ hε0) n
      _ ≤ (n * (C * (ε n) ^ 2)) * ‖x‖ := by gcongr
      _ = C * T ^ 2 / (n : ℝ) * ‖x‖ := by
          rw [hε]; field_simp
  have hzero : Tendsto (fun n : ℕ => ‖S T x - ((E (ε n)) ^ n) x‖) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) hbound hTendsto
  have hconv : Tendsto (fun n : ℕ => S T x - ((E (ε n)) ^ n) x) atTop (𝓝 0) := by
    rwa [tendsto_zero_iff_norm_tendsto_zero]
  have := hconv.const_sub (S T x)
  simpa [sub_sub_cancel] using this

end BookProof.TrotterStrong
