import BookProof.MCMC.PosteriorDistillation

/-!
# Chapter PolicyDistillationReturn — distilled-policy return stability

This is packet **S5** of `pcnl.md`'s active S0–S6 work order.  Stage 5 distils an ensemble of
policies into one student.  This chapter prices what a per-state action-distribution error costs
in *rollout return*, and composes the price with S4's total-variation bound.

## Contents

* **§1, the MDP layer** — `expect π f s = Σ_a π(s,a) f a` is the one-step action expectation,
  `qFun r P V s a = r s a + Σ_{s'} P s a s' V s'` the action-value of a value function, and
  `val r P π n` the undiscounted `n`-step value by backward recursion.
* **§2, the one-step coupling estimate** — `tvAct p q s = ½ Σ_a |p(s,a) − q(s,a)|` is the action
  total variation, and **`abs_expect_diff_le`**: for rewards in `[0, B]` the one-step expectation
  difference is at most `B · tvAct`, by centring at `B/2` and using `Σ (p − q) = 0`.
* **§3, the return bound** — `qFun_abs_le`, `value_abs_le` (`|V_n| ≤ R n`) and
  **`value_diff_bound`**: under a uniform action-TV error `δ`,
  `|V^{π₁}_H(s) − V^{π₂}_H(s)| ≤ ½ R H (H + 1) δ` — the packet's coupling bound.
* **§4, the distilled student** — `distilled_return_bound` feeds S4's `tvFin_le_sqrt_kl` into §3,
  so the statewise return error of the distilled policy is at most
  `½ R H (H+1) √((KL(π₁(s)‖π₂(s)) + KL(π₂(s)‖π₁(s)))/4)`; **`distilled_return_bound_one_sided`**
  is the packet's own composition, using S4's sharp one-sided bound instead:
  `½ R H (H+1) √(KL(π₁(s)‖π₂(s))/2)`, i.e. the ensemble-to-student divergence alone.

## Scope

`U` for the coupling bound: it is a finite-horizon, undiscounted, finite-state/action statement
with rewards in `[0, R]` and exact probability vectors, and it is unconditional given those
hypotheses.  `B` for the return-to-practice reading: the bound prices *policy* error against the
ensemble policy, not optimality, and it consumes a uniform per-state TV budget `δ`; the
off-policy average-KL version additionally needs a reachability argument, which is not claimed.
-/

namespace BookProof.MCMC.PolicyDistillationReturn

open scoped BigOperators
open BookProof.MCMC.PacBayesBasin (klFin)

/-! ## §1. The MDP layer -/

/-- One-step action expectation under a stochastic policy. -/
noncomputable def expect {S A : Type*} [Fintype A] (π : S → A → ℝ) (f : A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * f a

/-- The action-value of a value function. -/
noncomputable def qFun {S A : Type*} [Fintype S] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (V : S → ℝ) (s : S) (a : A) : ℝ :=
  r s a + ∑ s', P s a s' * V s'

/-- The undiscounted finite-horizon value by backward recursion. -/
noncomputable def val {S A : Type*} [Fintype S] [Fintype A] (r : S → A → ℝ)
    (P : S → A → S → ℝ) (π : S → A → ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => expect π (fun a => qFun r P (val r P π n) s a) s

/-- The action-level total variation of two policies at a state. -/
noncomputable def tvAct {S A : Type*} [Fintype A] (p q : S → A → ℝ) (s : S) : ℝ :=
  (1 / 2) * ∑ a, |p s a - q s a|

/-! ## §2. The one-step coupling estimate -/

/-- **One-step coupling**: centring the reward at `B/2` turns the action-TV into the expectation
difference. -/
theorem abs_expect_diff_le {S A : Type*} [Fintype A] {p q : S → A → ℝ} {f : A → ℝ} {B : ℝ}
    {s : S} (hB : 0 ≤ B) (hp1 : ∑ a, p s a = 1) (hq1 : ∑ a, q s a = 1)
    (hf0 : ∀ a, 0 ≤ f a) (hfB : ∀ a, f a ≤ B) :
    |expect p f s - expect q f s| ≤ B * tvAct p q s := by
  have hsum0 : (∑ a, (p s a - q s a)) = 0 := by
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
  have hhalf : 0 ≤ B / 2 := by linarith
  have hsplit : (∑ a, (p s a * f a - q s a * f a))
      = ∑ a, ((p s a - q s a) * (f a - B / 2) + (p s a - q s a) * (B / 2)) :=
    Finset.sum_congr rfl (fun a _ => by ring)
  have hkey : expect p f s - expect q f s
      = ∑ a, (p s a - q s a) * (f a - B / 2) := by
    have h1 : expect p f s - expect q f s
        = ∑ a, (p s a * f a - q s a * f a) := by
      unfold expect
      rw [Finset.sum_sub_distrib]
    rw [h1, hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, add_zero]
  rw [hkey]
  have hbound : ∀ a, |(p s a - q s a) * (f a - B / 2)| ≤ |p s a - q s a| * (B / 2) := by
    intro a
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hf0 a, hfB a]
  calc |∑ a, (p s a - q s a) * (f a - B / 2)|
      ≤ ∑ a, |(p s a - q s a) * (f a - B / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |p s a - q s a| * (B / 2) := Finset.sum_le_sum (fun a _ => hbound a)
    _ = B * tvAct p q s := by
        rw [← Finset.sum_mul]
        unfold tvAct
        ring

/-! ## §3. The return bound -/

/-- Values are nonnegative when rewards are. -/
theorem val_nonneg {S A : Type*} [Fintype S] [Fintype A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) (hr0 : ∀ s a, 0 ≤ r s a) (hπ0 : ∀ s a, 0 ≤ π s a)
    (hP0 : ∀ s a s', 0 ≤ P s a s') : ∀ (n : ℕ) (s : S), 0 ≤ val r P π n s := by
  intro n
  induction n with
  | zero => intro s; simp [val]
  | succ n ih =>
      intro s
      unfold val expect
      refine Finset.sum_nonneg (fun a _ => mul_nonneg (hπ0 s a) ?_)
      refine add_nonneg (hr0 s a) (Finset.sum_nonneg (fun s' _ => ?_))
      exact mul_nonneg (hP0 s a s') (ih s')

/-- The action-value is bounded by the reward ceiling times the horizon. -/
theorem qFun_abs_le {S A : Type*} [Fintype S] {r : S → A → ℝ} {P : S → A → S → ℝ}
    {V : S → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) {n : ℕ}
    (hV : ∀ s', |V s'| ≤ R * n) (s : S) (a : A) : |qFun r P V s a| ≤ R * (n + 1) := by
  have hS : |∑ s', P s a s' * V s'| ≤ R * n := by
    calc |∑ s', P s a s' * V s'| ≤ ∑ s', |P s a s' * V s'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', P s a s' * (R * n) := by
          refine Finset.sum_le_sum (fun s' _ => ?_)
          rw [abs_mul, abs_of_nonneg (hP0 s a s')]
          exact mul_le_mul_of_nonneg_left (hV s') (hP0 s a s')
      _ = R * n := by rw [← Finset.sum_mul, hP1 s a, one_mul]
  have hr : |r s a| ≤ R := abs_le.2 ⟨by linarith [hr0 s a], hrR s a⟩
  unfold qFun
  calc |r s a + ∑ s', P s a s' * V s'| ≤ |r s a| + |∑ s', P s a s' * V s'| := abs_add_le _ _
    _ ≤ R + R * n := add_le_add hr hS
    _ = R * (n + 1) := by ring

/-- **The value function is bounded by the reward ceiling times the horizon.** -/
theorem value_abs_le {S A : Type*} [Fintype S] [Fintype A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) {R : ℝ} (hR : 0 ≤ R) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hπ0 : ∀ s a, 0 ≤ π s a) (hπ1 : ∀ s, ∑ a, π s a = 1)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) :
    ∀ (n : ℕ) (s : S), |val r P π n s| ≤ R * n := by
  intro n
  induction n with
  | zero => intro s; simp [val]
  | succ n ih =>
      intro s
      have hV := qFun_abs_le hR hr0 hrR hP0 hP1 ih
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      unfold val expect
      rw [hcast, abs_le]
      constructor
      · calc -(R * ((n : ℝ) + 1)) = ∑ a, π s a * (-(R * ((n : ℝ) + 1))) := by
              rw [← Finset.sum_mul, hπ1 s, one_mul]
          _ ≤ ∑ a, π s a * qFun r P (val r P π n) s a := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hV s a)).1])
                (hπ0 s a)
      · calc ∑ a, π s a * qFun r P (val r P π n) s a
              ≤ ∑ a, π s a * (R * ((n : ℝ) + 1)) := by
                refine Finset.sum_le_sum (fun a _ => ?_)
                exact mul_le_mul_of_nonneg_left ((abs_le.1 (hV s a)).2) (hπ0 s a)
          _ = R * ((n : ℝ) + 1) := by rw [← Finset.sum_mul, hπ1 s, one_mul]

/-- **The finite-horizon coupling bound**: a uniform action-TV error `δ` moves the `H`-step value
by at most `½ R H (H + 1) δ`. -/
theorem value_diff_bound {S A : Type*} [Fintype S] [Fintype A] {r : S → A → ℝ}
    {P : S → A → S → ℝ} {π₁ π₂ : S → A → ℝ} {R δ : ℝ} (hR : 0 ≤ R)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hπ₁0 : ∀ s a, 0 ≤ π₁ s a) (hπ₁1 : ∀ s, ∑ a, π₁ s a = 1)
    (hπ₂0 : ∀ s a, 0 ≤ π₂ s a) (hπ₂1 : ∀ s, ∑ a, π₂ s a = 1)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hδ0 : 0 ≤ δ) (hδ : ∀ s, tvAct π₁ π₂ s ≤ δ) :
    ∀ (n : ℕ) (s : S), |val r P π₁ n s - val r P π₂ n s| ≤ R * (n * (n + 1) / 2) * δ := by
  intro n
  induction n with
  | zero => intro s; simp [val]
  | succ n ih =>
      intro s
      set E : ℝ := R * ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ with hE
      have hE0 : 0 ≤ E := by rw [hE]; positivity
      have hV₂ := value_abs_le r P π₂ hR hr0 hrR hπ₂0 hπ₂1 hP0 hP1 n
      have hqd : ∀ a, |qFun r P (val r P π₁ n) s a - qFun r P (val r P π₂ n) s a| ≤ E := by
        intro a
        have hdiff : qFun r P (val r P π₁ n) s a - qFun r P (val r P π₂ n) s a
            = ∑ s', P s a s' * (val r P π₁ n s' - val r P π₂ n s') := by
          unfold qFun
          have hrw : r s a + ∑ s', P s a s' * val r P π₁ n s'
              - (r s a + ∑ s', P s a s' * val r P π₂ n s')
              = ∑ s', P s a s' * val r P π₁ n s' - ∑ s', P s a s' * val r P π₂ n s' := by
            ring
          rw [hrw, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun s' _ => by ring)
        rw [hdiff]
        calc |∑ s', P s a s' * (val r P π₁ n s' - val r P π₂ n s')|
            ≤ ∑ s', |P s a s' * (val r P π₁ n s' - val r P π₂ n s')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s', P s a s' * E := by
              refine Finset.sum_le_sum (fun s' _ => ?_)
              rw [abs_mul, abs_of_nonneg (hP0 s a s')]
              exact mul_le_mul_of_nonneg_left (ih s') (hP0 s a s')
          _ = E := by rw [← Finset.sum_mul, hP1 s a, one_mul]
      have hstep1 : |expect π₁ (fun a => qFun r P (val r P π₁ n) s a) s
          - expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s| ≤ E := by
        have hdiff : expect π₁ (fun a => qFun r P (val r P π₁ n) s a) s
            - expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s
            = expect π₁ (fun a => qFun r P (val r P π₁ n) s a
                - qFun r P (val r P π₂ n) s a) s := by
          unfold expect
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun a _ => by ring)
        rw [hdiff]
        unfold expect
        calc |∑ a, π₁ s a * (qFun r P (val r P π₁ n) s a - qFun r P (val r P π₂ n) s a)|
            ≤ ∑ a, |π₁ s a * (qFun r P (val r P π₁ n) s a
                - qFun r P (val r P π₂ n) s a)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, π₁ s a * E := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              rw [abs_mul, abs_of_nonneg (hπ₁0 s a)]
              exact mul_le_mul_of_nonneg_left (hqd a) (hπ₁0 s a)
          _ = E := by rw [← Finset.sum_mul, hπ₁1 s, one_mul]
      have hstep2 : |expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s
          - expect π₂ (fun a => qFun r P (val r P π₂ n) s a) s| ≤ R * (n + 1) * δ := by
        have hq₂ : ∀ a, |qFun r P (val r P π₂ n) s a| ≤ R * ((n : ℝ) + 1) := by
          intro a
          have h := qFun_abs_le hR hr0 hrR hP0 hP1 hV₂ s a
          push_cast at h ⊢
          exact h
        have hval₂ := val_nonneg r P π₂ hr0 hπ₂0 hP0 n
        have hQ0 : ∀ a, 0 ≤ qFun r P (val r P π₂ n) s a := by
          intro a
          unfold qFun
          exact add_nonneg (hr0 s a) (Finset.sum_nonneg (fun s' _ => mul_nonneg (hP0 s a s')
            (hval₂ s')))
        have hQB : ∀ a, qFun r P (val r P π₂ n) s a ≤ R * ((n : ℝ) + 1) :=
          fun a => (abs_le.1 (hq₂ a)).2
        have hB : 0 ≤ R * ((n : ℝ) + 1) := by positivity
        calc |expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s
              - expect π₂ (fun a => qFun r P (val r P π₂ n) s a) s|
            ≤ (R * ((n : ℝ) + 1)) * tvAct π₁ π₂ s :=
              abs_expect_diff_le hB (hπ₁1 s) (hπ₂1 s) hQ0 hQB
          _ ≤ (R * ((n : ℝ) + 1)) * δ :=
              mul_le_mul_of_nonneg_left (hδ s) (by positivity)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      unfold val
      rw [hcast]
      have hsplit : expect π₁ (fun a => qFun r P (val r P π₁ n) s a) s
            - expect π₂ (fun a => qFun r P (val r P π₂ n) s a) s
          = (expect π₁ (fun a => qFun r P (val r P π₁ n) s a) s
              - expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s)
            + (expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s
              - expect π₂ (fun a => qFun r P (val r P π₂ n) s a) s) := by ring
      rw [hsplit]
      calc |(expect π₁ (fun a => qFun r P (val r P π₁ n) s a) s
              - expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s)
            + (expect π₁ (fun a => qFun r P (val r P π₂ n) s a) s
              - expect π₂ (fun a => qFun r P (val r P π₂ n) s a) s)|
          ≤ E + R * ((n : ℝ) + 1) * δ := abs_add_le _ _ |>.trans (add_le_add hstep1 hstep2)
        _ = R * (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2) * δ := by rw [hE]; ring

/-! ## §4. The distilled student -/

/-- With `Fin n` actions, the action-TV is literally S4's `tvFin` on the action rows. -/
theorem tvAct_eq_tvFin {S : Type*} {n : ℕ} (p q : S → Fin n → ℝ) (s : S) :
    tvAct p q s = PosteriorDistillation.tvFin (p s) (q s) := rfl

/-- **The distilled-return bound.**  If every state's symmetric KL between the student's and the
ensemble's action rows has square root at most `K`, then the two `H`-step returns differ by at
most `½ R H (H+1) K` statewise. -/
theorem distilled_return_bound {S : Type*} [Fintype S] {n : ℕ} {r : S → Fin n → ℝ}
    {P : S → Fin n → S → ℝ} {π₁ π₂ : S → Fin n → ℝ} {R K : ℝ} (hR : 0 ≤ R) (hK0 : 0 ≤ K)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hπ₁0 : ∀ s a, 0 ≤ π₁ s a) (hπ₁1 : ∀ s, ∑ a, π₁ s a = 1)
    (hπ₂0 : ∀ s a, 0 ≤ π₂ s a) (hπ₂1 : ∀ s, ∑ a, π₂ s a = 1)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hπ₁pos : ∀ s a, 0 < π₁ s a) (hπ₂pos : ∀ s a, 0 < π₂ s a)
    (hbudget : ∀ s, Real.sqrt ((klFin (π₁ s) (π₂ s) + klFin (π₂ s) (π₁ s)) / 4) ≤ K)
    (H : ℕ) (s : S) :
    |val r P π₁ H s - val r P π₂ H s| ≤ R * (H * (H + 1) / 2) * K := by
  refine value_diff_bound hR hr0 hrR hπ₁0 hπ₁1 hπ₂0 hπ₂1 hP0 hP1 hK0 ?_ H s
  intro s'
  rw [tvAct_eq_tvFin]
  exact le_trans (PosteriorDistillation.tvFin_le_sqrt_kl (fun a => hπ₁pos s' a)
    (fun a => hπ₂pos s' a) (hπ₁1 s') (hπ₂1 s')) (hbudget s')

/-- **The distilled-return bound, one-sided.**  The packet's own composition: a budget on
`√(KL(π₁‖π₂)/2)` — the ensemble-to-student divergence alone, by S4's sharp Pinsker inequality —
costs at most `½ R H (H+1) K` in return. -/
theorem distilled_return_bound_one_sided {S : Type*} [Fintype S] {n : ℕ} {r : S → Fin n → ℝ}
    {P : S → Fin n → S → ℝ} {π₁ π₂ : S → Fin n → ℝ} {R K : ℝ} (hR : 0 ≤ R) (hK0 : 0 ≤ K)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hπ₁0 : ∀ s a, 0 ≤ π₁ s a) (hπ₁1 : ∀ s, ∑ a, π₁ s a = 1)
    (hπ₂0 : ∀ s a, 0 ≤ π₂ s a) (hπ₂1 : ∀ s, ∑ a, π₂ s a = 1)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hπ₁pos : ∀ s a, 0 < π₁ s a) (hπ₂pos : ∀ s a, 0 < π₂ s a)
    (hbudget : ∀ s, Real.sqrt (klFin (π₁ s) (π₂ s) / 2) ≤ K)
    (H : ℕ) (s : S) :
    |val r P π₁ H s - val r P π₂ H s| ≤ R * (H * (H + 1) / 2) * K := by
  refine value_diff_bound hR hr0 hrR hπ₁0 hπ₁1 hπ₂0 hπ₂1 hP0 hP1 hK0 ?_ H s
  intro s'
  rw [tvAct_eq_tvFin]
  exact le_trans (PosteriorDistillation.tvFin_le_sqrt_half_kl (fun a => hπ₁pos s' a)
    (fun a => hπ₂pos s' a) (hπ₁1 s') (hπ₂1 s')) (hbudget s')

/-! ## §5. Off-policy reachability weights -/

/-- Push a state weight one step forward through a policy and a kernel. -/
noncomputable def pushW {S A : Type*} [Fintype S] [Fintype A] (π : S → A → ℝ)
    (P : S → A → S → ℝ) (w : S → ℝ) : S → ℝ :=
  fun σ' => ∑ σ, w σ * ∑ a, π σ a * P σ a σ'

/-- Pushed weights stay nonnegative. -/
theorem pushW_nonneg {S A : Type*} [Fintype S] [Fintype A] {π : S → A → ℝ}
    {P : S → A → S → ℝ} {w : S → ℝ} (hπ0 : ∀ s a, 0 ≤ π s a)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hw : ∀ σ, 0 ≤ w σ) :
    ∀ σ', 0 ≤ pushW π P w σ' := by
  intro σ'
  refine Finset.sum_nonneg (fun σ _ => mul_nonneg (hw σ) ?_)
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hπ0 σ a) (hP0 σ a σ'))

/-- Pushing preserves the total mass of a weight vector. -/
theorem pushW_sum {S A : Type*} [Fintype S] [Fintype A] {π : S → A → ℝ}
    {P : S → A → S → ℝ} {w : S → ℝ} (hπ1 : ∀ s, ∑ a, π s a = 1)
    (hP1 : ∀ s a, ∑ s', P s a s' = 1) :
    (∑ σ', pushW π P w σ') = ∑ σ, w σ := by
  unfold pushW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hinner : (∑ σ', ∑ a, π σ a * P σ a σ') = 1 := by
    rw [Finset.sum_comm]
    calc ∑ a, ∑ σ', π σ a * P σ a σ'
        = ∑ a, π σ a * ∑ σ', P σ a σ' := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ a, π σ a := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hP1 σ a, mul_one]
      _ = 1 := hπ1 σ
  rw [← Finset.mul_sum, hinner, mul_one]

/-- Iterating the push preserves the total mass. -/
theorem pushW_iterate_sum {S A : Type*} [Fintype S] [Fintype A] {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ1 : ∀ s, ∑ a, π s a = 1) (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (w0 : S → ℝ) : ∀ t, (∑ σ, ((pushW π P)^[t]) w0 σ) = ∑ σ, w0 σ
  | 0 => by simp
  | t + 1 => by
      rw [Function.iterate_succ_apply', pushW_sum hπ1 hP1, pushW_iterate_sum hπ1 hP1 w0 t]

/-- The weighted next-state sum is the pushed weight applied to the value error. -/
theorem weighted_transfer {S A : Type*} [Fintype S] [Fintype A] (π : S → A → ℝ)
    (P : S → A → S → ℝ) (w W : S → ℝ) :
    (∑ σ, w σ * ∑ a, π σ a * ∑ σ', P σ a σ' * W σ')
      = ∑ σ', pushW π P w σ' * W σ' := by
  have hA : ∀ σ, (∑ a, π σ a * ∑ σ', P σ a σ' * W σ')
      = ∑ a, ∑ σ', π σ a * (P σ a σ' * W σ') := by
    intro σ
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have h1 : ∀ σ, w σ * ∑ a, π σ a * ∑ σ', P σ a σ' * W σ'
      = ∑ σ', (w σ * ∑ a, π σ a * P σ a σ') * W σ' := by
    intro σ
    calc w σ * ∑ a, π σ a * ∑ σ', P σ a σ' * W σ'
        = w σ * ∑ a, ∑ σ', π σ a * (P σ a σ' * W σ') := by rw [hA σ]
      _ = ∑ a, w σ * ∑ σ', π σ a * (P σ a σ' * W σ') := by rw [Finset.mul_sum]
      _ = ∑ a, ∑ σ', w σ * (π σ a * (P σ a σ' * W σ')) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ σ', ∑ a, w σ * (π σ a * (P σ a σ' * W σ')) := Finset.sum_comm
      _ = ∑ σ', (w σ * ∑ a, π σ a * P σ a σ') * W σ' := by
          refine Finset.sum_congr rfl (fun σ' _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun a _ => by ring)
  simp only [h1]
  rw [Finset.sum_comm]
  unfold pushW
  refine Finset.sum_congr rfl (fun σ' _ => ?_)
  rw [← Finset.sum_mul]

/-- **The reachability-weighted coupling bound.**  The `w₀`-average value error is controlled by
the action-TV along the *visit* weights `(pushW π₁ P)^t w₀`, not by a statewise bound. -/
theorem value_diff_bound_reach {S A : Type*} [Fintype S] [Fintype A] {r : S → A → ℝ}
    {P : S → A → S → ℝ} {π₁ π₂ : S → A → ℝ} {R δ : ℝ} (hR : 0 ≤ R)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hπ₁0 : ∀ s a, 0 ≤ π₁ s a) (hπ₁1 : ∀ s, ∑ a, π₁ s a = 1)
    (hπ₂0 : ∀ s a, 0 ≤ π₂ s a) (hπ₂1 : ∀ s, ∑ a, π₂ s a = 1)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {w0 : S → ℝ} (hw0 : ∀ σ, 0 ≤ w0 σ)
    (hreach : ∀ t, (∑ σ, ((pushW π₁ P)^[t]) w0 σ * tvAct π₁ π₂ σ) ≤ δ) :
    ∀ n, (∑ σ, w0 σ * |val r P π₁ n σ - val r P π₂ n σ|)
      ≤ R * ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ := by
  have hwT : ∀ (t : ℕ) (σ : S), 0 ≤ ((pushW π₁ P)^[t]) w0 σ := by
    intro t
    induction t with
    | zero => simpa using hw0
    | succ t ih => intro σ; simpa [Function.iterate_succ_apply'] using pushW_nonneg hπ₁0 hP0 ih σ
  -- the weighted error at horizon `n` starting from the `t`-th visit weight
  have key : ∀ n t, (∑ σ, ((pushW π₁ P)^[t]) w0 σ
      * |val r P π₁ n σ - val r P π₂ n σ|) ≤ R * ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ := by
    intro n
    induction n with
    | zero => intro t; simp [val]
    | succ n ih =>
        intro t
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
        set w : S → ℝ := ((pushW π₁ P)^[t]) w0 with hwdef
        have hw : ∀ σ, 0 ≤ w σ := hwT t
        have hqc : ∀ σ a, |qFun r P (val r P π₂ n) σ a| ≤ R * ((n : ℝ) + 1) := fun σ a =>
          qFun_abs_le hR hr0 hrR hP0 hP1
            (value_abs_le r P π₂ hR hr0 hrR hπ₂0 hπ₂1 hP0 hP1 n) σ a
        have hval₂ := val_nonneg r P π₂ hr0 hπ₂0 hP0 n
        -- the per-state one-step bound
        have hstep : ∀ σ, |val r P π₁ (n + 1) σ - val r P π₂ (n + 1) σ|
            ≤ (∑ a, π₁ σ a * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|)
              + R * ((n : ℝ) + 1) * tvAct π₁ π₂ σ := by
          intro σ
          have hconv : ∀ a, qFun r P (val r P π₁ n) σ a - qFun r P (val r P π₂ n) σ a
              = ∑ σ', P σ a σ' * (val r P π₁ n σ' - val r P π₂ n σ') := by
            intro a
            unfold qFun
            have hrw : r σ a + ∑ σ', P σ a σ' * val r P π₁ n σ'
                - (r σ a + ∑ σ', P σ a σ' * val r P π₂ n σ')
                = ∑ σ', P σ a σ' * val r P π₁ n σ'
                  - ∑ σ', P σ a σ' * val r P π₂ n σ' := by ring
            rw [hrw, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun σ' _ => by ring)
          have hq : ∀ a, |qFun r P (val r P π₁ n) σ a - qFun r P (val r P π₂ n) σ a|
              ≤ ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'| := by
            intro a
            rw [hconv a]
            calc |∑ σ', P σ a σ' * (val r P π₁ n σ' - val r P π₂ n σ')|
                ≤ ∑ σ', |P σ a σ' * (val r P π₁ n σ' - val r P π₂ n σ')| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'| := by
                  refine Finset.sum_congr rfl (fun σ' _ => ?_)
                  rw [abs_mul, abs_of_nonneg (hP0 σ a σ')]
          have hfirst : |(∑ a, π₁ σ a * qFun r P (val r P π₁ n) σ a)
              - (∑ a, π₁ σ a * qFun r P (val r P π₂ n) σ a)|
              ≤ ∑ a, π₁ σ a * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'| := by
            have hd : (∑ a, π₁ σ a * qFun r P (val r P π₁ n) σ a)
                - (∑ a, π₁ σ a * qFun r P (val r P π₂ n) σ a)
                = ∑ a, π₁ σ a * (qFun r P (val r P π₁ n) σ a
                  - qFun r P (val r P π₂ n) σ a) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun a _ => by ring)
            rw [hd]
            calc |∑ a, π₁ σ a * (qFun r P (val r P π₁ n) σ a - qFun r P (val r P π₂ n) σ a)|
                ≤ ∑ a, |π₁ σ a * (qFun r P (val r P π₁ n) σ a
                    - qFun r P (val r P π₂ n) σ a)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ a, π₁ σ a * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'| := by
                  refine Finset.sum_le_sum (fun a _ => ?_)
                  rw [abs_mul, abs_of_nonneg (hπ₁0 σ a)]
                  exact mul_le_mul_of_nonneg_left (hq a) (hπ₁0 σ a)
          have hsecond : |(∑ a, π₁ σ a * qFun r P (val r P π₂ n) σ a)
              - (∑ a, π₂ σ a * qFun r P (val r P π₂ n) σ a)|
              ≤ R * ((n : ℝ) + 1) * tvAct π₁ π₂ σ := by
            have hB : 0 ≤ R * ((n : ℝ) + 1) := by positivity
            have hQ0 : ∀ a, 0 ≤ qFun r P (val r P π₂ n) σ a := by
              intro a
              unfold qFun
              exact add_nonneg (hr0 σ a) (Finset.sum_nonneg (fun σ' _ =>
                mul_nonneg (hP0 σ a σ') (hval₂ σ')))
            have hQB : ∀ a, qFun r P (val r P π₂ n) σ a ≤ R * ((n : ℝ) + 1) :=
              fun a => (abs_le.1 (hqc σ a)).2
            have := abs_expect_diff_le (p := π₁) (q := π₂)
              (f := fun a => qFun r P (val r P π₂ n) σ a) (B := R * ((n : ℝ) + 1))
              (s := σ) hB (hπ₁1 σ) (hπ₂1 σ) hQ0 hQB
            simpa [expect] using this
          have hsplit : (∑ a, π₁ σ a * qFun r P (val r P π₁ n) σ a)
              - (∑ a, π₂ σ a * qFun r P (val r P π₂ n) σ a)
              = ((∑ a, π₁ σ a * qFun r P (val r P π₁ n) σ a)
                  - (∑ a, π₁ σ a * qFun r P (val r P π₂ n) σ a))
                + ((∑ a, π₁ σ a * qFun r P (val r P π₂ n) σ a)
                  - (∑ a, π₂ σ a * qFun r P (val r P π₂ n) σ a)) := by ring
          change |expect π₁ (fun a => qFun r P (val r P π₁ n) σ a) σ
              - expect π₂ (fun a => qFun r P (val r P π₂ n) σ a) σ| ≤ _
          simp only [expect]
          rw [hsplit]
          exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)
        -- weight the per-state bound and push the weight
        have hmul : (∑ σ, w σ * |val r P π₁ (n + 1) σ - val r P π₂ (n + 1) σ|)
            ≤ ∑ σ, w σ * ((∑ a, π₁ σ a
                * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|)
              + R * ((n : ℝ) + 1) * tvAct π₁ π₂ σ) :=
          Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hstep σ) (hw σ))
        have hsplit_sum : (∑ σ, w σ * ((∑ a, π₁ σ a
                * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|)
              + R * ((n : ℝ) + 1) * tvAct π₁ π₂ σ))
            = (∑ σ, w σ * ∑ a, π₁ σ a
                * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|)
              + R * ((n : ℝ) + 1) * (∑ σ, w σ * tvAct π₁ π₂ σ) := by
          have hpt : ∀ σ, w σ * ((∑ a, π₁ σ a
                * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|)
              + R * ((n : ℝ) + 1) * tvAct π₁ π₂ σ)
              = w σ * ∑ a, π₁ σ a
                  * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|
                + R * ((n : ℝ) + 1) * (w σ * tvAct π₁ π₂ σ) := by
            intro σ
            ring
          simp only [hpt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpush : (∑ σ, w σ * ∑ a, π₁ σ a
              * ∑ σ', P σ a σ' * |val r P π₁ n σ' - val r P π₂ n σ'|)
            = ∑ σ, ((pushW π₁ P)^[t + 1]) w0 σ * |val r P π₁ n σ - val r P π₂ n σ| := by
          rw [weighted_transfer, hwdef, Function.iterate_succ_apply']
        have hbias : R * ((n : ℝ) + 1) * (∑ σ, w σ * tvAct π₁ π₂ σ)
            ≤ R * ((n : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_left (hreach t) (by positivity)
        have hfin : R * ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ + R * ((n : ℝ) + 1) * δ
            = R * (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2) * δ := by ring
        have hih := ih (t + 1)
        linarith [hmul, hsplit_sum, hpush, hbias, hfin, hih]
  intro n
  simpa using key n 0

/-- **Average-KL link for reachability weights**: the weighted action-TV is at most the square
root of the weighted symmetric half-KL. -/
theorem avg_tv_le_sqrt_avg_kl {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i ≤ 1) {n : ℕ} (p q : ι → Fin n → ℝ) (hp : ∀ i j, 0 < p i j)
    (hq : ∀ i j, 0 < q i j) (hp1 : ∀ i, ∑ j, p i j = 1) (hq1 : ∀ i, ∑ j, q i j = 1) :
    (∑ i, w i * PosteriorDistillation.tvFin (p i) (q i))
      ≤ Real.sqrt (∑ i, w i
          * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) := by
  have hk0 : ∀ i, 0 ≤ (klFin (p i) (q i) + klFin (q i) (p i)) / 4 := by
    intro i
    have h1 := PosteriorDistillation.klFin_nonneg (fun j => hp i j) (fun j => hq i j)
      (hp1 i) (hq1 i)
    have h2 := PosteriorDistillation.klFin_nonneg (fun j => hq i j) (fun j => hp i j)
      (hq1 i) (hp1 i)
    linarith
  have htv : ∀ i, PosteriorDistillation.tvFin (p i) (q i)
      ≤ Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) :=
    fun i => PosteriorDistillation.tvFin_le_sqrt_kl (fun j => hp i j) (fun j => hq i j)
      (hp1 i) (hq1 i)
  have hstep : (∑ i, w i * PosteriorDistillation.tvFin (p i) (q i))
      ≤ ∑ i, w i * Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (htv i) (hw0 i))
  have hcs : (∑ i, w i * Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) ^ 2
      ≤ (∑ i, w i) * (∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i => Real.sqrt (w i))
      (g := fun i => Real.sqrt (w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)))
    calc (∑ i, w i * Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) ^ 2
        = (∑ i, Real.sqrt (w i) * Real.sqrt (w i
            * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4))) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hsq : w i = Real.sqrt (w i) * Real.sqrt (w i) := by
            conv_lhs => rw [← Real.sq_sqrt (hw0 i)]
            ring
          have hk : Real.sqrt (w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4))
              = Real.sqrt (w i) * Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) :=
            Real.sqrt_mul (hw0 i) _
          calc w i * Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)
              = (Real.sqrt (w i) * Real.sqrt (w i))
                  * Real.sqrt ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) := by
                conv_lhs => rw [hsq]
            _ = Real.sqrt (w i) * Real.sqrt (w i
                  * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) := by
                rw [hk]; ring
      _ ≤ (∑ i, Real.sqrt (w i) ^ 2) * (∑ i, Real.sqrt (w i
            * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) ^ 2) := h
      _ = (∑ i, w i) * (∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) := by
          congr 1
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            exact Real.sq_sqrt (hw0 i)
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            exact Real.sq_sqrt (mul_nonneg (hw0 i) (hk0 i))
  have hprod : (∑ i, w i) * (∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4))
      ≤ ∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) := by
    have hk : (0 : ℝ) ≤ ∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) (hk0 i))
    calc (∑ i, w i) * (∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4))
        ≤ 1 * (∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4)) :=
          mul_le_mul_of_nonneg_right hw1 hk
      _ = ∑ i, w i * ((klFin (p i) (q i) + klFin (q i) (p i)) / 4) := one_mul _
  exact hstep.trans (Real.le_sqrt_of_sq_le (hcs.trans hprod))

/-- **The off-policy distilled-return bound.**  Only the *visit* weights matter: if the weighted
symmetric half-KL along the student's own reachability distribution `(pushW π₁ P)^t w₀` is at most
`K` at every step, the `w₀`-average return error over the horizon is at most `½ R H (H+1) √K`.
Taking `w₀` a point mass recovers the statewise statement with the KL averaged over visits. -/
theorem distilled_return_bound_offpolicy {S : Type*} [Fintype S] {n : ℕ} {r : S → Fin n → ℝ}
    {P : S → Fin n → S → ℝ} {π₁ π₂ : S → Fin n → ℝ} {R K : ℝ} (hR : 0 ≤ R)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hπ₁0 : ∀ s a, 0 ≤ π₁ s a) (hπ₁1 : ∀ s, ∑ a, π₁ s a = 1)
    (hπ₂0 : ∀ s a, 0 ≤ π₂ s a) (hπ₂1 : ∀ s, ∑ a, π₂ s a = 1)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hπ₁pos : ∀ s a, 0 < π₁ s a) (hπ₂pos : ∀ s a, 0 < π₂ s a)
    {w0 : S → ℝ} (hw0 : ∀ σ, 0 ≤ w0 σ) (hw1 : ∑ σ, w0 σ ≤ 1)
    (hreachKL : ∀ t, (∑ σ, ((pushW π₁ P)^[t]) w0 σ
        * ((klFin (π₁ σ) (π₂ σ) + klFin (π₂ σ) (π₁ σ)) / 4)) ≤ K) (H : ℕ) :
    (∑ σ, w0 σ * |val r P π₁ H σ - val r P π₂ H σ|)
      ≤ R * (H * (H + 1) / 2) * Real.sqrt K := by
  refine value_diff_bound_reach (δ := Real.sqrt K) hR hr0 hrR hπ₁0 hπ₁1 hπ₂0 hπ₂1 hP0 hP1
    hw0 ?_ H
  intro t
  have hw : ∀ σ, 0 ≤ ((pushW π₁ P)^[t]) w0 σ := by
    induction t with
    | zero => simpa using hw0
    | succ t' iht =>
        intro σ
        simpa [Function.iterate_succ_apply'] using pushW_nonneg hπ₁0 hP0 iht σ
  have havg := avg_tv_le_sqrt_avg_kl (((pushW π₁ P)^[t]) w0) hw
    ((pushW_iterate_sum hπ₁1 hP1 w0 t).le.trans hw1) π₁ π₂ hπ₁pos hπ₂pos hπ₁1 hπ₂1
  have hsum : (∑ σ, ((pushW π₁ P)^[t]) w0 σ * tvAct π₁ π₂ σ)
      = ∑ σ, ((pushW π₁ P)^[t]) w0 σ * PosteriorDistillation.tvFin (π₁ σ) (π₂ σ) := by
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [tvAct_eq_tvFin]
  rw [hsum]
  exact le_trans havg (Real.sqrt_le_sqrt (hreachKL t))

end BookProof.MCMC.PolicyDistillationReturn
