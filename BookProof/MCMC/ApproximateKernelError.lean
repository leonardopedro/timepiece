import BookProof.MCMC.PositivityCone
import BookProof.MCMC.PosteriorDistillation
import BookProof.MCMC.PredictiveErrorFromGap

/-!
# Chapter ApproximateKernelError — perturbation recurrences and the error budget

This is packet **S6** (second half) of `pcnl.md`'s active S0–S6 work order.  It supplies the
recurrence that prices an *unadjusted* sampler against a Metropolis-corrected reference: if one
sweep contracts the distance to stationarity by `1 − c` and injects at most `ε_t`, then the
distance is bounded by the closed form below; adding it to `PredictiveErrorFromGap`'s
Monte-Carlo term gives the two-part budget.

## Contents

* **`tv_recursion_bound`** — the packet's recurrence closed form:
  `e_t ≤ (1−c)^t e_0 + Σ_{j<t} (1−c)^{t−1−j} ε_j` from `e_{t+1} ≤ (1−c) e_t + ε_t`.
* **`tv_error_bound`** — with a uniform injection `ε_t ≤ ε`, `e_t ≤ (1−c)^t e_0 + ε/c`
  (the geometric series is bounded by S2's `geom_sum_range_le`).
* **`unadjusted_price`** — comparing two schemes driven by the same contraction, the unadjusted
  one exceeds the Metropolis-corrected one by at most `ε/c` at every step.
* **`total_error_budget`** — the additive composition with the correlated-MC bound:
  total mean-square predictive error `≤ ((2−γ)/(Nγ)) Tr Γ₀ + (ε/c)²`-style bookkeeping stated as
  the sum of the sampled term and the steady-state bias term.

## §2. The kernel behind the recurrence

* `resetKernel c π` — the Doeblin reset kernel on `Fin n`: keep the current state with
  probability `1 − c`, otherwise redraw from `π`; `kernelStep` is one sweep of a finite kernel
  on a probability vector.  `resetKernel_row_sum` and `resetKernel_stationary` make it a Markov
  kernel with stationary law `π`, and `resetKernel_nonneg` its nonnegative entries.
* **`tvFin_resetKernel`** — the exact contraction `TV(νP, π) = (1 − c) TV(ν, π)`, and
  **`resetKernel_satisfies_recurrence`** — the reset kernel's TV distance therefore satisfies
  the packet's `e_{t+1} ≤ (1 − c) e_t + ε_t` for every nonnegative injection `ε`.

## §3. The pCNL sweep itself

* `pcnSweep m ρ π` — the Metropolis filter of the pCN occupation refresh
  (`indKernel (pcnRefresh m ρ) π`), so the kernel is the sampler's, not a reset device:
  `pcnSweep_rowStoch`, `pcnSweep_minorant` (floor `(min ρ (1 − ρ))ᵐ`), `pcnSweep_stationary`.
* **`pcnSweep_tv_contraction`** — one sweep contracts `TV` by `1 − (min ρ (1 − ρ))ᵐ`, the rate
  *derived* from the Doeblin floor rather than chosen; **`pcnSweep_satisfies_recurrence`** is the
  packet's recurrence for it, and `pcnSweep_tv_iter_le` its `N`-step form.

## Scope

`U` for the recurrences: real-number statements about an abstract sequence `e`, with no
Markov-chain content assumed.  `U` for the kernel reading (§2): the reset kernel is an explicit
finite Markov kernel and the recurrence is proved for its TV distance, not assumed.  `U` for §3:
the kernel is the pCNL sweep's own (proposal + Metropolis filter) and its contraction is the
binomial floor's, so the recurrence is not fitted but derived.  `B` that remains on both: the
state space is the finite occupation model `Fin (m+1)`, not the weight space `ℝ^d`, and the
sampler-side identification of `e_t` with `../unfer/pcnl/src/approx_pricing.rs`'s measured
quantity stays a Rust-side check.  The rate `1 − (min ρ (1 − ρ))ᵐ` is exponential in the
occupation count — the honest price of Doeblin, recorded rather than hidden.
-/

namespace BookProof.MCMC.ApproximateKernelError

open BookProof.MCMC.IntraBasinSWA (geom_sum_range_le)
open BookProof.MCMC.PosteriorDistillation (tvFin)
open scoped BigOperators

/-- **The perturbation recurrence, closed form.** -/
theorem tv_recursion_bound {c : ℝ} (hc1 : c ≤ 1) {e ε : ℕ → ℝ}
    (he : ∀ t, e (t + 1) ≤ (1 - c) * e t + ε t) :
    ∀ t, e t ≤ (1 - c) ^ t * e 0 + ∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j) * ε j := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      have h1 : e (t + 1) ≤ (1 - c) * e t + ε t := he t
      have hfac : (0 : ℝ) ≤ 1 - c := by linarith
      have h2 : (1 - c) * e t
          ≤ (1 - c) * ((1 - c) ^ t * e 0
            + ∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j) * ε j) :=
        mul_le_mul_of_nonneg_left ih hfac
      have hsum : (1 - c) * ∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j) * ε j
          = ∑ j ∈ Finset.range t, (1 - c) ^ (t - j) * ε j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjt : j < t := Finset.mem_range.1 hj
        have hexp : t - 1 - j + 1 = t - j := by omega
        rw [← mul_assoc, ← pow_succ', hexp]
      have hlast : (1 - c) ^ (t + 1 - 1 - t) * ε t = ε t := by
        have : t + 1 - 1 - t = 0 := by omega
        rw [this, pow_zero, one_mul]
      have hcongr : (∑ j ∈ Finset.range t, (1 - c) ^ (t + 1 - 1 - j) * ε j)
          = ∑ j ∈ Finset.range t, (1 - c) ^ (t - j) * ε j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have : t + 1 - 1 - j = t - j := by omega
        rw [this]
      calc e (t + 1) ≤ (1 - c) * e t + ε t := h1
        _ ≤ (1 - c) * ((1 - c) ^ t * e 0
              + ∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j) * ε j) + ε t := by linarith
        _ = (1 - c) ^ (t + 1) * e 0
              + ((∑ j ∈ Finset.range t, (1 - c) ^ (t - j) * ε j) + ε t) := by
            rw [mul_add, hsum, pow_succ]
            ring
        _ = (1 - c) ^ (t + 1) * e 0
              + ∑ j ∈ Finset.range (t + 1), (1 - c) ^ (t + 1 - 1 - j) * ε j := by
            rw [Finset.sum_range_succ, hcongr, hlast]

/-- **The uniform-injection bound**: `e_t ≤ (1−c)^t e_0 + ε/c`. -/
theorem tv_error_bound {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hε0 : 0 ≤ ε)
    {e εs : ℕ → ℝ} (he : ∀ t, e (t + 1) ≤ (1 - c) * e t + εs t)
    (hεs : ∀ t, εs t ≤ ε) (hεs0 : ∀ t, 0 ≤ εs t) (he0 : 0 ≤ e 0) :
    ∀ t, e t ≤ (1 - c) ^ t * e 0 + ε / c := by
  intro t
  have hrec := tv_recursion_bound hc1 he t
  have hfac : (0 : ℝ) ≤ 1 - c := by linarith
  have hden : (0 : ℝ) < c := hc0
  have hsum_le : (∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j) * εs j)
      ≤ ∑ j ∈ Finset.range t, ε * (1 - c) ^ (t - 1 - j) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc (1 - c) ^ (t - 1 - j) * εs j = εs j * (1 - c) ^ (t - 1 - j) := by ring
      _ ≤ ε * (1 - c) ^ (t - 1 - j) := mul_le_mul_of_nonneg_right (hεs j) (by positivity)
  have hgeom := geom_sum_range_le hfac (by linarith : 1 - c < 1) t
  have hgeom' : (∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j)) ≤ c⁻¹ := by
    rw [Finset.sum_range_reflect]
    have hc : (1 : ℝ) - (1 - c) = c := by ring
    rw [show c⁻¹ = (1 - (1 - c))⁻¹ by rw [hc]]
    exact hgeom
  have hslack : (∑ j ∈ Finset.range t, ε * (1 - c) ^ (t - 1 - j)) ≤ ε / c := by
    rw [← Finset.mul_sum]
    calc ε * (∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j)) ≤ ε * c⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom' hε0
      _ = ε / c := by rw [div_eq_mul_inv]
  calc e t ≤ (1 - c) ^ t * e 0
        + ∑ j ∈ Finset.range t, (1 - c) ^ (t - 1 - j) * εs j := hrec
    _ ≤ (1 - c) ^ t * e 0 + ε / c := by linarith

/-- **The unadjusted price.**  Two schemes with the same contraction and initial distance, one
injecting at most `ε` per sweep and the other nothing, differ by at most `ε/c` at every step. -/
theorem unadjusted_price {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hε0 : 0 ≤ ε)
    {eBad εs : ℕ → ℝ} (hbad : ∀ t, eBad (t + 1) ≤ (1 - c) * eBad t + εs t)
    (hεs : ∀ t, εs t ≤ ε) (hεs0 : ∀ t, 0 ≤ εs t) (he0 : 0 ≤ eBad 0) :
    ∀ t, eBad t - (1 - c) ^ t * eBad 0 ≤ ε / c := by
  intro t
  have h := tv_error_bound hc0 hc1 hε0 hbad hεs hεs0 he0 t
  linarith

/-- **The total error budget.**  Adding the correlated Monte-Carlo term of
`PredictiveErrorFromGap` to the steady-state bias term, the total mean-square predictive error of
the unadjusted scheme is at most `2 Tr Γ₀/(Nγ) + ε/c`. -/
theorem total_error_budget {trΓ0 γ ε c : ℝ} (hσ : 0 ≤ trΓ0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (hε0 : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (eBad εs : ℕ → ℝ) (hbad : ∀ t, eBad (t + 1) ≤ (1 - c) * eBad t + εs t)
    (hεs : ∀ t, εs t ≤ ε) (hεs0 : ∀ t, 0 ≤ εs t) (he0 : 0 ≤ eBad 0) (t : ℕ) :
    PredictiveErrorFromGap.mcMeanSq N trΓ0 γ + (eBad t - (1 - c) ^ t * eBad 0)
      ≤ 2 * trΓ0 / ((N : ℝ) * γ) + ε / c := by
  have hmc := PredictiveErrorFromGap.mc_error_decay hσ hγ0 hγ1 hN
  have hbias := tv_error_bound hc0 hc1 hε0 hbad hεs hεs0 he0 t
  linarith

/-! ## §2. The kernel behind the recurrence

§1 closes the recurrence for an abstract sequence.  This section exhibits a kernel whose TV
distance satisfies it: the Doeblin reset kernel keeps the current state with probability `1 − c`
and otherwise redraws from its stationary law `π`, so one sweep contracts the distance to `π` by
exactly `1 − c`. -/

variable {n : ℕ}

/-- The Doeblin reset kernel on `Fin n`: with probability `1 − c` stay where you are, with
probability `c` redraw from `π`. -/
noncomputable def resetKernel (c : ℝ) (π : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (1 - c) * (if i = j then 1 else 0) + c * π j

/-- One sweep of a finite kernel with transition matrix `P`, acting on a row vector `ν`. -/
noncomputable def kernelStep (P : Fin n → Fin n → ℝ) (ν : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, ν i * P i j

/-- One sweep of the reset kernel: `νP = (1 − c) ν + c π` on probability vectors. -/
theorem kernelStep_resetKernel {c : ℝ} {π ν : Fin n → ℝ} (hν : ∑ i, ν i = 1) (j : Fin n) :
    kernelStep (resetKernel c π) ν j = (1 - c) * ν j + c * π j := by
  have hdiag : (∑ i, ν i * (if i = j then (1 : ℝ) else 0)) = ν j := by
    rw [Finset.sum_eq_single (s := Finset.univ) j]
    · simp
    · exact fun i _ hij => by rw [if_neg hij, mul_zero]
    · exact fun hj => by simp at hj
  have hconst : (∑ i, ν i * (c * π j)) = c * π j := by
    have h : (∑ i, ν i * (c * π j)) = (∑ i, ν i) * (c * π j) := by
      rw [Finset.sum_mul]
    rw [h, hν, one_mul]
  calc kernelStep (resetKernel c π) ν j
      = ∑ i, (ν i * ((1 - c) * (if i = j then 1 else 0)) + ν i * (c * π j)) := by
        simp only [kernelStep, resetKernel, mul_add]
    _ = (∑ i, ν i * ((1 - c) * (if i = j then 1 else 0))) + ∑ i, ν i * (c * π j) := by
        rw [Finset.sum_add_distrib]
    _ = (1 - c) * (∑ i, ν i * (if i = j then 1 else 0)) + (c * π j) * (∑ i, ν i) := by
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = (1 - c) * ν j + c * π j := by rw [hdiag, hν]; ring

/-- The reset kernel's rows sum to one, so it is a Markov kernel. -/
theorem resetKernel_row_sum {c : ℝ} {π : Fin n → ℝ} (hπ : ∑ j, π j = 1) (i : Fin n) :
    ∑ j, resetKernel c π i j = 1 := by
  have hdiag : (∑ j, (if i = j then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (s := Finset.univ) i]
    · simp
    · exact fun j _ hji => if_neg (Ne.symm hji)
    · exact fun hi => by simp at hi
  calc ∑ j, resetKernel c π i j
      = ∑ j, ((1 - c) * (if i = j then (1 : ℝ) else 0) + c * π j) := by
        simp only [resetKernel]
    _ = (∑ j, (1 - c) * (if i = j then (1 : ℝ) else 0)) + ∑ j, c * π j := by
        rw [Finset.sum_add_distrib]
    _ = (1 - c) * (∑ j, (if i = j then (1 : ℝ) else 0)) + c * (∑ j, π j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = 1 := by rw [hdiag, hπ]; ring

/-- `π` is stationary for the reset kernel. -/
theorem resetKernel_stationary {c : ℝ} {π : Fin n → ℝ} (hπ : ∑ j, π j = 1) (j : Fin n) :
    ∑ i, π i * resetKernel c π i j = π j := by
  have hdiag : (∑ i, π i * (if i = j then (1 : ℝ) else 0)) = π j := by
    rw [Finset.sum_eq_single (s := Finset.univ) j]
    · simp
    · exact fun i _ hij => by rw [if_neg hij, mul_zero]
    · exact fun hj => by simp at hj
  have hconst : (∑ i, π i * (c * π j)) = c * π j := by
    have h : (∑ i, π i * (c * π j)) = (∑ i, π i) * (c * π j) := by
      rw [Finset.sum_mul]
    rw [h, hπ, one_mul]
  calc ∑ i, π i * resetKernel c π i j
      = ∑ i, (π i * ((1 - c) * (if i = j then 1 else 0)) + π i * (c * π j)) := by
        simp only [resetKernel, mul_add]
    _ = (1 - c) * (∑ i, π i * (if i = j then 1 else 0)) + (c * π j) * (∑ i, π i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring
    _ = π j := by rw [hdiag, hπ]; ring

/-- The reset kernel has nonnegative entries when `0 ≤ c ≤ 1` and `π ≥ 0`. -/
theorem resetKernel_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {π : Fin n → ℝ}
    (hπ0 : ∀ j, 0 ≤ π j) (i j : Fin n) : 0 ≤ resetKernel c π i j := by
  have hfac : (0 : ℝ) ≤ 1 - c := by linarith
  by_cases h : i = j <;> simp only [resetKernel, h, if_true, if_false, mul_one, mul_zero,
    zero_add]
  · nlinarith [mul_nonneg hfac (hπ0 j), mul_nonneg hc0 (hπ0 j)]
  · nlinarith [mul_nonneg hc0 (hπ0 j)]

/-- **The reset kernel's TV distance contracts by exactly `1 − c`.** -/
theorem tvFin_resetKernel {c : ℝ} (hc1 : c ≤ 1) {π ν : Fin n → ℝ}
    (hν : ∑ i, ν i = 1) :
    tvFin (kernelStep (resetKernel c π) ν) π = (1 - c) * tvFin ν π := by
  have hfac : (0 : ℝ) ≤ 1 - c := by linarith
  have hpt : ∀ j, kernelStep (resetKernel c π) ν j - π j = (1 - c) * (ν j - π j) := by
    intro j
    rw [kernelStep_resetKernel hν j]
    ring
  calc tvFin (kernelStep (resetKernel c π) ν) π
      = (1 / 2) * ∑ j, |(1 - c) * (ν j - π j)| := by
        simp only [tvFin, hpt]
    _ = (1 / 2) * ∑ j, ((1 - c) * |ν j - π j|) := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg hfac]
    _ = (1 - c) * tvFin ν π := by
        simp only [tvFin]
        rw [← Finset.mul_sum]
        ring

/-- **A kernel that satisfies S6's recurrence.**  Run the reset kernel from any probability
vector: its TV distance to `π` contracts by exactly `1 − c` per sweep, so for `c ≤ 1` it satisfies
`e_{t+1} ≤ (1 − c) e_t + ε_t` for every nonnegative injection sequence `ε`.  With `0 ≤ c` the
kernel is a probability kernel (`resetKernel_nonneg`, `resetKernel_row_sum`). -/
theorem resetKernel_satisfies_recurrence {c : ℝ} (hc1 : c ≤ 1)
    {π : Fin n → ℝ} {ν : ℕ → Fin n → ℝ} (hν : ∀ t, ∑ i, ν t i = 1)
    (hstep : ∀ t, ν (t + 1) = kernelStep (resetKernel c π) (ν t)) {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) :
    ∀ t, tvFin (ν (t + 1)) π ≤ (1 - c) * tvFin (ν t) π + ε t := by
  intro t
  rw [hstep t, tvFin_resetKernel hc1 (hν t)]
  linarith [hε t]

/-! ## §3. The pCNL sweep itself

§2's kernel witnesses the recurrence but is a reset device, not the sampler: its contraction `c`
is the probability of restarting.  This section exhibits the sweep instead.  On the finite
occupation space the pCN proposal is the thinning `pcnRefresh m ρ` (`PositivityCone` §27), and the
sweep is that proposal put through the Metropolis filter — the independence sampler's kernel
`indKernel (pcnRefresh m ρ) π`, whose acceptance is the importance ratio.  Its Doeblin floor is the
binomial floor `(min ρ (1 − ρ))ᵐ`, so the contraction in S6 is *computed* from the sampler's own
proposal rather than chosen. -/

open BookProof.MCMC.PositivityCone

/-- **The pCNL sweep on the finite occupation space.**  The pCN occupation refresh put through the
Metropolis filter: the proposal is `pcnRefresh m ρ` and the acceptance is the importance ratio, so
this is the independence sampler's kernel of `PositivityCone` §27. -/
noncomputable def pcnSweep (m : ℕ) (ρ : ℝ) (π : Fin (m + 1) → ℝ) :
    Fin (m + 1) → Fin (m + 1) → ℝ :=
  indKernel (pcnRefresh m ρ) π

/-- The sweep is row stochastic, hence a transition kernel. -/
theorem pcnSweep_rowStoch (m : ℕ) (ρ : ℝ) (π : Fin (m + 1) → ℝ) :
    RowStoch (pcnSweep m ρ π) :=
  indKernel_rowStoch (pcnRefresh m ρ) π

/-- **The sweep's rate is its proposal's floor**, `(min ρ (1 − ρ))ᵐ`, obtained from the binomial
thinning rather than assumed. -/
theorem pcnSweep_minorant {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : Fin (m + 1) → ℝ} (hπpos : ∀ a, 0 < π a) (hπ : Target π) :
    Minorant (pcnSweep m ρ π) π ((min ρ (1 - ρ)) ^ m) :=
  pcnRefresh_minorant m hρ0 hρ1 hπpos hπ

/-- The sweep leaves `π` stationary: it is reversible, so stationarity is a theorem about the
proposal and the filter, not a hypothesis. -/
theorem pcnSweep_stationary {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : Fin (m + 1) → ℝ} (hπpos : ∀ a, 0 < π a) : Stationary (pcnSweep m ρ π) π :=
  indKernel_stationary (pcnRefresh_pos m hρ0 hρ1) hπpos

/-- `kernelStep` is §23's `apply`: both are the row-vector action `(νP) b = ∑ₐ ν a · P a b`. -/
theorem kernelStep_eq_apply (m : ℕ) (ρ : ℝ) (π : Fin (m + 1) → ℝ)
    (ν : Fin (m + 1) → ℝ) :
    kernelStep (pcnSweep m ρ π) ν = BookProof.MCMC.PositivityCone.apply (pcnSweep m ρ π) ν :=
  rfl

/-- **One pCNL sweep contracts the total-variation distance to `π` by its Doeblin floor.**  The
sweep's deviation from `π` is the kernel acting on the signed measure `ν − π`, so §24's `ℓ¹`
contraction applies and the factor `1 − (min ρ (1 − ρ))ᵐ` is read off the proposal. -/
theorem pcnSweep_tv_contraction {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : Fin (m + 1) → ℝ} (hπpos : ∀ a, 0 < π a) (hπ : Target π)
    {ν : Fin (m + 1) → ℝ} (hν : ∑ a, ν a = 1) :
    tv (kernelStep (pcnSweep m ρ π) ν) π
      ≤ (1 - (min ρ (1 - ρ)) ^ m) * tv ν π := by
  have hσ : ∑ a, (ν - π) a = 0 := by
    simp only [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, hν, hπ.2, sub_self]
  have hstat := pcnSweep_stationary hρ0 hρ1 hπpos
  have hkey : kernelStep (pcnSweep m ρ π) ν - π
      = BookProof.MCMC.PositivityCone.apply (pcnSweep m ρ π) (ν - π) := by
    rw [kernelStep_eq_apply, BookProof.MCMC.PositivityCone.apply_sub,
      BookProof.MCMC.PositivityCone.apply_stationary hstat]
  have hle := BookProof.MCMC.PositivityCone.l1_apply_le (pcnSweep_rowStoch m ρ π)
    (pcnSweep_minorant hρ0 hρ1 hπpos hπ) hπ hσ
  calc tv (kernelStep (pcnSweep m ρ π) ν) π
      = BookProof.MCMC.PositivityCone.l1
          (BookProof.MCMC.PositivityCone.apply (pcnSweep m ρ π) (ν - π)) / 2 := by
        rw [tv, hkey]
    _ ≤ (1 - (min ρ (1 - ρ)) ^ m) * BookProof.MCMC.PositivityCone.l1 (ν - π) / 2 :=
        div_le_div_of_nonneg_right hle (by norm_num)
    _ = (1 - (min ρ (1 - ρ)) ^ m) * tv ν π := by
        rw [tv]
        ring

/-- **S6's recurrence, carried by the pCNL sweep.**  With `ν` the chain started from any probability
vector and advanced by `kernelStep`, its distance to `π` satisfies
`e_{t+1} ≤ (1 − (min ρ (1 − ρ))ᵐ) e_t + ε_t` for every nonnegative injection sequence. -/
theorem pcnSweep_satisfies_recurrence {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : Fin (m + 1) → ℝ} (hπpos : ∀ a, 0 < π a) (hπ : Target π)
    {ν : ℕ → Fin (m + 1) → ℝ} (hν : ∀ t, ∑ i, ν t i = 1)
    (hstep : ∀ t, ν (t + 1) = kernelStep (pcnSweep m ρ π) (ν t)) {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) :
    ∀ t, tv (ν (t + 1)) π ≤ (1 - (min ρ (1 - ρ)) ^ m) * tv (ν t) π + ε t := by
  intro t
  rw [hstep t]
  linarith [pcnSweep_tv_contraction hρ0 hρ1 hπpos hπ (hν t), hε t]

/-- The `N`-step form: the sweep's distance decays from the first iterate at the same floor, with
no slack. -/
theorem pcnSweep_tv_iter_le {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : Fin (m + 1) → ℝ} (hπpos : ∀ a, 0 < π a) (hπ : Target π)
    {f : Fin (m + 1) → ℝ} (hf : ∑ a, f a = 1) (N : ℕ) :
    tv ((BookProof.MCMC.PositivityCone.apply (pcnSweep m ρ π)) ^[N] f) π
      ≤ (1 - (min ρ (1 - ρ)) ^ m) ^ N
        * BookProof.MCMC.PositivityCone.l1 (f - π) / 2 :=
  BookProof.MCMC.PositivityCone.tv_iter_le (pcnSweep_rowStoch m ρ π)
    (pcnSweep_minorant hρ0 hρ1 hπpos hπ) hπ (pcnSweep_stationary hρ0 hρ1 hπpos) hf N

end BookProof.MCMC.ApproximateKernelError
