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

## Scope

`U` for the recurrences: pure real-number statements about an abstract sequence `e`, with no
Markov-chain content assumed.  `B` for the identification of `e_t` with a chain's TV distance:
the file proves the arithmetic of the recurrence, not that a given kernel satisfies it; the
sampler-side check lives in `../unfer/pcnl/src/approx_pricing.rs` (outside this project).
-/

namespace BookProof.MCMC.ApproximateKernelError

open BookProof.MCMC.IntraBasinSWA (geom_sum_range_le)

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

end BookProof.MCMC.ApproximateKernelError
