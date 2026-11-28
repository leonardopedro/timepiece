import BookProof.MCMC.IntraBasinSWA

/-!
# Chapter PredictiveErrorFromGap — correlated Monte-Carlo error

This is packet **S6** (first half) of `pcnl.md`'s active S0–S6 work order.  S6 prices a scalable
unadjusted sampler against a reference Metropolis–Hastings sampler; the price has two additive
parts, a residual-bias term (this file's sibling `ApproximateKernelError`) and a correlated
Monte-Carlo term (this file).

## Contents

* `mcMeanSq N trΓ₀ γ` — the mean-square error of the `N`-sample average of a functional `F` when
  the chain's stationary autocovariance is the geometric graph model `Cov(F_0, F_k) = Γ₀ (1−γ)^k`
  with `Tr Γ₀` the stationary trace.
* **`correlated_mc_variance_bound`** — `E‖F̂_N − πF‖² ≤ ((2−γ)/(Nγ)) Tr Γ₀`, the packet's
  stationary correlated variance bound, inherited from S2's `swa_quadratic_variance_bound` (the
  arithmetic is the same weighted geometric sum, only the reading changes: SWA weights → sample
  averages, basin variance → stationary trace).
* **`mc_error_decay`** — the cruder `≤ 2 Tr Γ₀/(Nγ)`, the form in which the term enters the
  total-error budget of `ApproximateKernelError`.

## Scope

`U` for the bound: it is a finite-`N`, geometric-autocovariance arithmetic statement, proved from
S2 with no extra hypothesis.  `B` for the reading "predictive error from the gap": identifying
`γ` with the spectral gap of the sampler and `Tr Γ₀` with its stationary trace is the modelling
step, not a proved identity; the file does not claim that the sampler's autocovariance *is*
geometric.
-/

namespace BookProof.MCMC.PredictiveErrorFromGap

/-- The `N`-sample mean-square error under the geometric autocovariance model. -/
noncomputable def mcMeanSq (N : ℕ) (trΓ0 γ : ℝ) : ℝ :=
  (2 * trΓ0 * IntraBasinSWA.geomCoeff N (1 - γ) - (N : ℝ) * trΓ0) / (N : ℝ) ^ 2

/-- **The stationary correlated variance bound**: `E‖F̂_N − πF‖² ≤ ((2−γ)/(Nγ)) Tr Γ₀`. -/
theorem correlated_mc_variance_bound {trΓ0 γ : ℝ} (hσ : 0 ≤ trΓ0) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    mcMeanSq N trΓ0 γ ≤ (2 - γ) / ((N : ℝ) * γ) * trΓ0 :=
  IntraBasinSWA.swa_quadratic_variance_bound hσ hγ0 hγ1 hN

/-- The same bound in the additive-budget form `2 Tr Γ₀/(Nγ)`. -/
theorem mc_error_decay {trΓ0 γ : ℝ} (hσ : 0 ≤ trΓ0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) : mcMeanSq N trΓ0 γ ≤ 2 * trΓ0 / ((N : ℝ) * γ) := by
  have h := correlated_mc_variance_bound hσ hγ0 hγ1 hN
  have hden : (0 : ℝ) ≤ (N : ℝ) * γ :=
    mul_nonneg (Nat.cast_nonneg N) (le_of_lt hγ0)
  have hq : (0 : ℝ) ≤ trΓ0 / ((N : ℝ) * γ) := div_nonneg hσ hden
  have hstep : (2 - γ) * (trΓ0 / ((N : ℝ) * γ)) ≤ 2 * (trΓ0 / ((N : ℝ) * γ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  calc mcMeanSq N trΓ0 γ ≤ (2 - γ) / ((N : ℝ) * γ) * trΓ0 := h
    _ = (2 - γ) * (trΓ0 / ((N : ℝ) * γ)) := by ring
    _ ≤ 2 * (trΓ0 / ((N : ℝ) * γ)) := hstep
    _ = 2 * trΓ0 / ((N : ℝ) * γ) := by ring

end BookProof.MCMC.PredictiveErrorFromGap
