import BookProof.MCMC.IntraBasinSWA

/-!
# Chapter PredictiveErrorFromGap — correlated Monte-Carlo error

This is packet **S6** (first half) of `pcnl.md`'s active S0–S6 work order.  S6 prices a scalable
unadjusted sampler against a reference Metropolis–Hastings sampler; the price has two additive
parts, a residual-bias term (this file's sibling `ApproximateKernelError`) and a correlated
Monte-Carlo term (this file).

## Contents

* `mcSampleMean N T f` — the `N`-sample average of the iterates `T^{[k]} f` of the centred
  observable under the chain's Markov operator `T`; its squared norm **is** the Monte-Carlo
  mean-square error, and it is what `mcMeanSq` bounds.
* `mcMeanSq N trΓ₀ γ` — the closed-form envelope of that error under the geometric
  autocovariance model `Cov(F_0, F_k) = Γ₀ (1−γ)^k`, with `Tr Γ₀` the stationary trace.
* **`correlated_mc_variance_bound`** — `E‖F̂_N − πF‖² ≤ ((2−γ)/(Nγ)) Tr Γ₀`, the packet's
  stationary correlated variance bound, inherited from S2's `swa_quadratic_variance_bound` (the
  arithmetic is the same weighted geometric sum, only the reading changes: SWA weights → sample
  averages, basin variance → stationary trace).
* **`mc_error_decay`** — the cruder `≤ 2 Tr Γ₀/(Nγ)`, the form in which the term enters the
total-error budget of `ApproximateKernelError`.
* **§2, the model behind the envelope (`U`)** — the geometric autocovariance is *derived* from a
  reversible kernel rather than assumed.  `mcSampleMean_eq_swa` identifies the sample average
  with S2's checkpoint average, **`mcError_bound_of_reversible`** bounds the actual mean-square
  error of a self-adjoint contraction of ratio `1 − γ` (a stationary reversible chain's Markov
  operator on centred observables, with spectral gap `γ`) by `((2−γ)/(Nγ)) ‖f‖²`, and
  **`mcError_le_mcMeanSq`** exhibits `mcMeanSq` as that bound's closed form rather than as the
  error's definition.  **`mcTraceError_bound`** is the trace reading: summing the per-observable
  errors over a finite family whose stationary variances add to `σ` gives `((2−γ)/(Nγ)) σ` with
  `σ = Tr Γ₀`.

## Scope

`U` for the bounds: they are finite-`N` statements, the first two arithmetic on the geometric
autocovariance (proved from S2 with no extra hypothesis) and §2 derived from the operator.  `U`
for §2's hypotheses as *hypotheses*: a self-adjoint contraction of ratio `1 − γ` is exactly the
centred-observable action of a stationary reversible chain whose spectral gap is `γ`, and the
file proves the bound under that hypothesis rather than exhibiting a particular sampler's
operator.  `B` that remains: `σ` is the observable's stationary variance `‖f‖²` (or the trace of
a finite family's variances), so reading it as the sampler's `Tr Γ₀` is the trace sum
`mcTraceError_bound` performs, not an identity with a named sampler.
-/

namespace BookProof.MCMC.PredictiveErrorFromGap

open scoped BigOperators InnerProductSpace

/-- The closed-form envelope of the `N`-sample mean-square error under the geometric
autocovariance model — an upper bound of a proved error (§2), not its definition. -/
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

/-! ## §2. The model from a reversible kernel with a spectral gap

§1's `mcMeanSq` is a closed form in `(N, Tr Γ₀, γ)`.  This section puts the estimand in front of
it: `mcSampleMean N T f` is the sample average of the iterates of a centred observable under the
chain's Markov operator `T`, so its squared norm is the Monte-Carlo error itself.  For a
self-adjoint contraction of ratio `1 − γ` — the action of a stationary reversible chain with
spectral gap `γ` on centred observables — S2's `swa_variance_bound_of_reversible` bounds that
error by `((2−γ)/(Nγ)) ‖f‖²` with **no autocovariance hypothesis**: the geometric decay of the
lag autocovariance is a theorem about the kernel, not a definition of the error.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The `N`-sample average** of the iterates of the centred observable `f` under `T`.  Its
squared norm is the Monte-Carlo mean-square error whose envelope §1 states. -/
noncomputable def mcSampleMean (N : ℕ) (T : E → E) (f : E) : E :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, (T^[(k : ℕ)]) f

/-- The sample average is S2's equal-weight checkpoint average of the iterates. -/
theorem mcSampleMean_eq_swa (N : ℕ) (T : E → E) (f : E) :
    mcSampleMean N T f = IntraBasinSWA.swa N (fun k : Fin N => (T^[(k : ℕ)]) f) := by
  rw [mcSampleMean, IntraBasinSWA.swa, Finset.smul_sum]

/-- **The correlated Monte-Carlo error derived from a reversible kernel with spectral gap `γ`.**
For a self-adjoint contraction `T` of ratio `1 − γ`, the squared norm of the `N`-sample average
of the centred observable `f` is at most `((2−γ)/(Nγ)) ‖f‖²`.  No autocovariance model is
assumed: it follows from the kernel's reversibility and gap, through S2. -/
theorem mcError_bound_of_reversible {N : ℕ} (hN : 1 ≤ N) {T : E → E} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hT : ∀ x : E, ‖T x‖ ≤ (1 - γ) * ‖x‖)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (f : E) :
    ‖mcSampleMean N T f‖ ^ 2 ≤ (2 - γ) / ((N : ℝ) * γ) * ‖f‖ ^ 2 := by
  have hN0 : 0 < N := hN
  rw [mcSampleMean_eq_swa]
  exact IntraBasinSWA.swa_variance_bound_of_reversible hN0 hγ0 hγ1 hT hsym f

/-- **`mcMeanSq` is an upper bound, not the definition of the error.**  Under the same reversible
contraction, the squared norm of the sample average is at most `mcMeanSq N (‖f‖²) γ`: the
geometric weight sum `geomCoeff N (1 − γ)` is now a computed envelope of a proved bound. -/
theorem mcError_le_mcMeanSq {N : ℕ} (hN : 1 ≤ N) {T : E → E} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hT : ∀ x : E, ‖T x‖ ≤ (1 - γ) * ‖x‖)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (f : E) :
    ‖mcSampleMean N T f‖ ^ 2 ≤ mcMeanSq N (‖f‖ ^ 2) γ := by
  have hN0 : 0 < N := hN
  rw [mcSampleMean_eq_swa]
  exact IntraBasinSWA.swa_norm_sq_le hN0 _ fun i j =>
    IntraBasinSWA.abs_inner_iterate_pair_le hsym hT (by linarith) (by linarith) f _ _

/-- **The trace reading.**  Sum the per-observable errors over a finite family whose stationary
variances `‖f i‖²` add up to `σ` — the trace of the stationary covariance `Γ₀` — and the
total squared error is at most `((2−γ)/(Nγ)) σ`. -/
theorem mcTraceError_bound {ι : Type*} [Fintype ι] {N : ℕ} (hN : 1 ≤ N) {T : E → E}
    {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hT : ∀ x : E, ‖T x‖ ≤ (1 - γ) * ‖x‖)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (f : ι → E)
    (hσ : ∑ i, ‖f i‖ ^ 2 ≤ σ) :
    ∑ i, ‖mcSampleMean N T (f i)‖ ^ 2 ≤ (2 - γ) / ((N : ℝ) * γ) * σ := by
  have hN0 : 0 < N := hN
  have hden : (0 : ℝ) < (N : ℝ) * γ := by positivity
  have hcoef : (0 : ℝ) ≤ (2 - γ) / ((N : ℝ) * γ) := by
    have : (0 : ℝ) < 2 - γ := by linarith
    positivity
  calc ∑ i, ‖mcSampleMean N T (f i)‖ ^ 2
      ≤ ∑ i, (2 - γ) / ((N : ℝ) * γ) * ‖f i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mcError_bound_of_reversible hN hγ0 hγ1 hT hsym (f i)
    _ = (2 - γ) / ((N : ℝ) * γ) * ∑ i, ‖f i‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (2 - γ) / ((N : ℝ) * γ) * σ :=
        mul_le_mul_of_nonneg_left hσ hcoef

end BookProof.MCMC.PredictiveErrorFromGap
