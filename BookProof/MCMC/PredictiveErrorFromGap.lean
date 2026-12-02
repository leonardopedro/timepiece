import BookProof.MCMC.IntraBasinSWA
import BookProof.MCMC.PositivityCone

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

## §3. A named sampler behind `T`

* `step_uniformStep_apply` / `step_uniformStep_of_mass_zero` / `step_uniformStep_iterate` — the
  uniform pCNL step `PositivityCone.uniformStep t` in closed form: on a mean-zero observable it is
  multiplication by `1 − γ`, `γ = (m+1)t`, so its iterates are the geometric decay itself.
* `pcnSamplerOp m t` — that operator, carried on `EuclideanSpace ℝ (Fin (m+1))`, with
  `pcnSamplerOp_contraction` and `pcnSamplerOp_symm` supplying §2's two hypotheses and
  `pcnSamplerOp_iterate` matching its iterates to the sweep's.
* **`pcnSampler_mcError_le`**, **`pcnSampler_mcError_le_mcMeanSq`** — S6's correlated-Monte-Carlo
  bound for that sampler at `γ = (m+1)t`, with no operator hypothesis left.

## Scope

`U` for the bounds: they are finite-`N` statements, the first two arithmetic on the geometric
autocovariance (proved from S2 with no extra hypothesis) and §2 derived from the operator.  `U`
for §2's hypotheses as *hypotheses*: a self-adjoint contraction of ratio `1 − γ` is exactly the
centred-observable action of a stationary reversible chain whose spectral gap is `γ`, and the
file proves the bound under that hypothesis rather than exhibiting a particular sampler's
operator.  `U` for §3 on a mean-zero observable: the operator is the uniform pCNL sweep's own
action (`step_uniformStep_of_mass_zero`), the rate is the sweep's `γ = (m+1)t`, and the two §2
hypotheses are theorems about it.  `B` that remains: `σ` is the observable's stationary variance
`‖f‖²` (or the trace of a finite family's variances), so reading it as the sampler's `Tr Γ₀` is
the trace sum
`mcTraceError_bound` performs, not an identity with a named sampler; and §3's sampler is the
flat-target (doubly stochastic) uniform step, so a non-flat `π` would move the self-adjointness to
`L²(π)` rather than the Euclidean pairing used here.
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
/-! ## §3. A named sampler behind `T`

§2 leaves `T` free: the bound holds for *any* self-adjoint contraction of ratio `1 − γ`.  This
section instantiates it with one, so the Monte-Carlo half of S6 no longer rests on a hypothesis.

The sampler is the uniform pCNL step of `PositivityCone` §22 (`uniformStep t`: stay with the
Metropolis mass, jump to every state with proposal mass `t`).  In closed form one sweep is
`step Q f a = (1 − γ) f a + t · mass f` with `γ = (m+1)t` (`step_uniformStep_apply`), so on a
**mean-zero observable** — the centred functions a Monte-Carlo estimate actually sees — it is
plain multiplication by `1 − γ` (`step_uniformStep_of_mass_zero`), and its iterates are the
geometric decay `(1 − γ)^k f` (`step_uniformStep_iterate`).

`pcnSamplerOp m t` is that operator, read on `EuclideanSpace ℝ (Fin (m+1))`: multiplication by
`1 − γ`.  Its iterates are the same powers (`pcnSamplerOp_iterate`), it is self-adjoint
(`pcnSamplerOp_symm`) and contracts by `1 − γ` (`pcnSamplerOp_contraction`), so §2 applies with no
operator hypothesis and the S6 Monte-Carlo bound is a theorem about this sampler's rate.
-/

open BookProof.MCMC.PositivityCone

/-- **One uniform pCNL sweep, in closed form**: it keeps `1 − γ` of the current value and spreads
`t` of the total mass evenly, `γ = (m+1)t`. -/
theorem step_uniformStep_apply (m : ℕ) (t : ℝ) (f : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    step (uniformStep (m := m) t) f a
      = (1 - ((m : ℝ) + 1) * t) * f a + t * mass f := by
  have h2 : (∑ k, (if k = a then 1 - ((m : ℝ) + 1) * t else (0 : ℝ)) * f k)
      = (1 - ((m : ℝ) + 1) * t) * f a := by
    rw [Finset.sum_eq_single (s := Finset.univ) a]
    · simp
    · intro k _ hk
      rw [if_neg hk, zero_mul]
    · intro ha
      simp at ha
  have h3 : (∑ k, t * f k) = t * mass f := by
    rw [mass, Finset.mul_sum]
  have h1 : (∑ k, (t + (if k = a then 1 - ((m : ℝ) + 1) * t else (0 : ℝ))) * f k)
      = (∑ k, t * f k)
        + ∑ k, (if k = a then 1 - ((m : ℝ) + 1) * t else (0 : ℝ)) * f k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [step, uniformStep]
  rw [h1, h2, h3]
  ring

/-- **The sweep is a contraction on mean-zero observables**: with `mass f = 0` the mass term drops
and one sweep is multiplication by `1 − γ`. -/
theorem step_uniformStep_of_mass_zero (m : ℕ) (t : ℝ) {f : Fin (m + 1) → ℝ}
    (hf : mass f = 0) (a : Fin (m + 1)) :
    step (uniformStep (m := m) t) f a = (1 - ((m : ℝ) + 1) * t) * f a := by
  rw [step_uniformStep_apply, hf]
  ring

/-- The sweep's iterates on a mean-zero observable are the geometric powers of `1 − γ`: the mass
stays zero (`mass_iter`), so each sweep multiplies by the same factor. -/
theorem step_uniformStep_iterate (m : ℕ) (t : ℝ) {f : Fin (m + 1) → ℝ}
    (hf : mass f = 0) (k : ℕ) (a : Fin (m + 1)) :
    ((step (uniformStep (m := m) t))^[k] f) a
      = (1 - ((m : ℝ) + 1) * t) ^ k * f a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmass : mass ((step (uniformStep (m := m) t))^[k] f) = 0 := by
        rw [mass_iter (uniformStep_colStoch m t), hf]
      rw [step_uniformStep_of_mass_zero m t hmass, ih]
      ring

/-- **The named sampler's operator**: the uniform pCNL sweep on mean-zero observables, i.e.
multiplication by `1 − γ` with `γ = (m+1)t`, read on `EuclideanSpace ℝ (Fin (m+1))`. -/
noncomputable def pcnSamplerOp (m : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
  fun f => (1 - ((m : ℝ) + 1) * t) • f

/-- **§2's contraction hypothesis, discharged** for the sampler at `γ = (m+1)t ≤ 1`. -/
theorem pcnSamplerOp_contraction {m : ℕ} {t : ℝ} (ht1 : ((m : ℝ) + 1) * t ≤ 1)
    (f : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖pcnSamplerOp m t f‖ ≤ (1 - ((m : ℝ) + 1) * t) * ‖f‖ := by
  rw [pcnSamplerOp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- **§2's self-adjointness hypothesis, discharged**: scaling by a real number is symmetric. -/
theorem pcnSamplerOp_symm (m : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪pcnSamplerOp m t x, y⟫_ℝ = ⟪x, pcnSamplerOp m t y⟫_ℝ := by
  simp only [pcnSamplerOp, real_inner_smul_left, real_inner_smul_right]

/-- The operator's iterates are the sweep's iterates on mean-zero observables: `(1 − γ)^k • f`,
matching `step_uniformStep_iterate`. -/
theorem pcnSamplerOp_iterate (m : ℕ) (t : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin (m + 1))) :
    (pcnSamplerOp m t)^[k] f = (1 - ((m : ℝ) + 1) * t) ^ k • f := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pcnSamplerOp, smul_smul, pow_succ]
      ring_nf

/-- **S6's correlated-Monte-Carlo bound for the named sampler.**  With `γ = (m+1)t` the uniform
pCNL sweep's spectral gap on centred observables, the `N`-sample error is at most
`((2−γ)/(Nγ)) ‖f‖²`: §2's hypotheses are the two lemmas above, not assumptions. -/
theorem pcnSampler_mcError_le {m : ℕ} {t : ℝ} (ht0 : 0 < t)
    (ht1 : ((m : ℝ) + 1) * t ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (f : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖mcSampleMean N (pcnSamplerOp m t) f‖ ^ 2
      ≤ (2 - ((m : ℝ) + 1) * t) / ((N : ℝ) * (((m : ℝ) + 1) * t)) * ‖f‖ ^ 2 := by
  have hγ0 : 0 < ((m : ℝ) + 1) * t := by positivity
  exact mcError_bound_of_reversible hN hγ0 ht1 (pcnSamplerOp_contraction ht1)
    (pcnSamplerOp_symm m t) f

/-- The same bound in `mcMeanSq`'s closed form: the envelope is now a theorem about this sampler's
`γ`, not a definition fitted to it. -/
theorem pcnSampler_mcError_le_mcMeanSq {m : ℕ} {t : ℝ} (ht0 : 0 < t)
    (ht1 : ((m : ℝ) + 1) * t ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (f : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖mcSampleMean N (pcnSamplerOp m t) f‖ ^ 2
      ≤ mcMeanSq N (‖f‖ ^ 2) (((m : ℝ) + 1) * t) := by
  have hγ0 : 0 < ((m : ℝ) + 1) * t := by positivity
  exact mcError_le_mcMeanSq hN hγ0 ht1 (pcnSamplerOp_contraction ht1) (pcnSamplerOp_symm m t) f

end BookProof.MCMC.PredictiveErrorFromGap
