import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Bayesian Adaptation: Geometry, Mehler Modes, and the Sampler Proof" =>
%%%
tag := "bayesian-transformer"
%%%

# Orientation and Status

:::paragraph
The {ref "aligned-deep-learning"}[previous chapter] showed that randomized deep
learning acts as a sampling method over budget-feasible models and that
multi-basin ensembles generalize well when they remain spread across wide
tolerance basins rather than collapsing onto sharp $`T \to 0` optima. This
chapter supplies the geometric, spectral, and algorithmic foundations needed to
actually *sample* high-dimensional transformer parameters in a dimension-robust
way.
:::

:::paragraph
Three distinct mathematical questions appear here, and they are proved in
separate layers:
:::

 1. *Geometry and Lipschitz control:* How does hyperspherical (nGPT)
    normalization bound attention logits, tangent gradients, and mini-batch
    gradient noise away from the origin?
 2. *Dimension-free Gaussian mixing:* Why does the Preconditioned Crank–Nicolson
    (pCN) proposal maintain an $`O(1)` spectral gap independent of parameter
    dimension $`d`, whereas finite-dimensional spherical zonal harmonics behave
    differently from Hermite modes?
 3. *Target design, bias, and compression:* Why can a fast-mixing unadjusted
    sampler still converge to a biased stationary law, and how do satisficing
    targets, prior-refresh Doeblin minorization, intra-basin Stochastic Weight
    Averaging (SWA), and reversible Monte Carlo error bounds keep sampling
    honest?

:::paragraph
The verified theorems live in `BayesianTransformer/` (`Analysis/SphereProj.lean`,
`Analysis/ScaleInvariance.lean`, `Transformer/CosineAttention.lean`,
`Transformer/GlobalLipschitz.lean`, `Transformer/NGPTArchitecture.lean`, and
`Probability/GradientNoise.lean`) and `BookProof/MCMC/`
(`MehlerEigenfunction.lean`, `UnadjustedPCNGap.lean`, `GegenbauerEigenvalue.lean`,
`FockLangevinOperator.lean`, `GaussianARBenchmark.lean`,
`GeometricErgodicity.lean`, `ConvergenceTheorem.lean`, `SatisficingTarget.lean`,
`PriorRefreshDoeblin.lean`, `IntraBasinSWA.lean`, and
`PredictiveErrorFromGap.lean`). The closing chapter of this part,
{ref "coherent-state-attention"}[The Coherent State of Attention], turns from
parameter sampling to the forward pass itself, identifying Softmax attention
with the Born rule on coherent states.
:::

# Hyperspherical (nGPT) Geometry and Bounded Logits

:::paragraph
In a normalized Transformer (nGPT), hidden states and weight rows are projected
onto the unit sphere via
:::

$$`\Pi(v) = \frac{v}{\|v\|}, \qquad v \neq 0.`

:::paragraph
Why does normalization help optimization and sampling? Differentiating $`\Pi`
gives the radial projection $`d\Pi(v) = \|v\|^{-1}(I - \hat v \otimes \hat v)`,
whose operator norm is bounded by $`\|v\|^{-1}`. Whenever parameters remain inside
an $`\varepsilon`-separated domain $`\{\|v\| \ge \varepsilon\}`, the projection
has uniform Lipschitz constant $`\varepsilon^{-1}`. Furthermore, by Euler's
theorem for degree-zero homogeneous functions, any scale-invariant potential
$`\Phi(c v) = \Phi(v)` ($`c > 0`) has a gradient strictly orthogonal to the
radial vector: $`\langle w, \nabla\Phi(w)\rangle = 0`, removing radial drift:
:::

```
#check @BayesianTransformer.sphereProj
#check @BayesianTransformer.sphereProj_deriv_opNorm_le
#check @BayesianTransformer.sphereProj_fderiv_opNorm_uniform
#check @BayesianTransformer.scaleInvariant_gradient_orthogonal
#check @BayesianTransformer.scaleInvariant_inner_grad_zero
```

:::paragraph
On unit-norm queries and keys, cosine similarity lies in $`[-1, 1]`, so scaled
attention logits $`\tau\langle q, k\rangle` stay in $`[-\tau, \tau]`, ensuring
strictly positive attention weights everywhere. Globally, the Softmax map is
$`2`-Lipschitz with respect to the supremum norm:
:::

```
#check @BayesianTransformer.cosineSimilarity_bounds
#check @BayesianTransformer.scaled_logit_bounds
#check @BayesianTransformer.softmax_lipschitzWith_two
```

:::paragraph
Composing sphere projections, bounded cosine attention, and $`1`-Lipschitz ReLU
activations across $`L` normalized layers yields explicit derivative bounds for
per-example cross-entropy loss and empirical risk on $`\varepsilon`-separated
domains, as well as a uniform trace bound
$`\mathrm{Tr}\,\Sigma(w) \le ((N/B + 1) M)^2` on the stochastic mini-batch
gradient noise covariance:
:::

```
#check @BayesianTransformer.ngpt_exampleLoss_fderiv_bound
#check @BayesianTransformer.ngpt_empiricalRisk_fderiv_bound
#check @BayesianTransformer.sg_pcnl_noise_covariance_bound
#check @BayesianTransformer.sg_pcnl_noise_trace_bound
```

:::paragraph
*Honest scope boundary.* Every Lipschitz and gradient ceiling above is
conditional on the $`\varepsilon`-separation hypothesis $`\|w\| \ge \varepsilon`.
Because $`\|d\Pi(v)\| \le \|v\|^{-1}` blows up as $`v \to 0`, normalization does
not yield a global uniform bound on all of Euclidean space, nor does it keep an
unconstrained Gaussian parameter vector on the unit sphere without an explicit
projection or constraint.
:::

# Preconditioned Crank–Nicolson (pCN) and Mehler Diagonalization

:::paragraph
Standard random-walk Metropolis proposals suffer catastrophic step-size collapse
as the parameter dimension $`d \to \infty` because isotropic Euclidean steps
leave the Gaussian shell. The *Preconditioned Crank–Nicolson* (pCN) proposal
fixes this by building invariance of the centered Gaussian reference prior
$`\mathcal{N}(0, I_d)` directly into the proposal:
:::

$$`Y = \rho X + \sqrt{1 - \rho^2}\,\xi, \qquad \xi \sim \mathcal{N}(0, I_d) \text{ independent of } X,`

:::paragraph
with correlation parameter $`\rho \in [0, 1)`. Because $`X` and $`\xi` are
independent standard Gaussians, $`Y` has the exact same Gaussian law as $`X`
for every $`d`.
:::

:::paragraph
What is the spectrum of this proposal? By Mehler's formula, the Hermite
polynomials of total degree $`n` are exact eigenfunctions with eigenvalue
$`\rho^n`—completely independent of the ambient dimension $`d`! Thus on the
vacuum-orthogonal (non-constant) subspace, the operator norm contracts by
$`\rho`, the $`L^2` squared-norm defect is $`1 - \rho^2`, and the Markov gap is
$`1 - \rho`. Note the normalization convention carefully: `MehlerEigenfunction`
proves the integral identity in physicists' Hermite normalization against the
variance-$`1/2` Gaussian $`e^{-x^2}/\sqrt{\pi}`, so passing to variance-$`1`
coordinates requires an explicit $`\sqrt{2}` rescaling:
:::

```
#check @BookProof.MCMC.mehlerOp_physHermite
#check @BookProof.MCMC.UnadjustedPCN.pcn_gap_uniform
#check @BookProof.MCMC.UnadjustedPCN.pcn_norm_le
```

:::paragraph
*Gaussian pCN versus spherical Brownian motion.* A subtle trap is to conflate
Gaussian pCN on $`\mathbb{R}^d` with zonal Markov kernels on the finite-dimensional
sphere $`S^{d-1}`. In $`d` dimensions, zonal eigenfunctions on the sphere are
Gegenbauer polynomials rather than Hermite polynomials. While the degree-$`n`
Gegenbauer eigenvalue converges to $`\rho^n` as $`d \to \infty`
(`pcnZonalEigen_tendsto`), at any finite dimension the degree-$`2` zonal
eigenvalue already differs strictly from $`\rho^2`:
:::

```
#check @BookProof.MCMC.pcnZonalEigen_two_ne_pow_two
#check @BookProof.MCMC.pcnZonalEigen_tendsto
```

:::paragraph
*Fock–Langevin ladder calculus.* To study polynomial drifts $`-\sum_j (\partial_j \Phi)\partial_j`
acting on finitely supported Hermite occupation coefficients, `FockLangevin`
formalizes polynomial multiplication as finite sums of creation/annihilation
ladder words (`polyMul_mul`, `polyMul_derivative`). A potential of total degree
at most $`K` maps degree-$`\le N_0` states into degree-$`\le N_0 + K`
(`polyDrift_band`) with an explicit sector-dependent $`\ell^1` bound
(`polyDrift_l1_le`). The algebraic heart is the harmonic oscillator identity
:::

$$`\sum_{j=1}^d \bigl(\|a_j c\|^2 + \|a_j^\dagger c\|^2\bigr) = 2\langle c, N c\rangle + d\,\|c\|^2,`

:::paragraph
which gives an infinitesimal relative form bound for constant-coefficient drifts
$`b : \mathrm{Fin}\,d \to \mathbb{R}` with $`|b_j| \le B`: for every
$`\delta > 0`,
:::

$$`|\langle c, K_b c\rangle| \le \delta\,\langle c, N c\rangle + \left(\frac{B^2 d}{2\delta} + B d\right)\|c\|^2.`

```
#check @BookProof.MCMC.FockLangevin.polyMul_mul
#check @BookProof.MCMC.FockLangevin.polyMul_derivative
#check @BookProof.MCMC.FockLangevin.polyDrift_band
#check @BookProof.MCMC.FockLangevin.polyDrift_l1_le
#check @BookProof.MCMC.FockLangevin.oscillator_identity
#check @BookProof.MCMC.FockLangevin.driftOpCoeff_form_bound
#check @BookProof.MCMC.FockLangevin.driftFormBound_holds
```

:::paragraph
Two boundaries keep these ladder estimates honest. First, a constant scalar
coefficient $`b_j` is not a state-dependent loss gradient $`\partial_j \Phi(\theta)`,
which acts as an unbounded multiplication operator. Second, for real couplings,
$`a^\dagger(f) - a(f)` is skew-symmetric, so a quadratic pairing bound does not
by itself turn $`N + K` into a symmetric KLMN perturbation or verify a finite-step
reversible Langevin transition kernel.
:::

# Mixing Versus Unbiasedness

:::paragraph
A fast-mixing Markov chain need not converge to the right posterior. Let us
verify this in one dimension with an exact, closed-form counterexample.
:::

:::paragraph
*Worked 1D Gaussian bias counterexample.* Take the standard Gaussian reference
$`\mathcal{N}(0,1)` and the linear potential $`\Phi(x) = -x` (so $`\Phi'(x) = -1`),
whose true Bayesian posterior is $`\mathcal{N}(1,1)`. Consider the unadjusted
pCNL Euler step
:::

$$`X_{t+1} = \rho X_t - h\,\Phi'(X_t) + \beta\,\xi_t = \rho X_t + h + \beta\,\xi_t, \qquad \xi_t \sim \mathcal{N}(0,1),`

:::paragraph
with $`\rho^2 + \beta^2 = 1` and step size $`h = \beta^2/2`. Choose $`\rho = 0.8`,
$`\beta = 0.6`, so $`h = 0.18`. The stationary variance is $`\beta^2/(1-\rho^2) = 1`,
matching the target variance, and the chain contracts geometrically at rate
$`\rho = 0.8` (a healthy spectral gap $`1 - \rho = 0.2`). Yet the stationary
mean $`m` solves $`m = \rho m + h = 0.8\,m + 0.18`, giving
:::

$$`m = \frac{0.18}{1 - 0.8} = 0.9 \neq 1!`

:::paragraph
Thus the chain mixes rapidly to $`\mathcal{N}(0.9, 1)` rather than the intended
posterior $`\mathcal{N}(1, 1)`—an exact $`O(\beta^2)` discretization bias
$`-b(1-\rho)/2` (`linearCase_bias`). Even worse, adding quadratic curvature
$`\Phi(x) = \tfrac12\kappa x^2 - b x` gives contraction factor $`a = \rho - h\kappa`;
at $`\kappa = 11`, $`a = 0.8 - 0.18 \cdot 11 = -1.18`, so $`|a| > 1` and the
unadjusted update diverges even though the target posterior
$`\mathcal{N}(1/12, 1/12)` is perfectly normalizable! With independent Gaussian
mini-batch noise of variance $`v`, the stationary variance inflates to
$`(\beta^2 + h^2 v)/(1 - a^2)`:
:::

```
#check @BookProof.MCMC.linearCase_mean
#check @BookProof.MCMC.linearCase_bias
#check @BookProof.MCMC.linearCase_bias_bound
#check @BookProof.MCMC.canary_mean_beta06
#check @BookProof.MCMC.canary_unstable_kappa11
#check @BookProof.MCMC.minibatchVar
```

:::paragraph
When a reversible Markov operator $`P` genuinely preserves the target $`\pi` and
contracts by $`1 - \gamma` on the subspace orthogonal to constants, geometric
$`L^2(\pi)` decay transfers via Cauchy–Schwarz (`tvDist_le_half_l2`:
$`\|\nu - \pi\|_{\mathrm{TV}} \le \tfrac12\|d\nu/d\pi - 1\|_{L^2(\pi)}`) to
geometric total-variation convergence:
:::

```
#check @BookProof.MCMC.norm_iterate_sub_invariant_le
#check @BookProof.MCMC.tvDist_le_half_l2
#check @BookProof.MCMC.pcnl_mcmc_geometric_convergence
```

:::paragraph
Note that a top spectral gap alone does not exclude eigenvalues near $`-1` (which
cause oscillatory non-mixing); the hypothesis in `norm_iterate_sub_invariant_le`
is therefore the *absolute* contraction $`\|Pw\| \le (1-\gamma)\|w\|` on
constants-orthogonal observables.
:::

# Satisficing Targets, Doeblin Refresh, Intra-Basin SWA, and Reversible Predictive Error

:::paragraph
Why do sharp full-parameter Gibbs targets stall in tens of thousands of
dimensions? When $`U(\theta)` scales like $`O(10^4)` at $`T \to 0`, energy
barriers freeze local samplers while driving weights into memorizing crevices.
A principled remedy replaces sharp global Gibbs with a four-part architecture
whose exact finite and measure-theoretic guarantees are verified in `BookProof/MCMC/`.
:::

## Satisficing Targets

:::paragraph
Given any nonnegative data loss or penalty $`L(\theta) \ge 0`, a proper prior
$`P_0`, a declared tolerance ceiling $`\tau > 0`, confinement strength
$`\kappa > 0`, and small tilt $`\alpha \ge 0`, define the *satisficing potential*
:::

$$`\Phi_{\tau,\kappa,\alpha}(\theta) = \kappa\,\psi(L(\theta) - \tau) + \alpha\,L(\theta),`

:::paragraph
where $`\psi` is a smooth hinge such as softplus or the $`C^1` Huberized hinge
$`\psi(u) = \tfrac12\max(0,u)^2`. Because $`\Phi \ge 0`, the Boltzmann density
$`e^{-\Phi(\theta)}` is everywhere at most $`1`, ensuring a normalizable target
probability measure $`\pi_{\tau,\kappa,\alpha}` ($`0 < Z \le 1`) whenever some
region has finite potential. Inside the feasible floor $`\{L(\theta) \le \tau\}`
at $`\alpha = 0`, the Huberized potential and its gradient vanish identically,
and the relative posterior mass of two feasible basins reduces exactly to their
*prior volume ratio*:
:::

```
#check @BookProof.MCMC.SatisficingTarget.huberSatPot_eq_zero_of_le
#check @BookProof.MCMC.SatisficingTarget.isProbabilityMeasure_satTarget
#check @BookProof.MCMC.SatisficingTarget.plateau_odds_bound
#check @BookProof.MCMC.SatisficingTarget.huber_odds_eq_prior_ratio
#check @BookProof.MCMC.SatisficingTarget.huberPh_fderiv_eq_zero_of_le
```

## Prior-Refresh Doeblin Minorization

:::paragraph
Local moves (such as within-basin pCNL) can mix rapidly inside one basin while
remaining trapped behind inter-basin ridges. Mixing a local invariant kernel
$`K_{\mathrm{loc}}` with probability $`\omega \in (0,1]` of proposing an
independent Metropolis–Hastings draw from the prior $`\mu_0` yields a hybrid
Markov kernel `mixtureStepKernel` that preserves the target measure exactly.
Whenever the unnormalized likelihood $`L` is bounded above by $`M > 0`, the
independent-MH step admits the global Doeblin minorant $`c = Z/M` against the
target $`\pi`, guaranteeing explicit total-variation and $`L^2(\pi)`
contraction at rate $`1 - \omega(Z/M)`:
:::

```
#check @BookProof.MCMC.PriorRefreshDoeblin.indStep_tv_bound
#check @BookProof.MCMC.PriorRefreshDoeblin.mixtureStepKernel_isMarkov
#check @BookProof.MCMC.PriorRefreshDoeblin.mixtureStepKernel_invariant
#check @BookProof.MCMC.PriorRefreshDoeblin.mixtureStepKernel_l2_contraction
```

## Intra-Basin SWA and Two Sharp Obstructions

:::paragraph
Once a chain reaches a wide convex basin floor $`U`, equal-weight *Stochastic
Weight Averaging* (SWA),
:::

$$`\theta_{\mathrm{SWA}} = \frac{1}{K}\sum_{k=1}^K \theta_k,`

:::paragraph
stays inside $`U`, lowers convex satisficing loss by Jensen's inequality
(`satPot_swa_le`), and cancels thermal fluctuations: under a reversible
Markov operator with spectral gap $`\gamma`, the squared deviation shrinks at
rate $`\frac{2-\gamma}{K\gamma}` (`swa_variance_bound_of_reversible`).
:::

:::paragraph
Two exact counterexamples show why SWA and informal SGD interpretations must be
scoped carefully:
:::

 1. *The 1:9 anisotropic SGD counterexample (`no_scalar_temperature`):* Take the
    isotropic quadratic $`\tfrac12\|\theta\|^2` and run constant-step SGD
    $`\theta' = (1 - \eta/2)\theta + \eta\xi` ($`0 < \eta < 2`). If the
    gradient-noise variances in two coordinates are $`1` and $`9`, the stationary
    weight variances are $`\frac{\eta}{2-\eta}` and $`\frac{9\eta}{2-\eta}`—in
    exact ratio $`1:9`. Since any scalar-temperature Gibbs law for this isotropic
    quadratic has equal coordinate variances $`T`, *no* scalar temperature
    matches anisotropic constant-LR SGD!
 2. *The ReLU permutation-swap midpoint collapse (`relu_swap_midpoint_collapse`):*
    Consider the two-unit ReLU network $`f_{v_1,v_2}(x) = \max(0, v_1 x) - \max(0, v_2 x)`.
    The weights $`(1, -1)` represent the identity $`x`, while the
    permutation-swapped pair $`(-1, 1)` represents $`-x` (and in a signed-output
    layer, swapping weights together with output sign gives two identical
    functions). Averaging the unaligned weight pairs gives $`(0, 0)`, which
    collapses the network to the identically zero function! SWA is therefore
    valid only *within* a single connected basin, never across unaligned
    inter-basin restarts.

```
#check @BookProof.MCMC.IntraBasinSWA.swa_mem
#check @BookProof.MCMC.IntraBasinSWA.satPot_swa_le
#check @BookProof.MCMC.IntraBasinSWA.swa_variance_bound_of_reversible
#check @BookProof.MCMC.IntraBasinSWA.no_scalar_temperature
#check @BookProof.MCMC.IntraBasinSWA.relu_swap_midpoint_collapse
#check @BookProof.MCMC.IntraBasinSWA.relu_swap_midpoint_error
```

## Reversible Predictive Error

:::paragraph
Finally, how accurately does an $`N`-sample Markov chain average
`mcSampleMean N T f` approximate a posterior expectation $`\pi F`? Rather than
postulating an ad-hoc geometric autocovariance model, applying the SWA
variance bound to the iterates of a reversible Markov operator $`T` with
spectral gap $`\gamma \in (0, 1]` derives the Monte Carlo mean-square error
bound directly from reversibility and the gap:
:::

$$`\left\|\frac{1}{N}\sum_{k=0}^{N-1} T^k f\right\|^2 \le \frac{2 - \gamma}{N\gamma}\,\|f\|^2 \le \frac{2}{N\gamma}\,\|f\|^2,`

:::paragraph
and summing over any finite family of centered observables yields the trace-error
bound in terms of the stationary covariance trace $`\sigma = \mathrm{Tr}\,\Gamma_0`:
:::

```
#check @BookProof.MCMC.PredictiveErrorFromGap.mcSampleMean
#check @BookProof.MCMC.PredictiveErrorFromGap.mcError_bound_of_reversible
#check @BookProof.MCMC.PredictiveErrorFromGap.mcError_le_mcMeanSq
#check @BookProof.MCMC.PredictiveErrorFromGap.mcTraceError_bound
```

# Honest Boundaries and Relation to Physical Nested Fock Space

:::paragraph
Because the ladder calculus in `FockLangevinOperator.lean` reuses creation and
annihilation operators on occupation multi-indices, it is tempting to identify
Gaussian chaos states with the physical quantum fields of Parts IV–VI. That
identification would be false:
:::

 * *Gaussian chaos occupation* counts the polynomial (Hermite/Wiener) degree of
   a classical random variable in $`L^2(\mathcal{N}(0, I_d))`.
 * *Physical outer occupation* in {ref "second-quantization-esa"}[second
   quantization] counts copies of an inner field state under the nested-Fock
   Hamiltonian $`H = d\Gamma(h) = \sum_{i,j} h_{ij}\,C^\dagger(e_i)A(e_j)`, with
   inner sector structure specific to Yang–Mills, QED, gravity, or Navier–Stokes.

:::paragraph
An abstract Hilbert-space coefficient isometry does not equate their vacua,
physical generators, or invariant measures. Moreover, on the machine-learning
side, two major analytical bridges remain open: non-polynomial cross-entropy and
hyperspherical projection losses lie outside the finite-degree polynomial drift
bounds proved in `FockLangevin`, and identifying a concrete full-network
stochastic-gradient sampler kernel with an operator having a verified global
spectral gap in tens of thousands of dimensions remains an empirical and
analytical frontier rather than a proved theorem.
:::

# Summary

The verified mathematical core of Bayesian transformer adaptation establishes:

 * hyperspherical projection has operator norm bounded by $`\|v\|^{-1}`, scale-invariant gradients are orthogonal to the radial vector, and normalized cosine attention has bounded logits and Lipschitz constant $`2`—yielding explicit risk-gradient and mini-batch noise bounds on $`\varepsilon`-separated domains (`BayesianTransformer/`);
 * Gaussian pCN has dimension-free Hermite eigenvalues $`\rho^n` and uniform gap $`1 - \rho^2`, distinct from finite-dimensional spherical Gegenbauer eigenvalues (`BookProof/MCMC/MehlerEigenfunction.lean`, `UnadjustedPCNGap.lean`, `GegenbauerEigenvalue.lean`), while ladder calculus controls constant-coefficient and finite-band polynomial drifts (`FockLangevinOperator.lean`);
 * geometric mixing does not prevent posterior bias—illustrated by the exact $`\mathcal{N}(0.9,1)` vs. $`\mathcal{N}(1,1)` 1D Gaussian counterexample and curvature instability (`GaussianARBenchmark.lean`)—whereas absolute contraction of a reversible invariant kernel transfers to geometric TV convergence (`GeometricErgodicity.lean`, `ConvergenceTheorem.lean`);
 * satisficing potentials produce normalizable targets whose feasible plateau weights reduce to prior mass ratios (`SatisficingTarget.lean`), prior-refresh hybrids give explicit Doeblin $`L^2` contraction (`PriorRefreshDoeblin.lean`), intra-basin SWA reduces variance within convex basins while failing under anisotropic SGD (`no_scalar_temperature`) and inter-basin weight swaps (`relu_swap_midpoint_collapse`, `IntraBasinSWA.lean`), and reversible spectral gaps bound Monte Carlo predictive MSE directly (`PredictiveErrorFromGap.lean`).
