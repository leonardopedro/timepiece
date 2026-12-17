import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Appendix: Infinite-Sequence Strong Law of Large Numbers" =>
%%%
tag := "measurement-lln"
number := false
%%%

# Orientation and Status

:::paragraph
*Why this chapter is in the Appendices:* The almost-sure convergence statement (`∀ᵐ ω ∂μ`,
`N → ∞`) quantifies over infinite i.i.d. measurement sequences $`(M_i)_{i \in \mathbb{N}}`
and `Filter.atTop` limits, which live outside the strictly finite $`\mathrm{U\text{-}SMK}_{2M}`
object theory (whereas the finite-sample Chebyshev $`O(1/\sqrt{N})` variance bound in
`TotalVariance` holds finitarily at every finite horizon $`N`).
:::

:::paragraph
This appendix supplies the classical infinite-sequence empirical bridge from abstract
probability measures to observed measurement frequencies. The formal results cited below
establish the *strong law of large numbers* in full: assuming a probability space
$`(\Omega, \mu)` and a sequence of measurable, pairwise independent,
identically distributed $`\mathrm{Fin}\, k`-valued measurements $`(M_i)_{i \in \mathbb{N}}`,
both empirical outcome frequencies and running averages of any observable
$`f : \mathrm{Fin}\, k \to \mathbb{R}` converge *almost surely* (`∀ᵐ ω ∂μ`) to
their theoretical expectations, via Mathlib's `ProbabilityTheory.strong_law_ae_real`.
:::

:::paragraph
In the tour this chapter connects back to
{ref "total-variance"}[the law of total variance] in Part I (Probability as
Coherent Belief) and to {ref "born-reproduces"}[the surjectivity of the Born
map] in Part II (Wave-functions, Euler's Formula, and the Born Rule). The route:
frequencies converge to probabilities, the measurement setup, almost-sure
convergence of frequencies and observable averages, the Chebyshev / $`1/N`
variance bridge to the variance decomposition, why this closes the loop, and
honest boundaries.
:::

:::paragraph
All formal claims are verified in `BookProof/ChapterMeasurementLLN.lean`
(namespace `BookProof.ChapterMeasurementLLN`).
:::

# Frequencies Converge to Probabilities

A probability distribution makes a testable promise: if you prepare a system
repeatedly in the same state and perform independent measurements, the
*relative frequency* of each outcome converges to its probability. This is the
*strong law of large numbers*, and it bridges the coherent belief measure of
Part I, the wave-function parametrization of Part II, and laboratory statistics.
The source manuscript relies on this principle in its discussion of *ensemble
forecasting*: repeated independent measurements reproduce the underlying
probability distribution in the infinite-measurement limit.

# The Setup

Model a sequence of repeated measurements with $`k` possible outcomes as
measurable random variables $`M_i : \Omega \to \mathrm{Fin}\, k` ($`i \in \mathbb{N}`)
on a probability space $`(\Omega, \mu)`. For a fixed outcome $`a \in \mathrm{Fin}\, k`,
its *indicator* $`\mathbf{1}_{M_i = a}` (`outcomeIndicator M a i`) is $`1`
when the $`i`-th measurement yields $`a` and $`0` otherwise. Integrating the
indicator recovers the exact outcome probability:

$$`\int_\Omega \mathbf{1}_{M_i = a}\, d\mu = \mu(M_i = a).`

```
#check @BookProof.ChapterMeasurementLLN.outcomeIndicator_integral
```

# Almost-Sure Convergence of Frequencies and Averages

Assume that the measurements $`(M_i)_{i \in \mathbb{N}}` satisfy three explicit
hypotheses:

 * *Measurability*: `Measurable (M i)` for every $`i`;
 * *Pairwise independence*: `Pairwise (fun i j => IndepFun (M i) (M j) μ)`;
 * *Identical distribution*: `IdentDistrib (M i) (M 0) μ μ` for every $`i`.

Under these hypotheses, define the empirical *frequency* of outcome $`a` over
the first $`N` measurements as

$$`f_N(a)(\omega) = \frac{1}{N}\sum_{i < N} \mathbf{1}_{M_i(\omega) = a}.`

Because any function $`f : \mathrm{Fin}\, k \to \mathbb{R}` on a finite outcome
set is automatically measurable and bounded (hence integrable on a probability
space), the composed observables $`f \circ M_i` inherit pairwise independence
and identical distribution. Applying Mathlib's `strong_law_ae_real` yields
*almost-sure convergence* for any observable $`f`:

$$`\lim_{N \to \infty} \frac{1}{N}\sum_{i < N} f(M_i(\omega)) = \int_\Omega f(M_0(\omega'))\, d\mu(\omega') \qquad \text{for } \mu\text{-almost every } \omega \in \Omega,`

and specializing $`f` to the indicator of outcome $`a` gives almost-sure
convergence of the empirical frequencies $`f_N(a) \to \mu(M_0 = a)`:

```
#check @BookProof.ChapterMeasurementLLN.measurement_average_tendsto
#check @BookProof.ChapterMeasurementLLN.measurement_frequency_tendsto
```

# Connection to the Variance Decomposition

A quick $`L^2` calculation connects this directly to
{ref "total-variance"}[the law of total variance] in Part I. For i.i.d. outcome
indicators $`I_i = \mathbf{1}_{M_i = a}` with mean $`p = \mu(M_0 = a)` and
per-trial variance $`\sigma^2 = p(1 - p) \le 1/4`, the sample frequency
$`f_N(a) = \frac{1}{N}\sum_{i<N} I_i` has variance
$`\mathrm{Var}(f_N(a)) = \frac{p(1 - p)}{N} \le \frac{1}{4N}`, so Chebyshev's
inequality gives $`\mu(|f_N(a) - p| \ge \varepsilon) \le \frac{p(1 - p)}{N\varepsilon^2} \to 0`
(mean-square concentration at rate $`O(1/\sqrt{N})`), while `strong_law_ae_real`
upgrades this to *almost-sure* convergence along individual infinite histories.

In the language of `TotalVariance`, $`\mathrm{Var}[Y] = \mathrm{within} + \mathrm{between}`:
the *epistemic* (between-group) uncertainty about the underlying distribution
shrinks like $`1/N` as repeated measurements accumulate and $`f_N` locks onto the
true probabilities, whereas the *aleatoric* (within-group) variance $`p(1 - p)`
of each individual outcome remains irreducible and characterizes the limiting
distribution itself.

# Why This Closes the Loop

The Born-rule parametrization of Part II assigns probabilities
$`p_k = |\psi_k|^2` to outcomes. The strong law of large numbers supplies the
operational meaning of those numbers: for repeated independent preparations of
the same state, the limiting relative frequencies are almost surely equal to
$`|\psi_k|^2`. A wave-function is therefore not a mysterious external object;
it is a *parametrization of the long-run statistics* of an experiment, and
{ref "born-reproduces"}[the surjectivity of the Born map] guarantees that every
conceivable finite set of long-run frequencies is realized by some wave-function.
The coherent-belief foundations of Part I, the wave-function geometry of
Part II, and the frequentist limit of Part X meet here.

# Honest Boundaries

`measurement_frequency_tendsto` and `measurement_average_tendsto` rely
explicitly on pairwise independence (`Pairwise IndepFun`) and identical
distribution (`IdentDistrib`) across the finite outcome space $`\mathrm{Fin}\, k`.
When sequential measurements are adaptive, correlated, or drawn from a
time-varying law (for instance, under sequential Bayesian updating without
re-preparation), those i.i.d. hypotheses do not apply and must be replaced by
martingale or ergodic convergence theorems.

# Summary

For any measurable, pairwise independent, identically distributed sequence of
finite-outcome measurements $`M_i : \Omega \to \mathrm{Fin}\, k`, the empirical
outcome frequencies and sample averages of any real observable converge
*almost surely* (`∀ᵐ ω ∂μ`) to their exact expectations
(`measurement_frequency_tendsto`, `measurement_average_tendsto`, proved via
`strong_law_ae_real`). Paired with the $`1/N` estimator-variance decay of
Chebyshev and {ref "total-variance"}[the law of total variance], this closes the
programme's loop between Part I probability, Part II Born amplitudes, and
long-run empirical frequencies.
