import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "EPR-Completeness, Causality, and a Deterministic Theory" =>
%%%
tag := "epr-complete"
%%%

# Orientation and Status

:::paragraph
The chapter that closes the logical circle of Part III: EPR-completeness,
renormalization and energy-bounded evolution, the classical limit, entropy
monotonicity of doubly-stochastic Markov maps, relativistic causality, and an
explicit deterministic model via inverse-transform sampling. It opens with a
negative measure-theoretic theorem — there is no uniform probability measure on
a countable space — which explains why continuous seed spaces are unavoidable,
and uses the chapters before it in Parts I–III.
:::

:::paragraph
The route: no uniform countable measure, the two kinds of incompleteness
(distinguishing stochastic incompleteness from hidden-variable non-Markov
incompleteness, as in Einstein's 1936 essay), ensemble forecasting and
energy-bounded evolution, the classical limit and the "five fingers" $`L^2`
density intuition, entropy monotonicity for doubly-stochastic Markov mixing
versus reversible unitary evolution, relativistic causality, and a worked
three-outcome inverse-transform deterministic model with an honest accounting of
signal-locality versus Bell non-locality.
:::

:::paragraph
The formal proofs live in `BookProof/ChapterNoUniformCountable.lean`,
`BookProof/EnergyBand/ChapterEnergyBandDecomposition.lean`,
`BookProof/EnergyBand/ChapterEnergyBoundedEvolution.lean`,
`BookProof/ChapterClassicalLimit.lean`,
`BookProof/Reconstruction/ChapterMarkovEntropy.lean`,
`BookProof/Causality/ChapterCausality.lean`, and
`BookProof/Causality/ChapterInverseTransform.lean`. The measure-theoretic,
energy-band, $`L^2`-density, entropy, and inverse-transform theorems are all
formally proved; the Dirac propagator remark for free relativistic fields and
the philosophical reading of EPR and Einstein (1936) remain explanatory context.
:::

# No Uniform Measure on a Countable Space

:::paragraph
We begin with a negative measure-theoretic fact that shapes the entire
construction below: there is *no uniform probability measure on a countably
infinite space*. Rationals or integers alone cannot carry a uniform prior.
Indeed, if every singleton $`\{a\}` in a countably infinite measurable space
$`\alpha` had the same measure $`c \in [0,\infty]`, countable additivity would
force the total measure to be $`\sum_{a \in \alpha} c`, which equals $`0` when
$`c = 0` and $`\infty` when $`c > 0` — never $`1`:
:::

```
#check @BookProof.ChapterNoUniformCountable.no_uniform_countable_measure
#check @BookProof.ChapterNoUniformCountable.no_uniform_measure_nat
```

:::paragraph
A standard probability space — combining discrete atomic parts with a genuine
continuum — is therefore *irreducible*: it cannot be replaced by a countable
model carrying a uniform measure. This is both why the wave-function
parametrization lives on a continuum and why the deterministic seed model at the
end of this chapter requires the unit interval $`[0, 1)` rather than a countable
set of seeds.
:::

# Two Kinds of Incompleteness

:::paragraph
The source manuscript separates *two* distinct kinds of incompleteness that a
stochastic process can exhibit, and argues that the EPR paradox arises from
conflating them.
:::

: Stochastic incompleteness

  The root of probability is *absence of information*. Any deterministic process
  embeds unambiguously into a stochastic one via Dirac delta distributions, but
  a stochastic process cannot be turned back into a deterministic one without
  supplying *new information*. This kind of incompleteness is built into every
  statistical theory.

: Non-Markov incompleteness

  Any *non-Markov* stochastic process can be realized as a *Markov* process in
  which some state-defining variables are hidden (unobserved). Conversely, hiding
  variables of an irreducible Markov process yields a non-Markov process.
  Physical Brownian motion is the classic example: the underlying molecular
  dynamics is deterministic and Markov, while the observed position alone looks
  non-Markov because the bath degrees of freedom are omitted.

# Quantum Mechanics Has Only the First Kind

:::paragraph
In quantum mechanics, any sequence of measurements *is* a Markov stochastic
process: given the collapsed state immediately after a measurement, the
probabilities of the next measurement depend only on that present state, not on
earlier history. Quantum mechanics therefore has *stochastic* incompleteness —
as every statistical theory must — but it does *not* have *non-Markov*
incompleteness.
:::

:::paragraph
In his 1936 essay *Physics and Reality*, Einstein explicitly separated these two
notions, contrasting *"incompleteness of the laws"* (the statistical nature of
quantum predictions — stochastic incompleteness) with *"incompleteness of the
representation"* (missing variables — non-Markov incompleteness), and argued that
quantum mechanics ought to emerge as a limiting case of a deterministic foundation
just as thermodynamics emerges from classical mechanics.
:::

:::paragraph
The EPR argument attempts to infer the non-Markov kind from the stochastic kind:
because position and momentum cannot both be predicted simultaneously, EPR argue
they must simultaneously exist as hidden "elements of reality." The manuscript's
rebuttal rests on two points already proved in this book. First, because *every*
probability distribution admits a wave-function parametrization, there is no
mathematical theorem making deterministic models more fundamental than
statistical ones — stochastic incompleteness is harmless, and quantum mechanics
is already a *complete statistical theory* in EPR's sense. Second, by
{ref "deterministic-transformations"}[the stochastic-process theorem], the EPR
setup implicitly assumes a joint probability distribution for the separated
particles *between* preparation and measurement, whereas a non-deterministic
time-evolution defines no such intermediate stochastic process.
:::

# Ensemble Forecasting, Renormalization, and Energy-Bounded Evolution

:::paragraph
As {ref "conditional-unitary"}[unitary inference] and
{ref "free-field"}[the free-field construction] explain, one can form a
probability space of probability spaces — an ensemble of statistical models,
called *ensemble forecasting*. Assuming linear unitary evolution on the
overarching ensemble imposes essentially no linearity restriction on the
individual models inside it, which may remain non-linear.
:::

:::paragraph
Using the free-field parametrization, a quantum time-evolution can be
diagonalized over its spectrum into a direct integral of simple modes. To make a
continuous spectrum tractable with finite resources, the manuscript decomposes
the energy spectrum into countably many narrow bands of width $`\varepsilon > 0`
(`band E ε k = E⁻¹([kε, (k+1)ε))`), splitting $`L^2` orthogonally as
$`L^2(X,\mu) = \bigoplus_{k \in \mathbb{Z}} L^2(\mathrm{band}_k, \mu)` so that
on each band the evolution $`e^{-itE(x)}` stays within $`|t|\varepsilon` of a
single scalar phase $`e^{-itk\varepsilon}`:
:::

```
#check @BookProof.EnergyBandDecomposition.band
#check @BookProof.EnergyBandDecomposition.lintegral_eq_tsum_band
#check @BookProof.EnergyBandDecomposition.norm_evolution_sub_scalar_le
```

:::paragraph
The manuscript presents this band decomposition — together with restricting
initial conditions to physically realizable energy ranges — as the mathematical
core of *renormalization*: real experimental apparatuses never access infinite
energies, so within a bounded energy window $`|E| \le E_{\max}` one can predict
the evolution using effective models with finitely many active bands.
`BookProof.ChapterEnergyBoundedEvolution` formalizes exactly this consequence of
an energy bound (`EnergyLimited E μ Emax f`):
:::

```
#check @BookProof.ChapterEnergyBoundedEvolution.EnergyLimited
#check @BookProof.ChapterEnergyBoundedEvolution.energyLimited_evol
#check @BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol_sub_evol_le
#check @BookProof.ChapterEnergyBoundedEvolution.eLpNorm_difference_quotient_le
```

:::paragraph
Reading them: the energy window $`|E| \le E_{\max}` is conserved by the unitary
evolution (`energyLimited_evol`); the trajectory is Lipschitz in time with
constant $`E_{\max}\|\psi\|_2` (`eLpNorm_evol_sub_evol_le`); and every
difference quotient $`\|(U(t)\psi - \psi)/t\|_2 \le E_{\max}\|\psi\|_2` stays
uniformly bounded in $`t \neq 0` (`eLpNorm_difference_quotient_le`), ruling out
a divergent time-derivative for any energy-bounded initial state. (The further
claim that each continuous band reduces to *few* effective variables is an
empirical and analytic programme note, not part of these finite-band theorems.)
:::

# The Classical Limit: When Probabilities Become Calculable

:::paragraph
When can one discard probabilities in coordinate space and recover classical
mechanics? The manuscript stresses that the conditions are heuristic rather than
exact: *classical mechanics is never exact at any energy scale; quantum mechanics
is always needed*. Still, why do macroscopic objects behave so cleanly in a
continuum space-time? The manuscript illustrates the puzzle concretely: *we can
"see" that we have "five" fingers on our hand, yet why discrete macroscopic
counts resolve cleanly in a continuum space-time is not obvious.*
:::

:::paragraph
The mathematical mechanism is the density of calculable functions in $`L^2`. On
any compact domain equipped with a finite weakly regular Borel measure, step
functions, continuous functions, and polynomials are all dense in $`L^2`:
:::

```
#check @BookProof.ChapterClassicalLimit.simpleFunc_dense_L2
#check @BookProof.ChapterClassicalLimit.continuousMap_denseRange_L2
#check @BookProof.ChapterClassicalLimit.polynomial_denseRange_L2
#check @BookProof.ChapterClassicalLimit.exists_polynomial_approx_L2
```

:::paragraph
Every bounded function on a compact domain can therefore be approximated *in the
$`L^2` average* over that domain by calculable polynomials or step functions. In
macroscopic phenomena — such as perceiving five fingers or partitioning a large
domain in a numerical solver — we effectively average over spatial regions, so
calculable functions suffice. In *microscopic* phenomena like
{ref "double-slit"}[the double-slit experiment], opening one slit or two
produces a macroscopic difference at the screen, and spatial averaging destroys
the very effect under study; there only the *probabilities* admit calculable
$`L^2` approximations, not the underlying trajectories. Likewise, chaos and
finite-time ODE singularities occur in functions computable for at least a small
finite time, whereas genuinely uncomputable functions resist approximation over
any finite interval.
:::

# Markov Processes Are Monotone in Entropy

:::paragraph
Why can a Markov mixing process not generate an arbitrary reversible
time-evolution? There is an entropy ordering along which doubly-stochastic Markov
steps are monotone. Applying any doubly-stochastic transition matrix $`M`
(nonnegative entries, row and column sums equal to $`1`) to a probability vector
$`p` cannot decrease its Shannon entropy $`H(p) = -\sum_a p_a \log p_a` (proved
by Jensen's inequality on the concave function $`-x\log x`), whereas a
permutation matrix — a deterministic, invertible relabelling — leaves entropy
unchanged:
:::

```
#check @BookProof.ChapterMarkovEntropy.entropy_applyMarkov_ge
#check @BookProof.ChapterMarkovEntropy.permMatrix_doublyStochastic
#check @BookProof.ChapterMarkovEntropy.entropy_applyMarkov_permMatrix
```

:::paragraph
Notice an important distinction here. *Doubly-stochastic Markov mixing* is
entropy-nondecreasing and therefore irreversible whenever genuine mixing occurs.
That is distinct from *Bayesian conditioning* on observed data
({ref "sequential-bayes"}[sequential Bayes]), which is not doubly-stochastic
mixing and ordinarily *decreases* entropy as observations concentrate the
posterior. Unitary quantum evolution sits on the reversible side: it forms a
group generalizing deterministic permutations, so it can generate
non-deterministic outcome distributions upon measurement without behaving as an
entropy-increasing Markov semigroup between measurements.
:::

# Relativistic Causality

:::paragraph
Now restrict to a *free* relativistic system, where the free Dirac equation is
well-defined and its propagator vanishes at space-like separation — meaning the
quantum probability of faster-than-light propagation is zero. A deterministic
theory *compatible* with relativistic quantum mechanics is one whose ensemble
statistics reproduce those quantum predictions. Since the faster-than-light
probability is zero, *almost no* member of the deterministic ensemble can move
faster than light.
:::

:::paragraph
`BookProof.Causality` formalizes this on top of the inverse-transform seed space
$`[0, 1)`: if $`S` is any finite set of faster-than-light outcomes with quantum
total probability $`\sum_{k \in S} p_k = 0`, then the union of seed intervals
producing outcomes in $`S` has Lebesgue measure zero (`causality`), so for
almost every seed $`u \in [0, 1)` the decoded outcome avoids $`S`
(`causality_ae`):
:::

```
#check @BookProof.Causality.seedSet_biUnion_measure
#check @BookProof.Causality.causality
#check @BookProof.Causality.causality_ae
```

# A Deterministic Theory Exists: Inverse-Transform Sampling

:::paragraph
Does a deterministic theory reproducing quantum probabilities actually exist?
Yes, via classical *inverse-transform sampling*. For any discrete quantum
experiment with outcome probabilities $`p_0, \dots, p_{n-1} \ge 0` summing to
$`1`, define the cumulative distribution function
$`\mathrm{cdf}(k) = \sum_{i < k} p_i` and partition the continuous seed interval
$`[0, 1)` into half-open *seed sets*:
:::

$$`\mathrm{seedSet}(k) = \big[\,\mathrm{cdf}(k),\; \mathrm{cdf}(k+1)\,\big).`

```
#check @BookProof.InverseTransform.cdf_monotone
#check @BookProof.InverseTransform.seedSet_measure
#check @BookProof.InverseTransform.seedSet_disjoint
#check @BookProof.InverseTransform.seedSet_cover
#check @BookProof.InverseTransform.seedSet_total_measure
```

:::paragraph
These theorems verify that $`\mathrm{cdf}` is monotone, each $`\mathrm{seedSet}(k)`
has Lebesgue measure $`p_k`, the intervals are pairwise disjoint, they cover
$`[0, 1)` completely, and their measures sum to $`1`. As established in the
opening section (`no_uniform_countable_measure`), the seed space must be the
continuum $`[0, 1)` rather than a countable set because no uniform probability
measure exists on a countably infinite set.
:::

:::paragraph
A concrete three-outcome example shows how the deterministic decoder works. Take
probabilities $`p_0 = \tfrac{1}{2}`, $`p_1 = \tfrac{1}{3}`, and
$`p_2 = \tfrac{1}{6}`. Then $`\mathrm{cdf}(0) = 0`, $`\mathrm{cdf}(1) = \tfrac{1}{2}`,
$`\mathrm{cdf}(2) = \tfrac{5}{6}`, and $`\mathrm{cdf}(3) = 1`, partitioning
$`[0, 1)` into
:::

$$`\mathrm{seedSet}(0) = \Big[0,\, \frac{1}{2}\Big), \qquad \mathrm{seedSet}(1) = \Big[\frac{1}{2},\, \frac{5}{6}\Big), \qquad \mathrm{seedSet}(2) = \Big[\frac{5}{6},\, 1\Big).`

:::paragraph
Draw a uniform seed $`u \in [0, 1)` — say $`u = 0.72`. Because
$`\tfrac{1}{2} \le 0.72 < \tfrac{5}{6}`, the deterministic map assigns outcome
$`1` with zero ambiguity; if a fourth outcome $`k = 3` were physically forbidden
(e.g. superluminal, $`p_3 = 0`), its seed set $`[1, 1) = \emptyset` has measure
zero (`causality`). Repeating the experiment with independent uniform seeds
$`u \in [0, 1)` reproduces the exact quantum distribution.
:::

:::paragraph
An honest accounting of what this construction does and does not achieve is
essential. The manuscript is candid that such a theory is metaphysically
unappealing (one would have to "program" each particle with a pseudo-random
seed), and notes that it is *not* super-deterministic: the experimenter remains
free to choose measurement settings independently of the seed $`u`. For single
systems and free relativistic fields, it is *signal-local* — marginals obey
relativistic no-signalling (`causality_ae`). In a bipartite Bell experiment,
however, reproducing the Bell-violating joint correlations $`p(x, y \mid a, b)`
from a single seed $`u \in [0, 1)` requires the joint CDF partition map itself to
depend on *both* Alice's setting $`a` and Bob's setting $`b` — violating Bell's
factorizability (local parameter independence) while respecting no-signalling.
Its value is logical rather than physical: it exhibits an explicit, complete,
deterministic, causality-respecting model matching single-experiment quantum
statistics, showing precisely where the extra assumptions of EPR and Bell enter.
:::

# Summary

 * There is no uniform probability measure on a countably infinite space
   (`no_uniform_countable_measure`), so standard probability spaces and
   deterministic seed models require a genuine continuum.
 * Stochastic processes have two kinds of incompleteness: *stochastic* (missing
   information) and *non-Markov* (hidden variables), corresponding to Einstein's
   (1936) distinction between incompleteness of laws and incompleteness of
   representation; quantum mechanics has only the harmless stochastic kind and
   is EPR-complete.
 * Decomposing a continuous spectrum into energy bands (`band`) and bounding the
   energy window (`EnergyLimited`) gives Lipschitz evolution and uniformly
   bounded difference quotients (`eLpNorm_difference_quotient_le`), grounding
   effective few-band renormalization.
 * Calculable functions are dense in $`L^2` (`ChapterClassicalLimit`), explaining
   why macroscopic averages resolve cleanly ("five fingers") while microscopic
   interference experiments still require probabilities.
 * Doubly-stochastic Markov mixing never decreases Shannon entropy
   (`entropy_applyMarkov_ge`), whereas permutations preserve it — distinct from
   Bayesian conditioning on data and from reversible unitary group evolution.
 * Any deterministic ensemble matching relativistic quantum predictions assigns
   measure zero to superluminal outcomes (`causality_ae`), and inverse-transform
   sampling on $`[0, 1)` realizes such a deterministic, non-superdeterministic,
   signal-local decoder (with joint-setting dependence needed for bipartite Bell
   correlations).
