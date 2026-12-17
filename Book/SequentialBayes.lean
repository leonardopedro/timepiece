import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean


#doc (Manual) "Bayesian Updating Is Associative" =>
%%%
tag := "sequential-bayes"
%%%

# Orientation and Status

:::paragraph
The second instrument of the probability part: the coherence property that
makes a posterior a genuine state of knowledge — updating in any order gives the
same answer. It follows {ref "dutch-book"}[the Dutch-book chapter] (which fixed
the simplex as the target) and precedes
{ref "max-entropy"}[the maximum-entropy chapter], which builds on the uniform
prior characterized here.
:::

:::paragraph
The route: one-piece-at-a-time updating and its associativity, the sketch proof,
the verified statement, the fact that every prior is a posterior from the
uniform prior, the precise sense in which non-informativeness is
coordinate-dependent, why the uniform prior is special only within a
parametrization — and the Gaussian sphere-limit construction that the later
physics uses in
{ref "solovay-tensor"}[the Solovay–Kopperman chapter].
:::

:::paragraph
The proofs are spread across six self-contained modules:
`BookProof/ChapterSequentialBayes.lean` (associativity of updating),
`BookProof/ChapterUniformPriorPosterior.lean` (every finite prior as a uniform
posterior), `BookProof/Causality/ChapterInverseTransform.lean` (cumulative
reparametrization on $`[0,1)`), `BookProof/ChapterUniformPrior.lean` (relabeling
invariance and MAP/MLE equivalence), `BookProof/ChapterNoUniformCountable.lean`
(impossibility of a countable uniform measure), and
`BookProof/ChapterSolovay.lean` (the infinite-dimensional Mehler tail).
:::

# Updating One Piece of Evidence at a Time

:::paragraph
Bayesian inference updates a *prior* distribution into a *posterior* by
multiplying by a likelihood and renormalizing. On a finite hypothesis space
$`X`, with prior $`\pi : X \to \mathbb{R}` and likelihood weight
$`\ell : X \to \mathbb{R}`, the update is
:::

$$`\mathrm{bayesUpdate}(\pi, \ell)(x) = \frac{\pi(x)\,\ell(x)}{\sum_{x'} \pi(x')\,\ell(x')}.`

:::paragraph
The denominator is the *evidence* — the total probability of the observation —
and it is what makes the posterior sum to one.
:::

:::paragraph
Now suppose two observations arrive. There are two ways to use them:
:::

 * *Sequentially.* Update on the first observation, take the resulting posterior
   as the new prior, and update again on the second.
 * *In a batch.* Multiply the prior by the product likelihood
   $`\ell_1(x)\,\ell_2(x)` and renormalize once.

:::paragraph
The fundamental coherence property of Bayesian inference is that *these two
procedures give exactly the same posterior*. The order in which evidence is
processed, and whether it is processed one item at a time or all at once, is
irrelevant. This is the associativity of Bayesian updating.
:::

# A Worked Two-Hypothesis Example

:::paragraph
Suppose a coin is either fair ($`H_1`, with $`\Pr(\mathrm{Heads}\mid H_1) = 0.5`)
or biased ($`H_2`, with $`\Pr(\mathrm{Heads}\mid H_2) = 0.75`), and we start with
the prior $`\pi(H_1) = 0.5`, $`\pi(H_2) = 0.5`. Now observe two conditionally
independent flips: first Heads ($`\ell_1 = (0.5, 0.75)`), then Tails
($`\ell_2 = (0.5, 0.25)`).
:::

 * *Sequential updating.* After Heads, the unnormalized weights are
   $`0.5 \times 0.5 = 0.25` and $`0.5 \times 0.75 = 0.375`, with first-step
   evidence $`Z_1 = 0.25 + 0.375 = 0.625`, so the intermediate posterior is
   $`\pi_1 = (0.25/0.625,\, 0.375/0.625) = (0.4,\, 0.6)`. Updating $`\pi_1` on
   Tails gives unnormalized weights $`0.4 \times 0.5 = 0.20` and
   $`0.6 \times 0.25 = 0.15`, second-step evidence $`Z_2 = 0.20 + 0.15 = 0.35`,
   and final posterior
   $`\pi_2 = (0.20/0.35,\, 0.15/0.35) = (\tfrac{4}{7},\, \tfrac{3}{7})`.
 * *Batch updating.* Using the product likelihood
   $`\ell_1\ell_2 = (0.5 \times 0.5,\, 0.75 \times 0.25) = (0.25,\, 0.1875)` on
   the original prior gives unnormalized weights $`(0.125,\, 0.09375)` and batch
   evidence $`Z_{\mathrm{batch}} = 0.125 + 0.09375 = 0.21875 = Z_1 Z_2`.
   Dividing by $`0.21875` again yields
   $`(0.125/0.21875,\, 0.09375/0.21875) = (\tfrac{4}{7},\, \tfrac{3}{7})`.

:::paragraph
Both routes land on the exact same posterior $`(\tfrac{4}{7}, \tfrac{3}{7})`,
and the second-step evidence $`Z_2 = 0.35` is precisely $`Z_{\mathrm{batch}}/Z_1 =
0.21875/0.625`.
:::

# Sketch Proof

:::paragraph
Write the evidence of the first update as
$`Z_1 = \sum_x \pi(x)\ell_1(x)`. After the first update the prior is
$`\pi_1(x) = \pi(x)\ell_1(x)/Z_1`. Updating $`\pi_1` on $`\ell_2` gives
:::

$$`\pi_2(x) = \frac{\pi_1(x)\,\ell_2(x)}{\sum_{x'} \pi_1(x')\,\ell_2(x')} = \frac{\dfrac{\pi(x)\ell_1(x)}{Z_1}\,\ell_2(x)}{\sum_{x'} \dfrac{\pi(x')\ell_1(x')}{Z_1}\,\ell_2(x')}.`

:::paragraph
The factor $`1/Z_1` appears in every term of both numerator and denominator, so it
*cancels*:
:::

$$`\pi_2(x) = \frac{\pi(x)\,\ell_1(x)\,\ell_2(x)}{\sum_{x'} \pi(x')\,\ell_1(x')\,\ell_2(x')} = \mathrm{bayesUpdate}(\pi,\,\ell_1\ell_2)(x).`

:::paragraph
The intermediate normalization is exactly what disappears. This is why a Bayesian
agent never needs to remember _how_ it accumulated its evidence — only the current
posterior matters, and it is the same as if all the evidence had been weighed at
once.
:::

# The Verified Statement

:::paragraph
The associativity, and the bookkeeping that the second-step evidence factorizes
correctly, are proved in `BookProof.ChapterSequentialBayes`:
:::

```
#check @BookProof.ChapterSequentialBayes.sequential_eq_batch
#check @BookProof.ChapterSequentialBayes.bayesUpdate_evidence
```

:::paragraph
The same module also confirms the basic sanity of the update — the posterior is
non-negative and, given positive evidence, sums to one:
:::

```
#check @BookProof.ChapterSequentialBayes.bayesUpdate_nonneg
#check @BookProof.ChapterSequentialBayes.bayesUpdate_sum_one
```

# Every Prior Is a Posterior From the Uniform Prior

:::paragraph
A fact the source manuscript uses repeatedly is that *no finite prior is
primitive*. Any finite prior can be obtained by starting from the uniform prior
and conditioning on suitable data.
:::

:::paragraph
Given a target distribution $`q` on $`X`, define a binary likelihood
:::

$$`L(x, \mathsf{true}) = q(x), \qquad L(x, \mathsf{false}) = 1 - q(x).`

:::paragraph
Starting from any positive constant prior and conditioning on the outcome
$`\mathsf{true}`, the posterior is exactly $`q`. So the choice of a prior can always
be re-expressed as the choice of a likelihood acting on the uniform prior.
:::

```
#check @BookProof.ChapterUniformPriorPosterior.exists_likelihood_uniform_prior_posterior
```

:::paragraph
This is sometimes misread as saying that the uniform prior is the natural,
non-informative starting point. It says no such thing. The information has not
vanished; it has only *moved from the prior into the likelihood*. The uniform
prior is not privileged here — it is merely a convenient origin from which every
other prior is reachable. The next sections make precise both why the uniform prior
is _not_ intrinsically special, and what is actually true in the slogan "there are
no non-informative priors."
:::

# The Real Sense: Non-Informativeness Is Coordinate-Dependent

:::paragraph
The slogan refers to a different and deeper fact:
*non-informativeness is not invariant under a change of coordinates.* A density
that is flat — and therefore apparently non-informative — in one parametrization is
generally _not_ flat in another. Under a smooth reparametrization $`y = f(x)` the
density picks up the Jacobian factor $`|dx/dy|`, so a constant $`p_x` becomes a
non-constant $`p_y`. The prior that "assumed nothing" in the $`x`-coordinates quietly
assumes something in the $`y`-coordinates.
:::

:::paragraph
The converse is just as important, and it is what removes any special status the
uniform prior might seem to have: *any prior that is non-null on a finite set of
events can be made uniform on that same set by a reparametrization.* Given a
distribution $`p` on $`\{0, \dots, n-1\}` with $`p_k > 0`, form its cumulative sum
$`\mathrm{cdf}(k) = \sum_{i<k} p_i` and partition the unit interval into the seed
intervals $`[\mathrm{cdf}(k), \mathrm{cdf}(k+1))`, whose lengths are exactly the
$`p_k`. A _uniform_ seed on $`[0,1)`, decoded by which interval it falls in,
reproduces $`p`; read the other way, the cumulative-sum map sends $`p` back to the
uniform measure. The two distributions are the _same_ prior written in different
coordinates:
:::

```
#check @BookProof.InverseTransform.seedSet_measure
#check @BookProof.InverseTransform.seedSet_cover
#check @BookProof.InverseTransform.seedSet_total_measure
```

:::paragraph
So uniformity is not an intrinsic property of a prior at all. It is a property of a
prior _relative to a chosen parametrization_. On a finite set every non-null prior
is "uniform in disguise," and which disguise counts as the neutral one is itself an
informative choice. _This_ is the precise sense of "there are no non-informative
priors": an apparently non-informative prior becomes apparently informative the
moment the coordinates are changed — and an apparently informative one can be made
to look non-informative just as easily. The measure-theoretic obstructions behind
the same slogan are taken up in
{ref "null-measure"}[null-measure sets need not be small] and
{ref "free-field"}[the free-field chapter].
:::

# The Uniform Prior Is Special Only Within a Parametrization

:::paragraph
None of this means the standard characterizations of the uniform prior are false.
They are true — and worth proving — but each of them is a statement _relative to a
fixed parametrization_, and that caveat is essential.
:::

:::paragraph
Within a fixed labeling of the hypotheses, the uniform prior is the *unique* prior
that treats all labels symmetrically: a prior unchanged under every permutation of
the labels must be constant, and a constant probability distribution on a finite
non-empty space is the uniform one, $`1/|X|`.
:::

```
#check @BookProof.ChapterUniformPrior.isRelabelingInvariant_iff_constant
#check @BookProof.ChapterUniformPrior.normalized_isRelabelingInvariant_eq_uniform
```

:::paragraph
But "relabeling-invariant" privileges one particular labeling of the hypotheses.
The previous section showed that any non-null prior can be reparametrized into the
uniform one; in those new coordinates it is the reparametrized prior, not the old
uniform one, that is "the invariant" prior. Symmetry under relabeling is a property
of the _coordinate system_, not an intrinsic property that singles out one prior
across all parametrizations. The same caveat attaches to the maximum-entropy
characterization ({ref "max-entropy"}[the maximum-entropy chapter]): entropy is
computed with respect to a chosen base measure, and changing coordinates changes
which distribution maximizes it.
:::

:::paragraph
A useful corollary connects two estimators that are often confused. The
*maximum a posteriori* (MAP) estimate maximizes the posterior
$`\pi(x)\,\ell(x)`; the *maximum-likelihood* (MLE) estimate maximizes
$`\ell(x)` alone. Under a positive uniform prior the factor $`\pi(x)` is constant,
so the two coincide:
:::

```
#check @BookProof.ChapterUniformPrior.uniform_prior_isMAP_iff_isMLE
```

:::paragraph
This is the rigorous content of the common advice that "maximum likelihood is
Bayesian inference with a flat prior" — always understood as "flat _in the chosen
coordinates_."
:::

# Gaussian Priors and the Mehler Sphere Limit

:::paragraph
On a *finite* set of events, then, uniform priors are cheap: any non-null prior
can be reparametrized into one. But that uniformity is parametrization-dependent,
hence not genuinely non-informative. The genuinely new case is not a merely
_countably_ infinite set of events but an *infinite-dimensional space* of events —
infinitely many degrees of freedom. There is no Lebesgue probability measure on such
a space ({ref "free-field"}[no translation-invariant finite measure]), and the
reparametrization trick that worked in finite dimension is exactly what destroys
uniformity there. The *Mehler formalism* instead specifies compatible Gaussian
finite-coordinate laws through a scaled hypersphere limit. Uniformity is then
relative to a stated symmetry group, not to every reparametrization.
:::

:::paragraph
A countably infinite set of events is a different, and worse, case still: there the
uniform prior is not merely parametrization-dependent but *impossible outright*.
There is no uniform probability measure on a countable space — assigning every
outcome the same positive mass gives an infinite total, while mass zero gives total
zero:
:::

```
#check @BookProof.ChapterNoUniformCountable.no_uniform_countable_measure
```

:::paragraph
This is the measure-theoretic reason the construction below lives on a genuine
continuum ({ref "epr-complete"}[the rationals are not enough]) rather than on a
countable set of events.
:::

:::paragraph
In the {ref "solovay-tensor"}[Solovay–Kopperman construction], a finite channel
space tensors with a completed Gaussian wave-function Hilbert space whose
coordinate prior comes from fixed-coordinate limits of uniform spheres with radius
$`\sqrt n`. The essential point is that this Mehler prior concentrates on the
scaled sphere in empirical mean square, satisfies the tail admissibility package,
and is invariant under finite orthogonal coordinate rotations once the Gaussian
finite marginals are fixed:
:::

```
#check @BookProof.ChapterSolovay.only_mehler_on_tail
#check @BookProof.ChapterSolovay.mehler_invariant_under_finite_orthogonal
#check @BookProof.ChapterSolovay.mehler_concentrates_on_unit_sphere
```

:::paragraph
The full coordinate-level invariance, projective-limit uniqueness from Gaussian
finite marginals, and Fock-space dictionary are developed in
{ref "solovay-tensor"}[the Solovay–Kopperman chapter] and
{ref "free-field"}[the free-field chapter].
:::

# Summary

:::paragraph
Sequential Bayesian updating is associative: conditioning one observation at a
time produces the exact same posterior as a single batch update on the product
likelihood (`sequential_eq_batch`). Any finite prior can be rewritten as a posterior
from the uniform prior or mapped to the uniform measure on $`[0,1)` via its
cumulative distribution function, so uniformity and maximum-entropy optimality are
properties of a coordinate system rather than objective absences of assumptions. On
countably infinite spaces no uniform probability measure exists at all, while on
infinite-dimensional spaces the uniform hypersphere limit passes to the Gaussian
Mehler measure studied in {ref "solovay-tensor"}[the Foundations part] and
{ref "free-field"}[Part IV].
:::
