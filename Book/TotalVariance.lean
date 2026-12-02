import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Law of Total Variance" =>
%%%
tag := "total-variance"
%%%

# Orientation and Status

:::paragraph
The closing chapter of the probability part, and its bookkeeping identity: how
uncertainty splits into a within-group and a between-group part. It is
self-contained (the conditional expectation is set up from scratch), and it is
one of the two chapters — with {ref "dutch-book"}[the Dutch-book theorem] —
that give the conceptual core of the part.
:::

:::paragraph
The route: the two kinds of uncertainty (aleatoric and epistemic), the setup,
the "Pythagoras for conditional expectation" sketch proof, the verified
statement, and a reading of what the decomposition tells you when sources of
uncertainty are combined. The identity is reused wherever the book later
combines uncertainties — notably in the learning chapters.
:::

:::paragraph
The proof is `BookProof/ChapterTotalVariance.lean` (namespace
`ChapterTotalVariance`).
:::

# Two Kinds of Uncertainty

When a model makes a prediction, its error has two conceptually distinct sources:

 * *Aleatoric uncertainty* — the noise _inside_ the data-generating process,
   which no amount of extra information about the model would remove.
 * *Epistemic uncertainty* — the ignorance about _which_ model (or which group,
   or which ensemble member) generated the data.

The source manuscript frames this distinction in the language of *ensemble
forecasting*: a forecast is a _probability distribution over probability
distributions_, and its total spread combines the variability _within_ each member
with the variability _between_ members.

The exact mathematical statement underlying this picture is the *law of total
variance*: the total variance of a quantity splits, with no remainder, into a
within-group part and a between-group part.

# A Worked Two-Group Example

Suppose two candidate coins are mixed $`50/50`: coin $`1` ($`X = 1`) lands
Heads ($`Y = 1`) with probability $`p_1 = 0.2`, and coin $`2` ($`X = 2`) lands
Heads with probability $`p_2 = 0.8`. On the four-outcome space
$`\Omega = \{(1,0), (1,1), (2,0), (2,1)\}` with normalized weights
$`w(1,0) = 0.4`, $`w(1,1) = 0.1`, $`w(2,0) = 0.1`, $`w(2,1) = 0.4`:

 * the conditional means are $`\mu_1 = (0.4 \cdot 0 + 0.1 \cdot 1)/0.5 = 0.2`
   and $`\mu_2 = (0.1 \cdot 0 + 0.4 \cdot 1)/0.5 = 0.8`, so the overall mean is
   $`\mathbb{E}[Y] = 0.5(0.2) + 0.5(0.8) = 0.5`;
 * the total variance is $`\mathrm{Var}[Y] = 0.5(0 - 0.5)^2 + 0.5(1 - 0.5)^2 =
   0.25`;
 * the within-group variances are $`\mathrm{Var}(Y \mid X = 1) = p_1(1 - p_1) =
   0.16` and $`\mathrm{Var}(Y \mid X = 2) = p_2(1 - p_2) = 0.16`, giving
   $`\mathrm{within} = 0.5(0.16) + 0.5(0.16) = 0.16`;
 * the between-group variance of the group means around $`0.5` is
   $`\mathrm{between} = 0.5(0.2 - 0.5)^2 + 0.5(0.8 - 0.5)^2 = 0.09`.

Indeed, $`\mathrm{within} + \mathrm{between} = 0.16 + 0.09 = 0.25 = \mathrm{Var}[Y]`.
Learning which coin is being flipped would eliminate the epistemic part
($`0.09`), leaving the irreducible aleatoric coin-flip variance ($`0.16`).

# The Setup

Take a finite sample space $`\Omega` with non-negative weights
$`w : \Omega \to \mathbb{R}` ($`w_\omega \ge 0`), a real-valued quantity
$`Y : \Omega \to \mathbb{R}`, and a *grouping* $`X : \Omega \to \kappa` that
assigns each outcome to one of finitely many groups. When $`\sum_\omega w_\omega = 1`,
$`w` is a probability distribution; more generally, `BookProof/ChapterTotalVariance.lean`
defines the functionals directly as $`w`-weighted sums, without assuming
normalization:

 * `mean`: $`\sum_\omega w_\omega\, Y_\omega` (which equals $`\mathbb{E}[Y]`
   when $`\sum_\omega w_\omega = 1`);
 * `groupProb`: $`P_g = \sum_{\omega : X(\omega)=g} w_\omega`;
 * `condMean`: the group-normalized average
   $`\mu_g = \frac{1}{P_g}\sum_{\omega : X(\omega)=g} w_\omega\, Y_\omega` (with
   the convention $`0/0 = 0` when $`P_g = 0`, matching $`\mathbb{E}[Y \mid X = g]`
   whenever $`\sum_\omega w_\omega = 1` and $`P_g > 0`);
 * `variance`: $`\sum_\omega w_\omega\,(Y_\omega - \mathrm{mean})^2`
   (which equals $`\mathrm{Var}[Y]` when $`\sum_\omega w_\omega = 1`);
 * `within`: $`\sum_\omega w_\omega\,(Y_\omega - \mu_{X(\omega)})^2` (where the
   group-weight denominators cancel; when $`\sum_\omega w_\omega = 1`, this is
   $`\mathbb{E}[\mathrm{Var}(Y \mid X)]`);
 * `between`: $`\sum_\omega w_\omega\,(\mu_{X(\omega)} - \mathrm{mean})^2` (which
   equals $`\mathrm{Var}(\mathbb{E}[Y \mid X])` when $`\sum_\omega w_\omega = 1`).

In the normalized probabilistic case ($`\sum_\omega w_\omega = 1`), the theorem
takes its familiar form

$$`\mathrm{Var}[Y] \;=\; \underbrace{\mathbb{E}[\mathrm{Var}(Y\mid X)]}_{\text{within (aleatoric)}} \;+\; \underbrace{\mathrm{Var}(\mathbb{E}[Y\mid X])}_{\text{between (epistemic)}},`

and as an algebraic identity on weighted sums (`variance = within + between`), it
requires only $`w_\omega \ge 0`.

# Sketch Proof (Pythagoras for Conditional Expectation)

The proof is a single orthogonal decomposition. Write each deviation from the
overall weighted sum `mean` (denoted $`\bar{Y}` below; $`\bar{Y} = \mathbb{E}[Y]`
when $`\sum_\omega w_\omega = 1`) as

$$`Y_\omega - \bar{Y} = \underbrace{(Y_\omega - \mu_{X(\omega)})}_{\text{residual within its group}} + \underbrace{(\mu_{X(\omega)} - \bar{Y})}_{\text{group mean vs.\ overall mean}}.`

Square and sum with weights $`w_\omega`. The two squared terms give exactly
$`\mathrm{within}` and $`\mathrm{between}`. The only thing to check is that the
*cross term vanishes*:

$$`2\sum_\omega w_\omega\,(Y_\omega - \mu_{X(\omega)})\,(\mu_{X(\omega)} - \bar{Y}) = 0.`

Factor out the group-level quantity $`(\mu_g - \bar{Y})`, which is constant
within group $`g`. What remains in each group is
$`\sum_{\omega : X(\omega)=g} w_\omega\,(Y_\omega - \mu_g)`, which is *zero by the
definition of the conditional mean* $`\mu_g` as the group-normalized $`w`-average
of $`Y` (and if $`P_g = 0`, non-negativity of $`w` forces every $`w_\omega = 0` on
that group). This is the *balance* (orthogonality) property of conditional
expectation: the residuals sum to zero within every group. With the cross term gone,
the identity follows.

Geometrically, conditional expectation is an orthogonal projection, and the law of
total variance is the Pythagorean theorem for that projection.

# The Verified Statement

The decomposition and its ingredients are proved in `ChapterTotalVariance`
(`BookProof/ChapterTotalVariance.lean`). The headline identity:

```
#check @ChapterTotalVariance.total_variance
```

The two facts that make the cross term disappear — the within-group balance of the
residuals, and the resulting vanishing of the cross term:

```
#check @ChapterTotalVariance.groupBalance
#check @ChapterTotalVariance.crossTerm_zero
```

Because both summands are non-negative, each is bounded by the total variance — a
fact the manuscript uses to control epistemic error:

```
#check @ChapterTotalVariance.within_nonneg
#check @ChapterTotalVariance.between_nonneg
#check @ChapterTotalVariance.within_le_variance
#check @ChapterTotalVariance.between_le_variance
```

# Reading the Decomposition

The identity is an _equality_, not an inequality: there is no leftover term. If a
prediction is uncertain, the law tells you precisely how much of that uncertainty
would disappear if you learned the group $`X` (the between-group part) and how much
is irreducible noise (the within-group part). This is the quantitative backbone of
the manuscript's discussion of *systematic uncertainties as Bayesian priors* and
of *ensemble forecasting*, and it reappears in
{ref "measurement-lln"}[the law of large numbers] when we ask how repeated
measurement reduces the epistemic part.

# Summary

For any finite grouping $`X : \Omega \to \kappa` and non-negative weights
$`w_\omega \ge 0`, total variance splits orthogonally as
`variance = within + between` (`ChapterTotalVariance.total_variance`), with both
terms non-negative and hence bounded by the total. When $`\sum_\omega w_\omega = 1`,
this is the probabilistic decomposition of total uncertainty into irreducible
aleatoric variance $`\mathbb{E}[\mathrm{Var}(Y \mid X)]` and reducible epistemic
variance $`\mathrm{Var}(\mathbb{E}[Y \mid X])`; infinite-sample-space and
continuous conditioning extensions require measure-theoretic hypotheses beyond this
finite algebraic theorem.
