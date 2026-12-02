import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean


#doc (Manual) "Maximum Entropy Selects the Uniform Prior" =>
%%%
tag := "max-entropy"
%%%

# Orientation and Status

:::paragraph
The second, independent route to the uniform prior: not relabeling invariance
(the previous chapter) but Jaynes' maximum-entropy principle. The two routes
agree — and both are relative to a fixed parametrization, a point the closing
section drives home. The chapter is self-contained once
{ref "sequential-bayes"}[the Bayesian-updating chapter] is read.
:::

:::paragraph
The route: measuring ignorance (the entropy functional), the Gibbs-inequality
sketch proof, the verified statement (the uniform distribution is the unique
entropy maximizer, with maximum $`\log n`), the thermal law where a fixed mean
replaces a fixed count, and the reconciliation of the two roads to one prior.
The maximum-entropy instrument is reused by the consciousness and
learning chapters at the end of the book.
:::

:::paragraph
The proofs are `BookProof/ChapterMaxEntropy.lean` and
`BookProof/Attention/ChapterThermalMaxEntropy.lean`.
:::

# Measuring Ignorance

:::paragraph
The previous chapter singled out the uniform prior as the unique
_relabeling-invariant_ one. There is a second, independent route to the same
destination, due to Jaynes: the uniform prior is the distribution that
*maximizes the Shannon entropy*. Within a fixed parametrization this is the prior
that assumes the least — but, as we stress at the end, "least" is measured relative
to the chosen coordinates, and the conclusion is no more objective than the
parametrization it rests on.
:::

:::paragraph
For a probability distribution $`p` on a finite non-empty space $`\alpha` with
$`n = |\alpha|` outcomes, the *entropy* is
:::

$$`H(p) = \sum_{i} -p_i \log p_i,`

:::paragraph
with the convention $`0 \log 0 = 0`. Entropy measures spread: for instance, on
$`n = 2` outcomes, a concentrated coin $`p = (0.9, 0.1)` has
$`H(p) \approx 0.325`, whereas the uniform coin $`u = (0.5, 0.5)` has
$`H(u) = \log 2 \approx 0.693`. The claim we prove is:
:::

:::paragraph
*Among all distributions on $`n` outcomes, the uniform distribution $`u_i = 1/n` uniquely maximizes the entropy, and the maximum value is $`\log n`.*
:::

:::paragraph
This is the *maximum-entropy principle*: _relative to a fixed set of labeled
outcomes_, if the only thing you know is the set of possibilities, the prior with
the largest entropy is the uniform one, and any other prior assumes extra
information beyond the labeling. The italicized clause is essential. Entropy is
computed against the counting measure on the chosen labels; change the
parametrization and a different prior becomes the maximum-entropy one. The principle
selects the uniform prior within a coordinate system — it does not certify the
uniform prior as objectively non-informative.
:::

# Sketch Proof (Gibbs' Inequality)

:::paragraph
The whole argument rests on the elementary bound $`\log t \le t - 1` for
$`t > 0`, with equality only at $`t = 1`. We claim the *pointwise Gibbs bound* for
every $`p_i \ge 0`:
:::

$$`-p_i \log p_i \;-\; p_i \log n \;\le\; \frac{1}{n} - p_i.`

:::paragraph
There are two cases:
:::

 * If $`p_i = 0`, then by the convention $`0 \log 0 = 0` the left-hand side is
   $`0` while the right-hand side is $`1/n > 0`, so the inequality holds
   *strictly* ($`0 < 1/n`), with no division by zero.
 * If $`p_i > 0`, then $`t = 1/(n\,p_i) > 0` is well-defined; applying
   $`\log t \le t - 1` gives $`-\log(n\,p_i) \le 1/(n\,p_i) - 1`, and
   multiplying by $`p_i > 0` produces the pointwise bound above.

:::paragraph
Now sum over all $`i`. The left-hand side becomes $`H(p) - \log n \sum_i p_i =
H(p) - \log n`. The right-hand side becomes $`\sum_i \frac{1}{n} - \sum_i p_i =
1 - 1 = 0`, because there are $`n` terms each equal to $`1/n` and
$`\sum_i p_i = 1`. Therefore
:::

$$`H(p) - \log n \le 0, \qquad\text{i.e.}\qquad H(p) \le \log n.`

:::paragraph
For the uniform distribution $`u_i = 1/n` one computes directly
$`H(u) = \sum_i -\tfrac{1}{n}\log\tfrac{1}{n} = \log n`, so the bound is attained.
:::

:::paragraph
Finally, equality in $`H(p) \le \log n` forces equality in the pointwise Gibbs
bound for *every* $`i`. Since $`p_i = 0` gives strict inequality $`0 < 1/n`, every
weight must satisfy $`p_i > 0`, and equality in $`\log t \le t - 1` then forces
$`1/(n p_i) = 1`, i.e. $`p_i = 1/n`, for every $`i`. So the uniform distribution
is the *unique* maximizer.
:::

# The Verified Statement

:::paragraph
The maximum-entropy bound and its sharpness are proved in
`BookProof.ChapterMaxEntropy`. The headline is that every distribution has entropy
at most that of the uniform one:
:::

```
#check @BookProof.ChapterMaxEntropy.entropy_le_entropy_uniform
```

:::paragraph
The stronger statement, that equality holds *only* for the uniform distribution:
:::

```
#check @BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff
```

:::paragraph
and the supporting facts — the bound $`H(p) \le \log n`, the value
$`H(u) = \log n`, and the non-negativity of entropy:
:::

```
#check @BookProof.ChapterMaxEntropy.entropy_le_log_card
#check @BookProof.ChapterMaxEntropy.entropy_uniform
#check @BookProof.ChapterMaxEntropy.entropy_nonneg
```

:::paragraph
The pointwise Gibbs bound that drives the proof is itself verified:
:::

```
#check @BookProof.ChapterMaxEntropy.negMulLog_sub_le
```

# A Fixed Mean Instead of a Fixed Count — The Thermal Law

:::paragraph
The uniform distribution maximizes entropy among distributions on a *fixed number
of outcomes*. The same principle, applied on $`\mathbb{N}` with a *fixed mean
occupation* $`\bar{n} > 0` rather than a fixed finite count, selects the
*Gibbs geometric distribution*
:::

$$`q_n = (1 - r)\,r^n, \qquad r = \frac{\bar{n}}{\bar{n} + 1} \in (0, 1),`

:::paragraph
where $`1 - r = 1/(\bar{n} + 1)` (in Bose–Einstein variables $`r = e^{-x}`, so
$`q_n = (1 - e^{-x})e^{-nx}`). This law sums to $`1`, has mean
$`\sum_{n=0}^\infty n\,q_n = \bar{n}`, and has thermal Shannon entropy
:::

$$`S(\bar{n}) = -\sum_{n=0}^{\infty} q_n \log q_n = \log(\bar{n} + 1) - \bar{n}\log\!\left(\frac{\bar{n}}{\bar{n}+1}\right).`

:::paragraph
Among all finitely supported occupation distributions $`p` on $`s \subset \mathbb{N}`
with total mass $`\sum_{n\in s} p_n = 1` and mean $`\sum_{n\in s} n\,p_n = \bar{n}`,
the Gibbs law maximizes the Shannon entropy in three lines:
:::

 1. *Pointwise Gibbs bound:* for each $`n \in s`, $`p_n \log q_n - p_n \log p_n
    \le q_n - p_n` (trivial when $`p_n = 0` since $`0 \le q_n`, and following
    from $`\log(q_n/p_n) \le q_n/p_n - 1` when $`p_n > 0`).
 2. *Sum over the support $`s`:* since $`\sum_{n\in s} q_n \le \sum_{n=0}^\infty
    q_n = 1 = \sum_{n\in s} p_n`, the right-hand side sums to $`\le 0`, giving
    $`-\sum_{n\in s} p_n \log p_n \le -\sum_{n\in s} p_n \log q_n`.
 3. *Linearity of $`\log q_n`:* since $`\log q_n = -\log(\bar{n} + 1) + n\log r`,
    summing against $`p_n` depends only on the mass $`1` and mean $`\bar{n}`,
    giving $`-\sum_{n\in s} p_n \log q_n = \log(\bar{n}+1) - \bar{n}\log r =
    S(\bar{n})`.

:::paragraph
This variational characterization of the thermal law is proved in
`BookProof/Attention/ChapterThermalMaxEntropy.lean` (namespace
`BookProof.ChapterThermalMaxEntropy`), and reappears in
{ref "coherent-state-attention"}[the coherent-state attention chapter]:
:::

```
#check @BookProof.ChapterThermalMaxEntropy.thermalEntropy
#check @BookProof.ChapterThermalMaxEntropy.thermalEntropy_eq
#check @BookProof.ChapterThermalMaxEntropy.gibbs_pointwise
#check @BookProof.ChapterThermalMaxEntropy.shannonEntropy_le_thermalEntropy
```

# Two Roads, One Prior — Both Within a Parametrization

:::paragraph
We now have two independent characterizations of the uniform prior: it is the unique
_relabeling-invariant_ distribution ({ref "sequential-bayes"}[previous chapter]) and
the unique _maximum-entropy_ distribution. That a symmetry principle and an
optimization principle agree makes the uniform prior a natural default *within a
fixed parametrization*. It is not evidence that the uniform prior is objectively
"the" non-informative prior. Both characterizations are parametrization-dependent:
relabeling-invariance privileges a labeling, and entropy privileges the counting
measure on that labeling, and {ref "sequential-bayes"}[the previous chapter] showed
that any non-null finite prior can be reparametrized into the uniform one — which
then becomes the maximum-entropy prior in the new coordinates.
:::

:::paragraph
The source manuscript leans on the uniform prior as a convenient default while
insisting it is never objectively forced. Citing Eaton and Freedman
({ref "dutch-book"}[Dutch book against some 'objective' priors]), it holds that
"there is no prior which is better for all cases" and that "there are no
non-informative priors in Bayesian inference." On a _continuous_ space the point is
sharper still: there is in general *no* non-informative prior at all
({ref "null-measure"}[Null-measure sets need not be small]). The maximum-entropy
principle is a rule for choosing a prior once coordinates are fixed — not a proof
that any prior, uniform or otherwise, is written into the problem.
:::

# Summary

:::paragraph
On a finite sample space of size $`n`, Gibbs' inequality shows that the uniform
distribution uniquely maximizes Shannon entropy at $`\log n`
(`entropy_eq_log_card_iff`); on $`\mathbb{N}` with a fixed mean occupation
$`\bar{n} > 0`, the same pointwise bound shows that the Gibbs geometric law
$`q_n = (1-r)r^n` bounds the Shannon entropy of every finitely supported
competitor (`shannonEntropy_le_thermalEntropy`, with the infinite-support
competitor side deliberately outside that finite-support lemma). In both settings,
maximum entropy selects a distinguished prior only relative to the chosen
coordinates and reference measure.
:::
