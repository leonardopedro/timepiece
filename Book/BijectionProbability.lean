import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A Random Map Is Almost Surely Non-Invertible" =>
%%%
tag := "bijection-probability"
%%%

# Orientation and Status

:::paragraph
The opening chapter of Part X (Finite Non-Invertibility and Cosmological Scaling): a
uniformly random discrete map on an $`n`-cell partition is invertible with probability
$`n!/n^n \sim \sqrt{2\pi n}\,e^{-n} \to 0`. Unlike
{ref "irreversibility"}[the infinite-space irreversibility appendix] (which relies on
non-surjective injective maps impossible on finite sets), these finite combinatorial
counting laws hold strictly inside the ultrafinitist framework.
:::

:::paragraph
The route: counting maps and bijections on $`\mathrm{Fin}\, n`, small-$`n`
values, the elementary $`1/n` bound and its proof sketch, Stirling's exponential
decay, the sharp distinction between finite non-injectivity and continuum
non-surjectivity, and honest boundaries.
:::

:::paragraph
All formal claims are verified in `BookProof/ChapterBijectionProbability.lean`
(namespace `BookProof.ChapterBijectionProbability`).
:::

# Counting Maps and Bijections

The source manuscript rescales the joint state square (initial state vs. final
state) to $`[0,1] \times [0,1]` and partitions it into $`n^2` equal cells. A
deterministic discrete dynamics on the $`n` intervals is a map
$`f : \mathrm{Fin}\, n \to \mathrm{Fin}\, n`. How likely is a uniformly random
such map to be invertible?

Each of the $`n` inputs chooses one of $`n` outputs independently, giving

$$`|\mathrm{Fin}\, n \to \mathrm{Fin}\, n| = n^n`

total maps. A discrete map is invertible precisely when it is a bijection (a
permutation of $`\mathrm{Fin}\, n`), and there are

$$`|\{f : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \mid f\text{ bijective}\}| = n!`

such maps (`card_fun_fin`, `card_bijective_fin`):

```
#check @BookProof.ChapterBijectionProbability.card_fun_fin
#check @BookProof.ChapterBijectionProbability.card_bijective_fin
```

# The Probability of Invertibility and Small-n Values

Under the uniform distribution on all $`n^n` discrete maps, the probability of
sampling an invertible map is the exact ratio

$$`\mathrm{bijProb}(n) = \frac{n!}{n^n}.`

```
#check @BookProof.ChapterBijectionProbability.bijProb_eq_card_ratio
```

Even for modest partition sizes, bijections become overwhelmingly rare:

| $`n` | $`n!` | $`n^n` | $`\mathrm{bijProb}(n) = n!/n^n` | Stirling $`\sqrt{2\pi n}\,e^{-n}` |
| :--- | :--- | :--- | :--- | :--- |
| $`1` | $`1` | $`1` | $`1` | $`0.9221` |
| $`2` | $`2` | $`4` | $`1/2 = 0.5000` | $`0.4798` |
| $`3` | $`6` | $`27` | $`2/9 \approx 0.2222` | $`0.2162` |
| $`4` | $`24` | $`256` | $`3/32 = 0.09375` | $`0.0918` |
| $`5` | $`120` | $`3{,}125` | $`24/625 = 0.0384` | $`0.0378` |
| $`10` | $`3{,}628{,}800` | $`10^{10}` | $`\approx 3.629 \times 10^{-4}` | $`\approx 3.599 \times 10^{-4}` |

Notice how close the Stirling asymptotic already is at $`n = 10` (within $`1\%`,
as expected from the $`1/(12n)` subleading Stirling factor).

# Elementary Bound and Proof Sketch of Vanishing Probability

Before invoking Stirling's formula, a two-line induction proves that
$`\mathrm{bijProb}(n) \to 0` as $`n \to \infty`.

*Proof sketch of $`\mathrm{bijProb}(n) \le 1/n` for $`n \ge 1`.* Write $`n = m + 1`
($`m \ge 0`). In the product $`(m+1)! = 1 \cdot 2 \cdots (m+1)`, the first factor
is $`1` and the remaining $`m` factors are each at most $`m + 1`, so
$`(m+1)! \le (m+1)^m` (`factorial_succ_le`). Equivalently, for every
$`n \ge 1`, $`n! \le n^{n-1}`. Dividing both sides by $`n^n` gives

$$`0 \le \mathrm{bijProb}(n) = \frac{n!}{n^n} \le \frac{n^{n-1}}{n^n} = \frac{1}{n}.`

Squeezing between $`0` and $`1/n` forces $`\mathrm{bijProb}(n) \to 0` as
$`n \to \infty`:

```
#check @BookProof.ChapterBijectionProbability.factorial_succ_le
#check @BookProof.ChapterBijectionProbability.bijProb_le_one_div
#check @BookProof.ChapterBijectionProbability.bijProb_tendsto_zero
```

# The Sharp Asymptotic: Stirling Decay

The $`1/n` bound establishes convergence to zero, while *Stirling's formula*
$`n! \sim \sqrt{2\pi n}\,(n/e)^n` gives the exact exponential rate. Dividing
both sides by $`n^n` cancels $`n^n` identically, leaving

$$`\mathrm{bijProb}(n) = \frac{n!}{n^n} \sim \sqrt{2\pi n}\, e^{-n} \qquad (n \to \infty).`

```
#check @BookProof.ChapterBijectionProbability.bijProb_isEquivalent_stirling
```

Because $`e^{-n}` crushes the sub-exponential factor $`\sqrt{2\pi n}`, the
probability of landing on an invertible map collapses *exponentially* fast as the
partition is refined.

# Finite Non-Injectivity Versus Continuum Non-Surjectivity

It is essential to distinguish what "non-invertible" looks like at finite $`n`
versus in the continuum limit of {ref "irreversibility"}[the previous chapter]:

 * *On a finite set $`\mathrm{Fin}\, n`*, injectivity and surjectivity coincide
   (`finite_injective_iff_surjective`). Therefore *every* non-bijective finite
   map is *non-injective*: at least two distinct inputs collide onto the same
   output.
 * *On the continuum $`[0,1]`*, non-singularity (the requirement of the source
   manuscript that positive-measure sets remain positive-measure under conditional
   sampling) rules out collapsing intervals to points, while injectivity allows
   distinct trajectories to stay distinct. A map such as $`x \mapsto x/2` is
   non-invertible not by collision (non-injectivity), but by *non-surjectivity*
   (missing preimages).

Thus the two chapters play complementary roles in the argument: the present
chapter proves combinatorially that bijections occupy a vanishingly small
$`O(\sqrt{n}\,e^{-n})` fraction of discrete functions on $`n`-cell partitions,
while {ref "irreversibility"}[the previous chapter] explains why non-singular
non-invertibility in the continuum takes the form of *injective-but-not-surjective*
dissipative evolution rather than finite-state collisions.

# Honest Boundaries

`BookProof/ChapterBijectionProbability.lean` formalizes the exact finite
combinatorics ($`n^n` maps vs. $`n!` bijections), the $`1/n` upper bound,
$`\mathrm{bijProb}(n) \to 0`, and the Stirling asymptotic equivalence. It does
not construct a probability measure directly on infinite-dimensional path spaces
of continuous maps $`[0,1] \to [0,1]`, nor does it formally couple the
finite-partition counting to the non-singularity condition of continuous
sampling — that bridge belongs to the physical heuristic of the source
manuscript.

# Summary

Out of $`n^n` maps $`\mathrm{Fin}\, n \to \mathrm{Fin}\, n`, only $`n!` are
bijective (`card_fun_fin`, `card_bijective_fin`). Since $`n! \le n^{n-1}` for
$`n \ge 1` (`factorial_succ_le`), the uniform probability of invertibility is
bounded by $`1/n` (`bijProb_le_one_div`) and tends to zero (`bijProb_tendsto_zero`)
at the sharp Stirling rate $`\sqrt{2\pi n}\,e^{-n}`
(`bijProb_isEquivalent_stirling`). Invertibility is therefore exponentially rare
under partition refinement, reinforcing the genericness of non-invertible
dynamics while keeping finite collisions distinct from continuum non-surjectivity.
