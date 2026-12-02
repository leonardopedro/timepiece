import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean


#doc (Manual) "The Dutch-book Theorem: Probability Is Coherence" =>
%%%
tag := "dutch-book"
%%%

# Orientation and Status

The Dutch-book result is a finite sample-space theorem. It establishes the precise
coherence/probability equivalence used by the manuscript, while continuous-space
and decision-theoretic extensions require separate measure and utility hypotheses.

:::paragraph
This chapter opens the probability part of the tour and fixes its *target*:
every later construction — above all the wave-function parametrization — must
land inside the coherent price systems, i.e. inside the simplex. It is
self-contained; the route is the question (why bookies force a probability), the
formal setup, the sketch proof, the verified statement, and two closing
readings: why the result matters here, and why the *rules* are objective while
the *priors* are not.
:::

:::paragraph
The proof is `BookProof/ChapterDutchBook.lean`. A reader in a hurry can read this
chapter and {ref "total-variance"}[the law of total variance] alone for the
conceptual core of the part.
:::

# The Question

:::paragraph
Before we can parametrize probability distributions by wave-functions, we should
ask what a probability distribution _is_, and why its rules are the rules they are.
The cleanest answer is due to de Finetti and Ramsey, and it is operational:
probabilities are *coherent betting prices*.
:::

:::paragraph
Imagine a bookmaker who posts a price $`\mathrm{Pr}(A)` for each event
$`A` in a finite sample space $`\Omega`, committing to take either side of any
finite combination of bets at those prices. For an event $`A` and a signed stake
$`s \in \mathbb{R}`:
:::

 * if $`s > 0`, the bettor *buys* a ticket on $`A` for the up-front price
   $`s \cdot \mathrm{Pr}(A)`, receiving $`s` if $`A` happens and $`0` otherwise;
 * if $`s < 0`, the bettor *sells* (takes the short side of) a ticket of size
   $`|s|`, receiving $`|s| \cdot \mathrm{Pr}(A)` up front and paying $`|s|` if
   $`A` happens.

:::paragraph
In either case, the *bettor's* net payoff in state $`\omega` from a finite family
of bets on events $`A_i` with stakes $`s_i` is
:::

$$`\mathrm{payoff}(\omega) = \sum_i s_i\big(\mathbf{1}_{A_i}(\omega) - \mathrm{Pr}(A_i)\big).`

:::paragraph
The posted prices are *incoherent* if there exists a choice of stakes $`s_i`
under which the bettor suffers a guaranteed loss — that is,
$`\mathrm{payoff}(\omega) < 0` for _every_ state $`\omega \in \Omega`. (Negating
all stakes $`s_i \mapsto -s_i` turns a guaranteed loss for the bettor into a
guaranteed profit for the bettor and a sure loss for the bookmaker, so the two
arbitrage conditions are equivalent.) Such a guaranteed-loss portfolio is called a
*Dutch book*. The prices are *coherent* if no Dutch book exists.
:::

:::paragraph
The theorem, made precise below, is the striking fact:
:::

:::paragraph
*The coherent price systems are exactly the probability distributions.*
:::

:::paragraph
In other words, the Kolmogorov axioms — non-negativity, normalization, and finite
additivity — are not arbitrary conventions. They are precisely the condition under
which no arbitrage portfolio can guarantee a sure loss. Probability is
_consistency of partial belief_.
:::

# A Worked Three-Ticket Example

:::paragraph
To see a Dutch book in numbers, take a three-state space
$`\Omega = \{a, b, c\}` with disjoint events $`A = \{a\}` and $`B = \{b\}`, so
that $`A \cup B = \{a, b\}`. Suppose the bookmaker posts prices that violate
finite additivity:
:::

$$`\mathrm{Pr}(A) = 0.4, \qquad \mathrm{Pr}(B) = 0.4, \qquad \mathrm{Pr}(A \cup B) = 0.9.`

:::paragraph
Because $`\mathrm{Pr}(A \cup B)` exceeds $`\mathrm{Pr}(A) + \mathrm{Pr}(B)` by
$`d = 0.9 - (0.4 + 0.4) = 0.1`, a bettor who sells $`A` ($`s_1 = -1`), sells
$`B` ($`s_2 = -1`), and buys $`A \cup B` ($`s_3 = +1`) locks in a sure loss of
$`-0.1` in every state:
:::

 * in state $`\omega = a` ($`a \in A, a \notin B, a \in A \cup B`):
   $`(-1)(1 - 0.4) + (-1)(0 - 0.4) + (+1)(1 - 0.9) = -0.6 + 0.4 + 0.1 = -0.1`;
 * in state $`\omega = b` ($`b \notin A, b \in B, b \in A \cup B`):
   $`(-1)(0 - 0.4) + (-1)(1 - 0.4) + (+1)(1 - 0.9) = 0.4 - 0.6 + 0.1 = -0.1`;
 * in state $`\omega = c` ($`c \notin A, c \notin B, c \notin A \cup B`):
   $`(-1)(0 - 0.4) + (-1)(0 - 0.4) + (+1)(0 - 0.9) = 0.4 + 0.4 - 0.9 = -0.1`.

:::paragraph
In every possible state $`\omega \in \Omega`, $`\mathrm{payoff}(\omega) = -0.1 < 0`.
Equivalently, flipping the portfolio to $`s = (+1, +1, -1)` — buying the
underpriced components $`A` and $`B` and selling the overpriced union $`A \cup B`
— guarantees the bettor $`+0.1` (and costs the bookmaker $`0.1`) regardless of
which state occurs.
:::

# The Formal Setup

:::paragraph
We work on a finite sample space $`\Omega`. A price system is a function
$`\mathrm{Pr} : \mathrm{Finset}\,\Omega \to \mathbb{R}` assigning a real number to
each event. The two central definitions are:
:::

```
#check @BookProof.ChapterDutchBook.HasDutchBook
#check @BookProof.ChapterDutchBook.Coherent
```

:::paragraph
Thus `HasDutchBook Pr` says there is a finite family of bets whose payoff to the
bettor is strictly negative in every state, and `Coherent Pr` is its negation. A
genuine probability distribution is recorded by:
:::

```
#check @BookProof.ChapterDutchBook.IsProb
#check @BookProof.ChapterDutchBook.Represents
```

:::paragraph
Here `Represents Pr p` means that the price of every event is the
$`p`-measure of that event, $`\mathrm{Pr}(A) = \sum_{\omega \in A} p(\omega)`.
:::

# Sketch Proof

:::paragraph
*Easy direction — a probability is coherent.* Suppose $`\mathrm{Pr}(A) =
\sum_{\omega \in A} p(\omega)` for a genuine distribution $`p`. Take the
$`p`-expectation of the payoff:
:::

$$`\sum_{\omega} p(\omega)\,\mathrm{payoff}(\omega) = \sum_i s_i\Big(\sum_\omega p(\omega)\mathbf{1}_{A_i}(\omega) - \mathrm{Pr}(A_i)\Big) = \sum_i s_i\big(\mathrm{Pr}(A_i) - \mathrm{Pr}(A_i)\big) = 0.`

:::paragraph
A quantity whose $`p`-average is $`0` cannot be strictly negative at every state
(since $`p` is a probability and at least one state has positive weight). So no
Dutch book exists.
:::

:::paragraph
*Hard direction — coherence forces the axioms.* Assume $`\mathrm{Pr}` is
coherent. Each axiom is forced by an explicit Dutch book — a portfolio whose net
payoff to the bettor is strictly negative in every state — that would otherwise
exist:
:::

 * $`\mathrm{Pr}(\varnothing) = 0`: if $`\mathrm{Pr}(\varnothing) > 0`, a bettor
   who buys one ticket ($`s = +1`) on $`\varnothing` pays $`\mathrm{Pr}(\varnothing)`
   and receives $`0` in every state, suffering a net payoff
   $`-\mathrm{Pr}(\varnothing) < 0` everywhere; if $`\mathrm{Pr}(\varnothing) < 0`,
   selling one ticket ($`s = -1`) gives net payoff $`\mathrm{Pr}(\varnothing) < 0`
   everywhere.
 * $`\mathrm{Pr}(\Omega) = 1`: since $`\mathbf{1}_\Omega(\omega) = 1` in every
   state, buying one ticket ($`s = +1`) when $`\mathrm{Pr}(\Omega) > 1` yields net
   payoff $`1 - \mathrm{Pr}(\Omega) < 0` everywhere, while selling one ticket
   ($`s = -1`) when $`\mathrm{Pr}(\Omega) < 1` yields $`\mathrm{Pr}(\Omega) - 1 < 0`
   everywhere.
 * $`0 \le \mathrm{Pr}(A) \le 1`: if $`\mathrm{Pr}(A) < 0`, selling one ticket
   ($`s = -1`) on $`A` gives net payoff $`\mathrm{Pr}(A) - \mathbf{1}_A(\omega) \le
   \mathrm{Pr}(A) < 0` in every state; if $`\mathrm{Pr}(A) > 1`, buying one
   ticket ($`s = +1`) gives $`\mathbf{1}_A(\omega) - \mathrm{Pr}(A) \le
   1 - \mathrm{Pr}(A) < 0` in every state.
 * *Finite additivity on disjoint events*: if $`A \cap B = \varnothing` and
   $`d := \mathrm{Pr}(A \cup B) - \mathrm{Pr}(A) - \mathrm{Pr}(B) \ne 0`, then
   because $`\mathbf{1}_{A\cup B}(\omega) = \mathbf{1}_A(\omega) +
   \mathbf{1}_B(\omega)` identically, the three-ticket portfolio with stakes
   $`(-1, -1, +1)` on $`(A, B, A \cup B)` when $`d > 0` (and $`(+1, +1, -1)`
   when $`d < 0`) gives the bettor constant net payoff $`-|d| < 0` in every
   state, just as in the numerical example above.

:::paragraph
Once additivity holds, the price of any event is the sum of the prices of its
singletons, $`\mathrm{Pr}(A) = \sum_{\omega \in A} \mathrm{Pr}(\{\omega\})`. So the
distribution $`p(\omega) := \mathrm{Pr}(\{\omega\})` *represents* $`\mathrm{Pr}`,
and the axioms above make $`p` a genuine probability. This is the converse
direction.
:::

# The Verified Statement

:::paragraph
The full equivalence is the headline theorem of `BookProof.ChapterDutchBook`:
:::

```
#check @BookProof.ChapterDutchBook.coherent_iff_exists_prob
```

:::paragraph
The two directions are also available separately. That a represented probability is
coherent:
:::

```
#check @BookProof.ChapterDutchBook.represents_isProb_coherent
```

:::paragraph
and that coherence yields a representing distribution, built from the singleton
prices:
:::

```
#check @BookProof.ChapterDutchBook.coherent_exists_prob
#check @BookProof.ChapterDutchBook.Coherent.additive
```

:::paragraph
The last of these is the finite-additivity step, the only part of the argument that
needs a genuinely new idea (the three-ticket book); the rest are one-ticket
constructions.
:::

# Why This Matters Here

:::paragraph
The Dutch-book theorem fixes the stage on which the rest of the book is played.
Whatever parametrization we choose for a probability distribution — and we will
choose a wave-function — it must land inside the coherent price systems, i.e. inside
the simplex. The wave-function parametrizations of {ref "part-born"}[Part II]
(Born's rule) will be maps _into_ this simplex, preparing the symmetry and collapse
consequences of {ref "part-foundations"}[Part III], and the theorem above tells us
exactly what it means for the image to be a legitimate probability.
:::

# The Rules Are Objective; The Priors Are Not

:::paragraph
There is a misreading the theorem invites, and the source manuscript is explicit in
resisting it. The Dutch-book argument makes the *rules* of probability objective:
coherence forces non-negativity, normalization, and finite additivity, and there is
no choice in the matter. It does *not* make the *priors* objective. Coherence
constrains the _form_ a probability must take — it must be a point of the simplex —
but it is silent on _which_ point of the simplex is the right one. The prior is a
free, unavoidable act of theoretical prejudice.
:::

:::paragraph
The manuscript leans on this repeatedly, citing the result of Eaton and Freedman
(_Dutch book against some 'objective' priors_, Bernoulli 10(5), 2004, 861–872): "in
Bayesian inference there is always a prior probability distribution, and there is no
prior which is better for all cases." Priors that are marketed as "objective" —
symmetry priors, reference priors, and the uniform prior among them — can themselves
be Dutch-booked; no single prior is good for every problem. The same source draws
the sharper conclusion that "there are no non-informative priors in Bayesian
inference, therefore theoretical prejudice is unavoidable."
:::

:::paragraph
This is the betting-theoretic complement to the coordinate argument of
{ref "sequential-bayes"}[the next chapter]. There the point is that the uniform
prior's distinguishing properties — relabeling-invariance, maximum entropy — hold
only _within a fixed parametrization_, and that any non-null finite prior can be
reparametrized into the uniform one. Here the point is that coherence cannot certify
any prior as the correct one, because against any proposed "objective" prior an
adversary can construct a Dutch book in some problem. The uniform prior is
appropriate "in many cases, not in all cases": a useful default, not an objective
truth.
:::

:::paragraph
So the Dutch-book theorem fixes the *objective* part of probability — the
calculus, the simplex, the rules any coherent belief must obey — and leaves the
*subjective* part exactly where it belongs, in the choice of prior. The
parametrizations of {ref "part-born"}[Part II] map into this objectively fixed
simplex; the point they land on is never forced by coherence alone. Even in the
infinite-dimensional tail of the {ref "solovay-tensor"}[Solovay–Kopperman
construction], the Mehler measure is not forced by coherence or by unnameability
of individual states alone: rather, once the finite-coordinate marginals are
prescribed to be standard Gaussian, it is the *unique* probability law matching all
of them (`mehler_unique_by_finite_marginals`). That structural uniqueness is a
projective-limit theorem for fixed Gaussian marginals, not a claim that rationality
singles out a unique prior unconditionally.
:::

# Summary

:::paragraph
On a finite sample space $`\Omega`, avoiding a guaranteed-loss portfolio (`Coherent`)
is equivalent to being represented by a genuine probability distribution on the
simplex (`coherent_iff_exists_prob`). Coherence therefore makes the Kolmogorov
calculus objective while leaving the choice of prior open; continuous sample spaces
and decision-theoretic utility axioms lie outside this finite theorem and require
separate hypotheses.
:::
