import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Gauge Ambiguity of the Born Parametrization" =>
%%%
tag := "born-fiber"
%%%

# Orientation and Status

:::paragraph
The chapter of the part that asks what the parametrization *forgets*: the Born
map is surjective ({ref "born-reproduces"}[the previous chapter]) but far from
injective, and its fibers are exactly the coordinate-wise phases (or signs).
That redundancy is the book's first *gauge freedom*, which collapses along the
boundary of the simplex wherever coordinates vanish, and the chapter closes with
the structural consequence — no continuous symmetry survives on the simplex.
:::

:::paragraph
The route: the many-to-one question, the concrete two-state picture ($`S^1 \to [0,1]`),
the complex fiber (coordinate-wise phases), the real fiber (coordinate-wise signs
and a $`2^n`-sheeted cover of the interior), boundary fiber collapse in
arbitrary dimension, why this is "gauge", and the consequence for continuous
symmetries on the simplex.
:::

:::paragraph
The algebraic fiber theorems are `BookProof/ChapterBornPhaseFiber.lean`
(`born_fiber_complex`, `born_fiber_real`), and the exact boundary-aware fiber
counts live in `BookProof/ChapterFreeFieldBornFiberCardGeneral.lean`,
`BookProof/ChapterFreeFieldBornFiberTwo.lean`, and
`BookProof/ChapterFreeFieldBornFiberBounds.lean`. The geometric quotient
picture — the simplex as the sphere modulo the gauge — is developed in
{ref "free-field"}[the free-field chapter].
:::

# The Parametrization Is Many-to-One

We have seen that the Born map — sending a unit wave-function $`\psi` to the
distribution $`p_k = |\psi_k|^2` — is *surjective*: every distribution is reached.
It is emphatically *not injective*: many different wave-functions give the same
probabilities. The most familiar example is the global phase: over the complex
numbers, $`\psi` and $`e^{i\theta}\psi` give identical Born probabilities, and
over the reals, $`\psi` and $`-\psi` always agree.

The natural question is: _exactly_ how many wave-functions map to a given
distribution? The answer, made precise below, is that two wave-functions give the
same Born probabilities *if and only if* they differ by an invisible phase (or
sign, in the real case) at each coordinate — and at any coordinate where
$`p_k = 0`, the wave-function vanishes too, so the local gauge action collapses.
This invisible redundancy is the *gauge ambiguity* of the parametrization, and it
is the seed of gauge symmetry.

# Toy Example: The Two-State Circle Over the Interval

Before stating the general theorem, look at the $`n = 2` probability clock of
{ref "probability-clock"}[the opening chapter] over the real numbers. A unit
wave-function $`\psi = (\psi_0, \psi_1) \in S^1` maps to the probability
$`p = \psi_0^2 \in [0,1]` (with $`1 - p = \psi_1^2`). What does the preimage
(the *fiber*) over $`p` look like?

 * *Interior ($`0 < p < 1`).* Write $`\cos t = \sqrt{p} > 0` and
   $`\sin t = \sqrt{1-p} > 0`. Flipping the sign of either coordinate separately
   leaves the squares unchanged, so there are *four* distinct points in the
   fiber:
   $$`(\cos t,\; \sin t), \quad (-\cos t,\; \sin t), \quad (\cos t,\; -\sin t), \quad (-\cos t,\; -\sin t).`
 * *Boundary ($`p = 1` or $`p = 0`).* At the deterministic endpoint $`p = 1`,
   we have $`\psi_1^2 = 0`, which forces $`\psi_1 = 0`. Since $`-0 = 0`, flipping
   the sign of the second coordinate does nothing! Only the global sign survives,
   and the fiber collapses from $`4` points to $`2`: $`(\pm 1, 0)` over $`p = 1`
   (and symmetrically $`(0, \pm 1)` over $`p = 0`).

Over the complex numbers ($`S^3 \subset \mathbb{C}^2 \to [0,1]`), the same
boundary collapse occurs continuously: an interior point $`p \in (0,1)` has a
full $`2`-torus $`(S^1)^2` of phases $`(e^{i\theta_0}\sqrt{p},\, e^{i\theta_1}\sqrt{1-p})`,
whereas at $`p = 1` we have $`e^{i\theta_1} \cdot 0 = 0`, so the second circle
shrinks to a point and the fiber drops to a single $`S^1`.

# The Complex Fiber: Coordinate-wise Phases

For complex wave-functions $`u, v : \{0,\dots,n-1\} \to \mathbb{C}`, the Born
probabilities agree, $`|u_k|^2 = |v_k|^2` for all $`k`, *if and only if* each
coordinate differs by a unit phase $`e^{i\theta_k}`:

$$`|u_k| = |v_k| \;\Longleftrightarrow\; \exists \theta_k \in \mathbb{R},\; v_k = e^{i\theta_k} u_k.`

*Sketch proof.* One direction is immediate: if $`v_k = e^{i\theta_k} u_k`, then
$`|v_k|^2 = |e^{i\theta_k}|^2 |u_k|^2 = |u_k|^2`. Conversely, if
$`|u_k|^2 = |v_k|^2`, then $`|u_k| = |v_k|`. Writing each coordinate in polar form
$`u_k = |u_k| e^{i\alpha_k}` and $`v_k = |v_k| e^{i\beta_k}` and setting
$`\theta_k = \beta_k - \alpha_k` gives $`v_k = e^{i\theta_k} u_k` (if
$`u_k = 0`, then $`v_k = 0` too, so any angle works). Applying this
coordinate-wise gives the full multi-coordinate fiber theorem:

```
#check @ChapterBornPhaseFiber.Complex.normSq_eq_iff_exists_phase
#check @ChapterBornPhaseFiber.born_fiber_complex
```

So the *fiber* of the Born map over a distribution with all-positive entries is an
$`n`-torus $`(S^1)^n`: one independent phase per coordinate. A wave-function is a
probability distribution together with a choice of these invisible phases.

# The Real Fiber: Coordinate-wise Signs

Over the *real* numbers, if $`u_k^2 = v_k^2`, then $`(v_k - u_k)(v_k + u_k) = 0`,
so either $`v_k = u_k` or $`v_k = -u_k`: the only numbers with a given squared
value differ by a *sign* $`s_k \in \{\pm 1\}` (taking $`s_k = 1` when $`u_k = 0`).
Conversely, $`(s_k u_k)^2 = s_k^2 u_k^2 = u_k^2`. Pointwise, the fiber is thus
an orbit of the finite sign group $`\{\pm 1\}^n`:

```
#check @ChapterBornPhaseFiber.sq_eq_iff_exists_sign
#check @ChapterBornPhaseFiber.born_fiber_real
```

The real parametrization of {ref "born-reproduces"}[the previous chapter] thus
forms a $`2^n`-sheeted cover of the interior of the simplex: each strictly
positive distribution is the Born image of $`2^n` real wave-functions, related by
coordinate-wise sign flips.

```
#check @BookProof.ChapterFreeFieldBornFiberCard.bornFiber_card
```

# Boundary Fiber Collapse

Just as in the $`n = 2` toy example, the fiber shrinks whenever some
probabilities vanish. Let $`S_+(p) = \{k : p_k > 0\}` be the *positive support*
of $`p`, and let $`m = |S_+(p)|` be the number of strictly positive coordinates.
Since $`p_k \ge 0` and $`\sum_k p_k = 1`, at least one coordinate must be
strictly positive, so $`1 \le m \le n`.

 * *Complex case:* on the coordinates $`k \in S_+(p)` the phases
   $`e^{i\theta_k}` act freely, while on $`k \notin S_+(p)` we have
   $`\psi_k = 0` and $`e^{i\theta_k} \cdot 0 = 0`. The fiber therefore collapses
   to the lower-dimensional torus $`(S^1)^m`.
 * *Real case:* on $`S_+(p)` the $`m` signs $`\{\pm 1\}^m` act freely on the
   canonical section $`(\sqrt{p_k})`, while outside $`S_+(p)` the entries are
   zero and sign flips fix them. Hence the fiber is in bijection with
   $`\{\pm 1\}^{S_+(p)}` and has cardinality *exactly* $`2^m`, bounded sharply
   between $`2` (at the $`n` deterministic vertices, where $`m = 1` and only the
   global $`\pm 1` sign remains) and $`2^n` (on the interior, where $`m = n`):

```
#check @BookProof.ChapterFreeFieldBornFiberCardGeneral.bornFiber_card_general
#check @BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card
#check @BookProof.ChapterFreeFieldBornFiberBounds.bornFiber_card_bounds
```

In particular, since every fiber contains at least $`2` points for $`n \ge 1`, the
Born map is *never* injective on the unit sphere: a wave-function always carries
at least a global sign redundancy beyond the distribution it represents.

# Why This Is "Gauge"

A redundancy in a parametrization that has no observable effect is precisely what
physicists call a *gauge freedom*. Here the observables are the probabilities
$`p_k = |\psi_k|^2`, and the gauge transformations are the coordinate-wise phases
$`\psi_k \mapsto e^{i\theta_k}\psi_k` (or signs, over $`\mathbb{R}`). Two
wave-functions related by such a transformation describe the *same* physical
probability distribution.

The manuscript's refrain — "two wave-functions are always related by a rotation of
the hypersphere" — is the geometric version of this: the Born fibers are the orbits
of a group of invisible rotations, and the simplex is the *quotient* of the sphere
by that group. Making that quotient precise (the sphere modulo the phase/sign gauge)
is the subject of {ref "free-field"}[the free-field chapter]; the fiber
computation above is its algebraic core.

# A Consequence: No Continuous Symmetry on the Simplex

Recall from {ref "probability-clock"}[the probability clock] that the only linear
maps preserving the probability simplex are stochastic matrices, and the
collapse-to-a-vertex one is singular. The gauge picture explains _why_ the genuine
(invertible) symmetries live one level up, on the wave-function: a symmetry of the
probabilities must lift to a symmetry of the sphere that respects the fibers, i.e. a
*unitary* transformation. The phases we just identified are exactly the kernel of
the projection from unitary dynamics on the sphere to stochastic dynamics on the
simplex.

# Summary

 * The Born map from the unit sphere to the probability simplex is surjective
   but many-to-one: its fibers are the coordinate-wise phase torus $`(S^1)^n` over
   $`\mathbb{C}` and the sign group $`\{\pm 1\}^n` over $`\mathbb{R}`.
 * On the strictly positive interior of the real simplex, the Born map is a
   $`2^n`-sheeted cover ($`4` points in $`n = 2` over $`p \in (0,1)`).
 * Along the boundary, any coordinate with $`p_k = 0` freezes its gauge factor:
   the complex fiber collapses to $`(S^1)^m` and the real fiber has exact
   cardinality $`2^m`, where $`m = |\{k : p_k > 0\}|` ($`2 \le 2^m \le 2^n`).
 * This unobservable redundancy is the prototype of *gauge symmetry*: the
   probabilities live on the quotient, while invertible symmetries act linearly
   on the sphere above.

So far we have parametrized a *single* probability distribution by a vector on the
sphere. {ref "conditional-unitary"}[The next chapter] extends this parametrization
to *joint and conditional* probability distributions — turning Markov kernels into
unitary operators.
