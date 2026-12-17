import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Appendix: Infinite-Space Irreversibility (Injective but Not Surjective)" =>
%%%
tag := "irreversibility"
number := false
%%%

# Orientation and Status

:::paragraph
*Why this chapter is in the Appendices:* An injective-but-not-surjective deterministic map
$`f : S \to S` is impossible on any finite carrier `Fin M` by the pigeonhole principle, so
this continuum mechanism requires an actually infinite state space ($`\mathbb{N}` or
$`[0,1]`) outside the strictly finite $`\mathrm{U\text{-}SMK}_{2M}` framework. The finite
combinatorial counting side (`bijProb(n) = n!/n^n`) remains in Part X
({ref "bijection-probability"}[vanishing probability of bijections]).
:::

:::paragraph
What *irreversible* means precisely (injective but not surjective), why a
*finite* state space cannot host an irreversible deterministic dynamics, how the
arrow of time emerges from *unitarity* and generic non-invertibility even under
exact CPT invariance, and how a non-singular measure-contracting map on the
continuum realizes irreversibility concretely. With
{ref "bijection-probability"}[Part X] it contrasts continuum and finite non-invertibility.
:::

:::paragraph
The route: the unifying thesis (time's arrow from unitarity rather than entropy
alone), the exact set-theoretic definition of irreversibility, the finite
obstruction (pigeonhole principle), infinite spaces versus the continuum, a
concrete non-singular dissipative map on $`[0,1]`, and honest boundaries. The
field-theoretic instance of dissipative dynamics is studied in
{ref "gauge-symmetry"}[the gauge-symmetry chapter].
:::

:::paragraph
All formal claims are verified in `BookProof/ChapterIrreversibleDynamics.lean`
(namespace `BookProof.IrreversibleDynamics`).
:::

# The Arrow of Time from Unitarity, Not Entropy Alone

The source manuscript opens its discussion of entropy and time asymmetry with a
striking claim: the coexistence of time-symmetric microscopic laws with a
macroscopic arrow of time is driven by *unitarity*, not by entropy alone. Even
the Standard Model quantum Hamiltonian, which is exact CPT-invariant (and would
remain time-asymmetric even if CP were unbroken), describes a unitary quantum
evolution that defines random sampling of a deterministic time-evolution upon
measurement or state selection.

On the continuous component of a mixed standard probability space, a randomly
sampled deterministic evolution that respects null sets (sending positive-measure
sets to positive-measure sets) is generically *non-invertible* — not because
two distinct pasts collide, but because the map contracts volume and fails to be
surjective. In this picture, the arrow of time is already kinematic: the future
is uniquely determined by the present, while some present states have no past
preimage.

# What "Irreversible" Means, Precisely

A deterministic time-evolution is a function $`f : S \to S` from a state space
to itself. It is *reversible* when $`f` is a bijection: every state has a unique
predecessor, so the past can be uniquely reconstructed from the present. It is
*irreversible* (without loss of determinism) when $`f` is *injective but not
surjective*:

 * *Injective* — distinct initial states stay distinct ($`x \neq y \implies f(x) \neq f(y)`),
   so two histories never merge and no information about initial differences is
   erased by collisions.
 * *Not surjective* — some state $`y \in S` lies outside the image $`f(S)`, so
   the dynamics has a "missing past" and no global inverse map $`f^{-1} : S \to S`
   exists.

# A Finite World Cannot Be Irreversible

There is a sharp dichotomy between finite and infinite state spaces. On any
*finite* state space, injectivity already forces surjectivity: an injection from
a finite set to itself must hit every element (the pigeonhole principle), so
every injective self-map is automatically bijective and hence reversible:

```
#check @BookProof.IrreversibleDynamics.finite_injective_iff_surjective
#check @BookProof.IrreversibleDynamics.finite_no_irreversible
```

There is *no* injective-but-not-surjective self-map of a finite set. On a finite
discrete grid, the only way a deterministic rule can fail to be invertible is by
being *non-injective* (merging two distinct inputs into one output). Genuinely
injective irreversibility is therefore impossible in a purely finite world.

# Infinite Spaces Versus the Continuum

On any *infinite* (Dedekind-infinite) state space the finite obstruction breaks.
The simplest witness is the successor map $`n \mapsto n + 1` on $`\mathbb{N}`:
it is injective, yet $`0` has no predecessor. More generally, any infinite set
admits an injective, non-surjective self-map by embedding $`\mathbb{N}` into it
and shifting along that copy while fixing the complement:

```
#check @BookProof.IrreversibleDynamics.exists_injective_not_surjective
#check @BookProof.IrreversibleDynamics.nat_succ_injective_not_surjective
```

Notice the precise role of infinity versus the continuum. Merely having an
injective, non-surjective map requires only an *infinite* set — countable
infinite sets such as $`\mathbb{N}` or $`\mathbb{Q}` already satisfy
Dedekind-infiniteness and admit shifts like $`n \mapsto n+1` or $`q \mapsto q+1`
(if restricted to $`\mathbb{Q}_{\ge 0}`). Where the *continuum* enters is in the
measure-theoretic requirement of the source manuscript ("the rationals are not
enough"): there is no uniform countably additive probability measure on $`\mathbb{N}`
or $`\mathbb{Q}`, and on $`\mathbb{Q}` any countable set is Lebesgue-null.
Obtaining a *non-singular, volume-contracting* dynamics — one that acts on a
continuous probability space, preserves positive Lebesgue measure, and contracts
volumes by a constant factor — requires the continuous measure of $`\mathbb{R}`
(or $`[0,1]`).

# A Concrete Non-Singular Dissipative Map on the Interval

The prototype of a non-singular, dissipative, injective-but-not-surjective
dynamics on the unit interval is the halving map

$$`f : [0,1] \to [0,1], \qquad f(x) = \frac{x}{2}.`

It satisfies all four structural properties simultaneously:

 * *Injective* — $`x/2 = y/2 \implies x = y` (`dissipative_injective`).
 * *Not surjective* — it maps $`[0,1]` into $`[0, 1/2]`, so $`1` (indeed every
   point in $`(1/2, 1]`) has no preimage (`dissipative_not_surjective_unitInterval`).
 * *Dissipative* — it sends every interval $`[a,b]` to $`[a/2, b/2]` and, more
   generally, halves the Lebesgue measure of every subset $`A \subseteq \mathbb{R}`:
   $`\mathrm{vol}(f(A)) = \frac{1}{2}\mathrm{vol}(A)` (`dissipative_volume_Icc`,
   `dissipative_volume_image`).
 * *Non-singular* — every set of positive Lebesgue measure is sent to a set of
   positive (halved) measure (`dissipative_nonsingular_Icc`,
   `dissipative_nonsingular`): null sets stay null and non-null events stay
   non-null.

```
#check @BookProof.IrreversibleDynamics.dissipative_injective
#check @BookProof.IrreversibleDynamics.dissipative_not_surjective_unitInterval
#check @BookProof.IrreversibleDynamics.dissipative_volume_Icc
#check @BookProof.IrreversibleDynamics.dissipative_nonsingular_Icc
#check @BookProof.IrreversibleDynamics.dissipative_volume_image
#check @BookProof.IrreversibleDynamics.dissipative_nonsingular
```

# Honest Boundaries

What is formalized here is the *kinematic* and *measure-theoretic* core of
irreversibility: the finite/infinite dichotomy (`finite_no_irreversible` vs.
`exists_injective_not_surjective`) and the properties of the concrete halving
map $`x \mapsto x/2`. Two steps belong to the surrounding physics narrative
rather than to standalone theorems in this module:

 * the passage from unitary quantum evolution to a randomly sampled classical
   evolution map is a physical interpretation of the measurement/sampling chain
   (quantified combinatorially in {ref "bijection-probability"}[the next chapter]);
 * thermodynamic entropy growth along trajectories in interacting many-body
   systems goes beyond a one-dimensional contracting map.

# Summary

An irreversible deterministic evolution is an injective, non-surjective self-map:
no two pasts merge, yet some present states lack predecessors. By the pigeonhole
principle, no finite state space admits such a map (`finite_no_irreversible`); any
infinite state space does (`exists_injective_not_surjective`), and the continuum
supports non-singular, volume-halving examples such as $`x \mapsto x/2` on
$`[0,1]` (`dissipative_volume_image`, `dissipative_nonsingular`). In this sense,
time asymmetry arises purely kinematically from unitarity and generic
non-surjectivity on continuous spaces, without requiring microscopic laws to
break CPT invariance.
