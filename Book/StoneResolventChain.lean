import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Two Commuting Flows: the Resolvent Route to Stone's Theorem" =>
%%%
tag := "stone-resolvent-chain"
%%%

# Orientation and Status

:::paragraph
Stone's theorem turns a self-adjoint generator $`A` into a one-parameter unitary group
$`e^{-itA}`. The field-theory chapters of this book need more than existence: they need
that two such groups *commute* when their generators commute, because that is what makes a
two-parameter flow $`(t,s)\mapsto e^{-itA}e^{-isB}` well defined. None of the physical
generators is bounded, so the statement cannot be obtained by expanding power series or by
assuming a global spectral measure from outside; it is reached constructively through
the Cayley transform, the Yosida approximation, and the resolvents.
:::

:::paragraph
The chapter proceeds in seven steps: first, the Cayley transform and Stone's bijection for a
single self-adjoint generator; second, the resolvent–Yosida construction of $`e^{-itA}` on
an explicit toy example and in general; third, how commuting resolvents propagate through
the Yosida chain to commuting unitary flows; fourth, the joint two-parameter flow and its
two Schrödinger equations; fifth, why naive mixed-partial calculus fails even for a single
operator (the negative Clairaut theorem); sixth, reducing resolvent commutation to a common
core; and seventh, the two unconditional instances where core invariance is free — bounded
pairs and unbounded pairs with a shared eigenbasis, realized on anisotropic harmonic
oscillators.
:::

:::paragraph
The proofs live in `BookProof/ChapterCayleyTransform.lean`,
`BookProof/ChapterCayleyInverse.lean`, `BookProof/ChapterCayleySpectralModel.lean`, and
the `BookProof/Toolbox/` Stone sequence (`ChapterStoneResolvent`, `ChapterStoneGroup`,
`ChapterStoneUnitary`, `ChapterStoneGenerator`, `ChapterStoneMeasurable`,
`ChapterStoneConverse`, `ChapterStoneTheorem`, `ChapterStoneSeparable`,
`ChapterStoneBridge`, `ChapterStoneTwoParameter`, `ChapterStoneResolventCommute`,
`ChapterStoneTwoParamFlow`, `ChapterStoneEigenCore`, `ChapterStoneEigenflow`, and
`ChapterStoneEigenInstance`). This chain is the operator-theoretic substrate of
{ref "sirk-reliability"}[the SIRK reliability chapter] and of the two-parameter flows used
by the sector chapters, and it is deliberately explicit about the one invariance hypothesis
that is *not* free in general.
:::

# The Cayley Transform and Stone's Bijection

:::paragraph
Before building a flow from an unbounded self-adjoint operator $`A`, one asks how an
unbounded operator can be handled with bounded tools at all. The classical answer is the
**Cayley transform** (`BookProof/ChapterCayleyTransform.lean`), which trades $`A` for the
unitary operator
:::

$$`V = (A - i)(A + i)^{-1}.`

:::paragraph
On a concrete eigenvalue $`\lambda \in \mathbb{R}`, the Cayley transform sends
$`\lambda \mapsto (\lambda - i)/(\lambda + i)`: every real number lands on the unit circle
$`S^1` and misses $`1`, while $`\pm\infty` collapses cleanly to the single missing point
$`1`. In general, for any densely defined self-adjoint $`A`, the operator $`A + i` maps the
domain $`D(A)` bijectively onto $`H`, the map $`V = (A - i)(A + i)^{-1}` is a unitary
$`H \simeqₗᵢ[\mathbb{C}] H` (`cayley`) characterized by $`V(A + i)\psi = (A - i)\psi`
(`cayley_shift`), $`1` is not an eigenvalue of $`V` (`one_sub_cayley_injective`), the
range of $`1 - V` equals $`D(A)` (`range_one_sub_cayley`), and $`A` is reconstructed
algebraically by $`A = i(1 + V)(1 - V)^{-1}` (`op_eq_cayley`).
:::

:::paragraph
The inverse construction (`BookProof/ChapterCayleyInverse.lean`) closes the correspondence:
a symmetric operator for which $`A \pm i` are both surjective is already self-adjoint
(`isSelfAdjointOn_of_surjective`), and for *any* unitary $`V` with $`1 - V` injective and
dense range, $`i(1 + V)(1 - V)^{-1}` is self-adjoint on $`\operatorname{ran}(1 - V)`
(`invCayleyOp_isSelfAdjointOn`, packaged as `ofUnitary`). The two transforms undo each
other (`cayley_ofUnitary`, `invCayleyOp_cayley`). Moreover, because the resolvent is a
continuous function of $`V` — namely $`(A + i)^{-1} = (2i)^{-1}(1 - V)`
(`res_neg_one_eq_cayley`) — composing with the continuous functional calculus on a cyclic
subspace yields the multiplication model `unbounded_spectral_multiplication_model` of
`BookProof/ChapterCayleySpectralModel.lean` (see {ref "free-field"}[the free-field chapter]
for the full spectral-multiplication narrative).
:::

```
#check @BookProof.ChapterCayleyTransform.cayley
#check @BookProof.ChapterCayleyTransform.cayley_shift
#check @BookProof.ChapterCayleyTransform.range_one_sub_cayley
#check @BookProof.ChapterCayleyTransform.op_eq_cayley
#check @BookProof.ChapterCayleyInverse.isSelfAdjointOn_of_surjective
#check @BookProof.ChapterCayleyInverse.invCayleyOp_isSelfAdjointOn
#check @BookProof.ChapterCayleyInverse.ofUnitary
#check @BookProof.ChapterCayleyInverse.cayley_ofUnitary
#check @BookProof.ChapterCayleyInverse.invCayleyOp_cayley
#check @BookProof.ChapterCayleySpectralModel.res_neg_one_eq_cayley
#check @BookProof.ChapterCayleySpectralModel.unbounded_spectral_multiplication_model
```

:::paragraph
Stone's theorem (`BookProof/Toolbox/ChapterStoneTheorem.lean`,
`ChapterStoneSeparable.lean`) establishes the parallel bijection at the dynamical level. In
the forward direction, every unbounded self-adjoint operator $`A` generates a strongly
continuous — hence weakly measurable — one-parameter unitary group $`U(t) = e^{-itA}`
(`stoneGroup`), and differentiating at $`t = 0` recovers $`A` on its exact domain
(`gen_stoneGroup_eq`). In the converse direction, on a separable Hilbert space every weakly
measurable one-parameter unitary group $`U` has a densely defined self-adjoint
infinitesimal generator $`A` such that $`U(t) = e^{-itA}` (`gen_stoneU_eq`). Together they
form the bijection `stone_bijection` (packaged as the equivalence `stoneEquiv`).
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneGroup
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.gen_stoneGroup_eq
#check @BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup.gen_stoneU_eq
#check @BookProof.ChapterStoneTheorem.stone_bijection
#check @BookProof.ChapterStoneSeparable.stoneEquiv
```

# One Generator, Its Resolvent, and Its Flow

:::paragraph
To see the resolvent and Yosida mechanism concretely before treating arbitrary operators,
consider multiplication by a real sequence $`f(k)` on $`\ell^2(\mathbb{Z})` (for example,
the unbounded position operator $`f(k) = k`). Even though $`f` is unbounded, for every real
$`l \neq 0` the shifted multiplier $`f(k) - il` satisfies $`|f(k) - il| \ge |l| > 0`, so
its inverse $`R(l) = (f - il)^{-1}` is a bounded operator with norm at most $`1/|l|`.
Similarly, the **Yosida approximant** $`A_n = n^2 A(A^2 + n^2)^{-1}` multiplies the $`k`-th
mode by $`n^2 f(k) / (f(k)^2 + n^2)`: bounded by $`n/2` for every $`k`, yet converging
pointwise to $`f(k)` as $`n \to \infty`. Because each $`A_n` is bounded, its unitary
exponential $`e^{-itA_n}` is defined by the ordinary norm-convergent power series, and
passing to the strong limit recovers the phase group $`(e^{-itA}\psi)_k = e^{-it f(k)}\psi_k`.
:::

:::paragraph
In complete generality (`BookProof/Toolbox/ChapterStoneResolvent.lean`), let $`H` be a
complex Hilbert space and $`A` a self-adjoint operator with dense domain. For every real
$`l \neq 0`, the shifted operator $`A - il` (`shift`) is a bijection of the domain onto
$`H`; its inverse `res l` (`resCLM l` as a bounded operator on $`H`) satisfies
$`\|R(l)y\| \le |l|^{-1}\|y\|` (`norm_resCLM_apply_le`), maps $`H` back into $`D(A)`
(`resCLM_mem`), and commutes across parameters (`res_comm`). Because every downstream
statement is an identity between bounded operators, strong limits are available without
spectral integrals.
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.shift_apply
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.shift_res
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.res_shift
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.op_res
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.norm_resCLM_apply_le
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.resCLM_mem
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.res_comm
```

:::paragraph
In `ChapterStoneGroup.lean` through `ChapterStoneGenerator.lean`, the Yosida approximants
are written explicitly in resolvents as
$`A_n = n^2(A + in)^{-1} + i n^3 (A - in)^{-1}(A + in)^{-1}` (`yosida`). Each $`A_n` is
bounded and symmetric, converges to $`A` on the domain (`yosida_tendsto`), and generates an
elementary unitary group $`U_n(t) = \exp(-it A_n)` whose strong limit is $`U(t) = e^{-itA}`
(`stoneU`). The limit is a unitary group (`stoneU_zero`, `stoneU_add`, `stoneU_mem_unitary`)
that preserves the domain (`stoneU_mem_domain`), commutes with $`A` there (`stoneU_op`), and
solves the Schrödinger equation $`\frac{d}{dt}U(t)x = -iA\,U(t)x` (`hasDerivAt_stoneU_op`).
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.yosida
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.yosida_tendsto
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_zero
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_add
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mem_unitary
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mem_domain
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_op
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_stoneU_op
```

# Two Generators: Commuting Resolvents Give Commuting Flows

:::paragraph
Moving from one generator to two, the key structural hypothesis (`ChapterStoneResolventCommute.lean`)
is that all resolvents of $`A` commute with all resolvents of $`B`:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.ResolventsCommute
```

:::paragraph
That is, $`R_A(l)\, R_B(m) = R_B(m)\, R_A(l)` for all real $`l, m`. Because each Yosida
approximant $`A_n` is a linear combination of $`R_A(-n)` and the product
$`R_A(n)\,R_A(-n)`, commutation of resolvents passes immediately to products of resolvents,
then to the bounded Yosida approximants $`A_n` and $`B_m`, then to their norm-convergent
exponentials $`e^{-itA_n}` and $`e^{-isB_m}`, and finally to the strong limits $`e^{-itA}`
and $`e^{-isB}` (using that the approximating groups are isometries):
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.commute_res_product
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.commute_res_right_product
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.commute_res_left_product
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.yosida_commute_of_resolvents
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.approxU_commute_of_resolvents
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_commute_of_resolvents
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mul_comm_of_resolvents
```

:::paragraph
The final theorem gives the operator identity $`e^{-itA}e^{-isB} = e^{-isB}e^{-itA}` for
every pair of times $`(t, s)`, which is the exact input consumed by the joint flow below.
:::

# The Joint Flow

:::paragraph
An operator commutation identity is not yet a two-parameter evolution: for
$`(t, s) \mapsto e^{-itA}e^{-isB}` (`twoParamFlow` in `ChapterStoneTwoParamFlow.lean`) to
be a two-parameter group, the factors have to compose. They do, and the group law
$`U(t + t', s + s') = U(t, s)\, U(t', s')` is precisely where commutation is spent, as the
later $`A`-factor $`e^{-it'A}` passes the earlier $`B`-factor $`e^{-isB}`:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow_zero
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow_add
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow_mem_unitary
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.norm_twoParamFlow_apply
```

:::paragraph
Each value is unitary, hence isometric; the flow is strongly continuous in each variable and
therefore jointly strongly continuous (`continuous_twoParamFlow`); and it solves both
Schrödinger equations $`\partial_t U = -iA\,U` and $`\partial_s U = -i\,e^{-itA}B\,e^{-isB}`
on the appropriate domains, so the pair is a genuine joint dynamics rather than a formal
product of two separate evolutions:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.continuous_twoParamFlow_t
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.continuous_twoParamFlow_s
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.continuous_twoParamFlow
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_twoParamFlow_t
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_twoParamFlow_s
```

# Why Naive Calculus Fails: the Negative Clairaut Obstruction

:::paragraph
One might hope to bypass resolvents altogether by differentiating the matrix element
$`f(t, s) = \langle e^{-itA}x,\, e^{-isB}y\rangle` (`twoParamPair` in
`BookProof/Toolbox/ChapterStoneTwoParameter.lean`) for $`x \in D(A)` and $`y \in D(B)`.
Using `stoneU_op` and `hasDerivAt_stoneU_op`, both first partials exist and land back in
shifted matrix elements (`hasDerivAt_twoParamPair_t`, `hasDerivAt_twoParamPair_s`).
Differentiating a second time shows that both iterated mixed partials exist and agree:
:::

$$`\partial_t \partial_s f(t,s) = \langle e^{-itA}(-iAx),\, e^{-isB}(-iBy)\rangle = \partial_s \partial_t f(t,s),`

:::paragraph
which is Clairaut's theorem for the two-parameter matrix element
(`twoParamPair_mixed_partials_eq`). Notice, however, that this equality holds *without any
commutation hypothesis* on $`A` and $`B`!
:::

:::paragraph
Why does Clairaut's equality not prove that the two groups commute? A naive constancy
argument tries to deduce from equal mixed partials on a rectangle that
$`f(t,s) = f(t,0) + f(0,s) - f(0,0)` — a deduction that requires the mixed partial to
*vanish*, not merely to be symmetric. Evaluating at the origin $`(t,s) = (0,0)` gives
$`\langle -iAx, -iBy\rangle = \langle Ax, By\rangle`. Taking $`A = B` (a single
self-adjoint operator, whose flow trivially commutes with itself!) and $`x = y \in D(A)`
with $`Ax \neq 0`, the mixed partial at the origin equals $`\|Ax\|^2 > 0`, never zero
(`twoParamPair_mixed_partial_self_ne_zero`). Thus the mixed-partial constancy argument is
vacuous even in the single-operator case, and the resolvent–Yosida route through
`ChapterStoneResolventCommute` is genuinely essential.
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamPair
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_twoParamPair_t
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_twoParamPair_s
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamPair_mixed_partials_eq
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamPair_mixed_partial_self_ne_zero
```

# Reducing the Hypothesis: the Common Core

:::paragraph
Commuting resolvents are rarely given directly; what one has in a concrete model is a dense
subspace on which the two generators act and commute. The record `GeneratorPairCore`
(`ChapterStoneTwoParameter.lean`) bundles that data: a dense submodule contained in both
domains, invariant under both generators and under both groups. Notice that even
commutation on the core (`commutesOnCore`) is separated as a clean proposition rather than
silently assumed everywhere.
:::

:::paragraph
Getting from `GeneratorPairCore` to `ResolventsCommute` in `ChapterStoneResolventCommute.lean`
takes two ingredients: commutation of the generators on the core, and invariance of the core
under *both resolvents* — since the resolvent of a general self-adjoint operator need not
preserve a given dense core. When both hold, for any core vector $`x` and nonzero $`l, m`,
the vectors $`u = R_A(l) R_B(m) x` and $`v = R_B(m) R_A(l) x` both stay in the core, and
applying the injective composite $`(A - il)(B - im)` sends both $`u` and $`v` to $`x` by
`commutesOnCore`; hence $`u = v` on the core (`resCLM_comm_on_core`), and density extends
the identity to all of $`H` (`resolventsCommute_of_commutesOnCore`):
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.commutesOnCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.resCLM_comm_on_core
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.resolventsCommute_of_commutesOnCore
```

:::paragraph
Resolvent invariance is a genuine hypothesis, but it has an exact algebraic form that
mentions no resolvent: `resCLM l` returns the core to itself precisely when $`A - il` maps
the core *onto* the core (`resCLM_mem_iff_shift_mem`). Thus a concrete model can verify
invariance by solving $`(A - il)x = y` inside the core, where $`l = 0` is trivial:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.resCLM_mem_iff_shift_mem
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.resolventsCommute_of_commutesOnCore_shift
```

:::paragraph
One invariance field of the record can also be derived when the core is *closed*: resolvent
invariance forces invariance under the Stone group as well (`stoneU_mem_of_closed`), because
each Yosida generator is a combination of resolvents and closedness passes the exponential
series through the core. A closed dense submodule is however the whole space, so the
group-invariance fields remain independent data whenever the core is proper. The next two
sections exhibit the two classes in which the invariance hypothesis is discharged outright.
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mem_of_closed
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.group_left_mem_of_closed
```

# The Bounded Instance

:::paragraph
If both operators are bounded, the whole Hilbert space is a common core: it is dense,
contained in both (full) domains, and invariant under every operator and every resolvent.
Every invariance field of `GeneratorPairCore` is discharged by `Submodule.mem_top`, and
`commutesOnCore` reduces to $`AB = BA`. On this class the entire chain from operator
commutation to commuting Stone flows is unconditional:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.BoundedPair.fullCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.BoundedPair.commutesOnCore_of_commute
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.BoundedPair.resolventsCommute_of_bounded_commute
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.BoundedPair.stoneU_mul_comm_of_bounded_commute
```

# The Eigenvector Instance: Invariance for Unbounded Pairs

:::paragraph
For an unbounded pair the invariance can still be free, provided the core is *spanned by
shared eigenvectors* (`ChapterStoneEigenCore.lean`). Two computations supply it, and
neither uses the spectral theorem. On an eigenvector $`\psi` with $`T\psi = \lambda\psi`,
the resolvent acts as the scalar $`(\lambda - il)^{-1}` — because $`\psi` is the resolvent
applied to $`(\lambda - il)\psi`, and the resolvent inverts the shift — while a Stone flow
multiplies $`\psi` by the phase $`e^{-i\lambda t}`, which is the eigenvector calculus of
`ChapterStoneEigenflow` applied to $`T.\mathrm{stoneU}`:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.IsEigenvector
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.resCLM_apply_eigenvector
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_apply_eigenvector
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.op_mem_span
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.span_mem_of_generators
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.resCLM_mem_span
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mem_span
```

:::paragraph
Both formulas are linear in the vector, so they extend from the eigenvectors to their span.
Since an eigenvector lies in the domain, the span is contained in both domains, and the
record is derived rather than assumed: `EigenPairData` stores only a set of shared
eigenvectors with real eigenvalues and the density of its span.
:::

:::paragraph
Commutation on the core is free here too. Both composites send a generator to the product of
its two eigenvalues — $`\mu\lambda\,\psi` one way, $`\lambda\mu\,\psi` the other — and scalars
commute, so the identity extends to the span by linearity (`commute_on_span`). With every
field and every hypothesis of the reduction theorem supplied from the eigenbasis, the chain
for this instance carries no external invariance hypothesis:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.EigenPairData
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.EigenPairData.toGeneratorPairCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.commute_on_span
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.EigenPairData.resCLM_mem_core
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.EigenPairData.commutesOnCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.EigenPairData.resolventsCommute
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.EigenPairData.stoneU_mul_comm
```

# The Instance: Two Oscillator Hamiltonians

:::paragraph
For a real weight vector $`c`, the anisotropic oscillator
$`H_c = \sum_i c_i(-\partial_i^2 + x_i^2/4)` is symmetric and essentially self-adjoint on the
polynomial–Gauss core (`ChapterHyperbolicQuadraticEsa.lean`), so it has a self-adjoint
realization (`ChapterStoneEigenInstance.lean`). On the product Hermite family it acts
diagonally with the real eigenvalue $`\sum_i c_i(a_i + 1/2)`, and any self-adjoint
extension preserves the eigenvector (`isSelfAdjointExtension_eigenvector`). Because the
Hermite family is a Hilbert basis, its span is dense. Two different weight vectors therefore
give **two distinct** unbounded operators with a total family of shared eigenvectors, and
the eigenvector chain applies unconditionally:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_eigenPairData_quadOp
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_stone_group_comm_quadOp
```

:::paragraph
The second theorem is the payoff on a named unbounded family: for any two real weight
vectors, the Stone groups of the two oscillators commute. Nothing about core invariance is
assumed — the eigenbasis supplies the core, its invariance under both resolvents and both
groups, and commutation on it. Packaging that with the joint flow gives a two-parameter
evolution generated by the two Hamiltonians, with identity at the origin, the group law,
and joint strong continuity:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_twoParamFlow_quadOp
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_twoParamFlow_quadOp_schrodinger
```

:::paragraph
The second line closes the chain at the level of differential equations: for `x` in the
Hermite core, the joint flow differentiates to $`-iA\,U` in `t` and to
$`-i\,e^{-itA}B\,U` in `s`, the two domain memberships coming from the record's invariance
fields. The pair-level construction is factored out as `exists_eigenPairData_quadOp_pair`, so
commutation and both Schrödinger equations are read off the same shared eigenbasis:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_eigenPairData_quadOp_pair
```

# What Is Verified, and What Is Open

:::paragraph
Verified: the Cayley and inverse Cayley transforms with the cyclic spectral multiplication
model; Stone's bijection between self-adjoint operators and weakly measurable unitary groups
on a separable Hilbert space; the resolvent-to-Yosida-to-group chain; the negative Clairaut
obstruction showing why mixed-partial constancy fails even for $`A = B`; the reduction of
group commutation to a resolvent-invariant common core; the joint two-parameter flow with
its group law and both Schrödinger equations; and the two instances in which core invariance
is discharged — bounded pairs, and unbounded pairs with a total family of shared
eigenvectors, realized on the anisotropic oscillator family. Every declaration cited above is
`sorry`-free and depends only on `propext`, `Classical.choice`, and `Quot.sound`.
:::

:::paragraph
Open, and stated as such: the core-invariance hypothesis for an unbounded pair whose core is
*not* spanned by eigenvectors — a commutant characterization or a full spectral
identification is the route, and neither is formalized in full generality. On an eigenbasis
core nothing is left open: the invariance of the core under both resolvents
(`EigenPairData.resCLM_mem_core`) and the commutation of the two operators on it
(`EigenPairData.commutesOnCore`) are both derived, which makes the oscillator instance
unconditional. Note also that the two oscillator realizations are obtained existentially
(`exists_stone_flow_of_esa`), so the chapter states the commutation of *some* self-adjoint
realizations of the two oscillator cores (uniqueness follows from essential
self-adjointness, though the existential packaging does not name the closures as
definitions).
:::
