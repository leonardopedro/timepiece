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
that two such groups *commute* when the generators commute, because that is what makes a
two-parameter flow $`(t,s)\mapsto e^{-itA}e^{-isB}` well defined. None of the generators
involved is bounded, so the statement cannot be had from the spectral theorem in the form
this development allows itself; it is reached instead through the resolvents.

This chapter presents that chain and its two instantiations. The proofs are the
`ChapterStoneResolvent`, `ChapterStoneGroup`, `ChapterStoneUnitary`, `ChapterStoneGenerator`,
`ChapterStoneResolventCommute` and `ChapterStoneEigenCore` modules of the `Toolbox`
directory. It is the operator-theoretic substrate of
{ref "sirk-reliability"}[the SIRK reliability chapter] and of the two-parameter flow used by
the sector chapters, and it is deliberately explicit about the one hypothesis that is *not*
free.
:::

# One Generator, Its Resolvent, and Its Flow

:::paragraph
Let $`H` be a complex Hilbert space and $`A` a self-adjoint operator with dense domain. The
shifted operator $`A - il` (for $`l \neq 0` real) is a bijection of the domain onto $`H`;
its inverse is the resolvent, and it is a *bounded* operator with norm at most
$`1/|l|`. That boundedness is what makes the resolvent usable: everything downstream is an
identity between bounded operators, so strong limits are available.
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
The flow is built from the same resolvents rather than from a spectral integral: the Yosida
approximants $`A_n = A\,(1 + A^2/n)^{-1}` are bounded, their exponentials
$`e^{-itA_n}` are elementary, and $`e^{-itA}` is the strong limit. The limit is a complete
unitary group solving the Schrödinger equation $`\frac{d}{dt}U(t)x = -iA\,U(t)x` on the
domain, and it commutes with $`A` there.
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mem_domain
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_op
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_stoneU_op
```

# Two Generators: Commuting Resolvents Give Commuting Flows

:::paragraph
The two-generator statement is a single hypothesis and a chain of three steps. The
hypothesis is
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.ResolventsCommute
```

:::paragraph
i.e. $`R_A(l) R_B(m) = R_B(m) R_A(l)` for all real $`l, m`. Resolvent identities move the
commutation from one pair of parameters to products and hence to the Yosida approximants;
products of approximants commute, and a strong limit of commuting pairs commutes. Each
arrow is an honest limit statement, not an algebraic restatement:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.commute_res_product
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.yosida_commute_of_resolvents
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.approxU_commute_of_resolvents
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_commute_of_resolvents
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mul_comm_of_resolvents
```

:::paragraph
The last line is the operator identity $`e^{-itA}e^{-isB} = e^{-isB}e^{-itA}`, the form the
sector chapters consume.
:::

# The Joint Flow

:::paragraph
An operator identity is not yet an evolution: for `(t, s) ↦ e^{-itA}e^{-isB}` to be a two-parameter
flow the products have to compose. They do, and the group law is exactly where commutation is spent —
the later `A`-factor has to pass the earlier `B`-factor:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow_zero
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow_add
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.twoParamFlow_mem_unitary
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.norm_twoParamFlow_apply
```

:::paragraph
Each value is unitary, hence isometric; the flow is strongly continuous in each variable; and it
solves the two Schrödinger equations $`\partial_t U = -iA\,U` and $`\partial_s U = -iB\,U` on the
appropriate domains, so the pair really is a joint dynamics rather than a formal product of two
groups:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.continuous_twoParamFlow_t
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.continuous_twoParamFlow_s
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.continuous_twoParamFlow
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_twoParamFlow_t
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_twoParamFlow_s
```

# Reducing the Hypothesis: the Common Core

:::paragraph
Commuting resolvents are rarely available directly; what one has in a concrete model is a
dense subspace on which the two generators act and commute. The record `GeneratorPairCore`
bundles exactly that: a dense submodule contained in both domains, invariant under both
generators and under both groups. The two-parameter calculus of
`ChapterStoneTwoParameter` is stated relative to it.
:::

:::paragraph
Getting from that record to commuting resolvents takes two ingredients. The first is
commutation of the generators on the core; the second is that the resolvents *return the
core to itself*, since a resolvent of a general self-adjoint operator does not preserve a
dense core. Both are consumed by a single theorem:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.commutesOnCore
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.resolventsCommute_of_commutesOnCore
```

:::paragraph
The invariance is a genuine hypothesis, but it has an exact algebraic form that mentions no
resolvent: `res l` returns the core to itself precisely when `A - il` maps the core *onto* the
core. One direction is `shift_res`, the other `res_shift`:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.resCLM_mem_iff_shift_mem
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.resolventsCommute_of_commutesOnCore_shift
```

:::paragraph
So a concrete model can verify invariance by solving $(A - il)x = y$ inside the core, which is
how such checks are done in practice; `l = 0` is the trivial case.
:::

:::paragraph
One field of the record can also be derived: if the core is *closed*, resolvent invariance forces
invariance under the group as well (`stoneU_mem_of_closed`), because each Yosida generator is a
combination of resolvents and closedness passes the exponential series through the core. A closed
dense submodule is however the whole space, so this says nothing about a proper core — the
group-invariance fields are independent data exactly in the case that matters. The next two
sections are the cases in which the invariance hypothesis is free outright.
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_mem_of_closed
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.GeneratorPairCore.group_left_mem_of_closed
```

# The Bounded Instance

:::paragraph
If both operators are bounded, the whole Hilbert space is a common core: it is dense,
contained in both (full) domains, and invariant under everything. Every field of the record
is then discharged by `Submodule.mem_top`, and `commutesOnCore` reduces to the operator
identity $`AB = BA`. The chain is unconditional:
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
shared eigenvectors*. Two computations supply it, and neither uses the spectral theorem.
On an eigenvector $`\psi` with $`T\psi = \lambda\psi`, the resolvent is the scalar
$`(\lambda - il)^{-1}` — because $`\psi` is the resolvent applied to $`(\lambda - il)\psi`,
and the resolvent inverts the shift; and a Stone flow multiplies $`\psi` by the phase
$`e^{-i\lambda t}`, which is the eigenvector calculus of `ChapterStoneEigenflow` applied to
the flow $`T.\mathrm{stoneU}`.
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
for this instance carries no hypothesis at all:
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
polynomial–Gauss core, so it has a self-adjoint realization; on the product Hermite family it
acts diagonally with the real eigenvalue $`\sum_i c_i(a_i + 1/2)`, and a self-adjoint extension
keeps the eigenvector (`isSelfAdjointExtension_eigenvector`). The Hermite family is a Hilbert
basis, so its span is dense. Two different weight vectors therefore give **two different**
unbounded operators with a total family of shared eigenvectors, and the eigenvector chain applies
with no hypothesis at all:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_eigenPairData_quadOp
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_stone_group_comm_quadOp
```

:::paragraph
The second line is the payoff of the whole chapter on a named family: for any two real weight
vectors, the Stone groups of the two oscillators commute. Nothing about the invariance of a core
is assumed — the eigenbasis supplies the core, its invariance under both resolvents and both
groups, and the commutation of the operators on it. Packaging that with the joint flow gives a
two-parameter evolution generated by the two Hamiltonians, with the identity at the origin, the
group law, and joint strong continuity:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_twoParamFlow_quadOp
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_twoParamFlow_quadOp_schrodinger
```

:::paragraph
The second line closes the chain at the level of equations rather than operators: for `x` in the
Hermite core, the joint flow differentiates to $`-iA\,U` in `t` and to
$`-i\,e^{-itA}B\,U` in `s`, the two domain memberships being the record's invariance fields. The
pair-level construction is factored out as `exists_eigenPairData_quadOp_pair`, so the commutation and
the two equations are read off the same shared eigenbasis:
:::

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.exists_eigenPairData_quadOp_pair
```

# What Is Verified, and What Is Open

:::paragraph
Verified: the resolvent-to-Yosida-to-group chain, the reduction to a common core, the joint
two-parameter flow with its group law and both Schrödinger equations, and the two instances in
which the core-invariance hypothesis is discharged — the bounded pair, and the unbounded pair
with a total family of shared eigenvectors, which is realized on the oscillator family. Every declaration cited above
is `sorry`-free and depends only on `propext`, `Classical.choice` and `Quot.sound`; the
Stone chain is inside the axiom-audit cone, so a change to its footprint appears as a diff in
`evidence/axiom-ledger.tsv`.
:::

:::paragraph
Open, and stated as such: the core-invariance hypothesis for an unbounded pair whose core is
*not* spanned by eigenvectors — the commutant or a spectral identification is the route, and
neither is formalized. On an eigenbasis core nothing is assumed: the invariance of the core
under both resolvents (`EigenPairData.resCLM_mem_core`) and the commutation of the two
operators on it (`EigenPairData.commutesOnCore`) are both derived, which is what makes the
oscillator instance above unconditional. The two realization records are obtained
existentially (`exists_stone_flow_of_esa`), so the chapter states the commutation of *some*
self-adjoint realizations of the two oscillator cores rather than naming the closures as
definitions.
:::
