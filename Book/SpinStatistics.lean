import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Spin–Statistics Dichotomy" =>
%%%
tag := "spin-statistics"
%%%

# Orientation and Status

:::paragraph
The chapter that closes the free-field thread of Part IV: the spin–statistics
dichotomy as a statement about tensor products of sample spaces — bosons
commute, fermions anticommute — together with the arbitrary-particle-number
operator lift and its occupation-number bridge. Read it after
{ref "free-field"}[the free-field chapter] (whose infinite-degree premise it
examines and repairs) and alongside {ref "second-quantization-esa"}[the
second-quantization chapter] (which develops the general Fock-space essential
self-adjointness transfer).
:::

:::paragraph
The route: the question (what happens at finitely many degrees of freedom),
two modes by Jordan–Wigner, each mode a fermionic oscillator, the modes
anticommute (fermionic statistics), Pauli exclusion, every particle number via
the symmetric and antisymmetric sectors, and the isometric identification of the
$`n`-particle bosonic sector with the occupation-number basis.
:::

:::paragraph
The proofs live in `BookProof/ChapterSpinStatistics`, `BookProof/ReducedEsa`,
`BookProof/GroupAverage`, `BookProof/TensorPerm`, `BookProof/PermSector`,
`BookProof/FockStatistics`, and `BookProof/Qym/ChapterYangMillsOccupationBasis`.
:::

# The Question

:::paragraph
The free-field parametrization of {ref "free-field"}[the previous chapter] builds a
uniform measure on an infinite-dimensional sphere; it relies on there being
_infinitely many_ degrees of freedom. But, the manuscript observes, "often we are
interested in a tensor product of sample spaces, some of which have finite degrees of
freedom," and one should be able to "repeat the exercise for
$`\mathbb{Z}_2^n \times \mathbb{R}^m`." This chapter is the finite, fully explicit
case: a sample space with just two degrees of freedom, $`\mathbb{Z}_2 \times
\mathbb{Z}_2`.
:::

:::paragraph
A single two-valued degree of freedom $`\mathbb{Z}_2` is parametrized by a
*fermionic* Fock space $`\Gamma^a(L^2(\mathbb{Z}_2))`. For a _product_
$`\mathbb{Z}_2 \times \mathbb{Z}_2` there is a subtlety. Taken naively, the two modes
would admit non-null products of creation operators, and that "is not a free field
parametrization." The fix is to take the *graded* tensor product
$`\Gamma^s(L^2(\mathbb{Z}_2)) \otimes \Gamma^a(L^2(\mathbb{Z}_2))` so that the two
fermionic modes *anticommute*. That anticommutation — as opposed to the
_commutation_ of bosonic modes — is the algebraic content of the
*spin–statistics* correspondence the section is about.
:::

# Two Modes by Jordan–Wigner

:::paragraph
The two-mode fermionic Fock space is $`\mathbb{C}^4 \cong \mathbb{C}^2 \otimes
\mathbb{C}^2`, with basis $`|n_1 n_2\rangle` ordered as
$`|00\rangle, |01\rangle, |10\rangle, |11\rangle` and $`|00\rangle` the vacuum. The
two annihilation modes are realized by the *Jordan–Wigner* prescription:
:::

$$`b_1 = a \otimes I, \qquad b_2 = Z \otimes a,`

:::paragraph
where $`a = \begin{pmatrix}0&1\\0&0\end{pmatrix}` is the single-mode annihilation and
$`Z = \begin{pmatrix}1&0\\0&-1\end{pmatrix}` is the *fermion-parity string*. It is
the parity string $`Z` in the second mode that forces the two modes to anticommute.
As explicit $`4 \times 4` matrices, with creation operators the conjugate transpose:
:::

```
#check @BookProof.SpinStatistics.fermiAnnih1
#check @BookProof.SpinStatistics.fermiAnnih2
#check @BookProof.SpinStatistics.fermiCreate1_eq
#check @BookProof.SpinStatistics.fermiCreate2_eq
```

# Each Mode Is a Fermionic Oscillator

:::paragraph
Each mode separately satisfies the *canonical anticommutation relation* (CAR): the
anticommutator of an annihilation operator with its own creation operator is the
identity,
:::

$$`\{b_i, b_i^\dagger\} = b_i b_i^\dagger + b_i^\dagger b_i = 1.`

```
#check @BookProof.SpinStatistics.fermi_CAR₁
#check @BookProof.SpinStatistics.fermi_CAR₂
```

# The Modes Anticommute: Fermionic Statistics

:::paragraph
The point of the construction is what happens _between_ the two modes. Distinct
fermionic modes anticommute:
:::

$$`\{b_1, b_2\} = b_1 b_2 + b_2 b_1 = 0, \qquad \{b_1, b_2^\dagger\} = b_1 b_2^\dagger + b_2^\dagger b_1 = 0.`

```
#check @BookProof.SpinStatistics.fermiAnticomm_annih
#check @BookProof.SpinStatistics.fermiAnticomm_create
#check @BookProof.SpinStatistics.fermi_CAR_cross
```

:::paragraph
This is the *fermionic statistics*. It is precisely what distinguishes the
fermionic parametrization from a bosonic (commuting) one, and it is exactly the
condition the manuscript demanded: with the graded tensor product, the two modes do
not produce spurious non-null products of creation operators. A bosonic pair would
_commute_ here; a fermionic pair _anticommutes_. The spin–statistics theorem is the
statement that certain symmetry transformations are representable by one or the
other but not both.
:::

# Pauli Exclusion

:::paragraph
Anticommutation has an immediate consequence. Setting the two modes equal in
$`\{b_i, b_i\} = 0` gives $`b_i^2 = 0`: applying the same annihilation (or creation)
operator twice gives zero. This is the *Pauli exclusion principle* — a single mode
cannot hold two fermions:
:::

```
#check @BookProof.SpinStatistics.fermiAnnih₁_sq
#check @BookProof.SpinStatistics.fermiCreate₁_sq
```

:::paragraph
The number operator $`N_i = b_i^\dagger b_i` counts the occupation of mode $`i`. The
relation $`b_i^2 = 0` forces its eigenvalues to be $`0` and $`1` only: each
$`N_i` is a Hermitian *projection* (idempotent and self-adjoint):
:::

```
#check @BookProof.SpinStatistics.fermiNumber₁_hermitian
#check @BookProof.SpinStatistics.fermiNumber₁_idem
```

:::paragraph
There is a pleasing contrast. The creation operators _anticommute_, but the number
operators — the actual observables — *commute*, and their sum $`N = N_1 + N_2`
reads off the total occupation across $`\mathbb{C}^4`:
:::

```
#check @BookProof.SpinStatistics.fermiNumber_commute
#check @BookProof.SpinStatistics.fermiTotalNumber_eq
```

:::paragraph
So the observable algebra is commutative (as it must be for a probability theory),
even though the underlying creation operators are not. The anticommutation lives in
the parametrization, not in the measured quantities.
:::

# Every Particle Number: the Symmetric and Antisymmetric Sectors

:::paragraph
The matrices above settle the two-mode CAR algebra for $`\mathbb{Z}_2 \times \mathbb{Z}_2`.
The same dichotomy at *arbitrary* particle number is an operator-theoretic
theorem, developed in full in {ref "second-quantization-esa"}[the
second-quantization chapter]: essential self-adjointness passes from a
one-particle operator to its restriction to the bosonic and the fermionic
sectors of every tensor power, and then to the Fock spaces assembled from them.
:::

:::paragraph
The mechanism is averaging. A self-inverse isometry $`U` that preserves the
domain and commutes with $`T` has reducing projections $`(1 \pm U)/2`
(`BookProof.ReducedEsa.symProj`, `…_asymProj`), and
`essentiallySelfAdjointOn_symSector` / `…_asymSector` restrict the operator to the
$`\pm` eigenspaces. A finite group of such symmetries is handled by its Haar
average `avgProj`, whose range is the joint fixed space —
`essentiallySelfAdjointOn_invariantSector` in `BookProof.GroupAverage`. The group
in question is the symmetric group $`S_n`, acting on $`H^{\otimes n}` by the
permutation action `permOp` of `BookProof.TensorPerm` (built from `swapFirst` and
`liftTail`, checked on pure tensors by `permOp_purePow`), twisted by `signRep`
for the fermionic case.
:::

:::paragraph
The conclusion, in `BookProof.PermSector`, is
`essentiallySelfAdjointOn_bosonic` and `essentiallySelfAdjointOn_fermionic` on
$`D_2^{\otimes n}`, and — composing with the multilinear core estimate —
`essentiallySelfAdjointOn_bosonic_core` / `…_fermionic_core` on the symmetrized
and antisymmetrized one-particle core $`D^{\otimes n}`, for any core $`D` of
$`A`. `mem_bosonicSector_iff` and `mem_fermionicSector_iff` identify the sectors
as the symmetric and the antisymmetric tensors — the infinite-dimensional
counterpart of the two-dimensional $`\Lambda^2` and $`S^2` that Pauli exclusion
and commutation detect above. `BookProof.FockStatistics` discharges the
carried hypothesis from essential self-adjointness of the one-particle operator
alone (`bosonicFock_esa`, `fermionicFock_esa`), and its completion chapter
assembles the sectors over all particle numbers:
`hbosonicFock_esa` — the bosonic Fock space — and `hfermionicFock_esa`, the
fermionic one.
:::

:::paragraph
Thus the finite $`4 \times 4` computation of this chapter and the general
Fock-space construction answer the same question at two levels: *which vectors are
counted once (bosons) and which cancel (fermions)*, and *whether the Hamiltonian
of record, restricted to those vectors, still has a unique self-adjoint
extension*. The answer to the second is yes, at every particle number, under no
hypothesis beyond essential self-adjointness of the one-particle operator.
:::

```
#check @BookProof.ReducedEsa.symProj
#check @BookProof.ReducedEsa.essentiallySelfAdjointOn_symSector
#check @BookProof.GroupAverage.UnitaryRep.avgProj
#check @BookProof.GroupAverage.UnitaryRep.essentiallySelfAdjointOn_invariantSector
#check @BookProof.TensorPerm.permOp
#check @BookProof.TensorPerm.permOp_purePow
#check @BookProof.TensorPerm.permRep
#check @BookProof.TensorPerm.signRep
#check @BookProof.PermSector.essentiallySelfAdjointOn_bosonic
#check @BookProof.PermSector.essentiallySelfAdjointOn_fermionic
#check @BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core
#check @BookProof.PermSector.essentiallySelfAdjointOn_fermionic_core
#check @BookProof.PermSector.mem_bosonicSector_iff
#check @BookProof.PermSector.mem_fermionicSector_iff
#check @BookProof.FockStatistics.bosonicFock_esa
#check @BookProof.FockStatistics.fermionicFock_esa
#check @BookProof.FockStatistics.hbosonicFock_esa
#check @BookProof.FockStatistics.hfermionicFock_esa
```

# The Occupation-Basis Isometry

:::paragraph
Both {ref "second-quantization-esa"}[the second-quantization chapter] and
{ref "quantization-time-evolution"}[the Yang–Mills quantization chapter] use two
complementary realizations of bosonic states: the *permutation-sector* picture
(`sector (bosonicProj Hs n)` inside $`H^{\otimes n}`) and the *occupation-number*
picture ($`\ell^2` over occupation vectors $`k : \iota \to \mathbb{N}` with
$`\sum_{i\in\iota} k_i = n`). `BookProof/Qym/ChapterYangMillsOccupationBasis.lean`
bridges the two for any finite one-particle orthonormal basis $`\{e_i\}_{i\in\iota}`
by constructing an explicit isometric isomorphism between them.
:::

:::paragraph
The key combinatorial step is counting the fibre
$`\mathrm{fib}(k) = \{f : \mathrm{Fin}\, n \to \iota \mid \mathrm{occFun}\, f = k\}`
of label assignments with prescribed occupation $`k`. Fix one reference assignment
$`f_0` in the fibre and let $`S_n` act by permuting positions,
$`\tau \mapsto f_0 \circ \tau`. This map surjects onto $`\mathrm{fib}(k)` and
every fibre of the action is a coset of the stabilizer of $`f_0`, which consists
precisely of permutations that permute each label class separately and therefore
has cardinality $`\prod_i k_i!`. Comparing with $`n!` gives
$`\#\mathrm{fib}(k) \cdot \prod_i k_i! = n!`, so `card_fib` proves that
$`\#\mathrm{fib}(k)` equals the multinomial coefficient
$`\binom{n}{k_1,\dots,k_m}`.
:::

:::paragraph
Since distinct label sequences give orthogonal pure tensors, the orbit sum over
$`\mathrm{fib}(k)` has squared norm equal to $`\#\mathrm{fib}(k)`. Dividing by
$`\sqrt{\binom{n}{k_1,\dots,k_m}}` therefore yields an orthonormal family
`occVecGen` (`orthonormal_occVecGen`) that spans the entire $`n`-particle
symmetric sector (`span_occVecGen`), giving the linear isometry
`sectorIsometryGen` between $`\ell^2(\mathrm{occIndex}\, n)` and the symmetric
sector of $`H^{\otimes n}`:
:::

```
#check @BookProof.OccupationBasis.card_fib
#check @BookProof.OccupationBasis.orthonormal_occVecGen
#check @BookProof.OccupationBasis.span_occVecGen
#check @BookProof.OccupationBasis.sectorIsometryGen
```

# Summary and Honest Boundaries

:::paragraph
This chapter connects the finite-degree-of-freedom instance of the manuscript's
tensor products of sample spaces to the general Fock-space machinery of Part IV.
On $`\mathbb{C}^4 \cong \mathbb{C}^2 \otimes \mathbb{C}^2`, the graded
(Jordan–Wigner) tensor product uses the parity string $`Z` to turn two modes
into an anticommuting fermionic pair with Pauli exclusion and commuting number
observables.
:::

:::paragraph
The formal verification divides cleanly into three layers, all `sorry`-free and
using only Lean's standard axioms:
:::

 * *Two-mode Jordan–Wigner algebra* (`BookProof.SpinStatistics`): verified by
   explicit $`4 \times 4` matrix computation on $`\mathbb{C}^4`.
 * *Arbitrary particle number and Fock space* (`BookProof.ReducedEsa`,
   `BookProof.GroupAverage`, `BookProof.TensorPerm`, `BookProof.PermSector`,
   `BookProof.FockStatistics`): operator-theoretic theorems lifting essential
   self-adjointness of any one-particle operator to the symmetric and
   antisymmetric sectors at every $`n` and across the completed Fock direct sum.
 * *Bosonic occupation-basis isometry* (`BookProof.OccupationBasis`): the
   finite-label Hilbert-basis identification between $`\ell^2` of degree-$`n`
   occupation vectors and the $`n`-particle symmetric sector via `card_fib` and
   `sectorIsometryGen`.

:::paragraph
*Honest boundary.* The physical representation-theoretic thesis of the manuscript —
that particular relativistic or flavor symmetries select bosonic commutation or
fermionic anticommutation (including the ghost statistics of gauge theories) —
remains physical motivation here; the formal proofs establish the graded CAR
algebra, the sector-reduction essential self-adjointness theorems, and the
bosonic occupation isometry.
:::
