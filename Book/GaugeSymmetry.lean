import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Gauge Symmetry and Dissipative Dynamics" =>
%%%
tag := "gauge-symmetry"
%%%

# Orientation and Status

:::paragraph
The opening chapter of Part IV, and one of its two vocabulary chapters:
*gauge* is the redundancy of a many-to-one parametrization — the freedom
isolated algebraically in {ref "born-fiber"}[the fiber chapter] — and the BRST
machinery is how that redundancy is carried into dynamics. The companion
vocabulary chapter is {ref "free-field"}[the free-field construction]; the
remainder of the part assumes both.
:::

:::paragraph
The route moves from intuition to dynamics in stages: Egison's non-free data
types as a computer-science prototype, the Born redundancy on the hypersphere,
orbit coverage versus uniqueness (with both the integer-translation slice
classification and Dirac's $`\ell^2(\mathbb{Z})` obstruction), observable
restriction, Mehler pushforward measures and the local velocity-constraint
null-measure obstruction, first-class constraints and the
$`L^2(\mathbb{R}^2 \times \mathbb{Z}_2)` gauge-mechanics model, BRST nilpotency,
reduced transfer on cohomology, and metric/homotopy obstructions. The chapter
closes with the abelian field-strength reduction (developed further in
{ref "gribov-ambiguity"}[the Gribov chapter]), classical dissipative dynamics
(cross-referencing {ref "introduction"}[the introduction] and
{ref "irreversibility"}[the irreversibility chapter]), parametrizations as fiber
gauge groups, and Casimir/averaging projections.
:::

:::paragraph
The formal proofs live across `BookProof/ChapterFreeFieldBornGauge`,
`BookProof/ChapterFreeFieldBornSignGauge`, `BookProof/ChapterGaugeIncompleteFixing`,
`BookProof/ChapterGaugeComprehensiveFixing`, `BookProof/ChapterGaugeShiftExample`,
`BookProof/ChapterLocalityConstraintNull`, `BookProof/PauliGrover/ChapterConditional`,
`BookProof/FreeFieldConstraint`, `BookProof/ChapterGaugeMechanicsCharge`,
`BookProof/GhostField`, `BookProof/BRSTNilpotent`,
`BookProof/BrstReducedTransfer`, `BookProof/BrstReducedTransferUnbounded`,
`BookProof/Sm/ChapterSmQuartet`, `BookProof/FreeEMField`,
`BookProof/IrreversibleDynamics`, `BookProof/DampedOscillatorEnergy`,
`BookProof/ChapterGaugeParametrization`, and `BookProof/ChapterGaugeCasimirAverage`.
:::

# The Idea: Gauge Is a Redundancy of the Parametrization

:::paragraph
In the pattern-oriented programming language Egison, a *non-free data type* is a
data type whose values have no unique canonical form. A multiset is the classic
example: the expression $`\{a, b, b\}` denotes the exact same multiset as
$`\{b, a, b\}` and $`\{b, b, a\}`, even though the three list representations are
literally different. Egison handles such objects not by forcing a canonical
representative, but by computing with pattern-matching rules — equations such as
$`\{a, b, b\} = \{b, a, b\}` — that identify equivalent representations.
:::

:::paragraph
Those pattern equations are *gauge symmetries*: transformations among distinct
parameter expressions that leave the underlying object unchanged. Because
numbers themselves always have canonical forms, representing manifolds or
constrained state spaces symbolically and numerically via gauge symmetries is
often simpler and more general than eliminating redundant coordinates to build
explicit local charts.
:::

:::paragraph
In probability theory, taking the square root of a probability measure — the
Koopman–von Neumann wave-function parametrization — creates precisely this kind
of redundancy. The same distribution $`p(x) = |\Psi(x)|^2` is reproduced by many
different wave-functions, and the freedom between them is a gauge group leaving
every probability unchanged. Working with a wave-function in a standard
probability space lets us implement exact constraints without assigning null
measure to the constrained space, and even extends to classical dissipative
dynamics where energy is not conserved. The verified core below makes every
piece of this picture precise: the Born gauge group, comprehensive versus
complete gauge fixings, the $`\ell^2(\mathbb{Z})` no-invariant-state theorem,
the null-measure obstruction for local velocity constraints, BRST nilpotency
and cohomology transfer, and abelian and dissipative testbeds.
:::

# The Gauge Redundancy of the Born Parametrization

:::paragraph
Over $`\mathbb{R}^n`, the Born map sends a (normalized) wave-function to its
squared components, $`x \mapsto (x_k)^2` under the constraint
$`\sum_k x_k^2 = 1`. The manuscript stresses that *"two wave-functions are always
related by a rotation of the hypersphere"* — the parametrization is a surjection
of the sphere onto the simplex, and it is never a bijection. The first, minimal
source of redundancy is the *antipodal* map: replacing $`x` by $`-x` leaves every
Born probability unchanged:
:::

```
#check @BookProof.ChapterFreeFieldBornGauge.bornMap_neg
#check @BookProof.ChapterFreeFieldBornGauge.bornMap_not_injOn_sphere
```

:::paragraph
The second states the redundancy as a *group*: the full diagonal sign group
$`\{-1,+1\}^n` acts by coordinate-wise reflections $`x_k \mapsto s_k x_k`, each
an isometry of the sphere, and the born image is invariant under the whole group:
:::

```
#check @BookProof.ChapterFreeFieldBornSignGauge.signFlip
#check @BookProof.ChapterFreeFieldBornSignGauge.bornMap_signFlip
```

:::paragraph
So the gauge group of the real Born parametrization contains at least the finite
abelian group $`\{-1,+1\}^n`; the antipodal map is the special case $`s \equiv -1`.
This is a verified redundancy relative to the specified Born probability map.
A generic sphere rotation can change the labelled Born probabilities; it is
not thereby a gauge transformation. Likewise, invariance of a Gaussian prior
under a rotation does not make that rotation a gauge symmetry of every chosen
observable. The map or observable algebra being held fixed must be named.
:::

# Comprehensive Fixing: Keep Every Physical Orbit

:::paragraph
Let a gauge group $`G` act on a configuration carrier $`X`. Two configurations
represent the same physical configuration when they lie in the same orbit.
A fixing is a subset $`S\subseteq X`. The manuscript uses two independent
conditions:
:::

| Condition | Meaning | What it controls |
| :--- | :--- | :--- |
| comprehensive | every orbit meets $`S` | no orbit is omitted |
| complete | each orbit meets $`S` at most once | no duplicate representatives |

:::paragraph
Comprehensiveness is the essential condition for retaining all physical
configurations. Completeness is an additional choice of representation. A
comprehensive but incomplete fixing is useful: it retains redundant points and
requires observables to agree on points of the same orbit. The full carrier
$`S=X` is the simplest comprehensive fixing. Under a nontrivial free action it
is incomplete, while its gauge-invariant observable algebra is perfectly defined.
Completeness concerns representative points; it does not itself exclude
stabilizers. The separate `MovesEveryPointOfSpectrum` predicate expresses
freeness in this part of the formalization.
:::

```
#check @BookProof.ChapterGaugeIncompleteFixing.univ_isComprehensiveGaugeFixing
#check @BookProof.ChapterGaugeIncompleteFixing.unconstrained_gauge_fixing_incomplete
#check @BookProof.ChapterGaugeIncompleteFixing.physicalSubalgebra
#check @BookProof.ChapterGaugeIncompleteFixing.isPhysicalObservable_iff_factors
```

# A Worked Example: Integer Translations

:::paragraph
Take $`G=\mathbb Z` acting on $`\mathbb R` by $`n\cdot x=x+n`.
A physical observable satisfies $`f(x+n)=f(x)`. The four possible combinations
of coverage and uniqueness are concrete:
:::

| Fixing $`S` | Comprehensive? | Complete? |
| :--- | :--- | :--- |
| $`\mathbb R` | yes | no |
| $`[0,1)` | yes | yes |
| $`\{0\}` | no | yes |
| $`\{0,1\}` | no | no |

:::paragraph
On the whole line, keep the periodicity condition. On $`[0,1)`, each orbit
has one representative, so any real-valued function extends uniquely to a
periodic function on the line. On $`\{0\}`, entire orbits such as
$`1/2+\mathbb Z` disappear: removing redundancy has also removed physical
information. Thus “fewer coordinates” is not an adequate acceptance test for
a fixing. The unit-cell and four-way classification theorems formalize this
example at the level of sets and functions.
:::

```
#check @BookProof.ChapterGaugeComprehensiveFixing.unitCell_isComprehensiveGaugeFixing
#check @BookProof.ChapterGaugeComprehensiveFixing.unitCell_isCompleteGaugeFixing'
#check @BookProof.ChapterGaugeComprehensiveFixing.shift_gaugeFixing_classification
```

# Dirac's Obstruction and the Lattice-Shift Counterexample

:::paragraph
Moving from sets to Hilbert space reveals a sharper phenomenon: a commutative
von Neumann algebra can admit a completely well-defined gauge-invariant
subalgebra even when *no normalized wave-function* in the Hilbert space is
gauge invariant. Paul Dirac noted this tension in 1955:
:::

:::paragraph
*"So we have the situation that we cannot define accurately the vacuum state.
We therefore have to work with a standard ket $`|S\rangle` which is ill-defined.
One can, however, do many calculations without using the accurate conditions
\[vacuum is gauge invariant\] and the successes of quantum electrodynamics are
obtained in this way."* — Paul Dirac (1955)
:::

:::paragraph
The concrete counterexample is lattice translation on $`\ell^2(\mathbb{Z})`
(`BookProof/ChapterGaugeShiftExample.lean`). Let $`\{e_k\}_{k\in\mathbb{Z}}` be
the standard orthonormal basis and let the gauge group $`\mathbb{Z}` act by
unitary shifts $`e_k \mapsto e_{k+1}` (`shiftOp m`). Any vector $`f \in \ell^2(\mathbb{Z})`
fixed by a nontrivial shift $`m \ne 0` must be periodic along arithmetic
progressions $`k + n m`, so square-summability forces $`f = 0` (`shiftOp_eq_self_iff`).
Hence no unit vector — and thus no normalized probability measure on $`\mathbb{Z}` —
is translation-invariant (`no_shift_invariant_unit_vector'`).
:::

:::paragraph
Yet the gauge structure works without flaw on observables. Any operator $`A`
commuting with every `shiftOp m` has the exact same expectation value on all
gauge-equivalent states `(shiftOp m) f` (`expectation_shift_invariant`).
Meanwhile, the diagonal multiplication operators `velocityOp v` form a
commutative von Neumann algebra with spectrum $`\mathbb{Z}` (`velocityOp_basisVecL2`),
and no nontrivial shift belongs to it (`shiftOp_ne_velocityOp`): the gauge
unitaries merely permute the points of the spectrum (`shiftOp_basisVecL2`)
without deleting any point. This is the Hilbert-space realization of a
*comprehensive, incomplete, unconstrained* gauge fixing
(`shift_gauge_symmetry_headline`, `shift_unconstrained_gauge_fixing_headline`).
:::

```
#check @BookProof.ChapterGaugeShiftExample.shiftOp_commute
#check @BookProof.ChapterGaugeShiftExample.shiftOp_eq_self_iff
#check @BookProof.ChapterGaugeShiftExample.no_shift_invariant_unit_vector'
#check @BookProof.ChapterGaugeShiftExample.expectation_shift_invariant
#check @BookProof.ChapterGaugeShiftExample.shiftOp_ne_velocityOp
#check @BookProof.ChapterGaugeShiftExample.shift_gauge_symmetry_headline
#check @BookProof.ChapterGaugeShiftExample.shift_unconstrained_gauge_fixing_headline
```

# Restricting Observables, Rather Than Deleting States

:::paragraph
For an invariant function $`f:X\to\mathbb R`, restriction to a comprehensive
$`S` loses no information: equality on $`S` implies equality everywhere.
On an incomplete $`S`, an arbitrary function extends to an invariant function
exactly when its values respect the remaining orbit identifications. If $`S`
is also complete, this compatibility requirement is automatic. The restriction
map is then a bijection between invariant functions on $`X` and functions on
$`S`. These are statements about all real functions; measurability, boundedness
and operator domains require further hypotheses.
:::

```
#check @BookProof.ChapterGaugeIncompleteFixing.physical_ext_of_comprehensive
#check @BookProof.ChapterGaugeIncompleteFixing.exists_physical_extension
#check @BookProof.ChapterGaugeComprehensiveFixing.physical_ext_iff_comprehensive
#check @BookProof.ChapterGaugeComprehensiveFixing.physical_extension_iff_complete
#check @BookProof.ChapterGaugeComprehensiveFixing.existsUnique_physical_extension_of_complete
#check @BookProof.ChapterGaugeComprehensiveFixing.exists_physical_ne_agreeing_of_not_comprehensive
#check @BookProof.ChapterGaugeComprehensiveFixing.exists_not_extendable_of_not_complete
```

:::paragraph
The Hilbert-space version concerns operators commuting with a specified unitary
gauge action. Such an operator has the same expectation in gauge-related
vectors. This does not require every representing vector to be gauge invariant,
and it does not construct a positive BRST physical Hilbert space. The observable
commutant and the state cohomology are related constructions with distinct inputs.
:::

```
#check @BookProof.ChapterGaugeIncompleteFixing.isPhysicalOperator_iff_mem_centralizer
#check @BookProof.ChapterGaugeIncompleteFixing.expectation_physical_gauge_invariant
```

# Mehler Probability: Exact Constraints Need a Measure Map

:::paragraph
In {ref "solovay-tensor"}[the Mehler–Kopperman framework], the Gaussian prior
lives on a coordinate probability space and its square-integrable
wave-functions form a Hilbert space. A finite channel factor tensors with that
space. Neither a tensor factor nor Gaussian concentration supplies a gauge
section, a constraint projector or a physical inner product. The physical
observable algebra must first be specified on the actual model.
:::

:::paragraph
Suppose a measurable map $`q:X\to X` takes each configuration to a
representative in $`S` on the same orbit. The induced law is
$`\nu=q_*\mu`. It gives $`S` full measure when the support condition is
measurable, and preserves expectations of invariant observables because
$`f\circ q=f`. For example, translations of the second coordinate of
$`\mathbb R^2` admit $`q(x,y)=(x,0)`. A two-coordinate standard Gaussian
pushes forward to a Gaussian in $`x` and a point mass at $`y=0`, even though
the original Gaussian gives that line measure zero. This is a pushforward law,
not conditioning by dividing by the probability of that null line.
:::

```
#check @BookProof.ChapterGaugeCasimirAverage.map_measure_constrainedSet
#check @BookProof.ChapterGaugeCasimirAverage.physical_invariant_along_gaugeProjection
```

:::paragraph
Pullback by $`q` preserves $`L^2` norms relative to the pushed-forward law.
Identifying its image with the intended physical wave-functions, and
transporting the Hamiltonian, still require proofs. A Gaussian reference need
not be invariant under a translation gauge action; equality of physical
expectations under the representative map is the relevant condition in this
example. With finite orthogonal coordinate rotations, Mehler invariance is
available from the foundation chapter. A different transformation needs its
own measure or density calculation. Finite-query reduction alone does not
supply a measurable or computable orbit selector.
:::

# Balancing Discretization and Locality: The Null-Measure Obstruction

:::paragraph
Every numerical computation must discretize continuum spaces—using grids or
multiscale wavelets—and every such discretization breaks *locality*. Consider a
continuous trajectory under uncertainty, such as a vehicle path in autonomous
driving where both position $`x(t)` and velocity $`v(t)` are tracked. At each
instant, velocity is locally constrained by position through $`v = f(x)` (or
$`v = \dot{x}`). Discretization converts these local relations into coupled
global constraints, making it difficult to introduce probabilistic uncertainty
after discretizing in a coherent way.
:::

:::paragraph
Keeping a continuous model preserves locality, but exposes a measure-theoretic
obstruction (`BookProof/ChapterLocalityConstraintNull.lean`). If one begins with
an unconstrained product measure $`\mu \otimes \nu` on position-and-velocity pairs
$`(x,v)`—for example, independent Gaussian priors for position and velocity—the
constraint surface is the graph
:::

$$`\mathrm{graphSet}(f) = \{(x, v) \mid v = f(x)\}.`

:::paragraph
Whenever the velocity marginal $`\nu` has no atoms (as for any non-degenerate
Gaussian or Lebesgue measure), Fubini's theorem implies that every vertical slice
$`\{f(x)\}` has $`\nu`-measure zero, so the entire constraint surface is a null
set (`graphSet_null`, `graphSet_volume_null`, `graphSet_gaussian_null`).
Consequently, restricting or naively conditioning the joint prior onto the
constraint surface yields the identically zero measure
(`restrict_graphSet_eq_zero`), not a probability measure
(`not_isProbabilityMeasure_restrict_graphSet`). This is the concrete analytic
reason why exact local constraints require either regular conditional
probabilities or a pushforward / wave-function parametrization rather than
conditioning on a zero-probability slice.
:::

```
#check @BookProof.LocalityConstraint.graphSet
#check @BookProof.LocalityConstraint.graphSet_null
#check @BookProof.LocalityConstraint.graphSet_volume_null
#check @BookProof.LocalityConstraint.graphSet_gaussian_null
#check @BookProof.LocalityConstraint.restrict_graphSet_eq_zero
#check @BookProof.LocalityConstraint.not_isProbabilityMeasure_restrict_graphSet
```

# Set Representatives, Topology and Auxiliary Variables

:::paragraph
A set of representatives always exists by classical choice. The formal
construction `orbitRepresentatives` uses `Quotient.out`; it proves coverage
and uniqueness as sets. It supplies no measurable, continuous or effective
selector and no formula for the physical measure.
:::

```
#check @BookProof.ChapterGaugeComprehensiveFixing.orbitRepresentatives_isComprehensiveGaugeFixing
#check @BookProof.ChapterGaugeComprehensiveFixing.orbitRepresentatives_isCompleteGaugeFixing'
#check @BookProof.ChapterGaugeComprehensiveFixing.exists_comprehensive_complete_gaugeFixing
```

:::paragraph
The topology theorem has a precise, narrower conclusion. On a nonempty
preconnected carrier with a nontrivial free action, a complete comprehensive
subset cannot be *clopen*. This excludes a continuous Boolean indicator for
that subset. It does not rule out every continuous representative map or
smooth slice. For instance, $`y=0` in the translation example above is closed
but not open, and $`q(x,y)=(x,0)` is continuous. The theorem is an elementary
topological obstruction, not a global field-theoretic Gribov theorem.
:::

```
#check @BookProof.ChapterGaugeComprehensiveFixing.not_isClopen_of_complete_comprehensive
#check @BookProof.ChapterGaugeComprehensiveFixing.not_isPhysicalObservable_indicator
#check @BookProof.ChapterGaugeComprehensiveFixing.unitCell_not_isClopen
```

:::paragraph
Adjoining a group-valued auxiliary variable gives another proved construction.
For the diagonal action on $`X\times G`, every orbit meets $`X\times\{1\}`
exactly once: $`(x,g)` is represented by $`(g^{-1}\cdot x,1)`.
This is a complete comprehensive fixing of the *extended* action. Its quotient
is parametrized by $`X`, rather than automatically by the original $`X/G`.
Equivalence to the original physical model needs the additional constraints
or a contractible-pair argument, together with compatible measure and dynamics.
Introducing an auxiliary coordinate alone does not establish that equivalence.
:::

```
#check @BookProof.ChapterGaugeComprehensiveFixing.spuriousSection_isComprehensiveGaugeFixing
#check @BookProof.ChapterGaugeComprehensiveFixing.spuriousSection_isCompleteGaugeFixing'
```

# First-Class Constraints as Gauge Generators

:::paragraph
A first-class constraint family closes under the relevant bracket. To realize
it as a quantum gauge action, one must also construct the operators, their
common domains and the unitary action where appropriate. Physical observables
are invariant under the declared action; the state construction must be
specified separately. The manuscript emphasizes that an invariant observable
algebra can exist even when its representing Hilbert space has no normalizable
invariant vector. That is compatible with the commutant formulation above;
it does not itself produce a physical state or a BRST quotient metric.
:::

:::paragraph
Formalizing constraints requires the notion of a *conditional probability*: given
a marginal $`p(x) > 0`, the regular conditional probability
$`p(y|x) = p(x,y)/p(x)` is a genuine probability distribution on $`Y`, and the
joint distribution factors as marginal times conditional. These are the verified
facts that make "conditioning on a constraint" a well-defined operation:
:::

```
#check @BookProof.ChapterConditional.pCond
#check @BookProof.ChapterConditional.pCond_sum_one
#check @BookProof.ChapterConditional.pJoint_eq_cond_mul_marg
```

:::paragraph
Because it is always possible to define such regular conditional probabilities in
a standard measure space, the manuscript argues that exact constraints can in
principle be implemented without giving the constrained space null measure. The
verified finite-dimensional content is the conditional-probability core above.
:::

:::paragraph
Spatial derivative coordinates require a separate decision. Earlier NS/QG
presentations adjoin independent jets and study abelian auxiliary charges.
Adjoining a variable does not by itself turn its defining relation into a
first-class gauge symmetry; the charge algebra and equivalence of the extended
system must be proved. The current route in
{ref "fourier-elimination"}[NS Fourier elimination] and
{ref "qg-elimination"}[QG elimination] substitutes the derivative relations
when defining the operator. Coordinate-space products with spatial derivatives
become momentum-space convolutions. This is an NS/QG construction; it does not
replace the QYM/QED field-strength operator dictionary.
:::

:::paragraph
Eliminating an auxiliary derivative coordinate, solving a second-class pressure
constraint, and reducing a genuine Gauss-law gauge action are different tasks.
A modewise substitution theorem proves the identity stated for its defined
realization. Matching the full spatial product, domains and physical observables
requires the convolution and operator-core bridge. For QG this must retain the
vielbein, the full $`R^2` exponential and its interactions, without a Taylor
replacement. A scalaron fiber alone is a comparison, not that full model.
:::

# Constraints That Commute with the Hamiltonian Are Conserved

:::paragraph
The key dynamical identity comes from the free-field section of the manuscript
(the momentum constraint `i D_x = 0`). If a constraint $`D` commutes with the
Hamiltonian $`H` — $`\{D,H\} = 0` — then the constrained quantity is *conserved*
by the Hamiltonian flow: for every operator $`A`,
:::

$$`\bigl\{\{D,A\},H\bigr\} = -\{D,\{H,A\}\}.`

:::paragraph
This is a direct consequence of the Jacobi identity together with $`\{D,H\}=0`.
Its meaning is that the set of $`D`-invariant observables is closed under
evolution by $`H`: the constraint is preserved. A conserved quantity is not
automatically a gauge generator; that interpretation also needs the declared
action and its redundant observables. The verified statement is the general
algebraic fact, with the book's two literal instances (for the field $`\varphi^{(0)}` and the
momentum $`p_{(1)}`):
:::

```
#check @BookProof.FreeFieldConstraint.bracket
#check @BookProof.FreeFieldConstraint.bracket_jacobi
#check @BookProof.FreeFieldConstraint.constraint_commutation_identity
#check @BookProof.FreeFieldConstraint.constraint_preserved_under_bracket
```

# The BRST Charge and the Ghost Field

:::paragraph
The manuscript's concrete gauge-mechanics example quantizes a classical gauge
system on the Hilbert space $`L^2(\mathbb{R}^2 \times \mathbb{Z}_2)`,
where the $`\mathbb{Z}_2` factor ($`k \in \{0,1\}`) is the ghost degree of
freedom and $`\mathbb{R}^2` carries one complex field coordinate $`\phi` and its
conjugate $`\phi^*`. With conjugate momenta $`\pi_j = -i\partial_j`, the gauge
generator is the charge $`Q = \pi\phi + \pi^*\phi^*`, and the BRST charge is
$`\Omega = (\pi\phi + \pi^*\phi^*)\,\psi^\dagger` with the ghost field $`\psi`
satisfying the canonical anticommutation relation $`\{\psi,\psi^\dagger\}=1`.
The wave-function itself need not be gauge invariant — only the observables must
commute with $`Q`. The manuscript separates the gauge generator from the
gauge-invariant algebra by requiring the latter to be a subalgebra of the
commutative von Neumann algebra generated by $`\phi,\phi^*,k`, which excludes
$`\pi, \pi^*` and $`Q` because they fail to commute with $`\phi, \phi^*`.
:::

:::paragraph
`BookProof/ChapterGaugeMechanicsCharge.lean` realizes this model directly on
the polynomial core $`\mathbb{C}[\phi, \phi^*]` of $`L^2(\mathbb{R}^2)` and
proves every algebraic claim: the canonical commutation relations
$`[\phi,\pi] = i` (`ccr_phi_pi`) and $`[\phi,\pi^*] = 0` (`ccr_phi_piStar`);
the Euler-operator formula $`Q = -i(E + 2)` where
$`E = \phi\partial_\phi + \phi^*\partial_{\phi^*}` (`chargeQ_eq_euler`), showing
that $`Q` is diagonal on homogeneous polynomials (`chargeQ_homogeneous`); the
non-commutation identity $`[Q, \phi] = -i\phi` (`chargeQ_not_commute_field`),
which excludes $`Q` from the field algebra; the fact that multiplication by a
polynomial $`g` commutes with $`Q` if and only if $`Eg = 0`
(`mul_commutes_chargeQ_iff_euler_zero`), so no charged field function is gauge
invariant; while the degree-preserving bilinears $`\phi_j \partial_k` *do*
commute with $`Q` (`bilinear_commutes_chargeQ`) and form gauge-invariant
observables. Tensoring with the $`\mathbb{Z}_2` ghost factor yields a BRST
charge $`\Omega = Q\psi^\dagger` that is both nilpotent (`brst_nilpotent`) and
nonzero (`brst_ne_zero`).
:::

```
#check @BookProof.ChapterGaugeMechanicsCharge.ccr_phi_pi
#check @BookProof.ChapterGaugeMechanicsCharge.ccr_phi_piStar
#check @BookProof.ChapterGaugeMechanicsCharge.chargeQ_eq_euler
#check @BookProof.ChapterGaugeMechanicsCharge.chargeQ_not_commute_field
#check @BookProof.ChapterGaugeMechanicsCharge.mul_commutes_chargeQ_iff_euler_zero
#check @BookProof.ChapterGaugeMechanicsCharge.bilinear_commutes_chargeQ
#check @BookProof.ChapterGaugeMechanicsCharge.brst_nilpotent
#check @BookProof.ChapterGaugeMechanicsCharge.brst_ne_zero
```

:::paragraph
At the purely algebraic level, the ghost-field factor and the nilpotency
$`\Omega^2 = 0` work in complete generality. On the two-dimensional
$`\mathbb{Z}_2` Fock factor the ghost operators are the matrices
:::

$$`\psi = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}, \qquad
  \psi^\dagger = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix},`

:::paragraph
with $`\psi^2 = 0`, $`\psi^{\dagger 2} = 0` (Pauli exclusion), and the canonical
anticommutation relation $`\{\psi,\psi^\dagger\} = 1`; the number operator
$`N = \psi^\dagger\psi` is an orthogonal projection, so the ghost occupation is
$`0` or $`1`:
:::

```
#check @BookProof.GhostField.psi
#check @BookProof.GhostField.psiDag
#check @BookProof.GhostField.psi_sq
#check @BookProof.GhostField.car
#check @BookProof.GhostField.numberOp_idempotent
#check @BookProof.GhostField.numberOp_selfAdjoint
```

:::paragraph
The nilpotency itself holds abstractly in any ring: if the ghost factor $`f` is
square-zero and the bosonic field factor $`b` commutes with it, then the composite
$`\Omega = b\cdot f` satisfies $`\Omega^2 = 0`. With $`f = \psi^\dagger` and $`b`
the divergence field factor this is the book's $`\Omega^2 = 0`. For the
non-abelian case, the cubic ghost term $`Q = \sum_{a,b,e} f_{abe}\,
(\psi_a^\dagger\psi_b^\dagger\psi_e)` of the BRST charge also squares to zero,
given the canonical anticommutation relations and structure constants that are
antisymmetric in their first two indices and satisfy the Jacobi identity:
:::

```
#check @BookProof.GhostField.brst_charge_nilpotent
#check @BookProof.BRSTNilpotent.GhostCAR
#check @BookProof.BRSTNilpotent.Q
#check @BookProof.BRSTNilpotent.brst_charge_nilpotent
```

:::paragraph
Nilpotency of the declared charge makes its algebraic cohomology well defined.
The ghost identities above are reusable pieces. For a full coupled charge,
the Gauss representation and cross terms must also be checked, as in the
book-charge construction discussed in {ref "standard-model"}[the SM chapter].
Identifying this state cohomology with the intended physical observable theory,
its metric and dynamics is the next step, rather than a consequence of a ghost
matrix identity alone.
:::

# The Reduced Dynamics on BRST Cohomology

:::paragraph
Nilpotency makes the cohomology well defined; it does not yet say that the
*dynamics* respects it. That is a separate requirement, and it is the one the
manuscript's transfer operator has to meet: the evolution must map the physical
(BRST-closed) subspace to itself, and it must not mix physical states with
pure-gauge (BRST-exact) ones, so that it descends to the quotient. Writing
$`\mathrm{ker}\,\Omega` for the closed states and $`\overline{\mathrm{ran}\,\Omega}`
for the exact ones — the closure is what makes the quotient a topological object —
the BRST cohomology is $`\mathrm{ker}\,\Omega/\overline{\mathrm{ran}\,\Omega}`:
:::

```
#check @BookProof.BrstReducedTransfer.physicalStates
#check @BookProof.BrstReducedTransfer.exactStates
#check @BookProof.BrstReducedTransfer.exactStates_le_physicalStates
#check @BookProof.BrstReducedTransfer.Cohomology
```

:::paragraph
Any bounded operator commuting with $`\Omega` preserves both subspaces — for the
exact states this needs a continuity argument, since the range is only dense in its
closure — and therefore induces a linear map on the cohomology. Applied to a
one-parameter family this gives the *reduced transfer*: a one-parameter group of
linear automorphisms of the BRST cohomology, which moreover preserves the quotient
(BRST) norm when the family is isometric.
:::

```
#check @BookProof.BrstReducedTransfer.physicalStates_invariant
#check @BookProof.BrstReducedTransfer.exactStates_invariant
#check @BookProof.BrstReducedTransfer.reducedMap
#check @BookProof.BrstReducedTransfer.transfer
#check @BookProof.BrstReducedTransfer.transfer_comp
#check @BookProof.BrstReducedTransfer.transfer_bijective
#check @BookProof.BrstReducedTransfer.infDist_exactStates_eq_of_comm_explicit
```

:::paragraph
The case of interest is the unitary group $`e^{-itT}` of an unbounded self-adjoint
Hamiltonian commuting with the BRST charge — the half-density evolution of the
quantization chapters. It maps the physical subspace to itself, it moves two states
that differ by a gauge vector to two states that still differ by a gauge vector, and
the induced group on cohomology is norm-preserving:
:::

```
#check @BookProof.BrstReducedTransfer.stoneU_mem_physicalStates_of_comm_explicit
#check @BookProof.BrstReducedTransfer.stoneU_sub_mem_exactStates_of_comm_explicit
#check @BookProof.BrstReducedTransfer.stoneTransfer
#check @BookProof.BrstReducedTransfer.stoneTransfer_comp
#check @BookProof.BrstReducedTransfer.stoneTransfer_bijective
#check @BookProof.BrstReducedTransfer.infDist_exactStates_stoneU_eq_of_comm_explicit
```

:::paragraph
The first transfer package assumes a bounded nilpotent charge. The unbounded
charge case is also available: `ChapterBrstReducedTransferUnbounded` treats a
closed densely defined charge, with domain preservation and strong commutation
by the evolution group. A formal commutator on a core alone does not supply
those hypotheses.
:::

```
#check @BookProof.BrstReducedTransferUnbounded.DomPreserve
#check @BookProof.BrstReducedTransferUnbounded.StrongCommute
#check @BookProof.BrstReducedTransferUnbounded.transfer_comp
#check @BookProof.BrstReducedTransferUnbounded.stoneTransfer
```

# A BRST Quotient Still Needs Its Physical Metric

:::paragraph
Nilpotency supplies $`\operatorname{im}Q\subseteq\ker Q`. The completed
Hilbert quotient uses the closure of the exact space, subject to the charge's
domain conditions. A positive ambient Hilbert quotient norm can then be
studied. An indefinite ghost construction instead needs a charge form
$`[x,y]_\eta=\langle x,\eta y\rangle` which descends to the quotient and
is positive there with the required null space. These are distinct metric
claims. The intended physical ghost-number degree and a nonzero physical
state must also be identified.
:::

:::paragraph
The finite SM quartet package decomposes closed vectors through
$`Qb+bQ=I-P_{\rm harm}`. Its canonical homotopy identifies harmonic
representatives with $`\ker Q\cap(\operatorname{im}Q)^\perp` in the ambient
Hilbert metric. This algebra does not identify them with the physical transverse
field modes or prove positivity of an indefinite charge form. Existing
positivity equivalences leave the metric and sign assumptions explicit.
:::

```
#check @BookProof.SmQuartet.smPhysProjFormula_range
#check @BookProof.SmQuartet.smPhysicalPositivity_iff_physForm
#check @BookProof.SmQuartet.smPhysicalPositivity_iff_parityNorms
```

:::paragraph
Ghost grading, metric and physical projection must be named separately. Two
algebraic obstructions show why naive choices collapse. First, suppose $`U^2=I`,
$`UQ=-QU`, $`Q^2=0`, and $`Q` is symmetric for the indefinite form
$`\langle x,\eta y\rangle` with $`\eta=U`; substituting $`y=UQx` into
$`\langle x,UQ^2 y\rangle=0` yields $`\|Qx\|^2=0`, forcing $`Q=0`. Second, a
parity-even contracting homotopy $`P` satisfying $`QPQ=Q` and $`PQP=P` forces
an odd charge $`Q` to be both even and odd, again forcing $`Q=0`
(`even_homotopy_imp_charge_eq_zero`). A physical nonzero-charge construction
therefore requires compatible metric and homotopy choices; success under vacuous
premises is not a no-ghost theorem.
:::

```
#check @BookProof.SmQuartet.BrstQuartet.even_homotopy_imp_charge_eq_zero
#check @BookProof.SmQuartet.BrstQuartet.exists_invariant_projection
```

:::paragraph
The averaged projection `exists_invariant_projection` commutes with the grading
and projects onto a specified invariant subspace. Its existence is an algebraic
complement construction; it does not supply positivity, a bounded operator in
infinite dimension, or a projection reducing the physical Hamiltonian.
:::

# From Physical Inner Dynamics to the Outer Hamiltonian

:::paragraph
Once the physical inner space and its self-adjoint generator $`h_{\rm phys}`
are identified, the nested-Fock convention of
{ref "second-quantization-esa"}[the second-quantization chapter] encloses it as
:::

$$`H_{\rm final}=d\Gamma_{\rm out}(h_{\rm phys})
=\sum_{i,j}C^\dagger(e_i)(h_{\rm phys})_{ij}A(e_j).`

:::paragraph
Creation sits on the left and annihilation on the right, retaining every inner
interaction and constant. A restriction or quotient must intertwine the closed
inner dynamics before it is used in this enclosure: a parity decomposition is
not a BRST quotient, and a graded outer statistics construction is a separate
step. The right annihilator kills the outer vacuum, while an outer-vacuum ground
state requires $`h_{\rm phys}\ge0` and a strict vacuum gap requires an absolute
positive lower bound. Neither orbit coverage nor gauge fixing alone supplies
those bounds.
:::

# Subspace Compression Is Not Physical Reduction

:::paragraph
Write $`P_{\rm num}=VV^*` for a retained numerical subspace in a Galerkin or
Krylov truncation. It is not the physical BRST projector or a gauge-slice
representative map. Even for a nilpotent full charge, the compressed charge
$`Q_m=V^*QV` need not be nilpotent: on compatible domains,
:::

$$`Q_m^2=-V^*Q(I-P_{\rm num})QV.`

:::paragraph
A nonzero compressed square can therefore reflect discarded directions outside
the retained window, while a tiny retained charge can merely reflect a window
that misses charged states. For a bounded charge commuting with the exact
unitary flow, an evolution error $`\|\psi_m(t)-\psi(t)\|\le\varepsilon(t)`
controls charge leakage by $`\|Q\psi_m(t)\|\le\|Q\psi(0)\|+\|Q\|\varepsilon(t)`;
for an unbounded charge, graph-norm control or a bounded observable is required
instead. The construction of the Standard Model charge and the full error
budgets for finite numerical windows are treated in
{ref "standard-model"}[the Standard Model chapter] and
{ref "sirk-reliability"}[the SIRK reliability chapter].
:::

# The Abelian Case: No Gribov Ambiguity

:::paragraph
In the abelian setting, commuting partial derivations leave the field strength
$`F_{jk}=\delta_jA_k-\delta_kA_j` invariant under $`A\mapsto A+\partial\theta`,
and commuting connection components collapse the non-abelian field strength to
this linear abelian curl — which is why the free electromagnetic Hamiltonian is
quadratic in the fields. Local curl invariance alone does not settle boundary
conditions, zero modes, or global gauge slices; the full comparison between
abelian freedom and non-abelian Gribov obstructions is developed in
{ref "gribov-ambiguity"}[the Gribov ambiguity chapter].
:::

```
#check @BookProof.FreeEMField.emFieldStrength
#check @BookProof.FreeEMField.emFieldStrength_gauge_invariant
#check @BookProof.FreeEMField.fieldStrengthMul_eq_emFieldStrength_of_commute
```

# Dissipative Dynamics: Irreversibility Without a Classical Hamiltonian

:::paragraph
The wave-function parametrization of {ref "introduction"}[the introduction] also
applies to *classical dissipative dynamics*, where energy is lost and no
classical Lagrangian or Hamiltonian exists without enlarging the system. The
manuscript's prototype is a pair of coupled classical oscillators with distinct
frequencies and damping constants,
:::

$$`\ddot{x}_1 + \lambda_1 \dot{x}_1 + \omega_1^2 x_1 - c_2 x_2 = 0, \qquad
  \ddot{x}_2 + \lambda_2 \dot{x}_2 + \omega_2^2 x_2 - c_1 x_1 = 0.`

:::paragraph
Because the oscillators do not disappear, a probability measure still evolves
without losing total mass (`total_probability_conserved`): energy decays, yet
probability is conserved, allowing a quantum Hamiltonian and quantum constraints
to parametrize the ensemble. For a single damped oscillator
$`\ddot x + \lambda\dot x + \omega^2 x = 0`, the mechanical energy
$`E = \tfrac12\dot x^2 + \tfrac12\omega^2 x^2` obeys $`\dot E = -\lambda\dot x^2`
and strictly decreases along the explicit critically damped trajectory
$`x(t)=e^{-t}` ($`\lambda=2`, $`\omega=1`). For the coupled system with symmetric
coupling $`c_1=c_2=c`, the energy
$`E = \tfrac12(\dot x_1^2+\dot x_2^2+\omega_1^2 x_1^2+\omega_2^2 x_2^2) - c x_1 x_2`
obeys $`\dot E = -\lambda_1\dot x_1^2 - \lambda_2\dot x_2^2`, so it is
monotone non-increasing when $`\lambda_1,\lambda_2\ge 0` and non-constant
whenever positive damping meets nonzero velocity.
:::

```
#check @BookProof.DampedOscillatorEnergy.hasDerivAt_dampedEnergy
#check @BookProof.DampedOscillatorEnergy.dampedEnergy_antitone
#check @BookProof.DampedOscillatorEnergy.dampedEnergy_not_constant_of_damped
#check @BookProof.DampedOscillatorEnergy.hasDerivAt_coupledEnergy
#check @BookProof.DampedOscillatorEnergy.coupledEnergy_antitone
#check @BookProof.DampedOscillatorEnergy.coupledEnergy_not_constant_of_damped
#check @BookProof.DampedOscillatorEnergy.criticallyDamped_energy
#check @BookProof.DampedOscillatorEnergy.criticallyDamped_energy_strictAnti
#check @BookProof.DampedOscillatorEnergy.total_probability_conserved
```

:::paragraph
As {ref "irreversibility"}[the irreversibility chapter] shows, genuine
dissipative irreversibility requires an infinite state space. On any finite
space, injectivity implies surjectivity, so no deterministic self-map can be
irreversible (`finite_injective_iff_surjective`, `finite_no_irreversible`). On
the unit interval, by contrast, the halving map $`x \mapsto x/2` is injective,
misses $`(1/2, 1]`, halves interval lengths, and remains non-singular on
Lebesgue measure — a clean toy model of irreversible, probability-preserving
dynamics:
:::

```
#check @BookProof.IrreversibleDynamics.finite_injective_iff_surjective
#check @BookProof.IrreversibleDynamics.finite_no_irreversible
#check @BookProof.IrreversibleDynamics.dissipative_injective
#check @BookProof.IrreversibleDynamics.dissipative_not_surjective_unitInterval
#check @BookProof.IrreversibleDynamics.dissipative_volume_Icc
#check @BookProof.IrreversibleDynamics.dissipative_nonsingular_Icc
```

# Parametrizations Are Gauge Symmetries

:::paragraph
A more structural reading of the same phenomenon: *every* parametrization carries a
gauge group. For a map $`\pi : X \to Y` the group is the set of permutations of the
parameter space that fix the parametrized point, `fiberGauge π`; its orbits are
exactly the fibers, and its invariant observables are exactly the functions of the
parametrized point. The group is trivial precisely when the parametrization is
redundant-free, and the two axes above reappear as injectivity of the
parametrization on the gauge fixing (completeness) and surjectivity onto the
fibers (comprehensiveness).
:::

```
#check @BookProof.ChapterGaugeParametrization.fiberGauge
#check @BookProof.ChapterGaugeParametrization.orbit_eq_fiber
#check @BookProof.ChapterGaugeParametrization.isPhysicalObservable_iff_factors_through
#check @BookProof.ChapterGaugeParametrization.fiberGauge_eq_bot_iff
#check @BookProof.ChapterGaugeParametrization.fiberGauge_ne_bot_iff
#check @BookProof.ChapterGaugeParametrization.isCompleteGaugeFixing'_iff_injOn
#check @BookProof.ChapterGaugeParametrization.isComprehensiveGaugeFixing_iff_surjOn
```

# Casimir Constraints and Gauge Averaging

:::paragraph
The manuscript's device for imposing *all* constraints at once is the quadratic
Casimir of a family of Hermitian generators. That it works is a theorem here: the
expectation of the Casimir in a state is the sum of the squared norms of the
constraint expectations, so its kernel is *exactly* the intersection of the kernels
of the individual constraints — setting the single Casimir to zero really does
impose every constraint.
:::

```
#check @BookProof.ChapterGaugeCasimirAverage.casimir_apply
#check @BookProof.ChapterGaugeCasimirAverage.inner_casimir
#check @BookProof.ChapterGaugeCasimirAverage.casimir_apply_eq_zero_iff
#check @BookProof.ChapterGaugeCasimirAverage.ker_casimir
```

:::paragraph
Averaging is the other half: the Haar average (for a right-invariant measure) and
the finite normalized average of any observable are gauge-invariant, normalized on
the constants, and fix the observables that were already invariant — averaging is a
projection onto invariant functions under the stated measure assumptions.
The probability normalization used to fix constants is a separate hypothesis;
a normalized invariant Haar law is not supplied for every gauge group.
Pointwise limits preserve invariance under a fixed action. This does not prove
absence of quantum gauge anomalies: a regularized interacting model must also
supply a compatible action, charge algebra and measure. The pushforward theorem
separately preserves invariant expectations when a measurable representative
map is already available.
:::

```
#check @BookProof.ChapterGaugeCasimirAverage.gaugeAverage_isPhysicalObservable
#check @BookProof.ChapterGaugeCasimirAverage.gaugeAverage_of_isPhysicalObservable
#check @BookProof.ChapterGaugeCasimirAverage.finiteGaugeAverage_isPhysicalObservable
#check @BookProof.ChapterGaugeCasimirAverage.finiteGaugeAverage_of_isPhysicalObservable
#check @BookProof.ChapterGaugeCasimirAverage.isPhysicalObservable_of_tendsto
#check @BookProof.ChapterGaugeCasimirAverage.map_measure_constrainedSet
#check @BookProof.ChapterGaugeCasimirAverage.physical_invariant_along_gaugeProjection
```

# Momentum Constraint and Continuous L² Obstructions

:::paragraph
In `book.tex`'s center-of-mass referential ($`\vec{P}_{\mathrm{tot}} = \vec{0}`), spatial translations act on the continuous-momentum scalar space $`L^2(\mathbb{R}^4)` ($`\varphi` at coordinate `0`, $`k \in \mathbb{R}^3` at `1, 2, 3`) via `momContTranslationU a` ($`\psi(\varphi, k) \mapsto e^{i a \cdot k}\psi(\varphi, k)`). `BookProof/Phi4/ChapterScalarMomentumConstraint.lean` extends Dirac's obstruction directly from $`\ell^2(\mathbb{Z})` to continuous $`L^2(\mathbb{R}^4)`: no nonzero vector is invariant under all `momContTranslationU a` (`no_translation_invariant_nonzero_vector`), no pure projector $`|\psi\rangle\langle\psi|` commutes with all translations (`pure_projector_not_translation_invariant`), and any nonzero function independent of $`k` (a point-localized plane wave) fails square integrability (`const_k_not_square_integrable`). Yet `momContTranslationU a` and `outerTranslationU a` commute unconditionally with the closed Hamiltonian, inner/outer Stone flows, and Borel PVMs, so finite-weight translation mixtures (`translationMix`, `outerTranslationMix`) reproduce exact expectations on translation-invariant observables and exact return amplitudes (`translationMix_exp_eq_of_comm`, `translationMix_return_amplitude_eq`).
:::

:::paragraph
`BookProof/Qym/ChapterYangMillsExistenceUniqueness.lean` establishes the exact same momentum-constraint structure on the continuous-momentum Yang–Mills space $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)`: `ymMomContTranslationU` and `ymMomContOuterTranslationU` commute unconditionally with the inner/outer Stone flows and global $`SU(N)` colour rotations; no nonzero vector is translation-invariant, no pure projector commutes with all translations, and constant-in-$`\vec{k}` plane waves fail square integrability (`ymMomCont_no_translation_invariant_nonzero_vector`, `ymMomCont_pure_projector_not_translation_invariant`, `ymMomCont_const_k_not_square_integrable`); and finite-weight `DensityMix` ensembles preserve exact return amplitudes (`ymTranslationMix_return_amplitude_eq`, `ymOuterTranslationMix_return_amplitude_eq`). Crucially, `ymMomCont_k0_bounded_continuous_observable_limit` formalizes `book.tex`'s rest-frame evaluation rule: even though $`\vec{k} = \vec{0}` eigenstates are not normalizable in $`L^2`, every bounded strongly measurable observable continuous at $`\vec{k} = \vec{0}` has expectation converging to its direct $`\vec{k} = \vec{0}` value along normalized momentum-constrained states. Contrastively on the colour-gauge side, `BookProof.YangMillsSUNFlow` shows that while global $`SU(N)` colour rotations commute unconditionally with the dynamics, an abelian local Gauss shift commutes at $`g = 0` (`ymMomCont_abelian_local_gauss_comm`) but fails to commute for every $`N \ge 2` at $`g \neq 0` (`suNMomCont_local_shift_not_comm`).
:::

```
#check @BookProof.Phi4.no_translation_invariant_nonzero_vector
#check @BookProof.Phi4.pure_projector_not_translation_invariant
#check @BookProof.Phi4.const_k_not_square_integrable
#check @BookProof.Phi4.translationMix_exp_eq_of_comm
#check @BookProof.Phi4.translationMix_return_amplitude_eq
#check @BookProof.YangMillsExistenceUniqueness.ymMomContTranslationU_comm_innerStoneFlow
#check @BookProof.YangMillsExistenceUniqueness.ymMomContOuterTranslationU_comm_outerStoneFlow
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_no_translation_invariant_nonzero_vector
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_pure_projector_not_translation_invariant
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_const_k_not_square_integrable
#check @BookProof.YangMillsExistenceUniqueness.ymTranslationMix_return_amplitude_eq
#check @BookProof.YangMillsExistenceUniqueness.ymOuterTranslationMix_return_amplitude_eq
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_k0_bounded_continuous_observable_limit
#check @BookProof.YangMillsSUNFlow.ymMomCont_abelian_local_gauss_comm
#check @BookProof.YangMillsSUNFlow.suNMomCont_local_shift_not_comm
```

# Honest Boundaries and Summary

:::paragraph
Comprehensive fixing retains every orbit; an incomplete comprehensive fixing
keeps redundant representatives while identifying physical observables through
their orbit values. Together with the $`\ell^2(\mathbb{Z})` shift counterexample,
the continuous-$`L^2(\mathbb{R}^4)` momentum-constraint obstructions and translation
mixtures, the $`L^2(\mathbb{R}^2 \times \mathbb{Z}_2)` gauge-mechanics model, the local
velocity-constraint null-measure theorem, BRST nilpotency and reduced transfer,
the homotopy/metric obstructions, dissipative energy decay, and Casimir/Haar
averaging, this establishes the full algebraic and measure-theoretic vocabulary
of gauge redundancy in `BookProof`.
:::

:::paragraph
What remains outside this vocabulary layer is model-specific construction:
a literal continuous position-diagonal density operator $`\int |x\rangle\langle x| p(x)\,dx`
is not trace-class on $`L^2(\mathbb{R}^3)`, and in relativistic gauge theories producing
an explicit measurable orbit selector, positive physical BRST Krein metric, or
non-abelian graph-norm `HamControlsChargeOnCore` regularity beyond global colour
rotations remains open (and `HamControlsChargeOnCore` is itself refuted on the
`99`-coordinate jet core by `not_hamControlsChargeOnCore`); the boundary is
catalogued in {ref "proof-plans"}[the proof-plans appendix].
:::
