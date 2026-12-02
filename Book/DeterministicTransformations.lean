import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Symmetries, Determinism, and Complementarity" =>
%%%
tag := "deterministic-transformations"
%%%

# Orientation and Status

:::paragraph
The load-bearing chapter of Part III: every chapter that follows it is an
application of its central theorem — *time-translation is a stochastic process if
and only if it is deterministic*. It sits between the probability toolkit of
Part I ({ref "dutch-book"}[the coherence target] and
{ref "total-variance"}[total variance]) and Part II ({ref "probability-clock"}[the
probability clock] and {ref "conditional-unitary"}[unitary inference]), and the
laboratory chapters that follow; no field theory is needed yet.
:::

:::paragraph
The route: three metaphysical views of time and the dice-shaking analogy
(motivation), symmetries as unitary representations (canonical transformations and
the one-parameter group law), how symmetry transformations act on events,
deterministic versus non-deterministic transformations (with a concrete $`2\times 2`
worked example of Pauli-$`X` versus Hadamard), complementarity as randomness, why
quantum mechanics generalizes statistical mechanics rather than probability, the
stochastic-process theorem itself, and conservative transformations.
:::

:::paragraph
The verified formalization lives in `BookProof/Conservative/ChapterConservative.lean`,
`BookProof/Conservative/ChapterSymmetryRep.lean`,
`BookProof/Reconstruction/ChapterDeterministic.lean`,
`BookProof/Reconstruction/ChapterReconstruct.lean`,
`BookProof/Reconstruction/ChapterTimeTranslation.lean`, and
`BookProof/ChapterConservativeDiagonal.lean`. The finite-dimensional group,
commutation, and trace-difference equivalences are all formally proved; the
metaphysical framing of time and the continuous-spectrum conservative remark
beyond finite dimension remain explanatory context.
:::

# Three Views of Time and the Dice Analogy

:::paragraph
Why does time behave so differently in quantum mechanics and in classical
mechanics? Before introducing operators, the source manuscript frames the question
through three classical conceptions of time — *presentism*, *eternalism*, and
*possibilism* — and an everyday experiment with a die.
:::

:::paragraph
Under *possibilism*, the past is fixed (eternalism) while the future is open
(presentism). Because past and future are treated asymmetrically, possibilism is
immediately incompatible with time-translation symmetry. The two symmetric
conceptions correspond directly to the two classical formalisms of physics:
:::

: Presentism (Hamiltonian view)

  Only the present exists. The state of a system is a point in phase space,
  defined without reference to time; time is merely an external parameter
  indexing which physical transformation we apply to that present state.

: Eternalism (Lagrangian view)

  The state of a system is a trajectory — a function of time defined across all
  instants at once. When time-evolution is deterministic, the eternalist
  trajectory coincides with the orbit traced by the Hamiltonian flow, so
  presentism and eternalism are experimentally indistinguishable.

:::paragraph
When time-evolution is *non-deterministic*, however, eternalism runs into trouble:
there need not exist a single joint stochastic process — a collection of random
events indexed by every intermediate instant of time — glued together by
conditional probabilities. Presentism has no such difficulty, because we apply
only *one* non-deterministic transformation, chosen from a family indexed by the
parameter $`t`.
:::

:::paragraph
A simple dice experiment separates the two notions completely. Every random
experiment consists of a *preparation* followed by a *measurement*: shake a die in
your hand and toss it onto a table until it stops (preparation), then read the
face on top (measurement). Compare two procedures:
:::

 * *(a) Repeated throws (a stochastic process):* throw the die $`10` times, once
   per minute for $`10` minutes. Here time selects *which* of the identically
   prepared random experiments was performed at that minute, giving a genuine
   time-indexed family of random events.
 * *(b) Time-dependent preparation (one transformation):* shake the die in your
   hand for $`T` minutes ($`0 \le T \le 10`) and throw it *once*. Here the
   preparation itself is a function of the parameter $`T`, yet there is only a
   single random experiment — not a stochastic process in time.

:::paragraph
Quantum time-evolution behaves like procedure (b), not procedure (a), whenever
the evolution is non-deterministic. Only in the deterministic case do (a) and (b)
collapse onto the same trajectory picture.
:::

# Symmetries Are Unitary Representations

:::paragraph
As {ref "conditional-unitary"}[unitary inference] showed, any conditional
probability measure depending on a one-dimensional parameter — which we may call
time — can be parametrized by a unitary time-evolution. The source manuscript
observes that whenever a subset of canonical transformations forms a group, that
subset is automatically a linear unitary representation of a symmetry group:
:::

:::paragraph
When a subset of canonical transformations forms a group, such a subset is a
linear unitary representation of that group, which is then called the symmetry
group, and its elements are called symmetry transformations.
:::

:::paragraph
Here we make this statement concrete for the cleanest one-parameter group: time
translations generated by a self-adjoint Hamiltonian $`H`. We verify that
$`U(t) = e^{iHt}` is a group homomorphism from the additive real line
$`(\mathbb{R}, +)` into the unitary group — a unitary representation of the
symmetry group $`\mathbb{R}`.
:::

# Canonical Transformations Are Unitary

:::paragraph
For a finite-dimensional Hermitian matrix $`H`, the time-evolution operator is the
matrix exponential $`U(t) = e^{iHt}`:
:::

```
#check @BookProof.ChapterConservative.timeEvo
```

:::paragraph
Because $`H` is self-adjoint ($`H^\dagger = H`), the exponent $`iHt` is
skew-Hermitian, so $`U(t)^\dagger U(t) = \mathbf{1}` and $`U(t)` lives in the
unitary group:
:::

```
#check @BookProof.ChapterConservative.timeEvo_unitary
#check @BookProof.ChapterConservative.timeEvo_mem_unitaryGroup
```

:::paragraph
The measure-preserving (conservative) consequence — that conjugating a density
operator by $`U(t)` preserves its trace, so total probability is conserved — is
recorded in the conservative-transformations section below. First we package the
group structure.
:::

# The One-Parameter Group Law

:::paragraph
The family $`U(t) = e^{iHt}` realizes an action of $`(\mathbb{R}, +)`. It sends
$`0` to the identity, turns addition of times into operator multiplication, and
gives every element an explicit inverse via time reversal:
:::

$$`U(0) = \mathbf{1}, \qquad U(s)\,U(t) = U(s+t), \qquad U(t)\,U(-t) = \mathbf{1}.`

```
#check @BookProof.ChapterSymmetryRep.timeEvoU_one
#check @BookProof.ChapterSymmetryRep.timeEvoU_mul
#check @BookProof.ChapterConservative.timeEvo_inv
```

:::paragraph
Notice the contrast with Markov processes. A Markov process forms only a
*semigroup*: generic Markov transitions lack inverses, so infinitesimal analysis
requires convex geometry rather than pure linear algebra. A unitary
time-evolution forms a *group*, allowing Lie theory to reduce global dynamics to
the linear algebra of its infinitesimal generator $`H`. In this sense quantum
processes are not an exotic departure from classical probability; they are simply
more general than Markov semigroups, and algebraically cleaner at the
infinitesimal level.
:::

# A Symmetry Group Is a Unitary Representation

:::paragraph
Bundling each matrix $`U(t)` with its unitarity proof defines a curve into the
unitary group:
:::

```
#check @BookProof.ChapterSymmetryRep.timeEvoU
```

:::paragraph
Packaging the identity and multiplication laws yields a monoid homomorphism from
$`(\mathbb{R}, +)` (viewed multiplicatively) into the unitary group — literally a
one-parameter unitary representation of the symmetry group $`\mathbb{R}`:
:::

```
#check @BookProof.ChapterSymmetryRep.timeEvoRep
#check @BookProof.ChapterSymmetryRep.timeEvoRep_apply
```

:::paragraph
Symmetry, in this programme, is not an extra physical postulate layered onto
quantum mechanics: it is the structural statement that canonical transformations
preserving a conditional probability family form a group, and that any such group
acts by unitaries. The spin-dependent representations separating bosons from
fermions ({ref "spin-statistics"}[the spin–statistics dichotomy]) are further
instances of the same principle.
:::

# Symmetry Transformations Act on Events

:::paragraph
Although a symmetry acts on the wave-function by a unitary matrix $`U`, its
observable content lies in how it acts on *events*. In the measurement basis on
$`\mathrm{Fin}\,n`, the commutative algebra $`L^\infty(X,\mu)` of classical events
consists of the *diagonal* matrices, and a single outcome $`a` is the rank-one
projection $`P_a = |e_a\rangle\langle e_a|`. Under a unitary change of frame $`U`,
an event projection $`P_A = \sum_{a \in A} P_a` transforms by conjugation:
:::

$$`P_A \;\longmapsto\; U^\dagger P_A\, U, \qquad \text{or equivalently on the measurement operator } M_B = U P_B\, U^\dagger.`

:::paragraph
The two directions of conjugation are exact duals of one another. Because $`U` is
unitary, $`U^\dagger P_A U` commutes with $`P_B` if and only if $`P_A` commutes
with $`U P_B U^\dagger` (conjugate both operators by $`U`). In matrix entries,
the transformed single-outcome measurement operator $`M_b = U P_b U^\dagger` has
entries
:::

$$`(U P_b U^\dagger)_{ij} = U_{ib}\,\overline{U_{jb}},`

:::paragraph
while $`(U^\dagger P_a U)_{ij} = \overline{U_{ai}}\,U_{aj}`. Both express the same
structural question that drives the rest of the chapter: *when does the
transformed event algebra stay inside the diagonal algebra?*
:::

# Deterministic Transformations

:::paragraph
A unitary transformation $`U` is *deterministic* when it maps every diagonal
element of the event algebra to another diagonal element — equivalently, when its
induced conditional kernel is a point-to-point map (a permutation up to phases)
rather than a genuinely random mixing kernel. In the finite basis, this says that
every column of $`U` has at most one nonzero entry:
:::

$$`\overline{U_{m b}}\, U_{l b} = 0 \qquad \text{for all } b \text{ and all } l \neq m.`

:::paragraph
The manuscript's characterization is a clean commutation criterion:
:::

:::paragraph
A unitary automorphism $`U` is deterministic *if and only if* $`P_A` and
$`U P_B U^\dagger` commute for all events $`A, B`.
:::

:::paragraph
Proof sketch: Since $`M_b = U P_b U^\dagger` has entries
$`U_{ib}\overline{U_{jb}}`, the commutator $`[P_a, M_b]` vanishes for every $`a`
precisely when every off-diagonal entry $`(l,m)` ($`l \neq m`) of $`M_b` is zero
— i.e. $`U_{lb}\overline{U_{mb}} = 0` — which says column $`b` of $`U` has at
most one nonzero entry. Summing over $`a \in A` and $`b \in B` promotes the
criterion from single outcomes to arbitrary subsets $`A, B \subseteq \mathrm{Fin}\,n`.
:::

```
#check @BookProof.ChapterDeterministic.commute_proj_measOp_iff_isDeterministic
#check @BookProof.ChapterDeterministic.commute_projSet_measOpSet_iff_isDeterministic
```

:::paragraph
The same condition appears directly in the language of the off-diagonal Born
sum in `BookProof.ChapterReconstruct`:
:::

```
#check @BookProof.ChapterReconstruct.offDiag_eq_zero_iff_isDeterministic
```

:::paragraph
Reading it: the off-diagonal Born sum vanishes for every state $`\Psi` and every
column $`a` if and only if $`U` is deterministic. Non-vanishing off-diagonal
products $`\overline{U_{ma}}\,U_{la}` are precisely the cross terms that a
deterministic change of variables forbids.
:::

# Complementarity Is Randomness

:::paragraph
Here is the conceptual payoff. Consider two complementary observables, such as
position and momentum. Their projections $`P_X` and $`U P_p U^\dagger` are
diagonal in different bases related by a Fourier transform $`U`, so they do not
commute. By the criterion above, the symmetry $`U` connecting the two observables
is *non-deterministic*.
:::

:::paragraph
Thus *complementarity* is not a breakdown of logic or probability; it is simply
the non-commutativity created when the symmetry relating two observables is
random rather than deterministic. Classical probability handles non-commuting
observables effortlessly as soon as one tracks the physical transformation and
the collapse ({ref "collapse-kolmogorov"}[the collapse chapter] develops this in
detail).
:::

# Quantum Mechanics Generalizes Statistical Mechanics, Not Probability

:::paragraph
Deterministic transformations form the special case where the symmetry acts as a
bijective change of variables on the sample space. Classical statistical mechanics
lives entirely inside that special case: its symmetries preserve deterministic
ensembles. Quantum mechanics generalizes classical statistical mechanics by
allowing symmetry transformations — and in particular time-evolution — to be
*non-deterministic*.
:::

:::paragraph
This pins down the exact relationship between the theories: quantum mechanics is a
generalization of *classical statistical mechanics*, not of *probability theory*.
Any probability distribution can be parametrized by a wave-function; what quantum
mechanics adds is the freedom for symmetries to act non-deterministically on the
distribution.
:::

# Time-Translation Is a Stochastic Process If and Only If It Is Deterministic

:::paragraph
A *stochastic process* indexed by time requires a consistent probability
distribution at every instant, linked by conditional probabilities. Does quantum
time-evolution define such a process? The chapter's headline theorem answers no,
except in the deterministic case:
:::

:::paragraph
There is a group action of a symmetry group on the probability distribution *if
and only if* the symmetry transforms deterministic distributions into
deterministic distributions. In particular, *time-translation in quantum mechanics
is a stochastic process if and only if it is deterministic.*
:::

:::paragraph
To see why, start with a pure state $`\rho_g = |\Psi\rangle\langle\Psi|`. If
applying $`U_h` acted directly on the collapsed probability distribution
$`\mathrm{diag}(\rho_g)`, the probability of outcome $`a` would be
$`\mathrm{tr}\bigl(\mathrm{diag}(\rho_g)\, U_h P_a U_h^\dagger\bigr)`. Yet by
unitary evolution of the wave-function, the actual Born probability is
$`\mathrm{tr}\bigl(\rho_g\, U_h P_a U_h^\dagger\bigr)`. The symmetry descends to
an action on distributions exactly when these two traces agree for every pure
state $`\rho_g` and every outcome $`a`.
:::

:::paragraph
Expanding both traces shows that their difference is precisely the off-diagonal
Born sum:
:::

$$`\mathrm{tr}\bigl(\rho\, U P_a U^\dagger\bigr) - \mathrm{tr}\bigl(\mathrm{diag}(\rho)\, U P_a U^\dagger\bigr) = \sum_{k \neq b} \overline{U_{ka}}\,\Psi_k\,\overline{\Psi_b}\,U_{ba}.`

:::paragraph
Proof sketch: If $`U` is deterministic, every cross-product
$`\overline{U_{ka}}\,U_{ba}` with $`k \neq b` vanishes, so the difference is zero
for every $`\Psi`. Conversely, if $`U` is non-deterministic, some column $`a` has
two nonzero entries $`U_{ma}, U_{la}` ($`l \neq m`); testing the family
$`\Psi = \delta_m + z\,\delta_l` (with $`z = 1` and $`z = i` to polarize both
real and imaginary parts, then normalizing to a unit vector) forces
$`\overline{U_{ma}}\,U_{la} = 0`, a contradiction.
:::

```
#check @BookProof.ChapterTimeTranslation.trace_rho_measOp
#check @BookProof.ChapterTimeTranslation.trace_diagPart_measOp
#check @BookProof.ChapterTimeTranslation.trace_diff
#check @BookProof.ChapterTimeTranslation.trace_eq_iff_isDeterministic
#check @BookProof.ChapterTimeTranslation.trace_eq_iff_isDeterministic_pure
```

:::paragraph
A concrete $`2\times 2` worked example makes the mechanism unmistakable. Take the
balanced superposition $`\Psi = \frac{1}{\sqrt 2}\begin{pmatrix} 1 \\ 1 \end{pmatrix}`,
so
:::

$$`\rho = |\Psi\rangle\langle\Psi| = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}, \qquad \mathrm{diag}(\rho) = \frac{1}{2}\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},`

:::paragraph
and test outcome $`a = 0` ($`P_0 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}`).
Compare the deterministic Pauli-$`X` flip against the non-deterministic Hadamard
matrix $`H`:
:::

 * *Deterministic (Pauli-$`X`):* Let $`X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}`.
   Each column has a single nonzero entry. Then
   $`M_0 = X P_0 X^\dagger = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} = P_1`,
   which is diagonal and commutes with $`P_0, P_1`. Both traces equal $`\tfrac12`:
   $$`\mathrm{tr}(\rho M_0) = \tfrac12, \qquad \mathrm{tr}(\mathrm{diag}(\rho) M_0) = \tfrac12, \qquad \text{trace difference} = 0.`
 * *Non-deterministic (Hadamard $`H`):* Let
   $`H = \frac{1}{\sqrt 2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}`.
   Column $`0` has two nonzero entries, so $`H` is non-deterministic. Then
   $`M_0 = H P_0 H^\dagger = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}`,
   which does not commute with $`P_0`. Computing both traces directly gives
   $$`\mathrm{tr}(\rho M_0) = \mathrm{tr}\!\left(\frac{1}{4}\begin{pmatrix} 2 & 2 \\ 2 & 2 \end{pmatrix}\right) = 1, \qquad \mathrm{tr}(\mathrm{diag}(\rho) M_0) = \mathrm{tr}\!\left(\frac{1}{4}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}\right) = \frac{1}{2},`
   so the trace difference is $`1 - \tfrac12 = \tfrac12 \neq 0`, matching the
   off-diagonal sum $`\overline{H_{00}}\Psi_0\overline{\Psi_1}H_{10} + \overline{H_{10}}\Psi_1\overline{\Psi_0}H_{00} = \tfrac14 + \tfrac14 = \tfrac12`.

:::paragraph
Whenever time-evolution is non-deterministic, no intermediate probability
distribution exists across time slices — the symmetry does not descend to
distributions, and no stochastic process is defined. This single obstruction
drives the three applications that close Part III:
:::

 * *The double-slit experiment:* composing two non-deterministic steps differs
   from a sequential stochastic process, producing interference
   ({ref "double-slit"}[the double-slit chapter]).
 * *Bell inequalities:* the Bell assumptions implicitly treat time-evolution as a
   stochastic process, which holds only in the deterministic case
   ({ref "bell-inequalities"}[the Bell chapter]).
 * *EPR:* between separation and measurement there is no intermediate
   probability distribution for the state ({ref "epr-complete"}[the EPR chapter]).

# Conservative Transformations

:::paragraph
A canonical transformation is *conservative* when it preserves the measure
$`\mu` of the event algebra $`L^\infty(X,\mu)`. In finite dimension, conjugating
any density operator by $`U(t) = e^{iHt}` preserves its trace:
:::

```
#check @BookProof.ChapterConservative.timeEvo_unitary
#check @BookProof.ChapterConservative.timeEvo_add
#check @BookProof.ChapterConservative.timeEvo_conj_trace
```

:::paragraph
When is a conservative generator $`H` *deterministic*? The source manuscript
expresses the conservative condition by the vanishing double commutator
$`[[H, P_A], P_B] = 0` for all events $`A, B`. In finite dimension, testing
singletons $`A = \{k\}` and $`B = \{l\}` shows that $`[[H, P_A], P_B] = 0` for
all events if and only if $`H` commutes with every event projection, which holds
if and only if $`H` is *diagonal* in the measurement basis:
:::

```
#check @BookProof.ConservativeDiagonal.commutes_all_events_iff_isDiag
#check @BookProof.ConservativeDiagonal.conservative_iff_isDiag
```

:::paragraph
In finite dimension, therefore, a conservative evolution $`e^{iHt}` is
deterministic precisely when $`H` is diagonal — merely re-phasing outcomes
without mixing them. Once $`H` acquires off-diagonal entries, the evolution
becomes non-deterministic and leaves classical statistical mechanics behind. (In
infinite dimensions with a continuous spectrum, differential momentum operators
can satisfy $`[[H, P_A], P_B] = 0` without being diagonal because $`[H, P_A]`
localizes to the boundary of $`A`; that continuous-spectrum mechanism has no
finite-dimensional analogue and lies outside the finite matrix theorems above.)
:::

# Summary

 * Three views of time: possibilism breaks time-translation symmetry, eternalism
   (trajectories) coincides with presentism (Hamiltonian states) only when
   evolution is deterministic; non-deterministic quantum evolution acts like
   shaking a die for a parameter time $`T` before a single throw, not a
   time-indexed sequence of throws.
 * A symmetry group of canonical transformations is a unitary representation; the
   time-translation group $`U(t) = e^{iHt}` satisfies $`U(s)U(t) = U(s+t)` and
   $`U(t)^{-1} = U(-t)`.
 * A unitary $`U` is *deterministic* iff $`U^\dagger P_A U` stays diagonal for
   all events $`A`, iff $`P_A` and $`U P_B U^\dagger` commute for all events
   $`A, B`, iff every column of $`U` has at most one nonzero entry.
 * *Complementarity* is the non-commutativity produced when the symmetry relating
   two observables is non-deterministic.
 * Time-translation is a *stochastic process* iff it is deterministic: the
   collapsed and uncollapsed traces differ by the off-diagonal Born sum, which
   vanishes for Pauli-$`X` and equals $`\tfrac12 \neq 0` for Hadamard $`H`.
 * In finite dimension, a conservative generator $`H` satisfies
   $`[[H, P_A], P_B] = 0` iff $`H` is diagonal.
 * Quantum mechanics is classical statistical mechanics extended by
   non-deterministic symmetry transformations — a generalization of statistical
   mechanics, not of probability theory.
