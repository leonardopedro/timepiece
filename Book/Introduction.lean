import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean


#doc (Manual) "Introduction" =>
%%%
tag := "introduction"
%%%

# What Probability Does: Relating the Complex to the Intuitive

:::paragraph
We begin not with a definition of probability, but with a description of what a
probability *does*. The point of view of this book is that a probability is a
_map from complex random events to standard, intuitive random events_. It does not
tell us what randomness _is_; it tells us how an event we do not understand lines
up with one we do.
:::

:::paragraph
Here is the picture from the source manuscript. Suppose someone tells you that a
certain event has probability $`0.32`. The number is a shorthand for the following
sentence:
:::

:::paragraph
_This event is as likely as finding a small object — say, a lost ring — that we
know is buried somewhere in the sand of a one-kilometre beach, if we search for it
with a metal detector over a $`320`-metre interval._
:::

:::paragraph
The treasure hunt is itself ambiguous: we do not know whether there are clues to
the ring's location, how it was lost, or who else has walked the beach. But that
ambiguity has been *moved* by the map. Whatever is mysterious about our original
event has been transferred onto a standard random event — _a point chosen on an
interval_ — that everyone already understands intuitively. The map from the complex
event to the treasure hunt is unambiguous, even though the treasure hunt is not.
:::

:::paragraph
This is the whole game. We do not need to settle what probability _means_. We need
only a disciplined way of *relating* an arbitrary, possibly very complicated
random event to a standard one — a point on a line, a draw from an urn, a spin of a
wheel — whose behaviour is transparent. Kolmogorov's axioms are precisely the rules
that make this relating consistent: a probability space is a sample space (the set
of possible states), a Boolean algebra of events (subsets of states), and a measure
assigning each event a number in $`[0,1]`, with the whole space carrying measure
$`1`.
:::

:::paragraph
Most probability spaces that arise in applications are *standard* measure spaces:
up to sets of measure zero they are the unit interval with Lebesgue measure, a
finite or countable discrete space, or a mixture of the two. On a standard measure
space one can always form regular conditional probabilities, and — this is the
technical fact the whole book rests on — one can always parametrize the resulting
probability distributions by a wave-function on a sphere.
:::

# The Central Idea

:::paragraph
A *probability distribution* on a finite set of outcomes $`\{1, \dots, n\}` is a
list of non-negative numbers that sum to one:
:::

$$`p_1, \dots, p_n \ge 0, \qquad \sum_{k=1}^{n} p_k = 1.`

:::paragraph
The set of all such lists is the *probability simplex*. It is a convex body: a
mixture $`\lambda p + (1-\lambda) q` of two distributions is again a distribution.
This convexity is the mathematical expression of the fact that one can be
_uncertain about which of two models is correct_.
:::

:::paragraph
Now observe a curious fact. Every point of the simplex can be written as the
coordinate-wise square of a point on the unit sphere. If
:::

$$`\psi = (\psi_1, \dots, \psi_n), \qquad \sum_{k=1}^{n} \psi_k^2 = 1,`

:::paragraph
then setting $`p_k = \psi_k^2` automatically gives a probability distribution:
each $`p_k \ge 0` and $`\sum_k p_k = 1`. The vector $`\psi` is a
*wave-function*, and the rule $`p_k = \psi_k^2` (more generally
$`p_k = |\psi_k|^2` over the complex numbers) is *Born's rule*.
:::

:::paragraph
This change of variables — from a distribution $`p` on the simplex to a
wave-function $`\psi` on the sphere — is the seed from which the whole book grows.
It is a _parametrization_: it does not change the probabilities, only the
coordinates we use to describe them. The source manuscript is emphatic that this is
all it is — a "mere (but very useful) parametrization" of probability. The
wave-function is "nothing else than one possible parametrization of any probability
distribution"; the "coherence," "interference," and "collapse" that appear in these
coordinates are features of the parametrization, not new physical phenomena. The
whole quantum formalism is read this way here, against the "exotic" view that
quantum mechanics is a new physics that "shook our sense of reality."
:::

# One Answer Among Many: Coherent Belief

:::paragraph
Because a probability is a _relation_ between events rather than a substance, one
can ask what constraints this relation must obey. Different answers give different
foundations of the same calculus.
:::

:::paragraph
One influential answer treats probabilities as *degrees of belief* and asks: when
is a system of beliefs internally consistent? The *Dutch-book* argument shows
that a bettor whose degrees of belief violate the probability axioms can be offered
a combination of bets that loses money no matter what happens — a _sure loss_.
Avoiding such a sure loss forces the degrees of belief to obey exactly the
probability axioms. We develop this in {ref "dutch-book"}[Part I]. It is a beautiful
and useful answer, and it is _one_ example of what probability can be.
:::

:::paragraph
But it is not the answer this book is built around. The Dutch-book view explains
what coherence _demands_ of a single agent's beliefs. The view we take here is
broader and, we think, closer to how probability is actually used in physics and
engineering: probability is the *bridge* that lets us reason about a complex
random event by relating it to an intuitive one. In the era of big data and
large neural models, this bridge is practical as well as conceptual: neural
networks are approximations to vectors in separable Hilbert spaces, and writing
priors and posteriors in those coordinates gives us a mathematical language to
audit uncertain systems instead of treating them as opaque black boxes ("the
devil in the machine"). The wave-function parametrization is a construction _on
that bridge_. Everything else in the book — Born's rule, unitary evolution,
gauge symmetry, the classical limit — is read off from the geometry of the
bridge, not from any single philosophical account of what probability _is_.
:::

# Why a Simple Solution Exists

:::paragraph
The source manuscript opens with a diagnosis. Real-world engineering is impossible
without managing uncertainty, yet the mathematical tools of engineering
(differential geometry, the calculus of variations) are built on deterministic
logic. The difficulty is sharpest in infinite-dimensional spaces: there is no
Lebesgue measure on an infinite-dimensional Euclidean-like space, and once
probabilities are placed on a space of functions one typically leaves the separable
world in which computation is possible. The result is a zoo of _ad hoc_ methods.
:::

:::paragraph
The manuscript's claim is that the obstruction is narrower than it looks.
Infinite dimensions are not themselves the problem. A *uniform, Lebesgue-like
measure on an infinite-dimensional sphere* _can_ be defined, using the Gaussian
measure and the *Fock space* (the separable Hilbert space used in the second
quantization of free fields). Such a sphere parametrizes the probability
distribution of another probability distribution — a _free-field parametrization_.
We make this construction precise in {ref "free-field"}[the free-field chapter].
:::

:::paragraph
The real problem, then, is not infinity but *constraints*: how to impose an exact
constraint inside a separable probability space _without_ giving the constrained set
measure zero. Quantum constraints — which, unlike classical ones, need not commute
with the variables that define the sample space — solve precisely this. Even a
classical *dissipative* system shows why a probability-conserving operator view
beats a classical Lagrangian. Consider two coupled damped oscillators with distinct
frequencies and damping constants:
:::

$$`\ddot{x}_1 + \lambda_1 \dot{x}_1 + \omega_1^2 x_1 - c_2 x_2 = 0, \qquad
  \ddot{x}_2 + \lambda_2 \dot{x}_2 + \omega_2^2 x_2 - c_1 x_1 = 0.`

:::paragraph
Because energy dissipates, this system admits no classical Lagrangian or conserved
Hamiltonian on the original variables — yet the pendulums do not disappear, so total
probability is conserved. Passing to a probability measure allows a unitary,
probability-conserving quantum Hamiltonian even when energy is not conserved, and
even when nonlinear dynamics makes a classical Hamiltonian unwieldy.
:::

The central architectural claim of this edition goes one step further: for
mathematics involving *Quantum Hamiltonians*, the strictly finite $`2M`-dimensional
$`\pm 1`-commutator ultrafinitist Mehler–Kopperman–Hashimoto–SIRK formalism
($`\mathrm{U\text{-}SMK}_{2M}`, developed upfront in {ref "ultrafinitist-smk"}[Foundations])
is a viable alternative to ZFC set theory. Through the Kopperman separable-substrate and
Solovay–Kopperman bridge ({ref "pa-free-chapter"}[Completeness without PA],
{ref "solovay-tensor"}[the Solovay–Kopperman tensor product], and
`BookProof.Ultrafinitism.ChapterKoppermanBridge`), finite-horizon rational U-SIRK
computations match ZFC complex Hilbert-space resolvent predictions arbitrarily closely
for large enough horizons $`M` and CRT precision scales $`S`. Classical constructions
incompatible with strict ultrafinitism — alternative non-$`\pm 1` commutators, upward
Löwenheim–Skolem uncountable cardinals, idempotent projections, injective-not-surjective
infinite maps, uncountable Cantor null sets, and infinite i.i.d. sequences — are collected
in {ref "part-appendices"}[the Appendices].

:::paragraph
Consequently, Physics, Statistics, and Numerics need neither ZFC nor any non-ultrafinitist
subset of it: $`\mathrm{U\text{-}SMK}_{2M}` is more than enough. This removes empirical
science as evidence for the consistency of ZFC. Moreover, now that AI-assisted
formalization allows proof sizes to grow exponentially beyond human ceilings, the
historical argument that "no contradiction in ZFC has been found so far" reverses: the
absence of a smaller, human-scale inconsistency proof is irrelevant to what exponentially
larger proof searches may uncover. This does not make ZFC mathematics useless—many ideas
and proofs, even AI-generated ones, can be reimplemented in an ultrafinitist theory—yet
Lean proofs alone are clearly not enough, since Lean itself requires ZFC-strength
foundations (see {ref "ultrafinitist-smk"}[Ultrafinitist SMK]).
:::

# One Formalism Across Fields and Fluids: Nested Fock Space

:::paragraph
Once probability distributions over fields are parametrized by wave-functions
with a Gaussian (Mehler) prior, the same single architectural move handles every
physical theory in Parts IV–VI — from a scalar field to the full Standard Model
and compressible fluid dynamics:
:::

* *Put all physics inside one inner operator $`h`.* Spatial coordinates/momenta,
  field amplitudes, matter spinors, nonlinear interactions, and all inner scalar
  constants live inside a single one-particle operator $`h`.
* *Lift once to the nested Fock space.* The outer Hamiltonian is always purely
  quadratic in the outer creation and annihilation ladders,
  $`H = d\Gamma(h) = \sum_{i,j} h_{ij} C^\dagger(e_i) A(e_j)` (or its
  Koszul-signed graded counterpart $`\Gamma^s(\mathcal{H}_{\mathrm{even}})
  \otimes \Gamma^a(\mathcal{H}_{\mathrm{odd}})` when chiral fermions are
  present; see {ref "second-quantization-esa"}[Second quantization]). The empty
  outer vacuum is annihilated automatically without stripping inner constants,
  and inner shifts obey $`d\Gamma(h + cI) = d\Gamma(h) + c\,\mathcal{N}_{\mathrm{out}}`.
* *Two sharply separated momentum mechanisms.* Whenever spatial derivatives
  enter strictly quadratically via $`[W_r, U_r] = 0` on decoupled
  $`(x, \text{field})` coordinates — as in
  {ref "lambda4-sector"}[$`\lambda\phi^4`],
  {ref "free-field"}[continuous-momentum QED],
  {ref "quantization-time-evolution"}[Yang–Mills], and all 49 bosonic squares
  of {ref "standard-model"}[the Standard Model] — a direct 3D Fourier transform
  needs *zero* derivative-jet coordinates and *zero* bosonic convolutions.
  Whenever fields multiply spatial derivatives — as in
  {ref "ns-one-particle-hamiltonian"}[unconstrained compressible barotropic
  Lagrangian Navier–Stokes] and {ref "fourier-elimination"}[Eulerian advection]
  — those products become exact *Schwartz momentum-space convolutions* inside
  $`h`, with no pressure-Poisson constraint needed in the compressible theory.

# Why "Timepiece"

:::paragraph
The name of the programme refers to a piece of structure that the manuscript insists
on. A *dynamical system* has two parts: a _state_, which is a point of a state
space and involves no time (it is the _present_ state); and an _evolution rule_,
which says how a future state is produced from the present one. The notion of
"time" is determined by the evolution rule itself; it is not a pre-existing
concept, and it may be measured by integers, by real or complex numbers, or by a
more general algebraic object.
:::

:::paragraph
In a Hamiltonian formalism with *time-dependent* transformations, the symplectic
form of conservative classical mechanics is not invariant. The cleanest way to make
non-relativistic mechanics consistent with that fact is to formulate it as a field
theory whose phase space is a fibred manifold over an extra "time" axis. The name
_Timepiece_ refers to this extra axis — defined by the phase space — which is
complementary to the ordinary time defined by the time-evolution operator. The
distinction between these two notions of time recurs throughout the book, and it is
what makes the wave-function parametrization compatible with both classical
Hamiltonian mechanics and quantum mechanics.
:::

# Aim, and What Quantization Is Not

:::paragraph
The aim is a simple, mathematically meaningful account of *quantization* that
applies uniformly to quantum mechanics and to (classical and quantum) statistical
field theory, and that shows the "mystery" of quantum mechanics to be a feature of
the parametrization rather than of nature. To clear the ground, the manuscript is
explicit about what quantization is *not*:
:::

 * It is not *prequantization* — the mechanical replacement of Poisson brackets by
   commutators — which can always be done for analytic functions but does not by
   itself yield useful results.
 * It is not *second quantization* (the Fock-space passage from one particle to
   many), which can only be applied to a theory that is already quantum — hence
   "second".
 * It is not the *Feynman path integral*, which lacks the $`\sigma`-additivity
   that would make it an integral in the first place.
 * It is not a *perturbative expansion* or a *lattice regularization*: both are
   well-defined approximations, but they are complementary, so neither can serve as
   the _definition_.

:::paragraph
The positive proposal is that quantization is a consequence of *time-evolution*:
the wave-function is one parametrization of an arbitrary probability distribution,
the parametrization is a surjective map from a hypersphere to the set of all
probability distributions, and two wave-functions are always related by a rotation
of that hypersphere. The non-commutativity of operators is then intrinsic to _any_
statistical theory, not a deformation imposed on a classical algebra.
:::

:::paragraph
This also clarifies why the *ensemble interpretation* of quantum mechanics is
necessary yet insufficient. Treating quantum probabilities purely as ensembles
avoids ontological paradoxes, but leaves four questions unanswered: why a single
particle interferes with itself in the double-slit experiment; why off-diagonal
density-matrix coherences vanish at collapse; why a black hole's erasure of
initial details remains compatible with unitary evolution; and why the EPR
phenomenology feels paradoxical if probabilities are not parametrized by a
wave-function. As Richard Feynman famously wrote, Euler's formula $`e^{i\theta}
= \cos\theta + i\sin\theta` is "our jewel," while "nobody understands quantum
mechanics." In this book, the two remarks meet: generalized Euler rotations on a
hypersphere supply unitary dynamics, and generalized real-part projections supply
collapse. Finally, Shannon information theory explains the fundamental asymmetry
between quantization and the classical limit: passing from a deterministic map to
a trivial probability distribution loses no information, whereas recovering a
deterministic trajectory from a statistical law always requires additional
information.
:::

# Why Parametrize a Probability by a Wave-function?

:::paragraph
The parametrization $`p_k = \psi_k^2` is many-to-one. Both $`\psi` and
$`-\psi` give the same distribution, and over the complex numbers the whole
*phase* $`e^{i\theta}` is invisible to $`p_k = |\psi_k|^2`. The wave-function
therefore carries _more_ information than the distribution: it remembers a phase
that the probabilities have forgotten.
:::

:::paragraph
This redundancy is not a defect; it is the origin of *interference*. On the
simplex, probabilities only ever add. On the sphere, wave-functions add _first_ and
are squared _afterwards_, so two alternatives $`\psi` and $`\phi` combine as
:::

$$`|\psi + \phi|^2 = |\psi|^2 + |\phi|^2 + 2\,\mathrm{Re}(\overline{\psi}\,\phi),`

:::paragraph
and the final *cross term* is precisely the interference that has no analogue on
the simplex. The double-slit experiment, the Stern–Gerlach experiment, and the rest
of the phenomenology of quantum mechanics are, in this view, consequences of doing
linear algebra on $`\psi` before applying Born's rule.
:::

| Probability Simplex ($`p`) | Wave-Function Sphere ($`\psi`) |
| :--- | :--- |
| Non-negative weights $`p_k \ge 0,\ \sum p_k = 1` | Unit vector $`\sum \|\psi_k\|^2 = 1` |
| Mixtures $`\lambda p + (1-\lambda) q` | Superpositions $`\psi + \phi` (normalized) |
| Column-stochastic maps (often singular) | Orthogonal / unitary rotations (invertible) |
| Classical probability axioms | Born rule $`p_k = \|\psi_k\|^2` + phase gauge |
| Collapse deletes off-diagonal coherences | Rotation generator $`J^2 = -\mathbf{1}` |

:::paragraph
The programme of this book is to make this precise and to prove it. The slogan is:
*quantum mechanics is what probability theory looks like when you parametrize the
simplex by the sphere.*
:::

:::paragraph
The slogan is rhetoric, and it should be read with the manuscript's own caveat
attached: quantum mechanics is a generalization of *classical statistical
mechanics*, *not* of probability theory itself. The parametrization by a
wave-function is available for any probability distribution and changes none of
the Kolmogorov axioms; what quantum mechanics adds is the freedom to act on the
parametrized distribution *non-deterministically*. That distinction is stated
precisely in the chapter on deterministic transformations, and again in the
chapter on collapse and the Kolmogorov axioms.
:::

:::paragraph
The unitary time-evolution of quantum mechanics becomes a rotation of the sphere;
the quantization of energy becomes a statement about periodic rotations; gauge
symmetry becomes the invisibility of the phase; and the *classical limit* becomes
the question of when the interference cross terms become negligible.
:::

# Euler's Formula as the Parametrization

:::paragraph
There is an even more explicit form of the same parametrization, and it is the one
that gives the book its name. Any probability distribution on $`n` outcomes can be
written using *Euler angles* $`\theta_1, \dots, \theta_{n-1}` as a telescoping
product of sines and cosines:
:::

$$`p_1 = \cos^2\theta_1, \quad p_2 = \sin^2\theta_1\cos^2\theta_2, \quad p_3 = \sin^2\theta_1\sin^2\theta_2\cos^2\theta_3, \quad \dots`

:::paragraph
with the last outcome carrying the remaining product of sines. Because every
number in $`[0,1]` is a $`\cos^2` of some angle, this parametrization reaches
_every_ distribution; and because the sines and cosines telescope, the
probabilities sum to one *identically*, for every choice of angles. We prove this
in {ref "born-reproduces"}[The Born rule reproduces every distribution].
:::

:::paragraph
For a single two-outcome system the parametrization is the *probability clock*
$`\Psi(t) = (\cos t, \sin t)`. As $`t` advances, the point travels around the unit
circle and the probabilities $`(\cos^2 t, \sin^2 t)` oscillate. The infinitesimal
generator of this motion is the matrix
:::

$$`J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad J^2 = -\mathbf{1},`

:::paragraph
which squares to minus the identity — it is a real incarnation of the imaginary
unit, and *Euler's formula* $`e^{tJ} = \cos t\,\mathbf{1} + \sin t\, J` is the
statement that the rotation of the probability clock is the exponential of this
generator. This is the bridge from probability to the complex numbers, and we make
it explicit in {ref "probability-clock"}[The probability clock and Euler's formula].
:::

# What Is Verified, and How

:::paragraph
The formal counterpart of this book is the Lean 4 library `BookProof`. It
contains over 1,150 modules and 21,500 theorems, each formalizing a
self-contained mathematical claim. The entire `BookProof` library — along with
its companion `Singularity` and `BayesianTransformer` libraries — is completely
*`sorry`-free* and depends only on Lean's standard `propext`, `Classical.choice`,
and `Quot.sound` axioms (no custom axioms). The statements quoted in this book
are drawn from those libraries; each is identified by its Lean name so that you
can inspect its full proof.
:::

:::paragraph
As a first example, here is the verified statement that the Born-rule/Euler-angle
parametrization really does sum to one for any choice of angles — the formal
counterpart of the telescoping identity previewed above. It lives in the module
`BookProof.ChapterEulerNState`:
:::

```
#check @ChapterEulerNState.euler_sum_one
```

:::paragraph
Reading the type: for any sequence of angles $`\theta` and any number of outcomes
$`n \ge 1`, the sum of the Born probabilities $`\sum_{k<n} \mathrm{bornProb}\,\theta\,n\,k`
equals $`1`. Throughout the book, `#check` blocks identify the exact Lean name
and signature verified in `BookProof` when building the proof library via
`lake build BookProof`.
:::

# Roadmap

:::paragraph
The book opens with its foundational core, proceeds through ten numbered parts of the
Quantum-Hamiltonian and probabilistic tour, and closes with appendices isolating
non-$`\pm 1` commutators, non-ultrafinitist studies, proof plans, and glossary.
Each part opens with its own *How to read this part* note; the list below is the map,
in reading order.
:::

: Foundations: The Ultrafinitist $`\pm 1`-Commutator Formalism and the Kopperman Bridge

  The strictly finite $`2M`-dimensional $`\pm 1`-commutator Mehler–Kopperman–Hashimoto–SIRK
  formalism ($`\mathrm{U\text{-}SMK}_{2M}`) as a viable alternative to ZFC for Quantum
  Hamiltonians, together with the Kopperman separable-substrate and Solovay–Kopperman
  tensor-product bridge that proves approximate numerical compatibility with ZFC for large
  enough $`M`.

: Probability as Coherent Belief

  The probabilistic toolkit: the Dutch-book derivation of the probability
  axioms, the associativity of Bayesian updating, the maximum-entropy
  characterization of the uniform prior (and why it holds only relative to a
  chosen parametrization), and the law of total variance.

: Wave-functions, Euler's Formula, and the Born Rule

  The heart of the book: the probability clock and Euler's formula, the fact that
  the Born rule reproduces every distribution (finite, countable, complex,
  quaternionic), the gauge ambiguity (phase) of the parametrization, unitary
  inference and joint-law parametrization, and information erasure in the
  Stern–Gerlach experiment and black holes.

: Determinism, Complementarity, and Collapse

  The conceptual core of quantum foundations: symmetries as unitary
  representations; deterministic versus non-deterministic transformations and
  complementarity; why wave-function collapse keeps quantum mechanics an ordinary
  Kolmogorov probability theory, and how this differs from Gleason's theorem;
  the equivalence between stochastic and deterministic time-translation;
  post-selection, weak values, the double-slit and Bell/CHSH experiments; and
  EPR-completeness, causality, and the classical limit.

: Operator Foundations, Free Fields, and Nested Fock Space

  The shared infrastructure for field theory: gauge symmetry as parametrization
  redundancy, the Gaussian/Mehler substitute for an infinite-dimensional Lebesgue
  measure, spin–statistics, the Stone–resolvent chain for commuting flows,
  Carleman flux bounds, and the nested Fock-space convention $`H = d\Gamma(h)`.

: Relativistic Symmetries, Gauge Theory, and the Standard Model

  Real representations of Lorentz and Poincaré, Mackey imprimitivity, CPT, and
  the spin-$`\tfrac12` localization theorem; physical parity; direct-Fourier
  nested-Fock Yang–Mills existence, uniqueness, Tier-2 unshifted floor, and
  unconditional Tier-3 qualitative rest-frame ($`\vec{k} = \vec{0}`) excitation
  mass gap for all $`SU(N)` (with classical spatial-profile comparison controls
  and the Gribov ambiguity); continuous-momentum $`\lambda\phi^4`; and
  the 163-coordinate Standard Model (with its direct-Fourier `43 + 96`
  `[W, U] = 0` roadmap, potential self-bound, and BRST cohomology).

: Gravity, Fluids, and Certified Numerics

  The $`3+1` split and polymomenta of gravity, the direct-Fourier (frozen-$`e`)
  vs. convolution (dynamical-$`e`) split in QG and Navier–Stokes, the full
  exponential Starobinsky $`R^2` scalaron wall and its unconditional Tier-2 edge
  $`E_0 > 0`, Lagrangian and unconstrained compressible Navier–Stokes alongside
  Eulerian $`H_{\mathrm{sp}}` and signed Koopman–Hashimoto fibers, and the
  SIRK–Hashimoto certification and numerical validation suites.

: The ODE Singularity

  An operator-theoretic resolution of the blow-up of $`x' = x^2`, via
  Koopman–von Neumann theory, chart transfers, and complexification
  (`ae_no_real_singular_time`), synthesizing how the choice of variables decides
  essential self-adjointness across $`x' = x^2`, fluids, and gravity.

: The Continuum Limit and Euclidean Reconstruction

  The Euclidean moment hierarchy, Osterwalder–Schrader reflection positivity
  for free and Dyson–Lieb–Simon factorized states, Strang/Duhamel product
  estimates, Ionescu–Tulcea Mehler path measures, and multiscale bridges.

: Consciousness, Deep Learning, and Bayesian Adaptation

  The Bayesian foundations of agency and learning in four registers: subjective
  priors and protocol breakdown; randomized training as a sampling method with
  PAC-Bayes and Jensen–Shannon distillation bounds; hyperspherical (nGPT)
  geometry, satisficing targets, Doeblin contraction, and intra-basin SWA; and
  the coherent-state reading of Softmax attention.

: Finite Non-Invertibility and Cosmological Scaling

  Combinatorial sparsity of bijections among finite discrete functions $`\mathrm{Fin}\, n \to
  \mathrm{Fin}\, n` and flat-FLRW / TEGR cosmological scaling of the matter/radiation
  ratio.

: Appendices: Alternative Commutators, Non-Ultrafinitist Studies, and Reference

  Alternative non-$`\pm 1` finite-horizon commutators (`UltrafinitistAlternativeCCR`),
  classical model theory and sharp projections (`StatisticalModelTheory`),
  infinite-space irreversibility (`Irreversibility`), uncountable null-measure sets
  (`NullMeasure`), infinite-sequence SLLN (`MeasurementLLN`), open mathematical
  frontiers (`ProofPlans`), and a quick-reference glossary (`Glossary`).

:::paragraph
Two reading paths are worth knowing. For the *idea*, the shortest route through
the tour is this chapter, {ref "dutch-book"}[the Dutch-book chapter] (what the
construction must land in), {ref "probability-clock"}[the probability clock] (the
smallest instance of the whole construction), {ref "deterministic-transformations"}[determinism
and complementarity], and {ref "free-field"}[the free-field chapter] (the same
construction at field scale); the part introductions say where to go next. For
the *verified machinery*, take the parts in order: every later part reuses
something from the earlier ones.
:::
