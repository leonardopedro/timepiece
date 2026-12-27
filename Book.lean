import VersoManual

import Book.Introduction
import Book.DutchBook
import Book.SequentialBayes
import Book.MaxEntropy
import Book.TotalVariance
import Book.ProbabilityClock
import Book.BornReproduces
import Book.BornFiber
import Book.ConditionalUnitary
import Book.SternGerlach
import Book.DeterministicTransformations
import Book.CollapseKeepsKolmogorov
import Book.DoubleSlit
import Book.BellInequalities
import Book.EPRComplete
import Book.GaugeSymmetry
import Book.FreeField
import Book.SpinStatistics
import Book.StoneResolventChain
import Book.CarlemanFlux
import Book.SecondQuantizationEsa
import Book.RealRepresentations
import Book.PhysicalParity
import Book.YangMillsQuantization
import Book.YangMillsSpectators
import Book.GribovAmbiguity
import Book.Lambda4Scalar
import Book.StandardModel
import Book.DiffeomorphismsGravity
import Book.QgElimination
import Book.Starobinsky
import Book.FourierElimination
import Book.NsOneParticleHamiltonian
import Book.NsComparisonOperator
import Book.NavierStokesHashimoto
import Book.SirkReliability
import Book.Numerics
import Book.NsNumerics
import Book.OdeSingularity
import Book.EuclideanMomentHierarchy
import Book.ConsciousnessBayesianPrior
import Book.AlignedDeepLearning
import Book.BayesianTransformer
import Book.CoherentState
import Book.Irreversibility
import Book.BijectionProbability
import Book.NullMeasure
import Book.BaryonAsymmetry
import Book.MeasurementLLN
import Book.PaFreeHilbert
import Book.SolovayTensor
import Book.StatisticalModelTheory
import Book.UltrafinitistSMK
import Book.UltrafinitistAlternativeCCR
import Book.ProofPlans
import Book.Glossary

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Timepiece: A Verified Mathematical Tour" =>
%%%
authors := ["The Timepiece Project"]
shortTitle := "Timepiece"
%%%

{index}[Timepiece]

This book is a pedagogical, machine-verified tour of the mathematical ideas behind
the _Timepiece_ programme: the observation that an ordinary probability measure can
be *parametrized by a wave-function* — naturally reproducing the structural backbone
of quantum mechanics (Born's rule, unitary time-evolution, gauge symmetry,
quantization, and the classical limit) — together with an *ultrafinitist foundation*
for Quantum-Hamiltonian mathematics built on the $`2M`-dimensional $`\pm 1`-commutator
Mehler–Kopperman–Hashimoto–SIRK formalism ($`\mathrm{U\text{-}SMK}_{2M}`). Through
the Kopperman bridge and Chinese Remainder Theorem (CRT) finite-precision scaling,
this ultrafinitist formalism serves as a viable alternative to ZFC for Quantum
Hamiltonians while remaining approximately numerically compatible with ZFC at large
enough horizons $`M`.

Every mathematical claim that can be made precise here is backed by a formal proof
in the Lean 4 proof assistant, checked against the Mathlib library. The companion
library `BookProof` contains these proofs; this book presents them.

# Preface: How to Read This Book
%%%
tag := "preface"
number := false
%%%

The book is written to be read in two layers at once.

: The mathematical layer

  Each chapter develops a self-contained mathematical idea in ordinary prose and
  notation, with a complete *sketch proof*. These sketches are meant to be
  readable: they explain _why_ a statement is true, not merely _that_ it is true.

: The verified layer

  Each section ends with one or more Lean 4 code blocks naming the theorem that
  formalizes the claim, identified by its exact Lean name (for example
  `ChapterTotalVariance.total_variance`). The full proof lives in the `BookProof`
  library. Where a claim is not yet proved, we say so and give a proof plan in
  {ref "proof-plans"}[the appendix].

*Verifying everything for yourself.* Two commands reproduce the whole
verification. From the repository root:

```
lake build BookProof
```

compiles the entire library of formal proofs (over 1,150 modules and 21,500
theorems). `BookProof` — together with the companion `Singularity` and
`BayesianTransformer` libraries — is completely `sorry`-free, and every theorem
cited in this book relies only on Lean's standard `propext`, `Classical.choice`, and
`Quot.sound`. Historical and parked proof sketches in `UsedRoute/` and
`UnusedRoute/` are quarantined outside the book's import cone; claims that remain
open in the main programme are collected in {ref "proof-plans"}[the proof-plans appendix].
To rebuild this book as a single-page HTML artifact and verify every math formula
under KaTeX, run:

```
./patches/build-book.sh && ./patches/check-katex.sh
```

which applies the Verso patches, renders `_out/html-single/index.html`, strips the
`<base>` tag so internal bookmarks remain portable, and checks all math snippets.
(The Lean `#check` blocks are currently shown as plain code blocks verified against
`BookProof`; upgrading them to interactive elaborated blocks is planned — see
{ref "proof-plans"}[the proof-plans appendix].)

*Reading paths.* Pick the route that fits your interest, or read straight through:

 * *Ultrafinitist Foundation & Kopperman Bridge Path* —
   {ref "ultrafinitist-smk"}[Ultrafinitist SMK ($`2M`, $`\pm 1` commutator)] →
   {ref "pa-free-chapter"}[Completeness without PA] →
   {ref "solovay-tensor"}[Solovay–Kopperman tensor product].
 * *Idea & Probability Path* — {ref "introduction"}[Introduction] →
   {ref "dutch-book"}[Dutch book] → {ref "probability-clock"}[Probability clock] →
   {ref "deterministic-transformations"}[Determinism and complementarity] →
   {ref "free-field"}[Free fields].
 * *Quantum Foundations Path* — {ref "probability-clock"}[Part II (Born rule)] →
   {ref "deterministic-transformations"}[Part III (Determinism, collapse, Bell, EPR)].
 * *Field Theory & Operator Toolbox Path* — {ref "second-quantization-esa"}[Part IV (Operators & nested Fock)] →
   {ref "real-representations"}[Part V (Symmetries, Yang–Mills, λφ⁴, SM)] →
   {ref "diffeomorphisms-gravity"}[Part VI (Gravity, fluids, numerics)] →
   {ref "ode-chapter"}[Part VII (ODE singularity)] →
   {ref "euclidean-moments"}[Part VIII (Continuum limit)].
 * *Machine Learning & Agency Path* — {ref "dutch-book"}[Part I (Probability)] →
   {ref "consciousness-bayesian-prior"}[Part IX (Consciousness, deep learning, pCNL, coherent-state attention)].
 * *Combinatorial Scaling & Appendices Path* — {ref "bijection-probability"}[Part X (Finite non-invertibility & cosmological scaling)] →
   {ref "part-appendices"}[Appendices (alternative commutators, non-ultrafinitist studies, proof plans, glossary)].

Every technical term introduced along the way also has a one-line pointer in
{ref "glossary"}[the Glossary].

*Scope of this edition.* This is a curated edition. It follows the structure of
the source manuscript `book.tex`, but it selects the threads whose mathematics is
both self-contained and already formalized. Two chapters of the manuscript are
deliberately replaced here:

 * the chapter on the ordinary differential equation $`x' = x^2` is presented in
   its expanded, operator-theoretic form ({ref "ode-chapter"}[Resolution of the
   singularity of an ODE]);
 * the chapters on _P versus NP_ and on the _Riemann Hypothesis_ are replaced by a
   self-contained ultrafinitist foundation ({ref "ultrafinitist-smk"}[Ultrafinitist
   Solovay–Mehler–Kopperman Theory] and its {ref "pa-free-chapter"}[Kopperman] and
   {ref "solovay-tensor"}[Solovay–Kopperman] bridge chapters) that separates finite
   $`2M`-dimensional Quantum-Hamiltonian decidability from general ZFC set theory;
 * chapters whose mathematics is incompatible with strict ultrafinitism (other
   commutators than $`\pm 1` in {ref "ultrafinitist-alt-ccr"}[the alternative-commutators
   appendix], upward Löwenheim–Skolem uncountable cardinals and idempotent projections in
   {ref "statistical-model-theory"}[classical model theory], infinite-space irreversibility in
   {ref "irreversibility"}[infinite-space irreversibility], uncountable Cantor sets in
   {ref "null-measure"}[uncountable null-measure sets], and infinite i.i.d. sequences in
   {ref "measurement-lln"}[infinite-sequence LLN]) are placed in the Appendices, leaving
   the main body centered on Quantum Hamiltonians, certified numerics, and probabilistic
   structure.

*A note on what remains open.* Where a statement is mathematically relevant to the
narrative but is not yet proved in `BookProof`, we say so explicitly and give a
detailed proof plan in {ref "proof-plans"}[Appendix: Proof Plans]. Nothing in the
verified layer is asserted without a proof; the open items are quarantined there.

{include 0 Book.Introduction}

# Foundations: The Ultrafinitist ±1-Commutator Formalism and the Kopperman Bridge
%%%
tag := "part-ultrafinitist-foundation"
number := false
%%%

Before developing the probability calculus and the continuous Quantum-Hamiltonian
sectors, this foundational part sets out the primary formal system of the edition:
the strictly finite $`2M`-dimensional $`\pm 1`-commutator ultrafinitist
Mehler–Kopperman–Hashimoto–SIRK formalism ($`\mathrm{U\text{-}SMK}_{2M}`), together
with the Kopperman separable-substrate and Solovay–Kopperman tensor-product bridge
that connects it to ZFC Hilbert-space calculations for large enough horizons $`M`.

*How to read this part.* Read {ref "ultrafinitist-smk"}[Ultrafinitist SMK] first for
the complete $`\mathrm{U\text{-}SMK}_{2M}` core (`2M`-dimensional mirrored-tent $`\pm 1`
commutator, resource-accounting tensor product, polynomial-time rational Gram decision,
Mehler-damped Sorites consistency, rational U-SIRK, and the Kopperman–CRT bridge theorem
`kopperman_tent2M_zfc_numerical_compatibility`), together with its foundational discussion
explaining why Physics, Statistics, and Numerics require no non-ultrafinitist subset of
ZFC, why empirical science therefore offers no evidence for ZFC's consistency, why
exponential AI-driven proof growth reverses the historical "no short contradiction found"
heuristic, and why ZFC mathematics remains valuable for ideas and proofs (including
AI-generated ones) that can be reimplemented ultrafinitistically—while Lean proofs alone
are not enough because Lean itself requires ZFC-strength foundations. Then read
{ref "pa-free-chapter"}[Completeness without Peano Arithmetic] and
{ref "solovay-tensor"}[the Solovay–Kopperman tensor product] for the separable
substrate, `Π⁰₂` arithmetic invariance, and infinite-tail Gaussian limit to which the
continuous Quantum-Hamiltonian chapters in Parts IV–VIII connect as large-$`M` targets.

{include 0 Book.UltrafinitistSMK}

{include 0 Book.PaFreeHilbert}

{include 0 Book.SolovayTensor}

# Probability as Coherent Belief
%%%
tag := "part-probability"
%%%

The first part builds the probabilistic foundation on which the rest of the book
rests. We begin from the most primitive question — _what does it mean for a system
of degrees of belief to be consistent?_ — and recover the probability axioms as the
answer (the Dutch-book theorem). We then establish the three working tools used
throughout: the associativity of Bayesian updating, the maximum-entropy
justification of the uniform prior, and the decomposition of variance into
_within-group_ and _between-group_ parts.

*How to read this part.* The four chapters form a single toolkit, and they are
used constantly in the rest of the book. {ref "dutch-book"}[The Dutch-book theorem]
fixes the *target* of every later construction: whatever the wave-function
parametrization produces, it must land inside the coherent price systems, i.e.
inside the probability simplex. {ref "sequential-bayes"}[Bayesian updating is associative]
is the coherence property that makes the posterior a genuine state of knowledge, and
{ref "max-entropy"}[maximum entropy] and {ref "total-variance"}[the law of total
variance] are the two quantitative instruments — the former a principle for
*choosing* priors within a parametrization, the latter a bookkeeping identity for
*combining* sources of uncertainty.

{include 0 Book.DutchBook}

{include 0 Book.SequentialBayes}

{include 0 Book.MaxEntropy}

{include 0 Book.TotalVariance}

# Wave-functions, Euler's Formula, and the Born Rule
%%%
tag := "part-born"
%%%

The heart of the book. We make precise the parametrization of a probability
distribution by a wave-function: the probability clock and Euler's formula in two
dimensions, the fact that the Born rule reproduces _every_ distribution in any finite
(or countable) dimension, the gauge ambiguity (invisible phase) of the
parametrization, the parametrization of any joint or conditional probability by a
unitary operator (unitary inference and the finite-dimensional core of the commutative
Wigner theorem), and information erasure in the Stern–Gerlach experiment and black holes.

*How to read this part.* {ref "probability-clock"}[The probability clock] is the
smallest possible instance of the whole book — read it first even if you read
nothing else in this part, since it introduces the generator $`J^2 = -1`, Euler's
formula, and the singular collapse matrix in two dimensions. {ref "born-reproduces"}[The
Born rule reproduces every distribution] lifts the construction to $`n` outcomes,
countable chains, and the complex and quaternionic cases; {ref "born-fiber"}[the
gauge ambiguity] explains what is *invisible* in the parametrization. The remaining
two chapters are the bridge to physics: {ref "conditional-unitary"}[a joint
probability is a wave-function] develops unitary inference and joint-law
parametrization, and {ref "stern-gerlach"}[the Stern–Gerlach experiment] is the
first laboratory and information-erasure application.

{include 0 Book.ProbabilityClock}

{include 0 Book.BornReproduces}

{include 0 Book.BornFiber}

{include 0 Book.ConditionalUnitary}

{include 0 Book.SternGerlach}

# Determinism, Complementarity, and Collapse
%%%
tag := "part-foundations"
%%%

The third part develops the conceptual consequences of the wave-function
parametrization for quantum foundations. We begin with the group-theoretic fact
that a symmetry group of canonical transformations is a unitary representation,
taking the one-parameter time-translation group as the prototype; characterize
deterministic versus non-deterministic symmetry transformations and locate the
origin of complementarity; show why wave-function collapse keeps quantum mechanics
an ordinary Kolmogorov probability theory, and how this differs from Gleason's
theorem; prove that time-translation is a stochastic process _if and only if_ it is
deterministic; reconstruct intermediate observables by post-selection and weak values;
work the double-slit and Bell/CHSH experiments; and close with EPR-completeness,
relativistic causality, inverse-transform determinism, and the classical limit.

*How to read this part.* {ref "deterministic-transformations"}[Symmetries,
determinism, and complementarity] is the load-bearing chapter: everything else in
the part is an application of its one theorem — time-translation is a stochastic
process iff it is deterministic. {ref "collapse-kolmogorov"}[Collapse keeps quantum
mechanics a probability theory] answers the standard objection, while
{ref "double-slit"}[the double-slit experiment] and {ref "bell-inequalities"}[the
Bell inequalities] are the two laboratory situations read through that lens;
{ref "epr-complete"}[EPR-completeness] closes the logical circle.

{include 0 Book.DeterministicTransformations}

{include 0 Book.CollapseKeepsKolmogorov}

{include 0 Book.DoubleSlit}

{include 0 Book.BellInequalities}

{include 0 Book.EPRComplete}

# Operator Foundations, Free Fields, and Nested Fock Space
%%%
tag := "part-operator-foundations"
%%%

Before turning to concrete relativistic field theories, fluids, and gravity, this
part builds the shared mathematical and operator-theoretic infrastructure connecting the
large-$`M` Kopperman-bridged regime of {ref "ultrafinitist-smk"}[Foundations] to
continuum Quantum Hamiltonians. We study gauge symmetry as parametrization redundancy, build the rotation-invariant Gaussian
(Mehler) measure as the substitute for an infinite-dimensional Lebesgue measure,
derive the spin–statistics dichotomy, establish the resolvent and Yosida chain that
turns commuting self-adjoint generators into commuting unitary flows, tame
exponential-flux obstructions via Carleman's criterion, and assemble the nested
Fock-space second-quantization convention $`H = d\Gamma(h)` that governs every
sector chapter that follows.

*How to read this part.* Read {ref "gauge-symmetry"}[Gauge symmetry] and
{ref "free-field"}[Free fields] first for the geometric vocabulary (redundant
coordinates, Mehler priors, quadratic ordering, and continuous-momentum QED as
the gapless abelian sub-theory). Then read
{ref "stone-resolvent-chain"}[Two commuting flows] and
{ref "second-quantization-esa"}[Second quantization] before any of the sector
chapters in Parts V and VI: together they define the nested Fock arena, the
Koszul-signed graded outer lift $`\Gamma^s \otimes \Gamma^a`, the six-sector
enclosure convention, and the essential self-adjointness tools shared by all
models.

{include 0 Book.GaugeSymmetry}

{include 0 Book.FreeField}

{include 0 Book.SpinStatistics}

{include 0 Book.StoneResolventChain}

{include 0 Book.CarlemanFlux}

{include 0 Book.SecondQuantizationEsa}

# Relativistic Symmetries, Gauge Theory, and the Standard Model
%%%
tag := "part-relativity"
%%%

The programme's relativistic particle and gauge-theory Quantum Hamiltonians (the large-$`M`
Kopperman-bridged companions of the rational `2M` `±1`-commutator formalism in
{ref "ultrafinitist-smk"}[Foundations]). We establish real representations of the Lorentz and Poincaré groups, Wigner's little-group and
Mackey's imprimitivity theorems, Majorana spinors, the CPT theorem, and the
spin-$`\tfrac12` localization theorem; physical parity and antiparticles; the
quantization of Yang–Mills theory in `book.tex`'s nested-Fock/Mehler formalism
(direct-Fourier `ymMomContModel` with zero convolution, full existence and
uniqueness, BRST descent, the Tier-2 unshifted ground-energy floor, and the
unconditional Tier-3 qualitative rest-frame excitation mass gap for all $`SU(N)`
with $`N \ge 2`, $`g \neq 0`, plus the classical spatial-profile comparison
controls in {ref "yang-mills-spectators"}[Two spectator modes]); the Gribov
ambiguity and statistical source timepieces; the unconditional one-particle gap
and spectral measure of continuous-momentum $`\lambda\phi^4` (the radial Higgs
blueprint); and the full direct-Fourier Standard Model (43 continuous bosonic
coordinates + concrete 96-mode 3-generation chiral CAR matter lifted to the
Koszul-signed graded Fock space $`\Gamma^s \otimes \Gamma^a`, with negative-Dirac
unboundedness, `DensityMix` $`\vec{k} \to \vec{0}` limit, local-vs-global gauge
boundary, and sectorwise rest-frame mass-gap dichotomy) alongside the
163-coordinate E1 algebraic jet baseline.

*How to read this part.* {ref "real-representations"}[Real representations] and
{ref "physical-parity"}[Physical parity] establish the relativistic spinor and CP
structure. {ref "quantization-time-evolution"}[Yang–Mills quantization] and
{ref "gribov-ambiguity"}[the Gribov ambiguity] treat non-abelian gauge fields in
`book.tex`'s nested-Fock formalism (read {ref "yang-mills-spectators"}[Two spectator
modes] only as a classical spatial-profile comparison control), while
{ref "lambda4-sector"}[the scalar $`\lambda\phi^4` chapter] gives the
cleanest fully continuous interacting sub-theory (paired with continuous-momentum
QED in {ref "free-field"}[Free fields]) and {ref "standard-model"}[the Standard
Model] synthesizes all three sub-theories with three generations of chiral
matter, Higgs, and gauge interactions.

{include 0 Book.RealRepresentations}

{include 0 Book.PhysicalParity}

{include 0 Book.YangMillsQuantization}

{include 0 Book.YangMillsSpectators}

{include 0 Book.GribovAmbiguity}

{include 0 Book.Lambda4Scalar}

{include 0 Book.StandardModel}

# Gravity, Fluids, and Certified Numerics
%%%
tag := "part-gravity-fluids"
%%%

Here the same inner-operator discipline is applied to quantum gravity and fluid
dynamics, followed by the numerical certification pipeline. On the gravity side,
we pass from the $`3+1` diffeomorphism split and Einstein–Cartan / TEGR
polymomenta to the 9-component eliminated model (keeping frozen-$`e`
direct-Fourier torsion separate from dynamical-$`e` momentum convolution, and
`Mom := Fin 3 → ℤ` boxes separate from continuous $`\mathbb{R}^3_k`
`ChapterQgMomCont.lean`, *26/26* audited) and the full-exponential Starobinsky
$`R^2` scalaron wall with its unconditional Tier-2 edge $`E_0 > 0`, `QG-1`
full-Fock Friedrichs/PVM lift, `QG-3a` sub-plateau bound state
($`8 e \alpha < 3 M^6`), and `QG-3b` confining discrete excitation gap. On the fluid side, we keep unconstrained compressible barotropic Lagrangian NS
(no $`\det F = 1` or pressure-Poisson constraint; proved in Lean 4 with
barotropic thermodynamics, cavitation barrier, unconditional `CompLagNsData`
Koopman ESA, gapless acoustic fiber with Friedrichs conservation, `DensityMix`
invariance, Borel PVM, and Schwartz convolutions), unconditional finite-$`\kappa`
penalty Lagrangian Koopman closure (`lagKoopman_esa`), Eulerian
Fourier-eliminated positive $`H_{\mathrm{sp}}`, and signed Eulerian KvN fibers
strictly separated. The final three chapters present the
SIRK–Hashimoto certification pipeline (bridged to $`2M` $`\pm 1`-commutator
U-SIRK via `ChapterKoppermanBridge` and CRT precision) and the physical and
fluid numerical suites.

*How to read this part.* Read {ref "fourier-elimination"}[Fourier elimination]
alongside {ref "qg-elimination"}[QG elimination] and
{ref "ns-one-particle-hamiltonian"}[the NS one-particle Hamiltonian] to see the
exact same momentum-convolution mechanism at work in fluids and gravity; then read
{ref "sirk-reliability"}[SIRK reliability] to see how Ritz bounds, Temple
separation, and rational error budgets turn finite truncations into theorems.

{include 0 Book.DiffeomorphismsGravity}

{include 0 Book.QgElimination}

{include 0 Book.Starobinsky}

{include 0 Book.FourierElimination}

{include 0 Book.NsOneParticleHamiltonian}

{include 0 Book.NsComparisonOperator}

{include 0 Book.NavierStokesHashimoto}

{include 0 Book.SirkReliability}

{include 0 Book.Numerics}

{include 0 Book.NsNumerics}

# The ODE Singularity
%%%
tag := "part-ode"
%%%

An operator-theoretic resolution of the finite-time blow-up of $`x' = x^2`,
synthesizing the overarching lesson of Parts IV–VI: *the choice of coordinates and
variables decides essential self-adjointness*.

*How to read this part.* A single self-contained chapter that pairs classical
singularity detection with Koopman–von Neumann operators, chart transfers, and
complexification (`ae_no_real_singular_time`), while separating genuine theorems
from algebraic certificate placeholders and comparing $`x' = x^2`, Navier–Stokes,
and quantum gravity side by side.

{include 0 Book.OdeSingularity}

# The Continuum Limit and Euclidean Reconstruction
%%%
tag := "part-continuum-limit"
%%%

The Euclidean reconstruction programme, connecting finite-mode regulator moments (paired
with `tentEmbedHorizon` and the `ContinuumManifest` CRT bridge from
{ref "ultrafinitist-smk"}[Foundations]) to Osterwalder–Schrader reflection positivity, Strang/Duhamel product estimates, and
infinite-horizon Mehler path measures. The chapter shows how the Euclidean moment
hierarchy is built from a reference vector and $`e^{-tK}`, why time reflection
turns the reflected form into a squared norm at arbitrary order, how Dyson–Lieb–Simon
factorized interactions preserve reflection positivity on half-spaces, and how
recent developments construct the Ionescu–Tulcea Mehler path measure and lattice
Wilson/Balaban multiscale bridges — while stating clearly which interacting
continuum limits remain open.

{include 0 Book.EuclideanMomentHierarchy}

# Consciousness, Deep Learning, and Bayesian Adaptation
%%%
tag := "part-consciousness"
%%%

The manuscript's Bayesian foundations of agency and learning. We show that no
point of null measure is special and no prior is universally optimal, that a
deterministic prior is still subjective, and that Bayesian inference is unitary
inference; that randomized deep learning acts as a random sampling method inducing
a Bayesian posterior over models with PAC-Bayes basin bounds and Jensen–Shannon
distillation; that hyperspherical (nGPT) geometry, satisficing targets, Doeblin
refresh, and intra-basin SWA tame dimension-robust Bayesian adaptation; and that
the Born rule on coherent states is the exact same equation as Softmax attention.

*How to read this part.* The four chapters develop one thesis in four registers:
{ref "consciousness-bayesian-prior"}[consciousness as a prior in action] is the
philosophical foundation; {ref "aligned-deep-learning"}[aligned deep learning]
establishes induced priors, PAC-Bayes basin bounds, and distillation;
{ref "bayesian-transformer"}[Bayesian adaptation] covers hyperspherical geometry,
satisficing targets, and pCNL mixing; and {ref "coherent-state-attention"}[coherent-state
attention] bridges directly back to the harmonic oscillator and Born rule of
Part II.

{include 0 Book.ConsciousnessBayesianPrior}

{include 0 Book.AlignedDeepLearning}

{include 0 Book.BayesianTransformer}

{include 0 Book.CoherentState}

# Finite Non-Invertibility and Cosmological Scaling
%%%
tag := "part-entropy"
%%%

This part keeps the finite combinatorial and dynamical scaling threads that remain
compatible with a finite-horizon framework: the combinatorial sparsity of permutations
among discrete functions on $`\mathrm{Fin}\, n` and the cosmological amplification of
the matter/radiation ratio along the flat-FLRW / TEGR continuity equations. Chapters on
infinite-space irreversibility (`Irreversibility`), uncountable null-measure sets
(`NullMeasure`), and infinite-sequence almost-sure limits (`MeasurementLLN`) are placed
in {ref "part-appendices"}[Appendices] because they depend on actual infinity or
uncountable carriers incompatible with strict ultrafinitism.

*How to read this part.* {ref "bijection-probability"}[The vanishing probability of
bijections] proves the finite $`n!/n^n` counting bound, while
{ref "baryon-asymmetry"}[baryon asymmetry] supplies the FLRW cosmological scaling
connected to the TEGR identity in Part VI.

{include 0 Book.BijectionProbability}

{include 0 Book.BaryonAsymmetry}

# Appendices: Alternative Commutators, Non-Ultrafinitist Studies, and Reference
%%%
tag := "part-appendices"
number := false
%%%

These appendices collect every module from the programme that either uses commutators
other than $`\pm 1`, depends on non-ultrafinitist constructions incompatible with the
strictly finite $`\mathrm{U\text{-}SMK}_{2M}` formalism (uncountable Löwenheim–Skolem
models, idempotent projections, injective-but-not-surjective infinite maps, uncountable
Cantor null sets, or infinite i.i.d. sequences), or serves as architectural reference:

 * {ref "ultrafinitist-alt-ccr"}[Appendix: Alternative Finite-Horizon Commutators and Legacy U-SIRK] —
   the earlier $`(M + 1)`-dimensional Krawtchouk deformed-CCR ($`I - \tfrac{2}{M}\hat{N}`)
   and sharp-ceiling ($`I - (M + 1)\Pi_M`) constructions and their legacy U-SIRK instantiations;
 * {ref "statistical-model-theory"}[Appendix: Classical Model Theory, Uncountable Cardinals, and Sharp Projections] —
   upward Löwenheim–Skolem uncountable models, second-order categoricity of $`\mathbb{R}`, and
   idempotent Hilbert-space projections $`P^2 = P`;
 * {ref "irreversibility"}[Appendix: Infinite-Space Irreversibility (Injective but Not Surjective)] —
   non-surjective injective dynamics, impossible on finite sets by the pigeonhole principle;
 * {ref "null-measure"}[Appendix: Uncountable Null-Measure Sets and Standard Borel Classification] —
   uncountable Lebesgue-null Cantor sets and continuum abelian observable algebras;
 * {ref "measurement-lln"}[Appendix: Infinite-Sequence Strong Law of Large Numbers] —
   almost-sure convergence over infinite i.i.d. sequences $`(M_i)_{i \in \mathbb{N}}`;
 * {ref "proof-plans"}[Appendix: Proof Plans] and {ref "glossary"}[Appendix: Glossary].

{include 0 Book.UltrafinitistAlternativeCCR}

{include 0 Book.StatisticalModelTheory}

{include 0 Book.Irreversibility}

{include 0 Book.NullMeasure}

{include 0 Book.MeasurementLLN}

{include 0 Book.ProofPlans}

{include 0 Book.Glossary}

# Index
%%%
tag := "index"
number := false
%%%

{theIndex}