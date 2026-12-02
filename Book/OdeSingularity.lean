import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Resolution of the Singularity of an ODE" =>
%%%
tag := "ode-chapter"
%%%

# Orientation and Status

:::paragraph
This single chapter of Part VII is the book's most explicit exercise in
verification hygiene. Read its "What Is Verified, and What Is Open" section
carefully: the `Singularity` library is `sorry`-free, yet it splits into genuine
analytic and algebraic results (the complexification resolution, the spectral
energy bound, the unitary Möbius flow, the reciprocal-chart essential
self-adjointness theorem, and the sampling corollary) on the one hand, and
finite algebraic certificates (the flow-completeness flags and deficiency
placeholders) on the other, which must never be mistaken for analytic proofs.
The chapter also serves as the conceptual bridge to the numerical SIRK solver:
the singularity-detection pipeline and coordinate-change strategy developed here
are the ideas the companion solver implements.
:::

:::paragraph
The route moves in eight steps: the finite-time blow-up of $`\dot x = x^2`; the
central idea of admitting initial uncertainty (together with the non-unitary
Gaussian-exclusion obstruction and the 3D Euler versus Navier–Stokes
regularization analogy); Koopman–von Neumann mechanics and Howland
autonomization; Weyl quantization, explicit kernel diagonalization, and the
rigorous unitary Möbius flow; Nelson's theorem and the correction to the
auxiliary-operator argument; the dual analytic resolutions by complexification
and energy-bounded spectral subspaces, plus Whittaker–Shannon sampling in the
reciprocal chart; the chart-realization theorem proving essential
self-adjointness on the transformed domain; and the overarching synthesis table
showing why *the chosen variables decide essential self-adjointness*.
:::

:::paragraph
The operator-theoretic backbone rests on the Stone theorem chapters
(`BookProof/Toolbox/ChapterStoneBridge.lean`,
`BookProof/Toolbox/ChapterStoneFlows.lean`,
`BookProof/Toolbox/ChapterStoneResolvent.lean`,
`BookProof/Toolbox/ChapterStoneTheorem.lean`, and
`BookProof/Toolbox/ChapterStoneSeparable.lean`). Where parts of the pipeline
remain open at the analytic level, they are recorded explicitly here and tracked
in {ref "proof-plans"}[the proof-plans appendix].
:::

# The Blow-Up

Consider the scalar autonomous ODE

$$`\dot x = x^2, \qquad x(0) = x_0 \in \mathbb{R}.`

Its unique maximal solution is

$$`x(t) = \frac{x_0}{1 - t\,x_0},`

defined only on $`(-\infty, 1/x_0)` when $`x_0 > 0`. For a concrete worked
example, take $`x_0 = 1`: then $`x(t) = 1/(1 - t)` climbs smoothly past $`1` at
$`t = 0`, reaches $`10` at $`t = 0.9` and $`100` at $`t = 0.99`, and diverges to
$`+\infty` as $`t \to T = +1/x_0 = 1`. There is no global, deterministic
solution defined for all real time.

This finite-time blow-up creates two distinct problems:

 * *Undetectability* — if a numerical integrator fails to converge, one cannot
   tell a genuine singularity from insufficient step resolution.
 * *Degeneracy* — the blow-up allows unrelated initial conditions to be glued
   before and after the singular time, destroying uniqueness of the initial-value
   problem across $`t = 1/x_0`.

In `BookProof/Ode/ChapterOdeUnitaryFlow.lean`, `classicalSol` formalizes
$`x(t) = x_0/(1 - t x_0)`, proves that it satisfies $`\dot x = x^2` for
$`1 - t x_0 \neq 0` (`classicalSol_hasDerivAt`), and proves the finite-time
divergence as $`t \uparrow 1/x_0` for $`x_0 > 0` (`classicalSol_tendsto_atTop`).
The companion `Singularity` library (`Singularity.Singularity`) also defines a
symbolic quadrature entry point `blowupTime_x_sq` (which records the pole
location $`-1/x_0` of the backward Möbius factor $`1 + t x_0 = 0`, whereas the
forward blow-up time of $`\dot x = x^2` for $`x_0 > 0` is $`T = +1/x_0`):

```
#check @BookProof.OdeUnitaryFlow.classicalSol
#check @BookProof.OdeUnitaryFlow.classicalSol_hasDerivAt
#check @BookProof.OdeUnitaryFlow.classicalSol_tendsto_atTop
#check @blowupTime_x_sq
```

# The Central Idea: Admit Uncertainty

The chapter's central claim is that *the undetectability problem is resolved by
admitting a finite amount of uncertainty in the initial condition* (which is
unavoidable in any physical or engineering measurement). Instead of a point
$`x_0 \in \mathbb{R}`, take a probability measure $`\mu_0` on $`\mathbb{R}` —
equivalently, by the Born parametrization of {ref "part-born"}[Part II], a
wave-function $`\psi_0 \in L^2(\mathbb{R})` with $`|\psi_0|^2 = \mu_0` — and
evolve it under a unitary or probability-preserving group. The resulting
evolution is globally defined in time, non-deterministic in the coordinate
$`x`, and recovers the classical trajectory in the zero-uncertainty limit.

*Why naive deterministic evolution on $`L^2(\mathbb{R})` fails for Gaussians.*
Suppose one tried to implement the deterministic classical flow
$`x(t) = x_0 / (1 - t x_0)` on probability measures over $`\mathbb{R}` for some
$`t > 0` via an isometry $`T(t)` satisfying
$`x(t) = T^\dagger(t)\, x(0)\, T(t)` on eigenvalues where $`x(t)` remains
finite. Any initial eigenvalue satisfying $`x_0 \ge 1/t` has no finite real
image $`x(t)` under the deterministic formula, because the flow has already
blown up at or before time $`t`. Thus $`T(t)` can at best be a *non-unitary*
isometry when restricted to measures supported away from the singular tail,
imposing a time-dependent restriction on allowed initial probability measures:
for every $`t \neq 0`, any initial Gaussian distribution — which assigns positive
probability to $`x_0 > 1/t` — is excluded if one insists on avoiding the
blow-up point-by-point. Restoring genuine unitarity for arbitrary smooth data
therefore requires either enlarging the sample space (for instance via
complexification) or completing the flow in adapted coordinates.

*The 3D Euler versus Navier–Stokes engineering analogy.* Enlarging the sample
space effectively modifies the dynamical system — for instance, in complexified
coordinates $`z = x + i y`, the strictly real locus $`y(0) = 0` cannot be
realized as an $`L^2(\mathbb{R}^2)` state. Traditionally, applied mathematics and
engineering resolve blow-ups by modifying the differential equation itself: if
the 3D Euler equations are suspected of finite-time blow-up, one passes to the
more general 3D Navier–Stokes equations in the hope that viscosity prevents
singularities in the parameter regime of interest; if those too were to blow up,
yet another modified equation would be needed. Because predicting whether a
nonlinear PDE has singularities for specific real-world parameters is
notoriously difficult, engineers repeatedly swap models, eroding predictive
power. Admitting initial uncertainty keeps the original equation intact and
shifts the resolution to the state space.

*Honesty flag on degeneracy.* As the source manuscript itself concedes, the two
problems caused by blow-up are not resolved on equal footing. The uncertainty
method solves *undetectability* (distinguishing a genuine singularity from
insufficient numerical resolution), but it is *not completely satisfactory* for
*degeneracy*. Across $`t = 1/x_0`, the Möbius continuation selects the branch
compatible with analytic continuation in the complex plane. In physics or
complex analysis this is the natural choice, yet it does not give access to
unrelated gluings of pre- and post-singularity data that might be relevant in
other mathematical contexts.

# Koopman–von Neumann Mechanics and Howland Autonomization

Given a sample space $`\Omega = \mathbb{R}` with a probability measure $`\mu`,
one may always define a wave-function $`\psi = \sqrt{d\mu/dx}` (up to a phase).
The *Koopman–von Neumann* formulation recasts classical statistical mechanics as
a special case of quantum mechanics in which the algebra of observables is
commutative (because the underlying time-evolution is deterministic).

Since $`\mathbb{R}` is a simply connected Lie group under addition, Bargmann's
theorem lifts any strongly continuous projective unitary representation to a
genuine unitary representation $`U(t)`, and *Stone's theorem* then yields a
unique self-adjoint *Hamiltonian* $`H` with

$$`U(t) = e^{-iHt}.`

In this repository Stone's theorem is not invoked as a black box, but proved
from scratch: `BookProof/Toolbox/ChapterStoneResolvent.lean` through
`BookProof/Toolbox/ChapterStoneSeparable.lean` construct the unitary group
$`e^{-itA}` from a self-adjoint generator $`A` (`stoneU`, `stoneU_add`,
`hasDerivAt_stoneU`) and prove the converse bijection (`stone_bijection` in
`BookProof.ChapterStoneTheorem`, packaged as the equivalence `stoneEquiv` in
`BookProof.ChapterStoneSeparable`). `BookProof/Toolbox/ChapterStoneBridge.lean`
packages the outcome as `IsStoneFlow`, and
`BookProof/Toolbox/ChapterStoneFlows.lean` applies it to the concrete
Navier–Stokes and Yang–Mills Hamiltonians (`ns_stone_flow`,
`lagrangian_stone_flow`, `ym_fock_stone_flow`). The direction used when passing
from a global unitary evolution back to its generator is `stone_bijection` /
`stoneEquiv`.

```
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.stoneU_add
#check @BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.hasDerivAt_stoneU
#check @BookProof.ChapterStoneTheorem.stone_bijection
#check @BookProof.ChapterStoneSeparable.stoneEquiv
#check @BookProof.StoneBridge.IsStoneFlow
#check @BookProof.StoneFlows.ns_stone_flow
#check @BookProof.StoneFlows.lagrangian_stone_flow
#check @BookProof.StoneFlows.ym_fock_stone_flow
```

*Howland autonomization: enlarging the sample space removes time-dependence.*
Singularities in a standard probability space can also be viewed as arising from
a non-integrable time-dependent Hamiltonian, and any time-dependent evolution
becomes time-independent on a larger sample space. Both the classical and
quantum halves of this mechanism are formalized in
`BookProof/ChapterHowlandAutonomization.lean` (`BookProof.Howland`):

 * At the classical level, `autonomize` extends a non-autonomous vector field
   $`\dot x = f(t,x)` to the autonomous field $`(1, f(t,x))` on
   $`\mathbb{R} \times E` (`hasDerivAt_autonomize`).
 * At the quantum level, a time-dependent propagator family $`U(t, s)` is not
   a one-parameter group. On the enlarged space of time-dependent states
   $`\psi : \mathbb{R} \to \mathcal{H}`, the *Howland shift*
   $`(\mathcal{U}(\sigma)\psi)(t) = U(t, t - \sigma)\,\psi(t - \sigma)`
   satisfies the one-parameter group law (`howland_add`) and conserves total
   $`L^2` probability (`howland_lintegral_normSq`), so by Stone's theorem its
   generator is a *time-independent* self-adjoint Hamiltonian on the enlarged
   space.

```
#check @BookProof.Howland.autonomize
#check @BookProof.Howland.hasDerivAt_autonomize
#check @BookProof.Howland.howland
#check @BookProof.Howland.howland_add
#check @BookProof.Howland.howland_lintegral_normSq
```

# Weyl Quantization, Explicit Diagonalization, and the Möbius Flow

The passage from a classical vector field $`\dot x = f(x)` to a Hamiltonian is
*Weyl quantization*. Because $`x` and momentum $`\hat p = -i\,\partial_x` satisfy
$`[x, \hat p] = i`, the classical product $`f(x)\,p` must be symmetrized. For
$`\dot x = x^2`, the formal Hamiltonian is

$$`H = \frac{1}{2}\big(\hat p x^2 + x^2 \hat p\big) = x^2 \hat p - i\,\hat x,`

where $`-i\hat x` is the symmetrization correction coming from
$`[x^2, \hat p] = 2ix`. The repository defines this Weyl-symmetrized
Hamiltonian on a normal-ordered operator algebra (`Singularity.Hamiltonian` and
`Singularity.Poly`, which encodes multi-mode creation/annihilation counts and
Wick multiplication):

```
#check @odeToHamiltonian
#check @weyl_symmetrization_self_adjoint
```

*Explicit kernel diagonalization and the rigorous Möbius group.* Formally, the
unitary kernel

$$`U(x, p) = \frac{e^{-ip/x}}{\sqrt{2\pi}\,x}`

diagonalizes $`H`, in the sense that $`H U(x, p) = p\,U(x, p)`. Substituting
this formal eigenbasis into the propagator yields a $\delta$-kernel integral:

$$`(e^{-iHt}\psi)(x) = \int_{-\infty}^{\infty} dp \int_{-\infty}^{\infty} dy\; U(x, p)\, e^{-ipt}\, U^*(y, p)\,\psi(y) = \int_{-\infty}^{\infty} \frac{dy}{x y}\, \delta\!\left(t + \frac{1}{x} - \frac{1}{y}\right)\psi(y).`

Changing variables via $`w = 1/y` evaluates the $\delta$-function to give

$$`(e^{-iHt}\psi)(x) = \frac{1}{x t + 1}\,\psi\!\left(\frac{x}{x t + 1}\right),`

and conjugating a multiplication operator $`\rho` (a probability density in the
$`x`-basis) produces the classical pushforward:

$$`(e^{-iHt} \rho\, e^{iHt}\psi)(x) = \rho\!\left(\frac{x}{x t + 1}\right)\psi(x).`

Rather than relying on formal $\delta$-function manipulations,
`BookProof/Ode/ChapterOdeUnitaryFlow.lean` (`BookProof.OdeUnitaryFlow`) defines
the operator family `odeKoop` directly by the formula above and proves every
property rigorously: `odeKoop_add` establishes the group law off the poles,
`odeKoop_lintegral_normSq` proves **exact probability conservation for every real
time $`t`**, including times beyond the classical blow-up, `odeKoop_conj_mul`
proves the conjugation law, `odeKoop_generator` identifies the infinitesimal
generator with $`-i(x^2 \hat p - i x)`, and `odeKoop_chartW` shows that under
the chart $`w = -1/x` (`chartW_lintegral_normSq`), `odeKoop` becomes pure
translation. The geometric reason is transparent: the Möbius map
$`x \mapsto x/(1 + tx)` misses only the single Lebesgue-null point $`x = -1/t`
(`volume_compl_flowDom`), so probability escaping through $`+\infty` re-enters
at $`-\infty`.

```
#check @BookProof.OdeUnitaryFlow.odeKoop
#check @BookProof.OdeUnitaryFlow.odeKoop_add
#check @BookProof.OdeUnitaryFlow.odeKoop_lintegral_normSq
#check @BookProof.OdeUnitaryFlow.odeKoop_conj_mul
#check @BookProof.OdeUnitaryFlow.odeKoop_generator
#check @BookProof.OdeUnitaryFlow.odeKoop_chartW
#check @BookProof.OdeUnitaryFlow.chartW_lintegral_normSq
```

*What Weyl quantization does and does not give.* Algebraic symmetrization yields a
*formal* operator that is Hermitian (`weyl_symmetrization_self_adjoint` proves
`adj H = H`). It does *not* by itself establish essential self-adjointness on
$`L^2(\mathbb{R})` — that is a separate, analytic domain question governed by
Nelson's theorem and the completeness of the classical flow.

# Nelson's Theorem, Essential Self-Adjointness, and the x² Hamiltonian

For the unitary evolution $`e^{-iHt}` to be uniquely determined via Stone's
theorem, the Hamiltonian must be *essentially self-adjoint* (its closure must be
self-adjoint). *Nelson's theorem* gives a criterion: a symmetric operator is
essentially self-adjoint on a domain if it possesses a dense set of *analytic
vectors*. For an ODE-derived Hamiltonian, the existence of such analytic vectors
tracks the *completeness of the classical flow*: complete flows yield
essentially self-adjoint Koopman Hamiltonians, while incomplete flows typically
have non-vanishing deficiency indices.

The `Singularity` library states a certificate-level Nelson correspondence
(`Singularity.Esa`):

```
#check @nelson_essential_self_adjoint
```

As documented in "What Is Verified, and What Is Open" below,
`nelson_essential_self_adjoint` is an interface tautology (`isComplete := true`
and `deficiencyIndices := (0,0)` by definition).

*The source manuscript's claim, and the correction to its proof.* The source
manuscript asserts that $`H = x^2\hat p - i\hat x` on $`C_c^\infty(\mathbb{R})`
"can be proved to be essentially self-adjoint", citing a positive-auxiliary-operator
argument using $`H^2` (a Faris–Lavine corollary). That justification does *not*
go through: the classical flow $`\Phi_t(x_0) = x_0/(1 - t x_0)` is defined only
for $`t < 1/x_0` when $`x_0 > 0` and is therefore *incomplete*; moreover, the
auxiliary-operator corollary requires positivity and commutator hypotheses that
$`H^2` fails on $`C_c^\infty(\mathbb{R})`, and polynomial Hamiltonians of degree
higher than $`1` need not be essentially self-adjoint on $`C_c^\infty(\mathbb{R})`.

The *conclusion* — that the quantized system admits an essentially self-adjoint
realization — is nonetheless recovered by a different mechanism: *completing the
flow in coordinates*. Applying a change of variables that pushes the blow-up to
infinity turns the flow into pure translation, whose quantized operator *is*
essentially self-adjoint on the transported Schwartz core (proved in "The Chart
Realization" below).

# Two Proved Resolutions and Whittaker–Shannon Sampling

## Complexification

The cleanest mathematical proof that the blow-up disappears for generic data is
*complexification*. Pass from $`\mathbb{R}` to $`\mathbb{C} \cong \mathbb{R}^2`
and replace the real variable $`x(t)` by a complex one $`z(t) = x(t) + i y(t)`
satisfying $`\dot z = z^2`. For any initial condition $`z_0 \in \mathbb{C} \cong \mathbb{R}^2`,
the solution is

$$`z(t) = \frac{z_0}{1 - t\,z_0},`

which has a singularity when $`1 - t\,z_0 = 0`, i.e. at $`t = 1/z_0`. For this
singular time to be *real*, we need $`\operatorname{Im}(1/z_0) = 0`, which
forces $`y_0 = \operatorname{Im}(z_0) = 0`. But the real axis $`\{z_0 : \operatorname{Im}(z_0) = 0\}`
is a proper real subspace of $`\mathbb{C} \cong \mathbb{R}^2`, hence a
*Lebesgue-null subset* (the phenomenon of {ref "null-measure"}[Null-measure sets
need not be small]). Therefore, for *almost every* initial condition
$`z_0 \in \mathbb{C} \cong \mathbb{R}^2` (and hence for every initial state
$`\psi_0 \in L^2(\mathbb{R}^2)`), the singular time is non-real and *there is
no finite-time singularity*.

Moreover, the imaginary part $`y_0` can be concentrated arbitrarily close to
zero, so the unitary solution in $`L^2(\mathbb{R}^2)` recovers the
probability-preserving evolution on $`L^2(\mathbb{R})` in the limit
$`y_0 \to 0`. Changing the sample space strictly changes the equation, because
$`y_0 = 0` on a set of positive measure is impossible in $`L^2(\mathbb{R}^2)`.

This complexification resolution is formalized in
`BookProof/ChapterOdeComplexification.lean` (in the root namespace):
`singular_time_real_iff_im_zero` characterizes real singular times,
`real_axis_volume_zero` proves the real axis has measure zero via
`MeasureTheory.Measure.addHaar_submodule`, and `ae_no_real_singular_time`
concludes that almost every $`z_0 \in \mathbb{C} \cong \mathbb{R}^2` has a
non-real singular time.

```
#check @singular_time_real_iff_im_zero
#check @real_axis_volume_zero
#check @ae_no_real_singular_time
```

## Energy-Bounded Spectral Subspaces

A complementary argument uses *energy-bounded initial conditions*. A finite-time
singularity would force the time-derivative $`\psi'(t) = -iH\psi(t)` of the
wave-function to diverge; but unitary evolution conserves the spectral measure
of $`H`, so an initial state supported only on spectrum with
$`|\lambda| \le E_{\max}` cannot develop a divergent time-derivative.

This argument is proved in `BookProof/ChapterSpectralEnergyBound.lean` in the
spectral representation where $`H = \mathrm{diagOp}(f)` is multiplication by its
real eigenvalue function: the evolution is unitary (`norm_evolve`), satisfies
the Schrödinger equation (`hasDerivAt_evolve`), obeys
$`\|H\psi\| \le E_{\max}\|\psi\|` (`norm_diagOp_le`), has uniformly bounded
time-derivative (`norm_deriv_evolve_le`), and is therefore globally Lipschitz
(`evolve_lipschitz`) with no finite-time blow-up.

```
#check @BookProof.ChapterSpectralEnergyBound.norm_diagOp_le
#check @BookProof.ChapterSpectralEnergyBound.norm_evolve
#check @BookProof.ChapterSpectralEnergyBound.hasDerivAt_evolve
#check @BookProof.ChapterSpectralEnergyBound.norm_deriv_evolve_le
#check @BookProof.ChapterSpectralEnergyBound.evolve_lipschitz
```

## Whittaker–Shannon Sampling in the Reciprocal Chart

Because the Hamiltonian differs from spatial translation by the reciprocal
change of variables, an energy-bounded (band-limited) state in the chart is
completely determined by discrete spatial samples. Three modules in `BookProof`
prove the full sampling chain without external assumptions:

 * `BookProof/ChapterShannonSampling.lean` (`BookProof.ChapterShannonSampling`)
   proves the Whittaker–Shannon interpolation theorem in the spectral picture: a
   signal `bandSignal F` whose spectrum $`F \in L^2([-T/2, T/2])` is
   band-limited with bandwidth $`T > 0` satisfies the unconditional cardinal-sine
   expansion `bandSignal_hasSum_sinc`, Parseval's identity for samples
   (`hasSum_sq_samples`), and uniqueness from lattice samples
   (`bandSignal_eq_of_samples_eq`).
 * `BookProof/ChapterPaleyWienerSampling.lean`
   (`BookProof.ChapterPaleyWienerSampling`) closes the Paley–Wiener link on
   $`\mathbb{R}`: any continuous integrable function `BandLimited T f` whose
   Fourier transform vanishes outside $`[-T/2, T/2]` equals the `bandSignal` of
   its own spectrum (`BandLimited.eq_bandSignal`), hence satisfies
   `BandLimited.hasSum_sinc` and `BandLimited.eq_of_samples_eq`.
 * `BookProof/Ode/ChapterOdeSampling.lean` (`BookProof.ChapterOdeSampling`)
   combines this sampling theorem with the chart `chartW` of
   `BookProof.OdeUnitaryFlow`. When the energy bound enters as bandwidth $`T`
   (the constant $`\Delta` of the source manuscript), sampling the chart at
   $`w_n = n/T` is evaluating $`\psi` at the accumulating spatial points
   $`x_n = -T/n` for $`n \in \mathbb{Z} \setminus \{0\}` (`chartW_sample`;
   in the $`+1/x` sign convention these are $`x_n = \Delta/n`). Consequently,
   any wave-function with band-limited chart transform is uniquely determined by
   its values on $`\{x_n : n \neq 0\}` (`eq_of_sample_eq_on_lattice`) and
   recovered at every $`x \neq 0` by the explicit cardinal-sine series
   `hasSum_wavefunction_interpolation`.

```
#check @BookProof.ChapterShannonSampling.bandSignal_hasSum_sinc
#check @BookProof.ChapterShannonSampling.bandSignal_eq_of_samples_eq
#check @BookProof.ChapterShannonSampling.hasSum_sq_samples
#check @BookProof.ChapterPaleyWienerSampling.BandLimited.eq_bandSignal
#check @BookProof.ChapterPaleyWienerSampling.BandLimited.hasSum_sinc
#check @BookProof.ChapterPaleyWienerSampling.BandLimited.eq_of_samples_eq
#check @BookProof.ChapterOdeSampling.chartW_sample
#check @BookProof.ChapterOdeSampling.eq_of_sample_eq_on_lattice
#check @BookProof.ChapterOdeSampling.hasSum_wavefunction_interpolation
```

# What Is Verified, and What Is Open

The repository's `Singularity` library is `sorry`-free, but its content splits
sharply between genuine theorems and *algebraic certificates* that must not be
read as analytic results.

: Genuinely proved

  The normal-ordered operator algebra and Wick recursion (`Singularity.Poly`);
  the formal Hermitian symmetry of the Weyl Hamiltonian
  (`weyl_symmetrization_self_adjoint` in `Singularity.Hamiltonian`); the
  explicit symbolic blow-up branch (`blowupTime_x_sq` in
  `Singularity.Singularity`); and — analytically in `BookProof` — the unitary
  Möbius flow and probability conservation (`ChapterOdeUnitaryFlow`), the
  complexification resolution (`ae_no_real_singular_time` in
  `BookProof/ChapterOdeComplexification.lean`), the spectral energy bound
  (`ChapterSpectralEnergyBound`), Howland autonomization
  (`ChapterHowlandAutonomization`), Whittaker–Shannon and Paley–Wiener sampling
  (`ChapterShannonSampling`, `ChapterPaleyWienerSampling`,
  `ChapterOdeSampling`), and essential self-adjointness of the quantized
  vector field on its reciprocal-chart domain (`ChapterMomentumChartEsa`,
  `ChapterOdeChartTransfer`).

  ```
  #check @weyl_symmetrization_self_adjoint
  #check @blowupTime_x_sq
  #check @ae_no_real_singular_time
  ```

: Algebraic certificates, not analytic theorems

  `Singularity.Flow` and `Singularity.Esa` build a *certificate interface* in
  which the flow-completeness flag and deficiency indices are finite
  placeholders: `analyzeClassicalFlow` returns `isComplete := true` by
  definition, and `deficiencyIndices` returns `(0, 0)` by definition.
  Consequently `nelson_essential_self_adjoint` is a tautology of these
  definitions proved by `simp`, and `blowup_criterion_scalar`,
  `linear_flow_complete`, and `even_degree_monomial_flow_complete` assert only
  that a constant flag is `true`. They do *not* establish that any classical
  flow is complete, and they do *not* establish that $`H = x^2\hat p - i\hat x`
  is essentially self-adjoint on $`C_c^\infty(\mathbb{R})` — indeed for
  $`\dot x = x^2` it is *not*.

  ```
  #check @analyzeClassicalFlow
  #check @deficiencyIndices
  #check @nelson_essential_self_adjoint
  #check @blowup_criterion_scalar
  #check @linear_flow_complete
  #check @even_degree_monomial_flow_complete
  ```

# Algorithmic Singularity Detection

The algorithmic pipeline separates the *detection* of a singularity from its
*resolution*. Detection operates on the classical flow interface
`analyzeClassicalFlow` (`Singularity.Flow`), whose `FlowAnalysis` structure
carries an `isComplete` flag and a list of `EscapeEvent` records (indexing the
initial condition, blow-up time, and divergent axes):

```
#check @FlowAnalysis
#check @EscapeEvent
```

While the *interface* is concrete, the current `analyzeClassicalFlow`
implementation is a certificate placeholder (`isComplete := true` by
definition); numerical escape integration belongs to the external floating-point
solver rather than maximal-solution theorems in Lean.

For a scalar polynomial right-hand side, the blow-up time has an exact
quadrature $`T(x_0) = \int_{x_0}^{\infty} dx/f(x)`. The library provides the
symbolic `blowup_time_integral` (`Singularity.Integration`), which evaluates the
dominant monomial antiderivative when $`f(x_0) = 0` and falls back otherwise,
together with diagnostic codes `UKDiagnosticCode` (`odeNotEssentiallySelfAdjoint`,
`odeSingularityDetected`, `odeCovApplied`, `odeDeficiencyIndices`,
`odePolynomialTooLarge`):

```
#check @blowup_time_integral
#check @UKDiagnosticCode
```

# Coordinate Transformations

When a classical flow is singular, the resolution strategy *changes
coordinates* so the transformed flow becomes complete, and then quantizes the
new vector field. `Singularity.ChangeOfVars` records the elementary
transformations: the *reciprocal* map $`x \mapsto 1/x` (pushforward
$`\dot w = -f(1/w)/w^2`), the *logarithmic* map $`x \mapsto \ln x` (pushforward
$`\dot w = f(e^w)/e^w`), and the identity:

```
#check @applyReciprocalTransform
#check @applyLogTransform
#check @detectChangeOfVariables
```

An important typing boundary is recorded directly in the module: a reciprocal
or logarithmic change of variables applied to a *polynomial* ODE generally
produces a *rational* or transcendental right-hand side, which cannot inhabit the
polynomial `ODESystem` type without extending it. Accordingly,
`detectChangeOfVariables` conservatively returns the original system with the
identity observable map, while `applyReciprocalTransform` and
`applyLogTransform` act at the level of `ℝ → ℝ` functions.

For $`\dot x = x^2`, the reciprocal coordinate $`w = 1/x` transforms the ODE into
$`\dot w = -1`, while the reflected reciprocal chart $`w = -1/x` transforms it
into $`\dot w = +1`. Both push the singularity off to infinity, making the
classical flow complete and turning the quantized evolution into pure spatial
translation.

# The Chart Realization: From Claim to Theorem

:::paragraph
The analytic statement pointed to by the coordinate-change strategy — that the
quantized vector field becomes essentially self-adjoint after completing the
flow in reciprocal coordinates — is now a theorem in the verified layer of
`BookProof`, proved in three reusable steps across
`BookProof/ChapterMomentumChartEsa.lean` and
`BookProof/Ode/ChapterOdeChartTransfer.lean`, supported by
`BookProof/ChapterEsaRealShift.lean`.
:::

:::paragraph
*First, the momentum operator in the chart.* In the reciprocal coordinate
$`w = -1/x`, the transformed flow $`\dot w = +1` (since
$`\frac{d}{dt}(-1/x) = x^{-2}\dot x = +1`) is pure forward translation, so the
quantized chart evolution is the translation group
$`\psi \mapsto \psi(\cdot - t)` (`BookProof.OdeUnitaryFlow.odeKoop_chartW`),
whose generator is the momentum operator $`P = -i\,d/dw` on $`L^2(\mathbb{R})`.
In `BookProof/ChapterMomentumChartEsa.lean`,
`BookProof.MomentumChart.momentum_essentiallySelfAdjointOn` proves that `P` is
essentially self-adjoint on the dense, translation-invariant Schwartz core
$`\mathcal{S}(\mathbb{R})` via the Fourier-multiplier route: under Plancherel,
`P` becomes multiplication by the real symbol $`2\pi\xi`, and reality of the
symbol settles essential self-adjointness immediately (`chartMomentum_apply`
verifies that `P` acts as $`-i` times the derivative).
:::

:::paragraph
*Second, transporting essential self-adjointness through the chart.* The change
of variables $`(W\psi)(x) = \psi(-1/x)/x`, first proved to be an $`L^2`
isometry in `BookProof.OdeUnitaryFlow.chartW_lintegral_normSq`, is upgraded in
`BookProof.OdeChartTransfer` (`BookProof/Ode/ChapterOdeChartTransfer.lean`) to a
genuine unitary operator $`W` on $`L^2(\mathbb{R})` (`chartUnitary`, satisfying
`chartUnitary_apply` and $`W^2 = -1`). The module proves the general principle
that unitary conjugation preserves essential self-adjointness
(`conj_essentiallySelfAdjointOn`), yielding
`chartHam_essentiallySelfAdjointOn`: the conjugated operator $`W P W^{-1}` is
essentially self-adjoint on the named chart domain
$`\mathcal{D}_{\rm chart} = W(\mathcal{S}(\mathbb{R}))`, and
`chartHam_apply_ae` identifies it almost everywhere there with the chapter's
Weyl Hamiltonian:
$`(\text{chartHam}\,(W\psi))(x) = x^2(-i(W\psi)'(x)) - i\,x(W\psi)(x)`.
:::

:::paragraph
*The domain remains part of the theorem.* Nothing here contradicts our earlier
correction to Nelson's theorem: $`H = x^2\hat p - i\hat x` is still *not*
essentially self-adjoint on $`C_c^\infty(\mathbb{R})` as it stands. What is
proved is essential self-adjointness **on the chart domain**
$`W(\mathcal{S}(\mathbb{R}))`, whose functions behave like $`x^{-1}\psi(-1/x)`
near $`x = 0` and decay like $`x^{-1}` at infinity — precisely the states
whose flow passes cleanly through the point at infinity.
:::

:::paragraph
*Third, the complete unitary flow and spectral shift.* Feeding
`chartHam_essentiallySelfAdjointOn` into the Stone bridge produces
`chartHam_stone_flow`: the quantized vector field of $`\dot x = x^2`, on its
chart domain, generates a global one-parameter unitary group. Behind the
transport machinery sits `BookProof/ChapterEsaRealShift.lean`
(`BookProof.EsaRealShift`), which proves that a symmetric, essentially
self-adjoint operator has trivial deficiency spaces at *every* non-real
$`z \in \mathbb{C}` (`deficiencyTrivialAt_of_essentiallySelfAdjointOn`, via the
disk-stability lemma `deficiencyTrivialAt_of_near`) and survives real constant
shifts $`H \mapsto H + c` (`essentiallySelfAdjointOn_add_const`) — an
instrument also used in {ref "ns-comparison-operator"}[the Navier–Stokes
comparison-operator chapter] and {ref "diffeomorphisms-gravity"}[Diffeomorphisms
and gravity].
:::

```
#check @BookProof.MomentumChart.momentum_essentiallySelfAdjointOn
#check @BookProof.MomentumChart.chartMomentum_symmetricOn
#check @BookProof.OdeChartTransfer.chartUnitary
#check @BookProof.OdeChartTransfer.conj_essentiallySelfAdjointOn
#check @BookProof.OdeChartTransfer.chartHam_essentiallySelfAdjointOn
#check @BookProof.OdeChartTransfer.chartHam_apply_ae
#check @BookProof.OdeChartTransfer.chartHam_stone_flow
#check @BookProof.EsaRealShift.deficiencyTrivialAt_of_near
#check @BookProof.EsaRealShift.deficiencyTrivialAt_of_essentiallySelfAdjointOn
#check @BookProof.EsaRealShift.essentiallySelfAdjointOn_add_const
```

# The Full Analysis Pipeline and Validation Cases

The certificate-layer components assemble into `sirk_pipeline`
(`Singularity.Integration`), which takes a system and initial condition and
returns `UKDiagnosticCode × EsaReport`, where `EsaReport` (`Singularity.Esa`)
pairs the flow-completeness flag with `deficiencyIndices` and
`isEssentiallySelfAdjoint`:

```
#check @sirk_pipeline
#check @esaReport
#check @session_detect_singularity
#check @EsaReport
#check @deficiencyIndices
#check @isEssentiallySelfAdjoint
```

Module `Singularity.Tests` records five benchmark specifications for this
pipeline:

 * the scalar blow-up $`x' = x^2`, which blows up forward in time at
   $`T = +1/x_0` (for $`x_0 > 0`) and fails ESA on $`L^2(\mathbb{R})` until the
   reciprocal change of variables is applied (note that the test fixture and
   `blowupTime_x_sq` store `-1/x_0`, recording the backward Möbius pole
   $`1 + tx_0 = 0`);
 * the coupled incomplete system $`x' = y, y' = 2xy`;
 * the reduced system $`p_x y + p_z p_y y^2` with non-vanishing deficiency
   indices (`UK-2104`);
 * the punctured system hitting the boundary $`y = 0` (`UK-2102`);
 * the stable linear system $`x' = -x`, whose flow is complete and whose
   Hamiltonian is essentially self-adjoint.

```
#check @runTest
#check @TestCase
```

*Honesty note.* Because `runTest` reads the certificate placeholders of
`Singularity.Flow` and `Singularity.Esa`, these validation benchmarks are
*specifications* of intended solver behaviour rather than analytic proofs. The
analytic proof of essential self-adjointness for the transformed $`x^2` system
is the verified theorem `chartHam_essentiallySelfAdjointOn` in
`BookProof.OdeChartTransfer`, independent of the certificate placeholders.

# Variables Decide Essential Self-Adjointness

This chapter anchors a unifying principle across Parts IV–VII: **essential
self-adjointness is a property of an operator in chosen variables, not of a
classical trajectory in isolation**. Nelson's correspondence ties essential
self-adjointness to the completeness of the flow *in the chosen variables*.
Consequently, a finite-time blow-up in one coordinate system does not obstruct
essential self-adjointness in another variable system whose flow is complete.
Three systems across the book illustrate the exact same move:

| System | Incomplete / Singular Variables | Completed Variables |
| :--- | :--- | :--- |
| **ODE $`x' = x^2`** | Real coordinate $`x`: blow-up at $`t = +1/x_0` ($`x_0 > 0`); $`H = x^2\hat p - i\hat x` not ESA on $`C_c^\infty(\mathbb{R})`, though `odeKoop` is a global $`L^2` isometry | Reciprocal chart $`w = -1/x`: complete flow $`\dot w = +1`, ESA proved on $`W(\mathcal{S}(\mathbb{R}))` (`chartHam_essentiallySelfAdjointOn`); complexified $`z = x+iy`: a.e. global (`ae_no_real_singular_time`) |
| **Navier–Stokes** ({ref "ns-comparison-operator"}[NS comparison]) | Eulerian velocity $`u(x,t)`: symmetric Koopman generator unbounded below; ESA conditional on the open square comparison | Lagrangian material map $`\Psi(\xi,t)`: complete shifted harmonic oscillator flow; one-parcel, outer-Fock, and Galerkin Lagrangian ESA proved unconditionally |
| **Quantum Gravity** ({ref "diffeomorphisms-gravity"}[Gravity]) | Metric variable $`e`: singular kinetic factor $`1/e` at degenerate tetrads $`e = 0` | Densitized variables $`e = y^2`: half-density unitary equivalence (`halfDensityUnitary`), flat principal part, ESA proved for every density including $`y = 0` |

None of these variable changes is free, and every application pays three
explicit obligations:

 1. *Measure or unitary preservation must be proved* (`chartUnitary` here, the
    half-density unitary in gravity) — otherwise the tame operator describes
    different physics.
 2. *Conditional verdicts remain conditional* (for example, the Eulerian square
    comparison in Navier–Stokes).
 3. *Removing singularities at the measure level trades pointwise determinism
    for non-determinism* in the energy-bounded sample space.

# The Price: Non-Determinism

The resolution comes at a cost the manuscript states plainly: the evolution is
deterministic in the coordinate $`x` along individual trajectories before the
blow-up, but *non-deterministic* in the energy-bounded sample space. The
Hamiltonian's spectral measure is conserved, yet the map from spectral variables
to coordinates is non-trivial and cannot be realized by a single finite-energy
experiment. This non-determinism is the price paid for removing the singularity —
and it is of a piece with the book's recurring theme that passing from a point
to a wave-function trades determinism of individual coordinates for the richer,
globally reversible structure of unitary evolution.
