import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Starobinsky Scalaron: from Potential to Fock Space" =>
%%%
tag := "starobinsky-scalaron"
%%%

# Orientation and Status

:::paragraph
The scalaron chapter: the $`R + \alpha R^2` model end to end, from the
ghost-free scalar–tensor form to the essential self-adjointness of its
Hamiltonian on the continuum and its Fock-space reassembly. Read it after
{ref "qg-elimination"}[the quantum-gravity elimination] (which prepares the
vielbein variables) and alongside the operator toolbox of
{ref "second-quantization-esa"}[the transfer chapter]; the chapter is
deliberately explicit about where Kato–Rellich applies, where it fails, and how
the $`C_c^\infty` wall theorem closes the full exponential.
:::

:::paragraph
The route unfolds in five stages:
:::

 1. *Orientation, Potential, and Conformal Mode* — the ghost-free
    scalar–tensor identity, the non-negative Einstein-frame square potential
    $`V(\varphi)`, and what $`\alpha > 0` buys the conformal mode $`V_3(R_c)`.
 2. *The Full-Exponential Wall Dichotomy on $`C_c^\infty(\mathbb{R})`* —
    convexity for $`V \ge 0`, constant-shift and cutoff energy estimates for
    arbitrary smooth potentials bounded below, multi-fiber sums, semibounded
    energy forms, and the Weyl limit-circle obstruction when boundedness below
    or the kinetic sign fails.
 3. *Hermite Core vs. $`C_c^\infty` Core and Kato–Rellich Refutation* —
    well-definedness and potential-only essential self-adjointness on the
    Gauss–polynomial core, the quantitative refutation of Kato–Rellich for the
    exponential wall, the subquadratic window where Kato–Rellich succeeds, the
    canonical Friedrichs realization on the Hermite core, and graph-norm
    transfer to $`C_c^\infty`.
 4. *Strict Edge $`E_0 > 0`* — the constructive confinement bound for the
    full-exponential scalaron fiber and its Friedrichs transfer, contrasted with
    the unconditional constant-mass Fock gap chain.
 5. *Fock Reassembly and Scope vs. the Full Coupled Vielbein Record* —
    nested-Fock and multi-basis operator assembly, half-density and physical-sector
    identities, and the exact boundary separating fiber comparison models from
    the coupled $`R^2` vielbein record.

:::paragraph
The proofs live in `BookProof/Qg/` (`ChapterStarobinskyPotential.lean`,
`ChapterScalaronCoreEsa.lean`, `ChapterScalaronWallEsa.lean`,
`ChapterScalaronHermiteEsa.lean`, `ChapterScalaronEdge.lean`,
`ChapterScalaronFockEsa.lean`, `ChapterScalaronFockGapChain.lean`,
`ChapterVielbeinFiberFock.lean`, `ChapterQgHermiteCore.lean`,
`ChapterQgHermiteOscillatorEsa.lean`, `ChapterQgHermiteFriedrichs.lean`,
`ChapterQgOneParticleCcEsa.lean`, `ChapterQgCouplingDGammaSum.lean`,
`ChapterQgMultiHalfDensity.lean`, `ChapterQgDerivativeRealization.lean`,
`ChapterQgPhysicalSectorIdentity.lean`), the root `BookProof/` wall-dichotomy
modules (`ChapterWeakSecondDerivative.lean`, `ChapterWallEsaBddBelow.lean`,
`ChapterBddBelowWallEsa.lean`, `ChapterBddBelowFiberSumEsa.lean`,
`ChapterExpPotentialEsa.lean`, `ChapterWallEsaSemibounded.lean`,
`ChapterSchrodingerCutoffEsa.lean`, `ChapterWallDeficiencyObstruction.lean`,
`ChapterLimitCircleExample.lean`, `ChapterConformalFiberDeficiency.lean`,
`ChapterConformalSignFlip.lean`, `ChapterHalfLineLimitCircle.lean`), and the
`BookProof/Toolbox/` Friedrichs, Hermite, and differing-bases modules.
:::

# Why R + αR²

:::paragraph
The simplest modification of Einstein–Hilbert gravity that is both ghost-free and
capable of inflation is the Starobinsky action
$`f(R) = \tfrac{M^2}{2} R + \alpha R^2` with $`\alpha > 0`. The point of the
quadratic term is *regularization of the conformal mode*: pure general relativity,
whose conformal-mode gradient energy carries a negative sign, is unbounded below,
and the positive $`\alpha R^2` turns that unstable direction into a parabola
bounded below by $`-M^4/(16\alpha)`. This is the same conformal-mode stabilization
that the $`3+1` split of {ref "diffeomorphisms-gravity"}[the diffeomorphisms and
gravity chapter] meets at the level of the spatial metric.
:::

:::paragraph
The gauge fixing of record is carried out in the *vielbein* (frame) variables of
the TEGR / teleparallel formulation, not in metric variables. Fixing the globally
defined timelike vector to $`v^\mu = \delta^\mu_0` reduces the four-dimensional
Hamiltonian to a three-dimensional one whose first-order BRST constraint
algebra (diffeomorphisms, local Lorentz transformations, and global
translations) differs essentially from ADM — in particular there is no scalar
Hamiltonian constraint solved for the conformal-mode curvature $`R_c`.
Diffeomorphisms must preserve $`v^\mu = \delta^\mu_0`, so the ghosts of the
resulting BRST charge are constant along time and the charge retains the
functional form of the four-dimensional formalism
(`BookProof/Qg/ChapterQuantumGravityBrstCharge.lean`). With
$`\psi = 1 + 4\alpha R/M^2`, conformal-mode stabilization comes directly from
the non-negative potential $`U(\psi)e = \tfrac{M^4}{16\alpha}(\psi - 1)^2 e \ge 0`
for $`\alpha > 0`, paired with the 3D Weyl gauge fixing of the frame's time
component.
:::

:::paragraph
An alternative *metric-route* derivation — synchronous gauge $`N = 1, N^i = 0`,
the $`3+1` split $`R = R_3 + (K^2 - K_{ij}K^{ij})`, the conformal decomposition
$`R_c = \Omega^{-4}\bar R_c - 8\Omega^{-5}\bar\nabla^2\Omega`, and solving the
Hamiltonian constraint for $`R_c` — is what the densitized modules formalize as
a comparison chart, rather than the vielbein object of record. Because Starobinsky
is a function of the Ricci scalar $`R`, that metric route is self-contained in the
metric, whereas the vielbein formulation connects directly to the teleparallel
equivalence with general relativity ($`eR = eT + \text{divergence}`; see
{ref "baryon-asymmetry"}[the cosmology chapter]). Writing $`R = T + B` with the
boundary term $`B = 2\nabla_\mu T^\mu`, the $`R^2` action reads
$`\int e\,f(T + B)`: a functional of both the torsion scalar and its boundary
term, hence distinct from pure $`f(T)` gravity ($`f(T + B) \neq f(T)`). All
conclusions below depend only on $`R = T + B`, so the scalar–tensor reduction and
conformal-mode parabola are invariant under this choice of variables.
:::

# Reading the Enclosure Claims at Their Proved Scope

:::paragraph
Under the nested-Fock architecture of
{ref "second-quantization-esa"}[Second Quantization and Essential Self-Adjointness],
the outer Hamiltonian is $`H = d\Gamma(h)`, creation left and annihilation right,
where the one-particle operator $`h` retains the $`R^2` vielbein terms, the
exact exponential wall, and every interaction. Outer quadraticity requires no
Taylor truncation: a nonpolynomial inner $`h` still produces one creation and
one annihilation operator outside.
:::

:::paragraph
The scalaron core, wall, and edge theorems in Sections 2–4 address their defined
one-dimensional scalar fibers; `BookProof/Qg/ChapterQgFullEliminated.lean` and the
sector chapters supply defined coupled realizations. Each proved step stands on
its own explicit hypotheses: a harmonic scalaron mass is a local quadratic
comparison, and an exact-wall scalaron edge is a fiber result, neither of which
automatically transfers to an absolute lower bound or unitary equivalence for the
full coupled vielbein operator without a common core and term-by-term
intertwining (including all momentum-space convolutions; see
{ref "qg-elimination"}[the quantum-gravity elimination chapter]).
:::

# The Ghost-Free Scalar–Tensor Form

:::paragraph
With the auxiliary field $`\psi = 1 + 4\alpha R/M^2` and the potential
$`U(\psi) = \frac{M^4}{16\alpha}(\psi - 1)^2`, the identity
$`f(R) = \frac{M^2}{2}\psi R - U(\psi)` recasts $`R + \alpha R^2` gravity as a
*second-order* scalar–tensor theory: the would-be fourth-order mode is traded for
a genuine scalar, the scalaron, with a standard quadratic potential. There is no
Ostrogradsky ghost — the theory has exactly two propagating tensor degrees of
freedom plus the scalar.
:::

```
#check @BookProof.Starobinsky.fR_eq_scalarTensor
```

# The Einstein-Frame Potential: a Square

:::paragraph
In the Einstein frame the scalaron moves in the potential
$`V(\varphi) = \frac{M^4}{16\alpha}\bigl(1 - e^{-\sqrt{2/3}\,\varphi/M}\bigr)^2`.
Because it is *manifestly a square*, it is non-negative — the strongest form of the
correct (elliptic) sign — vanishes at $`\varphi = 0` (the flat Minkowski vacuum),
tends to the plateau $`M^4/(16\alpha)` at large field (the inflationary slow-roll
regime), and rises exponentially as $`\varphi \to -\infty` (the wall that keeps the
field on the plateau side).
:::

```
#check @BookProof.Starobinsky.starobinskyV_nonneg
#check @BookProof.Starobinsky.starobinskyV_zero
#check @BookProof.Starobinsky.starobinskyV_tendsto_plateau
#check @BookProof.Starobinsky.starobinskyV_tendsto_atBot_atTop
```

# The Conformal Mode and What α Buys

:::paragraph
In the densitized variables the spatial potential is the parabola
$`V_3(R_c) = \alpha\bigl(R_c - \frac{M^2}{4\alpha}\bigr)^2 - \frac{M^4}{16\alpha}`,
bounded below by $`-M^4/(16\alpha)` for $`\alpha > 0`. The contrast with
$`\alpha = 0` is the whole story: the linear theory is *not* bounded below, which is
exactly the conformal-mode instability. The completed-square identity exhibits the
regularization, and the mode-level operator inherits it uniformly: the gravity
fibre symbol $`(1/16)a_k^2 - (1/24)b_k^2 + V_k` with the Starobinsky potential
$`V_k = V_3(R_c k)` is essentially self-adjoint on its maximal domain.
:::

:::paragraph
An asymmetry worth stating before it bites: the *failure* and the *cure*
depend on $`\alpha` in opposite directions. The wrong-sign conformal kinetic
$`(1/24)\partial_y^2 \le 0` is a property of the base Einstein–Hilbert kinetic
term at $`\alpha = 0`, so the densitized d'Alembertian's lack of essential
self-adjointness holds for *both* plain GR and Starobinsky. What $`\alpha` buys
is the *cure*: the bounded-below potential $`V(\varphi) \ge 0` (or the
conformal-mode completed square $`V_3 \ge -M^4/(16\alpha)`) is what turns the
positive-kinetic reassembly into an essentially self-adjoint, bounded-below
operator, and that exists *only* for $`\alpha > 0` — at $`\alpha = 0` the
conformal mode's potential is the linear $`-(M^2/2)R_c`, unbounded below. Thus
the failure of the wrong-sign densitized operator is $`\alpha`-independent,
whereas essential self-adjointness of the physical reassembly is
$`\alpha`-dependent ($`\alpha > 0` only); plain GR fails on both counts.
:::

```
#check @BookProof.Starobinsky.confV_completed_square
#check @BookProof.Starobinsky.confV_ge
#check @BookProof.Starobinsky.confV_bddBelow
#check @BookProof.Starobinsky.confV_zero_alpha_tendsto_atBot
#check @BookProof.Starobinsky.qgR2Mode_potential_ge
#check @BookProof.Starobinsky.qgR2Mode_esa
```

# Multiplication by the Scalaron Potential on the Continuum

:::paragraph
The scalaron potential is *not* of temperate growth: it grows exponentially as
$`\varphi \to -\infty`, so the standard multiplication-operator theorem for
potentials of temperate growth on the Schwartz core does not apply. Moving to
the smaller — still dense — core $`C_c^\infty(\mathbb{R})` of smooth compactly
supported functions removes every growth restriction: multiplication by any
smooth real function preserves the core, and the deficiency argument (divide a
test bump by the nowhere-vanishing smooth function $`W - \bar z` at a non-real
$`z`) stays inside it.
:::

```
#check @BookProof.ScalaronEsa.ccDomain_dense
#check @BookProof.ScalaronEsa.smoothPotential_symmetric
#check @BookProof.ScalaronEsa.smoothPotential_deficiencyTrivial
#check @BookProof.ScalaronEsa.smoothPotential_essentiallySelfAdjoint
#check @BookProof.ScalaronEsa.contDiff_starobinskyV
#check @BookProof.ScalaronEsa.starobinskyV_not_hasTemperateGrowth
```

# The Full-Exponential Wall Dichotomy on the Compactly Supported Smooth Core

:::paragraph
Combining the kinetic term $`-d^2/dx^2` with the potential $`V` on
$`C_c^\infty(\mathbb{R})` faces the same obstacle: $`V(\varphi)` grows
exponentially as $`\varphi \to -\infty`, defeating temperate-growth and
relative-boundedness criteria. For smooth real potentials on the line, however,
the hypotheses that decide essential self-adjointness of $`-d^2/dx^2 + V` on
$`C_c^\infty(\mathbb{R})` form a sharp sign dichotomy: *boundedness below is
sufficient (with no growth bound above), while unboundedness below or a
wrong-sign kinetic term leads into the Weyl limit-circle obstruction.*
:::

## Non-Negative Potentials: Convexity

:::paragraph
When $`V \ge 0`, essential self-adjointness on $`C_c^\infty(\mathbb{R})`
follows from a classical convexity argument (`BookProof/ChapterWeakSecondDerivative.lean`
and `BookProof/Qg/ChapterScalaronWallEsa.lean`). A deficiency vector $`u` at
$`z = \pm i` satisfies $`u'' = (V - z)u` in the sense of distributions. Iterating
du Bois-Reymond's lemma against the double antiderivative of the right-hand side
identifies $`u` almost everywhere with a twice-differentiable classical solution
$`W` of $`W'' = (V - z)W`. Since $`\operatorname{Re} z = 0` and $`V \ge 0`,
:::

$$`(|W|^2)'' = 2\operatorname{Re}(\bar W W'') + 2|W'|^2 = 2\bigl(V|W|^2 + |W'|^2\bigr) \ge 0,`

:::paragraph
so $`|W|^2` is convex, non-negative, and integrable. Because any convex function
satisfies $`F(a - s) + F(a + s) \ge 2F(a)`, integrating over $`s \in [0, R]`
bounds $`2F(a)R` by $`\|W\|_{L^2}^2` for every $`R > 0`, forcing $`W \equiv 0`.
Both deficiency spaces are trivial, so $`-d^2/d\varphi^2 + V(\varphi)` is
essentially self-adjoint on $`C_c^\infty(\mathbb{R})` and generates a complete
unitary group $`e^{-itH}` by Stone's theorem.
:::

```
#check @BookProof.WeakSecondDeriv.ae_eq_affine_of_integral_deriv2_smul_eq_zero
#check @BookProof.WeakSecondDeriv.exists_ae_eq_doubleAntideriv_add_affine
#check @BookProof.WeakSecondDeriv.exists_deriv2_of_weak_eq
#check @BookProof.ScalaronWallEsa.eq_zero_of_convexOn_nonneg_integrable
#check @BookProof.ScalaronWallEsa.ode_solution_eq_zero
#check @BookProof.ScalaronWallEsa.wallHam
#check @BookProof.ScalaronWallEsa.wallHam_symmetricOn
#check @BookProof.ScalaronWallEsa.wallHam_essentiallySelfAdjoint
#check @BookProof.ScalaronWallEsa.starobinskyWall_esa
#check @BookProof.ScalaronWallEsa.starobinskyWall_stone_flow
```

## Bounded-Below Potentials: Constant Shift, Cutoff Energy Estimate, and Multi-Fiber Sums

:::paragraph
Two independent mechanisms extend essential self-adjointness from $`V \ge 0` to
every smooth potential $`V` that is merely *bounded below* (such as the
conformal-mode parabola $`V_3 \ge -M^4/(16\alpha)` or a shifted wall), still with
no upper growth condition:
:::

 * *Constant shift* (`BookProof/ChapterWallEsaBddBelow.lean`): adding a real
   constant $`c` is a bounded symmetric perturbation (`constOp`), and
   `BookProof.KatoRellich.essentiallySelfAdjointOn_add_bounded` preserves
   essential self-adjointness at relative bound zero. This immediately covers
   both the scalaron wall plus any smooth bounded-below addition
   (`scalaronPlus_esa`) and the harmonic oscillator plus any smooth bounded-below
   perturbation (`oscillatorPlus_esa`).
 * *Cutoff energy estimate* (`BookProof/ChapterBddBelowWallEsa.lean`): testing
   $`W'' = (V - z)W` against a scaled smooth bump $`\zeta_r(x) = g(x/r)` avoids
   convexity altogether. When $`V \ge -K`, the real part of the integrated
   identity gives the uniform cutoff kinetic bound
   $`\int \zeta_r^2 |W'|^2 \le (4M^2 + 2K)\|W\|^2`, and the imaginary part
   forces $`W \equiv 0` (`ode_solution_eq_zero_of_bddBelow`,
   `wallHam_essentiallySelfAdjoint_of_bddBelow`).
 * *Multi-fiber direct sums and classical cutoff route*:
   `BookProof/ChapterBddBelowFiberSumEsa.lean` glues an arbitrary family of such
   fibers into $`H = \oplus_i(-d^2/dx_i^2 + V_i)` on
   $`\ell^2(i:\iota, L^2(\mathbb{R}))` with no relative bound or comparison
   operator (`fiberSumHam_essentiallySelfAdjoint_of_bddBelow`,
   `fiberSumHam_semibounded`). Separately,
   `BookProof/ChapterSchrodingerCutoffEsa.lean` records the elementary
   Simader–Faris–Lavine cutoff estimate directly for classical solutions.

```
#check @BookProof.WallEsaBddBelow.constOp
#check @BookProof.WallEsaBddBelow.constOp_symmetric
#check @BookProof.WallEsaBddBelow.wallHam_add_const
#check @BookProof.KatoRellich.essentiallySelfAdjointOn_add_bounded
#check @BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow
#check @BookProof.WallEsaBddBelow.wallHam_stone_flow_of_bddBelow
#check @BookProof.WallEsaBddBelow.scalaronPlus_esa
#check @BookProof.WallEsaBddBelow.oscillatorPlus_esa
#check @BookProof.BddBelowWallEsa.ode_solution_eq_zero_of_bddBelow
#check @BookProof.BddBelowWallEsa.wallHam_essentiallySelfAdjoint_of_bddBelow
#check @BookProof.BddBelowFiberSumEsa.fiberSumHam_essentiallySelfAdjoint_of_bddBelow
#check @BookProof.BddBelowFiberSumEsa.fiberSumHam_stone_flow
#check @BookProof.BddBelowFiberSumEsa.fiberSumHam_semibounded
#check @BookProof.BddBelowFiberSumEsa.qgFiberSum_esa
#check @BookProof.SchrodingerCutoff.exists_scaled_cutoff
#check @BookProof.SchrodingerCutoff.schrodingerOp_symmetric
#check @BookProof.SchrodingerCutoff.cutoff_energy_core
#check @BookProof.SchrodingerCutoff.cutoff_energy_estimate
#check @BookProof.SchrodingerCutoff.l2_classical_solution_eq_zero
#check @BookProof.SchrodingerCutoff.schrodinger_exp_deficiency_trivial_I
#check @BookProof.SchrodingerCutoff.laplacian_deficiency_trivial
```

## The Exponential Wall Instance and Semibounded Energy Form

:::paragraph
Because every smooth bounded-below potential is covered, the prototypical
super-polynomial wall $`V(x) = e^x + e^{-x} = 2\cosh x \ge 2` yields an
unconditional essentially self-adjoint operator on $`C_c^\infty(\mathbb{R})` and
a unitary Stone group (`BookProof/ChapterExpPotentialEsa.lean`), even though no
Kato–Rellich criterion can reach it. Moreover, integrating by parts on
$`C_c^\infty(\mathbb{R})` splits the quadratic form into a non-negative
Dirichlet integral plus the potential integral,
$`\langle (-d^2/dx^2 + V)f, f\rangle = \int |f'|^2 + \int V|f|^2 \ge -c\|f\|^2`
whenever $`V \ge -c` (`BookProof/ChapterWallEsaSemibounded.lean`), providing the
exact semiboundedness required by the Hashimoto shift-invert solver.
:::

```
#check @BookProof.ExpPotentialEsa.contDiff_Vexp
#check @BookProof.ExpPotentialEsa.expPotential_esa
#check @BookProof.ExpPotentialEsa.expPotential_stone_flow
#check @BookProof.ExpPotentialEsa.coshPotential_esa
#check @BookProof.WallEsaSemibounded.SemiboundedBelowOn
#check @BookProof.WallEsaSemibounded.integral_conj_neg_deriv2_mul
#check @BookProof.WallEsaSemibounded.kinCcR_quadratic_form
#check @BookProof.WallEsaSemibounded.opCc_quadratic_form
#check @BookProof.WallEsaSemibounded.wallHamBddBelow_semibounded
#check @BookProof.ExpPotentialEsa.expPotential_semibounded
```

## The Limit-Circle Obstruction: Unbounded-Below Potentials and Wrong-Sign Kinetics

:::paragraph
The positive half of the dichotomy is sharp: potentials unbounded below — or
wrong-sign kinetic operators — cannot in general be rescued. The deficiency
space of $`-d^2/dx^2 + V` is isomorphic to the space of square-integrable
classical solutions of $`W'' = (V - z)W`
(`BookProof/ChapterWallDeficiencyObstruction.lean`), so failure of essential
self-adjointness reduces to exhibiting a nonzero $`L^2` solution:
:::

 * `BookProof/ChapterLimitCircleExample.lean` exhibits a smooth potential
   asymptotic to $`-x^4/4` in the Weyl limit-circle regime in both deficiency
   spaces (`lcV_not_essentiallySelfAdjoint`).
 * `BookProof/ChapterConformalFiberDeficiency.lean` shows that the wrong-sign
   conformal kinetic operator $`(1/24)\partial_y^2` paired with a *non-negative*
   $`R^2` exponential wall is *not* rescued by the wall
   (`cfV_not_essentiallySelfAdjoint`), with the exact sign bookkeeping recorded
   in `BookProof/ChapterConformalSignFlip.lean` (`wrongSignKinetic_esa_iff`).
 * `BookProof/ChapterHalfLineLimitCircle.lean` proves that even the free
   half-line kinetic operator at the degenerate-tetrad endpoint $`y = 0` is not
   essentially self-adjoint for either sign
   (`hlKin_not_essentiallySelfAdjointOn`, `hlKin_neg_not_essentiallySelfAdjointOn`).

:::paragraph
Together, these results show that the wrong-sign conformal direction is
structurally unstable with respect to essential self-adjointness, sharpening the
sign analysis of Section 1 into a complete dichotomy on $`C_c^\infty`.
:::

```
#check @BookProof.WallDeficiencyObstruction.deficiencyTrivialAt_iff_no_l2_solution
#check @BookProof.LimitCircleExample.lcV_not_essentiallySelfAdjoint
#check @BookProof.ConformalFiberDeficiency.cfV_not_essentiallySelfAdjoint
#check @BookProof.ConformalSignFlip.wrongSignKinetic_esa_iff
#check @BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn
#check @BookProof.HalfLineLimitCircle.hlKin_neg_not_essentiallySelfAdjointOn
```

# Hermite Core vs. Compactly Supported Smooth Core and Kato–Rellich Refutation

:::paragraph
While Section 2 settles essential self-adjointness of $`-d^2/dx^2 + V` on
$`C_c^\infty(\mathbb{R})` for every smooth bounded-below potential, numerical
implementations expand in the *Gauss–polynomial (Hermite) core*
$`p(x)e^{-\|x\|^2/4}`. It is therefore essential to determine exactly how the
Hamiltonian, multiplication by the exponential wall, Kato–Rellich perturbation
theory, and the Friedrichs extension behave on that Hermite core, and how
$`C_c^\infty` and the Hermite core compare.
:::

## Well-Definedness and Symmetry on the Hermite Core

:::paragraph
Every function in the *exponential growth class* $`|W(x)| \le C e^{c\|x\|}` —
which includes all polynomials as well as the Starobinsky exponential wall —
maps the Gauss–polynomial core into $`L^2(\mathbb{R}^d)`, because the Gaussian
tail dominates every exponential: $`e^{c|x|} \le e^{2c^2} e^{x^2/8}`. Since
differentiation also preserves the Gauss–polynomial core, $`H\psi = -\Delta\psi
+ W\psi` is well-defined and symmetric on the core in every dimension
(`BookProof/Qg/ChapterQgHermiteCore.lean`), including the reduced two-variable
potential $`V_3(R_c) + V(\varphi)`.
:::

```
#check @BookProof.QgHermiteCore.exp_abs_le_const_mul_exp_sq
#check @BookProof.QgHermiteCore.exp_abs_mul_gaussH_le
#check @BookProof.QgHermiteCore.tendsto_exp_abs_mul_gaussH_atTop
#check @BookProof.QgHermiteCore.expBounded_poly
#check @BookProof.QgHermiteCore.expBounded_starobinskyV
#check @BookProof.QgHermiteCore.memLp_mul_gaussPoly_of_expBounded
#check @BookProof.QgHermiteCore.hasDerivAt_gaussPoly
#check @BookProof.QgHermiteCore.memLp_hamiltonian_gaussPoly
#check @BookProof.QgHermiteCore.memLp_scalaronHamiltonian_gaussPoly
#check @BookProof.QgHermiteCore.integral_gaussPoly_mul
#check @BookProof.QgHermiteCore.gint_gaussPolyDeriv_antisymm
#check @BookProof.QgHermiteCore.gint_gaussPolyDeriv_two_symm
#check @BookProof.QgHermiteCore.integral_kinetic_symm
#check @BookProof.QgHermiteCore.integral_hamiltonian_symm
#check @BookProof.QgHermiteCore.integral_scalaronHamiltonian_symm
#check @BookProof.QgHermiteCore.exists_exp_bound_mvPolyEval
#check @BookProof.QgHermiteCore.memLp_mul_pgFun_of_expBounded
#check @BookProof.QgHermiteCore.expBounded_scalaronSectorPotential
#check @BookProof.QgHermiteCore.memLp_scalaronSectorPotential_mul_pgFun
```

## Multiplication by the Exponential Wall on the Hermite Core

:::paragraph
For the *potential multiplication operator alone*, essential self-adjointness on
the Gauss–polynomial core holds unconditionally in every dimension for any
continuous exponentially bounded real potential, including $`V(\varphi)` and
$`V_3(R_c) + V(\varphi)` (`BookProof/Qg/ChapterScalaronHermiteEsa.lean`). Even
though $`(W - z)w` need not lie in $`L^2` for a deficiency vector $`w`,
multiplying by $`e^{-\|x\|^2/4}` gives Gaussian exponential decay in every
moment, forcing the analytic Fourier transform of $`e^{-\|x\|^2/4}(W - z)w` to
vanish identically, whence $`w = 0`.
:::

```
#check @BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub
#check @BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay
#check @BookProof.ScalaronHermiteEsa.potCore_deficiencyTrivialAt
#check @BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint
#check @BookProof.ScalaronHermiteEsa.scalaronPot_essentiallySelfAdjoint
#check @BookProof.ScalaronHermiteEsa.scalaronSector_essentiallySelfAdjoint
#check @BookProof.ScalaronHermiteEsa.scalaronPot_stone_flow
#check @BookProof.ScalaronHermiteEsa.scalaronSector_stone_flow
```

## Why Kato–Rellich Cannot Be Used for the Exponential Wall

:::paragraph
Adding the kinetic term on the Gauss–polynomial core cannot be handled by
Kato–Rellich perturbation theory against either $`-\Delta` or the harmonic
oscillator $`-\Delta + x^2/4`, and the obstruction is quantitative
(`BookProof/Toolbox/ChapterHermiteExpWall.lean`). On the monomial family
$`\psi_N(x) = x^N e^{-x^2/4}`, both reference operators have at most cubic norm
growth $`O(N^2)\|\psi_N\|` (more precisely bounded by $`(N^2 + 1)\|\psi_N\|`),
whereas keeping the eighth-order term of the exponentially tilted Gaussian
moment shows that the scalaron wall's quadratic form and $`L^2` norm grow like
$`N^4` along $`\psi_N`. Because a quartic cannot be bounded by a cubic, no pair
of relative-boundedness constants $`(a, b)` exists at all. Moreover, the
Carleman flux criterion on Hermite amplitudes fails because the amplitudes grow
like $`e^{c\sqrt{N}}`, making $`\sum 1/A_N` converge. This is why essential
self-adjointness of $`-d^2/d\varphi^2 + V(\varphi)` was established on
$`C_c^\infty(\mathbb{R})` in Section 2 rather than via Kato–Rellich on the
Hermite core.
:::

```
#check @BookProof.HermiteExpWall.quadForm_scalaron_ge
#check @BookProof.HermiteExpWall.l2_scalaron_ge
#check @BookProof.HermiteExpWall.l2_kin_le
#check @BookProof.HermiteExpWall.l2_osc_le
#check @BookProof.HermiteExpWall.not_relatively_bounded_of_cubic
#check @BookProof.HermiteExpWall.scalaronV_not_kinetic_relativelyBounded
#check @BookProof.HermiteExpWall.scalaronV_not_oscillator_relativelyBounded
```

## What Kato–Rellich Can Reach: Quadratically Dominated Potentials

:::paragraph
Away from the exponential wall, Kato–Rellich against the harmonic Hamiltonian
$`H_0 = -\Delta + \|x\|^2/4` is sharp (`BookProof/Toolbox/ChapterHermiteQuadraticEsa.lean`).
Using the anticommutator identity $`\{-\Delta, W\} = -\Delta W + 2\sum_j(-\partial_j)W\partial_j`,
the harmonic potential itself has relative bound $`1` against $`H_0`:
$`\|W\psi\|^2 \le \|H_0\psi\|^2 + \tfrac{d}{2}\|\psi\|^2`. Consequently, every
continuous potential $`U` with $`|U(x) - \|x\|^2/4| \le A\|x\|^2 + C\|x\| + B`
and $`4A < 1` is essentially self-adjoint on the fixed width-one Gauss core.
This covers linear perturbations, scaled oscillators $`-\Delta + \lambda\|x\|^2/4`
for $`\lambda \in (0, 2)`, the conformal mode $`V_3(R_c)` for $`0 < \alpha < 1/2`,
and the harmonic approximation $`V_3(R_c) + \mu\varphi^2` of the two-variable
sector for $`0 < \alpha < 1/2` and $`0 < \mu < 1/2` (i.e. $`M^2 < 12\alpha` at
$`\mu = M^2/(24\alpha)`).
:::

```
#check @BookProof.HermiteQuadraticEsa.gaussInt_anticommutator
#check @BookProof.HermiteQuadraticEsa.norm_sq_harmPoly_mul_le
#check @BookProof.HermiteQuadraticEsa.norm_harmPoly_mul_le
#check @BookProof.HermiteQuadraticEsa.harmonic_add_subquadratic_essentiallySelfAdjoint
#check @BookProof.HermiteQuadraticEsa.harmonic_add_subquadratic_stone_flow
#check @BookProof.HermiteQuadraticEsa.quadraticGrowth_essentiallySelfAdjoint
#check @BookProof.HermiteQuadraticEsa.harmonic_add_linearGrowth_essentiallySelfAdjoint
#check @BookProof.HermiteQuadraticEsa.scaledHarmonic_essentiallySelfAdjoint
#check @BookProof.HermiteQuadraticEsa.confW
#check @BookProof.HermiteQuadraticEsa.confV_essentiallySelfAdjoint
#check @BookProof.HermiteQuadraticEsa.confV_stone_flow
#check @BookProof.HermiteQuadraticEsa.sectorQuadW
#check @BookProof.HermiteQuadraticEsa.sectorQuad_essentiallySelfAdjoint
#check @BookProof.HermiteQuadraticEsa.sectorQuad_stone_flow
#check @BookProof.HermiteQuadraticEsa.tendsto_starobinskyV_div_sq
#check @BookProof.HermiteQuadraticEsa.sectorHarmonicApprox_essentiallySelfAdjoint
```

## The Canonical Friedrichs Realization on the Hermite Core

:::paragraph
Even where Kato–Rellich fails on the Gauss–polynomial core (as for the
exponential wall), the symmetry and semiboundedness proved above —
$`\langle \psi, (-\Delta + W)\psi\rangle = \sum_j \|D_j\psi\|^2 + \langle\psi, W\psi\rangle \ge c\|\psi\|^2`
whenever $`W \ge c` — unconditionally yield a *Friedrichs self-adjoint
extension* on the Hermite core (`BookProof/Qg/ChapterQgHermiteFriedrichs.lean`).
For the harmonic oscillator plus any bounded continuous perturbation, the Hermite
eigenbasis also yields essential self-adjointness directly
(`BookProof/Qg/ChapterQgHermiteOscillatorEsa.lean`).
:::

:::paragraph
Moreover, `BookProof/Toolbox/ChapterFriedrichsCanonical.lean` characterizes why
the Friedrichs extension is canonical even on a core where essential
self-adjointness is not established via Kato–Rellich: among all self-adjoint
extensions of $`H` whose operator domain lies inside the energy form domain
$`Q(H)`, the Friedrichs operator is *unique* (`friedrichs_unique_selfAdjoint`,
and `semibounded_friedrichs_unique` for semibounded shifts). Notice how this
complements Section 2 cleanly: essential self-adjointness of $`-d^2/d\varphi^2 + V`
with the exponential wall is proved on $`C_c^\infty(\mathbb{R})`, while on the
Gauss–polynomial Hermite core (where $`V` is not relatively bounded) the
Hamiltonian has a unique self-adjoint realization inside its energy form domain.
The hyperbolic conformal-mode kinetic question remains separate and is resolved
only in the indefinite-signature Fock / flat-transfer framework of
{ref "diffeomorphisms-gravity"}[the diffeomorphisms and gravity chapter].
:::

```
#check @BookProof.QgHermiteFriedrichs.coreD
#check @BookProof.QgHermiteFriedrichs.kinPoly
#check @BookProof.QgHermiteFriedrichs.gaussInt_coreD
#check @BookProof.QgHermiteFriedrichs.gaussInt_kinPoly
#check @BookProof.QgHermiteFriedrichs.hamCore
#check @BookProof.QgHermiteFriedrichs.hamCore_symmetricOn
#check @BookProof.QgHermiteFriedrichs.re_gaussInt_kinPoly_self
#check @BookProof.QgHermiteFriedrichs.hamCore_quadForm_ge
#check @BookProof.QgHermiteFriedrichs.hasDerivAt_pgFun_coord
#check @BookProof.QgHermiteFriedrichs.hermiteCore_friedrichs_extension
#check @BookProof.QgHermiteFriedrichs.hermiteCore_friedrichs_extension_of_nonneg
#check @BookProof.QgHermiteFriedrichs.qgOneParticleHermite_friedrichs
#check @BookProof.QgHermiteFriedrichs.qgOneParticleSector_friedrichs
#check @BookProof.QgHermiteOscillator.deficiencyTrivialAt_of_eigenbasis
#check @BookProof.QgHermiteOscillator.essentiallySelfAdjointOn_of_eigenbasis
#check @BookProof.QgHermiteOscillator.kinPoly_add_harmPoly
#check @BookProof.QgHermiteOscillator.crePoly_annPoly_hermiteMv
#check @BookProof.QgHermiteOscillator.harmCore_hermiteMvLp
#check @BookProof.QgHermiteOscillator.harmonicCore_essentiallySelfAdjoint
#check @BookProof.QgHermiteOscillator.harmonicCore_stone_flow
#check @BookProof.QgHermiteOscillator.potCore_symmetricOn
#check @BookProof.QgHermiteOscillator.norm_potLp_le
#check @BookProof.QgHermiteOscillator.hamCore_add_potential
#check @BookProof.QgHermiteOscillator.harmonic_add_bounded_essentiallySelfAdjoint
#check @BookProof.FriedrichsCanonical.formDomain
#check @BookProof.FriedrichsCanonical.friedrichsDomain
#check @BookProof.FriedrichsCanonical.friedrichsOp
#check @BookProof.FriedrichsCanonical.dom_le_formDomain
#check @BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain
#check @BookProof.FriedrichsCanonical.friedrichsOp_isPositiveSelfAdjointExtension
#check @BookProof.FriedrichsCanonical.friedrichs_canonical
#check @BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint
#check @BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical
#check @BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique
#check @BookProof.FriedrichsCanonical.semiboundedFriedrichsOp
#check @BookProof.FriedrichsCanonical.semiboundedFriedrichsOp_isSemiboundedSelfAdjointExtension
#check @BookProof.FriedrichsCanonical.semibounded_friedrichs_unique
#check @BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical
#check @BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_unique
#check @BookProof.FriedrichsCanonical.unbounded_friedrichs_canonical_example
```

## Graph-Norm Transfer to the Compactly Supported Core

:::paragraph
Neither $`C_c^\infty(\mathbb{R}^d)` nor the Gauss–polynomial core sits inside the
other, so transferring essential self-adjointness from the Gauss core to
$`C_c^\infty(\mathbb{R}^d)` uses *graph-norm approximation*
(`BookProof/Qg/ChapterQgOneParticleCcEsa.lean`). Multiplying a Gauss-core vector
$`\psi` by a scaled smooth bump $`\chi_R(x) = \chi(x/R)` gives
$`\|(-\Delta + W)(\chi_R\psi) - (-\Delta + W)\psi\|_{L^2} \to 0` as
$`R \to \infty` (`exists_cc_graph_approx`). Hence every quadratically dominated
one-particle and $`n`-particle Hamiltonian (and its finite-particle Fock sum)
is essentially self-adjoint on $`C_c^\infty` as well. For the full exponential
wall itself, Section 2 proves essential self-adjointness on
$`C_c^\infty(\mathbb{R})` directly, bypassing the Hermite core altogether.
:::

```
#check @BookProof.QgOneParticleCc.deficiencyTrivialAt_of_graphApprox
#check @BookProof.QgOneParticleCc.essentiallySelfAdjointOn_of_graphApprox
#check @BookProof.QgOneParticleCc.ccHam
#check @BookProof.QgOneParticleCc.ccHam_symmetricOn
#check @BookProof.QgOneParticleCc.exists_cut_derivative_bounds
#check @BookProof.QgOneParticleCc.exists_cc_graph_approx
#check @BookProof.QgOneParticleCc.ccHam_essentiallySelfAdjoint_of_core
#check @BookProof.QgOneParticleCc.qgOneParticleCc_esa
#check @BookProof.QgOneParticleCc.qgOneParticleCc_stone_flow
#check @BookProof.QgOneParticleCc.confVCc_esa
#check @BookProof.QgOneParticleCc.sectorQuadCc_esa
#check @BookProof.QgOneParticleCc.qgNParticleCc_esa
#check @BookProof.QgOneParticleCc.qgFock
#check @BookProof.QgOneParticleCc.qgFockCore
#check @BookProof.QgOneParticleCc.qgFockHam
#check @BookProof.QgOneParticleCc.qgFockCc_esa
#check @BookProof.QgOneParticleCc.qgFockCc_stone_flow
```

# Strict Edge E₀ > 0: Full-Exponential Fiber vs. Constant-Mass Fock Chain

:::paragraph
With essential self-adjointness and semiboundedness established for the
full-exponential scalaron fiber $`h_\psi = -d^2/d\varphi^2 + V(\varphi)` (or
$`-\tfrac12 d^2/d\varphi^2 + V(\varphi)` after rescaling $`\varphi = \sqrt2\,x`),
the next question is whether the one-particle fiber has a *strictly positive
energy edge* $`E_0 > 0`. `BookProof/Qg/ChapterScalaronEdge.lean` proves this
unconditionally with no Taylor truncation:
:::

 * `starobinskyV_lt_shelf_bounded` shows that for any working threshold
   $`0 < c < K = M^4/(16\alpha)` below the inflationary plateau, the sublevel
   set $`\{V < c\}` is contained in the explicit bounded interval $`[-A, B]`
   with $`A = \ln(1 + \sqrt{c/K})/a`, $`B = -\ln(1 - \sqrt{c/K})/a`, and
   $`a = \sqrt{2/3}/M`.
 * `edge_sup_sq_le` establishes the elementary one-dimensional bound
   $`\|f(x)\|^2 \le \delta\int|f|^2 + \delta^{-1}\int|f'|^2` on $`C_c^\infty`,
   and `edge_energy_bound` combines the kinetic cost inside $`[-A, B]` with the
   potential floor $`c` outside it into a strict positive lower bound
   $`E_0 = \min(E_{\rm kin}, E_{\rm mass}) > 0` (`starobinskyEdge_form_gap`).
 * Because the fiber's Friedrichs extension has continuous spectrum above the
   plateau $`M^4/(16\alpha)` (so no orthonormal eigenbasis exists), the
   *eigenbasis* finite-mode $`d\Gamma` lift does not apply directly to this
   fiber — *however*, `BookProof/ChapterSecondQuantizationFriedrichs.lean`
   (`hbosonic_dGamma_friedrichs_eq_closure`,
   `gammaBosonic_stoneU_eq_friedrichs_stoneU`) now supplies an unconditional
   outer Friedrichs and unitary-flow lift
   $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` with *no eigenbasis
   hypothesis* (`QG-1`). Meanwhile, `scalaronEdge_friedrichs_gap` transports the
   strict bound $`E_0 > 0` to the positive self-adjoint Friedrichs extension
   selected by the Hashimoto shift-invert scheme at $`\gamma = 1`.

```
#check @BookProof.ScalaronEdge.starobinskyV_lt_shelf_bounded
#check @BookProof.ScalaronEdge.edge_sup_sq_le
#check @BookProof.ScalaronEdge.edge_energy_bound
#check @BookProof.ScalaronEdge.starobinskyEdge_form_gap
#check @BookProof.ScalaronEdge.scalaronEdge_friedrichs_gap
```

## Full-Fock Outer Lift, Sub-Plateau Bound State, and Confining Excitation Gap (`QG-1`, `QG-3`)

:::paragraph
Two new modules complete the scalaron fiber story at the full nested-Fock and
excitation-gap levels, audited together in `Work/QgFormalizationAudit.lean`
(*26/26* declarations strictly `[propext, Classical.choice, Quot.sound]`):
:::

 * *Unconditional full-Fock outer lift and PVM (`QG-1`, `BookProof/Qg/ChapterQgMomCont.lean`):*
   because `BookProof/ChapterSecondQuantizationFriedrichs.lean` requires no
   eigenbasis, the unmodified Einstein-frame operator `starobinskyEdgeHam M alpha`
   (including its continuous spectrum above the plateau $`K = M^4/(16\alpha)`)
   lifts directly to `hbosonicFock scalaronIPSpace` with exact Friedrichs and
   unitary-flow conservation $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` and
   vacuum-fixing Borel PVM `(qgScalaronOuterPvm).p {0} = vacuumProj`.
 * *Sub-plateau bound state (`QG-3a`, `BookProof/Qg/ChapterQgScalaronExcitationGap.lean`):*
   for $`M > 0`, $`\alpha > 0` in the physical regime $`8 e \alpha < 3 M^6`, the
   shifted Gaussian trial state $`\psi_{\sigma,\varphi_0}` with
   $`\sigma = a^2/2`, $`\varphi_0 = 3/(2a)`, $`a = \sqrt{2/3}/M` has exact
   Rayleigh quotient $`K - (K e^{-1} - a^2/4) < K`. Smooth compactly supported
   cutoffs produce a unit vector in `ccDomain ℝ` — hence in the Friedrichs domain
   of unmodified `starobinskyEdgeHam M alpha` — strictly below the continuum
   plateau $`M^4/(16\alpha)` (`starobinsky_ground_lt_plateau`), witnessed
   concretely at $`M = 1, \alpha = 1/12` (`starobinsky_ground_lt_plateau_benchmark`).
   (Honest boundary: the exact Morse threshold is $`\sqrt{K}/a > 1/2`, i.e.,
   $`\alpha < 3M^6/8`; closing the factor $`e` sharpness margin stays in `QG-7`.)
 * *Confining discrete excitation gap (`QG-3b`, `BookProof/Qg/ChapterQgScalaronExcitationGap.lean`):*
   adding any quadratic IR confinement $`c\varphi^2` ($`c > 0`) to
   `scalaronW M alpha` makes the Friedrichs resolvent compact via
   `isCompactOperator_formExt_of_quadOp_le`, yielding a finite-dimensional ground
   eigenspace $`E_0` and a strict discrete excitation gap $`\delta > 0` on
   $`E_0^\perp \cap \operatorname{dom}(A)` (`qgConfiningScalaron_exists_excited_form_gap`).

```
#check @BookProof.QgMomCont.scalaronPosSymOp_dense
#check @BookProof.QgMomCont.scalaron_dGamma_friedrichs_eq_closure
#check @BookProof.QgMomCont.scalaron_outerStoneFlow_eq_gammaBosonic
#check @BookProof.QgMomCont.qgScalaronOuterPvm_vacuum_fixed
#check @BookProof.QgScalaronExcitationGap.starobinsky_ground_lt_plateau
#check @BookProof.QgScalaronExcitationGap.starobinsky_ground_lt_plateau_benchmark
#check @BookProof.QgScalaronExcitationGap.qgConfiningScalaron_exists_excited_form_gap
```

:::paragraph
By contrast, if the scalaron sector is modelled in its small-field harmonic
approximation by the constant one-particle energy $`m = 1/\sqrt{12\alpha}`, then
`BookProof/Qg/ChapterScalaronFockGapChain.lean` turns the abstract Fock gap chain
into an *unconditional theorem*: `constOnePart_quadForm` makes the
one-particle form gap an identity $`m\|x\|^2`, `const_fock_gap` and
`const_fock_mass_gap` establish $`d\Gamma(m\cdot 1)\Omega = 0` and a strict
spectral gap $`m` above the outer vacuum (`scalaron_fock_mass_gap`),
`const_fock_gap_of_field_perturbation` preserves a surviving gap
$`m - 2\|f\| > 0` under small linear field couplings $`\Phi(f)`, and
`const_fock_cubic_quartic_bounded_below` preserves boundedness below when cubic
and normal-ordered quartic mode couplings are added. As the module's boundary
states plainly, reducing the full $`R^2` vielbein operator to this constant mass
$`m` is a modelling assumption, not a theorem of the full coupled theory.
:::

```
#check @BookProof.ScalaronFockGapChain.constOnePart_quadForm
#check @BookProof.ScalaronFockGapChain.const_fock_gap
#check @BookProof.ScalaronFockGapChain.const_fock_mass_gap
#check @BookProof.ScalaronFockGapChain.const_fock_gap_of_field_perturbation
#check @BookProof.ScalaronFockGapChain.const_fock_cubic_quartic_bounded_below
#check @BookProof.ScalaronFockGapChain.scalaron_fock_mass_gap
```

:::paragraph
*Four-tier mass-gap hierarchy for Starobinsky $`R^2` gravity.* Mirroring
{ref "quantization-time-evolution"}[Yang–Mills quantization], keep four levels
strictly separated: (1) *Tier 1* — empty outer vacuum $`\Omega_{\mathrm{out}}`
($`d\Gamma(h)\Omega_{\mathrm{out}} = 0`); (2) *Tier 2* — unshifted one-particle
floor $`E_0 > 0` (`starobinskyEdge_form_gap`, proved for the exact exponential
wall with no Taylor truncation, now lifted unconditionally to `hbosonicFock` in
`QG-1`); (3) *Tier 3* — physical 1-Universe excitation results proved in
`ChapterQgScalaronExcitationGap.lean` (`QG-3`): a bound state strictly below the
plateau $`M^4/(16\alpha)` under $`8 e \alpha < 3 M^6` (`QG-3a`, with exact Morse
sharpness $`\sqrt{K}/a > 1/2` remaining open in `QG-7`) and a compact-resolvent
discrete excitation gap for the $`c\varphi^2`-confined scalaron (`QG-3b`); and
(4) *Tier 4* — the full indefinite-signature dynamical-$`e` coupled QG spectrum
(`-P²/(24e)` + constraints, *open* in `QG-7`). Neither Tier 2 nor the
constant-mass comparison `scalaron_fock_mass_gap` proves Tier 3 or Tier 4.
:::

# Fock Reassembly and Scope vs. the Full Coupled Vielbein Record

:::paragraph
Under the nested-Fock recursion of
{ref "second-quantization-esa"}[Second Quantization and Essential Self-Adjointness]
and the Fourier elimination of {ref "fourier-elimination"}[the Fourier-elimination
chapter], the outer Hamiltonian is quadratic in the outer creation and
annihilation ladders $`H = d\Gamma(h)`, while the full Einstein-frame
exponential wall and all vielbein interactions reside inside the inner
one-particle operator $`h` without generating higher outer vertices. In
particular, whenever a model is written as a finite decoupled tensor sum
$`h = \bigoplus_\ell h_\ell`, `BookProof.TensorSumChain.chain_esa` supplies
essential self-adjointness automatically; coupled models with cross terms
require their own Faris–Lavine or direct-sum analysis.
:::

:::paragraph
At the nested-Fock level, `BookProof/Qg/ChapterScalaronFockEsa.lean` proves
essential self-adjointness and Stone unitary flow sector by sector for the
gauge-fixed $`R + \alpha R^2` potential $`\sum_j (V_3(R_{c,j}) + V(\varphi_j))`
(bounded below by $`-n M^4/(16\alpha)` on the $`n`-particle sector).
Specifically for the vielbein/TEGR fiber list — $`d` harmonic shear fibers with
frequencies $`\omega_i` plus one full-exponential Starobinsky scalaron fiber per
quantum — `BookProof/Qg/ChapterVielbeinFiberFock.lean` proves essential
self-adjointness, Stone flow, and the uniform lower bound `0` for the
many-body potential operator (`vielbeinFock_esa`, `vielbeinFock_potential_ge`),
identifying the scalaron coordinate with `starobinskyV` verbatim
(`vielbeinManyPotential_scalaron_fiber`).
:::

```
#check @BookProof.ScalaronFock.nestedCore_dense
#check @BookProof.ScalaronFock.fockSmoothPotential_esa
#check @BookProof.ScalaronFock.fockSmoothPotential_stone_flow
#check @BookProof.ScalaronFock.contDiff_qgManyPotential
#check @BookProof.ScalaronFock.qgManyPotential_ge
#check @BookProof.ScalaronFock.qgManyPotential_esa
#check @BookProof.ScalaronFock.qgManyPotential_one
#check @BookProof.ScalaronFock.qgScalaronFock_esa
#check @BookProof.ScalaronFock.qgScalaronFock_stone_flow
#check @BookProof.VielbeinFock.vielbeinManyPotential_scalaron_fiber
#check @BookProof.VielbeinFock.vielbeinFock_symmetric
#check @BookProof.VielbeinFock.vielbeinFock_esa
#check @BookProof.VielbeinFock.vielbeinFock_stone_flow
#check @BookProof.VielbeinFock.vielbeinFock_potential_ge
```

:::paragraph
Several supporting operator theorems remove standing structural obstacles along
the coupled and multi-sector assembly:
:::

 * *Differing-bases Fock sums* (`BookProof/Toolbox/ChapterFockDifferingBasesEsa.lean`,
   `BookProof/Qg/ChapterQgCouplingDGammaSum.lean`): a sum of one-particle
   Hermitian operators presented in differing eigenbases is essentially
   self-adjoint on the finite-particle core whenever coupling amplitudes are
   $`\ell^1` (`spectralFamily_essentiallySelfAdjointOn_core`,
   `sumOfTwo_essentiallySelfAdjointOn_core`), and finite coupling sums collapse
   into a single $`d\Gamma` (`dGamma_finsetSum_col`).
 * *Multi-dimensional half-density unitary and physical-sector identities*
   (`BookProof/Qg/ChapterQgMultiHalfDensity.lean`,
   `BookProof/Qg/ChapterQgDerivativeRealization.lean`,
   `BookProof/Qg/ChapterQgPhysicalSectorIdentity.lean`): `multiHalfDensityUnitary`
   extends the Jacobian unitary $`L^2((0,\infty)\times X, de\otimes\mu) \simeq
   L^2((0,\infty)\times X, 2y\,dy\otimes\mu)` to the full field space,
   `eval_eq_of_fixed_of_comp_eq` executes the concrete $`E = \partial e`
   derivative-variable substitution on the 84-dimensional tetrad algebra, and
   `lagrange_term_zero_of_fixing` verifies that the Lagrange-multiplier constraint
   terms vanish on the physical sector.

```
#check @BookProof.FockDifferingBases.spectralFamily_essentiallySelfAdjointOn_core
#check @BookProof.FockDifferingBases.sumOfTwo_essentiallySelfAdjointOn_core
#check @BookProof.QgCouplingDGammaSum.dGamma_finsetSum_col
#check @BookProof.QgMultiHalfDensity.multiHalfDensityUnitary
#check @BookProof.QgDerivativeRealization.eval_eq_of_fixed_of_comp_eq
#check @BookProof.QgPhysicalSectorIdentity.lagrange_term_zero_of_fixing
```

:::paragraph
*Honest scope vs. the full coupled vielbein record.* Reading the whole
construction at its proved boundaries keeps four distinct layers cleanly
separated:
:::

 1. *The full coupled record* is the 3D gauge-fixed Hamiltonian
    `qg3DHamiltonian` (`BookProof/Qg/ChapterQuantumGravity3DGauge.lean`) with its
    Weyl-ordered cross terms, together with the nine-component Fourier-eliminated
    coupled operator `qgElimFullModes` (`BookProof/Qg/ChapterQgFullEliminated.lean`)
    and `qgFullModes` (`BookProof/Qg/ChapterQgSymmetricSector.lean`), which
    retain the *exact* exponential wall and all scalaron–vielbein interactions
    inside $`h`. Essential self-adjointness of `dΓ(h)` is proved for these
    coupled operators, while their combined coupled spectrum and mass-gap
    problem remain open. (Numerically, `qg_starobinsky_vielbein_full_sirk`
    currently runs legacy forward-product SIRK *without* emitting a certificate;
    only the wall-free `qg3d_full_operator_sirk` emits `qg3d_full_bands.ndjson`.
    Migrating the coupled full-exponential model to `JointKrylovMethod::ShiftInvert`
    with exact IEEE-754 dyadic certificates is `QGN-1`–`QGN-2` in
    `unfer/docs/QG_STAROBINSKY_PLAN.md`.)
 2. *The full-exponential scalaron fiber* (`starobinskyWall_esa`,
    `starobinskyEdge_form_gap`, `scalaronEdge_friedrichs_gap`) proves essential
    self-adjointness, semiboundedness, and a strict positive one-particle edge
    $`E_0 > 0` (Tier 2) for the kinetic-inclusive 1D fiber $`-\tfrac12 d^2/d\varphi^2 +
    V(\varphi)` on $`C_c^\infty(\mathbb{R})`; its continuous spectrum above
    the plateau precludes only the *eigenbasis* $`d\Gamma` lift, whereas
    `ChapterSecondQuantizationFriedrichs.lean` lifts any positive symmetric $`h`
    unconditionally without an eigenbasis (`QG-1`).
 3. *The vielbein potential reassembly* (`vielbeinFock_esa`) is the
    unconditional *potential-half* multiplication theorem on the nested Fock
    space $`\bigoplus_n L^2(\mathbb{R}^{n\times(d+1)})`; upgrading a decoupled
    kinetic-plus-potential fiber family to a single operator uses
    `fiberSumHam_essentiallySelfAdjoint_of_bddBelow` or `TensorSumChain.chain_esa`,
    with shear frequencies $`\omega_i` as modelling input and without dropping
    cross couplings from the record operator unless proved to vanish on the
    physical sector.
 4. *The constant-mass Fock gap* (`scalaron_fock_mass_gap`) is an
    unconditional theorem for the small-field quadratic fiber $`h = m\cdot 1`
    with $`m = 1/\sqrt{12\alpha}`, not a spectral gap theorem for the coupled
    vielbein Hamiltonian or for Yang–Mills theory.
