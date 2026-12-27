import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Diffeomorphisms and Gravity" =>
%%%
tag := "diffeomorphisms-gravity"
%%%

# Orientation and Status

:::paragraph
The gravity chapter: the manuscript's diffeomorphism/`3+1` programme carried to
a gauge-fixed field-space Hamiltonian and its BRST charge — the heaviest
construction in the part, and the one the companion solver work validates
numerically. It needs the BRST vocabulary of
{ref "gauge-symmetry"}[the gauge-symmetry chapter]; the derivative-variable
thread ({ref "fourier-elimination"}[Fourier elimination] and after) explains
the convention this chapter uses for its derivative variables.
:::

:::paragraph
The route: the 3+1 split, the induced spatial metric and its irreducible
decomposition, the densitized tetrad variables and the flat principal part, the
Starobinsky potentials and the flow of the regularized conformal mode, the
scalaron wall and the compactly supported core, the gauge-fixed field-space
Hamiltonian and its BRST charge, fixing the derivative variables (the torsion
becomes linear), the graded Fock space of bosons and ghosts, and the BRST
charge on the completed space with the reduced transfer.
:::

:::paragraph
The proofs are `BookProof/GravityAlgebra/ChapterGravity*` (split, metric,
projectors, inverse, polymomenta), `BookProof/ChapterGravityIrrep.lean`, the
`BookProof/Qg/ChapterQuantumGravity*` and `ChapterQg*` families (densitized,
half-density, 3D gauge, BRST, graded Fock, symmetric sector, assembled transfer,
flat continuum, and flat alignment), together with the generic quadratic/Carleman
and second-quantization toolboxes of Part IV.
:::

# The Record and the Comparison Charts

:::paragraph
The final operator is $`H=d\Gamma(h)` with the complete $`R^2` vielbein/TEGR
one-particle operator inside: exact exponential scalaron wall and all retained
vielbein interactions and couplings. A densitized base-kinetic chart, a metric
scalaron comparison, and the full coupled operator are different proof objects.
The full exponential is never replaced by its Taylor expansion in the record.
:::

:::paragraph
The multiplier-model generator and norm-gap criterion discussed in
{ref "free-field"}[the transfer-flow chapter] can be used only after constructing
the appropriate representation and intertwiner. Scalaron ESA, formal symmetry,
or a frame determinant identity does not supply that map or a full coupled gap.
In particular, scaling the determinant of a three-by-three vielbein matrix is
not yet computing the Jacobian of a change of independent field coordinates.
:::

:::paragraph
Spatial derivative products are Fourier convolutions inside $`h`, with the
differentiated-leg weight retained. The outer vacuum then has energy zero;
its ground status needs $`h\ge 0`, and a gap above the unique vacuum needs a
strict absolute inner bound. See
{ref "second-quantization-esa"}[the enclosure consequences] and
{ref "qg-elimination"}[the eliminated full-mode construction].
:::

# The Question: Spinors, Tetrads, Hyperbolicity, and Poincaré Symmetry

:::paragraph
The first step toward quantum gravity is to choose which classical formulation
of General Relativity to quantize and what geometry of spacetime it presupposes.
Just as in Yang–Mills theory, where the Gribov ambiguity forces the phase space
to carry fields on spacetime rather than on a single spatial slice, the
Hamiltonian constraints act as the measurability condition selecting gauge- and
diffeomorphism-invariant observables. Crucially, on a noncompact four-dimensional
spacetime, *Geroch's theorem (1968)* states that the manifold admits a spinor
structure if and only if it admits a *global field of orthonormal tetrads* —
that is, if and only if spacetime is *parallelizable*. Without a spinor
structure, spinor fields would have to transform nonlinearly under the
diffeomorphism group. Once a global orthonormal tetrad field is present, the
Levi-Civita connection and the curvature-free, torsion-carrying Weitzenböck
connection coexist on the same manifold, so Einstein–Cartan gravity is
classically equivalent to the *Teleparallel Equivalent of General Relativity
(TEGR)* ($`eR = eT + \text{divergence}`; see {ref "baryon-asymmetry"}[the
cosmology chapter] for the verified TEGR identity). Moreover, a Hamiltonian
formalism requires a global timelike vector field $`v^\mu` (time-orientability)
and a volume form (orientation), which together imply space-orientability; both
are invariant under local Lorentz transformations while preserving full
diffeomorphism invariance.
:::

:::paragraph
Parallelizability alone does *not* force global hyperbolicity — the covariant
derivatives along distinct tetrad legs need not commute, so a global Cauchy
surface is not guaranteed a priori (maximal globally hyperbolic developments
are local subsets built from initial data). Moreover, the metric
Einstein–Hilbert action involves second-order metric derivatives (requiring
extra boundary terms), and the standard metric ADM formalism assumes global
hyperbolicity from the start while yielding a PDE evolution system that is only
*weakly hyperbolic* and therefore not well-posed. Well-posed formulations of
the Einstein equations without a $`3+1` split have been known since the 1950s,
but they are unsuitable for numerical calculations, so canonical and numerical
$`3+1` gravity requires a *strongly hyperbolic* reformulation (Alcubierre).
Here, choosing the constant global timelike vector $`v^\mu = \delta^\mu_0`
reduces the four-dimensional tetrad Hamiltonian to a three-dimensional
formalism whose constraint algebra (diffeomorphisms, local Lorentz
transformations, and global translations) differs essentially from ADM: the
ghosts in the BRST charge are constant along the time direction and the BRST
charge retains its four-dimensional functional form.
:::

:::paragraph
A second conceptual objection asks whether diffeomorphism invariance clashes
with the special role of the Poincaré little group and global time evolution in
our continuum QFT framework. In the Hamiltonian formalism it does not, because
*diffeomorphisms are generated by constraints* (gauge redundancies), whereas
*global Poincaré transformations act nontrivially on the gauge-invariant
algebra of observables*. Even though there are diffeomorphisms that shift the
time coordinate of phase space, they act differently from the physical time
evolution $`e^{-itH}` generated by the Hamiltonian on the wave-function as a
whole. Consequently, global Poincaré symmetry is *not* a diffeomorphism or a
gauge symmetry; its generators are diffeomorphism- and gauge-invariant.
Quantum gravity can therefore be formulated directly in the continuum as a
special case of gauge-invariant QFT — avoiding the operator-ordering and
lattice-renormalization subtleties of Loop Quantum Gravity — and the first
verified step below is the algebraic geometry of the $`3+1` split and its
polymomenta.
:::

# The 3+1 Split: Time and Space

:::paragraph
Fix a unit timelike vector $`v` (the time direction) in Minkowski space with
metric $`\eta` (here $`\eta = \operatorname{diag}(-1,1,1,1)`). The spatial
projector $`\chi^a{}_b = \delta^a{}_b + v^a v_b` is the orthogonal projection onto
the spatial hyperplane $`v^\perp`: it is idempotent, has kernel spanned by $`v`,
and has trace $`3` (it is a rank-3 projector). The temporal projector
$`\Pi^a{}_b = -v^a v_b = \delta - \chi` completes it:
:::

```
#check @BookProof.ChapterGravityProjector.metric
#check @BookProof.ChapterGravityProjector.spatialProj
#check @BookProof.ChapterGravityProjector.spatialProj_mulVec_self
#check @BookProof.ChapterGravityProjector.spatialProj_idempotent
#check @BookProof.ChapterGravityProjector.trace_spatialProj
#check @BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj
#check @BookProof.ChapterGravityTimeProj.timeProj_idempotent
#check @BookProof.ChapterGravityTimeProj.trace_timeProj
```

:::paragraph
Every vector splits uniquely into a spatial part and a temporal part, and these
parts are Minkowski-orthogonal: $`\langle \chi x, \Pi x\rangle_\eta = 0`. This is
the geometric substance of the manuscript's "time-evolution is not a
diffeomorphism": the time and space components of a displacement are orthogonal
and independent:
:::

```
#check @BookProof.ChapterGravitySplit.spatialPart_add_timePart
#check @BookProof.ChapterGravitySplit.timePart_eq_smul
#check @BookProof.ChapterGravitySplit.parts_orthogonal
#check @BookProof.ChapterGravitySplit.split_unique
```

:::paragraph
Because the two projector endomorphisms $`\chi` and $`\Pi` sum to the identity and
annihilate each other ($`\chi\Pi = \Pi\chi = 0`), their ranges are *complementary
subspaces*: the whole of spacetime is their direct sum,
$`\mathbb{R}^{1,3} = \operatorname{im}\chi \oplus \operatorname{im}\Pi`, and the
image of the spatial projector is exactly the kernel of the temporal one. This is
the linear-algebra fact that turns the algebraic projector identities into the
manuscript's $`3+1` decomposition of spacetime itself:
:::

```
#check @BookProof.ChapterGravityProjDirectSum.isCompl_spatial_time_range
#check @BookProof.ChapterGravityProjDirectSum.range_spatial_eq_ker_time
#check @BookProof.ChapterGravityProjDirectSum.isCompl_range_of_add_eq_id
```

:::paragraph
The decomposition is moreover of the shape the manuscript asserts: the temporal
summand is precisely the line $`\mathbb{R}\cdot v` through the unit timelike
vector, so it is one-dimensional, and the spatial summand is a hyperplane. The
split is therefore literally $`4 = 3 + 1`:
:::

```
#check @BookProof.ChapterGravityRankSplit.timeRange_eq_span
#check @BookProof.ChapterGravityRankSplit.finrank_timeRange
#check @BookProof.ChapterGravityRankSplit.finrank_spatialRange
#check @BookProof.ChapterGravityRankSplit.gravity_split_three_plus_one
```

# The Induced Spatial Metric

:::paragraph
The $`3+1` split induces a spatial metric $`h_{ab} = \eta_{ab} + v_a v_b`, which
is symmetric, positive-semidefinite, and degenerate along the time direction
($`h v = 0`). Its relationship to the full metric is the tensor identity
$`h = \eta\cdot\chi`, and it satisfies the reverse Cauchy–Schwarz inequality for
the timelike unit vector:
:::

```
#check @BookProof.ChapterGravityMetric.spatialMetric
#check @BookProof.ChapterGravityMetric.spatialMetric_symm
#check @BookProof.ChapterGravityMetric.spatialMetric_eq_metric_mul_proj
#check @BookProof.ChapterGravityMetric.spatialMetric_mulVec_self
#check @BookProof.ChapterGravityMetric.spatialMetric_quadForm_nonneg
#check @BookProof.ChapterGravityMetric.spatialMetric_posSemidef
```

:::paragraph
The raised spatial metric $`h^{ab} = \eta^{ab} + v^a v^b` is the generalized
inverse of the induced metric on the degenerate spatial hyperplane: the pair
satisfies $`h\cdot h^\sharp\cdot h = h` and $`h^\sharp\cdot h = \chi`. This is
the "inverse metric" on the $`3`-dimensional slice, defined even though $`h` is
degenerate along time:
:::

```
#check @BookProof.ChapterGravityInvMetric.invSpatialMetric
#check @BookProof.ChapterGravityInvMetric.metric_mul_metric
#check @BookProof.ChapterGravityInvMetric.invSpatialMetric_mul_spatialMetric
#check @BookProof.ChapterGravityGenInverse.spatialMetric_genInverse
#check @BookProof.ChapterGravityGenInverse.invSpatialMetric_genInverse
```

# The Irreducible Decomposition of the Metric

:::paragraph
The manuscript analyzes the gravitational metric field into its irreducible parts
under the rotation group. Every matrix $`M` splits uniquely as
$`M = \tfrac12 S + \tfrac12 A + \tfrac13(\operatorname{tr} M)I`, where $`S` is
symmetric traceless (the $`2/3` factor), $`A` is antisymmetric, and the trace part
is the remainder. The three pieces are mutually Frobenius-orthogonal:
:::

```
#check @BookProof.ChapterGravityIrrep.antisymPart
#check @BookProof.ChapterGravityIrrep.symTracelessPart
#check @BookProof.ChapterGravityIrrep.trace_symTracelessPart
#check @BookProof.ChapterGravityIrrep.irrep_reconstruction
#check @BookProof.ChapterGravityIrrep.frob_symTraceless_antisym
#check @BookProof.ChapterGravityIrrep.frob_antisym_trace
```

# The Projected Polymomenta and the Legendre Transform

:::paragraph
Varying the teleparallel Einstein–Cartan Lagrangian density in the vielbein
velocities $`\partial_\alpha e^\beta{}_a` yields the *polymomentum*
$`p^{ab} = e\bigl(S^{ab} - \tfrac{4}{3}T\eta^{ab} - \mathcal{T}^{ab} + 2\mathcal{T}^{ac}{}_c v^b\bigr)`,
where $`e = \det e_\mu{}^a`, $`S^{ab}` is the spatial symmetric traceless part
of the torsion tensor, $`T` is its spatial trace, and $`\mathcal{T}^{ab}` is a
spatial antisymmetric tensor (`polyMom`). Applying the double spatial
projection $`M \mapsto \chi M \chi^{\mathsf T}` (`proj`) kills the timelike
$`2\mathcal{T}^{ac}{}_c v^b` term because $`\chi v = 0` (`proj_vecMulVec_right`),
leaves spatial tensors unchanged (`proj_eq_self_of_spatial`), and sends the
inverse metric $`\eta^{ab}` to the spatial metric $`h^{ab} = \eta^{ab} + v^a v^b`
(`proj_metric`), whose $`\eta`-trace is $`3` (`trace_metric_mul_spatialMetric`).
:::

:::paragraph
Reading off the antisymmetric, trace, and symmetric-traceless projections of
$`p^{ab}` gives the three exact inversion formulas of the classical Hamiltonian:
$`\mathcal{A}^{ab} = -2e\mathcal{T}^{ab}` (`calA_eq`), $`\mathcal{P} = -4eT`
(`calP_eq`), and $`\mathcal{S}^{ab} = 2eS^{ab}` (`calS_eq`). (A small sign
check recorded in `polyMom_contract_v` and `polyMom_contract_v_spatial`: under
the mostly-plus convention $`\eta = \operatorname{diag}(-1,1,1,1)` with
$`v^a v_a = -1`, the remaining contraction $`v_b p^{ab}` equals
$`-e(\tfrac{4}{3}Tv^a + 2\mathcal{T}^{ac}{}_c)`, whose spatial projection is
$`-2e\mathcal{T}^{ac}{}_c`.) Substituting $`\mathcal{S} = 2eS` and
$`\mathcal{P} = -4eT` into the momentum-space three-dimensional Hamiltonian
density
:::

$$`\mathcal{H} = \frac{1}{16e}\mathcal{S}^{ab}\mathcal{S}_{ab} - \frac{1}{24e}\mathcal{P}^2 + \frac{1}{2}\mathcal{S}^{ab}E_{ab} + \frac{1}{3}\mathcal{P}E_a{}^a - e R`

:::paragraph
reproduces the velocity-space density
$`e\bigl(\tfrac{1}{4}S^{ab}S_{ab} - \tfrac{2}{3}T^2 + S^{ab}E_{ab} - \tfrac{4}{3}TE_a{}^a - R\bigr)`
identically for every non-degenerate vielbein $`e \neq 0`
(`hamiltonian_momentum_eq_velocity`). This Legendre-transform identity is the
exact origin of the singular $`1/(16e)` and $`-1/(24e)` kinetic coefficients
that the densitized variables absorb next.
:::

```
#check @BookProof.ChapterGravityPolymomentum.proj_polyMom
#check @BookProof.ChapterGravityPolymomentum.calA_eq
#check @BookProof.ChapterGravityPolymomentum.calP_eq
#check @BookProof.ChapterGravityPolymomentum.calS_eq
#check @BookProof.ChapterGravityPolymomentum.polyMom_contract_v
#check @BookProof.ChapterGravityPolymomentum.polyMom_contract_v_spatial
#check @BookProof.ChapterGravityPolymomentum.hamiltonian_momentum_eq_velocity
```

# The Densitized Tetrad Variables and the Flat Principal Part

:::paragraph
The manuscript's final, 3D gauge-fixed gravity Hamiltonian carries the *singular*
kinetic terms $`\tfrac{1}{16e}S^{ab}S_{ab} - \tfrac{1}{24e}P^2`, whose
denominator $`e = \det e_i{}^a` vanishes where the tetrad degenerates. The
canonical repair is the change of variables to *densitized* tetrads
$`y = \sqrt e`, $`\tilde e_i{}^a = \sqrt e\, e_i{}^a`. Two facts make this
load-bearing rather than cosmetic: the singular coefficient is a square of a
derivative of the new coordinate, $`1/e = 4(\partial y/\partial e)^2`, so it is
absorbed into the field derivatives; and while $`1/e \to \infty` at a degenerate
tetrad, the new coordinate $`y = \sqrt e` extends continuously by $`0`:
:::

```
#check @BookProof.QuantumGravityDensitized.densY
#check @BookProof.QuantumGravityDensitized.inv_eq_four_mul_deriv_densY_sq
#check @BookProof.QuantumGravityDensitized.kinetic_absorption
#check @BookProof.QuantumGravityDensitized.conformal_absorption
#check @BookProof.QuantumGravityDensitized.densTetrad
#check @BookProof.QuantumGravityDensitized.densTetrad_det
#check @BookProof.QuantumGravityDensitized.densTetrad_recover
#check @BookProof.QuantumGravityDensitized.tendsto_inv_det_atTop
#check @BookProof.QuantumGravityDensitized.tendsto_densY_zero
```

:::paragraph
In the densitized variables the principal part of the kinetic operator has the
*constant* coefficients $`(1/16, -1/24)`: the field-space metric is flat, so all
its Christoffel symbols vanish and the point transformation produces no
connection ("quantum potential") corrections. The symbol is non-degenerate but
*indefinite* — the operator is a d'Alembertian (hyperbolic), not an elliptic
Laplacian, which is why the elliptic Sears route of the Navier–Stokes thread does
not apply to it:
:::

```
#check @BookProof.QuantumGravityDensitized.qgSymbol
#check @BookProof.QuantumGravityDensitized.qgSymbol_eq_metric_form
#check @BookProof.QuantumGravityDensitized.qgMetric_det_ne_zero
#check @BookProof.QuantumGravityDensitized.qgSymbol_indefinite
#check @BookProof.QuantumGravityDensitized.christoffel_eq_zero_of_const
#check @BookProof.QuantumGravityDensitized.qgMetric_christoffel_zero
#check @BookProof.QuantumGravityDensitized.qgFullSymbol_scaling
```

:::paragraph
The analytic conclusion for the *continuum* operator is *not* claimed. What is
proved is the discretized (Hermite-basis) realization, where the fiber operator is
multiplication by the mode symbol: it is genuinely unbounded, essentially
self-adjoint on its maximal domain, and its adjoint has trivial deficiency at
every non-real point — exactly the conclusion Strichartz's finite-speed argument
is supposed to supply in the continuum. Strichartz's theorem itself enters only as
an explicit *hypothesis* (never an axiom), and the transfer of essential
self-adjointness back to the physical variables is the unitary-equivalence step:
:::

```
#check @BookProof.QuantumGravityDensitized.qgModeHamiltonian
#check @BookProof.QuantumGravityDensitized.qgModeHamiltonian_essentiallySelfAdjoint
#check @BookProof.QuantumGravityDensitized.qgModeHamiltonian_deficiencyTrivialAt
#check @BookProof.QuantumGravityDensitized.qgModeHamiltonian_not_bounded
#check @BookProof.QuantumGravityDensitized.strichartz_esa_of_finiteSpeed
#check @BookProof.QuantumGravityDensitized.strichartz_finiteSpeed_satisfiable
#check @BookProof.QuantumGravityDensitized.qg_esa_of_farisLavine
#check @BookProof.QuantumGravityDensitized.densitized_hasZeroDeficiencyOn_transfer
```

# Conformal-Mode Regularization, Quadratic Toolbox, and Half-Density Transfer

:::paragraph
Because pure general relativity carries a wrong-sign conformal direction whose
spatial potential is linear and unbounded below, regularizing that instability
requires the Starobinsky curvature-squared extension $`f(R) = \tfrac{M^2}{2}R + \alpha R^2`
($`\alpha > 0`). The complete analysis of the Starobinsky scalar–tensor
potential, its Einstein-frame exponential wall, the $`C_c^\infty` and Hermite
cores, and the sharp bounded-below dichotomy for one-dimensional fibres is
developed in {ref "starobinsky-scalaron"}[the Starobinsky scalaron chapter].
Likewise, the general operator-theoretic machinery for indefinite quadratic
Hamiltonians, rotated and equilibrium-shifted Hermite cores, Fourier
multipliers, mixed linear gauges, and multi-mode Carleman flux — which removes
ellipticity and positivity constraints for general real quadratic forms in
arbitrary dimension and on bosonic Fock space — lives in
{ref "carleman-flux"}[the Carleman and quadratic ESA ladder] (with the Stone
and resolvent bridge in {ref "stone-resolvent-chain"}[the Stone–resolvent
chapter]). Here we retain the gravity-specific unitary bridge back to the
physical determinant coordinate $`e`.
:::

:::paragraph
The transfer step needs an actual Hilbert-space unitary, and the raw point map
$`e \mapsto y = \sqrt e` is not one: the Jacobian $`de/dy = 2y` must be carried
along as the half-density factor $`\sqrt{2y}`. That unitary is *constructed*,
not assumed: composition with $`y \mapsto y^2` is measure preserving from the
weighted measure $`2y\,dy` to Lebesgue measure on $`(0,\infty)`, hence a unitary
$`L^2((0,\infty),de) \simeq L^2((0,\infty), 2y\,dy)`, and the transfer theorem
specializes to it:
:::

```
#check @BookProof.QuantumGravityHalfDensity.qgSrcMeasure_density_eq_halfDensity_sq
#check @BookProof.QuantumGravityHalfDensity.measurePreserving_qgSquare
#check @BookProof.QuantumGravityHalfDensity.measurePreserving_qgSqrt
#check @BookProof.QuantumGravityHalfDensity.halfDensityUnitary
#check @BookProof.QuantumGravityHalfDensity.halfDensityUnitary_apply
#check @BookProof.QuantumGravityHalfDensity.halfDensityUnitary_symm_apply
#check @BookProof.QuantumGravityHalfDensity.exists_halfDensity_unitary
#check @BookProof.QuantumGravityHalfDensity.qg_halfDensity_transfer
```

:::paragraph
That unitary can now be used for what it was built for. The conformal-mode
potential $`V_3(R_c) = -\tfrac{M^2}{2}R_c + \alpha R_c^2` becomes, in the
densitized coordinate, $`y \mapsto V_3(y^2)`, and the bound survives the change of
variables: it is still bounded below by $`-M^4/(16\alpha)`
(`densConfV_ge`) — while at $`\alpha = 0` the densitized potential still runs off
to $`-\infty` (`densConfV_zero_alpha_tendsto_atBot`), so it is the $`\alpha R^2`
term, not the densitization, that buys the bound. On the bounded-energy cores of
$`L^2((0,\infty),de)` and $`L^2((0,\infty),2y\,dy)` the two multiplication
Hamiltonians are carried onto one another by the half-density unitary
(`halfDensityUnitary_mem_densConfCore`,
`halfDensityUnitary_densConfCore_surjective`, `halfDensityUnitary_intertwines`),
so vanishing adjoint deficiency of the densitized operator *transfers* to the
physical one (`physConf_hasZeroDeficiencyOn_transfer`) instead of being re-proved,
and both sides carry a unitary flow. Finally the bound is not merely pointwise:
the quadratic form of a multiplication operator is the integral of its multiplier
against $`|f|^2` (`multOp_quadForm_eq`), so a pointwise lower bound on the
potential *is* semiboundedness of the operator
(`multOp_quadForm_ge`, `densConfOp_quadForm_ge`). What is still missing for the
full continuum statement is the finite-speed / direct-integral gluing, not the
potential.
:::

```
#check @BookProof.ScalaronDensitized.densConfV
#check @BookProof.ScalaronDensitized.densConfV_comp_densY
#check @BookProof.ScalaronDensitized.densConfV_ge
#check @BookProof.ScalaronDensitized.densConfV_zero_alpha_tendsto_atBot
#check @BookProof.ScalaronDensitized.halfDensityUnitary_mem_densConfCore
#check @BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective
#check @BookProof.ScalaronDensitized.halfDensityUnitary_intertwines
#check @BookProof.ScalaronDensitized.physConf_hasZeroDeficiencyOn_transfer
#check @BookProof.ScalaronDensitized.multOp_quadForm_eq
#check @BookProof.ScalaronDensitized.multOp_quadForm_ge
#check @BookProof.ScalaronDensitized.densConfOp_quadForm_ge
#check @BookProof.ScalaronDensitized.physConf_stone_flow
```

# The Gauge-Fixed Field-Space Hamiltonian and its BRST Charge

:::paragraph
The densitized change of variables above is local in one conformal mode. The
manuscript's actual object is the whole gauge-fixed field space: a
$`84 = 4 + 16 + 64` dimensional block of tetrad, tetrad-derivative and
second-derivative coordinates, carrying the Gauss-weighted polynomial core of
$`L^2(\mathbb{R}^{84})`. On that core the coordinates $`x_j` and momenta
$`\pi_k = -i\partial_k` satisfy the canonical commutation relations
$`[x_j,\pi_k] = i\delta_{jk}` (`qgCCR`, `qgCCR_tetrad`), the Weyl-ordered
products $`\tfrac12(ST + TS)` of Gauss-symmetric operators are again Gauss
symmetric, and the densitization of the previous section reappears as the
absorption of the singular $`1/e` (`qg3DDensity_densitized`). The gauge-fixed
Hamiltonian `qg3DHamiltonian` is symmetric on the core (`qg3D_symmetricOn`) and
its quadratic form is the signed sum of squares of the constituent operators
(`qg3D_quadForm`). Its signature is genuinely indefinite — the kinetic and the
conformal coefficient have opposite signs (`qgKappa_indefinite`) — so no
semiboundedness, and hence no Friedrichs extension, is claimed for the full
operator; what is proved is that the *elliptic* truncation, in which the
conformal sign is flipped, is nonnegative and does have a Friedrichs extension
selected by the Hashimoto criterion (`qg3DElliptic_friedrichs_extension`,
`qg3DElliptic_hashimoto_selects`).
:::

```
#check @BookProof.QuantumGravity3DGauge.qg3DDensity_densitized
#check @BookProof.QuantumGravity3DGauge.qgCCR
#check @BookProof.QuantumGravity3DGauge.qgCCR_tetrad
#check @BookProof.QuantumGravity3DGauge.qgKappa_indefinite
#check @BookProof.QuantumGravity3DGauge.qg3DHamiltonian
#check @BookProof.QuantumGravity3DGauge.qg3D_symmetricOn
#check @BookProof.QuantumGravity3DGauge.qg3D_quadForm
#check @BookProof.QuantumGravity3DGauge.qg3DElliptic_friedrichs_extension
#check @BookProof.QuantumGravity3DGauge.qg3DElliptic_hashimoto_selects
```

:::paragraph
Indefiniteness blocks the *Friedrichs* route, but not self-adjointness itself.
The gauge-fixed Hamiltonian is quadratic in the canonical pair: its kinetic term
is a signed sum of squares of the momenta and its torsion potential is a sum of
squares of the torsion linear forms
$`T_m = \partial_\mu e_\nu{}^a - \partial_\nu e_\mu{}^a`
(`sum_torsionVec_X`, `qgFqQ_quadratic_eq`). It is therefore an
instance of the general real quadratic Hamiltonian whose essential
self-adjointness on the Gauss-polynomial core was proved earlier
(`qgSigned_eq_fqOp`), and the conclusion follows for *every* real signature
(`qgSigned_essentiallySelfAdjointOn_core`), the physical hyperbolic one included
(`qg3D_essentiallySelfAdjointOn_core`). So the closure of `qg3DHamiltonian` is
its unique self-adjoint realization and it generates a complete unitary flow
(`qg3D_stone_flow`); the elliptic sector's Friedrichs extension is thereby
upgraded from existence to uniqueness
(`qg3DElliptic_essentiallySelfAdjointOn_core`). No spectrum, no mass gap and no
continuum limit is claimed.
:::

```
#check @BookProof.Qg3DGaugeEsa.sum_torsionVec_X
#check @BookProof.Qg3DGaugeEsa.qgFqQ_quadratic_eq
#check @BookProof.Qg3DGaugeEsa.qgSigned_eq_fqOp
#check @BookProof.Qg3DGaugeEsa.qgSigned_essentiallySelfAdjointOn_core
#check @BookProof.Qg3DGaugeEsa.qg3D_essentiallySelfAdjointOn_core
#check @BookProof.Qg3DGaugeEsa.qg3D_stone_flow
#check @BookProof.Qg3DGaugeEsa.qg3DElliptic_essentiallySelfAdjointOn_core
```

:::paragraph
The operator `qg3DHamiltonian` does not yet contain the momentum–coordinate cross
terms $`\tfrac12\mathcal{S}^{ab}E_{ab} + \tfrac13\mathcal{P}E_a{}^a` of the
three-dimensional density. At the flat density $`e = 1` every term of that
density is quadratic in the canonical pair, and adding an arbitrary
Weyl-ordered quadratic coupling keeps the operator inside the general real
quadratic class (`fqPoly_add_coupling`), so essential self-adjointness survives for
every real signature and every real coupling (`qgWithCoupling_esa`). With the
book's cross terms written out (`bookCrossMat`) the trace parts cancel, leaving
$`\tfrac12\sum_{a,b}(p^{ab} + p^{ba})E_{ab}` (`bookCrossMat_eq_sym`), and the
Hamiltonian with the cross terms and an arbitrary real quadratic bracket is
essentially self-adjoint on the Gauss-polynomial core (`qg3DCross_esa`,
`qg3DCross_stone_flow`), and so is its enclosure $`d\Gamma(h)`, both on the
finite-particle domain (`qg3DCross_dGamma_esa`) and in the occupation-number
spelling on the finite-occupation core (`qg3DCross_dGammaOp_esa`). The genuine
dependence on the density $`e` — the
$`1/e` of the kinetic term and the polynomial $`e` in front of the bracket — is
not covered.
:::

```
#check @BookProof.Qg3DCrossTermEsa.fqPoly_add_coupling
#check @BookProof.Qg3DCrossTermEsa.qgWithCoupling_esa
#check @BookProof.Qg3DCrossTermEsa.bookCrossMat
#check @BookProof.Qg3DCrossTermEsa.bookCrossMat_eq_sym
#check @BookProof.Qg3DCrossTermEsa.qg3DCross_esa
#check @BookProof.Qg3DCrossTermEsa.qg3DCross_stone_flow
#check @BookProof.Qg3DCrossTermEsa.qg3DCross_dGamma_esa
#check @BookProof.Qg3DCrossTermEsa.qg3DCross_dGammaOp_esa
```

:::paragraph
The density left as a boundary there is taken up in `BookProof/Qg/ChapterQg3DDensityEsa.lean`, in
the two forms in which it can be handled.  The inverse tetrad `χ` enters `𝒫` and `𝒮` as
coefficient vectors in the 84 momenta (`momCalP`, `momCalS`, flat at `χ = δ`), and the book's
three-dimensional density at density `e` is
$`\mathcal{H} = (1/(16e))\mathcal{S}^2 - (1/(24e))\mathcal{P}^2 + \tfrac12\mathcal{S}\cdot E + \tfrac13\mathcal{P}\cdot E - e\,Q_b`
(`qg3DDensityHam`): for *every* real `e`, `χ` and bracket `Q_b` the operator is essentially
self-adjoint on the Gauss–polynomial core, with its Stone flow and both enclosures
(`qg3DDensity_esa`, `qg3DDensity_stone_flow`, `qg3DDensity_dGamma_esa`,
`qg3DDensity_dGammaOp_esa`).  In the densitized variables $`y = \sqrt e` the kinetic
coefficient is constant and the physical operator is recovered verbatim (`kinOf_absorption`,
`qg3DDensitized_eq_density`, `qg3DDensitized_esa` — the last holds even at the degenerate
$`y = 0`, where the physical $`1/e` form does not exist), and letting the density label a
family of background tetrads gives the fibred operator, essentially self-adjoint fibrewise with
no uniformity in the family (`qgFibredDensityHam`, `qgFibredDensity_esa`,
`qgFibredDensity_posDet_esa`).  The honest boundary: the density is *frozen* in each operator —
a constant, or a fibre label without a conjugate momentum of its own.  The operator in which
$`e = \det e_b{}^a` is itself a multiplication operator in the canonical tetrad coordinates is
not covered: $`1/e` is singular on the zero set of `e`, and in the densitized coordinates the
cross terms turn cubic and the bracket a sextic indefinite potential under a hyperbolic kinetic
term — outside every essential-self-adjointness instrument of the project.
:::

```
#check @BookProof.Qg3DDensityEsa.momCalS
#check @BookProof.Qg3DDensityEsa.qg3DDensityHam
#check @BookProof.Qg3DDensityEsa.qg3DDensity_esa
#check @BookProof.Qg3DDensityEsa.qg3DDensity_stone_flow
#check @BookProof.Qg3DDensityEsa.qg3DDensity_dGamma_esa
#check @BookProof.Qg3DDensityEsa.qg3DDensitized_eq_density
#check @BookProof.Qg3DDensityEsa.qg3DDensitized_esa
#check @BookProof.Qg3DDensityEsa.qgFibredDensity_esa
#check @BookProof.Qg3DDensityEsa.qgFibredDensity_posDet_esa
```

:::paragraph
The constraints of that field space are dressed with ghosts into the BRST charge
$`\Omega = \sum_a G_a\chi_a - \tfrac12\sum_{a,b,e} f_{abe}\chi_a\chi_b\beta_e`.
Nilpotency is proved in full: the square of the constraint part is half the
ghost-contracted constraint algebra (`glin_sq`), the cross terms produce exactly
the opposite quantity (`glin_mul_Q_add_Q_mul_glin`) — which is what fixes the
coefficient $`-\tfrac12` — and the cubic ghost term squares to zero by the Jacobi
identity, so $`\Omega^2 = 0` (`brst_full_nilpotent`); for commuting constraints
the cubic term is unnecessary (`brst_abelian_nilpotent`). The ghosts themselves
are not assumed: the $`19` diffeomorphism ghosts are realized on the
$`\mathbb{Z}_2^{19}` occupation space $`\Lambda(\mathbb{C}^{19})` with creation
the exterior product and annihilation the contraction, and the canonical
anticommutation relations are proved (`ghost_car`). Constraints and ghosts live
together on the graded space $`\mathbb{C}[x_0,\dots,x_{83}]\otimes
\Lambda(\mathbb{C}^{19})`, where they commute (`bosOp_ghostOp_comm`,
`qgGhostCar`). The constraints are the first-order generators $`x_j\partial_k` of
linear changes of the field coordinates; these close into the matrix Lie algebra
(`elemGen_bracket`, `linGen_bracket`), so any matrix family that closes with real
structure constants obeying Jacobi yields a nilpotent charge
(`qgBRST_nilpotent`). The statement is not vacuous: the affine algebra
$`[H,E] = E`, whose two generators demonstrably fail to commute
(`affMat_non_abelian`), gives a concrete non-abelian nilpotent BRST charge
(`affBRST_nilpotent`).
:::

```
#check @BookProof.QuantumGravityBrstCharge.glin_sq
#check @BookProof.QuantumGravityBrstCharge.glin_mul_Q_add_Q_mul_glin
#check @BookProof.QuantumGravityBrstCharge.brst_full_nilpotent
#check @BookProof.QuantumGravityBrstCharge.brst_abelian_nilpotent
#check @BookProof.QuantumGravityBrstCharge.ghost_car
#check @BookProof.QuantumGravityBrstCharge.bosOp_ghostOp_comm
#check @BookProof.QuantumGravityBrstCharge.qgGhostCar
#check @BookProof.QuantumGravityBrstCharge.elemGen_bracket
#check @BookProof.QuantumGravityBrstCharge.linGen_bracket
#check @BookProof.QuantumGravityBrstCharge.qgBRST
#check @BookProof.QuantumGravityBrstCharge.qgBRST_nilpotent
#check @BookProof.QuantumGravityBrstCharge.qgBRST_abelian_nilpotent
#check @BookProof.QuantumGravityBrstCharge.affMat_non_abelian
#check @BookProof.QuantumGravityBrstCharge.affMat_close
#check @BookProof.QuantumGravityBrstCharge.affF_jacobi
#check @BookProof.QuantumGravityBrstCharge.affBRST_nilpotent
```

# Fixing the Derivative Variables: the Torsion Becomes Linear

:::paragraph
The constraints above are already algebraic in the field coordinates — the
$`x_j\partial_k` that close into a matrix Lie algebra. The gauge fixing of the
*derivative* variables is the other half of the manuscript's construction, and
it is the same device the Navier–Stokes chapters use for
$`u_{i,j} = \partial_j u_i`: adjoin the derivative as an independent canonical
variable, and let the gauge condition set it back equal to the derivative of the
field. For gravity the extended variables are the vielbein modes
$`e_\nu{}^i(k)` (`CMode`) together with one auxiliary derivative mode
$`D_{\mu\nu}{}^i(k)` for every spatial derivative of every vielbein component;
the two families together are `EMode`, and the derivative part alone is `DMode`.
The gain is immediate: in these variables the torsion is *linear in the
auxiliaries alone*, $`T_{\mu\nu}{}^i = D_{\mu\nu}{}^i - D_{\nu\mu}{}^i`, with no
derivative appearing anywhere (`extTorsionCoef`). The auxiliary modes are not
decoration: `extTorsionCoef_ne_zero` shows their coefficients are genuinely
present. The whole derivative content sits in the gauge condition
$`D_{\mu\nu}{}^i(k) = \mathrm{i}k_\mu e_\nu{}^i(k)` — exactly the statement that
an auxiliary variable is fixed to a spatial derivative of a field — and it is
abelian, hence first class, hence gauge-able. `gaugeReduce` performs that
substitution on linear forms, and two identities say that nothing is lost: the
gauge-fixed extended torsion form is *exactly* the physical torsion
$`k_\mu e_\nu{}^i - k_\nu e_\mu{}^i` of the continuum model
(`gaugeReduce_extTorsionCoef`), and hence the gauge-fixed Gram matrix of all
extended torsion terms is exactly the vielbein self-interaction of that model
(`gaugeReduce_gram`, `contTorsionGram`). Consequently the gauge-fixed
quantum-gravity Hamiltonian *is* the continuum Hamiltonian and is essentially
self-adjoint on the outer Fock space (`brstGaugeFixed_esa`), the Starobinsky
instance included (`starobinsky_brstGaugeFixed_esa`).
:::

:::paragraph
A gauge condition does more than rewrite the torsion: it *deletes modes*. That
the physical Hamiltonian is still essentially self-adjoint on what survives
therefore needs its own argument, and the general principle supplies it —
admissible mode data restricted to *any* subset of the modes is again admissible
(`restrictModes`). Every Faris–Lavine bound survives with the same constant
$`K`, because each sum involved is a sum of non-negative terms over a smaller
index set (`restrict_essentiallySelfAdjointOn`). Applied to a set of modes that
survive a gauge condition, this is the statement that gauge fixing cannot
destroy essential self-adjointness (`gaugeFixedSubset_esa`).
:::

```
#check @BookProof.QgBrstDerivativeGauge.DMode
#check @BookProof.QgBrstDerivativeGauge.EMode
#check @BookProof.QgBrstDerivativeGauge.extTorsionCoef
#check @BookProof.QgBrstDerivativeGauge.extTorsionCoef_ne_zero
#check @BookProof.QgBrstDerivativeGauge.gaugeReduce
#check @BookProof.QgBrstDerivativeGauge.gaugeReduce_extTorsionCoef
#check @BookProof.QgBrstDerivativeGauge.gaugeReduce_gram
#check @BookProof.QgContinuumModeInstance.contTorsionGram
#check @BookProof.QgBrstDerivativeGauge.brstGaugeFixed_esa
#check @BookProof.QgBrstDerivativeGauge.starobinsky_brstGaugeFixed_esa
#check @BookProof.QgBrstDerivativeGauge.restrictModes
#check @BookProof.QgBrstDerivativeGauge.restrict_essentiallySelfAdjointOn
#check @BookProof.QgBrstDerivativeGauge.gaugeFixedSubset_esa
```

# The Graded Fock Space: Bosons, Ghosts and the Second Quantization

:::paragraph
The manuscript's quantum Hilbert space for empty spacetime is the tensor product
of a symmetric and an antisymmetric Fock space,
$`\Gamma^s(L^2(\mathbb{R}^{84}\times\mathbb{Z}_2^{19}))\otimes
\Gamma^a(L^2(\mathbb{R}^{84}\times\mathbb{Z}_2^{19}))`, whose creation and
annihilation operators form a $`\mathbb{Z}_2`-graded superalgebra. The bosonic
half is the occupation-number Fock space already built for Yang–Mills; what is
added here is the fermionic (ghost) half and the grading. A ghost configuration
is the finite set of occupied ghost modes — the Pauli principle is built into the
representation — and the ladder operators carry the Jordan–Wigner sign
$`(-1)^{\#\{i\in\alpha\,:\,i<j\}}`. Their canonical anticommutation relations are
proved, not postulated: $`\{\psi_j,\psi_j^\dagger\} = 1`
(`car_fermAnn_fermCre`), $`\{\psi_j,\psi_k^\dagger\} = 0` for $`j\neq k`
(`car_fermAnn_fermCre_of_ne`), and $`\{\psi_j,\psi_k\} =
\{\psi_j^\dagger,\psi_k^\dagger\} = 0` (`car_fermAnn_fermAnn`,
`car_fermCre_fermCre`), whence $`\psi_j^2 = (\psi_j^\dagger)^2 = 0`. That
$`\psi_j^\dagger` deserves its name is also proved: it is the adjoint of
$`\psi_j` on $`\ell^2` of the ghost configurations (`inner_fermCre_left`).
:::

:::paragraph
The grading is the parity operator $`\Gamma = (-1)^F`, an involution
(`fermGrade_involutive`) for which both ladder operators are odd
(`fermGrade_fermAnn`, `fermGrade_fermCre`); with the graded bracket
$`[x,y\} = xy - (-1)^{|x||y|}yx` the anticommutation relations become the
superbracket identity $`[\psi_j,\psi_j^\dagger\} = 1`
(`superBracket_fermAnn_fermCre`). On the graded state space bosonic and ghost
operators supercommute (`bosOp_ghostOp_comm`, `superBracket_bosOp_ghostOp`), the
bosonic canonical commutation relation and the ghost anticommutation relation
both hold (`qgCCR`, `qgGhostCar`, and for the $`19` diffeomorphism ghosts
`qgGhostCar_book`), the bosonic operators are even and the ghost operators odd
(`bosOp_even`, `ghostOp_odd_ann`, `ghostOp_odd_cre`).
:::

:::paragraph
Finally the dynamics. The joint occupation states of bosons and ghosts carry the
second-quantized Hamiltonian whose symbol is the total boson energy plus the
total ghost energy. It is essentially self-adjoint on the finite-occupation
domain (`qgGradedFock_esa`) — with no positivity and no boundedness assumption,
which matters because the gauge-fixed gravity symbol is indefinite — and
therefore generates the unitary group $`e^{-itH}` on the graded Fock space
(`qgGradedFock_stone_flow`); `qgGradedFock_not_bounded` records that the operator
is genuinely unbounded. The general theorems this instantiates are also registered
here: the second quantization of an arbitrary real one-particle symbol
(`qgDGamma_esa`), the two-level Fock-of-Fock Hamiltonian (`qgTwoLevel_esa`), and
the Hashimoto/SIRK shift-invert selection of the Friedrichs extension over the
Gauss–polynomial core of $`L^2(\mathbb{R}^{84})` (`qgFock_hashimoto_selects`).
The Fock level is therefore *not* where the open question lies: it is essentially
self-adjoint as soon as the one-particle operator is. No mass gap and no global
existence is claimed.
:::

:::paragraph
The outer-enclosure architecture — representing each sector's Hamiltonian as a
one-particle operator enclosed between creation and annihilation on a recursive
nested Fock space, with spatial-derivative products turned into inner momentum
convolutions — is developed in
{ref "second-quantization-esa"}[the second-quantization chapter] and carried
out for the vielbein derivative modes in
{ref "qg-elimination"}[the quantum-gravity elimination chapter].
:::

```
#check @BookProof.QuantumGravityFock.car_fermAnn_fermCre
#check @BookProof.QuantumGravityFock.car_fermAnn_fermCre_of_ne
#check @BookProof.QuantumGravityFock.car_fermAnn_fermAnn
#check @BookProof.QuantumGravityFock.car_fermCre_fermCre
#check @BookProof.QuantumGravityFock.fermAnn_comp_self
#check @BookProof.QuantumGravityFock.fermCre_comp_self
#check @BookProof.QuantumGravityFock.inner_fermCre_left
#check @BookProof.QuantumGravityFock.fermGrade_involutive
#check @BookProof.QuantumGravityFock.fermGrade_fermAnn
#check @BookProof.QuantumGravityFock.fermGrade_fermCre
#check @BookProof.QuantumGravityFock.superBracket_fermAnn_fermCre
#check @BookProof.QuantumGravityFock.superBracket_bosOp_ghostOp
#check @BookProof.QuantumGravityFock.bosOp_ghostOp_comm
#check @BookProof.QuantumGravityFock.qgCCR
#check @BookProof.QuantumGravityFock.qgGhostCar
#check @BookProof.QuantumGravityFock.qgGhostCar_book
#check @BookProof.QuantumGravityFock.bosOp_even
#check @BookProof.QuantumGravityFock.ghostOp_odd_ann
#check @BookProof.QuantumGravityFock.ghostOp_odd_cre
#check @BookProof.QuantumGravityFock.qgGradedFock_esa
#check @BookProof.QuantumGravityFock.qgGradedFock_stone_flow
#check @BookProof.QuantumGravityFock.qgGradedFock_not_bounded
#check @BookProof.QuantumGravityFock.qgDGamma_esa
#check @BookProof.QuantumGravityFock.qgTwoLevel_esa
#check @BookProof.QuantumGravityFock.qgFock_hashimoto_selects
```

:::paragraph
The one-particle statement behind that gluing now has its enclosure in exactly the form the
final-Hamiltonian convention fixes.  The complete gauge-fixed QG Hamiltonian of record is the
one-particle operator `secHam W (qgFullModes g)` of
`BookProof/Qg/ChapterQgVielbeinScalaronGaugeFL.lean` — vielbein/torsion kinetic terms, the *exact*
exponential Einstein-frame wall `W`, with no Taylor truncation, and the scalaron–vielbein
interaction terms — essentially self-adjoint on `secCore`, the core of finite sums of
$`C_c^\infty` fibres in $`\mathrm{Sec}\,\mathrm{GMode} = \ell^2(\mathrm{GMode}; L^2(\mathbb{R}))`
(`qgFull_esa_core_fl`).  `BookProof/Qg/ChapterQgSymmetricSector.lean` carries it to the enclosures:
the `n`-particle derivation on the *symmetric* tensor power of that core
(`qgFull_bosonic_core_esa`), the bosonic Fock direct sums, algebraic and Hilbert
(`qgFull_bosonicFock_esa`, `qgFull_hbosonicFock_esa`), and the unsymmetrized enclosure
$`d\Gamma(h)` — creation on the left, annihilation on the right — on the finite-particle
domain (`qgFull_dGamma_esa`).  So for QG the outer Hamiltonian is quadratic in the outer ladders
exactly as the manuscript's recursion requires, with the full exponential wall and the
interaction terms living entirely in the one-particle matrix elements and contributing no outer
vertex.  The mechanism is worth stating because it is now routine: the symmetric rows average
the derivation with the permutation projector, which preserves the `n`-fold symmetrized core
and commutes with the derivation, so essential self-adjointness transfers to it
(`PermSector.essentiallySelfAdjointOn_bosonic_core`,
`essentiallySelfAdjointOn_bosonic_core_of_esa`) and the two Fock rows are the algebraic and
Hilbert direct-sum spellers (`bosonicFock_esa`); the unsymmetrized $`d\Gamma(h)` row is the
graph-core lift of `BookProof/ChapterEsaOneParticleDGamma.lean`
(`EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa`) — the same theorem that carries
every one-particle statement of the programme to its final-Hamiltonian form.  Dependencies,
then: `qgFull_esa_core_fl` as the one-particle input,
`BookProof/Toolbox/ChapterFockStatisticsEsa.lean` for the projector, and
`BookProof/ChapterEsaOneParticleDGamma.lean` for the lift; no new analysis and no positivity
assumption enter at this step.  and the boundary of that chapter is the 84-dimensional `qg3DHamiltonian` with its
Weyl-ordered cross terms — covered separately, at frozen density, by the paragraphs above.
*Two important scope notes (2026-12-26):* (i) `Mom := Fin 3 → ℤ` in
`ChapterQgContinuumModeInstance` / `qgFullModes` is a *discrete periodic-box*
Fourier index set, distinct from `book.tex`'s continuous $`\mathbb{R}^3_k`
arena in `Lambda4Scalar` and `YangMillsQuantization` (`QG-2`); (ii) `WallPot.pot`
adds an auxiliary $`\varphi^2/4 + \sigma_a` confining term to `starobinskyV` for
the Faris–Lavine comparison `N`, turning the flat inflationary plateau spectrum
discrete; and (iii) for positive symmetric sectors (including the unmodified
`starobinskyEdgeHam`), `BookProof/ChapterSecondQuantizationFriedrichs.lean`
now supplies unconditional Friedrichs and unitary-flow conservation
$`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` with no eigenbasis hypothesis.
No spectral information and no mass gap is claimed here.
:::

```
#check @BookProof.QgVielbeinScalaronGaugeFL.qgFull_esa_core_fl
#check @BookProof.QgSymmetricSector.qgSecSpace
#check @BookProof.QgSymmetricSector.qgFullOp
#check @BookProof.QgSymmetricSector.qgFull_bosonic_core_esa
#check @BookProof.QgSymmetricSector.qgFull_bosonicFock_esa
#check @BookProof.QgSymmetricSector.qgFull_hbosonicFock_esa
#check @BookProof.QgSymmetricSector.qgFull_dGamma_esa
```

# The BRST Charge on the Completed Space and the Reduced Transfer

:::paragraph
The BRST charge of the field-space section lives on an algebraic (finite-mode)
graded space, and the reduced-transfer theorem needs something else: a *bounded*
nilpotent charge on a *complete* Hilbert space, because the physical states are
$`\ker\Omega`, the pure-gauge states are $`\overline{\operatorname{ran}\Omega}`,
and closures only make sense once the space is complete. The join is made here on
$`\ell^2` of the joint boson/ghost occupations — the completion of the graded Fock
space of the previous section. The technical ingredient is a weighted-shift
calculus: if a weight has modulus at most one and the reindexing it accompanies is
injective on the weight's support, then $`f \mapsto (i \mapsto w_i f(e(i)))` is a
bounded operator of norm at most one on $`\ell^2` (`wshift_norm_le`); this is what
makes the ghost ladder bounded after completion, and it is proved, not assumed.
:::

:::paragraph
The dressed ghost creation operators $`C_a\Psi_a^\dagger` — a Jordan–Wigner ghost
creation times a constraint symbol diagonal in the boson occupations and bounded by
one — square to zero (`brstTerm_comp_self`) and anticommute
(`brstTerm_anticomm`). Their sum over the $`19` diffeomorphism ghosts is the BRST
charge $`\Omega`, which is bounded, *nilpotent* (`qgBrstCharge_nilpotent`) and
nonzero (`qgBrstCharge_ne_zero`), so the cohomology is not a statement about the
zero operator. Multiplication by the phase $`e^{-itE(n)}` of the boson energy is an
explicit unitary group (`qgPhase_zero`, `qgPhase_group`, `qgPhase_isometry`) that
acts on an occupation basis vector exactly as the second-quantized evolution of the
previous section with vanishing ghost energy (`qgPhase_single`), and it commutes
with $`\Omega` (`qgPhase_comm_brst`).
:::

:::paragraph
Consequently the evolution maps physical states to physical states — the caveat the
manuscript raises about the half-density unitary — (`qgPhase_mem_physicalStates`),
maps gauge states to gauge states (`qgPhase_mem_exactStates`), and descends to the
BRST cohomology of the completed space as a one-parameter group of automorphisms
(`qgBrstTransfer_zero`, `qgBrstTransfer_comp`, `qgBrstTransfer_bijective`) which
preserves the BRST quotient norm (`qgBrstTransfer_infDist`). The honest boundary:
the constraint symbols are diagonal and bounded rather than the unbounded generators
of the full constraint algebra, and the commuting Hamiltonian carries no ghost
energy. That last point is not a stylistic restriction but a theorem: if a ghost
energy is nonzero, the evolution it generates does *not* commute with the charge
(`qgPhaseFull_not_comm_brst`), so it does not descend to the cohomology. The
obstruction is proved, not hidden.
:::

```
#check @BookProof.QgBrstCompleted.wshift_norm_le
#check @BookProof.QgBrstCompleted.wshift_norm_eq
#check @BookProof.QgBrstCompleted.brstTerm_norm_le
#check @BookProof.QgBrstCompleted.brstTerm_comp_self
#check @BookProof.QgBrstCompleted.brstTerm_anticomm
#check @BookProof.QgBrstCompleted.qgBrstCharge_nilpotent
#check @BookProof.QgBrstCompleted.qgBrstCharge_ne_zero
#check @BookProof.QgBrstCompleted.qgPhase_zero
#check @BookProof.QgBrstCompleted.qgPhase_group
#check @BookProof.QgBrstCompleted.qgPhase_isometry
#check @BookProof.QgBrstCompleted.qgPhase_single
#check @BookProof.QgBrstCompleted.qgPhase_comm_brst
#check @BookProof.QgBrstCompleted.qgPhaseFull_isometry
#check @BookProof.QgBrstCompleted.qgPhaseFull_not_comm_brst
#check @BookProof.QgBrstCompleted.qgExact_le_physical
#check @BookProof.QgBrstCompleted.qgPhase_mem_physicalStates
#check @BookProof.QgBrstCompleted.qgPhase_mem_exactStates
#check @BookProof.QgBrstCompleted.qgBrstTransfer_zero
#check @BookProof.QgBrstCompleted.qgBrstTransfer_comp
#check @BookProof.QgBrstCompleted.qgBrstTransfer_bijective
#check @BookProof.QgBrstCompleted.qgBrstTransfer_infDist
```

# The Assembled Hamiltonian: Transfer, Flow, and the Flat-Transfer Alignment

:::paragraph
The pieces above each carry their own essential-self-adjointness story;
`BookProof/Qg/ChapterQgAssembledTransfer.lean` closes the question for their
*sum* — the complete gauge-fixed gravity Hamiltonian, not the potential alone.
:::

:::paragraph
*The four constituents, packaged.* `QgPieces D` collects the *kinetic*,
*potential* (the exact exponential Einstein-frame wall with the
scalaron–vielbein interaction terms — no Taylor truncation, inside $`h`), the
*Faddeev–Popov ghost*, and the *gauge-fixing* term as four symmetric
operators on one common domain `D`, with `QgPieces.total` their sum and
`total_isSymmetricDom` its symmetry. The pedagogical point of packaging them:
assembly is exactly where a termwise argument can silently lose a cross-term,
and the record operator is a *sum with cross terms* — never a tensor sum (see
{ref "second-quantization-esa"}[Second quantization], the honest boundary at its
end).
:::

:::paragraph
*The transfer theorem, and its instance.* `assembled_transfer` is the generic
statement: for *any* unitary `W` carrying the physical domain onto the
densitized one and intertwining the four pieces *termwise*, vanishing adjoint
deficiency of the densitized total implies it for the physical total.
`qg_assembled_halfDensity_transfer` instantiates it at the constructed
half-density unitary $`W : L^2((0,\infty), de) \simeq L^2((0,\infty), 2y\,dy)`
(`BookProof.QuantumGravityHalfDensity.halfDensityUnitary`) — the unitary of
the densitized change of variables $`y = \sqrt e` constructed above.
Non-vacuity is exhibited directly: `confPieces_phys` and `confPieces_dens` give
the conformal-mode instance (potential $`V_3` alone, the other three terms
switched off) with every hypothesis — including the flat one — discharged, and
`qg_assembled_conformal_hasZeroDeficiencyOn` gives vanishing deficiency of its
physical total unconditionally. Likewise, `qg_assembled_stone_flow_of_flat`
feeds the transferred statement into the Stone bridge: on the flat-side
hypothesis `hflat`, the physical assembled Hamiltonian generates a complete
unitary group.
:::

:::paragraph
*The flat continuum input, proved.* The hypothesis `hflat` of the transfer —
vanishing deficiency of the densitized assembled operator, whose kinetic term is
the flat d'Alembertian $`(1/16)\sum\partial^2 - (1/24)\partial_y^2` on the
continuum $`L^2(\mathbb{R}^{84})` — is discharged as a theorem in
`BookProof/Qg/ChapterQgFlatContinuumEsa.lean`. The indefinite operator
*separates* over the densitized coordinates as $`A \otimes 1 - 1 \otimes B` —
the shear factor $`(1/16)(-\Delta_x) + V_s` above, the conformal factor
$`(1/24)(-\partial_y^2) + V_c` (signs as on the left) below. Each factor is
essentially self-adjoint on its Gauss–polynomial core by the Kato-type theorem
(`exists_schOp_repr` covers every real polynomial potential bounded below), and
`flatOp_esa` / `flatOp_deficiencyTrivialAt` assemble them over any two Hilbert
spaces — no positivity of the composite is used, because there is none. The
product unitary `prodUnitary : L²(ℝⁿ) ⊗̂ L²(ℝ) ≃ L²(ℝⁿ × ℝ)` then carries the
tensor picture to the continuum field space span of products $`f(x)g(y)`, giving
`qgFlatL2_deficiencyTrivialAt`, the field-space instance
`qgFlat84_deficiencyTrivialAt` ($`n = 83`), and the Stone flow
`qgFlatL2_stone_flow`. `qg_flat_transfer_esa` exports the result as data. The
sign is part of the theorem, not a convenience: the conformal potential enters
with the conformal kinetic term's sign — matching the densitized
$`-e \cdot Q_b = -y^2 Q_b` term for $`Q_b \ge 0` — because for the opposite sign
that fibre falls into the Weyl limit-circle regime where essential
self-adjointness fails ($`-d^2/dy^2 - y^4` has deficiency indices $`(2,2)`,
proved in `BookProof/ChapterLimitCircleExample.lean`).
:::

:::paragraph
*The flat-transfer alignment, closed.* Feeding `qgFlatL2_deficiencyTrivialAt`
into the assembled transfer is now proved in
`BookProof/Qg/ChapterQgAssembledFlatTransfer.lean` (namespace
`BookProof.QgAssembledFlatTransfer`), eliminating the `hflat` hypothesis
altogether. Because `halfDensityUnitary` acts on functions of the single
conformal coordinate $`e \in (0,\infty)` while `qgFlatL2Op n` acts on
$`L^2(\mathbb{R}^n \times \mathbb{R})`, the alignment is formulated via
`DeficiencyTrivialAt` and unitary intertwining onto `qgFlatCore n`: for any
unitary `W` carrying the physical domain `D` onto `qgFlatCore n` and
intertwining `P.total` (or its four constituents termwise) with `qgFlatL2Op n`,
`deficiencyTrivialAt_total_of_flat` gives trivial deficiency at every non-real
$`z`, `qg_assembled_flat_hasZeroDeficiencyOn` and
`qg_assembled_flat_hasZeroDeficiencyOn_termwise` give `HasZeroDeficiencyOn D
P.total` without `hflat`, and `qg_assembled_flat_stone_flow` supplies the
complete unitary Stone flow on dense domains. The remaining physical modelling
question is explicit in the hypotheses: those theorems require the intertwining
unitary `W` onto `qgFlatCore n`, which is passed as data rather than constructed
from a concrete coupled physical realization on $`L^2(\mathbb{R}^n \times \mathbb{R})`.
:::

:::paragraph
*Convention reading.* Every statement in this section is a *one-particle*
statement about the assembled operator $`h` (and its densitized twin) — the
transfer and the flow are properties of $`h`, while the Hamiltonian of record
remains the enclosure $`d\Gamma(h)` of the $`R^2` vielbein operator with the
full exponential wall and interaction terms, creation left / annihilation right
(`qgFull_dGamma_esa` above). Because any $`h` with a unique self-adjoint
realization encloses by {ref "second-quantization-esa"}[the second-quantization
lift] without further analysis, the assembled one-particle chain stands closed
once the intertwining data onto `qgFlatCore n` are supplied.
:::

```
#check @BookProof.QgAssembledTransfer.QgPieces
#check @BookProof.QgAssembledTransfer.QgPieces.total
#check @BookProof.QgAssembledTransfer.assembled_transfer
#check @BookProof.QgAssembledTransfer.qg_assembled_halfDensity_transfer
#check @BookProof.QgAssembledTransfer.qg_assembled_conformal_hasZeroDeficiencyOn
#check @BookProof.QgAssembledTransfer.qg_assembled_stone_flow_of_flat
#check @BookProof.QuantumGravityHalfDensity.halfDensityUnitary
#check @BookProof.QgFlatContinuumEsa.qgFlatL2_deficiencyTrivialAt
#check @BookProof.QgFlatContinuumEsa.qgFlat84_deficiencyTrivialAt
#check @BookProof.QgFlatContinuumEsa.qg_flat_transfer_esa
#check @BookProof.QgAssembledFlatTransfer.deficiencyTrivialAt_total_of_flat
#check @BookProof.QgAssembledFlatTransfer.qg_assembled_flat_hasZeroDeficiencyOn
#check @BookProof.QgAssembledFlatTransfer.qg_assembled_flat_hasZeroDeficiencyOn_termwise
#check @BookProof.QgAssembledFlatTransfer.qg_assembled_flat_stone_flow
```

# Direct-Fourier Continuum Triad/Torsion, Translation Constraint, and Spatial SO(3) (`QG-2`, `QG-4`)

:::paragraph
All earlier periodic-box models indexed momenta by `Mom := Fin 3 → ℤ`.
`BookProof/Qg/ChapterQgMomCont.lean` (audited in `Work/QgFormalizationAudit.lean`,
*26/26* strictly `[propext, Classical.choice, Quot.sound]`) builds the true
`book.tex` continuous-$`\mathbb{R}^3_k` arena on $`L^2(\mathbb{R}^3_k \times \mathbb{R}^9_e)`
(zero $`\mathbb{Z}^3` box, zero static derivative jets) and joins it to the
unmodified Starobinsky scalaron fiber via `TensorSumEsa`.
:::

:::paragraph
*Direct-Fourier frozen-$`e` torsion vs. dynamical-$`e` convolution (`QG-2`).*
At frozen background volume element, the spatial exterior derivative turns into
$`(k \times e^a)_l` — purely quadratic in momentum with zero convolution — giving
unconditional inner and outer essential self-adjointness, Stone flow, and
Friedrichs conservation $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}`.
Joining this with `starobinskyEdgeHam M alpha` yields `qgJoint_cpairDom_esa` and
`qgJoint_stone_flow`. By contrast, making the volume element $`e = \det e_i^a`
dynamical genuinely introduces momentum-space convolution, recorded honestly by
`qg_dynamical_e_fourier_convolution` (reusing the Schwartz convolution theorems
from `ChapterNsCompressibleLagrangian.lean`).
:::

```
#check @BookProof.QgMomCont.qgECoord_injective
#check @BookProof.QgMomCont.qgEMom_injective
#check @BookProof.QgMomCont.qgTorsionMomCont_inner_esa
#check @BookProof.QgMomCont.qgTorsionMomCont_outer_esa
#check @BookProof.QgMomCont.qgTorsionMomCont_inner_flow
#check @BookProof.QgMomCont.qgTorsion_outerStoneFlow_eq_gammaBosonic
#check @BookProof.QgMomCont.qgJoint_cpairDom_esa
#check @BookProof.QgMomCont.qgJoint_stone_flow
#check @BookProof.QgMomCont.qg_dynamical_e_fourier_convolution
```

:::paragraph
*Center-of-mass translation constraint and global spatial $`SO(3)` invariance (`QG-4`).*
Mirroring the scalar $`\lambda\phi^4`, QYM, and compressible NS chapters,
`ChapterQgMomCont.lean` proves that the continuous translation group commutes
with both the inner and outer Stone flows, rules out nonzero
translation-invariant $`L^2` vectors and pure projectors (and shows constant-$`k`
states fail square-integrability), establishes finite-weight `DensityMix`
return-amplitude invariance and the $`\vec{k} \to \vec{0}` bounded continuous
observable limit, and verifies global spatial $`SO(3)` invariance of the
momentum, triad, and torsion-cross norms.
:::

```
#check @BookProof.QgMomCont.qgMomContTranslationU_comm_innerStoneFlow
#check @BookProof.QgMomCont.qgMomContOuterTranslationU_comm_outerStoneFlow
#check @BookProof.QgMomCont.qgMomCont_no_translation_invariant_nonzero_vector
#check @BookProof.QgMomCont.qgMomCont_pure_projector_not_translation_invariant
#check @BookProof.QgMomCont.qgMomCont_const_k_not_square_integrable
#check @BookProof.QgMomCont.qgTranslationMix_return_amplitude_eq
#check @BookProof.QgMomCont.qgMomCont_k0_bounded_continuous_observable_limit
#check @BookProof.QgMomCont.qgSpatialRot_k_normSq_eq
#check @BookProof.QgMomCont.qgSpatialRot_triad_normSq_eq
#check @BookProof.QgMomCont.qgSpatialRot_torsionCross_normSq_eq
```

# Summary

The algebraic and operator-theoretic core of the diffeomorphisms/gravity chapter:

 * the geometric motivation via *Geroch's theorem (1968)* (spinor structure $`\iff` global orthonormal tetrads $`\iff` parallelizable $`\implies` Einstein–Cartan $`\iff` TEGR), the contrast between weakly hyperbolic ADM and strongly hyperbolic $`3+1` reformulations, and the compatibility of diffeomorphism constraints with global Poincaré symmetry and unitary time evolution;
 * the $`3+1` split into a rank-3 spatial projector and a rank-1 temporal projector, with orthogonal, unique spatial/temporal parts;
 * the induced spatial metric as a positive-semidefinite, time-degenerate object with a generalized inverse on the slice;
 * the irreducible $`S + A + \text{trace}` decomposition of the metric field, together with the projected polymomenta $`\mathcal{A}, \mathcal{P}, \mathcal{S}` and the exact Legendre-transform equivalence between the momentum and velocity forms of the 3D Hamiltonian density (`ChapterGravityPolymomentum`);
 * the densitized change of variables $`y = \sqrt e`, $`\tilde e = \sqrt e\, e`, the absorption of the singular $`1/e`, the flat (hyperbolic) principal part, and the Hermite-basis realization on which essential self-adjointness is proved — with `BookProof/ChapterStrichartzWave.lean` proving the flat d'Alembertian case and `ChapterQgFlatContinuumEsa` / `ChapterQgAssembledFlatTransfer` discharging `hflat` directly on the flat continuum core;
 * the *direct-Fourier vs. convolution split and continuous $`\mathbb{R}^3_k` triad/torsion model* (`ChapterQgMomCont.lean`, `QG-2` & `QG-4`, *26/26* audited in `Work/QgFormalizationAudit.lean`): at frozen density $`e`, linear torsion $`T_{\mu\nu}^i(k) = i(k_\mu e_\nu^i - k_\nu e_\mu^i)` is momentum-diagonal (zero convolution), joined to unmodified `starobinskyEdgeHam` (`qgJoint_cpairDom_esa`, `qgJoint_stone_flow`), whereas dynamical $`e = \det e_i^a`, $`1/e`, and $`e\mathcal{T}^2` require genuine momentum convolution inside $`h` (`qg_dynamical_e_fourier_convolution`); global translation `DensityMix` invariance, the $`\vec{k} \to \vec{0}` observable limit, and spatial $`SO(3)` norm invariance are proved, while dynamical non-frozen $`e` and indefinite-signature continuum BRST cohomology remain open (`QG-7`);
 * the half-density unitary $`L^2((0,\infty),de) \simeq L^2((0,\infty),2y\,dy)` of that change of variables, constructed rather than assumed, at which the unitary-transfer theorem is instantiated;
 * the gauge-fixed $`84`-dimensional field-space Hamiltonian on the Gauss–polynomial core of $`L^2(\mathbb{R}^{84})`, its canonical commutation relations, its symmetry and quadratic form, and the Friedrichs extension of its elliptic truncation — with the indefinite physical signature recorded rather than hidden;
 * the BRST charge of that field space: the $`\mathbb{Z}_2^{19}` ghost sector with its canonical anticommutation relations, the graded field space on which bosons and ghosts commute, the $`\mathfrak{gl}(84)` constraint generators, the nilpotency $`\Omega^2 = 0`, and a concrete non-abelian instance witnessing that the construction is not vacuous;
 * the graded Fock space $`\Gamma^s \otimes \Gamma^a` of bosons and $`\mathbb{Z}_2^{19}` ghosts: the fermionic canonical anticommutation relations with their Jordan–Wigner signs, the adjointness of creation and annihilation, the $`\mathbb{Z}_2` grading and superbracket, and the essential self-adjointness — with its unitary group — of the second-quantized Hamiltonian on the finite-occupation domain, with no positivity assumption;
 * the bounded, nonzero, nilpotent BRST charge on the *completed* graded space $`\ell^2` of joint boson/ghost occupations, an explicit commuting unitary group, and the resulting reduced transfer: the evolution preserves the physical states and descends to the BRST cohomology as a norm-preserving one-parameter group of automorphisms;
 * the enclosure of the complete gauge-fixed one-particle Hamiltonian — vielbein/torsion kinetic terms, the exact exponential Einstein-frame wall with no Taylor truncation, and the scalaron–vielbein interaction terms — on the symmetrized tensor powers of `secCore`, on the bosonic Fock spaces and on the finite-particle domain, creation left / annihilation right (`qgFull_bosonic_core_esa`, `qgFull_bosonicFock_esa`, `qgFull_hbosonicFock_esa`, `qgFull_dGamma_esa`), with the 84-dimensional cross-term operator treated separately at frozen density;
 * the 3D density with its three density-dependent places — the $`1/e` kinetic coefficient, the densitized $`\sqrt e` momenta, the polynomial $`e` in front of the bracket — for every real density, inverse tetrad and bracket, frozen or fibred over a family of backgrounds (`qg3DDensity_esa`, `qg3DDensitized_esa`, `qgFibredDensity_esa`, with the enclosures `qg3DDensity_dGamma_esa` / `qg3DDensity_dGammaOp_esa`), the non-frozen density (a canonical variable) stated as the honest boundary;
 * the *assembled* gauge-fixed Hamiltonian (`QgPieces.total`) transferred termwise through the half-density unitary (`assembled_transfer`, `qg_assembled_halfDensity_transfer`), with the conformal-mode instance checked unconditionally (`qg_assembled_conformal_hasZeroDeficiencyOn`), the continuum flat input proved (`qgFlat84_deficiencyTrivialAt`, `qgFlatL2_stone_flow`, `qg_flat_transfer_esa`), and the flat-transfer alignment *closed* without `hflat` (`deficiencyTrivialAt_total_of_flat`, `qg_assembled_flat_hasZeroDeficiencyOn`, `qg_assembled_flat_stone_flow` in `ChapterQgAssembledFlatTransfer`), leaving only the construction of a concrete intertwining unitary for a specific physical model as explicit hypothesis — all at the one-particle level under the enclosed $`d\Gamma(h)` record.
