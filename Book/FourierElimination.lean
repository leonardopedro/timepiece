import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Fourier Elimination of the Derivative Variables" =>
%%%
tag := "fourier-elimination"
%%%

# Orientation and Status

:::paragraph
The strategy-of-record chapter of the *derivative variables* thread of this
part: when a first-order system is written with the derivatives of the fields
as fields, *eliminate* them by a spatial Fourier transform inside the squares
of the Hamiltonian rather than constrain them by a gauge symmetry — no ghost
sector in that reduced presentation. In the Lagrangian single-parcel
substitution the kinematics is rank-one, the cofactor vanishes and the volume
constraint collapses to a constant. The full determinant convolution retains
cross-mode minors and needs the distinct reconstruction discussed below.
This chapter states the strategy;
{ref "ns-one-particle-hamiltonian"}[the Navier–Stokes one-particle
Hamiltonian], {ref "ns-comparison-operator"}[its comparison operator] and
{ref "qg-elimination"}[the quantum-gravity elimination] carry it out.
:::

:::paragraph
The route: the idea (eliminate the jets, do not gauge-fix them), the
substitution as a ring map, the residual becoming quadratic, the reduced
Hamiltonian (both real parts are squares), the nested-Fock lift and the
Faris–Lavine comparison, the Lagrangian sector (the volume constraint
collapses), and where the two new operator chapters sit.
:::

:::paragraph
The proofs are `BookProof/Ns/ChapterNsFourierElimination.lean` (`BookProof.NsFullEuler`),
`BookProof/Ns/ChapterNsLagrangianFourierElimination.lean` (`BookProof.NsLagFourier`),
`BookProof/Ns/ChapterNsLagrangianDetConvolution.lean` (`BookProof.NsLagrangianDet`),
`BookProof/Ns/ChapterNsLagrangianDetFarisLavine.lean` (`BookProof.NsLagrangianDetFL`),
`BookProof/Ns/ChapterNsLagrangianComparisonEsa.lean` (`BookProof.NsLagrangianComparisonEsa`),
`BookProof/Ns/ChapterNsVolDomReconstruction.lean` (`BookProof.NsVolDomReconstruction`),
`BookProof/ChapterNsAdvectionConvolution.lean` (`BookProof.NsAdvectionConvolution`), and
`BookProof/ChapterKoopmanLyapunovFarisLavine.lean` (`BookProof.KoopmanLyapunov`).
:::

# A Worked Example: Momentum-Space Products and Cutoff Divergence

:::paragraph
Before introducing the ring-homomorphism machinery on finite parcels, it helps to
compute a single spatial-derivative product by hand. Work on the circle of
circumference $`1` and write $`e_k(x) = e^{2\pi i k x}`. Take two single-mode
fields $`f = a e_2` and $`g = b e_3`. Since $`e_2 e_3 = e_5`, the product has
just one mode, and differentiating the second field before multiplying gives
:::

$$`f\,\partial_x g = 6\pi i\,ab\,e_5.`

:::paragraph
Here the *output momentum* is $`5` while the *differentiated input momentum*
is $`3`. Using $`5` for the derivative weight would give $`10\pi i\,ab\,e_5`,
which is the answer to a different calculation, $`\partial_x(fg)`. With several
input modes, we collect every pair whose momenta sum to the chosen output $`Q`:
:::

$$`\widehat{f\,\partial_x g}(Q) = \sum_{p+q=Q} \hat f(p)\,(2\pi i q)\,\hat g(q).`

:::paragraph
On Euclidean space for Schwartz functions, `BookProof/ChapterNsAdvectionConvolution.lean`
proves the exact integral counterpart in Mathlib's Fourier convention
$`\hat f(q) = \int e^{-2\pi i\langle x,q\rangle}f(x)\,dx`: directional
differentiation becomes multiplication by $`2\pi i q_m` on the differentiated
leg (`fourier_lineDeriv_apply`), pointwise multiplication becomes convolution
(`fourier_mul_eq_convolution`), and combining them turns the advection term
$`u_j\,\partial_m u_i` into a momentum-space convolution integral
(`fourier_advection_convolution`, and `fourier_advection_sum` summed over all
coordinate directions). In the unconstrained compressible barotropic Lagrangian
Navier–Stokes theory (`BookProof/Ns/ChapterNsCompressibleLagrangian.lean`), the
exact same mechanism converts both the density-weighted pressure gradient
$`\rho^{-1}\partial_m p` and products of spatial derivatives
$`(\partial_m f)(\partial_n g)` into Schwartz momentum-space convolutions inside
$`h`:
:::

```
#check @BookProof.NsAdvectionConvolution.fourier_lineDeriv_apply
#check @BookProof.NsAdvectionConvolution.fourier_mul_eq_convolution
#check @BookProof.NsAdvectionConvolution.fourier_advection_convolution
#check @BookProof.NsAdvectionConvolution.fourier_advection_sum
#check @BookProof.NsCompressibleLagrangian.fourier_densityWeightedPressure_convolution
#check @BookProof.NsCompressibleLagrangian.fourier_gradProd_convolution
```

:::paragraph
What happens when we remove a UV cutoff? On the same circle, approximate a
point mass by the Dirichlet kernel $`D_L(x) = \sum_{k=-L}^L e_k(x)`. In its
square $`D_L^2`, every complementary pair $`(k,-k)` contributes $`1` to the
zero mode, so
:::

$$`\widehat{D_L^2}(0) = 2L + 1.`

:::paragraph
Even averaging the square against the constant test function diverges linearly
as $`L \to \infty`. The convolution specifies every finite-cutoff product
exactly and exposes the UV obstruction in a single observable: passing to a
continuum interaction therefore still requires fixing the smearing, operator
ordering, and convergence estimates on the chosen inner domain, not merely
manipulating formal momentum symbols.
:::

# How Elimination Relates to Comprehensive Fixing

:::paragraph
The orbit-coverage theorems in {ref "gauge-symmetry"}[the gauge chapter] do not
justify arbitrary deletion of coordinates. Here the defining derivative
relations are substituted into the model's operator. This requires its own
algebraic and core identities; no orbit selector is inferred from a Fourier
transform. A genuine gauge constraint, a second-class pressure constraint and
an auxiliary jet relation must be identified separately. If claiming
physical equivalence to an extended model, supply its measure/state map and
intertwining of the complete inner dynamics before the outer enclosure.
:::

# A Modewise Identity and a Spatial Product Are Different Steps

:::paragraph
Across the programme's field-theory tracks, keep the *direct-Fourier vs.
momentum-convolution* split sharp before lifting to the outer Fock space
$`H = d\Gamma(h)`. For continuous-momentum $`\lambda\phi^4`, QED, direct-Fourier
QYM (`ymMomContModel`), and *all 49 bosonic squares* of the Standard Model
(gluons `G`, weak `W`, hypercharge `B`, and realified Higgs covariant derivatives
$`D_i\varphi`), decoupling $`(x, \text{field})` kills the cubic cross term
($`[W_r, U_r] = 0`), so spatial derivatives enter strictly quadratically and map
directly to momentum multipliers *without convolution and without static
derivative-jet coordinates* (see {ref "lambda4-sector"}[the $`\lambda\phi^4`
chapter], {ref "free-field"}[continuous-momentum QED],
{ref "quantization-time-evolution"}[Yang–Mills quantization], and
{ref "standard-model"}[the Standard Model]). By contrast, *Navier–Stokes* — both
Eulerian advection $`u_j\,\partial_j u_i` and unconstrained compressible
Lagrangian $`\det(I + \nabla_a \xi)` / $`\rho^{-1}\partial_i p = r \star (iqp)` /
$`(\partial_m f)(\partial_n g)` — genuinely requires momentum-space convolution
inside $`h`. Eliminating auxiliary derivative coordinates by Fourier substitution
inside $`h` is therefore the specific algebraic device of fluid dynamics (and
dynamical-$`e` gravity), not a requirement of $`\lambda\phi^4`, QED, QYM, or SM.
:::

:::paragraph
In every sector, a modewise derivative rule and a full spatial product remain
distinct steps. Even though the transform of $`f\,\partial_m g` places the weight
$`2\pi i q_m` on a single leg, the convolution integral still couples distinct
momenta $`q` and $`Q - q`. A same-momentum parcel polynomial, or a Gram matrix
diagonal in momentum, is a specified reduced realization; that formula alone
does not identify every spatial product of the continuum field with the reduced
model until the full convolution coefficients, transform normalization, reality
constraints, and a common inner core are matched inside $`h`.
:::

# The Idea: Eliminate the Jets, Do Not Gauge-Fix Them

:::paragraph
Navier–Stokes is a first-order system in the fields $`u_i` *and* their spatial
derivatives $`u_{i,j} = \partial_j u_i`. When the field space is built out of
coordinates, the derivatives have to be represented by something, and the
preceding chapters represented them by *independent* coordinates
($`u_{i,j}`, the viscous combination $`w_i`, and the auxiliary expansion
coordinates $`y_j`) which were then *fixed* by a gauge symmetry — a BRST charge
with ghosts, whose nilpotency made the gauge-invariant algebra well-defined but
did not remove the redundancy: the constrained sector still had to be built and
the gauge forms appeared inside the Hamiltonian.
:::

:::paragraph
This chapter records the alternative followed by the programme:
*eliminate* the derivative coordinates instead of fixing them. The
elimination is applied *inside the squares* that make up the Hamiltonian — each
constraint form is substituted and *both* of its real-coefficient parts are
squared, so the nonlinear advection is kept, squared, rather than dropped — so
the jet coordinates never appear as dynamical variables at all, no ghost sector
is introduced, and the derivative content is carried by the momentum of a spatial
Fourier transform — $`\partial_j \mapsto i k_j` at momentum $`k`. The
substitution is
:::

$$`u_{i,j} \mapsto i k_j u_i, \qquad w_i \mapsto -|k|^2 u_i, \qquad y_j \mapsto 0, \qquad u_i \mapsto u_i, \qquad q_i \mapsto q_i,`

:::paragraph
reducing each parcel from twenty-one field-space coordinates to the
*six* physical ones $`(u_i, q_i)`. The algebraic content of the chapter — that
the substitution is a ring map, that the residual and the incompressibility
become *quadratic* and *linear* symbols, and that the reduced Hamiltonian is
again a sum of squares (both real parts of every reduced form, the advection
among them, on which the Friedrichs extension and Faris–Lavine run as
before) — is verified in Lean, and the displayed algebra is cross-checked
independently in symbolic form.
:::

# The Substitution as a Ring Map

:::paragraph
The elimination is defined parcelwise on the polynomial coordinate ring. On one
parcel, `nsElimCoord` maps the twenty-one coordinates (`u_i`, the nine
`u_{i,j}`, the three `w_i`, the three `q_i`, the three `y_j`) to polynomials in
the six reduced coordinates, and `nsElimHom` applies it to every parcel at once:
:::

```
#check @BookProof.NsFullEuler.nsElimCoord
#check @BookProof.NsFullEuler.liftParcel
#check @BookProof.NsFullEuler.nsElimHom
#check @BookProof.NsFullEuler.nsElimHom_X_d
#check @BookProof.NsFullEuler.nsElimHom_X_w
#check @BookProof.NsFullEuler.nsElimHom_X_y
```

:::paragraph
The last three state that the substitution really is what the display above
claims: the derivative coordinate $`u_{i,j}` goes to $`i k_j u_i`, the viscous
coordinate $`w_i` to $`-|k|^2 u_i`, and the auxiliary coordinate $`y_j` to
$`0`. Because `nsElimHom` is a *ring* homomorphism (an `eval₂Hom`), it
commutes with every sum and product, which is what makes the next step a
computation rather than an argument.
:::

# The Residual Becomes Quadratic

:::paragraph
With the substitution in hand, the two constraint polynomials of the Eulerian
chapter — the residual $`R_i = \sum_j u_j u_{i,j} + q_i - \nu w_i` and the
incompressibility $`\sum_j u_{j,j}` — can be pushed through it. The advection,
the pressure gradient and the viscous term are computed one at a time:
:::

```
#check @BookProof.NsFullEuler.nsElimSubst_advect
#check @BookProof.NsFullEuler.nsElimSubst_pressure
#check @BookProof.NsFullEuler.nsElimSubst_viscous
```

:::paragraph
and assembling them gives the two identities that the elimination rests on:
:::

```
#check @BookProof.NsFullEuler.nsElimSubst_resPoly
#check @BookProof.NsFullEuler.nsElimSubst_divPoly
```

:::paragraph
Written out, the first is
:::

$$`\sigma(R_i) = i\,(k \cdot u)\, u_i + q_i + \nu |k|^2 u_i, \qquad (k \cdot u) = \sum_j k_j u_j,`

:::paragraph
and the second is $`\sigma(\sum_j u_{j,j}) = i\,(k \cdot u)`. This is the whole
point of the elimination. In the original coordinates the residual is *cubic*
as a symbol — a product of the field with the field's derivative — which is
exactly what defeats a quadratic comparison operator; after the elimination the
only nonlinearity is the product of two reduced velocities, so the residual is
a *quadratic* form in six variables and the incompressibility is linear. The
symbols themselves are named in the library as `fourierMomentum` (the scalar
$`k \cdot u`), `fourierAdvect` ($`(k \cdot u) u_i`), `fourierDiv`
($`i (k \cdot u)`) and `fourierVisc` ($`q_i + \nu |k|^2 u_i`).
:::

# The Reduced Hamiltonian: Both Real Parts Are Squares

:::paragraph
A multiplication operator on $`L^2` with respect to the real coordinates is
symmetric exactly when its symbol has *real* coefficients. The residual splits
as $`\sigma(R_i) = i\,(k \cdot u) u_i + \big(q_i + \nu |k|^2 u_i\big)`, and *both*
brackets have real coefficients — the first is a real polynomial times $`i`.
Multiplication by that imaginary part is indeed *skew-adjoint* and its operator
square is *negative*, but that square is the operator of the *equation*, not a
summand of the Hamiltonian; the squares in the Hamiltonian are the two
real-coefficient parts, $`\tfrac12\big((k\cdot u)u_i\big)^2` and
$`\tfrac12\big(q_i + \nu|k|^2u_i\big)^2` (equivalently the modulus square of the
multiplication operator of the complex form, whose skew cross term is invisible on
the quadratic form). The reduced Hamiltonian is a Weyl-ordered sum of squares of
those two parts — `fourierVisc` and `fourierAdvect` (the line above lifts the
real part as `redVisc`) — hence nonnegative:
:::

```
#check @BookProof.NsFullEuler.fourierVisc
#check @BookProof.NsFullEuler.redVisc
#check @BookProof.NsFullEuler.realCoeff_redVisc
#check @BookProof.NsFullEuler.redHam
#check @BookProof.NsFullEuler.redHam_symmetricOn
#check @BookProof.NsFullEuler.redHam_quadForm_nonneg
#check @BookProof.NsFullEuler.redHam_friedrichs_extension
```

:::paragraph
This is the honest form of the strategy: the *squares* are the two
real-coefficient parts of each substituted form, so the genuine nonlinearity —
the advection $`(k\cdot u)u_i` — is *inside* the Hamiltonian as one of the
squares, and no perturbation, no commutator estimate and no ghost sector is owed.
Positivity of the sum of squares is what makes the Friedrichs extension
unconditional, exactly as for the full Eulerian sector. The field family
`redFieldN` is the honest one — seven real-coefficient forms per parcel
(`redFormPoly`): the three real residual parts, the three advection parts and the
eliminated incompressibility — so `redHam` is the full modulus-square Hamiltonian
and `redFieldN_advect` exhibits the advection as one of its squares.
:::

# The Nested Fock Lift and Faris–Lavine

:::paragraph
The outer Fock space of the reduced model is the nested space
$`\bigoplus_n L^2(\mathbb{R}^{6n})`, and `nsRedFullFockHam` is the
*particle-number-conserving second quantization* $`d\Gamma(H_1)` of the reduced
one-particle Hamiltonian `redHam` at $`n = 1` — a direct sum over parcel number,
taking no new square. The comparison operator the route needs is the lifted
Friedrichs realization of the reduced one-body operators on that space.
Positivity, symmetry and surjectivity of $`N + 1` are all fibrewise, so they lift
verbatim from the fibre:
:::

```
#check @BookProof.NsFullEuler.nsRedFockSpace
#check @BookProof.NsFullEuler.nsRedFockCore
#check @BookProof.NsFullEuler.nsRedFullFockHam
#check @BookProof.NsFullEuler.nsRedFullFockHam_symmetricOn
#check @BookProof.NsFullEuler.nsRedFullFockHam_quadForm_nonneg
#check @BookProof.NsFullEuler.nsRedFullFock_friedrichs_extension
#check @BookProof.NsFullEuler.nsRedFullFockHam_number_conserving
```

:::paragraph
and Faris–Lavine then gives essential self-adjointness of the reduced generator
on the domain of the lifted comparison operator — the `H = N`, `c = 0` case of
the criterion, in which the committed operator *is* its own comparison, so the
commutator form vanishes — together with the extension statement that discharges
the plan's definition of done for the reduced sector:
:::

```
#check @BookProof.NsFullEuler.nsRedOuterComparison
#check @BookProof.NsFullEuler.nsRedOuterN_apply
#check @BookProof.NsFullEuler.nsRedFockCore_le_friedDom
#check @BookProof.NsFullEuler.nsRedFullOuterN_esa
#check @BookProof.NsFullEuler.nsRedFullOuterN_isPositiveSelfAdjointExtension
```

# The Lagrangian Sector: the Volume Constraint Collapses

:::paragraph
Navier–Stokes is equally often written in *Lagrangian* variables, where the field is the placement
and the derivative content is the deformation gradient $`F = \partial x/\partial X` — so the
elimination has a second, independent instance, and there the elimination degenerates in a way that
is itself the mathematical content.
:::

:::paragraph
Everything is done parcelwise on the twelve coordinates of one parcel (`lRedIdx`), with the
substitution defined by `lagElimCoord` and applied by the ring homomorphism `lagElimHom`; the
coordinate values (`lagElimHom_X_xiIdx`, `_vIdx`, `_accIdx`, `_qIdx`, `_fIdx`, `_vgIdx`, `_sIdx`,
`_yIdx`) name what each Lagrangian coordinate becomes. The index lemmas `lagElimCoord_fIdx` and
`lagElimCoord_vgIdx` record the coordinate index assignment for the deformation-gradient and
velocity-gradient variables in the twelve-coordinate parcel.
:::

```
#check @BookProof.NsLagFourier.lRedIdx
#check @BookProof.NsLagFourier.lagElimCoord_fIdx
#check @BookProof.NsLagFourier.lagElimCoord_vgIdx
#check @BookProof.NsLagFourier.lagElimHom_X_fIdx
#check @BookProof.NsLagFourier.lagElimHom_X_vgIdx
```

:::paragraph
The degenerate part is the *rank-one* structure of the eliminated kinematics. The cofactor matrix
of the eliminated deformation gradient vanishes identically (`rankOne_cof_zero`), and with it the Piola
coupling that would carry the deformation-gradient square:
:::

 * `lagElimSubst_cofPoly` — the cofactor polynomial is the constant `0`;
 * `lagElimSubst_piola` — the Piola stress that multiplies it is annihilated;
 * `lagElimSubst_detPoly` — hence $`\det F = 0`;
 * `lagElimSubst_volumePoly` and `lagElimSubst_volumePoly_sq` — so the volume constraint
   $`\det F = 1` collapses to the constant $`-1`, whose square is `1`: it carries no field content
   and cannot couple to the field;
 * `lagElimSubst_lagResPoly` — the surviving form is the momentum equation, a *quadratic* symbol in
   the reduced velocities rather than a cubic one in the deformation gradient.

:::paragraph
This is the Lagrangian face of the same claim the Eulerian chapter makes: after the elimination the
only squares that carry field content are the momentum/viscous and advection forms — for both real
parts of each substituted form — and any deformation-gradient square is vacuous rather than merely
absent.  The consequence for the structure is a *removal* rather than a proof obligation: no
invariance under the deformation gradient, and no determinant identity inside the Hamiltonian, has to
be established, because the determinant is constant there.
:::

```
#check @BookProof.NsLagFourier.rankOne_cof_zero
#check @BookProof.NsLagFourier.lagElimSubst_cofPoly
#check @BookProof.NsLagFourier.lagElimSubst_piola
#check @BookProof.NsLagFourier.lagElimSubst_detPoly
#check @BookProof.NsLagFourier.lagElimSubst_volumePoly
#check @BookProof.NsLagFourier.lagElimSubst_volumePoly_sq
#check @BookProof.NsLagFourier.lagElimSubst_lagResPoly
```

:::paragraph
The rank-one collapse is a statement about the *reduced* Hamiltonian that the elimination
produces.  The full Lagrangian model — the one whose interacting outer operator is proved
essentially self-adjoint in {ref "ns-one-particle-hamiltonian"}[the Navier–Stokes one-particle
Hamiltonian and its Fock enclosure] — keeps the determinant, and
`BookProof/Ns/ChapterNsLagrangianDetConvolution.lean` writes it honestly in momentum space:
expanding `det(I + ∇ξ)` row by row turns the local cubic product into the *triple momentum
convolution* over signed tuples of modes with `w(τ 0) + w(τ 1) + w(τ 2) = q` (`detCoef`,
`det_deformation_eq` — exact at every point and every configuration, cross-mode minors
included, so the constraint is *not* the degenerate rank-one substitution above).  The
coefficients `volCoef q` of the residual `det F − 1` (`volume_residual_eq`) build the volume
penalty $`V_\kappa = (\kappa/2)\sum_q |\mathrm{volCoef}\,q|^2`, a real polynomial, non-negative at
every real configuration (`volPot_eval_nonneg`), whose zero set is exactly the incompressible
configurations (`det_eq_one_of_volPot_eq_zero`, for `κ > 0`).  This is the momentum-space
convolution device in its Lagrangian form: a product in coordinate space involving spatial
derivatives of the fields — here the three gradient factors inside the determinant — becomes a
convolution in momentum space inside the inner operator $`h`, matching the unified convolution
convention shared across the programme's field-theory sectors.
:::

:::paragraph
On that phase space the Koopman generator of the constrained flow — $`\dot\xi = v`,
$`\dot v = -\nu|k|^2 v - \partial V_\kappa/\partial\xi`, with the *exact* degree-five constraint
force — is treated by the generic Lyapunov criterion of
`BookProof/ChapterKoopmanLyapunovFarisLavine.lean`: for any polynomial vector field `G` and real
$`E \ge 0` with $`|G \cdot \nabla E| \le cE` pointwise, essential self-adjointness of
$`N = H_G^2 + E` on the Gauss–polynomial core implies essential self-adjointness of the
Koopman generator $`H_G` (`kvnGen_esa_of_lyapunov`).  The Lagrangian instance is
`BookProof/Ns/ChapterNsLagrangianDetFarisLavine.lean`: for the energy
$`E = 1 + \tfrac12|v|^2 + V_\kappa` the derivative along the flow is the sign-definite viscous
dissipation $`F \cdot \nabla E = -\nu\sum|k|^2v^2` (`lagFlux_eq` — the constraint force does
no net work, being the gradient of the potential part of `E`) and the divergence is constant
(`lagDiv_eq`), so the Faris–Lavine commutator bound
$`|\langle i[H_L, N_L]\rangle| \le 2\nu\Lambda\langle N_L\rangle` holds
(`lagComparison_commForm_bound`) and essential self-adjointness of the Lagrangian generator
follows from that of `N_L` (`lagKoopman_esa_of_comparison_esa`).  The essential
self-adjointness of `N_L` is discharged unconditionally by
`NsLagrangianComparisonEsa.lagComparison_esa` via
`KvnKato.lyapunovComparison_esa_poly` (the Eulerian leg's own comparison hypothesis
remains open), as on
{ref "ns-comparison-operator"}[the comparison-operator chapter]; incompressibility is imposed
by the penalty with bulk modulus $`\kappa`, and the limit $`\kappa \to \infty` is not taken.
In the more general *unconstrained compressible barotropic Lagrangian NS* formulation (no
$`\det F = 1` constraint; `ns_compressible_lagrangian.cdb`), $`J = \det F` remains a genuine
dynamical variable coupled to density through kinematic mass conservation $`\rho J = \rho_0`
and material energy $`W(J) = \rho_0 e(\rho_0/J)`, so the rank-one modewise collapse
(`lagElimSubst_detPoly`) shows why full cross-mode minors (`detCoef`) must be retained in the
momentum convolution.
:::

```
#check @BookProof.NsLagrangianDet.detCoef
#check @BookProof.NsLagrangianDet.det_deformation_eq
#check @BookProof.NsLagrangianDet.volume_residual_eq
#check @BookProof.NsLagrangianDet.volPot_eval_nonneg
#check @BookProof.NsLagrangianDet.det_eq_one_of_volPot_eq_zero
#check @BookProof.KoopmanLyapunov.kvnGen_esa_of_lyapunov
#check @BookProof.NsLagrangianDetFL.lagFlux_eq
#check @BookProof.NsLagrangianDetFL.lagDiv_eq
#check @BookProof.NsLagrangianDetFL.lagComparison_commForm_bound
#check @BookProof.NsLagrangianDetFL.lagKoopman_esa_of_comparison_esa
#check @BookProof.NsLagrangianComparisonEsa.lagComparison_esa
#check @BookProof.NsLagrangianComparisonEsa.lagKoopman_esa
```

# The Dual Grid Determines Which Determinants Can Be Reconstructed

:::paragraph
`BookProof/Ns/ChapterNsVolDomReconstruction.lean` proves the finite Fourier
reconstruction used for the Lagrangian volume penalty. On an $`N^3` box, a
character sum factorizes into three geometric sums. Two wave vectors alias
exactly when their dual components agree modulo the grid in every direction.
Agreement of a total wave number alone does not suffice. On a commensurate grid
with distinct residue labels, a constant determinant residual has only a
zero-mode coefficient, and the penalty is exactly $`(\kappa/2)\Lambda^2`.
:::

```
#check @BookProof.NsVolDomReconstruction.horth_of_lattice_commensurate
#check @BookProof.NsVolDomReconstruction.latBox_character_one_iff
#check @BookProof.NsVolDomReconstruction.volPot_of_single_mode_of_lattice_commensurate
```

:::paragraph
The wave-number labels and the constancy of the residual are still hypotheses;
the theorem does not derive them for arbitrary model data. Use the complete
sumset produced by determinant convolution, and prove that the selected grid
distinguishes it, before applying the single-mode reconstruction. The earlier
rank-one substitution is a reduced model; its collapsed determinant is not a
proof that a general deformation has no volume interaction. These identities
also supply no new ESA or continuum limit.
:::

# Where the Operator Chapters Carry This Out

:::paragraph
The elimination above produces the *reduced* forms; the operator questions they
raise are answered in two chapters of this book:
:::

 * {ref "ns-one-particle-hamiltonian"}[the Navier–Stokes one-particle Hamiltonian and its Fock
   enclosure] takes the reduced one-parcel family, exhibits the one-body generator
   $`H_{\rm sp} = H_{\rm visc} + H_{\rm advect}` as its single-parcel member, proves the two
   Faris–Lavine inequalities for the exact nonlinearity, and identifies the outer Hamiltonian as its
   second quantization $`d\Gamma(H_{\rm sp})` — creation on the left, annihilation on the right;
 * {ref "qg-elimination"}[eliminating the derivative variables in quantum gravity] does the same
   service for the vielbein sector of the $`R^2` model, where the elimination removes twenty-seven
   derivative components per momentum and still reproduces the vielbein self-interaction and the
   scalaron coupling verbatim.

# Summary

:::paragraph
The Fourier-elimination route, as verified here:
:::

 * the derivative coordinates are *eliminated* by a ring homomorphism (`nsElimHom`) that sends $`u_{i,j}` to $`i k_j u_i`, $`w_i` to $`-|k|^2 u_i` and $`y_j` to $`0`, cutting each parcel from twenty-one coordinates to six;
 * the residual and the incompressibility are pushed through it, `nsElimSubst_resPoly` and `nsElimSubst_divPoly`, becoming a *quadratic* symbol $`i (k \cdot u) u_i + q_i + \nu |k|^2 u_i` and a *linear* one $`i (k \cdot u)` — the cubic symbol of the gauge-fixed presentation is gone, so no ghost sector is needed for the definition;
 * the reduced Hamiltonian on $`L^2(\mathbb{R}^{6n})` is built with the same Weyl-ordered sum of squares (`redHam`), squaring *both* real-coefficient parts of each substituted form (the *definition* is the one-particle case $`n = 1`; `redHam` at general $`n` is that one-particle operator summed over the parcels, and the Fock operator `nsRedFullFockHam` is its particle-number-conserving lift $`d\Gamma(H_1)` — no further square is taken) — so the real pressure–viscous symbol $`q_i + \nu|k|^2 u_i` *and* the advection $`(k\cdot u)u_i` both sit inside squares, and the Hamiltonian keeps the Navier–Stokes nonlinearity in full; it is symmetric and bounded below (`redHam_symmetricOn`, `redHam_quadForm_nonneg`) and therefore has an unconditional positive self-adjoint Friedrichs extension;
 * the comparison operator of the Faris–Lavine criterion is free, and the convenient choice is this same lifted Friedrichs realization, on which the reduced Hamiltonian is essentially self-adjoint with `c = 0` (`nsRedFullOuterN_esa`, `nsRedFullOuterN_isPositiveSelfAdjointExtension`) — the advection is inside it rather than measured against it by a commutator estimate;
 * the reduced field family `redFieldN` is the honest one: `redFormPoly` collects, for each parcel, the real and imaginary parts of every surviving substituted form — the three real residual parts $`q_i + \nu|k|^2 u_i`, the three advection parts $`(k\cdot u)u_i` and the eliminated incompressibility $`k\cdot u` — and `redFieldN_advect` exhibits the advection as one of the squares of the Hamiltonian.
