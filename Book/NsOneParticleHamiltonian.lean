import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Navier–Stokes One-Particle Hamiltonian and Its Fock Enclosure" =>
%%%
tag := "ns-one-particle-hamiltonian"
%%%

# Orientation and Status

:::paragraph
*Framework contract (four separated NS operators — read first).* Within
`book.tex`'s nested-Fock / Mehler formalism, keep four distinct Navier–Stokes
realizations strictly separated: (1) *unconstrained compressible barotropic
Lagrangian NS* (the general theory *without* the incompressibility constraint
$`\operatorname{div} u = 0` or $`\det F = 1`: kinematic mass conservation
$`\rho \det F = \rho_0` and smooth barotrope $`W(J) = \rho_0 e(\rho_0/J)` make
pressure $`p = -dW/dJ = \rho^2 e'(\rho)` a local thermodynamic equation of
state — *PROVED in Lean 4* in `BookProof/Ns/ChapterNsCompressibleLagrangian.lean`
(audited 32/32 in `Work/NsCompressibleAudit.lean`), verified symbolically in
`ns_compressible_lagrangian.cdb` CHECK 1–19, documented in
`unfer/docs/VERIFY_NS_COMPRESSIBLE.md`, and checked in pure-`f64` numerics in
`ns_compressible_lagrangian_validation.rs`); (2) *weakly compressible penalty Lagrangian NS*
($`V_\kappa = \frac{\kappa}{2}\sum_q |(\det F - 1)^{(q)}|^2`, a quadratic-in-$`(J-1)`
barotropic special case at finite $`\kappa \ge 0`, proved unconditionally via
`lagComparison_esa` / `lagKoopman_esa` in `ChapterNsLagrangianComparisonEsa.lean`)
and the 1-parcel displaced oscillator `lagCanData`; (3) *Eulerian Fourier-eliminated
positive $`H_{\rm sp}`* (the `dΓ(H_sp)` record on $`L^2(\mathbb{R}^6)` in this
chapter, noting same-momentum parcel forms vs. full spatial momentum convolution);
and (4) *Eulerian signed Leray-Galerkin KvN $`H_{\rm NS}`* (conditional on
$`N_{\rm NS}` ESA, with Leray-energy surjectivity refuted by
`not_nsEnergy_surjective`, and derivative-field BRST closed in
`ChapterNsBrstDerivativeGauge.lean`).
:::

:::paragraph
The operator chapter of the derivative-variables thread for the Eulerian
Navier–Stokes route: it exhibits the reduced one-parcel family, proves the
one-body generator $`H_{\rm sp} = H_{\rm visc} + H_{\rm advect}` symmetric and
positive for the exact nonlinearity, and identifies the final Hamiltonian with
its second quantization $`d\Gamma(H_{\rm sp})` — every particle-number sector
is preserved. Read it after
{ref "fourier-elimination"}[the Fourier-elimination chapter], which fixed the
strategy of record; {ref "ns-comparison-operator"}[the next chapter] supplies
the Faris–Lavine comparison operator for the same Hamiltonian.
:::

:::paragraph
The route: why the final Hamiltonian is a one-particle statement, the momentum
variables (a diagonal derivative and a partial transform), the fibred model
identified with the scalar one, the constraint solved (the inverse field
momentum), the advection as a convolution, uniformity under the energy cutoff,
the one-body generator and the outer Hamiltonian as its second quantization,
why not the mainstream generator, the Lagrangian face (one parcel, then the
interacting whole), and what is verified versus open.
:::

:::paragraph
The proofs live in `BookProof.NsOneBody`, `BookProof.NsLagrangianOuterFock`,
`BookProof.NsFullLagrangianEsa`, `BookProof.NsAdvectionConvolution`,
`BookProof.NsCutoffUniformity`, `BookProof.NsFieldMomentumInverse`, and the
`BookProof.NsKoopman` / `BookProof.NsScalarFourier` / `BookProof.NsReducedCoreEsa`
family.
:::

# The Final Hamiltonian of Record, and Why It Is a One-Particle Statement

:::paragraph
The {ref "fourier-elimination"}[Fourier-elimination chapter] fixed the strategy: the derivative
variables are *eliminated* by a spatial Fourier transform, not constrained by a gauge symmetry, so
that no ghost sector and no cubic derivative symbol survives. This chapter records what the
elimination buys on the *operator* side, and states the final Hamiltonian of record in the shape
the whole programme uses — QYM, QED, QG and Navier–Stokes alike:
:::

$$`H = \sum_{i,j} h_{ij}\, C^\dagger(e_i)\, A(e_j),`

:::paragraph
the outer *second quantization* $`d\Gamma(h)` of an inner *one-particle* Hamiltonian $`h`,
with creation on the left and annihilation on the right. For Navier–Stokes the one-particle space of
the eliminated (reduced) sector is $`\mathcal{H}_{\mathrm{sp}} = L^2(\mathbb{R}^6)` — one parcel's six coordinates
$`(u_i, q_i)` — and the one-particle Hamiltonian is the Weyl-ordered sum of squares of the seven
reduced constraint forms,
:::

$$`H_{\rm sp} \;=\; H_{\rm visc} + H_{\rm advect},
\qquad
H_{\rm visc} = \tfrac12\sum_{m<6}\pi_m^2 + \tfrac12\sum_{r \in \text{vis}}\big({\rm mulOp}\,\Phi_r\big)^2,
\qquad
H_{\rm advect} = \tfrac12\sum_{i<3}\big((k\cdot u)\,u_i\big)^2.`

:::paragraph
Everything else in this chapter is the verification of the three claims that sentence contains: that
the one-particle operator really is that generator, that it is symmetric and bounded below so its
Friedrichs realization is a legitimate comparison operator, and that the outer Hamiltonian really is
its second quantization — no further square, no perturbation, no regularization.
:::

:::paragraph
The enclosure proves zero outer-vacuum energy. A ground statement also uses
the positivity of the specified $`H_{\rm sp}`; a gap above the unique outer
vacuum needs a strict absolute bound on its entire inner space. A lower bound
only off an inner zero mode is a different statement, and adding a scalar inside
$`h` adds a number term outside and changes the model.
:::

:::paragraph
As explained in {ref "fourier-elimination"}[the Fourier-elimination chapter],
spatial Fourier substitution turns a product $`f\,\partial_m g` into a momentum
convolution rather than a same-momentum polynomial on a single leg; identifying a
full spatial product with a reduced parcel realization requires the full convolution
coefficients and a common operator core, which is settled inside $`h` before outer
enclosure.
:::

# The Momentum Variables: a Diagonal Derivative and a Partial Transform

:::paragraph
The elimination is only as good as the momentum variables it introduces, so the first obligation of
the plan is that the spatial Fourier transform is a unitary on the one-particle space and that on it
the derivative is *multiplication by a real symbol* — the symbol of the eliminated constraint.
:::

:::paragraph
On $`L^2(V)`, `l2Fourier` is the Plancherel identification, `fourier_opL2_eq_mulSymbol` is the
statement that an operator whose Schwartz form is multiplication by a real symbol $`\sigma` *is*
multiplication by $`\sigma` after the transform, and `fourier_opL2_momentumOp` is the specialization
to $`\pi_m = -i\partial_m`, whose symbol is $`2\pi\langle\xi, m\rangle`. The companion
`foSymbolFn_add_fibre` says the symbol of a *spatial* family of directions is unchanged when the
frequency is moved by a vector orthogonal to them, and `spatialMomentum_esa` records that the
momentum family is essentially self-adjoint on the Schwartz core, so the derivative side of the
construction is a proved instrument rather than a formal manipulation:
:::

```
#check @BookProof.NsSpatialMultiplier.l2Fourier
#check @BookProof.NsSpatialMultiplier.fourier_opL2_eq_mulSymbol
#check @BookProof.NsSpatialMultiplier.fourier_opL2_momentumOp
#check @BookProof.NsSpatialMultiplier.foSymbolFn_add_fibre
#check @BookProof.NsSpatialMultiplier.spatialMomentum_esa
```

:::paragraph
The spatial transform must leave the *fibre* — the field's own variable — alone; otherwise there is
no elimination at all, only a change of variables in the whole space. The vector-valued model is
$`L^2(V; F)`, and the transform is `partialFourier`. Its one structural property is
`partialFourier_fibreOp`: it commutes with the pointwise action of *every* bounded operator of the
fibre, which is exactly what "partial" means. The derivative statement is
`fourier_vecMomentumOp_apply`, and the concrete Navier–Stokes instance is
$`F = L^2(W)`: `nsPartialFourier_fibreOp` (the transform leaves the field variable alone),
`nsPartialFourier_fibreFourier` and `nsPartialFourier_comp_fibreFourier_eq` (its composite with the
transform of the field variable is the full transform in both variables). A reusable by-product is
`postcompCLM`, the postcomposition of a Schwartz function with a continuous linear map of the target,
with `postcompCLM_lineDerivOp`, `fourier_postcompCLM` and `toLp_postcompCLM` — Mathlib does not
provide it.
:::

:::paragraph
The model so far is the vector-valued $`L^2(V; L^2(W))`. Its measure-theoretic
identification with the scalar $`L^2(V \times W)` — a Bochner–Fubini statement about
slices, which Mathlib does not have — is settled in the next section; nothing about
the elimination itself changed, only the description of the space on which it acts.
:::

```
#check @BookProof.NsPartialFourier.partialFourier
#check @BookProof.NsPartialFourier.partialFourier_norm
#check @BookProof.NsPartialFourier.partialFourier_fibreOp
#check @BookProof.NsPartialFourier.fourier_vecMomentumOp_apply
#check @BookProof.NsPartialFourier.nsPartialFourier
#check @BookProof.NsPartialFourier.nsPartialFourier_fibreOp
#check @BookProof.NsPartialFourier.nsPartialFourier_comp_fibreFourier_eq
#check @BookProof.NsPartialFourier.postcompCLM
```

# The Fibred Model Identified with the Scalar One

:::paragraph
The identification that the section above needed is a theorem, in two
steps that the reader should take in this order.
:::

:::paragraph
*Step one: currying.* `BookProof/Ns/ChapterNsScalarVectorCurry.lean` proves
$`L^2(V; L^2(W)) \cong L^2(V \times W)` outright, as the linear isometry
`curryLI`, for arbitrary $`\sigma`-finite measures. The route is the one a probabilist
would take: lift the two generator families — `fibMk a c`, the fibred element
$`x \mapsto a\,x \bullet c`, and `prodMk a c`, the scalar product $`(x,y) \mapsto a x \cdot c y`
— to the *algebraic* tensor product, where they are bilinear, show their inner
products agree on generators (`inner_prodMk` by Fubini, `inner_fibMk` pointwise)
hence everywhere, and conclude that the norms agree
(`norm_prodTensor_eq_norm_fibTensor`). Density of the generators on both sides
(`denseRange_fibTensor`, `denseRange_prodTensor`) then lets
`LinearEquiv.extendOfIsometry` assemble the unitary — no quotient by a kernel is
needed. The only genuinely new analysis is the $`\pi`–$`\lambda` induction
`ae_eq_zero_of_forall_setIntegral_rect_eq_zero`: an $`L^2` function of the product
measure whose integral over every finite-measure measurable rectangle vanishes is
zero almost everywhere.
:::

:::paragraph
*Step two: transport.* `BookProof/Ns/ChapterNsScalarFourier.lean` then carries the
spatial transform of the previous section to the scalar space *by conjugation*,
`nsScalarFourier := curryLI ∘ nsPartialFourier ∘ curryLI.symm`. No new analysis
enters: `nsScalarFourier_scalarFibreOp` is precisely the fibre-blindness of the
spatial transform in the scalar picture, `scalarFibreOp_prodMk` pinning an
operator of the fibre variable to $`1 \otimes T` on the product generators.
:::

:::paragraph
Two by-products are worth keeping even if one never speaks of Navier–Stokes again.
`curryLI_setIntegral_rect` says that currying *is* slicing, tested against the
rectangles: the integral of `curryLI f` over $`s \times t` is
$`\int_s \big(\int_t f\,x\,y\,d\nu\big)\,d\mu`. And `isSliceOf_curryLI` is the
pointwise version — for almost every $`x`, the fibre `f x` equals, almost
everywhere, the slice $`y \mapsto (\mathrm{curryLI}\,f)(x, y)` — proved through the
seminorm identity `lintegral_eLpNorm_slice_sq` and a Borel–Cantelli passage along
the dense span.
:::

```
#check @BookProof.NsScalarVectorCurry.curryLI
#check @BookProof.NsScalarVectorCurry.curryLI_fibMk
#check @BookProof.NsScalarVectorCurry.curryLI_indicator_prod
#check @BookProof.NsScalarVectorCurry.curryLI_setIntegral_rect
#check @BookProof.NsScalarVectorCurry.isSliceOf_curryLI
#check @BookProof.NsScalarVectorCurry.denseRange_fibTensor
#check @BookProof.NsScalarVectorCurry.denseRange_prodTensor
#check @BookProof.NsScalarVectorCurry.ae_eq_zero_of_forall_setIntegral_rect_eq_zero
#check @BookProof.NsScalarFourier.nsScalarFourier
#check @BookProof.NsScalarFourier.nsScalarFourier_norm
#check @BookProof.NsScalarFourier.scalarFibreOp
#check @BookProof.NsScalarFourier.scalarFibreOp_prodMk
#check @BookProof.NsScalarFourier.nsScalarFourier_scalarFibreOp
#check @BookProof.NsScalarFourier.nsScalarFourier_fibreFourier
```

:::paragraph
*Why this matters for the final Hamiltonian of record.* The NS final
Hamiltonian is the one-particle operator enclosed in creation and annihilation
operators, $`H = \sum_{ij} h_{ij}\, C^\dagger(e_i)\, A(e_j) = d\Gamma(h)`; the
elimination and the convolution device that define $`h` were carried out on the
*fibred* one-particle space. The identification above says the resulting $`h` is
an operator on the scalar $`L^2(\mathbb{R}^6)` the manuscript writes, so the
enclosure is taken over the right space: the two descriptions of the one-particle
space — the one the elimination is convenient on, and the one the enclosure is
stated on — are the same Hilbert space, up to a unitary that is now a theorem.
:::

# The Constraint Solved: the Inverse Field Momentum

:::paragraph
The derivative gauge, read as a substitution rather than as a symmetry, solves the constraint for the
derivative mode: $`u^{(1)}_j = p_j\,\pi^{-1}`, where $`\pi_m = -i\partial_m` is the field momentum in
the fibre variable. The genuine analytic question is the domain of $`\pi^{-1}`,
because $`\pi_m` is not boundedly invertible. The chapter settles it in the momentum representation of
the fibre variable, where — by `isMomInverse_momentumOp` — the field momentum *is* multiplication by
the real symbol $`\sigma(\xi) = 2\pi\langle\xi,m\rangle`:
:::

 * `volume_momSymbol_zero` and `momSymbol_ne_zero_ae`: the symbol vanishes only on a hyperplane, a
   Lebesgue-null set. Consequently `momentum_kernel_trivial` — there is no kernel to split off, the
   `u`-constant mode is not an $`L^2` state — and `isMomInverse_unique`, the
   inverse is single valued;
 * `isMomInverse_of_memLp` is the honest domain criterion (the divided symbol is square integrable),
   `momDomain` is that domain as a submodule, and `momDomain_dense` proves $`\pi^{-1}` densely
   defined by cutting off a neighbourhood of the hyperplane $`\{\sigma = 0\}`;
 * `isMomInverse_smul` is the physical identity $`u^{(1)}_j = p_j\pi^{-1}` and `eq_div_of_mul_eq_ae`
   its symbol form: a symbol $`t` with $`\sigma\cdot t = p` is $`p/\sigma` almost everywhere, so the
   derivative mode is *determined* by the constraint.

```
#check @BookProof.NsFieldMomentumInverse.momSymbol
#check @BookProof.NsFieldMomentumInverse.momSymbol_ne_zero_ae
#check @BookProof.NsFieldMomentumInverse.momentum_kernel_trivial
#check @BookProof.NsFieldMomentumInverse.isMomInverse_unique
#check @BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp
#check @BookProof.NsFieldMomentumInverse.momDomain_dense
#check @BookProof.NsFieldMomentumInverse.isMomInverse_smul
#check @BookProof.NsFieldMomentumInverse.isMomInverse_momentumOp
```

# The Advection Becomes a Convolution

:::paragraph
Eliminating the derivative does not make the nonlinearity disappear — it changes its *kind*: in
momentum space the advection is not a differential operator but a *convolution*. The chapter proves
the momentum-space identity that the reduced letters $`(k\cdot u)u_i` stand for, for Schwartz velocity
components on a finite-dimensional real inner-product space:
:::

 * `fourier_fourier_apply`: the double transform is the reflection, $`\mathcal F(\mathcal F f)(x) = f(-x)`;
 * `fourier_mul_eq_convolution`: the product-to-convolution theorem
   $`\mathcal F(f\,g)(Q) = \int \mathcal F f(q)\,\mathcal F g(Q-q)\,dq`, the *dual* of Mathlib's
   convolution theorem, obtained from it by Fourier inversion;
 * `fourier_lineDeriv_apply`: the derivative as a symbol,
   $`\mathcal F(\partial_m u)(q) = 2\pi i\,\langle q,m\rangle\,\mathcal F u(q)`;
 * `fourier_advection_convolution` and `fourier_advection_sum`: the main identity,
   $`\mathcal F[u_j\partial_m u_i](Q) = \int 2\pi i\,\langle q,m\rangle\,\hat u_i(q)\,\hat u_j(Q-q)\,dq`
   and its sum over a finite family of directions — the momentum-space replacement of the
   derivative-gauge generator.

:::paragraph
The normalization is Mathlib's, $`\mathcal F f(\xi) = \int e^{-2\pi i\langle x,\xi\rangle}f(x)\,dx`,
in which the convolution theorem carries no $`(2\pi)^{-d/2}` factors and the factor $`2\pi i\,q_j` is
the exact symbol of $`\partial_j`.
:::

```
#check @BookProof.NsAdvectionConvolution.fourier_fourier_apply
#check @BookProof.NsAdvectionConvolution.fourier_mul_eq_convolution
#check @BookProof.NsAdvectionConvolution.fourier_lineDeriv_apply
#check @BookProof.NsAdvectionConvolution.fourier_advection_convolution
#check @BookProof.NsAdvectionConvolution.fourier_advection_sum
```

# Uniformity Under the Energy Cutoff

:::paragraph
One obligation of the route is a *quantitative* one, and it is where the energy cutoff stops being
cosmetic: after the elimination the reduced forms carry the mode coefficients $`i k_j` and
$`-|k|^2`, and under the cutoff $`|k_j| \le \Lambda` they must be bounded by $`O(\Lambda)` *uniformly
in the parcel number `n`*, since that uniformity is what makes an $`\ell^2`-lift of the sector
Hamiltonians possible. For the reduced family:
:::

 * `norm_coeff_redVisc_le`, `norm_coeff_redAdvectPoly_le`, `norm_coeff_redMomentumPoly_le` and the
   headline `norm_coeff_redFormPoly_le`: every coefficient of every reduced form of every parcel is
   bounded by `cutoffBound ν Λ = 1 + 3Λ + 3|ν|Λ²` — the bound does not depend on the parcel number,
   on the parcel, on which of the seven forms is taken, or on the monomial;
 * `totalDegree_redFormPoly_le`: the reduced forms have degree at most two, uniformly;
 * `vars_redFormPoly_subset`: *parcel locality* — a reduced form involves only the six coordinates
   of its own parcel, so with the fixed number seven of forms per parcel the row/column (Schur) data
   of the sector Hamiltonians is independent of `n`;
 * `norm_coeff_redFormPoly_unbounded_of_no_cutoff`: the cutoff is *necessary* — without it the
   coefficients are unbounded, since the advection coefficient is $`k_j` itself.

:::paragraph
This settles the coefficient half of the uniformity obligation. The operator-level relative bound
with a constant independent of `n` is *not* proved here — and on the reduced route it is not needed
either, because the comparison actually used is the lifted Friedrichs extension of the reduced
Hamiltonian itself, for which the Faris–Lavine commutator constant is `c = 0`.
:::

```
#check @BookProof.NsCutoffUniformity.cutoffBound
#check @BookProof.NsCutoffUniformity.norm_coeff_redFormPoly_le
#check @BookProof.NsCutoffUniformity.totalDegree_redFormPoly_le
#check @BookProof.NsCutoffUniformity.vars_redFormPoly_subset
#check @BookProof.NsCutoffUniformity.norm_coeff_redFormPoly_unbounded_of_no_cutoff
```

# The One-Body Generator, and the Outer Hamiltonian as Its Second Quantization

:::paragraph
Now the operator itself. The seven one-parcel forms are `spFormPoly`, and
`redFormPoly_eq_liftParcel` identifies them with the `n`-parcel family parcel by parcel — the
one-body generator really is the single-parcel member of the reduced family, not a new object. The
generator `spHam` on a core representation of the Gauss–polynomial core of $`L^2(\mathbb{R}^6)` splits,
`spHam_eq_visc_add_advect` — $`H_{\rm sp} = H_{\rm visc} + H_{\rm advect}` — with `H_visc` carrying
the six momenta and the four non-advective squares and `H_advect` the three advection squares, whose
form is the momentum convolution of the previous section. Nothing is dropped and nothing is demoted
to a perturbation. The two Faris–Lavine inequalities then hold *for the exact nonlinear generator*:
:::

 * `spVisc_symmetricOn`, `spAdvect_symmetricOn`, `spHam_symmetricOn` — symmetry on the core;
 * `spVisc_quadForm_nonneg`, `spAdvect_quadForm_nonneg`, `spHam_quadForm_nonneg` — positivity, with
   `spHam_quadForm_split` adding the two form contributions back to the generator's;
 * `spAdvect_apply` — the advection half is the multiplication operator of the convolution form.

```
#check @BookProof.NsOneBody.spFormPoly
#check @BookProof.NsOneBody.redFormPoly_eq_liftParcel
#check @BookProof.NsOneBody.spHam_eq_visc_add_advect
#check @BookProof.NsOneBody.spVisc_symmetricOn
#check @BookProof.NsOneBody.spAdvect_symmetricOn
#check @BookProof.NsOneBody.spHam_quadForm_nonneg
#check @BookProof.NsOneBody.spHam_quadForm_split
#check @BookProof.NsOneBody.spAdvect_apply
```

:::paragraph
The comparison operator is the *Friedrichs realization of the generator itself* — `spFried`, with
`polyGaussCore_le_spFriedDom` the domain obligation — so the criterion is used in its `H = N`,
`c = 0` form (`spHam_commForm_zero`), and `spHam_esa_farisLavine` is the essential
self-adjointness of the one-particle operator, `spFried_isPositiveSelfAdjointExtension` the
extension statement. Then the second quantization: `nsOnePart` and `nsSpCol` are the generator in the
product Hermite basis, and `nsSpCol_isHermCol` / `nsSpCol_isPosCol` are the column conditions the
`dΓ` machinery needs:
:::

 * `nsSpDGamma_symmetricOn`, `nsSpDGamma_quadForm_nonneg`, `nsSpDGamma_friedrichs_extension`,
   `nsSpDGammaFried_isPositiveSelfAdjointExtension`;
 * *`nsSpDGamma_esa_farisLavine`* — essential self-adjointness of $`d\Gamma(H_{\rm sp})` on the
   domain of its lifted comparison operator;
 * `nsSpDGamma_number_conserving` — every particle-number sector is preserved, so the outer operator
   is *quadratic* in the outer ladders (this is the structural reason a quartic nonlinearity costs
   nothing at the outer level: it lives entirely in the one-particle matrix elements);
 * `nsSpDGamma_one_particle` — on the one-particle sector $`d\Gamma` *is* the generator;
 * `spHam_stone_flow` and `nsSpDGamma_stone_flow` — by Stone's theorem each realization generates a
   strongly continuous one-parameter unitary group, which is the single-time package of the route.

```
#check @BookProof.NsOneBody.spFried
#check @BookProof.NsOneBody.polyGaussCore_le_spFriedDom
#check @BookProof.NsOneBody.spHam_esa_farisLavine
#check @BookProof.NsOneBody.nsSpCol
#check @BookProof.NsOneBody.nsSpDGamma_quadForm_nonneg
#check @BookProof.NsOneBody.nsSpDGamma_esa_farisLavine
#check @BookProof.NsOneBody.nsSpDGamma_number_conserving
#check @BookProof.NsOneBody.nsSpDGamma_one_particle
#check @BookProof.NsOneBody.nsSpDGamma_stone_flow
```

:::paragraph
One structural identification used to be a *reading* and is now a theorem. The reduced `n`-parcel
Hamiltonian is the sum of `n` copies of the one-body generator — the `p`-th copy written in that
parcel's six coordinates and six momenta — not merely something that behaves as if it were. The
parcel summand is `redParcelHam` (symmetric and positive by `redParcelHam_symmetricOn` /
`redParcelHam_quadForm_nonneg`), `redHam_eq_sum_parcel` is the decomposition at the one-particle
level, `nsRedFullFockHam_sector_sum_parcel` transports it to the outer Hamiltonian's `n`-parcel
sector, and `weylOpDom_block_sum` is the general regrouping of a Weyl-ordered sum of squares into
blocks — the bookkeeping that makes the parcel decomposition compatible with the outer sum.
:::

```
#check @BookProof.NsOneBody.redParcelHam
#check @BookProof.NsOneBody.redParcelHam_symmetricOn
#check @BookProof.NsOneBody.redParcelHam_quadForm_nonneg
#check @BookProof.NsOneBody.redHam_eq_sum_parcel
#check @BookProof.NsOneBody.nsRedFullFockHam_sector_sum_parcel
#check @BookProof.NsOneBody.weylOpDom_block_sum
```

# Why Not the Mainstream Generator

:::paragraph
There is a tempting alternative one-particle operator, and it is the wrong one for the
$`H = N`, `c = 0` shortcut. The *mainstream* incompressible Navier–Stokes system
$`\dot u = -\nu A u + B(u,u)`, with Leray's energy identity $`\sum_i u_i B_i = 0` and the
Liouville identity $`\sum_i \partial_i B_i = 0`, has its own Hamiltonian — the
Koopman–von Neumann (Liouville) generator
$`H_{\rm NS} = -\tfrac i2\sum_m(\pi_m F_m + F_m\pi_m)` of the induced flow on wave functions,
which is *not* a Weyl-ordered sum of squares:
:::

 * `kvnPoly` / `nsKoopmanOp` — the Hamiltonian with the *exact* nonlinearity (no truncation, no
   linearization, no perturbative splitting), and `nsKoopmanOp_symmetricOn` — it is symmetric on the
   Gauss–polynomial core, so it passes the first Faris–Lavine requirement;
 * `quadP_starP` — the antiunitary conjugation $`C\psi = \bar\psi` anticommutes with it, so the
   numerical range is *symmetric about zero*; `gpair_hermite_kvn` computes the exact one-mode
   Hermite matrix element and shows the advection drops out by a degree-parity selection rule,
   while the viscous part grows like `n`;
 * `nsKoopmanOp_not_bounded_below` and `nsKoopmanOp_not_positive` — *the conclusion*: for
   $`\nu > 0` and one positive Stokes eigenvalue the quadratic form of $`H_{\rm NS}` is unbounded
   below. The mainstream generator can never be the positive comparison operator `N`.

:::paragraph
Unlike the positive eliminated generator $`H_{\rm sp}`, therefore, the signed Koopman generator
requires a separate comparison operator — the Leray energy $`N_E = 1 + \|u\|^2` on the
mainstream leg, or the square comparison $`H_{\rm NS}^2 + E` — together with an analysis of
affine drifts (Stokes and Oseen) and the Baire surjectivity obstruction on the Gauss core.
{ref "ns-comparison-operator"}[The next chapter] develops that comparison theory in full.
:::

```
#check @BookProof.NsKoopman.kvnPoly
#check @BookProof.NsKoopman.nsKoopmanOp_symmetricOn
#check @BookProof.NsKoopman.quadP_starP
#check @BookProof.NsKoopman.gpair_hermite_kvn
#check @BookProof.NsKoopman.nsKoopmanOp_not_bounded_below
#check @BookProof.NsKoopman.nsKoopmanOp_not_positive
```

# The Lagrangian Face: One Parcel, Then the Interacting Whole

:::paragraph
The Lagrangian (material-coordinate) description carries two enclosure results, and they must
be read apart.  The *one-parcel* Lagrangian Hamiltonian
$`h = \tfrac12\sum_i P_i^2 + \nu\sum_i Q_i^2 + f\cdot P` on the trajectory space
$`\ell^2(\mathrm{Fin}\,3 \to \mathbb{N})` is unconditionally essentially self-adjoint on the
finite-mode Hermite core for every $`\nu > 0` and every constant force `f`
(`LagrangianCanonical.lagCan_esa`).  `BookProof/Ns/ChapterNsLagrangianOuterFockEsa.lean` carries
it — with no new hypothesis — into the final-Hamiltonian form: the enclosure $`d\Gamma(h)`,
creation on the left and annihilation on the right, is essentially self-adjoint on the
finite-particle domain over that core (`lagOne_dGamma_esa` — the mechanism is the
second-quantization lift `EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa`:
graph-core transfer from the one-particle row `lagCan_esa`, with symmetry from
`EsaOneParticle.symmetricOn_dGammaCoreOp_of_esa`), on the bosonic and fermionic Fock
spaces and their Hilbert direct sums (`lagOne_bosonicFock_esa`, `lagOne_fermionicFock_esa`,
`lagOne_hbosonicFock_esa`).  For the finite-mode penalty Lagrangian Koopman generator,
`lagComparison_esa` and `lagKoopman_esa` (`BookProof/Ns/ChapterNsLagrangianComparisonEsa.lean`)
now discharge the `N_L` hypothesis *unconditionally* via the Kato-flow Lyapunov comparison
$`P = E + \tfrac12|\xi|^2` (at finite bulk modulus $`\kappa \ge 0` — a weakly compressible
quadratic-in-$`(J-1)` special case of unconstrained compressible barotropic Lagrangian NS),
feeding `lagKoopman_dGamma_esa_of_comparison_esa` unconditionally as well. Moreover,
for any positive symmetric inner operator $`h`, `BookProof/ChapterSecondQuantizationFriedrichs.lean`
proves unconditional Friedrichs and unitary-flow conservation
$`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` (ready to wire onto `spHam` and `lagCompN`
without an eigenbasis assumption).  The scope of `lagOne_dGamma_esa` is the *non-interacting*
$`d\Gamma(h)`: on the `n`-parcel sector it acts as $`\sum_p 1 \otimes \cdots \otimes h \otimes \cdots \otimes 1`.
:::

```
#check @BookProof.NsLagrangianComparisonEsa.lagComparison_esa
#check @BookProof.NsLagrangianComparisonEsa.lagKoopman_esa
#check @BookProof.NsBrstDerivativeGauge.nsDerivBrstCharge_comm_hamiltonian
```

:::paragraph
On the *comparison* side of this same face, adding a bounded symmetric constraint term `C`
preserves essential self-adjointness on the Hermite core (`lagConstr_esa` in
`BookProof/Ns/ChapterNsComparisonEsa.lean`), completing the square
$`N = h + \tfrac12|f|^2 = \tfrac12\sum_i (P_i + f_i)^2 + \nu\sum_i Q_i^2` supplies a
non-negative comparison operator (`lagCompN_esa`, `lagCompN_nonneg`), and
`BookProof/ChapterLiftedComparisonEsa.lean` lifts `dΓ(N) + 1` to the finite-particle core
(`liftedComparison_esa`). Under the final-Hamiltonian convention, none of these comparison
objects is the Hamiltonian of record, which stays $`d\Gamma(h)` (and $`d\Gamma(H_{\rm sp})` on
the Eulerian face); see {ref "ns-comparison-operator"}[the comparison-operator chapter] for the
details and the separate closure of the Koopman comparison $`N_L = H_L^2 + E`.
:::

:::paragraph
The *interacting* outer Hamiltonians — the parcel-coupled Lagrangian `lagFullFockHam` and its
Eulerian companion — are *not* second quantizations of a one-body operator: the gauge-fixing
forms couple neighbouring parcels, and the Piola and `det F − 1` forms have degree two and
three.  The enclosure theorem therefore does not apply to them, and the question is different:
is the outer operator itself essentially self-adjoint on its finite-parcel core?
`BookProof/Ns/ChapterNsFullLagrangianFockEsa.lean` answers yes, for all real couplings and with no
new analysis: every `n`-parcel sector is a Weyl-type operator with distinct momentum coordinates
and real polynomial forms (`lagSectorHam_eq_weylPoly`, `nsSectorHam_eq_weylPoly`, both `rfl`),
hence essentially self-adjoint on the Gauss–polynomial core by the general instrument
`weylPoly_esa` (`lagSectorHam_esa`, `nsSectorHam_esa`); the sectors glue to the finite-parcel
core by the direct-sum theorem (`lagFullFockHam_esa`, `nsFullFockHam_esa`); and consequently
the lifted Friedrichs realization of the earlier module is *the* self-adjoint extension
(`lagFullFockHam_selfAdjointExtension_unique`, `nsFullFockHam_selfAdjointExtension_unique`).
:::

:::paragraph
*Convention and boundary.*  These two interacting operators are the *auxiliary*
Weyl-ordered sum-of-squares operators of the comparison layers, not the final Hamiltonian of
record — which remains the one-particle `h` enclosed creation-left / annihilation-right (the
*reduced* outer operator `nsRedFullFockHam` is such an enclosure; these two are not).  What the
result buys for the final-Hamiltonian programme is the comparison side: the auxiliary operator
is now known to be essentially self-adjoint with a unique extension, so the Faris–Lavine legs
that consume it as `N` consume a theorem rather than an assumption about its realization.
Nothing is claimed about the non-semibounded Koopman generator, no continuum limit is taken,
and no spectral information follows.
:::

```
#check @BookProof.NavierStokesFlow.LagrangianCanonical.lagCan_esa
#check @BookProof.NsLagrangianOuterFock.lagOneOp_esa
#check @BookProof.NsLagrangianOuterFock.lagOne_dGamma_esa
#check @BookProof.NsLagrangianOuterFock.lagOne_bosonicFock_esa
#check @BookProof.NsLagrangianOuterFock.lagKoopman_dGamma_esa_of_comparison_esa
#check @BookProof.NsFullLagrangianEsa.lagSectorHam_esa
#check @BookProof.NsFullLagrangianEsa.lagFullFockHam_esa
#check @BookProof.NsFullLagrangianEsa.lagFullFockHam_selfAdjointExtension_unique
#check @BookProof.NsFullLagrangianEsa.nsSectorHam_esa
#check @BookProof.NsFullLagrangianEsa.nsFullFockHam_esa
#check @BookProof.NsFullLagrangianEsa.nsFullFockHam_selfAdjointExtension_unique
```

# Unconstrained Compressible Barotropic Lagrangian Navier–Stokes

:::paragraph
*Why drop incompressibility in Lagrangian variables?* In Eulerian
incompressible Navier–Stokes, imposing $`\operatorname{div} u = 0` turns the
pressure into a nonlocal second-class constraint solved via the pressure-Poisson
equation $`\Delta p = -\operatorname{div}[(u\cdot\nabla)u]`. In the *most
general unconstrained compressible barotropic Lagrangian theory*
(`BookProof/Ns/ChapterNsCompressibleLagrangian.lean`, audited 32/32 in
`Work/NsCompressibleAudit.lean`), each fluid parcel is labeled by its initial
material coordinate $`a \in \mathbb{R}^3`, displacement $`\xi(a)`, deformation
gradient $`F = I + \nabla_a \xi`, and volume ratio $`J = \det F > 0`. There is
*no* $`\det F = 1` or $`\operatorname{div} u = 0` constraint at all: mass
conservation $`\rho J = \rho_0` is purely kinematic.
:::

## Thermodynamics, Legendre Duality, and Cavitation

:::paragraph
Given any smooth barotropic internal energy $`e(\rho)` with reference density
$`\rho_0 > 0`, the stored elastic/thermodynamic energy density is
$`W(J) = \rho_0 e(\rho_0 / J)`. Differentiating with respect to the volume
ratio yields the variational pressure $`p = -dW/dJ = \rho^2 e'(\rho)`
(`hasDerivAt_storedEnergy`), the specific enthalpy satisfies $`dh = dp/\rho`
(`hasDerivAt_enthalpy`), and the Legendre transform gives the positive
Hamiltonian density $`H = |\pi|^2/(2\rho_0) + \rho_0 e(\rho_0/J)`
(`hamDensity_legendre`). For a polytropic gas ($`\gamma > 1`), the pressure is
strictly positive, the adiabatic sound speed squared is strictly positive, the
energy decreases with volume ratio, and the energy diverges as $`J \to 0^+` — a
built-in *cavitation barrier* (`polytropic_cavitation_tendsto_atTop`). Crucially,
the finite-$`\kappa` penalty $`V_\kappa = \tfrac{\kappa}{2}(J - 1)^2` of
`NsLagrangianDetFL` is revealed to be simply the *quadratic weakly compressible
special case* (`hasDerivAt_weaklyCompressibleEnergy`).
:::

```
#check @BookProof.NsCompressibleLagrangian.BarotropicEOS.hasDerivAt_storedEnergy
#check @BookProof.NsCompressibleLagrangian.BarotropicEOS.hasDerivAt_enthalpy
#check @BookProof.NsCompressibleLagrangian.BarotropicEOS.hamDensity_legendre
#check @BookProof.NsCompressibleLagrangian.polytropic_pressure
#check @BookProof.NsCompressibleLagrangian.polytropic_soundSpeed_pos
#check @BookProof.NsCompressibleLagrangian.polytropic_hasDerivAt_negPressure
#check @BookProof.NsCompressibleLagrangian.polytropic_cavitation_tendsto_atTop
#check @BookProof.NsCompressibleLagrangian.hasDerivAt_weaklyCompressibleEnergy
```

## Unconditional Koopman ESA and Nested-Fock Enclosure

:::paragraph
For any coercive polynomial barotropic/elastic energy $`W(F) \ge 0` paired with
nonnegative shear ($`\mu`) and bulk ($`\zeta`) viscous dissipation
$`\Phi \ge 0` (`CompLagNsData`), the Lyapunov energy-plus-displacement function
obeys the exact flux and divergence identities (`compLagFlux_eq`,
`compLagDiv_eq`). Kato's flow pipeline therefore yields *unconditional*
essential self-adjointness and unitary Stone flow for both the comparison
operator and the compressible Lagrangian Koopman generator, plus its nested-Fock
enclosures $`d\Gamma(H)` — recovering the weakly compressible $`V_\kappa` theory
as the special case `compLagData_of_penalty_pot`:
:::

```
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagFlux_eq
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagDiv_eq
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagComparison_esa
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagKoopman_esa
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagKoopman_inner_flow
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagKoopman_dGamma_esa
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagKoopman_hbosonicFock_esa
#check @BookProof.NsCompressibleLagrangian.compLagData_of_penalty_pot
```

## Continuous-Momentum Acoustic Fiber, Gaplessness, PVM, and Convolutions

:::paragraph
Linearizing the barotropic fluid about a uniform state of sound speed $`c > 0`
gives the continuous-momentum acoustic fiber
$`h_{\mathrm{ac}}(\vec{k}, s) = \tfrac12\pi_s^2 + \tfrac12 c^2 |\vec{k}|^2 s^2`
on $`L^2(\mathbb{R}^3_k \times \mathbb{R}_s)`. Unlike the confined harmonic
oscillator comparison `lagCanData` (whose artificial gap is $`\omega = \sqrt{2\nu}`),
physical sound waves satisfy $`\omega = c|\vec{k}| \to 0` and are *provably
gapless* (`nsAcoustic_ir_no_gap`). The fiber satisfies unconditional inner/outer
ESA, Friedrichs flow conservation
$`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` (alongside the Eulerian
counterpart `nsSp_outerStoneFlow_eq_gammaBosonic`), exact center-of-mass
translation commutation with Dirac's $`L^2` obstructions and `DensityMix`
return-amplitude invariance, and Borel PVMs fixing $`\Omega_{\mathrm{out}}` at
energy $`0`. Finally, the nonlinear density-weighted pressure gradient
$`\rho^{-1}\partial_m p` and derivative products $`(\partial_m f)(\partial_n g)`
transform into exact Schwartz momentum-space convolutions inside $`h`:
:::

```
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_inner_esa
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_outer_esa
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_outerStoneFlow_eq_gammaBosonic
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_ir_no_gap
#check @BookProof.NsCompressibleLagrangian.nsAcousticTranslationU_comm_innerStoneFlow
#check @BookProof.NsCompressibleLagrangian.nsAcousticOuterTranslationU_comm_outerStoneFlow
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_no_translation_invariant_nonzero_vector
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_pure_projector_not_translation_invariant
#check @BookProof.NsCompressibleLagrangian.nsAcoustic_const_k_not_square_integrable
#check @BookProof.NsCompressibleLagrangian.nsAcousticTranslationMix_return_amplitude_eq
#check @BookProof.NsCompressibleLagrangian.nsAcousticOuterTranslationMix_return_amplitude_eq
#check @BookProof.NsCompressibleLagrangian.nsAcousticInnerPvm_singleton_zero_eq_zero
#check @BookProof.NsCompressibleLagrangian.nsAcousticOuterPvm_vacuum_fixed
#check @BookProof.NsCompressibleLagrangian.fourier_densityWeightedPressure_convolution
#check @BookProof.NsCompressibleLagrangian.fourier_gradProd_convolution
#check @BookProof.NsCompressibleLagrangian.nsSp_outerStoneFlow_eq_gammaBosonic
```

# What Is Verified, and What Is Open

:::paragraph
The verified layer, in one list:
:::

 * the eliminated sector's one-particle operator $`H_{\rm sp} = H_{\rm visc} + H_{\rm advect}` is
   the single-parcel member of the reduced family (`redFormPoly_eq_liftParcel`), symmetric and
   positive on the Gauss core for the *exact* nonlinearity (`spHam_symmetricOn`,
   `spHam_quadForm_nonneg`), with a Friedrichs realization as comparison and `c = 0`
   (`spHam_esa_farisLavine`);
 * its second quantization $`d\Gamma(H_{\rm sp})` is essentially self-adjoint on the lifted domain,
   preserves particle number, and restricts to the generator on the one-particle sector
   (`nsSpDGamma_esa_farisLavine`, `nsSpDGamma_number_conserving`, `nsSpDGamma_one_particle`), and the
   `n`-parcel reduced Hamiltonian is the sum over parcels of the one-body generator
   (`redHam_eq_sum_parcel`, `nsRedFullFockHam_sector_sum_parcel`);
 * every sector of the reduced Hamiltonian is a Weyl-type operator with momenta in distinct
   coordinates and real polynomial forms, so the Kato-type theorem applies: each `redHam n` is
   essentially self-adjoint on the Gauss–polynomial core of $`L^2(\mathbb{R}^{6n})` (`redHam_esa`;
   the case `n = 1` is a one-particle statement), and the reduced outer operator
   `nsRedFullFockHam` is essentially self-adjoint on its finite-parcel core, not only on the
   domain of its own Friedrichs realization (`nsRedFullFockHam_esa`,
   `BookProof/Ns/ChapterNsReducedCoreEsa.lean`);
 * the one-body generator itself is essentially self-adjoint on the Gauss–polynomial core of
   $`L^2(\mathbb{R}^6)` (`spHam_esa`, one-particle), and $`d\Gamma(H_{\rm sp})` is essentially
   self-adjoint on the symmetrized tensor power of that core for every particle number, on the
   bosonic Fock space, and — unsymmetrized, creation left / annihilation right — on the
   finite-particle domain (`nsSp_bosonic_core_esa`, `nsSp_bosonicFock_esa`,
   `nsSp_hbosonicFock_esa`, `nsSp_dGamma_esa`, `BookProof/Ns/ChapterNsSymmetricSector.lean`);
 * the momentum variables are honest: a unitary partial transform that leaves the fibre alone, a
   derivative that is a real symbol, a densely defined $`\pi^{-1}` with trivial kernel, and the
   advection as a convolution whose coefficients are $`O(\Lambda)` uniformly in the parcel number;
 * the vector-valued space $`L^2(V; L^2(W))` is identified unitarily with the scalar
   $`L^2(V \times W)` (`curryLI`, `BookProof.NsScalarVectorCurry`), and `nsScalarFourier`
   (`BookProof.NsScalarFourier`) carries the spatial transform across it, so the elimination and
   the enclosure act on one and the same one-particle space;
 * the parcel sectors $`L^2(\mathbb{R}^{6n})` are identified unitarily at the Hilbert-space level
   with the tensor powers of the one-particle space by `BookProof/ChapterL2TensorPowerUnitary.lean`
   (`tensorPowUnitary`, `parcelSectorUnitary`, `nsParcelSectorUnitary`, and `nsFockUnitary` for
   the whole Fock space $`\bigoplus_n L^2(\mathbb{R}^6)^{\otimes\hat n}`);
 * the mainstream generator is symmetric but *indefinite*, so it cannot be the comparison operator
   of the criterion; its own leg carries the Leray-energy or square comparison instead.

:::paragraph
What remains open on this leg, stated as obligations rather than as caveats:
:::

 * the operator-level relative bound with a constant independent of the parcel number — not needed on
   the reduced route, where the comparison is the lifted Friedrichs realization;
 * the *operator-level* transport through `nsParcelSectorUnitary` (carrying the sector derivation of
   $`H_{\rm sp}` on $`\mathrm{polyGaussCore}^{\otimes n}` to the parcel operator of
   `nsRedFullFockHam` on its core), and the identification with the occupation-number ($`\ell^2`)
   spelling `dGammaOp (nsSpCol …)`, for which the graded-band Schur gate does not apply (the quartic
   one-body generator violates its entry-growth condition);
 * on the mainstream leg, the surjectivity of $`N_E + 1` on a concrete domain, and the lift of
   that comparison operator to the nested-Fock setting. The domain cannot be the Gauss core:
   for $`d \ge 1`, $`N_E + 1` maps the core into itself and the core is a proper subspace of
   $`L^2(\mathbb{R}^d)` (Baire), so the surjectivity hypothesis of
   `nsKoopman_esa_of_energy_comparison` is false (`not_nsEnergy_surjective`,
   `BookProof/Ns/ChapterNsEnergySurjectivityObstruction.lean`);
 * *unconstrained compressible barotropic Lagrangian NS* (`NS-C1`–`NS-C3`,
   `NS-F1`–`NS-F2`) is now *PROVED in Lean 4*
   (`BookProof/Ns/ChapterNsCompressibleLagrangian.lean`, audited 32/32 in
   `Work/NsCompressibleAudit.lean`), covering barotropic thermodynamics and
   Legendre duality, polytropic cavitation barrier, unconditional
   `CompLagNsData` Koopman ESA and outer $`d\Gamma` lifts, continuous-momentum
   gapless acoustic fiber with Friedrichs conservation, `DensityMix` translation
   invariance, Borel PVM, `nsSp_outerStoneFlow_eq_gammaBosonic`, and Schwartz
   density-weighted pressure / gradient-product convolutions (documented
   alongside `ns_compressible_lagrangian.cdb` in
   `unfer/docs/VERIFY_NS_COMPRESSIBLE.md`). What remains *open* on the
   compressible Lagrangian side: non-polynomial $`e(\rho)` operator ESA near
   cavitation ($`J \to 0^+`), shock formation, and migrating the Rust tests off
   legacy forward-Krylov to zero-hypothesis `ShiftInvert` SIRK dyadic live
   certificates;
 * classical Clay Navier–Stokes PDE global smooth existence/uniqueness (`Contention D5`) and
   shock formation remain strictly separate and open.

```
#check @BookProof.NsReducedCoreEsa.redHam_esa
#check @BookProof.NsReducedCoreEsa.nsRedFullFockHam_esa
#check @BookProof.NsSymmetricSector.spHam_esa
#check @BookProof.NsSymmetricSector.nsSp_bosonic_core_esa
#check @BookProof.NsSymmetricSector.nsSp_bosonicFock_esa
#check @BookProof.NsSymmetricSector.nsSp_dGamma_esa
#check @BookProof.NsEnergySurjectivityObstruction.not_nsEnergy_surjective
#check @BookProof.L2TensorPower.tensorPowUnitary
#check @BookProof.L2TensorPower.parcelSectorUnitary
#check @BookProof.L2TensorPower.nsParcelSectorUnitary
#check @BookProof.L2TensorPower.nsFockUnitary
```
