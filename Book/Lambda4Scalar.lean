import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Real Scalar Field: Continuous-Momentum λφ⁴" =>
%%%
tag := "lambda4-sector"
%%%

# Orientation: One Scalar Field, Fully Continuous

:::paragraph
This chapter is the scalar entry of the final-Hamiltonian convention. The object is
a single real scalar field in the continuum: the coordinates of
$`L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)` are $`(\varphi, k_1, k_2, k_3)`,
all continuous. Only $`\varphi` carries a conjugate momentum. The gradient term is
the diagonal momentum multiplier $`\tfrac12 |k|^2 \varphi^2`, integrated over
$`k`, so there is no discrete momentum sum, no spatial lattice, and no
spatial-derivative jet constraint. What is discrete is only the SIRK Krylov window
in which finite matrices are read off.
:::

:::paragraph
The one-particle Hamiltonian is
:::

$$`h = \tfrac12 p_\varphi^2
     + \tfrac12 (k_1^2 + k_2^2 + k_3^2)\,\varphi^2
     + \tfrac{\lambda}{4}\,(\varphi^2 - v^2)^2 .`

:::paragraph
The double-well wall lives in $`\varphi`; the three momenta enter only as
multipliers. The second-quantization operations of the
{ref "second-quantization-esa"}[second-quantization chapter] then act on
$`h`: the outer Hamiltonian is $`d\Gamma(h)`, creation on the left and
annihilation on the right, so every particle-number sector is preserved.
:::

:::paragraph
In {ref "free-field"}[`book.tex`'s free-field parametrization] and
Quadratic Ordering, position/momentum $`k \in \mathbb{R}^3` and field
amplitude $`\varphi \in \mathbb{R}` are decoupled coordinates of
$`L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)`, coupled only via the
diagonal quadratic gradient multiplier $`\tfrac{1}{2}|k|^2\varphi^2`. Because
the $`\lambda\phi^4` potential $`\tfrac{\lambda}{4}(\varphi^2 - v^2)^2`
contains no field derivatives, no jet constraints, no cross-momentum quartic
convolution, and no outer quartic couplings are needed: `momContModel` and
$`H = d\Gamma(h_{\mathrm{cont}})` already define the full continuous 3+1D
scalar theory in this formalism, with the non-derivative self-interaction
inside the one-particle operator $`h` and the outer Hamiltonian purely
quadratic $`d\Gamma(h)`. Moreover, `BookProof.SecondQuantizationFriedrichs`
proves unconditionally that both the canonical Friedrichs extension
$`(d\Gamma(h))_F = \overline{d\Gamma(h_F)}` and its multiplicative unitary
flow $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` are conserved on both the
completed tensor Fock space `FockH` and the completed bosonic Fock space
`hbosonicFock` without assuming boundedness or one-particle essential
self-adjointness.
:::

:::paragraph
*Role as the simplest Standard-Model sub-theory.* Before turning to QED,
Yang–Mills, and the full Standard Model, keep in mind that continuous-momentum
$`\lambda\phi^4` is both a complete interacting field theory in its own right
and the *radial Higgs blueprint* for the entire SM thread. Every core idea of
`book.tex`'s nested-Fock formalism appears here in its simplest possible form:
decoupled $`(\vec{k}, \varphi)` coordinates, a single quadratic outer lift
$`H = d\Gamma(h)` preserving inner constants, unconditional Friedrichs flow
conservation $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}`, Borel PVMs,
center-of-mass `DensityMix` translation invariance, and certified Shift-Invert
SIRK error bounds. Adding gauge fields yields
{ref "free-field"}[continuous-momentum QED] (abelian, gapless) and
{ref "quantization-time-evolution"}[Yang–Mills] (non-abelian, gapped at
$`\vec{k} = \vec{0}`); combining all three with chiral matter gives
{ref "standard-model"}[the full Standard Model].
:::

| Claim | Formal status |
| :--- | :--- |
| inner Hamiltonian on the Gauss polynomial core | defined (`momContModel`), symmetric, positive |
| unit-parameter one-particle gap | proved: $`7/64` (`unitMomCont_inner_gap`) |
| general $`(\lambda, v)` inner gap & closure floor | proved: $`\mathrm{contGap}(p) = \tfrac{7}{32}\alpha > 0` (`momCont_inner_gap`, `momCont_closure_floor`) |
| $`L^2` parity unitaries & closed commutation | proved (`fieldParityL2_clExt`, `spatialParityL2_clExt`) |
| bosonic sector lift & zero-vacuum gap | proved (`sector_gap`, `momCont_outer_gap`, `momCont_zeroVacuum_closure_gap`) |
| outer vacuum ground state (existence & nonnegativity) | proved (`Model.vacuum_ground`) |
| unique outer vacuum ground state | proved for general $`(\lambda, v)` (`momCont_vacuum_unique_ground`, `momCont_clExt_eq_zero_iff`) |
| orthogonal spectral split, Borel measure & full PVM | proved for non-cyclic operators: resolvent integral (`momCont_orthogonal_spectral_decomposition`, `outerSpectralMeasure_integral_resolvent_res`), `outerPvm`, `innerPvm`, gap projections (`innerPvm_Iio_contGap_eq_zero`, `outerPvm_Iio_zero_eq_zero`, `outerPvm_Ioo_zero_contGap_eq_zero`), and `(outerPvm p).p {0} = vacuumProj` (`outerPvm_singleton_zero_eq_vacuumProj`) |
| odd-parity one-particle gap & closure floor | proved: $`39/64` (`unitMomCont_inner_gap_odd`, `unitMomCont_closure_floor_odd`) |
| general finite-rank Duhamel, signed-amplitude, orthogonality-defect & restart bounds | proved (`duhamel_state_error_bound`, `duhamel_signed_amplitude_bound`, `norm_sq_sub_of_orthogonality_defect`, `restarted_duhamel_state_error_bound`) |
| $`C = 1` & leaky SIRK, $`\Gamma(e^{-it h_F})` outer flow, $`n`-particle return & outer $`\Gamma(P)` parity | proved (`phi4_sirk_error_bound_selfAdjoint`, `phi4_sirk_error_bound_leaky`, `momCont_outerStoneFlow_eq_gammaBosonic`, `momCont_outer_return_prob_error`, `outerFieldParity_comm_outerStoneFlow`, `outerSpatialParity_comm_outerStoneFlow`) |
| Neumann inverse stability & exact dyadic CRT–Duhamel return bounds | proved (`neumann_inv_perturbation`, `dyadic_crt_exact_recovery`, `phi4_crt_duhamel_return_bound`, `phi4_dyadic_crt_duhamel_return_bound`) |
| continuous gradient, wall polarization & dispersion floor | proved (`fourier_grad_energy_eq`, `localizedWall_polarization`, `momCont_dispersion_floor`) |
| rank-one return loss | proved: mean $`17/8`, defect $`553/32` |
| rank-two $`S_3` certificate | proved in the kernel from rational data |
| two-sided return interval at $`t = 1/100` | proved: $`[319447/320000,\ 39999/40000]` |
| shift law $`d\Gamma(h + c) = d\Gamma(h) + c N_{\rm out}` | proved (`outerHam_add_const`) |
| one-particle outer sector | proved: acts as $`h` (`outerHam_oneParticle_eq`) |
| finite packet family & exchange-term obstruction | proved: $`d\Gamma(B)` positive ESA; exchange term unbounded below (`packetExchangeFam_two_unbounded_below`) |
| unbounded Borel calculus & a-priori uniform-in-rank / cutoff decay rates | _not claimed_ |

# The Gap and the Outer Vacuum

:::paragraph
The analytic input is an uncertainty identity. For the Gaussian core the
position and momentum representatives satisfy, for every $`\alpha > 0`,
:::

$$`\tfrac{\alpha}{2}\|\psi\|^2
   \le \tfrac12\bigl(\|P_j\psi\|^2 + \alpha^2\|X_j\psi\|^2\bigr),`

:::paragraph
so the harmonic part of the wall alone bounds the quadratic form below. The
double-well minimum then contributes a positive constant, giving the uniform
bound
:::

```
#check @BookProof.Phi4.unitMomCont_inner_gap
```

:::paragraph
The bound is unconditional: it is a statement about the polynomial core, not a
numerical enclosure and not a hypothesis. Lifting it, the completed outer
Hamiltonian has a ground state — the vacuum is a unit vector, the closure
annihilates it, and the quadratic form is nonnegative everywhere:
:::

```
#check @BookProof.Phi4.Model.vacuum_ground
```

:::paragraph
Two $`\mathbb{Z}_2` facts accompany the gap and are proved separately: the field
reflection $`\varphi \mapsto -\varphi` and the spatial parity
$`k \mapsto -k` are superselection symmetries of the inner operator, so the
sectors they define are preserved rather than mixed.
:::

# Continuous Fourier Identities

:::paragraph
The gradient term is a statement about the Fourier transform, and it is proved
for Schwartz functions on a finite-dimensional real inner-product space. A
directional derivative becomes multiplication by $`2\pi i \langle k, m\rangle`,
so the squared gradient is diagonal multiplication by the square of that symbol:
:::

```
#check @BookProof.Phi4.fourier_grad_sq_identity
```

:::paragraph
The quartic composite is the other half. The transform of the pointwise square
is the convolution of the field with itself, and the transform of the fourth
power is the convolution integral over the continuous momentum space:
:::

```
#check @BookProof.Phi4.psiField_eq_fourier_mul
#check @BookProof.Phi4.fourier_phi4_composite_integral
```

:::paragraph
These are the identities behind "no derivative convolutions": the potential is
evaluated pointwise, and only the *composite pair* is integrated. Nothing here
introduces a jet coordinate or a discrete momentum sum.
:::

# The Rank-One Return

:::paragraph
The first finite diagnostic is a single Gaussian seed. On it the inner
Hamiltonian is close to a scalar multiple of the identity, and the residual is
computed exactly: the mean is $`17/8` and the squared defect is
$`553/32` times the seed norm.
:::

```
#check @BookProof.Phi4.unitMomCont_defect_norm_sq
#check @BookProof.Phi4.unitMomCont_rankOne_error
```

:::paragraph
Squaring the error avoids a square root normalization on the Gaussian. The
consequence is a quantitative return probability: after time $`t` the overlap
with the initial seed loses at most $`(553/32)\,t^2` of its squared mass.
:::

```
#check @BookProof.Phi4.unitMomCont_return_probability
```

# The Exact Rank-Two Certificate

:::paragraph
The second diagnostic is the exact $`S_3`-symmetric rank-two window. Eleven
rows record the polynomial action of the unit inner Hamiltonian on the symmetric
modes in the unnormalized product-Hermite basis, with the Hermite Gram weights
carried alongside. The matrices are rational and are transcribed from the
recorded numerical fixture; every finite identity is checked in the kernel, so no
floating-point value enters the certificate. The window retains the reversed
modes and the generator is real-symmetric in the Gram form:
:::

```
#check @BookProof.Phi4.MomRankTwo.window_hermitian
#check @BookProof.Phi4.MomRankTwo.defect_split
```

:::paragraph
The certificate's content is a *separation of two error sources*: the part of
the defect inside the retained window and the part outside it are bounded
separately, so a shifted-solve comparison and a truncation comparison cannot be
confused with one another.
:::

# The Two-Sided Return Interval

:::paragraph
Combining the rational transport of the certificate to $`\mathbb{C}` with the
mechanical identity of the Mehler evolution — speed and acceleration bounds, and
the transverse Gram inequality — gives a two-sided enclosure at a fixed time.
Both endpoints are rational, and the estimate needs no numerical input:
:::

```
#check @BookProof.Phi4.MomRankTwo.unitMomCont_return_interval
```

:::paragraph
At $`t = 1/100` the squared return lies in
$`[319447/320000,\ 39999/40000]`, i.e. between $`0.99827` and $`0.99998` of the
seed mass. This is a finite-horizon, finite-window statement: it certifies the
orbit of the recorded model at one time, not a continuum spectral edge.
:::

:::paragraph
A companion Cadabra2/SymPy (§5b) signed-overlap enclosure at $`t = 1/100` uses
the real bilinear transpose $`M^T` and outward downward rounding (`amp_floor`)
in `phi4_momentum_nested.cdb` / `phi4_rank2_amplitude_bound.json` (checked
against the full-action `fock_sirk` test
`rank_two_signed_amplitude_bound_binds_the_full_action`): the signed-overlap
upper bound $`1846747/2500000000` and amplitude charge $`654097/625000000`
certify the rational return enclosure
$`[9957696603/10000000000,\ 9999513983/10000000000]`, whose general
finite-rank Duhamel mechanism is proved in `ChapterScalarAmplitudeDefect` below.
:::

# Operations on the Outer Sector

:::paragraph
Two structural facts about $`d\Gamma` are proved for an *arbitrary* one-particle
operator and then specialized to the scalar model. The first is the shift law:
second quantization is affine along $`A \mapsto A + c\,\mathbf{1}`, and the
increment is $`c` times the outer number operator $`N_{\rm out}`, which acts on
the $`n`-particle sector as multiplication by $`n`.
:::

```
#check @BookProof.Phi4.Model.outerHam_add_const
```

:::paragraph
The second is the one-particle identification: in degree one the outer
Hamiltonian acts exactly as the inner Hamiltonian. Together with the
general-parameter gap and zero-vacuum sector lift proved next, this is what makes
the outer vacuum the unique ground state of the scalar enclosure.
:::

```
#check @BookProof.Phi4.Model.outerHam_oneParticle_eq
```

:::paragraph
The proofs are purely algebraic in the sector derivation: additivity and
homogeneity of the derivation in the one-particle operator, the derivation of the
inclusion being the particle number, and then the specialization. The module
contains no axiom and no `sorry`.
:::

# General-Parameter Gap, Parity, and Bosonic Sector Lift

:::paragraph
The unit-parameter floor $`7/64` generalizes unconditionally to every admissible
coupling and vacuum expectation value $`(\lambda, v)`. Setting
$`\alpha = \min\bigl(\tfrac{1}{2v^2},\,\tfrac{1}{2},\,\tfrac{\lambda}{2}\bigr) > 0`
and completing the quartic square around the shifted centre
$`v^2 + \alpha^2/\lambda` leaves a nonnegative quartic remainder together with
the harmonic lower bound at scale $`\alpha`. Thus the inner Hamiltonian has the
strict positive gap $`\mathrm{contGap}(p) = \tfrac{7}{32}\alpha > 0` on the
Gauss–polynomial core (`momCont_inner_gap`), and passing to the graph closure
preserves that floor across the full closed domain (`momCont_closure_floor`).
:::

:::paragraph
By contrast, a naive one-well quadratic bound around $`\varphi = +v` fails
pointwise at the opposite minimum $`\varphi = -v`, where the double well
vanishes while $`(\lambda v^2/4)(\varphi - v)^2 = \lambda v^4 > 0`
(`shifted_well_comparison_false`). That obstruction explains why the merged-well
uncertainty completion is essential even in the even sector.
:::

:::paragraph
To transport the two $`\mathbb{Z}_2` symmetries beyond the polynomial core, each
orthogonal matrix $`O` induces a measure-preserving rotation on
$`\mathbb{R}^4`, hence a unitary composition operator on all of
$`L^2(\mathbb{R}^4)`. Specializing to field reflection $`\varphi \mapsto -\varphi`
and spatial parity $`k \mapsto -k` gives the unitaries `fieldParityL2` and
`spatialParityL2`, which extend the core symmetries and preserve the closed
operator domain, commuting with the closed inner Hamiltonian (`fieldParityL2_clExt`,
`spatialParityL2_clExt`). Moreover, in the unit-parameter odd field-parity
sector ($`\varphi \mapsto -\varphi` eigenvalue $`-1`), the core floor $`39/64`
lifts to the full closed domain (`unitMomCont_closure_floor_odd`), and both
$`L^2` parities commute with the inner Stone flow
(`fieldParityL2_comm_innerStoneFlow`, `spatialParityL2_comm_innerStoneFlow`)
and lift via second quantization to outer unitaries commuting with the outer
Stone flow (`outerFieldParity_comm_outerStoneFlow`,
`outerSpatialParity_comm_outerStoneFlow`).
:::

:::paragraph
To lift the inner gap to the outer Fock space, `tensor_lower_bound` and
`sum_tensor_norm_lower_bound` reduce an arbitrary algebraic tensor to a finite
orthonormal slice on which the tensor quadratic form splits as a sum of
one-particle forms. Applying this slot-by-slot across the $`n`-particle sector
yields the sectorwise edge $`n \cdot \mathrm{contGap}(p)` (`Model.sector_gap`).
Summing over sectors with vanishing degree-zero component gives the outer form
gap `momCont_outer_gap` (and `momCont_outer_gap_sub` without restricting the
vacuum component).
:::

```
#check @BookProof.Phi4.contGap_pos
#check @BookProof.Phi4.momCont_inner_gap
#check @BookProof.Phi4.momCont_closure_floor
#check @BookProof.Phi4.shifted_well_comparison_false
#check @BookProof.Phi4.fieldParityL2
#check @BookProof.Phi4.spatialParityL2
#check @BookProof.Phi4.fieldParityL2_clExt
#check @BookProof.Phi4.spatialParityL2_clExt
#check @BookProof.TensorBound.tensor_lower_bound
#check @BookProof.TensorBound.sum_tensor_norm_lower_bound
#check @BookProof.Phi4.Model.sector_gap
#check @BookProof.Phi4.momCont_outer_gap
#check @BookProof.Phi4.momCont_outer_gap_sub
```

# Unique Outer Vacuum, Orthogonal Split, and Borel Spectral Measure

:::paragraph
On a general `Model`, `Model.vacuum_ground` establishes that the outer vacuum is
a unit vector annihilated by the closure and that the outer quadratic form is
nonnegative everywhere, but it does not by itself prove uniqueness. For the
continuous-momentum model, passing `momCont_outer_gap_sub` through the graph
closure yields the closed form gap `momCont_zeroVacuum_closure_gap` on
`zeroVacuumSubspace 4`. Because the degree-zero Fock sector is one-dimensional,
any vector in the kernel of the closed outer Hamiltonian has a zero-vacuum part
killed by the gap, forcing the kernel to equal the one-dimensional vacuum line
(`momCont_vacuum_unique_ground`, `momCont_clExt_eq_zero_iff`).
:::

:::paragraph
The orthogonal projection `vacuumProj` onto `vacuumLine` decomposes the Fock
space into `vacuumLine` and `(vacuumLine)ᗮ = zeroVacuumSubspace 4`. By symmetry
of the closed operator, the form floor on `(vacuumLine)ᗮ` becomes the norm gap
`momCont_orthogonal_norm_gap`, giving the spectral decomposition
`momCont_orthogonal_spectral_decomposition`: every vector in the closed domain
splits orthogonally into a vacuum piece killed by the Hamiltonian and an
orthogonal piece bounded below in norm by `contGap p`. On the inner space, where
there is no degree-zero sector, the same gap rules out any eigenvalue of modulus
below `contGap p` (`momCont_inner_no_low_eigenvalues`).
:::

:::paragraph
From the outer Stone flow, pushing forward the Riesz spectral measure of the
unitary Cayley transform along the real energy coordinate `outerEnergy p` defines
a finite Borel measure `outerSpectralMeasure p ξ` on $`\mathbb{R}` of total mass
$`\|\xi\|^2` (`outerSpectralMeasure_univ`) that represents continuous functional
calculus pairings (`outerSpectralMeasure_integral_cfc`). For the resolvent
symbol $`\lambda \mapsto (\lambda + i)^{-1}`, the Cayley symbol and the energy
symbol disagree only at the point at infinity $`z = 1`. Since a normal
operator's spectral measure carries no atom at a non-eigenvalue
(`spectralMeasure_singleton_eq_zero_of_injective`) and $`1 - V = -2i(A + i)^{-1}`
is injective, $`z = 1` carries zero spectral mass
(`outerCayley_spectralMeasure_singleton_one_eq_zero`), yielding the unconditional
resolvent integral identity (`outerSpectralMeasure_integral_resolvent`,
`outerSpectralMeasure_integral_resolvent_res`). Pushing forward the general
non-cyclic spectral PVM (`spectralPvmGeneral`) along the energy coordinate
constructs both `outerPvm` and `innerPvm` directly for the non-cyclic
continuous-momentum operators, together with inner $`z = 1` independence
(`innerBorelCalculus_indep_at_one`), vanishing below the respective mass gaps
(`innerPvm_Iio_contGap_eq_zero`, `outerPvm_Iio_zero_eq_zero`,
`outerPvm_Ioo_zero_contGap_eq_zero`), and the exact zero-energy identity
`(outerPvm p).p {0} = vacuumProj` (`outerPvm_singleton_zero_eq_vacuumProj`).
`ChapterScalarSpectralPvm` also proves the bounded Borel functional calculus
Stone-flow identifications (`borelCalculus_exp_eq_stoneU`,
`innerBorelCalculus_exp_eq_innerStoneFlow`,
`outerBorelCalculus_exp_eq_outerStoneFlow`), resolvent recovery
(`innerBorelCalculus_res_neg_one_eq`, `outerBorelCalculus_res_neg_one_eq`),
unbounded Borel functional calculus for unbounded measurable symbols
(`unboundedBorelDom`, `unboundedBorelApply`, `unboundedBorelApply_id`,
`innerUnboundedBorel`, `outerUnboundedBorel`), and unitary commutation with
spectral projections (`pvm_comm_of_comm_unitary`).
:::

```
#check @BookProof.Phi4.momCont_vacuum_unique_ground
#check @BookProof.Phi4.momCont_zeroVacuum_closure_gap
#check @BookProof.Phi4.momCont_clExt_eq_zero_iff
#check @BookProof.Phi4.vacuumProj
#check @BookProof.Phi4.momCont_orthogonal_norm_gap
#check @BookProof.Phi4.momCont_orthogonal_spectral_decomposition
#check @BookProof.Phi4.outerSpectralMeasure
#check @BookProof.Phi4.outerSpectralMeasure_univ
#check @BookProof.Phi4.outerSpectralMeasure_integral_cfc
#check @BookProof.Phi4.momCont_inner_no_low_eigenvalues
#check @BookProof.Phi4.spectralMeasure_singleton_eq_zero_of_injective
#check @BookProof.Phi4.outerCayley_spectralMeasure_singleton_one_eq_zero
#check @BookProof.Phi4.outerSpectralMeasure_integral_resolvent
#check @BookProof.Phi4.outerSpectralMeasure_integral_resolvent_res
#check @BookProof.Phi4.outerPvm
#check @BookProof.Phi4.innerPvm
#check @BookProof.Phi4.innerBorelCalculus_indep_at_one
#check @BookProof.Phi4.not_mem_spectrum_cayley_of_coercive
#check @BookProof.Phi4.innerPvm_Iio_contGap_eq_zero
#check @BookProof.Phi4.outerPvm_Iio_zero_eq_zero
#check @BookProof.Phi4.outerPvm_Ioo_zero_contGap_eq_zero
#check @BookProof.Phi4.outerPvm_singleton_zero_eq_vacuumProj
#check @BookProof.Phi4.borelCalculus_exp_eq_stoneU
#check @BookProof.Phi4.innerBorelCalculus_exp_eq_innerStoneFlow
#check @BookProof.Phi4.outerBorelCalculus_exp_eq_outerStoneFlow
#check @BookProof.Phi4.innerBorelCalculus_res_neg_one_eq
#check @BookProof.Phi4.outerBorelCalculus_res_neg_one_eq
#check @BookProof.Phi4.unboundedBorelDom
#check @BookProof.Phi4.unboundedBorelApply
#check @BookProof.Phi4.unboundedBorelApply_id
#check @BookProof.Phi4.innerUnboundedBorel
#check @BookProof.Phi4.outerUnboundedBorel
#check @BookProof.Phi4.pvm_comm_of_comm_unitary
```

# Continuous Wall Polarization, Dispersion Floor, and the Exchange-Term Obstruction

:::paragraph
To connect the fibrewise model back to spatial Schwartz fields, Plancherel over
an arbitrary orthonormal basis turns the spatial gradient energy into the
continuous momentum integral
$`\tfrac12 \int (2\pi\|k\|)^2 |\hat\varphi(k)|^2` (`fourier_grad_energy_eq`),
with no discrete momentum grid. Localizing the double-well potential by a
Schwartz envelope $`\chi` gives a finite-energy Plancherel identity
(`localizedWall_energy`), and for a two-profile superposition $`a f_0 + b f_1`
the localized wall expands with the exact mixed quartic coefficient $`6 a^2 b^2`
(`localizedWall_polarization`). On the Gaussian core, whenever the continuous
gradient energy dominates $`\tfrac12 k_0^2 \|X_0 \psi\|^2` (encoding momentum
support $`\|k\| \ge k_0`), the inner Hamiltonian satisfies the sharp dispersion
floor $`(k_0/2)\|\psi\|^2` (`momCont_dispersion_floor`), independent of Krylov
cutoff or rank.
:::

:::paragraph
Passing from a single fibre to an arbitrary finite family of $`n` real Schwartz
packets produces the real symmetric kinetic-plus-wall block matrix
`packetBlockFam`, which is unconditionally positive semidefinite for
$`\lambda \ge 0` (`packetFamilyPSD_of_real`). Its number-conserving second
quantization $`d\Gamma(B)` therefore admits a positive self-adjoint Friedrichs
extension (`packetFamily_friedrichs_extension_of_real`).
:::

:::paragraph
However, expanding the full quartic interaction on multiple packet modes also
generates the number-changing exchange operator
$`T = \sum_{j \ne k} (a_k^\dagger)^2 a_j^2`, included alongside $`d\Gamma(B)` in
`packetFamilyOpWithExchange`. Although $`T` is symmetric on the
finite-occupation core (each summand's adjoint is the swapped pair), it is
neither positive — on the two-mode trial state $`|2,0\rangle - |0,2\rangle` it
has eigenvalue $`-2` (`packetExchangeFam_two_not_nonneg`) — nor bounded below:
along the chain trial states $`|2m, 2m\rangle - |2m-2, 2m+2\rangle`, its
quadratic form drops as $`-2\,\mathrm{chainCoef}(m) \le -2 m^2 \to -\infty`
(`packetExchangeFam_two_unbounded_below`). Positivity and Friedrichs extensions
of $`d\Gamma(B)` therefore cannot transfer naively to the exchange-coupled
truncation without controlling the full quartic energy — reinforcing why the
nested-Fock $`d\Gamma(h)` architecture keeps non-derivative self-interactions inside the
one-particle operator $`h` so the outer dynamics stays quadratic and conserves both the
Friedrichs extension and its unitary flow.
:::

```
#check @BookProof.Phi4.fourier_grad_energy_eq
#check @BookProof.Phi4.localizedWall_energy
#check @BookProof.Phi4.localizedWall_polarization
#check @BookProof.Phi4.momCont_dispersion_floor
#check @BookProof.Phi4.packetFamilyPSD_of_real
#check @BookProof.Phi4.packetFamily_friedrichs_extension_of_real
#check @BookProof.Phi4.packetFamilyOpWithExchange
#check @BookProof.Phi4.packetExchangeFam_two_not_nonneg
#check @BookProof.Phi4.packetExchangeFam_two_unbounded_below
```

# Duhamel Error Bounds, Second-Quantized Flows, and CRT Stability

:::paragraph
Beyond fixed two-dimensional rank-two witnesses, the general finite-rank Duhamel
machinery in `ChapterScalarAmplitudeDefect` bounds arbitrary numerical
trajectories $`w(t)` staying in the generator's domain with continuous residual
$`r(s) = w'(s) + i T w(s)`: exact state error (`duhamel_state_error_bound`),
second-order time-reversal signed return-amplitude error
(`duhamel_signed_amplitude_bound`), return-probability propagation
(`return_prob_error_of_amplitude_error`), Krylov orthogonality-defect control
(`norm_sq_sub_of_orthogonality_defect`), and multi-step restart error
accumulation (`restarted_duhamel_state_error_bound`). On the SIRK side,
`ChapterScalarSirkIntegration` instantiates the unconditional $`C = 1`
self-adjoint bound (`phi4_sirk_error_bound_selfAdjoint`), leaky truncated-basis
error (`phi4_sirk_error_bound_leaky`), numerical-ball and exponential
numerical-range SIRK bounds (`phi4_sirk_numericalBall_error_bound`,
`phi4_sirk_numericalRange_decay_bound`), non-growing SIRK error budgets and
positive Hashimoto shifts, restart accumulation
(`phi4_sirk_restart_accumulation`), single-time shift-invert convergence
(`phi4_window_singleTime_shiftInvert_tendsto`), finite-window cutoff flow and
return-probability defect bounds (`phi4_window_flow_error_bound`,
`phi4_window_return_prob_error_bound`), the outer flow specialization
`outerStoneFlow p t = Γ(innerStoneFlow p t)` (`momCont_outerStoneFlow_eq_gammaBosonic`)
via `gammaBosonic_stoneU_eq_friedrichs_stoneU`, $`n`-particle tensor-power
return-amplitude factorization (`momCont_outer_purePow_return_amplitude`,
`momCont_outer_return_prob_error`), inner and outer $`\Gamma(P)` parity
commutation with both the Stone flow and the Borel PVMs (`fieldParityL2_comm_innerPvm`,
`outerFieldParity_comm_outerPvm`, `outerSpatialParity_comm_outerPvm`), the
outer antilinear time reversal `outerConj = Γ(conjL2)`
(`outerConj_outerStoneFlow`), the general-$`(\lambda, v)` closure
dispersion-wall floor and ball-mass transfer
(`momCont_closure_dispersion_wall_floor`, `dispersion_wall_floor_of_ball_mass`),
and the odd-parity lower bound lifted to the closed domain for both unit and
general $`(\lambda, v)` parameters (`unitMomCont_closure_floor_odd`,
`contGapOdd`, `momCont_closure_floor_odd`). Together with `ChapterScalarMomRankTwo`,
the exact rational matrix witnesses yield `MomRankTwo.phi4_rank2_uSirk_error_bound`.
Finally, `ChapterScalarCrtCertificate` proves Banach-algebra Neumann inverse
stability (`neumann_inv_perturbation`), zero-error dyadic CRT recovery at scale
$`S = 2^K` (`dyadic_crt_exact_recovery`, `crtSystem_3_5_7_11`), and combined
IEEE-754 dyadic and Horner-interval CRT–Duhamel return-probability bounds
(`phi4_crt_duhamel_return_bound`, `phi4_dyadic_crt_duhamel_return_bound`,
`phi4_ieee_dyadic_crt_duhamel_return_bound`,
`phi4_rank2_dyadic_crt_return_certificate`,
`phi4_horner_certInterval_duhamel_return_bound`).
:::

```
#check @BookProof.Phi4.duhamel_inner_eq
#check @BookProof.Phi4.duhamel_inner_eq_all
#check @BookProof.Phi4.duhamel_state_error_bound
#check @BookProof.Phi4.duhamel_signed_amplitude_bound
#check @BookProof.Phi4.return_prob_error_of_amplitude_error
#check @BookProof.Phi4.norm_sq_sub_of_orthogonality_defect
#check @BookProof.Phi4.restarted_duhamel_state_error_bound
#check @BookProof.Phi4.phi4_sirk_error_bound_selfAdjoint
#check @BookProof.Phi4.phi4_sirk_error_bound_leaky
#check @BookProof.Phi4.phi4_sirk_numericalBall_error_bound
#check @BookProof.Phi4.phi4_sirk_numericalRange_decay_bound
#check @BookProof.Phi4.phi4_sirk_restart_accumulation
#check @BookProof.Phi4.phi4_window_singleTime_shiftInvert_tendsto
#check @BookProof.Phi4.phi4_window_flow_error_bound
#check @BookProof.Phi4.phi4_window_return_prob_error_bound
#check @BookProof.Phi4.momCont_innerStoneFlow_eq_friedrichs
#check @BookProof.Phi4.momCont_outerStoneFlow_eq_gammaBosonic
#check @BookProof.Phi4.momCont_outer_purePow_return_amplitude
#check @BookProof.Phi4.momCont_outer_return_prob_error
#check @BookProof.Phi4.fieldParityL2_comm_innerStoneFlow
#check @BookProof.Phi4.spatialParityL2_comm_innerStoneFlow
#check @BookProof.Phi4.outerFieldParity_comm_outerStoneFlow
#check @BookProof.Phi4.outerSpatialParity_comm_outerStoneFlow
#check @BookProof.Phi4.fieldParityL2_comm_innerPvm
#check @BookProof.Phi4.spatialParityL2_comm_innerPvm
#check @BookProof.Phi4.outerFieldParity_comm_outerPvm
#check @BookProof.Phi4.outerSpatialParity_comm_outerPvm
#check @BookProof.Phi4.outerConj
#check @BookProof.Phi4.outerConj_outerStoneFlow
#check @BookProof.Phi4.unitMomCont_closure_floor_odd
#check @BookProof.Phi4.contGapOdd
#check @BookProof.Phi4.momCont_closure_floor_odd
#check @BookProof.Phi4.momCont_closure_dispersion_wall_floor
#check @BookProof.Phi4.dispersion_wall_floor_of_ball_mass
#check @BookProof.Phi4.MomRankTwo.phi4_rank2_uSirk_error_bound
#check @BookProof.Phi4.neumann_inv_perturbation
#check @BookProof.Phi4.dyadic_crt_exact_recovery
#check @BookProof.Phi4.dyadic_crt_matrix_exact_recovery
#check @BookProof.Phi4.phi4_crt_duhamel_return_bound
#check @BookProof.Phi4.phi4_dyadic_crt_duhamel_return_bound
#check @BookProof.Phi4.phi4_ieee_dyadic_crt_duhamel_return_bound
#check @BookProof.Phi4.phi4_rank2_dyadic_crt_return_certificate
#check @BookProof.Phi4.phi4_horner_certInterval_duhamel_return_bound
#check @BookProof.Phi4.norm_apply_exp_sub_taylor_le
#check @BookProof.Phi4.phi4_taylor_duhamel_return_bound
#check @BookProof.Phi4.phi4_window_duhamel_vector_tail
#check @BookProof.Phi4.phi4_shiftInvert_numBall
#check @BookProof.Phi4.phi4_sirk_apriori_realShift_decay
#check @BookProof.Phi4.phi4_sirk_apriori_complexShift_decay
#check @BookProof.Phi4.phi4_flowSymbol
#check @BookProof.Phi4.phi4_flowSymbol_taylor_bound
#check @BookProof.Phi4.polyWindow
#check @BookProof.Phi4.phi4_window_boundary_band_bound
#check @BookProof.Phi4.phi4_window_cutoff_rate_of_moment_bound
#check @BookProof.Phi4.norm_sq_sub_projOp_polyWindow_le
#check @BookProof.Phi4.hn_phi4PolyHam_le
#check @BookProof.Phi4.phi4_window_residual_le_of_hn_moment
#check @BookProof.Phi4.phi4_window_cutoff_rate_of_hn_moment_integral
#check @BookProof.Phi4.phi4_window_cutoff_rate_of_hn_moment_bound
#check @BookProof.Phi4.phi4_window_return_prob_error_of_hn_moment_integral
#check @BookProof.Phi4.phi4_window_return_prob_error_of_hn_moment_bound
#check @BookProof.Phi4.LiveCert.c8_live_crt_duhamel_certificate
#check @BookProof.Phi4.LiveCert.c8_live_return_enclosure
#check @BookProof.Phi4.LiveCert.c2_live_return_enclosure
```

# Momentum Constraint as a Center-of-Mass Gauge Symmetry

:::paragraph
Because `momContModel` has coordinates $`(\varphi, k_1, k_2, k_3)` with zero momentum derivative in $`k`, spatial translations in the center-of-mass referential ($`\vec{P}_{\mathrm{tot}} = \vec{0}`) act on $`L^2(\mathbb{R}^4)` through the unitary phase multiplier `momContTranslationU a` ($`\psi(\varphi, k) \mapsto e^{i a \cdot k}\psi(\varphi, k)`). Truncated Taylor expansions in $`k` preserve the core domain and converge in $`L^2` by Gaussian-absorbed dominated convergence, so `momContTranslationU a` preserves `clDom`, commutes with `clExt`, commutes unconditionally with `innerStoneFlow` and `innerPvm`, and lifts to `outerTranslationU a := Γ(momContTranslationU a)` commuting with `outerStoneFlow` and `outerPvm`.
:::

:::paragraph
Extending Dirac's obstruction to continuous $`L^2(\mathbb{R}^4)`, no nonzero vector is invariant under all `momContTranslationU a` (`no_translation_invariant_nonzero_vector`), no rank-one pure projector $`|\psi\rangle\langle\psi|` commutes with all translations (`pure_projector_not_translation_invariant`), and any nonzero wave function independent of $`k` (localized at a sharp center-of-mass position $`x`) fails square integrability (`const_k_not_square_integrable`). On the physical side, averaging translated copies into a finite-weight center-of-mass mixture (`translationMix`, `outerTranslationMix`) leaves expectations of every translation-invariant observable and return amplitudes invariant (`translationMix_exp_eq_of_comm`, `outerTranslationMix_exp_eq_of_comm`, `translationMix_return_amplitude_eq`, `outerTranslationMix_return_amplitude_eq`), while Heisenberg evolution preserves translation invariance (`heisenberg_preserves_translation_invariant`, `outer_heisenberg_preserves_translation_invariant`).
:::

```
#check @BookProof.Phi4.momContTranslationU
#check @BookProof.Phi4.momContTranslationU_mem_clDom
#check @BookProof.Phi4.momContTranslationU_clExt
#check @BookProof.Phi4.momContTranslationU_comm_innerStoneFlow
#check @BookProof.Phi4.momContTranslationU_comm_innerPvm
#check @BookProof.Phi4.outerTranslationU
#check @BookProof.Phi4.outerTranslationU_comm_outerStoneFlow
#check @BookProof.Phi4.outerTranslationU_comm_outerPvm
#check @BookProof.Phi4.no_translation_invariant_nonzero_vector
#check @BookProof.Phi4.pure_projector_not_translation_invariant
#check @BookProof.Phi4.const_k_not_square_integrable
#check @BookProof.Phi4.translationMix_exp_eq_of_comm
#check @BookProof.Phi4.outerTranslationMix_exp_eq_of_comm
#check @BookProof.Phi4.heisenberg_preserves_translation_invariant
#check @BookProof.Phi4.outer_heisenberg_preserves_translation_invariant
#check @BookProof.Phi4.translationMix_return_amplitude_eq
#check @BookProof.Phi4.outerTranslationMix_return_amplitude_eq
```

# What This Chapter Does Not Claim

:::paragraph
Three honest boundaries are recorded rather than glossed over. First, the
periodic lattice models, the static-jet model, and the classical
deterministic-field Fourier convolution and multi-packet exchange checks
(`packetExchangeFam_two_unbounded_below`) are comparison/contrast benchmarks
only — in `book.tex`'s formalism, $`k` and $`\varphi` are decoupled coordinates
in the inner Hamiltonian, so no quartic convolution, no jet constraints, and no
outer quartic couplings are needed for non-derivative $`\lambda\varphi^4`.
Second, while `outerPvm` and `innerPvm` establish the projection-valued measures,
Stone-flow and resolvent Borel identifications, unbounded Borel functional
calculus (`unboundedBorelApply`), general-$`(\lambda, v)` even and odd mass
gaps, PVM parity commutation, and outer time reversal `outerConj`, all
constructions apply specifically to the quadratic-ordered $`d\Gamma(h_{\mathrm{cont}})`
model. Third, although `window_flow_tendsto`, `ChapterScalarAmplitudeDefect`,
`ChapterScalarSirkIntegration`, `ChapterScalarMomRankTwo`, and
`ChapterScalarCrtCertificate` prove unconditional a-posteriori Duhamel,
$`C = 1`/leaky/numerical-range SIRK, rational U-SIRK, finite-window
`truncDefect`, $`n`-particle, and IEEE-754 dyadic CRT/Horner error bounds,
`phi4_sirk_numericalBall_error_bound` and `phi4_sirk_numericalRange_decay_bound`
take the analytic Taylor-coefficient decay $`\|a_n\| \le D/R^n` as an explicit
hypothesis, while `V1` supplies explicit instances:
`phi4_shiftInvert_numBall`, `phi4_sirk_apriori_realShift_decay`,
`phi4_sirk_apriori_complexShift_decay`, `phi4_flowSymbol`, and
`phi4_flowSymbol_taylor_bound`. The finite-window estimate
`phi4_window_duhamel_vector_tail` replaces the worst-case defect norm by the
actual state residual, `phi4_window_boundary_band_bound` proves the degree-shift
inclusion for the polynomial-degree window `polyWindow`, and
`phi4_window_cutoff_rate_of_moment_bound` turns a uniform residual bound into
the explicit cutoff rate, and `norm_sq_sub_projOp_polyWindow_le` plus
`phi4_window_cutoff_rate_of_hn_moment_bound` turn a uniform Hermite weighted
moment bound into the explicit `O((C+1)^{-k} t)` cutoff rate,
`phi4_window_cutoff_rate_of_hn_moment_integral` integrates a time-dependent
moment bound, `phi4_window_cutoff_rate_of_hn_moment_bound` is its uniform-M
corollary, and `phi4_window_return_prob_error_of_hn_moment_integral` and its uniform-M
corollary `phi4_window_return_prob_error_of_hn_moment_bound` give the
corresponding return-probability errors. The Taylor-remainder bridge `norm_apply_exp_sub_taylor_le`
and `phi4_taylor_duhamel_return_bound` link exact matrix exponentials to finite
Taylor polynomials with explicit remainder, and `ChapterScalarLiveCert` ingests
the live Rust-exported `C = 2, m = 2` and `C = 8, m = 4` dyadic certificates as
exact `ℚ` constants with kernel-checked margin, CRT-range, and return-interval
enclosures. Fourth, a literal continuous position-diagonal density operator
$`\int |x\rangle\langle x| p(x)\,dx` is not trace-class on $`L^2(\mathbb{R}^3)`; `const_k_not_square_integrable` isolates that obstruction on $`L^2(\mathbb{R}^4)`, while `DensityMix` (`translationMix`, `outerTranslationMix`) gives the exact normalized finite-weight translation-mixture ensemble proxy. The Lean content is exactly the declarations cited above.
:::

:::paragraph
Read this chapter as the scalar mirror of
{ref "ns-one-particle-hamiltonian"}[the Navier–Stokes one-particle chapter] and
of {ref "qg-elimination"}[the quantum-gravity elimination chapter]: the same
enclosure $`d\Gamma(h)`, the same honest split between what the finite certificate
proves and what the continuum operator still needs.
:::
