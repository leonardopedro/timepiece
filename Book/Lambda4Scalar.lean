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

| Claim | Formal status |
| :--- | :--- |
| inner Hamiltonian on the Gauss polynomial core | defined (`momContModel`), symmetric, positive |
| unit-parameter one-particle gap | proved: $`7/64` (`unitMomCont_inner_gap`) |
| general $`(\lambda, v)` inner gap & closure floor | proved: $`\mathrm{contGap}(p) = \tfrac{7}{32}\alpha > 0` (`momCont_inner_gap`, `momCont_closure_floor`) |
| $`L^2` parity unitaries & closed commutation | proved (`fieldParityL2_clExt`, `spatialParityL2_clExt`) |
| bosonic sector lift & zero-vacuum gap | proved (`sector_gap`, `momCont_outer_gap`, `momCont_zeroVacuum_closure_gap`) |
| outer vacuum ground state (existence & nonnegativity) | proved (`Model.vacuum_ground`) |
| unique outer vacuum ground state | proved for general $`(\lambda, v)` (`momCont_vacuum_unique_ground`, `momCont_clExt_eq_zero_iff`) |
| orthogonal spectral split & Borel spectral measure | proved: resolvent integral (`momCont_orthogonal_spectral_decomposition`, `outerSpectralMeasure_integral_resolvent_res`); full PVM open |
| continuous gradient, wall polarization & dispersion floor | proved (`fourier_grad_energy_eq`, `localizedWall_polarization`, `momCont_dispersion_floor`) |
| rank-one return loss | proved: mean $`17/8`, defect $`553/32` |
| rank-two $`S_3` certificate | proved in the kernel from rational data |
| two-sided return interval at $`t = 1/100` | proved: $`[319447/320000,\ 39999/40000]` |
| shift law $`d\Gamma(h + c) = d\Gamma(h) + c N_{\rm out}` | proved (`outerHam_add_const`) |
| one-particle outer sector | proved: acts as $`h` (`outerHam_oneParticle_eq`) |
| finite packet family & exchange-term obstruction | proved: $`d\Gamma(B)` positive ESA; exchange term unbounded below (`packetExchangeFam_two_unbounded_below`) |
| interacting continuum operator & full PVM | _not claimed_ |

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
`spatialParityL2_clExt`).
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
`outerSpectralMeasure_integral_resolvent_res`). A projection-valued measure is
no longer missing from the corpus: `BookProof/ChapterSpectralPvm` polarizes the
scalar measures of a normal operator into a `Pvm` on `L²(μ)` in the cyclic case
(`mulPvm`), transports it to an operator with a cyclic vector (`spectralPvm`), and
`BookProof/InducedSystems/ChapterPvmInducedSystem.lean` assembles the cyclic
pieces into the induced system. Reading *this* outer operator off a projection-valued
measure is not claimed: it has no cyclic vector, so it needs the non-cyclic assembly,
and the unbounded Borel functional calculus is likewise not constructed.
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
truncation without controlling the full quartic energy.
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

# What This Chapter Does Not Claim

:::paragraph
Four boundaries are recorded rather than glossed over. First, the periodic
lattice models and the static-jet model are *frozen comparisons*: they are not
this object, and no theorem about them transfers to the continuum by itself.
Second, while `outerSpectralMeasure` and the resolvent integral identity are
proved unconditionally for the fibrewise continuous-momentum outer Hamiltonian,
a projection-valued measure exists for a normal operator with a cyclic vector
(`BookProof/ChapterSpectralPvm`) and is assembled from its cyclic pieces by
`BookProof/InducedSystems/ChapterPvmInducedSystem.lean`; a projection-valued measure
for *this* operator, which has no cyclic vector, and the unbounded Borel functional
calculus remain open. Third, promoting the cross-momentum quartic
convolution integral to an interacting self-adjoint operator on $`L^2` is open,
and `packetExchangeFam_two_unbounded_below` shows that naive finite-packet
exchange truncations are unbounded below on their own. Fourth, the SIRK window,
the rank-two certificate, the return interval, and the Rust solver's SIRK
sweeps do not supply uniform-in-rank convergence rates or settle four-dimensional
continuum $`\lambda\varphi^4` triviality; the Lean content is exactly the
declarations cited above.
:::

:::paragraph
Read this chapter as the scalar mirror of
{ref "ns-one-particle-hamiltonian"}[the Navier–Stokes one-particle chapter] and
of {ref "qg-elimination"}[the quantum-gravity elimination chapter]: the same
enclosure $`d\Gamma(h)`, the same honest split between what the finite certificate
proves and what the continuum operator still needs.
:::
