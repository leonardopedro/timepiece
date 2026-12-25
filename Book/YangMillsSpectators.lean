import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Two Spectator Modes and the Weighted Mass Floor" =>
%%%
tag := "yang-mills-spectators"
%%%

# Orientation and Status

:::paragraph
*Scope note (classical comparison controls vs. `book.tex` nested-Fock QYM).* This chapter
studies *classical coordinate-space spatial-profile and transverse-chart comparison
controls* — $`L^2(\mathbb{R}^3)` gauge-orbit metrics $`h_A(V)` on localized commuting
spatial modes — *not* the primary nested-Fock / Mehler Yang–Mills operator of
`book.tex`. On `book.tex`'s decoupled inner space
$`L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)`, the cubic cross term vanishes
identically ($`[W_{ia}, U_{ia}] = 0`), so spatial derivatives are purely quadratic and a
direct 3D Fourier transform yields `ymMomContModel` on
$`L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)` *with no convolution and no spatial-packet
chart*. See {ref "quantization-time-evolution"}[Yang–Mills quantization] for both
`book.tex`'s existence-and-uniqueness theorem (`ChapterYangMillsExistenceUniqueness.lean`)
and the unconditional proofs of the Tier-2 unshifted ground-energy floor
(`ChapterYangMillsMomContGap.lean`) and the Tier-3 qualitative physical 1-Universe
rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap for all $`SU(N)` ($`N \ge 2`,
$`g \neq 0`; `ChapterYangMillsK0ExcitationGap.lean`, `ChapterYangMillsK0FreeResolvent.lean`,
`ChapterYangMillsK0MassGap.lean`).
:::

:::paragraph
Within that comparison-control track, this chapter isolates the smallest object on which
a classical spatial-profile magnetic mass can be measured: two spatial modes that commute
with themselves, averaged over a one-parameter family of spectator amplitudes. It sits
after {ref "quantization-time-evolution"}[Yang–Mills quantization]. The two chapters it
presents are `BookProof/Qym/ChapterYangMillsGaussianSpectator.lean` and
`BookProof/Qym/ChapterYangMillsWeightedSpectator.lean`, both in the namespace
`BookProof.YangMillsGaussDilation`; the transverse-chart work order they lead to is
`BookProof/Qym/ChapterYangMillsTransverseChart.lean`.
:::

:::paragraph
The route has four steps. First, two commuting spatial modes have an exactly affine
magnetic law: only their *mixed* colour bracket survives, and the cost is recovered by
completing a square. Second, shifting the amplitude along one such mode produces a linear
well on every fibre, so the confinement estimate is pointwise and needs no independence
hypothesis. Third, the standard Gaussian law and a finite rational packet are the two
instances that pass the two-moment test. Fourth, rewriting the density as a transported
root gives the weighted floor, and its determinant form gives the conditional volume of a
finite transverse chart.
:::

# Two Commuting Modes Have an Affine Magnetic Law

:::paragraph
A background connection is a field $`A` and a gauge velocity is a gauge-valued Schwartz
profile. Two spatial modes $`S, T` *commute* when each brackets to zero with itself,
$`[S_i, S_j] = 0` component by component. For a real coupling $`g`, the curvature of
$`A + sS + tT` is then affine in the two amplitudes:
:::

$$`\operatorname{curv}(A + sS + tT) = \operatorname{curv}(A) + s\,\operatorname{var}(A,S)
+ t\bigl(\operatorname{var}(A,T) + s\,\operatorname{mix}(S,T)\bigr),`$$

:::paragraph
where $`\operatorname{var}(A,S)` is the derivative variation of one mode and
$`\operatorname{mix}(S,T)` is the mixed curvature $`g([S_i,T_j] + [T_i,S_j])`. The
commutation hypothesis is what kills the $`s^2` and $`t^2` terms: without it the law would
carry squares of the amplitudes. The theorem is
`curvature_two_modes`, and `mixedCurvature_zero` records the degenerate case
$`[A,S] = 0`.
:::

```
#check @BookProof.YangMillsGaussDilation.CommutingMode
#check @BookProof.YangMillsGaussDilation.curvature_two_modes
#check @BookProof.YangMillsGaussDilation.mixedCurvature_zero
```

:::paragraph
The exact average of the magnetic energy over two independent spectator measures is the
theorem `magnetic_two_spectators`. It needs only that each law has mean zero and finite
second moment, and it returns the unshifted head energy plus the two variation energies
weighted by those moments, with the mixed term appearing twice in the cross product:
:::

$$`\mathbb{E}_{s,t}\bigl[\mathcal{M}(A+sS+tT)\bigr]
= \mathcal{M}(A) + v\,\mathcal{M}(\operatorname{var}(A,S))
+ w\bigl(\mathcal{M}(\operatorname{var}(A,T))
+ v\,\mathcal{M}(\operatorname{mix}(S,T))\bigr).`$$

:::paragraph
Because the two variations and the mixed term are nonnegative, dropping the variation
terms gives the lower bound `spectator_cost_le`:
$`v\,w\,\mathcal{M}(\operatorname{mix}(S,T))` is at most that average for every fixed
background. So a two-mode magnetic cost cannot be hidden by a choice of head.
:::

# The Two-Moment Test and Its Three Instances

:::paragraph
A *spectator law* is a probability measure on the line with zero mean and second moment
$`v`, and `SpectatorLaw` names exactly those three fields. Two instances pass the test
unconditionally: the standard Gaussian has moment one
(`standardGaussian_spectatorLaw`), and a uniform finite rational packet whose first two
sums vanish and sum to the cardinality passes with moment one
(`finiteCoordinate_spectatorLaw`). These are the two extremes the programme uses — one
continuous and infinitely supported, one finite and uniform.
:::

```
#check @BookProof.YangMillsGaussDilation.SpectatorLaw
#check @BookProof.YangMillsGaussDilation.standardGaussian_spectatorLaw
#check @BookProof.YangMillsGaussDilation.finiteCoordinate_spectatorLaw
#check @BookProof.YangMillsGaussDilation.magnetic_two_spectators
#check @BookProof.YangMillsGaussDilation.spectator_cost_le
#check @BookProof.YangMillsGaussDilation.spectator_cost_le_head_average
```

# The Confinement Well Is Pointwise

:::paragraph
Along a fixed first-mode amplitude $`s` the transverse cost is a quadratic in $`t`
centred at some $`d`, while along the first coordinate it is a quadratic centred at some
$`c`. The theorem `magnetic_spectator_centers` states that both centres exist, and that
the second may depend on $`s` and on the background but not on the mixed coefficient.
Completing the square on each fibre then gives `spectator_fiber_confinement`: for any
weight $`b` some centre $`c` makes
:::

$$`b\sqrt{K}\,|s-c|\int (u)^2 \;\le\; b^2\int (u')^2
+ \int \mathcal{M}(A+sS+tT)\,u^2`$$

:::paragraph
for *every* compactly supported amplitude on the fibre and every $`s`. No independence
between the two spectator amplitudes is used: the estimate is pointwise in $`s` and in
$`u`. The two one-dimensional ingredients are the shifted oscillator inequality
`flat_shifted_oscillator` and the linear well `flat_linear_well`, whose proof integrates
the derivative of a bounded sine multiplier. This is the sense in which the two-mode cost
survives at every head width.
:::

```
#check @BookProof.YangMillsGaussDilation.magnetic_spectator_centers
#check @BookProof.YangMillsGaussDilation.spectator_fiber_confinement
#check @BookProof.YangMillsGaussDilation.flat_shifted_oscillator
#check @BookProof.YangMillsGaussDilation.flat_linear_well
```

# From the Density Root to the Weighted Floor

:::paragraph
The second chapter trades the magnetic energy for a kinetic form. Writing the density as
$`e^{2\ell}`, the transported amplitude $`e^{\ell}\psi` has the same weighted kinetic
integrand as $`\psi` itself, independently in each coordinate
(`density_transport_deriv`). The drift energy of a direction $`d` is the squared
$`L^2` norm of $`\partial_d u - q\,u`, where $`q` is the log derivative of the density
root; `driftEnergy_eq` expands it as the flat kinetic energy plus the drift potential
$`q^2 + \partial_d q` against $`u^2`. This is what turns a pointwise lower bound on the
combined potential into a bound on the kinetic energy (`density_kinetic_comparison`).
:::

:::paragraph
Choosing the density root as the log of a positive quadratic orbit factor and bounding its
second derivatives by $`C/(2J)` gives the measured floor: for every background and every
compactly supported amplitude, a positive $`e` satisfies
:::

$$`e\int (e^{\ell}\psi)^2 \;\le\; \alpha\,(\int (e^{\ell}\partial_1\psi)^2)
+ \beta\,(\int (e^{\ell}\partial_2\psi)^2) + \int \mathcal{M}\,(e^{\ell}\psi)^2 .`$$

:::paragraph
The optimized constant is the cube-root value of `softmodes.md`,
:::

$$`e = \left(\frac{m}{m+2D}\right)^2\frac{m}{2},\qquad
m = \left(\frac{\alpha\beta K}{4}\right)^{1/3},\qquad
K = \operatorname{magneticNormSq}(\text{mixedCurvature}\,g\,S\,T),`$$

:::paragraph
where $`D` is the loss per unit mass in `density_kinetic_comparison`. Thus
`weighted_spectator_floor_cbrt` is the weighted floor at the same cube-root `m`, and
`exists_measured_spectator_floor` is its absolute form; the same constant holds for
complex amplitudes in `exists_measured_spectator_floor_complex`. The bound is uniform in
the background, and the one-parameter chart permits arbitrary spectator amplitudes and
background radius at its fixed width (`orbit_spectator_floor_uniform`). There is one
honest obstruction, and it is not hidden: a raw ambient-dense exhaustion of the gauge
velocity fails the positive metric comparison at a single background
(`gauge_approximation_obstructs_metric_floor`, with the positive velocity of
`exists_positive_gauge_velocity`, whose first-colour component at the origin is one by
`gauge_velocity_origin_derivative`), so the floor has to be stated on the quotient rather
than on the raw trial space.
:::

```
#check @BookProof.YangMillsGaussDilation.density_transport_deriv
#check @BookProof.YangMillsGaussDilation.driftEnergy_eq
#check @BookProof.YangMillsGaussDilation.density_kinetic_comparison
#check @BookProof.YangMillsGaussDilation.weighted_spectator_floor
#check @BookProof.YangMillsGaussDilation.weighted_spectator_floor_cbrt
#check @BookProof.YangMillsGaussDilation.exists_measured_spectator_floor
#check @BookProof.YangMillsGaussDilation.exists_measured_spectator_floor_complex
#check @BookProof.YangMillsGaussDilation.orbit_spectator_floor_uniform
#check @BookProof.YangMillsGaussDilation.gauge_approximation_obstructs_metric_floor
#check @BookProof.YangMillsGaussDilation.gauge_velocity_origin_derivative
```

:::paragraph
The last two theorems of the pair are matrix statements. `horizontal_volume_bounds` bounds
the square root of a Hermitian determinant between $`e^{-L/(2\delta)}` and one from a lower
eigenvalue $`\delta` and a total eigenvalue deficit $`L`; `comparable_density_floor`
transfers a floor through a density change bounded between two positive constants. Together
they are the analytic half of the determinant test, and the chart chapter below supplies
the geometric half.
:::

# The Transverse Chart and Its Conditional Volume

:::paragraph
The open order of this pair is a *transverse chart*: finite coordinates on the quotient
of a field space by the full local gauge group, with the chart's conditional volume
identified as the physical measure and its absolute kinetic form identified with the
weighted kinetic energy. What is already formal is the general projected Gram matrix and,
on the diagonal case, the determinant test. In a chart
whitened in the ambient packet metric and diagonalized on the gauge projection, the
finite-cutoff horizontal Gram matrix is $`G = 1 - \operatorname{diag}\mu`, where
$`\mu_i = \lVert P_A U_i\rVert^2` is the squared ambient length the projection removes
from column $`i` (`chartGram`). The general matrix is `projectedGram K U = 1 - U^* P_A U`,
with $`P_A` the orthogonal projection onto the gauge-velocity span: its quadratic form is
the squared distance to that span (`projectedGram_quotient`), its trace deficit is
$`\sum_i \lVert P_A U_i\rVert^2` (`projectedGram_trace_eq`), and the first test bounds it
below (`projectedGram_quadratic_lower`). The diagonal chart is the case where $`P_A` acts
diagonally (`projectedGram_diagonal`, `projectedVolume_diagonal`). The two tests of the
plan are $`\mu_i \le c < 1` on every column and $`\sum_i \mu_i \le L` on the total removed
length; read on the diagonal chart they give the lower eigenvalue $`1-c` and the deficit
$`L`, hence the conditional volume `chart_conditional_volume`:
:::

$$`e^{-L/(2(1-c))} \;\le\; \sqrt{\det G} \;\le\; 1,`$$

:::paragraph
uniformly in the cutoff. A non-diagonal overlap needs exactly its eigenvalues, and that is a
theorem rather than a gap: `projectedGram_det_eq_prod_eigenvalues` computes the general
determinant as $`\det(1 - U^*P_A U) = \prod_i (1 - \lambda_i)`$ over the eigenvalues of the
overlap, through the characteristic polynomial (`det (1 - A) = A.charpoly.eval 1`), with no
diagonal ansatz; `projectedVolume_eq_chartVolume_eigenvalues` then identifies the general
volume with the chart volume of the spectrum, and `projectedVolume_conditional` carries the
displayed bound itself to the general chart. The eigenvalue hypotheses of that last
theorem are not extra input: `gaugeOverlap_quadratic_nonneg` reads
$`\lambda_i \ge 0`$ off the squared-norm form of the overlap, and
`gaugeOverlap_eigenvalues_le_of_quadratic` reads $`\lambda_i \le 1-\delta`$ off the
first test by evaluating the form at the eigenvalue's own eigenvector — the min–max step
in its one-vector form, with `gaugeOverlap_eigenvalues_le_one` the unconditional
$`\lambda_i \le 1`$ companion. `projectedVolume_conditional_of_quadratic` composes those
bounds with the trace identity `gaugeOverlap_trace` and gives
the displayed bound directly from the quadratic-form test and the total removed length.
What the diagonal case buys is only the
arithmetic. The trace deficit of the chart is
exactly $`\sum_i \mu_i` (`chart_trace_deficit`), the diagonal reading of the general
`projectedGram_trace_eq`, and `chart_trace_deficit_eq_projected` makes that reading a
theorem: when $`P_A U_i = \mu_i U_i` on an orthonormal packet family, the chart's trace
deficit equals $`\sum_i \lVert P_A U_i\rVert^2`, with
`chart_removed_length_eq_projected` the same identity between the two sums. A lower
eigenvalue alone buys only $`\delta^{n/2} \le \sqrt{\det G}`
(`chartVolume_ge_delta_rpow`), so it is the *total* deficit that rules out a product
decaying in the cutoff.
:::

:::paragraph
The SIRK side of the chart is a budget. Write $`\rho = e^{-L/(2(1-c))}` for the volume
floor and $`B = O + T + S + F` for the reference-measure allocation of the SIRK envelope —
transfer, omitted tail, accumulated solves and certified rounding (`sirk_error_le_budget`).
The chart's budget is `chartSirkBudget`: $`B/\rho = e^{L/(2(1-c))}\,B`, i.e. the reference
allocation inflated by `chartDensityLoss`. `chart_sirk_budget_spec` proves the conditional
volume pays for that inflation,
:::

$$`B \;\le\; \sqrt{\det G}\;\cdot\; e^{L/(2(1-c))}\,B,`$$

:::paragraph
so the chart's omitted space is *priced* rather than assumed. `chartSirkBudget_mono` shows
the budget is monotone in the total deficit and in the allocation, so a bound uniform in
the spatial cutoff `M`, `N`, `K` passes through the chart unchanged. The allocation is not
left abstract: `chart_sirk_error_le_budget` takes `B` to be the concrete
`sirkTransferBudget + sirkTailBudget + (sirkSolveBudget m ε + F)` of
`sirk_error_le_budget` and concludes that the actual resolvent error
$`\lVert R - V\widehat{B}V^*\rVert` is at most the chart budget of that number. The chart
Jacobian is a factor constant along the two selected coordinates, and that factorization is
explicit: `chartJacobian k ρ = k · ρ` is the constant factor times the
conditional density, `integral_chartJacobian_mul` divides `k` out of every integral against it,
`chartJacobian_bounds` scales the density's bounds by `k`, and
`chart_jacobian_density_division` is the floor comparison at the Jacobian weight (with
`chart_density_division` the form in which the constant factor is carried as a function).
:::

:::paragraph
Between the volume factor and a measure there is now one explicit step. `projectedMeasure`
is the packet-coordinate Lebesgue measure weighted by $`\sqrt{\det G}`$:
$`\mathrm{d}\mu = \sqrt{\det G}\,\mathrm{d}q`$, with
`projectedMeasure_apply` giving its mass on a coordinate set.
`projectedMeasure_absolutelyContinuous` places it in the absolutely-continuous class of the
reference measure, and `projectedMeasure_bounds` turns any two-sided volume bound
$`a \le \sqrt{\det G} \le 1`$ into a two-sided inequality of measures,
$`a\cdot\mathrm{volume} \le \mu \le \mathrm{volume}`. `projectedMeasure_bounds_of_quadratic`
is that sandwich with the volume bound supplied by the quadratic-form test, so the
chart's measure is confined between the reference measure and its inflation by the
density loss. What this is *not* is an identification on a general slice: the measure lives
on the packet coordinates, so `projectedMeasure` is the quotient measure only up to the
chart's coordinate map, and its density is the chart's volume factor rather than a proved
Jacobian of the quotient parametrization. The three following paragraphs close the parts
of that order that are finite-dimensional: the kinetic comparison, the Grassmannian-slice
identification, and the quadratic-form test on a concrete chart.
:::

:::paragraph
The kinetic side is a comparison, not a separate order. `weightedKineticEnergy` is the
weighted energy $`\alpha E_{q_1}u + \beta E_{q_2}u` of the two selected directions, and the
chart's absolute kinetic form is that energy times the conditional volume
(`chartKinetic_eq_mul`). `chartKinetic_bounds` therefore reads the chart's kinetic form
between $`a\,E`$ and $`E`$ whenever $`a \le \sqrt{\det G} \le 1`$: it is the weighted
kinetic energy, losing at most the density floor and never exceeding it. On the general
chart `projectedKinetic` is the same product with `projectedVolume`, and
`projectedKinetic_bounds_of_quadratic` supplies the sandwich
$`e^{-L/(2\delta)}E \le \text{kinetic} \le E`$ from the quadratic-form test and the trace
debt alone. The only difference between the chart's kinetic form and the weighted kinetic
energy is the chart's Jacobian.
:::

:::paragraph
On a *Grassmannian-type* slice the identification is a theorem rather than an
extrapolation. Two invariance statements first make the density a function of the plane
and not of the frame: an ambient linear isometry carries $`K`$ to its image under $`f`$ and
leaves the overlap, the volume and the measure unchanged (`projectedMeasure_map_isometry`),
and an orthogonal re-framing of the packet family transforms the overlap as
$`O^{T} A O`$ while leaving the volume and the measure unchanged
(`projectedMeasure_reframe`). On the orbit-saturated slice `IsGrassmannSlice`, in which
every packet column is already a gauge direction, the overlap is the identity, so
$`G = 0`$ and the frame measure vanishes (`projectedMeasure_of_grassmann`): this is
exactly why the frame measure is not the quotient measure on such a slice. The directions
that survive the quotient are the ones orthogonal to the gauge span: there the overlap
vanishes, $`G = 1`$, and the measure is the reference Lebesgue measure itself
(`projectedMeasure_of_mem_orthogonal`). `grassmannSlice_quotient_measure` states the pair -
frame measure zero, transverse measure equal to the reference measure. What is quoted
rather than formalized is uniqueness of the invariant measure on the Grassmannian, which
is what upgrades invariance to *the* physical measure.
:::

:::paragraph
The quadratic-form test is computed rather than assumed on a concrete finite chart. In the
tilt chart the ambient space is $`\mathbb{R}^n \times \mathbb{R}^n`$, the gauge subspace
is spanned by the second standard copy, and packet column $`i`$ is the $`i`$-th standard
direction tilted by $`t`$ into its own gauge direction (`tilt`). `starProjection_tilt`
computes the projection as $`t`$ times the gauge copy, `gaugeOverlap_tilt` computes the
overlap as $`t^2`$ times the identity, `tilt_trace` computes the trace debt as
$`n t^2`$, and `tilt_quadratic_test` reads the first test off the overlap form with
$`\delta = 1 - t^2`$. Consequently `tilt_volume_bounds` gives
$`e^{-nt^2/(2(1-t^2))} \le \sqrt{\det G} \le 1`$ for $`t^2 < 1`$, and
`projectedVolume_tilt` gives the exact $`\sqrt{(1-t^2)^n}`$.
:::

:::paragraph
The common tilt is not an essential restriction: `tiltFamily` tilts mode $`i`$ by its own
angle $`\theta_i`$, and `tilt_eq_tiltFamily_arcsin` shows the one-parameter chart is the
constant-angle case $`\theta_i = \arcsin t`$. The overlap stays diagonal
(`gaugeOverlap_tiltFamily`) with entries $`\sin^2\theta_i`$, so its quadratic form is
$`\sum_i \sin^2\theta_i\, v_i^2`$ and a *uniform* margin $`\sin^2\theta_i \le 1-\delta`$
over the modes is again the first determinant test (`tiltFamily_quadratic_test`). The
volume factorizes mode by mode, $`\sqrt{\det G} = \prod_i |\cos\theta_i|`$
(`projectedVolume_tiltFamily_eq_prod_abs_cos`). What the slice adds is the floor that the
single chart states at one parameter value: with $`n`$ modes the trace debt is at most
$`n(1-\delta)`$, so `tiltFamily_volume_uniform` yields
$`e^{-n(1-\delta)/(2\delta)} \le \sqrt{\det G} \le 1`$ for *every* tilt profile on the
slice, and `tiltFamily_measure_uniform` reads that floor as a measure sandwich. The
quadratic-form test's consequence is thus uniform over the whole $`\delta`$-margin slice,
not just at a chosen parameter value.
:::

:::paragraph
The slice's overlap has a computable spectrum. `tiltFamily_charpoly` evaluates the
characteristic polynomial as $`\prod_i (X - \sin^2\theta_i)`$, so the spectrum is exactly
the mode tilt angles with the mode index as multiplicity. Reading the volume through that
spectrum instead of through the trace gives the slice's own floor:
`tiltFamily_volume_ge_sqrt_pow` proves $`(\sqrt{\delta})^n \le \sqrt{\det G}`$ on the
$`\delta`$-margin slice, which is the exact product of the per-mode factors and replaces
the exponential floor above. The replacement is formal, not rhetorical:
`exp_neg_le_sqrt_pow` proves $`e^{-n(1-\delta)/(2\delta)} \le (\sqrt{\delta})^n`$ from
$`\log\delta \ge (\delta-1)/\delta`$, and
`exp_neg_le_projectedVolume_tiltFamily` composes it with the spectral floor. So the
exponential estimate of `tiltFamily_volume_uniform` is a consequence of the per-mode one,
and the slice needs only the determinant to see it.
:::

:::paragraph
Tilting every mode toward one shared unit gauge direction $`u`$, instead of each toward
its own copy, changes the overlap qualitatively: `gaugeOverlap_mixTilt` shows it is the
rank-one outer product of the sine profile, because the packet normals are orthogonal to
the gauge span. The quadratic form is then a single square
(`mixTilt_overlap_form`), the volume is exactly
$`\sqrt{1 - \sum_i \sin^2\theta_i}`$ (`projectedVolume_mixTilt`), and Cauchy–Schwarz
(`mixTilt_quadratic_test`) needs only the *total* removed length
$`\sum_i \sin^2\theta_i \le 1-\delta`$ - no per-mode hypothesis. The resulting floor is
`mixTilt_volume_uniform`'s $`\sqrt{\delta} \le \sqrt{\det G} \le 1`$, independent of the
mode count. `mixedGauge` is the normalized sum of two gauge copies, so the mixed slice is
instantiated by a direction that is genuinely mixed rather than a basis vector.
:::

:::paragraph
The slice's volume factor is the SIRK budget's price of the omitted space. With total
removed length $`S`$, the exact density loss is $`(1-S)^{-1/2} = 1/\sqrt{\det G}`$, and
`mixTilt_sirk_budget` states that the reference allocation $`B`$ is recovered by the
volume times that loss. `mixTilt_sirk_budget_le_chart` shows the exact loss is never more
expensive than the generic chart budget `chartDensityLoss`, by
$`-\log(1-S) \le S/(1-S)`$. The kinetic form inherits the same factor:
`mixTilt_kinetic_bounds` bounds `projectedKinetic` between $`\sqrt{\delta}`$ times the
weighted kinetic energy and the energy itself. In this sense the slice's Jacobian factor
is not a separate convention from the SIRK budget: it is that budget's reciprocal, and the
mixed slice makes the identification exact rather than an inequality.
:::

:::paragraph
One shared direction is the rank-one case of a family. `rankKTilt` gives packet column
$`i`$ a coefficient row $`C_{i\cdot}`$ against $`k`$ orthonormal gauge directions
$`U_j \in K`$: the column is $`\cos\theta_i`$ of its own packet normal plus
$`\sum_j C_{ij} U_j`$. The projection is exactly the gauge part
(`starProjection_rankKTilt`) and the overlap is $`C C^{\mathsf T}`$
(`gaugeOverlap_rankKTilt`), so it depends only on the coefficient matrix and is of rank
at most $`k`$ however large $`n`$ is. `det_one_sub_mul_transpose` moves the determinant
to the $`k \times k`$ side, and `projectedVolume_rankKTilt` states the exact volume
$`\sqrt{\det(1 - C^{\mathsf T} C)}`$; `rankKTilt_trace` identifies the removed length
with the squared Frobenius norm of $`C`$. The spectrum is computed by
`rankKTilt_charpoly`: the characteristic polynomial of $`C C^{\mathsf T}`$ is
$`X^{n-k}`$ times that of the compressed Gram matrix $`C^{\mathsf T} C`$, so the
$`k`$ tilt directions carry the whole spectrum and the other $`n-k`$ eigenvalues vanish.
`rankKTilt_one_eq_mixTilt` embeds the shared-direction slice as $`k = 1`$.
:::

:::paragraph
The rank-$`k`$ slice has its own dimension-counted floor. Because
$`\det(1 - C^{\mathsf T} C)`$ is the product of $`1 - \lambda`$ over the $`k`$
eigenvalues of the Hermitian Gram matrix $`C^{\mathsf T} C`$
(`det_one_sub_eq_prod_eigenvalues`), a quadratic-form margin
$`v \cdot (C^{\mathsf T} C) v \le (1-\delta) (v \cdot v)` bounds every eigenvalue by
$`1-\delta`$ and the volume by $`\delta^{k/2}`$: this is `rankKTilt_volume_floor`,
$`\delta^{k/2} \le \sqrt{\det(1 - C^{\mathsf T} C)}`$. The exponent $`k/2`$ is the
rank of the tilt family, not the mode count $`n`$, so the floor again does not decay
with the chart. The floor is exactly the $`k = 1`$ statement when $`k = 1`$, where
$`\delta^{1/2} = \sqrt{\delta}`$.
:::

:::paragraph
The margin itself is read off the concrete columns rather than assumed. The quadratic form
of $`C^{\mathsf T} C`$ is the squared length of $`C v`$
(`dotProduct_transpose_mul_self`), whose coordinates are the row pairings
$`\sum_j C_{ij} v_j`$. Cauchy–Schwarz on each row bounds it by the squared Frobenius norm
$`\sum_i \sum_j C_{ij}^2`$, which is exactly the removed length `rankKTilt_trace`
computes, so `rankKTilt_quadratic_margin` produces the margin from the total coefficient
length $`\le 1 - \delta`$ with no spectral hypothesis on $`C^{\mathsf T} C`$.
`rankKTilt_volume_floor_of_columns` composes the two: if each column is a unit vector, so
its coefficient row has squared length $`\sin^2 \theta_i`$, and
$`\sum_i \sin^2 \theta_i \le 1 - \delta`$, then
$`\delta^{k/2} \le \sqrt{\det(1 - C^{\mathsf T} C)}`$. This is the rank-$`k`$ analogue of
`mixTilt_quadratic_test`, where the same Cauchy–Schwarz step reads the total removed
length from the chosen angles.
:::

:::paragraph
The unit-column condition is not a separate assumption either. `norm_sq_rankKTilt` splits
the squared column length into the packet-normal part $`\cos^2 \theta_i`$ and the gauge
part $`\sum_j C_{ij}^2`$ using the orthogonal decomposition of the chart, and
`rankKTilt_coefficient_row_of_unit` solves it against $`\sin^2 \theta_i + \cos^2 \theta_i
= 1`$: a unit column has coefficient row of squared length $`\sin^2 \theta_i`$. So
`rankKTilt_volume_floor_of_unit_columns` takes the columns themselves as the hypothesis:
unit columns plus $`\sum_i \sin^2 \theta_i \le 1 - \delta`$ give
$`\delta^{k/2} \le \sqrt{\det(1 - C^{\mathsf T} C)}`$, with no coefficient-row or spectral
condition left over.
:::

:::paragraph
The exponent is sharp on the constant spectrum.
`rankKTilt_volume_eq_delta_rpow_of_eigenvalues` shows that when every eigenvalue of
$`C^{\mathsf T} C`$ equals $`1-\delta`$, every factor of
$`\det(1-C^{\mathsf T}C)`$ is exactly $`\delta`$, so the volume is exactly
$`\delta^{k/2}`$. The inequality of `rankKTilt_volume_floor` is therefore an equality on
that spectrum: the rank-$`k`$ exponent cannot be improved without excluding it.
:::

:::paragraph
The equality case is not vacuous. `rankKTiltConstantCoefficients` writes down the scalar
coefficient matrix $`\sqrt{1-\delta}\cdot 1`$; `transpose_mul_self_constantCoefficients`
computes its Gram matrix as $`(1-\delta)\cdot 1`, and
`rankKTilt_constantCoefficients_eigenvalues` reads every eigenvalue as $`1-\delta`$ from
the eigenvector equation, so `rankKTilt_volume_constantCoefficients` gives a concrete
instance of the exact volume $`\delta^{k/2}`$. At the other extreme, every eigenvalue at
most $`1-\delta`$ with one strictly below makes the floor strict:
`rankKTilt_volume_gt_delta_rpow_of_eigenvalue_lt` proves
$`\delta^{k/2} < \sqrt{\det(1-C^{\mathsf T}C)}`$, since one determinant factor is strictly
larger than $`\delta`$. The two results pin the inequality of `rankKTilt_volume_floor`
from both sides on the spectrum.
:::

:::paragraph
The strictness is quantitative. `rankKTilt_volume_ge_sqrt_gap` proves that if one
eigenvalue is at most $`1-(\delta+\varepsilon)`, the volume is at least
$`\sqrt{\delta^{k-1}(\delta+\varepsilon)}`$: the other $`k-1`$ determinant factors
contribute at least $`\delta`$ each, so the deficit beyond the margin shows up in the
volume. The constant matrix also supplies unit columns at any prescribed angles:
`rankKTiltScaledConstantCoefficients` is
$`\sqrt{1-\delta}\cdot 1`$ scaled row-wise by $`\sin\theta_i/\sqrt{1-\delta}`$;
`coefficient_row_sq_scaledConstant` gives its squared row length $`\sin^2\theta_i`$,
`norm_rankKTilt_scaledConstant` makes every `rankKTilt` column unit, and
`rankKTilt_volume_floor_scaledConstant` reads the floor from the angle budget alone.
On the concrete chart that budget is not an input but the removed length of the concrete
gauge projection `gaugeSpan k`: `rankKTilt_trace_scaledConstant` identifies it with
$`\sum_i \sin^2\theta_i`, and the uniform profile `uniformTiltAngle` satisfies
`sum_sin_sq_uniformTiltAngle`, giving removed length exactly $`1-\delta`$. The concrete
orthonormal gauge directions are `gaugeUnit` (`inner_gaugeUnit`), and
`rankKTilt_volume_floor_uniformTilt` is the floor with no angle-budget hypothesis left.
:::

:::paragraph
The quantitative gap is itself sharp. `rankKTilt_volume_eq_sqrt_gap_of_eigenvalues`
shows that if every eigenvalue of $`C^{\mathsf T}C`$ except $`i_0`$ is exactly
$`1-\delta`$ and the exceptional one is exactly $`1-(\delta+\varepsilon)`$, the volume
is exactly $`\sqrt{\delta^{k-1}(\delta+\varepsilon)}`$: the inequality of
`rankKTilt_volume_ge_sqrt_gap` is an equality on that spectrum. The spectrum is
realized concretely by `rankKTiltGapCoefficients`, the diagonal matrix
$`\sqrt{1-\delta}`$ except at $`i_0`$, where it is $`\sqrt{1-(\delta+\varepsilon)}`$.
`transpose_mul_self_gapCoefficients` computes its Gram matrix as the corresponding
diagonal, `det_one_sub_diagonal` and `prod_one_sub_gapSpectrum` evaluate the
determinant as $`\delta^{k-1}(\delta+\varepsilon)`$, and
`rankKTilt_volume_gapCoefficients` reads off the volume, so the estimate cannot be
improved without excluding this spectrum.
:::

:::paragraph
The determinant is also the price the chart's SIRK budget pays. `rankKDensityLoss` is
the slice's exact density loss $`(\det(1-C^{\mathsf T}C))^{-1/2}`$, and
`rankKTilt_volume_mul_rankKDensityLoss` states that the volume times it is one, so
`rankKTilt_sirk_budget` recovers the reference allocation $`B`$ exactly. Read on the
eigenvalues of $`C^{\mathsf T} C`$, the chart's two determinant tests ($`\lambda_i \le c < 1`$,
$`\sum_i \lambda_i \le L`$) are the hypotheses of `chart_sirk_budget_spec`, so
`rankKTilt_sirk_budget_le_chart` gives
$`B \le \sqrt{\det(1-C^{\mathsf T}C)} \cdot \texttt{chartSirkBudget}\; c\,L\,B`$ with
no new pricing constant: the rank-$`k`$ volume determinant and the chart budget are the
same statement on the same spectrum.
:::

```
#check @BookProof.YangMillsGaussDilation.projectedGram
#check @BookProof.YangMillsGaussDilation.projectedGram_quotient
#check @BookProof.YangMillsGaussDilation.projectedGram_diagonal
#check @BookProof.YangMillsGaussDilation.projectedGram_det_eq_prod_eigenvalues
#check @BookProof.YangMillsGaussDilation.projectedVolume_eq_chartVolume_eigenvalues
#check @BookProof.YangMillsGaussDilation.projectedVolume_conditional
#check @BookProof.YangMillsGaussDilation.projectedVolume_ge_delta_rpow
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_quadratic_nonneg
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_eigenvalues_nonneg
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_eigenvalues_le_of_quadratic
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_eigenvalues_le_one
#check @BookProof.YangMillsGaussDilation.projectedVolume_conditional_of_quadratic
#check @BookProof.YangMillsGaussDilation.projectedMeasure
#check @BookProof.YangMillsGaussDilation.projectedMeasure_apply
#check @BookProof.YangMillsGaussDilation.projectedMeasure_absolutelyContinuous
#check @BookProof.YangMillsGaussDilation.projectedMeasure_bounds
#check @BookProof.YangMillsGaussDilation.projectedMeasure_bounds_of_quadratic
#check @BookProof.YangMillsGaussDilation.chartGram
#check @BookProof.YangMillsGaussDilation.chartVolume
#check @BookProof.YangMillsGaussDilation.chart_conditional_volume
#check @BookProof.YangMillsGaussDilation.chart_trace_deficit
#check @BookProof.YangMillsGaussDilation.chart_trace_deficit_eq_projected
#check @BookProof.YangMillsGaussDilation.chart_removed_length_eq_projected
#check @BookProof.YangMillsGaussDilation.chartVolume_ge_delta_rpow
#check @BookProof.YangMillsGaussDilation.weightedKineticEnergy
#check @BookProof.YangMillsGaussDilation.weightedKineticEnergy_nonneg
#check @BookProof.YangMillsGaussDilation.chartKinetic_eq_mul
#check @BookProof.YangMillsGaussDilation.chartKinetic_bounds
#check @BookProof.YangMillsGaussDilation.projectedKinetic
#check @BookProof.YangMillsGaussDilation.projectedKinetic_bounds_of_quadratic
#check @BookProof.YangMillsGaussDilation.projectedMeasure_map_isometry
#check @BookProof.YangMillsGaussDilation.reframe
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_reframe
#check @BookProof.YangMillsGaussDilation.projectedMeasure_reframe
#check @BookProof.YangMillsGaussDilation.IsGrassmannSlice
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_of_grassmann
#check @BookProof.YangMillsGaussDilation.projectedMeasure_of_grassmann
#check @BookProof.YangMillsGaussDilation.projectedMeasure_of_mem_orthogonal
#check @BookProof.YangMillsGaussDilation.grassmannSlice_quotient_measure
#check @BookProof.YangMillsGaussDilation.TiltSpace
#check @BookProof.YangMillsGaussDilation.gaugeSpan
#check @BookProof.YangMillsGaussDilation.tilt
#check @BookProof.YangMillsGaussDilation.starProjection_tilt
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_tilt
#check @BookProof.YangMillsGaussDilation.tilt_trace
#check @BookProof.YangMillsGaussDilation.tilt_quadratic_test
#check @BookProof.YangMillsGaussDilation.projectedVolume_tilt
#check @BookProof.YangMillsGaussDilation.tilt_volume_bounds
#check @BookProof.YangMillsGaussDilation.tilt_projectedMeasure_bounds
#check @BookProof.YangMillsGaussDilation.chart_density_division
#check @BookProof.YangMillsGaussDilation.chartJacobian
#check @BookProof.YangMillsGaussDilation.integral_chartJacobian_mul
#check @BookProof.YangMillsGaussDilation.chartJacobian_bounds
#check @BookProof.YangMillsGaussDilation.chart_jacobian_density_division
#check @BookProof.YangMillsGaussDilation.chartDensityLoss
#check @BookProof.YangMillsGaussDilation.chartSirkBudget
#check @BookProof.YangMillsGaussDilation.chart_sirk_budget_spec
#check @BookProof.YangMillsGaussDilation.chartSirkBudget_mono
#check @BookProof.YangMillsGaussDilation.chart_sirk_error_le_budget
#check @BookProof.YangMillsGaussDilation.horizontal_volume_bounds
#check @BookProof.YangMillsGaussDilation.comparable_density_floor
#check @BookProof.YangMillsGaussDilation.tiltFamily
#check @BookProof.YangMillsGaussDilation.starProjection_tiltFamily
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_tiltFamily
#check @BookProof.YangMillsGaussDilation.tiltFamily_overlap_form
#check @BookProof.YangMillsGaussDilation.tiltFamily_trace
#check @BookProof.YangMillsGaussDilation.projectedVolume_tiltFamily
#check @BookProof.YangMillsGaussDilation.projectedVolume_tiltFamily_eq_prod_abs_cos
#check @BookProof.YangMillsGaussDilation.tiltFamily_quadratic_test
#check @BookProof.YangMillsGaussDilation.tiltFamily_volume_uniform
#check @BookProof.YangMillsGaussDilation.tiltFamily_measure_uniform
#check @BookProof.YangMillsGaussDilation.tilt_eq_tiltFamily_arcsin
#check @BookProof.YangMillsGaussDilation.tiltFamily_charpoly
#check @BookProof.YangMillsGaussDilation.tiltFamily_volume_ge_sqrt_pow
#check @BookProof.YangMillsGaussDilation.mixTilt
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_mixTilt
#check @BookProof.YangMillsGaussDilation.mixTilt_overlap_form
#check @BookProof.YangMillsGaussDilation.mixTilt_trace
#check @BookProof.YangMillsGaussDilation.det_one_sub_vecMulVec
#check @BookProof.YangMillsGaussDilation.projectedVolume_mixTilt
#check @BookProof.YangMillsGaussDilation.mixTilt_quadratic_test
#check @BookProof.YangMillsGaussDilation.mixTilt_volume_uniform
#check @BookProof.YangMillsGaussDilation.mixTilt_measure_uniform
#check @BookProof.YangMillsGaussDilation.sliceDensityLoss
#check @BookProof.YangMillsGaussDilation.sliceDensityLoss_le_chartDensityLoss
#check @BookProof.YangMillsGaussDilation.mixTilt_sirk_budget
#check @BookProof.YangMillsGaussDilation.mixTilt_sirk_budget_le_chart
#check @BookProof.YangMillsGaussDilation.mixTilt_kinetic_bounds
#check @BookProof.YangMillsGaussDilation.mixedGauge
#check @BookProof.YangMillsGaussDilation.mixedGauge_mem
#check @BookProof.YangMillsGaussDilation.mixedGauge_norm
#check @BookProof.YangMillsGaussDilation.exp_neg_le_sqrt_pow
#check @BookProof.YangMillsGaussDilation.exp_neg_le_projectedVolume_tiltFamily
#check @BookProof.YangMillsGaussDilation.rankKTilt
#check @BookProof.YangMillsGaussDilation.rankKTilt_gaugePart_mem
#check @BookProof.YangMillsGaussDilation.starProjection_rankKTilt
#check @BookProof.YangMillsGaussDilation.inner_rankKTilt_gauge
#check @BookProof.YangMillsGaussDilation.inner_rankKTilt
#check @BookProof.YangMillsGaussDilation.gaugeOverlap_rankKTilt
#check @BookProof.YangMillsGaussDilation.projectedGram_rankKTilt
#check @BookProof.YangMillsGaussDilation.det_one_sub_mul_transpose
#check @BookProof.YangMillsGaussDilation.projectedVolume_rankKTilt
#check @BookProof.YangMillsGaussDilation.rankKTilt_trace
#check @BookProof.YangMillsGaussDilation.rankKTilt_charpoly
#check @BookProof.YangMillsGaussDilation.rankKTilt_one_eq_mixTilt
#check @BookProof.YangMillsGaussDilation.isHermitian_eigenvalues_eq_eigenvector_form
#check @BookProof.YangMillsGaussDilation.isHermitian_eigenvector_dotProduct
#check @BookProof.YangMillsGaussDilation.transpose_mul_self_isHermitian
#check @BookProof.YangMillsGaussDilation.det_one_sub_eq_prod_eigenvalues
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_eq_chartVolume_eigenvalues
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_floor
#check @BookProof.YangMillsGaussDilation.dotProduct_transpose_mul_self
#check @BookProof.YangMillsGaussDilation.rankKTilt_quadratic_margin
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_floor_of_columns
#check @BookProof.YangMillsGaussDilation.norm_sq_rankKTilt
#check @BookProof.YangMillsGaussDilation.rankKTilt_coefficient_row_of_unit
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_floor_of_unit_columns
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_eq_delta_rpow_of_eigenvalues
#check @BookProof.YangMillsGaussDilation.isHermitian_eigenvalues_eq_of_smul_one
#check @BookProof.YangMillsGaussDilation.rankKTiltConstantCoefficients
#check @BookProof.YangMillsGaussDilation.transpose_mul_self_constantCoefficients
#check @BookProof.YangMillsGaussDilation.rankKTilt_constantCoefficients_eigenvalues
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_constantCoefficients
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_gt_delta_rpow_of_eigenvalue_lt
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_ge_sqrt_gap
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_eq_sqrt_gap_of_eigenvalues
#check @BookProof.YangMillsGaussDilation.rankKTiltGapCoefficients
#check @BookProof.YangMillsGaussDilation.transpose_mul_self_gapCoefficients
#check @BookProof.YangMillsGaussDilation.det_one_sub_diagonal
#check @BookProof.YangMillsGaussDilation.prod_one_sub_gapSpectrum
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_gapCoefficients
#check @BookProof.YangMillsGaussDilation.rankKTiltScaledConstantCoefficients
#check @BookProof.YangMillsGaussDilation.coefficient_row_sq_scaledConstant
#check @BookProof.YangMillsGaussDilation.norm_rankKTilt_scaledConstant
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_floor_scaledConstant
#check @BookProof.YangMillsGaussDilation.gaugeUnit
#check @BookProof.YangMillsGaussDilation.inner_gaugeUnit
#check @BookProof.YangMillsGaussDilation.rankKTilt_trace_scaledConstant
#check @BookProof.YangMillsGaussDilation.uniformTiltAngle
#check @BookProof.YangMillsGaussDilation.sum_sin_sq_uniformTiltAngle
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_floor_uniformTilt
#check @BookProof.YangMillsGaussDilation.rankKDensityLoss
#check @BookProof.YangMillsGaussDilation.rankKTilt_volume_mul_rankKDensityLoss
#check @BookProof.YangMillsGaussDilation.rankKTilt_sirk_budget
#check @BookProof.YangMillsGaussDilation.rankKTilt_sirk_budget_le_chart
```

# The Aligned Four-Coordinate Chart

:::paragraph
Adding a fourth first-colour packet $`b\,Z\,T^1` to the connection enlarges the chart by
one amplitude and its velocity. The resulting field is `fourStream Z s t R b`, i.e. the
three-amplitude chart plus $`b` times `firstPacket Z`. When the packet is the inner
stream itself, $`Z = Y`, the added velocity is a colour multiple of $`Y`; its first
spatial component vanishes and it is supported in the radius-two ball, which is exactly
what the covariant trace estimate of the stream-trace chapter needs.
:::

:::paragraph
Consequently the trace estimate controls the weighted gauge mean of the aligned probe
$`p \mapsto Yp` and the residual projection onto the three orthogonal test fields
$`Y T^j` bounds the horizontal form below. With
$`M = \int |Y|^2`, $`B = \lVert |Y|^2\rVert_2` on the radius-two ball and
$`a = (b,t,R)`, the theorem `alignedStream_lower_bound` states
:::

$$`h_A(Yp)\;\ge\;\frac{|p|^2}{\bigl(M^{-1/2}+61B\,|g|\,|a|/M\bigr)^2},`$$

:::paragraph
for every $`s`$: the bound is uniform in the outer amplitude, because the outer stream's
velocity pairs with no local gauge tangent at the enlarged connection. It is a lower
bound on the quotient form rather than on the ambient one, and on the pure $`b`$ line it
matches the $`|b|^{-2}`$ power of the verified upper bound on both angular squared
lengths.
:::

```
#check @BookProof.YangMillsGaussDilation.fourStream
#check @BookProof.YangMillsGaussDilation.alignedStream_lower_bound
```

:::paragraph
The aligned-density chapter makes the bound two-sided. Writing
$`V = uX + Y(qT^1 + vT^2 + wT^3)`$, with $`S`$ the outer packet mass and $`D`$ the
denominator above, the form satisfies, for every $`(s,t,R,b)`$ and every velocity
$`(u,v,w,q)`$,
:::

$$`S u^2 + \frac{q^2+v^2+w^2}{D^2}\;\le\;h_A(V)\;\le\;S u^2 + M\,(v^2+w^2+q^2),`$$

:::paragraph
the lower side being the aligned bound above and the upper side the ambient mass of the
same velocity (`alignedStream_four_direction_bounds`). The form splits off the outer
coordinate (`alignedStream_horizontalSq_split`) because that velocity pairs with no
local gauge tangent at the enlarged connection, and the exact mass of the chart is
`alignedStream_four_mass`; both sides hold at every frozen amplitude, so the comparison
does not go through the one-generator reference that collapses along the fibre. Read as
a conditional weight, the same inequality is `alignedStream_density_bounds`:
:::

$$`e^{-(S u^2 + M(v^2+w^2+q^2))}\;\le\;e^{-h_A(V)}\;\le\;
e^{-(S u^2 + (q^2+v^2+w^2)/D^2)}.`$$

:::paragraph
The chart's Gauss Gram is $`\mathrm{diag}(S,M,M,M)`: the four coordinate pairings are computed
by `fieldPair_chart_velocity`, and the determinant is $`S\,M^3`$ (`alignedChartGram_det`).
The Gaussian normalisation of that Gram is explicit — the four-dimensional integral of the
ambient weight is $`\pi^2/\sqrt{\det}`$ (`alignedChart_normalisation`) — so integrating the
squeeze above gives the chart's normalised volume (`alignedStream_density_volume_bounds`),
between the chart volume of the ambient Gram and that of the aligned lower form. At
vanishing coupling the squeeze is an equality: `alignedStream_four_horizontalSq_zero`
computes the form there, $`h_A(V) = S u^2 + M(v^2+w^2+q^2)`$, and
`alignedStream_volume_zero_coupling` identifies the chart's normalised volume with the
ambient Gauss normalisation exactly.
:::

```
#check @BookProof.YangMillsGaussDilation.alignedChartGram
#check @BookProof.YangMillsGaussDilation.alignedChartGram_det
#check @BookProof.YangMillsGaussDilation.alignedChart_normalisation
#check @BookProof.YangMillsGaussDilation.alignedStream_density_volume_bounds
#check @BookProof.YangMillsGaussDilation.alignedStream_four_horizontalSq_zero
#check @BookProof.YangMillsGaussDilation.alignedStream_volume_zero_coupling
```

:::paragraph
At nonzero coupling the form is computed along the chart's own direction. The pointwise
colour pairing of the aligned velocity with a gauge tangent collapses to the stream weight
times the triple product $`p \times a`$ of the aligned amplitude with the connection
amplitude $`a = (b,t,R)`$ (`alignedVelocity_bracket_pointwise`), so the integrated pairing
`fieldPair_alignedVelocity_gauss` is that triple product against the gauge parameter.
Consequently the aligned velocity is exactly horizontal when $`p`$ is parallel to $`a`$
(`horizontalSq_alignedVelocity_of_parallel`), and any non-parallel $`p`$ loses strictly
more than its length to the quotient (`horizontalSq_alignedVelocity_lt`). The value is the
ambient mass $`M\lvert p\rvert^2`$ on the line $`p \parallel a`$ and strictly smaller off
it (`horizontalSq_alignedVelocity_eq_iff`). The transverse value itself is not computed.
:::

:::paragraph
The strictness is quantitative. For any gauge tangent the chart velocity loses at least the
squared pairing over the tangent's own mass to the quotient
(`fieldMass_sub_horizontalSq_ge_pairMargin`) — the exact one-parameter optimum of the
tangent cost; the cutoff tangent in the $`p \times a`$ direction turns this into the
explicit margin $`\bigl(g\,|p\times a|^2 M\bigr)^2/F`$, where the tangent's ambient mass is $`F`$
(`horizontalSq_alignedVelocity_margin`), and the margin is positive off the line
(`alignedVelocity_margin_pos`). On the line the pointwise density squeeze is attained at
every coupling (`alignedStream_density_eq_ambient_iff`), so the chart weight there is the
ambient Gauss weight, and the line's own normalised volume is
$`\sqrt{\pi/M}/\lvert a\rvert`$ (`alignedStream_line_volume`).
:::

```
#check @BookProof.YangMillsGaussDilation.alignedStream_horizontalSq_split
#check @BookProof.YangMillsGaussDilation.alignedStream_four_mass
#check @BookProof.YangMillsGaussDilation.alignedStream_four_direction_bounds
#check @BookProof.YangMillsGaussDilation.alignedStream_density_bounds
#check @BookProof.YangMillsGaussDilation.alignedVelocity_bracket_pointwise
#check @BookProof.YangMillsGaussDilation.fieldPair_alignedVelocity_gauss
#check @BookProof.YangMillsGaussDilation.horizontalSq_alignedVelocity_eq_iff
#check @BookProof.YangMillsGaussDilation.fieldMass_sub_horizontalSq_ge_pairMargin
#check @BookProof.YangMillsGaussDilation.horizontalSq_alignedVelocity_margin
#check @BookProof.YangMillsGaussDilation.alignedStream_density_eq_ambient_iff
#check @BookProof.YangMillsGaussDilation.alignedStream_line_volume
```

# Honest Boundaries

:::paragraph
The projected-volume bound is *pointwise in the chart*, not a statement about the
continuum. `projectedVolume_conditional_of_quadratic` gives
$`e^{-L/(2\delta)} \le \sqrt{\det G} \le 1`$ from the quadratic-form test and the total
removed length on a fixed finite packet family; it says nothing about a limit of charts,
and the constants `c`, `L`, `δ` are hypotheses the physical gauge projection has not been
shown to supply on any concrete chart. At the level of measures the same bound reads
$`e^{-L/(2\delta)}\cdot\mathrm{volume} \le \mu \le \mathrm{volume}`
(`projectedMeasure_bounds_of_quadratic`), and this is an inequality between measures on
the packet coordinates. No claim is made that the quotient measure is unique, that it
agrees with a Haar- or BRST-derived measure, or that the eigenvalue bounds follow from
the gauge group rather than from the test: the two determinant tests are derived from the
quadratic form, and the tilt chart computes that form from a concrete projection, but on
the physical gauge projection the form is still an input. The mixed slice is one such
concrete projection: its shared gauge direction and its mixing pattern are chosen inputs,
not consequences of the gauge group, and the exact identification of its volume factor
with the SIRK budget is a statement about that slice alone. The rank-$`k`$ floor is
conditional on the slice's own data: `rankKTilt_volume_floor_of_columns` derives the
quadratic-form margin from the concrete coefficient columns and
`rankKTilt_volume_floor_of_unit_columns` even derives the unit-column condition from the
columns being unit vectors, so neither the margin nor the coefficient-row length is an
independent spectral assumption. The total removed length
$`\sum_i \sin^2 \theta_i \le 1 - \delta`$ is still an input, and the physical gauge
projection has not been shown to supply it. The Grassmannian-slice
identification is likewise the orbit-saturated case; the upgrade from invariance to a
unique invariant measure quotes the homogeneity of the Grassmannian rather than proving
it.
:::

:::paragraph
Three statements are deliberately *not* made here. The cyclic wave-function's breaking of
gauge invariance is not used; it belongs to
{ref "quantization-time-evolution"}[the Yang–Mills quantization chapter]. No countable
additivity for an arbitrary bounded symbol is claimed: the PVM's strong laws live in the
Borel-calculus chapters, not in this pair. And for `book.tex`'s primary nested-Fock QYM
operator, both the Tier-2 unshifted ground-energy floor and the Tier-3 qualitative
physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap for all
$`SU(N)` ($`N \ge 2`, $`g \neq 0`) are now *proved unconditionally* via the direct
spectral route in {ref "quantization-time-evolution"}[Yang–Mills quantization] — without
requiring an off-line transverse-chart volume from these comparison controls — while
quantitative infinite-space SIRK lower bounds (`SM7`/`Y15b`) and the formally distinct
Clay/OS 4D continuum Yang–Mills wording remain open in
{ref "proof-plans"}[the proof plans appendix].
:::
