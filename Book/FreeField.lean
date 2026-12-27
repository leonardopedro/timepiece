import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Free Fields: the Gaussian and the Uniform Sphere" =>
%%%
tag := "free-field"
%%%

# Orientation and Status

:::paragraph
This chapter develops the free-field probability construction of `book.tex` together
with the operator-algebraic and bookkeeping results that surround it. A finite-dimensional
distribution is parametrized on a sphere by the Born rule; passing to infinitely many
degrees of freedom immediately hits an obstruction, because there is no non-trivial
translation-invariant measure finite on bounded sets in an infinite-dimensional normed
space. The rotation-invariant Gaussian supplies the substitute, and its radial projection
recovers the uniform spherical prior whose scaled marginals converge to the Gaussian and
to Hermite excitations in Fock space.
:::

:::paragraph
Alongside the Gaussian and Mehler core, this chapter collects four structural tools
from the free-field chapter of the manuscript — effectively local operators under
translation invariance, quadratic ordering via the central Baker–Campbell–Hausdorff
identity, holomorphic fields via the Cauchy–Riemann equations, and the finite
degree-of-freedom bookkeeping of one-particle jet spaces — together with the
model-level unbounded Fock perturbation ladder and the QED masslessness obstruction.
A theorem citation below certifies only the exact statement of its `BookProof`
declaration.
:::

| Object | Formal status |
| :--- | :--- |
| No infinite-dimensional Lebesgue measure | proved (`BookProof.ChapterNoLebesgue`) |
| Rotation-invariant Gaussian & spherical support | proved (`BookProof.ChapterFreeFieldGaussian`, `BookProof.ChapterFreeFieldSphere`, `BookProof.ChapterFreeFieldSphereSupport`) |
| Mehler limit, Gegenbauer-to-Hermite & concentration | proved (`PhysHSGaussian`) |
| $`L^2` separability, $`L^\infty` non-separability & countable partitions | proved (`PhysFunctionalAnalysis`, `BookProof.ChapterCountablePartition`) |
| Effectively local integrated operators | proved (`BookProof.LocalOperators`) |
| Quadratic ordering / central BCH identity | proved (`BookProof.QuadraticOrdering`) |
| Holomorphic fields (Cauchy–Riemann $`\iff` analyticity) | proved on real-differentiable functions (`BookProof.ChapterHolomorphic`); distributional Weyl lemma not formalized |
| Unbounded Fock perturbation ladder (degrees 1–4) | proved at model level (`BookProof.FockFieldPerturbation`, `BookProof.FockPairPerturbation`, `BookProof.FockCubicUnbounded`, `BookProof.FockCubicQuarticStability`) |
| QED photon sector | proved: positivity with no gap for massless photons; gaps proved only for IR-regulated and Proca dispersions (`BookProof.QedFockGapChain`) |
| QED free-field flow and scope | proved: abelian quadratic flow and Hermite action (`BookProof.QedFreeFieldFlow`), live exact energy interval (`BookProof.QedLiveCert`), abelian BRST nilpotency (`BookProof.QedBrstScope`); concrete minimal-coupling spinor inhabitant of `ChargedMatterQedInterface` (`BookProof.QedDiracMatter`, positive squared inner operator; no outer lift) |
| Jet and ghost degree-of-freedom counts | proved (`BookProof.FockDegreesOfFreedom`) |

:::paragraph
In the tour this is the second vocabulary chapter of Part IV (after
{ref "gauge-symmetry"}[gauge symmetry]) and the direct counterpart of
{ref "solovay-tensor"}[the Solovay–Kopperman tensor product], where the Mehler measure
reappears as the infinite-dimensional Gaussian factor. From {ref "born-reproduces"}[the
Born-rule chapters] it inherits the push from the sphere to the probability simplex, and
its Fock-space perturbation and QED sections feed directly into
{ref "second-quantization-esa"}[the outer second-quantization convention] $`H = d\Gamma(h)`.
At the foundational level, this continuous Mehler/Gaussian sphere and its Hermite
ladder are the large-$`M` Kopperman-bridge counterparts of
{ref "ultrafinitist-smk"}[the $`2M`-dimensional $`\pm 1`-commutator mirrored-tent algebra]
(`tentPoly_eq_probHermiteQ` and `tentGegenbauerCommDiag_tendsto_pm_one`).
:::

# The Problem: There Is No Infinite-Dimensional Lebesgue Measure

:::paragraph
The finite-dimensional Born parametrization puts a rotation-invariant measure on the
unit sphere and pushes it to the simplex. To pass to a continuous field — infinitely
many degrees of freedom — one might hope to place a uniform, translation-invariant
(Lebesgue-like) measure directly on an infinite-dimensional normed space. There is an
immediate obstruction:
:::

*There is no non-zero, translation-invariant Borel measure that is finite on bounded sets in an infinite-dimensional real normed space.*

:::paragraph
The proof is a clean volume-packing argument (`BookProof/ChapterNoLebesgue.lean`). In a
translation-invariant measure $`\mu`, every open ball of radius $`r > 0` has the same
measure as the ball $`B(0, r)` centered at the origin. In an infinite-dimensional normed
space, Riesz's lemma produces a bounded sequence $`(f_n)_{n \in \mathbb{N}}` with
$`\|f_n\| \le R` that is $`1`-separated ($`\|f_m - f_n\| \ge 1` for $`m \ne n`).
Rescaling by $`2r` yields infinitely many pairwise-disjoint balls $`B(2r f_n, r)` of
radius $`r`, all contained inside the single bounded ball $`B(0, 2rR + r)`. If
$`\mu(B(0, r)) > 0`, countable additivity forces that bounded ball to have infinite
measure, contradicting finiteness on bounded sets. Hence $`\mu(B(0, r)) = 0` for every
$`r > 0`, and covering the space by the countable union $`\bigcup_{n \ge 1} B(0, n)`
forces $`\mu = 0`.
:::

```
#check @BookProof.ChapterNoLebesgue.measure_ball_eq_measure_ball_zero
#check @BookProof.ChapterNoLebesgue.measure_ball_zero_eq_zero
#check @BookProof.ChapterNoLebesgue.eq_zero_of_isAddLeftInvariant_of_finite_on_bounded
#check @BookProof.ChapterNoLebesgue.not_exists_nonzero_isAddLeftInvariant_finite_on_bounded
```

:::paragraph
This is the rigorous mathematical content of the manuscript's claim that there is no
non-informative translation-invariant prior on an infinite-dimensional field space. It
forces the free-field construction to build its uniform prior out of a probability measure
— the Gaussian — rather than out of a nonexistent Lebesgue measure.
:::

# The Substitute: the Rotation-Invariant Gaussian

:::paragraph
The standard Gaussian on $`\mathbb{R}^n`,
:::

$$`\gamma_n(dx) = (2\pi)^{-n/2} e^{-\|x\|^2 / 2}\,dx,`

:::paragraph
is constructed in `BookProof/ChapterFreeFieldGaussian.lean` as the product of $`n`
independent standard normal measures transported to Euclidean space. Because its density
depends only on the Euclidean radius $`\|x\|`, it is invariant under every orthogonal
transformation. At the level of Fourier transforms, its characteristic function is
$`t \mapsto \exp(-\|t\|^2 / 2)`, which depends only on $`\|t\|`. Since a Borel
probability measure on $`\mathbb{R}^n` is uniquely determined by its characteristic
function (`Measure.ext_of_charFun`), pulling back by any linear isometry equivalence $`L`
leaves the characteristic function — and therefore the measure $`\gamma_n` itself —
unchanged: $`(\gamma_n).\mathrm{map}(L) = \gamma_n`.
:::

```
#check @BookProof.ChapterFreeFieldGaussian.stdGaussian
#check @BookProof.ChapterFreeFieldGaussian.instIsProbabilityMeasure_stdGaussian
#check @BookProof.ChapterFreeFieldGaussian.charFun_stdGaussian
#check @BookProof.ChapterFreeFieldGaussian.stdGaussian_map_linearIsometryEquiv
```

# Pushing the Gaussian to the Sphere

:::paragraph
Because the standard Gaussian $`\gamma_n` has no atom at the origin when $`n \ge 1`
(every singleton has measure zero), radial normalization $`x \mapsto \|x\|^{-1} x` is
well-defined almost everywhere and commutes with every orthogonal transformation $`L`.
Pushing $`\gamma_n` forward under radial normalization (`BookProof/ChapterFreeFieldSphere.lean`,
`BookProof/ChapterFreeFieldSphereSupport.lean`) therefore produces an
orthogonally invariant probability measure concentrated entirely on the unit sphere
$`S^{n-1} \subset \mathbb{R}^n`:
:::

```
#check @BookProof.ChapterFreeFieldSphere.sphereGaussian_map_linearIsometryEquiv
#check @BookProof.ChapterFreeFieldSphereSupport.normalize_mem_sphere
#check @BookProof.ChapterFreeFieldSphereSupport.stdGaussian_singleton
#check @BookProof.ChapterFreeFieldSphereSupport.sphereGaussian_sphere_eq_one
```

:::paragraph
Passing to infinitely many coordinates requires a scaling limit rather than a single
unit sphere in $`\ell^2`. Uniform points on spheres of radius $`\sqrt{n}` have standard
Gaussian limits on any fixed finite block of coordinates, and these compatible finite
marginals define an infinite-product Gaussian prior on $`\mathbb{R}^{\mathbb{N}}`. Note
the honest measure-theoretic distinction: a sequence drawn from this product Gaussian
almost surely has infinite $`\ell^2` norm, so the Hilbert space of quantum states is
$`L^2(\mathbb{R}^{\mathbb{N}}, \gamma)` — square-integrable wave-functions over the
prior — rather than a measure supported on $`\ell^2` itself (see {ref "solovay-tensor"}[the
Solovay–Kopperman tensor product]).
:::

# From Scaled Spherical Marginals to the Gaussian: the Mehler Limit

:::paragraph
To see why the uniform prior on high-dimensional spheres coincides with the Fock vacuum
and why spherical harmonics become Fock excitation states, it helps to follow one polar
angle at a time. On the unit sphere $`S^k \subset \mathbb{R}^{k+1}`, start with the
azimuth $`0 \le \varphi_0 < 2\pi` and introduce polar angles $`0 \le \varphi_j \le \pi`.
Each polar angle sweeps a copy of $`S^j` of radius $`\sin \varphi_j`, contributing a
factor $`(\sin \varphi_j)^j`:
:::

$$`d\sigma_k = d\varphi_0 \prod_{j=1}^{k-1} (\sin \varphi_j)^j\,d\varphi_j = d\varphi_0 \prod_{j=1}^{k-1} (1 - x_j^2)^{(j-1)/2}\,dx_j, \qquad x_j = \cos \varphi_j.`

:::paragraph
As a concrete check, on the two-sphere $`S^2` ($`k = 2`) the product has a single factor
with $`j = 1`, so $`d\sigma_2 = d\varphi_0\,dx_1`: total area is $`4\pi`, and the height
$`x_1` under the uniform probability measure is uniform on $`[-1, 1]`. In general
dimension $`k`, the single height coordinate $`u = \cos \varphi_{k-1}` has density
proportional to $`(1 - u^2)^{\lambda - 1/2}` with $`\lambda = (k - 1)/2`. Setting
$`u = x / \sqrt{\lambda}` and letting $`\lambda \to \infty`, the unnormalized spherical
weight converges pointwise to the Gaussian weight:
:::

$$`\lim_{\lambda \to \infty} \left(1 - \frac{x^2}{\lambda}\right)^{\lambda - 1/2} = e^{-x^2}.`

:::paragraph
After normalization this gives $`d\gamma(x) = \pi^{-1/2} e^{-x^2}\,dx`, a centered
Gaussian of variance $`1/2` (rescaling $`x` by $`\sqrt{2}` recovers variance $`1`).
In `BookProof/Toolbox/PhysHSGaussian.lean` (namespace `PhysHSGaussian`), this weight
limit is paired with the limit of the zonal spherical harmonics. The degree-$`n` zonal
harmonic is proportional to the Gegenbauer polynomial $`C_n^{(\lambda)}(u)`, which under
the same scaling converges to the physicists' Hermite polynomial $`H_n(x)/n!` (defined by
$`H_0 = 1`, $`H_1 = 2x`, $`H_{n+2} = 2x H_{n+1} - 2(n+1)H_n`):
:::

$$`\lim_{\lambda \to \infty} \lambda^{-n/2} C_n^{(\lambda)}\!\left(\frac{x}{\sqrt{\lambda}}\right) = \frac{H_n(x)}{n!}.`

:::paragraph
A concrete degree-$`2` calculation makes both the scaling and the surviving orthogonality
to the constant mode transparent. By `PhysHSGaussian.gegenbauer_two`,
$`C_2^{(\lambda)}(u) = 2\lambda(\lambda + 1)u^2 - \lambda`. Substituting
$`u = x / \sqrt{\lambda}` and multiplying by $`\lambda^{-1}` gives
:::

$$`\lambda^{-1} C_2^{(\lambda)}\!\left(\frac{x}{\sqrt{\lambda}}\right) = 2\left(1 + \frac{1}{\lambda}\right) x^2 - 1 \longrightarrow 2x^2 - 1 = \frac{H_2(x)}{2!}.`

:::paragraph
Because the limiting measure $`d\gamma(x)` has variance $`1/2`, the mean of $`2x^2 - 1`
under $`\gamma` is $`2(1/2) - 1 = 0`: orthogonality to the constant wave survives the
limit. The normalizations converge consistently as well (`normalization_tendsto`, proved by
dominated convergence against a uniform-in-$`\lambda` polynomial bound on the rescaled
Gegenbauer functions):
:::

$$`\lim_{\lambda \to \infty} \int_{-\sqrt{\lambda}}^{\sqrt{\lambda}} \left[\lambda^{-n/2} C_n^{(\lambda)}\!\left(\frac{x}{\sqrt{\lambda}}\right)\right]^2 \left(1 - \frac{x^2}{\lambda}\right)^{\lambda - 1/2} dx = \int_{\mathbb{R}} \left[\frac{H_n(x)}{n!}\right]^2 e^{-x^2}\,dx = \frac{\sqrt{\pi}\,2^n}{n!}.`

:::paragraph
With respect to the normalized Gaussian $`d\gamma`, the rescaled wave
$`h_n(x) = H_n(x) / \sqrt{2^n n!}` is a unit vector representing $`n` quanta in that mode.
For a concrete example of how orthogonal excitations reshape observations via the Born
rule, take the one-quantum state $`h_1(x) = \sqrt{2}\,x`. It has zero overlap with the
vacuum $`h_0 = 1`, and its coordinate probability density is
$`|h_1(x)|^2\,d\gamma(x) = 2x^2\,d\gamma(x)`: observations near $`x = 0` are suppressed
relative to the prior, giving excitation states an immediate statistical meaning.
:::

| Finite hypersphere | Fixed-coordinate Gaussian limit |
| :--- | :--- |
| normalized spherical coordinate marginals after scaling | Gaussian coordinate law $`d\gamma` |
| Gegenbauer weight $`(1 - u^2)^{\lambda - 1/2}` | Gaussian weight $`e^{-x^2}` |
| scaled Gegenbauer polynomials $`\lambda^{-n/2} C_n^{(\lambda)}(x/\sqrt{\lambda})` | Hermite polynomials $`H_n(x)/n!` |
| hyperspherical harmonics | Fock number states $`h_n` |
| uniform spherical prior | Gaussian vacuum $`\Psi_0 = 1` |

:::paragraph
Finally, `PhysHSGaussian` also records the strong-law concentration behind this limit on
the infinite product Gaussian space `gammaMeasure`: almost every sample sequence
$`\omega \in \mathbb{R}^{\mathbb{N}}` satisfies $`\frac{1}{k}\sum_{i < k} \omega_i^2 \to 1`
(`gaussian_concentration_sphere`), so the $`\sqrt{k}`-normalized projection of the first
$`k` coordinates converges coordinatewise to $`\omega` (`poincare_borel_ae`).
:::

```
#check @PhysHSGaussian.weight_tendsto_gaussian
#check @PhysHSGaussian.physHermite
#check @PhysHSGaussian.gegenbauer
#check @PhysHSGaussian.gegenbauer_two
#check @PhysHSGaussian.gegenbauerScaled
#check @PhysHSGaussian.gegenbauerScaled_tendsto_hermite
#check @PhysHSGaussian.hermite_normalization
#check @PhysHSGaussian.normalization_tendsto
#check @PhysHSGaussian.gaussianE_rotation_invariant
#check @PhysHSGaussian.sphereUniform_rotation_invariant
#check @PhysHSGaussian.gaussian_concentration_sphere
#check @PhysHSGaussian.poincare_borel_ae
```

# Born Pushes the Sphere to the Simplex, and a Countability Check

:::paragraph
Composing radial normalization of the Gaussian with the Born map $`\psi \mapsto |\psi|^2`
parametrizes the probability simplex by the Gaussian-built spherical measure. As proved
in {ref "born-reproduces"}[the Born-rule chapter], the finite-dimensional Born map is
continuous and surjective, with fibers given by the sign/phase gauge of
{ref "born-fiber"}[the gauge ambiguity]. The simplex is therefore realized as a quotient
of the sphere carrying a canonical rotation-invariant prior.
:::

:::paragraph
One measure-theoretic sanity check keeps the countable Euler-angle parametrization of
{ref "born-reproduces"}[the Born-rule chapter] honest. Whenever a phase space equipped
with an $`s`-finite (in particular, probability) measure is partitioned into pairwise
disjoint measurable parts, *each of strictly positive measure*, the index set of the
partition must be countable (`BookProof/ChapterCountablePartition.lean`). Indeed, in each
measure band $`[1/(k+1), 1/k]` there can be at most finitely many disjoint sets of a
finite-measure piece, and a countable union of finite sets is countable. Indexing a
positive-measure partition by a countable orthonormal basis therefore introduces no
hidden cardinality restriction.
:::

```
#check @BookProof.ChapterCountablePartition.countable_of_partition_pos
#check @BookProof.ChapterCountablePartition.prob_partition_countable
#check @BookProof.ChapterCountablePartition.partition_real_volume_countable
```

# Smoothness in Fourier Space and Effectively Local Operators

:::paragraph
Because the Gaussian-built uniform prior assigns null measure to deterministic point
evaluations, classical continuity and differentiability cannot be evaluated pointwise on
arbitrary field samples. In position space, the manuscript justifies working with
smooth derivatives by density: smooth functions — indeed polynomials — are dense in the
separable Hilbert space $`L^2([0, 1])` (`PhysFunctionalAnalysis.polynomial_dense_L2` in
`BookProof/Toolbox/PhysFunctionalAnalysis.lean`). That module also establishes the sharp
contrast underlying the manuscript's operator-space discussion: $`L^2([0, 1])` is
separable (`l2_separable`) and every nonnegative integrable density $`p` with
$`\int p = 1` admits a unit wave-function $`\sqrt{p} \in L^2` (`sqrt_density_norm`),
whereas $`L^\infty([0, 1])` is *not* separable (`linf_not_separable`), because the
indicators of intervals $`(0, t]` for $`t \in (0, 1]` are pairwise at $`L^\infty`
distance $`1`.
:::

:::paragraph
In the Fourier-transformed (frequency) representation, the situation is even cleaner than
density: differentiation becomes multiplication by the frequency variable, so wave-functions
with analytic continuation in frequency space are smooth almost everywhere without
needing an approximation step. Together, density in position space and multiplication in
frequency space explain how differential operators act cleanly on the Hilbert space of
wave-functions.
:::

```
#check @PhysFunctionalAnalysis.l2_separable
#check @PhysFunctionalAnalysis.linf_not_separable
#check @PhysFunctionalAnalysis.sqrt_density_norm
#check @PhysFunctionalAnalysis.polynomial_dense_L2
```

:::paragraph
Closely tied to translation invariance is the problem of defining *local* operators.
Under a momentum constraint, every admissible operator must commute with spatial
translations. In `BookProof/ChapterLocalOperators.lean` (namespace
`BookProof.LocalOperators`), a local operator field $`l : \mathbb{R}^d \to E` takes
values in a Banach space $`E` of operators. Two complementary facts are proved:
:::

* *No point-supported admissible operator:* in dimension $`d \ge 1`, a genuinely local
  operator field that is nonzero at a single point $`x_0` and vanishes elsewhere cannot
  be translation-invariant (`not_translationInvariant_of_pointSupported`), simply because
  translating by a nonzero vector moves the support off $`x_0`.
* *Integrated local operators are admissible:* the spatial integral
  $`\int_{\mathbb{R}^d} l(x)\,dx` is invariant under every spatial shift
  $`x \mapsto x + y` (`localIntegral_translation_invariant`).

:::paragraph
Thus, while a strictly pointwise operator $`l(x_0)` violates translation invariance,
integrated operators $`\int l(\vec{x})\,d\vec{x}` remain admissible and behave
*effectively* as local operators whenever the wave-function is concentrated near a
single point in space.
:::

```
#check @BookProof.LocalOperators.localIntegral
#check @BookProof.LocalOperators.TranslationInvariant
#check @BookProof.LocalOperators.localIntegral_translation_invariant
#check @BookProof.LocalOperators.localIntegral_shift
#check @BookProof.LocalOperators.not_translationInvariant_of_pointSupported
```

# Quadratic Ordering and the Central BCH Identity

:::paragraph
In time evolution one constantly forms exponentials $`e^{-itH}` and Trotter products
$`e^{A+B} \approx (e^{A/n} e^{B/n})^n`. The manuscript contrasts normal ordering —
placing all creation operators to the left of all annihilation operators — with symmetric
(Weyl) ordering, noting that symmetric ordering preserves operator exponentials whereas
normal ordering introduces a correction. On an infinite-dimensional Fock space, full Weyl
ordering of quadratic expressions produces divergent vacuum expectation values, which
motivates *quadratic ordering*: normal ordering only number-conserving quadratic blocks
so each block has zero vacuum expectation value while preserving algebraic exponential
identities. For an unbounded positive symmetric one-particle operator $`h`, this
exponential-preservation principle lifts directly to the Stone flow identity
$`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` formalized in
`BookProof/ChapterSecondQuantizationFriedrichs.lean`
({ref "second-quantization-esa"}[Second quantization]).
:::

:::paragraph
The exact algebraic mechanism behind the contrast between normal and symmetric ordering
is the *central Baker–Campbell–Hausdorff (BCH) identity*, formalized in
`BookProof/ChapterQuadraticOrdering.lean` (namespace `BookProof.QuadraticOrdering`) over
any complete real normed algebra $`\mathbb{A}`. Suppose $`A, B \in \mathbb{A}` have a
*central* commutator $`C = AB - BA`, meaning $`C` commutes with both $`A` and $`B`
(the canonical commutation setting where $`C` is scalar). The proof proceeds by an ODE
uniqueness argument on $`[0, 1]`:
:::

1. Differentiating $`f(t) = e^{tA} e^{tB}` and using the central adjoint identity
   $`e^{tA} B = (B + tC) e^{tA}` (`exp_smul_mul_central`) shows that $`f` satisfies the
   linear ODE $`f'(t) = (A + B + tC) f(t)` with $`f(0) = 1`.
2. Differentiating $`g(t) = e^{t(A+B)} e^{(t^2 / 2)C}` shows that $`g` satisfies the
   exact same Lipschitz linear ODE with $`g(0) = 1`.
3. By Picard–Lindelöf uniqueness (`ODE_solution_unique_of_mem_Icc_right`), $`f(1) = g(1)`:

$$`\exp(A)\,\exp(B) = \exp(A + B)\,\exp\!\left(\tfrac{1}{2}(AB - BA)\right).`

:::paragraph
Here $`\exp(A)\exp(B)` is the normal-ordered product (all $`A`-factors to the left of
$`B`-factors), while $`\exp(A + B)` is the symmetric-ordered exponential; they differ by
the central factor $`\exp(\frac{1}{2}C)`. When the central commutator is nilpotent
($`C^2 = 0`), the exponential series truncates (`exp_of_sq_eq_zero`) and the correction
reduces to the affine factor $`1 + \frac{1}{2}C` (`symmetric_ordering_correction_of_sq_zero`).
:::

```
#check @BookProof.QuadraticOrdering.exp_of_sq_eq_zero
#check @BookProof.QuadraticOrdering.exp_smul_mul_central
#check @BookProof.QuadraticOrdering.exp_mul_exp_central
#check @BookProof.QuadraticOrdering.exp_add_central
#check @BookProof.QuadraticOrdering.symmetric_ordering_correction_of_sq_zero
```

# Holomorphic Fields and the Cauchy–Riemann Equations

:::paragraph
As a compact example of a field theory governed by constraints, `book.tex` introduces
*holomorphic fields* on symmetric Fock space, where one coordinate plays the role of
time and the Hamiltonian $`H = \pi_v \partial_x u - \pi_u \partial_x v` enforces the
Cauchy–Riemann equations on $`f = u + iv`. The manuscript cites the classical regularity
fact that a locally integrable function satisfying the Cauchy–Riemann equations weakly
agrees almost everywhere with an analytic function, giving automatic smoothness.
:::

:::paragraph
`BookProof/ChapterHolomorphic.lean` (namespace `BookProof.ChapterHolomorphic`) formalizes
the classical strong-derivative core of this statement via Mathlib's Cauchy–Riemann
criterion and Goursat's theorem: for any function $`f : \mathbb{C} \to \mathbb{C}` that
is real-differentiable on an open set $`s`, satisfying the Cauchy–Riemann equations —
either in operator form $`D_{\mathbb{R}} f(z)(i) = i \cdot D_{\mathbb{R}} f(z)(1)`
(`cauchyRiemann_analyticOn`) or in the partial-derivative form $`u_x = v_y`,
$`u_y = -v_x` (`cauchyRiemann_partial_analyticOn`) — is equivalent to $`f` being complex
analytic on $`s` (`cauchyRiemann_iff_analyticOn`), and hence automatically $`C^\infty`
on $`s` (`cauchyRiemann_contDiffOn`).
:::

:::paragraph
*Honest boundary:* the distributional elliptic-regularity version (Weyl's lemma for
merely locally integrable weak solutions) is not yet available in Mathlib and is not
proved here; what is formalized is the complete equivalence between real differentiability
with Cauchy–Riemann equations and complex analyticity ($`C^\infty` regularity).
:::

```
#check @BookProof.ChapterHolomorphic.cauchyRiemann_analyticOn
#check @BookProof.ChapterHolomorphic.cauchyRiemann_partial_analyticOn
#check @BookProof.ChapterHolomorphic.analyticOn_cauchyRiemann
#check @BookProof.ChapterHolomorphic.cauchyRiemann_iff_analyticOn
#check @BookProof.ChapterHolomorphic.cauchyRiemann_contDiffOn
```

# The Unbounded Fock Perturbation Ladder

:::paragraph
In {ref "second-quantization-esa"}[the second-quantization chapter], every final physical
Hamiltonian takes the outer number-preserving form
$`H = \sum_{i,j} h_{ij}\,C^\dagger(e_i)A(e_j) = d\Gamma(h)`, so an inner one-particle
gap $`h \ge \mu I > 0` lifts directly to a gap $`\mu` on vacuum-orthogonal outer states.
A natural question is how much further a Fock-space gap or semiboundedness estimate can
be pushed when genuine *number-changing* unbounded perturbations are added directly at a
Fock level. Four `BookProof/Toolbox/` modules settle the exact ladder from degree $`1`
to degree $`4`:
:::

| Degree | Perturbation | Quantitative result | Module |
| :--- | :--- | :--- | :--- |
| 1 | linear field $`\Phi(f) = a^\dagger(f) + a(f)` | gap $`(\mu - 2\|f\|)\|u\|^2` persists when $`2\|f\| < \mu` | `ChapterFockFieldPerturbation` |
| 2 | quadratic pair $`P(f,g) = a^\dagger(f)a^\dagger(g) + a(g)a(f)` | gap $`(\mu - 2\sqrt{2}\|f\|\|g\|)\|u\|^2` persists when $`2\sqrt{2}\|f\|\|g\| < \mu` | `ChapterFockPairPerturbation` |
| 3 (bare) | cubic vertex $`C_k = (a_k^\dagger)^3 + a_k^3` | *no* relative form bound; $`d\Gamma(N) + \lambda C_k` is unbounded below for every $`\lambda > 0` | `ChapterFockCubicUnbounded` |
| 3 + 4 | cubic plus normal-ordered quartic $`Q_k = (a_k^\dagger)^2 a_k^2` | bounded below by $`-\bigl(2\lambda^2 + (2\lambda^2 + \tfrac{1}{2} - \mu)^2 / 2\bigr)\|u\|^2` on all finite states | `ChapterFockCubicQuarticStability` |

:::paragraph
At degree $`1`, Cauchy–Schwarz over the modes bounds $`\|a(f)u\| \le \|f\|\langle u, N u\rangle^{1/2}`
(`norm_annVec_le`), giving a relative form bound against $`d\Gamma(h)` and preserving a
strict gap whenever $`2\|f\| < \mu`. At degree $`2`, the canonical commutation relation
gives $`\|a^\dagger(g)u\|^2 = \|a(g)u\|^2 + \|g\|^2 \|u\|^2` (`norm_creVec_sq`),
upgrading the bound to $`(N+1)^{1/2}` and preserving the gap on vacuum-orthogonal
states with no additive constant whenever $`2\sqrt{2}\|f\|\|g\| < \mu` (`fock_gap_of_pair_perturbation_pos`).
Both operators are genuinely unbounded and fail to conserve particle number.
:::

:::paragraph
At degree $`3`, the form-domination route stops dead (`BookProof.FockCubicUnbounded`).
Testing $`C_k = (a_k^\dagger)^3 + a_k^3` on the two-term trial state
$`u_{n,c} = |n\rangle + c\,|n+3\rangle` yields exact formulas: squared norm $`1 + c^2`,
number form $`n + (n+3)c^2`, and cubic form $`2c\sqrt{(n+1)(n+2)(n+3)}`
(`trial_numberQuad`, `trial_cubic_form`). Because the cubic form grows like $`n^{3/2}`
while any linear combination $`a\langle u, N u\rangle + b\|u\|^2` grows only like $`n`,
taking $`n` large defeats any pair $`(a, b)` (`cubic_no_relative_form_bound`), and
choosing the sign of $`c` drives $`d\Gamma(N) + \lambda C_k` below $`-M\|u\|^2` for
every $`\lambda > 0` (`fock_gap_fails_for_cubic`).
:::

:::paragraph
Adding the normal-ordered quartic partner $`Q_k = (a_k^\dagger)^2 a_k^2` cures the
divergence on *all* finite-particle states (`BookProof.FockCubicQuarticStability`).
Three norm identities drive the proof: the quartic form is a nonnegative square
$`\mathrm{Re}\langle u, Q_k u\rangle = \|a_k^2 u\|^2` (`quart_form_eq`), the cubic
form pairs $`a_k^2 u` with $`a_k^\dagger u` via
$`\mathrm{Re}\langle u, C_k u\rangle = 2\,\mathrm{Re}\langle a_k^2 u, a_k^\dagger u\rangle`
(`cubic_form_eq`), and the CCR $`\|a_k^\dagger v\|^2 = \|a_k v\|^2 + \|v\|^2` combined
with Cauchy–Schwarz $`\|a_k u\|^2 \le \|u\|\,\|a_k^\dagger a_k u\|`
(`sq_norm_annA_le_mul`) ensures that large mode occupation forces a quartic cost growing
one power faster than the cubic term (`mode_cubic_quartic_bounded_below`,
`dGamma_cubic_quartic_bounded_below`). Note the honest boundary: this establishes
*semiboundedness* (a finite negative lower bound), not a mass gap, and concerns
single-mode model interactions rather than full multi-mode Yang–Mills vertices.
:::

```
#check @BookProof.FockFieldPerturbation.fieldVec
#check @BookProof.FockFieldPerturbation.norm_annVec_le
#check @BookProof.FockFieldPerturbation.abs_re_inner_fieldVec_le
#check @BookProof.FockFieldPerturbation.fieldVec_relative_form_bound
#check @BookProof.FockFieldPerturbation.fock_gap_of_field_perturbation
#check @BookProof.FockFieldPerturbation.fock_gap_of_field_perturbation_pos
#check @BookProof.FockFieldPerturbation.fieldVec_unbounded
#check @BookProof.FockPairPerturbation.pairVec
#check @BookProof.FockPairPerturbation.norm_creVec_sq
#check @BookProof.FockPairPerturbation.norm_creVec_le
#check @BookProof.FockPairPerturbation.abs_re_inner_pairVec_le
#check @BookProof.FockPairPerturbation.pairVec_relative_form_bound
#check @BookProof.FockPairPerturbation.fock_gap_of_pair_perturbation
#check @BookProof.FockPairPerturbation.fock_gap_of_pair_perturbation_pos
#check @BookProof.FockPairPerturbation.pairVec_unbounded
#check @BookProof.FockCubicUnbounded.cubeA
#check @BookProof.FockCubicUnbounded.trial_numberQuad
#check @BookProof.FockCubicUnbounded.trial_cubic_form
#check @BookProof.FockCubicUnbounded.cubic_no_relative_form_bound
#check @BookProof.FockCubicUnbounded.fock_gap_fails_for_cubic
#check @BookProof.FockCubicQuarticStability.quart_form_eq
#check @BookProof.FockCubicQuarticStability.quart_form_nonneg
#check @BookProof.FockCubicQuarticStability.cubic_form_eq
#check @BookProof.FockCubicQuarticStability.norm_creA_sq
#check @BookProof.FockCubicQuarticStability.sq_norm_annA_le_mul
#check @BookProof.FockCubicQuarticStability.mode_cubic_quartic_bounded_below
#check @BookProof.FockCubicQuarticStability.numberForm_cubic_quartic_bounded_below
#check @BookProof.FockCubicQuarticStability.dGamma_cubic_quartic_bounded_below
```

# QED: Continuous-Momentum Maxwell Sub-Theory and What Masslessness Costs

:::paragraph
Quantum electrodynamics is the abelian sub-theory of the Standard Model — the
cleanest place to see both how `book.tex`'s continuous-momentum nested-Fock
formalism works and why *positivity* and a *mass gap* are distinct mathematical
statements. Because the gauge group $`U(1)` is abelian ($`f_{abc} = 0`), there
is no non-abelian self-interaction $`W_{ia}`. On the decoupled inner space
$`L^2(\mathbb{R}^3_k \times \mathbb{R}^3_A)` — *six continuous coordinates, zero
static derivative jets, and zero momentum convolutions* — the direct 3D Fourier
transform of the Weyl-gauge Maxwell Hamiltonian is simply
:::

$$`h_{\mathrm{QED}}^{\mathrm{cont}}(\vec{k}, \vec{A}) = \frac{1}{2}|\vec{\pi}_A|^2 + \frac{1}{2}|\vec{k} \times \vec{A}|^2,`

:::paragraph
formalized as `qedMomContModel` in `BookProof/Qed/ChapterQedMomCont.lean`. Five
structural properties — every one of them a machine-checked theorem — make this
six-coordinate model the exact abelian foil to non-abelian Yang–Mills:
:::

1. *Unconditional ESA and Friedrichs flow conservation.* Both the inner operator
   $`h_{\mathrm{QED}}^{\mathrm{cont}}` and its outer bosonic lift
   $`d\Gamma(h_{\mathrm{QED}}^{\mathrm{cont}})` are essentially self-adjoint,
   non-negative, and obey $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}`
   unconditionally (`qedMomCont_inner_esa`, `qedMomCont_outer_esa`,
   `qedMomCont_outerStoneFlow_eq_gammaBosonic`).
2. *Exact flat longitudinal valley.* Whenever the gauge potential is parallel to
   the wave vector ($`\vec{A} \parallel \vec{k}`), the curl vanishes
   identically: the longitudinal mode carries zero magnetic energy
   (`qedMomCont_valley_potential_zero`, `qedLongitudinal_zero_mode`).
3. *Exact transverse photon dispersion.* On the two physical polarizations
   $`\vec{A} \perp \vec{k}`, the potential reproduces the exact massless
   dispersion $`\tfrac12|\vec{k}|^2|\vec{A}_\perp|^2`
   (`qedMomCont_transverse_potential_eq_dispersion`).
4. *Exact abelian Gauss-law commutation.* The momentum-space Gauss generator
   $`\vec{k}\cdot\vec{\pi}_A` commutes identically with the full inner
   Hamiltonian (`qedGauss_comm_innerHam`) — the clean abelian contrast to the
   non-abelian local-shift obstruction in Yang–Mills and the Standard Model.
5. *Provable infrared gaplessness and full discrete symmetries.* Because the
   transverse dispersion vanishes as $`|\vec{k}| \to 0` and the longitudinal
   valley is flat everywhere, *no* positive form gap can exist
   (`qedMomCont_ir_no_gap`, `qedMomCont_inner_no_form_gap`). In parallel,
   `BookProof/Qed/ChapterQedSpectralPvm.lean` constructs the inner and outer
   Borel PVMs (`qedInnerPvm`, `qedOuterPvm`), identifies the Borel calculus
   exponentials with the Stone flows, and proves exact commutation with outer
   charge conjugation, parity, spatial rotations, and antiunitary time reversal.

```
#check @BookProof.QedMomCont.qedMomContModel
#check @BookProof.QedMomCont.qedMomCont_inner_esa
#check @BookProof.QedMomCont.qedMomCont_outer_esa
#check @BookProof.QedMomCont.qedMomCont_outerStoneFlow_eq_gammaBosonic
#check @BookProof.QedMomCont.qedMomCont_valley_potential_zero
#check @BookProof.QedMomCont.qedMomCont_transverse_potential_eq_dispersion
#check @BookProof.QedMomCont.qedMomCont_ir_no_gap
#check @BookProof.QedMomCont.qedMomCont_inner_no_form_gap
#check @BookProof.QedMomCont.qedGauss_comm_innerHam
#check @BookProof.QedSpectralPvm.qedInnerPvm
#check @BookProof.QedSpectralPvm.qedOuterPvm
#check @BookProof.QedSpectralPvm.qedInner_borelCalculus_exp_eq_stoneFlow
#check @BookProof.QedSpectralPvm.qedOuter_borelCalculus_exp_eq_stoneFlow
#check @BookProof.QedSpectralPvm.qedOuterChargeConj_comm_qedOuterStoneFlow
#check @BookProof.QedSpectralPvm.qedOuterParity_comm_qedOuterStoneFlow
#check @BookProof.QedSpectralPvm.qedOuterRotation_comm_qedOuterStoneFlow
#check @BookProof.QedSpectralPvm.qedOuterConj_outerStoneFlow_of_oneParticle
#check @BookProof.QedSpectralPvm.qedLongitudinal_zero_mode
```

:::paragraph
The same infrared obstruction is visible even more transparently in the diagonal
free QED photon sector (`BookProof/Qed/ChapterQedFockGapChain.lean`, namespace
`BookProof.QedFockGapChain`). Under a diagonal one-particle dispersion
$`e_k \mapsto \omega_k e_k` (`ChapterFockDiagonalGapChain`), the outer second
quantization $`d\Gamma(h)` has a positive gap $`m > 0` above the vacuum if and only if
the mode energies satisfy a uniform lower bound $`\omega_k \ge m`. For the massless
photon, $`\omega_k = |p_k| \ge 0`, so the lifted Hamiltonian annihilates the outer vacuum
and is nonnegative on every finite-particle state (`photon_fock_positivity`).
:::

:::paragraph
However, whenever the momentum sequence $`p_k` accumulates at zero (the infrared limit),
for *every* candidate gap $`m > 0` there is a mode $`k` with $`|p_k| < m`, and testing
the diagonal quadratic form on that mode yields a unit core vector with energy strictly
below $`m` (`diagOnePart_no_form_gap`, `photon_no_one_particle_gap`). The obstruction is
therefore proved rather than conjectured: no relabeling or Fock lift can manufacture a
photon mass gap out of massless dispersion. Notice also that shifting the inner operator
by a constant $`c I` shifts the outer Hamiltonian by $`d\Gamma(h + cI) = d\Gamma(h) + c N`,
which changes the theory rather than hiding an unobservable gap.
:::

:::paragraph
Whenever a gapped statement is proved in the QED module, it is explicitly attached to a
modified dispersion rather than to physical massless QED: imposing an infrared regulator
$`\omega_k = \max(\mu, |p_k|)` with $`\mu > 0` gives `irPhoton_fock_mass_gap`, and
replacing the massless dispersion by the massive Proca dispersion
$`\omega_k = \sqrt{p_k^2 + m^2}` with $`m > 0` gives `proca_fock_mass_gap`.
:::

```
#check @BookProof.QedFockGapChain.diagOnePart_quadForm_basis
#check @BookProof.QedFockGapChain.diagOnePart_no_form_gap
#check @BookProof.QedFockGapChain.photonDispersion
#check @BookProof.QedFockGapChain.photon_fock_positivity
#check @BookProof.QedFockGapChain.photon_no_one_particle_gap
#check @BookProof.QedFockGapChain.irPhoton_fock_mass_gap
#check @BookProof.QedFockGapChain.proca_fock_mass_gap
```

:::paragraph
The abelian free-field flow is recorded in `BookProof/Qed/ChapterQedFreeFieldFlow.lean`:
`qedOneParticleHamiltonian` is the abelian `f_{abc}=0` operator
`ymHamiltonian (coreRepPoly 99) 0` on the book's `L²(ℝ⁹⁹)` core; `qedOneParticlePoly_apply`
records the Weyl-ordered sum `½∑π_m²+½∑B_m²`, `qedOneParticlePoly_eq_fqPoly` identifies
it as the general quadratic symbol `fqPoly ymFqP ymFqQ 0 0 0`, and `qed_hermite_action`
gives its exact ladder action on product Hermite states.
:::

:::paragraph
Two scope boundaries are recorded, not hidden. The 3D `99`/`31` Lean object and the 4D
`164`/`39` free-field section are linked only by the proved coordinate counts
`qed_3d_4d_counts`; no time-slice or BRST intertwiners are constructed. Interacting
charged matter is named by the interface
`BookProof.QedChargedMatter.ChargedMatterQedInterface`
(`BookProof/Qed/ChapterQedChargedMatterBoundary.lean`), with a concrete continuous-momentum
Dirac–Maxwell spinor inhabitant in `BookProof.QedDiracMatter`
(`BookProof/Qed/ChapterQedDiracMatter.lean`: positive squared inner operator
`h = ½|π_A|² + ½|k × A|² + D²`; no outer `dΓ(h)` lift).  No free-photon theorem assumes
it; quartic number-changing exchange is not lifted outside `h`. The ghost and BRST
scope is in `BookProof/Qed/ChapterQedBrstScope.lean`: ghost-number conservation and
ghost-vacuum decoupling on the exact core, and `qed_bookOmega_nilpotent`, the nilpotency
`Ω²=0` of the book's concrete abelian BRST charge. `BookProof/Qed/ChapterQedBrstQuotient.lean`
constructs the linear cohomology quotient `ker Ω / im Ω` and a nonzero-derivative abelian
charge; a positivity/Kugo–Ojima inner product, a Gribov-free quotient, and charged-matter
extensions remain open.
:::

:::paragraph
The live exact certificate in `BookProof/Qed/ChapterQedLiveCert.lean` consumes the
free-photon energy-interval line emitted by `fock_sirk::qed_certificate`: exact dyadic mode
energies `ω₀=1/2`, `ω₁=1`, `ω₂=3/2` from `p_k=(k+1)/2`, parsed as exact decimals with no
`f64` trusted. The kernel checks the interval predicates and connects the values to
`diagOnePart_quadForm_basis`. This is a finite energy interval, not a physical photon
gap; `qed_live_record_not_a_gap_claim` re-exports the infrared obstruction.
:::

```
#check @BookProof.QedFreeFieldFlow.qedOneParticleHamiltonian_eq_ymHamiltonian
#check @BookProof.QedFreeFieldFlow.qedOneParticlePoly_apply
#check @BookProof.QedFreeFieldFlow.qed_hermite_action
#check @BookProof.QedFreeFieldFlow.qed_3d_4d_counts
#check @BookProof.QedLiveCert.qed_live_photon_three_modes
#check @BookProof.QedBrstScope.qed_bookOmega_nilpotent
```

# Degree-of-Freedom Bookkeeping for One-Particle Jet Spaces

:::paragraph
Across the manuscript, the one-particle spaces of bosonic-plus-fermionic (ghost) Fock
theories are written as $`L^2(\mathbb{R}^N \times \mathbb{Z}_2^k)`, with exponents $`N`
and $`k` computed by counting coordinates, fields, spatial/spacetime derivatives, and
ghost modes. `BookProof/ChapterFockDegreesOfFreedom.lean` (namespace
`BookProof.FockDegreesOfFreedom`) encodes each listed variable set as an explicit finite
sum type and machine-checks every cardinality:
:::

* *Navier–Stokes:* $`3` space coordinates, $`3` velocities $`u_k`, $`3 \times 3 = 9`
  first derivatives $`u_{k,j}`, and $`3 \times 6 = 18` symmetric second derivatives
  $`u_{k,ij} = u_{k,ji}`, totaling $`33` (`NavierStokes.jetCard`), while the first-order
  jet space without second derivatives has dimension $`15` (`NavierStokes.jetCard_firstOrder`),
  resolving a printing discrepancy in the manuscript; $`1 + 3 = 4` raw divergence ghosts
  correspond to $`k = 3`.
* *3D `SU(3)` Yang–Mills:* $`3` space coordinates, $`3 \times 8 = 24` gauge fields,
  and $`3 \times 24 = 72` first derivatives, totaling $`99` (`YangMills3D.jetCard`), with
  $`8 + 24 = 32` raw ghosts ($`k = 31`).
* *4D `SU(3)` Yang–Mills:* $`4` spacetime coordinates, $`4 \times 8 = 32` fields, and
  $`4 \times 32 = 128` derivatives, totaling $`164` (`YangMills4D.jetCard`), with
  $`8 + 32 = 40` raw ghosts ($`k = 39`).
* *Vielbein Quantum Gravity:* $`4` spacetime coordinates, $`4 \times 4 = 16` vielbein
  components, and $`4 \times 16 = 64` derivatives, totaling $`84` (`Gravity.jetCard`),
  with $`4 + 16 = 20` raw diffeomorphism ghosts ($`k = 19`).

:::paragraph
In every case the raw ghost count is $`k + 1` rather than $`k`: `ghostSplit` and
`card_ghost_eq_two_mul` prove $`\mathbb{Z}_2^{k+1} \simeq \mathbb{Z}_2^k \times \mathbb{Z}_2`,
isolating the extra $`\mathbb{Z}_2` factor introduced by tensoring the bosonic and
fermionic Fock spaces. Note also an important architectural boundary: these finite-type
counts certify the manuscript's coordinate-and-jet bookkeeping, whereas in the analytic
field-theory chapters spatial derivatives are handled directly inside the inner one-particle
operator: in continuous-momentum $`\lambda\phi^4` and direct-Fourier QYM (`ymMomContModel`,
where $`[W_{ia}, U_{ia}] = 0` eliminates the cubic cross term on decoupled $`(x, A)`), they
enter strictly quadratically and map to momentum multipliers *without convolution*, while
Navier–Stokes and quantum gravity use momentum-space convolution inside $`h` (see
{ref "quantization-time-evolution"}[Yang–Mills quantization],
{ref "fourier-elimination"}[Fourier elimination], and
{ref "second-quantization-esa"}[second quantization]).
:::

```
#check @BookProof.FockDegreesOfFreedom.ghostSplit
#check @BookProof.FockDegreesOfFreedom.card_ghost_eq_two_mul
#check @BookProof.FockDegreesOfFreedom.NavierStokes.jetCard
#check @BookProof.FockDegreesOfFreedom.NavierStokes.jetCard_firstOrder
#check @BookProof.FockDegreesOfFreedom.NavierStokes.ghostRawCard_navierStokes
#check @BookProof.FockDegreesOfFreedom.YangMills3D.jetCard
#check @BookProof.FockDegreesOfFreedom.YangMills3D.ghostRawCard_yangMills3D
#check @BookProof.FockDegreesOfFreedom.YangMills4D.jetCard
#check @BookProof.FockDegreesOfFreedom.YangMills4D.ghostRawCard_yangMills4D
#check @BookProof.FockDegreesOfFreedom.Gravity.jetCard
#check @BookProof.FockDegreesOfFreedom.Gravity.ghostRawCard_gravity
```

# Honest Boundaries and Summary

:::paragraph
The free-field thread replaces the nonexistent infinite-dimensional Lebesgue measure with
the rotation-invariant Gaussian, pushes it to the unit sphere, and identifies the
high-dimensional spherical marginals and zonal harmonics with the Gaussian measure and
Hermite excitations in Fock space. Pushing forward by the Born rule parametrizes the
probability simplex as a gauge quotient, while countable additivity forces every
positive-measure phase-space partition to be countable.
:::

:::paragraph
Around that probabilistic core, the chapter establishes the exact operator-algebraic
landmarks of the free-field setup: integrated local operators preserve translation
invariance where point-supported ones fail; the central BCH identity explains why
symmetric ordering preserves operator exponentials while normal ordering shifts them by
$`\exp(\frac{1}{2}C)`; real differentiability plus the Cauchy–Riemann equations is
equivalent to analyticity; the unbounded perturbation ladder closes cleanly at degrees
$`1` and $`2`, fails at bare degree $`3`, and regains semiboundedness with a quartic
partner; massless QED is positive with a proved infrared no-gap obstruction; and the
finite-dimensional jet/ghost exponents of the four field theories are verified.
:::

:::paragraph
Each result carries an explicit scope boundary:
:::

* *Infinite-dimensional prior:* `ChapterFreeFieldGaussian` and
  `ChapterFreeFieldSphereSupport` live in fixed finite dimension $`n`; the
  infinite-dimensional prior in `PhysHSGaussian` is the product Gaussian on
  $`\mathbb{R}^{\mathbb{N}}`, whose samples have infinite $`\ell^2` norm almost surely.
* *Holomorphic fields:* `ChapterHolomorphic` proves the strong pointwise-derivative
  Cauchy–Riemann characterization, not the distributional Weyl lemma for locally
  integrable weak solutions.
* *Perturbation ladder and QED:* the perturbation theorems control model linear, pair,
  and single-mode cubic–quartic perturbations (giving semiboundedness, not a mass gap,
  at cubic–quartic order), and QED gap claims apply only to infrared-regulated or massive
  Proca dispersions. The continuous-momentum minimal-coupling spinor inner operator is
  constructed in `BookProof.QedDiracMatter`; its outer lift, a 3D/4D free-field time-slice
  bridge, a positivity/Kugo–Ojima inner product on the linear BRST quotient, a Gribov-free
  gauge-invariant algebra, and any physical photon mass gap are not constructed.
* *Jet bookkeeping vs. analytic dynamics:* `FockDegreesOfFreedom` verifies the finite
  variable counts of the manuscript's jet spaces; the construction of dynamical
  Hamiltonians, Stone flows, and sector gaps belongs to
  {ref "stone-resolvent-chain"}[the Stone resolvent chain],
  {ref "second-quantization-esa"}[second quantization], and the dedicated sector chapters
  in Parts V and VI.
