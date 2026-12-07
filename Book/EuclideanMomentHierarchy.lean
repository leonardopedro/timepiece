import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Euclidean Moments and Reflection Positivity at the Regulator" =>
%%%
tag := "euclidean-moments"
%%%

# Orientation and Status

:::paragraph
The continuum-limit programme builds Euclidean quantum field theory and its
Osterwalder–Schrader reconstruction in stages: finite-cutoff Gaussian control in
Mehler coordinates, a regulated Euclidean moment hierarchy with reflection
positivity, multiscale block coarse-graining, product-formula path integrals,
and infinite-horizon path measures. This chapter develops the verified Euclidean
reconstruction machinery across `BookProof/OSReconstruction/`,
`BookProof/ReflectionPositivity/`, `BookProof/EuclideanFock4D/`, and
`BookProof/BalabanRG/`.
:::

:::paragraph
The route moves in nine steps: the bounded-generator Euclidean moment hierarchy
and separated-time two-point functions; Hilbert-space reflection positivity of
the reflected form; measure-level reflection positivity for Dyson–Lieb–Simon
factorized half-space interactions (together with the sharp counterexample
showing that reflection invariance alone is insufficient); calibration of the
free regulator against two-slice Mehler covariances; realization and completion
of the reconstructed Hilbert space; one-step and two-step Gaussian coarse-graining
densities; the scale-indexed Gaussian chain with fixed-point variance, uniform
tail tightness, second-moment calculus, and vanishing cumulants at every order;
Trotter, Strang, and Duhamel slicing formulas alongside the Ionescu–Tulcea
Mehler path measure; and the bridges to clustering, Källén–Lehmann spectral
measures, continuum Yang–Mills loop reflection positivity, Wilson link-lattice
partitions, 4D $`O(4)`-invariant Fock bases, and Balaban multiscale
contractions.
:::

:::paragraph
Everything cited in the `#check` blocks below is `sorry`-free and depends only
on Lean's standard axioms. Where the interacting continuum limits remain open —
unbounded form-sum Duhamel estimates and Kato's theorem, the continuous-time
interacting Feynman–Kac limit, dynamical Balaban polymer bounds, derived
exponential clustering, and the spectral theorem / Borel functional calculus for
the unbounded transfer generator (contrasted with the bounded cyclic-vector
construction in `BookProof/ChapterSpectralPvm.lean`) — those boundaries are
recorded explicitly in the final section and tracked in
{ref "proof-plans"}[the proof-plans appendix].
:::

# The Moment Hierarchy

:::paragraph
The mathematical starting point is elementary and worth stating before any
formal definitions. Fix a bounded operator $`K` on a complex Hilbert space
$`\mathcal{H}` and a unit reference vector $`\Omega \in \mathcal{H}`. The
Euclidean evolution over imaginary time $`h \in \mathbb{R}` is $`e^{-hK}`. A
*word* of insertions $`(\Delta_1, A_1), \dots, (\Delta_n, A_n)` produces the
ordered operator product
$`A\,e^{-\Delta_1 K} A_1 \cdots e^{-\Delta_n K} A_n`, and its *moment* is the
matrix element of that operator in the state $`\Omega`. At the finite-mode
regulator every operator is bounded, every moment is a finite complex scalar,
and no domain obstruction arises; the structural content lies not in existence
of moments, but in their *positivity* under time reflection.
:::

:::paragraph
As a concrete toy example, take the one-dimensional Hilbert space $`\mathbb{C}`
with unit vector $`\Omega = 1` and scalar mass operator $`K = m\,I` (`scalarK m`).
Then $`e^{-tK}` acts as multiplication by $`e^{-mt}`, so the single-step moment
at separation $`t` is $`e^{-mt}`, which is strictly positive for every
$`m, t \in \mathbb{R}` and differs from $`1` whenever $`m \neq 0`.
:::

In `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`, `euclidEvol K t`
is defined as `NormedSpace.exp ((-(t : ℂ)) • K)`. The semigroup law
(`euclidEvol_zero`, `euclidEvol_add`), ordered word concatenation
(`euclidWord_append`), and base-case moments (`euclidMoment_nil`,
`euclidMoment_one_nil`) follow directly from properties of the operator
exponential:

```
euclidEvol K h = NormedSpace.exp ((-(h : ℂ)) • K)
euclidWord K A (l₁ ++ l₂) = euclidWord K (euclidWord K A l₁) l₂
euclidMoment K Ω A [] = ⟪Ω, A Ω⟫
```

```
#check @BookProof.OSReconstruction.euclidEvol
#check @BookProof.OSReconstruction.euclidEvol_zero
#check @BookProof.OSReconstruction.euclidEvol_add
#check @BookProof.OSReconstruction.euclidWord_append
#check @BookProof.OSReconstruction.euclidMoment_nil
#check @BookProof.OSReconstruction.euclidMoment_one_nil
#check @BookProof.OSReconstruction.scalarK
#check @BookProof.OSReconstruction.scalarK_isSelfAdjoint
```

# Separated-Time Two-Point Functions

The two-point function of the hierarchy inserts $`A` at Euclidean time $`0` and
$`B` at the later time $`h`:

$$`S_2(A, B; h) = \langle \Omega,\, A\, e^{-hK} B\, \Omega \rangle.`

In Lean this is `twoPoint K Ω A B h := euclidMoment K Ω A [(h, B)]`, whose
expanded inner-product form (`twoPoint_eq`) and zero-separation specialization
(`twoPoint_zero`) reduce at $`A^\dagger = \mathrm{adjoint}\,A` and $`B = A` to
the squared Hilbert-space norm $`\|A\Omega\|^2` (`twoPoint_adjoint_zero`):

```
#check @BookProof.OSReconstruction.twoPoint
#check @BookProof.OSReconstruction.twoPoint_eq
#check @BookProof.OSReconstruction.twoPoint_zero
#check @BookProof.OSReconstruction.twoPoint_adjoint_zero
```

This single squared norm at zero separation is the algebraic seed from which all
reflection positivity at the regulator grows.

# Reflection Positivity of the Reflected Form

Time reflection sends an insertion of $`A_i` at positive time $`s_i` to an
insertion of $`A_i^\dagger` at $`-s_i`. Pairing a reflected finite family
$`f = \{(s_i, A_i)\}_{i \in \iota}` with itself produces the *reflected form*

$$`\langle \theta f, f \rangle = \sum_{i \in \iota} \sum_{j \in \iota} \langle \Omega,\, A_i^\dagger\, e^{-(s_i + s_j) K} A_j\, \Omega \rangle,`

whose individual matrix entries are the separated-time two-point functions at
separation $`s_i + s_j`.

*Proof sketch of reflection positivity.* Whenever $`K` is self-adjoint, the
Euclidean evolution $`e^{-sK}` is also self-adjoint (`euclidEvol_isSelfAdjoint`),
because multiplying a self-adjoint operator by a real scalar preserves
self-adjointness and the exponential series preserves it. Moving $`A_i^\dagger`
and one factor $`e^{-s_i K}` across the inner product yields

$$`\langle \Omega,\, A_i^\dagger e^{-(s_i + s_j)K} A_j \Omega \rangle = \langle e^{-s_i K}(A_i \Omega),\, e^{-s_j K}(A_j \Omega) \rangle`

(`euclidMoment_adjoint_eq_inner`). Summing over $`i` and $`j` by sesquilinearity
collapses the double sum into the single inner product
$`\langle \xi_f, \xi_f \rangle = \|\xi_f\|^2` of the *reflected vector*
$`\xi_f = \sum_i e^{-s_i K}(A_i \Omega)` (`reflectedForm_eq_inner`,
`reflectedForm_re_nonneg`). No degree restriction and no Wick expansion appear:
positivity comes from factoring the double sum, not from analyzing individual
moments. For two insertions $`(s, A)` and $`(t, B)`, the four-term reflected
form equals $`\|e^{-sK}(A\Omega) + e^{-tK}(B\Omega)\|^2`
(`twoPoint_reflected_eq_normSq`, `twoPoint_reflected_re_nonneg`).

```
#check @BookProof.OSReconstruction.euclidEvol_isSelfAdjoint
#check @BookProof.OSReconstruction.euclidMoment_adjoint_eq_inner
#check @BookProof.OSReconstruction.reflectedForm_eq_inner
#check @BookProof.OSReconstruction.reflectedForm_re_nonneg
#check @BookProof.OSReconstruction.twoPoint_reflected_eq_normSq
#check @BookProof.OSReconstruction.twoPoint_reflected_re_nonneg
```

# The Interacting Half-Space Inequality

The reflected form above is an inner-product identity on a Hilbert space. The
measure-theoretic half-space counterpart lives in
`BookProof/OSReconstruction/HalfSpaceCovariantReflectionPositivity.lean` and
`BookProof/OSReconstruction/HalfSpaceInteractingReflectionPositivity.lean`. For
the covariant free state `covState ν` — a pair of fields on the two half-spaces
sharing a random boundary shift — and a bounded measurable observable $`F` of
one half, `covState_reflectionPositive` proves

$$`0 \le \int F(z_2)\,F(z_1)\, d(\mathrm{covState}\,\nu)(z_1, z_2).`

Reversing the coordinates $`(z_1, z_2) \mapsto (z_2, z_1)` implements time
reflection across the boundary plane.

*Dyson–Lieb–Simon factorized interactions.* Adding an interaction turns the
inequality into a question about a non-Gaussian measure. There is one clean
class of interactions that inherits reflection positivity without perturbation
series or small-coupling hypotheses: weights that *factorize* across the
reflection plane, corresponding to $`e^{-V}` with $`V = V_+ + \theta V_+`:

$$`\rho(z_1, z_2) = g(z_1)\,g(z_2), \qquad g \ge 0.`

With `intState ν g := (covState ν).withDensity (intWeight g)`, each factor of
$`g` joins the observable on its own half-space:

$$`\int F(z_2) F(z_1)\, \rho(z_1, z_2)\, d\mu_0 = \int (F g)(z_2)\, (F g)(z_1)\, d\mu_0 \ge 0,`

reducing the interacting inequality (`intState_reflectionPositive`, normalized in
`intState_expectation_re_nonneg`) directly to the free one applied to $`F g`.
Similarly, a convergent series of factorized weights
$`\rho(z) = \sum_i g_i(z_1) g_i(z_2)` (`intStateSum`) is reflection positive
term by term (`intStateSum_reflectionPositive`), covering unbounded densities
built as sums of bounded factorized pieces.

*Removing boundedness via marginal lifts and Hölder.* The boundedness
assumptions on $`F` and $`g` enter the proof only to guarantee integrability of
the triple product. When integrability of the OS form is stated directly,
`covState_reflectionPositive_of_integrable` and
`intState_reflectionPositive_of_integrable` hold for arbitrary measurable $`F`
and $`g \ge 0`. Better still, that integrability hypothesis can be *discharged*
rather than assumed: the two halves of `covState ν` are independent shifted
copies of the same Gaussian $`\gamma`, and the two coordinate projections
`measurePreserving_covMarginal_left` and `measurePreserving_covMarginal_right`
push $`\nu \otimes (\gamma \otimes \gamma)` onto $`\nu \otimes \gamma`. Lifting
$`L^2(\nu \otimes \gamma)` membership along both projections and multiplying by
Hölder yields `covState_reflectionPositive_of_memLp` for any $`H` with
$`H(\cdot + \cdot) \in L^2(\nu \otimes \gamma)`. Note that a naive truncation
argument would be circular here, since dominated convergence requires an
integrable majorant of $`(S_t H)^2` — the very finiteness being proved — whereas
the marginal-lift route avoids any circle.

Through this mechanism, `intState_reflectionPositive_of_memLp` derives
finiteness from $`g F \in L^2(\nu \otimes \gamma)`. For bounded factorized
weights, `memLp_shift_mul_of_bound` yields that condition from $`F \in L^2`
alone (`intState_reflectionPositive_of_memLp_of_bounded`). For *unbounded*
weights such as polynomial-exponential factors $`g = e^{-V_+}` (which lie in
every finite $`L^p` against a Gaussian), `memLp_shift_mul_of_memLp` applies
$`(4, 4, 2)` Hölder to deduce reflection positivity whenever both $`F` and $`g`
lie in $`L^4(\nu \otimes \gamma)` (`intState_reflectionPositive_of_memLp_unbounded`).

```
#check @BookProof.OSReconstruction.covState_reflectionPositive
#check @BookProof.OSReconstruction.intWeight
#check @BookProof.OSReconstruction.intState
#check @BookProof.OSReconstruction.intState_univ
#check @BookProof.OSReconstruction.intState_reflectionPositive
#check @BookProof.OSReconstruction.intState_expectation_re_nonneg
#check @BookProof.OSReconstruction.intStateSum
#check @BookProof.OSReconstruction.intStateSum_univ
#check @BookProof.OSReconstruction.intStateSum_reflectionPositive
#check @BookProof.OSReconstruction.covState_reflectionPositive_of_integrable
#check @BookProof.OSReconstruction.intState_reflectionPositive_of_integrable
#check @BookProof.OSReconstruction.measurePreserving_covMarginal_left
#check @BookProof.OSReconstruction.measurePreserving_covMarginal_right
#check @BookProof.OSReconstruction.covState_reflectionPositive_of_memLp
#check @BookProof.OSReconstruction.intState_reflectionPositive_of_memLp
#check @BookProof.OSReconstruction.memLp_shift_mul_of_bound
#check @BookProof.OSReconstruction.intState_reflectionPositive_of_memLp_of_bounded
#check @BookProof.OSReconstruction.memLp_shift_mul_of_memLp
#check @BookProof.OSReconstruction.intState_reflectionPositive_of_memLp_unbounded
```

*Why reflection invariance alone is false.* A general reflection-invariant
positive density does *not* preserve reflection positivity — and this failure is
a theorem rather than an open gap. For any probability measure $`\mu_0`, any
measurable $`h` with $`|h| \le 1`, $`\int h = 0`, and $`\int h^2 = 1` (for
example, $`\pm 1` with uniform weights $`1/2`), and any $`0 < \varepsilon < 1`,
the weight

$$`W(z_1, z_2) = 1 - \varepsilon\, h(z_1)\, h(z_2)`

is strictly positive (`generalWeight_pos`) and reflection invariant
(`generalWeight_swap`), yet its OS form evaluated on $`h` equals $`-\varepsilon < 0`
(`generalWeight_osForm`, `not_reflectionPositive_of_generalWeight`). Replacing
$`-\varepsilon` by $`+\varepsilon` flips the sign to $`+\varepsilon`, showing
that positivity is carried by the sign of the cross-slice kernel rather than by
symmetry under reflection.

```
#check @BookProof.OSReconstruction.generalWeight_pos
#check @BookProof.OSReconstruction.generalWeight_swap
#check @BookProof.OSReconstruction.generalWeight_osForm
#check @BookProof.OSReconstruction.not_reflectionPositive_of_generalWeight
```

# Sandwiching the Free Regulator Against the Mehler Slices

In the finite-cutoff Gaussian control (`BookProof/OSReconstruction/EuclideanMehlerCalibration.lean`),
passing to slice coordinates $`x_0 = (y_+ - y_-)/\sqrt{2}` and
$`x_1 = (y_+ + y_-)/\sqrt{2}` produces a $`2 \times 2` two-slice covariance matrix

$$`C = \begin{pmatrix} A & B \\ B & A \end{pmatrix}, \qquad A = \frac{v_+ + v_-}{2}, \qquad B = \frac{v_+ - v_-}{2},`

where $`v_+ = 1/(\lambda + 1)` and $`v_- = 1/(\lambda + 3)` are the Mehler
variances (`sliceDiagonal` and `sliceCross`). The diagonal $`A` is the slice
variance, and the off-diagonal cross term satisfies $`0 < B < A`
(`sliceCross_pos`, `sliceCross_lt_sliceDiagonal`).

In the free one-mode regulator with generator `scalarK m` and reference vector
$`\Omega = \sqrt{A}`, the separated-time two-point function at separation $`h`
is $`A e^{-hm}` (`euclidMoment_scalarK_sqrt`). Choosing the mass $`m \ge 0` by
$`e^{-m} = B/A \in (0, 1)` matches the zero-separation moment to $`A` and the
unit-separation moment to $`B` (`free_regulator_reproduces_slice_covariance`),
with reflection positivity inherited directly (`free_regulator_twoPoint_reflected_re_nonneg`).
This bridges the two-slice Gaussian covariance and the transfer-semigroup
moment hierarchy at one mode and unit separation.

```
#check @BookProof.OSReconstruction.sliceDiagonal
#check @BookProof.OSReconstruction.sliceCross
#check @BookProof.OSReconstruction.sliceCross_pos
#check @BookProof.OSReconstruction.sliceCross_lt_sliceDiagonal
#check @BookProof.OSReconstruction.euclidMoment_scalarK_sqrt
#check @BookProof.OSReconstruction.free_regulator_reproduces_slice_covariance
#check @BookProof.OSReconstruction.free_regulator_twoPoint_reflected_re_nonneg
```

# The Reflected Form and the Reconstructed Hilbert Space

## Positive Semidefiniteness and the Quotient Pre-Hilbert Space

Pairing two finite insertion families $`f = \{(s_i, A_i)\}_{i \in \iota}` and
$`g = \{(t_j, B_j)\}_{j \in \kappa}` defines a sesquilinear form

$$`\mathrm{reflectedPair}(K, \Omega, f, g) = \sum_{i \in \iota} \sum_{j \in \kappa} \langle \Omega,\, A_i^\dagger e^{-(s_i + t_j)K} B_j \Omega \rangle = \langle \xi_f, \xi_g \rangle`

(`reflectedPair`, `reflectedPair_eq_inner`, `reflectedPair_conj_swap`). Its
diagonal equals `reflectedForm K Ω f` (`reflectedPair_self`), whose real part
is $`\|\xi_f\|^2` (`reflectedForm_re_eq_normSq`). Consequently, the null space of
the reflected form coincides exactly with the kernel of the map
$`f \mapsto \xi_f` (`reflectedForm_eq_zero_iff`), null families pair to zero
with every family (`reflectedPair_eq_zero_of_null`), and the pairing obeys
Cauchy–Schwarz (`reflectedPair_cauchy_schwarz`) — yielding the standard
Osterwalder–Schrader two-point inequality (`twoPoint_cauchy_schwarz`):

$$`\big|\langle A^\dagger e^{-(s+t)K} B \rangle\big|^2 \le \operatorname{Re}\langle A^\dagger e^{-2sK} A \rangle \cdot \operatorname{Re}\langle B^\dagger e^{-2tK} B \rangle.`

Separating the fixed insertion times $`s : \iota \to \mathbb{R}` from the
operator family $`A : \iota \to \mathcal{L}(\mathcal{H})` turns
$`A \mapsto \mathrm{familyVector}\,K\,\Omega\,s\,A` into a complex-linear map
`familyVectorLM` into $`\mathcal{H}`, compatible with `reflectedPair`
(`familyPair_eq_reflectedPair`). Together, `reflected_reconstruction` bundles
the inner-product axioms on the quotient of positive-time families modulo null
families, realized isometrically inside $`\mathcal{H}`.

```
#check @BookProof.OSReconstruction.reflectedPair
#check @BookProof.OSReconstruction.reflectedPair_self
#check @BookProof.OSReconstruction.reflectedPair_eq_inner
#check @BookProof.OSReconstruction.reflectedPair_conj_swap
#check @BookProof.OSReconstruction.reflectedForm_re_eq_normSq
#check @BookProof.OSReconstruction.reflectedForm_eq_zero_iff
#check @BookProof.OSReconstruction.reflectedPair_eq_zero_of_null
#check @BookProof.OSReconstruction.reflectedPair_cauchy_schwarz
#check @BookProof.OSReconstruction.twoPoint_cauchy_schwarz
#check @BookProof.OSReconstruction.familyVector
#check @BookProof.OSReconstruction.familyVectorLM
#check @BookProof.OSReconstruction.familyPair
#check @BookProof.OSReconstruction.familyPair_eq_reflectedPair
#check @BookProof.OSReconstruction.familyForm_eq_normSq
#check @BookProof.OSReconstruction.familyForm_eq_zero_iff
#check @BookProof.OSReconstruction.familyPair_cauchy_schwarz
#check @BookProof.OSReconstruction.reflected_reconstruction
```

## Hilbert-Space Completion and Operator Algebra Closure

The realized vectors `reconstructionVectors K Ω` already form a complex
subspace `reconPreHilbert K Ω` inside $`\mathcal{H}`, and taking its topological
closure produces the reconstructed Hilbert space `reconSpace K Ω`! It is closed
(`reconSpace_isClosed`), complete (`reconSpace_complete`), contains every
realized family vector (`familyVector_mem_reconSpace`), and is the smallest
closed subspace doing so (`reconSpace_minimal`), hence canonical.

Furthermore, the positive-time insertion algebra closes directly on these
objects: `familyProduct` forms the disjoint-union insertion family on
$`\iota \oplus \kappa` whose reflected vector is the sum
$`\xi_A + \xi_B` (`familyVector_sum`), whose reflected form is
$`\|\xi_A + \xi_B\|^2 \ge 0` (`familyForm_familyProduct`), and whose norm
satisfies the continuity bound $`\|\xi_{A \oplus B}\| \le \|\xi_A\| + \|\xi_B\|`
(`norm_familyVector_le_add`), allowing the product to descend cleanly to the
completion.

```
#check @BookProof.OSReconstruction.familyProduct
#check @BookProof.OSReconstruction.familyVector_sum
#check @BookProof.OSReconstruction.familyForm_familyProduct
#check @BookProof.OSReconstruction.norm_familyVector_le_add
#check @BookProof.OSReconstruction.reconPreHilbert
#check @BookProof.OSReconstruction.reconSpace
#check @BookProof.OSReconstruction.reconSpace_isClosed
#check @BookProof.OSReconstruction.reconSpace_complete
#check @BookProof.OSReconstruction.familyVector_mem_reconSpace
#check @BookProof.OSReconstruction.reconSpace_minimal
```

## Pointwise Products vs. Joint Insertions

The joint-insertion product `familyProduct` must not be confused with the
*pointwise* product of two $`L^2` functions. On $`L^2(\mu)`, multiplying an
$`L^2` function by an *essentially bounded* observable $`b \in L^\infty(\mu)`
stays in $`L^2(\mu)` by $`(2, \infty)` Hölder (`memLp_mul_of_memLp_top`).
Without essential boundedness, closure under pointwise products is false: on
$`(0, 1)` with Lebesgue measure, $`f(x) = x^{-1/3}` is square integrable (since
$`-2/3 > -1`), while its pointwise square $`f(x)^2 = x^{-2/3}` has square
$`x^{-4/3}` with exponent $`-4/3 < -1` and fails to be in $`L^2`
(`l2_not_closed_under_pointwise_mul`). Thus the $`L^2` closure is a module over
essentially bounded observables rather than an algebra under pointwise
multiplication.

```
#check @BookProof.OSReconstruction.memLp_mul_of_memLp_top
#check @BookProof.OSReconstruction.l2_not_closed_under_pointwise_mul
```

# Coarse Graining a Reference Gaussian

## One Block Step: Conditional Second Moment vs. Naive Squared Mean

In `BookProof/OSReconstruction/GaussianBlockCoarseDensity.lean`, the reference
law is the product of independent standard Gaussians: the first coordinate $`x`
represents an interior block variable, and $`y` represents the exterior field.
Coarse-graining integrates out $`x` at fixed $`y`:

$$`(\mathrm{blockIntegral}\, f)(y) = \int x \mapsto f(x, y)\, d\gamma(x).`

This satisfies the tower identity (`integral_blockIntegral`) and the pairing
characterization of conditional expectation on cylinder test functions
(`blockIntegral_mul_exterior`).

For the linear cylinder observable $`\Psi_c(x, y) = x + c y` (`blockField c`),
the conditional mean is $`E[\Psi_c \mid y] = c y` (`blockIntegral_blockField`),
whose naive square is $`c^2 y^2` (`naiveDensity c y`). By contrast, the true
coarse density — the conditional second moment $`E[|\Psi_c|^2 \mid y]` — is
$`1 + c^2 y^2` (`blockIntegral_blockField_sq`,
`coarseDensity_eq_naiveDensity_add`). At $`y = 0`, the naive density vanishes
while the coarse density equals $`1` (`coarseDensity_ne_naiveDensity`), and
their total integrals differ by the exact block conditional variance $`1`
(`variance_decomposition`), proving that the two prescriptions cannot be
reconciled by normalization.

```
#check @BookProof.OSReconstruction.blockIntegral
#check @BookProof.OSReconstruction.integral_blockIntegral
#check @BookProof.OSReconstruction.blockIntegral_mul_exterior
#check @BookProof.OSReconstruction.blockIntegral_blockField
#check @BookProof.OSReconstruction.blockIntegral_blockField_sq
#check @BookProof.OSReconstruction.coarseDensity_eq_naiveDensity_add
#check @BookProof.OSReconstruction.coarseDensity_ne_naiveDensity
#check @BookProof.OSReconstruction.variance_decomposition
```

## Two Block Steps, Activity Contraction, and the Large-Field Complement

Applying `blockIntegral` twice integrates out a block variable $`x` and a shell
variable $`z` over the three-coordinate law `blockChainLaw`
(`blockChainDensity`, `integral_blockChainDensity`). For the three-coordinate
field $`\Psi_{c,d}(x, z, y) = x + c z + d y`, the running conditional mean after
two steps is $`d y` (`blockChainDensity_blockChainField`), independent of the
interior coupling $`c`, while the conditional second moment is
$`1 + c^2 + d^2 y^2` (`blockChainDensity_blockChainField_sq`). The accumulated
covariance is therefore $`1 + c^2` (`blockChainCovariance_eq`), independent of
both $`y` and $`d`, and bounded by $`2` in the small-field regime $`|c| \le 1`
(`blockChainCovariance_small_field`).

Moreover, partial integration cannot increase the $`L^1` norm
(`integral_abs_partialIntegral_le`), so both one-step and two-step coarse
graining contract the explicit $`L^1` activity norms
(`integral_abs_blockIntegral_le`, `integral_abs_blockChainDensity_le`).
Integrating over $`y` shows that the total coarse density exceeds the total
naive density by $`1 + c^2` (`integral_blockChainDensity_eq_integral_naive_add`).
At zero background ($`y = 0`), the error is $`1 + c^2` — largest precisely
where the background is small. In the complementary large-field regime, the
covariance degrades only quadratically (`blockChainCovariance_le_coupling_sq`)
and becomes at most a fraction $`\varepsilon` of the coarse density whenever
$`|dy| \ge \sqrt{2/\varepsilon}` (`blockChainCovariance_le_mul_density`).

```
#check @BookProof.OSReconstruction.blockChainDensity
#check @BookProof.OSReconstruction.integral_blockChainDensity
#check @BookProof.OSReconstruction.blockChainDensity_blockChainField
#check @BookProof.OSReconstruction.blockChainDensity_blockChainField_sq
#check @BookProof.OSReconstruction.blockChainCovariance_eq
#check @BookProof.OSReconstruction.blockChainCovariance_small_field
#check @BookProof.OSReconstruction.integral_abs_partialIntegral_le
#check @BookProof.OSReconstruction.integral_abs_blockIntegral_le
#check @BookProof.OSReconstruction.integral_abs_blockChainDensity_le
#check @BookProof.OSReconstruction.integral_blockChainDensity_eq_integral_naive_add
#check @BookProof.OSReconstruction.blockChainCovariance_le_coupling_sq
#check @BookProof.OSReconstruction.blockChainCovariance_le_mul_density
```

# Arbitrarily Many Scales

`BookProof/OSReconstruction/GaussianChainScales.lean` promotes the two-step
reference chain to an arbitrary number of scales $`n \in \mathbb{N}`.

## Scale-Indexed Variance and Fixed-Point Convergence

Let `shellLaw n` be the product standard Gaussian $`\gamma^{\otimes n}` on
$`\mathrm{Fin}\,n \to \mathbb{R}`, let `shellDensity n f y` be the $`n`-fold
partial integral at fixed exterior coordinate $`y`, and define the scale-indexed
field recursively by

$$`\Psi_0(y) = d\,y, \qquad \Psi_{n+1}(z, g) = z + c\,\Psi_n(g),`

so that the exterior background runs geometrically as $`c^n d` (`streamField`).
An induction on $`n` evaluates the quadratic invariant
`shellDensity_quadratic`: the running mean is $`c^n d y`, the running second
moment is $`K_n + (c^n d y)^2`, and the accumulated covariance $`K_n`
(`shellDensity_streamField_covariance`) satisfies

$$`K_0 = 0, \qquad K_{n+1} = 1 + c^2 K_n, \qquad K_n = \sum_{j=0}^{n-1} c^{2j}`

(`streamCovariance_succ`, `streamCovariance_closed_form`). Whenever the
per-scale weight contracts ($`c^2 < 1`), $`K_n` remains uniformly bounded below
$`(1 - c^2)^{-1}` (`streamCovariance_le_inv`) and converges geometrically to the
fixed point $`(1 - c^2)^{-1}` from below (`tendsto_streamCovariance`), while the
total second moment $`K_n + c^{2n} d^2` converges to the same limit
(`tendsto_integral_shellDensity_streamField_sq`).

```
#check @BookProof.OSReconstruction.shellLaw
#check @BookProof.OSReconstruction.shellDensity
#check @BookProof.OSReconstruction.streamField
#check @BookProof.OSReconstruction.shellDensity_quadratic
#check @BookProof.OSReconstruction.shellDensity_streamField_covariance
#check @BookProof.OSReconstruction.streamCovariance_succ
#check @BookProof.OSReconstruction.streamCovariance_closed_form
#check @BookProof.OSReconstruction.streamCovariance_le_inv
#check @BookProof.OSReconstruction.tendsto_streamCovariance
#check @BookProof.OSReconstruction.tendsto_integral_shellDensity_streamField_sq
```

## Tower Identity and Uniform Tail Tightness

Pinning the exterior value as the last coordinate via `Fin.snoc` identifies
`shellDensity n f y` with the single product integral over `shellLaw n`
(`shellDensity_eq_integral_snoc`), and splitting at the first coordinate yields
the $`n`-scale tower identity for bounded measurable observables
(`integral_shellDensity_eq`). Composing one-step Chebyshev with the variance
recursion bounds the large-field density at scale $`n`:

$$`\mathrm{shellDensity}_n\,\mathbf{1}_{\{M \le |a(\Psi_n - c^n d y) + b|\}}(y) \le \frac{a^2 K_n + b^2}{M^2}`

(`shellDensity_affine_field_le`, `shellTail_le`). Defining the renormalized
observable $`\Psi_n - c^n d\,p_{\mathrm{last}}` by subtracting the damped
exterior background, the tower identity lifts these density bounds to honest
probabilities under `shellLaw (n + 1)`. Under $`c^2 < 1`, a single threshold
$`M` controls the tail uniformly across every scale $`n` (`shellTailLaw_le_inv`,
`exists_shellTailLaw_le`, and the affine version `shellAffineTailLaw_le_inv`,
`exists_shellAffineTailLaw_le`), establishing uniform tightness for the
sequence of laws.

```
#check @BookProof.OSReconstruction.shellDensity_eq_integral_snoc
#check @BookProof.OSReconstruction.integral_shellDensity_eq
#check @BookProof.OSReconstruction.shellDensity_affine_field_le
#check @BookProof.OSReconstruction.shellTail_le
#check @BookProof.OSReconstruction.shellTailLaw_le_inv
#check @BookProof.OSReconstruction.exists_shellTailLaw_le
#check @BookProof.OSReconstruction.shellAffineTailLaw_le_inv
#check @BookProof.OSReconstruction.exists_shellAffineTailLaw_le
```

## Second-Moment Calculus and Cross-Scale Covariance

Applying the bounded tower to truncated squares $`\min(\psi, N)` and passing to
monotone convergence establishes $`L^2` integrability and exact totals for every
affine function of $`\Psi_n` (`integrable_sq_affine`, `integral_shellLaw_sq`,
`integral_shellLaw_centered_sq`), giving the scale-uniform variance bound
$`\operatorname{Var}(\Psi_n) \le (1 - c^2)^{-1} + d^2` (`variance_shellLaw_le`).
Evaluating the pairing with the exterior coordinate reveals that subtracting
$`c^n d\,p_{\mathrm{last}}` is an exact decorrelation:
$`E[\Psi_n\, p_{\mathrm{last}}] = c^n d`, so the renormalized field has zero
correlation with $`p_{\mathrm{last}}` and exact variance $`K_n`
(`integral_shellLaw_streamField_mul_last`,
`integral_shellLaw_renormField_mul_last`, `integral_shellLaw_renormField_sq`,
`variance_renormField_le`).

Expanding $`\Psi_n = \sum_j \mathrm{streamCoeff}_j\, p_j` turns all pairwise
correlations into inner products of coefficient vectors
(`integral_shellLaw_coord_mul_coord`, `streamField_eq_sum_coeff`,
`integral_shellLaw_streamField_mul_linear`). Across two different numbers of
scales $`m < n`, lifting the smaller coefficient vector along the inclusion
yields the cross-scale covariance

$$`E[\Psi_n \Psi_m] = K_m + c^{2m} d`

(`integral_shellLaw_streamField_mul_smaller`). Notice the exponent: the smaller
field's exterior coordinate has weight $`c^m d`, whereas in the larger space that
same coordinate is interior with weight $`c^m`, so cross-scale covariance
depends on the joint trajectory rather than either scale alone.

```
#check @BookProof.OSReconstruction.integrable_sq_affine
#check @BookProof.OSReconstruction.integral_shellLaw_sq
#check @BookProof.OSReconstruction.integral_shellLaw_centered_sq
#check @BookProof.OSReconstruction.variance_shellLaw_le
#check @BookProof.OSReconstruction.integral_shellLaw_streamField_mul_last
#check @BookProof.OSReconstruction.integral_shellLaw_renormField_mul_last
#check @BookProof.OSReconstruction.integral_shellLaw_renormField_sq
#check @BookProof.OSReconstruction.variance_renormField_le
#check @BookProof.OSReconstruction.integral_shellLaw_coord_mul_coord
#check @BookProof.OSReconstruction.streamField_eq_sum_coeff
#check @BookProof.OSReconstruction.integral_shellLaw_streamField_mul_linear
#check @BookProof.OSReconstruction.integral_shellLaw_streamField_mul_smaller
```

## Higher Moments, Wick Pairings, and Vanishing Cumulants

Because `shellLaw m` is the product standard Gaussian (`productGauss (Fin m)` in
`BookProof/OSReconstruction/GaussianMoments.lean`), every monomial expectation
factorizes into one-dimensional Gaussian moments (`integral_shellLaw_prod_coord_pow`).
At arbitrary arity $`M`, this yields Isserlis' theorem as a sum over perfect
matchings (`integral_shellLaw_prod_coord_eq_wickSum`): odd-length products
vanish (`integral_shellLaw_prod_coord_odd`, including three- and five-point
functions `integral_shellLaw_coord_three`, `integral_shellLaw_coord_five`),
while even-length products sum over pairings (`integral_shellLaw_prod_coord_even`,
explicitly evaluated at four and six sites in `integral_shellLaw_coord_four`
and `integral_shellLaw_coord_six` with $`3` and $`15` pairings respectively).

Passing to connected correlations, `BookProof/OSReconstruction/GaussianChainScales.lean`
first computes the explicit Möbius partition sums at orders four, five, and
six (`connectedFourShell_eq_zero`, `connectedFour_coord_eq_zero`,
`connectedFiveShell_eq_zero`, `connectedSixShell_eq_zero`). At order four, the
single-block terms drop out and the three pairings cancel
$`(\delta\delta + \delta\delta + \delta\delta) - 3\delta\delta = 0`; at order
five, every partition contains an odd block whose moment vanishes; at order
six, all $`203` partitions reduce to the whole set, fifteen $`4 + 2` splits, and
fifteen $`2 + 2 + 2` splits, canceling matching by matching via
$`1 - 3 + 2 = 0`.

Rather than stopping at fixed arities, `BookProof/OSReconstruction/GaussianMoments.lean`
defines the general partition-lattice cumulant `cumulant` on `Finset (Fin M)`
by splitting off the block of the least element (`moment_eq_sum_cumulant`) and
proves `cumulant_eq_zero_of_wick`: *any* moment functional satisfying
$`\mathrm{face}(\emptyset) = 1`, vanishing odd moments, and the Wick recursion
has vanishing cumulants for every subset of cardinality $`\ge 3`. Applied to
`shellMoment` (`shellMoment_eq_wickSum`), this proves that *every* cumulant of
order three or higher vanishes (`cumulant_shellMoment_eq_zero`, illustrated at
order seven by `cumulant_seven_eq_zero`).

```
#check @BookProof.OSReconstruction.integral_shellLaw_prod_coord_pow
#check @BookProof.OSReconstruction.integral_shellLaw_coord_three
#check @BookProof.OSReconstruction.integral_shellLaw_coord_four
#check @BookProof.OSReconstruction.integral_shellLaw_prod_coord_eq_wickSum
#check @BookProof.OSReconstruction.integral_shellLaw_prod_coord_odd
#check @BookProof.OSReconstruction.integral_shellLaw_prod_coord_even
#check @BookProof.OSReconstruction.integral_shellLaw_coord_five
#check @BookProof.OSReconstruction.integral_shellLaw_coord_six
#check @BookProof.OSReconstruction.connectedFourShell_eq_zero
#check @BookProof.OSReconstruction.connectedFour_coord_eq_zero
#check @BookProof.OSReconstruction.connectedFiveShell_eq_zero
#check @BookProof.OSReconstruction.connectedSixShell_eq_zero
#check @BookProof.OSReconstruction.cumulant
#check @BookProof.OSReconstruction.moment_eq_sum_cumulant
#check @BookProof.OSReconstruction.cumulant_eq_zero_of_wick
#check @BookProof.OSReconstruction.shellMoment_eq_wickSum
#check @BookProof.OSReconstruction.cumulant_shellMoment_eq_zero
#check @BookProof.OSReconstruction.cumulant_seven_eq_zero
```

## Scope and Qualifications of the Reference Chain

Three qualifications keep this multiscale Gaussian chain honest:

1. *Product flow, not dynamical renormalisation.* Every coordinate in
   `shellLaw n` is a fresh independent Gaussian; the weight $`c` is a fixed
   parameter rather than a dynamically generated coupling with counterterms or
   an effective action.
2. *Bounded tower vs. $`L^2` totals.* The tower identity
   `integral_shellDensity_eq` is proved for measurable *bounded* observables;
   second moments of `streamField` are obtained via monotone convergence on
   truncated squares rather than an $`L^1` conditional-expectation theory.
3. *No converse to Isserlis' theorem.* Computing all moments and proving
   vanishing higher cumulants are properties of the reference Gaussian law, not
   a proof that a limiting interacting law is Gaussian.

# Slicing Euclidean Evolution and the Mehler Path Measure

To pass from operator semigroups $`e^{-T(h_0 + V)}` to sliced path integrals,
the verification splits into four proved layers across `BookProof/OSReconstruction/`
and `BookProof/ReflectionPositivity/`.

## Trotter and Chernoff Product Formulas

In an arbitrary real Banach algebra (with no commutativity, finite-dimension, or
self-adjointness assumptions), `BookProof/OSReconstruction/ChapterTrotterProduct.lean`
proves the Lie–Trotter formula (`trotter_product_tendsto`,
`trotter_heat_tendsto`, and the exact commuting case `trotter_product_of_commute`)
together with the explicit quantitative rate (`trotter_product_norm_le`):

$$`\big\|(e^{(T/N)a} e^{(T/N)b})^N - e^{T(a+b)}\big\| \le \frac{C(a, b, T)\, T^2}{N}.`

For potentially unbounded contraction semigroups $`S(t)` on a real Banach space
approximated to second order by a contraction family $`E(t)` with
$`\|S(t)x - E(t)x\| \le C t^2 \|x\|`, `BookProof/OSReconstruction/ChapterTrotterStrong.lean`
proves Chernoff's strong product formula `(E(T/N))^N x \to S(T) x`
(`trotter_strong_of_contraction`).

```
#check @BookProof.TrotterProduct.trotter_product_tendsto
#check @BookProof.TrotterProduct.trotter_heat_tendsto
#check @BookProof.TrotterProduct.trotter_product_of_commute
#check @BookProof.TrotterProduct.trotter_product_norm_le
#check @BookProof.TrotterStrong.trotter_strong_of_contraction
```

## Symmetric Strang Splitting and the Bounded Duhamel Estimate

Both the symmetric Strang midpoint scheme and the quantitative Duhamel one-step
estimate are now formalized for bounded generators:

 * `BookProof/OSReconstruction/ChapterStrangOperator.lean` proves the exact
   six-term non-commutative remainder identity `exp_mul_exp_sub_exp_add_eq`,
   bounds the one-step symmetric Strang defect
   $`\|e^{-(\varepsilon/2)a} e^{-\varepsilon b} e^{-(\varepsilon/2)a} - e^{-\varepsilon(a+b)}\| \le K(a, b, T)\,\varepsilon^2`
   (`strang_local_le`), and deduces strong convergence of the $`n`-fold Strang
   product (`strang_product_tendsto`) for bounded $`a, b \ge 0`. Honestly, the
   step estimate proved here is second order ($`O(\varepsilon^2)`), giving
   global $`O(1/N)` consistency rather than the sharper $`O(\varepsilon^3)`
   step / $`O(1/N^2)` global cancellation.
 * `BookProof/OSReconstruction/ChapterDuhamelEstimate.lean` proves the bounded
   Duhamel step bound (`duhamel_bounded_one_step`, `norm_expNegR_duhamel`) and
   instantiates Chernoff's formula with the non-negative semigroup `expNegR`
   (`trotter_expNeg_bounded_perturbation`) at the explicit rate
   $`K(a, b, T)\, T^2 / n` (`trotter_expNeg_bounded_perturbation_norm_le`).

```
#check @BookProof.StrangOperator.exp_mul_exp_sub_exp_add_eq
#check @BookProof.StrangOperator.strang_local_le
#check @BookProof.StrangOperator.strang_product_tendsto
#check @BookProof.DuhamelEstimate.duhamel_bounded_one_step
#check @BookProof.DuhamelEstimate.norm_expNegR_duhamel
#check @BookProof.DuhamelEstimate.trotter_expNeg_bounded_perturbation
#check @BookProof.DuhamelEstimate.trotter_expNeg_bounded_perturbation_norm_le
```

## Strang-Weighted Slice Reflection Positivity

In `BookProof/OSReconstruction/ChapterStrangWeightedSliceRP.lean`, lifting
reflection positivity to the interacting $`N`-slice measure rests on two proved
facts. First, `fkWeighted_reflectionPositive` shows that reweighting any free
Feynman–Kac measure $`\rho \otimes \nu \otimes \nu` by a factorized
nonnegative weight $`g(z, y_-) g(z, y_+)` preserves reflection positivity by
absorbing $`g` into the observable. Second, `strangWeight_even_split` and
`strangWeight_reflection_factor` prove that for every path on $`2M + 1` slices,
the symmetric Strang potential weight splits at the middle slice $`M` (each half
carrying $`\frac{\varepsilon}{2} V(q_M)`) into the exact Dyson–Lieb–Simon
product $`g(\mathrm{past}) \cdot (\theta g)(\mathrm{past})`.

```
#check @BookProof.StrangWeightedSliceRP.fkWeighted_reflectionPositive
#check @BookProof.StrangWeightedSliceRP.strangWeight_even_split
#check @BookProof.StrangWeightedSliceRP.strangWeight_reflection_factor
```

## Mehler Semigroup Convolution and the Ionescu–Tulcea Path Measure

At the kernel and measure level, three newly formalized modules close the
discrete-time Mehler path construction:

 * `BookProof/ReflectionPositivity/ChapterMehlerKernelSemigroup.lean` proves
   exact Gaussian convolution for the one-mode Mehler kernel
   (`mehlerKernel_integral_mul`) and finite-mode product kernel
   (`mehlerProductKernel_integral_mul`), and defines the finite-mode Mehler
   operator `mehlerProductOp` together with its conditional semigroup law
   (`mehlerProductOp_comp`). Its positivity and weighted inner-product
   nonnegativity live in `BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean`
   (`mehlerProductOp_nonneg_of_nonneg`, `mehlerProductOp_weighted_inner_nonneg`),
   and one-slice Feynman–Kac reflection positivity is proved in
   `BookProof/ReflectionPositivity/ChapterMehlerSliceReflectionPositivity.lean`
   (`mehlerSlice_fk_reflectionPositive`).
 * `BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean` constructs an
   actual probability measure `mehlerPathMeasure` on infinite discrete-time
   paths $`\mathbb{N} \to \mathbb{R}` via Mathlib's Ionescu–Tulcea theorem
   (`trajMeasure`), proves it starts at the Dirac mass $`x`
   (`mehlerPathMeasure_eval_zero`), satisfies the Markov property at every step
   (`mehlerPathMeasure_step`), reproduces the Mehler kernel at time $`1`
   (`mehlerPathMeasure_eval_one`), and has compatible projective finite
   marginals (`mehlerPathMeasure_history`, `mehlerPathMeasure_history_projective`).

```
#check @BookProof.MehlerKernelSemigroup.mehlerKernel_integral_mul
#check @BookProof.MehlerKernelSemigroup.mehlerProductKernel_integral_mul
#check @BookProof.MehlerKernelSemigroup.mehlerProductOp
#check @BookProof.MehlerKernelSemigroup.mehlerProductOp_comp
#check @BookProof.MehlerTransitionDensity.mehlerProductOp_nonneg_of_nonneg
#check @BookProof.MehlerTransitionDensity.mehlerProductOp_weighted_inner_nonneg
#check @BookProof.MehlerSliceReflectionPositivity.mehlerSlice_fk_reflectionPositive
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_eval_zero
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_step
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_eval_one
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_history
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_history_projective
```

# Symmetry Breaking, Clustering, Källén–Lehmann, and the Yang–Mills Loop Bridge

## Symmetric Vacua and Source Limit Orders

Two focused modules formalize the expectation-level behavior of symmetry
breaking in finite-dimensional Gaussian benchmarks:

 * `BookProof/OSReconstruction/ChapterSymmetrizedGaussianMean.lean` defines the
   symmetric mixture `symmetrizedGaussian v σ` of two Gaussians centered at
   $`\pm v`, proves $`x \mapsto -x` invariance (`symmetrizedGaussian_neg_invariant`),
   and deduces vanishing expectation (`symmetrizedGaussian_expectation`).
 * `BookProof/OSReconstruction/ChapterGaussianSourceExpectation.lean` defines
   `sourceGaussian V J v σ` with mean equal to the finite-volume magnetization
   $`v \cdot (VJ)/(1 + VJ)`: taking $`V \to \infty` at fixed $`J > 0` yields
   $`v` (`sourceGaussian_tendsto_volume`), whereas taking $`J \downarrow 0` at
   fixed $`V` yields $`0` (`sourceGaussian_tendsto_source`), proving
   non-commutativity of the two limit orders at the level of Gaussian
   expectations (`sourceGaussian_limit_order_noncommute`).

```
#check @BookProof.SymmetrizedGaussianMean.symmetrizedGaussian
#check @BookProof.SymmetrizedGaussianMean.symmetrizedGaussian_neg_invariant
#check @BookProof.SymmetrizedGaussianMean.symmetrizedGaussian_expectation
#check @BookProof.GaussianSourceExpectation.sourceGaussian
#check @BookProof.GaussianSourceExpectation.sourceGaussian_tendsto_volume
#check @BookProof.GaussianSourceExpectation.sourceGaussian_tendsto_source
#check @BookProof.GaussianSourceExpectation.sourceGaussian_limit_order_noncommute
```

## Euclidean Clustering and the Källén–Lehmann Representation

`BookProof/OSReconstruction/Clustering.lean` formalizes the equivalence
machinery linking Euclidean exponential decay, $`O(4)` rotation invariance, the
spectral mass gap, and Källén–Lehmann Laplace representations:

 * Assuming exponential clustering at rate $`m > 0`, the transfer operator
   contracts off the vacuum (`osNorm_evol_le_of_clustering`), temporal decay
   implies spatial decay at the same rate by $`O(4)` invariance
   (`spatial_decay_of_temporal`), and the effective generator form has bottom
   $`\ge m(1 - \varepsilon)` (`genForm_gap_of_clustering`).
 * Conversely, for any finite Borel spectral measure $`\rho`, its Laplace
   transform decays at rate $`m` whenever $`\rho` vanishes below $`m`
   (`laplace_le_of_massGap`), and exponential decay at rate $`m` forces $`\rho`
   to vanish on $`[0, m)` (`measure_Iio_eq_zero_of_laplace_decay`); atomic
   Källén–Lehmann representations reproduce `SchwingerClustering`
   (`schwingerClustering_of_kl`).
 * `BookProof/OSReconstruction/KallenLehmannModel.lean` attaches this Laplace
   representation to the physical two-point function $`\langle z, P(\tau) z \rangle`
   whenever a multiplication model is supplied (`kl_twoPoint_multiplicationModel`,
   `kl_physEvol`, `physEvol_twoPoint_nonneg`).

```
#check @BookProof.OSReconstruction.osNorm_evol_le_of_clustering
#check @BookProof.OSReconstruction.spatial_decay_of_temporal
#check @BookProof.OSReconstruction.genForm_gap_of_clustering
#check @BookProof.OSReconstruction.laplace_le_of_massGap
#check @BookProof.OSReconstruction.measure_Iio_eq_zero_of_laplace_decay
#check @BookProof.OSReconstruction.schwingerClustering_of_kl
#check @BookProof.OSReconstruction.kl_twoPoint_multiplicationModel
#check @BookProof.OSReconstruction.kl_physEvol
#check @BookProof.OSReconstruction.physEvol_twoPoint_nonneg
```

## Continuum Yang–Mills Loop Reflection Positivity

`BookProof/OSReconstruction/YangMillsBridge.lean` translates between
state-level reflection positivity on the observable algebra and the continuum
Yang–Mills reflection-positivity axiom on products of dyadic loops (`loopProd`):
under the reflection compatibility of loop observables, state-level OS
positivity implies `YangMills.IsReflectionPositive` for
$`A \mapsto \omega(\prod_{\gamma \in A} W_{\mathrm{obs}}(\gamma))`
(`isReflectionPositive_yangMills`), and the converse holds for single loop-product
families (`isReflectionPositiveOn_loopProd`).

```
#check @BookProof.OSReconstruction.isReflectionPositive_yangMills
#check @BookProof.OSReconstruction.isReflectionPositiveOn_loopProd
```

# Lattice Gauge Theory, 4D Euclidean Fock Space, and Multiscale Block-Averaging

Beyond `BookProof/OSReconstruction/`, three companion proved suites in
`BookProof` supply the lattice geometry, 4D Euclidean symmetry, and multiscale
contraction infrastructure for the continuum programme.

## Lattice Wilson Gauge Theory and Exact Chain Partition Functions

`BookProof/ReflectionPositivity/` builds concrete lattice reflection positivity
from the ground up:

 * `WilsonLinkLattice.lean` constructs an explicit $`L \times L \times L`
   lattice box of oriented links and plaquettes, proves that every plaquette
   belongs to the past, invariant (boundary), or future class relative to the
   reflection plane (`plaq_classification`), proves unitarity of the four-link
   holonomy (`Plaquette.holonomy_mem_unitaryGroup`), and splits the Wilson action
   across the reflection plane (`wilsonLatticeAction_split`).
 * `WilsonPartition.lean` bounds the plaquette density in $`[0, 2]`, proves
   that against a normalized group reference measure ($`\mu(\mathrm{univ}) = 1`)
   the Wilson partition function is finite and positive, and shows that the
   normalized Wilson probability measure remains reflection positive
   (`isProbabilityMeasure_wilsonProbability`, `wilsonProbability_reflectionPositive`).
 * `ChainPartition.lean` evaluates the lattice free-field partition function
   exactly in closed determinant form by Schur-complement elimination
   (`chainZ_closed_det`, `latticeGFFMass_eq_chainZ`).

```
#check @BookProof.ReflectionPositivity.plaq_classification
#check @BookProof.ReflectionPositivity.Plaquette.holonomy_mem_unitaryGroup
#check @BookProof.ReflectionPositivity.wilsonLatticeAction_split
#check @BookProof.ReflectionPositivity.isProbabilityMeasure_wilsonProbability
#check @BookProof.ReflectionPositivity.wilsonProbability_reflectionPositive
#check @BookProof.ReflectionPositivity.chainZ_closed_det
#check @BookProof.ReflectionPositivity.latticeGFFMass_eq_chainZ
```

## 4D Euclidean Hermite Basis and O(4)-Invariant Mehler Measure

`BookProof/EuclideanFock4D/` instantiates the scalar 4D Euclidean layer:

 * `CoreBasis.lean` constructs the orthonormal and total 4D Euclidean Hermite
   Hilbert basis on $`L^2(\mathbb{R}^4)` (`euclideanHermiteBasis4D`,
   `euclideanHermiteBasis4D_orthonormal`, `euclideanHermiteBasis4D_total`)
   together with the finite-rank $`\mathfrak{su}(N)` colour basis. (Because
   Mathlib lacks a general Hilbert tensor product, the Lorentz and colour
   factors are carried explicitly rather than collapsed into a single tensor
   `OrthonormalBasis`.)
 * `MehlerMeasure.lean` defines the 4D Euclidean Mehler Gaussian `mehlerMeasure4D`
   and the uniform sphere measure `sphereUniform4D`, proving exact
   $`O(4)`-invariance of both (`mehler4D_O4_invariant`,
   `sphereUniform4D_O4_invariant`).

```
#check @BookProof.EuclideanFock4D.euclideanHermiteBasis4D
#check @BookProof.EuclideanFock4D.euclideanHermiteBasis4D_orthonormal
#check @BookProof.EuclideanFock4D.euclideanHermiteBasis4D_total
#check @BookProof.EuclideanFock4D.mehlerMeasure4D
#check @BookProof.EuclideanFock4D.mehler4D_O4_invariant
#check @BookProof.EuclideanFock4D.sphereUniform4D_O4_invariant
```

## Multiscale Block-Averaging Contractions

`BookProof/BalabanRG/` models the scale tower and contraction bookkeeping of
Balaban-style block-spin renormalization:

 * `MultiscaleSpace.lean` builds the $`\ell^2` direct-sum tower `FTotal` over
   lattice sectors of dimension $`4 \cdot 2^4 = 64` and lifts scalewise
   contractions $`Q_k` to `rgOnTotal`.
 * `BlockOperator.lean` constructs the block-averaging orthogonal projection
   `blockAveragingOp` onto block-constant configurations, proving norm
   contraction (`blockAveragingOp_norm_le`) and idempotence
   (`blockAveragingOp_idempotent`).
 * `Convergence.lean` proves that whenever increments satisfy a geometric
   polymer-type bound $`\|\Psi_{N+1} - \Psi_N\| \le C r^N` with $`r < 1`, the
   sequence is Cauchy and converges in `FTotal` (`psiSeq_has_limit`,
   `balaban_rg_convergence`).

```
#check @BookProof.BalabanRG.FTotal
#check @BookProof.BalabanRG.blockAveragingOp
#check @BookProof.BalabanRG.blockAveragingOp_norm_le
#check @BookProof.BalabanRG.blockAveragingOp_idempotent
#check @BookProof.BalabanRG.psiSeq_has_limit
#check @BookProof.BalabanRG.balaban_rg_convergence
```

## The Coupled Regulator Schedule and the `M(a)` Coupling

A continuum ascent has to say how the UV spacing, the finite volume, the
occupation cutoff and the solver order move together.
`BookProof/OSReconstruction/ContinuumManifest.lean` (§6) writes that down as
`HorizonSchedule`: the free data are the dyadic RG index
$`q \ge 2`, the reference spacing $`a_0 > 0`, the volume $`L > 0`, the occupation
cutoff $`R_q`, the coordinate capacity $`D_q` and the arithmetic precision. The
spacing $`a_q = a_0 2^{-q}`, the $`2M`-tent horizon $`M_q = 4^q` and the rational
`U-SIRK` order $`m_q = \lfloor\log_2 M_q\rfloor + 3 = 2q + 3` are *derived*, so they
cannot be varied independently of $`q`:

```
spacing H      = a₀ / 2 ^ q
horizon H      = 4 ^ q
tentDim H      = 2 * horizon H
krylovOrder H  = Nat.log 2 (horizon H) + 3
toCutoff H     = ⟨spacing H, volume, hermiteRank⟩
toSolver H     = ⟨krylovOrder H, q, precision⟩
```

The Regime A coupling $`a_q^2 M_q = a_0^2`, i.e. $`M(a) = (a_0/a)^2`, is
`regimeA_coupling`; the closed form $`m_q = 2q + 3` and the sub-horizon bound
$`m_q \ll 2 M_q` are `krylovOrder_eq_two_q_add_three` and
`krylovOrder_lt_two_horizon`; the unit-norm commutator and Mehler feasibility at
$`M_q` are `horizon_commutator_unitNorm` and `schedule_mehler_feasible`. The two
`C0` negative controls survive at schedule level: a solver change never refines
the cutoff (`solver_never_refines_cutoff`), and at fixed `(a_q, L, R_q)` the
horizon is not an independent knob (`horizon_unique_of_cutoff_fixed`).

Because `M(a)` grows as $`a \to 0`, a Stage-0 horizon must sit inside every later
one. §7 of the same module builds that bridge on the zero-padded physical-sector
embedding `tentEmbedHorizon` of `ChapterGegenbauerCCR` §7: the monotone grade
Hamiltonian, the $`\pm 1` commutator and the shift-invert resolvent commute with
the embedding (`tentNumMat_mulVec_tentEmbedHorizon`,
`tentCommMat_mulVec_tentEmbedHorizon`, `tentShiftInvert_mulVec_tentEmbedHorizon`),
and the tent polynomials equal the horizon-independent `probHermiteQ` on physical
grades, so `tentPoly_bridge` / `tentNormSq_bridge` make the physical-sector
polynomial and its norm literal across horizons. Along the schedule,
`spacing_antitone`, `horizon_mono`, `schedule_tentPoly_bridge` and
`schedule_physical_commutator_near_one` record the
`M(a)` bridge and the $`O(1/\lambda)` Gegenbauer convergence, while
`tentShiftInvert_support_bound` gives the mirror contraction at any support
threshold.

```
#check @BookProof.OSReconstruction.ContinuumManifest.HorizonSchedule
#check @BookProof.OSReconstruction.ContinuumManifest.HorizonSchedule.regimeA_coupling
#check @BookProof.OSReconstruction.ContinuumManifest.HorizonSchedule.krylovOrder_eq_two_q_add_three
#check @BookProof.OSReconstruction.ContinuumManifest.HorizonSchedule.schedule_mehler_feasible
#check @BookProof.OSReconstruction.ContinuumManifest.HorizonSchedule.solver_never_refines_cutoff
#check @BookProof.OSReconstruction.ContinuumManifest.HorizonSchedule.horizon_unique_of_cutoff_fixed
#check @BookProof.OSReconstruction.ContinuumManifest.tentNumMat_mulVec_tentEmbedHorizon
#check @BookProof.OSReconstruction.ContinuumManifest.tentCommMat_mulVec_tentEmbedHorizon
#check @BookProof.OSReconstruction.ContinuumManifest.tentShiftInvert_mulVec_tentEmbedHorizon
#check @BookProof.OSReconstruction.ContinuumManifest.tentPoly_bridge
#check @BookProof.OSReconstruction.ContinuumManifest.schedule_tentPoly_bridge
```

This is data with proved consistency, not a constructed regulator family: it does
not build the inner operator $`h_\sigma` at each $`q`, does not prove the
Balaban/archive extraction runs along the schedule, and asserts no continuum
statement. Regime B's extensive-volume floor is not imposed; the coordinate
capacity is carried as data only.

## The Limit Order, the C6 Certificate and the Reference Chain

§8 of `ContinuumManifest` fixes the order of the ascent, which matters: taking
the limits in a different order changes the answer. `AscentStage` names the five
nested limits, `rank` their position, and `solver_lt_uv` … `source_lt_os` the
four strict inequalities. `strict_limit_order` joins them to the schedule's
sub-horizon bound `krylovOrder_lt_two_horizon`: at every scale the rational solver
order stays below the `2M`-tent horizon, and OS reconstruction is last. The
Stage-2 UV refinement is unbounded and coupled — `exists_horizon_gt`,
`exists_spacing_lt` and `exists_schedule_uv` find one scale with
$`A < 4^q` and $`a_0/2^q < \varepsilon`, through $`M_q = (a_0/a_q)^2`. The
volume/source non-commutation is the existing H6 `limit_order_noncommute`.

The last stage has a boundary: `phase_unique_not_forced`, `irMassGap_not_forced`
and `existence_settles_neither` are `Prop`-level witnesses that completion and OS
reconstruction decide neither phase uniqueness nor an IR gap. They are
non-implication models, not claims about the physical theory.

```
#check @BookProof.OSReconstruction.ContinuumManifest.AscentStage
#check @BookProof.OSReconstruction.ContinuumManifest.AscentStage.rank
#check @BookProof.OSReconstruction.ContinuumManifest.AscentStage.volume_lt_source
#check @BookProof.OSReconstruction.ContinuumManifest.strict_limit_order
#check @BookProof.OSReconstruction.ContinuumManifest.exists_schedule_uv
#check @BookProof.OSReconstruction.ContinuumManifest.phase_unique_not_forced
#check @BookProof.OSReconstruction.ContinuumManifest.existence_settles_neither
```

A `C6Certificate` (`BalabanRG/Convergence`) names the split as data: a scale
sequence, a physical envelope, a solver remainder, the pointwise norm bound and the
two summability fields. `summable_increments`, `has_limit` and `cauchy` turn a
certificate into a limit in any complete normed space;
`c6Certificate_of_geometric` builds one from a geometric envelope and
`balaban_rg_convergence_of_c6` is the `FTotal` Phase-2 limit.

The tent estimate of §7b is the solver half. For the interacting theory the
physical envelope *is* Balaban's polymer estimate: `polymer_bound_envelope` proves
that $`\|\Psi_{N+1} - \Psi_N\| \le C r^N` with $`r < 1` makes the envelope
summable with sum $`C/(1-r)` and the increments summable, and
`c6Certificate_of_polymer` / `balaban_rg_convergence_of_polymer` consume exactly
that estimate, leaving no separate physical summability hypothesis.

On the reference chain the physical half is closed-form (`GaussianChainScales`).
`streamCovariance_increment` adds exactly `c^(2n)` per scale,
`summable_streamCovariance_increment` sums the increments for `c^2 < 1`, and
`tsum_streamCovariance_increment` gives $`1/(1-c^2)`. This is the chain's inflow,
not the interacting theory's envelope.

```
#check @BookProof.BalabanRG.C6Certificate
#check @BookProof.BalabanRG.C6Certificate.summable_increments
#check @BookProof.BalabanRG.c6Certificate_of_polymer
#check @BookProof.BalabanRG.polymer_bound_envelope
#check @BookProof.BalabanRG.balaban_rg_convergence_of_polymer
#check @BookProof.OSReconstruction.streamCovariance_increment
#check @BookProof.OSReconstruction.summable_streamCovariance_increment
#check @BookProof.OSReconstruction.tsum_streamCovariance_increment
```

## The C7–C8 Completion Diagram

C7 asks for the limiting generator and C8 for the bridge that ties one hierarchy
together. Both are closed at their acceptance surface. `zero_not_resolventAt` is
C7's guard: the zero operator is not a resolvent on a nontrivial space, so a strong
limit $`R_\sigma \to 0` cannot be read as a generator. `c8_diagram` assembles
C8's diagram from the proved bridge lemmas — intertwining of the forward flows,
unitarity, agreement of inner products, gap transport in both directions and
transport of the generator value. The analytic existence of the bridge is the
input these items do not supply.

```
#check @BookProof.OSReconstruction.ContinuumManifest.zero_not_resolventAt
#check @BookProof.OSReconstruction.ContinuumManifest.c8_diagram
```

## The Polymer-Bounded Generator and a Concrete C8 Witness

The form level is where the polymer bound and the generator meet. `PolymerForm` is
an interaction family `V N` that is bounded and symmetric with `‖V N‖ ≤ C r^N`,
the operator-norm form of Balaban's estimate. The shifted core
`polymerOpMap P V c` is `P + V + (C r^N)`, and the shift is what makes it
positive: `‖V N‖ ≤ C r^N` dominates the interaction's negative part. So each
scale is a `PosSymOp`, the Friedrichs theorem applies without boundedness, and
`interactingGenerator_exists` gives a positive self-adjoint extension `A_N` at
every scale with `⟪A_N y, y⟫ ≥ −(C r^N)‖y‖^2` on its whole domain. The defect
tends to zero (`polymer_form_bound_tendsto_zero`), and the extension's resolvent
has C7's shape (`polymerResolventAt`). What is *not* claimed is norm-resolvent
convergence of the operators themselves: that needs the second resolvent
identity, which the corpus does not have for these unbounded operators.

`C8Diagram` turns C8's five clauses into a predicate, so a bridge can *be* an
instance of C8 rather than only a proof of some conjuncts. Two instantiations are
landed. The multiplier model (`MulModel`) carries the isometry and the multiplier
law, so `c8_diagram_mulModel` is the diagram for it, `resolventAt_mulModel` is
its C7 resolvent, and `c8_generator_mulModel` is the identification
`A = −H` on the resolvent range. The one-particle sector of the point-evaluation
state is stronger: there `U = evalHphysU` is a definition, so
`c8_closed_oneParticle` is a C8 diagram with no bridge hypothesis at all.

```
#check @BookProof.OSReconstruction.PolymerForm
#check @BookProof.OSReconstruction.polymerOp
#check @BookProof.OSReconstruction.interactingGenerator_exists
#check @BookProof.OSReconstruction.polymer_form_bound_tendsto_zero
#check @BookProof.OSReconstruction.polymerResolventAt
#check @BookProof.OSReconstruction.ContinuumManifest.C8Diagram
#check @BookProof.OSReconstruction.c8_diagram_mulModel
#check @BookProof.OSReconstruction.c8_generator_mulModel
#check @BookProof.OSReconstruction.c8_closed_oneParticle
```

## C9: What a Flow Gap Does and Does Not Buy

C9 keeps existence, vacuum uniqueness and the infrared gap apart. On the
corpus's own objects the provable direction is gap to convergence:
`flowGapOn_tendsto` turns a positive exponential gap into `Q τ y → z`, and
`flowGapOn_unique_fixed` makes every fixed point of the flow equal to `z`, so a
gap is a quantitative uniqueness statement. The converses fail, and
`c9_gap_separates_existence` says so inside the same objects: the identity
bridge satisfies the whole C8 diagram, and its flow has no positive-rate
exponential gap (`not_flowGapOn_id`). `c9_existence_separates_vacuum_uniqueness`
adds that the same flow fixes every vector, so the diagram does not select a
vacuum either. The syntactic witnesses in `ContinuumManifest`
(`phase_unique_not_forced`, `irMassGap_not_forced`) are superseded as *content*
by these statements; they remain as the boundary record.

```
#check @BookProof.OSReconstruction.flowGapOn_tendsto
#check @BookProof.OSReconstruction.flowGapOn_unique_fixed
#check @BookProof.OSReconstruction.not_flowGapOn_id
#check @BookProof.OSReconstruction.c9_gap_separates_existence
#check @BookProof.OSReconstruction.c9_existence_separates_vacuum_uniqueness
```


# What Is Verified, and What Is Open

Five honest boundaries delimit what is proved here from the open interacting
continuum limits:

1. *Free calibration vs. physical cutoff laws.* The scalar regulator's moments
   match the two-slice Mehler covariance ratio $`B/A` at one mode and unit
   separation; they do not construct an interacting field law or physical
   cutoff dynamics.
2. *Reflection positivity: Hilbert-space identity vs. factorized weights.* The
   Hilbert-space identity $`\langle \theta f, f\rangle = \|\xi_f\|^2` holds
   for any self-adjoint bounded generator $`K`. On half-space measures,
   reflection positivity holds for Dyson–Lieb–Simon factorized weights
   $`g(z_1)g(z_2)` and their convergent mixtures (even unbounded $`g, F \in L^4`),
   and fails provably for general reflection-invariant positive weights
   (`not_reflectionPositive_of_generalWeight`).
3. *Reconstructed Hilbert space vs. pointwise products.* The completion
   `reconSpace` is proved closed and complete, and the joint-insertion product
   `familyProduct` closes continuously on it; by contrast, $`L^2` is not closed
   under pointwise multiplication (`l2_not_closed_under_pointwise_mul`).
4. *Reference Gaussian and abstract RG towers vs. dynamical interacting flows.*
   The multiscale chain `GaussianChainScales` uses fresh independent Gaussians
   at every scale, `BalabanRG` takes the geometric polymer decay bound as a
   hypothesis, and `WilsonPartition` fixes the finite lattice and coupling $`\beta`.
5. *Open interacting continuum limits and the spectral-theorem boundary.* Five
   analytic bridges remain open: (a) the unbounded form-sum Duhamel estimate and
   Kato's theorem identifying the limit generator with $`h_0 \dot{+} V`; (b) the
   continuous-time $`\varepsilon = T/N \to 0` interacting Feynman–Kac limit of
   `mehlerPathMeasure`; (c) non-perturbative dynamical Balaban polymer bounds and
   thermodynamic/continuum limits; (d) proving Euclidean exponential clustering
   dynamically rather than taking it as an input; and (e) the spectral theorem
   and Borel functional calculus for the unbounded Osterwalder–Schrader transfer
   generator. In `BookProof/ChapterSpectralPvm.lean`, `spectralPvm` constructs
   the projection-valued measure of a *bounded* normal operator with a cyclic
   vector; bridging an unbounded symmetric `LinearPMap` transfer generator to a
   self-adjoint spectral measure for `KallenLehmannModel` remains open.

```
#check @BookProof.ChapterSpectralPvm.spectralPvm
```
