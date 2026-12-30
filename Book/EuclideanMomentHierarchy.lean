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
`BookProof/BalabanRG/`. Together with `tentEmbedHorizon` and `ContinuumManifest`'s CRT
precision schedule, these finite-cutoff Mehler and regulator constructions form the
Euclidean companion on the Kopperman-bridge side of
{ref "ultrafinitist-smk"}[Ultrafinitist SMK ($`\mathrm{U\text{-}SMK}_{2M}`)].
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
#check @BookProof.OSReconstruction.euclidEvolC
#check @BookProof.OSReconstruction.euclidEvolC_ofReal
#check @BookProof.OSReconstruction.analyticAt_euclidEvolC
#check @BookProof.OSReconstruction.continuous_euclidEvol
#check @BookProof.OSReconstruction.euclidWordC
#check @BookProof.OSReconstruction.euclidMomentC
#check @BookProof.OSReconstruction.toComplexWord
#check @BookProof.OSReconstruction.euclidWordC_toComplexWord
#check @BookProof.OSReconstruction.euclidMomentC_toComplexWord
#check @BookProof.OSReconstruction.analyticAt_euclidWordC_const
#check @BookProof.OSReconstruction.analyticAt_euclidWordC_cons
#check @BookProof.OSReconstruction.analyticAt_euclidMomentC_cons
#check @BookProof.OSReconstruction.continuous_euclidWordC_cons
#check @BookProof.OSReconstruction.continuous_euclidMomentC_cons
#check @BookProof.OSReconstruction.continuous_euclidMoment_cons
#check @BookProof.OSReconstruction.analyticAt_euclidMomentC_append_cons
#check @BookProof.OSReconstruction.continuous_euclidMomentC_append_cons
#check @BookProof.OSReconstruction.continuous_euclidMoment_append_cons
#check @BookProof.OSReconstruction.analyticAt_euclidWordC_append_cons
#check @BookProof.OSReconstruction.continuous_euclidWordC_append_cons
#check @BookProof.OSReconstruction.continuous_euclidWord_cons
#check @BookProof.OSReconstruction.continuous_euclidWord_append_cons
#check @BookProof.OSReconstruction.weightedReflectedVector
#check @BookProof.OSReconstruction.reflectedGram
#check @BookProof.OSReconstruction.reflectedGram_eq_inner
#check @BookProof.OSReconstruction.reflectedGram_re_eq_normSq
#check @BookProof.OSReconstruction.reflectedGram_re_nonneg
#check @BookProof.OSReconstruction.reflectedGramPair
#check @BookProof.OSReconstruction.reflectedGramPair_eq_inner
#check @BookProof.OSReconstruction.reflectedGramPair_conj_swap
#check @BookProof.OSReconstruction.reflectedGramPair_cauchy_schwarz
#check @BookProof.OSReconstruction.euclidWordC_append
#check @BookProof.OSReconstruction.exp_apply_eq_self_of_map_zero
#check @BookProof.OSReconstruction.euclidEvol_apply_eq_self_of_map_zero
#check @BookProof.OSReconstruction.euclidEvolC_apply_eq_self_of_map_zero
#check @BookProof.OSReconstruction.euclidMoment_append_zero_eigenvector_eq
#check @BookProof.OSReconstruction.euclidMomentC_append_zero_eigenvector_eq
#check @BookProof.OSReconstruction.conj_euclidMoment_eq_adjoint_reverse
#check @BookProof.OSReconstruction.conj_euclidMoment_selfAdjoint_eq_swap
#check @BookProof.OSReconstruction.conj_euclidMoment_selfAdjoint_pair
#check @BookProof.OSReconstruction.adjointReverseParts
#check @BookProof.OSReconstruction.euclidWord_eq_mul_one
#check @BookProof.OSReconstruction.euclidWord_cons_eq
#check @BookProof.OSReconstruction.adjoint_euclidWord
#check @BookProof.OSReconstruction.conj_euclidMoment_eq_adjoint_reverse_word
#check @BookProof.OSReconstruction.HasSemigroupGap
#check @BookProof.OSReconstruction.inner_orthogonal_projection_eq_zero
#check @BookProof.OSReconstruction.twoPoint_decompose_product
#check @BookProof.OSReconstruction.twoPoint_cluster_bound
#check @BookProof.OSReconstruction.twoPoint_tendsto_product
#check @BookProof.OSReconstruction.euclidWord_mul_left
#check @BookProof.OSReconstruction.euclidMoment_split_gap
#check @BookProof.OSReconstruction.euclidMoment_split_gap_bound
#check @BookProof.OSReconstruction.euclidMoment_tendsto_split_gap
#check @BookProof.OSReconstruction.IsUnitaryOp
#check @BookProof.OSReconstruction.inner_fixed_left_of_unitary
#check @BookProof.OSReconstruction.wordPhase
#check @BookProof.OSReconstruction.euclidWord_intertwine
#check @BookProof.OSReconstruction.euclidMoment_intertwine
#check @BookProof.OSReconstruction.euclidMoment_eq_zero_of_phase_ne_one
#check @BookProof.OSReconstruction.finiteTransSwap
#check @BookProof.OSReconstruction.finiteTransSwap_unitary
#check @BookProof.OSReconstruction.finiteTransOmega
#check @BookProof.OSReconstruction.finiteTransSwap_omega
#check @BookProof.OSReconstruction.finiteTransDiag
#check @BookProof.OSReconstruction.finiteTransSwap_diag_phase
#check @BookProof.OSReconstruction.finiteTransK
#check @BookProof.OSReconstruction.finiteTransK_gap
#check @BookProof.OSReconstruction.finiteTransMoment_phase_not_one
#check @BookProof.OSReconstruction.finiteTransMoment_invariant_eq
#check @BookProof.OSReconstruction.resolventGen
#check @BookProof.OSReconstruction.euclidEvol_resolventGen_eq
#check @BookProof.OSReconstruction.hasSemigroupGap_resolventGen
#check @BookProof.OSReconstruction.euclidMoment_resolventGen_tendsto_split_gap
#check @BookProof.OSReconstruction.su2_resolventGen_gap
#check @BookProof.OSReconstruction.su2_resolventGen_tendsto_split_gap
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
   product (`strang_product_tendsto`) for bounded $`a, b \ge 0`. It also lands
   the sharp third-order step: the exponential cubic remainder
   (`norm_exp_sub_quadratic_le`), the expansion through the commutator term
   (`norm_exp_mul_exp_sub_exp_add_third_le`), the exact cancellation of the two
   leading commutators (`strang_decomp_third`, `norm_strang_exp_third_le`), and
   the resulting `O(ε³)` step estimate (`strang_local_third_le`,
   `norm_strang_step_third_le`) and `O(1/N²)` global rate
   (`strang_product_norm_le_third`, `strang_product_expNeg_norm_le_third`).
 * `BookProof/OSReconstruction/ChapterDuhamelEstimate.lean` proves the bounded
   Duhamel step bound (`duhamel_bounded_one_step`, `norm_expNegR_duhamel`) and
   instantiates Chernoff's formula with the non-negative semigroup `expNegR`
   (`trotter_expNeg_bounded_perturbation`) at the explicit rate
   $`K(a, b, T)\, T^2 / n` (`trotter_expNeg_bounded_perturbation_norm_le`).

```
#check @BookProof.StrangOperator.exp_mul_exp_sub_exp_add_eq
#check @BookProof.StrangOperator.strang_local_le
#check @BookProof.StrangOperator.norm_exp_sub_quadratic_le
#check @BookProof.StrangOperator.norm_exp_mul_exp_sub_exp_add_third_le
#check @BookProof.StrangOperator.norm_strang_exp_third_le
#check @BookProof.StrangOperator.strang_local_third_le
#check @BookProof.StrangOperator.strang_product_norm_le_third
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
   Its finite-dimensional laws are the `Fin`-indexed finite-slice family:
   `mehlerPathMeasure_firstFin` proves that pushing to the first $`n + 1`
   coordinates gives `pathMeasure x (fun j : Fin n => ρ j)`, through the
   last-coordinate splitting `pathMeasure_split_last`.

The endpoint marginal of the path measure is explicit for every schedule:
`pathMeasure_last_schedule` identifies it with the closed Mehler density at the product
`∏ i, ρ i`, and `pathMeasure_last_const` is the special case `ρ ^ (N + 1)`.
`pathMeasure_last_exp_schedule` shows that the exponential schedule `ρ = exp(−T/(N+1))`
gives exactly the continuous-time kernel `mehlerKernel (exp(−T))`, and
`mehlerPathMeasure_endpoint_succ` transfers this to the positive-time endpoint of the
infinite trajectory measure.

The continuous-time kernel is `mehlerHeatKernel t x y = mehlerKernel (exp(−t)) x y`.
For positive times it is positive, integrates to one, satisfies the semigroup law
`mehlerHeatKernel_comp`, and depends continuously on its parameter
(`continuousAt_mehlerKernel`).  For the uniform schedule `ρ = exp(−T/N)`, the law of
coordinate `k+1` is `pathMeasure_uniform_eval_succ`, and its density converges pointwise to
the continuum kernel at time `s` when `T(k+1)/(k+1+d) → s`
(`tendsto_uniform_eval_succ_kernel`).  The measure-level consequence
`tendsto_uniform_eval_succ_integral` integrates every bounded measurable compactly supported
test function against the coordinate law and passes to the continuum Mehler law at time `s`;
the uniform kernel ceiling `mehlerKernel_le_of_exp_bound` and the density rewrite
`integral_withDensity_mehlerKernel` supply its dominated-convergence step.  These are P0
inputs.  For two coordinates, `pathMeasure_pair_const` and `pathMeasure_uniform_pair`
give the exact joint law of coordinates `k+1` and `k+1+(d+1)` on the uniform schedule:
the two-slice Mehler density with prefix parameter `ρ^(k+1)` and suffix parameter
`ρ^(d+1)`.  The density rewrite `integral_withDensity_mehlerKernel_pair` and the
dominated-convergence theorem `tendsto_uniform_pair_integral` then pass every bounded
measurable compactly supported test function to the two-point continuum bridge kernel at
times `s₁ < s₂`.  For any finite number of ordered times, `contBridgeDensity` and
`contBridgeLaw` define the continuum bridge law as a product density of the first heat
kernel and the consecutive bridge kernels.  The split lemma
`contBridgeDensity_split_last` and the marginal theorem `contBridgeLaw_marginal` prove
that dropping the last time slice gives the law on the earlier slices.  The normalization
theorem `contBridgeLaw_univ` proves this bridge law has total mass one, and
`contBridgeLaw_marginal_iter` drops any number of final time slices.  The marginal theorem
`contBridgeLaw_marginal_interior` deletes an interior slice and merges the adjacent kernels
by the heat-kernel semigroup law, while `contBridgeLaw_marginal_zero` deletes the first
slice and merges the starting kernel with the first bridge kernel.  `contBridgeLaw_marginal_embed`
composes these deletions: for every strictly monotone embedding
`f : Fin (m + 1) → Fin (n + 1)`, retaining the coordinates indexed by `f` gives the bridge
law on `fun i => t (f i)`.  For the uniform schedule, `mehlerTupleDensity` and
`mehlerTupleLaw` define the finite tuple Mehler law, and `mehlerTupleLaw_append` appends
one Mehler kernel to it.  `contBridgeLaw_eq_mehlerTupleLaw` rewrites the continuum bridge
law in this form through `contBridgeParams`, and `contBridgeLaw_append` appends one heat
kernel at the last time while `contBridgeLaw_one_eq` identifies the one-slice law with the
constant pushforward of the one-coordinate Mehler law.  `pathMeasure_uniform_tuple_marginal`
then proves that any finite tuple of coordinates of the uniform-schedule path has exactly
`contBridgeLaw x (fun i => c * (idx i : ℝ))` as its law.  In
`ChapterPathMeasureTupleLimit`, `tendsto_contBridgeLaw_integral` passes ordered time vectors
to their coordinatewise limit against every bounded measurable compactly supported test
function, using `continuousOn_mehlerKernel_joint`, `continuousOn_mehlerTupleDensity`, and
the box bound `mehlerTupleDensity_le_of_bound`.  `tendsto_uniform_tuple_integral` then
combines that limit with `pathMeasure_uniform_tuple_marginal` to give the fixed-continuum-time
limit of selected uniform-schedule tuples.  For any fixed strictly increasing positive time
sequence `t : ℕ → ℝ`, `ChapterPathMeasureContinuum` constructs a countable-time free
continuum bridge measure `contBridgeSeqMeasure` on `ℕ → ℝ` by Ionescu–Tulcea, with initial
heat-kernel law `contBridgeStartLaw` and transitions `contBridgeStep` at parameters
`contBridgeRho t n = exp (−(t (n + 1) − t n))`.  The theorem
`contBridgeSeqMeasure_firstFin` identifies every finite prefix marginal with
`contBridgeLaw` at the corresponding times, using the last-coordinate split
`contBridgeLaw_split_last`.  `contBridgeSeqMeasure_coord` extends this to any strictly
increasing tuple of coordinate indices, giving `contBridgeLaw` at those times.
For dyadic refinement, `ChapterPathMeasureDyadic` defines the midpoint conditional bridge
density `mehlerBridgeMidpointDensity s t u v z = K(s,u,z) K(t,z,v) / K(s+t,u,v)`, proves its
positivity, continuity, integrability, unit integral, and probability measure
(`mehlerBridgeMidpointMeasure_isProbability`), and rewrites a three-time bridge density as
the endpoint density times the midpoint density (`contBridgeDensity_midpoint_split`).  The
same module builds the conditional midpoint kernel `mehlerBridgeMidpointKernel`, proves that
it is a Markov kernel, and proves the refinement identity `contBridgeLaw_refine_midpoint`:
on three ordered times `a < b < c`, the three-time bridge law, rearranged to endpoints and
midpoint, is the endpoint bridge law times the midpoint density.  Its kernel form
`contBridgeLaw_refine_midpoint_kernel` states that composing the endpoint bridge law with
the midpoint kernel and pushing back to the ordered triple gives `contBridgeLaw` at
`a < b < c`.
For finite-level dyadic grid work, `dyadicTimes a c N` is the `N`-level grid
`a + (c - a) k / 2 ^ N` on `Fin (2 ^ N + 1)`.  `dyadicTimes_strictMono` proves the grid
times increase strictly when `a < c`, and `dyadicTimes_midpoint` shows that each odd
level-`N + 1` vertex is the midpoint of its two neighbouring level-`N` vertices.
`dyadicBridgeMeasure` is the finite-time bridge law on that grid, and
`dyadicBridgeMeasure_isProbability` proves it is a probability measure.
`dyadicBridgeMeasure_refine` proves dyadic consistency: keeping the even-indexed vertices of
the level-`N + 1` grid law recovers the level-`N` grid law.  The level-shift form
`dyadicBridgeMeasure_refine_le` keeps the indices `2 ^ d * k` of the level-`N + d` law and
recovers the level-`N` law.  The subinterval form `dyadicBridgeMeasure_subinterval`
restricts the level-`N + d` law on `[a, c]` to the level-`d` grid of a dyadic subinterval
between level-`N` vertices `i < j`, and recovers the dyadic bridge law on that subinterval.
For finite ordered tuples of dyadic vertices, `dyadicCylinderLaw` is the bridge law at the
selected grid times.  `dyadicCylinderLaw_eq_of_embed` proves that refining every vertex to a
higher common level leaves this law unchanged, and `dyadicCylinderLaw_eq` proves that two
representations of the same dyadic times at different levels have the same law.  The set of
dyadic times `dyadicTimeSet` is countable (`dyadicTimeSet_countable`).  For a finite set of
dyadic times, `dyadicFinsetLaw` is the bridge law on the sorted times.  It is a probability
measure (`dyadicFinsetLaw_isProbability`), and it agrees with the tuple law whenever a
strictly increasing dyadic tuple has that range (`dyadicFinsetLaw_eq_dyadicCylinderLaw`).
Marginal consistency holds: when `S ⊆ T`, the order-preserving embedding
`dyadicSubsetEmbedding` identifies the bridge law on `S` with the marginal of the bridge law
on `T` (`dyadicFinsetLaw_marginal`).  The module also indexes finite subsets of dyadic times
by `DyadicTimeIndex a c` and defines `dyadicProjMeasure x a c J` on the product over a
finite subset `J`.  For a nonempty set this is the sorted bridge law reindexed to `J`; for
the empty set it is the unique probability measure on the empty product.  Every such
measure is a probability measure (`dyadicProjMeasure_isProbability`).  These finite-subset
measures form a projective family: restricting `dyadicProjMeasure x a c I` to the
coordinates of a finite subset `J ⊆ I` recovers `dyadicProjMeasure x a c J`
(`dyadicProjMeasure_projective`), including the empty subset.  Every finite-subset measure
is also a finite-level grid marginal: `dyadicProjMeasure_eq_grid_marginal_of` pushes a
level-`N` grid measure along an order-preserving index selection, and
`dyadicProjMeasure_exists_grid_marginal` supplies such a selection at a common level for
every finite set of dyadic times.  The additive content on measurable cylinders generated by
this family (`dyadicProjContent`) takes the finite-subset measure on each cylinder
(`dyadicProjContent_cylinder`), has value zero on the empty set and one on the full space
(`dyadicProjContent_empty`, `dyadicProjContent_univ`), and is finitely additive, monotone
and countably subadditive on finite unions.  Every cylinder value is a finite-level grid
event at some level (`dyadicProjContent_cylinder_exists_grid`).  A sequence of cylinders
over one fixed finite set of times has a cylinder over the union as its union
(`dyadicCylinder_iUnion`), and on such cylinders the content is countably additive for
pairwise disjoint events (`dyadicProjContent_cylinder_iUnion_disjoint`), continuous from
below for increasing events (`dyadicProjContent_cylinder_iUnion_of_monotone`), continuous
from above for decreasing events (`dyadicProjContent_cylinder_iInter_of_antitone`), and
countably subadditive (`dyadicProjContent_cylinder_iUnion_le`).  A cylinder over a finite
set of times is the same set as a cylinder over any larger finite set with a pulled-back
event (`cylinder_subset_support`), with the same content
(`dyadicProjContent_cylinder_subset_support`).  Because the content is finite
(`dyadicProjContent_ne_top`) and bounded by one (`dyadicProjContent_le_one`), it is additive
on complements (`dyadicProjContent_compl`) and on set differences
(`dyadicProjContent_diff_add`).  Countable additivity extends to pairwise disjoint
measurable cylinders that are all supported in one common finite set of times, even when
their individual finite sets differ (`dyadicProjContent_iUnion_eq_tsum_of_subset_support`).
Continuity from below and from above also extend to families of cylinders supported in one
common finite set (`dyadicProjContent_iUnion_of_monotone_of_subset_support`,
`dyadicProjContent_iInter_of_antitone_of_subset_support`).  A measure on the full dyadic
path space whose finite-subset marginals are `dyadicProjMeasure` is a dyadic path measure
(`IsDyadicPathMeasure`): it is a probability measure
(`IsDyadicPathMeasure.isProbabilityMeasure`), equals the cylinder content on every
measurable cylinder (`IsDyadicPathMeasure.measure_eq_content`), and is unique
(`dyadicPathMeasure_unique`).  Compact cylinders have the finite-intersection property
(`nonempty_iInter_of_compact_cylinder`), every finite intersection of compact cylinders is
a compact cylinder (`exists_compact_cylinder_iInter_finset`), and inner regularity of the
finite-subset dyadic measures gives continuity of the content at the empty set
(`dyadicProjContent_tendsto_zero`).  Thus `dyadicProjContent` is σ-subadditive
(`dyadicProjContent_isSigmaSubadditive`), and Carathéodory extension produces the dyadic
path measure `dyadicPathMeasure`, which has the finite-subset dyadic marginals
(`dyadicPathMeasure_isDyadicPathMeasure`) and exists as a probability measure
(`dyadicPathMeasure_exists`).  The same cylinder-content argument works for any projective
family of probability measures on finite products: `projectiveFamilyContent_tendsto_zero`
gives continuity at the empty set, `projectiveFamilyContent_isSigmaSubadditive` gives
σ-subadditivity, and `projectiveFamilyMeasure` is the Carathéodory measure with the given
projective family as its finite-set marginals
(`projectiveFamilyMeasure_isProjectiveLimit`).  Applied to the sorted bridge laws on finite
sets of positive times (`PositiveTime`), this defines `positiveProjMeasure`, which is a
projective family of probability measures (`positiveProjMeasure_projective`), and the free
continuum bridge measure on all positive times `positivePathMeasure`.  It is a probability
measure (`positivePathMeasure_isProbability`), has the finite-subset positive-time bridge
measures as its marginals (`positivePathMeasure_isProjectiveLimit`,
`positivePathMeasure_cylinder`), is unique (`positivePathMeasure_unique`), and exists
(`positivePathMeasure_exists`).  Attaching the uniform-schedule Strang weight to this
positive-time measure starts P1.  For horizon `T > 0` and `N > 0` slices, `sampledGridWeight`
uses the initial value `x` at time `0` and the path values at the grid times `T * k / N`
(`k = 1, …, N`), and is measurable (`measurable_sampledGridWeight`).  Reweighting
`positivePathMeasure x` by this density gives `weightedPositivePathMeasure`.  For a potential
between `m` and `M`, its total mass is bounded above by `exp(−T m)` and below by
`exp(−T M)` (`weightedPositivePathMeasure_univ_le`,
`weightedPositivePathMeasure_univ_ge`), so it is a finite measure
(`weightedPositivePathMeasure_isFiniteMeasure`) with strictly positive mass
(`weightedPositivePathMeasure_univ_pos`).  For the zero potential the weighted measure equals
the free bridge measure (`weightedPositivePathMeasure_zero`).  The grid tuple `gridTuple`
packages `x` at time `0` with the `N` grid values (`measurable_gridTuple`), and
`sampledGridWeight` factors through it as `gridWeight` (`gridPath_eq_pathToSeq_gridTuple`,
`sampledGridWeight_eq_gridWeight_comp`).  Pushing `weightedPositivePathMeasure` to the grid
tuple gives the free bridge pushforward reweighted by `gridWeight`
(`weightedPositivePathMeasure_map_gridTuple`), and grid-observable integrals reduce to that
weighted pushforward (`weightedPositivePathMeasure_integral_gridTuple`).  The weight and the
measure are antitone in the potential (`strangWeight_antitone`,
`weightedPositivePathMeasure_antitone`).  For a constant potential `c` the weight is
`exp(-(T * c))`, so the weighted measure is the free bridge measure scaled by that factor
(`weightedPositivePathMeasure_const`) with total mass `exp(-(T * c))`
(`weightedPositivePathMeasure_const_univ`).  The coordinates of `positivePathMeasure x` at the
positive grid times have the continuum bridge law on the uniform grid
(`map_gridTimes_positivePathMeasure`).  Splitting a finite path into its starting coordinate
and its tail gives `splitZeroEquiv`, and two measures supported on `z 0 = x` with the same
tail marginal are equal (`measure_eq_of_zero_eq_and_tail_eq`).  Thus the grid pushforward of
`positivePathMeasure x` is exactly the finite-slice uniform path measure
`pathMeasure x (fun _ => exp(-(T / N)))` (`map_gridTuple_positivePathMeasure`).  Pushing
`weightedPositivePathMeasure` to the grid tuple is therefore that uniform finite-slice
`pathMeasure` with density `gridWeight` (`weightedPositivePathMeasure_map_gridTuple_pathMeasure`),
grid-observable integrals become `gridWeight`-weighted `pathMeasure` integrals
(`weightedPositivePathMeasure_integral_gridTuple_pathMeasure`), and their normalized ratios
are finite-slice integral ratios (`weightedPositivePathMeasure_normalized_gridTuple_pathMeasure`).
The total mass of `weightedPositivePathMeasure` is exactly the finite-slice Strang partition
integral (`weightedPositivePathMeasure_univ_eq_pathMeasure`,
`weightedPositivePathMeasure_real_univ_eq_pathMeasure`), which is strictly positive for a
bounded potential (`gridWeight_partition_pos`).  Against `positivePathMeasure` itself, the
integral of a measurable observable against `weightedPositivePathMeasure` is a
`sampledGridWeight`-weighted integral (`weightedPositivePathMeasure_integral_eq`), with
pointwise nonnegativity and uniform domination `exp(−T m)` from a floor
(`sampledGridWeight_nonneg`, `sampledGridWeight_le_exp_floor`).  If the sampled grid weights
converge almost surely to a limit weight `W`, dominated convergence gives convergence of
bounded observable integrals (`weightedPositivePathMeasure_integral_tendsto`), of the real
total mass (`weightedPositivePathMeasure_real_univ_tendsto`), and, when `W` has positive
integral, of normalized expectations (`weightedPositivePathMeasure_normalized_integral_tendsto`).
The positive-time path is extended to all real times by the initial value `x` (`pathValue`),
and `gridPath` agrees with this extension on the grid (`gridPath_eq_pathValue`), so
`sampledGridWeight` is the uniform Strang weight of the extended path
(`sampledGridWeight_eq_strangWeight_pathValue`).  The trapezoidal rule converges to the
interval integral for continuous functions (`abs_trapezoidal_error_one_le`,
`tendsto_trapezoidal_integral_of_continuousOn`), hence along a path whose extended potential
is continuous on `[0, T]` the sampled grid weight converges to the continuum weight
`continuumGridWeight` defined by `exp(-∫₀ᵀ V(ω(t)) dt)`
(`tendsto_sampledGridWeight_of_continuousOn`).  Under almost-sure continuity of the extended
potential, the slice-71 convergence theorems instantiate with this explicit limit weight
(`ae_tendsto_sampledGridWeight_of_continuousOn`,
`weightedPositivePathMeasure_integral_tendsto_of_continuousOn`,
`weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn`,
`weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn`).  A bounded measurable
cylinder observable on a finite set of positive times (`cylinderObservable`) has measurable
integral against `positivePathMeasure x` equal to the finite-subset bridge integral
(`measurable_cylinderObservable`, `integral_cylinderObservable_positivePathMeasure`), and its
weighted integrals and normalized expectations converge under the same almost-sure continuity
hypothesis (`weightedPositivePathMeasure_cylinder_integral_tendsto_of_continuousOn`,
`weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn`).  For a bounded
potential `m ≤ V ≤ M`, the continuum weight is bounded between `exp(-T * M)` and
`exp(-T * m)` (`continuumGridWeight_bounds_of_continuousOn`), hence the limiting total mass
lies in the same interval (`integral_continuumGridWeight_bounds_of_continuousOn`) and is
strictly positive (`integral_continuumGridWeight_pos_of_continuousOn`).  This discharges the
positivity hypothesis in the normalized convergence theorems
(`weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn_bounded`,
`weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded`).
The first half of P2 is now proved for endpoint observables: `strangTransferStep` is the
one-step Strang-weighted Mehler transfer operator with half-step potential weights, and
`pathMeasure_integral_strangWeight_endpoint` identifies the `N`-step Strang-weighted endpoint
expectation with its `N`-fold iterate (`pathMeasure_integral_strangWeight_endpoint`).
`gridTuple_last` identifies the final grid coordinate with the value at time `T`, and
`weightedPositivePathMeasure_integral_strangWeight_endpoint` lifts the identity to the
weighted positive-time measure with `ε = T / N` and `ρ = exp(-(T / N))`.  The passage of
this finite-`N` identity through the H2 Trotter–Strang limit, almost-sure path continuity for
`positivePathMeasure`, and reflection positivity remain open (P1–P3).

```
#check @BookProof.PathMeasureMarginal.pathMeasure_last_schedule
#check @BookProof.PathMeasureMarginal.pathMeasure_last_const
#check @BookProof.PathMeasureMarginal.pathMeasure_last_exp_schedule
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_endpoint_succ
#check @BookProof.MehlerKernelSemigroup.mehlerHeatKernel
#check @BookProof.MehlerKernelSemigroup.mehlerHeatKernel_comp
#check @BookProof.MehlerKernelSemigroup.continuousAt_mehlerKernel
#check @BookProof.PathMeasureMarginal.pathMeasure_eval_succ_coord
#check @BookProof.PathMeasureMarginal.pathMeasure_uniform_eval_succ
#check @BookProof.PathMeasureMarginal.tendsto_uniform_eval_succ_kernel
#check @BookProof.PathMeasureMarginal.measurable_mehlerKernel_y
#check @BookProof.PathMeasureMarginal.integral_withDensity_mehlerKernel
#check @BookProof.PathMeasureMarginal.mehlerKernel_le_of_exp_bound
#check @BookProof.PathMeasureMarginal.tendsto_uniform_eval_succ_integral
#check @BookProof.PathMeasureMarginal.pathMeasure_pair_const
#check @BookProof.PathMeasureMarginal.pathMeasure_uniform_pair
#check @BookProof.PathMeasureMarginal.integral_withDensity_mehlerKernel_pair
#check @BookProof.PathMeasureMarginal.tendsto_uniform_pair_integral
#check @BookProof.PathMeasureMarginal.contBridgeDensity
#check @BookProof.PathMeasureMarginal.contBridgeLaw
#check @BookProof.PathMeasureMarginal.contBridgeDensity_split_last
#check @BookProof.PathMeasureMarginal.contBridgeLaw_marginal
#check @BookProof.PathMeasureMarginal.contBridgeLaw_univ
#check @BookProof.PathMeasureMarginal.contBridgeLaw_marginal_iter
#check @BookProof.PathMeasureMarginal.contBridgeLaw_marginal_interior
#check @BookProof.PathMeasureMarginal.contBridgeLaw_marginal_zero
#check @BookProof.PathMeasureMarginal.contBridgeLaw_marginal_embed
#check @BookProof.PathMeasureMarginal.mehlerTupleLaw
#check @BookProof.PathMeasureMarginal.mehlerTupleLaw_append
#check @BookProof.PathMeasureMarginal.contBridgeLaw_append
#check @BookProof.PathMeasureMarginal.contBridgeLaw_one_eq
#check @BookProof.PathMeasureMarginal.pathMeasure_uniform_tuple_marginal
#check @BookProof.PathMeasureTupleLimit.tendsto_contBridgeLaw_integral
#check @BookProof.PathMeasureTupleLimit.tendsto_uniform_tuple_integral
#check @BookProof.PathMeasureContinuum.contBridgeLaw_isProbability
#check @BookProof.PathMeasureContinuum.contBridgeStartLaw
#check @BookProof.PathMeasureContinuum.contBridgeStartLaw_isProbability
#check @BookProof.PathMeasureContinuum.contBridgeRho
#check @BookProof.PathMeasureContinuum.contBridgeStep
#check @BookProof.PathMeasureContinuum.contBridgeSeqMeasure
#check @BookProof.PathMeasureContinuum.contBridgeSeqMeasure_firstFin
#check @BookProof.PathMeasureContinuum.contBridgeLaw_split_last
#check @BookProof.PathMeasureContinuum.contBridgeSeqMeasure_coord
#check @BookProof.PathMeasureDyadic.mehlerBridgeMidpointDensity
#check @BookProof.PathMeasureDyadic.mehlerBridgeMidpointMeasure
#check @BookProof.PathMeasureDyadic.mehlerBridgeMidpointMeasure_isProbability
#check @BookProof.PathMeasureDyadic.contBridgeDensity_midpoint_split
#check @BookProof.PathMeasureDyadic.mehlerBridgeMidpointKernel
#check @BookProof.PathMeasureDyadic.mehlerBridgeMidpointKernel_isMarkov
#check @BookProof.PathMeasureDyadic.triplePairEquiv
#check @BookProof.PathMeasureDyadic.contBridgeLaw_refine_midpoint
#check @BookProof.PathMeasureDyadic.contBridgeLaw_refine_midpoint_kernel
#check @BookProof.PathMeasureDyadic.dyadicTimes
#check @BookProof.PathMeasureDyadic.dyadicTimes_strictMono
#check @BookProof.PathMeasureDyadic.dyadicTimes_midpoint
#check @BookProof.PathMeasureDyadic.dyadicBridgeMeasure
#check @BookProof.PathMeasureDyadic.dyadicBridgeMeasure_isProbability
#check @BookProof.PathMeasureDyadic.dyadicBridgeMeasure_refine
#check @BookProof.PathMeasureDyadic.dyadicBridgeMeasure_refine_le
#check @BookProof.PathMeasureDyadic.dyadicBridgeMeasure_subinterval
#check @BookProof.PathMeasureDyadic.dyadicTimeSet
#check @BookProof.PathMeasureDyadic.dyadicTimeSet_countable
#check @BookProof.PathMeasureDyadic.dyadicCylinderLaw
#check @BookProof.PathMeasureDyadic.dyadicCylinderLaw_eq_of_embed
#check @BookProof.PathMeasureDyadic.dyadicCylinderLaw_eq
#check @BookProof.PathMeasureDyadic.dyadicFinsetLaw
#check @BookProof.PathMeasureDyadic.dyadicFinsetLaw_isProbability
#check @BookProof.PathMeasureDyadic.dyadicFinsetLaw_eq_dyadicCylinderLaw
#check @BookProof.PathMeasureDyadic.dyadicSubsetEmbedding
#check @BookProof.PathMeasureDyadic.dyadicFinsetLaw_marginal
#check @BookProof.PathMeasureDyadic.dyadicProjMeasure
#check @BookProof.PathMeasureDyadic.dyadicProjMeasure_isProbability
#check @BookProof.PathMeasureDyadic.dyadicProjMeasure_projective
#check @BookProof.PathMeasureDyadic.dyadicProjMeasure_eq_grid_marginal_of
#check @BookProof.PathMeasureDyadic.dyadicProjMeasure_exists_grid_marginal
#check @BookProof.PathMeasureDyadic.dyadicProjContent
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder
#check @BookProof.PathMeasureDyadic.dyadicProjContent_empty
#check @BookProof.PathMeasureDyadic.dyadicProjContent_univ
#check @BookProof.PathMeasureDyadic.dyadicProjContent_congr
#check @BookProof.PathMeasureDyadic.dyadicProjContent_union
#check @BookProof.PathMeasureDyadic.dyadicProjContent_mono
#check @BookProof.PathMeasureDyadic.dyadicProjContent_iUnion_le
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_grid
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_exists_grid
#check @BookProof.PathMeasureDyadic.dyadicCylinder_iUnion
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_iUnion_disjoint
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_iUnion_of_monotone
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_iInter_of_antitone
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_iUnion_le
#check @BookProof.PathMeasureDyadic.dyadicProjContent_ne_top
#check @BookProof.PathMeasureDyadic.dyadicProjContent_le_one
#check @BookProof.PathMeasureDyadic.dyadicProjContent_compl
#check @BookProof.PathMeasureDyadic.dyadicProjContent_diff_add
#check @BookProof.PathMeasureDyadic.cylinder_subset_support
#check @BookProof.PathMeasureDyadic.dyadicProjContent_cylinder_subset_support
#check @BookProof.PathMeasureDyadic.disjoint_sets_of_disjoint_cylinder_I
#check @BookProof.PathMeasureDyadic.dyadicProjContent_iUnion_eq_tsum_of_subset_support
#check @BookProof.PathMeasureDyadic.dyadicCylinder_iInter
#check @BookProof.PathMeasureDyadic.subset_of_cylinder_subset_I
#check @BookProof.PathMeasureDyadic.dyadicProjContent_iUnion_of_monotone_of_subset_support
#check @BookProof.PathMeasureDyadic.dyadicProjContent_iInter_of_antitone_of_subset_support
#check @BookProof.PathMeasureDyadic.IsDyadicPathMeasure
#check @BookProof.PathMeasureDyadic.IsDyadicPathMeasure.measure_cylinder
#check @BookProof.PathMeasureDyadic.IsDyadicPathMeasure.measure_eq_content
#check @BookProof.PathMeasureDyadic.IsDyadicPathMeasure.isProbabilityMeasure
#check @BookProof.PathMeasureDyadic.dyadicPathMeasure_unique
#check @BookProof.PathMeasureDyadic.nonempty_iInter_of_compact_cylinder
#check @BookProof.PathMeasureDyadic.exists_compact_cylinder_iInter_finset
#check @BookProof.PathMeasureDyadic.dyadicProjContent_tendsto_zero
#check @BookProof.PathMeasureDyadic.dyadicProjContent_isSigmaSubadditive
#check @BookProof.PathMeasureDyadic.dyadicPathMeasure
#check @BookProof.PathMeasureDyadic.dyadicPathMeasure_isDyadicPathMeasure
#check @BookProof.PathMeasureDyadic.dyadicPathMeasure_exists
#check @BookProof.PathMeasureDyadic.projectiveFamilyContent_tendsto_zero
#check @BookProof.PathMeasureDyadic.projectiveFamilyContent_isSigmaSubadditive
#check @BookProof.PathMeasureDyadic.projectiveFamilyMeasure
#check @BookProof.PathMeasureDyadic.projectiveFamilyMeasure_isProjectiveLimit
#check @BookProof.PathMeasureDyadic.PositiveTime
#check @BookProof.PathMeasureDyadic.positiveProjMeasure
#check @BookProof.PathMeasureDyadic.positiveProjMeasure_isProbability
#check @BookProof.PathMeasureDyadic.positiveProjMeasure_projective
#check @BookProof.PathMeasureDyadic.positiveProjContent
#check @BookProof.PathMeasureDyadic.positivePathMeasure
#check @BookProof.PathMeasureDyadic.positivePathMeasure_isProjectiveLimit
#check @BookProof.PathMeasureDyadic.positivePathMeasure_isProbability
#check @BookProof.PathMeasureDyadic.positivePathMeasure_cylinder
#check @BookProof.PathMeasureDyadic.positivePathMeasure_unique
#check @BookProof.PathMeasureDyadic.positivePathMeasure_exists
#check @BookProof.WeightedPositivePathMeasure.gridTime
#check @BookProof.WeightedPositivePathMeasure.gridPath
#check @BookProof.WeightedPositivePathMeasure.measurable_gridPath_apply
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight
#check @BookProof.WeightedPositivePathMeasure.measurable_sampledGridWeight
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_univ_le
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_univ_ge
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_isFiniteMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_univ_pos
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_zero
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_zero
#check @BookProof.WeightedPositivePathMeasure.gridTuple
#check @BookProof.WeightedPositivePathMeasure.gridTuple_zero
#check @BookProof.WeightedPositivePathMeasure.gridTuple_succ
#check @BookProof.WeightedPositivePathMeasure.measurable_gridTuple
#check @BookProof.WeightedPositivePathMeasure.gridPath_eq_pathToSeq_gridTuple
#check @BookProof.WeightedPositivePathMeasure.gridWeight
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_eq_gridWeight_comp
#check @BookProof.WeightedPositivePathMeasure.measurable_gridWeight
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_map_gridTuple
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_integral_gridTuple
#check @BookProof.WeightedPositivePathMeasure.strangWeight_antitone
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_antitone
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_const
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_const
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_const_univ
#check @BookProof.WeightedPositivePathMeasure.gridSet
#check @BookProof.WeightedPositivePathMeasure.gridTime_val
#check @BookProof.WeightedPositivePathMeasure.gridTime_strictMono
#check @BookProof.WeightedPositivePathMeasure.gridSet_card
#check @BookProof.WeightedPositivePathMeasure.gridTime_mem_gridSet
#check @BookProof.WeightedPositivePathMeasure.gridOrderEmbOfFin
#check @BookProof.WeightedPositivePathMeasure.map_gridTimes_positivePathMeasure
#check @BookProof.WeightedPositivePathMeasure.splitZeroEquiv
#check @BookProof.WeightedPositivePathMeasure.measure_eq_of_zero_eq_and_tail_eq
#check @BookProof.WeightedPositivePathMeasure.map_gridTuple_positivePathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_map_gridTuple_pathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_integral_gridTuple_pathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_univ_eq_pathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_real_univ_eq_pathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_normalized_gridTuple_pathMeasure
#check @BookProof.WeightedPositivePathMeasure.gridWeight_partition_pos
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_integral_eq
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_nonneg
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_le_exp_floor
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_integral_tendsto
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_real_univ_tendsto
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_normalized_integral_tendsto
#check @BookProof.WeightedPositivePathMeasure.pathValue
#check @BookProof.WeightedPositivePathMeasure.pathValue_of_pos
#check @BookProof.WeightedPositivePathMeasure.pathValue_nonpos
#check @BookProof.WeightedPositivePathMeasure.gridPath_eq_pathValue
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_eq_strangWeight_pathValue
#check @BookProof.WeightedPositivePathMeasure.abs_trapezoidal_error_one_le
#check @BookProof.WeightedPositivePathMeasure.tendsto_trapezoidal_integral_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.tendsto_sampledGridWeight_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.continuumGridAction
#check @BookProof.WeightedPositivePathMeasure.continuumGridWeight
#check @BookProof.WeightedPositivePathMeasure.ae_tendsto_sampledGridWeight_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_integral_tendsto_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.cylinderObservable
#check @BookProof.WeightedPositivePathMeasure.measurable_cylinderObservable
#check @BookProof.WeightedPositivePathMeasure.cylinderObservable_bounded
#check @BookProof.WeightedPositivePathMeasure.integral_cylinderObservable_positivePathMeasure
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_cylinder_integral_tendsto_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_real_univ_le
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_real_univ_ge
#check @BookProof.WeightedPositivePathMeasure.sampledGridWeight_ge_exp_ceil
#check @BookProof.WeightedPositivePathMeasure.continuumGridWeight_bounds_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.integral_continuumGridWeight_bounds_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.integral_continuumGridWeight_pos_of_continuousOn
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn_bounded
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded
#check @BookProof.WeightedPositivePathMeasure.continuumGridWeight_const
#check @BookProof.WeightedPositivePathMeasure.tendsto_sampledGridWeight_const
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_const_real_univ_tendsto
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_const_integral_tendsto
#check @BookProof.WeightedPositivePathMeasure.weightedPositivePathMeasure_const_normalized_tendsto
#check @BookProof.StrangTransfer.strangTransferStep
#check @BookProof.StrangTransfer.strangTransferStep_apply
#check @BookProof.StrangTransfer.measurable_strangTransferStep
#check @BookProof.StrangTransfer.strangTransferStep_bounded
#check @BookProof.StrangTransfer.pathMeasure_integral_last_split
#check @BookProof.StrangTransfer.pathMeasure_integral_strangWeight_endpoint
#check @BookProof.StrangTransfer.piFinSuccAbove_symm_apply_last
#check @BookProof.StrangTransfer.gridTuple_last
#check @BookProof.StrangTransfer.weightedPositivePathMeasure_integral_strangWeight_endpoint
#check @BookProof.FiniteNOS.halfSeq
#check @BookProof.FiniteNOS.slabSeq
#check @BookProof.FiniteNOS.halfDensity
#check @BookProof.FiniteNOS.halfStrangWeight
#check @BookProof.FiniteNOS.halfWeightDensity
#check @BookProof.FiniteNOS.halfDensity_integral
#check @BookProof.FiniteNOS.integrable_halfDensity
#check @BookProof.FiniteNOS.halfStrangWeight_le_floor
#check @BookProof.FiniteNOS.halfWeightDensity_le_floor
#check @BookProof.FiniteNOS.integrable_halfWeightDensity_prod
#check @BookProof.FiniteNOS.integrable_halfWeightDensity_pair
#check @BookProof.FiniteNOS.strangWeight_slabSeq
#check @BookProof.FiniteNOS.measurable_halfDensity
#check @BookProof.FiniteNOS.measurable_halfStrangWeight
#check @BookProof.FiniteNOS.halfWeightNN
#check @BookProof.FiniteNOS.weightedSlabMeasure
#check @BookProof.FiniteNOS.weightedSlabMeasure_eq_withDensity_strangWeight
#check @BookProof.FiniteNOS.finiteN_weighted_OS
#check @BookProof.FiniteNOS.finiteN_weighted_OS_of_bounded
#check @BookProof.FiniteNOS.finiteN_weighted_OS_bounded_combination
#check @BookProof.FiniteNOS.uniformSlabRho
#check @BookProof.FiniteNOS.uniformSlabRho_sq_lt_one
```

The finite-slice weighted partition mass is bounded below for bounded Strang potentials:
`strangWeight_ge_of_ceiling` and `weighted_pathMeasure_real_ge` give
`∫ w d(pathMeasure) ≥ exp(−ε N M) > 0` (`weightedPathMeasure_partition_pos`).  The box-event
version handles potentials bounded only above on `[−R, R]`: `pathMeasure_box_pos` proves the
box has positive path-measure mass, and `weighted_pathMeasure_box_pos` proves the partition
integral is strictly positive.

```
#check @BookProof.WeightedPathMeasure.strangWeight_ge_of_ceiling
#check @BookProof.WeightedPathMeasure.weightedPathMeasure_partition_pos
#check @BookProof.WeightedPathMeasure.pathMeasure_box_pos
#check @BookProof.WeightedPathMeasure.weighted_pathMeasure_box_pos
```

The Strang weight is also attached to the infinite Mehler trajectory measure.
`weightedMehlerPathMeasure` defines the weighted trajectory law,
`weightedMehlerPathMeasure_firstFin` identifies its finite coordinate marginal with the
weighted finite-slice path measure, and `weightedMehlerPathMeasure_univ_pos` proves that its
total mass is positive for a bounded measurable potential.

Its total mass equals the finite-slice weighted partition integral
(`weightedMehlerPathMeasure_univ_eq`), is bounded above by `exp(−ε N m)` for a potential
bounded below (`weightedMehlerPathMeasure_univ_le`), and is finite
(`weightedMehlerPathMeasure_isFiniteMeasure`).  Cylinder integrals of measurable functions
of the first `N + 1` coordinates agree with the weighted finite-slice measure
(`weightedMehlerPathMeasure_integral_cyl`), and the normalized cylinder expectation agrees
with the normalized finite-slice weighted expectation
(`weightedMehlerPathMeasure_normalized_cyl`).

Integrating against the weighted finite-slice measure rewrites to a Strang-weighted
`pathMeasure` integral (`weighted_pathMeasure_integral_eq`), so the weighted trajectory cylinder
integral and normalized expectation take the explicit path-integral form
`∫ w·F dμ` (`weightedMehlerPathMeasure_integral_cyl_pathMeasure`,
`weightedMehlerPathMeasure_real_univ_eq`, `weightedMehlerPathMeasure_normalized_cyl_pathMeasure`).
For a bounded potential the real trajectory mass is at least `exp(−ε N M)`, and a finite-slice
residual bound gives the normalized cylinder error bar `δ / exp(−ε N M)`
(`weightedMehlerPathMeasure_real_univ_ge`, `weightedMehlerPathMeasure_real_univ_pos`,
`weightedMehlerPathMeasure_normalized_cyl_error`).  The weighted trajectory marginal one slice
beyond the weight horizon extends the weighted finite-slice law by one free Mehler transition
(`weightedMehlerPathMeasure_firstFin_succ`).  The same identification holds at any horizon
`N + k` past the weight horizon (`weightedMehlerPathMeasure_firstFin_add`), and a measurable
cylinder observable of the first `N + k + 1` coordinates has the truncated-weight
`pathMeasure` integral (`weightedMehlerPathMeasure_integral_cyl_firstFin_add`).

At fixed total time `T`, the uniform schedule `ε = T / N` sampled along a path reduces the
Strang action to the trapezoidal rule (`strangAction_uniform_schedule`).  For a `C²` potential
along the path the sampled action converges to `∫₀ᵀ V(q t) dt`
(`tendsto_strangAction_uniform_schedule`), and the finite-slice Strang weight converges to the
continuum weight `exp(−∫₀ᵀ V(q t) dt)` (`tendsto_strangWeight_uniform_schedule`).

At the same fixed total time `T ≥ 0`, a pathwise floor `m ≤ V(q t)` on `[0, T]` and ceiling
`V(q t) ≤ M` bound the sampled action by `T m` and `T M` independently of `N`
(`strangAction_uniform_schedule_ge`, `strangAction_uniform_schedule_le`), and hence bound the
sampled Strang weight between `exp(−T M)` and `exp(−T m)`
(`strangWeight_uniform_schedule_ge_of_ceiling`, `strangWeight_uniform_schedule_le_of_floor`).
These are the `N`-independent domination bounds for the later measure-valued transfer.

On a fixed finite measure space of paths, pointwise convergence and those domination bounds
pass the limit through the integral: for bounded measurable `F`, the integrals
`∫ sampledStrangWeight T V N (path ω) · F ω dμ` converge to
`∫ exp(−∫₀ᵀ V(path ω t) dt) · F ω dμ`
(`tendsto_integral_sampledStrangWeight`), with `sampledStrangWeight` and its measurability
supplied by `sampledStrangWeight` and `measurable_sampledStrangWeight`.  The same convergence
holds for an `N`-dependent bounded observable `F N` that converges pointwise almost everywhere
(`tendsto_integral_sampledStrangWeight_of_tendsto`).  When the limiting continuum weight has
positive total mass, the ratio of the sampled-weight integrals converges to the ratio of the
continuum-weight integrals (`tendsto_normalized_integral_sampledStrangWeight`).

```
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_firstFin
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_univ_pos
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_univ_eq
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_univ_le
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_isFiniteMeasure
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_integral_cyl
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_normalized_cyl
#check @BookProof.WeightedPathMeasure.weighted_pathMeasure_integral_eq
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_integral_cyl_pathMeasure
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_real_univ_eq
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_normalized_cyl_pathMeasure
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_real_univ_ge
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_real_univ_pos
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_normalized_cyl_error
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_firstFin_succ
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_firstFin_add
#check @BookProof.WeightedPathMeasure.weightedMehlerPathMeasure_integral_cyl_firstFin_add
#check @BookProof.WeightedPathMeasure.strangAction_uniform_schedule
#check @BookProof.WeightedPathMeasure.tendsto_strangAction_uniform_schedule
#check @BookProof.WeightedPathMeasure.tendsto_strangWeight_uniform_schedule
#check @BookProof.WeightedPathMeasure.strangAction_ge_of_range
#check @BookProof.WeightedPathMeasure.strangAction_uniform_schedule_le
#check @BookProof.WeightedPathMeasure.strangAction_uniform_schedule_ge
#check @BookProof.WeightedPathMeasure.strangWeight_uniform_schedule_le_of_floor
#check @BookProof.WeightedPathMeasure.strangWeight_uniform_schedule_ge_of_ceiling
#check @BookProof.WeightedPathMeasure.sampledStrangWeight
#check @BookProof.WeightedPathMeasure.measurable_sampledStrangWeight
#check @BookProof.WeightedPathMeasure.tendsto_integral_sampledStrangWeight
#check @BookProof.WeightedPathMeasure.tendsto_integral_sampledStrangWeight_of_tendsto
#check @BookProof.WeightedPathMeasure.tendsto_normalized_integral_sampledStrangWeight
```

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
#check @BookProof.MehlerTrajMeasure.mehlerPathMeasure_firstFin
#check @BookProof.PathMeasureInduction.pathMeasure_split_last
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
has C7's shape (`polymerResolventAt`). Norm-resolvent convergence of the family
itself is proved through the second resolvent identity in the next section.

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

## The Second Resolvent Identity and Norm-Resolvent Convergence

The form half of C7 left `‖S_N − S_0‖ → 0` open, on the ground that it needs the
second resolvent identity. The identity is algebraic once both resolvents are
bounded shift-inverts of the same shift on a shared domain: if `A' = A + B`
there, then `S' = S − S' B S` (`IsShiftInvert.sub_eq`). The proof uses nothing
but the two inverse laws — applying `A' + γ` to `S u − S' u` produces `B (S u)`,
the same image that `S' (B (S u))` has, and `A' + γ` is injective — so it holds
without any self-adjointness. Taking norms gives
`‖S' − S‖ ≤ ‖B‖ ‖S'‖ ‖S‖` (`IsShiftInvert.norm_sub_le`); with the shift-invert
bound `‖S‖ ≤ γ⁻¹` on both sides this is `‖S' − S‖ ≤ ‖B‖ (γ γ)⁻¹`
(`IsShiftInvert.norm_sub_le_gamma`).

For the polymer family the perturbation is bounded, so the identity solves
itself. `polymerShift D N` is `V_N + (C r^N)·1`, the difference between the
polymer core and the free core, with operator norm at most `2 C r^N`
(`polymerShift_norm_le`) and hence tending to zero
(`polymerShift_norm_tendsto_zero`). When that norm is below one, `1 + B_N S` is a
unit (`isUnit_one_add_polymerShift_mul`), and the Neumann resolvent
`S'_N = S (1 + B_N S)⁻¹` (`polymerNeumannResolvent`) inverts the shifted core
exactly: `S'_N ((1 + P) x + B_N x) = x` (`polymerNeumann_shift_core`), with the
right-inverse identity `polymerNeumann_mul` and the identity-shaped
`polymerNeumann_sub_eq`. The second resolvent identity then bounds the defect by
`‖B_N‖ / (1 − ‖B_N‖)` (`polymerNeumann_norm_sub_le`) and therefore
`‖S'_N − S‖ → 0` (`polymerNeumann_tendsto`): norm-resolvent convergence, at the
rate Balaban's polymer bound supplies. `polymerNeumann_resolventAt` records the
same family as a `ResolventAt`, so it is a convergent family *of resolvents* in
C7's sense, not a merely resolvent-shaped sequence of operators.

The boundary was an identification, not a convergence statement: `S'_N` inverts
`A_0 + B_N` on the free Friedrichs domain, and the limit operator was not shown
to be the Friedrichs extension of the polymer core itself, because the corpus
had no form-perturbed uniqueness theorem and shift-invert uniqueness assumes the
shared bounded inverse that is being constructed. The form side of that
identification is now proved: the perturbation is *bounded*, so the two form
norms differ by a bounded factor and the form domains coincide.

```
#check @BookProof.OSReconstruction.IsShiftInvert.sub_eq
#check @BookProof.OSReconstruction.IsShiftInvert.norm_sub_le
#check @BookProof.OSReconstruction.polymerShift
#check @BookProof.OSReconstruction.polymerShift_norm_tendsto_zero
#check @BookProof.OSReconstruction.polymerNeumannResolvent
#check @BookProof.OSReconstruction.polymerNeumann_shift_core
#check @BookProof.OSReconstruction.polymerNeumann_norm_sub_le
#check @BookProof.OSReconstruction.polymerNeumann_tendsto
#check @BookProof.OSReconstruction.polymerNeumann_resolventAt
```

## The Neumann Resolvent and the Polymer Friedrichs Resolvent Agree on the Core

The Neumann resolvent inverts the shifted core `(1 + Q_N)x = (1 + P)x + B_N x` on
the free domain (`polymerNeumann_shift_core`), and so does the Friedrichs
resolvent of the polymer core `Q_N = polymerOp P (V N) (sym N) (C r^N)`
(`friedrichsResolvent_shift`). Both therefore send `(1 + Q_N)x` to `x` for every
`x` in the free domain: `polymerNeumann_eq_friedrichsResolvent_core`. That set is
the common core of the two extensions, and it lies in the common form domain
(`formDomain_polymerOp_eq` above).

Since both sides are bounded operators, agreement on the core upgrades to
equality as operators once the core shift range `range (1 + Q_N)` is dense
(`polymerNeumann_eq_friedrichsResolvent`). That density is not automatic — for
the minimal `−d²` on an interval, `eˣ` is orthogonal to `range (1 + P)` — but it
no longer has to be assumed scale by scale. Free essential self-adjointness makes
`range (1 + P)` dense (`dense_range_add_one_of_positive_esa`: a positive
essentially self-adjoint operator has trivial deficiency at `−1`, because a
graph-limit sequence has nonnegative quadratic form and would force
`−‖w‖² ≥ 0`). The bounded Kato–Rellich theorem transfers essential
self-adjointness to `Q_N`, giving `range (1 + Q_N)` dense
(`polymerCore_shiftRange_dense_of_esa`), and the identification follows
(`polymerNeumann_eq_friedrichsResolvent_of_esa`). The polymer Friedrichs
resolvents then converge to the free one at the polymer rate
(`polymerFriedrichsResolvent_tendsto`), with `EssentiallySelfAdjointOn P.dom P.op`
as the only hypothesis — the KLMN closedness input, derived rather than assumed.
That last hypothesis is discharged when the free operator is given on its own
self-adjoint domain: a positive self-adjoint extension is essentially
self-adjoint on its domain (`essentiallySelfAdjointOn_friedrichsPosSymOp`), so
the convergence holds with no hypothesis at all for the Friedrichs realization
`friedrichsPosSymOp` (`polymerFriedrichsResolvent_tendsto_of_selfAdjoint`).
For a free operator given on a proper core, the closedness input follows from the
core transfer principle: a symmetric operator that is a graph core of a self-adjoint
realization is essentially self-adjoint on that core
(`essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore`), giving
`polymerFriedrichsResolvent_tendsto_of_graphCore`.  The condition is not extra:
for a fixed self-adjoint extension `A`, `EssentiallySelfAdjointOn D T` holds
exactly when `D` is a graph core for `A` (`essentiallySelfAdjointOn_iff_isGraphCore`).
The converse direction uses uniqueness of the self-adjoint extension — `A` is the
closure — and its domain is a graph core for it (`isGraphCore_of_essentiallySelfAdjointOn`,
`isGraphCore_clExt`).

Norm-resolvent convergence at the real shift `−1` transfers to the Trotter–Kato
resolvent point `i`. Since `S = (A + 1)⁻¹` is self-adjoint, `1 - (1 + i)S` has a
bounded inverse with norm at most `√2` (`norm_sq_le_two_mul_norm_sq_complexShift`),
so `(A - i)⁻¹ = S (1 - (1 + i)S)⁻¹` (`resCLM_one_eq_friedrichsResolvent_comp`).
The inverse depends continuously on the norm-convergent family `S_N`, so the
complex-shift resolvents converge in norm
(`polymerResolvent_one_tendsto`), and Trotter–Kato yields strong convergence of
the polymer Stone flows to the free flow (`polymerFriedrichs_flow_tendsto`).
The realization and graph-core corollaries are
`polymerFriedrichs_flow_tendsto_of_selfAdjoint` and
`polymerFriedrichs_flow_tendsto_of_graphCore`.
The strong resolvent convergence is factored out as
`polymerResolvent_strongConvergence`. Trotter–Kato's locally uniform half then
gives uniform convergence on each bounded time interval `[-T₀, T₀]`
(`polymerFriedrichs_flow_tendstoUniformlyOn`), with the realization and
graph-core corollaries `polymerFriedrichs_flow_tendstoUniformlyOn_of_selfAdjoint`
and `polymerFriedrichs_flow_tendstoUniformlyOn_of_graphCore`.

```
#check @BookProof.OSReconstruction.polymerCore
#check @BookProof.OSReconstruction.polymerNeumann_eq_friedrichsResolvent_core
#check @BookProof.OSReconstruction.polymerNeumann_eq_friedrichsResolvent
#check @BookProof.OSReconstruction.dense_range_add_one_of_positive_esa
#check @BookProof.OSReconstruction.polymerCore_shiftRange_dense_of_esa
#check @BookProof.OSReconstruction.polymerNeumann_eq_friedrichsResolvent_of_esa
#check @BookProof.OSReconstruction.friedrichsPosSymOp
#check @BookProof.OSReconstruction.essentiallySelfAdjointOn_friedrichsPosSymOp
#check @BookProof.OSReconstruction.essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore
#check @BookProof.OSReconstruction.isGraphCore_clExt
#check @BookProof.OSReconstruction.isGraphCore_of_essentiallySelfAdjointOn
#check @BookProof.OSReconstruction.essentiallySelfAdjointOn_iff_isGraphCore
#check @BookProof.OSReconstruction.polymerFriedrichsResolvent_tendsto_of_selfAdjoint
#check @BookProof.OSReconstruction.polymerFriedrichsResolvent_tendsto_of_graphCore
#check @BookProof.OSReconstruction.polymerFriedrichsResolvent_tendsto
#check @BookProof.OSReconstruction.polymerFriedrichsUSA
#check @BookProof.OSReconstruction.complexShiftCLM
#check @BookProof.OSReconstruction.norm_sq_le_two_mul_norm_sq_complexShift
#check @BookProof.OSReconstruction.resCLM_one_eq_friedrichsResolvent_comp
#check @BookProof.OSReconstruction.polymerResolvent_one_tendsto
#check @BookProof.OSReconstruction.polymerResolvent_strongConvergence
#check @BookProof.OSReconstruction.polymerFriedrichs_flow_tendsto
#check @BookProof.OSReconstruction.polymerFriedrichs_flow_tendstoUniformlyOn
#check @BookProof.OSReconstruction.polymerFriedrichs_flow_tendsto_of_selfAdjoint
#check @BookProof.OSReconstruction.polymerFriedrichs_flow_tendsto_of_graphCore
#check @BookProof.OSReconstruction.polymerFriedrichs_flow_tendstoUniformlyOn_of_selfAdjoint
#check @BookProof.OSReconstruction.polymerFriedrichs_flow_tendstoUniformlyOn_of_graphCore
```

## The Form Domain Does Not Move

`polymerOp` is the free `PosSymOp` plus a bounded symmetric `V` and the shift
`c ≥ ‖V‖`, on the free domain definitionally. The polymer form norm squared is
therefore the free one plus the interaction form and the shift
(`formNorm_sq_polymer`), and since `|⟪x, V x⟫| ≤ ‖V‖ ‖x‖²` the two are
comparable with explicit constants: `‖x‖_P ≤ ‖x‖_Q` (`formNorm_le_polymer`, the
constant is `1` because the shift absorbs the interaction) and
`‖x‖_Q ≤ √(1 + c + ‖V‖) ‖x‖_P` (`formNorm_polymer_le`).

That is enough to identify the completions. The identity map of the common
carrier is continuous for the two form norms, so it extends to a map of the
completions, and the two embeddings into the ambient space agree on the dense
set of domain vectors: `formDomain_polymerOp_le` is `Q(Q_N) ⊆ Q(P)`, the reverse
inclusion `formDomain_le_polymerOp` uses the other constant, and
`formDomain_polymerOp_eq` is the equality `Q(Q_N) = Q(P)`.

This is the bounded-perturbation case of Kato–Rellich form-domain stability
(Kato, Thm VI.1.38) with the constants explicit; no uniqueness of the extensions
is asserted. What it changes is where the remaining identification sits: the two
extensions act on one common form domain, so the open step is the comparison of
the operators there, not of the domains.

The same argument works one step further out, for a perturbation that is only
bounded *relative to the form* — KLMN's hypothesis
`|⟪x, Bx⟫| ≤ a⟪Px, x⟫ + b‖x‖²` with `a < 1`. The relative bound is exactly
what makes the form norms comparable: `√(1 − a)‖x‖_P ≤ ‖x‖_Q ≤ √(1 + a + b + c)‖x‖_P`
(`relFormNorm_le`, `relFormNorm_ge`), the perturbed core is positive because
`⟪Qx, x⟫ ≥ (1 − a)⟪Px, x⟫ + (c − b)‖x‖²` (`relOp`), and the completions carry the
same transfer (`relFormDomain_le`, `relFormDomain_ge`, `relFormDomain_eq`). A
*form* relative bound is not implied by an operator relative bound `‖Bx‖ ≤ a‖Px‖ + b‖x‖`:
`‖Px‖‖x‖` is not controlled by the form norm, so the operator form of the
hypothesis is not claimed to give this conclusion.

The *self-adjoint half of KLMN* is then Friedrichs applied to the perturbed
core, and the form-domain equality is what makes it the form sum: the perturbed
core is a `PosSymOp` (`relOp`), so its Friedrichs extension is a positive
self-adjoint realization (`relOp_isPositiveSelfAdjointExtension`), its domain
lies in the free form domain (`friedrichsDomain_relOp_le_formDomain`), and it is
the *unique* such extension (`relOp_friedrichs_unique`). What is not claimed is
essential self-adjointness of the perturbed core on `P.dom`: that is strictly
stronger, and false in general — with `B = 0` and `P` the minimal `−d²` on an
interval, `P.dom` holds a two-dimensional deficiency space. KLMN supplies the
form sum, not a core.

```
#check @BookProof.OSReconstruction.formNorm_sq_polymer
#check @BookProof.OSReconstruction.formNorm_le_polymer
#check @BookProof.OSReconstruction.formNorm_polymer_le
#check @BookProof.OSReconstruction.formDomain_polymerOp_le
#check @BookProof.OSReconstruction.formDomain_le_polymerOp
#check @BookProof.OSReconstruction.formDomain_polymerOp_eq
#check @BookProof.OSReconstruction.FormRelativePerturbation
#check @BookProof.OSReconstruction.relFormNorm_le
#check @BookProof.OSReconstruction.relFormNorm_ge
#check @BookProof.OSReconstruction.relFormDomain_eq
#check @BookProof.OSReconstruction.relOp_isPositiveSelfAdjointExtension
#check @BookProof.OSReconstruction.friedrichsDomain_relOp_le_formDomain
#check @BookProof.OSReconstruction.relOp_friedrichs_unique
```

## A Model Gap, and Independence of the Regulator Schedule

`MulModel`'s multiplier `f` is a density, so a pointwise floor `δ ≤ f x` is the
model's spectral-gap input, and it produces a gap theorem rather than only a
transport statement. `norm_resolventMulModel_le_gap` bounds the resolvent,
`‖(λ + H)⁻¹‖ ≤ (λ + δ)⁻¹`; `norm_expFlow_le_gap` and `mulModel_expFlow_gap` turn
the same floor into `‖e^{−τH} y‖ ≤ e^{−δτ} ‖y‖` and a `FlowGapOn` for the
exponential flow; `mulModel_os_gap` carries that gap to the reconstructed flow
through `flowGap_bridge_iff`, and `mulModel_densityGap` bundles all four. When
the density is strictly positive everywhere, `limitProjection_eq_zero` and
`limitMulL2_eq_zero` say the limit projection and the limit multiplier
vanishes — the gap is maximal, not merely positive.

Regulator independence is a statement about limits that are already known to
exist, and it is proved in that form. Given a convergent sequence in a Hausdorff
space, every cofinal subsequence converges to the same point
(`cofinal_subseq_same_limit`, with `tendsto_subseq` and `subseq_limit_eq` as the
two halves), so a limit obtained from one regulator schedule cannot differ from
one obtained from another. On the multiplier flow the same holds along any
unbounded time sequence: `flow_tendsto_along_times` and
`flow_times_subseq_independent` show that every such sequence selects
`limitProjection D`. Schedules themselves are directed: `HorizonSchedule.refine`
enlarges the horizon at or above a requested scale (`horizon_le_refine`),
`exists_common_refinement` puts any two schedules under a third, and
`exists_schedule_realizing` realizes any target scale at all. Grade-local tent
data are therefore schedule-free — `tentPoly_schedule_independent` and
`tentNormSq_schedule_independent` prove the tent polynomial and its norm agree at
every horizon that carries the grade. Existence of the continuum limit remains
the open input, but the next section shows how little of it is actually missing:
for a bounded family, independence *is* existence.

```
#check @BookProof.OSReconstruction.norm_resolventMulModel_le_gap
#check @BookProof.OSReconstruction.norm_expFlow_le_gap
#check @BookProof.OSReconstruction.mulModel_expFlow_gap
#check @BookProof.OSReconstruction.mulModel_os_gap
#check @BookProof.OSReconstruction.limitProjection_eq_zero
#check @BookProof.OSReconstruction.mulModel_densityGap
#check @BookProof.OSReconstruction.cofinal_subseq_same_limit
#check @BookProof.OSReconstruction.flow_tendsto_along_times
#check @BookProof.OSReconstruction.ContinuumManifest.exists_common_refinement
#check @BookProof.OSReconstruction.ContinuumManifest.tentPoly_schedule_independent
#check @BookProof.OSReconstruction.ContinuumManifest.exists_schedule_realizing
```

## Existence, Not Just Independence

The independence statements above are one-directional, and the gap they leave is
narrower than it looks. A real family bounded in an interval $`[a, b]` has a
cluster point by compactness (`IsCompact.tendsto_subseq`), so if its cofinal
subsequences never disagree, the cluster point is a limit:
`tendsto_of_unique_subseq_limit` turns boundedness plus agreement of all the
subsequential limits into convergence, and
`exists_tendsto_of_cofinal_subseq_unique` states the same without naming the
limit — a bounded family whose cofinal subsequences never disagree converges,
and the limit lies in $`[a, b]`. So for such a family the open half of `C6`/`C9`
is not "add convergence" but "add the bound".

Neither hypothesis can be dropped, and the two witnesses are explicit. The
alternating family `altSeq` is bounded and has two cluster points, `0` along the
even indices and `1` along the odd ones (`altSeq_two_cluster_points`), and it has
no limit (`altSeq_not_tendsto`): boundedness alone does not suffice. The
identity family `n ↦ n` has no convergent cofinal subsequence at all, so the
uniqueness hypothesis holds vacuously, and it has no limit either
(`natCast_not_tendsto`): agreement alone does not suffice.

The schedule family itself is vector-valued, so the statement is carried to an
arbitrary space. Boundedness in `[a, b]` is compactness in disguise, and a
bounded set need not be relatively compact outside finite dimensions, so the
general form assumes a compact `K`: `tendsto_of_unique_subseq_limit_compact` and
`exists_tendsto_of_cofinal_subseq_unique_compact` are the two scalar theorems
with `[a, b]` replaced by `K`, and the scalar versions are recovered from
`isCompact_Icc`. In a complete space the hypothesis the corpus actually supplies
is enough on its own: a Cauchy family's range is totally bounded, its closure is
compact, and `tendsto_of_cauchy_of_unique_subseq_limit` concludes convergence
from `CauchySeq` plus agreement of the subsequential limits. That is the shape
of `C6Certificate.cauchy`, so the interacting schedule limit would follow from
the certificate and the regulator-independence input alone.

What remains open for the interacting schedule family is exactly its bound —
or, equivalently, the summability of its increments — not a separate
convergence theorem.

```
#check @BookProof.OSReconstruction.tendsto_of_unique_subseq_limit
#check @BookProof.OSReconstruction.exists_tendsto_of_cofinal_subseq_unique
#check @BookProof.OSReconstruction.tendsto_of_unique_subseq_limit_compact
#check @BookProof.OSReconstruction.exists_tendsto_of_cofinal_subseq_unique_compact
#check @BookProof.OSReconstruction.tendsto_of_cauchy_of_unique_subseq_limit
#check @BookProof.OSReconstruction.c6Certificate_tendsto_of_unique_subseq_limit
#check @BookProof.OSReconstruction.altSeq_two_cluster_points
#check @BookProof.OSReconstruction.altSeq_not_tendsto
#check @BookProof.OSReconstruction.natCast_not_tendsto
```

## An Interchange Guard: Excitation Mass Versus Vacuum Gap

Two energies are routinely conflated, and `cftproof.md` (C9, and `softmodes.md`
U0) forbids the interchange. An *inner excitation mass* is a spacing above a
ground energy `E₀` that may be negative; the *outer-vacuum gap* is a positive
lower bound on the entire inner spectrum. The guard is proved on the smallest
inner space that exhibits the difference: ground energy `−1` and excited energy
`M − 1`, so the excitation mass is exactly `M` (`excitation_mass`) and every
normalized excited vector lies above the ground when `M > 0`
(`ground_lt_excited`). Yet no `δ > 0` bounds that inner space below
(`not_uniformly_positive`): the ground vector has energy `−1`, so the vacuum at
`0` is not the bottom of the spectrum (`vacuum_not_bottom`).
`excitation_mass_not_outer_gap` states both halves for the same Hamiltonian, so
the implication is refuted by a spectrum rather than by a syntactic pair of
propositions; the converse is available and is what the gap hypothesis actually
supplies — a positive floor leaves no state below the vacuum
(`positive_bottom_has_no_negative_state`).

The second half of the guard concerns the shift `c I` inside the inner
Hamiltonian. Read on the one-particle sector it is `c` times the number
operator, not `c` times the identity: the vacuum energy stays `0`
(`guardShiftedEnergy_vacuum`) while every one-particle energy moves by `c`
(`guardShiftedEnergy_ground`, `shift_is_the_only_mover`), so the two sectors
provably move differently (`shift_sector_dependent`). A positive one-particle
energy can therefore be bought by taking `c > 1` (`manufactured_gap`), which is
exactly why U0 forbids using the shift to supply the outer-vacuum gap: the
resulting gap belongs to a different operator, not to the model.

```
#check @BookProof.OSReconstruction.excitation_mass
#check @BookProof.OSReconstruction.ground_lt_excited
#check @BookProof.OSReconstruction.not_uniformly_positive
#check @BookProof.OSReconstruction.vacuum_not_bottom
#check @BookProof.OSReconstruction.excitation_mass_not_outer_gap
#check @BookProof.OSReconstruction.positive_bottom_has_no_negative_state
#check @BookProof.OSReconstruction.shift_sector_dependent
#check @BookProof.OSReconstruction.guardShiftedEnergy_vacuum
#check @BookProof.OSReconstruction.shift_is_the_only_mover
#check @BookProof.OSReconstruction.manufactured_gap
```

## Clustering Pins the Vacuum: Phase Uniqueness as a Criterion

The 06g audit listed four absences; three were closed by the resolvent, gap and
guard sections above. The fourth — *no phase-uniqueness statement for the
reconstruction* — is a question that has exactly one direction the OS framework
can decide. A phase keeps an invariant vacuum: an observable $`F` fixed by the
Euclidean flow at every nonnegative time (`Invariant T F`). Two phases with
distinct vacua therefore differ by a *second* invariant observable, and
clustering decides whether such an observable can have positive norm.

The argument is one line of spectral reasoning. Clustering bounds
$`\|T_\tau F\|` by $`\sqrt{C} e^{-m\tau}\|F\|` off the vacuum, and an invariant
`F` makes the left-hand side `\|F\|` for every $`\tau`. Letting
$`\tau \to \infty` at a positive rate leaves `\|F\| \le 0`, with no smallness
assumption on `C`:

```
#check @BookProof.OSReconstruction.Invariant
#check @BookProof.OSReconstruction.osNorm_eq_zero_of_invariant
```

Read in the physical Hilbert space, that is the uniqueness statement itself:
two centred invariant observables differ by an element of the radical `𝔑`, so
they name the same vector of `𝔄/𝔑` (`invariant_sub_mem_radical`). The
contrapositive is the phase-mixture obstruction a clustering theory cannot
have: a second centred invariant observable of positive OS norm excludes
clustering at every positive rate (`not_schwingerClustering_of_second_vacuum`).
A theory that keeps two invariant vacua is therefore not clustering; a
theory whose Schwinger functions cluster has one vacuum in the OS sense.

```
#check @BookProof.OSReconstruction.invariant_sub_mem_radical
#check @BookProof.OSReconstruction.not_schwingerClustering_of_second_vacuum
```

The statement is not vacuous, and the model that shows it is deliberately
degenerate: the identity flow `idTimeTranslation` and the point-evaluation
state `evalZeroLF`. Its OS form is rank one, so the connected two-point
function vanishes identically and clustering holds at *every* rate with
constant `0` (`evalZero_clustering`); then the criterion's conclusion is the
true one there, since a centred observable of that state already has zero OS
norm (`evalZero_no_second_vacuum`).

```
#check @BookProof.OSReconstruction.idTimeTranslation
#check @BookProof.OSReconstruction.evalZero_clustering
#check @BookProof.OSReconstruction.evalZero_no_second_vacuum
```

The implication is one-way, and the other direction is now a theorem rather
than a remark. On the multiplier model with counting measure on `ℕ` and the
density `0` at the single atom `0` and `1/(n+1)` elsewhere, the flow's fixed
space is read pointwise by `ae_count_nat`, and it is exactly the line of the
atom: `slowFlow_eq_iff` says fixed iff vanishing off `0`, and
`slowFlow_invariant_eq_of_apply_zero` says an invariant class is determined by
its value at `0`. The rates `1/(n+1)` have infimum `0`, so no positive
exponential rate bounds the flow at all: the atom `N` is a unit vector
(`norm_slowAtom`) scaled by `e^{−τ/(N+1)}` (`slowFlow_slowAtom`), which beats
`C e^{−mτ}` once `1/(N+1) < m`, and `slowFlow_no_flowGap` turns that into the
negation of `FlowGapOn` for every `m > 0` and every constant. A one-dimensional
invariant vacuum is therefore compatible with arbitrarily slow decay, and
uniqueness alone does not give clustering.

```
#check @BookProof.OSReconstruction.ae_count_nat
#check @BookProof.OSReconstruction.slowFlow_eq_iff
#check @BookProof.OSReconstruction.slowFlow_invariant_eq_of_apply_zero
#check @BookProof.OSReconstruction.slowFlow_no_flowGap
```

The boundary is the one the corpus keeps repeating: this is the *criterion*,
not the input. Clustering is the Euclidean mass-gap estimate (item 5(d)
below), so the theorem says that a proof of clustering would also settle
uniqueness, not that either is proved for an interacting model. The witness
above closes the converse, so the criterion is an implication and not an
equivalence. And it does not say which phase a regulator family selects —
that is the regulator-independence question, settled in its subsequence form,
and (for a bounded family) equivalent to existence; `phase_unique_not_forced`
remains the record that completion and OS reconstruction alone force neither
uniqueness nor a gap.

The finite-`N` weighted reflection-positivity slice (H3 / CF1 P3) builds the uniformly
scheduled two-sided slab: `weightedSlabMeasure` is a `fkWeightedMeasure` whose half weight
combines the half-chain Mehler density `halfDensity` and the half Strang weight
`halfStrangWeight`.  `strangWeight_slabSeq` proves the exact Dyson–Lieb–Simon factorization
of the full `2(M+1)`-step Strang weight across the middle slice, and
`weightedSlabMeasure_eq_withDensity_strangWeight` records it as the density of the assembled
slab path.  `finiteN_weighted_OS` is then the finite-`N` OS inequality for one-half
observables, with `uniformSlabRho` naming the fixed schedule `exp(−T/N)`.  The half-chain
density is normalized to `1` by `halfDensity_integral` (`integrable_halfDensity` records
integrability in the half variables).  When `V` is bounded below by `m`, the Gaussian
normalization gives an explicit bound on the half weight; `finiteN_weighted_OS_of_bounded`
therefore proves the OS inequality for every measurable observable bounded by `C` without
extra integrability assumptions, and `finiteN_weighted_OS_bounded_combination` gives the
finite-`N` OS quadratic form for finite linear combinations of bounded observables.  The
continuum passage to `mu_T^V` and the `Fields.Slabs` Gram bound remain open.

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
   dynamically rather than taking it as an input — the phase-uniqueness section
   shows what that input would buy (a unique invariant vacuum) and, conversely,
   that uniqueness alone buys no rate — not that either holds for a model; and
   (e) the spectral theorem
   and Borel functional calculus for the unbounded Osterwalder–Schrader transfer
   generator. In `BookProof/ChapterSpectralPvm.lean` (cyclic case) and
   `BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean` together with
   `ChapterBorelFunctionalCalculus.lean` (general non-cyclic bounded normal
   operators and bounded $`L^\infty(\mu)` Borel calculus, lifted to unbounded
   self-adjoint generators via the Cayley transform in
   `BookProof/Phi4/ChapterScalarSpectralPvm.lean`), the bounded projection-valued
   measure is constructed; bridging an unbounded symmetric `LinearPMap` transfer
   generator to a self-adjoint spectral measure for `KallenLehmannModel` remains open.

```
#check @BookProof.ChapterSpectralPvm.spectralPvm
#check @BookProof.ChapterSpectralPvmGeneral.spectralPvmGeneral
```
