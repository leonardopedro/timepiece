import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Conditional Probability Is Parametrized by a Unitary" =>
%%%
tag := "conditional-unitary"
%%%

# Orientation and Status

:::paragraph
This chapter separates two levels that are easy to conflate. The finite-dimensional
Gram--Schmidt/SVD construction is proved and is the main algebraic result here,
alongside the dynamics-based construction on finite and infinite lattices and on
arbitrary measure spaces (`BookProof.ChapterBornMeasure`). The manuscript's full
statement for arbitrary standard measure spaces requires additional measurability,
tensor-product, and disintegration infrastructure; the cited finite and bounded
results should therefore be read as a verified core, not as that complete
infinite-dimensional theorem.
:::

:::paragraph
In the tour this chapter is the bridge from probability to physics: the
finite-dimensional core of the book's commutative Wigner theorem, where a
*joint* probability is parametrized by a unitary operator rather than by
angles. It follows the three parametrization chapters
({ref "probability-clock"}[the clock], {ref "born-reproduces"}[$`n` outcomes],
{ref "born-fiber"}[the fiber]) and precedes
{ref "stern-gerlach"}[the Stern–Gerlach application] that closes the part.
:::

:::paragraph
The route: unitary inference and why basis changes tame wide priors, the
commutative Wigner question, a joint probability as a wave-function (with a
worked $`2\times 2` Gram–Schmidt example), the converse from an operator, the
Hilbert–Schmidt kernel bound, the singular-value expansion, marginal and
conditional probabilities, the concrete Pauli–Grover rotation, what is verified
versus infinite-dimensional, the dynamics-based unitary on lattices and measure
spaces, and a pointer to the unbounded Stone and spectral theorems.
:::

:::paragraph
The verified algebraic core lives in `BookProof/ChapterJointUnitary.lean`,
`BookProof/ChapterKernelBound.lean`, `BookProof/ChapterB3.lean`,
`BookProof/ChapterB3b.lean`, `BookProof/PauliGrover/ChapterConditional.lean`,
`BookProof/Density/ChapterDensityMarginalConditional.lean`,
`BookProof/PauliGrover/ChapterPauliGrover.lean`, and
`BookProof/ChapterSelectingEvents.lean`; the dynamical and measure-theoretic
bridge lives in `BookProof/ChapterContinuityUnitary.lean`,
`BookProof/ChapterContinuityUnitaryInfinite.lean`, and
`BookProof/ChapterBornMeasure.lean`; and the unbounded generator chain is
developed in {ref "stone-resolvent-chain"}[the Stone resolvent chapter].
:::

# Unitary Inference: Reversible Models and Basis Changes

:::paragraph
Before proving the parametrization theorem, why would anyone replace an ordinary
Bayesian likelihood with a unitary operator? Updating a state of knowledge in
light of new evidence — *probability updates* — generalizes Bayesian inference
whenever Bayes's rule is not directly applicable. In classical statistics, a
Bayesian model is a regular conditional probability (a Markov kernel) between
standard measure spaces, and concatenating several Bayesian models produces a
Markov process. Yet Markov processes are intrinsically *irreversible*: there is
an entropy ordering along which every continuous-time Markov process moves
monotonically.
:::

:::paragraph
The manuscript proposes instead *unitary inference*: build statistical models
from reversible quantum time-evolutions (unitary operators), concatenate several
reversible unitary models, and apply the Born rule followed by Bayes's rule only
to the final likelihood. Unitary inference is strictly more general than
classical Markov updating, yet fully compatible with Bayesian inference: given
any Bayesian model, prior, and data that yield a posterior via Bayes's rule,
there is a reversible unitary model producing the exact same posterior as a
function of the prior (constructed in the next section).
:::

:::paragraph
The decisive practical advantage of unitary inference over direct Bayesian
integration lies in *basis changes*. In Bayesian inference, a prior can be so
wide — spread across such a large sample space — that numerical integration
becomes intractable. At first sight, passing to unitary matrices appears to make
the problem worse, replacing a single integral by matrix multiplication.
However, in the Hilbert-space parametrization, *any* normalized prior
wave-function can be mapped to any other — in particular, to an extremely simple
canonical vector — by a unitary change of basis, which simultaneously conjugates
the unitary statistical models. Because only the *relation* between the unitary
model and the prior affects the readout, a prior that is intractably wide in one
basis becomes trivial in another. Approximation methods such as Monte Carlo,
neural networks, and variational inference can all be viewed in this formalism
as selecting a favorable basis and approximating (for instance by truncation) the
unitary model. Finally, reversible unitary models are not themselves a source of
entropy, though they faithfully propagate entropy from external sources because
they embed ordinary Bayesian updating.
:::

# The Question

:::paragraph
The Born rule ({ref "born-reproduces"}[the Born rule reproduces every
distribution]) parametrizes a single probability distribution by a wave-function:
$`p(x) = |\Psi(x)|^2`. The manuscript goes further. *Any joint probability density*
$`p(x,y)` between two standard measure spaces $`X, Y` can be written as
:::

$$`p(x,y) = |\mathcal{U}(y,x,0)|^2,`

:::paragraph
where $`\mathcal{U} : L^2(\mathbb{Z}) \to L^2(X \times Y)` is a *unitary* operator.
The book calls this "a commutative version of Wigner's theorem." Its consequence is
that any conditional probability measure in a standard measure space is parametrized
by a unitary operator — and therefore quantum processes are not exotic, they are
simply _more general_ than Markov processes. This chapter verifies the
finite-dimensional core of that statement, following the book's own proof: write the
joint density as a wave-function, build the unitary by Gram–Schmidt, bound the
wave-function as an operator, take its singular-value expansion, and read off the
marginal and conditional probabilities.
:::

# A Joint Probability Is a Wave-function

:::paragraph
Since $`p(x,y) \ge 0` and $`\sum_{x,y} p(x,y) = 1`, there is a normalized
wave-function $`\Psi \in L^2(X \times Y)` with $`|\Psi(x,y)|^2 = p(x,y)`: take
$`\Psi(x,y) = \sqrt{p(x,y)}`. The book then builds a unitary $`\mathcal{U}` whose
chosen column _is_ $`\Psi`, "through the Gram–Schmidt process." In finite dimension
this is the statement that every unit vector is a column of some unitary matrix —
extend it to an orthonormal basis:
:::

```
#check @BookProof.ChapterJointUnitary.exists_unitary_column
```

:::paragraph
Applying this to $`v(i) = \sqrt{p(i)}`, every finite probability distribution is the
squared modulus of a column of a unitary matrix:
:::

```
#check @BookProof.ChapterJointUnitary.exists_unitary_of_prob
```

:::paragraph
And in the book's exact two-space form: *every joint probability distribution*
$`p(x,y)` on a finite $`X \times Y` is $`|U|^2` on a column of a unitary matrix
indexed by $`X \times Y`:
:::

```
#check @BookProof.ChapterJointUnitary.exists_unitary_joint
```

# Worked Example: Gram–Schmidt Completion of a 2 × 2 Joint Table

:::paragraph
To see both the unitary column completion and the operator readout concretely,
take $`X = \{0, 1\}` and $`Y = \{0, 1\}` with the joint probability table
:::

$$`p(0,0) = \frac{16}{25}, \qquad p(0,1) = \frac{4}{25}, \qquad p(1,0) = \frac{1}{25}, \qquad p(1,1) = \frac{4}{25}.`

:::paragraph
The four entries are non-negative and sum to $`\frac{16+4+1+4}{25} = 1`. Ordering
$`X \times Y` as $`(0,0), (0,1), (1,0), (1,1)`, the square-root wave-function is
the unit vector $`u_0 = \Psi = \tfrac{1}{5}(4, 2, 1, 2)^\top \in \mathbb{C}^4`.
To extend $`u_0` to a $`4 \times 4` unitary matrix $`\mathcal{U}` via
Gram–Schmidt, take the remaining standard basis vectors $`e_1, e_2, e_3` and
subtract their projections onto previously constructed columns. In the first
step, subtracting $`\langle u_0, e_1\rangle u_0` from $`e_1 = (0,1,0,0)^\top`
gives
:::

$$`\tilde{u}_1 = (0,1,0,0)^\top - \frac{2}{25}(4,2,1,2)^\top = \frac{1}{25}(-8,\, 21,\, -2,\, -4)^\top,`

:::paragraph
whose inner product with $`u_0` vanishes ($`\frac{-32+42-2-8}{125} = 0`) and
whose squared norm is $`1 - (2/5)^2 = 21/25`; normalizing yields
$`u_1 = \frac{1}{5\sqrt{21}}(-8,\, 21,\, -2,\, -4)^\top`. Applying the same step
to $`e_2` and $`e_3` produces orthonormal vectors $`u_2, u_3`, and the matrix
$`\mathcal{U} = [u_0 \mid u_1 \mid u_2 \mid u_3]` is unitary with
$`|\mathcal{U}((x,y), 0)|^2 = p(x,y)` along column $`0`.
:::

:::paragraph
Rewriting the same amplitudes as a $`2 \times 2` matrix $`B : \mathbb{C}^2 \to \mathbb{C}^2`
with $`B_{y,x} = \Psi(x,y)` exposes the marginal and conditional structure
immediately:
:::

$$`B = \frac{1}{5}\begin{pmatrix} 4 & 1 \\ 2 & 2 \end{pmatrix}, \qquad B^\dagger B = \frac{1}{25}\begin{pmatrix} 20 & 8 \\ 8 & 5 \end{pmatrix}.`

:::paragraph
Here $`\operatorname{tr}(B^\dagger B) = \frac{20+5}{25} = 1`, the diagonal of
$`B^\dagger B` gives the $`X`-marginals $`p_X(0) = \frac{20}{25} = \frac{4}{5}`
and $`p_X(1) = \frac{5}{25} = \frac{1}{5}`, and dividing each column of $`p(x,y)`
by its marginal recovers the conditional distributions
$`p(0|0) = \frac{4}{5},\; p(1|0) = \frac{1}{5}` and
$`p(0|1) = \frac{1}{5},\; p(1|1) = \frac{4}{5}` — a binary symmetric channel
with crossover probability $`1/5`.
:::

# The Converse: an Operator Defines a Joint Probability

:::paragraph
The converse also holds, and it is the direction the book uses to define a
probability from an operator. Given any bounded operator $`B` with
$`\mathrm{tr}(B B^\dagger) = 1`, the squared modulus $`p(x,y) = |B(y,x)|^2` is a
genuine joint probability distribution:
:::

```
#check @BookProof.ChapterJointUnitary.sqAbs_isProb_of_frobenius_one
#check @BookProof.ChapterJointUnitary.frobenius_eq_trace
```

:::paragraph
So probability distributions and (trace-normalized) operators are two descriptions of
the same object. This is the algebraic backbone of the wave-function parametrization.
:::

# The Kernel Operator Is Bounded

:::paragraph
The book now views $`\Psi` as an *integral operator*
$`\Psi : L^2(X) \to L^2(Y)`, acting by
$`\Psi\{\Phi\}(y) = \int dx\, \Psi(x,y)\,\Phi(x)`. By Cauchy–Schwarz, this operator
is bounded, with operator norm at most the Hilbert–Schmidt norm of the kernel. In the
finite (discretized) model the kernel operator and its bound are explicit:
:::

```
#check @BookProof.KernelBound.kernelOp
#check @BookProof.KernelBound.kernel_row_bound
#check @BookProof.KernelBound.kernel_l2_bound
```

:::paragraph
In particular, when the kernel has $`L^2` norm at most $`1` — which holds for a
normalized wave-function — the operator is a *contraction*:
:::

```
#check @BookProof.KernelBound.kernel_contraction
```

:::paragraph
Boundedness is the prerequisite for the singular-value expansion: only a bounded
operator admits a polar decomposition.
:::

# The Singular-Value Expansion

:::paragraph
Because $`\Psi` is bounded, it admits a singular-value expansion (through the polar
decomposition) $`\Psi = W D U^\dagger`, with $`D \ge 0` diagonal and $`W, U` unitary.
In finite dimension this is the ordinary SVD, discharged by diagonalizing the
positive-semidefinite Gram matrix $`A^\dagger A` with the spectral theorem and taking
square roots of its eigenvalues:
:::

```
#check @BookProof.ChapterB3b.gram_svd
#check @BookProof.ChapterB3b.svd_completion
#check @BookProof.ChapterB3b.denseCore_svd
```

:::paragraph
The factor $`V` that appears before completion to the unitary $`W` is a
*partial isometry*: $`V^\dagger V` and $`V V^\dagger` are orthogonal projections,
and $`V V^\dagger V = V`:
:::

```
#check @BookProof.ChapterB3.IsPartialIsometry
```

:::paragraph
The book then changes the marginal from a fixed reference $`p_0 > 0` to an arbitrary
$`p`, using $`T p T^\dagger = W D U^\dagger (p/p_0) U D W^\dagger`. This
change-of-marginal identity is verified at the operator level:
:::

```
#check @BookProof.ChapterB3.conditional_operator_identity
```

# Marginal and Conditional Probability

:::paragraph
Finally the book reads the probabilities back off the operator. For a bounded
operator $`B`, the joint distribution is $`p(x,y) = |B(y,x)|^2`, the *marginal* is
the diagonal of the Gram matrix $`B^\dagger B`, and the normalization is the trace:
:::

```
#check @BookProof.ChapterConditional.pJoint
#check @BookProof.ChapterConditional.pMarg
#check @BookProof.ChapterConditional.pMarg_eq_diagBHB
#check @BookProof.ChapterConditional.trace_gram_eq_one
```

:::paragraph
When the marginal is positive, $`p(x) = \{B^\dagger B\}(x,x) > 0`, the
*regular conditional probability* $`p(y|x) = p(x,y)/p(x)` is defined, is
non-negative, and sums to one over $`y`:
:::

```
#check @BookProof.ChapterConditional.pCond
#check @BookProof.ChapterConditional.pCond_sum_one
```

:::paragraph
And the joint distribution factors as marginal times conditional, exactly as the book
parametrizes it, $`p(x,y) = p(y|x)\,p(x)`:
:::

```
#check @BookProof.ChapterConditional.pJoint_eq_cond_mul_marg
```

:::paragraph
The same marginal/conditional split is available for a *density matrix*. The
spectral decomposition $`\rho = U\,\mathrm{diag}(d)\,U^\dagger` has a diagonal
$`d` which is a probability distribution — the marginal of the initial state —
while the Born matrix $`\|U_{ij}\|^2` of the unitary is a *doubly stochastic*
conditional probability, and the final-state marginal is obtained from $`d` by
that conditional, $`\rho_{ii} = \sum_k \|U_{ik}\|^2 d_k`:
:::

```
#check @BookProof.DensitySpectral.bornKernel
#check @BookProof.DensitySpectral.bornKernel_row_sum
#check @BookProof.DensitySpectral.bornKernel_col_sum
#check @BookProof.DensitySpectral.density_diag_eq_kernel_apply
#check @BookProof.DensitySpectral.density_diag_isProbability
#check @BookProof.DensitySpectral.density_marginal_conditional
```

# A Concrete Parametrization: the Pauli–Grover Rotation

:::paragraph
The abstract theorem of this chapter — every conditional probability measure is
parametrized by a unitary operator — has a concrete finite-dimensional instance: the
Pauli–Grover rotation. For each training pair $`(i, f_i)` the generator acts as a
Pauli-$`X` rotation in the two-dimensional subspace $`\{|i,0\rangle, |i,f_i\rangle\}`
of input $`i`'s output space. At the ideal coupling $`a = 1` it is the exact swap,
so evolving $`|0\rangle` for time $`\tau = \pi/2` yields $`|f\rangle` up to an
unobservable global phase. The readout probability
$`p(f|i) = |\langle i,f|\,e^{-iH_{\mathrm{PG}}\pi/2}\,|i,0\rangle|^2 = 1` is therefore
a *deterministic* regular conditional probability — a perfect classifier on the
training pair.
:::

:::paragraph
The finite case $`X = Y = \mathrm{Fin}\,2` is formalized in
`BookProof.ChapterPauliGrover`. The swap `pauliX` is a unitary, so it is a valid
instance of the parametrization above; its column $`0` is the delta on output $`1`, so
the joint concentrates on $`(0,1)`, the marginal at input $`0` is $`1`, and the regular
conditional probability $`p(f|0)` is $`1`:
:::

```
#check @BookProof.ChapterPauliGrover.pauliX_unitary
#check @BookProof.ChapterPauliGrover.pauliX_rotates
#check @BookProof.ChapterPauliGrover.pauliX_parametrizes_delta
#check @BookProof.ChapterPauliGrover.pauliGrover_cond_one
#check @BookProof.ChapterJointUnitary.exists_unitary_joint
#check @BookProof.ChapterConditional.pCond
#check @BookProof.ChapterConditional.pJoint_eq_cond_mul_marg
```

:::paragraph
Two aspects of the full multi-input construction are explanatory prose rather than
formalized here: the imperfect rotation $`a < 1`, whose generator retains a small
$`|0\rangle` component, and the global assembly — summing the per-input generators
over the training set together with a $`\sqrt{N}`-weighted vacuum projector on the
unseen inputs and a Krylov starting vector $`v_0` for iterative evolution. The
module above formalizes the ideal $`a = 1` swap, which achieves 100% training
accuracy on the encoded pair.
:::

# What Is Verified and What Is Infinite-Dimensional

:::paragraph
Everything cited above is verified `sorry`-free, over *finite* index sets (the
discretized models used throughout `BookProof`). This is the concrete content of the
book's Gram–Schmidt, Cauchy–Schwarz, and singular-value arguments. The
manuscript states the result for arbitrary *standard* measure spaces, possibly with
continuous parts; the abstract measure-theoretic layer — the classification of
standard measure spaces, the identification of commutative von Neumann algebras with
$`L^\infty(X,\mu)`, and regular conditional probabilities via disintegration on a
standard Borel space — is the infinite-dimensional extension. Parts of that layer
are proved in `BookProof.ChapterSelectingEvents`: regular conditional probabilities
exist for any finite measure on a standard Borel space
(`exists_regular_conditional_probability`), singletons and finite sets are null in a
continuous space (`singleton_null_in_continuous`, `finite_set_null_in_continuous`),
every probability measure splits into a continuous and an atomic part
(`exists_continuous_atomic_decomposition`), and the finite type-$`\mathrm{I}_n` case
of the von Neumann classification is a theorem (`vonNeumann_abelian_classification_typeI`):
:::

```
#check @BookProof.ChapterSelectingEvents.exists_regular_conditional_probability
#check @BookProof.ChapterSelectingEvents.singleton_null_in_continuous
#check @BookProof.ChapterSelectingEvents.finite_set_null_in_continuous
#check @BookProof.ChapterSelectingEvents.exists_continuous_atomic_decomposition
#check @BookProof.ChapterSelectingEvents.selecting_events_not_rewriting_history
```

:::paragraph
The finite-dimensional algebraic core proved here is what makes the
parametrization work, and it is the part the book actually computes.
:::

# A Less Arbitrary Construction: the Unitary from the Dynamics

:::paragraph
The construction above builds the unitary $`\mathcal{U}` by completing the
wave-function $`\Psi = \sqrt p` to an orthonormal basis (Gram–Schmidt). That is
*correct* but *arbitrary*: the columns after the first are chosen by the completion,
not fixed by the probability data. The manuscript's field-theoretic formulation
supplies a construction that is *less arbitrary*, because the unitary is
*pinned down by the dynamics* rather than by a basis choice.
:::

:::paragraph
The point is the passage from a *function* to a *unitary*. A velocity field
$`v_t(x)` — a function on configuration space — determines a Hermitian generator by
the continuity (Weyl-symmetrized) prescription
:::

$$`\mathbf{H}_t = \tfrac12\bigl[\hat p\cdot v_t(\hat x) + v_t(\hat x)\cdot\hat p\bigr],`

:::paragraph
and hence a unitary $`\mathbf{U} = e^{i\mathbf{H}t}`. The unitary is *determined by
the function* $`v_t`; there is no free choice of extra columns. This
"function ↔ unitary" translation is the natural replacement for the
Gram–Schmidt completion: instead of arbitrarily extending a wave-function to a
unitary, one declares the *transition law* (a conditional probability) and lets the
dynamics build the unitary.
:::

# The Generalization: Conditional Probability and a Standard Hilbert Space

:::paragraph
The same construction generalizes to a *conditional probability* (a regular
conditional probability / Markov kernel) on continuous inputs, and it does so
without any Bochner-space machinery. Let $`p(y|x)` be a transition law from $`X` to
$`Z`, and let $`e_0 \in L^2(Z,\nu)` be a fixed *background* wave-function — for
concreteness the standard Gaussian state $`e_0(z) = \pi^{-1/4} e^{-z^2/2}`.
Form the joint space by the canonical tensor–product identification
:::

$$`L^2(X,\mu) \otimes L^2(Z,\nu) \;\cong\; L^2(X\times Z,\;\mu\times\nu).`

:::paragraph
Then $`\mathbf{H}` is a *standard* Hermitian operator on the scalar space
$`L^2(X\times Z)` — for instance a Schrödinger-type Hamiltonian
:::

$$`\mathbf{H} = -\tfrac12\,\Delta_z + V(x,z),`

:::paragraph
with $`x` acting as an external coordinate that modifies the potential felt by the
$`z` variable. Starting from the product wave-function $`\Psi_0(x,z) = f(x)\,e_0(z)`
and evolving by the unitary gives $`\Psi_1 = e^{i\mathbf{H}}\Psi_0`, and the
conditional probability is recovered by the *ordinary Born rule*:
:::

$$`P(x, B) = \int_B \bigl|\Psi_1(x,z)\bigr|^2\, d\nu(z).`

:::paragraph
This is the key simplification: no operator-valued inner products, no module
algebra. Any classical stochastic transition (regular conditional probability) is
simulated by an ordinary quantum system — a standard Hermitian $`\mathbf{H}` on a
standard $`L^2(X\times Z)`, a fixed background wave-function, and the Born rule.
The conditional probability ↔ unitary map of this chapter is thereby re-grounded in
standard quantum mechanics, and the arbitrary Gram–Schmidt completion is replaced
by a unitary that the dynamics determines.
:::

:::paragraph
The shift in viewpoint is the same one that makes the finite core of this chapter
honest: the Gram–Schmidt and SVD results record what *any* unitary must do with the
wave-function data; the dynamics-based construction records *which* unitary the
physics picks. Both are needed — the former is the algebraic backbone, the latter
the less-arbitrary physical selection.
:::

:::paragraph
The finite (discretized) form of this construction is formalized in
`BookProof.ChapterContinuityUnitary`, on the cyclic lattice with the
symmetric-difference momentum $`(\hat p\,\psi)_k = -\tfrac{i}{2}(\psi_{k+1} -
\psi_{k-1})`:
:::

```
#check @BookProof.ChapterContinuityUnitary.continuityHamiltonian
#check @BookProof.ChapterContinuityUnitary.continuityHamiltonian_hermitian
#check @BookProof.ChapterContinuityUnitary.momentum_mul_velocityOp_not_hermitian
#check @BookProof.ChapterContinuityUnitary.continuityUnitary
#check @BookProof.ChapterContinuityUnitary.continuityUnitary_unitary
#check @BookProof.ChapterContinuityUnitary.continuityUnitary_add
```

:::paragraph
The generator $`\mathbf{H} = \tfrac12(\hat p\,v + v\,\hat p)` is Hermitian, and the
unsymmetrized product $`\hat p\,v` is *not* — the Weyl symmetrization is exactly
what makes the generator an observable. The exponential $`\mathbf{U}_t =
e^{i t \mathbf{H}}` is then unitary and forms a one-parameter group, with no free
choice of columns anywhere: the function $`v` determines it.
:::

:::paragraph
The Born-rule recovery of the conditional probability, and the tensor–product
identification that keeps everything on the scalar space, are formalized as well:
:::

```
#check @BookProof.ChapterContinuityUnitary.bornRecover
#check @BookProof.ChapterContinuityUnitary.bornRecover_union
#check @BookProof.ChapterContinuityUnitary.bornRecover_univ
#check @BookProof.ChapterContinuityUnitary.condProb_of_continuity
#check @BookProof.ChapterContinuityUnitary.tensorIsom
#check @BookProof.ChapterContinuityUnitary.bornRecover_product_state
```

:::paragraph
`bornRecover` is $`P(x, B) = \sum_{z \in B} |\Psi_t(x,z)|^2`; it is nonnegative,
finitely additive, and of total mass $`1` (`bornRecover_univ`, a consequence of
unitarity alone). The capstone `condProb_of_continuity` packages this as a genuine
probability distribution on the lattice for *every* input $`x` — a Markov kernel
built from the dynamics rather than from a basis choice. `tensorIsom` is the finite
index-level identification $`L^2(X)\otimes L^2(Z)\cong L^2(X\times Z)`, and
`bornRecover_product_state` runs the recovery on a product initial state
$`\Psi_0(x,z) = f(x)e_0(z)`.
:::

:::paragraph
The same construction runs on the *infinite* lattice, with bounded operators on the
genuine Hilbert space $`\ell^2(\mathbb Z)` in place of matrices
(`BookProof.ChapterContinuityUnitaryInfinite`). The lattice translations are
unitaries, the symmetric-difference momentum and a bounded velocity field
$`v \in \ell^\infty(\mathbb Z)` are bounded self-adjoint operators, the
Weyl-symmetrized generator is again self-adjoint, and $`\mathbf{U}_t = e^{itH}` is
the Banach-algebra exponential of $`\ell^2(\mathbb Z)\to\ell^2(\mathbb Z)`:
:::

```
#check @BookProof.ChapterContinuityUnitaryInfinite.momentum_isSelfAdjoint
#check @BookProof.ChapterContinuityUnitaryInfinite.velocityOp_isSelfAdjoint
#check @BookProof.ChapterContinuityUnitaryInfinite.continuityHamiltonian_isSelfAdjoint
#check @BookProof.ChapterContinuityUnitaryInfinite.continuityUnitary_unitary
#check @BookProof.ChapterContinuityUnitaryInfinite.continuityUnitary_add
#check @BookProof.ChapterContinuityUnitaryInfinite.bornRecover_tsum_univ
#check @BookProof.ChapterContinuityUnitaryInfinite.condProb_of_continuity_infinite
```

:::paragraph
On the infinite lattice the Born recovery is *countably* additive: the total mass
$`\sum_{z\in\mathbb Z}|\Psi_t(z)|^2 = 1` is Parseval plus unitarity
(`bornRecover_tsum_univ`), and `condProb_of_continuity_infinite` packages it as a
probability distribution on $`\mathbb Z` for every input. What stays outside the
statement is unboundedness — the position and momentum operators of the continuum —
not infinite-dimensionality.
:::

:::paragraph
The discretization can be dropped entirely on the *probabilistic* side. On any
measure space $`(\alpha,\mu)` and for a state $`\Psi \in L^2(\mu)`, the Born
prescription $`P(B) = \int_B |\Psi|^2\,d\mu` is defined in
`BookProof.ChapterBornMeasure` as a *measure*, so countable additivity holds by
construction; it is a probability measure exactly when $`\Psi` is normalized, and it
is absolutely continuous with respect to $`\mu`:
:::

```
#check @BookProof.ChapterBornMeasure.bornMeasure
#check @BookProof.ChapterBornMeasure.lintegral_bornDensity
#check @BookProof.ChapterBornMeasure.isProbabilityMeasure_bornMeasure
#check @BookProof.ChapterBornMeasure.bornMeasure_absolutelyContinuous
#check @BookProof.ChapterBornMeasure.condProb_of_bounded_dynamics
```

:::paragraph
The capstone `condProb_of_bounded_dynamics` runs the whole construction on the
continuum: for a bounded self-adjoint generator $`H` on $`L^2(\mu)` and the unitary
group $`\mathbf{U}_t = e^{itH}`, the evolved state carries a Born law that is a
countably additive probability measure at every time, and it charges no
$`\mu`-null set. Thus countable additivity and integrability on arbitrary measure
spaces are completely proved for bounded generators; what remains is the
*unbounded* generator of the continuum.
:::

# Unbounded Generators and Stone's Theorem

:::paragraph
To pass from bounded lattice operators to continuum differential operators such as
$`-\tfrac12\Delta_z`, one must replace matrix exponentials by *unbounded*
self-adjoint generators defined on dense domains $`D \subseteq H`. In the
formal library, `BookProof.ChapterUnboundedPosition` verifies that the lattice
position operator $`\hat x\,\psi_k = k\,\psi_k` is densely defined, symmetric, and
genuinely self-adjoint on its natural domain, and generates the strongly continuous
unitary group $`e^{it\hat x}`; `BookProof.ChapterUnitaryTransport` proves that this
entire package — dense domain, self-adjointness, and Stone's derivative relation —
transports unchanged under any unitary equivalence $`W : H \to K`.
:::

:::paragraph
The general construction of the unitary flow $`e^{-itA}` for an arbitrary densely
defined self-adjoint operator $`A` (via resolvents and Yosida approximants,
`BookProof.ChapterStoneResolvent`, `BookProof.ChapterStoneSeparable`, and
`BookProof.StoneBridge`) is developed in detail in
{ref "stone-resolvent-chain"}[the Stone resolvent chapter], while
`BookProof.UnboundedSpectralModel` constructs the diagonalizing unitary over a
Hilbert sum of $`L^2(\mu_x)` spaces via the Cayley transform $`(A - i)^{-1}`:
:::

```
#check @BookProof.ChapterUnboundedPosition.adjointDomain_eq_mulDomain
#check @BookProof.ChapterUnitaryTransport.transport_isSelfAdjointOn
#check @BookProof.ChapterStoneSeparable.stoneEquiv
#check @BookProof.StoneBridge.exists_stone_flow_of_esa
#check @BookProof.UnboundedSpectralModel.unbounded_multiplication_model_separable
```

# Why This Matters Here

:::paragraph
This is the theorem that turns probability theory into quantum mechanics. A
conditional probability measure is parametrized by a unitary operator; a joint
probability is the squared modulus of a wave-function; the wave-function is a bounded
operator with a singular-value expansion; and the marginal and conditional
probabilities are read off its Gram matrix. None of this is a physical postulate — it
is the structure of probability itself, once we parametrize the simplex by the sphere.
The unitary time-evolution of
{ref "deterministic-transformations"}[the symmetry chapter] and the collapse of
{ref "collapse-kolmogorov"}[the collapse chapter] are both instances of this single
parametrization.
:::

# Summary

 * Unitary inference replaces irreversible Markov chains with reversible unitary
   models followed by the Born rule, allowing basis changes to simplify wide
   priors without changing the statistical model's predictions.
 * Every finite joint probability $`p(x,y)` is the squared modulus of a column of a
   unitary matrix (constructed by Gram–Schmidt on $`\sqrt{p}`), and conversely any
   operator with $`\mathrm{tr}(BB^\dagger) = 1` defines a joint distribution whose
   marginals are the diagonal of $`B^\dagger B` and whose conditionals factor as
   $`p(x,y) = p(y|x)\,p(x)`.
 * The Weyl-symmetrized continuity generator $`\mathbf{H} = \tfrac12(\hat p v + v\hat p)`
   determines a unitary dynamics without an arbitrary basis choice, yielding a
   genuine Born probability measure on finite lattices, $`\ell^2(\mathbb{Z})`, and
   general measure spaces, with unbounded generators handled via Stone's theorem.
