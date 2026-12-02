import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Collapse Keeps Quantum Mechanics a Probability Theory" =>
%%%
tag := "collapse-kolmogorov"
%%%

# Orientation and Status

:::paragraph
The second chapter of Part III answers the standard objection to the ensemble
reading — that quantum mechanics is a non-commutative generalization of
probability theory — and shows instead that wave-function collapse keeps quantum
mechanics an ordinary (Kolmogorov) probability theory. Read it after
{ref "deterministic-transformations"}[the symmetries-and-determinism chapter] and
alongside {ref "probability-clock"}[the probability clock] from Part II; the
contrast with Gleason's theorem at the end marks where this programme diverges
from mainstream Hilbert-space foundations.
:::

:::paragraph
The route: the apparent non-commutativity of position and momentum projections,
why the state of a collapsed ensemble is diagonal, why measuring momentum changes
the ensemble rather than violating Kolmogorov probability, wave-function collapse
as a recursion of two-dimensional real maps (with the rank-two projector
correction in $`n` dimensions), and the contrast with Gleason's theorem (both in
$`\mathbb{R}^2` and over $`\mathbb{C}^2`).
:::

:::paragraph
The formal proofs live in `BookProof/ChapterCollapseDiagonal.lean`,
`BookProof/ChapterEulerDensityMatrix.lean`,
`BookProof/ChapterEulerGenericDensity.lean`, `BookProof/ChapterGleason2D.lean`,
and `BookProof/ChapterGleasonPureMixed.lean`. All finite-dimensional matrix
identities and the two-dimensional real Gleason contrast are formally proved;
the infinite-dimensional reading for continuous position and momentum
projections and Gleason's full theorem in dimension $`\ge 3` remain background
context.
:::

# The Apparent Non-Commutativity

:::paragraph
It is often claimed that quantum mechanics is a *non-commutative generalization
of probability theory*. The standard evidence looks compelling: the projection
$`P_X` onto a region of space and the projection $`U P_p U^\dagger` onto a
region of momentum are diagonal in different bases, related by a Fourier
transform $`U`, so they do not commute. Since an experimenter can choose to
measure either position or momentum, the algebra of events looks
non-commutative.
:::

:::paragraph
The manuscript's thesis is that this non-commutative appearance is an artifact of
*forgetting the collapse*. Once the physical transformation and collapse are
recorded, every actual measurement sees a single commutative (diagonal) algebra,
and quantum mechanics stays inside Kolmogorov probability theory.
:::

# The State of an Ensemble Is Diagonal

:::paragraph
The state of a statistical ensemble is an expectation functional
$`E(A) = \mathrm{tr}(\rho A)` on operators, where $`\rho` is self-adjoint with
$`\mathrm{tr}\,\rho = 1`. Immediately after a measurement in a basis, the
wave-function has collapsed, so $`\rho` is *diagonal* in that basis. The
defining consequence of diagonality is that off-diagonal coherence vanishes in
expectations:
:::

$$`E(O) = \mathrm{tr}(\rho\, O) = 0 \qquad \text{for every operator } O \text{ with null diagonal.}`

:::paragraph
Indeed, if $`\rho_{ij} = 0` for all $`i \neq j`, then
$`\mathrm{tr}(\rho O) = \sum_i \rho_{ii} O_{ii}`, so only the diagonal of $`O`
survives:
:::

```
#check @BookProof.ChapterCollapseDiagonal.trace_diag_nullDiag_zero
#check @BookProof.ChapterCollapseDiagonal.trace_diagonal_mul_diag
```

:::paragraph
The first theorem says that a diagonal $`\rho` pairs to zero with any
null-diagonal operator; the second says that for diagonal $`\rho` and diagonal
$`D`, the expectation reduces to the classical weighted sum
$`\sum_i \rho_{ii} D_{ii}`. *The off-diagonal coherence part is invisible to a
collapsed ensemble.*
:::

# Measuring Momentum Changes the Ensemble

:::paragraph
Now suppose we want the probability that the system lies in a momentum region
$`p`. We cannot read that probability off the position-collapsed ensemble $`E`
without changing the physical setup; we must apply the unitary transformation
$`U` connecting the position and momentum bases and then collapse in the
momentum basis. The result is a *new* ensemble $`E_U`, diagonal in the momentum
basis, acting on operators $`D` diagonal in that basis by
:::

$$`E_U(D) = \mathrm{tr}(\rho_U D) = \mathrm{tr}(\rho\, U D\, U^\dagger) = E(U D\, U^\dagger).`

:::paragraph
For any operator $`O` with null diagonal in the momentum basis, the post-measurement
collapse gives $`E_U(O) = 0`. Thus
:::

$$`E_U(P_p) = E(U P_p U^\dagger)`

:::paragraph
is a genuine Kolmogorov probability — for the *new* ensemble $`E_U`, not for
$`E`. A physical transformation separates the two ensembles. Without the
collapse we would instead assign $`E_U(O) = E(U O U^\dagger) \neq 0` to
null-diagonal operators, and a single state would assign values to a
non-commutative algebra. *Collapse is what prevents this*: every measurement
probes a single commutative (diagonal) subalgebra.
:::

# The Collapse Is a Recursion of Two-Dimensional Maps

:::paragraph
In wave-function coordinates, this collapse has an explicit matrix formula
already introduced in Part II ({ref "probability-clock"}[the probability clock
chapter]). For the two-state wave-function $`\Psi(t) = (\cos t, \sin t)`, the
rank-one projector $`\rho(t) = \Psi(t)\Psi(t)^\top` can be written in Euler
form using the diagonal generator $`Z` and the skew-symmetric generator $`J`:
:::

$$`Z = \frac{1}{2}\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad J^2 = -\mathbf{1}.`

:::paragraph
Notice the sign relation to {ref "probability-clock"}[the probability clock]:
there the state rotation generator is
$`J_{\mathrm{rot}} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` (so
$`e^{a J_{\mathrm{rot}}}\Psi(t) = \Psi(t+a)`), whereas the density-matrix
generator $`J = l_0 l_1^\top - l_1 l_0^\top = -J_{\mathrm{rot}}` gives
$`Z J = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}` with a
positive off-diagonal entry. With this sign convention,
:::

$$`\rho(t) = \Psi(t)\Psi(t)^\top = \frac{1}{2}\,\mathbf{1} + Z\,\big(\cos 2t\,\mathbf{1} + \sin 2t\, J\big).`

:::paragraph
(Equivalently, in terms of $`J_{\mathrm{rot}}`, the last term carries a minus
sign, $`-\sin 2t\, Z J_{\mathrm{rot}}`.) Deleting the $`J`-proportional term
sets the off-diagonal entries to zero and leaves the classical diagonal
distribution $`\operatorname{diag}(\cos^2 t, \sin^2 t)` — the matrix analogue of
taking the real part of $`\cos 2t + J\sin 2t`:
:::

```
#check @BookProof.ChapterEulerDensityMatrix.density_euler
#check @BookProof.ChapterEulerDensityMatrix.density_collapse
#check @BookProof.ChapterEulerDensityMatrix.Jdens_sq
```

:::paragraph
The programme lifts this two-state formula to $`d` dimensions (and to a
countable partition) by building the real wave-function *recursively* via Euler
angles $`v_k = \cos\theta_k\, l_k + \sin\theta_k\, v_{k+1}`, where $`l_k` and
$`v_{k+1}` are orthonormal unit vectors in $`\mathbb{R}^d` (so $`\dagger`
coincides with transpose $`\top`). In dimension $`d > 2`, however, the
two-dimensional subspace $`\mathrm{span}\{l_k, v_{k+1}\}` does not fill the
whole space. The identity operator *on that subspace* is the rank-2 orthogonal
projector $`l_k l_k^\dagger + v_{k+1} v_{k+1}^\dagger`, and the subspace
imaginary unit is $`J_k = l_k v_{k+1}^\dagger - v_{k+1} l_k^\dagger`. With this
rank-2 projector replacing $`\mathbf{1}`, the exact generic Euler identity holds
in every dimension $`d`:
:::

$$`v_k v_k^\dagger = \frac{1}{2}\big(l_k l_k^\dagger + v_{k+1} v_{k+1}^\dagger\big) + \frac{1}{2}\big(l_k l_k^\dagger - v_{k+1} v_{k+1}^\dagger\big)\big(\cos 2\theta_k\,\mathbf{1} + \sin 2\theta_k\, J_k\big),`

:::paragraph
where $`J_k` squares to minus the rank-2 subspace projector:
:::

$$`J_k^2 = -\big(l_k l_k^\dagger + v_{k+1} v_{k+1}^\dagger\big).`

:::paragraph
Only when $`d = 2` does $`l_k l_k^\dagger + v_{k+1} v_{k+1}^\dagger` equal the
full identity matrix $`\mathbf{1}`. Collapse at level $`k` removes the
$`J_k`-proportional term $`\frac{1}{2}\sin 2\theta_k\,(l_k l_k^\dagger - v_{k+1} v_{k+1}^\dagger)J_k`,
leaving the diagonal conditional-probability recursion
$`\cos^2\theta_k\, l_k l_k^\dagger + \sin^2\theta_k\, v_{k+1} v_{k+1}^\dagger`,
with $`P(k \mid k\text{ or above}) = \cos^2\theta_k`. Iterating across levels
produces the standard chain rule on a single commutative algebra:
:::

$$`P(n) = \Big(\prod_{k=1}^{n-1} P\big((k{+}1\text{ or above}) \mid (k\text{ or above})\big)\Big)\, P(n \mid n\text{ or above}).`

```
#check @BookProof.ChapterEulerGenericDensity.eulerVec
#check @BookProof.ChapterEulerGenericDensity.outer_eulerVec
#check @BookProof.ChapterEulerGenericDensity.Jgen_sq
#check @BookProof.ChapterEulerGenericDensity.density_euler_generic
#check @BookProof.ChapterEulerGenericDensity.density_collapse_generic
#check @BookProof.ChapterEulerGenericDensity.density_idempotent
#check @BookProof.ChapterEulerGenericDensity.conditional_probability_at
#check @BookProof.ChapterEulerGenericDensity.product_probability
```

:::paragraph
Thus the collapse of a wave-function in arbitrary finite dimension is a nested
recursion of the two-dimensional map from {ref "probability-clock"}[the
probability clock]. All non-commutativity lives in the discarded $`J_k`
coherence terms; every measurement records only the commuting conditional
probabilities along the diagonal.
:::

# Contrast with Gleason's Theorem

:::paragraph
This parametrization result resembles Gleason's theorem, yet differs from it at
the decisive point. Gleason's theorem (in Hilbert spaces of dimension $`\ge 3`)
states that every probability measure defined simultaneously on *all*
(non-commuting) projections is represented by a *density matrix* — in general a
*mixed* state. Our parametrization assigns a *wave-function* (a pure state) to
any single *commuting* family of projections.
:::

:::paragraph
The contrast is already sharp in the smallest non-trivial *real* example,
dimension two over $`\mathbb{R}`. Consider the two non-commuting rank-one
projections
:::

$$`P_1 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad Q = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}.`

:::paragraph
For any real vector $`v = (v_0, v_1) \in \mathbb{R}^2` with $`v_0^2 + v_1^2 = 1`,
the pure state $`\rho = v v^\top` gives
$`\mathrm{tr}(\rho P_1) = v_0^2` and
$`\mathrm{tr}(\rho Q) = \frac{1}{2}(v_0 + v_1)^2`. Notice what happens when we
ask for the balanced values $`\mathrm{tr}(\rho P_1) = \tfrac12` and
$`\mathrm{tr}(\rho Q) = \tfrac12`:
:::

 * There is a real pure state realizing $`\mathrm{tr}(\rho P_1) = \tfrac12`,
   for example $`v = \frac{1}{\sqrt 2}(1, 1)` (which gives
   $`\mathrm{tr}(\rho Q) = 1 \neq \tfrac12`).
 * There is a (different) real pure state realizing
   $`\mathrm{tr}(\rho Q) = \tfrac12`, for example $`v = (1, 0)` (which gives
   $`\mathrm{tr}(\rho P_1) = 1 \neq \tfrac12`).
 * There is *no* *real* pure state realizing *both* simultaneously:
   $`v_0^2 = \tfrac12` together with $`v_0^2 + v_1^2 = 1` forces
   $`v_0, v_1 \in \{\pm\tfrac{1}{\sqrt 2}\}`, so
   $`\tfrac12(v_0 + v_1)^2` can only be $`1` or $`0`, never $`\tfrac12`.
 * By contrast, the *mixed* state $`\rho = \tfrac12\,\mathbf{1}` satisfies both
   $`\mathrm{tr}(\rho P_1) = \tfrac12` and $`\mathrm{tr}(\rho Q) = \tfrac12`
   simultaneously.

```
#check @BookProof.ChapterGleason2D.P1_Q_noncomm
#check @BookProof.ChapterGleason2D.pure_realizes_P1
#check @BookProof.ChapterGleason2D.pure_realizes_Q
#check @BookProof.ChapterGleason2D.no_pure_state_both
#check @BookProof.ChapterGleason2D.mixed_state_both
#check @BookProof.ChapterGleasonPureMixed.pure_vs_mixed_gleason_contrast
#check @BookProof.ChapterGleasonPureMixed.exists_mixed_state_both
```

:::paragraph
The *real* qualifier is essential here. Over the complex field $`\mathbb{C}`,
the pure state $`\psi = \frac{1}{\sqrt 2}\begin{pmatrix} 1 \\ i \end{pmatrix}`
has density matrix
$`\rho = \psi\psi^\dagger = \frac{1}{2}\begin{pmatrix} 1 & -i \\ i & 1 \end{pmatrix}`,
which *does* satisfy both $`\mathrm{tr}(\rho P_1) = \tfrac12` and
$`\mathrm{tr}(\rho Q) = \tfrac12` (it is the $`+1` eigenstate of $`\sigma_y`,
equatorial between the $`z`-projector $`P_1` and the $`x`-projector $`Q`).
However, adding a third non-commuting projection
$`R = \frac{1}{2}\begin{pmatrix} 1 & -i \\ i & 1 \end{pmatrix}` and asking for
$`\mathrm{tr}(\rho R) = \tfrac12` as well immediately restores the obstruction
over $`\mathbb{C}`: no Bloch unit vector can be orthogonal to all three axes, so
only the mixed state $`\rho = \tfrac12\mathbf{1}` remains.
:::

:::paragraph
The structural lesson is the same in both cases: a single *wave-function* (pure
state) reproduces the probabilities of any *one* commuting family of events —
which is all any collapsed measurement ever sees. A *density matrix* (mixed
state) is needed only when one tries to assign probabilities to non-commuting
observables simultaneously without collapse. Gleason's theorem governs the
uncollapsed non-commutative problem; wave-function collapse keeps the
measurement statistics inside Kolmogorov probability.
:::

# Summary

 * A collapsed ensemble is diagonal in the measurement basis: it assigns zero
   to every null-diagonal operator, so it sees only a single commutative algebra
   of events.
 * Measuring a complementary observable applies a physical transformation $`U`
   and a new collapse, yielding a *new* diagonal ensemble $`E_U` rather than a
   non-commutative probability state.
 * In wave-function coordinates, collapse at level $`k` deletes the
   $`J_k`-proportional term in the rank-2 subspace identity
   $`v_k v_k^\dagger = \tfrac12(l_k l_k^\dagger + v_{k+1}v_{k+1}^\dagger) + \tfrac12(l_k l_k^\dagger - v_{k+1}v_{k+1}^\dagger)(\cos 2\theta_k\,\mathbf{1} + \sin 2\theta_k\, J_k)`,
   where $`J_k^2 = -(l_k l_k^\dagger + v_{k+1}v_{k+1}^\dagger)`.
 * No *real* $`2\times 2` pure state realizes $`\mathrm{tr}(\rho P_1) = \tfrac12`
   and $`\mathrm{tr}(\rho Q) = \tfrac12` together (`no_pure_state_both`); over
   $`\mathbb{C}`, $`\frac{1}{\sqrt 2}(1, i)` realizes those two, while a third
   projection $`R` restores the obstruction, leaving the mixed state
   $`\tfrac12\mathbf{1}`.
 * Wave-function collapse is thus the mechanism that keeps quantum mechanics a
   Kolmogorov probability theory — a generalization of statistical mechanics,
   not of probability.
