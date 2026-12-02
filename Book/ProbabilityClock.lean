import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Probability Clock and Euler's Formula" =>
%%%
tag := "probability-clock"
%%%

# Orientation and Status

:::paragraph
This chapter opens Part II — the wave-function parametrization — in its smallest
possible instance: two outcomes, one angle. Read it first even if you read
nothing else in this part; it introduces the oscillating-ball motivation, the
generator $`J^2 = -1`, Euler's formula as a matrix identity, and the singular
collapse matrix that later chapters reuse as a two-dimensional building block.
The finite matrix identities below are fully formalized; the interpretive claims
about collapse and the physical meaning of quantum mechanics remain explanatory,
not additional Lean theorems.
:::

:::paragraph
The route: the oscillating-ball analogy and the two-state system, the generator
that squares to minus one, Euler's formula as a matrix identity, why the
parametrization acts on the wave-function and not on the probability, the density
matrix and collapse, and why coherence is a feature of the parametrization
rather than a phenomenon.
:::

:::paragraph
The finite matrix identities live in `BookProof/ChapterProbabilityClockStochastic.lean`,
`BookProof/ChapterEulerStochastic.lean`, and
`BookProof/ChapterEulerDensityMatrix.lean`. {ref "born-reproduces"}[The next
chapter] lifts the construction from two outcomes to $`n` outcomes.
:::

# Motivation: The Oscillating Ball and the Two-State System

:::paragraph
Before introducing probabilities, consider a purely classical toy example from
the source manuscript: a ball oscillating in one dimension with position
$`x(t) = \cos t` (here $`t` is just an arbitrary parameter, called "time" for
pedagogical convenience, as in Fourier analysis). Suppose we want to advance
the parameter by $`a`, sending $`\cos t \mapsto \cos(t+a)`. Viewed on the
position $`x` alone, this transformation is *non-linear*: knowing only the
instantaneous coordinate $`x = \cos t` does not even tell us whether the ball is
moving left or right, so we cannot express $`\cos(t+a)` as a linear map on $`x`.
:::

:::paragraph
If we adjoin the ball's velocity coordinate — tracking the quadrature pair
$`(\cos t, \sin t)`, or equivalently the complex "wave-function"
$`q(t) = e^{it} = \cos t + i\sin t` whose real part is $`x = \operatorname{Re} q(t)`
— the obstacle disappears. Under this parametrization, a parameter shift becomes a
*linear* rotation:
:::

$$`q(t+a) = e^{ia}\, q(t).`

:::paragraph
To recover the observable position $`x(t+a)` after the shift, we take the real
part $`\operatorname{Re}(e^{ia} q(t))` *after* applying the linear translation
operator.
:::

:::paragraph
Of course, $`\cos t` can be negative and so has nothing to do with
probabilities. Yet the exact same idea linearizes a two-outcome probability
space. A probability distribution on two outcomes is a pair $`(p, 1-p)` with a
single number $`p \in [0,1]`. Replacing the real-part readout by squaring the
coordinates yields the *probability clock*:
:::

$$`\Psi(t) = (\cos t,\; \sin t), \qquad p = \cos^2 t, \quad 1-p = \sin^2 t.`

:::paragraph
For instance, $`t = 0` gives $`\Psi(0) = (1, 0)` (deterministic outcome $`1`);
advancing by $`a = \pi/4` reaches $`\Psi(\pi/4) = (1/\sqrt{2},\, 1/\sqrt{2})`
with fair-coin probabilities $`(1/2, 1/2)`; and advancing by another $`\pi/4`
reaches $`\Psi(\pi/2) = (0, 1)` (deterministic outcome $`2`). As $`t` advances,
$`\Psi(t)` travels around the unit circle and the probabilities oscillate
smoothly between the two outcomes. This is the real, two-dimensional incarnation
of a quantum two-level system (a _qubit_).
:::

# The Generator Squares to Minus One

What moves the clock? The infinitesimal generator of the rotation
$`\Psi(t) \mapsto \Psi(t+a)` is the matrix

$$`J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}.`

A direct multiplication shows the single most important fact about this matrix:

$$`J^2 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix} = -\mathbf{1}.`

The generator squares to *minus the identity*. This is exactly the defining
property of the imaginary unit $`i`, and it is the reason the complex numbers
appear in quantum mechanics: the real rotation generator behaves algebraically like
$`i`.

# Euler's Formula, as a Matrix Identity

Because $`J^2 = -\mathbf{1}`, the exponential of $`a J` collapses, by the power
series of the exponential, into sines and cosines:

$$`e^{aJ} = \cos a \,\mathbf{1} + \sin a \, J = \begin{pmatrix} \cos a & -\sin a \\ \sin a & \cos a \end{pmatrix} =: R(a).`

This is *Euler's formula*, lifted from complex numbers to the rotation matrix.
The matrix $`R(a)` is a genuine rotation: its determinant is $`1`, so it is
invertible, and it acts on the clock by advancing the parameter:

$$`\Psi(t+a) = R(a)\,\Psi(t).`

The verified statements (module `BookProof.ChapterProbabilityClockStochastic`):

```
#check @ProbabilityClockStochastic.Jgen_sq
#check @ProbabilityClockStochastic.rotMat_eq_exp
#check @ProbabilityClockStochastic.rotMat_det
#check @ProbabilityClockStochastic.rotMat_mulVec_clockPsi
#check @ProbabilityClockStochastic.clockPsi_eq_exp
```

# Why Act on the Wave-function and Not on the Probability?

Here is the crux of the whole book, in the smallest possible setting. We could try
to act *directly* on the probability vector $`(p, 1-p)` instead of on the
wave-function. Which linear maps preserve the space of probability vectors?

A linear map preserves probability vectors *exactly when it is column-stochastic*:
each column is itself a probability vector. The most general such $`2\times 2` map
is parametrized by two angles:

$$`M(a,b) = \begin{pmatrix} \cos^2 a & \cos^2 b \\ \sin^2 a & \sin^2 b \end{pmatrix}.`

The verified classification (module `BookProof.ChapterEulerStochastic`):

```
#check @ChapterEulerStochastic.preservesProb_iff_exists_angles
#check @ProbabilityClockStochastic.isColumnStochastic_eq_Mab
```

Now ask: is there such a map that sends the *uniform* distribution
$`\tfrac12(1,1)` to a *vertex* $`(1,0)` (a deterministic outcome)? There is —
namely, looking at the second component of $`M(a,b)\,\tfrac12(1,1)^\top = (1,0)^\top`
gives $`\tfrac12(\sin^2 a + \sin^2 b) = 0`, which forces $`\sin^2 a = \sin^2 b = 0`
and hence $`M = \bigl(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\bigr)`. Any
such map therefore has determinant *zero*:

```
#check @ChapterEulerStochastic.uniform_to_vertex_singular
#check @ProbabilityClockStochastic.stochastic_uniform_to_deterministic_singular
```

A singular matrix is *not invertible*, so it cannot represent a symmetry (a
symmetry must be reversible). This is the precise obstruction the manuscript
identifies: on the probability simplex, the only linear "symmetries" are stochastic
matrices, and the operation that turns a superposition into a definite outcome —
*collapse* — is necessarily irreversible.

By contrast, the rotation $`R(a)` acting on the wave-function has determinant
$`1`: it is invertible, hence a genuine symmetry. *Reversible dynamics lives on the
wave-function; irreversible collapse lives on the probabilities.* But this contrast
is a feature of the parametrization, not a physical dichotomy: it says only that the
wave-function coordinates admit invertible maps that the probability coordinates do
not. The manuscript reads it exactly this way, as a property of the chosen
coordinates rather than a new fact about the world.

# The Density Matrix and Collapse

It is illuminating to write the *density matrix* of the clock, the rank-one
projector $`\rho(t) = \Psi(t)\,\Psi(t)^\top`:

$$`\rho(t) = \begin{pmatrix} \cos^2 t & \cos t \sin t \\ \cos t \sin t & \sin^2 t \end{pmatrix}.`

To write this projector in Euler form, introduce the diagonal generator
$`Z = \tfrac12\operatorname{diag}(1,-1)` and the opposite-sign imaginary unit
$`J_{\mathrm{dens}} = -J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}`
(matching `ChapterEulerDensityMatrix.Jdens`, which likewise satisfies
$`J_{\mathrm{dens}}^2 = -\mathbf{1}`). Multiplying out gives
$`Z J_{\mathrm{dens}} = \tfrac12\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}`
(whereas $`ZJ = \tfrac12\bigl(\begin{smallmatrix} 0 & -1 \\ -1 & 0 \end{smallmatrix}\bigr)`
carries the opposite sign on the off-diagonal). Using the double-angle identities
$`\cos^2 t = \tfrac12(1+\cos 2t)`, $`\sin^2 t = \tfrac12(1-\cos 2t)`, and
$`\cos t\sin t = \tfrac12\sin 2t`, the projector becomes identically

$$`\rho(t) = \tfrac12\,\mathbf{1} + Z\,(\cos 2t \,\mathbf{1} + \sin 2t \, J_{\mathrm{dens}}) = \tfrac12\,\mathbf{1} + Z\,(\cos 2t \,\mathbf{1} - \sin 2t \, J).`

The term $`\sin 2t\,(Z J_{\mathrm{dens}})` proportional to $`J_{\mathrm{dens}}`
is the *off-diagonal* (coherence) part. The manuscript's model of *wave-function
collapse* is simply: set the $`J_{\mathrm{dens}}`-proportional part to zero.
What remains is the diagonal, classical distribution:

$$`\rho(t) \;\longrightarrow\; \begin{pmatrix} \cos^2 t & 0 \\ 0 & \sin^2 t \end{pmatrix}.`

The verified statements (module `BookProof.ChapterEulerDensityMatrix`):

```
#check @ChapterEulerDensityMatrix.density_euler
#check @ChapterEulerDensityMatrix.density_collapse
#check @ChapterEulerDensityMatrix.Jdens_sq
#check @ChapterEulerDensityMatrix.densityMatrix_trace
#check @ChapterEulerDensityMatrix.densityMatrix_idempotent
```

The last of these, $`\rho^2 = \rho`, says the clock is in a *pure* state; the
trace $`\operatorname{tr}\rho = 1` says it is normalized. Collapse destroys the
idempotent purity by deleting the coherence term, leaving a genuine classical
probability on the diagonal.

# Coherence Is a Feature of the Parametrization, Not a Phenomenon

A word of interpretation the source manuscript insists on. The off-diagonal
"coherence" term above is *not a physical phenomenon*. It is an artifact of
describing a probability distribution in wave-function coordinates: the same
distribution, written on the simplex, carries no such term. The wave-function is
"nothing else than one possible parametrization of any probability distribution,"
and the coherence is bookkeeping the parametrization carries, not a substance in the
world.

Read this way, *collapse* is not a physical process either. It is exactly the
operation the manuscript calls "a generalization of taking the real part of Euler's
formula": delete the $`J_{\mathrm{dens}}`-proportional (off-diagonal) part and
keep the diagonal probabilities. And because _every_ probability distribution
admits a wave-function parametrization, the same "collapse" can be written down
for any random phenomenon whatsoever. This is the manuscript's conclusion that
"the wave-function collapse is a feature of all random phenomena" — not a
mysterious quantum event, but a consequence of choosing these coordinates.

# Summary

In two dimensions we have already seen the entire mechanism of the book:

 * parametrizing the probability by a wave-function $`\Psi = (\cos t, \sin t)`
   (linearizing shifts just as adjoining velocity linearizes an oscillating ball);
 * a rotation generator $`J` with $`J^2 = -1`, i.e. an emergent imaginary unit;
 * Euler's formula $`e^{aJ} = R(a)` giving reversible, unitary dynamics;
 * the obstruction that direct linear action on probabilities is stochastic and
   singular at collapse, hence irreversible;
 * collapse as deletion of the $`J_{\mathrm{dens}}`-proportional coherence in the
   density matrix.

The rest of this part lifts each of these facts from two dimensions to arbitrary
finite dimension ({ref "born-reproduces"}[the next chapter]), characterizes the
gauge freedom the parametrization introduces ({ref "born-fiber"}[the Born fiber]),
extends the construction to joint and conditional laws
({ref "conditional-unitary"}[unitary parametrization]), and applies it in the
laboratory ({ref "stern-gerlach"}[Stern–Gerlach]).
