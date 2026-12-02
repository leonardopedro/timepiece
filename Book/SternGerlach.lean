import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Stern-Gerlach Experiment" =>
%%%
tag := "stern-gerlach"
%%%

# Orientation and Status

:::paragraph
The chapter that closes the Born-rule part with its first laboratory
application: Stern–Gerlach, where a symmetry of the wave-function is
non-deterministic on the phase space and information is erased by a unitary.
Read it after {ref "probability-clock"}[the probability clock] — the two-state
phase space is the same one — and note the part's closing point: this part is
the prerequisite for the field-theory and relativity part that follows.
:::

:::paragraph
The route: the stronger case for non-deterministic symmetry, the experiment,
the two-state phase space, why sequential measurements give 50/50, and
information erasure by a unitary.
:::

:::paragraph
The proofs live in `BookProof/ChapterSternGerlach.lean` and
`BookProof/ChapterEulerDensityMatrix.lean` (the density-matrix language reused
from the clock).
:::

# A Stronger Case for Non-Deterministic Symmetry

In {ref "probability-clock"}[the probability clock] the symmetry transformations
used so far are *deterministic*: they send a point of the phase space to a point
of the phase space. The manuscript argues that the Stern–Gerlach experiment makes
a strong case for *generalizing* the symmetry transformations to be
*non-deterministic*, and that its theoretical predictions only require a phase
space with two states like the two-state probability clock of
{ref "probability-clock"}[the opening chapter of this part]. It is a concrete
setting in which the wave-function parametrization — and the fact that a
symmetry of the wave-function can be non-deterministic on the probabilities — is
put to work.

# The Experiment

A beam of silver atoms is sent through a magnetic field with a gradient along
the $`z`-axis or the $`x`-axis and the deflection is observed. The result is
that the silver atoms possess an *intrinsic angular momentum* (spin) that takes
only one of two possible values, represented by the symbols $`+` and $`-`.
Moreover, in *sequential* Stern-Gerlach experiments, the measurement of the spin
along the $`z`-axis destroys the information about the spin of an atom along the
$`x`-axis, and vice versa.

# A Two-State Phase Space

We take as the phase space not only the spin of an atom of the beam but also the
*angle of orientation of a macroscopic reference object*, for pedagogical
purposes. A rotation of the phase space is then a *non-deterministic* transformation
of the spin of the atom and a *deterministic* transformation of the macroscopic
object. To keep track of the part of the wave-function corresponding to the
orientation angle we only need its *central value*, which we call simply "the
angle," and we then consider only the part of the wave-function corresponding to
the spin.

With $`\cos^2(t)` the probability that the spin is in the state $`+`, and
$`\sin^2(t)` the probability that it is in the state $`-`, the
non-deterministic symmetry transformation given by a rotation of the spin in the
$`x-z` plane is parametrized by the parameter $`t`, and its linear representation
on the wave-function is exactly the probability clock of
{ref "probability-clock"}[that chapter]. The Euler identity for the 2-state
density matrix (module `BookProof.ChapterEulerDensityMatrix`):

```
#check @ChapterEulerDensityMatrix.density_euler
#check @ChapterEulerDensityMatrix.density_collapse
```

We only make measurements along the
$`z` and $`x`-axis; if we also measured along the $`y`-axis, the phase space would
require *four* states, or equivalently, a parametrization with a complex
wave-function.

# Sequential Measurements Give 50/50

In the first measurement the reference angle is $`0` with respect to the
$`z`-axis, and we know for sure that the spin is in the state $`+` — represented
by the initial wave-function $`\Psi_0 = (1, 0)^\top` — because we measure the
spin along the $`z`-axis of atoms previously filtered to be in the state $`+`.

A second, sequential measurement along the $`x`-axis means that we rotate the
reference object by $`90` degrees, so the new angle is $`90` degrees; and we
rotate the spin of the atom by $`45` degrees in the $`x-z` plane, that is
$`t = \pi/4`, because the spin group is a double cover of the orthogonal group,
for which the angle would be $`90` degrees. Using the clock rotation matrix
$`R(a) = \bigl(\begin{smallmatrix}\cos a & -\sin a \\ \sin a & \cos a\end{smallmatrix}\bigr)`
from {ref "probability-clock"}[the probability clock], this step applies

$$`R(\pi/4)\begin{pmatrix} 1 \\ 0 \end{pmatrix} = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}\begin{pmatrix} 1 \\ 0 \end{pmatrix} = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ 1 \end{pmatrix}.`

We then determine whether the spin is in the $`+` or $`-` state along $`x` — the
wave-function collapses. Squaring the two entries gives probability $`50\%/50\%`:

```
#check @ChapterSternGerlach.sg_cos_sq_quarter
#check @ChapterSternGerlach.sg_sin_sq_quarter
```

since $`\cos^2(\pi/4) = \sin^2(\pi/4) = 1/2`.

A third, sequential measurement along the $`z`-axis means that we rotate the
reference object by $`-90` degrees (so the new angle is again $`0`) and apply a
$`-\pi/4` rotation to the atoms filtered to $`x`-spin $`+` (whose collapsed
wave-function in the $`x`-basis is again $`(1, 0)^\top`):

$$`R(-\pi/4)\begin{pmatrix} 1 \\ 0 \end{pmatrix} = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}\begin{pmatrix} 1 \\ 0 \end{pmatrix} = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ -1 \end{pmatrix}.`

We then determine the spin along $`z` one more time, and the wave-function
collapses again. Although in the first measurement the spin was in the state
$`+`, the probabilities are still $`(\tfrac12, \tfrac12)` = $`50\%/50\%` —
because the intermediate collapse discarded the off-diagonal coherence, and the
same non-deterministic rotation was applied in the second and third steps to
switch from the $`z`-axis to the $`x`-axis and back. (Without that intermediate
$`x`-measurement collapse, coherently recombining the two $`x`-beams applies
$`R(-\pi/4)` to the uncollapsed state $`\tfrac{1}{\sqrt 2}(1,1)^\top`:
$`R(-\pi/4)\,R(\pi/4)(1,0)^\top = (1,0)^\top`, restoring $`100\%` spin $`+`.)

Generalizing the symmetry transformations to be non-deterministic therefore
suffices to account for all the experimental results described by quantum
mechanics, with the Stern–Gerlach experiment being one example. The question we
had to answer was whether Euler's formula applies to phase spaces with more
than two states — which implies that wave-function collapse is merely a
mathematical artifact of the wave-function parametrization. As we saw in
{ref "born-reproduces"}[the Euler-angle parametrization chapter], it does: every
finite or countable distribution is reproduced by the Born rule in higher
dimension as well.

# Information Erasure by a Unitary and the Black Hole Information Paradox

The manuscript draws a second, sharper conclusion from this experiment,
connecting Stern–Gerlach directly to the *black hole information paradox*. What
exactly is a black hole from the point of view of a quantum theory? That is a
hard question, and for that reason the black hole information paradox is not
necessarily tied to *real* astrophysical black holes — we can already see its
essential mechanism in the Stern–Gerlach experiment.

Consider a quantum theory whose phase space is an orthogonal basis of a Hilbert
space of finite dimension $`n`. There is *always a unitary transformation* $`U`
such that the corresponding probability distribution is necessarily the
*constant* distribution, for all initial states in the same orthogonal basis.
Under Born's rule, feeding any basis state $`e_k` into such a unitary and
measuring in the same basis gives the uniform output $`j \mapsto |U_{jk}|^2 = 1/n`.
A unitary time-evolution can therefore turn any incoming basis state into a
maximally mixed, *information-erased* distribution while remaining perfectly
reversible — erasure of measurement outcomes is not in tension with unitarity.

One such unitary for every $`n` is the *normalized discrete Fourier transform* (a
complex Hadamard matrix):

$$`U_{jk} = \frac{1}{\sqrt n}\, e^{2\pi i\, j k / n}.`

Every entry has the same squared modulus $`|U_{jk}|^2 = 1/n`, and the matrix is
unitary because the columns are orthonormal, which follows from the vanishing of
the geometric sum over one full period. For $`n = 2` this reduces to the real
Hadamard matrix

$$`U = \frac{1}{\sqrt 2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix},`

the exact uniform-scrambling analogue of the two-state Stern–Gerlach model. The
construction and its properties are in `BookProof.ChapterSternGerlach`:

```
#check @ChapterSternGerlach.dft_normSq
#check @ChapterSternGerlach.dft_unitary
#check @ChapterSternGerlach.exists_uniform_unitary
```

The headline `exists_uniform_unitary` is the precise mathematical core of the
manuscript's black-hole argument: for every $`n \ge 1` there is a unitary sending
every basis state to the constant law $`j \mapsto 1/n`. Thus, if a black hole
erases most information about an infalling object by turning its statistics into
a uniform random distribution, that erasure is *fully compatible with unitary
time-evolution*.

Certainly, the *collapse* of the wave-function is not unitary, and thus the
induced transformation on the classical ensemble is not unitary either (just as
in {ref "probability-clock"}[the singular collapse matrix]). If we measure the
properties of the black hole immediately after the object falls inside, the
ensemble collapses and the information is erased. Yet because the underlying
time-evolution is unitary — delocalizing the input information into the relative
phases between the $`1/\sqrt n` amplitudes rather than destroying it — if the
full process includes subsequent events rather than an immediate measurement, the
information need not be lost. Only if those later events fail to affect the
erased degrees of freedom (which is expected when a macroscopic black hole is
characterized by only a few parameters) will the information remain erased for
all subsequent measurements. While only a quantum theory of black holes can say
which events actually occur after infall, one conclusion is already unconditional:
a transformation that erases basis information into uniform randomness is
perfectly compatible with unitary time-evolution.

# Summary

 * The Stern–Gerlach experiment requires as a phase space only two states, and
   motivates generalizing symmetry transformations to be *non-deterministic*.
 * Sequential measurements along the $`z`- and $`x`-axes apply the spin-$`\pi/4`
   rotation $`R(\pm\pi/4)` (a double cover of $`90^\circ` spatial rotations);
   with intermediate collapse each step yields $`50\%/50\%`, whereas without
   collapse $`R(-\pi/4)R(\pi/4) = \mathbf{1}` restores $`100\%` spin $`+`.
 * For every finite dimension $`n \ge 1`, the normalized discrete Fourier
   transform $`U_{jk} = n^{-1/2} e^{2\pi i j k / n}` is a unitary sending every
   basis state to the uniform distribution $`1/n`. Information erasure in
   measurement statistics — whether in Stern–Gerlach or in a black hole — is
   therefore compatible with unitary evolution; only the collapse step is
   non-unitary.

Part II has now built the full wave-function parametrization from two-state
clocks to $`n`-state Euler angles, gauge fibers, unitary conditional kernels,
and Stern–Gerlach erasure. {ref "deterministic-transformations"}[Part III] turns
to the conceptual foundations of quantum mechanics — determinism,
complementarity, collapse, double-slit interference, and Bell's theorem — read
through this single parametrization.