import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Double-Slit Experiment" =>
%%%
tag := "double-slit"
%%%

# Orientation and Status

:::paragraph
The first laboratory application of Part III: Young's double-slit experiment,
the coherent versus collapsed contrast, the three-instant
Aharonov–Bergmann–Lebowitz (ABL) post-selection reconstruction, and weak values.
It applies directly the main theorem of
{ref "deterministic-transformations"}[the symmetries-and-determinism chapter]
that opened this part — *time-evolution is a stochastic process if and only if
it is deterministic* — together with the diagonal collapse bookkeeping of
{ref "collapse-kolmogorov"}[the preceding collapse chapter].
:::

:::paragraph
The route: the puzzle of self-interference under an ensemble interpretation,
the two non-deterministic transformations (source to slits and slits to screen),
the two-angle diffraction model ($`\sin\theta_1 = 2\pi/(pd)` and
$`\sin\theta_2 = \pi/(pd)`), one slit closed ($`50/50`) versus both slits open
($`100/0`), where the apparent mystery dissolves, the full three-instant ABL
post-selection reconstruction (`ChapterTrajectory`), and weak measurements and
anomalous weak values (`ChapterWeakValue`).
:::

:::paragraph
The formal proofs live in `BookProof/ChapterDoubleSlit.lean`,
`BookProof/ChapterTrajectory.lean`, and `BookProof/ChapterWeakValue.lean`. All
finite-dimensional matrix identities, ABL probability laws, and weak-value
formulas are formally proved; the diffraction geometry and physical
measurement-disturbance remarks remain explanatory context.
:::

# The Puzzle

:::paragraph
By itself, the ensemble interpretation does not immediately explain why an
electron appears to *interfere with itself* in Young's double-slit experiment —
that phenomenon seems to demand that the wave-function describe an individual
wave propagating through both slits at once. This chapter resolves the puzzle
using the theorem of
{ref "deterministic-transformations"}[the symmetries-and-determinism chapter]:
time-evolution defines a stochastic process across intermediate times *if and
only if* it is deterministic.
:::

# The Two Transformations

:::paragraph
After an electron leaves the source (instant $`S_1`), its evolution to the
screen (instant $`F`) is the composition of two *non-deterministic* symmetry
transformations separated by the slit plane (instant $`S_2`):
:::

 * $`S_1 \to S_2`: passing through slit $`0` or slit $`1` (with $`50/50`
   probabilities when both slits are open);
 * $`S_2 \to F`: non-deterministic propagation from the slits to the detector
   screen.

:::paragraph
If *either* step were deterministic, one could define a genuine three-instant
stochastic process connecting $`S_1`, $`S_2`, and $`F`. Because *both* steps are
non-deterministic, the stochastic-process theorem says that no stochastic
process exists through the intermediate instant $`S_2`. The only stochastic
process defined by the unmeasured experiment connects $`S_1` directly to $`F`;
the intermediate transitions $`S_1 \to S_2` and $`S_2 \to F` never occurred as
a sequence of classical random events. That is why "which slit did the electron
pass through?" has no unmeasured probabilistic answer.
:::

# A Two-by-Two Diffraction Model

:::paragraph
Following the source manuscript, restrict attention to electrons with linear
momentum $`p` arriving at the screen along two diffraction angles determined by
the slit separation $`d`:
:::

$$`\sin\theta_1 = \frac{2\pi}{p d}, \qquad \sin\theta_2 = \frac{\pi}{p d}.`

:::paragraph
At angle $`\theta_1`, the path-length difference $`d\sin\theta_1 = 2\pi/p`
corresponds to a full phase cycle (constructive interference, adding the two
slit amplitudes); at angle $`\theta_2`, $`d\sin\theta_2 = \pi/p` corresponds to
a half-cycle phase shift (destructive interference, subtracting them). Electrons
arriving at other angles are discarded, and we collect electrons around the
larger angle $`\theta_1` in a slightly wider angular window so that single-slit
arrival probabilities for angles $`1` and $`2` are normalized to be equal.
:::

:::paragraph
The initial wave-function at $`S_1` is $`\Psi = \begin{pmatrix} 1 \\ 0 \end{pmatrix}`.
The propagation $`S_2 \to F` from the slits to the two selected angles is the
$`2\times 2` Hadamard matrix:
:::

$$`H = \frac{1}{\sqrt 2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}.`

:::paragraph
Its two defining properties are unitarity (total probability is conserved) and
involutivity ($`H^2 = \mathbf{1}`), and acting once on $`\Psi` produces the
balanced superposition $`H\Psi = \tfrac{1}{\sqrt 2}(1, 1)`:
:::

```
#check @BookProof.ChapterDoubleSlit.H_unitary
#check @BookProof.ChapterDoubleSlit.H_involutive
#check @BookProof.ChapterDoubleSlit.Hpsi0
```

# One Slit Closed: 50/50

:::paragraph
When the second slit is *closed*, the passage $`S_1 \to S_2` is the identity
$`\mathbf{1}` (the electron can pass only through the first slit), and only the
propagation $`S_2 \to F` acts. The final state at the screen is
$`H(\mathbf{1}\Psi) = H\Psi = \tfrac{1}{\sqrt 2}(1, 1)`, so Born's rule gives
equal $`50/50` probabilities for angles $`\theta_1` and $`\theta_2`:
:::

```
#check @BookProof.ChapterDoubleSlit.slit_closed_born
```

# Both Slits Open: 100/0

:::paragraph
When the second slit is *open*, both non-deterministic transformations act in
coherent composition: $`S_1 \to S_2` is $`H` (putting the slit-plane amplitudes
into $`H\Psi = \tfrac{1}{\sqrt 2}(1, 1)`), and $`S_2 \to F` is again $`H`.
Because $`H` is involutive, the state at the screen is
:::

$$`H\,(H\Psi) = H^2\Psi = \Psi = \begin{pmatrix} 1 \\ 0 \end{pmatrix}.`

:::paragraph
Born's rule now assigns probability $`1` to angle $`\theta_1` (constructive
interference) and probability $`0` to angle $`\theta_2` (destructive
interference):
:::

```
#check @BookProof.ChapterDoubleSlit.slit_open_state
#check @BookProof.ChapterDoubleSlit.slit_open_born
```

:::paragraph
Opening the second slit turns a $`50/50` distribution into a $`100/0`
distribution — erasing all arrivals at angle $`\theta_2` where each slit alone
would have sent half of the electrons.
:::

# Where the Mystery Goes

:::paragraph
How can $`50/50` turn into $`100/0`? The mechanism is the exact same algebraic
distinction established in
{ref "deterministic-transformations"}[the symmetries-and-determinism chapter]
and {ref "probability-clock"}[the probability clock]: the coherent unitary
product $`H^2` is *not* a two-step stochastic process in which $`H` acts,
collapses at $`S_2`, and then $`H` acts again. If one actually inserts a
which-slit measurement at $`S_2` (collapsing the intermediate state), the
interference cross term is erased and one recovers the incoherent $`50/50`
outcome at the screen.
:::

:::paragraph
Nor is the interference a physical wave colliding with itself in space. In this
programme's reading, the wave-function is a coordinate parametrization of
probability distributions; composing two non-deterministic transformations in
these coordinates multiplies their unitary matrices ($`H \cdot H = \mathbf{1}`),
producing a cross term that differs from composing their collapsed transition
probabilities.
:::

# The Three-Instant ABL Reconstruction

:::paragraph
To make the contrast between coherent evolution and measured trajectories exact
in arbitrary finite dimension $`\mathrm{Fin}\,n`, `BookProof.ChapterTrajectory`
formalizes the three-instant (initial $`\to` intermediate $`\to` final)
*collapsed* Born process — the Aharonov–Bergmann–Lebowitz (ABL) two-state
reconstruction. Let a unit initial wave-function $`\Psi` evolve by a unitary
$`U` to the intermediate instant, where a standard-basis measurement yields
outcome $`a` with Born probability
:::

$$`\mathrm{midProb}(U, \Psi, a) = |(U\Psi)_a|^2`

:::paragraph
and collapses the state to $`e_a`. A second unitary $`V` then evolves $`e_a` to
the final instant, where outcome $`f` occurs with transition probability
$`\mathrm{transProb}(V, f, a) = |V_{fa}|^2`. Both are genuine probability laws:
:::

```
#check @BookProof.ChapterTrajectory.midProb
#check @BookProof.ChapterTrajectory.transProb
#check @BookProof.ChapterTrajectory.midProb_nonneg
#check @BookProof.ChapterTrajectory.midProb_sum
#check @BookProof.ChapterTrajectory.transProb_sum
```

:::paragraph
Their product is the joint probability of $`(a, f)` in the collapsed three-instant
process, and summing over $`a` gives the marginal final distribution:
:::

$$`\mathrm{jointProb}(U, V, \Psi, f, a) = \mathrm{midProb}(U, \Psi, a)\,\mathrm{transProb}(V, f, a), \qquad \mathrm{finalProb}(U, V, \Psi, f) = \sum_a \mathrm{jointProb}(U, V, \Psi, f, a).`

:::paragraph
By unitarity of $`U` and $`V` and normalization $`\|\Psi\| = 1`, the marginal
final probabilities sum to $`1`:
:::

```
#check @BookProof.ChapterTrajectory.jointProb
#check @BookProof.ChapterTrajectory.finalProb
#check @BookProof.ChapterTrajectory.finalProb_total
```

:::paragraph
Now *post-select* on a realizable final outcome $`f` (with
$`\mathrm{finalProb}(f) > 0`). Conditioning the joint law on $`f` gives the ABL
post-selected probability that the intermediate measurement passed through $`a`:
:::

$$`\mathrm{condProb}(U, V, \Psi, f, a) = \frac{\mathrm{jointProb}(U, V, \Psi, f, a)}{\mathrm{finalProb}(U, V, \Psi, f)}.`

:::paragraph
For every realizable final outcome $`f`, `condProb` is non-negative and sums to
$`1` over $`a`. Moreover, summing the joint law over *all* final outcomes $`f`
recovers the un-post-selected intermediate Born distribution `midProb`:
post-selection refines the conditional picture for each final outcome without
distorting the intermediate ensemble statistics.
:::

```
#check @BookProof.ChapterTrajectory.condProb
#check @BookProof.ChapterTrajectory.condProb_nonneg
#check @BookProof.ChapterTrajectory.condProb_sum
#check @BookProof.ChapterTrajectory.jointProb_sum_final_eq_midProb
```

:::paragraph
Specializing to the double-slit model $`U = V = H`, $`\Psi = (1,0)` makes the
coherent-versus-collapsed discrepancy completely explicit:
:::

```
#check @BookProof.ChapterTrajectory.dslit_finalProb
#check @BookProof.ChapterTrajectory.dslit_condProb
#check @BookProof.ChapterTrajectory.dslit_coherentFinal
#check @BookProof.ChapterTrajectory.dslit_interference
```

:::paragraph
With an intermediate which-slit measurement, `dslit_finalProb` is uniform
$`50/50` and post-selecting on either final angle reconstructs the $`50/50`
slit law (`dslit_condProb`). Without an intermediate measurement,
`dslit_coherentFinal` is $`(1, 0)` — and `dslit_interference` records
$`\tfrac{1}{2} \neq 1`, the exact mathematical gap between a coherent unitary
composition and an intermediate-collapsed stochastic process.
:::

# Weak Measurements and Weak Values

:::paragraph
The ABL distribution `condProb` tells us what an intermediate *strong*
measurement would give under post-selection, at the cost of collapsing the
intermediate state and destroying interference. To probe intermediate
observables without collapsing the state, the manuscript turns to *weak
measurements* and *weak values*. For a *pre-selected* state $`|i\rangle` and a
*post-selected* state $`\langle f|` (the dual of $`|f\rangle`) that are not
orthogonal ($`\langle f | i \rangle \neq 0`), the *weak value* of an observable
$`A` is the amplitude ratio
:::

$$`\langle A \rangle_w = \frac{\langle f | A | i \rangle}{\langle f | i \rangle}.`

:::paragraph
Unlike a strong projective measurement, weak coupling lets an experimenter
repeat the preparation and post-selection under identical conditions to estimate
$`\langle A \rangle_w` across intermediate times without collapsing the state into
an eigenstate. The manuscript notes that dividing by the conditional
(post-selected) amplitude or probability — rather than the total probability —
can mimic super-determinism and thereby evade assumptions of no-go theorems that
treat intermediate states as unconditioned random variables.
:::

:::paragraph
On the finite complex Hilbert space $`\mathrm{Fin}\,n \to \mathbb{C}`,
`BookProof.ChapterWeakValue` establishes the algebraic properties of this ratio:
it is uniquely defined whenever $`\langle f | i \rangle \neq 0`, collapses to
the real expectation $`\langle i | A | i \rangle` when $`|f\rangle = |i\rangle`
(and $`A` is Hermitian), is linear in $`A`, and sums to $`1` over any complete
family of rank-one projectors:
:::

```
#check @BookProof.ChapterWeakValue.weakValue_wellDefined
#check @BookProof.ChapterWeakValue.weakValue_unique
#check @BookProof.ChapterWeakValue.weakValue_diag
#check @BookProof.ChapterWeakValue.weakValue_diag_isReal
#check @BookProof.ChapterWeakValue.weakValue_linear
#check @BookProof.ChapterWeakValue.weakValue_proj_sum
```

:::paragraph
The weak-value numerator also ties directly back to the ABL probabilities of
`ChapterTrajectory`: setting the pre-selected state to $`|i\rangle = U\Psi`
and the post-selection covector to $`\langle f|_{\mathrm{post}}(b) = V_{fb}`
(representing vector $`b \mapsto \overline{V_{fb}}`), the squared modulus of the
weak-value numerator $`\langle f|_{\mathrm{post}} P_a |i\rangle` equals
`jointProb`, and normalizing by the sum over $`b` recovers `condProb`:
:::

```
#check @BookProof.ChapterWeakValue.jointProb_eq_normSq_weakNumerator
#check @BookProof.ChapterWeakValue.condProb_eq_weakNumerator_ratio
#check @BookProof.ChapterWeakValue.dslit_weakValue
```

:::paragraph
Evaluating `dslit_weakValue` explicitly takes just two lines of arithmetic.
Pre-select the both-slits superposition
$`|i\rangle = H\Psi = \frac{1}{\sqrt 2}\begin{pmatrix} 1 \\ 1 \end{pmatrix}`
and post-select $`\langle f| = \begin{pmatrix} 1 & 0 \end{pmatrix}` (with
overlap $`\langle f | i \rangle = \frac{1}{\sqrt 2}`). For the two which-slit
projectors $`P_0 = \mathrm{diag}(1,0)` and $`P_1 = \mathrm{diag}(0,1)`,
:::

$$`\langle P_0 \rangle_w = \frac{\langle f | P_0 | i \rangle}{\langle f | i \rangle} = \frac{1/\sqrt 2}{1/\sqrt 2} = 1, \qquad \langle P_1 \rangle_w = \frac{\langle f | P_1 | i \rangle}{\langle f | i \rangle} = \frac{0}{1/\sqrt 2} = 0.`

:::paragraph
Note an essential boundary separating weak values from ABL conditional
probabilities. Because `condProb` is a ratio of squared moduli, it always lies
in $`[0, 1]`. By contrast, `weakValue` is a ratio of *complex amplitudes*, so
outside special choices it need not lie in $`[0, 1]` — it can produce
*anomalous weak values* that are negative, greater than $`1`, or even complex!
For instance, keeping $`|i\rangle = \frac{1}{\sqrt 2}(1, 1)` and post-selecting
$`|f\rangle = \frac{1}{\sqrt 5}(2, -1)` gives
$`\langle f | i \rangle = \frac{1}{\sqrt{10}}`, whence
$`\langle P_0 \rangle_w = 2` and $`\langle P_1 \rangle_w = -1`. They still sum
to $`2 + (-1) = 1` by `weakValue_proj_sum`, yet neither is a probability.
Weak values are amplitude-ratio diagnostics, not classical probability weights.
:::

# Summary

 * Both steps of the double-slit evolution ($`S_1 \to S_2` and $`S_2 \to F`) are
   non-deterministic, so no three-instant stochastic process exists through the
   slits.
 * Restricting to two diffraction angles $`\sin\theta_1 = 2\pi/(pd)` and
   $`\sin\theta_2 = \pi/(pd)` models propagation by the involutive Hadamard
   matrix $`H` ($`H^2 = \mathbf{1}`).
 * One slit closed yields $`H\Psi` ($`50/50`); both slits open yields
   $`H^2\Psi = \Psi` ($`100/0`) — constructive interference at $`\theta_1` and
   destructive interference at $`\theta_2`.
 * The coherent product $`H^2` differs from the collapsed three-instant ABL
   process (`dslit_finalProb = 1/2` vs. `dslit_coherentFinal = 1` at angle $`0`).
 * Post-selection gives a consistent intermediate distribution `condProb`
   (`jointProb_sum_final_eq_midProb`), while weak values
   $`\langle A \rangle_w = \langle f | A | i \rangle / \langle f | i \rangle`
   extend expectations to non-orthogonal pre- and post-selections, admit
   anomalous values outside $`[0, 1]` in general, and evaluate to $`(1, 0)` on
   the double-slit benchmark `dslit_weakValue`.
