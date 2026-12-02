import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Born Rule Reproduces Every Distribution" =>
%%%
tag := "born-reproduces"
%%%

# Orientation and Status

:::paragraph
The lifting chapter: the probability clock's one angle becomes $`n-1` Euler
angles, and the Born rule is shown to reproduce *every* distribution. Read it
after {ref "probability-clock"}[the probability clock]; it is the second of the
three parametrization chapters, and {ref "born-fiber"}[the next chapter] asks
what the map forgets.
:::

:::paragraph
The route: from two states to $`n` states (the telescoping stick-breaking
process), the construction always sums to one, it reaches every distribution,
the countable case as an infinite stick-breaking chain, the complex and
quaternionic wave-functions, and the average-versus-maximal error comparison.
:::

:::paragraph
The proofs live in `BookProof/ChapterEulerNState.lean` (the finite
parametrization), `BookProof/ChapterEulerCountableChain.lean` (the infinite
stick-breaking chain), `BookProof/ChapterEulerComplexQuat.lean` (the complex and
quaternionic realifications), and `BookProof/ChapterErrorNorms.lean` (the error
comparison).
:::

# From Two States to n States

The probability clock parametrized a two-outcome distribution by one angle. The
same idea extends to any finite number $`n` of outcomes using
$`n-1` *Euler angles* $`\theta_0, \dots, \theta_{n-2}`. The construction is a
telescoping *stick-breaking* process: at step $`k` we break off a fraction
$`\cos^2\theta_k` of the probability mass that remains, and pass the rest
$`\sin^2\theta_k` onward.

Concretely, define the *tail product* (the mass still unassigned before outcome
$`m`)

$$`T(\theta, m) = \prod_{i < m} \sin^2 \theta_i,`

and the *Born probability* of outcome $`k`:

$$`\mathrm{bornProb}(\theta, n, k) = \begin{cases} T(\theta, k)\,\cos^2\theta_k = \Big(\prod_{i<k}\sin^2\theta_i\Big)\cos^2\theta_k & \text{if } k < n-1, \\ T(\theta, n-1) = \prod_{i<n-1}\sin^2\theta_i & \text{if } k = n-1, \end{cases}`

where the last outcome $`k = n-1` omits $`\cos^2\theta_{n-1}` and carries the
entire remaining product of sines.

# It Always Sums to One

The first thing to check is that this really is a probability distribution, for
_every_ choice of angles ($`n \ge 1`). Since $`\cos^2\theta_k = 1 - \sin^2\theta_k`,
each intermediate term ($`k \le n-2`) splits as

$$`\mathrm{bornProb}(\theta, n, k) = T(\theta, k)\,(1 - \sin^2\theta_k) = T(\theta, k) - T(\theta, k+1),`

while the final outcome ($`k = n-1`, omitting $`\cos^2\theta_{n-1}`) contributes
$`T(\theta, n-1)`. The sum over all $`n` outcomes therefore telescopes directly:

$$`\sum_{k=0}^{n-2} \bigl(T(\theta, k) - T(\theta, k+1)\bigr) + T(\theta, n-1) = T(\theta, 0) = 1.`

The verified statements (module `BookProof.ChapterEulerNState`):

```
#check @ChapterEulerNState.euler_sum_one
#check @ChapterEulerNState.euler_wave_unit
```

The second of these says that the underlying *Euler wave-function* — whose
coordinates are $`\varphi_k = \bigl(\prod_{i<k}\sin\theta_i\bigr)\cos\theta_k`
for $`k < n-1`, and $`\varphi_{n-1} = \prod_{i<n-1}\sin\theta_i` at the last
index (again omitting $`\cos\theta_{n-1}`) — is a *unit vector*,
$`\sum_{k<n} \varphi_k^2 = 1`; the Born probabilities are its squared
coordinates $`\mathrm{bornProb}(\theta, n, k) = \varphi_k^2`.

# It Reaches Every Distribution

The converse is the substantive claim: *every* probability distribution on
$`n` outcomes arises this way. Given $`p_0, \dots, p_{n-1} \ge 0` summing to one,
we choose the angles *forwards* from $`k = 0` (at which the remaining weight
$`T(\theta, 0) = 1` is already known). The key elementary fact is that every
number in $`[0,1]` is a $`\cos^2` (and a $`\sin^2`) of some angle:

```
#check @ChapterEulerNState.exists_cos_sq
```

At step $`k` ($`0 \le k \le n-2`), write $`S_k = \sum_{j=k}^{n-1} p_j` for the
target tail mass "$`k` or above." Inductively we arrange $`T(\theta, k) = S_k`:

 * If $`T(\theta, k) > 0`, then $`0 \le p_k / T(\theta, k) \le 1` (and
   equivalently $`0 \le S_{k+1}/S_k \le 1`), so we pick $`\theta_k` with
   $`\cos^2\theta_k = p_k / T(\theta, k)` — the fraction of the _remaining_ mass
   that outcome $`k` should carry — and $`\sin^2\theta_k = S_{k+1}/S_k`. Then
   $`T(\theta, k+1) = T(\theta, k)\sin^2\theta_k = S_{k+1}` and
   $`\mathrm{bornProb}(\theta, n, k) = p_k`.
 * In the edge case $`T(\theta, k) = 0`, the invariant $`S_k = 0` with
   $`p_j \ge 0` forces $`p_j = 0` for *every* remaining index $`j \ge k`. Any
   choice of angle (for instance $`\sin^2\theta_k = 0`, matching the formal
   proof's division-by-zero convention $`S_{k+1}/0 = 0`) leaves
   $`T(\theta, j) = 0` for all $`j > k`, reproducing $`0 = p_j` on the rest
   of the tail.

Finally, at $`k = n-1`, the remaining mass $`T(\theta, n-1)` equals
$`S_{n-1} = p_{n-1}` automatically:

```
#check @ChapterEulerNState.euler_reproduces
```

This is the finite-dimensional heart of the book's thesis: the Born-rule
parametrization is *surjective* onto the simplex. No distribution is left out.

# A Worked Four-State Example

To see the telescoping stick-breaking and conditional-probability tree in action,
take $`n = 4` orthonormal basis vectors $`l_0, l_1, l_2, l_3` and three Euler
angles $`\theta_0, \theta_1, \theta_2`. Writing $`c_k = \cos\theta_k` and
$`s_k = \sin\theta_k`, the manuscript defines the nested 2-state decomposition

$$`\begin{aligned}
\varphi^{(0)} &= c_0\,l_0 + s_0\,\varphi^{(1)}, \\
\varphi^{(1)} &= c_1\,l_1 + s_1\,\varphi^{(2)}, \\
\varphi^{(2)} &= c_2\,l_2 + s_2\,\varphi^{(3)}, \qquad \varphi^{(3)} = l_3.
\end{aligned}`

Unrolling the recursion gives the unit wave-function
$`\varphi = \varphi^{(0)} = c_0\,l_0 + (s_0 c_1)\,l_1 + (s_0 s_1 c_2)\,l_2 + (s_0 s_1 s_2)\,l_3`.
At each stage $`k \in \{0,1,2\}`, the two-outcome Born split between "outcome
$`k`" and "outcome $`k+1` or above" defines a binary conditional probability
tree:

$$`\begin{aligned}
P(0 \mid 0\text{ or above}) &= c_0^2 = \tfrac12 + \tfrac12\cos(2\theta_0), & P(1\text{ or above} \mid 0\text{ or above}) &= s_0^2 = \tfrac12 - \tfrac12\cos(2\theta_0), \\
P(1 \mid 1\text{ or above}) &= c_1^2 = \tfrac12 + \tfrac12\cos(2\theta_1), & P(2\text{ or above} \mid 1\text{ or above}) &= s_1^2 = \tfrac12 - \tfrac12\cos(2\theta_1), \\
P(2 \mid 2\text{ or above}) &= c_2^2 = \tfrac12 + \tfrac12\cos(2\theta_2), & P(3\text{ or above} \mid 2\text{ or above}) &= s_2^2 = \tfrac12 - \tfrac12\cos(2\theta_2), \\
P(3 \mid 3\text{ or above}) &= 1.
\end{aligned}`

Multiplying along the branches gives $`P(0) = c_0^2`, $`P(1) = (s_0 c_1)^2`,
$`P(2) = (s_0 s_1 c_2)^2`, and $`P(3) = (s_0 s_1 s_2)^2`.

For a concrete numerical example, take the target distribution
$`p = (\tfrac12,\, \tfrac14,\, \tfrac18,\, \tfrac18)`. Choosing angles forwards
from $`k = 0`:

 * At $`k = 0`: $`T(\theta, 0) = 1`, so $`\cos^2\theta_0 = \tfrac12` gives
   $`\theta_0 = \pi/4` ($`c_0 = s_0 = 1/\sqrt{2}`), leaving
   $`T(\theta, 1) = \tfrac12`.
 * At $`k = 1`: $`\cos^2\theta_1 = \tfrac{1/4}{1/2} = \tfrac12` gives
   $`\theta_1 = \pi/4` ($`c_1 = s_1 = 1/\sqrt{2}`), leaving
   $`T(\theta, 2) = \tfrac14`.
 * At $`k = 2`: $`\cos^2\theta_2 = \tfrac{1/8}{1/4} = \tfrac12` gives
   $`\theta_2 = \pi/4`, leaving $`T(\theta, 3) = \tfrac18 = p_3`.

The resulting wave-function is
$`\varphi = \bigl(\tfrac{1}{\sqrt2},\, \tfrac12,\, \tfrac{1}{\sqrt8},\, \tfrac{1}{\sqrt8}\bigr)`,
whose squared coordinates reproduce $`(\tfrac12,\, \tfrac14,\, \tfrac18,\, \tfrac18)`.
To see the $`T(\theta, k) = 0` edge case in a three-state setting, take
$`p = (\tfrac14,\, \tfrac34,\, 0)`: $`\cos^2\theta_0 = \tfrac14` fixes
$`\theta_0 = \pi/3` ($`T(\theta,1) = \tfrac34`), and then
$`\cos^2\theta_1 = \tfrac{3/4}{3/4} = 1` fixes $`\theta_1 = 0`
($`T(\theta, 2) = 0`), giving $`\varphi = (\tfrac12,\, \tfrac{\sqrt3}{2},\, 0)`
and automatically assigning probability $`0` to any further tail states.

# The Countable Case: an Infinite Stick-Breaking Chain

The manuscript emphasizes that "the recursion does not need to stop." For a
*countably infinite* partition, write the conditional probabilities
$`c_n = P(n \mid n \text{ or above}) \in [0,1]` and define

$$`T(c, N) = \prod_{k < N} (1 - c_k), \qquad P(n) = T(c,n)\, c_n.`

The same telescoping gives the exact finite normalization

$$`\sum_{n < N} P(n) = 1 - T(c, N),`

and if the tail $`T(c,N) \to 0` (the stick is eventually fully broken), the point
masses sum to exactly one:

```
#check @ChapterEulerCountableChain.partial_sum
#check @ChapterEulerCountableChain.stick_tsum_one
```

Writing $`c_n = \cos^2\theta_n` recovers the Euler-angle form
$`P(n) = (\prod_{k<n}\sin^2\theta_k)\cos^2\theta_n`, the countable analogue of the
finite formula — and `stickProb_euler` identifies each stick-breaking probability
with a $`\cos^2` of an angle:

```
#check @ChapterEulerCountableChain.stickProb_euler
#check @ChapterEulerCountableChain.euler_tsum_one
```

# Complex and Quaternionic Wave-functions

So far the wave-function has been real. Over the *complex* numbers, the Born
probability of coordinate $`k` is $`|v_k|^2 = (\operatorname{Re} v_k)^2 + (\operatorname{Im} v_k)^2`:
a complex wave-function is just a real one on a state space with *twice* as many
outcomes, and its Born probability is the sum of the two real Born probabilities.
The manuscript's quaternionic case is the same with *four* real coordinates,
$`P(n) = \sum_{m=1}^{4} P(n,m)`:

```
#check @ChapterEulerComplexQuat.complex_born_split
#check @ChapterEulerComplexQuat.quat_born_split
```

And the surjectivity survives: every distribution is still reproduced by a complex
(resp. quaternionic) unit wave-function:

```
#check @ChapterEulerComplexQuat.complex_reproduces
#check @ChapterEulerComplexQuat.quat_reproduces
```

This justifies the book's use of complex (and quaternionic) Hilbert spaces while
keeping the real Euler-angle parametrization as the underlying construction: passing
to $`\mathbb{C}` or $`\mathbb{H}` does not change which distributions are
reachable, only how many real coordinates each outcome hides.

The manuscript's argument that these are the *only* fields worth considering runs
through the *real Schur's lemma*: if a set of normal operators (the projections
together with a unitary representation of a symmetry group) leaves no non-trivial
closed subspace invariant, then the algebra of operators commuting with all of them
is a *real associative division algebra* — and such an algebra is isomorphic to
exactly one of the real numbers, the complex numbers, or the quaternions. The field
over which the wave-function lives is therefore *not* an extra physical postulate:
it is read off from the commuting algebra of the symmetry representation, and the
parametrization works uniformly over all three. The verified norm fact underlying
the complex case is that the norm of a complex wave-function equals the norm of its
*realification* (a complex Hilbert space is a real one of twice the dimension, with
the same norm):

```
#check @ChapterEulerComplexQuat.cbornProb_nonneg
#check @ChapterEulerComplexQuat.complex_realification_norm
```

# Average versus Maximal Error

The parametrization has a pleasant analytic consequence that the manuscript
relies on when comparing models. When a probability density $`\rho` is written as
the square of a wave-function, $`\rho = \psi^2` with $`\psi = \sqrt{\rho}`, the
wave-function is automatically *normalized* whenever the density is: its squared
$`L^2` norm is the total mass of $`\rho`, namely $`1`:

```
#check @BookProof.ChapterErrorNorms.wavefunction_l2_norm_sq_eq_integral
#check @BookProof.ChapterErrorNorms.wavefunction_lintegral_sq_eq_one
```

:::paragraph
The manuscript contrasts two ways of measuring the error of a model: the *average*
error (the $`L^2` norm of the wave-function) and the *maximal* error (the
$`L^\infty` essential supremum). On a probability space the average error is always
dominated by the maximal error — the two live in different $`L^p` spaces and the
order of the $`L^p` norms on a probability space is $`\|f\|_2 \le \|f\|_\infty`:
:::

```
#check @BookProof.ChapterErrorNorms.l2_le_linfty_of_finite
#check @BookProof.ChapterErrorNorms.l2_le_of_ae_bound
```

:::paragraph
So bounding the pointwise (maximal) error automatically bounds the average error,
and the wave-function normalization is not an additional constraint but a direct
consequence of the density's being a probability density.
:::

# Summary

 * On $`n` outcomes, $`n-1` Euler angles build a unit wave-function whose Born
   probabilities telescope to $`1` for every choice of angles.
 * Choosing angles forwards from $`k = 0` via the conditional ratio
   $`\cos^2\theta_k = p_k / T(\theta, k)` reproduces *every* finite probability
   distribution, handling zero-tail outcomes automatically.
 * The same stick-breaking recursion extends verbatim to countable partitions
   (whenever the tail weight $`T(c, N) \to 0`) and to complex and quaternionic
   Hilbert spaces by realification.
 * On a probability space, $`\psi = \sqrt{\rho}` is automatically unit-normalized
   in $`L^2`, and maximal ($`L^\infty`) error bounds average ($`L^2`) error.

{ref "born-fiber"}[The next chapter] asks the complementary question: now that
every distribution lies in the image of the Born map, how many wave-functions
project to the *same* distribution?
