import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Carleman Flux Criteria for Lattice Hops" =>
%%%
tag := "carleman-flux"
%%%

# Orientation and Status

:::paragraph
Essential self-adjointness on a polynomial–Gaussian or occupation-number core cannot always
be bought from a spectral gap or a relative bound: an indefinite kinetic form, a squeezing
term, or a hyperbolic signature has no lower bound and does not dominate the number
operator. The **Carleman flux** method replaces spectral domination with discrete
conservation of probability current: a deficiency vector $`u` solving $`H u = z u` at a
non-real $`z` satisfies a lattice recursion whose Hermitian interior cancels in the
imaginary part, forcing $`|\operatorname{Im} z|` times the mass in any finite region to
equal the boundary flux. When the off-diagonal amplitudes grow slowly enough that
$`\sum_N 1/A_N = \infty`, the boundary flux cannot sustain positive mass and $`u = 0`.
:::

:::paragraph
This chapter organizes the complete Carleman and quadratic essential-self-adjointness
toolbox of Part IV. It begins with a concrete one-dimensional toy calculation showing how
flux cancellation works, then climbs the general **Quadratic and Carleman ESA Ladder**
from single-step cubes to two-step cubes, simplex shells for cross-mode couplings, and
infinite-mode bosonic Fock series, before presenting the two-layer cancellation for general
lattice hops $`\alpha \mapsto \alpha + p - m`, the Navier–Stokes and Yang–Mills physics
connections, and the extension to infinite-range (unbounded) hops together with its
exponential-wall boundary.
:::

:::paragraph
The proofs live in `BookProof/Toolbox/ChapterHermiteCarlemanEsa.lean`
(`BookProof.HermiteCarleman`), `BookProof/Toolbox/ChapterCarlemanTwoStep.lean`
(`BookProof.CarlemanTwoStep`), `BookProof/Toolbox/ChapterCarlemanSimplex.lean`
(`BookProof.CarlemanSimplex`), `BookProof/Toolbox/ChapterCarlemanGeneralHop.lean`
(`BookProof.CarlemanGeneralHop`), `BookProof/Toolbox/ChapterCarlemanUnboundedHop.lean`
(`BookProof.CarlemanUnboundedHop`), and `BookProof/Toolbox/ChapterFockQuadraticEsa.lean`
(`BookProof.FockQuadratic`), paired with the Hamiltonian modules
`BookProof/ChapterModeQuadraticEsa.lean` (`BookProof.ModeQuadratic`),
`BookProof/ChapterFullQuadraticEsa.lean` (`BookProof.FullQuadratic`), and
`BookProof/ChapterOperatorSeriesEsa.lean` (`BookProof.OperatorSeries`).
:::

# Motivation: Flux Cancellation in One Dimension

:::paragraph
To see the mechanism stripped of multi-index notation, consider a symmetric tridiagonal
(Jacobi) matrix on $`\ell^2(\mathbb{N})`:
:::

$$`(H u)_n = b_n u_n + a_n u_{n+1} + a_{n-1} u_{n-1}, \qquad b_n \in \mathbb{R},\; a_n > 0.`

:::paragraph
Suppose $`u \in \ell^2(\mathbb{N})` is a deficiency vector at a non-real $`z \in \mathbb{C}`
($`\operatorname{Im} z \neq 0`), meaning $`H u = z u`. Multiply the $`n`-th equation by
$`\overline{u_n}`, sum over $`0 \le n \le N`, and take the imaginary part. Because $`b_n` is
real, $`b_n |u_n|^2` is real and drops out. For every interior edge $`(n, n+1)` with
$`n < N`, the two terms $`a_n \overline{u_n} u_{n+1}` (from row $`n`) and
$`a_n \overline{u_{n+1}} u_n` (from row $`n+1`) are complex conjugates of each other, so
their sum is real and drops out as well! Only the single term crossing the cut $`n = N`
survives:
:::

$$`(\operatorname{Im} z) \sum_{n=0}^N |u_n|^2 = a_N \operatorname{Im}\bigl(\overline{u_N}\, u_{N+1}\bigr).`

:::paragraph
Applying Cauchy–Schwarz gives
$`|\operatorname{Im} z| \sum_{n=0}^N |u_n|^2 \le \frac{1}{2} a_N (|u_N|^2 + |u_{N+1}|^2)`.
If $`u \neq 0`, then for all large $`N` the left-hand side stays bounded below by a positive
constant $`c > 0`, forcing $`|u_N|^2 + |u_{N+1}|^2 \ge 2c / a_N`. Whenever
$`\sum_N 1/a_N = \infty` — **Carleman's condition** — summing over $`N` forces
$`\sum_N (|u_N|^2 + |u_{N+1}|^2) = \infty`, contradicting $`u \in \ell^2(\mathbb{N})`.
Notice what never mattered: the diagonal $`b_n` can have arbitrary signs and arbitrary
growth (including $`-n^4` or indefinite hyperbolic weights), because real diagonal terms
carry zero flux.
:::

# The Quadratic and Carleman ESA Ladder

:::paragraph
In $`d` degrees of freedom on the product Hermite (Gauss–polynomial) core of
$`L^2(\mathbb{R}^d)`, essential self-adjointness of quadratic-plus-linear Hamiltonians
climbs a sharp ladder of five rungs. Earlier eigenbasis and Kato–Rellich methods
(`ChapterHarmonicOscillatorEsa`, `ChapterHyperbolicQuadraticEsa`, `ChapterHermiteRelativeBound`,
`ChapterQuadraticRotationEsa`, `ChapterQuadraticRotationPerturbed`,
`ChapterShiftedQuadraticEsa`, `ChapterShiftedQuadraticMatrixEsa`,
`ChapterShiftedQuadraticDegenerate` — see {ref "diffeomorphisms-gravity"}[Diffeomorphisms and gravity]
for the Minkowski, Stark, and equilibrium-shifted applications) settle diagonal or
equilibrium-carrying quadratics, leaving behind the irreducible kernel direction
$`b_i x_i + b'_i \pi_i` that has no $`L^2` eigenvector (handled separately on Schwartz and
Hermite cores by `ChapterFourierMultiplierEsa`, `ChapterMixedLinearEsa`, and
`ChapterQuadratureEsa`). The Carleman ladder sweeps all of these restrictions away at once.
:::

:::paragraph
**Rung 1 — One-step cube Carleman (`BookProof/Toolbox/ChapterHermiteCarlemanEsa.lean`).**
On the product Hermite basis, the diagonal quadratic-plus-linear operator
$`H = \sum_i c_i(\pi_i^2 + x_i^2/4) + \sum_i (b_i x_i + b'_i \pi_i)` has real diagonal
$`\sum_i c_i(\alpha_i + 1/2)` and nearest-neighbour hops $`\alpha \mapsto \alpha \pm e_i`
with amplitude $`O(\sqrt{\alpha_i})`. Summing over cubes $`\{\alpha : \forall i,\, \alpha_i \le N\}`
telescopes the imaginary part to the disjoint boundary faces (`flux_identity`), bounded by
$`\sqrt{N+1}` times the face mass (`flux_bound`). Since $`\sum_N 1/\sqrt{N+1} = \infty`,
`ladder_eq_zero` kills every deficiency vector, proving `mixOp_essentiallySelfAdjoint` and
`mixOp_stone_flow` on the plain Gauss–polynomial core for *arbitrary* real $`c, b, b'` —
no ellipticity, no sign condition, and no classical equilibrium required.
:::

```
#check @BookProof.HermiteCarleman.flux_identity
#check @BookProof.HermiteCarleman.flux_bound
#check @BookProof.HermiteCarleman.ladder_eq_zero
#check @BookProof.HermiteCarleman.mixOp_hermiteCore
#check @BookProof.HermiteCarleman.mixOp_essentiallySelfAdjoint
#check @BookProof.HermiteCarleman.mixOp_stone_flow
```

:::paragraph
**Rung 2 — Two-step cube Carleman (`BookProof/Toolbox/ChapterCarlemanTwoStep.lean`,
`BookProof/ChapterModeQuadraticEsa.lean`).** A general mode-diagonal quadratic Hamiltonian
$`\sum_i (p_i \pi_i^2 + q_i x_i^2 + s_i \tfrac{1}{2}(x_i\pi_i + \pi_i x_i)) + \sum_i (b_i x_i + b'_i \pi_i)`
also contains $`a_i^{\dagger 2}` and $`a_i^2`, which jump by *two* quanta
($`\alpha \mapsto \alpha \pm 2e_i`) with amplitude $`O(\alpha_i)`. The boundary layer of
the cube now has thickness two; distinct thickness-2 faces overlap, but each multi-index
belongs to at most two faces (`faceK_multiplicity`), so Bessel's inequality still keeps
the boundary mass summable while $`\sum_N 1/(N+1) = \infty` (`flux_identity2`,
`ladder2_eq_zero`). This yields `mqOp_essentiallySelfAdjoint` for arbitrary real
$`p, q, s, b, b'`, including the purely hyperbolic dilation generator
$`\tfrac{1}{2}\sum_i (x_i\pi_i + \pi_i x_i)` (`dilation_essentiallySelfAdjoint`).
:::

```
#check @BookProof.CarlemanTwoStep.flux_identity2
#check @BookProof.CarlemanTwoStep.ladder2_eq_zero
#check @BookProof.ModeQuadratic.mqOp_essentiallySelfAdjoint
#check @BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint
```

:::paragraph
**Rung 3 — Simplex-shell Carleman for cross-mode couplings
(`BookProof/Toolbox/ChapterCarlemanSimplex.lean`, `BookProof/ChapterFullQuadraticEsa.lean`).**
When distinct modes couple via $`\pi_i\pi_j`, $`x_i x_j`, and
$`\tfrac{1}{2}(x_i\pi_j + \pi_j x_i)` ($`i \neq j`), hops cross cube faces diagonally.
Switching the exhaustion from cubes to **simplex shells** $`\{\alpha : |\alpha| \le N\}`
($`|\alpha| = \sum_i \alpha_i`) makes the geometry uniform: pair creation/annihilation
$`\alpha \mapsto \alpha \pm (e_i + e_j)` changes $`|\alpha|` by $`\pm 2` and leaks only
through a shell of thickness two, while mode exchange $`\alpha \mapsto \alpha + e_i - e_j`
preserves $`|\alpha|` and never leaves a shell, so its Hermitian amplitude matrix causes its
total flux over each shell to vanish identically (`sum_mterm_im`). With
$`\sum_N 1/(N+2) = \infty`, `ladderQ_eq_zero` proves `fqOp_essentiallySelfAdjoint` and
`fqOp_stone_flow` for *every* real symmetric-matrix quadratic-plus-linear Hamiltonian
$`H = \sum_{i,j}(P_{ij}\pi_i\pi_j + Q_{ij}x_i x_j + S_{ij}\tfrac{1}{2}(x_i\pi_j + \pi_j x_i)) + \sum_i (b_i x_i + b'_i \pi_i)`
on the plain Gauss–polynomial core — including off-diagonal cross terms and the
angular-momentum generators $`x_k \pi_l - x_l \pi_k` (`angularMomentum_essentiallySelfAdjoint`).
:::

```
#check @BookProof.CarlemanSimplex.sum_mterm_im
#check @BookProof.CarlemanSimplex.flux_identityQ
#check @BookProof.CarlemanSimplex.ladderQ_eq_zero
#check @BookProof.FullQuadratic.fqOp_essentiallySelfAdjoint
#check @BookProof.FullQuadratic.fqOp_stone_flow
#check @BookProof.FullQuadratic.angularMomentum_essentiallySelfAdjoint
```

:::paragraph
**Rung 4 — Infinite-mode boson Fock quadratic series
(`BookProof/ChapterOperatorSeriesEsa.lean`, `BookProof/Toolbox/ChapterFockQuadraticEsa.lean`).**
To pass from finitely many degrees of freedom to an arbitrary mode set $`\iota` on the boson
Fock space $`\ell^2(\iota \to_0 \mathbb{N})`, the exhaustion switches to the Faris–Lavine
commutator instrument against the comparison symbol $`\sigma(\alpha) = \omega(\alpha) + |\alpha| + 1`
(free Hamiltonian plus number operator plus one). Any quadratic monomial $`a^{\dagger P}a^Q`
with $`|P| + |Q| \le 2` has ladder amplitude bounded by $`2\sigma` at both ends of the hop,
and in the commutator form $`\langle x, i[H, N]x\rangle = -2\operatorname{Im}\langle Hx, Nx\rangle`
(`commForm_eq_neg_two_im`) the two halves of a Hermitian pair recombine so that only
$`\sigma(\alpha) - \sigma(\alpha - P + Q) \le \omega(P) + \omega(Q) + 2` survives. Because
both Faris–Lavine constants are additive (`seriesOp_commForm_le`,
`essentiallySelfAdjointOn_finiteModes_of_series`), any non-negative (possibly unbounded)
dispersion $`\omega` with weighted-summable interactions
$`\sum_k \|g_k\|(\omega(P_k) + \omega(Q_k) + 2) < \infty` gives an essentially
self-adjoint Hamiltonian on the finite-particle core (`fockH_essentiallySelfAdjointOn_core`,
specializing to Bogoliubov pair creation in `bogoliubov_essentiallySelfAdjointOn_core`).
:::

```
#check @BookProof.OperatorSeries.commForm_eq_neg_two_im
#check @BookProof.OperatorSeries.seriesOp_commForm_le
#check @BookProof.OperatorSeries.essentiallySelfAdjointOn_finiteModes_of_series
#check @BookProof.FockQuadratic.fockH_essentiallySelfAdjointOn_core
#check @BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core
```

# A Concrete Look at General Lattice Hops

:::paragraph
Return now to finite-range lattice hops that are *not* restricted to quadratic degree two.
To see why a general multi-index shift $`\alpha \mapsto \alpha + p - m` is subtler than a
one-mode step, write a two-mode occupation as a pair $`\alpha = (a_1, a_2)`. A
mode-diagonal term $`x_1^2` produces the hops $`(a_1, a_2) \mapsto (a_1 \pm 2, a_2)` and
$`(a_1 \pm 1, a_2)` — the excitation number of mode $`1` changes while mode $`2` is
untouched. This is *monotone* in the total $`|\alpha| = a_1 + a_2`: the current crossing a
box boundary moves in one direction only, and the incoming boundary layer is empty, which
is the situation of the one-step and two-step cube criteria above.
:::

:::paragraph
By contrast, a cross-mode term $`x_1 \pi_2` (or its Hermitian partner) produces the hop
$`(a_1, a_2) \mapsto (a_1 + 1, a_2 - 1)`: mode $`1` gains one quantum while mode $`2` loses
one. The total $`a_1 + a_2` is unchanged, so the hop can cross a finite box boundary in
either direction, and a one-sided estimate fails. This is the general $`p - m` shape with
$`p = e_1` and $`m = e_2`. A general theorem must track the flux through *both* boundary
layers — the outgoing one and the incoming one — and show their interior contributions
cancel pairwise.
:::

# The Abstract Flux Cancellation

:::paragraph
The heart of `BookProof/Toolbox/ChapterCarlemanGeneralHop.lean` (namespace
`BookProof.CarlemanGeneralHop`) is a structural cancellation that has nothing to do with
the specific coefficients of a Hamiltonian. For any Hermitian hop family on multi-indices,
the contributions from pairs $`\alpha` and $`\alpha + p - m` that both lie inside a
finite set $`A` cancel in the imaginary part. The imaginary part of the total flux is
therefore carried entirely by two *boundary layers*: the outgoing layer $`A \setminus B`
— points of $`A` whose image leaves $`A` — and the incoming layer $`B \setminus A` —
points outside $`A` whose image lands in $`A`. For a monotone hop ($`m = 0`), the incoming
layer is empty.
:::

```
#check @BookProof.CarlemanGeneralHop.hshift
#check @BookProof.CarlemanGeneralHop.hshift_hshift
#check @BookProof.CarlemanGeneralHop.rtG
#check @BookProof.CarlemanGeneralHop.ltG
#check @BookProof.CarlemanGeneralHop.sum_ltG
#check @BookProof.CarlemanGeneralHop.sum_hop_im
#check @BookProof.CarlemanGeneralHop.mem_hopB
```

:::paragraph
Reading the statements: `hshift p m a` is the truncated shift $`a + p - m`; `hshift_hshift`
records that the map is inverted by the opposite hop wherever it is defined; `rtG` and
`ltG` are the two halves of a Hermitian pair (one is the complex conjugate of the other,
making interior contributions cancel in the imaginary part); and `sum_hop_im` is the
two-layer boundary decomposition itself. Because the cancellation is purely combinatorial,
it holds for any Hermitian hop family before any specific amplitudes are chosen.
:::

:::paragraph
Together with `BookProof/Toolbox/ChapterHermiteCarlemanEsa.lean` and
`BookProof/Toolbox/ChapterCarlemanTwoStep.lean`, this flux cancellation converts algebraic
(Gaussian) symmetry of a polynomial operator on the Hermite core into an honest essential
self-adjointness theorem: boundary layers are controlled by the polynomial growth of the
coefficients, forcing every deficiency vector to vanish.
:::

# Why This Underpins the Physics

:::paragraph
Cross-mode hops are not an academic curiosity: they are what the physical generators are
made of. The Navier–Stokes fiber Hamiltonian contains the products $`u_i u_j` and
$`\pi_i u_j` with $`i \neq j` — the strain and vorticity content of the velocity-gradient
matrix $`A` — and the Yang–Mills quadratic sector contains the analogous cross-color terms.
Each such term generates non-monotone $`p - m` hops. The Carleman flux argument is the
analytic engine that turns algebraic symmetry theorems (`nsDiffPoly_polySym` and its
Yang–Mills analogues) into the essential self-adjointness statements on which
{ref "navier-stokes-hashimoto"}[the Navier–Stokes Hashimoto selection theorem] and, through
it, the SIRK numerical validation rest.
:::

# Beyond Finite Range: Unbounded Hops

:::paragraph
Every criterion above shares one structural hypothesis: the hop range is *finite*. A term
$`x_i x_j` moves an occupation number by at most two, and a general $`\alpha \mapsto \alpha + p - m`
moves it by a fixed multi-index $`p - m`, so every row of the matrix has finitely many
non-zero entries and the boundary layer of a finite box is finite. An operator whose every
row is supported on all of $`\mathbb{N}` has no finite boundary layer, and the bookkeeping
must be rebuilt using summable *tails* rather than finite layers.
:::

:::paragraph
The module `BookProof/Toolbox/ChapterCarlemanUnboundedHop.lean` (namespace
`BookProof.CarlemanUnboundedHop`) carries this out. Fix a Hermitian kernel $`a_{nk}` on
$`\mathbb{N}` and a square-summable $`u` solving $`\sum_k a_{nk} u_k = z u_n` at a
non-real $`z`. The flux across the cut at $`N` is the double sum over all pairs
$`n \le N < k`, and `flux_identity` shows that
$`(\operatorname{Im} z) \sum_{n \le N} |u_n|^2` equals its imaginary part — the diagonal,
and indeed the entire Hermitian interior, cancels. Thus the real diagonal of the kernel is
completely unconstrained: only off-diagonal decay matters.
:::

```
#check @BookProof.CarlemanUnboundedHop.flux_identity
#check @BookProof.CarlemanUnboundedHop.eq_zero_of_flux_small
#check @BookProof.CarlemanUnboundedHop.two_norm_flux_le
#check @BookProof.CarlemanUnboundedHop.ladder_eq_zero_of_carleman
```

:::paragraph
The decay hypothesis is a *hop profile*: a non-negative sequence $`\theta` with
$`|a_{nk}| \le A_n \, \theta(k - n)` for $`n < k`, whose tail sums
$`\Theta_j = \sum_{i > j} \theta(i)` are finite and summable ($`\sum_j \Theta_j < \infty`).
The bound `two_norm_flux_le` estimates twice the flux at cut $`N` by $`A_N` times a
*cut mass* weighting how much of the $`\ell^2` mass sits near the cut, and the finite first
moment of $`\theta` makes those cut masses summable (`summable_cutMass`). Combined with
Carleman's condition $`\sum_N 1/A_N = \infty`, there exist cuts where $`A_N` times the cut
mass is arbitrarily small, forcing $`u = 0` (`ladder_eq_zero_of_carleman`).
:::

```
#check @BookProof.CarlemanUnboundedHop.kernelOp
#check @BookProof.CarlemanUnboundedHop.kernelOp_symmetric
#check @BookProof.CarlemanUnboundedHop.kernelOp_deficiencyTrivialAt
#check @BookProof.CarlemanUnboundedHop.kernelOp_essentiallySelfAdjoint
#check @BookProof.CarlemanUnboundedHop.kernelOp_stone_flow
```

:::paragraph
Transporting this criterion to an operator statement requires one additional hypothesis:
each column of the kernel lies in $`\ell^2(\mathbb{N})`, so that `kernelOp` maps finitely
supported vectors into $`\ell^2(\mathbb{N})`. Then `kernelOp_deficiencyTrivialAt` shows
both deficiency spaces vanish at every non-real $`z`, `kernelOp_essentiallySelfAdjoint`
concludes essential self-adjointness on the finite-mode core, and `kernelOp_stone_flow`
produces the unitary Stone group.
:::

```
#check @BookProof.CarlemanUnboundedHop.geoHop
#check @BookProof.CarlemanUnboundedHop.geoHop_essentiallySelfAdjoint
#check @BookProof.CarlemanUnboundedHop.geoHop_stone_flow
```

:::paragraph
The geometric-hop witness `geoHop` exhibits an operator that no finite-range criterion can
touch: an *arbitrary* real diagonal $`b_n` — with no growth restriction whatsoever — paired
with off-diagonal entries $`a_{nk} = (1 + \min(n, k)) \, \rho^{|n - k|}` for
$`0 \le \rho < 1`. Every row has infinitely many non-zero entries, yet the amplitude
envelope $`A_n = 1 + n` satisfies $`\sum_n 1/(1+n) = \infty` and the geometric profile
$`\theta(r) = \rho^r` has finite first moment. Hence `geoHop` is essentially self-adjoint
on the finite-mode core and generates a complete Stone flow.
:::

# Honest Boundaries and Summary

:::paragraph
The Carleman ladder removes every sign, ellipticity, equilibrium, mode-coupling, and
finite-range restriction for quadratic and slowly growing hop operators on Hermite and
occupation cores. Its honest boundary is the **growth rate** of the off-diagonal
amplitudes: Carleman's condition $`\sum_N 1/A_N = \infty` permits $`A_N` to grow like
$`N` or $`N \log N`, but not superlinearly with convergent reciprocals or exponentially.
In particular, the exponential wall of the Starobinsky scalaron potential in the Hermite
basis produces off-diagonal amplitudes of order $`e^{c\sqrt{N}}`, for which
$`\sum_N e^{-c\sqrt{N}} < \infty` and the Carleman criterion falls silent. That
exponential-wall regime requires non-Carleman wall-coercivity and Faris–Lavine tools
treated in {ref "diffeomorphisms-gravity"}[the gravity chapters] and
{ref "second-quantization-esa"}[the second-quantization chapter].
:::
