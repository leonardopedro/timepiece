import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Ultrafinitist Solovay–Mehler–Kopperman Theory" =>
%%%
tag := "ultrafinitist-smk"
%%%

# Orientation: From Decidable to Ultrafinitist

The foundation laid in {ref "pa-free-chapter"}[Completeness without Peano Arithmetic],
{ref "solovay-tensor"}[the Solovay–Kopperman tensor product], and
{ref "statistical-model-theory"}[statistical model theory] is _decidable_ in its pure
geometric fragment, but it is *not ultrafinitist*. Five structural features still rely
on actual infinity or super-polynomial resources:

1. *Hilbert's Hotel in the tail:* `tailTensorEquiv_map` ($`\Gamma \otimes \Gamma \cong \Gamma`)
   and `enlargeEquiv_map` ($`N \mapsto N+k`) duplicate and consume infinite coordinates at
   zero resource cost.
2. *Actual limits and uncountable scalars:* the infinite product
   $`(\mathbb{R}^{\mathbb{N}}, \gamma)` takes the $`d \to \infty` Mehler limit over
   uncountable $`\mathbb{R}` and passes to a Cauchy completion.
3. *Non-elementary decision complexity:* full first-order real-closed-field decision
   (Tarski / Solovay–Arthan–Harrison) has a doubly exponential $`2^{2^{\Omega(q)}}` lower
   bound in quantifier alternations $`q`.
4. *Unbounded ladder algebra:* the canonical commutation relation $`[a, a^\dagger] = I`
   forces unbounded operators (the Wintner–Wielandt obstruction).
5. *Sorites inconsistency under idempotent logic:* sharp projections ($`P^2 = P`) cannot
   support a locally stable feasibility predicate without contradiction.

This chapter derives an *Ultrafinitist Solovay–Mehler–Kopperman theory*
($`\mathrm{U\text{-}SMK}`) directly from those ingredients by replacing the
$`M, D \to \infty` limit with a strictly finite dyadic pre-limit and replacing sharp
projections with Mehler-damped effects. The entire formal development lives in the
self-contained `BookProof/Ultrafinitism/` component (`sorry`-free and custom-axiom-free).

# The Strictly Finite Krawtchouk–Mehler Tail

Fix a coordinate capacity $`R \in \mathbb{N}` and a microscopic block width $`M = 4^q`
($`q \in \mathbb{N}`). Instead of $`\mathbb{R}^{\mathbb{N}}` with the infinite product
Gaussian $`\gamma`, each tail coordinate lives on the finite Boolean hypercube
$`\Omega_M = \{-1, +1\}^M` (`BitCube M`) with the uniform rational expectation
$`\mathbb{E}_M` (`cubeExpect M`). Every point $`\xi \in \Omega_M^R` has exact norm
squared $`RM`, yet distinct coordinate blocks are strictly independent.

For $`M = 4^q`, $`\sqrt{M} = 2^q` is an integer, so the scaled coordinate sum
$`Z^{(q)}(\xi) = 2^{-q}\sum_{i=1}^{4^q} \xi_i` (`dyadicGauss q`) takes only exact
dyadic rational values, with exact mean $`0`, exact variance $`1`, and exact fourth
moment $`3 - 2/4^q`. No real numbers, $`\pi`, $`e^{-x^2}`, or metric completion are used.

*Worked example ($`M = 4`, $`q = 1`).* On the $`16`-vertex hypercube
$`\Omega_4 = \{-1, +1\}^4` with $`\sqrt{4} = 2`, the observable
$`Z^{(1)}(\xi) = \tfrac{1}{2}(\xi_1 + \xi_2 + \xi_3 + \xi_4)` takes values
$`\{-2, -1, 0, +1, +2\}` with exact counts $`(1, 4, 6, 4, 1)` out of $`16`.
Hence

$$`\mathbb{E}_4[Z^{(1)}] = 0, \qquad
\mathbb{E}_4\bigl[(Z^{(1)})^2\bigr] = \frac{2\cdot 1\cdot 4 + 2\cdot 4\cdot 1}{16} = 1, \qquad
\mathbb{E}_4\bigl[(Z^{(1)})^4\bigr] = \frac{2\cdot 1\cdot 16 + 2\cdot 4\cdot 1}{16} = \frac{5}{2} = 3 - \frac{2}{4^1},`

exhibiting every moment as an exact dyadic rational.

```
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.dyadicGauss_mean
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.dyadicGauss_variance
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.dyadicGauss_fourth_moment
```

Replacing the continuous Hermite polynomials are the *unnormalized Krawtchouk modes*
$`K_n^{(M)}` (`krawtchouk M n`), defined as sums of degree-$`n` Walsh characters
`walsh S`. They vanish identically above the degree horizon $`n > M` (`krawtchouk_gt`),
satisfy exact integer orthogonality with squared norm $`\binom{M}{n}`, and obey the exact
finite-horizon ladder identity:

$$`K_1^{(M)}\,K_{n+1}^{(M)} = (n+2)\,K_{n+2}^{(M)} + (M - n)\,K_n^{(M)}.`

Because every factor is an integer, multiplying polynomials closes strictly inside
degrees $`0 \le n \le M` over $`\mathbb{Q}`. Moreover, the Bonami–Beckner bit-flip channel
`discreteMehler` at noise parameter $`\rho` is a self-adjoint Markov semigroup whose
exact eigenfunctions are the Krawtchouk modes, with eigenvalues $`\rho^n`.

```
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.walsh_inner
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.krawtchouk_inner
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.krawtchouk_gt
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.krawtchouk_one_mul_succ
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.discreteMehler_krawtchouk
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.discreteMehler_selfAdjoint
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.discreteMehler_comp
```

# Deformed CCR and Resolution of Wintner–Wielandt

On the $`(M+1)`-dimensional Krawtchouk degree space, the finite-horizon ladder factor
$`c_n = \sqrt{(n+1)(1 - n/M)}` (`ladderCoeff M n`) defines bounded adjoint ladder
operators `creOp M` ($`a_M^\dagger`) and `annOp M` ($`a_M`). Creation automatically halts
at the ceiling $`n = M` (`creOp_top`), both operators have norm squared bounded by
$`M + 1`, and they satisfy the *deformed canonical commutation relation*:

$$`[a_M, a_M^\dagger] = I - \frac{2}{M}\,\hat{N}.`

Taking the trace over $`0 \le k \le M` gives $`\sum_{k=0}^M (1 - 2k/M) = 0` identically
(`trace_deformed_ccr_eq_zero`), dissolving the Wintner–Wielandt obstruction (`ChapterCcrNoBounded`).
On every feasible grade $`k \le d \ll M`, the commutator defect from $`I` is bounded
explicitly by $`2d/M` (`deformed_ccr_defect_bound`).

```
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.annOp_vac
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.creOp_top
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.dot_creOp_eq_dot_annOp
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.deformed_ccr
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.trace_deformed_ccr_eq_zero
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.deformed_ccr_defect_bound
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.creOp_norm_sq_le
#check @BookProof.Ultrafinitism.ChapterDeformedCCR.annOp_norm_sq_le
```

# Gegenbauer–Hermite Limit (López–Temme) and Constant-in-M Interior CCR

Replacing the finite Boolean-hypercube Krawtchouk algebra on `BitCube M` by the
continuous-sphere Gegenbauer $`\to` Hermite asymptotics of
[López and Temme (1999)](https://ir.cwi.nl/pub/4562) (eqs. (1.1)–(1.4) and
(3.2)–(3.11)) eliminates the bulk
$`-(2/M)\hat{N}` CCR deformation on every interior mode $`k < M`.

In `BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean` (purely constructive over
$`\mathbb{Q}`, zero `Real.sqrt`), rescaled Gegenbauer polynomials
$`G_n^{(\gamma)}(x) = n!\,\gamma^{-n/2} C_n^{(\gamma)}(x/\sqrt{\gamma})`
(`gegenbauerRescaledQ`) satisfy the polynomial bridge
$`s^n G_n^{(s^2)}(x) = n!\, C_n^{(s^2)}(x/s)` (`gegenbauerRescaledQ_eq_factorial_mul`)
and converge at explicit rational rate
$`|G_n^{(\gamma)}(x) - H_n(x)| \le E_n(1 + |x|)^n/\gamma`
(`lopez_temme_gegenbauer_to_hermite_rate`), while the López–Temme expansion
coefficients `lopezCoeff` obey the recurrence bounds
$`c_k(x,\gamma) = O(\gamma^{\lfloor k/3\rfloor})` (`lopezCoeff_degree_bound`) and
$`c_k(0,\gamma) = O(\gamma^{\lfloor k/4\rfloor})` (`lopezCoeff_degree_bound_zero`).

Likewise, normalized hyperspherical even moments `gegenbauerMoment` (at sphere
parameter $`\lambda` and order $`2k`) and Jacobi ladder weights
`gegenbauerLadderSq` (at parameter $`\lambda` and degree $`n`) converge to
their Gaussian/Hermite targets at explicit rates $`O(k(k+1)/\lambda)` and
$`O((n+1)^2/\lambda)` independently of any degree cutoff $`M`.

Passing directly to the $`n!`-weighted Hermite inner product `gaussDot` on
`Fin (M + 1) → ℚ` defines constant-step ladder operators `hermCreOp M` ($`a_M^\dagger`)
and `hermAnnOp M` ($`a_M`) with exact rational adjointness, exact number identity
$`a_M^\dagger a_M = \hat{N}` on all $`0 \le k \le M` (`hermCreOp_hermAnnOp_eq_numOp`),
and an *exact constant-in-$`M` interior CCR*:

$$`[a_M, a_M^\dagger] v_k = v_k \quad (0 \le k < M),
   \qquad [a_M, a_M^\dagger] = I - (M + 1)\,\Pi_M.`

Because $`[a_M, a_M^\dagger]` equals $`1` on every interior grade $`k < M` and
$`-M` on the sole top boundary projector $`\Pi_M = |M\rangle\langle M|`, the global
trace vanishes identically (`trace_constant_ccr_eq_zero`), interior commutators are
strictly invariant under horizon enlargement `embedHorizon` (`constant_ccr_horizon_invariant`),
both ladder operators remain bounded by $`M`, and the ceiling projector $`\Pi_M` is
Mehler-damped by $`(1 - \beta)^M \le (1 + M\beta)^{-1}`
(`constant_ccr_ceiling_mehler_suppressed`). Meanwhile, `ChapterKrawtchoukTail` and
`ChapterDeformedCCR` remain intact whenever a discrete binary hypercube `BitCube M`
is needed (such as Walsh parity and low-degree Boolean obstructions).

## From Gegenbauer Polynomials to Creation and Annihilation Operators

Why do hyperspherical Gegenbauer polynomials induce creation and annihilation operators
whose interior commutator is constant in $`M`? Three algebraic steps make the map explicit:

1. *Coordinate multiplication as a Gegenbauer ladder:* on the finite sphere $`S^{2\lambda}`,
   multiplying a Gegenbauer polynomial by the rescaled coordinate $`y = \sqrt{2\lambda}\,u`
   (or $`2x` in `gegenbauerRescaledQ_mul_eq_ladder`) splits via the three-term recurrence into
   a *raising* step ($`n \mapsto n + 1`) plus a *lowering* step ($`n \mapsto n - 1`). In the
   orthonormal hyperspherical basis $`\widehat{C}_n^{(\lambda)}`, this defines the finite-sphere
   ladder decomposition

   $$`y\,\widehat{C}_n^{(\lambda)}
      = \sqrt{w_n^{\mathrm{Geg}}(\lambda)}\,\widehat{C}_{n+1}^{(\lambda)}
      + \sqrt{w_{n-1}^{\mathrm{Geg}}(\lambda)}\,\widehat{C}_{n-1}^{(\lambda)}
      = (a_\lambda^\dagger + a_\lambda)\,\widehat{C}_n^{(\lambda)},`

   with squared ladder weight $`w_n^{\mathrm{Geg}}(\lambda)` (`gegenbauerLadderSq`).
2. *Why the Gegenbauer commutator is already independent of $`M`:* unlike Krawtchouk
   polynomials (which vanish above degree $`M` and therefore force the weight
   $`(n+1)(1 - n/M)` to depend on $`M`), Gegenbauer harmonics exist at every degree $`n` for
   fixed $`\lambda > 0`. Truncating $`a_\lambda^\dagger, a_\lambda` at degree $`M` yields
   interior commutator diagonal entries `gegenbauerCommDiag` at $`(\lambda, k)`
   ($`w_k^{\mathrm{Geg}}(\lambda) - w_{k-1}^{\mathrm{Geg}}(\lambda)` for $`0 \le k < M`)
   that depend *only* on $`\lambda` and $`k` — never on $`M` — while telescoping to trace zero
   against the ceiling entry $`-w_{M-1}^{\mathrm{Geg}}(\lambda)` (`gegenbauerCommDiag_trace_zero`).
3. *López–Temme limit $`\lambda \to \infty` recovers `hermCreOp` and `hermAnnOp`:* as
   $`\lambda \to \infty`, `gegenbauerLadderSq_convergence_bound` drives
   $`w_n^{\mathrm{Geg}}(\lambda) \to n + 1` at rate $`O((n + 1)^2/\lambda)` and
   `gegenbauerCommDiag_sub_one_bound` drives $`[a_{\lambda,M}, a_{\lambda,M}^\dagger]_k \to 1`
   at rate $`O((k + 2)^2/\lambda)`. Simultaneously, the rescaled Gegenbauer basis tends to
   Hermite (`lopez_temme_gegenbauer_to_hermite_rate`), turning coordinate multiplication
   $`y = a_\lambda^\dagger + a_\lambda` into the exact rational Hermite ladder identity

   $$`y\,\mathrm{He}_{n+1}(y) = \mathrm{He}_{n+2}(y) + (n + 1)\,\mathrm{He}_n(y),`

   proved in `probHermiteQ_mul_eq_cre_add_ann`, whose two pieces are literally
   `hermCreOp M` ($`a_M^\dagger`) and `hermAnnOp M` ($`a_M`) inside `hermPosOp M`.

## Why the Ceiling Mode Must Carry -M (Finite vs. Infinite Trace)

Three facts explain why the single top grade $`k = M` carries $`-M`, why finite dimension
forces trace zero, and why infinite dimension avoids that constraint:

1. *Mechanical origin at $`k = M`:* on the $`(M + 1)`-dimensional space, creation must halt
   at the top grade ($`a_M^\dagger |M\rangle = 0`, `hermCreOp_top`), so
   $`a_M a_M^\dagger |M\rangle = 0`. Annihilation still lowers $`|M\rangle` to
   $`|M - 1\rangle` and $`a_M^\dagger` restores it, giving
   $`a_M^\dagger a_M |M\rangle = M |M\rangle` (`hermCreOp_hermAnnOp_eq_numOp`). Subtracting
   forces $`[a_M, a_M^\dagger]|M\rangle = (0 - M)|M\rangle = -M|M\rangle`
   (`constant_ccr_ceiling`).
2. *Structural origin — cyclic trace invariance:* for any finite $`(M + 1) \times (M + 1)`
   matrices $`A, B`, $`\mathrm{Tr}(AB) = \mathrm{Tr}(BA)`, so $`\mathrm{Tr}([A, B]) = 0`
   unconditionally. Because the $`M` interior grades $`0 \le k < M` each contribute $`+1`
   (summing to $`+M`), the single remaining mode $`k = M` is forced to contribute $`-M` so
   that $`M \cdot 1 + (-M) = 0` (`trace_constant_ccr_eq_zero`). Whereas `ChapterDeformedCCR`
   spreads this trace cancellation linearly across all grades via $`1 - 2k/M`,
   `ChapterGegenbauerCCR` concentrates it entirely into the single Mehler-damped ceiling
   projector $`\Pi_M`.
3. *Why infinite $`M` avoids trace zero:* in finite dimension both products have the exact
   same finite trace

   $$`\mathrm{Tr}(a_M a_M^\dagger) = \sum_{k=0}^{M-1} (k + 1)
      = \frac{M(M+1)}{2} = \sum_{k=0}^{M} k = \mathrm{Tr}(a_M^\dagger a_M),`

   so their difference vanishes identically. As $`M \to \infty` on $`\ell^2(\mathbb{N})`,
   both sums diverge to $`+\infty` ($`\infty - \infty`): neither $`a a^\dagger` nor
   $`a^\dagger a` is trace-class or bounded, the compensating $`-M` boundary term is pushed
   off to infinity, and the formal diagonal sum of $`[a, a^\dagger] = I` becomes
   $`\sum_{k=0}^{\infty} 1 = +\infty \neq 0`. By the Wintner–Wielandt theorem
   (`ChapterCcrNoBounded`), no pair of bounded operators can satisfy $`[a, a^\dagger] = I`
   globally, so pushing the deviation into the single Mehler-suppressed ceiling mode
   $`|M\rangle` is as close to constant $`[a, a^\dagger] = I` as finite dimension allows.

## The 2M-Dimensional Mirrored-Tent Formalism (Bounded ±1 CCR)

If one wants the *operator norm* of the commutator $`\|[a_M, a_M^\dagger]\|_{\mathrm{op}}` to stay
bounded by $`1` everywhere — eliminating the $`-M` spike at $`|M\rangle` while keeping
$`\operatorname{Tr}([a_M, a_M^\dagger]) = 0` and exact compatibility with the Gegenbauer
$`\to` Hermite limit — the mirrored-tent construction in
`BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean` builds the
*`2M`-dimensional mirrored-tent ladder* on $`\mathrm{Fin}(2M) \to \mathbb{Q}`:

1. *Symmetric tent weights:* Define $`w_k = \min(k+1,\, 2M - 1 - k)` for
   $`0 \le k < 2M - 1` and $`w_{2M-1} = 0` (`tentWeight`). Its profile climbs linearly
   $`1, 2, \dots, M` on the physical sector $`0 \le k < M` and descends symmetrically
   $`M - 1, \dots, 2, 1, 0` on the mirror closure sector $`M \le k < 2M`. Under the
   induced rational inner product `tentDot` (with `tentNormSq M k = k!` for all $`k \le M`),
   $`a_M^\dagger` and $`a_M` (`tentCreOp`, `tentAnnOp`) are exact adjoints
   (`tentDot_tentCreOp_eq_tentAnnOp`) with bounded operator norms $`\|a_M\|_{\mathrm{op}}^2 \le M`
   and $`\|a_M^\dagger\|_{\mathrm{op}}^2 \le M` (`tentCreOp_norm_sq_le`,
   `tentAnnOp_norm_sq_le`).
2. *Constant $`\pm 1` CCR and zero trace:* Because successive weight differences equal
   $`w_k - w_{k-1} = +1` on $`0 \le k < M` and $`w_k - w_{k-1} = -1` on
   $`M \le k < 2M`, the commutator satisfies
   $$`[a_M, a_M^\dagger]|k\rangle =
      \begin{cases} +|k\rangle & (0 \le k < M), \\ -|k\rangle & (M \le k < 2M) \end{cases}`
   (`tent_ccr_full`), anti-commutes with the mirror involution $`|k\rangle \leftrightarrow
   |2M - 1 - k\rangle` (`tent_ccr_involution`), and has vanishing global trace by exact
   $`(+1) + (-1)` pairing (`trace_tent_ccr_eq_zero`).
3. *Compatibility with Gegenbauer $`\to` Hermite:* Replacing $`k+1` by the finite-sphere
   squared ladder weight `tentGegenbauerLadderSq` (equal to `gegenbauerLadderSq`
   on $`k < M` and mirrored to $`2M - 2 - k` on $`M \le k < 2M - 1`) gives a finite-sphere
   commutator diagonal that sums identically to $`0` (`tentGegenbauerCommDiag_trace_zero`)
   and converges at rate $`O(1/\lambda)` to $`+1` on $`k < M` and $`-1` on $`M \le k < 2M`
   (`tentGegenbauerCommDiag_tendsto_pm_one`). Moreover, the Jacobi three-term recurrence
   generated by `tentPosOp` (`tentPoly_three_term`) agrees identically with the probabilistic
   Hermite polynomials `probHermiteQ k x` across all physical modes $`0 \le k \le M`
   (`tentPoly_eq_probHermiteQ`).
4. *Physical vs. mirror closure caveats:* Two algebraic features separate the mirror sector
   from the physical sector: (i) for $`k > M`, the polynomials `tentPoly M k` follow the
   descending weights and are *mirror closure modes*, not Hermite or Gegenbauer polynomials;
   and (ii) while $`a_M^\dagger a_M |k\rangle = k |k\rangle` on $`0 \le k \le M`
   (`tentCreOp_tentAnnOp_physical`), on the mirror sector it folds back as
   $`a_M^\dagger a_M |k\rangle = (2M - k)|k\rangle` (`tentCreOp_tentAnnOp_mirror`).
   Therefore, any physical Hamiltonian must either use the monotone grade number operator
   `tentNumOp` ($`k |k\rangle`) together with interior support clearance $`k < M` or damp
   all mirror modes $`k \ge M` via the Mehler bound $`(1 - \beta)^k \le 1 / (1 + M\beta)`
   (`tent_mirror_mehler_suppressed`).

```
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerQ_two
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerRescaledQ_eq_factorial_mul
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.lopez_temme_gegenbauer_to_hermite_rate
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.lopezCoeff_four
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.lopezCoeff_degree_bound
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.lopezCoeff_degree_bound_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerMoment_convergence_bound
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerLadderSq_convergence_bound
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerRescaledQ_mul_eq_ladder
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.probHermiteQ_mul_eq_cre_add_ann
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerCommDiag_trace_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gegenbauerCommDiag_sub_one_bound
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gaussDot_hermCreOp_eq_hermAnnOp
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.hermCreOp_top
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.hermCreOp_hermAnnOp_eq_numOp
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_interior
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_ceiling
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_full
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.trace_constant_ccr_eq_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_horizon_invariant
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_ceiling_mehler_suppressed
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentGegenbauerCommDiag_trace_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentGegenbauerCommDiag_tendsto_pm_one
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentPoly_eq_probHermiteQ
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentDot_tentCreOp_eq_tentAnnOp
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentCreOp_tentAnnOp_physical
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentCreOp_tentAnnOp_mirror
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tent_ccr_full
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tent_ccr_involution
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.trace_tent_ccr_eq_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentCreOp_norm_sq_le
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentAnnOp_norm_sq_le
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tent_mirror_mehler_suppressed
```

# Resource-Accounting Tensor Product and No Hilbert's Hotel

In $`\mathrm{U\text{-}SMK}`, every system carries an explicit tail coordinate budget
$`R \in \mathbb{N}`: the carrier is $`X \times \Omega_M^R` (`X × MultiTail R M`), with
an arbitrary rational probability `FiniteProb X` on the head and the uniform dyadic
Gaussian law on the tail.

* *Head-only decoupling:* inner products of head-only observables eliminate the entire
  $`R`-coordinate tail in $`O(1)` (`ultra_inner_reduces_to_head`).
* *Budget-consuming enlargement:* peeling $`k` Gaussian coordinates from a tail of
  capacity $`k + R` leaves a residual tail of capacity $`R` while conserving total
  coordinates (`ultra_enlarge_expect_eq`).
* *Additive-budget tensor product:* combining systems of capacities $`R_1` and $`R_2`
  adds their tail budgets to $`R_1 + R_2`, and pure-tensor inner products multiply
  (`ultra_tensor_expect_eq`, `ultra_tensor_inner_mul`).
* *No Hilbert's Hotel:* whenever $`M > 0` and $`R_2 > 0`, no bijection exists between
  `MultiTail (R₁ + R₂) M` and `MultiTail R₁ M` (`no_hilbert_hotel_tail`).
* *Low-degree indistinguishability:* any two finite laws agreeing on a bounded
  observable basis yield identical expectations across its linear span
  (`low_degree_indistinguishable`).

```
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.tailExpect_split
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.ultra_inner_reduces_to_head
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.ultra_enlarge_expect_eq
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.ultra_tensor_expect_eq
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.ultra_tensor_inner_mul
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.no_hilbert_hotel_tail
#check @BookProof.Ultrafinitism.ChapterUltrafinitistTensor.low_degree_indistinguishable
```

# Feasible Polynomial-Time Gram Decidability

Instead of unbounded quantifier alternations in real closed fields, a finite-channel
rational query over $`m` vectors in a residual subspace of capacity $`R` asks whether a
symmetric rational $`m \times m` Gram matrix $`G \in \mathbb{Q}^{m \times m}` is positive
semidefinite of rank at most $`R` (`HasBoundedGramFactor G R`).

The computable function `decideGram G R` runs $`O(m^3)` rational Schur-complement
elimination over $`\mathbb{Q}` (zero square roots, zero floating point). Both
*soundness* (`decideGram_sound`) and *completeness* (`decideGram_complete`) are
proved for every symmetric rational matrix `G`: `decideGram G R = true` holds if and
only if $`G` admits an exact positive-diagonal factorization of rank $`\le R`
(`decideGram_iff`).

Running `decideGram` on the two-channel example from {ref "solovay-tensor"}[the tensor
chapter] reproduces the geometric thresholds while enforcing finite capacity:
$`\left(\begin{smallmatrix}1&3/5\\3/5&1\end{smallmatrix}\right)` passes at capacity
$`R = 2` and fails at $`R = 1`, $`\left(\begin{smallmatrix}1&6/5\\6/5&1\end{smallmatrix}\right)`
fails at every capacity, and the $`3 \times 3` identity fails at capacity $`R = 2`.

*Worked $`2 \times 2` Schur-elimination trace.* For
$`G = \left(\begin{smallmatrix}1 & 3/5 \\ 3/5 & 1\end{smallmatrix}\right)`,
eliminating the first pivot $`G_{00} = 1 > 0` consumes one unit of capacity and
produces the $`1 \times 1` Schur complement

$$`S_1 = 1 - \frac{(3/5)^2}{1} = \frac{16}{25} > 0,`

which requires a second positive pivot, so total rank is $`2`: `decideGram G R`
returns `true` for $`R = 2` (`twoChannel_three_fifths_rank2`) and `false` for
$`R = 1` (`twoChannel_three_fifths_rank1_false`). For
$`G' = \left(\begin{smallmatrix}1 & 6/5 \\ 6/5 & 1\end{smallmatrix}\right)`,
the same first pivot $`G'_{00} = 1 > 0` yields Schur complement
$`1 - 36/25 = -11/25 < 0`, failing positivity immediately
(`twoChannel_six_fifths_false`).

```
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.HasBoundedGramFactor
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.decideGram
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.decideGram_sound
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.decideGram_complete
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.decideGram_iff
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.isRatPSD_of_decideGram
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.twoChannel_three_fifths_rank2
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.twoChannel_three_fifths_rank1_false
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.twoChannel_six_fifths_false
#check @BookProof.Ultrafinitism.ChapterGramPolyDecision.id3_gram_rank2_false
```

# Mehler-Damped Feasibility, Sorites Consistency, and Parikh Bounds

Replacing sharp projections (`ModelStatement`) with finite symmetric effects
$`0 \le E \le I` (`FiniteEffect`) turns the discrete Mehler semigroup $`T_\rho`
($`\rho = 1 - \beta`, $`0 < \beta < 1`) into an internal *graded feasibility operator*
`mehlerFeasEffect` at parameter $`1 - \beta`. On grade-$`k` states, its truth value is $`(1 - \beta)^k`.

The theorem `sorites_consistency_theorem` proves that four seemingly conflicting
ultrafinitist requirements hold *simultaneously without contradiction*:
1. grade $`0` has exact truth value $`1`;
2. each step $`n \to n + 1` changes truth value by at most $`\beta`;
3. at every grade $`k \le M`, truth value is bounded by $`(1 + k\beta)^{-1}`;
4. for any detection threshold $`\varepsilon > 0`, every grade
   $`k \ge (\varepsilon^{-1} - 1)/\beta` falls below $`\varepsilon` — dissolving
   smoothly into Gaussian noise long before hitting the hard combinatorial wall $`M`.

Along any deduction chain of $`L` approximate steps with per-step operator error $`\le \beta`,
`parikh_proof_chain_drift` proves that the total truth-value drift is bounded by
$`L\,\beta\,\|v\|^2` — an internal quantitative version of Parikh's proof-length bound.
Finally, `ultraMul` unifies `ChapterFiniteArithmeticPrior` with the Krawtchouk tail:
multiplication is exact inside `[0, B)`, and overflow transitions to `dyadicGauss q`
with certified mean $`0` and variance $`1`.

```
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.FiniteEffect
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.FiniteEffect.truthVal_not
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.finite_approximate_proof_error
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.mehlerFeasEffect
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.sorites_consistency_theorem
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.parikh_proof_chain_drift
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.ultraMul
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.ultraMul_exact_below
#check @BookProof.Ultrafinitism.ChapterMehlerFeasibility.ultraMul_overflow_moments
```

# Ultrafinitist Hashimoto/SIRK and M-Controlled Convergence

This section gives the ultrafinitist, purely rational counterpart of the
shift-invert rational Krylov (SIRK) solver developed in Part VI
({ref "navier-stokes-hashimoto"}[the Hashimoto selection] and
{ref "sirk-reliability"}[SIRK reliability]). In the continuous theory, applying
the bounded resolvent $`X = (H + \gamma I)^{-1}` to an unbounded operator $`H`
requires two analytic external inputs — Crouzeix's inequality on a complex
numerical-range domain $`\Sigma` and an $`e^{-hm}` rational approximation bound —
to control $`\|e^{-itH} v - V_m \psi(B_m) V_m^* v\|`.

In $`\mathrm{U\text{-}SMK}` (`BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean`),
fixing a finite horizon $`M` turns the entire Hashimoto/SIRK pipeline into exact
finite-dimensional linear algebra over $`\mathbb{Q}`, completely free of complex
contours and Crouzeix hypotheses:

1. *Rational Hashimoto shift-invert and shift transfer:* For any rational Hamiltonian
   $`H` lower-bounded by $`e` (`IsLowerBounded H e`) and $`e + \gamma > 0`,
   `uHashimoto_shift_bound` proves $`\|(H + \gamma I)v\|^2 \ge (e + \gamma)^2 \|v\|^2`,
   giving $`\|X\| \le (e + \gamma)^{-1}` (`uShiftInvert_opBound`), exact resolvent
   perturbation $`\|R_1 - R_2\| \le \|H_1 - H_2\|/(e + \gamma)^2`
   (`uShiftInvert_perturbation_bound`), and the exact shift-transfer identity
   $`(I - \tau X)^{-1} X = (H + (\gamma - \tau)I)^{-1}`
   (`hashimoto_shift_transfer_identity`).

2. *Unconditional Krylov compression and geometric remainder:* Given a rational isometric
   basis $`V^\top V = I` whose range contains the Krylov iterates $`\{X^j v : j < k\}`,
   `uKrylov_poly_transfer` proves exact polynomial transfer to $`B = V^\top X V` without
   any external spectral assumption. Using the degree-$`k` Neumann–SIRK polynomial
   $`p_k(X) = \sum_{j<k} (\tau X)^j` (`neumannPoly`) and its exact algebraic remainder
   $`(I - \tau X)^{-1} - p_k(X) = (I - \tau X)^{-1}(\tau X)^k`
   (`neumann_remainder_identity`), `uSirk_error_bound` proves unconditionally for
   $`q = \tau r < 1`:

   $$`\|(I - \tau X)^{-1} v - V(I - \tau B)^{-1} V^\top v\|^2 \le (2 q^k / (1 - q))^2 \|v\|^2.`

   The rank-truncated variant `uSirk_error_bound_leaky` adds exact linear dependence
   $`(1 - q)^{-1}\delta` on the discarded seed component $`\delta \ge \|v - V V^\top v\|`,
   and `uSirk_restart_accumulation` recovers linear $`n\,\varepsilon` accumulation over $`n`
   restarts.

3. *Convergence with tolerance controlled by the horizon $`M`:*
   * *Horizon-order decay (`uSirk_converges_at_horizon`):* When $`q = 1 - \beta`
     ($`0 < \beta < 1`), Krylov order $`M` guarantees error at most
     $`\frac{2}{\beta(1 + M\beta)}\|v\|`, shrinking as $`O(1/M)` with $`M`.
   * *Logarithmic-step $`1/M` convergence (`uSirk_converges_to_M_tol_log_steps`):* When
     $`q \le 1/2` and $`8 \le M`, just $`m = \lfloor\log_2 M\rfloor + 3 \le M` Krylov
     steps suffice to drive the error below $`(1/M)\|v\|`, while `uSirk_order_mehler_feasible`
     verifies that grade $`m` remains strictly feasible under `mehlerFeasEffect M (1 - 1/M)`
     with truth value at least $`1 - m/M > 0`.
   * *Exact full-horizon termination & combined defect:* At full horizon dimension
     $`M + 1`, `uSirk_exact_at_full_horizon` proves the reconstruction error vanishes
     identically. For a horizon-$`M` deformed-CCR Hamiltonian defect
     $`\|H_{\mathrm{ref}} - H_M\| \le C_{\mathrm{ccr}}/M` (`deformed_ccr_defect_bound`),
     `uSirk_horizon_total_tolerance` combines Hamiltonian perturbation and Krylov truncation
     into an explicit $`O(1/M + q^m)` rational bound.

4. *Certificates and Krawtchouk instantiation:* `uSirk_isometry_decideGram` certifies via
   `decideGram` that an isometric Krylov basis of size $`m \le R` embeds inside capacity
   $`R`; `uSirk_ritz_residual_bound` gives the rational Ritz residual certificate
   $`\|Xu - \mu u\|^2 \le \varepsilon^2`; and `krawtchouk_uSirk_converges_to_M_tol`
   instantiates the full theorem on the finite Krawtchouk number Hamiltonian
   $`H_M = \mathrm{diag}(0,1,\dots,M)`.
5. *Finite-horizon stopping rules, Schur head–tail coercivity, and dyadic Cauchy bounds:*
   `uSirk_fullSpace_block_bound` proves the rational block decomposition bound
   $`\|R - V\widehat{B}V^\top\| \le \delta_B + 2\delta_{QP} + \delta_{QQ}`.
   Along the logarithmic Krylov schedule $`m(M) = \lfloor\log_2 M\rfloor + 3`,
   `uSirkBudget_log_antitone_M` shows that the total error budget decreases
   monotonically as the horizon $`M` grows, while `uSirk_finite_M_certifies_U3_gap`
   and `uSirk_finite_M_certifies_U4_gap` give finite-$`M` stopping rules certifying a
   target spectral gap $`\Delta_{\mathrm{cert}}` whenever the tail residual
   $`E_{\mathrm{tail}} < \Delta_{\mathrm{cert}}` leaves positive headroom.
   `uSirk_U4_schur_head_tail_margin` proves pure-$`\mathbb{Q}` Schur coercivity for
   the coupled head–tail quadratic form, and `uSirk_c6_telescoping_bound` bounds the
   accumulated Cauchy increment across dyadic refinement levels $`M_q = 4^{q+2}`
   uniformly by $`(1 + C_{\mathrm{hor}}) / 6`, where $`C_{\mathrm{hor}}` is the
   horizon commutator-defect constant. Under the constant-step Hermite ladder
   (`ChapterGegenbauerCCR`), `krawtchoukNumMat M` equals $`a_M^\dagger a_M`
   identically (`krawtchoukNumMat_eq_hermCre_hermAnn`), and the interior commutator
   defect vanishes ($`C_{\mathrm{hor}} = 0`), tightening the stopping condition to
   $`1 < (\Delta_{\mathrm{cert}} - E_{\mathrm{tail}}) M` and the dyadic Cauchy
   remainder bound to $`1 / 6` (`uSirk_constant_ccr_U4_stopping`,
   `uSirk_constant_ccr_c6_bound`).

## Why Hashimoto/SIRK Alone Cannot Replace the Ultrafinitist Mehler Formalism

One might ask whether an ultrafinitist theory could discard the Mehler/Krawtchouk/Gegenbauer
horizon altogether and take the integer maximum $`M` to be simply a large Krylov subspace
dimension inside the Hashimoto–Nodera Shift-Invert Rational Krylov (SIRK) formalism. In the
repository's architecture, replacing Mehler with SIRK alone is strictly weaker and incomplete,
whereas combining both at separated scales gives the best of each:

1. *Ambient space, operator, and resolvent presupposition:* Hashimoto–Nodera SIRK presupposes an
   already-defined Hilbert space $`\mathcal{H}`, a linear operator $`A`, and a resolvent oracle
   $`X_j = (\gamma_j I - A)^{-1}` at shifts $`\gamma_j = N - h j`. On its own, SIRK supplies no
   finite sample space (`BitCube M` or `MultiTail D M`), no probability measure or reflection
   positivity, no tensor-product resource accounting, and no creation/annihilation CCR algebra.
   Collapsing the universe into the Krylov subspace itself would be circular, because
   $`(\gamma_j I - A)^{-1}` cannot be formulated without a larger ambient operator $`A`.
2. *Seed dependence and finite-rank obstructions:* The rational Krylov subspace
   $`\mathcal{Q}_M(\{X_j\}, v) = \operatorname{span}\{v, X_1 v, \dots, X_{M-1}\cdots X_1 v\}`
   is tied to a single seed vector $`v`. As `BookProof/Sirk/ChapterFiniteRankObstructions.lean`
   proves (`finiteRank_isometry_norm_sub_ge_one`), any finite-rank projection has whole-space
   operator-norm error at least $`1` against an isometry or non-compact resolvent (attained on
   $`\ker V_M^*`). By contrast, `ChapterGegenbauerCCR` provides a seed-independent degree filtration
   whose horizon inclusions `embedHorizon` are exact isometries.
3. *Non-ultrafinitist analysis and breakdown when $`m \to N/h`:* Hashimoto–Nodera's original
   $`O(e^{-hm})` error theorem relies on Crouzeix's inequality, Toeplitz–Hausdorff convexity,
   Mergelyan's theorem, and complex functional calculus for $`e^z`, under the constraint
   $`1 \le m < N/h`. Pushing the Krylov dimension up to a large integer maximum $`M` forces
   $`N > hM`, injecting an $`e^{hM}` prefactor into $`f_{k,N}` and severely ill-conditioning the
   late shifted solves $`(N - hm)I - A`. Making SIRK ultrafinitist therefore requires replacing
   that analytic bound with the purely algebraic rational Neumann-transfer bound `uSirk_error_bound`
   over $`\mathbb{Q}`.
4. *Loss of logical and probabilistic semantics:* In $`\mathrm{U\text{-}SMK}`, the Mehler
   semigroup $`T_\rho` is not merely a linear solver: it supplies the smooth truth-value decay
   resolving Parikh's Sorites paradox (`sorites_consistency_theorem`, `parikh_proof_chain_drift`),
   the transition from exact arithmetic below $`B` to Gaussian noise above $`B` (`ultraMul`), and
   the reversible Markov kernel underlying pCN/pCNL and Euclidean reflection positivity. Pure SIRK
   provides none of these structures.
5. *Wasting the exponential $`m \sim \log M` separation:* Orthogonalizing and whitening a Krylov
   subspace of dimension $`m` costs $`O(m^2)` inner products and $`O(m^3)` matrix factorization
   work (`decideGram`). Setting the logical integer horizon equal to the Krylov dimension ($`M = m`)
   caps $`M` at hardware matrix limits. Keeping the Mehler/Gegenbauer horizon $`M` large and
   running Crouzeix-free `U-SIRK` inside it at logarithmic rank
   $`m = \lfloor\log_2 M\rfloor + 3 \ll M` (`uSirk_converges_to_M_tol_log_steps`) gains SIRK's
   operator-adapted resolvent compression for stiff or interacting Hamiltonians while keeping
   every matrix operation inside small hardware-feasible SRAM/HBM workspaces.

```
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uHashimoto_shift_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uShiftInvert_perturbation_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.hashimoto_shift_transfer_identity
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uKrylov_poly_transfer
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.neumann_remainder_identity
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_error_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_error_bound_leaky
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_converges_at_horizon
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_converges_to_M_tol_log_steps
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_exact_at_full_horizon
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_horizon_total_tolerance
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_order_mehler_feasible
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_isometry_decideGram
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_ritz_residual_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchouk_uSirk_converges_to_M_tol
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_fullSpace_block_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirkBudget_log_antitone_M
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_finite_M_certifies_U3_gap
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_finite_M_certifies_U4_gap
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_U4_schur_head_tail_margin
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_c6_telescoping_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchoukNumMat_eq_hermCre_hermAnn
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_constant_ccr_U4_stopping
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_constant_ccr_c6_bound
```

# Polynomial Approximation and the P versus NP Problem

At first sight, replacing infinite real spaces by finite polynomial expansions on
`BitCube M` might appear to threaten complexity separations: if every function can be
represented or approximated by polynomials, and polynomial-size checks such as
`decideGram` run in $`O(m^3)` rational operations, why does $`\mathrm{U\text{-}SMK}`
not collapse $`\mathrm{NP}` into $`\mathrm{P}`? Four verified distinctions explain why
universal polynomial representability does *not* decide or collapse
$`\mathrm{P}` versus $`\mathrm{NP}`:

1. *Exact polynomial representation requires exponential basis size:*
   Every function $`f : \Omega_M \to \mathbb{Q}` equals an *exact* multilinear
   Walsh polynomial (`walsh_expansion`). However, the Walsh basis on $`M` bits has
   cardinality $`2^M` (`card_walsh_basis`). Truncating to degree $`\le d` still
   involves $`\sum_{k=0}^d \binom{M}{k}` monomials, which stays polynomial in $`M`
   only for constant degree $`d = O(1)` and grows exponentially whenever
   $`d = \Theta(M)`. Existential representation by a polynomial says nothing about
   *sparse description length* or *polynomial-time evaluation*.

2. *Low-degree $`L^2` and Mehler approximations erase high-degree structure:*
   The maximal-degree parity character $`\chi_{[M]}` (`parity M`) is orthogonal to
   every Walsh character of degree $`< M` (`parity_orth_low_degree`), so *no*
   polynomial of degree $`< M` achieves squared $`L^2` error below $`1`
   (`parity_low_degree_l2_error`) — no better than the identically zero polynomial.
   Moreover, the discrete Mehler channel $`T_\rho` attenuates parity as $`\rho^M`
   (`discreteMehler_parity`): Mehler smoothing yields low-degree approximations only
   by *filtering out* high-degree observables, not by computing them. Notice also that
   polynomial degree over $`\mathbb{Q}` does not even coincide with $`\mathrm{P}`:
   parity is trivially computable in linear time $`O(M)` over $`\mathbb{F}_2` (hence
   in $`\mathrm{P}`), yet has maximal Walsh degree $`M`.

3. *Average-case $`L^2` approximation misses worst-case $`\mathrm{NP}` witnesses:*
   Consider the indicator `pointInd a` of a single satisfying assignment $`a \in \Omega_M`
   (the archetype of `Unique-SAT`). Under the uniform prior `cubeExpect M`, its total
   squared $`L^2` norm is $`2^{-M}` (`pointInd_sq_expect`), and every individual Walsh
   coefficient has magnitude $`2^{-M}` (`pointInd_walshCoeff`). Hence the trivial zero
   polynomial $`p \equiv 0` approximates `pointInd a` to exponentially small $`L^2`
   error $`2^{-M}` while completely missing the worst-case witness ($`\mathbf{1}_a(a) = 1`).
   Distributional / low-degree $`L^2` approximation on $`\Omega_M` cannot capture
   worst-case $`\mathrm{NP}` verification.

4. *Finite-horizon feasibility vs. asymptotic Turing complexity:*
   Classical $`\mathrm{P}` and $`\mathrm{NP}` are asymptotic classes defined as input
   length $`n \to \infty`. Inside any fixed finite horizon $`(D, M, R, B)`, every
   function has a finite lookup table, so a fixed-horizon theory cannot prove or
   refute an asymptotic separation. What $`\mathrm{U\text{-}SMK}` *does* supply is an
   internal resource stratification: feasible algebraic fragments — low spectral degree
   $`d \ll M`, sparse Walsh–Krawtchouk support, and $`O(m^3)` rational Gram checks
   `decideGram` — separate cleanly from noise-dissolved, statistically unobservable
   frontiers (high-degree correlations damped as $`\rho^M`, and rare witnesses of $`L^2`
   mass $`2^{-M}` falling below any threshold $`\varepsilon` under
   `sorites_consistency_theorem`).

_Interpretation (metamathematics, not a Clay theorem):_ This finite spectral picture
aligns naturally with standard Boolean-analysis and low-degree barriers in complexity
theory — such as Linial–Mansour–Nisan ($`\mathrm{AC}^0` Fourier concentration),
Razborov–Smolensky (low-degree polynomial approximation obstacles), and low-degree
statistical hardness heuristics — while remaining strictly disjoint from proving
$`\mathrm{P} = \mathrm{NP}` or $`\mathrm{P} \neq \mathrm{NP}`.

```
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.card_walsh_basis
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.walsh_expansion
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.parity_orth_low_degree
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.parity_low_degree_l2_error
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.discreteMehler_parity
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.pointInd_sq_expect
#check @BookProof.Ultrafinitism.ChapterKrawtchoukTail.pointInd_walshCoeff
```

# Honest Boundary

Everything in `BookProof/Ultrafinitism/` is `sorry`-free and relies only on Lean's
standard axioms (with `ChapterKrawtchoukTail`, `ChapterGegenbauerCCR`,
`ChapterUltrafinitistTensor`, the executable `decideGram` witnesses, and the rational
`U-SIRK` definitions purely constructive over `ℚ`). Specifically, `ChapterGegenbauerCCR`
offers both the $`(M+1)`-dimensional sharp-ceiling realization — isolating the boundary defect
into the single projector $`-(M+1)\Pi_M` at grade $`M` while keeping $`[a_M, a_M^\dagger] = I`
on all interior grades $`k < M` — and the $`2M`-dimensional mirrored-tent realization
$`[a_M, a_M^\dagger] = \pm I` (`+1` on $`0 \le k < M`, `-1` on mirror closure modes
$`M \le k < 2M`, global trace $`0`, and $`\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1`), where
$`k > M` are non-Gegenbauer mirror closure modes and $`a_M^\dagger a_M` folds back to
$`2M - k` on $`k \ge M` (controlled by `tentNumOp` with interior support clearance or
Mehler damping `tent_mirror_mehler_suppressed`). Meanwhile,
`ChapterUltrafinitistSirk` is completely
constructive and Crouzeix-free over `ℚ` for shift-transfer resolvents
$`(I - \tau X)^{-1}` satisfying $`\tau \|X\| < 1`, while general non-normal complex
$`\varphi_k`-functions on unbounded operators remain the classical companion layer in
{ref "sirk-reliability"}[SIRK reliability]. In keeping with
{ref "pa-free-chapter"}[Completeness without Peano Arithmetic] and
`BookProof/Toolbox/PhysMehler.lean`, nothing in $`\mathrm{U\text{-}SMK}` settles the
classical Clay $`\mathrm{P}` versus $`\mathrm{NP}` problem (`SAT ∉ P`): low-degree
and Mehler obstructions are strictly internal finite-horizon facts, separate from
asymptotic Turing complexity. Likewise, the asymptotic analytic bridge showing
convergence of `BitCube M` marginals and Krawtchouk moments to the continuous Gaussian
laws of `ChapterSolovayCoordinates` and `PhysHSGaussian` as $`M, D \to \infty` (via
Berry–Esseen and Diaconis–Freedman) is a separate meta-theoretic companion task,
deliberately kept outside the strictly finite object theory.
