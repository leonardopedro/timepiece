import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Appendix: Alternative Finite-Horizon Commutators and Legacy U-SIRK" =>
%%%
tag := "ultrafinitist-alt-ccr"
number := false
%%%

# Overview

Any pair of bounded operators on a finite-dimensional inner-product space satisfies
$`\operatorname{Tr}([A, B]) = 0`. In the main chapter ({ref "ultrafinitist-smk"}[Ultrafinitist
Solovay–Mehler–Kopperman Theory]), this zero-trace constraint is resolved by the
*$`2M`-dimensional mirrored-tent Gegenbauer–Hermite theory*, whose commutator is identically
$`\pm 1` (`+1` on the physical sector $`0 \le k < M` and `-1` on mirror closure modes
$`M \le k < 2M`), with uniform commutator bound $`\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1`.

Two earlier $`(M + 1)`-dimensional constructions in `BookProof/Ultrafinitism/` satisfy trace
zero with commutators other than $`\pm 1`:
1. *The Krawtchouk deformed CCR (`ChapterDeformedCCR`):* spreads trace cancellation linearly
   across all grades via $`[a_M, a_M^\dagger] = I - \tfrac{2}{M}\hat{N}`.
2. *The $`(M + 1)`-dimensional sharp-ceiling Hermite CCR (`ChapterGegenbauerCCR` §§3–5):*
   keeps $`+1` on $`0 \le k < M` and concentrates the entire compensation into a single
   $`-M` spike at grade $`k = M`, giving $`[a_M, a_M^\dagger] = I - (M + 1)\Pi_M`.

This appendix collects both non-$`\pm 1` commutator formalisms together with the earlier
$`(M + 1)`-dimensional U-SIRK theorems built on top of them.

# The Discrete Krawtchouk–Mehler Tail and Deformed CCR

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
$`\{-2, -1, 0, +1, +2\}` with exact counts $`(1, 4, 6, 4, 1)` out of $`16`. Hence

$$`\mathbb{E}_4[Z^{(1)}] = 0, \qquad
\mathbb{E}_4\bigl[(Z^{(1)})^2\bigr] = \frac{2\cdot 1\cdot 4 + 2\cdot 4\cdot 1}{16} = 1,`

$$`\mathbb{E}_4\bigl[(Z^{(1)})^4\bigr] =
\frac{2\cdot 1\cdot 16 + 2\cdot 4\cdot 1}{16} = \frac{5}{2} = 3 - \frac{2}{4^1},`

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

## The `I - (2/M) N̂` Deformed CCR (`ChapterDeformedCCR`)

On the $`(M+1)`-dimensional Krawtchouk degree space, the finite-horizon ladder factor
$`c_n = \sqrt{(n+1)(1 - n/M)}` (`ladderCoeff M n`) defines bounded adjoint ladder
operators `creOp M` ($`a_M^\dagger`) and `annOp M` ($`a_M`). Creation automatically halts
at the ceiling $`n = M` (`creOp_top`), both operators have norm squared bounded by
$`M + 1`, and they satisfy the *deformed canonical commutation relation*:

$$`[a_M, a_M^\dagger] = I - \frac{2}{M}\,\hat{N}.`

Taking the trace over $`0 \le k \le M` gives $`\sum_{k=0}^M (1 - 2k/M) = 0` identically
(`trace_deformed_ccr_eq_zero`), dissolving the Wintner–Wielandt obstruction (`ChapterCcrNoBounded`).
On every feasible grade $`k \le d \ll M`, the commutator defect from $`I` is bounded
explicitly by $`2d/M` (`deformed_ccr_defect_bound`), rather than vanishing on interior modes.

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

# The (M + 1)-Dimensional Sharp-Ceiling Hermite CCR (-M Spike)

Passing directly to the $`n!`-weighted Hermite inner product `gaussDot` on the
$`(M + 1)`-dimensional space `Fin (M + 1) → ℚ` defines constant-step ladder operators
`hermCreOp M` ($`a_M^\dagger`) and `hermAnnOp M` ($`a_M`) with exact rational adjointness,
exact number identity $`a_M^\dagger a_M = \hat{N}` on all $`0 \le k \le M`
(`hermCreOp_hermAnnOp_eq_numOp`), and an interior CCR equal to $`+I` everywhere except the
sole ceiling mode $`k = M`:

$$`[a_M, a_M^\dagger] v_k = v_k \quad (0 \le k < M),
   \qquad [a_M, a_M^\dagger] = I - (M + 1)\,\Pi_M.`

Because $`[a_M, a_M^\dagger]` equals $`1` on every interior grade $`k < M` and
$`-M` on the sole top boundary projector $`\Pi_M = |M\rangle\langle M|`, the global
trace vanishes identically (`trace_constant_ccr_eq_zero`), interior commutators are
strictly invariant under horizon enlargement `embedHorizon` (`constant_ccr_horizon_invariant`),
both ladder operators remain bounded by $`M`, and the ceiling projector $`\Pi_M` is
Mehler-damped by $`(1 - \beta)^M \le (1 + M\beta)^{-1}`
(`constant_ccr_ceiling_mehler_suppressed`).

## Why the Ceiling Mode Must Carry -M (Finite vs. Infinite Trace)

Three facts explain why the single top grade $`k = M` carries $`-M` in this
$`(M + 1)`-dimensional realization, why finite dimension forces trace zero, and why
infinite dimension avoids that constraint:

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
   spreads this trace cancellation linearly across all grades via $`1 - 2k/M`, and the main
   chapter's $`2M` mirrored-tent theory pairs $`M` copies of $`+1` with $`M` copies of $`-1`,
   the sharp-ceiling $`(M + 1)` construction concentrates all $`-M` compensation into $`\Pi_M`.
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
   globally.

```
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.gaussDot_hermCreOp_eq_hermAnnOp
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.hermCreOp_top
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.hermCreOp_hermAnnOp_eq_numOp
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_interior
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_ceiling
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_full
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.trace_constant_ccr_eq_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_horizon_invariant
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.constant_ccr_ceiling_mehler_suppressed
```

# Earlier (M + 1)-Dimensional U-SIRK Instantiations

The earlier U-SIRK instantiations in `BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean`
were written on `Fin (M + 1) → ℚ` for the Krawtchouk deformed CCR (`deformed_ccr`) and
the sharp-ceiling Hermite CCR (`constant_ccr_full`) before the move to the $`2M`-dimensional
$`\pm 1`-commutator theory:

1. *Full-horizon and Mehler feasibility on `Fin (M + 1)`:*
   `uSirk_exact_at_full_horizon` proves zero reconstruction error once an orthonormal Krylov
   basis fills all $`M + 1` dimensions, while `uSirk_order_mehler_feasible` verifies
   that Krylov order $`m = \lfloor\log_2 M\rfloor + 3` stays feasible under
   `mehlerFeasEffect M (1 - 1 / M)` with truth value at least $`1 - m / M > 0`.
2. *Krawtchouk deformed-CCR U-SIRK (`C_hor > 0`):*
   For the deformed Hamiltonian `krawtchoukNumMat M = diag(0, 1, ..., M)` and shifted
   resolvent `(krawtchoukNumMat M + 2 I)⁻¹`, `krawtchouk_uSirk_converges_to_M_tol` reaches
   tolerance $`1/M` in $`m = \lfloor\log_2 M\rfloor + 3` steps; `uSirk_horizon_total_tolerance`
   tracks the combined perturbation from `deformed_ccr_defect_bound` ($`O(C_{\mathrm{ccr}}/M)`),
   and `uSirk_c6_telescoping_bound` bounds the dyadic `C6` solver remainder uniformly by
   $`(1 + C_{\mathrm{hor}})/6`.
3. *Sharp-ceiling Hermite identification (`C_hor = 0`, `-M Π_M`):*
   On `Fin (M + 1)`, `krawtchoukNumMat M` coincides identically with `hermCreOp M ∘ hermAnnOp M`
   (`krawtchoukNumMat_eq_hermCre_hermAnn`), setting $`C_{\mathrm{hor}} = 0` and tightening
   the stopping rule to $`1 < (\Delta_{\mathrm{cert}} - E_{\mathrm{tail}}) M`
   (`uSirk_constant_ccr_U4_stopping`) and dyadic `C6` remainder to $`1 / 6`
   (`uSirk_constant_ccr_c6_bound`). Concrete rational witnesses at $`M = 2` (`Fin 3`)
   are given by `krawtchouk_uSirk_m2_entry00`, `krawtchouk_uSirk_m2_prop00`, and
   `krawtchouk_uSirk_m2_id3_decideGram`.

The main chapter ({ref "ultrafinitist-smk"}[Ultrafinitist SMK]) now develops the primary
U-SIRK formalism directly on the $`2M`-dimensional $`\pm 1`-commutator space `Fin (2 * M) → ℚ`,
where `[a_M, a_M†] = ±I` everywhere without a $`-M` boundary spike or a $`-(2/M)\hat{N}` bulk
slope.

```
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_exact_at_full_horizon
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_order_mehler_feasible
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_horizon_total_tolerance
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchouk_uSirk_converges_to_M_tol
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchoukNumMat_eq_hermCre_hermAnn
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_c6_telescoping_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_constant_ccr_U4_stopping
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_constant_ccr_c6_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchouk_uSirk_m2_entry00
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchouk_uSirk_m2_prop00
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.krawtchouk_uSirk_m2_id3_decideGram
```
