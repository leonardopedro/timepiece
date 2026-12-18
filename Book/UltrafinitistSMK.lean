import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Ultrafinitist Solovay–Mehler–Kopperman Theory" =>
%%%
tag := "ultrafinitist-smk"
%%%

# Orientation: From ZFC Infinite Limits to the ±1-Commutator Core

The classical Hilbert-space construction developed as the bridge in
{ref "pa-free-chapter"}[Completeness without Peano Arithmetic] and
{ref "solovay-tensor"}[the Solovay–Kopperman tensor product] is _decidable_ in its pure
geometric fragment, but it is *not ultrafinitist*. Five structural features still rely
on actual infinity or super-polynomial resources (while classical model-theoretic
constructions using upward Löwenheim–Skolem cardinals and sharp projections are placed in
{ref "statistical-model-theory"}[Appendix: Classical Model Theory]):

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

This chapter develops the primary foundational formalism of the book — *Ultrafinitist
Solovay–Mehler–Kopperman theory* ($`\mathrm{U\text{-}SMK}_{2M}`) — by replacing the
$`M, D \to \infty` limit with a strictly finite rational pre-limit and replacing sharp
projections with Mehler-damped effects. For Quantum Hamiltonians, this strictly finite
system serves as a self-contained alternative to ZFC, proved approximately numerically
compatible with ZFC for large enough $`M` via the Kopperman bridge immediately following
this chapter. For the canonical commutation relation, the active theory uses exclusively
the *$`2M`-dimensional mirrored-tent Gegenbauer–Hermite ladder* whose commutator equals
$`+I` on the physical sector $`0 \le k < M` and $`-I` on mirror closure modes
$`M \le k < 2M`, giving exact zero trace with uniform commutator bound
$`\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1`. Alternative $`(M + 1)`-dimensional constructions
with commutators other than $`\pm 1` — namely the Krawtchouk deformed CCR $`I - \tfrac{2}{M}\hat{N}`
and the $`-M` sharp-ceiling projector $`I - (M + 1)\Pi_M` — together with their earlier
U-SIRK instantiations are collected in {ref "ultrafinitist-alt-ccr"}[Appendix: Alternative
Finite-Horizon Commutators and Legacy U-SIRK]. The entire formal development lives in the
self-contained `BookProof/Ultrafinitism/` component (with the bridge module
`ChapterKoppermanBridge.lean` connecting it to `ChapterKopperman`, `PhysMehler`,
and `ChapterSirkCrtPrecision`, all `sorry`-free and custom-axiom-free).

# Gegenbauer–Hermite Limit and the 2M-Dimensional ±1-Commutator Formalism

By [López and Temme (1999)](https://ir.cwi.nl/pub/4562) (eqs. (1.1)–(1.4) and (3.2)–(3.11)),
continuous hyperspherical Gegenbauer polynomials converge uniformly on compact sets to the
probabilistic Hermite polynomials as the sphere parameter $`\lambda \to \infty`. Pairing this
asymptotic limit with a symmetric $`2M`-dimensional mirrored closure eliminates *both* the
$`-(2/M)\hat{N}` bulk slope of discrete Krawtchouk polynomials *and* the concentrated $`-M`
ceiling spike of $`(M + 1)`-dimensional sharp truncation, yielding exact $`\pm 1` commutators
everywhere over $`\mathbb{Q}`.

## From Gegenbauer Polynomials to Creation and Annihilation Operators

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
$`O((n+1)^2/\lambda)` independently of any horizon parameter $`M`:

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
2. *Why the Gegenbauer commutator is independent of $`M`:* unlike Krawtchouk polynomials
   (which vanish above degree $`M` and force weights $`(n+1)(1 - n/M)` to depend on $`M`),
   Gegenbauer harmonics exist at every degree $`n` for fixed $`\lambda > 0`, so their interior
   Jacobi weight differences depend only on $`\lambda` and $`k` — never on $`M`.
3. *López–Temme limit $`\lambda \to \infty`:* as $`\lambda \to \infty`,
   `gegenbauerLadderSq_convergence_bound` drives $`w_n^{\mathrm{Geg}}(\lambda) \to n + 1` at
   rate $`O((n + 1)^2/\lambda)` and `gegenbauerCommDiag_sub_one_bound` drives interior
   commutators to $`1` at rate $`O((k + 2)^2/\lambda)`. Simultaneously, the rescaled Gegenbauer
   basis tends to Hermite, turning coordinate multiplication into the exact rational Hermite
   ladder identity

   $$`y\,\mathrm{He}_{n+1}(y) = \mathrm{He}_{n+2}(y) + (n + 1)\,\mathrm{He}_n(y),`

   proved in `probHermiteQ_mul_eq_cre_add_ann`.

## The 2M-Dimensional Mirrored-Tent Formalism (Bounded ±1 CCR)

To close finite-dimensional trace to zero without introducing either a $`-(2/M)\hat{N}` bulk
slope or a $`-M` spike on $`|M\rangle` — while keeping exact compatibility with the
Gegenbauer $`\to` Hermite limit — Section 6 of `BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean`
constructs the *`2M`-dimensional mirrored-tent ladder* on $`\mathrm{Fin}(2M) \to \mathbb{Q}`:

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
   $`(+1) + (-1)` pairing (`trace_tent_ccr_eq_zero`), dissolving the Wintner–Wielandt
   obstruction (`ChapterCcrNoBounded`) with unit commutator norm
   $`\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1`.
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
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentGegenbauerCommDiag_trace_zero
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentGegenbauerCommDiag_tendsto_pm_one
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentPoly_three_term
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
$`R \in \mathbb{N}`: each microscopic tail coordinate lives on `BitCube M`
($`\Omega_M = \{-1, +1\}^M`) with the uniform dyadic law (`dyadicGauss`), so the full
carrier is $`X \times \Omega_M^R` (`X × MultiTail R M`), with an arbitrary rational
probability `FiniteProb X` on the head and the uniform dyadic Gaussian law on the tail.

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
`mehlerFeasEffect` at parameter $`1 - \beta`. On grade-$`k` states, its truth value is
$`(1 - \beta)^k`.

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
Finally, `ultraMul` unifies `ChapterFiniteArithmeticPrior` with the finite Boolean
hypercube tail (`BitCube M`): multiplication is exact inside `[0, B)`, and overflow
transitions to `dyadicGauss q` with certified mean $`0` and variance $`1`.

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

# Ultrafinitist Hashimoto/SIRK for the ±1-Commutator Theory

This section develops the ultrafinitist, purely rational counterpart of the
shift-invert rational Krylov (SIRK) solver ({ref "navier-stokes-hashimoto"}[the Hashimoto
selection] and {ref "sirk-reliability"}[SIRK reliability]) directly for the
$`2M`-dimensional $`\pm 1`-commutator theory (`Fin (2 * M) → ℚ`). Earlier $`(M + 1)`-dimensional
U-SIRK instantiations using deformed or sharp-ceiling commutators are kept in
{ref "ultrafinitist-alt-ccr"}[Appendix: Alternative Finite-Horizon Commutators and Legacy U-SIRK].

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
   any external spectral assumption or Crouzeix hypothesis. Using the degree-$`k`
   Neumann–SIRK polynomial $`p_k(X) = \sum_{j<k} (\tau X)^j` (`neumannPoly`) and its exact
   remainder $`(I - \tau X)^{-1} - p_k(X) = (I - \tau X)^{-1}(\tau X)^k`
   (`neumann_remainder_identity`), `uSirk_error_bound` proves unconditionally for
   $`q = \tau r < 1`:

   $$`\|(I - \tau X)^{-1} v - V(I - \tau B)^{-1} V^\top v\|^2 \le (2 q^k / (1 - q))^2 \|v\|^2.`

   The rank-truncated variant `uSirk_error_bound_leaky` adds exact linear dependence
   $`(1 - q)^{-1}\delta` on the discarded seed component $`\delta \ge \|v - V V^\top v\|`,
   and `uSirk_restart_accumulation` recovers linear $`n\,\varepsilon` accumulation over $`n`
   restarts.

3. *Instantiation on the `2M`-dimensional `±1`-commutator space (`Fin (2 * M) → ℚ`):*
   In Section 8 of `BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean`, the monotone
   grade Hamiltonian `tentNumMat M = diag(0, 1, ..., 2M - 1)` coincides identically with
   $`a_M^\dagger a_M` across all physical modes $`0 \le k \le M`
   (`tentNumMat_eq_tentCre_tentAnn_physical`) and equals `tentNumOp M`
   (`tentNumMat_mulVec_eq_tentNumOp`) rather than folding back to $`2M - k` on mirror modes.
   It pairs with the $`\pm 1` commutator matrix
   `tentCommMat M = diag(+1, ..., +1, -1, ..., -1)` (`tentCommMat_mulVec_eq_tentCommOp`),
   which satisfies uniform unit operator norm `OpBound (tentCommMat M) 1`
   (`tentCommMat_opBound_one`) and commutes with the rational resolvent
   `tentShiftInvert M γ = (tentNumMat M + γ I)⁻¹` (`tentCommMat_mul_tentShiftInvert`),
   preserving both sectors separately. Crucially:
   * *Mirror-sector resolvent contraction:* because `tentNumMat M k k ≥ M` on all mirror
     modes $`k \ge M` (`tentNumMat_mirror_ge`), `tentShiftInvert_mirror_bound` proves that
     `(tentShiftInvert M γ)` contracts every mirror-supported vector by at least
     $`1 / (M + \gamma)` in `vecSqNorm`.
   * *Logarithmic-step convergence & full-horizon exactness:* `tent_uSirk_converges_to_M_tol`
     certifies $`1 / M` accuracy for `(tentNumMat M + I)⁻¹ v` on `Fin (2 * M)` in
     $`m = \lfloor\log_2 M\rfloor + 3 \le M` Krylov steps, `tent_uSirk_exact_at_full_horizon`
     proves exact zero error at dimension $`2M`, and `tent_uSirk_order_mehler_feasible` verifies
     that Krylov order $`m` remains inside the physical $+1$ sector ($`m \le M`) with Mehler
     feasibility at least $`1 - m / M > 0` inside `Fin (2 * M)`.
   * *Tightened `U4` stopping, `C6` Cauchy bounds, and `Fin 4` witnesses:* because the physical
     sector has zero interior CCR defect ($`C_{\mathrm{hor}} = 0`), `tent_uSirk_U4_stopping`
     tightens finite-horizon stopping to $`1 < (\Delta_{\mathrm{cert}} - E_{\mathrm{tail}}) M`
     and `tent_uSirk_c6_bound` bounds the dyadic `C6` remainder by $`1 / 6`, backed by
     `uSirk_isometry_decideGram`, `uSirk_ritz_residual_bound`, `uSirk_fullSpace_block_bound`,
     `uSirk_U4_schur_head_tail_margin`, and the $`M = 2` (`Fin 4`) witnesses
     `tent_uSirk_m2_entry00`, `tent_uSirk_m2_prop00`, and `tent_uSirk_m2_id4_decideGram`.
   * *Rational replay at $`M = 16` (`dim = 32`):* `tent_uSirk_m16_retained_diag` checks the
     retained diagonal $`(1, 1/2)` of $`(\hat N + I)^{-1}`, `tent_uSirk_m16_omitted_block`
     bounds the omitted block by $`1/3` with the bound attained at $`e_2`, and
     `tent_uSirk_m16_mirror_contraction` recovers the $`1/18 = 1/(M+2)` mirror contraction;
     `tentM16V_isometry` and `tent_uSirk_m16_krylov` check the two-column isometry and that
     every Krylov iterate up to the scheduled order $`m(16) = 7` stays in those two columns.

## Why Hashimoto/SIRK Alone Cannot Replace the Ultrafinitist Mehler Formalism

One might ask whether an ultrafinitist theory could discard the Mehler/Gegenbauer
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
   with bounded $`\pm 1` commutators.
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
   caps $`M` at hardware matrix limits. Keeping the $`2M` mirrored-tent horizon large and
   running Crouzeix-free `U-SIRK` inside its physical sector at logarithmic rank
   $`m = \lfloor\log_2 M\rfloor + 3 \ll M` (`tent_uSirk_converges_to_M_tol`,
   `tent_uSirk_order_mehler_feasible`) gains SIRK's operator-adapted resolvent compression for
   stiff or interacting Hamiltonians while keeping every matrix operation inside small
   hardware-feasible SRAM/HBM workspaces.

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
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_isometry_decideGram
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_ritz_residual_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_fullSpace_block_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirkBudget_log_antitone_M
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_finite_M_certifies_U3_gap
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_finite_M_certifies_U4_gap
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.uSirk_U4_schur_head_tail_margin
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentNumMat_mulVec_eq_tentNumOp
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentNumMat_eq_tentCre_tentAnn_physical
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentNumMat_mirror_ge
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentCommMat_mulVec_eq_tentCommOp
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentCommMat_opBound_one
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentCommMat_mul_tentShiftInvert
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentShiftInvert_isRatShiftInvert
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentShiftInvert_opBound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentShiftedProp_inv
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentShiftInvert_mirror_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_exact_at_full_horizon
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_converges_to_M_tol
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_order_mehler_feasible
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_U4_stopping
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_c6_bound
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m2_entry00
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m2_prop00
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m2_id4_decideGram
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m16_retained_diag
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m16_omitted_block
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m16_mirror_contraction
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tentM16V_isometry
#check @BookProof.Ultrafinitism.ChapterUltrafinitistSirk.tent_uSirk_m16_krylov
```

## Relating Original Real SIRK and Ultrafinitist U-SIRK via CRT Finite Precision

To connect the Crouzeix-free rational `2M`-dimensional `±1`-commutator U-SIRK bounds
above back to the classical complex/real SIRK bounds in {ref "sirk-reliability"}[SIRK
reliability], `BookProof/Sirk/ChapterSirkCrtPrecision.lean` routes both through
*arbitrarily large (non-ultrafinitist) CRT finite-precision arithmetic*
(`CrtSystem k`, using `ZMod.prodEquivPi` to encode centered integers $`2|z| < P` as
tuples in $`\prod_{i < k} \mathbb{Z}/m_i\mathbb{Z}`, `crtDecodeInt_crtEncode`):

1. *Unbounded dynamic range without an ultrafinitist wall:* By `exists_crtSystem_gt`,
   for every integer bound $`B` there is a CRT system of primes with modulus
   $`P = \prod_i m_i > B`. Together with scale $`S \ge 1`, real and complex SIRK
   data quantize with error $`O(1/S)` (`crtQuantRealVec_error_le`,
   `sirk_max_error_crt_explicit`), making the original SIRK maximum error depend on
   the chosen finite precision $`(P, S)`.
2. *Exact lossless representation of rational U-SIRK inputs:* Whenever a rational
   number $`q \in \mathbb{Q}` has denominator dividing $`S` and satisfies
   $`2 S |q| + 1 < P`, CRT encode-followed-by-decode reproduces $`q` with *zero*
   rounding error (`crtRound_exact_of_dvd`, `crtDecodeRat_crtEncodeReal_exact_of_rat`).
   The concrete $`M = 2` (`Fin 4`) U-SIRK entry $`7/4` round-trips losslessly through
   the 3-modulus system `[3, 5, 7]` (`P = 105`, `S = 4`, `crt_tent_m2_entry00_exact`).
3. *Isometric lift and two-sided error comparison:* Embedding $`\mathbb{Q}^N`
   isometrically into `EuclideanSpace ℂ (Fin N)` (`norm_sq_ratToEuclidC`,
   `ratMatToCLM_isometry`) lifts both `uSirk_error_bound` (`uSirk_to_real_sirk_exact`)
   and the $`2M`-dimensional $`\pm 1`-commutator bound (`tent_uSirk_to_real_sirk_exact`)
   verbatim to complex Hilbert-space norms. On general real inputs,
   `real_sirk_vs_ultrafinitist_crt_bridge` and `real_vs_uSirk_error_diff_le` bound
   $`|E_{\mathrm{real}} - E_{\mathrm{ultra}}|` linearly in the CRT operator, reduced
   matrix, and seed quantization mismatches; when the data come from the exact CRT
   rational carrier (`q.den ∣ S` inside `(-P/2, P/2)`), those mismatches vanish and
   `real_eq_uSirk_error_of_exact_crt` recovers exact equality $`E_{\mathrm{real}} = E_{\mathrm{ultra}}`.

```
#check @BookProof.SirkCrtPrecision.CrtSystem
#check @BookProof.SirkCrtPrecision.CrtSystem.crtDecodeInt_crtEncode
#check @BookProof.SirkCrtPrecision.exists_crtSystem_gt
#check @BookProof.SirkCrtPrecision.crtRound_exact_of_dvd
#check @BookProof.SirkCrtPrecision.crtDecodeRat_crtEncodeReal_exact_of_rat
#check @BookProof.SirkCrtPrecision.uSirk_to_real_sirk_exact
#check @BookProof.SirkCrtPrecision.tent_uSirk_to_real_sirk_exact
#check @BookProof.SirkCrtPrecision.crtQuantRealVec_error_le
#check @BookProof.SirkCrtPrecision.real_sirk_vs_ultrafinitist_crt_bridge
#check @BookProof.SirkCrtPrecision.real_vs_uSirk_error_diff_le
#check @BookProof.SirkCrtPrecision.real_eq_uSirk_error_of_exact_crt
#check @BookProof.SirkCrtPrecision.crt_tent_m2_entry00_exact
```

# A Viable Alternative to ZFC for Quantum Hamiltonians (via the Kopperman Bridge)

The preceding sections supply every piece needed to justify the main foundational
claim of this book: for mathematics involving *Quantum Hamiltonians*, the
$`2M`-dimensional $`\pm 1`-commutator Mehler–Kopperman–Hashimoto–SIRK formalism
($`\mathrm{U\text{-}SMK}_{2M}`) is a viable, self-contained alternative to ZFC, while
being *approximately numerically compatible with ZFC* for large enough horizons $`M`
via the Kopperman–CRT bridge (`BookProof/Ultrafinitism/ChapterKoppermanBridge.lean`).
The argument turns on three machine-checked pillars:

1. *Self-contained `2M` `±1`-commutator core (`tent2M_core_summary`):* At every horizon
   $`M \ge 8`, the rational space `Fin (2 * M) → ℚ` hosts bounded ladder operators
   with exact zero-trace $`\pm 1` commutator `OpBound (tentCommMat M) 1`, exact
   physical-sector agreement with $`a_M^\dagger a_M` on $`0 \le k \le M`, and
   logarithmic Krylov order $`m = \lfloor \log_2 M \rfloor + 3 \le M` inside the
   physical sector, without Crouzeix's theorem, unbounded ESA, or actual infinity.
2. *Exact horizon coherence (`tentEmbedHorizon`, `tent2M_horizon_enlargement_coherent`):*
   Zero-padding physical-sector states from horizon $`M_1` into any larger horizon
   $`M_2 \ge M_1` is an exact rational isometry (`tentDot_tentEmbedHorizon`) that
   intertwines cleared Hamiltonian words identically (`tentWordApply_tentEmbedHorizon`).
   Moreover, for an exact shifted-quadrature solve at horizon $`m + 1`, the enlarged
   residual at *any* $`N \ge m + 1` depends only on two boundary coordinates and stays
   independent of every further horizon increase (`tentShiftedPos_embed_residual_sq`,
   witnessed in `tentShiftedPos_two_horizon_replay`).
3. *Large-$`M` numerical compatibility with ZFC via Kopperman and CRT:*
   * First, `exists_gegenbauer_param_for_pm_one_commutator` shows that on any finite
     $`2M` horizon, large hyperspherical Gegenbauer parameter $`\lambda` forces the
     geometric sphere commutators within any tolerance $`\varepsilon > 0` of $`\pm 1`.
   * Second, `kopperman_bridge_substrate_and_invariance` packages the Kopperman
     separable substrate ({ref "pa-free-chapter"}[Completeness without PA]), existence
     of a countable dense decidable skeleton (`PhysMehler.substrate_decidable_skeleton`),
     and `standard_pi02_truth_invariant` (invariance of standard arithmetic across
     formalism priors and `ZFSet` foundations).
   * Third, `exists_tent2M_horizon_for_tol`, `exists_tent2M_mirror_contraction_lt`,
     and `exists_crt_scale_for_tent2M_seed_tol` guarantee that choosing horizon $`M`
     and CRT precision scale $`S` large enough drives the U-SIRK tolerance $`1/M`, the
     mirror contraction $`(M + \gamma)^{-1}`, and the real-to-rational seed quantization
     error $`\sqrt{2M}/(2S)` below any target $`\varepsilon > 0`.
   * Consequently, the headline bridge theorem
     `kopperman_tent2M_zfc_numerical_compatibility` proves that whenever the ZFC
     resolvent flow and seed vector are approximated within CRT/rational tolerances
     at large enough $`M`, the ultrafinitist `2M` `±1`-commutator U-SIRK computation
     matches the ZFC complex Hilbert-space result within $`\varepsilon > 0` (and
     `kopperman_tent2M_exact_rational_agreement` recovers exact equality whenever
     rational denominators divide $`S` inside CRT dynamic range).

_Scope of the alternative:_ This theorem establishes viability and numerical
compatibility specifically for *Quantum-Hamiltonian resolvent and spectral computations*
on finite physical sectors $`0 \le k < M` as $`M, S` grow; it does *not* claim to
interpret all of general ZFC set theory (uncountable cardinals, non-measurable sets, or
classical asymptotic problems such as Clay $`\mathrm{P}` vs. $`\mathrm{NP}` or RH).

```
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentEmbedHorizon
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentDot_tentEmbedHorizon
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentWordApply_tentEmbedHorizon
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentShiftedPos_embed_residual_sq
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentShiftedPos_lower_bound
#check @BookProof.Ultrafinitism.ChapterGegenbauerCCR.tentShiftedPos_two_horizon_replay
#check @BookProof.ChapterKopperman.standard_pi02_truth_invariant
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.tent2M_core_summary
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.tent2M_horizon_enlargement_coherent
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.exists_tent2M_horizon_for_tol
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.exists_tent2M_mirror_contraction_lt
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.exists_gegenbauer_param_for_pm_one_commutator
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.kopperman_bridge_substrate_and_invariance
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.exists_crt_scale_for_tent2M_seed_tol
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.kopperman_tent2M_zfc_numerical_compatibility
#check @BookProof.Ultrafinitism.ChapterKoppermanBridge.kopperman_tent2M_exact_rational_agreement
```

## Why Physics, Statistics, and Numerics Need Neither ZFC nor Faith in Its Consistency

_Epistemic note:_ The argument in this subsection is a foundational and epistemological
consequence of the formal structure established above, *not* a claim of a Lean-verified
refutation of ZFC.

The numerical compatibility theorem `kopperman_tent2M_zfc_numerical_compatibility` carries
an immediate foundational consequence for empirical and computational science:

1. *Physics, Statistics, and Numerics need neither ZFC nor non-ultrafinitist subsets of it:*
   Quantum Hamiltonians, nested-Fock field sectors, fluid and gravitational discretizations,
   finite-horizon and Mehler-regularized Bayesian statistics (including Born
   parametrization, PAC-Bayes bounds, and `pCNL` model ensembles), and certified numerical
   linear algebra (`decideGram`, rational Crouzeix-free `U-SIRK`, and CRT finite-precision
   arithmetic) never require actual infinity, uncountable cardinals, the Axiom of Choice,
   non-measurable sets, or unbounded Peano induction. The strictly finite
   $`2M`-dimensional $`\pm 1`-commutator ultrafinitist formalism $`\mathrm{U\text{-}SMK}_{2M}`
   is more than enough, and via the Kopperman–CRT bridge reproduces the numerical outputs of
   ZFC Hilbert-space calculations to arbitrary tolerance $`\varepsilon > 0` once $`M` and the
   CRT precision scale $`S` are chosen sufficiently large.

2. *Zero empirical evidence for the consistency of ZFC:*
   Because every physical prediction, statistical inference, and numerical simulation ever
   tested against experiment takes place inside a strictly bounded ultrafinitist horizon of
   $`\mathrm{U\text{-}SMK}_{2M}`, the empirical success of physics, statistics, and scientific
   computing supplies *no* empirical evidence for the consistency of ZFC—nor even for its
   non-ultrafinitist fragments. What experiment confirms is the coherent behavior of finite
   $`2M`-dimensional operators and rational approximations, not the consistency of
   transfinite axioms.

3. *Reversal of the historical "no contradiction found so far" argument under AI-scaled proofs:*
   By Gödel's Second Incompleteness Theorem, ZFC cannot prove its own consistency.
   Historically, the main pragmatic reassurance for trusting ZFC was inductive: over a
   century of human mathematics never derived a contradiction ($`\bot`). That heuristic relied
   implicitly on the tiny, nearly flat ceiling of human-authored proof lengths. Today,
   AI-assisted formalization and automated proof search allow formal proofs to grow
   *exponentially* in length and structural complexity. Because the historical human record
   sampled only an exponentially small prefix of proof space, the fact that no short,
   human-sized inconsistency proof was found is irrelevant to whether a vastly longer
   derivation of $`\bot` exists. In the AI era the inductive argument *reverses*: as formal
   proof sizes scale exponentially, exploring orders-of-magnitude larger regions of proof
   space *increases* the exposure to any latent contradiction that lies beyond human
   proof-length horizons.

4. *Consistency at bounded horizons versus unbounded extrapolation:*
   This epistemological reversal aligns directly with the chapter's verified Parikh
   proof-length bounds (`parikh_proof_chain_drift`, `sorites_consistency_theorem`): soundness
   and coherence across bounded proof chains do not automatically extrapolate across
   unbounded proof lengths. Rather than resting physics, statistics, and certified numerics
   on an unproved transfinite system whose consistency has no empirical backing and whose
   unsearched proof space is only now opening to exponential exploration,
   $`\mathrm{U\text{-}SMK}_{2M}` keeps those sciences strictly inside an explicitly bounded,
   computationally decidable core.

5. *ZFC mathematics remains useful for discovery, but Lean proofs alone are not enough:*
   None of this means that mathematics carried out under ZFC is useless. On the
   contrary, ZFC mathematics—including many ideas, constructions, and large AI-generated
   proofs—remains a rich source of structure whose finite, concrete content can be
   translated and reimplemented inside a strictly ultrafinitist theory such as
   $`\mathrm{U\text{-}SMK}_{2M}`. For formal foundational assurance, however, *Lean proofs
   alone are clearly not enough*: Lean's own metatheory and standard library require
   ZFC-strength foundations (an infinite hierarchy of universes together with classical
   axioms, matching or exceeding ZFC in consistency strength). A proof checked inside Lean
   (including the `BookProof` formalization in this repository) therefore serves as an
   engineering cross-check and prototyping vehicle, not an ultrafinitist certificate;
   genuine ultrafinitist assurance requires reimplementing and verifying the finite claims
   directly in an ultrafinitist kernel or checker (such as executable rational `decideGram`,
   bounded `U-SIRK`, or an ultrafinitist proof checker) that does not presuppose ZFC.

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
   in $`\mathrm{P}`), yet has maximal Walsh degree $`M`. Workstream 5 makes this
   concrete: `parity_in_linear_circ` constructs an explicit $`\le 4M + 1`-gate circuit,
   while `parity_not_in_low_deg_walsh` shows every degree-`< M` rational Walsh
   polynomial incurs error at least $`1` in both $`L^2` and $`L^\infty`.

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

## Ultra-Finite Complexity Workstreams (`PLAN_ULTRAFINITIST_PNP`)

The finite-horizon complexity picture above is developed by five constructive
workstreams in `BookProof/Ultrafinitism/`, all over `ℕ`/`Bool`/`ℚ` with no `sorry`:

1. *Horizon phase diagram* (`ChapterHorizonPhaseDiagram.lean`): the pure formula
   gate model `UltraGate` / `UltraCircuit` collapses at exponential budget
   (`all_bool_in_circ_exp`, `finite_P_eq_NP_at_exp_budget`), separates at
   polynomial budget beyond an explicit computable crossover
   (`exists_poly_exp_crossover`, `shannon_fraction_beyond_crossover`), and obeys the
   finite-ceiling reversal `poly_exceeds_exp_below_ceiling`. The concrete
   `FiniteCircModel` (built on `Reduction`) gives
   `finite_circ_closed_under_reductions` and `finite_npc_lower_bound`.
2. *Finite-horizon oracle separation* (`ChapterUltraQuerySeparation.lean`):
   decision-tree lower bounds (`det_query_or_lower_bound`,
   `rand_query_unique_sat_bound`), a one-query witness verifier plus an
   $`O(\log N)`-gate comparator circuit (`verify_oracle_one_query_comparator`),
   and the combined separation `ultra_oracle_P_ne_NP`.
3. *Quantitative $`L^2`-versus-$`L^\infty` separations* (`ChapterUltraL2VsLinf.lean`):
   `pointInd_l2_small_linf_large` gives an exact $`2^M` ratio between
   $`L^\infty` and squared $`L^2` errors, `parity_l2_and_linf_lower_bound`
   establishes the parity lower bound in both norms, `one_sub_pow_le_inv_rat` and
   `mehler_visibility_horizon` give a pure-rational Mehler attenuation threshold,
   and `ml_safety_distance_vs_measure_gap` captures the gap between small average
   $`L^2` loss and worst-case catastrophic failure.
4. *Constructive bounded geometric truth* (`ChapterUltraGeometricTruth.lean`):
   `BoundedPi02`, the computable search `okOfFin`, the physical-sector vector
   `psiOfFin`, the residual criterion `tentDot_psiOfFin_sub_eq_zero_iff`, horizon
   coherence `psiOfFin_horizon_coherent`, and the $`2 \times 2` rational Gram
   certificate `psiOfFin_decideGram_cert`. The honesty theorem
   `geometric_restatement_not_decision` records that the bounded search takes
   $`O(M \cdot B)` steps and stores its result rather than deciding SAT.
5. *Explicit non-oracle separations* (`ChapterUltraExplicitLowerBounds.lean`):
   `parity_in_linear_circ` gives a $`\le 4M + 1`-gate linear-size circuit for
   parity, `parity_not_in_low_deg_walsh` separates linear circuits from
   low-degree rational Walsh polynomials, and `or_witness_cheap_walsh_full`
   states that `OR_M` has a one-step witness check while its exact Walsh
   expansion needs a nonzero full-degree coefficient; `or_exact_walsh_degree_eq_M`
   records that the exact Walsh degree is `M`.

```
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.UltraGate
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.UltraCircuit
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.all_bool_in_circ_exp
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.finite_P_eq_NP_at_exp_budget
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.exists_poly_exp_crossover
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.shannon_fraction_beyond_crossover
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.poly_exceeds_exp_below_ceiling
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.finite_circ_closed_under_reductions
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.FiniteCircModel
#check @BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram.finite_npc_lower_bound
#check @BookProof.Ultrafinitism.ChapterUltraQuerySeparation.det_query_or_lower_bound
#check @BookProof.Ultrafinitism.ChapterUltraQuerySeparation.rand_query_unique_sat_bound
#check @BookProof.Ultrafinitism.ChapterUltraQuerySeparation.verify_oracle_one_query_comparator
#check @BookProof.Ultrafinitism.ChapterUltraQuerySeparation.ultra_oracle_P_ne_NP
#check @BookProof.Ultrafinitism.ChapterUltraL2VsLinf.pointInd_l2_small_linf_large
#check @BookProof.Ultrafinitism.ChapterUltraL2VsLinf.parity_l2_and_linf_lower_bound
#check @BookProof.Ultrafinitism.ChapterUltraL2VsLinf.one_sub_pow_le_inv_rat
#check @BookProof.Ultrafinitism.ChapterUltraL2VsLinf.mehler_visibility_horizon
#check @BookProof.Ultrafinitism.ChapterUltraL2VsLinf.ml_safety_distance_vs_measure_gap
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.BoundedPi02
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.okOfFin
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.psiOfFin
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.tentDot_psiOfFin_sub_eq_zero_iff
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.psiOfFin_horizon_coherent
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.psiOfFin_decideGram_cert
#check @BookProof.Ultrafinitism.ChapterUltraGeometricTruth.geometric_restatement_not_decision
#check @BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds.parity_in_linear_circ
#check @BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds.parity_not_in_low_deg_walsh
#check @BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds.or_witness_cheap_walsh_full
#check @BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds.or_exact_walsh_degree_eq_M
```

# Honest Boundary

Everything in `BookProof/Ultrafinitism/` is `sorry`-free and relies only on Lean's
standard axioms (with `ChapterGegenbauerCCR`, `ChapterUltrafinitistTensor`, the executable
`decideGram` witnesses, and the rational `U-SIRK` definitions on `Fin (2 * M) → ℚ` purely
constructive over `ℚ`). Specifically, the main chapter centers on the $`2M`-dimensional
mirrored-tent realization $`[a_M, a_M^\dagger] = \pm I` (`+1` on $`0 \le k < M`, `-1` on
mirror closure modes $`M \le k < 2M`, global trace $`0`, and
$`\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1`), where $`k > M` are non-Gegenbauer mirror
closure modes, $`a_M^\dagger a_M` folds back to $`2M - k` on $`k \ge M`, and physical
Hamiltonians / `U-SIRK` use the monotone grade operator `tentNumMat` (`tentNumOp`) with
interior support clearance, `(1 + M γ)⁻¹` mirror resolvent contraction
(`tentShiftInvert_mirror_bound`), or Mehler damping (`tent_mirror_mehler_suppressed`).
The alternative $`(M + 1)`-dimensional commutators (`I - (2/M) N̂` and `I - (M + 1) Π_M`)
and their earlier U-SIRK instantiations are quarantined in
{ref "ultrafinitist-alt-ccr"}[Appendix: Alternative Finite-Horizon Commutators and Legacy U-SIRK].
Meanwhile, `ChapterUltrafinitistSirk` is completely constructive and Crouzeix-free over `ℚ`
for shift-transfer resolvents $`(I - \tau X)^{-1}` satisfying $`\tau \|X\| < 1`, while general
non-normal complex $`\varphi_k`-functions on unbounded operators remain the classical companion
layer in {ref "sirk-reliability"}[SIRK reliability]. In keeping with
{ref "pa-free-chapter"}[Completeness without Peano Arithmetic] and
`BookProof/Toolbox/PhysMehler.lean`, nothing in $`\mathrm{U\text{-}SMK}` settles the classical
Clay $`\mathrm{P}` versus $`\mathrm{NP}` problem (`SAT ∉ P`): low-degree and Mehler
obstructions are strictly internal finite-horizon facts, separate from asymptotic Turing
complexity. Likewise, the asymptotic analytic bridge showing convergence of `BitCube M`
marginals and Gegenbauer moments to the continuous Gaussian laws of
`ChapterSolovayCoordinates` and `PhysHSGaussian` as $`M, D, \lambda \to \infty` is a separate
meta-theoretic companion task, deliberately kept outside the strictly finite object theory.
Likewise, the discussion explaining why Physics, Statistics, and Numerics need no
non-ultrafinitist subset of ZFC—and why exponential AI-driven proof growth reverses the
historical "no contradiction found so far" heuristic—is foundational and epistemological
analysis, not a formal refutation of ZFC in Lean. Moreover, because Lean's own kernel
and standard axioms require ZFC-strength foundations, the Lean formalization in
`BookProof` acts as a cross-check and prototyping layer rather than a substitute for
direct ultrafinitist reimplementation and checking.
