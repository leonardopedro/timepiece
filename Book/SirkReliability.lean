import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Reliability of the Shift-Invert Rational Krylov Scheme" =>
%%%
tag := "sirk-reliability"
%%%

# Orientation and Status

:::paragraph
The reliability chapter of the SIRK numerics: what the computation computes,
what a Ritz certificate can and cannot say, and — the chapter's spine — *when
a computation is a proof*. It is the book's honesty layer for the companion
solver work, and it needs the operator chapters of the part behind it
({ref "ns-one-particle-hamiltonian"}[the one-particle Hamiltonian],
{ref "ns-comparison-operator"}[the comparison operator],
{ref "navier-stokes-hashimoto"}[the Hashimoto selection]), while connecting directly back to
{ref "ultrafinitist-smk"}[Foundations' $`2M`-dimensional $`\pm 1`-commutator U-SIRK] via
the CRT finite-precision and Kopperman compatibility theorems in
`BookProof.Ultrafinitism.ChapterKoppermanBridge` (`kopperman_tent2M_zfc_numerical_compatibility`
and `kopperman_tent2M_exact_rational_agreement`).
:::

:::paragraph
The route, in five stages: (1) what the numerics compute, what a Ritz
certificate may say, and the three-term error-budget formula; (2) the SIRK proof
layer (pointwise transfer identity, one Crouzeix domain for both bounds,
uniformity in time, restart/whitening/shift-schedule specifics, leakage out of
the physical subspace, Crouzeix regions, per-system bounds, and Trotter–Kato);
(3) spectral convergence of Ritz values and min–max levels (and perturbation
stability); (4) finite-precision certification (no time discretization, laminar
decay, certified enclosures, stopping rules, emitted-certificate reading,
coupling tables, Schur-gap budgets, resolvent-to-heat transfer, and finite-model
witnesses); and (5) the honest boundary and the unbounded resolvent ladder.
:::

:::paragraph
The proofs are the `BookProof/Sirk/ChapterSirk*` family (end-to-end Schur-gap
budgets, certified gap, gap table, Ritz spectrum, whitening, Trotter–Kato,
multi-shift, restart, per-system bounds, Lagrangian canonical, witness census,
finite-model witness, mass-error arithmetic, resolvent-to-heat transfer),
`RitzMinMax`/`RitzPerturbation`, the `ResolventLadder` chapters, the `Fock*` gap
chains, and `BrstLeakage`/`BrstUnboundedLeakage`.
:::

# What the Numerics Compute and What a Ritz Certificate Certifies

## Three Operator Levels and the Outer Enclosure

:::paragraph
For QYM, QED, QG, and NS, the Hamiltonian presented to the full nested-Fock
numerics is always the outer enclosure of the sector's inner one-particle
Hamiltonian: $`H = \sum_{i,j} h_{ij}\, C^\dagger(e_i)\, A(e_j)`. Creation is on
the left and outer annihilation on the right. Every inner interaction and
constant remains in $`h`. The right annihilator gives zero outer-vacuum energy
for any $`h`; ground status also needs positivity. A specified shift changes the
model by $`d\Gamma(h + cI) = d\Gamma(h) + c\, N_{\rm out}`, so choosing a
positive truncated floor cannot establish a gap of the unshifted record.
:::

:::paragraph
This chapter keeps the three operator levels distinct: the one-particle
Hamiltonian, its finite Krylov/Galerkin truncations, and the nested Fock lift.
The current certificate formalizes the finite/truncated level. The proof layer
also supplies a conditional version of that target: `ChapterRitzCertificate.lean`
derives finite Temple bands; `ChapterBandEnclosure.lean` and
`ChapterSpectralGapStability.lean` describe enclosure and limit stability;
`ChapterFockOneParticleGap.lean` identifies the one-particle edge; and
`ChapterFockNumberPreservingGap.lean` lifts it through the outer
number-preserving `dGamma` Hamiltonian. For QYM, both the *Tier-2 unshifted ground-energy
floor* (`ChapterYangMillsMomContGap.lean`) and the *Tier-3 qualitative physical 1-Universe
rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap* for all $`SU(N)` ($`N \ge 2`,
$`g \neq 0`; `ChapterYangMillsK0MassGap.lean`) are now proved unconditionally, alongside the
Schur-complement resolvent budget (`ChapterYangMillsResolventBudget.lean`) and finite-core
dyadic witnesses (`ChapterYangMillsExcitationGapCert.lean`); what remains open on the
numerical-certificate side is the *quantitative* infinite-space SIRK tail/leakage lower bound
(`SM7`/`Y15b`/`YA8(a)-(b)`). The same nested-Fock distinction applies to
QED, QG, and NS: the final full-theory operator is always the outer
creation-left/annihilation-right enclosure of the sector's inner one-particle
Hamiltonian.
:::

:::paragraph
The solver evolves a state by projecting the generator onto a Krylov subspace,
exponentiating the resulting $`m \times m` matrix, and lifting the answer back.
Written out, the approximation is
$`V_m \, \psi(B_m) \, V_m^{*} v`, where $`V_m` is an isometric embedding of the
retained subspace, $`B_m = V_m^{*} X V_m` is the compression of the shift-invert
resolvent $`X`, and $`\psi` is the function whose calculus at $`X` reproduces
the propagator. The reliability question is how far that is from the exact
$`\varphi_k(A) v`.
:::

:::paragraph
The ingredients were proved separately: the $`\varphi`-function calculus, the
compression transfer, the rational-transfer identity, and the exponential decay
of the error bound in the reduction order. What was missing was a theorem that
*composes* them. `BookProof/Sirk/ChapterSirkEndToEnd.lean` is that composition.
:::

## Temple Brackets, Separation, and the Fock Gap Ladder

:::paragraph
`ChapterRitzCertificate.lean` proves the finite statement used by the numerical
pipeline: a normalized trial vector has a computable Rayleigh quotient and
residual, and — provided the next spectral region is separated — Temple's
inequality places the relevant eigenvalue in a certified interval.
`ChapterTempleSeparationNecessary.lean` supplies the essential warning: without
separation, even perfect Rayleigh data can coexist with an arbitrarily lower
unseen eigenvalue. Thus the separation condition is a real certificate input,
not a cosmetic technicality.
:::

:::paragraph
For the physical lift, `ChapterFockNumberPreservingGap.lean` proves that a
positive one-particle gap produces the corresponding free Fock gap on
vacuum-orthogonal finite-particle states. `ChapterFockInteractionStability.lean`
replaces exact number preservation by a quantitative bounded/form-bounded
interaction estimate. The unbounded-perturbation ladder is now closed at degrees
one and two: `ChapterFockFieldPerturbation.lean` proves the gap survives the
*linear*, number-changing coupling $`\Phi(f) = a^\dagger(f) + a(f)` with the
explicit smallness condition $`2\|f\| < \mu`, and
`ChapterFockPairPerturbation.lean` extends it to the *quadratic*, pair-creating
coupling $`P(f,g) = a^\dagger(f)a^\dagger(g) + a(g)a(f)` with
$`2\sqrt{2}\|f\|\|g\| < \mu`. `ChapterFockCubicUnbounded.lean` shows the route
stops at degree two — a bare cubic term has no relative form bound, so
$`d\Gamma(N) + \lambda C` is unbounded below for every coupling strength — and
its companion `ChapterFockCubicQuarticStability.lean` proves the stabilisation:
cubic term *plus* its normal-ordered quartic partner is bounded below on all
finite states, the Cauchy–Schwarz estimate
$`\|a_k u\|^2 \le \|u\|\,\|a_k^\dagger a_k u\|` forcing a large mode occupation to
carry a large quartic form. Finally, `ChapterYangMillsFockGapChain.lean`
instantiates the whole chain for the concrete gauge-fixed QYM one-particle
operator: $`d\Gamma(H_1)\Omega = 0` is proved unconditionally, and a
one-particle *form* gap lifts to the nested-Fock floor above empty
$`\Omega_{\mathrm{out}}` — now discharged unconditionally as the Tier-2
unshifted ground-energy floor in `ChapterYangMillsMomContGap.lean`
(`ym_ritzInf_pos_iff_not_symm`, `ym_fock_mass_gap_unconditional`). Separately,
the qualitative Tier-3 physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`)
excitation mass gap $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0`
is proved unconditionally for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`) in
`ChapterYangMillsK0MassGap.lean`, leaving *quantitative* infinite-space SIRK
lower bounds (`SM7`/`Y15b`/`YA8(a)-(b)`) as the open certification target. For sectors whose one-particle energy is a positive
constant or a diagonal dispersion the condition disappears:
`ChapterScalaronFockGapChain.lean` (the $`R^2` scalaron at mass
$`1/\sqrt{12\alpha}`) and `ChapterFockDiagonalGapChain.lean` (free dispersion
$`\sqrt{p^2 + m^2}`) prove the form gap outright — an identity for the constant,
an inequality for the diagonal — so their outer-Fock gaps, Friedrichs
extensions, and perturbation stability are unconditional theorems.
:::

```
#check @BookProof.FockFieldPerturbation.fock_gap_of_field_perturbation
#check @BookProof.FockPairPerturbation.fock_gap_of_pair_perturbation
#check @BookProof.FockCubicUnbounded.cubic_no_relative_form_bound
#check @BookProof.FockCubicUnbounded.fock_gap_fails_for_cubic
#check @BookProof.FockCubicQuarticStability.mode_cubic_quartic_bounded_below
#check @BookProof.FockCubicQuarticStability.dGamma_cubic_quartic_bounded_below
#check @BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated
#check @BookProof.YangMillsFockGapChain.ym_fock_gap_of_one_particle_form_gap
#check @BookProof.YangMillsFockGapChain.ym_fock_gap_of_nested_ritz_bands
#check @BookProof.ScalaronFockGapChain.const_fock_mass_gap
#check @BookProof.ScalaronFockGapChain.scalaron_fock_mass_gap
#check @BookProof.FockDiagonalGapChain.diagOnePart_quadForm_ge
#check @BookProof.FockDiagonalGapChain.freeField_fock_mass_gap
```

## Reflected-Resolvent Certificates and the Order Bound

:::paragraph
`BookProof/Sirk/ChapterResolventTransfer.lean` explains how the bounded
certificate can be used for an unbounded inner operator. Given its justified
shift-invert $`R = (h + \gamma)^{-1}`, reflect it to $`A' = \gamma^{-1} I - R`.
An energy $`e \ge 0` becomes $`\lambda(e) = e / [\gamma(e + \gamma)]`. This map
is increasing, so the lowest energy becomes the bottom reflected edge; an upper
estimate on $`R` alone does not identify that edge or its next spectral region.
:::

:::paragraph
Temple requires $`\theta < b` and a proof that no spectrum intervenes between
the bottom edge and $`b`. Choosing $`b` equal to the bottom is unusable:
Rayleigh–Ritz gives $`\lambda_0 \le \theta`. The module records that
obstruction and derives a usable separation at the second edge from a form
bound on the compression to the complement of a normalized eigenvector.
The eigenvector and compression bound remain hypotheses at a physical instance.
:::

```
#check @BookProof.ChapterResolventTransfer.not_rayleigh_lt_resolventEdge
#check @BookProof.ChapterResolventTransfer.spectralSeparation_at_secondEdge_of_compressionBound
#check @BookProof.ChapterResolventTransfer.reflected_band_closes_at_secondEdge_of_formBound
```

:::paragraph
For unit trial vectors the band is
$`[\theta_m - \varepsilon_m^2/(b - \theta_m), \theta_m]`.
If $`b - \theta_m \ge \delta > 0` and $`\varepsilon_m \le C r^m`, $`0 < r < 1`, then
$`\varepsilon_m^2 \le \delta\eta` certifies an interval of width at most $`\eta`.
The general theorem supplies the sufficient natural-number order
$`\lceil \log(\sqrt{\delta\eta}/C)/\log r \rceil`. The SIRK specialization
reads $`C` and $`r = e^{-h_{\rm step}}` from its operator-norm approximation
bound. Establishing that bound for the chosen physical resolvent remains work;
a residual computed only inside a truncated matrix is insufficient.
:::

```
#check @BookProof.RitzCertificate.temple_membership_order
#check @BookProof.ChapterResolventTransfer.reflected_membership_order_of_sirkBound
```

:::paragraph
The worked two-dimensional operator has eigenvalues $`2/3` and $`5/6`, hence
separation $`1/6`. Its mixed unit vector gives $`\theta = 109/150` and
$`\varepsilon^2 = 4/625`: the Temple lower endpoint is exactly $`2/3`.
For the explicitly defined sequence `xOrd`, $`\delta = 1/10`, $`\eta = 1/50`,
$`C = 2/25`, $`r = 1/2`, the ceiling equals $`1`. Order zero fails the threshold;
from order one the sequence is already the exact bottom eigenvector. This is
a checked certificate example, not a convergence experiment for QYM.
:::

```
#check @BookProof.ChapterResolventTransfer.Aedge_band_membership_num
#check @BookProof.ChapterResolventTransfer.Aedge_gap_sharp
#check @BookProof.ChapterResolventTransfer.Aedge_membership_from_order_one
#check @BookProof.ChapterResolventTransfer.Aedge_band_order_least
#check @BookProof.ChapterResolventTransfer.Aedge_ceiling_eq_one
#check @BookProof.SirkGapTable.certified_gap_table_unified
```

:::paragraph
The unified table distinguishes a solve row in energy-difference units from
a reflected band row with scale $`\gamma^2`. A two-sided physical difference
also needs the energy upper bounds in `gap_interval_of_reflected_bands`.
A certified $`E_1 - E_0 > 0` measures the *physical 1-Universe excitation mass gap*
inside the $`n = 1` sector (Tier 3, shift-invariant under $`h \mapsto h + cI`),
whereas the unshifted zero-Universe ($`\Omega_{\mathrm{out}}`) $`\to` one-Universe
floor of $`d\Gamma(h)` (Tier 2) requires the absolute bound $`h \ge mI` on the
whole inner space. No new outer interaction is introduced to perform that lift.
:::

## The Error-Budget Formula and Why Interval Bands Never Lie

:::paragraph
When the solver reports a sector-ground value $`\theta`, the float alone proves
nothing. What turns the output into a certificate is that every reported
$`\theta` ships with a *certified width* $`\delta` assembled from three
independently checkable terms:
:::

$$`\delta = \underbrace{\|r\|}_{\text{where the level sits}}
+ \underbrace{c(n)\, u\, \|\hat G\|}_{\text{what the arithmetic did}}
+ \underbrace{h_O}_{\text{what the reading did}}.`

:::paragraph
Each term answers for a distinct layer of approximation:
:::

 * *The residual* $`\|r\| = \|H\psi - \theta\psi\|` (Parlett's a-posteriori
   bound): an eigenvalue of a Hermitian matrix lies within $`\|r\|` of $`\theta`.
   The kernel computes $`\|r\|` cancellation-free from the stored Gram matrix —
   the single out-of-basis component $`|\tau_m c_{m-1}|` of the forward sequence
   — so subtractive cancellation never corrupts the bound.
 * *The backward error* $`c(n)\, u\, \|\hat G\|` ($`u = 2^{-53}`, $`c(n) = n^3`):
   by Weyl's inequality, the computed eigendecomposition is exact for a nearby
   Hermitian matrix, so linear-algebra roundoff is charged explicitly.
 * *The reading enclosure* $`h_O = 4u\max(|\theta|, 1)`: even writing a number
   down in binary64 is arithmetic; directed outward rounding encloses the
   measurement itself.

:::paragraph
Under independently verified level identification and spectral separation, two
disjoint symmetry sectors (such as the reflection-even and reflection-odd blocks
$`R\colon (A_0, A_1) \mapsto (-A_1, -A_0)` of gauge-fixed QYM) combine into a
two-sided lower bound on the truncated difference:
:::

$$`\lambda_1(H_m) - \lambda_0(H_m) \;\ge\; \theta_0^o - \theta_0^e - (\delta^o + \delta^e).`

:::paragraph
Read the direction of the inequality carefully. If the computed difference
exceeds the combined budget $`\delta^o + \delta^e`, the gap is certified for the
truncated operator; if the budget swamps the difference (as happens when
squeezed states inflate Parlett residuals at low Krylov order), the lower bound
is non-positive and the certificate refuses to fire. Because every float enters
the proof only through outward-rounded intervals, *interval certificates can
fail to close, but they never lie*.
:::

# The SIRK Proof Layer: Transfer, Geometry, and Leakage

## Pointwise Transfer, One Crouzeix Domain, and Uniformity in Time

:::paragraph
The rational transfer $`r(X) v = V_m \, r(B_m) \, V_m^{*} v` is not an operator
identity: it holds only for states already inside the retained subspace. The
Krylov seed is such a state, and the triangle-inequality core only ever uses the
identity at the seed. Weakening the hypothesis accordingly is what allows the
transfer to be *discharged* rather than assumed, so the assembled statement
carries no transfer hypothesis at all.
:::

```
#check @BookProof.ChapterSirkEndToEnd.sirk_error_bound_at
#check @BookProof.ChapterSirkEndToEnd.sirk_end_to_end
#check @BookProof.ChapterSirkEndToEnd.sirk_end_to_end_satisfiable
```

:::paragraph
The two operator-norm estimates that remain — for the full operator and for its
compression — are usually quoted with the same constant and the same sup-norm.
That is legitimate because the numerical range of a compression is contained in
the numerical range of the operator, so any *convex* region containing the latter
also contains the convex hull of the former. With the constants fixed, the bound
decays exponentially in the reduction order, so the reduced flows converge to
the exact one; if the constants can be chosen independently of the time, the
same estimate gives convergence uniform over the whole time axis.
:::

```
#check @BookProof.ChapterSirkEndToEnd.crouzeix_domain_transfer
#check @BookProof.ChapterSirkEndToEnd.crouzeix_domain_uniform
#check @BookProof.ChapterSirkEndToEnd.sirk_flow_error_tendsto_zero
#check @BookProof.ChapterSirkEndToEnd.sirk_flow_error_uniform_in_time
```

## Arbitrarily Large Finite-Precision SIRK Errors via the Chinese Remainder Theorem

:::paragraph
The Hashimoto–Nodera maximum-error theorem above (`sirk_error_opNorm_le`) treats the
reduced operator $`\psi(B_m)` and seed vector $`v` in exact complex arithmetic over
$`\mathbb{R}` and $`\mathbb{C}`. Any actual numerical execution runs at finite precision,
and to relate those real bounds directly to the ultrafinitist rational scheme in
{ref "ultrafinitist-smk"}[Ultrafinitist Solovay–Mehler–Kopperman theory] without fixing an
a-priori ultrafinitist scalar ceiling, `BookProof/Sirk/ChapterSirkCrtPrecision.lean`
models finite precision by an *arbitrarily large Chinese Remainder Theorem (CRT)
residue system* (`CrtSystem k`) of pairwise coprime moduli $`m_0, \dots, m_{k-1} \ge 2`
with total dynamic range $`P = \prod_i m_i` and fixed-point scale $`S \ge 1`.
Because primes grow without bound (`exists_crtSystem_gt`), $`P` and $`S` can exceed any
fixed horizon — this numerical model is deliberately finite-precision yet *not*
ultrafinitist.
:::

:::paragraph
Quantizing a real scalar at scale $`S` within $`2 S |x| + 1 < P` incurs rounding error
at most $`1/(2S)` (`abs_sub_crtDecodeRat_le`), quantizing a complex scalar incurs at
most $`1/S` (`norm_sub_crtQuantComplex_le`), and quantizing an $`m \times m` reduced
matrix $`B` in operator norm incurs at most $`m/S` (`crt_sqMatrix_opNorm_le`).
Feeding that operator error into `sirk_error_opNorm_le` makes the original
Hashimoto–Nodera maximum error depend explicitly on the CRT finite precision:
:::

$$`\| \text{flow} - V_m \, \mathrm{CRT}_{P,S}(\psi(B_m)) \, V_m^{*} \| \;\le\; \mathrm{sirkBound}(C, D_{\min}, h, 1, m) + \frac{m}{S}.`

:::paragraph
At any fixed scale $`S > 0` (`sirk_fixed_precision_floor`), the finite-precision term
keeps the total maximum-error bound at least $`1/S` even as $`m \to \infty`. When
both the Krylov order $`m` and the CRT scale $`S_m` grow with $`m / S_m \to 0`
(`sirk_max_error_crt_tendsto_zero`) — supported by residue systems $`P_m` large enough
to avoid modular wraparound (`exists_crt_precision_sirk_lt`) — the combined real-plus-CRT
maximum error vanishes below any $`\varepsilon > 0`. The same term $`m/S` attaches
directly to the full-space U2 budget (`sirk_error_le_budget_crt`).
:::

```
#check @BookProof.SirkCrtPrecision.CrtSystem
#check @BookProof.SirkCrtPrecision.crt_sqMatrix_opNorm_le
#check @BookProof.SirkCrtPrecision.sirk_error_bound_at_crt
#check @BookProof.SirkCrtPrecision.sirk_end_to_end_crt
#check @BookProof.SirkCrtPrecision.sirk_max_error_crt
#check @BookProof.SirkCrtPrecision.sirk_max_error_crt_explicit
#check @BookProof.SirkCrtPrecision.sirk_error_le_budget_crt
#check @BookProof.SirkCrtPrecision.sirk_max_error_crt_tendsto_zero
#check @BookProof.SirkCrtPrecision.exists_crt_precision_sirk_lt
#check @BookProof.SirkCrtPrecision.sirk_fixed_precision_floor
```

:::paragraph
In {ref "lambda4-sector"}[the scalar $`\lambda\phi^4` chapter], this general
SIRK/CRT machinery is specialized to the continuous-momentum scalar model across
three modules: `BookProof/Phi4/ChapterScalarSirkIntegration.lean` instantiates
the unconditional $`C = 1` self-adjoint and leaky truncated-basis SIRK bounds
(`phi4_sirk_error_bound_selfAdjoint`, `phi4_sirk_error_bound_leaky`),
`BookProof/Phi4/ChapterScalarAmplitudeDefect.lean` proves general finite-rank
Duhamel state, second-order signed-amplitude, orthogonality-defect, and
multi-step restart bounds (`duhamel_state_error_bound`,
`duhamel_signed_amplitude_bound`, `restarted_duhamel_state_error_bound`), and
`BookProof/Phi4/ChapterScalarCrtCertificate.lean` proves Banach-algebra Neumann
inverse perturbation (`neumann_inv_perturbation`), exact dyadic CRT recovery at
scale $`S = 2^K` (`dyadic_crt_exact_recovery`, `dyadic_crt_matrix_exact_recovery`),
and the combined CRT–Duhamel return-probability bounds
(`phi4_crt_duhamel_return_bound`, `phi4_dyadic_crt_duhamel_return_bound`).
:::

```
#check @BookProof.Phi4.phi4_sirk_error_bound_selfAdjoint
#check @BookProof.Phi4.phi4_sirk_error_bound_leaky
#check @BookProof.Phi4.duhamel_state_error_bound
#check @BookProof.Phi4.duhamel_signed_amplitude_bound
#check @BookProof.Phi4.restarted_duhamel_state_error_bound
#check @BookProof.Phi4.neumann_inv_perturbation
#check @BookProof.Phi4.dyadic_crt_exact_recovery
#check @BookProof.Phi4.dyadic_crt_matrix_exact_recovery
#check @BookProof.Phi4.phi4_crt_duhamel_return_bound
#check @BookProof.Phi4.phi4_dyadic_crt_duhamel_return_bound
```

## Implementation Specifics: Restart, Whitening, Shift Schedules, and Gram Cutoff

:::paragraph
Three features of the actual solver are covered separately. *Restarting*: over
$`n` cycles the error of two contractive propagators that differ by $`\varepsilon`
grows at most like $`n\varepsilon`, so restarting multiplies the per-cycle
guarantee by the cycle count and nothing worse. *Whitening*: the reduced operator
depends only on the retained subspace — two orthonormalizations of the same raw
Krylov vectors give unitarily conjugate reduced operators and literally the same
reconstructed operator on the ambient space. *Shift schedules*: the forward
sequence built from an arbitrary schedule of shifts spans exactly the standard
Krylov subspace, so the shifts change the basis but never the space.
:::

```
#check @BookProof.ChapterSirkRestart.restart_error_accumulation
#check @BookProof.ChapterSirkRestart.restart_error_accumulation_sirk
#check @BookProof.ChapterSirkWhitening.compress_conj_whitening
#check @BookProof.ChapterSirkWhitening.sirkApprox_eq_of_range_eq
#check @BookProof.ChapterSirkMultiShift.krylov_multiShift_eq_standard
#check @BookProof.ChapterSirkMultiShift.krylov_multiShift_span_eq_of_shifts
```

:::paragraph
The same freedom holds on the *rational* side of the scheme, and there it is a
statement about the resolvents rather than about the shifted operators. Writing
$`X_i` for a two-sided inverse of $`H - z_i`, the rational Krylov space
$`\mathrm{span}\{v, X_0v, X_1X_0v, \dots, X_{k-1}\cdots X_0v\}` that the solver
actually assembles is exactly the image of the ordinary Krylov space
$`\mathrm{span}\{v, Hv, \dots, H^kv\}` under the single invertible factor
$`X_{k-1}\cdots X_0`. Nothing analytic enters: the identity holds for an arbitrary
module over a commutative ring and an arbitrary schedule of shifts, the proof being
that the tail products $`(H - z_{k-1})\cdots(H - z_j)` are the forward products of
the reversed schedule and so span the Krylov space as well. Because the resolvents
commute, their product does not see the order of the schedule either, so reordering the
shifts changes the intermediate flag the algorithm passes through but not the subspace
it arrives at.
:::

```
#check @BookProof.KrylovShiftSpan.forwardSpan_eq_krylovSpan
#check @BookProof.KrylovShiftSpan.forwardSpan_eq_forwardSpan
#check @BookProof.KrylovShiftSpan.tailSpan_eq_krylovSpan
#check @BookProof.KrylovShiftSpan.resolventSpan_eq_map_krylovSpan
#check @BookProof.KrylovShiftSpan.krylovSpan_eq_map_resolventSpan
#check @BookProof.KrylovShiftSpan.resolventSpan_of_perm
```

:::paragraph
Whitening was described above as a hypothesis: hand the reduction an isometric
embedding of the retained subspace and the answer does not depend on which one.
The solver, however, does not receive such an embedding — it builds one, from the
Gram matrix $`G_{ij} = \langle w_i, w_j\rangle` of the raw Krylov vectors, by
whitening with a factor $`T` satisfying $`T^*GT = 1`. That step is now covered as
well. The synthesis map $`c \mapsto \sum_i c_i w_i` has the retained subspace as
its range and $`G` as $`(\text{synthesis})^*(\text{synthesis})`; any $`T` with
$`T^*GT = 1` therefore turns it into an isometric embedding, whose range is the
retained subspace as soon as $`T` is onto. And such a $`T` exists whenever the raw
vectors are independent, so the hypotheses of the whitening-independence theorems
are never vacuous. When the raw vectors are dependent, an orthonormalization still
exists, indexed by the rank rather than by the vectors — the exact, lossless form
of the rank truncation the code performs on a degenerate Gram matrix.
:::

```
#check @BookProof.ChapterSirkGramWhitening.range_synthesis
#check @BookProof.ChapterSirkGramWhitening.gramOp_apply
#check @BookProof.ChapterSirkGramWhitening.whitened_adjoint_comp_self
#check @BookProof.ChapterSirkGramWhitening.range_whitened
#check @BookProof.ChapterSirkGramWhitening.exists_isWhitening
#check @BookProof.ChapterSirkGramWhitening.exists_isometry_range_eq_span
#check @BookProof.ChapterSirkGramWhitening.isWhitening_of_matrix
#check @BookProof.ChapterSirkGramWhitening.sirkApprox_gram_whitening_eq
```

:::paragraph
Truncating the rank is then a matter of how far the discarded directions really
were from the retained subspace. If every raw vector sits within $`\delta` of it,
a state assembled with coefficients $`c` loses at most $`\delta\sqrt{m}\lVert c
\rVert`, and that is exactly the additive term the end-to-end bound pays for a
rank-truncated reduction — the exponential term in the reduction order is
untouched, and $`\delta = 0` returns the lossless case.
:::

```
#check @BookProof.ChapterSirkGramWhitening.norm_defect_synthesis_le
#check @BookProof.ChapterSirkGramWhitening.sirk_end_to_end_truncated_gram
```

:::paragraph
That leaves the question of where $`\delta` comes from, since it is not what the
code measures: the code diagonalizes the Gram matrix and discards the eigenpairs
whose eigenvalue falls below a tolerance. The two are related by a single
estimate. The synthesized eigenvectors $`W u_k` are orthogonal with squared norms
the eigenvalues $`\lambda_k`, so expanding a state along the eigenbasis and
dropping the discarded directions costs $`\bigl(\sum_{k\ \text{discarded}}
|c_k|^2\lambda_k\bigr)^{1/2} \le \sqrt{\mathrm{tol}}\,\lVert c\rVert`. Since the
projection $`VV^*x` is the closest point of the retained subspace to $`x`, every
raw Krylov vector is within $`\sqrt{\mathrm{tol}}` of it: the geometric parameter
obeys $`\delta \le \sqrt{\mathrm{tol}}`, and the end-to-end bound can be stated
in the numerical cutoff alone. The eigendecomposition it assumes always exists —
the Gram operator is self-adjoint — and the embedding the solver builds from the
retained eigenpairs, $`V = WU_R\Lambda_R^{-1/2}`, is an isometric embedding of
the retained subspace, so the estimate applies to the object the code produces
rather than to an abstract substitute.
:::

```
#check @BookProof.ChapterSirkGramCutoff.exists_gramEigen
#check @BookProof.ChapterSirkGramCutoff.norm_sub_proj_le_of_mem_range
#check @BookProof.ChapterSirkGramCutoff.dist_synthesis_retained_le
#check @BookProof.ChapterSirkGramCutoff.defect_le_sqrt_cutoff
#check @BookProof.ChapterSirkGramCutoff.sirk_end_to_end_truncated_cutoff
#check @BookProof.ChapterSirkGramCutoff.retainedEmbedding_isometry
#check @BookProof.ChapterSirkGramCutoff.defect_le_sqrt_cutoff_retained
```

## Gauge Reduction vs. Numerical Compression and the Joint Rational Generator

:::paragraph
The {ref "gauge-symmetry"}[gauge chapter] first specifies the physical
observable algebra, measure and state reduction. A comprehensive fixing
retains all orbits; a physical projector, when available, represents the
chosen Hilbert reduction. The solver's $`P_{\rm num}=VV^*` instead selects a
finite approximation space. It need not be gauge invariant or commute with
the charge. Neither a low penalty nor a small compressed charge proves that
the space contains the required physical states.
:::

:::paragraph
For a full nilpotent $`Q` and compatible domains, compression can give
$`(V^*QV)^2=-V^*Q(I-P_{\rm num})QV\ne0`. The defect records missing
images, not necessarily a failure of the full charge. A charge model that
omits the nonabelian ghost term is a separate issue: the Standard Model
electric-plus-density probe intentionally has a nonzero square. Keep these
two failure mechanisms separate when designing numerical tests.
:::

:::paragraph
The joint rational Krylov solver builds rational basis vectors by shifted
solves. At the final positive shift $`\gamma`, its exact target compression is
$`B=V^*(\gamma I+iH)^{-1}V`, with function generator
$`G=\gamma I-B^{-1}` and reconstructed flow $`Ve^{tG}V^*\psi_0`.
Its diagnostic $`V^*HV` is a different matrix; exponentiating that Ritz matrix
would be a different algorithm. Finite-window solves, inexact GMRES, inverse
conditioning, Gram truncation, Padé arithmetic, and restart each need their own
error terms. Formal results about exact compression or a pure solver core do
not verify this entire implementation merely by sharing the name SIRK.
:::

:::paragraph
For an identified self-adjoint $`H`, an isometry $`V` whose finite-dimensional
range lies in its domain, and the actual reduced $`G`, define
$`D=iVG-HV`. The full-action certificate target is
:::

$$`\|e^{-itH}\psi_0-Ve^{tG}V^*\psi_0\|
\le\|(I-VV^*)\psi_0\|
+\int_0^t\|De^{sG}V^*\psi_0\|\,ds\qquad(t\ge0).`

:::paragraph
This is the algorithm-specific handoff specified for the joint solver, not a
proved Lean theorem. Full-column action and discarded tails can bound $`D`; a
small retained resolvent residual alone does not. Only after such an error
bound is matched to the actual physical evolution can it feed a constraint
estimate. For bounded $`Q`, the extra factor $`\|Q\|` converts state error to
charge leakage. An unbounded charge requires graph-norm control instead.
:::

## Leakage Out of the Physical Subspace

:::paragraph
Truncated dynamics need not preserve a specified BRST-closed space. Assuming
that the exact flow does preserve it, a bounded charge and a per-cycle operator
error bound give leakage at most
$`\lVert\Omega\rVert n\varepsilon\lVert v\rVert` after $`n` cycles from a
closed state. The projector used to retain Krylov vectors is not automatically
a physical projector. The estimate quantifies a known approximation error; it
does not supply the full charge, its metric or the per-cycle bound.
:::

```
#check @BookProof.ChapterSirkRestart.brst_leakage_zero_of_exact
#check @BookProof.ChapterSirkRestart.brst_leakage_bound
```

:::paragraph
That estimate takes the per-cycle distance between the exact and the truncated
propagator as given. One level down, at the generators the algorithm truncates, the
distance is not an assumption but a consequence, and the leakage rate becomes an
explicit block of the Hamiltonian. For a bounded self-adjoint generator the flow
$`e^{-itH}` is unitary and commutes with the charge, so the exact dynamics keeps the
charge content of a state constant. Comparing the exact flow with the truncated one
along the path $`s \mapsto e^{-i(t-s)H} e^{-isB} v` gives a derivative equal to
$`e^{-i(t-s)H} \bigl(i(H - B)\bigr) e^{-isB} v`, whose norm — both groups being unitary —
is just $`\lVert (H-B) e^{-isB} v \rVert`. Integrating is the whole estimate.
:::

:::paragraph
What makes the constant sharp rather than crude is that the truncated flow keeps a
retained state inside the retained subspace, so the defect $`H - PHP` is only ever
applied to states in the range of $`P`, where it equals the discarded off-diagonal
block $`(1-P)HP`. The leakage of a physical, retained state after time $`t` is
therefore at most $`\lVert \Omega \rVert \, \lVert (1-P)HP \rVert \, \lVert v \rVert \, t`:
it is controlled by exactly the part of the Hamiltonian the truncation throws away, and
vanishes with it. Restarting with a fresh truncation each cycle accumulates the bound
linearly in the number of cycles.
:::

```
#check @BookProof.BrstLeakage.norm_omega_flow_eq
#check @BookProof.BrstLeakage.hasDerivAt_duhamel
#check @BookProof.BrstLeakage.norm_flow_sub_flow_apply_le
#check @BookProof.BrstLeakage.leakage_le
#check @BookProof.BrstLeakage.flow_truncGen_mem
#check @BookProof.BrstLeakage.truncation_leakage_le_of_physical
#check @BookProof.BrstLeakage.leakage_iterate_le
#check @BookProof.BrstLeakage.brst_leakage_bound_of_generator
```

:::paragraph
An unbounded Hamiltonian is covered by the next theorem, while its charge
observable remains bounded. This does not yet give an estimate with an
unbounded charge. Let $`T` be an unbounded self-adjoint operator with the unitary group $`e^{-itT}`
that Stone's theorem produces, and let the retained subspace be finite-dimensional and
inside the domain of $`T` — the finite-$`m` situation of the algorithm. Then the
compression $`PTP` is a bounded self-adjoint operator, its flow keeps a retained state
retained, and the same comparison path can be differentiated: the group is only
strongly continuous, so the product rule is replaced by the observation that an
isometric, strongly continuous family applied to a curve vanishing at the base point is
differentiable with the expected derivative. What comes out is the same pair of bounds
with the same constant: the flow error
$`\lVert e^{-itPTP} v - e^{-itT} v \rVert \le \lVert (1-P)TP \rVert \lVert v \rVert t`
and the leakage
$`\lVert \Omega e^{-itPTP} v \rVert \le \lVert \Omega v \rVert + \lVert \Omega \rVert
\lVert (1-P)TP \rVert \lVert v \rVert t`, for an observable commuting with the exact
group. Unboundedness of the Hamiltonian costs nothing; what is used is that the
discarded block acts on the retained subspace alone. Restarting with a fresh retained
subspace each cycle again accumulates the bound linearly in the number of cycles.
:::

```
#check @BookProof.BrstUnboundedLeakage.hasDerivAt_isometry_apply
#check @BookProof.BrstUnboundedLeakage.hasDerivAt_duhamel_stone
#check @BookProof.BrstUnboundedLeakage.norm_flow_sub_stoneU_le
#check @BookProof.BrstUnboundedLeakage.truncGen_isSelfAdjoint
#check @BookProof.BrstUnboundedLeakage.flow_truncGen_mem
#check @BookProof.BrstUnboundedLeakage.norm_flow_truncGen_sub_stoneU_le
#check @BookProof.BrstUnboundedLeakage.truncation_leakage_le
#check @BookProof.BrstUnboundedLeakage.truncation_leakage_le_of_physical
#check @BookProof.BrstUnboundedLeakage.restart_leakage_le
```

## Crouzeix Regions and Per-System Flow Bounds

:::paragraph
The constants are only as meaningful as the region on which the deformation is
measured, and that region is decided by the operator the algorithm actually
iterates: not the Hamiltonian, which is unbounded, but its shift-invert. Two
regimes cover every system in this development. If the generator is positive and
the shift is a positive real $`\gamma`, the shift-invert is self-adjoint with
norm at most $`\gamma^{-1}` and nonnegative Rayleigh quotients, so its numerical
range collapses onto the segment $`[0, \gamma^{-1}]` of the real axis. If the
generator is indefinite, the algorithm runs at a shift off the real axis, and the
numerical range sits in the disc of radius $`|\operatorname{Im}\gamma|^{-1}`.
Either way the region depends on the shift alone — not on the reduction order,
not on the seed — and is inherited by every compression.
:::

```
#check @BookProof.ChapterSirkSpectralGeometry.numRange_subset_realSegment_of_shiftInvert
#check @BookProof.ChapterSirkSpectralGeometry.numRange_subset_closedBall_of_shiftInvertC
#check @BookProof.ChapterSirkSpectralGeometry.crouzeix_domain_shiftInvert
#check @BookProof.ChapterSirkSpectralGeometry.crouzeix_domain_shiftInvertC
#check @BookProof.ChapterSirkSpectralGeometry.sirk_end_to_end_crouzeix_domain
```

:::paragraph
Each physical Hamiltonian falls into one of the two regimes. Yang–Mills is a sum
of squares, so the Friedrichs route applies and the region is a segment.
Navier–Stokes in Eulerian variables is indefinite in both its sequence-space and
its differential realization, and so is the Lagrangian generator once the drift
is included; all three take the disc. So does the gauge-fixed $`R + \alpha R^2`
gravity Hamiltonian, whose fiber symbol is two-signed — and whose resolvent had
to be constructed first, from the extension that essential self-adjointness
selects, since no positivity is available to supply one.
:::

```
#check @BookProof.ChapterSirkPerSystem.ym_sirk_crouzeix_domain
#check @BookProof.ChapterSirkPerSystem.ns_sirk_crouzeix_domain
#check @BookProof.ChapterSirkPerSystem.nsDiff_sirk_crouzeix_domain
#check @BookProof.ChapterSirkPerSystem.lagrangian_sirk_crouzeix_domain
#check @BookProof.ChapterSirkPerSystem.diagKR_sirk_crouzeix_domain
#check @BookProof.ChapterSirkPerSystem.qgR2_shiftInvert_selects
#check @BookProof.ChapterSirkPerSystem.qgR2_sirk_crouzeix_domain
```

:::paragraph
Fixing the region is not yet a reliability statement about a particular
Hamiltonian: the assembly and the geometry still have to be composed. Doing so
gives one named theorem per system, in which the selected extension, its
shift-invert, the region on which the constants are measured, the Krylov transfer
identity and the reconstruction projection are all discharged from results the
development already proves. What is left as an input is exactly what should be:
the two deformation estimates on the fixed region, and the spectral consistency
that identifies the propagator with the calculus of the shift-invert. The
reduction data of a single order $`m` — the rational approximant, its
denominators and the reduced propagator — are bundled, which also lets a whole
family over $`m` be quantified at once; the family form is what gives the
convergence of the reduced flows as the retained subspace grows. Two small
observations remove clutter along the way: an isometric embedding automatically
satisfies $`V^{*}V = 1` and has a contractive adjoint, so neither needs to be
assumed.
:::

```
#check @BookProof.ChapterSirkPerSystemFlowBound.adjoint_comp_self_of_isometry
#check @BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry
#check @BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto
#check @BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.ym_sirk_flow_error_tendsto_zero
#check @BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.nsDiff_sirk_flow_error_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.lagrangian_sirk_flow_error_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.diagKR_sirk_flow_error_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.qgR2_sirk_flow_error_bound
#check @BookProof.ChapterSirkPerSystemFlowBound.qgR2_sirk_flow_error_tendsto_zero
```

## From the Reduced Generator to the Flow: Trotter–Kato and Lagrangian Realizations

:::paragraph
Everything above compares the algorithm with a *fixed* generator. The other half
of reliability is the passage to the limit: the reduced generators approximate
the selected extension, and one wants the propagators they generate to
approximate its flow. For bounded generators this is elementary and quantitative
— the exponential is Lipschitz on balls of a Banach algebra, so two propagators
differ by at most $`|t| \, \|a - b\| \, e^{|t| M}` on the ball of radius $`M`,
uniformly on every bounded time interval.
:::

```
#check @BookProof.ChapterSirkGroupTransfer.norm_exp_sub_exp_le
#check @BookProof.ChapterSirkGroupTransfer.norm_groupFlow_sub_le
#check @BookProof.ChapterSirkGroupTransfer.groupFlow_transfer_uniform_on_interval
```

:::paragraph
For the unbounded selected extension there is no such rate, and the transfer is
the Trotter–Kato theorem: strong convergence of the resolvents
$`(A_n - i)^{-1} \to (A - i)^{-1}` forces $`e^{-itA_n} v \to e^{-itA} v`,
uniformly for $`t` in a bounded interval. The proof is a Duhamel argument. The
curve $`r \mapsto e^{-i(t-r)A_n} (A_n - i)^{-1} e^{-irA} \chi` has to be
differentiated even though the flow is only strongly continuous — so no operator
product rule is available and the derivative is taken from the definition — and
its derivative is computed by the algebraic identity
$`A_n R_n - R_n A = (R - R_n)(A - i)` on the domain. The mean value inequality
then bounds the difference of the flows by the resolvent difference along an
orbit, which is a compact set, so pointwise convergence of the resolvents is
automatically uniform there.
:::

```
#check @BookProof.ChapterSirkTrotterKato.hasDerivAt_stoneU_const_sub_apply
#check @BookProof.ChapterSirkTrotterKato.resolvent_commutator_eq
#check @BookProof.ChapterSirkTrotterKato.hasDerivAt_duhamel
#check @BookProof.ChapterSirkTrotterKato.norm_res_stoneU_sub_stoneU_res_le
#check @BookProof.ChapterSirkTrotterKato.trotterKato_uniform_on_interval
#check @BookProof.ChapterSirkTrotterKato.trotterKato_tendsto
#check @BookProof.ChapterSirkTrotterKato.trotterKato_tendstoUniformlyOn
```

:::paragraph
The hypothesis is exactly what the Rayleigh–Ritz analysis supplies. In the regime
where the generator is bounded on its domain — the regime in which the Galerkin
limit is identified with the selected extension — the compressions converge
strongly, hence so do their resolvents, hence the flows they generate converge to
the flow of the selected generator, uniformly on bounded time intervals. That is
the last link of the chain: what the algorithm propagates converges to what the
selected extension propagates.
:::

```
#check @BookProof.ChapterSirkTrotterKato.strongResolventConvergence_ofBounded
#check @BookProof.ChapterSirkTrotterKato.flow_transfer_of_strong_tendsto
#check @BookProof.ChapterSirkTrotterKato.galerkin_flow_transfer
#check @BookProof.ChapterSirkTrotterKato.galerkin_flow_tendsto
```

:::paragraph
The list of systems above stops at the Kato–Rellich instance of the Lagrangian
generator, whose constituents commute. Two further realizations of the same
Lagrangian data had essential self-adjointness but no shift-invert companion: the
canonical realization, in which the parcel momenta and the viscous gradients
are genuinely non-commuting canonical pairs of the trajectory-space Hermite basis,
and the Fock/momentum realization, in which the constituents are
multiplication operators by arbitrary measurable symbols, so the spectrum is in
general purely continuous and there is no eigenvector to work with at all. Since
both are essentially self-adjoint on their core, the abstract Lagrangian selection
theory applies verbatim: the multi-shift data determine one self-adjoint operator,
the single-shift resolvent obeys the bound $`\lVert X \rVert \le |\operatorname{Im} \gamma|^{-1}`, and the
Crouzeix region is the disc of that radius for the generator and for every
order-$`m` compression. The continuum realization also acquires its Stone
flow, so the reliability chain has a flow to compare the algorithm with in every
realization the project defines.
:::

```
#check @BookProof.ChapterSirkLagrangianCanonical.lagCan_hashimoto_selects
#check @BookProof.ChapterSirkLagrangianCanonical.lagCan_sirk_crouzeix_domain
#check @BookProof.ChapterSirkLagrangianCanonical.fockLag_esa
#check @BookProof.ChapterSirkLagrangianCanonical.fockLag_hashimoto_selects
#check @BookProof.ChapterSirkLagrangianCanonical.fockLag_sirk_crouzeix_domain
#check @BookProof.ChapterSirkLagrangianCanonical.fockLag_stone_flow
```

# Spectral Convergence: From Ritz Values to Min–Max Gaps

## Ground-State Ritz Convergence

:::paragraph
The algorithm reports, at each reduction order, the smallest Rayleigh quotient
available in the retained subspace — the Ritz value the numerics read as a
ground-state energy. That these values decrease to the bottom of the energy form
was already proved; what was missing is that the limit is a *spectral* quantity of
the operator the algorithm selects. It is: for a bounded self-adjoint operator the
bottom of the spectrum coincides with the bottom of the numerical range, because a
shift $`T - c` is a nonnegative element of the algebra exactly when its spectrum is
nonnegative, and exactly when $`c\lVert x\rVert^{2} \le \operatorname{Re}\langle x, Tx\rangle` for every
$`x`. The finite-mode domain is dense and the Rayleigh quotient is continuous, so the
truncations see the whole numerical range, and the Ritz values converge to the bottom
of the spectrum of the selected extension.
:::

```
#check @BookProof.ChapterSirkRitzSpectrum.le_rayleigh_iff_le_spectrum
#check @BookProof.ChapterSirkRitzSpectrum.sInf_spectrum_eq_rayleighInf
#check @BookProof.ChapterSirkRitzSpectrum.ritzInf_finiteModeDomain_eq_rayleighInf
#check @BookProof.ChapterSirkRitzSpectrum.ritzInf_tendsto_sInf_spectrum
#check @BookProof.ChapterSirkRitzSpectrum.galerkin_ritz_tendsto_sInf_spectrum_of_selected
```

## Min–Max Levels and the Computed Gap

:::paragraph
A gap is a difference of two levels, and there is no second Rayleigh quotient: the
right object above the ground level is the Courant–Fischer min–max level
$`\Lambda_k(T) = \inf\{\sup_{x \in S, \lVert x\rVert = 1} \operatorname{Re}\langle x, Tx\rangle : \dim S = k+1\}`,
and the level the solver computes is the same infimum restricted to the subspaces of
the retained Galerkin space. Restricting can only raise the infimum, so the computed
levels are always upper bounds; conversely any $`(k+1)`-dimensional subspace can be
pushed by the Galerkin projection into a large enough retained space, and — because the
projection moves its unit vectors by an arbitrarily small amount once the projections
converge uniformly on it — at an arbitrarily small cost in the Rayleigh supremum. The
two bounds together give convergence of the computed levels to the min–max levels, so
the computed gap $`\Lambda_1(m) - \Lambda_0(m)` converges to $`\Lambda_1 - \Lambda_0`
and a positive min–max gap is eventually seen by the truncations. The ladder starts
where the previous section stopped: level zero is the bottom of the numerical range,
hence the bottom of the spectrum. Nothing here asserts that a level with $`k \ge 1` is
an eigenvalue — that is true only below the essential spectrum.
:::

```
#check @BookProof.RitzMinMax.minmaxLevel_le_minmaxLevelIn
#check @BookProof.RitzMinMax.minmaxLevel_zero_eq_sInf_spectrum
#check @BookProof.RitzMinMax.exists_galerkin_approx_subspace
#check @BookProof.RitzMinMax.galerkin_minmaxLevel_tendsto
#check @BookProof.RitzMinMax.galerkin_gap_tendsto
#check @BookProof.RitzMinMax.galerkin_gap_eventually_pos
```

## Spectral Membership, Spectral Gaps, and Ground Eigenvectors

:::paragraph
The previous section left the levels above the ground level unidentified: they were the
limits of what the solver computes, but nothing said they were quantities of the operator's
spectrum. They are. If a level $`\Lambda_k(T)` were outside the spectrum then, the spectrum
being closed, some $`\varepsilon > 0` would separate it: every spectral point would lie
below $`\Lambda_k - \varepsilon` or above $`\Lambda_k + \varepsilon`. The continuous cutoff
that is $`1` below the gap and $`0` above it is then $`\{0,1\}`-valued on the spectrum, so
the functional calculus turns it into an orthogonal projection $`P` with $`T \le
\Lambda_k - \varepsilon` on the range of $`P` and $`T \ge \Lambda_k + \varepsilon` on its
kernel. Either the range of $`P` holds a $`(k+1)`-dimensional subspace — a competitor whose
Rayleigh supremum is at most $`\Lambda_k - \varepsilon`, so the infimum is smaller than
itself — or it does not, and then $`P` kills a unit vector of *every* $`(k+1)`-dimensional
subspace, so every competitor has Rayleigh supremum at least $`\Lambda_k + \varepsilon`.
Both are impossible, so the level is a spectral point. Consequently the limit of the
computed Galerkin levels is a value of the spectrum and the computed gap converges to the
difference of two spectral values. What is still not claimed is that a level is an
*eigenvalue*: below the essential spectrum it is, at or above it the level is only a point
of the spectrum.
:::

```
#check @BookProof.MinMaxSpectrum.rayleighVal_le_of_cutoff_fixed
#check @BookProof.MinMaxSpectrum.le_rayleighVal_of_cutoff_zero
#check @BookProof.MinMaxSpectrum.minmaxLevel_mem_spectrum
#check @BookProof.MinMaxSpectrum.sInf_spectrum_mem_spectrum
#check @BookProof.MinMaxSpectrum.galerkin_minmaxLevel_tendsto_spectrum
#check @BookProof.MinMaxSpectrum.galerkin_gap_tendsto_spectrum_sub
```

:::paragraph
A gap between the two lowest levels says more than that its endpoints are spectral values:
the whole open interval between them misses the spectrum. Suppose a spectral point
$`\lambda` sat strictly between $`\Lambda_0` and $`\Lambda_1`. Around the bottom of the
spectrum and around $`\lambda` choose two continuous symbols with disjoint supports — a
cutoff and a trapezoid — inside the interval. Each has a non-zero functional calculus,
because a continuous function that does not vanish at a spectral point cannot be sent to
the zero operator; the vectors they produce are orthogonal, stay orthogonal after $`T` is
applied, and each carries a Rayleigh quotient below $`\lambda + \varepsilon`. The plane
they span is therefore a two-dimensional competitor whose Rayleigh supremum is below
$`\Lambda_1` — which contradicts the definition of $`\Lambda_1` as the infimum over such
planes.
:::

:::paragraph
With the gap in the spectrum in hand the ground level is not merely a spectral value but a
genuine eigenvalue. The cutoff at the middle of the gap is now $`\{0,1\}`-valued on the
spectrum, so it produces an orthogonal projection $`P`, non-zero because the ground level
is in the spectrum. Its fixed vectors carry Rayleigh quotients below the gap, so they
cannot span a plane — that plane would again be a competitor below $`\Lambda_1` — and they
therefore form a line. The line is preserved by $`T`, because the functional calculus
commutes with the operator, so its generator is an eigenvector; self-adjointness makes the
eigenvalue real, the eigenvalue is a spectral point below the gap, and the gap in the
spectrum forces it to be $`\Lambda_0` exactly.
:::

```
#check @BookProof.MinMaxSpectrum.notMem_spectrum_of_mem_minmaxGap
#check @BookProof.MinMaxSpectrum.spectrum_inter_minmaxGap_eq_empty
#check @BookProof.MinMaxSpectrum.exists_eigenvector_of_minmaxGap
```

## Stability Under Operator Perturbation

:::paragraph
A solver never holds the exact operator: it holds a model of it, with a truncated
coupling, a rounded matrix or a regularized potential. The min–max levels are stable
under that substitution. On the unit sphere the Rayleigh quotients of $`T` and $`T'`
differ by at most $`\lVert T - T'\rVert`, so the same bound passes to the supremum over
any subspace, to the infimum over the subspaces of a given dimension, and to the Ritz
levels computed inside a fixed truncation: every level is $`1`-Lipschitz in the operator
norm, and the gap $`\Lambda_1 - \Lambda_0` is $`2`-Lipschitz. A gap therefore survives a
perturbation of less than half its size, and a Ritz level computed for the model operator
inside a retained space is an upper bound for the exact level up to the modelling error.
A real shift $`T + c` — the shift a shift-invert scheme applies — moves every level by
$`c` and leaves the gap where it was. What is *not* claimed is the converse direction: a
positive computed gap of a truncation is not by itself a positive gap of the exact
operator, since the computed levels are only upper bounds.
:::

```
#check @BookProof.RitzPerturbation.abs_minmaxLevel_sub_le_dist
#check @BookProof.RitzPerturbation.abs_minmaxLevelIn_sub_le_dist
#check @BookProof.RitzPerturbation.minmaxLevel_le_minmaxLevelIn_add
#check @BookProof.RitzPerturbation.minmaxLevel_shiftOp
#check @BookProof.RitzPerturbation.minmaxGap_shiftOp
#check @BookProof.RitzPerturbation.minmaxGap_pos_of_dist_lt
#check @BookProof.RitzPerturbation.galerkin_model_gap_tendsto
#check @BookProof.RitzPerturbation.abs_sInf_spectrum_sub_le_dist
```

# Finite-Precision Certification: From Emitted Numbers to Theorems

## No Time Discretization and the Laminar Decay Rate

:::paragraph
The scheme is not a time-marching one. At a single finite time $`t` the propagator
$`e^{-itH}` is approximated by one rational function of the shift-invert resolvent
$`(H - i\ell)^{-1}`, so no step size, number of steps or operator splitting enters the
statement; and since only the resolvent is ever applied, and
$`\lVert (H - i\ell)^{-1}\rVert \le 1/\lvert\ell\rvert` for every self-adjoint $`H`,
the Hamiltonian need not be bounded. The choice of shift is immaterial as well: by the
first resolvent identity, strong convergence of the shift-invert operators at one nonzero
shift already implies it at every nonzero shift (the sign flip uses normality of the
resolvent, proved from the adjoint relation and the commutation of resolvents), and
Trotter–Kato then gives convergence of the propagators at every single finite time. The
quantum-gravity instances are stated in exactly that form.
:::

```
#check @BookProof.SirkSingleTime.res_sub_res
#check @BookProof.SirkSingleTime.norm_res_neg
#check @BookProof.SirkSingleTime.strongResAt_of_ne_zero
#check @BookProof.SirkSingleTime.singleTime_flow_tendsto_of_strongResAt
#check @BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift
#check @BookProof.SirkSingleTime.sirk_single_time_shiftInvert_bound
#check @BookProof.SirkSingleTime.qgOuterFock_singleTime_shiftInvert_convergence
#check @BookProof.SirkSingleTime.starobinsky_qgContinuum_singleTime_shiftInvert_convergence
```

:::paragraph
For the parabolic side of the Lagrangian generator the quantity the numerics measure
is not an energy but a rate: the exponential decay of the state in the laminar
regime. Formally the rate is the coercivity constant of the generator. The semigroup
solves $`u'(t) = -A u(t)`, so the energy $`\lVert u(t)\rVert^{2}` has derivative
$`-2\operatorname{Re}\langle u(t), A u(t)\rangle`, which coercivity bounds by
$`-2\mu \lVert u(t)\rVert^{2}`; weighting by $`e^{2\mu t}` makes the result monotone and
gives $`\lVert e^{-tA} v\rVert \le e^{-\mu t}\lVert v\rVert`. The reduction does not
change the constant: the compression of a coercive generator along an isometry is
coercive with the same $`\mu`, so the reduced propagator obeys the same bound at every
order — the decay the numerics read off the reduced model is not an artefact of the
reduction.
:::

```
#check @BookProof.ChapterSirkDiffusiveDecay.hasDerivAt_heatFlow_apply
#check @BookProof.ChapterSirkDiffusiveDecay.hasDerivAt_heatFlow_normSq
#check @BookProof.ChapterSirkDiffusiveDecay.norm_heatFlow_apply_le
#check @BookProof.ChapterSirkDiffusiveDecay.norm_heatFlow_le
#check @BookProof.ChapterSirkDiffusiveDecay.isCoercive_compress
#check @BookProof.ChapterSirkDiffusiveDecay.norm_heatFlow_compress_apply_le
```

## Finite-Precision Enclosures and the Free Variational Half

:::paragraph
Everything above is stated in exact arithmetic, while the solver runs in binary64.
The gap is closed not by trusting the floating-point numbers but by proving *around*
them. Three theorems do the work. The residual bound is a-posteriori: for any vector
whatsoever — in particular the computed one — and any real value $`\theta`, some
eigenvalue of the *exact* compression lies within $`\lVert H\psi - \theta\psi\rVert`
of $`\theta`. The backward-error model of a symmetric eigensolver says the computed
eigenpairs are exact eigenpairs of a nearby operator, and Weyl's inequality — in the
enclosure form, which is all a certificate needs — transports its eigenvalues back.
The remaining term is an interval evaluation with outward rounding, whose soundness is
a handful of order facts about endpoints.
:::

:::paragraph
The decomposition matches the three terms of the error budget above as a division of
responsibility: the residual says *where a level sits*, the backward-error term says
*what the arithmetic did*, and the interval term says *what reading the number did*.
Each term can fail independently, and each is checked independently, which is why the
assembled width is a bound and not a heuristic tolerance. Nothing in the proof consumes
a raw floating-point value; the statements consume the enclosures, and the only trusted
component in the whole chain is the outward-rounding evaluation itself.
:::

```
#check @BookProof.SirkFinitePrecision.exists_eigenvalue_dist_le_residual
#check @BookProof.SirkFinitePrecision.exists_eigenvalue_dist_le_residual_unit
#check @BookProof.SirkFinitePrecision.backward_error_weyl
#check @BookProof.SirkFinitePrecision.backward_error_weyl_symm
#check @BookProof.SirkFinitePrecision.observable_propagation
#check @BookProof.SirkFinitePrecision.observable_propagation_band
#check @BookProof.SirkFinitePrecision.CertInterval.mem_mul
#check @BookProof.SirkFinitePrecision.CertInterval.mem_widen
#check @BookProof.SirkFinitePrecision.CertInterval.dist_le_width
```

:::paragraph
The variational principle gives the upper half of the bracket for nothing: a Rayleigh
quotient of a unit vector is never below the lowest eigenvalue. The lower half is not
free, and it is worth being precise about why. A small residual certifies that *some*
eigenvalue is close to the computed value; it does not certify that the *lowest* one
is. Temple's inequality supplies the missing lower bound from the same computed data
plus one separation constant: if every eigenvalue is either the lowest or at least
$`\beta`, and the computed quotient sits below $`\beta`, then the lowest eigenvalue
is at least $`\theta - (\lVert H\psi\rVert^2 - \theta^2)/(\beta - \theta)`.
:::

```
#check @BookProof.SirkFinitePrecision.ground_le_rayleigh
#check @BookProof.SirkFinitePrecision.temple_lower_bound
#check @BookProof.SirkFinitePrecision.ground_ge_of_no_eigenvalue_below
```

## The Certified Gap of the Truncated Operator and the Stopping Rule

:::paragraph
The current emitted certificate is expressed through invariant even/odd blocks of the
finite truncated operator. For the nested-Fock interpretation, the physical observable
is instead the lowest positive one-particle energy after a constant shift. The parity
certificate can be used for that observable only once an independent theorem establishes
the one-particle vacuum/first-excitation identification. Until then, `1.932` is a rigorous
truncated value, not a real-Hamiltonian Fock gap.
:::

:::paragraph
One clarification the numerics forced on the program, and which the prose should carry:
the recorded run behind `1.932` is the *historical* lattice-era instantiation. The object
of record is the three-dimensional gauge-fixed Yang–Mills Hamiltonian on the nested Fock
space, whose exact symmetry is the reflection $`(A_0, A_1) \mapsto (-A_1, -A_0)` and not
the occupation parity of the lattice model. Its gap is its own — on the order of
$`0.09` at coupling $`g = 1` and growing with $`g` — and the lattice's $`g^2/2`
electric law does not transfer to it. The two instantiations are both legitimate uses of
the same abstract gap theorem; they are not two measurements of one number. The
gauge-fixed depth study replaces the lattice finite-size study as the order parameter:
stable in truncation depth at $`g > 0`, shrinking with depth in the gapless abelian
limit.
:::

:::paragraph
For the intended outer-enclosed model, choose $`\mu > 0` so the shifted one-particle
Hamiltonian satisfies $`h_+ \ge \mu I`. Then the full Hamiltonian
$`H = \sum_{ij} (h_+)_{ij} C^\dagger_i A_j` has vacuum energy zero because the outer
annihilator kills it, while every non-vacuum finite-particle energy is a sum of
one-particle energies and is at least $`\mu`. A one-particle creation attains the
lowest edge once the infinite one-particle band limit is proved.
:::

:::paragraph
The same bound can be read against the analytic strong-coupling expectation. Writing
the measured sector Ritz difference as $`g^2/2` plus a correction — the magnetic term
that the strong-coupling expansion excludes — the certified statement becomes
$`\text{gap} \ge g^2/2 + \text{corr} - (\delta^o + \delta^e)`. The correction is carried
explicitly as a parameter rather than absorbed into the widths, so nothing about the
excluded term is quietly assumed.
:::

```
#check @BookProof.SirkCertifiedGap.paritySector_invariant
#check @BookProof.SirkCertifiedGap.sectorRestrict_isSymmetric
#check @BookProof.SirkCertifiedGap.sectorGround_eq_inf_eigenvalues
#check @BookProof.SirkCertifiedGap.sectorGround_ge_temple
#check @BookProof.SirkCertifiedGap.certified_parity_gap
#check @BookProof.SirkCertifiedGap.certified_parity_gap_pos
#check @BookProof.SirkCertifiedGap.certified_parity_gap_strong_coupling
#check @BookProof.SirkCertifiedGap.rayleigh_odd_ge_of_certified
#check @BookProof.SirkCertifiedGap.resolvent_commutes_parity
```

:::paragraph
The stopping rule is the certificate itself. `BookProof/Textbook/ChapterH8.lean` proves
that the next SIRK prediction refines the current approximation and that the generic
error bands nest and shrink. The remaining analytic composition is to show that the
corresponding bands enclose the lowest positive edge of one fixed QYM one-particle
Friedrichs operator. Then a positive limiting edge lifts to the final nested-Fock
Hamiltonian through `dGamma`; a positive value at only one finite order still certifies
only the truncated operator.
:::

```
#check @BookProof.SirkCertifiedGap.certifiedGap_tendsto
#check @BookProof.SirkCertifiedGap.certifiedGap_eventually_pos
#check @BookProof.SirkCertifiedGap.certifiedGap_sound
#check @BookProof.SirkCertifiedGap.gap_ge_of_certificate
#check @BookProof.SirkCertifiedGap.qcdG2M4_certified_gap
```

## From the Emitted Certificate to the Theorem, Coupling Tables, and Richardson Limits

:::paragraph
A certificate is only useful if it can be *read*. The solver writes one flat JSON
object per line: a parity label, the sector Ritz value and the assembled width. The
reader parses those lines into the parameters of the gap theorem, and it does so
without ever producing a floating-point number: a decimal literal is stored exactly,
as a mantissa together with a power of ten, so that the value the proof consumes is a
rational and not a rounded approximation. A line that is missing a field, or whose
number is not a decimal, or which asserts a negative width, fails to parse rather than
being defaulted.
:::

:::paragraph
What the reader then proves is the gap theorem with the parsed numbers substituted in:
given the two enclosures the certificate asserts, the certified difference
$`\theta^o - \theta^e - (\delta^o + \delta^e)` is a lower bound for the parity gap of
the truncated Hamiltonian. Worked through on the recorded run — measured gap $`1.9875`,
assembled width $`0.0555` — the emitted text alone yields a certified gap of at least
$`1.932`, in particular a strictly positive one.
:::

:::paragraph
The reading step is itself checked from outside. The instantiated gap theorem is exported
to the `lean4export` NDJSON format and reduced by nanoda, a checker independent of Lean's
kernel, and the algorithmic core the certificates describe is available as a generated
Lean model extracted from the Rust implementation by the Aeneas pipeline, so the
identities the proof relies on can be checked against the code rather than an
idealisation of it. The finite-precision layers, the certified-gap theorem, the stopping
rule, the certificate reader, and the gap-table instantiation are closed; the Aeneas
identity proofs, concrete gauge-fixed witness instantiation, and the two analytic
inputs — the one-particle form gap and gap-preserving convergence of the truncation
family — remain open.
:::

```
#check @BookProof.SirkCertificateReader.parseDec_example
#check @BookProof.SirkCertificateReader.parseDec_reject
#check @BookProof.SirkCertificateReader.gap_ge_of_ndjson
#check @BookProof.SirkCertificateReader.gap_pos_of_ndjson
#check @BookProof.SirkCertificateReader.formatExample_lower
#check @BookProof.SirkCertificateReader.formatExample_certified_gap
```

:::paragraph
One certificate certifies one operator. Adding the two reverse enclosures turns the
one-sided bound into a genuine enclosure of the gap, and the same statement can then be
made a row at a time: for each coupling constant, a measured difference and an
assembled width, and a proof that the gap of *that* truncated Hamiltonian lies in *that*
window. The analytic strong-coupling value $`g^2/2` is compared against the window
rather than assumed: at $`g = 2` the prediction is $`2`, and the certified window of the
recorded run is $`[1.932, 2.043]`, which contains it.
:::

:::paragraph
The finite-size study asks a different question — what the gap tends to as the lattice
grows. If the finite-size correction is a pure power $`C \, l^{-p}`, the Richardson
combination of two lattice sizes returns the limit exactly, and if the two values are
known only to within $`\varepsilon`, the extrapolant is off by at most
$`\varepsilon (1 + 2/X)`, where $`X` is the extrapolation denominator. That is a
theorem. The number obtained by feeding the recorded lattice data into it is not: it is
a numerical estimate, and the passage to the thermodynamic limit is not claimed.
:::

```
#check @BookProof.SirkGapTable.certified_gap_mem_interval
#check @BookProof.SirkGapTable.certified_gap_table
#check @BookProof.SirkGapTable.certified_gap_table_interval
#check @BookProof.SirkGapTable.qcdG2M4_strongCoupling_consistent
#check @BookProof.SirkGapTable.richardson_exact
#check @BookProof.SirkGapTable.richardson_error
```

## Schur Gap, Resolvent-to-Heat Transfer, and Finite-Model Witnesses

:::paragraph
Five recent `BookProof/Sirk/` upgrades tighten the connection between whole-space
error budgets, Euclidean semigroup limits, and concrete finite-model data:
:::

 * *Schur gap and block-error budgets (`BookProof/Sirk/ChapterSirkEndToEnd.lean`,
   `BookProof.ChapterSirkEndToEnd`).* Rather than assuming exact Krylov
   invariance, `sirk_fullSpace_error_le` bounds the whole-space resolvent defect
   $`\|R - VBV^*\| \le \|V^*RV - B\| + 2\|QRP\| + \|QRQ\|`,
   `sirk_block_error_eq_correction` identifies the compressed-inverse discrepancy
   $`V^*RV - B` with leakage transported by $`B`, and `sirk_error_le_budget`
   assembles all budget terms into one envelope. Moreover, `schur_coercive_of_free`
   derives coercivity $`\mu_{\rm free} - c` of the Schur complement directly from
   the free-part gap and coupling norm (`sirkTailBudget_le_fock_schur_of_gap`,
   `sirkGraphTail_le_of_schur`, `sirkGraphTail_le_of_free`), removing Schur
   coercivity as a primitive hypothesis.
 * *Bounded resolvent-to-heat transfer (`BookProof/Sirk/ChapterResolventToHeatSemigroup.lean`,
   `BookProof.ResolventToHeatSemigroup`).* Continuity of inversion at a unit of a
   Banach algebra turns norm convergence of resolvents $`(A_n + \gamma)^{-1}` into
   norm convergence of the generators $`A_n` (`tendsto_of_tendsto_resolvent`,
   `norm_sub_le_resolvent`), yielding norm convergence of the bounded heat semigroups
   $`e^{-\tau A_n}` at every fixed Euclidean time (`heatSemigroup_tendsto_of_resolvent`).
   (Unbounded strong-resolvent-to-heat transfer remains separate.)
 * *Dimension-independent stopping rule and mass arithmetic (`BookProof/Sirk/ChapterMassErrorArithmetic.lean`,
   `BookProof.ChapterMassErrorArithmetic`).* Given certified resolvent estimates
   $`|\mu_i - \hat\mu_i| \le e`, `resolvent_inv_interval` encloses $`1/\mu_i` and
   `mass_lower_bound_pos` shows $`\hat\mu_0 - \hat\mu_1 > 2e` forces positive mass;
   `mass_error_bound` bounds $`|M - \hat M| \le \delta_0 + \delta_1` so `positive_margin`
   certifies $`M > 0` whenever $`\hat M > E_{\rm gap}`. Replacing individual denominators
   with a uniform margin $`u_0 \le \hat\mu_1` yields the dimension-independent envelope
   `gapError_uniform` and stopping rule `mass_pos_of_uniform`.
 * *Gauge-fixed witness census (`BookProof/Sirk/ChapterWitnessCensus.lean`,
   `BookProof.WitnessCensus`).* Transcribing all ten distinct solves of the
   gauge-fixed campaign ($`g \in \{0, 0.5, 1, 2, 3\}`, $`m \in \{10, 12\}`),
   `census_lo_le_zero` and `no_positive_margin` prove that every recorded gauge-fixed
   row has a non-positive certified lower end because squeezed-ground Parlett residuals
   swamp the splitting, while `diagnostic_not_in_campaign` separates those rows from
   the historical `1.932` lattice-era diagnostic.
 * *Count-certified finite-model witness (`BookProof/Sirk/ChapterFiniteModelWitness.lean`,
   `BookProof.FiniteModelWitness`).* `FiniteModelCert` packages the exact finite-cutoff
   witness contract (Rayleigh quotient, residual, inertia count bound $`\beta`, and even-sector
   upper bound) and proves soundness (`certified_le_gap`, `gap_pos`). Instantiated on the
   transcribed $`g = 2, N \le 10` matrix data (`qymG2N10Row`), `qymG2N10_level`,
   `qymG2N10_delta`, `qymG2N10_margin`, and `qymG2N10_ordered_gap` certify a finite-model
   gap near $`1.2218` — explicitly scoped to the truncated operator $`H_N`.

```
#check @BookProof.ChapterSirkEndToEnd.sirk_block_error_eq_correction
#check @BookProof.ChapterSirkEndToEnd.sirk_fullSpace_error_le
#check @BookProof.ChapterSirkEndToEnd.sirk_error_le_budget
#check @BookProof.ChapterSirkEndToEnd.schur_coercive_of_free
#check @BookProof.ChapterSirkEndToEnd.sirkTailBudget_le_fock_schur_of_gap
#check @BookProof.ChapterSirkEndToEnd.sirkGraphTail_le_of_schur
#check @BookProof.ChapterSirkEndToEnd.sirkGraphTail_le_of_free
#check @BookProof.ResolventToHeatSemigroup.tendsto_of_tendsto_resolvent
#check @BookProof.ResolventToHeatSemigroup.norm_sub_le_resolvent
#check @BookProof.ResolventToHeatSemigroup.heatSemigroup_tendsto_of_resolvent
#check @BookProof.ChapterMassErrorArithmetic.resolvent_inv_interval
#check @BookProof.ChapterMassErrorArithmetic.mass_lower_bound_pos
#check @BookProof.ChapterMassErrorArithmetic.mass_error_bound
#check @BookProof.ChapterMassErrorArithmetic.positive_margin
#check @BookProof.ChapterMassErrorArithmetic.gapError_uniform
#check @BookProof.ChapterMassErrorArithmetic.mass_pos_of_uniform
#check @BookProof.WitnessCensus.census_lo_le_zero
#check @BookProof.WitnessCensus.no_positive_margin
#check @BookProof.WitnessCensus.diagnostic_not_in_campaign
#check @BookProof.FiniteModelWitness.FiniteModelCert.certified_le_gap
#check @BookProof.FiniteModelWitness.FiniteModelCert.gap_pos
#check @BookProof.FiniteModelWitness.qymG2N10_level
#check @BookProof.FiniteModelWitness.qymG2N10_delta
#check @BookProof.FiniteModelWitness.qymG2N10_margin
#check @BookProof.FiniteModelWitness.qymG2N10_ordered_gap
```

# Honest Boundary and the Unbounded Resolvent Ladder

## What Would Close the One-Particle Limit

:::paragraph
Everything certified above is about the truncated operator. For QYM, the
Friedrichs/Hashimoto results identify the selected operator with the real
one-particle Hamiltonian; `ChapterYangMillsMomContGap.lean` proves the Tier-2
unshifted ground-energy floor $`\lambda_0(h) \ge \mu > 0` above empty
$`\Omega_{\mathrm{out}}`; and `ChapterYangMillsK0MassGap.lean` proves the
qualitative Tier-3 physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`)
excitation mass gap $`\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0`
unconditionally for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`). On the quantitative
certificate side, `ChapterYangMillsResolventBudget.lean` proves the exact
Schur-complement resolvent correction (`compressed_resolvent_schur_correction`,
`full_resolvent_error_le_schur_tail`, `full_resolvent_error_le_schur_coupling`,
`excitationGap_physFibreShift`) and `ChapterYangMillsExcitationGapCert.lean`
verifies finite-core dyadic stopping-rule witnesses (`su2_certified_positive_margin`,
`su3_certified_positive_margin`). The remaining SIRK certification target is
the *quantitative* infinite-space Hermite-tail and boundary-leakage lower bound
(`SM7`/`Y15b`/`YA8(a)-(b)`), distinct from the open Clay/OS 4D continuum wording.
:::

:::paragraph
The optional shifted-square witness gives a spectral reformulation, but the primary
observable is the one-particle energy measured through creation and destruction.
:::

:::paragraph
What the continuum claim needs is that the gap is not destroyed in the limit, and that implication — as opposed to
the convergence itself — can be proved. Say an operator has a *quantitative gap* $`d` at
a point $`\lambda` when no vector is moved by less than $`d\|x\|`: for a bounded
self-adjoint operator that is exactly the statement that $`\lambda` is at distance at
least $`d` from the spectrum. Such a gap degrades by at most the size of a perturbation,
and it therefore survives an operator-norm limit with no loss at all. So a family of
approximants with a *uniform* gap on an interval forces the limit to have no spectrum in
that interval.
:::

:::paragraph
That is the shape of the missing leg, and it makes the remaining question precise: what
is open is not whether a uniform gap passes to the limit — it does — but whether the
truncation family converges in the sense required. Nothing here asserts that it does.
:::

```
#check @BookProof.SpectralGapStability.gapAt_perturb
#check @BookProof.SpectralGapStability.gapAt_of_tendsto
#check @BookProof.SpectralGapStability.notMem_spectrum_of_gapAt
#check @BookProof.SpectralGapStability.spectrum_disjoint_of_uniform_window
```

## The Ladder of the Unbounded Operator Through the Resolvent

:::paragraph
Everything above is about a *bounded* operator, and the Hamiltonians the project cares
about are not bounded. The bridge is the resolvent $`R = (T+1)^{-1}` of a non-negative
self-adjoint relation $`T`: it is bounded, self-adjoint and non-negative, so the whole
min–max apparatus applies to it — but read from the top, since $`\lambda \mapsto
1/(1+\lambda)` reverses the order. The link between the two ladders is pointwise. Writing
a graph pair $`(y, z)` of $`T` as $`y = Rx` with $`x = y + z`, Cauchy–Schwarz for the
non-negative form $`(u,v) \mapsto \operatorname{Re}\langle u, Rv\rangle` at the pair
$`(x, Rx)` gives $`\lVert y\rVert^4 \le (\lVert y\rVert^2 + \operatorname{Re}\langle y,
z\rangle)\operatorname{Re}\langle y, Ry\rangle`: on a unit vector of the domain the
Rayleigh quotient of $`T` is at least $`1/\operatorname{Re}\langle y, Ry\rangle - 1`. It
is the operator form of the convexity of $`\lambda \mapsto 1/(1+\lambda)`, and it uses no
spectral theory at all.
:::

:::paragraph
Taking suprema over a competitor subspace and infima over the competitors of a given
dimension turns the pointwise inequality into the ladder inequality $`1/\nu_k - 1 \le
\Lambda_k(T)`, where $`\nu_k` is the $`k`-th level of $`R` counted from the top. At the
bottom rung the inequality is an equality: a near-maximiser $`x` of the resolvent's
Rayleigh quotient has $`\lVert Rx\rVert \ge \operatorname{Re}\langle x, Rx\rangle`, so the
line through $`Rx` is a competitor whose value tends to $`1/\nu_0 - 1`. The lowest min–max
level of the unbounded $`T` is therefore exactly $`1/\sup\operatorname{spec}(R) - 1`, and a
gap between the two top levels of the resolvent is a gap of $`T`, quantitatively
$`\Lambda_1(T) - \Lambda_0(T) \ge 1/\nu_1 - 1/\nu_0`.
:::

:::paragraph
The reverse inequality for $`k \ge 1` needs spectral projections of $`R`, and the functional
calculus supplies them. Let $`q` be the continuous symbol that vanishes below $`c-\delta` and
is $`1` above $`c`. On the range of $`q(R)` the operator inequality $`(c-\delta)R \le R^2`
holds, and on its kernel the Rayleigh quotient of $`R` is at most $`c` — both by order
preservation of the calculus. Either the range of $`q(R)` holds a $`(k+1)`-dimensional
subspace $`S_0`, and then $`R S_0` is a competitor inside the domain of $`T` whose Rayleigh
supremum is at most $`1/(c-\delta) - 1`; or it does not, and then $`q(R)` kills a unit vector
of every $`(k+1)`-dimensional subspace, so every competitor for the resolvent has infimum at
most $`c`, contradicting $`c < \nu_k`. Hence the comparison of the two ladders is an
*equality at every rung*, $`\Lambda_k(T) = 1/\nu_k - 1`, and the gap of $`T`'s ladder is
exactly $`1/\nu_1 - 1/\nu_0`. The rung must exist and $`\nu_k` must be positive; at $`k=0`
both hold automatically.
:::

:::paragraph
Because the solver diagonalises finite compressions of the resolvent, the same transfer
carries the Galerkin theorem: the ladder from the top is the ladder of $`-R` from the
bottom, so the computed Ritz levels of $`R` converge to $`\nu_k` and are lower bounds for
it, and $`1/(\text{computed level}) - 1` is a rigorous upper bound for the ground level of
the unbounded operator. As in the bounded case the reverse direction is not certified: a
computed gap is not by itself a gap of the exact operator.
:::

```
#check @BookProof.ResolventLadder.normSq_sq_le_rayleigh_graph
#check @BookProof.ResolventLadder.resolvent_ladder_lower
#check @BookProof.ResolventLadder.graphMinmaxLevel_zero_eq
#check @BookProof.ResolventLadder.graphMinmaxLevel_zero_eq_sSup_spectrum
#check @BookProof.ResolventLadder.graphMinmax_gap_lower
#check @BookProof.ResolventLadder.graphMinmax_gap_pos
#check @BookProof.ResolventLadder.galerkin_maxminLevel_tendsto
#check @BookProof.ResolventLadder.graphMinmaxLevel_zero_le_of_computed
#check @BookProof.ResolventLadderEq.graphMinmaxLevel_eq
#check @BookProof.ResolventLadderEq.graphMinmax_gap_eq
```

## Unified Four-Layer Shift-Invert Telescope and Perturbation Bridge (`NS`, `SM`, `QG`)

:::paragraph
`BookProof/Sirk/ChapterUnifiedSirkPerturbation.lean` (audited in
`Work/UnifiedSirkPerturbationAudit.lean`, *13/13* strictly
`[propext, Classical.choice, Quot.sound]`) packages the shared numerical-analytic
error bridge across compressible Lagrangian Navier–Stokes, the direct-Fourier
Standard Model, and continuum Starobinsky Quantum Gravity — without touching or
importing `ChapterScalarSirkIntegration.lean`:
:::

 * *Four-layer Shift-Invert telescope:* `unified_sirk_four_layer_telescope`
   composes (1) outer Fock truncation / single-universe reduction, (2) Shift-Invert
   Cayley/resolvent approximation, (3) Krylov $`m`-step Ritz projection, and
   (4) Padé / reduced matrix-exponential time-step error into
   $`\varepsilon_1 + \varepsilon_2 + \varepsilon_3 + \varepsilon_4`, with
   `unified_sirk_shiftInvert_budget_bridge` linking layers 2–3 to
   `sirk_fullSpace_error_le_shiftInvert`.
 * *Signed Duhamel remainder and KvN bilinear-transpose sign flip:*
   `signed_duhamel_remainder_bound` wraps `duhamel_state_error_bound` against any
   `UnboundedSelfAdjoint` Stone flow. For matrix conjugations,
   `ns_kvn_conjugation_sign_flip` records why a real-symmetric operator
   ($`S^{\mathsf T} = S`) is invariant under bilinear `.T` while a
   skew-symmetric advection generator ($`A^{\mathsf T} = -A`) flips sign:
   $`-(iA)^{\mathsf T} = iA = (iA)^\dagger`.
 * *Inner-to-outer commutator vs. two-particle product control:*
   `dGamma_commutator_eq_dGamma_comm` proves $`[d\Gamma(A), d\Gamma(B)] = d\Gamma([A, B])`
   on the completed bosonic Fock domain, while the explicit $`\mathbb{C}^2`
   counterexample `dGamma_mul_ne_dGamma_comp` shows
   $`d\Gamma(A)\circ d\Gamma(B) \neq d\Gamma(A\circ B)` because of the
   $`A\otimes B + B\otimes A` cross terms.
 * *Bounded-resolvent Dyson remainder and sector instantiations:*
   `dyson_first_order_outer_bound` yields the $`O(g^2 t^2)` remainder for
   $`e^{-it(A + gB)} - (e^{-itA} + G_1(t))` on bounded self-adjoint $`A, B`,
   instantiated directly on the NS, SM, and Starobinsky QG Friedrichs flows and
   resolvents (`{ns,sm,qg}_unified_sirk_telescope`,
   `{ns,sm,qg}_dyson_first_order_bound`). Live Rust `ShiftInvert` dyadic JSON
   export fixtures remain external to Lean.

```
#check @BookProof.UnifiedSirkPerturbation.unified_sirk_four_layer_telescope
#check @BookProof.UnifiedSirkPerturbation.unified_sirk_shiftInvert_budget_bridge
#check @BookProof.UnifiedSirkPerturbation.signed_duhamel_remainder_bound
#check @BookProof.UnifiedSirkPerturbation.ns_kvn_conjugation_sign_flip
#check @BookProof.UnifiedSirkPerturbation.dGamma_commutator_eq_dGamma_comm
#check @BookProof.UnifiedSirkPerturbation.dGamma_mul_ne_dGamma_comp
#check @BookProof.UnifiedSirkPerturbation.dyson_first_order_outer_bound
#check @BookProof.UnifiedSirkPerturbation.ns_unified_sirk_telescope
#check @BookProof.UnifiedSirkPerturbation.sm_unified_sirk_telescope
#check @BookProof.UnifiedSirkPerturbation.qg_unified_sirk_telescope
#check @BookProof.UnifiedSirkPerturbation.ns_dyson_first_order_bound
#check @BookProof.UnifiedSirkPerturbation.sm_dyson_first_order_bound
#check @BookProof.UnifiedSirkPerturbation.qg_dyson_first_order_bound
```

## What Is Certified, and What Remains Open

:::paragraph
For QYM, the selected Hashimoto operator is identified in the formal
development with the real Friedrichs Hamiltonian, the Tier-2 unshifted ground-energy
floor is proved in `ChapterYangMillsMomContGap.lean`, and the Tier-3 qualitative
physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap is proved
unconditionally for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`) in
`ChapterYangMillsK0MassGap.lean`. The remaining numerical-certificate target is
narrower: discharge the infinite-space Hermite-tail coercivity and boundary-leakage
bounds (`SM7`/`Y15b`/`YA8(a)-(b)`) to upgrade the finite-core dyadic witnesses
(`ChapterYangMillsExcitationGapCert.lean`) into a quantitative lower bound on
$`M_{\mathrm{phys}}(g)`. Finite-truncation certificates, finite-model witnesses,
and generic SIRK error bands must not be described as a completed quantitative
infinite-space bound or as the formally distinct Clay/OS 4D continuum mass-gap statement.
:::

:::paragraph
Crouzeix's inequality and the $`e^{-hm}` deformation estimate remain named
hypotheses with citations, not theorems of this development. What is fixed per
system is the region on which the deformation is measured, not a numerical value
for it. Strong resolvent convergence is the hypothesis of the Trotter–Kato
statement, supplied per system by the selection theorems, not proved there.
Finite precision is no longer outside the statements, but the certified claims
are about the *truncated* operator: the gap theorem is a theorem about the
finite compression the solver diagonalises, and the numbers of a particular run
enter as data, with the theorem conditional on the enclosures the certificate
asserts. The passage to the continuum — a gap-preserving norm-resolvent
convergence of the truncation family — is not proved here and is assumed
nowhere.
:::
