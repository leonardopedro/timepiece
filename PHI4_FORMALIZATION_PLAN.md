# Real scalar λφ⁴ in nested Fock space — Lean 4 formalization plan

The implemented model `momContModel` acts on a wavefunction of a field amplitude
and three continuous angular momenta on $L^2(\mathbb R^3_k \times \mathbb R_\varphi)$.
In [`book.tex`](book.tex) (§"Free field parametrization in Statistical Field Theory",
lines 3716–3755, 3880–4008, and §"Quadratic Ordering", lines 4031–4059), position/momentum
$k \in \mathbb{R}^3$ and field $\varphi \in \mathbb{R}$ are **decoupled** coordinates of
the inner Hilbert space (coupled only via the diagonal quadratic gradient multiplier
$\tfrac12|k|^2\varphi^2$), and because $\tfrac{\lambda}{4}(\varphi^2 - v^2)^2$ contains no
field derivatives, **no quartic convolution, no jet constraints, and no outer quartic
couplings are needed** — `momContModel p` and $H = d\Gamma(h_{\mathrm{cont}})$ ARE the
full 3+1D continuous $\lambda\varphi^4$ theory of `book.tex`, whose existence and uniqueness
are already proved in Lean 4! Specifically: self-adjoint dynamics (`inner_esa`, `outer_esa`),
Hermite-window convergence (`window_solve_convergence`), general-$(\lambda,v)$
inner and outer sector gaps, $L^2$ $\mathbb Z_2 \times \mathbb Z_2$ parity
unitaries and outer $\Gamma(P)$ Stone-flow commutation, unique outer vacuum
ground state, orthogonal energy-zero spectral split, Borel projection-valued
measures `outerPvm` and `innerPvm` (with gap vanishing, `innerBorelCalculus_indep_at_one`,
`(outerPvm p).p {0} = vacuumProj`, Stone-flow/resolvent `borelCalculus` identifications, and
unbounded Borel calculus + unitary PVM commutation), outer antilinear time reversal
`outerConj = Γ(conjL2)` and PVM parity commutation, inner time-reversal symmetry and complete
general finite-rank Duhamel / signed return-amplitude / orthogonality-defect /
restart bounds (`ChapterScalarAmplitudeDefect`), general-$(\lambda,v)$ `clDom` combined momentum+wall
floor (`momCont_closure_dispersion_wall_floor`, `dispersion_wall_floor_of_ball_mass`) and
general-$(\lambda,v)$ odd-parity floor (`contGapOdd`, `momCont_closure_floor_odd`) alongside unit
$39/64$ (`unitMomCont_closure_floor_odd`) + seeded Ritz brackets, unconditional $C = 1$,
complex-shift Crouzeix, restart, finite-window defect (`phi4_window_flow_error_bound`),
and leaky SIRK bounds plus `momCont_outerStoneFlow_eq_gammaBosonic`,
$n$-particle return-amplitude factorization, and exact rational LDLᵀ + U-SIRK (`ChapterScalarSirkIntegration`,
`ChapterScalarMomRankTwo`), Banach-algebra Neumann inverse stability and IEEE-754 dyadic
CRT / `CertInterval.evalHorner` Duhamel return bounds (`ChapterScalarCrtCertificate`), derived continuous dispersion and leakage
floors, unconditional Friedrichs-extension and Stone-flow conservation
(`(dΓ(h))_F = clExt (dΓ(h_F))`, `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on both
`FockH` and `hbosonicFock` without boundedness or one-particle ESA in
[`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean)),
and unit-parameter rank-two return bounds are formalized in [`BookProof/Phi4/`](BookProof/Phi4/),
registered in [`BookProof.lean`](BookProof.lean), audited in [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean),
and synced across the Verso book ([`Book/Lambda4Scalar.lean`](Book/Lambda4Scalar.lean),
[`Book/ProofPlans.lean`](Book/ProofPlans.lean), [`Book/SirkReliability.lean`](Book/SirkReliability.lean),
[`Book/EuclideanMomentHierarchy.lean`](Book/EuclideanMomentHierarchy.lean)) using only
the three standard Lean axioms (`sorry`-free). The classical deterministic-field Fourier
convolution and multi-packet exchange modules (`ChapterScalarFourierIntegral`,
`ChapterScalarPacketFamily`, `ChapterScalarExchangeChain`) serve strictly as contrast/diagnostic
benchmarks. [Master cross-repo work order](PHI4_IMPROVEMENT_PLAN.md) ·
[Analytical plan](../unfer/docs/PHI4_ANALYTIC_PLAN.md) ·
[Numerical plan](../unfer/docs/PHI4_NUMERICAL_PLAN.md)

## Model and energy convention

Use one real field in three spatial dimensions with continuous time, in units ℏ = c = 1.
The field takes values on the whole real line. For λ > 0 and v > 0 choose
U(s) = λ(s² − v²)²/4. The two classical minima are ±v, and U″(±v) = 2λv².
This is a scalar theory with a global reflection symmetry. There are no gauge,
ghost or matter coordinates. The double-well curvature gives a classical frequency
scale. A quantum mass requires a specified correlation function or spectral channel.
The constant λv⁴/4 in the potential density fixes the energy convention.
[Square completion in the SM](BookProof/Sm/ChapterSmHamiltonian.lean)

The fibre benchmark is `momContModel`. Its field and momentum product Hermites
span functions of continuous variables. A Hermite window restricts occupations,
and Krylov rank counts shifted-solve vectors within that window. The older
`jetModel` treats the three derivative coordinates as independent static variables.
Its variance and return estimates refer to that comparison alone.

The nested Hamiltonian is

$$
H=d\Gamma(h)=\sum_{i,j}\langle e_i,h e_j\rangle\,C^\dagger(e_i)A(e_j).
$$

Here i and j label one-particle basis functions. On n outer particles this is a sum of n copies
of h. An inner scalar shift cI therefore contributes c times outer particle number. The Mehler reference Gaussian
represents the inner occupation vacuum. Its image under one outer creation is a
state on which the full h acts. Empty outer space has energy zero.

## Periodic site comparison only

Take a nonempty periodic cubic grid Λ with spacing a > 0, M sites and volume Ma³.
The spatial directions are indexed by r = 1,2,3. Define canonical site coordinates
$Q_x=a^{3/2}\phi_x$ and $P_x=a^{3/2}\pi_x$, so [Qₓ,Pᵧ] = iδₓᵧ. On L²(ℝᴹ,dQ) use

$$
h=\frac12\sum_x P_x^2
  +\frac{1}{2a^2}\sum_{x,r}(Q_{x+\hat r}-Q_x)^2
  +\frac{\lambda}{4a^3}\sum_x(Q_x^2-a^3v^2)^2 .
$$

The site rule defines the gradient, and counts each positive-direction link once
per site and direction. A one-site direction has zero difference. With M = 1 and
a = 1 this recovers the double-well oscillator. This finite-difference operator acts
inside one outer excitation.
The one- and two-site return intervals below apply to this comparison. Identifying
its link variables with continuous derivative coordinates would require an explicit
map intertwining the measures and operators.

## Executed in Lean on 2026-11-20..25 (`P4`–`P10`)

All identifiers below are in `BookProof.Phi4`. The two frozen comparison
realizations are `jetModel` and `siteModel` (`periodicNext` supplies periodic
cubic neighbors).

- **Inner domain and dynamics.** `Model.innerHam_pgLp` acts on each polynomial times
  the Mehler Gaussian. `coordinate_ladders`, `momentum_ladders` and
  `coordinate_momentum_commutator` give the same-coordinate canonical pair and the
  cross-coordinate commutator. `Model.inner_esa`, `Model.closure_nonneg` and
  `Model.inner_flow` give essential self-adjointness, positivity on the graph closure
  and a Stone group extending that core action.
  [Operator and closure](BookProof/Phi4/ChapterScalarMehler.lean)
- **Shifted solves.** `Model.mehler_sirk` supplies complex-shift resolvents bounded by
  the reciprocal of the absolute imaginary part and the multishift Krylov denominator
  identity. `Model.window_solve_convergence` constructs the finite Hamiltonians on
  the degree-ordered product Hermites and proves strong convergence of the inverses
  at every nonzero imaginary shift and locally uniform convergence of the unitary
  groups. Window size is the occupation cutoff; Krylov rank inside a fixed window is
  a separate parameter.
  [Complex shifts](BookProof/Phi4/ChapterScalarMehler.lean) ·
  [Finite Hamiltonian solves](BookProof/Phi4/ChapterScalarWindows.lean)
- **Outer Hamiltonian.** `Model.outerHam` is the direct sum of the sector derivations
  restricted to the symmetric parts of the completed tensor powers. `Model.outer_esa`
  reuses the general bosonic lift; `Model.outer_closure_nonneg` and
  `Model.vacuum_ground` establish outer nonnegativity and existence of a zero-energy
  vacuum ground state.
  [Outer domain and dynamics](BookProof/Phi4/ChapterScalarOuter.lean) ·
  [Outer energy and vacuum](BookProof/Phi4/ChapterScalarEnergy.lean)
- **Frozen 1-site, 2-site, and jet comparison certificates.** `unitCell_vacuum_column`
  (mean `5/8`, variance `97/32`, return interval `[0.999696875, 1]` at `t = 1/100`),
  `BookProof.Phi4.twoSite` (`twoSite_innerHam`, `twoSite_column_00`/`20`/`02`,
  rank-2 interval `[159663/160000, 39991/40000]` at `t = 1/100`), and `unitJet`
  (`jet_forms`, `unitJet_vacuum_column`) remain frozen comparison controls.
  [One-site SIRK](BookProof/Phi4/ChapterScalarSirk.lean) ·
  [Two-site rotation](BookProof/Phi4/ChapterScalarTwoSite.lean) ·
  [Rank-two certificates](BookProof/Phi4/ChapterScalarRankTwo.lean) ·
  [Static jet](BookProof/Phi4/ChapterScalarJet.lean)
- **Continuous-momentum `momContModel` baseline (`P4`–`P10`):**
  [`ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean) (`momContModel`,
  mean `17/8`, variance `553/32`, `unitMomCont_return_probability`),
  [`ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean) &
  [`ChapterScalarMomOrbit.lean`](BookProof/Phi4/ChapterScalarMomOrbit.lean) (11-mode `S₃`
  certificate, shifts `(10, 5)`, outside-window squared norm `9/2`, rational transport to
  `ℂ`, and two-sided return interval `[319447/320000, 39999/40000]` at `t = 1/100`),
  and [`ChapterScalarSectorOps.lean`](BookProof/Phi4/ChapterScalarSectorOps.lean)
  (`outerHam_add_const`: `dΓ(h+cI) = dΓ(h) + c·N_out`, `outerHam_oneParticle_eq`).

## Executed in Lean on 2026-11-28..2026-12-03 (`Q1`–`Q3`, `Q5`, Spectral, Parity & Exchange Wave)

- **General-parameter gap, bosonic sector lift, and `L²` parities (`Q1`–`Q2`):**
  [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean) proves
  `wall_completion`, `momCont_inner_gap` (`contGap p = (7/32) * contAlpha p > 0`,
  `7/64` at `λ = v = 1`), `momCont_closure_floor`, `shifted_well_comparison_false`,
  `Model.sector_gap` (using [`ChapterTensorLowerBound.lean`](BookProof/Toolbox/ChapterTensorLowerBound.lean)),
  `momCont_outer_gap`, `momCont_outer_gap_sub`, and core parity commutation.
  [`ChapterScalarParityL2.lean`](BookProof/Phi4/ChapterScalarParityL2.lean) upgrades both
  `ℤ₂` symmetries to `L²(ℝ⁴)` unitaries `fieldParityL2` and `spatialParityL2` commuting
  with `clExt innerHam`.
- **Unique outer vacuum, orthogonal split, scalar Borel spectral measure, and resolvent integral:**
  [`ChapterScalarZeroVacuum.lean`](BookProof/Phi4/ChapterScalarZeroVacuum.lean) (`momCont_vacuum_unique_ground`,
  `momCont_clExt_eq_zero_iff`), [`ChapterScalarSpectral.lean`](BookProof/Phi4/ChapterScalarSpectral.lean)
  (`(vacuumLine)ᗮ = zeroVacuumSubspace 4`, rank-1 orthogonal `vacuumProj`),
  [`ChapterScalarInnerSpectral.lean`](BookProof/Phi4/ChapterScalarInnerSpectral.lean) (`momCont_inner_norm_gap`),
  [`ChapterScalarSpectralMeasure.lean`](BookProof/Phi4/ChapterScalarSpectralMeasure.lean) (`outerSpectralMeasure`),
  and [`ChapterScalarResolventIntegral.lean`](BookProof/Phi4/ChapterScalarResolventIntegral.lean)
  (`outerCayley_spectralMeasure_singleton_one_eq_zero`, `outerSpectralMeasure_integral_resolvent_res`).
- **Continuous Fourier, polarization, and unassumed dispersion/leakage floors (`Q3`, `Q5`):**
  [`ChapterScalarFourierIntegral.lean`](BookProof/Phi4/ChapterScalarFourierIntegral.lean)
  (`fourier_grad_energy_eq`, `localizedWall_energy`, `localizedWall_polarization`,
  `dispersion_floor_composed_of_support`, `momentum_floor_of_fourier_support`,
  `grad_floor_of_support`, `multiplier_floor_of_ball_mass`,
  `dispersion_floor_composed_of_support_leakage` at `k₀√(1−δ)/2`).
- **Continuous Schwartz packet family & exchange-term unboundedness-below:**
  [`ChapterScalarPacketForm.lean`](BookProof/Phi4/ChapterScalarPacketForm.lean),
  [`ChapterScalarPacketFamily.lean`](BookProof/Phi4/ChapterScalarPacketFamily.lean)
  (`packetFamily_friedrichs_extension_of_real`),
  [`ChapterScalarExchangeNegativity.lean`](BookProof/Phi4/ChapterScalarExchangeNegativity.lean),
  and [`ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean)
  (`packetExchangeFam_two_unbounded_below`: `−2 chainCoef m ≤ −2 m² → −∞` on
  `|2m, 2m⟩ − |2m − 2, 2m + 2⟩`).

## Executed in Lean on 2026-12-05..2026-12-16 (`R1`–`R4`, `S1`–`S4` Cores, `S7` & `Book/` Sync)

- **Borel PVM upgrade (`S2` core DONE):** [`ChapterPvmMeasure.lean`](BookProof/InducedSystems/ChapterPvmMeasure.lean)
  adds `Pvm.map` and `Pvm.pvmMeasure_map`. [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean)
  applies [`ChapterSpectralPvmGeneral.lean`](BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean) and
  [`ChapterBorelFunctionalCalculus.lean`](BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean)
  to construct **`outerPvm p`** and **`innerPvm p`**, together with inner Cayley independence
  (`innerCayley_sub_one_injective`, `innerCayley_spectralMeasure_singleton_one_eq_zero`,
  `innerBorelCalculus_indep_at_one`, `not_mem_spectrum_cayley_of_coercive`), spectral-gap vanishing
  (`innerPvm_Iio_contGap_eq_zero`, `outerPvm_Iio_zero_eq_zero`, `outerPvm_Ioo_zero_contGap_eq_zero`),
  and the exact zero-energy eigenprojection **`outerPvm_singleton_zero_eq_vacuumProj`** (`(outerPvm p).p {0} = vacuumProj`).
  *(Addressed in `U1` below: `borelCalculus_exp_eq_stoneU` identifies Borel calculus with the Stone flows, and `unboundedBorelApply` supplies unbounded Borel calculus.)*
- **Time reversal & complete general finite-rank Duhamel bounds (`S1` DONE):** [`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean)
  is registered in `BookProof.lean` and audited in `Work/Phi4Audit.lean`: `conjL2`, `innerHam_time_reversal`,
  `innerHam_time_reversal_seed`, plus `duhamel_inner_eq`, `duhamel_inner_eq_all`, `duhamel_state_error_bound`,
  `duhamel_signed_amplitude_bound`, `duhamel_signed_amplitude_bound_near`, `return_prob_error_of_amplitude_error`, `norm_sq_sub_of_orthogonality_defect`,
  and `restarted_duhamel_state_error_bound`.
- **SIRK wiring (`S3` core DONE) & CRT certificate (`S7` Lean half DONE):** [`ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean)
  proves `window_flow_tendsto` / `window_flow_tendsto_of_strongResAt`, `phi4_sirk_crouzeix_domain` (`_complex`),
  unconditional $C = 1$ self-adjoint & leaky truncated-basis SIRK bounds (`phi4_sirk_error_bound_selfAdjoint`,
  `phi4_sirk_error_bound_leaky`), outer bosonic Stone-flow specialization (`momContPosSymOp`,
  `momCont_innerStoneFlow_eq_friedrichs`, `momCont_outerStoneFlow_eq_gammaBosonic` via
  `gammaBosonic_stoneU_eq_friedrichs_stoneU`), $n$-particle tensor-power return-amplitude factorization & error
  (`momCont_outer_purePow_return_amplitude`, `momCont_outer_return_prob_error`), and inner/outer parity
  Stone-flow commutation (`fieldParityL2_comm_innerStoneFlow`, `spatialParityL2_comm_innerStoneFlow`,
  `outerFieldParity_comm_outerStoneFlow`, `outerSpatialParity_comm_outerStoneFlow`).
  [`ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean) proves
  `neumann_inv_perturbation`, exact dyadic CRT recovery (`dyadic_crt_exact_recovery`,
  `dyadic_crt_matrix_exact_recovery`), and CRT–Duhamel return bounds (`phi4_crt_duhamel_return_bound`,
  `phi4_dyadic_crt_duhamel_return_bound`, `dyadic_den_dvd_pow_two`, `crtSystem_3_5_7_11`,
  `phi4_ieee_dyadic_crt_duhamel_return_bound`, `phi4_rank2_dyadic_crt_return_certificate`,
  `phi4_horner_certInterval_duhamel_return_bound`, `phi4_taylor_duhamel_return_bound_near`, and
  the near-real abstract enclosure `live_cell_return_interval_near_approx`).
- **Closed `U1`–`U4b` Extensions (`2026-12-17` DONE, audited in [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean)):**
  - `U1` (`ChapterScalarSpectralPvm`): `borelCalculus_exp_eq_stoneU`, `innerBorelCalculus_exp_eq_innerStoneFlow`, `outerBorelCalculus_exp_eq_outerStoneFlow`, `innerBorelCalculus_res_neg_one_eq`, `outerBorelCalculus_res_neg_one_eq`, `unboundedBorelDom`, `unboundedBorelApply`, `unboundedBorelApply_id`, `innerUnboundedBorel`, `outerUnboundedBorel`, `pvm_comm_of_comm_unitary`.
  - `U2a`–`U2c` (`ChapterScalarOddGap`, `ChapterScalarMomentumGap`, `ChapterScalarFourierIntegral`, `ChapterScalarSirkIntegration`): `harmonic_lower_bound_odd`, `contGapOdd`, `contGapOdd_pos`, `momCont_inner_gap_odd`, `momCont_closure_floor_odd`; `momCont_closure_dispersion_wall_floor`, `momCont_closure_dispersion_wall_single_well`, `coreGrad_inner_eq_sum_momContGrad_norm_sq`, `dispersion_wall_floor_of_ball_mass`, `dispersion_wall_single_well_of_ball_mass`; `unitary_comm_cayley_of_comm_stoneU`, `fieldParityL2_comm_innerPvm`, `spatialParityL2_comm_innerPvm`, `outerFieldParity_comm_outerPvm`, `outerSpatialParity_comm_outerPvm`, `outerConj`, `outerConj_involutive`, `norm_outerConj`, `inner_outerConj`, `outerConj_outerStoneFlow`.
  - `U3` (`ChapterScalarSirkIntegration`, `ChapterScalarMomRankTwo`): `phi4_sirk_numericalBall_error_bound`, `phi4_sirk_numericalRange_decay_bound`, `phi4_sirk_budget_nonGrowth`, `phi4_sirk_shifts_positive`, `phi4_sirk_restart_accumulation`, `phi4_window_singleTime_shiftInvert_tendsto`, `phi4_window_flow_error_bound`, `phi4_window_return_prob_error_bound`, `phi4_window_zero_leakage_of_mem_window`, and exact rational `MomRankTwo.{hWinSymQ_lowerBounded, res5RealQ_isRatShiftInvert, res5RealQ_opBound, phi4_rank2_uSirk_error_bound}`.
- **Unconditional Friedrichs & Stone-flow conservation (`ChapterSecondQuantizationFriedrichs.lean`, `2026-12-16` DONE):**
  [`BookProof/ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean)
  (registered in `BookProof.lean`, `sorry`-free, `[propext, Classical.choice, Quot.sound]` only, audited in `Work/Phi4Audit.lean`)
  removes both boundedness and one-particle essential self-adjointness hypotheses: for any densely
  defined positive symmetric `P : PosSymOp Hs.carrier`, it proves `(dΓ(h))_F = clExt (dΓ(h_F))` and
  `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on both `FockH Hs` and `hbosonicFock Hs`.
- **Combined floor, odd-`φ` `39/64` closure floor & seeded Ritz bracket (`R4` + `S4` + `U2` DONE):**
  [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean) proves
  `dispersion_wall_combined_floor`, `combined_floor_mono`, `dispersion_wall_single_well`,
  `momCont_closure_dispersion_wall_floor`, and `momCont_closure_dispersion_wall_single_well`.
  [`ChapterScalarOddGap.lean`](BookProof/Phi4/ChapterScalarOddGap.lean) proves `harmonic_lower_bound_odd_half`,
  unit `unitMomCont_inner_gap_odd` (`39/64`), `unitMomCont_closure_floor_odd`, general-$(\lambda, v)$
  `contGapOdd` / `momCont_closure_floor_odd`, `unitMomCont_oddSeed_expectation` (`59/8`), and
  `phi4_seeded_ritz_error` / `_odd` / `_vacuum`.
- **Verso Manual Sync (`Book/`, `2026-12-16..17` DONE):** [`Book/Lambda4Scalar.lean`](Book/Lambda4Scalar.lean),
  [`Book/SecondQuantizationEsa.lean`](Book/SecondQuantizationEsa.lean), [`Book/FreeField.lean`](Book/FreeField.lean),
  [`Book/ProofPlans.lean`](Book/ProofPlans.lean), [`Book/SirkReliability.lean`](Book/SirkReliability.lean),
  [`Book/EuclideanMomentHierarchy.lean`](Book/EuclideanMomentHierarchy.lean), and [`Book/Glossary.lean`](Book/Glossary.lean).

## Closed Lean 4 Work Order (`V1`–`V4` DONE in [`PHI4_IMPROVEMENT_PLAN.md`](PHI4_IMPROVEMENT_PLAN.md))

Existence and uniqueness of `momContModel p` and $H = d\Gamma(h_{\mathrm{cont}})$ inside
[`book.tex`](book.tex)'s formalism are complete (`E1`–`E3` DONE), and the four tasks below are
**DONE** (`V1`–`V4`): they close **a-priori** SIRK decay rates, the cutoff rate,
**end-to-end live-run certificate checking**, and the strict `cadabra2-cli` replay. All builds used
explicit targets (never bare `lake build`), with lines `≤ 100` chars, zero `sorry`,
`-- reason:` under any `set_option maxHeartbeats`, and `#audit_axioms` in
[`Work/Phi4Audit.lean`](Work/Phi4Audit.lean). The original task statements are kept below as a
record:

1. **`V1` — A-priori Krylov rank-decay (`ChapterScalarSirkIntegration.lean`, DONE):**
   Reuses [`ChapterSirkSpectralGeometry.lean`](BookProof/Sirk/ChapterSirkSpectralGeometry.lean)
   (`crouzeix_domain_shiftInvert`, `crouzeix_domain_shiftInvertC`),
   [`ChapterSirkCrouzeixNumericalRange.lean`](BookProof/Sirk/ChapterSirkCrouzeixNumericalRange.lean)
   (`numBallLE_compress`), and [`ChapterSirkEndToEnd.lean`](BookProof/Sirk/ChapterSirkEndToEnd.lean)
   (`geomMarker_error_le`, `geomMarker_rate`) to prove `phi4_shiftInvert_numBall`,
   `phi4_sirk_apriori_realShift_decay` (for $e^{-th}$ with $C = 1$ using `contGap p`),
   `phi4_flowSymbol`, `phi4_flowSymbol_taylor_bound`, and
   `phi4_sirk_apriori_complexShift_decay` (deriving `‖a n‖ ≤ D / R ^ n` on a shift disc `R < ‖c‖`
   excluding `0` rather than assuming `ha` as a hypothesis).
2. **`V2` — Vector-specific Hermite-cutoff rate `ε_win(C, t, ψ)` (`ChapterScalarWindows.lean` + `ChapterScalarSirkIntegration.lean`, DONE):**
   Applies [`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean)'s
   `duhamel_state_error_bound` to the compressed window flow `w_C` (`phi4_window_duhamel_vector_tail`),
   proves degree-`+4` shell sparsity of `(I - P_C) H P_C` on `C - 3 ≤ deg ≤ C` in
   `ChapterScalarWindows.lean` (`totalDegree_innerHam_poly_le`, `polyWindow`, `polyWindow_finiteDimensional`,
   `polyWindow_eq_galerkinSpan`, `norm_sq_sub_projOp_polyWindow_le`, `phi4_window_boundary_band_bound`,
   `phi4_window_polyWindow_truncDefect_eq_zero`), and proves `phi4PolyHam_ladderOrd`,
   `hn_phi4PolyHam_le`, `phi4_window_residual_le_of_hn_moment`,
   `phi4_window_cutoff_rate_of_hn_moment_integral` / `_bound`, and
   `phi4_window_return_prob_error_of_hn_moment_integral` / `_bound` (conditional on a uniform
   weighted Hermite moment bound on `w_C(s)`).
3. **`V3` — Taylor-remainder composition & live Rust dyadic certificate check (`ChapterScalarCrtCertificate.lean` + [`ChapterScalarLiveCert.lean`](BookProof/Phi4/ChapterScalarLiveCert.lean), DONE):**
   Proves `norm_apply_exp_sub_taylor_le` and `phi4_taylor_duhamel_return_bound` linking exact
   $V e^{sG} c$ to degree-$d$ Taylor polynomials plus remainder alongside
   `phi4_horner_certInterval_duhamel_return_bound` and `phi4_ieee_dyadic_crt_duhamel_return_bound`.
   [`ChapterScalarLiveCert.lean`](BookProof/Phi4/ChapterScalarLiveCert.lean) (registered in
   `BookProof.lean` & `Work/Phi4Audit.lean`) defines `crtSystem_47` (`modulus = 307444891294245705`)
   and kernel-checks the exported `C = 2, m = 2` (`K=56`) and `C = 8, m = 4` (`K=55`) Rust dyadic
   scalars (`live_c2m2_return_certificate`, `live_c8m4_return_certificate`, plus `LiveCert.*` aliases).

## Next Lean 4 Work Order (`W1`–`W4`, Planned 2026-12-18)

1. **`W1` — Half-plane unbounded complex-shift SIRK rate (`ChapterScalarSirkIntegration.lean`):**
   **Partial DONE (`2026-12-18`, audited):** `phi4_flowSymbol_leftHalfPlane_taylor_bound` and
   `phi4_sirk_apriori_leftHalfPlane_decay` remove the `exp(t/(‖c‖-R))` blow-up on discs inside
   `Re z < 0`, giving majorant `exp(-tγ)/R^n`.  The unbounded tail approaching `z = 0` remains
   outside a single disc because `phi4_flowSymbol` has an essential singularity at `z = 0`;
   it is not covered uniformly by a finite-shift polynomial envelope.     **Negative boundary
   DONE (`2026-12-23`, audited):** `phi4_flowSymbol_eq_exp`,
   `phi4_flowSymbol_unbounded_near_zero`, and `phi4_flowSymbol_no_holomorphic_extension`
   prove that the symbol is unbounded near `0` and has no holomorphic extension through `0`.
   **Positive spectral-tail boundary DONE (`2026-12-23`, audited):** `phi4_spectralPoint`,
   `phi4_flowSymbol_spectralPoint`, `phi4_flowSymbol_spectral_tail_norm`,
   `phi4_flowSymbol_spectral_tail_le`, and `phi4_flowSymbol_spectral_tail_small` give norm
   `exp(-t (E + γ))` on the spectral arc `z(E) = (i γ - E)⁻¹`, uniform tail bound
   `exp(-t γ)`, and vanishing as `E → ∞`.
   **Vector-dependent spectral-tail integral DONE (`2026-12-23`, audited):**
   `phi4_spectral_tail_integral_le` bounds the inner-PVM spectrum tail integral of the squared
   arc symbol by `η² ‖x‖²` above the tail cutoff.
   **Compact-window left-half-plane disc DONE (`2026-12-23`, audited):**
   `phi4_spectralPoint_window_disc` puts every spectral-arc point over a compact energy window
   `[μ, M]` (`0 < μ ≤ M`) in one disc `ball (-A) R` with `0 < R < A` inside `Re z < 0`
   (`A = (M² + γ² + 1)/μ³`, `R = A - 1/(2Aμ²)`), and
   `phi4_spectralPoint_window_taylor_bound` supplies the left-half-plane coefficient bound
   `exp(-tγ)/R^n` at its center; `phi4_spectralPoint_re`, `phi4_spectralPoint_norm_sq`, and
   `phi4_spectralPoint_re_neg` record the arc point formulas.  **Compact-window Taylor
   remainder DONE (`2026-12-23`, audited):** `analytic_taylor_remainder_le` gives the general
   remainder bound `M (r/R)^N/(1-r/R)` from a coefficient majorant on `ball c R`;
   `phi4_spectralPoint_window_inner_radius` gives the uniform inner radius
   `R0 = A - 1/(2Aμ²) - 1/(16A³μ⁴) < R` covering `[μ, M]`; and
   `phi4_spectralPoint_window_taylor_remainder` bounds the `N`-term Taylor remainder of
   `phi4_flowSymbol` on the window by `exp(-tγ)(R0/R)^N/(1-R0/R)`.
   **Operator-level spectral flow-error split DONE (`2026-12-23`, audited):**
   `phi4_spectral_flow_error_split` combines the compact-window remainder with
   `phi4_spectral_tail_integral_le` on the full inner spectral measure `Set.Ici (contGap p)`,
   bounding the integrated squared error between `phi4_flowSymbol` at the spectral point and
   its `N`-term Taylor polynomial by `(δ² + 2η² + 2P²) ‖x‖²`, with explicit window remainder
   `δ` and tail polynomial bound `P = exp(-tγ) ∑_{n<N} ((A + 1/M)/R)^n`.
   **Tail-truncated spectral approximation DONE (`2026-12-23`, audited):**
   `phi4_spectral_flow_error_truncated` sets the approximating polynomial to zero on the
   tail, removing the growing `P` term and bounding the integrated squared error by
   `(δ² + η²) ‖x‖²` with `δ = exp(-tγ)(R0/R)^N/(1-R0/R)`; `phi4_spectral_flow_error_rate`
   then shows that for every `ε > 0` some `M > contGap p` and `N` give error at most
   `ε ‖x‖`.
   **Operator-level spectral rate DONE (`2026-12-24`, audited):** `phi4_innerEnergyCLM`
   defines the bounded Borel calculus on energy symbols and `phi4_norm_sq_innerEnergyCLM`
   proves its spectral multiplier norm identity; `phi4_targetSymbol` and `phi4_taylorSymbol`
   with their measurability and bound lemmas feed into `phi4_spectral_operator_rate`, which
   gives a vector bound `‖F_t x - P_{M,N} x‖ ≤ ε ‖x‖` for suitable `M > contGap p` and `N`.
   **Hashimoto shift-invert identification DONE (`2026-12-24`, audited):**
   `phi4_resolventSymbol_innerEnergyCLM` identifies the energy symbol `E ↦ (E - iγ)⁻¹`
   with `resCLM γ`, and `phi4_spectralPoint_innerEnergyCLM` identifies `E ↦ (iγ - E)⁻¹`
   with `-resCLM γ`; the truncated Taylor polynomial is therefore a polynomial in the
   Hashimoto shift-invert.
2. **`W2` — A-priori uniform Hermite moment bound on `w_C` (`ChapterScalarWindows.lean` + `ChapterScalarSirkIntegration.lean`, DONE `2026-12-18`):**
   `hn_polyWindow_le` proves `hn m v ≤ (C+1)^m ‖v‖²` for `v ∈ polyWindow d C`; combined with
   `flow_truncGen_mem` and `norm_flow_apply`, `phi4_window_hn_moment_bound` gives the uniform
   (in `s`) bound with `M² = (C+1)^(2k + phi4LadderOrder p) ‖x‖²`, and
   `phi4_window_return_prob_error_unconditional` discharges the hypothesis. (Audited in
   `Work/Phi4Audit.lean`.)
3. **`W3` — Matrix-to-charge Lean checker (`ChapterScalarLiveCert.lean` + `ChapterScalarLiveMatrix.lean`):**
   Discharge `hre_eq`, `him_eq`, `hrem`, and `hcharge` directly from exported `ℚ[i]` dyadic
   `(V, HV, G, c)` matrices and analytical Taylor integrals inside Lean for `C ≥ 8, m ≥ 4`.
   **Partial DONE (`2026-12-18`, audited in `Work/Phi4Audit.lean`):** `ChapterScalarLiveMatrix.lean`
   transcribes the exported `(V, HV, G, c)` matrices for both cells into exact `ℚ[i]`, defines
   the finite matrix Taylor amplitude `taylorAmp`, and proves `c2_taylor_amp_export_bound`
   (degree 6, `≤ 1/10^10`) and `c8_taylor_amp_export_bound` (degree 8, `≤ 1/10^6`) against
   the exported dyadic amplitudes. It also proves `c2_matrix_data_bounds` and
   `c8_matrix_data_bounds`, bounding the orthonormality defect `‖V†V - 1‖_F²` and the Frobenius
   norms of `G`, `c`, and `HV`. It further proves the matrix operator-norm bounds
   `c2G_linfty_le` (`≤ 20`) and `c8G_linfty_le` (`≤ 30`), the general matrix Taylor-remainder
   bound `matrix_taylor_amp_remainder_bound`, and the concrete exponential-to-Taylor amplitude
   bounds `c2_matrix_taylor_amp_remainder_bound` (`≤ 1/10^7`) and
   `c8_matrix_taylor_amp_remainder_bound` (`≤ 3/1000`) for the complexified finite matrices.
   It also proves `c2_matrix_exp_amp_export_bound` (`≤ 501/5·10^9`) and
   `c8_matrix_exp_amp_export_bound` (`≤ 1501/5·10^5`), and shows both finite-matrix
   exponential amplitudes lie strictly within the exported Duhamel bounds `c2_duh` and
   `c8_duh` (`c2_matrix_exp_amp_export_lt_duh`, `c8_matrix_exp_amp_export_lt_duh`).
   It also weakens the remainder hypothesis in `phi4_taylor_duhamel_return_bound` and the live
   certificate theorems to the endpoint bound `‖w t - p_d t‖ ≤ rem`, and proves
   `live_cell_return_interval_of_innerStoneFlow` plus the concrete
   `live_c2m2_return_certificate_of_innerStoneFlow` and
   `live_c8m4_return_certificate_of_innerStoneFlow`: with `w` the exact `innerStoneFlow` and
   `r = 0`, all Duhamel charge terms vanish, so `hcharge` reduces to `rem ≤ B`.
   It further proves the concrete vector-valued Taylor remainder bounds
   `c2_matrix_taylor_vec_remainder_bound` (`≤ 1/50·10^6`) and
   `c8_matrix_taylor_vec_remainder_bound` (`≤ 1/1000`), which lie strictly below `c2_duh`
   and `c8_duh` (`c2_matrix_taylor_vec_remainder_lt_duh`,
   `c8_matrix_taylor_vec_remainder_lt_duh`), giving the finite-matrix vector error needed
   for the `hrem` bridge. It also proves `matrixExpVec_hasDerivAt`,
   `innerStoneFlow_eq_of_orbit`, and `innerStoneFlow_embedding`: any isometric embedding
   `FiniteSubspaceEmbedding p G` that maps into `innerSelfAdjoint p`'s domain and intertwines
   `-i H` with the finite generator `G` identifies the matrix exponential orbit with the exact
   inner Stone flow. The concrete corollaries `live_c2m2_return_certificate_of_embedding`
   and `live_c8m4_return_certificate_of_embedding` discharge `hψdom` and replace `hrem` by
   the matrix-vector difference.
   It also kernel-checks the finite leakage between the exported operator image and the finite
   generator: `c2_leakage_frob_bound` (`frobSq (HV - V G) ≤ 787`),
   `c8_leakage_frob_bound` (`≤ 3003`), `c2_leakage_linfty_le` (`‖HV - V G‖ ≤ 40`), and
   `c8_leakage_linfty_le` (`≤ 110`), using `rowSq_le_frobSq` and
   `lininfty_norm_toCMat_le_of_frobSq`.
   The flow-relevant intertwining defect `(-i) HV - V G` is bounded separately:
   `c2IntertwineDefect_frob_bound` (`≤ 311`), `c8IntertwineDefect_frob_bound` (`≤ 1623`),
   `c2IntertwineDefect_linfty_le` (`≤ 25`), and `c8IntertwineDefect_linfty_le` (`≤ 81`).
   The approximate embedding structure `ApproxFiniteSubspaceEmbedding p G` carries an explicit
   defect `η`, and `matrixExpVec_norm_le` plus
   `approxFiniteSubspaceEmbedding_residual_le` bound the orbit residual by
   `η * (1 + ‖G‖ |s| exp (‖G‖ |s|)) * ‖c‖`.
   `approxFiniteSubspaceEmbedding_flow_error_le` then bounds the exact inner Stone flow
   against the embedded matrix exponential by
   `η t (1 + ‖G‖ |t| exp (‖G‖ |t|)) ‖c‖`, and the approximate-embedding certificate
   corollaries `live_c2m2_return_certificate_of_approxEmbedding` and
   `live_c8m4_return_certificate_of_approxEmbedding` feed that bound into the Duhamel
   budget while keeping `hre_eq`/`him_eq` as explicit hypotheses.
   A concrete approximate embedding is now proved for the exact rank-two orbit:
   `unitParams`, `momContModel_unitParams`, and
   `momRankTwoEmbedding : ApproxFiniteSubspaceEmbedding unitParams generator` with
   `normFactor = 24` and orbit defect bounded by `40 * ‖v‖`
   (`norm_synthesize_VmatC_sq_le`, `norm_synthesize_defectC_sq_le`,
   `momRankTwoCLM_norm_le`, `momRankTwo_intertwines_le`). This uses the exact
   `MomRankTwo` matrices, not the exported `c2G`/`c8G`.
   Concrete approximate embeddings for the exported supports are now also constructed:
   `c2SupportRow`/`c2SupportOcc` (5 rows) and `c8SupportRow`/`c8SupportOcc` (70 rows)
   reconstruct the nonzero `V` supports in the Rust `BTreeSet` order, and
   `c2Jlin`/`c8Jlin` map them into `L²(ℝ⁴)` through normalized product Hermite functions
   `hermiteMvLp`. This yields `c2ApproxEmbedding : ApproxFiniteSubspaceEmbedding unitParams c2G`
   and `c8ApproxEmbedding : ApproxFiniteSubspaceEmbedding unitParams c8G` with
   `normFactor = 2` and `3` and finite-dimensional operator-norm defects `c2Defect`
   and `c8Defect`. For the `C = 2` cell, `c2GramEntry_norm_le` kernel-checks the support
   Gram defect `≤ 1/10^15`; `inner_c2Jlin` and `c2JCLM_inner_close` turn it into
   `‖⟪c2JCLM x, c2JCLM y⟫ - star x ⬝ y‖ ≤ 4·10^-15 ‖x‖ ‖y‖`, and
   `c2JCLM_matrixTaylor_inner_export_bound` bounds the matrix-derived Taylor inner
   product against the exported dyadic amplitude by `3/10^10`. The new
   `live_cell_return_interval_of_innerStoneFlow_approx` and
   `live_c2m2_return_certificate_of_matrixTaylor` state the approximate inner-product
   probability enclosure without claiming the exact CRT equality; the near-real
   matrix-path variants `c2MatrixPath`, `c2MatrixResidual`, `c2MatrixCharge`, and
   `live_c2m2_return_certificate_of_matrixTaylor_near` instead leave the explicit
   signed Duhamel charge as the only residual hypothesis and allow a near-real seed
   `‖conjL2 4 ψ - ψ‖ ≤ ε`. For the `C = 8` cell,
   `c8GramEntry_norm_le` kernel-checks the support Gram defect `≤ 1/10^14` (via
   `c8SupportKey_injective` proving `c8SupportOcc_injective`), `inner_c8Jlin` and
   `c8JCLM_inner_close` give `‖⟪c8JCLM x, c8JCLM y⟫ - star x ⬝ y‖ ≤ 16·10^-14 ‖x‖ ‖y‖`,
   `c2JCLM_norm_le_two` and `c8JCLM_norm_le_three` tighten the embedding norm
   factors from `10`/`280` to `2`/`3`, and the approximate embeddings use
   those tight factors.
   With `c8_matrixTaylorVec_norm_le` (`≤ 13`),
   `c8JCLM_matrixTaylor_inner_export_bound` bounds the matrix-Taylor inner product
   against the exported dyadic amplitude by `3/10^6`, and
   `live_c8m4_return_certificate_of_matrixTaylor` states the concrete approximate
   probability enclosure with embedded remainder `3/1000`, and the near-real
   matrix-path variant `live_c8m4_return_certificate_of_matrixTaylor_near` carries the
   corresponding `c8MatrixPath`/`c8MatrixResidual`/`c8MatrixCharge` data.
   The generic embedded-orbit charge `approxOrbitCharge` is bounded by
   `M R t + R² t² + ε R t` (`approxOrbitCharge_le`), and
   `c2MatrixCharge_le_defect` / `c8MatrixCharge_le_defect` instantiate it with the
   explicit orbit bounds `c2OrbitNormBound` / `c8OrbitNormBound` and the embedding
   defects; the corollaries `live_c2m2_return_certificate_of_matrixTaylor_defect` and
   `live_c8m4_return_certificate_of_matrixTaylor_defect` replace the raw signed-charge
   hypothesis by those explicit scalar budgets. The full `HV` row spaces are now
   reconstructed as `c2FullOcc` (25 rows) and `c8FullOcc` (182 rows), with the
   orthogonal Hermite embeddings `c2FullCLM`/`c8FullCLM`, the restriction
   identities `c2JCLM_eq_full`/`c8JCLM_eq_full`, and the defect reductions
   `c2Defect_le_of_image`/`c8Defect_le_of_image`: an image mismatch
   `‖(-i) H J v - Full((-i) HV v)‖ ≤ η ‖v‖` gives `c2Defect ≤ η + 25` and
   `c8Defect ≤ η + 81`. The signed-charge corollaries
   `c2MatrixCharge_le_image_defect`/`c8MatrixCharge_le_image_defect` and the
   certificate corollaries
   `live_c2m2_return_certificate_of_matrixTaylor_image`/`live_c8m4_return_certificate_of_matrixTaylor_image`
   thread this bound into the near-real probability enclosures. **Image-mismatch
   bound DONE (`2026-12-21`, audited in `Work/Phi4Audit.lean`):**
   `c2_image_mismatch_le` proves
   `‖(-i) H J v - Full((-i) HV v)‖ ≤ (3/250000) ‖v‖`, and
   `c8_image_mismatch_le` proves the same bound with constant `281/1000000`.
   Both use kernel-checked exact rational certificates: the `c2` cell uses
   direct `decide +kernel` checks, while the `c8` cell uses a sparse
   row/column certificate (`c8SparseKeys`, `c8BmidRows`,
   `c8RowEntryOK`/`c8ColEntryOK`, `c8BmidQ_sparse`) plus kernel-checked
   lookup, term-error, Gram and Frobenius checks. The earlier `W3` residuals
   (exact endpoint equalities for a matrix-derived `p_d` and a sharp
   signed-charge certificate) are now closed by the concrete seed certificates
   recorded in the `W3` closure paragraph below.
   Since the coarse `η + 25` / `η + 81` bounds exceed the Duhamel budgets, a
   sharp certificate still needs the signed orbit overlap and replacement
   integral rather than the operator-norm defect bound.    The exported
   `duhamel_bound` is an amplitude-cancellation bound; a sharper Lean
   certificate must use `duhamel_signed_amplitude_bound` (or
   `duhamel_signed_amplitude_bound_near`) rather than the state-norm flow-error
   bound. **Additional progress (`2026-12-20`, audited in `Work/Phi4Audit.lean`):**
   the corrected matrix-Taylor vectors `c2TaylorEndpoint` and `c8TaylorEndpoint`
   (a rank-one correction along the embedded seed) satisfy
   `inner_c2TaylorEndpoint` and `inner_c8TaylorEndpoint`, i.e. the endpoint inner
   products equal the exported dyadic amplitudes exactly.  The seed-norm lower
   bounds `c2JCLM_seed_norm_sq_ge` / `c8JCLM_seed_norm_sq_ge` (`≥ 1/4` for the
   square) and `norm_c2TaylorCorrection_smul_le` / `norm_c8TaylorCorrection_smul_le`
   bound the correction by `2·(3/10^10)` and `2·(3/10^6)`; the near-real
   certificates `live_c2m2_return_certificate_of_matrixTaylor_exactEndpoint` and
   `live_c8m4_return_certificate_of_matrixTaylor_exactEndpoint` use these exact
   endpoints.  The image-mismatch bound between the exact Hermite ladder
   action and the exported dyadic `HV` is now proved for both cells
   (`c2_image_mismatch_le`, `c8_image_mismatch_le`). **W3 closure
   (`2026-12-23`, audited in `Work/Phi4Audit.lean`):** `ChapterScalarLiveCharge.lean`
   proves the sharp signed-charge bounds `c2MatrixCharge_le_sharp` and
   `c8MatrixCharge_le_sharp` (for `ε ≤ 1/100` and `ε ≤ 1/250` respectively), the
   seed near-real bounds `c2_seed_near_real`/`c8_seed_near_real`, and the seed norm
   bounds `c2JCLM_seed_norm_le_two` (`≤ 2`) and `c8JCLM_seed_norm_le` (`≤ 1`); hence
   `live_c2m2_return_certificate_seed` and `live_c8m4_return_certificate_seed` state
   the concrete probability enclosures with no remaining hypotheses.
4. **`W4` — Lie commutator homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])` & low-`λ` Dyson remainder (`ChapterScalarSectorOps.lean` + `ChapterScalarPerturbation.lean`):**
   **Part 1 DONE (`2026-12-18`, audited in `Work/Phi4Audit.lean`):** `ChapterScalarSectorOps.lean`
   proves the tensor-level `coreDer_comm` (`[dΓ(A), dΓ(B)] = dΓ([A, B])`), the sector-domain lifts
   `fockSectorOp_comm`, `cbosonicSectorOp_comm`, and `hbosonicFockOp_comm` on `hbosonicFockDom`
   (with `hbosonicFockOp_mem_dom`, `hbosonicFockOp_apply`, and `derPow_coreDer`), plus the scalar
   specialization `innerHamCore` / `outerHam_eq_hbosonicFockOp_core`.
   **Part 2 interaction-picture lift DONE (`2026-12-18`, audited in `Work/Phi4Audit.lean`):**
   `ChapterScalarPerturbation.lean` proves `coreDer_interaction_lift` and
   `fockSectorOp_interaction_lift`, i.e. `dΓ(P.U t V P.U (-t)) (Φ_t z) = Φ_t (dΓ(V) z)` for
   any one-particle flow `P` (including `ofSelfAdjoint (innerSelfAdjoint p)`).
   **Part 2 first-order Dyson remainder DONE (`2026-12-18`, audited in `Work/Phi4Audit.lean`):**
   `ChapterScalarPerturbation.lean` proves the exact operator Duhamel identity
   `flow_add_sub_flow_eq_integral` and the second-order bound `flow_perturbation_second_order`
   (`O(λ² t² ‖B‖²)` around the first-order interaction-picture term) for bounded self-adjoint
   generators. **Part 2 two-particle identity DONE (`2026-12-18`, audited):**
   `firstOrderDysonTerm`, `flow_perturbation_hasDerivAt`, and
   `twoParticle_first_order_tensor_identity` prove the first-order `λ`-derivative of the
   flow and the tensor-square identity `U₁^(1) ⊗ U₁^(0) + U₁^(0) ⊗ U₁^(1)` on elementary
   tensor products. **Part 2 general-`K` Dyson remainder DONE (`2026-12-18`, audited):**
   `dysonTerm` and `flow_perturbation_dyson_remainder` in `ChapterScalarPerturbation.lean`
   prove the `K`-th order expansion of `e^{-it(A+λB)}` for bounded self-adjoint `A, B`
   with remainder `‖flow(A+λB)t - ∑_{k≤K} G_k(t)‖ ≤ (|λ|‖B‖t)^{K+1}/(K+1)!`.

## Explicit Boundaries — Existence/Uniqueness & Bounded-Error Status (`2026-12-18`)

1. **Existence & uniqueness of $\lambda\varphi^4$ in `book.tex`'s formalism — PROVED (`E1`–`E3` DONE):**
   In `book.tex`'s formalism, position/momentum $k \in \mathbb{R}^3$ and field $\varphi \in \mathbb{R}$
   are decoupled coordinates of $L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)$ and the quartic
   potential $\frac{\lambda}{4}(\varphi^2 - v^2)^2$ contains no field derivatives, so **no quartic
   convolution, no jet constraints, no outer quartic couplings, and no continuum/renormalization
   limit frontier** exist here. For `momContModel p` and $H = d\Gamma(h_{\mathrm{cont}})$:
   self-adjoint closure (`inner_esa`, `outer_esa`), `momCont_innerStoneFlow_eq_friedrichs`,
   `momCont_outerStoneFlow_eq_gammaBosonic` ($\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}$ via
   `ChapterSecondQuantizationFriedrichs.lean`), general-$(\lambda, v)$ even & odd mass gaps
   (`contGap p`, `contGapOdd p`, unit odd `39/64`), unique outer vacuum ground state, orthogonal split,
   non-cyclic `outerPvm`/`innerPvm`, Stone-flow/resolvent Borel identifications, unbounded Borel
   calculus, outer `Γ(conjL2)` time reversal, and PVM parity commutation are all proved and audited.
   (Classical deterministic-field convolution and multi-packet exchange modules are contrast benchmarks only.)
2. **Bounded error of numerical predictions through SIRK (4-layer numerical telescope — `N1`–`N5` CLOSED with explicit hypothesis boundaries):**
   - Total numerical error decomposes across four approximation layers:
     $\varepsilon_{\mathrm{total}} \le \varepsilon_{\mathrm{win}}(C) + \varepsilon_{\mathrm{Krylov}}(m) + \varepsilon_{\mathrm{solve}}(\mathrm{tol}) + \varepsilon_{\mathrm{prec}}(f64/\mathrm{CRT})$.
   - **Proved in Lean & wired to Rust/Cadabra2 (`S1`, `S3`, `S5.1`, `S7`, `U3`–`U6`):** `ChapterScalarAmplitudeDefect` proves
     general finite-rank Duhamel state, second-order signed return-amplitude, orthogonality-defect, and
     multi-step restart bounds; `ChapterScalarSirkIntegration` & `ChapterScalarMomRankTwo` prove unconditional `C = 1`
     self-adjoint, complex-shift Crouzeix (`phi4_sirk_numericalBall_error_bound`, `phi4_sirk_numericalRange_decay_bound`),
     budget non-growth, restart accumulation, finite-window defect (`phi4_window_flow_error_bound`,
     `phi4_window_return_prob_error_bound`), `n`-particle propagation, and exact `ℚ` U-SIRK (`MomRankTwo.phi4_rank2_uSirk_error_bound`);
     `ChapterScalarCrtCertificate` proves Neumann inverse stability + exact dyadic CRT recovery + IEEE-754 dyadic
     CRT/Horner–Duhamel return-probability bounds matching `sm_defect::{DyadicRat, f64_to_dyadic, phi4_dyadic_certificate_json}`.
   - **Honest scope note (residual hypothesis `W1`; `W2`/`W3` closed + perturbation extension `W4`):**
     (1) `V1` proves `phi4_sirk_apriori_realShift_decay` and `phi4_sirk_apriori_complexShift_decay`
     with explicit constants from the shifts and `contGap p`.  `W1` adds the left-half-plane
     majorant `phi4_flowSymbol_leftHalfPlane_taylor_bound` and
     `phi4_sirk_apriori_leftHalfPlane_decay` on discs inside `Re z < 0` (no `‖c‖` blow-up),
     and proves the negative boundary `phi4_flowSymbol_unbounded_near_zero` /
     `phi4_flowSymbol_no_holomorphic_extension` at `z = 0`, together with the positive
     spectral-tail boundary `phi4_flowSymbol_spectralPoint` /
     `phi4_flowSymbol_spectral_tail_small` (norm `exp(-t (E + γ))` along `z(E) = (i γ - E)⁻¹`),
     lifted to the vector measure by `phi4_spectral_tail_integral_le` (`≤ η² ‖x‖²` on the inner
     spectral tail); the compact-window left-half-plane disc, coefficient majorant, and
     explicit Taylor remainder are also proved (`phi4_spectralPoint_window_disc`,
     `phi4_spectralPoint_window_taylor_bound`,
     `phi4_spectralPoint_window_inner_radius`,
     `phi4_spectralPoint_window_taylor_remainder`, via `analytic_taylor_remainder_le`),
     and the spectral split assembly (`phi4_spectral_flow_error_split`) with the improved
     tail-truncated version (`phi4_spectral_flow_error_truncated`,
     `phi4_spectral_flow_error_rate`) now gives error `≤ ε ‖x‖` for suitable `M` and `N`;
     `phi4_innerEnergyCLM` / `phi4_norm_sq_innerEnergyCLM` give the bounded Borel spectral
     calculus and norm identity, `phi4_spectral_operator_rate` gives the vector/operator
     error rate `≤ ε ‖x‖`, and `phi4_resolventSymbol_innerEnergyCLM` /
     `phi4_spectralPoint_innerEnergyCLM` identify the shift-invert symbols with
     `resCLM γ` and `-resCLM γ`; the remaining step is the explicit finite rational-family
     assembly and `q`-dependent rate for the Hashimoto complex-shift SIRK scheme. (2) `V2` proves
     `phi4_window_cutoff_rate_of_hn_moment_integral` /
     `_bound` (`O((C+1)^{-k} t)`) via `norm_sq_sub_projOp_polyWindow_le` and `hn_phi4PolyHam_le`,
     leaving the uniform Hermite moment bound `hn (2k + phi4LadderOrder p) w_C(s) ≤ M^2` as an
     explicit hypothesis (`W2`). (3) `V3` proves `phi4_taylor_duhamel_return_bound` and checks the
     exported scalars/CRT intervals in [`ChapterScalarLiveCert.lean`](BookProof/Phi4/ChapterScalarLiveCert.lean)
     (     `live_c2m2_return_certificate`, `live_c8m4_return_certificate`), taking matrix evaluation
     hypotheses `hre_eq`/`him_eq`/`hrem`/`hcharge` for `C = 8, m = 4`; `W3` now also
     kernel-checks the exact `ℚ[i]` matrix Taylor amplitudes from exported `(G, c)`, bounds the
     `(V, HV)` data and matrix operator norms, proves exponential-to-Taylor amplitude
     remainder bounds, constructs `momRankTwoEmbedding` for the exact rank-two orbit
     with `normFactor = 24` and defect `≤ 40`, and constructs `c2ApproxEmbedding` /
     `c8ApproxEmbedding` from the exported `c2V`/`c8V` support labels with abstract
     operator-norm defects `c2Defect`/`c8Defect`; the quantitative endpoint bounds,
     sharp Duhamel charge, near-real seed mismatch, and seed norm bounds are now
     proved in `ChapterScalarLiveCharge.lean`, so the concrete exported-seed
     certificates `live_c2m2_return_certificate_seed` and
     `live_c8m4_return_certificate_seed` have no remaining hypotheses.
     (4) Formalizing
     `[dΓ(A), dΓ(B)] = dΓ([A, B])` and Dyson perturbation bounds (`W4`) connects low-`λ` perturbation
     theory directly to outer Fock-space SIRK. `V4` strict replay passed with `PASS 27  FAIL 0` via
     `.#symbolic` (`cadabra2-cli 2.5.15 private`, `77` checks), and Rust
     `empirical_window_cutoff_tail_decay_matches_sweep_fixture` verifies the measured `1.79 → 0.0208`
     `C = 4..44` decay.
