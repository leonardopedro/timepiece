# Real scalar λφ⁴ in the nested Fock formalism

Companion center-of-mass real-time FRG track: [In-In FRG & Wetterich plan](PHI4_ININ_FRG_PLAN.md).

**Work order (2026-12-25, `V1`–`V4` DONE; `W3` unconditionally closed for exported seeds; `W4`–`W5` & `IF1`–`IF5`/`IA1`–`IA5`/`IN1`–`IN5` DONE; next wave `X1`–`X5` in §6):** Existence and uniqueness of `momContModel p` and $H = d\Gamma(h_{\mathrm{cont}})$ inside [`book.tex`](book.tex)'s formalism are **complete** (`E1`–`E3`, `U1`–`U2`, and unconditional Friedrichs/Stone-flow conservation `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` DONE). `V1`–`V4` are **DONE**; `W3` now closes both exported live seeds with **zero remaining hypotheses** (`live_c2m2_return_certificate_seed`, `live_c8m4_return_certificate_seed` in `ChapterScalarLiveCharge.lean`); `W4` (unbounded core Lie commutator + interaction-picture lift + bounded general-`K` Dyson remainder) and `W5` (`phi4_momentum_nested.cdb` §8c + Rust regression test) are **DONE**; the center-of-mass momentum constraint (`ChapterScalarMomentumConstraint.lean`) and in-in FRG track (`IF1`–`IF5`, `IA1`–`IA5`, `IN1`–`IN5`, with `IN3` local-source vertex trace now matched and un-ignored) are landed, and the `IF5` finite-window matrix-to-charge layer is checked in `ChapterScalarInInFrgLiveMatrix.lean` (`X3b` matrix part done) (`verify_cdb_modules.sh --strict`: `PASS 40, FAIL 0`). Two audit items plus the next wave (`X1`–`X5`) are scoped in **§6**: **`X1`** (the earlier damped-Euclidean `phi4_flowSymbol` finding is resolved: that symbol is now `phi4_euclideanFlowSymbol`, and `phi4_flowSymbol` is unitary at `z(E) = (iγ-E)⁻¹`; the end-to-end unitary-rate wiring `G-X1-1` remains open — see §7.3) and **`X2`** (`phi4_window_return_prob_error_unconditional` uses worst-case `(C+1)^m`, so its RHS grows as `(C+1)^(phi4LadderOrder p / 2)` instead of decaying as `C → ∞`), alongside off-diagonal two-seed certifications & `IF5` live-matrix discharge (`X3`), unbounded `h_0 + λ V` Dyson remainders (`X4`), and `IN3` matched time discretization + rest-frame `WR1`–`WR2`/`WR7` OS2/clustering (`X5`).

**2026-12-30 audit update:** The X2 reduction chain is now complete at the Lean
level, and the single remaining X2 input is the `C`-independent full Stone-flow
moment bound at order `2k + 2L` on `[0, t]` (Gap `G-X2-1` in §7). Static
whole-window coercivity and same-index generator estimates are false as stated;
the Taylor majorant diverges. Unconditional proofs of `G-X2-1`, the end-to-end
`X1` unitary-rate wiring, the `X3c` concrete signed-charge bounds, and the `X4`
closed-domain Dyson remainder remain open; see the Mathematical Gap Ledger in §7.
Every task strictly adheres to [`book.tex`](book.tex) and [`../papers/Hashimoto.md`](../papers/Hashimoto.md): position/momentum $k \in \mathbb{R}^3$ and field $\varphi \in \mathbb{R}$ are **decoupled** coordinates of `L²(ℝ³_k × ℝ_φ)`, $\frac{\lambda}{4}(\varphi^2 - v^2)^2$ has no field derivatives (so **no quartic convolution, no jet constraints, and no outer quartic couplings are needed**), and **only the Krylov space in the SIRK approximations is discrete, never space and never momentum space** ($\int_{\mathbb{R}^3} d^3k$). Lattice (`siteModel`, `twoSite`, `ScalarGrid`), static-jet (`jetModel`), legacy Higgs (`sm_higgs_mechanism_sirk.rs`), and classical Fourier-convolution / multi-packet exchange checks are frozen contrast/comparison controls only.

## Baseline & 2026-12-17 Cross-Repo Status Summary

`P0`–`P13`, `Q1`–`Q8`, `R1`–`R9`, `S1`–`S7`, and **`U1`–`U6`** landed the continuous-momentum fibre benchmark `h_cont(k, φ) = ½ p_φ² + ½ |k|² φ² + (λ/4)(φ² − v²)²` on `L²(ℝ³_k × ℝ_φ)` across Lean 4, Cadabra2/SymPy, and Rust:

- **Lean 4 ([`BookProof/Phi4/`](BookProof/Phi4/), [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean) — zero `sorry`, `[propext, Classical.choice, Quot.sound]` only):**
  - **Core, windows, rank-2 exact orbit & rational U-SIRK (`P4`–`P10`, `U3`):** [`ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean), [`ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean), [`ChapterScalarMomOrbit.lean`](BookProof/Phi4/ChapterScalarMomOrbit.lean), [`ChapterScalarSectorOps.lean`](BookProof/Phi4/ChapterScalarSectorOps.lean), [`ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean) (`momContModel`, rank-1 return loss `17/8` / `553/32`, 11-mode `S₃` rank-2 Hashimoto–SIRK `[319447/320000, 39999/40000]` at `t = 1/100`, `dΓ(h + cI) = dΓ(h) + c N_out`, `outerHam_oneParticle_eq`, `window_solve_convergence`, plus `U3` rational LDLᵀ lower bound & resolvent inverse `hWinSymQ_lowerBounded`, `res5RealQ_isRatShiftInvert`, `res5RealQ_opBound`, `phi4_rank2_uSirk_error_bound`).
  - **Gaps, general-$(\lambda,v)$ odd parity, `clDom` combined floor & `L²` parities (`Q1`, `Q2`, `R4`, `S4`, `U2a`–`U2b`):** [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean) (`contGap`, `wall_completion`, `momCont_inner_gap`, `momCont_closure_floor`, `momCont_outer_gap`, `dispersion_wall_combined_floor`, `combined_floor_mono`, `dispersion_wall_single_well`, plus `U2b` `clDom` lifts `momCont_closure_dispersion_wall_floor` and `momCont_closure_dispersion_wall_single_well`), [`ChapterScalarOddGap.lean`](BookProof/Phi4/ChapterScalarOddGap.lean) (`harmonic_lower_bound_odd_half`, unit **`39/64`** `unitMomCont_closure_floor_odd`, `unitMomCont_oddSeed_expectation` `59/8`, `phi4_seeded_ritz_error`, plus `U2a` general-$(\lambda,v)$ `harmonic_lower_bound_odd`, `contGapOdd`, `contGapOdd_pos`, `momCont_inner_gap_odd`, `momCont_closure_floor_odd`), and [`ChapterScalarParityL2.lean`](BookProof/Phi4/ChapterScalarParityL2.lean) (`fieldParityL2`, `spatialParityL2`).
  - **Vacuum uniqueness, spectral PVM & Borel calculus (`Q2`, `S2`, `U1`):** [`ChapterScalarZeroVacuum.lean`](BookProof/Phi4/ChapterScalarZeroVacuum.lean), [`ChapterScalarSpectral.lean`](BookProof/Phi4/ChapterScalarSpectral.lean), [`ChapterScalarInnerSpectral.lean`](BookProof/Phi4/ChapterScalarInnerSpectral.lean), [`ChapterScalarSpectralMeasure.lean`](BookProof/Phi4/ChapterScalarSpectralMeasure.lean), [`ChapterScalarResolventIntegral.lean`](BookProof/Phi4/ChapterScalarResolventIntegral.lean), [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean) (**`outerPvm p`**, **`innerPvm p`**, `outerPvm_singleton_zero_eq_vacuumProj`, plus `U1` Stone-flow Borel IDs `borelCalculus_exp_eq_stoneU` / `innerBorelCalculus_exp_eq_innerStoneFlow` / `outerBorelCalculus_exp_eq_outerStoneFlow`, resolvent IDs `innerBorelCalculus_res_neg_one_eq` / `outerBorelCalculus_res_neg_one_eq`, unbounded Borel calculus `unboundedBorelDom` / `unboundedBorelApply` / `unboundedBorelApply_id` / `innerUnboundedBorel` / `outerUnboundedBorel`, and `pvm_comm_of_comm_unitary`), and [`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean) (`S1` DONE: `conjL2`, `duhamel_inner_eq_all`, `duhamel_state_error_bound`, `duhamel_signed_amplitude_bound`, `return_prob_error_of_amplitude_error`, `norm_sq_sub_of_orthogonality_defect`, `restarted_duhamel_state_error_bound`).
  - **SIRK wiring, PVM parity, outer `Γ(conjL2)` & CRT certificates (`S3`, `S4`, `S7`, `U2c`, `U3`, `U4b`):** [`ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean) (`window_flow_tendsto`, `phi4_sirk_error_bound_selfAdjoint`, `phi4_sirk_error_bound_leaky`, `momCont_innerStoneFlow_eq_friedrichs`, `momCont_outerStoneFlow_eq_gammaBosonic`, `momCont_outer_purePow_return_amplitude`, `momCont_outer_return_prob_error`, outer `Γ(P)` flow & `U2c` PVM parity commutation `fieldParityL2_comm_innerPvm` / `spatialParityL2_comm_innerPvm` / `outerFieldParity_comm_outerPvm` / `outerSpatialParity_comm_outerPvm`, `U2c` outer time reversal `outerConj` / `outerConj_outerStoneFlow`, and `U3` corpus SIRK/window bounds `phi4_sirk_numericalBall_error_bound`, `phi4_sirk_numericalRange_decay_bound`, `phi4_sirk_budget_nonGrowth`, `phi4_sirk_shifts_positive`, `phi4_sirk_restart_accumulation`, `phi4_window_singleTime_shiftInvert_tendsto`, `phi4_window_flow_error_bound`, `phi4_window_return_prob_error_bound`, `phi4_window_zero_leakage_of_mem_window`) and [`ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean) (`neumann_inv_perturbation`, `dyadic_crt_exact_recovery`, `phi4_crt_duhamel_return_bound`, `phi4_dyadic_crt_duhamel_return_bound`, plus `U4b` `dyadic_den_dvd_pow_two`, `crtSystem_3_5_7_11`, `phi4_ieee_dyadic_crt_duhamel_return_bound`, `phi4_rank2_dyadic_crt_return_certificate`, `phi4_horner_certInterval_duhamel_return_bound`).
  - **Continuous Fourier, dispersion & packet exchange obstruction (`Q3`, `Q5`, `U2b`):** [`ChapterScalarFourierIntegral.lean`](BookProof/Phi4/ChapterScalarFourierIntegral.lean) (`fourier_grad_energy_eq`, `localizedWall_energy`, `localizedWall_polarization`, `dispersion_floor_composed_of_support_leakage`, plus `U2b` `coreGrad_inner_eq_sum_momContGrad_norm_sq`, `dispersion_wall_floor_of_ball_mass`, `dispersion_wall_single_well_of_ball_mass`), [`ChapterScalarPacketForm.lean`](BookProof/Phi4/ChapterScalarPacketForm.lean), [`ChapterScalarPacketFamily.lean`](BookProof/Phi4/ChapterScalarPacketFamily.lean), [`ChapterScalarExchangeNegativity.lean`](BookProof/Phi4/ChapterScalarExchangeNegativity.lean), and [`ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean) (`packetExchangeFam_two_unbounded_below`).
  - **Unconditional Friedrichs conservation & Verso book sync (`2026-12-16..17` DONE):** [`BookProof/ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean) removes boundedness and one-particle ESA hypotheses on `FockH` (`dGamma_friedrichs_eq_closure`, `gammaFock_stoneU_eq_friedrichs_stoneU`) and `hbosonicFock` (`hbosonic_dGamma_friedrichs_eq_closure`, `gammaBosonic_stoneU_eq_friedrichs_stoneU` via `gammaBosonicCompleteCLM`). Synced across [`Book/SecondQuantizationEsa.lean`](Book/SecondQuantizationEsa.lean), [`Book/Lambda4Scalar.lean`](Book/Lambda4Scalar.lean), [`Book/FreeField.lean`](Book/FreeField.lean), [`Book/ProofPlans.lean`](Book/ProofPlans.lean), [`Book/SirkReliability.lean`](Book/SirkReliability.lean), [`Book/EuclideanMomentHierarchy.lean`](Book/EuclideanMomentHierarchy.lean), and [`Book/Glossary.lean`](Book/Glossary.lean).
- **Cadabra2 / SymPy ([`../unfer/docs/phi4_momentum_nested.cdb`](../unfer/docs/phi4_momentum_nested.cdb) — `Q4`, `R6a`, `S5.1`, `U5`, `W5a` DONE):**
  `phi4_momentum_nested.cdb` now includes §8b (`U5`: `R5.1` combined/single-well wall + high-`k` `λv⁴/4` mutation check, `R5.2` odd-`φ` `3α/2` / `39/64` & `59/8` variance, `R5.4` 2-particle `dΓ(h)` vs `dΓ(h)²`) and §8c (`W5a`: perturbation vertices, commutator isomorphism, and `U₂^(1)` leading coefficient; SHA-256 `fee2c2e5e8ebd8eccd0d2a6ca45497b2c9cd0641839c5cbcb2596ff08e7773c6` tracked in `VERIFY_PHI4_MOMENTUM.md`), alongside the 5 JSON fixtures (`gen-phi4-fixtures --check`) including repaired `S5.1` [`phi4_rank2_amplitude_bound.json`](../unfer/docs/fixtures/phi4_rank2_amplitude_bound.json) (`1846747/2500000000`, `654097/625000000`, `[9957696603/10000000000, 9999513983/10000000000]`).
- **Rust ([`../unfer/nested_fock_algebra/src/phi4_momentum.rs`](../unfer/nested_fock_algebra/src/phi4_momentum.rs), [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs), [`../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs) — `U4a`, `U6`, `W5b` DONE):**
  `sm_defect.rs` adds exact IEEE-754 dyadic-rational decomposition (`DyadicRat`, `f64_to_dyadic`, `dyadic_matrix_json`, `dyadic_vector_json`, `phi4_dyadic_certificate_json`). `phi4_momentum_sirk.rs` now runs **26 tests** (`U6` adds `euclidean_semigroup_real_shift_contraction_and_gap_ceiling`, `restarted_hashimoto_sirk_chaining_on_phi4_window`, `empirical_window_cutoff_tail_decay_matches_sweep_fixture`, `dyadic_rational_certificate_export_round_trip`; `V3b` adds `export_live_certificate_cells`), alongside `14` unit tests in `phi4_momentum.rs` and the promoted 2026-12-07 44-cell record (`154.2 min`) bound by `phi4_doc_timings.rs` and `check-phi4-doc-counts.py`.

---

## 2026-12-17 Verification Summary: Existence/Uniqueness & Bounded SIRK Error

This section directly records: *(A) existence and uniqueness of the $\lambda\varphi^4$ theory in `book.tex`'s formalism*, and *(B) bounded error of its numerical predictions through SIRK*.

### A. Existence & Uniqueness of $\lambda\varphi^4$ in `book.tex`'s Formalism — **PROVED** (`E1`–`E3` DONE)

In [`book.tex`](book.tex) (§"Free field parametrization in Statistical Field Theory", lines 3716–3755, 3880–4008, and §"Quadratic Ordering", lines 4031–4059), position/momentum $k \in \mathbb{R}^3$ and field amplitude $\varphi \in \mathbb{R}$ are **decoupled** coordinates of the inner Hilbert space `L²(ℝ³_k × ℝ_φ)` (coupled only through the diagonal quadratic gradient multiplier $\frac{1}{2}|k|^2\varphi^2$). Because $\frac{\lambda}{4}(\varphi^2 - v^2)^2$ has no field derivatives, **no quartic convolution, no jet constraints, no outer quartic couplings, and no open continuum/renormalization frontier** exist in this formalism: `momContModel p` and $H = d\Gamma(h_{\mathrm{cont}})$ ARE the full 3+1D continuous $\lambda\varphi^4$ theory, whose existence, uniqueness (`inner_esa`, `outer_esa`), unconditional Friedrichs/Stone-flow conservation (`outerStoneFlow = Γ(innerStoneFlow)`), general-$(\lambda, v)$ even & odd mass gaps (`contGap p`, `contGapOdd p`), `clDom` combined floor, unique outer vacuum ground state, non-cyclic Borel PVMs (`outerPvm`, `innerPvm`), Stone-flow/resolvent Borel identifications, unbounded Borel calculus, outer `Γ(conjL2)` time reversal, and PVM parity commutation are all proved and audited.

| ID | Scope | Verified Status | Anchors |
|---|---|---|---|
| **E1** | `outerPvm`, `innerPvm`, Borel Stone-flow/resolvent ID & unbounded calculus | **DONE (`S2` + `U1`)** | [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean) |
| **E2** | General-$(\lambda, v)$ odd gap, `clDom` combined/ball floor, `Γ(conjL2)`, & `outerPvm` parity | **DONE (`S3`/`S4` + `U2a`–`U2c`)** | [`ChapterScalarOddGap.lean`](BookProof/Phi4/ChapterScalarOddGap.lean), [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean), [`ChapterScalarFourierIntegral.lean`](BookProof/Phi4/ChapterScalarFourierIntegral.lean), [`ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean) |
| **E3** | Audit & book sync | **DONE (`2026-12-17`)** | [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean), [`Book/Lambda4Scalar.lean`](Book/Lambda4Scalar.lean), [`Book/ProofPlans.lean`](Book/ProofPlans.lean) |

### B. Bounded Error of Numerical SIRK Predictions (`N1`–`N5`, 4-Layer Numerical Telescope — **CLOSED** with Explicit Residual Boundaries)

Because `momContModel p` and $d\Gamma(h_{\mathrm{cont}})$ ARE the exact `book.tex` continuous 3+1D theory (no separate model-discrepancy layer $\varepsilon_{\mathrm{model}}$ is needed), any numerical SIRK prediction compares against the exact unitary evolution across the **four-layer numerical error telescope**:
$$\varepsilon_{\mathrm{total}} \le \underbrace{\varepsilon_{\mathrm{win}}(C)}_{\text{Hermite cutoff}} + \underbrace{\varepsilon_{\mathrm{Krylov}}(m)}_{\text{SIRK rank}} + \underbrace{\varepsilon_{\mathrm{solve}}(\mathrm{tol})}_{\text{GMRES/Lanczos}} + \underbrace{\varepsilon_{\mathrm{prec}}(f64/\mathrm{CRT})}_{\text{floating-point}}.$$

| ID | Telescope Layer(s) | Verified Status & Exact Scope | Anchors |
|---|---|---|---|
| **N1** | Layers 1 + 2 (a-posteriori signed Duhamel defect & Cadabra `§5b`/`§8b`) | **DONE (`S1` + `S5.1` + `U5`)**: general finite-rank Duhamel state/signed-amplitude/orthogonality/restart theorems + `.T` & `amp_floor` §5b fixture + §8b `R5.1`/`R5.2`/`R5.4` checks. | [`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean), [`phi4_momentum_nested.cdb`](../unfer/docs/phi4_momentum_nested.cdb) |
| **N2** | Layer 2 (`C = 1` / complex-shift Crouzeix / leaky SIRK / restart / `ℚ` U-SIRK) | **DONE (`S3` + `U3`)**: `phi4_sirk_error_bound_selfAdjoint`, `phi4_sirk_error_bound_leaky`, `phi4_sirk_numericalBall_error_bound`, `phi4_sirk_numericalRange_decay_bound`, `phi4_sirk_budget_nonGrowth`, `phi4_sirk_shifts_positive`, `phi4_sirk_restart_accumulation`, and exact `ℚ` LDLᵀ + U-SIRK `phi4_rank2_uSirk_error_bound`. *(Honest scope: `phi4_sirk_numericalBall_error_bound` and `phi4_sirk_numericalRange_decay_bound` take `‖a n‖ ≤ D / R ^ n` as an explicit hypothesis rather than deriving Taylor coefficients for `e^{-itA}` from scratch.)* | [`ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean) |
| **N3** | Layer 1 (finite-window convergence & defect bound) | **DONE (`U3` + `U6`)**: `phi4_window_singleTime_shiftInvert_tendsto`, `phi4_window_flow_error_bound`, `phi4_window_return_prob_error_bound`, `phi4_window_zero_leakage_of_mem_window`, and Rust `empirical_window_cutoff_tail_decay_matches_sweep_fixture`. *(Honest scope: the Lean window bounds are expressed linearly in `‖truncDefect (innerSelfAdjoint p) V hV‖`, not as a closed-form analytic decay rate in Hermite degree `C`; the `1.79 → 0.0208` `C = 4..44` decay is empirically verified in Rust.)* | [`ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`tests/phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs) |
| **N4** | Layers 3 + 4 (IEEE-754 dyadic / CRT & Horner intervals) | **DONE (`S7` + `U4a` + `U4b` + `U6`):** `sm_defect::{DyadicRat, f64_to_dyadic, phi4_dyadic_certificate_json}`, Lean `crtSystem_3_5_7_11`, `phi4_ieee_dyadic_crt_duhamel_return_bound`, `phi4_rank2_dyadic_crt_return_certificate`, `phi4_horner_certInterval_duhamel_return_bound`, and Rust `dyadic_rational_certificate_export_round_trip`. **Closed (`V3`):** `phi4_taylor_duhamel_return_bound` connects the Taylor polynomial + remainder, and `ChapterScalarLiveCert.lean` ingests the live `C = 2, m = 2` and `C = 8, m = 4` Rust dyadic JSON certificates (`V3a`/`V3b`). | [`sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs), [`ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean) |
| **N5** | Outer multi-particle, Euclidean & restarted SIRK | **DONE (`S3` + `U6`)**: `momCont_outerStoneFlow_eq_gammaBosonic`, `momCont_outer_purePow_return_amplitude`, `momCont_outer_return_prob_error` + Rust `euclidean_semigroup_real_shift_contraction_and_gap_ceiling` & `restarted_hashimoto_sirk_chaining_on_phi4_window`. | [`ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`tests/phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs) |

### Gap Closure Status (`V1`–`V4` Roadmap)

| Gap ID | Layer / Tool | Status | Target Task |
|---|---|---|---|
| **G1** | Layer 2 (a-priori rank decay) | **DONE (`V1`):** `phi4_shiftInvert_numBall`, `phi4_sirk_apriori_realShift_decay`, and `phi4_sirk_apriori_complexShift_decay` derive explicit `(D, R, h)` from shifts `γ_j` and `contGap p`. | `V1` |
| **G2** | Layer 1 (a-priori cutoff rate) | **DONE (`V2`):** `phi4_window_duhamel_vector_tail`, total-degree boundary-band lemmas, Hermite Chebyshev tail `norm_sq_sub_projOp_polyWindow_le`, `phi4_window_cutoff_rate_of_hn_moment_integral`, `phi4_window_cutoff_rate_of_hn_moment_bound`, and the return-probability corollaries `phi4_window_return_prob_error_of_hn_moment_integral` / `_bound` give the vector-specific cutoff rate from a Hermite moment bound. | `V2` |
| **G3** | Layers 3 + 4 (live Rust → Lean) | **DONE (`V3a` + `V3b`):** `phi4_taylor_duhamel_return_bound` links Taylor polynomials plus remainder; `ChapterScalarLiveCert.lean` checks the exported `C = 2, m = 2` and `C = 8, m = 4` `phi4_dyadic_certificate_json` payloads. | `V3` |
| **G4** | Tooling replay (`cadabra2-cli`) | **DONE (`V4`):** `nix develop "git+file://$PWD#symbolic" -c cadabra2-cli --version` returns `2.5.15 private`; `bash scripts/verify_cdb_modules.sh --strict` reports `PASS 27  FAIL 0  UNAVAILABLE 0  NOTE 4`, with `phi4_momentum_nested` certifying `77` zero-intent checks. | `V4` |

### Microscopic Audit After `V1`–`V4`: What Is Still Missing

| Question | Current Status (2026-12-18) | Exact Remaining Gap / Residual Hypothesis | Target |
|---|---|---|---|
| **Existence & uniqueness of $\lambda\varphi^4$ in `book.tex`'s formalism** | **COMPLETE** (`inner_esa`, `outer_esa`, unconditional `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}`, `contGap`/`contGapOdd`, `outerPvm`, `innerPvm`, Borel functional calculus, `outerConj`, parity commutation, momentum constraint `ChapterScalarMomentumConstraint.lean`, and `IF1`–`IF3` CS/Gaussian regulated ESA & factorizations). | None for existence/uniqueness. *(`W4` DONE `2026-12-18`: `coreDer_comm`, `fockSectorOp_comm`, `cbosonicSectorOp_comm`, `hbosonicFockOp_comm`, and `outerHam_eq_hbosonicFockOp_core` prove unbounded/core `[dΓ(A), dΓ(B)] = dΓ([A, B])`; `coreDer_interaction_lift` and `fockSectorOp_interaction_lift` lift the interaction picture. `flow_perturbation_dyson_remainder` and `twoParticle_first_order_tensor_identity` are proved for **bounded** self-adjoint `A, B`; `X4` extends them to unbounded `h_0 + λ V` on `polyGaussCore`.)* | `X4` |
| **Bounded SIRK error — Layer 2 (complex-shift rank decay)** | **`V1` DONE (`phi4_sirk_apriori_realShift_decay`, `phi4_sirk_apriori_complexShift_decay`)**; **`W1` partial DONE (`2026-12-23..24`, audited):** `phi4_flowSymbol_unbounded_near_zero`, `phi4_flowSymbol_no_holomorphic_extension`, `phi4_spectralPoint`, `phi4_flowSymbol_spectral_tail_norm`, `phi4_spectral_tail_integral_le`, `phi4_spectralPoint_window_disc`, `phi4_spectralPoint_window_taylor_remainder`, `phi4_spectral_flow_error_truncated`, `phi4_spectral_flow_error_rate`, `phi4_innerEnergyCLM`, `phi4_spectral_operator_rate`, `phi4_resolventSymbol_innerEnergyCLM`, and `phi4_spectralPoint_innerEnergyCLM`. | **2026-12-25 AUDIT CATCH (`X1`):** `phi4_flowSymbol t γ z = exp(t/z - tγ)` evaluated at `z(E) = (iγ - E)⁻¹` equals `exp(-t(E+γ) + itγ)` — **the damped Euclidean semigroup times phase, NOT unitary `exp(-itE)`!** Thus `phi4_spectral_operator_rate` currently certifies the damped semigroup. Closing true unitary complex-shift SIRK requires `phi4_unitaryFlowSymbol t γ z := exp(tγ + it/z)` (bounded by `exp(tγ)` on `Im z < 0`), true vector spectral-measure tail `μ_x([M, ∞)) → 0`, and multi-shift rational Krylov assembly. | `X1` |
| **Bounded SIRK error — Layer 1 (Hermite cutoff rate)** | **`V2` + `W2` partial DONE (`phi4_window_cutoff_rate_of_hn_moment_bound` / `_integral`, `norm_sq_sub_projOp_polyWindow_le`, `hn_phi4PolyHam_le`, `hn_polyWindow_le`, `phi4_window_hn_moment_bound`, `phi4_window_return_prob_error_unconditional`); `X2` reduction chain DONE 2026-12-30 (`phi4_window_residual_le_of_hn_moment`, `projected_defect_le_of_hn_moment`, `phi4_window_boundary_band_bound`, `phi4_window_hn_moment_bound_of_full_moment`, `phi4_window_cutoff_rate_of_full_moment`, `phi4_window_trajectory_tendsto`, `phi4_stoneFlow_hn_moment_bound_of_uniform_window`).** | **2026-12-30 AUDIT:** `phi4_window_return_prob_error_unconditional` removes the moment hypothesis only via the worst-case `(C+1)^m` bound, giving a fixed-`C` bound that *grows* with `C`. All conditional reductions now reduce to the single open input `G-X2-1`: a `C`-independent full Stone-flow moment bound `hn (2k + 2L) ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (M^2)` on `[0, t]`. Static coercivity and same-index generator estimates are false as stated; the Taylor majorant diverges for `t > 0` (see §7.2). | `X2` |
| **Bounded SIRK error — Layers 3 + 4 (live Rust→Lean cert)** | **`V3a` + `V3b` + `W3` UNCONDITIONALLY DONE for both exported seeds (`ChapterScalarLiveCert.lean`, `ChapterScalarLiveMatrix.lean`, `ChapterScalarLiveCharge.lean`, `Work/Phi4Audit.lean`):** `live_c2m2_return_certificate_seed` and `live_c8m4_return_certificate_seed` discharge all matrix, endpoint, sharp signed-charge, near-real seed mismatch, and seed-norm hypotheses (**zero remaining hypotheses**). | Extending zero-hypothesis live certification beyond the two return-channel seeds: off-diagonal two-seed transitions (`0->4`, `1->5`, `|0,0⟩->|4,4⟩`), `IF5` continuous form-domain embedding for `ChapterScalarInInFrgLiveCert.lean` (finite-window matrix layer done in `ChapterScalarInInFrgLiveMatrix.lean`), and the continuous embedding + zero-hypothesis wrapper for the `C = 12, m = 6` paired-response cells (`λ: 1→1.1`, `width_k: 1→1.5`) (matrix layer, the degree-20 scaled-Taylor-to-exact-matrix-exponential bridge `paired_*_exp_amp_close` within `1/40000`, and the zero-hypothesis exact-flow wrapper `paired_*_exact_response_interval` / `paired_exact_response_separated` done in `ChapterScalarPairedResponse.lean`; the 450-label window embedding, form-domain embedding, and embedded basis paths are done in `ChapterScalarPairedResponseWindow.lean`, the dimensionless `width_k = 1.5` wide model `pairedWideModel p (3 / 2)` and its bundled self-adjoint/Stone-flow extension `pairedWideSelfAdjoint` / `pairedWideStoneFlow` are done in `ChapterScalarPairedResponseWide.lean`, and the continuous residual paths `paired*ContinuousResidual` with the residual-path data `paired*_residual_path_data` are done in `ChapterScalarPairedResponsePath.lean`; that file also proves the generic extension Duhamel bound `duhamel_signed_amplitude_bound_extension`, embeds the real Hermite seed `pairedWindowSeed`, proves the exact endpoint identity `⟪seed, paired*Path t⟫ = matrixExpAmp paired*G paired*c t` from the row-0 coefficient identity, and closes the conditional continuous response separation `paired_exact_response_separated_of_charge` using the three signed charges `paired*Charge`; the three path-0 leak norms are now kernel-checked at `≤ 10⁻⁶` (`paired*_leak_le`), while the scalar residual integral and the double residual integral of the three signed charges remain to be bounded (the Gram defect is absorbed into the exact row-0 identity)). | `X3` |
| **Low-$\lambda$ perturbation vs non-perturbative SIRK cross-check** | **`W5` DONE (`2026-12-18`):** `phi4_perturbation_sirk.rs`, Cadabra2 §8c (`89` checks in `phi4_momentum_nested.cdb`, `PASS 40 / FAIL 0` across all `.cdb` modules on `2026-12-25`), and Rust test `perturbation_commutator_dyson_and_sirk_cross_check` (`26` tests in `phi4_momentum_sirk.rs`). | Off-diagonal channels (`0->4`, `1->5`, `|0,0⟩->sym|0,4⟩`, `|0,0⟩->|4,4⟩`) still lack certified SIRK intervals, `flow_perturbation_dyson_remainder` is bounded-generator only, and `IN3`'s local-source vertex-trace test remains `#[ignore]`. | `X3a`, `X4`, `X5` |

---

## 1. Hard Framework Contract & Anti-Mixing Guardrails

Read this table before touching any file. **NEVER violate any row below:**

| Topic | **DO (Exact `book.tex` Continuous-Momentum Framework)** | **DO NOT (Forbidden Mixing)** |
|---|---|---|
| **Continuous momentum arena** | Work on continuous `L²(ℝ³_k × ℝ_φ)` with coordinates `(φ, k₁, k₂, k₃)` (`0 ↦ φ`, `1..3 ↦ k₁..k₃`), Mehler measure `e^{−(‖k‖²+φ²)/2}`, and continuous-variable product Hermites. Momentum integrals are `∫_{ℝ³} d³k`; **only the Krylov space in the SIRK approximations is discrete, not the momentum space**. Any finite Hermite truncation `C` in numerical resolvents is strictly a solver-internal basis truncation converging strongly as `C → ∞` (`Model.window_solve_convergence`). | **NEVER** discretize momentum space into finite mode spans (`q₀ e₀ + q₁ e₁`) or sums `∑_m` / `∑_Q` over a box. **NEVER** use a spatial lattice (`siteModel`, `ScalarGrid`) as the primary model. **NEVER** introduce spatial-derivative jet constraints for `λφ⁴`. |
| **Gradient & quartic potential** | In `h_cont`, position/momentum $k$ and field $\varphi$ are **decoupled** coordinates of `L²(ℝ³_k × ℝ_φ)`: the continuous quadratic gradient is `½ |k|² φ²` and the wall is `(λ/4)(φ² − v²)²` (**retaining `λv⁴/4`**), with **no quartic convolution and no jet constraints** (`book.tex`). Contrast-only classical Schwartz/packet checks (`localizedWall_energy`, `packetExchangeFam_two_unbounded_below`) are kept strictly separate. | **NEVER** decouple `k` from `φ` (`jetModel` misses `½|k|²φ²`), **NEVER** drop `λv⁴/4` or normal-order away contractions, **NEVER** Taylor-expand around `±v`, **NEVER** treat bare exchange `∑_{j≠k} (a†_k)² a_j²` as part of the `book.tex` scalar Hamiltonian, and **NEVER** turn classical contrast integrals into a discrete 2-mode momentum Hamiltonian. |
| **Outer enclosure (Quadratic Ordering)** | Assemble the complete inner operator `h` first (non-derivative $\lambda\phi^4$ self-interactions stay inside $h$; no outer quartic couplings are needed), then apply a **single** outer lift `H = dΓ(h) = ∫ d³k dφ a†(k,φ) h(k,φ) a(k,φ) = ∑ᵢⱼ ⟨eᵢ, h eⱼ⟩ C†(eᵢ) A(eⱼ)` (`book.tex` lines 3731–3740, 4030–4059), where `{eᵢ}` is a countable orthonormal basis of continuous functions on `ℝ³_k × ℝ_φ` (NOT discrete momentum points). `ChapterSecondQuantizationFriedrichs.lean` proves `(dΓ(h))_F = clExt (dΓ(h_F))` and `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on both `FockH` and `hbosonicFock` unconditionally for any densely defined positive symmetric `h`. | **NEVER** replace `dΓ(B²)` by `dΓ(B)²`. **NEVER** add number-changing outer quartic terms for non-derivative `λφ⁴`. **NEVER** pull Euclidean OS / lattice Wilson hierarchy into this track. |
| **CCR convention** | `Q = b† + b`, `P = i(b† − b)/2 = −i∂`, so `[Q, P] = +i`. Only `φ` (`0`) carries conjugate momentum `p_φ`; `(k₁, k₂, k₃) ∈ ℝ³` are continuous momentum multipliers. | **NEVER** decouple `φ` and `p_φ` into independent modes. |
| **Mass gap terminology** | Distinguish: (1) `H Ω = 0` (outer vacuum annihilation); (2) absolute inner lower bound `⟨ψ, hψ⟩ ≥ μ‖ψ‖²` (`μ > 0`) lifting to `nμ` on the `n`-particle outer sector and unique outer vacuum ground state; (3) odd–even inner excitation splitting and the odd-`φ` sector floor (`39/64` vs `7/64`). | **NEVER** call `E₁ − E₀` an outer vacuum gap. |
| **Hashimoto–SIRK numerics & certificates** | Use `JointKrylovMethod::ShiftInvert`, physical shifts `γ_j = (N − j d)/t` (`Hashimoto.md` §4), `B = V†(γI + iPHP)⁻¹V`, `G = γI − B⁻¹`, and unprojected defect `D = iVG − HV`. For real-symmetric `(H, ψ)`, the overlap integrand is **bilinear** `w(t-s)^T W r(s) = ⟨conj(w(t-s)), r(s)⟩` (never `.H` sesquilinear `⟨w(t-s), r(s)⟩`), lower interval bounds MUST round down (`amp_floor`), `orthogonality_defect` and `neumann_shift_margin < 1` must be checked, polynomial Taylor enclosures integrate analytically (`∑ c_k/(k+1)`) in outward `Interval` arithmetic, and restart (`t/K`) when `‖G‖ t` grows. | **NEVER** call sampled floating-point trapezoid estimates `"certified"`. **NEVER** use `.H` instead of `.T` in real-symmetric Duhamel overlaps or `amp_ceil` on a lower endpoint. **NEVER** run `C > 24` sweeps at fixed rank `m ≤ 4` when inside-window error is Krylov-rank-limited. |
| **Cadabra2 rules** | Stems `≥ 4` chars before `_` inside `@(...)`; no trailing `#` on `:=`; print `(0 = ok): 0` and pin `len(...)` guards so `scripts/verify_cdb_modules.sh --strict` reports `[PASS]` (never confuse `[ENGINE-FREE]` with Cadabra PASS). | **NEVER** link Cadabra2 into Rust or accept `[NOTE]` as pass. |
| **Lean 4 hygiene** | Lines `≤ 100` chars, no trailing whitespace, zero `sorry`, and `Work/Phi4Audit.lean` reports only `[propext, Classical.choice, Quot.sound]`. | **NEVER** invent axioms, `sorry`, or lines `> 100` chars. |

---

## 2. Exact Mathematical Reference

### 2.1 Continuous-Momentum Inner Model `momContModel` & Continuous Convolution Integrals (`P0`–`Q8`)

- **Inner Hamiltonian on continuous `L²(ℝ³_k × ℝ_φ)`:**
  $$h_{\mathrm{cont}}(\vec{k}, \phi) = \frac{1}{2} p_\phi^2 + \frac{1}{2}(k_1^2 + k_2^2 + k_3^2)\phi^2 + \frac{\lambda}{4}(\phi^2 - v^2)^2,$$
  with `contAlpha p := min (1/(2 v²)) (min (1/2) (λ/2))`, `contGap p := (7/32) * contAlpha p` (`7/64` at `λ = v = 1`).
- **Continuous momentum-support dispersion floor:** on any $\psi$ in the quadratic-form domain with ball-mass fraction $\delta \in [0, 1)$ below radius $k_0$, $\frac{1}{2}\langle \psi, (p_\phi^2 + |\vec{k}|^2\phi^2)\psi\rangle \ge \frac{k_0\sqrt{1-\delta}}{2}\|\psi\|^2$ (`dispersion_floor_composed_of_support_leakage`).
- **Continuous composite-pair quartic integral on $\mathcal{S}(\mathbb{R}^3)$:**
  With $\Psi_\phi(Q) = \int_{\mathbb{R}^3} \hat{\phi}(p)\,\hat{\phi}(Q - p)\,d^3p$ and $B_\chi(\phi)(Q) = (\hat{\chi} * \Psi_\phi)(Q) - v^2 \hat{\chi}(Q)$, Plancherel (`localizedWall_energy`) gives $\frac{\lambda}{4}\int_{\mathbb{R}^3} |B_\chi(\phi)(Q)|^2\,d^3Q = \frac{\lambda}{4}\int_{\mathbb{R}^3} |\chi(x)|^2 (\phi(x)^2 - v^2)^2\,d^3x \ge 0$.

### 2.2 Cross-Pollinated Identities (`P0`–`U6` DONE Baseline)

- **Real-symmetric time reversal & signed Duhamel amplitude bound (`S1` + `S5.1` DONE):**
  For $J = \mathrm{conjL2}$ and $H$ real-symmetric, `innerHam_time_reversal_seed` proves $e^{+i\tau H}\psi = J(e^{-i\tau H}\psi)$ for $J\psi = \psi$, and `ChapterScalarAmplitudeDefect.lean` proves `duhamel_inner_eq_all`, `duhamel_state_error_bound`, `duhamel_signed_amplitude_bound`, `duhamel_signed_amplitude_bound_near`, `return_prob_error_of_amplitude_error`, `norm_sq_sub_of_orthogonality_defect`, and `restarted_duhamel_state_error_bound`:
  $$|\langle\psi, e^{-itH}\psi\rangle - \langle\psi, w(t)\rangle| \le \|\ell\| + \Big|\int_0^t \langle J w(t-s), r(s)\rangle\,ds\Big| + \int_0^t F(t-s)\|r(s)\|\,ds,$$
  matching `phi4_momentum_nested.cdb` §5b (`S5.1` fixed `.H`→`.T` & `amp_floor`, yielding `|S| ≤ 1846747/2500000000`, `a = 654097/625000000`, return interval `[9957696603/10000000000, 9999513983/10000000000]`) and `sm_defect.rs` `R7`.
- **Combined momentum+wall completion & odd-`φ`-parity floor (`R4` + `S4` unit closure lift DONE → `U2`/`U5`):**
  With $k_{\mathrm{eff}}^2 = k_0^2(1-\delta)$ (`multiplier_floor_of_ball_mass`), `dispersion_wall_combined_floor` gives $\mu_{\mathrm{comb}}(\alpha, k_{\mathrm{eff}}) = \frac{\alpha}{2} + \frac{\lambda v^4}{4} - \frac{\lambda}{4}\bigl(v^2 + \frac{\alpha^2 - k_{\mathrm{eff}}^2}{\lambda}\bigr)^2$, and `dispersion_wall_single_well` gives $\frac{1}{2}\sqrt{k_{\mathrm{eff}}^2 - \lambda v^2} + \frac{\lambda v^4}{4}$ for $k_{\mathrm{eff}}^2 > \lambda v^2$. On the `φ`-odd subspace, `harmonic_lower_bound_odd_half` sharpens $\alpha/2$ to $3\alpha/2$, yielding `39/64` at $\lambda = v = 1$ across full `clDom` (`unitMomCont_closure_floor_odd`), alongside `U2` (general-$(\lambda, v)$ `clDom`) and `U5` (`.cdb` checks).
- **Pushforward Borel PVM, `C = 1`/leaky SIRK & CRT–Duhamel certificates (`S2`/`S3`/`S7` Lean cores DONE → `U1`/`U3`/`U4`):**
  `outerPvm p` / `innerPvm p` push forward `spectralPvmGeneral` along `outerEnergy` / `innerEnergy` with `innerBorelCalculus_indep_at_one`, gap vanishing, and `(outerPvm p).p {0} = vacuumProj`; `ChapterScalarSirkIntegration` proves `phi4_sirk_error_bound_selfAdjoint`, `phi4_sirk_error_bound_leaky`, `momCont_outerStoneFlow_eq_gammaBosonic`, `momCont_outer_return_prob_error`, and outer parity Stone-flow commutation; `ChapterScalarCrtCertificate` proves `neumann_inv_perturbation`, `dyadic_crt_exact_recovery` / `dyadic_crt_matrix_exact_recovery`, and `phi4_crt_duhamel_return_bound` / `phi4_dyadic_crt_duhamel_return_bound`.
- **Unconditional Friedrichs & Stone-flow conservation (`ChapterSecondQuantizationFriedrichs.lean` DONE):**
  For any densely defined positive symmetric `P : PosSymOp Hs.carrier`, `dGamma_friedrichs_eq_closure` & `hbosonic_dGamma_friedrichs_eq_closure` prove `(dΓ(h))_F = clExt (dΓ(h_F))`, and `gammaFock_stoneU_eq_friedrichs_stoneU` & `gammaBosonic_stoneU_eq_friedrichs_stoneU` prove `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on completed `FockH` and `hbosonicFock` — with no boundedness and no one-particle ESA hypothesis.

### Bidirectional Cross-Pollination Map (`U1`–`U6`)

| Source Discovery | Target Pillar | Concrete Feedback Loop |
|---|---|---|
| `book.tex` decoupled $(k, \varphi)$ + Quadratic Ordering + `ChapterSecondQuantizationFriedrichs.lean` + `ChapterScalarSirkIntegration` (`momCont_outerStoneFlow_eq_gammaBosonic`, `momCont_outer_return_prob_error`) | Plans, `Book/` & Lean (`U3`) | Establishes that `momContModel p` + $d\Gamma(h_{\mathrm{cont}})$ IS already the full `book.tex` 3+1D $\lambda\varphi^4$ theory (no quartic convolution or continuum/renormalization frontier); focuses remaining analytic work on `U3`'s quantitative cutoff rate $\varepsilon_{\mathrm{win}}(C)$ and `ℚ` U-SIRK link |
| `ChapterScalarAmplitudeDefect` (`S1` DONE) + `ChapterScalarCrtCertificate` (`S7` Lean DONE) + `ChapterSirkFinitePrecision` (`CertInterval`/`evalHorner`) + Rust `sm_defect.rs` (`R7`, `finite_fixture_bridge`) | Rust + Lean (`U4`, `U6`) | Export exact IEEE-754 dyadic rationals ($m\cdot 2^e$, `den ∣ 2^K`) for `(V, HV, G, c)` and `neumann_shift_margin` from `sm_defect.rs` (following `finite_fixture_bridge` / `certificate_json`) so concrete rank-2 / rank-4 numerical runs instantiate `phi4_dyadic_crt_duhamel_return_bound` directly |
| `ChapterScalarSpectralPvm` (`S2` core DONE: `outerPvm`, `innerPvm`, gap projections, `outerPvm_singleton_zero_eq_vacuumProj`) + `ChapterBorelFunctionalCalculus` + `ChapterUnboundedSpectralModel` | Lean (`U1`, `U2`) | Use `unbounded_multiplication_model_general` alongside `borelCalculus` to close `U1`'s Stone-flow / resolvent ID + unbounded Borel calculus, and `U2`'s outer `Γ(P)` commutation with `outerPvm` + outer `Γ(conjL2)` |
| Rust §5.2 cutoff tail decay (`1.79 → 0.0208`, `~0.79×`/step) + `joint_sirk::evolve_restarted_joint` + Lean `ChapterSirkCrouzeixNumericalRange` / `ChapterBudgetEnvelope` / `ChapterSirkSingleTimeShift` / `ChapterScalarOddGap` | Cadabra2 (`U5`) + Lean/Rust (`U3`, `U6`) | Wire `sirk_error_bound_numericalRange_compress`/`_decay` onto `phi4_sirk_crouzeix_domain_complex` + `errorBudget_crt_nonGrowth`, calibrate `U3`'s quantitative `ε_win(C)` formula, exercise `evolve_restarted_joint` + real-shift $e^{-th}$ in `U6`, and encode `R5.1`/`R5.2`/`R5.4` in `.cdb` (`U5`) |
| Rust `phi4_perturbation_sirk.rs` (`[dΓ(h₀), dΓ(V)] = dΓ([h₀, V])` to `1e-14`, `2p` finite-`t` $U_2^{(1)}(|0,0\rangle\to|4,4\rangle) = 2 A_1^{(0)} A_1^{(1)} \neq 0$, `PT2` blow-up at $\lambda=1$ on `1->5` vs SIRK) | Lean (`W4`) + Cadabra2 (`W5a`) + Rust tests (`W5b`) | Formalize the Lie-bracket homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])`, interaction-picture lift, and Dyson $O(\lambda^{k+1})$ remainder in Lean (`W4`); encode exact rational 1p/2p vertices & commutators in `.cdb` §8c (`W5a`); add regression tests pinning perturbation-vs-SIRK crossover (`W5b`) |

### Low-λ Perturbation Theory vs Non-Perturbative SIRK & Commutator Summary (`2026-12-18`)

Measured via [`../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs`](../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs) under the continuous split $h_{\mathrm{cont}}(\lambda) = h_0 + \lambda V$ with $h_0 = \frac{1}{2}p_\varphi^2 + \frac{1}{2}|k|^2\varphi^2$ and $V = \frac{1}{4}(\varphi^2 - v^2)^2$ ($t = 0.05$, Hashimoto–SIRK $m = 6$, $N = 600, h = 50$):

- **Inner-to-outer commutator isomorphism (vs non-multiplicative products):** on `1p |0,0,0,0⟩`, `1p |1,0,0,0⟩`, `2p |0000⟩²`, `2p sym|0000;2000⟩`, `2p |1000⟩²`, and `3p |0000⟩³`, $\|[d\Gamma(h_0), d\Gamma(V)]\Phi - d\Gamma([h_0, V])\Phi\| \in [0,\, 4.894\times 10^{-14}]$ and nested $\|[d\Gamma(h_0), [d\Gamma(h_0), d\Gamma(V)]]\Phi - d\Gamma([h_0, [h_0, V]])\Phi\| \in [0,\, 7.027\times 10^{-12}]$, whereas $\|d\Gamma(h_0)d\Gamma(V)\Phi - d\Gamma(h_0 V)\Phi\| \in [10.36,\, 77.43]$ on all $n \ge 2$ states. On the 120-state 2-particle tensor-product window $\mathrm{Sym}^2(V_4)$ at $s = 0.035$, $\|e^{is d\Gamma(h_0)} d\Gamma(V) e^{-is d\Gamma(h_0)} - d\Gamma(e^{is h_0} V e^{-is h_0})\|_F = 1.475\times 10^{-13}$.
- **Low-$\lambda$ Dyson scaling & non-perturbative crossover (`λ ∈ {0.001..1.0}`, `v = 1.0`, `C = 8/9`):** Van Loan $3n\times 3n$ Dyson $U^{(1)}$ agrees with spectral integration to $\le 8.66\times 10^{-14}$; between $\lambda = 0.01$ and $0.001$, errors shrink cleanly by `10.0×` (`PT0`), `99.9×` (`PT1`), and `998–1000×` (`PT2`). At $\lambda = 0.001$ on `0->0`, `PT2` beats SIRK (`1.464e-12` vs `6.742e-8`), by $\lambda = 0.05$ SIRK overtakes `PT2` (`7.844e-8` vs `1.824e-7`), and at $\lambda = 1.0$ perturbation theory degrades severely (`0->4`: `err_PT1 = 3.658e-2`, `err_PT2 = 2.505e-2` vs `|A_ex| = 5.238e-2`; odd `1->5`: `err_PT2 = 1.513e-1` > `|A_ex| = 1.186e-1`) while SIRK + `amplitude_interval_terms` stays certified (`0->0`: `5.120e-7` inside `4.487e-4`; `1->1`: `1.482e-5` inside `5.694e-3`).
- **2-particle Fock space nuance caught numerically (`Sym²(V₄)`, 120 states):** bare $\langle 4,4| d\Gamma(V) |0,0\rangle = 0$, yet finite-time $U_2^{(1)}(|0,0\rangle \to |4,4\rangle) = 2 A_1^{(0)} A_1^{(1)} \approx 2.118\times 10^{-3} \ne 0$ (err `8.58e-18`) because free $H_0$ squeezing already evolves one particle from $|0\rangle$ to $|4\rangle$ before/after the single $V$-vertex. Exact factorization $|A_2| = |\Gamma(U_1)|$ holds to `< 1e-13` across all $\lambda \in [0.001, 1.0]$.

---

## 3. Completed Work Order (`V1`–`V4` DONE)

These four self-contained tasks closed all items (`G1`–`G4`) for **a-priori** and **end-to-end machine-checked** SIRK error bounds.

**Mandatory Execution Rules for Any Implementing Agent:**
1. **Lean environment & targeted builds (`timepiece`):** always run commands in `/home/leo/Projects/timepiece` with `export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"`. **NEVER** run bare `lake build` or `lake build BookProof`, and **NEVER** run two `lake build` processes concurrently — always pass explicit module names (`BookProof.Phi4.*`, `Work.Phi4Audit`).
2. **Lean hygiene:** zero `sorry`, zero `admit`, zero custom `axiom`, every new/edited line `≤ 100` chars, no trailing whitespace, every `set_option maxHeartbeats` immediately followed by a `-- reason: ...` comment, and every new public `def`/`theorem` appended to `#audit_axioms` in [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean) reporting `[propext, Classical.choice, Quot.sound]` only.
3. **Rust memory rule (`unfer`):** run targeted `cargo test -p fock_sirk --release --lib ...` or `--test ...` only (never bare workspace `cargo test`).
4. **Framework invariant:** keep `L²(ℝ³_k × ℝ_φ)` 100% continuous (no discrete momentum sums, no quartic convolution, no jet constraints).

---

### `V1` — A-Priori Krylov Rank-Decay Bounds (`G1`, `ChapterScalarSirkIntegration.lean`)

- **Goal:** Remove the assumed Cauchy-coefficient hypothesis (`ha : ∀ n, ‖a n‖ ≤ D / R ^ n`) and assumed compressed disc/radius bounds from `phi4_sirk_numericalBall_error_bound` and `phi4_sirk_numericalRange_decay_bound`, deriving explicit computable `(D, R, h)` from `(p, t, γ, m)`.
- **Read first (reuse existing lemmas — do not reprove):**
  - [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean) (lines `50–240` for `phi4_sirk_crouzeix_domain`, `phi4_sirk_crouzeix_domain_complex`; lines `1290–1370` for `phi4_sirk_numericalBall_error_bound`, `phi4_sirk_numericalRange_decay_bound`, `phi4_sirk_restart_accumulation`)
  - [`BookProof/Sirk/ChapterSirkSpectralGeometry.lean`](BookProof/Sirk/ChapterSirkSpectralGeometry.lean) (`realSegment_subset_closedBall`, `numRange_subset_realSegment_of_shiftInvert`, `numRange_subset_closedBall_of_shiftInvertC`, `crouzeix_domain_shiftInvert`, `crouzeix_domain_shiftInvertC`)
  - [`BookProof/Sirk/ChapterSirkCrouzeixNumericalRange.lean`](BookProof/Sirk/ChapterSirkCrouzeixNumericalRange.lean) (`numBallLE_compress`, `sirk_error_bound_numericalBall`, `sirk_error_bound_numericalRange_decay`)
  - [`BookProof/Sirk/ChapterSirkEndToEnd.lean`](BookProof/Sirk/ChapterSirkEndToEnd.lean) (`geomMarker`, `geomMarker_error_le`, `geomMarker_rate`, `sirkBound`, `sirk_error_decay_exponential`)
- **Edit:** [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean), [`Book/Lambda4Scalar.lean`](Book/Lambda4Scalar.lean).
- **Implement cleanly in 2 sub-theorems:**
  1. `phi4_shiftInvert_numBall`: Given `p : Parameters`, imaginary shift `γ > 0`, and `V : EuclideanSpace ℂ (Fin m) →L[ℂ] ...`, use `crouzeix_domain_shiftInvertC` + `numBallLE_compress` to show both `X = -(T.resCLM γ)` (the Hashimoto resolvent `(H - iγ)⁻¹`) and `B = V.adjoint.comp (X.comp V)` lie in `NumBallLE _ c r` with disc center `c` and radius `r ≤ 1 / (2 * γ)` (and in the real-shift Euclidean case `(H + γ)⁻¹` with `H ≥ contGap p · I`, `X` lies on the real segment `[0, 1 / (γ + contGap p)]`).
  2. A-priori decay instances:
     - `phi4_sirk_apriori_realShift_decay`: For `e^{-t h_cont}` (`t ≥ 0`), instantiate `geomMarker_error_le` / `geomMarker_rate` at `ρ = 1 / (γ + contGap p)` (with `C = 1`, `0 < h`), eliminating any abstract Cauchy-tail assumption for the real-shift positive semigroup.
     - `phi4_sirk_apriori_complexShift_decay`: Express the unitary evolution symbol `z ↦ exp (-I * t * (I / z - I * γ))` (via the shift-invert Möbius map from `(H - iγ)⁻¹`) as a convergent power series around `c` with explicit majorant `‖a n‖ ≤ D(t, γ) / R(γ)^n` on a closed disc `r < R` strictly inside `ℂ \ {0}`, and feed it directly into `phi4_sirk_numericalBall_error_bound` / `phi4_sirk_numericalRange_decay_bound`. *(Pitfall: keep the Möbius pole `z = 0` strictly outside the open disc `B(c, R)` by choosing `c` shifted away from `0` using `contGap p > 0`, NOT centered at `0`!)*
- **Verify:** `lake build BookProof.Phi4.ChapterScalarSirkIntegration Work.Phi4Audit` exits `0`, zero `sorry`, `[propext, Classical.choice, Quot.sound]` only.

---

### `V2` — Vector-Specific Hermite-Cutoff Decay Rate `ε_win(C, t, ψ)` (`G2`, `ChapterScalarWindows.lean` + `ChapterScalarSirkIntegration.lean`)

- **Goal:** Upgrade `phi4_window_flow_error_bound` (currently bounded by the operator norm `‖truncDefect (innerSelfAdjoint p) V hV‖`, which grows with cutoff `C`) to an explicit **vector-specific** rate decaying as `C → ∞` on Hermite-windowed trajectories starting at Gaussian/core states.
- **Read first:**
  - [`BookProof/Phi4/ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean) (`momContModel`, degree window projections)
  - [`BookProof/Phi4/ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean) (`coordinate_ladders`, `momentum_ladders`, ladder degree bounds for `p_φ²`, `|k|² φ²`, `(φ² - v²)²`)
  - [`BookProof/Phi4/ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean) (`duhamel_state_error_bound`, `duhamel_signed_amplitude_bound`)
  - [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean) (`phi4_window_flow_error_bound`, `phi4_window_return_prob_error_bound`)
- **Edit:** [`BookProof/Phi4/ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean), [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean), [`Book/Lambda4Scalar.lean`](Book/Lambda4Scalar.lean).
- **Implement in 3 modular lemmas:**
  1. `phi4_window_duhamel_vector_tail` (`ChapterScalarSirkIntegration.lean`): Apply `duhamel_state_error_bound` directly to `w s = flow (truncGen T V hV) s x` with `x ∈ V` and `w' s = -I • (truncGen T V hV).op (w s)` to prove:
     `r s = I • (I - projOp V) (T.op ⟨w s, hw_dom s⟩)` and `‖w t - innerStoneFlow p t x‖ ≤ ∫ s in 0..t, ‖(I - projOp V) (T.op ⟨w s, ...⟩)‖ ds`. This replaces `‖truncDefect‖` (worst-case over all of `V`) with the actual state residual `r s`.
  2. `phi4_window_boundary_band_bound` (`ChapterScalarWindows.lean`): Show `(momContModel p).innerHam` changes total Hermite occupation degree by at most `+4` (from `φ⁴` and `|k|² φ²`), so `(I - P_C) H P_C` vanishes identically on modes with `deg ≤ C - 4` and reads only the **4-shell boundary band** `C - 3 ≤ deg ≤ C` (bound by `K(p) * (C + 4)^2 * ‖Q_{C-3..C} w_C‖`).
  3. `phi4_window_cutoff_rate_of_moment_bound` and `phi4_window_cutoff_rate_of_hn_moment_bound` (`ChapterScalarSirkIntegration.lean`): Combine (1) and (2) with a uniform Hermite weighted moment `∀ s ∈ [0, t], hn (2k + phi4LadderOrder p) w_C(s) ≤ M^2`. The proven Markov/Chebyshev tail bound `norm_sq_sub_projOp_polyWindow_le` and ladder bound `hn_phi4PolyHam_le` give `phi4_window_residual_le_of_hn_moment` and the explicit `O((C + 1)^{-k} t)` cutoff rate. The time-dependent version `phi4_window_cutoff_rate_of_hn_moment_integral` integrates a bound `hn (2k + n) w_C(s) ≤ M(s)^2` over `[0, t]`. The return-probability corollary `phi4_window_return_prob_error_of_hn_moment_integral` gives the observable error `2 ‖x‖³` times the integral bound; `phi4_window_return_prob_error_of_hn_moment_bound` is its uniform-M case. *(`W2` DONE `2026-12-18`: `hn_polyWindow_le` and `phi4_window_hn_moment_bound` prove the uniform-in-`s` moment bound with `M² = (C+1)^(2k + phi4LadderOrder p) ‖x‖²`, and `phi4_window_return_prob_error_unconditional` removes the hypothesis.)* *(Pitfall: do NOT assert uniform convergence in operator norm `‖H_C - H‖` — `H` is unbounded, so decay only holds strongly/on finite-moment seeds!)*
- **Verify:** `lake build BookProof.Phi4.ChapterScalarWindows BookProof.Phi4.ChapterScalarSirkIntegration Work.Phi4Audit` exits `0`.

---

### `V3` — Taylor-Remainder Theorem & Live Rust-to-Lean Dyadic Certificate Checker (`G3`, `ChapterScalarCrtCertificate.lean` + `sm_defect.rs` → `ChapterScalarLiveCert.lean`)

- **Goal:** Eliminate the gap between exact `w(s) = V e^{sG} c` in Lean (`phi4_ieee_dyadic_crt_duhamel_return_bound`) and the finite-degree Taylor polynomial + remainder computed by Rust `sm_defect::amplitude_interval_terms`, and ingest an exported `phi4_dyadic_certificate_json` inside Lean so Lean kernel-checks live Rust runs (`C = 8, m = 4`, etc.).
- **Read first:**
  - [`BookProof/Phi4/ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean) (`phi4_ieee_dyadic_crt_duhamel_return_bound`, `phi4_rank2_dyadic_crt_return_certificate`, `phi4_horner_certInterval_duhamel_return_bound`, `crtSystem_3_5_7_11`)
  - [`BookProof/Sirk/ChapterSirkFinitePrecision.lean`](BookProof/Sirk/ChapterSirkFinitePrecision.lean) (`CertInterval`, `evalHorner`, `mem_evalHorner`, `observable_propagation_band`)
  - [`BookProof/Phi4/ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean) (pattern for kernel-checked `ℚ` matrices + `decide`/`norm_num`)
  - [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs) (`amplitude_interval_terms`, `DyadicRat`, `f64_to_dyadic`, `dyadic_matrix_json`, `dyadic_vector_json`, `phi4_dyadic_certificate_json`)
- **Edit:** [`BookProof/Phi4/ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean), new `` `BookProof/Phi4/ChapterScalarLiveCert.lean` `` (add import to [`BookProof.lean`](BookProof.lean) & [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean)), [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs) / [`../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs).
- **Implement in 2 steps:**
  1. `V3a` (`phi4_taylor_duhamel_return_bound` in `ChapterScalarCrtCertificate.lean`): Given finite-rank `w(s) = V (exp (s • G) c)`, its degree-`d` Taylor polynomial `p_d(s) = V (∑_{k ≤ d} (s^k / k!) • G^k c)`, explicit matrix-exponential remainder bound `‖w(s) - p_d(s)‖ ≤ rem_d(‖G‖, t) := (‖G‖ * t)^(d+1) / (d+1)! * exp (‖G‖ * t) * ‖V‖ * ‖c‖`, and rational/dyadic Horner interval enclosure of the analytical integral `∑_{k ≤ d} ... / (k + 1)`, compose with `phi4_horner_certInterval_duhamel_return_bound` + `phi4_ieee_dyadic_crt_duhamel_return_bound` to bound `|‖a_exact‖² - ‖a_crt‖²|` purely from `(p_d, rem_d)`.
  2. `V3b` (Rust exporter + Lean concrete certificate module): Add a thin formatter/binary helper (or test helper writing deterministic `ℚ` Lean literals `(m : ℚ) / 2 ^ e`) using `sm_defect::phi4_dyadic_certificate_json` for a canonical `C = 8, m = 4, t = 0.05` cell (plus the `C = 2, m = 2` baseline) into `BookProof/Phi4/ChapterScalarLiveCert.lean`, proving by `norm_num` / `decide` + `phi4_taylor_duhamel_return_bound` that `neumann_shift_margin < 1`, CRT recovery has zero error (`crtSystem` modulus chosen ≥ `2 * 2^K * |q| + 1`), and the live Rust return-probability interval encloses `‖⟪ψ, innerStoneFlow p t ψ⟫‖²`. *(Pitfall: `C = 8, m = 4` dyadic IEEE-754 mantissas can have `e ≤ 53`, exceeding `crtSystem_3_5_7_11.modulus = 1155`; either round outward to a coarse dyadic scale `K ≤ 8` OR instantiate `crtQuantComplex` with a larger prime-product `CrtSystem`, e.g., primes ≤ `53` for 64-bit dynamic range! Notice `phi4_ieee_dyadic_crt_duhamel_return_bound` already parameterizes over any `{k : ℕ} (sys : CrtSystem k)`.)*
- **Verify:**
  - `cd /home/leo/Projects/timepiece && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH" && lake build BookProof.Phi4.ChapterScalarCrtCertificate BookProof.Phi4.ChapterScalarLiveCert Work.Phi4Audit` exits `0`.
  - If any `#[test]` is added in `unfer/fock_sirk/tests/phi4_momentum_sirk.rs`, update the test count claims in `docs/PHI4_NUMERICAL_PLAN.md` (`"The N-test integration suite"`) & `docs/VERIFY_PHI4_MOMENTUM.md`, and verify `nix-shell -p python3 --run "python3 scripts/check-phi4-doc-counts.py"` exits `0`.

---

### `V4` — Strict `cadabra2-cli` Replay of §8b & Cross-Repo Verification (`G4`)

- **Goal:** Run the strict Cadabra2 engine gate (`cadabra2-cli`) against all 6 sections + §8b of `docs/phi4_momentum_nested.cdb` (already SymPy-verified on `2026-12-17`).
- **Status (`2026-12-17`): DONE.** `CADABRA_CLI="$PWD/.nix-roots/cadabra/bin/cadabra2-cli" bash scripts/verify_cdb_modules.sh --strict` reported `PASS 27  FAIL 0  UNAVAILABLE 0  NOTE 4`; a Python variable-shadowing bug in the convolution loop was fixed (`alpha_pair` / `beta_pair`), and the listed targeted Cargo, fixture, and doc-gate commands all passed.
- **Commands:**
  ```bash
  cd /home/leo/Projects/unfer && \
    bash scripts/verify_cdb_modules.sh --strict && \
    cargo test -p fock_sirk --release --lib sm_defect && \
    cargo test -p fock_sirk --release --test phi4_momentum_sirk && \
    nix-shell -p "python3.withPackages (p: [p.sympy])" --run "python3 scripts/gen-phi4-fixtures --check" && \
    nix-shell -p python3 --run "python3 scripts/check-phi4-doc-timings.py && python3 scripts/check-phi4-doc-counts.py"
  ```
- **Done criteria:** Update [`../unfer/docs/VERIFY_PHI4_MOMENTUM.md`](../unfer/docs/VERIFY_PHI4_MOMENTUM.md) with the observed `cadabra2-cli` `PASS / FAIL 0` summary (and note no `.cdb` edit is needed unless `cadabra2-cli` flags a syntax quirk).

---

## 4. Completed Baseline Reference (`P0`–`U6` DONE as of 2026-12-17)

- **`U1` (`2026-12-17` DONE, `ChapterScalarSpectralPvm.lean`):** `borelCalculus_exp_eq_stoneU`, `innerBorelCalculus_exp_eq_innerStoneFlow`, `outerBorelCalculus_exp_eq_outerStoneFlow`, `innerBorelCalculus_res_neg_one_eq`, `outerBorelCalculus_res_neg_one_eq`, `unboundedBorelDom`, `unboundedBorelApply`, `unboundedBorelApply_id`, `innerUnboundedBorel`, `outerUnboundedBorel`, `pvm_comm_of_comm_unitary`.
- **`U2` (`2026-12-17` DONE, `ChapterScalarOddGap.lean`, `ChapterScalarMomentumGap.lean`, `ChapterScalarFourierIntegral.lean`, `ChapterScalarSirkIntegration.lean`):** general-$(\lambda, v)$ `harmonic_lower_bound_odd`, `contGapOdd`, `contGapOdd_pos`, `momCont_inner_gap_odd`, `momCont_closure_floor_odd`; `momCont_closure_dispersion_wall_floor`, `momCont_closure_dispersion_wall_single_well`, `coreGrad_inner_eq_sum_momContGrad_norm_sq`, `dispersion_wall_floor_of_ball_mass`, `dispersion_wall_single_well_of_ball_mass`; `unitary_comm_cayley_of_comm_stoneU`, `fieldParityL2_comm_innerPvm`, `spatialParityL2_comm_innerPvm`, `outerFieldParity_comm_outerPvm`, `outerSpatialParity_comm_outerPvm`; and outer antilinear `outerConj` + `outerConj_outerStoneFlow`.
- **`U3` (`2026-12-17` DONE, `ChapterScalarSirkIntegration.lean`, `ChapterScalarMomRankTwo.lean`):** `phi4_sirk_numericalBall_error_bound`, `phi4_sirk_numericalRange_decay_bound`, `phi4_sirk_budget_nonGrowth`, `phi4_sirk_shifts_positive`, `phi4_sirk_restart_accumulation`, `phi4_window_singleTime_shiftInvert_tendsto`, `phi4_window_flow_error_bound`, `phi4_window_return_prob_error_bound`, `phi4_window_zero_leakage_of_mem_window`, and exact rational `MomRankTwo.{hWinSymQ_lowerBounded, res5RealQ_isRatShiftInvert, res5RealQ_opBound, phi4_rank2_uSirk_error_bound}`.
- **`U4` (`2026-12-17` DONE, `sm_defect.rs`, `ChapterScalarCrtCertificate.lean`):** `DyadicRat`, `f64_to_dyadic`, `dyadic_matrix_json`, `dyadic_vector_json`, `phi4_dyadic_certificate_json`; `dyadic_den_dvd_pow_two`, `crtSystem_3_5_7_11`, `phi4_ieee_dyadic_crt_duhamel_return_bound`, `phi4_rank2_dyadic_crt_return_certificate`, `phi4_horner_certInterval_duhamel_return_bound`.
- **`U5` & `U6` (`2026-12-17` DONE):** `phi4_momentum_nested.cdb` §8b (`R5.1`, `R5.2`, `R5.4`, SymPy `(0 = ok): 0`, SHA-256 `8bd40b2644044316b9b83136fe3942b21595658e53bff66c2ab9b7500daf8e7b`) + `25`-test `phi4_momentum_sirk.rs` (`euclidean_semigroup_real_shift_contraction_and_gap_ceiling`, `restarted_hashimoto_sirk_chaining_on_phi4_window`, `empirical_window_cutoff_tail_decay_matches_sweep_fixture`, `dyadic_rational_certificate_export_round_trip`, `export_live_certificate_cells`) + `Book/{Lambda4Scalar,ProofPlans}.lean` + `Work/Phi4Audit.lean`.

| Phase | Target | Outcome as of 2026-12-16..17 |
|---|---|---|
| `P0`–`P13`, `Q1`–`Q8` | Core `momContModel`, `S₃` rank-2, `Q1`–`Q5` Lean (`contGap`, `outerPvm` prerequisites, derived dispersion/leakage floors), `Q4`/`Q6`–`Q8` Cadabra/Rust | **DONE**: 41 checks, `conjugate_nested` + `amplitude_interval_terms` excluding 0 on both `λ` and `width_k`, `momentum_support_tolerance_sweep`. |
| `S1` (`R1`) | `ChapterScalarAmplitudeDefect.lean` + audit sync | **DONE (`2026-12-16`)**: `conjL2`, `innerHam_time_reversal_seed`, `duhamel_inner_eq(_all)`, `duhamel_state_error_bound`, `duhamel_signed_amplitude_bound`, `return_prob_error_of_amplitude_error`, `norm_sq_sub_of_orthogonality_defect`, `restarted_duhamel_state_error_bound`; registered in `BookProof.lean` & audited in `Work/Phi4Audit.lean`. |
| `S2` core (`R2`) | `ChapterPvmMeasure.Pvm.map`, `ChapterScalarSpectralPvm.lean` | **Core DONE (`2026-12-16`)**: `outerPvm`, `innerPvm`, `innerCayley_sub_one_injective`, `innerCayley_spectralMeasure_singleton_one_eq_zero`, `innerBorelCalculus_indep_at_one`, `not_mem_spectrum_cayley_of_coercive`, gap vanishing (`innerPvm_Iio_contGap_eq_zero`, `outerPvm_Iio_zero_eq_zero`, `outerPvm_Ioo_zero_contGap_eq_zero`), and `(outerPvm p).p {0} = vacuumProj` (`outerPvm_singleton_zero_eq_vacuumProj`). Stone-flow `borelCalculus` ID moves to `U1`. |
| `S3` core (`R3`) | `ChapterScalarSirkIntegration.lean` | **Core DONE (`2026-12-16`)**: `window_flow_tendsto`, `phi4_sirk_crouzeix_domain`, `phi4_sirk_error_bound_selfAdjoint` (`C = 1`), `phi4_sirk_error_bound_leaky`, `momCont_innerStoneFlow_eq_friedrichs`, `momCont_outerStoneFlow_eq_gammaBosonic` (`Γ(innerStoneFlow)`), `momCont_outer_purePow_return_amplitude`, and `momCont_outer_return_prob_error`. `ℚ` U-SIRK and quantitative `ε_win(C)` move to `U3`. |
| `S4` core (`R4`) | `ChapterScalarMomentumGap.lean`, `ChapterScalarOddGap.lean`, `ChapterScalarSirkIntegration.lean` | **Unit & outer flow DONE (`2026-12-16`)**: `dispersion_wall_combined_floor` + `single_well`, `39/64` odd floor lifted to full `clDom` (`unitMomCont_closure_floor_odd`), `fieldParityL2_comm_innerStoneFlow`, `spatialParityL2_comm_innerStoneFlow`, `outerFieldParity_comm_outerStoneFlow`, `outerSpatialParity_comm_outerStoneFlow`. General-$(\lambda, v)$ `clDom` odd gap, `Γ(conjL2)`, and `outerPvm` parity move to `U2`. |
| `S5.1` (`R5.3`) | `phi4_momentum_nested.cdb` §5b, `phi4_rank2_amplitude_bound.json`, `VERIFY_PHI4_MOMENTUM.md` | **DONE (`2026-12-16`)**: fixed `.H`→`.T` & downward `amp_floor` (`1846747/2500000000`, `654097/625000000`, `[9957696603/10000000000, 9999513983/10000000000]`), passing `gen-phi4-fixtures --only=amp --check` and `rank_two_signed_amplitude_bound_binds_the_full_action`. Remaining `.cdb` `R5.1`/`R5.2`/`R5.4` checks move to `U5`. |
| `R6a` & `ChapterScalarExchangeChain` (contrast) | `phi4_momentum_nested.cdb` §2b/§7/§7b, `ChapterScalarFourierIntegral.lean`, `ChapterScalarExchangeChain.lean` | **Contrast checks DONE**: classical localized-wall checks, continuous Mehler convolution contrast fixtures, and proof that naive outer exchange truncations are unbounded below (`packetExchangeFam_two_unbounded_below`); not part of `book.tex`'s decoupled-$(k,\varphi)$ theory. |
| `S7` Lean half & `R7`/`R9` | `ChapterScalarCrtCertificate.lean`, `sm_defect.rs`, `tests/phi4_momentum_sirk.rs`, `phi4_doc_timings.py`, `check-phi4-doc-counts.py` | **Lean & `R7`/`R9` DONE (`2026-12-16`)**: `neumann_inv_perturbation`, `dyadic_crt_exact_recovery`, `dyadic_crt_matrix_exact_recovery`, `phi4_crt_duhamel_return_bound`, `phi4_dyadic_crt_duhamel_return_bound`, 20-test Rust suite, `P₂ vs P₁²`, promoted `154.2 min` record; Rust dyadic export moves to `U4` and deferred `R8` probes move to `U6`. |
| Friedrichs + `Book/` sync (`2026-12-16`) | `ChapterSecondQuantizationFriedrichs.lean`, `BookProof.lean`, `Work/Phi4Audit.lean`, `Book/{SecondQuantizationEsa,Lambda4Scalar,FreeField,ProofPlans,SirkReliability,EuclideanMomentHierarchy,Glossary}.lean` | **DONE**: proved `(dΓ(h))_F = clExt (dΓ(h_F))` and `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on both `FockH` and `hbosonicFock` without boundedness or one-particle ESA (`sorry`-free, standard axioms only), audited & synced across the entire Verso book (`410` jobs, `8049` math snippets, `0` KaTeX failures). |
| Momentum constraint `P_tot = 0` + `DensityMix` (`2026-12-20`) | `BookProof/Phi4/ChapterScalarMomentumConstraint.lean`, `Work/ScalarMomentumConstraintAudit.lean`, `Book/{GaugeSymmetry,GribovAmbiguity,Lambda4Scalar,ProofPlans}.lean` | **DONE**: proved `momContTranslationU` / `outerTranslationU` Stone & PVM commutation (`momContTranslationU_comm_innerPvm`, `outerTranslationU_comm_outerPvm`), Dirac obstructions (`no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`), and finite-weight translation-averaged / position-diagonal ensembles (`DensityMix`, `translationMix`, `outerTranslationMix`, `heisenberg_preserves_translation_invariant`, `translationMix_return_amplitude_eq`), explicitly keeping the continuous-$L^2$ non-trace-class literal $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ boundary; all 17 `#print axioms` checks in `Work/ScalarMomentumConstraintAudit.lean` use `[propext, Classical.choice, Quot.sound]` only. |

---

## 5. Next Atomic Work Order (`W1`–`W5`)

These five modular tasks close the remaining residual hypotheses (`W1`–`W3`) and integrate the low-$\lambda$ perturbation theory & commutator isomorphism cross-check (`W4`–`W5`). `W2`, `W4` (including the general-`K` Dyson remainder), and `W5` are DONE; `W1` and `W3` are partially done with the residuals recorded below. Follow all Execution Rules from §3 (`≤ 100` chars/line, explicit `lake build BookProof.Phi4.* Work.Phi4Audit`, zero `sorry`, atomic doc-count updates).

### `W1` — Unbounded-Spectrum Half-Plane Complex-Shift SIRK Rate (`ChapterScalarSirkIntegration.lean`)

- **Partial DONE (`2026-12-18`, audited):** `phi4_flowSymbol_leftHalfPlane_taylor_bound` and `phi4_sirk_apriori_leftHalfPlane_decay` cover discs inside `Re z < 0` with majorant `exp(-t γ) / R^n` (no `exp(t/(‖c‖-R))` blow-up).
- **Negative boundary DONE (`2026-12-23`, audited):** `phi4_flowSymbol_eq_exp`, `phi4_flowSymbol_unbounded_near_zero`, and `phi4_flowSymbol_no_holomorphic_extension` show the symbol is unbounded near `0` and has no holomorphic extension through `0`.  Hence the residual tail cannot be closed by a single Taylor disc.
- **Positive spectral-tail boundary DONE (`2026-12-23`, audited):** `phi4_spectralPoint` defines the shift-invert spectral point `z(E) = (i γ - E)⁻¹`; `phi4_flowSymbol_spectralPoint` evaluates the symbol there, `phi4_flowSymbol_spectral_tail_norm` gives norm `exp(-t (E + γ))`, `phi4_flowSymbol_spectral_tail_le` bounds the nonnegative spectral tail by `exp(-t γ)`, and `phi4_flowSymbol_spectral_tail_small` shows the symbol norm tends to `0` as `E → ∞`.  The unbounded near-zero behavior is therefore not along the physical spectral arc.
- **Vector-dependent spectral-tail integral DONE (`2026-12-23`, audited):** `phi4_spectral_tail_integral_le` shows that, for positive time and nonnegative shift, the integral of the squared arc symbol over the inner spectral-measure tail `{E ≥ M'}` of any vector `x` is at most `η² ‖x‖²` once `M'` exceeds the scalar tail threshold.  The scalar tail is now lifted to a measure-level vector bound.
- **Compact-window left-half-plane disc DONE (`2026-12-23`, audited):** `phi4_spectralPoint_window_disc` shows that the spectral arc over a compact energy window `[μ, M]` (`0 < μ ≤ M`) lies in one disc `ball (-A) R` inside `Re z < 0`, with explicit `A = (M² + γ² + 1)/μ³` and `R = A - 1/(2Aμ²)`; `phi4_spectralPoint_window_taylor_bound` combines this with `phi4_flowSymbol_leftHalfPlane_taylor_bound` to give the window coefficient bound `exp(-t γ)/R^n`, and `phi4_spectralPoint_re`, `phi4_spectralPoint_norm_sq`, and `phi4_spectralPoint_re_neg` record the arc point formulas.
- **Compact-window Taylor remainder DONE (`2026-12-23`, audited):** `analytic_taylor_remainder_le` proves the general Cauchy-based remainder bound `M (r/R)^N/(1-r/R)` from a coefficient majorant on `ball c R`; `phi4_spectralPoint_window_inner_radius` provides the uniform inner radius `R0 = A - 1/(2Aμ²) - 1/(16A³μ⁴) < R` containing every spectral point over `[μ, M]`; and `phi4_spectralPoint_window_taylor_remainder` combines them into the explicit compact-window `N`-term Taylor remainder bound `exp(-tγ)(R0/R)^N/(1-R0/R)` for `phi4_flowSymbol`.
- **Operator-level spectral flow-error split DONE (`2026-12-23`, audited):** `phi4_spectral_flow_error_split` combines the compact-window Taylor remainder with `phi4_spectral_tail_integral_le` over the full inner spectral measure `Set.Ici (contGap p)`.  For any vector `x` and error level `η`, it produces a threshold `M > contGap p` and, for every `N`, bounds the integrated squared error between `phi4_flowSymbol` at the spectral point and its `N`-term Taylor polynomial at `-A` by `(δ² + 2η² + 2P²) ‖x‖²`, where `δ = exp(-tγ)(R0/R)^N/(1-R0/R)` and the tail polynomial is controlled by `P = exp(-tγ) ∑_{n<N} ((A + 1/M)/R)^n`.  The essential-singularity tail at `z = 0` is handled by the spectral tail, not by a single disc.
- **Tail-truncated spectral approximation DONE (`2026-12-23`, audited):** `phi4_spectral_flow_error_truncated` replaces the Taylor polynomial by zero on the tail, removing the growing `P` term of the split and bounding the integrated squared error by `(δ² + η²) ‖x‖²` with `δ = exp(-tγ)(R0/R)^N/(1-R0/R)`.  `phi4_spectral_flow_error_rate` then shows that for every target error `ε > 0` there exist `M > contGap p` and `N` with integral error at most `ε ‖x‖`.
- **Operator-level spectral rate DONE (`2026-12-24`, audited):** `phi4_innerEnergyCLM` gives the bounded Borel spectral calculus of the inner Hamiltonian on energy symbols; `phi4_norm_sq_innerEnergyCLM` proves `‖f(A) x‖² = ∫ ‖f E‖² dμ_x(E)`; `phi4_targetSymbol`, `phi4_taylorSymbol` and their bounds feed the rate into `phi4_spectral_operator_rate`, which gives `‖F_t x - P_{M,N} x‖ ≤ ε ‖x‖` for the spectral operators at a suitable `M > contGap p` and `N`.
- **Hashimoto shift-invert assembly DONE (`2026-12-24`, audited):** `phi4_resolventSymbol_innerEnergyCLM` identifies the energy symbol `E ↦ (E - iγ)⁻¹` with the Hashimoto resolvent `resCLM γ`, and `phi4_spectralPoint_innerEnergyCLM` identifies the spectral-point symbol `E ↦ (iγ - E)⁻¹` with `-resCLM γ`.  Hence the truncated Taylor polynomial in `z(E)` is a polynomial in the Hashimoto shift-invert `resCLM γ`.
- **Residual Goal:** Assemble the truncated Taylor-polynomial operator as an explicit finite rational family `(∑ α_j (iγ_j - A)⁻¹)` (including multi-shift rational functions), combine it with the compressed Crouzeix SIRK error bound, and derive the resulting `q`-dependent decay rate with no `exp(t/(‖c‖-R))` blow-up.
- **Read first:** [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean) (`phi4_flowSymbol`, `phi4_flowSymbol_taylor_bound`, `phi4_sirk_apriori_complexShift_decay`), [`BookProof/Sirk/ChapterSirkSpectralGeometry.lean`](BookProof/Sirk/ChapterSirkSpectralGeometry.lean), [`BookProof/Phi4/ChapterScalarInnerSpectral.lean`](BookProof/Phi4/ChapterScalarInnerSpectral.lean).
- **Approach:** Replace the single power series around `c` (whose radius stops at `z = 0`) either by (a) bounding the compressed Crouzeix polynomial/rational best approximation error directly on the spectral half-line `{ -i t E : E ≥ contGap p }` transformed by Hashimoto's rational family `(∑ α_j (iγ_j - E)⁻¹)` (Faber/Cauchy contour on a shifted left half-plane `Re(z) ≤ -c_0` mapped into `D`), OR (b) proving an explicit multi-shift rational envelope `sup_{E ≥ μ} |e^{-itE} - r_m(E)|` from the physical shifts `γ_j > 0` without passing through a disc centered near `0`.
- **Verify:** `lake build BookProof.Phi4.ChapterScalarSirkIntegration Work.Phi4Audit` exits `0`.

### `W2` — Unconditional A-Priori Hermite Weighted Moment Bound on `w_C` (`ChapterScalarWindows.lean` + `SirkIntegration.lean`)

- **Goal:** Remove the explicit hypothesis `∀ s ∈ [0, t], hn (2k + phi4LadderOrder p) (w_C s) ≤ M^2` from `phi4_window_cutoff_rate_of_hn_moment_bound` / `phi4_window_return_prob_error_of_hn_moment_bound` for seeds `x ∈ polyGaussCore`.
- **Read first:** [`BookProof/Phi4/ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean) (`polyWindow`, `hn_phi4PolyHam_le`, `totalDegree_innerHam_poly_le`), [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean) (`phi4_window_residual_le_of_hn_moment`, `phi4_window_cutoff_rate_of_hn_moment_bound`).
- **Approach (superseded 2026-12-30):** The earlier plan proposed a same-index commutator estimate `|⟪v, [(N_tot + 1)^k, P_C H P_C] v⟫| ≤ K(p, k) ⟪v, (N_tot + 1)^{k + r} v⟫` and Grönwall closure. That closure is **false**: the Hermite ladder operators raise the degree with coefficients growing in `C`, so no `C`-uniform estimate `√(hn m (T_C v)) ≤ K √(hn m v)` at a fixed index exists. The valid route is now the conditional reduction chain in `ChapterScalarSirkIntegration.lean` (see §6 `X2` and §7): close the single full Stone-flow moment input `G-X2-1`, then deduce the `C`-uniform window moment bound and the `O((C+1)^{-k} t)` rate.
- **Verify:** `lake build BookProof.Phi4.ChapterScalarWindows BookProof.Phi4.ChapterScalarSirkIntegration Work.Phi4Audit` exits `0`.

### `W3` — Matrix-Level Live Certificate Verifier (`ChapterScalarLiveCert.lean` + `sm_defect.rs`)

- **Goal:** Discharge the remaining hypothesis assumptions (`hre_eq`, `him_eq`, `hrem`, `hcharge : η_duh + rem ≤ c8_duh`) in `live_c2m2_return_certificate` and `live_c8m4_return_certificate` (`ChapterScalarLiveCert.lean`) directly from the exported dyadic `(V, HV, G, c)` matrices.
- **Read first:** [`BookProof/Phi4/ChapterScalarLiveCert.lean`](BookProof/Phi4/ChapterScalarLiveCert.lean), [`BookProof/Phi4/ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean), [`BookProof/Phi4/ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean) (`phi4_taylor_duhamel_return_bound`), [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs).
- **Approach:** Have `export_live_certificate_cells` (or a dedicated Lean generator helper) also emit the sparse/dense dyadic `ℚ` representations of `(V, HV, G, c)`, bilinear Taylor polynomial coefficients `∑_{k≤d} (t^k / k!) ...`, and `‖V‖, ‖G‖, ‖c‖` upper bounds; then evaluate `phi4_taylor_duhamel_return_bound` inside Lean by `norm_num` / matrix multiplication in `ℚ[i]` on `c2m2` (`11 × 2`) and `c8m4` (`182 × 4`).
- **Partial progress (`2026-12-18`):** `BookProof/Phi4/ChapterScalarLiveMatrix.lean` transcribes the exported `(V, HV, G, c)` data for both cells into exact `ℚ[i]`; defines `taylorPoly`, `qdot`, `taylorAmp`, `normSqQI`, `frobSqVec`, and `frobSq`; proves `c2_taylor_amp_export_bound` (degree 6, `≤ 1/10^10`) and `c8_taylor_amp_export_bound` (degree 8, `≤ 1/10^6`); proves `c2_matrix_data_bounds` / `c8_matrix_data_bounds` (orthonormality defect and Frobenius bounds) by `decide +kernel`; proves the matrix operator-norm bounds `c2G_linfty_le` (`≤ 20`) and `c8G_linfty_le` (`≤ 30`); and proves the matrix Taylor-remainder bound `matrix_taylor_amp_remainder_bound` with concrete exponential-to-Taylor amplitude bounds `c2_matrix_taylor_amp_remainder_bound` (`≤ 1/10^7`) and `c8_matrix_taylor_amp_remainder_bound` (`≤ 3/1000`); it further proves the finite-matrix exponential-amplitude export bounds `c2_matrix_exp_amp_export_bound` (`≤ 501/5·10^9`) and `c8_matrix_exp_amp_export_bound` (`≤ 1501/5·10^5`), and shows both are strictly below the exported Duhamel constants (`c2_matrix_exp_amp_export_lt_duh`, `c8_matrix_exp_amp_export_lt_duh`); it weakens the certificate remainder hypothesis to the endpoint bound, proves the exact-Stone-flow variants (`live_cell_return_interval_of_innerStoneFlow`, `live_c2m2_return_certificate_of_innerStoneFlow`, `live_c8m4_return_certificate_of_innerStoneFlow`), where `hcharge` reduces to `rem ≤ B`, and proves the concrete vector-valued Taylor remainder bounds `c2_matrix_taylor_vec_remainder_bound` (`≤ 1/50·10^6`) and `c8_matrix_taylor_vec_remainder_bound` (`≤ 1/1000`) below the Duhamel constants (`c2_matrix_taylor_vec_remainder_lt_duh`, `c8_matrix_taylor_vec_remainder_lt_duh`); it further proves `matrixExpVec_hasDerivAt`, `innerStoneFlow_eq_of_orbit`, and `innerStoneFlow_embedding` for an isometric finite-subspace embedding `FiniteSubspaceEmbedding p G` intertwining `-i H` with `G`, with corollaries `live_c2m2_return_certificate_of_embedding` and `live_c8m4_return_certificate_of_embedding` discharging `hψdom`; it also proves the finite leakage bounds `c2_leakage_frob_bound` (`≤ 787`), `c8_leakage_frob_bound` (`≤ 3003`), `c2_leakage_linfty_le` (`≤ 40`), and `c8_leakage_linfty_le` (`≤ 110`) on `HV - V G`; audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-19`):** kernel-checks the flow-relevant intertwining defect `(-i) HV - V G` via `c2IntertwineDefect_frob_bound` (`≤ 311`), `c8IntertwineDefect_frob_bound` (`≤ 1623`), `c2IntertwineDefect_linfty_le` (`≤ 25`), and `c8IntertwineDefect_linfty_le` (`≤ 81`); adds `matrixExpVec_norm_le`, the approximate embedding structure `ApproxFiniteSubspaceEmbedding p G` with an explicit defect, `FiniteSubspaceEmbedding.toApprox`, and `approxFiniteSubspaceEmbedding_residual_le`, which bounds the finite-orbit residual by the defect times the exponential norm factor; proves `approxFiniteSubspaceEmbedding_flow_error_le` bounding the exact inner Stone flow against `J (matrixExpVec G c t)` by `η t (1 + ‖G‖ |t| exp (‖G‖ |t|)) ‖c‖`, plus the approximate-embedding certificate corollaries `live_c2m2_return_certificate_of_approxEmbedding` and `live_c8m4_return_certificate_of_approxEmbedding`.  The exact rank-two orbit now also supplies a concrete approximate embedding: `unitParams`, `momContModel_unitParams`, and `momRankTwoEmbedding : ApproxFiniteSubspaceEmbedding unitParams generator` with `normFactor = 24` and defect `≤ 40 * ‖v‖` (`norm_synthesize_VmatC_sq_le`, `norm_synthesize_defectC_sq_le`, `momRankTwoCLM_norm_le`, `momRankTwo_intertwines_le`); audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-19`):** constructs concrete approximate embeddings for the exported `c2G` and `c8G` supports. `c2SupportRow`/`c2SupportOcc` (5 rows) and `c8SupportRow`/`c8SupportOcc` (70 rows) transcribe the nonzero `V` support in the Rust `BTreeSet` order into normalized product Hermite functions `hermiteMvLp`; `c2Jlin`/`c8Jlin` embed the finite coefficient spaces into `L²(ℝ⁴)` with `normFactor = 10` and `280`, and `c2ApproxEmbedding : ApproxFiniteSubspaceEmbedding unitParams c2G` and `c8ApproxEmbedding : ApproxFiniteSubspaceEmbedding unitParams c8G` carry the finite-dimensional operator-norm defects `c2Defect` and `c8Defect`; the support Gram bounds later tighten their norm factors from `10`/`280` to `2`/`3` (`c2JCLM_norm_le_two`, `c8JCLM_norm_le_three`). Audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-19`):** proves the `C = 2` support Gram defect `≤ 1/10^15` (`c2GramEntry_norm_le`, `c2SuppGram_sub_one_apply`, `c2SuppGram_eq_mul`), the approximate isometry `‖⟪c2JCLM x, c2JCLM y⟫_ℂ - star x ⬝ᵥ y‖ ≤ 4·10^-15 ‖x‖ ‖y‖` (`inner_c2Jlin`, `c2JCLM_inner_close`), and the matrix-Taylor inner-product export bound `≤ 3/10^10` (`c2_matrixTaylorVec_norm_le`, `c2JCLM_matrixTaylor_inner_export_bound`). Adds the approximate inner-product enclosure `live_cell_return_interval_of_innerStoneFlow_approx` and the concrete `C = 2` corollary `live_c2m2_return_certificate_of_matrixTaylor`, which absorbs the `3/10^10` endpoint error into the Duhamel budget and does not claim exact CRT equality. Audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-19`):** proves the analogous `C = 8` support Gram bounds: `c8GramEntry_norm_le` (`≤ 1/10^14`, via `c8SupportKey_injective` and `c8SupportOcc_injective`), `c8SuppGram_sub_one_apply`, `c8SuppGram_eq_mul`, `inner_c8Jlin`, and `c8JCLM_inner_close` (`≤ 16·10^-14 ‖x‖ ‖y‖`); derives the tight norm bound `c8JCLM_norm_le_three` (`‖c8JCLM v‖ ≤ 3 ‖v‖`) and `c2JCLM_norm_le_two` (`‖c2JCLM v‖ ≤ 2 ‖v‖`), `c8_matrixTaylorVec_norm_le` (`≤ 13`), and `c8JCLM_matrixTaylor_inner_export_bound` (`≤ 3/10^6`), and adds the concrete `C = 8` corollary `live_c8m4_return_certificate_of_matrixTaylor` with embedded Taylor remainder `3/1000`. Audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-19`):** extends the signed Duhamel chain to near-real seeds: `duhamel_signed_amplitude_bound_near` (`‖conjL2 4 ψ - ψ‖ ≤ ε`, mismatch charge `ε ∫₀ᵗ ‖r s‖ ds`), `phi4_taylor_duhamel_return_bound_near`, and the abstract enclosure `live_cell_return_interval_near_approx` accepting a signed charge and endpoint approximation `δ` without exact conjugation symmetry; audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-20`):** adds the concrete matrix-path Duhamel data `c2MatrixPath`/`c2MatrixResidual` and `c8MatrixPath`/`c8MatrixResidual` with their zero-time, derivative, and continuity lemmas, plus the signed-charge quantities `c2MatrixCharge`/`c8MatrixCharge`. The near-real corollaries `live_c2m2_return_certificate_of_matrixTaylor_near` and `live_c8m4_return_certificate_of_matrixTaylor_near` instantiate `live_cell_return_interval_near_approx`, discharge the endpoint approximation `δ` with `c2JCLM_matrixTaylor_inner_export_bound`/`c8JCLM_matrixTaylor_inner_export_bound`, and leave only the explicit signed Duhamel charge as a hypothesis. Audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-20`):** adds the generic embedded-orbit path `approxOrbitPath`, residual `approxOrbitResidual`, and signed charge `approxOrbitCharge` with continuity lemmas, the uniform orbit bound `matrixExpVec_norm_le_of_mem_Icc`, the residual norm bound `approxOrbitResidual_norm_le`, and the elementary charge estimate `approxOrbitCharge_le` (`M R t + R² t² + ε R t`). Instantiates these for `c2`/`c8` as `c2OrbitNormBound`/`c8OrbitNormBound`, `c2MatrixCharge_le_defect`/`c8MatrixCharge_le_defect`, and the defect-budget certificate corollaries `live_c2m2_return_certificate_of_matrixTaylor_defect`/`live_c8m4_return_certificate_of_matrixTaylor_defect`; audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-20`):** reconstructs the full `HV` row spaces: `c2FullOcc` (25 rows) and `c8FullOcc` (182 rows) close the cutoff-`2`/cutoff-8 windows under the degree-`+4` Hamiltonian shifts in the Rust `BTreeSet` order. Adds the orthonormal Hermite-span embedding `hermiteSpanCLM`, its norm and matrix-vector bounds (`hermiteSpanCLM_norm_sq`, `hermiteSpanCLM_norm_le`, `hermiteSpanCLM_mulVec_norm_le`), the concrete full embeddings `c2FullCLM`/`c8FullCLM`, and proofs that the existing support embeddings restrict to them (`c2JCLM_eq_full`, `c8JCLM_eq_full`). Proves `c2Defect_le_of_image` and `c8Defect_le_of_image`: if the image mismatch `‖(-i) H J v - Full((-i) HV v)‖ ≤ η ‖v‖`, then `c2Defect ≤ η + 25` and `c8Defect ≤ η + 81`. Audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-20`):** connects the image-mismatch hypothesis to the live certificates: `c2MatrixCharge_le_image_defect`/`c8MatrixCharge_le_image_defect` bound the signed Duhamel charge by the orbit bound with `η + 25` / `η + 81`, and `live_c2m2_return_certificate_of_matrixTaylor_image`/`live_c8m4_return_certificate_of_matrixTaylor_image` prove the near-real probability enclosure from the image-mismatch bound plus the corresponding explicit scalar budget. Audited in `Work/Phi4Audit.lean`.
- **Additional progress (`2026-12-22`):** proves the sharp signed-charge certificate in `BookProof/Phi4/ChapterScalarLiveCharge.lean`: `c2MatrixCharge_le_sharp` (`(1/100)·(18505140130173/250000000000000) + (1/100)^2·(515064442499929/200000000000000) + ε·(1/100)·(2263/1000+173/10000000)`) and `c8MatrixCharge_le_sharp` (`(1/20)·(1026269880473/30000000000000) + (1/20)^2·(3829473050263788541/5040000000000000000) + ε·(1/20)·(153548381/120000000+204431/100000000)`). The proof uses the residual polynomial majorants `c2Rpoly`/`c8Rpoly`, exact single/double residual integrals (`integral_tri_c2Rpoly`, `integral_tri_c8Rpoly`), and the main pointwise bound integrals (`integral_c2MainBound`, `integral_c8MainBound`). The degree-10 `c8` Taylor endpoint is kernel-checked (`c8_taylor_amp_export_bound10` with coordinate error `≤ 6/10^10`, vector remainder `≤ 1/50000`, endpoint error `≤ 2/10^9`). The wrappers `live_c2m2_return_certificate_sharp` (`ε ≤ 1/100`) and `live_c8m4_return_certificate_degree10` (`ε ≤ 1/250`) discharge the explicit Duhamel budgets; `c2_seed_near_real` and `c8_seed_near_real` prove the seed mismatch bounds from the support coefficients (`decide +kernel` on imaginary-part squares), and `live_c2m2_return_certificate_seed`/`live_c8m4_return_certificate_seed` remove the `hψ` hypothesis. The seed norm bounds are now also proved: `c8JCLM_seed_norm_le` (`‖c8JCLM seed‖ ≤ 1`, exact kernel rational sum) and `c2JCLM_seed_norm_le_two` (`≤ 2`; the exported `c2` seed squared support norm exceeds `1` by about `2·10^-16`, so `‖JCLM seed‖ ≤ 1` is false). The generalized `live_cell_return_interval_near_approx_norm` and `live_c2m2_return_certificate_sharp_norm` allow the `c2` norm factor `2` within the budget slack, so both seed wrappers `live_c2m2_return_certificate_seed` and `live_c8m4_return_certificate_seed` now have no remaining hypotheses. All new `LiveMatrix` declarations are audited in `Work/Phi4Audit.lean` with only `propext`, `Classical.choice`, and `Quot.sound`.
- **Residual:** the image-mismatch bounds are DONE (`c2_image_mismatch_le` with `3/250000`, `c8_image_mismatch_le` with `281/1000000`; kernel-checked direct and sparse row/column certificates), and the corrected endpoints `c2TaylorEndpoint`/`c8TaylorEndpoint` give the exact endpoint inner products. The sharp signed-charge certificate now replaces the coarse `η + 25`/`η + 81` defect bounds and fits both Duhamel budgets `c2_duh`/`c8_duh`; the near-real seed mismatch `hψ` is discharged for the exported seeds (`c2_seed_near_real`, `c8_seed_near_real`), and the seed norm bounds are discharged too (`c8JCLM_seed_norm_le` gives `‖seed‖ ≤ 1`; the `c2` seed norm is slightly above `1`, so `c2JCLM_seed_norm_le_two` gives the budget-absorbing bound `≤ 2`); the `c2ApproxEmbedding`/`c8ApproxEmbedding` norm factors are `2`/`3` (`c2JCLM_norm_le_two`, `c8JCLM_norm_le_three`), and the concrete `C = 2` certificate uses the tightened factor `2`. The exported `duhamel_bound` is an amplitude-cancellation bound, not a state-norm flow-error bound, so a sharper Lean certificate must use `duhamel_signed_amplitude_bound` or its near-real extension `duhamel_signed_amplitude_bound_near` (which allows `‖conjL2 4 ψ - ψ‖ ≤ ε` and adds the mismatch charge `ε ∫₀ᵗ ‖r s‖ ds`); this is now threaded into `phi4_taylor_duhamel_return_bound_near`, the abstract enclosure `live_cell_return_interval_near_approx`, and the concrete matrix-path near-real corollaries `live_c2m2_return_certificate_of_matrixTaylor_near`/`live_c8m4_return_certificate_of_matrixTaylor_near`, which accept a signed charge and endpoint approximation `δ` without exact conjugation symmetry.
- **Verify:** `lake build BookProof.Phi4.ChapterScalarLiveMatrix BookProof.Phi4.ChapterScalarLiveCert Work.Phi4Audit` exits `0`.

### `W4` — Inner-to-Outer Commutator Isomorphism & Low-λ Dyson Remainder in Lean (`ChapterScalarSectorOps.lean` + `ChapterScalarPerturbation.lean`)

- **Goal:** Formalize the exact Lie-algebra homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])` on `hbosonicFock` core vectors (contrasting with `dΓ(A) dΓ(B) ≠ dΓ(AB)` already witnessed numerically on 2/3-particle states) and derive the low-$\lambda$ Dyson interaction-picture factorization & $O(\lambda^{k+1})$ remainder bound for $h_{\mathrm{cont}}(\lambda) = h_0 + \lambda V$.
- **Read first:** [`BookProof/Phi4/ChapterScalarSectorOps.lean`](BookProof/Phi4/ChapterScalarSectorOps.lean), [`BookProof/ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean), [`BookProof/Phi4/ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean), [`BookProof/Phi4/ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean).
- **Implement in 2 lemmas/modules:**
  1. `dGamma_comm_eq_comm_dGamma` (`ChapterScalarSectorOps.lean`): for core operators `A, B` preserving the Hermite-Gaussian core, prove `dΓ(A) (dΓ(B) Φ) - dΓ(B) (dΓ(A) Φ) = dΓ(A B - B A) Φ` on every finite-particle `hbosonicFock` vector `Φ` (the cross terms `(A ⊗ I)(I ⊗ B)` cancel pairwise across particles!), and deduce nested BCH commutators and interaction-picture conjugation `outerStoneFlow p₀ (-s) ∘ dΓ(V) ∘ outerStoneFlow p₀ s = dΓ(V_I(s))`.
  2. `phi4_dyson_remainder_bound` (`ChapterScalarPerturbation.lean`, imported in `BookProof.lean` & `Work/Phi4Audit.lean`): via Duhamel iteration on $U(\lambda, t) - U_0(t) - \dots - \lambda^K U^{(K)}(t)$ for `h_0 + λ V` on finite-moment core states, prove exact $O(\lambda^{K+1} t^{K+1})$ amplitude/return error bounds and the 2-particle identity $U_2^{(1)}(t) = U_1^{(0)}(t)\vee U_1^{(1)}(t) + U_1^{(1)}(t)\vee U_1^{(0)}(t)$ (explaining $U_2^{(1)}(|0,0\rangle \to |4,4\rangle) \neq 0$ even though $\langle 4,4| d\Gamma(V) |0,0\rangle = 0$).
- **Verify:** `lake build BookProof.Phi4.ChapterScalarSectorOps BookProof.Phi4.ChapterScalarPerturbation Work.Phi4Audit` exits `0`.

### `W5` — Cadabra2 §8c & Rust Regression Promotion for Perturbation-vs-SIRK (`phi4_momentum_nested.cdb` + `phi4_momentum_sirk.rs`) — DONE `2026-12-18`

- **Goal:** Promote the exact algebraic identities and low-$\lambda$ vs SIRK checks of [`../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs`](../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs) into both Cadabra2 (`§8c`) and the Rust regression suite (`phi4_momentum_sirk.rs`).
- **Read first:** [`../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs`](../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs), [`../unfer/docs/phi4_momentum_nested.cdb`](../unfer/docs/phi4_momentum_nested.cdb), [`../unfer/scripts/check-phi4-doc-counts.py`](../unfer/scripts/check-phi4-doc-counts.py).
- **Implement:**
  1. `W5a` (`.cdb` §8c): encode exact `(0 = ok): 0` SymPy/Cadabra2 checks for: `[dΓ(h₀), dΓ(V)] - dΓ([h₀, V]) = 0` vs `dΓ(h₀)dΓ(V) - dΓ(h₀ V) ≠ 0` on 2-particle states, `<4,0,0,0| V |0,0,0,0> = √6/2`, `<5,0,0,0| V |1,0,0,0> = √30/2`, `<0,4| dΓ(V) |0,0> = √3`, `<4,4| dΓ(V) |0,0> = 0`, and first-order $t$-expansion $U_2^{(1)}(|0,0\rangle \to |4,4\rangle)$ via $H_0^2 \cdot V$. Re-hash `.cdb` and verify strict `cadabra2-cli` pass (`FAIL 0`).
  2. `W5b` (Rust test): add a fast deterministic `#[test]` in `phi4_momentum_sirk.rs` checking `[dΓ(h₀), dΓ(V)] = dΓ([h₀, V])`, `PT1`/`PT2` asymptotic `100×`/`1000×` scaling, `U₂^(1)(|0,0⟩→|4,4⟩) = 2 A₁^(0) A₁^(1)`, and SIRK dominance + `amplitude_interval_terms` certification at $\lambda = 1.0$; atomically update test counts in `docs/PHI4_NUMERICAL_PLAN.md` & `docs/VERIFY_PHI4_MOMENTUM.md`.
- **Verify:** `bash scripts/verify_cdb_modules.sh --strict`, `cargo test -p fock_sirk --release --test phi4_momentum_sirk`, and `python3 scripts/check-phi4-doc-counts.py` all exit `0`.

---

## 6. Next Atomic Work Order (2026-12-25 Audit: `X1`–`X5`)

Auditing the live `2026-12-25` Lean and Rust trees confirms that existence/uniqueness of `momContModel p` and $d\Gamma(h_{\mathrm{cont}})$ are complete, `W3` is unconditionally closed for both exported return-channel seeds (`live_c2m2_return_certificate_seed`, `live_c8m4_return_certificate_seed`), and `IF1`–`IF5` / `IA1`–`IA5` / `IN1`–`IN5` are landed (`verify_cdb_modules.sh --strict`: `PASS 40, FAIL 0`). It also exposed two concrete gaps in `W1`/`W2` plus three high-leverage follow-ups across `timepiece` and `unfer`:

| ID | Target files | Exact deliverable & acceptance criterion |
|---|---|---|
| **`X1`** | [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean) | **Unitary complex-shift SIRK rate:** Symbol fix DONE: `phi4_flowSymbol` is now the true unitary symbol `exp(tγ + i t/z)` (the old Euclidean symbol is `phi4_euclideanFlowSymbol`); `phi4_flowSymbol_spectralPoint`, lower-half-plane bound, vector spectral tail, Chebyshev tail, multi-shift rational resolvent identities, Crouzeix compressed error bound, and `phi4_unitaryTaylorSymbol` / `phi4_hashimotoTaylorOperator` are proved (2026-12-25). **OPEN `G-X1-1`:** no theorem in `./` connects `phi4_hashimotoTaylorOperator p t γ A N` (or a finite multi-shift rational family) to `innerStoneFlow p t` with an explicit unitary-error rate, so the end-to-end decaying SIRK rate is not yet assembled; see §7.3. |
| **`X2`** | [`BookProof/Phi4/ChapterScalarSirkIntegration.lean`](BookProof/Phi4/ChapterScalarSirkIntegration.lean), [`BookProof/Phi4/ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean), [`BookProof/Phi4/ChapterScalarPerturbation.lean`](BookProof/Phi4/ChapterScalarPerturbation.lean) | **C-independent full Stone-flow moment bound at order `2k + 2L` (`G-X2-1`):** Reduction chain DONE 2026-12-30: `phi4_window_residual_le_of_hn_moment`, `projected_defect_le_of_hn_moment`, `phi4_window_boundary_band_bound`, `phi4_window_hn_moment_bound_of_full_moment`, `phi4_window_cutoff_rate_of_full_moment`, and `phi4_window_trajectory_tendsto` reduce every conditional branch to `∀ s ∈ [0,t], hn (2k + 2L) ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (M^2)` with `M` independent of `C`. **OPEN:** no unconditional proof of that full bound exists in `./`; `H` has no `∂_k`, so `Dom(H^j)` plus translation `k`-moments do not control `k`-Hermite derivatives. Static coercivity / same-index generator estimates are false, and the Taylor majorant diverges for `t > 0`; see §7.2. |
| **`X3`** | [`BookProof/Phi4/ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean), [`BookProof/Phi4/ChapterScalarInInFrgLiveCert.lean`](BookProof/Phi4/ChapterScalarInInFrgLiveCert.lean), [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs) | **Extend zero-hypothesis `W3` live certification:** (**`X3a`**) Prove a two-seed transition-amplitude Duhamel theorem in Lean + implement Rust `sm_defect::transition_amplitude_interval_terms` (evolving both `w_i(s) ≈ e^{-isH} ψ_i` and `w_f(t-s) ≈ J e^{-i(t-s)H} ψ_f`) to certify off-diagonal channels (`0->4`, `1->5`, `|0,0⟩->sym|0,4⟩`, `|0,0⟩->|4,4⟩`) in `phi4_perturbation_sirk.rs` and `phi4_momentum_sirk.rs`. (**`X3b` matrix layer DONE 2026-12-25:** `ChapterScalarInInFrgLiveMatrix.lean` kernel-checks the exported `κ = 1` / `κ = 0` Krylov matrices (`G`, `c`, `F`) against the dyadic expectation and shift constants to `10⁻⁸` and `2·10⁻⁸`; the `κ = 0` residual-path bound `momContRegCS_zero_field_expectation_error_le_residual` and the shift wrapper `momContRegCS_field_shift_formDomain_zero_error_le_residual` now replace the state-error hypotheses of `momContRegCS_field_shift_formDomain_zero_error_le` by residual-path data on both regulators; `ChapterScalarInInFrgLiveWindow.lean` embeds the exported `κ = 1` / `κ = 0` Krylov basis vectors into `formDomain (momContRegCSPosSymOp p κ)` through `polyGaussCore (d := 4)`, kernel-checks their squared norm within `10⁻¹⁴` of `1`, and supplies the continuous residual paths (`ininWindowPath`, `ininWindowPathDeriv`, `ininWindowResidual`) together with `ininWindow_residual_path_data` for the domain, derivative, residual-equation, and continuity hypotheses; `momContRegCS_field_shift_live_residual_error_le` applies the shift residual wrapper to the live `κ = 1` / `κ = 0` paths; the residual integrals are now bounded explicitly by `ininWindowResidual_integral_le` / `ininWindowResidual_op_integral_le` through `ininWindowFactor` and the finite-dimensional operator norms; the exact-flow form norms `R₁, R₀` are now constrained by `ininKappa1_form_norm_bound` / `ininKappa0_form_norm_bound` through `csFormExtEquiv_symm_norm_sq_eq_graph` and `ininWindow_stoneU_form_norm_le`; `momContRegCS_field_shift_live_residual_error_le` now uses `ininKappa1FormBound p` / `ininKappa0FormBound p` directly. `ininLiveFieldShiftResidualBound_le_closed` and `momContRegCS_field_shift_live_residual_closed_le` now substitute the explicit residual integral bounds into the final live defect bound through `ininResidualNormBound` / `ininResidualOpNormBound`; `coreFieldOp_hermiteMvLp`, `coreFieldOp_ininWindowCore_apply`, and `inner_ininWindow_field_eq` now evaluate the field operator and its quadratic matrix element explicitly on the embedded Hermite window, and `ininWindowPath_inner_field_eq` / `ininWindowPath_inner_zeroField_eq` identify the live form-domain field insertions with the coordinate quadratic form `ininWindowFieldForm`; `ininKrylovFieldMatrix` and the matrix path lemmas rewrite these as Krylov `5 × 5` quadratic forms, and `toComplex_ininExpVal` bridges `ininExpVal` to the complex matrix-vector pairing; the symbolic field matrix now has a rational-radical decomposition (`q₀ + q₂√2 + q₃√3`) on computable occupation/key tables, `ininKrylovFieldMatrices_export_bound_rat` kernel-checks both regulators' entry-wise approximation to `ininKappa*F` at `10⁻⁹`, and the resulting complex entry bounds `2·10⁻⁹` (`ininKrylovFieldMatrix_kappa1_entry_norm_le`, `ininKrylovFieldMatrix_kappa0_entry_norm_le`) give the path-to-export comparison `ininKappaWindow_shift_sub_export_le` with bound `(1/20,000,000)(‖v₁‖² + ‖v₀‖²)`; `toComplex_ininTaylor` connects rational Taylor expectations to `ininTaylorQuad`, kernel-checked matrix norm bounds + degree-22 Taylor `phi4InInMatrix_shift_taylor22_bound` give `ininKappa*_export_quad_taylor22_le` at `≤ 1/2000`, and `ininLiveFieldShift_sub_shiftComplex_le` bounds the full complex exact-flow field shift by `ininLiveFieldShiftDefect p (1/20)` plus the path-export term, `1/1000` Taylor terms, and `2/50000000` shift constant; `ininLiveFieldShift_sub_shiftComplex_const_le` absorbs the path-export term into the single rational constant bound `ininLiveFieldShiftDefect p (1/20) + 1/50`; `ininLiveFieldShift_sub_shiftComplex_closed_le` replaces the live defect by the explicit finite-window bound, giving `ininLiveFieldShiftClosedBound p (1/20) + 1/50`.) (**`X3c` matrix layer DONE 2026-12-26:** `export_paired_response_cells` in `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs` exports the three `C = 12, m = 6` cells (`base`, `coupled`, `spread`) with `G`, `c`, dyadic amplitudes, and return-probability intervals; `ChapterScalarPairedResponse.lean` transcribes the exact `5 × 5` matrices, kernel-checks the scaled Taylor amplitude `(∑_{k≤8}(tG/8)^k/k!)^8` at `t = 1/20` to `10⁻⁶`, verifies each cell lies inside its exported probability interval, and proves the coupling and momentum-spread finite-matrix responses are separated by `1/1000` and `1/20`; `ChapterScalarPairedResponseWindow.lean` embeds the 450-label basis into `polyGaussCore (d := 4)`, `ChapterScalarPairedResponseWide.lean` gives the wide self-adjoint/Stone flow, and `ChapterScalarPairedResponsePath.lean` proves the continuous residual-path data for all three cells. The numerical signed-charge discharge and the 450-row Gram defect remain. **2026-12-30 note:** additional paired data/Gram/residual-bound modules have landed, but the concrete signed-charge bounds and the 450-row Gram defect are still open; see §7.3.) |
| **`X4`** | [`BookProof/Phi4/ChapterScalarPerturbation.lean`](BookProof/Phi4/ChapterScalarPerturbation.lean), [`../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs`](../unfer/fock_sirk/examples/phi4_perturbation_sirk.rs), [`../unfer/docs/phi4_momentum_nested.cdb`](../unfer/docs/phi4_momentum_nested.cdb) | **Unbounded continuous `h_0 + λ V` Dyson remainder & 3-particle cross-check:** Lift `flow_perturbation_dyson_remainder` (`K = 1, 2`) and `twoParticle_first_order_tensor_identity` from bounded self-adjoint `A, B` to unbounded `momContModel` `h_0 + λ V` on finite-moment core states (using `hn_phi4PolyHam_le` for `V = (1/4)(φ² - v²)²`), and add `X3a`-certified off-diagonal SIRK intervals + a 3-particle outer Dyson transition check in Rust and Cadabra2 (`§8d`). |
| **`X5`** | [`../unfer/fock_sirk/tests/phi4_inin_frg.rs`](../unfer/fock_sirk/tests/phi4_inin_frg.rs), [`PHI4_ININ_FRG_PLAN.md`](PHI4_ININ_FRG_PLAN.md), [`cftproof.md`](cftproof.md) | **Well-conditioned `IN3` time discretization & rest-frame `WR1`–`WR2`/`WR7` OS2/clustering link:** **Rust `IN3` part DONE (2026-12-25):** `in3_staggered_fixed_field_eom_vertex_trace` is un-ignored and passes with the matched symmetric Strang action on the rectangular tensor-product window and the active `2m - 1` Keldysh source components (boundary causal source removed; `trace` matches `L` to gap `7.75e-4`). The remaining X5 work is the Lean link: execute `cftproof.md` `WR1`–`WR2` (lower-half-plane $U_\kappa(t - i\tau)$ + exact `OS2` Reflection Positivity at every $\kappa \ge 0$) and $\phi^4$'s Kato–Rellich complex-$\vec{k}$ exponential spatial clustering (`WR7`, where $\lambda\varphi^4$ dominates $-\frac{1}{2}|\operatorname{Im}\vec{k}|^2\varphi^2$). |

### `X1` Core Status (`2026-12-25`, partial DONE)

The old Euclidean symbol `exp(t/z - tγ)` was renamed to `phi4_euclideanFlowSymbol` (with its
existing lemmas, including `phi4_euclideanFlowSymbol_taylor_bound` used by
`ChapterYangMillsDynamicOps.lean`), and `phi4_flowSymbol` is now the true unitary symbol
`exp(tγ + i t / z)`. New audited declarations in `ChapterScalarSirkIntegration.lean`
(`section UnitaryFlowSymbol`): `phi4_flowSymbol_spectralPoint` (`= exp(-i t E)`),
`phi4_flowSymbol_spectralPoint_norm`, `phi4_flowSymbol_lowerHalfPlane_bound`
(`‖·‖ ≤ exp(tγ)` on `z.im < 0`), `phi4_spectralPoint_im` / `phi4_spectralPoint_im_neg`,
`phi4_flowSymbol_spectralPoint_le_exp`, `phi4_flowSymbol_spectralPoint_measurable`,
`phi4_flowSymbol_spectralPoint_bound`, `phi4_flowSymbol_innerEnergyCLM`
(`phi4_innerEnergyCLM` of the arc symbol equals `innerStoneFlow p t` via
`innerBorelCalculus_exp_eq_innerStoneFlow`), and `phi4_innerPvm_tail_tendsto_zero`
(true vector spectral-measure tail `μ_x([M, ∞)) → 0`). All report only
`[propext, Classical.choice, Quot.sound]`.

### `X1` Chebyshev Tail and Assembly Completion (`2026-12-25`, DONE for the stated scope)

Added the remaining `X1` core in the same section: the power domain `innerPowDomain`,
the unbounded power calculus `innerPowApply`, the spectral multiplier norm identity
`phi4_innerPowApply_norm_sq`, and the Chebyshev tail bound
`phi4_innerPvm_chebyshev_tail` on `D(H^k)`:
`μ_x([M, ∞)) ≤ ‖H^k x‖² / M^{2k}`.  Also added the multi-shift rational
Hashimoto–SIRK assembly: `phi4_hashimotoResolvent`, `phi4_multiShiftResolvent`,
the resolvent identity `phi4_multiShift_resolvent_identity` and commutativity
`phi4_multiShift_commute`, the multi-shift rational Krylov denominator identity
`phi4_multiShift_sirkDen_rkVec`, projection/compression
`phi4_multiShiftProjection` / `phi4_multiShiftCompression`, the Crouzeix compressed
error bound `phi4_multiShift_crouzeix_compressed_bound` (no remaining Crouzeix
hypothesis), and the Taylor polynomial objects `phi4_unitaryTaylorSymbol` /
`phi4_hashimotoTaylorOperator`.  All new declarations are audited in
`Work/Phi4Audit.lean`.

**2026-12-30 scope note (`G-X1-1`):** This is assembly at the symbol, tail, and
rational resolvent level only. There is no theorem in `./` wiring
`phi4_hashimotoTaylorOperator p t γ A N` (or a finite multi-shift rational family)
to `innerStoneFlow p t` with an explicit unitary-error rate, so the end-to-end
decaying SIRK rate in the §6 `X1` row is still open; see §7.3.

### `X2` Partial Status (`2026-12-25`, STARTED)

Added `phi4WindowTrajectory`, `phi4WindowTrajectory_mem`,
`IsUniformWindowMomentBound`, `phi4_window_cutoff_rate_uniform`, and
`phi4_window_return_prob_error_uniform`.  These give the exact
`O((C + 1)^{-k} t)` decaying rate when a `C`-independent weighted Hermite moment
bound `M` is assumed.  The remaining open step is an unconditional proof of
`IsUniformWindowMomentBound` for the windowed trajectory from a fixed core seed
(the earlier worst-case `(C+1)^m` bound cannot supply it); `X2`–`X5` are otherwise
not complete.

Toward that bound, `sqrt_hn_add_le` (`ChapterScalarWindows.lean`) proves the weighted
Hermite-moment triangle inequality on `polyWindow d C`:
`Real.sqrt (hn m (v + w)).toReal ≤ Real.sqrt (hn m v).toReal + Real.sqrt (hn m w).toReal`.
Also, `coef_projOp_polyWindow` and `hn_projOp_polyWindow_le` show that orthogonal
projection onto `polyWindow d C` keeps the low-degree Hermite coefficients and zeroes
the rest, so it never increases `hn m`.  Building on that, `hn_truncGen_le_ladder`
(`ChapterScalarSirkIntegration.lean`) bounds the compressed window generator by one
ladder step: `hn m (truncGen ... w) ≤ phi4LadderConst p m * hn (m + phi4LadderOrder p) w`
for `w ∈ polyWindow 4 C`.
`sqrt_hn_smul`, `sqrt_hn_sum_smul_le`, and `hn_ne_top_of_mem_polyWindow` add scalar
homogeneity, finite weighted triangle inequalities, and finiteness for the moment.
Then `hn_truncGen_pow_le` iterates the one-step ladder estimate to a `C`-uniform
bound on `hn m (T_C^n x)` for `x ∈ polyWindow 4 C`, and
`phi4_window_taylorPartial_hn_le` applies the finite triangle inequality to every
finite Taylor partial sum of the windowed flow.

Also added the abstract Grönwall step `sqrt_hn_trajectory_le_exp`
(`ChapterScalarWindows.lean`): a trajectory in `polyWindow d C` solving
`w' = -i T w` with the same-index estimate `√(hn m (T w s)) ≤ K √(hn m (w s))`
obeys `√(hn m (w s)) ≤ √(hn m (w 0)) exp (K s)`.  Its window specialization
`phi4_window_hn_moment_bound_of_generator_estimate`
(`ChapterScalarSirkIntegration.lean`) reduces the `C`-uniform moment condition
`IsUniformWindowMomentBound` to a `C`-uniform instantaneous generator estimate
along the window trajectory, with `M = √(hn m x) exp (K t)` and
`m = 2k + phi4LadderOrder p`.  The immediate corollary
`phi4_window_cutoff_rate_of_generator_estimate` composes this with
`phi4_window_cutoff_rate_uniform`, so the decaying `O((C + 1)^{-k} t)` cutoff rate
follows directly from the instantaneous generator hypothesis; the matching
observable corollary `phi4_window_return_prob_error_of_generator_estimate` gives
the same `O((C + 1)^{-k} t)` rate for the return-probability error.

An alternative static reduction is also added:
`phi4_window_hn_moment_bound_of_coercive` assumes a `C`-uniform window coercivity
inequality `hn (2k + phi4LadderOrder p) v ≤ A * ∑_{j < q} hn 0 (T_C^j v)` for
`v ∈ polyWindow 4 C`.  Because `T_C` is self-adjoint and commutes with its own
unitary flow, every moment `hn 0 (T_C^j w_C s)` equals the initial moment
`hn 0 (T_C^j x)`, and `hn_truncGen_pow_le` bounds those initial moments uniformly
in `C`; this gives the `C`-uniform trajectory moment bound with an explicit `M`.
The matching corollaries `phi4_window_cutoff_rate_of_coercive` and
`phi4_window_return_prob_error_of_coercive` give the decaying rate from the static
coercivity hypothesis.

The finite-horizon version of the `C`-uniform Dyson flow bound is now also available
in `ChapterScalarPerturbation.lean`: `phi4_unbounded_flow_window_dyson_error_rate_on`
uses moments only on `[0, t]`,
`phi4_unbounded_flow_window_dyson_error_rate_uniform_finite` takes
`IsUniformWindowMomentBound` directly, and
`phi4_unbounded_flow_core_dyson_error_rate_uniform_finite` specializes it to core
states.  Thus the finite-time X2 moment reductions compose with the unbounded-flow
Dyson bound without the stronger all-time moment hypothesis.

New direct corollaries
`phi4_unbounded_flow_window_dyson_error_rate_of_generator_estimate` and
`phi4_unbounded_flow_window_dyson_error_rate_of_coercive` compose the two X2
reductions with this finite-horizon Dyson bound in one step.
The finite-horizon resolvent counterpart is also added:
`phi4_resCLM_window_dyson_error_truncated_finite` compares `resCLM l x` with the
damped integral of the finite-window Dyson partial sum over `(0, T]`, using only
a fixed-window moment bound on `[0, T]`; its error has the cutoff term
`O(T^2 (C+1)^{-k})`, the Dyson term `O(T^{K+2})`, and the exponential tail
`‖x‖ exp(-l T) / l`.  The direct corollaries
`phi4_resCLM_window_dyson_error_truncated_finite_of_generator_estimate` and
`phi4_resCLM_window_dyson_error_truncated_finite_of_coercive` compose it with
the two X2 reductions.

Both X2 reductions are now also available on a fixed window via
`phi4_window_hn_moment_bound_at_generator_estimate` and
`phi4_window_hn_moment_bound_at_of_coercive`.  The all-window versions are
wrappers around them.  The Dyson and truncated-resolvent corollaries use the
fixed-window versions, so they need only `x ∈ polyWindow 4 C` and the
hypothesis on that window, not membership in every larger window.  The cutoff and
return-probability corollaries also have fixed-window versions:
`phi4_window_cutoff_rate_at_generator_estimate`,
`phi4_window_return_prob_error_at_generator_estimate`,
`phi4_window_cutoff_rate_at_of_coercive`, and
`phi4_window_return_prob_error_at_of_coercive`.

The generator-power moment `hn 0 (T_C^j (w_C s)) = hn 0 (T_C^j x)` is now a named
lemma `phi4_window_generator_power_moment_eq`.  The coercivity reduction is also
available in a trajectory-only form,
`phi4_window_hn_moment_bound_at_of_trajectory_coercive`: the coercivity inequality
is needed only at the trajectory points `w_C(s)` rather than at every vector in
`polyWindow 4 C`.  This weakening matters because a uniform-in-`C` coercivity
inequality over the whole window cannot hold: high-degree vectors in the window
can approximate a narrow momentum bump with low inner energy (so `hn m v` grows
while all `T_C^j v` moments for fixed `j` stay comparable to `‖v‖`), and top
Hermite modes give a matching unbounded ratio for the same-index generator
estimate.  The matching fixes are added as
`phi4_window_hn_moment_bound_of_trajectory_coercive`,
`phi4_window_cutoff_rate_at_of_trajectory_coercive`,
`phi4_window_return_prob_error_at_of_trajectory_coercive`,
`phi4_unbounded_flow_window_dyson_error_rate_of_trajectory_coercive`, and
`phi4_resCLM_window_dyson_error_truncated_finite_of_trajectory_coercive`.
The unconditional trajectory-only estimate and the infinite Taylor limit remain
open.

A new Taylor-majorant reduction is added:
`phi4_window_taylorPartial_tendsto_flow` shows that the finite Taylor partial
sums of the compressed window generator converge to the windowed flow, and
`tendsto_sqrt_hn_of_polyWindow` gives continuity of the square-root Hermite
moment on each fixed window.  With the explicit scalar majorant
`phi4WindowTaylorMajorant p x k t n = (t^n / n!) *
√((∏_{j<n} phi4LadderConst p (2k + L + jL)) * hn (2k + L + nL) x).toReal`,
the theorem `phi4_window_hn_moment_bound_of_taylor_majorant` shows that if this
scalar series is summable at time `t`, then the windowed trajectory obeys the
`C`-uniform moment bound with the majorant sum as `M`.  The matching corollaries
are `phi4_window_cutoff_rate_of_taylor_majorant` and
`phi4_window_return_prob_error_of_taylor_majorant`; the fixed-window version is
`phi4_window_hn_moment_bound_at_of_taylor_majorant`, with matching Dyson and
truncated-resolvent corollaries
`phi4_unbounded_flow_window_dyson_error_rate_of_taylor_majorant` and
`phi4_resCLM_window_dyson_error_truncated_finite_of_taylor_majorant`.

Obstruction to this Taylor route (2026-12-29): the majorant does not appear to be
summable for `t > 0`.  Every admissible one-step ladder constant `phi4LadderConst p m`
must dominate the degree-`0` Hermite ratio `5^m` (the quartic potential raises
Hermite degree by up to `4`), so the product in the majorant grows at least like
`5^(n m + L n(n-1)/2)`, a superexponential factor that defeats the `n!` in the Taylor
coefficient.  The reduction is valid as a conditional statement, but the remaining
unconditional X2 task needs a non-termwise route (for example energy/commutator or a
window-uniform differential estimate), not convergence of this scalar majorant.

A projected-error reduction is now added (`2026-12-29`).  The exact flow
error between the windowed trajectory and the projected exact Stone flow obeys a
Duhamel bound driven by the projected generator defect along the exact orbit
(`norm_flow_sub_proj_stoneU_le`, via the weak product rule
`hasDerivAt_flow_const_sub_apply`).  Thus the fixed-window theorem
`phi4_window_hn_moment_bound_at_of_projected_defect` bounds the windowed
Hermite moment by `2 Mfull^2 + 2 (C + 1)^m (F t)^2` from a full-flow moment
bound `Mfull` and a defect bound `F`.  The `C`-uniform version
`phi4_window_hn_moment_bound_of_projected_defect` assumes defect forces `F C`
with weighted size `(C + 1)^m (F C t)^2 ≤ Mtail^2` and yields
`IsUniformWindowMomentBound` with `M^2 = 2 Mfull^2 + 2 Mtail^2`; the matching
cutoff corollary is `phi4_window_cutoff_rate_of_projected_defect`, with the
return-probability and fixed-window companions
`phi4_window_return_prob_error_of_projected_defect`,
`phi4_window_cutoff_rate_at_of_projected_defect`, and
`phi4_window_return_prob_error_at_of_projected_defect`.  The remaining
unconditional task is to bound the full Stone-flow Hermite moment and show that
the projected defect force decays faster than `(C + 1)^{-m/2}`.

The projected-defect decay is now proved from a full-flow moment bound at one
higher order (`2026-12-29`).  The dual boundary-band estimate
`projected_defect_le_of_hn_moment` uses `phi4_window_boundary_band_bound` to
show that `P_C H (1 - P_C) u` depends only on the four boundary shells
`C+1, ..., C+4`, and bounds it by
`√(4·2^L·phi4LadderConst p 0) · M / (C+1)^{(2k+L)/2}` from
`hn (2k + 2L) u ≤ M^2`.  Thus `phi4_window_hn_moment_bound_of_full_moment`
removes the separate projected-defect decay hypothesis from X2: a uniform
full Stone-flow moment bound at order `2k + 2L` gives
`IsUniformWindowMomentBound` with an explicit constant, and
`phi4_window_cutoff_rate_of_full_moment` gives the matching decaying cutoff
rate.  The remaining open input is therefore the full Stone-flow moment bound
`hn (2k + 2L) (innerStoneFlow p s x) ≤ M^2` on `[0, t]`.

The new full-moment route is also available on a fixed window and is composed
with the observable and Dyson/resolvent bounds.  The fixed-window theorem
`phi4_window_hn_moment_bound_at_of_full_moment` gives a windowed moment bound
with the `C`-independent constant
`2 Mfull^2 + 2 (4·2^L·phi4LadderConst p 0·Mfull^2·t^2)`.  The matching corollaries
are `phi4_window_cutoff_rate_at_of_full_moment`,
`phi4_window_return_prob_error_at_of_full_moment`,
`phi4_window_return_prob_error_of_full_moment`,
`phi4_unbounded_flow_window_dyson_error_rate_of_full_moment`, and
`phi4_resCLM_window_dyson_error_truncated_finite_of_full_moment`.  Thus all
conditional branches now reduce to the same single full Stone-flow moment input.

The finite-window trajectories themselves now converge unconditionally to the
exact Stone flow (`2026-12-29`).  `Model.window_solve_convergence` gives strong
and `TendstoUniformlyOn` convergence of the Galerkin window flows for
`offset 4 (C + 1)`, and `polyWindow_eq_galerkinSpan` identifies those windows
with `polyWindow 4 C`.  The resulting theorem `phi4_window_trajectory_tendsto`
proves, for every seed `x` and horizon `t ≥ 0`,
`phi4WindowTrajectory p x C s → innerStoneFlow p s x` uniformly on `[-t, t]`
as `C → ∞` (no moment hypothesis).  The lower-semicontinuity lemma
`hn_le_of_tendsto` then gives the converse
`phi4_stoneFlow_hn_moment_bound_of_uniform_window`: a `C`-uniform window moment
bound at order `m` implies the same bound on the exact Stone flow along the
interval.  The remaining open input on this route is thus exactly the
`C`-independent full Stone-flow Hermite moment bound at order `2k + 2L`; the
only obstruction identified so far is that the generator `H` has no `∂_k` and
kills neither momentum Hermite degree nor its decay.



**2026-12-30 status (reduction chain DONE; one analytic input OPEN):** The
projected-error Duhamel reduction now proves, in
`BookProof/Phi4/ChapterScalarSirkIntegration.lean`,

* `phi4_window_residual_le_of_hn_moment`;
* `projected_defect_le_of_hn_moment` (dual boundary-band form, using
  `phi4_window_boundary_band_bound`);
* `phi4_window_hn_moment_bound_of_full_moment` /
  `phi4_window_hn_moment_bound_at_of_full_moment`;
* `phi4_window_cutoff_rate_of_full_moment`,
  `phi4_window_return_prob_error_of_full_moment`, and their fixed-window
  corollaries in `ChapterScalarSirkIntegration`/`ChapterScalarPerturbation`;
* `phi4_window_trajectory_tendsto` (unconditional uniform convergence on
  `[-t, t]`) and `phi4_stoneFlow_hn_moment_bound_of_uniform_window` (the converse
  lower-semicontinuity passage via `hn_le_of_tendsto`).

`phi4_window_hn_moment_bound_of_generator_estimate`,
`phi4_window_hn_moment_bound_of_coercive`, and
`phi4_window_hn_moment_bound_of_taylor_majorant` remain valid conditional
interfaces, but their hypotheses are not available unconditionally (§7.2). The
only remaining `X2` input is `G-X2-1` in §7.1.

### `X3a` Two-Seed Transition Theorem and Rust Certificate (`2026-12-25`, DONE)

Added `duhamel_transition_amplitude_bound` and its near-real version
`duhamel_transition_amplitude_bound_near` in
`BookProof/Phi4/ChapterScalarAmplitudeDefect.lean`.  They bound the exact
transition amplitude `‖⟪ψf, e^{-itH} ψi⟫ - ⟪ψf, wi t⟫‖` using two independent
approximate paths `wi` (initial seed) and `wf` (final seed), with the coherent
term `∫ ⟪conjL2 4 (wf (t - s)), ri s⟫`, the final-path Duhamel residual error,
and the near-real seed mismatch term `ε ∫ ‖ri s‖`.  Both declarations are
audited in `Work/Phi4Audit.lean`.

The matching Rust enclosure `sm_defect::transition_amplitude_interval_terms`
(and its `TransitionIntervalTerms` result) evolves both seeds on a common
Taylor step grid, integrates the signed coherent overlap polynomial in interval
arithmetic, and bounds the final-path residual and near-real seed mismatch
terms.  Off-diagonal channel certificates now run in
`fock_sirk/examples/phi4_perturbation_sirk.rs` and
`fock_sirk/tests/phi4_momentum_sirk.rs` (`0->4`, `1->5`,
`|0,0>->sym|0,4>`, `|0,0>->|4,4>`) and dominate the measured SIRK gaps.
Targeted release tests `phi4_momentum_sirk::perturbation_commutator_dyson_and_sirk_cross_check`
and `sm_defect` pass, and the example runs with finite certified bounds.

### `X4` Rust/Cadabra2 Three-Particle Part (`2026-12-25`, PARTIAL DONE)

Added the three-particle outer Dyson transition checks on the Rust side and in
the symbolic module: `fock_sirk/examples/phi4_perturbation_sirk.rs` §D and
`perturbation_commutator_dyson_and_sirk_cross_check` now verify
`<0,0,4|dΓ(V)|0,0,0> = √3·V₄₀`, `<4,4,4|dΓ(V)|0,0,0> = 0`, the first/second-order
three-particle Dyson coefficients of `(A₁(λ))³`, and the `λ³` scaling of the
three-particle PT2 gap. `docs/phi4_momentum_nested.cdb` §8d adds the matching
symbolic checks. The targeted Rust test passed (`1 passed`, `19.17 s`) and the
example ran with finite values. The Cadabra2 strict replay of §8d was not run
on this host because `cadabra2-cli` is absent, but the SymPy engine-free
harness now certifies §8c–§8d (`dy3`, fixture
`docs/fixtures/phi4_three_particle_dyson.json`, section checks all reach `0`).
The Lean lift of
`flow_perturbation_dyson_remainder` and `twoParticle_first_order_tensor_identity`
from bounded generators to unbounded `momContModel` `h₀ + λV` is now completed
on the finite-degree Galerkin window `polyWindow 4 C`
(`ChapterScalarPerturbation.lean`: `phi4PolyForm_split`,
`phi4WindowTrunc`, `phi4WindowTrunc_sub_apply`,
`phi4_window_dyson_remainder`, `phi4_window_twoParticle_first_order`, audited
with `[propext, Classical.choice, Quot.sound]`).  The general three-particle
first-order tensor identity (`threeParticle_first_order_tensor_identity`) and its
finite-window corollary (`phi4_window_threeParticle_first_order`) are also proved
and audited.
`phi4_unbounded_flow_window_dyson_error` then bounds the distance from the
actual unbounded flow `innerStoneFlow p1 t x` (for `x` in the degree-`C`
window) to that finite-window Dyson partial sum by the window cutoff error plus
the Dyson remainder.  For positive shift `l > 0`, the reciprocal/resolvent
operator now has the exact damped-flow representation
`integral_damped_stoneU_neg_shift`, `resCLM_eq_integral_stoneFlow`, and its
scalar specialization `phi4_inner_resCLM_eq_integral_flow`, audited with
`[propext, Classical.choice, Quot.sound]`; this supplies the SIRK reciprocal
operator on the unbounded generator without requiring the window projection.
`phi4_resCLM_window_dyson_error` integrates that representation against
`phi4_unbounded_flow_window_dyson_error`: for `x` in the degree-`C` window it
bounds the distance from `(innerSelfAdjoint p1).resCLM l x` to the damped
integral of the finite-window Dyson partial sum by
`‖truncDefect‖ * ‖x‖ / l^2 + ‖W1 - W0‖^(K+1) * ‖x‖ / l^(K+2)`.
The core-state corollaries `phi4_unbounded_flow_core_dyson_error` and
`phi4_resCLM_core_dyson_error` remove the explicit window-membership hypothesis
for every polynomial-Gaussian core state `pgLp q` with `q.totalDegree ≤ C`.
Setting the perturbation to zero in `phi4_resCLM_window_dyson_error` gives the
single-term finite-window flow bound `phi4_resCLM_window_flow_error` (and its
core version `phi4_resCLM_core_flow_error`): the resolvent differs from the
damped integral of the compressed finite-window flow by at most
`‖truncDefect‖ * ‖x‖ / l^2`.  Under an all-time Hermite moment bound,
`phi4_resCLM_window_flow_error_rate` replaces `‖truncDefect‖` by the cutoff rate,
giving `sqrt(phi4LadderConst p (2*k)) * M / ((C+1)^k * l^2)`.
`phi4_resCLM_window_dyson_error_rate` combines that rate with the finite-window
Dyson remainder through a factored tail-bound estimate, replacing the
`‖truncDefect‖` term by the cutoff rate while keeping the Dyson remainder
`O(l^{-(K+2)})`.  The unconditional corollaries
`phi4_resCLM_window_flow_error_rate_unconditional` and
`phi4_resCLM_window_dyson_error_rate_unconditional` derive an explicit all-time
moment `M = sqrt((C+1)^(2*k + phi4LadderOrder p) * ‖x‖^2)` from
`hn_polyWindow_le` and flow norm conservation; `M` still depends on `C`, so a
`C`-uniform bound remains the X2 hypothesis.
On the unbounded-flow side, `phi4_unbounded_flow_window_dyson_error_rate`
replaces the `‖truncDefect‖` cutoff term by the same `O((C+1)^{-k} t)` cutoff rate,
giving
`sqrt(phi4LadderConst p1 (2*k)) * M / ((C+1)^k) * t + O(t^{K+1}) * ‖x‖`.
Its unconditional and core-state corollaries
`phi4_unbounded_flow_window_dyson_error_rate_unconditional` and
`phi4_unbounded_flow_core_dyson_error_rate` supply the explicit
`M = sqrt((C+1)^(2*k + phi4LadderOrder p1) * ‖x‖^2)`.
The bounded-generator and finite-window multi-particle layers now also have
quantitative first-order remainder bounds:
`twoParticle_first_order_remainder` and `threeParticle_first_order_remainder`
(for bounded self-adjoint `A, B`) bound the `λ`-linear truncation error by
`(2 u² + u³ / 2) ‖a‖ ‖b‖` and `((9/2) u² + (3/2) u³) ‖a‖ ‖b‖ ‖c‖`, where
`u = |λ| ‖B‖ t`; `phi4_window_twoParticle_first_order_remainder` and
`phi4_window_threeParticle_first_order_remainder` specialize both bounds to the
compressed finite-window coupling perturbation at `λ = 1`.
The actual unbounded Stone-flow versions
`phi4_unbounded_flow_twoParticle_first_order_remainder` and
`phi4_unbounded_flow_threeParticle_first_order_remainder` replace the compressed
`phi4WindowTrunc p1 C` flow in the leading tensor product by `innerStoneFlow p1 t`
and add the two (respectively three) window cut-off errors
`‖truncDefect‖ * ‖z‖ * t` to the finite-window remainder, with core-state
corollaries `phi4_unbounded_flow_core_twoParticle_first_order_remainder` and
`phi4_unbounded_flow_core_threeParticle_first_order_remainder`.
The cutoff-rate versions
`phi4_unbounded_flow_twoParticle_first_order_remainder_rate`,
`phi4_unbounded_flow_core_twoParticle_first_order_remainder_rate`,
`phi4_unbounded_flow_threeParticle_first_order_remainder_rate`, and
`phi4_unbounded_flow_core_threeParticle_first_order_remainder_rate` replace each
cutoff error by the `C`-decaying rate under `IsUniformAllTimeWindowMomentBound`
on the particle seeds, leaving the finite-window remainder `O((‖D‖ t)^2)` unchanged.
The `C`-uniform conditional variants `IsUniformAllTimeWindowMomentBound`,
`phi4_unbounded_flow_window_dyson_error_rate_uniform`,
`phi4_unbounded_flow_core_dyson_error_rate_uniform`,
`phi4_resCLM_window_flow_error_rate_uniform`,
`phi4_resCLM_core_flow_error_rate_uniform`,
`phi4_resCLM_window_dyson_error_rate_uniform`, and
`phi4_resCLM_core_dyson_error_rate_uniform` replace the `C`-dependent `M` by a
`C`-independent bound `M` across both the flow and reciprocal layers, giving
the explicit decaying cutoff term `O((C + 1)^{-k})` once X2's uniform moment
hypothesis is available.
The full statement on the unbounded closed operator domain (`clDom`/domain
intersections, without the window projection) remains open.

---

## 7. Mathematical Gap Ledger (2026-12-30 audit)

This is the maintained split between declarations proved in `./` (the X1/X2
core declarations cited in §7.1 are audited in `Work/Phi4Audit.lean` with
`[propext, Classical.choice, Quot.sound]` only) and the mathematical inputs that
are still open. It supersedes stale suggestions
above that a same-index Grönwall/commutator estimate, static coercivity, or a
Taylor majorant closes `X2`.

### 7.1 X2 proved reduction chain and the single open input

The proved declarations in `BookProof/Phi4/ChapterScalarSirkIntegration.lean`
(and the window tools in `ChapterScalarWindows.lean`) give:

* `phi4_window_residual_le_of_hn_moment`: the residual
  `(1 - projOp V) (H w)` on `polyWindow 4 C` is bounded by
  `√(phi4LadderConst p (2k)) M / (C+1)^k` from
  `hn (2k + L) w ≤ ENNReal.ofReal (M^2)`.
* `projected_defect_le_of_hn_moment` with `phi4_window_boundary_band_bound`:
  the projected generator defect `P_C H (1 - P_C) u` along the exact orbit is
  bounded by `√(4·2^L·phi4LadderConst p 0) M / (C+1)^((2k+L)/2)` from
  `hn (2k + 2L) u ≤ ENNReal.ofReal (M^2)`.
* `phi4_window_hn_moment_bound_of_full_moment` /
  `phi4_window_hn_moment_bound_at_of_full_moment`: a `C`-independent full
  Stone-flow moment bound at order `2k + 2L` implies the corresponding uniform
  windowed moment bound.
* `phi4_window_cutoff_rate_of_full_moment`,
  `phi4_window_return_prob_error_of_full_moment`, and the fixed-window
  corollaries (`phi4_unbounded_flow_window_dyson_error_rate_of_full_moment`,
  `phi4_resCLM_window_dyson_error_truncated_finite_of_full_moment`) give the
  `O((C+1)^{-k} t)` rate from that single input.
* `phi4_window_trajectory_tendsto` gives unconditional uniform convergence
  `phi4WindowTrajectory p x C s → innerStoneFlow p s x` on `[-t, t]`;
  `hn_le_of_tendsto` and `phi4_stoneFlow_hn_moment_bound_of_uniform_window` turn a
  uniform window moment bound into an exact Stone-flow bound (lower
  semicontinuity of `hn` along the convergent trajectories).

Therefore every conditional `X2` branch reduces to one statement:

> **Open X2 input (`G-X2-1`).** For fixed `p`, `k`, `t ≥ 0` and a fixed core seed
> `x` (for example `x ∈ polyWindow 4 4`), there exists `M = M(p, x, k, t) < ∞`,
> independent of `C`, such that
> `∀ s ∈ [0, t], hn (2 * k + 2 * phi4LadderOrder p) ((innerSelfAdjoint p).stoneU s x) ≤ ENNReal.ofReal (M ^ 2)`.
> Equivalently, by the implications above, the windowed family satisfies
> `IsUniformWindowMomentBound p x k t M'` for some `C`-independent `M'`.

The predicate is formalized as `IsFullStoneFlowMomentBound p x k t M` in
`ChapterScalarSirkIntegration.lean`. Its `t = 0` core case is
`isFullStoneFlowMomentBound_zero_of_mem_polyWindow`; its uniform-window, cutoff-rate,
return-probability, flow-Dyson, and resolvent-Dyson wrappers are
`phi4_window_hn_moment_bound_of_fullStoneFlowMomentBound`,
`phi4_window_cutoff_rate_of_fullStoneFlowMomentBound`,
`phi4_window_return_prob_error_of_fullStoneFlowMomentBound`,
`phi4_unbounded_flow_window_dyson_error_rate_of_fullStoneFlowMomentBound`, and
`phi4_resCLM_window_dyson_error_truncated_finite_of_fullStoneFlowMomentBound`. All are
audited in `Work/Phi4Audit.lean`.

### 7.2 Why the existing tools do not close `G-X2-1`

1. **No `k`-derivative control from the form or the flow generator.** In
   coordinates `(φ, k₁, k₂, k₃)`,
   `H = ½(-∂_φ² + W(φ,k))`, with
   `W = (λ/2)(φ² - v²)² + |k|²φ² + 1`.
   `H` contains no `∂_{k_i}`. Powers `H^j` control `φ`-derivatives and
   `W`-weighted `φ`-moments, while spatial translations
   `U(a) = exp(i a·k)` commute with the flow and control pure `k`-multiplication
   moments. Neither controls the `k`-Hermite derivatives `∂_{k_i}`: a function
   with a cusp in `k` multiplied by a Gaussian can have finite `k`-moments and
   finite `Dom(H^j)` moments while `hn m` diverges. New analytic regularity
   (propagation of `k`-regularity, or a Schwartz/FIO preservation theorem) is
   required.
   The missing propagation has a triangular route: do not commute `N_k` with
   `H`.  Instead propagate `∂_{k_i}` directly from the identity
   `[H, ∂_{k_i}] = -k_i φ²` (and `∂_k^γ H = 0` for `|γ| ≥ 3`).  The right-hand
   side contains no `∂_k`, so iterations of `k`-derivatives close in a
   triangular way.  The polynomial-core form is now proved as
   `phi4PolyHam_derOp_succ_comm` in
   `BookProof/Phi4/ChapterScalarMomentumRegularity.lean`; the two analytic
   steps (the `φ`-elliptic regularity bound and its Duhamel propagation) are
   still open and recorded in §7.4.
2. **Whole-window coercivity and whole-window same-index generator estimates are
   false as stated.** On `polyWindow 4 C`, top Hermite modes make the ratios in
   `IsWindowCoercive` and `IsWindowGeneratorEstimate` unbounded as `C → ∞`; the
   corresponding theorems remain correct only as conditional interfaces.
3. **The Taylor majorant diverges for `t > 0`.** The bound
   `hn_phi4PolyHam_le` applied to `q = 1` (the Gaussian ground state, where
   `hn (m + L) (pgLp 1) = 1`) and the degree-`4` term of `phi4PolyHam p 1`
   give the expected lower bound `phi4LadderConst p m ≥ c_p 5^m` for a
   positive `p`-dependent `c_p`; the argument is arithmetic on Hermite
   coefficients and is not yet formalized in `./`. With that growth the
   product in `phi4WindowTaylorMajorant` grows at least like
   `5^(n m + L n(n-1)/2)`, defeating the `n!` factor. Thus
   `phi4_window_taylorPartial_tendsto_flow` and
   `phi4_window_hn_moment_bound_of_taylor_majorant` do not give an
   unconditional bound.
4. **Convergence alone is one-sided.** `phi4_window_trajectory_tendsto` gives
   strong (uniform-in-`s`) convergence, and `hn_le_of_tendsto` is lower
   semicontinuity: it gives the full moment bound from a uniform window bound,
   not a uniform window bound from a model-free full bound.
5. **Comparison with the corpus.** This gap has the same character as the open
   elliptic-regularity input `FormDomainComparison` in
   `BookProof/Sm/ChapterSmFormDomainComparison.lean` /
   `ChapterSmReverseEllipticResidual.lean`, and the open QYM analogue `Y16b` in
   `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`.

### 7.3 Other mathematical gaps visible in `./`

* **`G-X1-1` — X1 unitary SIRK end-to-end rate.** The half-plane symbol
  `phi4_flowSymbol`, spectral point identities, power/Chebyshev tail lemmas,
  multi-shift rational resolvent identities, and the objects
  `phi4_unitaryTaylorSymbol` / `phi4_hashimotoTaylorOperator` are proved and
  audited. However, `./` has no theorem connecting
  `phi4_hashimotoTaylorOperator p t γ A N` (or a finite multi-shift rational
  family) to `innerStoneFlow p t` with an explicit unitary-error rate. The
  assembly pieces do not yet assemble the decaying rate requested in the §6 `X1`
  row.  (2026-12-30: `ChapterScalarUnitaryTaylor.lean` now adds the unitary
  flow-symbol Cauchy coefficient bound, measurable window coefficient and Taylor
  remainder bounds, measurability of `phi4_unitaryTaylorSymbol`, and a uniform
  bound constant for that Taylor polynomial.  The operator-level wiring to
  `innerStoneFlow` remains open.)
* **`G-X3c-1` — paired-response concrete signed-charge bounds.** The
  paired-response window, wide flow, continuous residual-path data, and the
  generic charge reduction `pairedCharge_le_of_constant_bounds` exist.
  `paired_exact_response_separated_of_charge` still takes the three charges as
  hypotheses; `./` does not yet state concrete closed rational bounds on
  `pairedBaseCharge`, `pairedCoupledCharge`, `pairedSpreadCharge`, nor the
  remaining 450-row Gram defect. The newly committed paired data/Gram/residual
  modules provide finite rational setup, not the final charge inequality.
* **`G-X4-1` — closed-domain Dyson remainder.** The finite-window `h₀ + λ V`
  Dyson statements (with `momWindow` projections and Taylor remainder budgets)
  are proved. The version on the full closed operator domain `clDom` without a
  window projection remains open, as recorded in the §6 `X4` rows.
* **Scope boundary.** The Lean development establishes properties of the
  fixed-charge `momContModel p` fibre and its outer Fock lift with a certified
  lower gap. It does not claim a continuum four-dimensional Yang–Mills or
  `φ⁴₄` existence/mass-gap theorem, and the QYM continuum rows are tracked
  separately in `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`.

### 7.4 Active route to `G-X2-1`: three-step blueprint (2026-12-30)

This route replaces the earlier circular `[N_k, H]` route.  Work on `L²(ℝ⁴)` with
coordinates `(φ, k₁, k₂, k₃)` and

`H = -½ ∂_φ² + V_k(φ)`, `V_k(φ) = (λ/4)(φ² - v²)² + ½ |k|² φ² ≥ 0`,
`W_k = (1 + |k|²)^{1/2}`, `H₁ = H + 1`.

Both `W_k` and `H₁` commute strongly with the Stone flow `U(s) = innerStoneFlow p s`,
so `‖W_k^p H₁^r U(s) ψ‖ = ‖W_k^p H₁^r ψ‖` is conserved in `s`.

1. **Elementary `φ`-elliptic regularity on `L²(ℝ⁴)`.**  For every `a + 2b ≤ 4r`
   there is `C_r(a,b) < ∞` with
   `‖φ^a ∂_φ^b η‖ ≤ C_r(a,b) ‖W_k^{e_r} H₁^r η‖` uniformly in `k`.
   The base case `r = 1` uses
   `‖H η‖² = ¼‖∂_φ² η‖² + ‖V_k η‖² + ∫ V_k |∂_φ η|² - ½ ∫ V_k'' |η|²`
   and `3λ/2 φ² ≤ ½ V_k² + C₁(λ,v)`.  The induction on `r` gives `φ` weight
   `1` and `∂_φ` weight `2`; the `b = 0` step uses the one-dimensional
   integration by parts
   `∫ φ^{2m} |∂_φ η|² = -Re ∫ φ^{2m} η̄ ∂_φ² η + m(2m-1) ∫ φ^{2m-2} |η|²`
   and Young absorption.  Consequently `H₁^r φ² η` is bounded by
   `C'_r ‖W_k^{p + e'_r} H₁^{r+1} η‖`.
2. **Exact Duhamel propagation of `∂_{k_i}`.**  Let
   `(T_k(a) ψ)(φ, k) = ψ(φ, k + a)`.  Then
   `T_k(a) H T_k(-a) - H = (a·k + ½|a|²) φ²`.
   Differentiating the Duhamel formula in `a` at `a = 0` gives
   `∂_{k_i}(U(s) ψ) = U(s)(∂_{k_i} ψ) - i k_i ∫_0^s U(s-u) φ² U(u) ψ du`.
   Iterating `∂_k^α` is triangular in `|α|`.  Inserting Step 1 gives
   `‖W_k^p H₁^r ∂_k^α U(s) ψ‖ ≤ C_{p,r,α} (1 + |s|)^{|α|}
     ∑_{β≤α} ‖W_k^{P(p,r,α)} H₁^{r+|α-β|} ∂_k^β ψ‖`.
3. **Close `G-X2-1`.**  `hn (2m) v = ‖(N_tot + 1)^m v‖²` with
   `N_tot = N_φ + N_{k₁} + N_{k₂} + N_{k₃}`.  Since `(N_tot + 1)^m` is a finite
   sum of monomials `φ^a ∂_φ^b k^γ ∂_k^α` with `a + b + |γ| + |α| ≤ 2m`,
   Steps 1 and 2 bound `hn (2m) U(s) x` by a finite `C`-independent M for every
   core seed `x ∈ polyWindow 4 4`, proving `IsFullStoneFlowMomentBound` at order
   `2m` and hence the X2 rate.

Status in `./` (2026-12-30): the polynomial-core commutator identity of Step 2
(`phi4PolyHam_derOp_succ_comm`) and its translation-conjugation counterpart
(`shiftK_phi4PolyHam`), the inverse conjugation identity
(`shiftK_conj_phi4PolyHam`), and the translation composition and inverse laws,
are proved with their building blocks in
`BookProof/Phi4/ChapterScalarMomentumRegularity.lean` and audited.  The
`φ`-elliptic induction of Step 1 and the operator-level Duhamel propagation of
Step 2 remain unformalized; hence `G-X2-1` is still open.
