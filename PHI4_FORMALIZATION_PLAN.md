# Real scalar λφ⁴ in nested Fock space — Lean 4 formalization plan

The implemented fibre `momContModel` acts on a wavefunction of a field amplitude
and three continuous angular momenta on $L^2(\mathbb R^3_k \times \mathbb R_\varphi)$.
Its self-adjoint dynamics, Hermite-window convergence, general-$(\lambda,v)$
inner and outer sector gaps, $L^2$ $\mathbb Z_2 \times \mathbb Z_2$ parity
unitaries, unique outer vacuum ground state, orthogonal energy-zero spectral
split, scalar Borel spectral measure with unconditional resolvent integral,
derived continuous dispersion and leakage floors, continuous Schwartz packet
family (together with the bare exchange-term obstruction), and unit-parameter
rank-two return bounds are formalized and audited in [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean)
using only the three standard Lean axioms. Spatial derivatives require no jet
constraints. [Master cross-repo work order](PHI4_IMPROVEMENT_PLAN.md) ·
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

All items below are `sorry`-free, pass `Work/Phi4Audit.lean` with only
`[propext, Classical.choice, Quot.sound]`, and keep momentum space 100% continuous:

- **General-parameter gap, bosonic sector lift, and `L²` parities (`Q1`–`Q2`):**
  [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean) proves
  `wall_completion`, `momCont_inner_gap` (`contGap p = (7/32) * contAlpha p > 0`,
  reducing to `7/64` at `λ = v = 1`), `momCont_closure_floor`, `shifted_well_comparison_false`,
  `Model.sector_gap` (using [`ChapterTensorLowerBound.lean`](BookProof/Toolbox/ChapterTensorLowerBound.lean)),
  `momCont_outer_gap`, `momCont_outer_gap_sub`, and core parity commutation.
  [`ChapterScalarParityL2.lean`](BookProof/Phi4/ChapterScalarParityL2.lean) upgrades both
  `ℤ₂` symmetries to `L²(ℝ⁴)` unitaries `fieldParityL2` and `spatialParityL2`, proving
  closed-domain invariance and commutation `fieldParityL2_clExt`, `spatialParityL2_clExt`,
  and `vacuumCore` parity invariance.
- **Unique outer vacuum, orthogonal split, scalar Borel spectral measure, and resolvent integral:**
  [`ChapterScalarZeroVacuum.lean`](BookProof/Phi4/ChapterScalarZeroVacuum.lean) proves
  `momCont_zeroVacuum_closure_gap`, `momCont_vacuum_unique_ground`, and
  `momCont_clExt_eq_zero_iff`. [`ChapterScalarSpectral.lean`](BookProof/Phi4/ChapterScalarSpectral.lean)
  upgrades this to `(vacuumLine)ᗮ = zeroVacuumSubspace 4` with rank-one orthogonal
  eigenprojection `vacuumProj` (`P + (1 − P) = 1`, `A P = 0 = P A`) and `momCont_orthogonal_norm_gap`.
  [`ChapterScalarInnerSpectral.lean`](BookProof/Phi4/ChapterScalarInnerSpectral.lean)
  proves the degenerate inner picture (`momCont_inner_norm_gap`, trivial kernel, no eigenvalue
  below `contGap p`). [`ChapterScalarSpectralMeasure.lean`](BookProof/Phi4/ChapterScalarSpectralMeasure.lean)
  defines `outerSelfAdjoint`, `outerStoneFlow`, unitary `outerCayleyCLM`, `outerEnergy`, and the
  scalar Borel pushforward `outerSpectralMeasure ξ` (`outerSpectralMeasure_integral_cfc`).
  [`ChapterScalarResolventIntegral.lean`](BookProof/Phi4/ChapterScalarResolventIntegral.lean)
  proves `spectralMeasure_singleton_eq_zero_of_injective`, excludes spectral mass at `z = 1`
  (`outerCayley_spectralMeasure_singleton_one_eq_zero`), and proves the unconditional resolvent
  identity `outerSpectralMeasure_integral_resolvent_res`.
- **Non-cyclic PVM & bounded Borel calculus in the corpus (2026-12-02..03):**
  [`ChapterSpectralPvmGeneral.lean`](BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean)
  and [`ChapterBorelFunctionalCalculus.lean`](BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean)
  construct `spectralPvmGeneral` and `borelCalculus` for any normal bounded operator without a
  cyclic vector (`borelCalculus_indicator_eq_p`, `borelCalculus_eq_iff_independent`,
  `pvmMeasure_spectralPvmGeneral_eq_spectralMeasure`) — ready to apply to `outerCayleyCLM` in `R2`.
- **Continuous Fourier, polarization, and unassumed dispersion/leakage floors (`Q3`, `Q5`):**
  [`ChapterScalarFourierIntegral.lean`](BookProof/Phi4/ChapterScalarFourierIntegral.lean)
  proves `fourier_grad_energy_eq`, `localizedWall_energy`, `localizedWall_energy_nonneg`,
  `localizedWall_polarization`, `localizedWall_mixed_coefficient_nonneg`, and derives both
  halves of the continuous dispersion floor without assuming a quadratic-form inequality:
  `dispersion_floor_composed_of_support`, `momentum_floor_of_fourier_support`,
  `grad_floor_of_support`, `multiplier_floor_of_ball_mass`,
  `dispersion_floor_composed_of_support_leakage` (producing `k₀√(1−δ)/2` for the Gaussian
  effective-support records in `../unfer`), and `dispersion_floor_of_momentum_and_field_support`.
- **Continuous Schwartz packet family & exchange-term unboundedness-below:**
  [`ChapterScalarPacketForm.lean`](BookProof/Phi4/ChapterScalarPacketForm.lean) (continuous `V`,
  `packetGram`, `packetKineticMat`, `packetWall`, `packetMixed`, `packetQuantumOpOfPackets`)
  and [`ChapterScalarPacketFamily.lean`](BookProof/Phi4/ChapterScalarPacketFamily.lean)
  (`packetFamilyPSD_of_real`, `packetFamily_friedrichs_extension_of_real`) prove positivity and
  Friedrichs self-adjointness for `dΓ(B)` of an arbitrary `n`-packet real family.
  [`ChapterScalarExchangeNegativity.lean`](BookProof/Phi4/ChapterScalarExchangeNegativity.lean)
  and [`ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean) prove
  that the bare number-changing exchange term `T = ∑_{j≠k} (a†_k)² a_j²` is symmetric on the core
  but unbounded below (`⟪ψ_m, T ψ_m⟫ = −2 chainCoef m ≤ −2 m² → −∞` on
  `ψ_m = |2m, 2m⟩ − |2m − 2, 2m + 2⟩`).

## Next Proofs for the Lean 4 Specialist (`R1`–`R4`, `R6` in [`PHI4_IMPROVEMENT_PLAN.md`](PHI4_IMPROVEMENT_PLAN.md))

Work strictly on **continuous** `L²(ℝ³_k × ℝ_φ)` / `𝓢(V, ℂ)` inside the Mehler / nested-Fock
formalism of [`book.tex`](book.tex), guided by the Cadabra2 derivations and Rust SIRK
measurements in `../unfer`:

1. **Real-symmetric time reversal & signed Duhamel amplitude defect (`R1`, `ChapterScalarAmplitudeDefect.lean`):**
   Motivated by `../unfer/fock_sirk/src/sm_defect.rs` (`conjugate_nested`, `amplitude_terms`,
   `amplitude_interval_terms`), define `conjL2` on `L²(ℝᵈ)`, prove it commutes with `momContModel`
   (`e^{+iτH} ψ = conjL2 (e^{-iτH} ψ)` when `conjL2 ψ = ψ`), and formalize the general finite-rank
   Duhamel state and signed return-amplitude defect bounds (`D = iVG − TV`, `ω_+ = max 0 (λ_max(Re G))`,
   `‖ℓ‖ + |∫₀ᵗ ⟪conjL2 (w (t−s)), r(s)⟫ ds| + ∫₀ᵗ F(t−s)‖r(s)‖ ds`, and `2a + a²`).
2. **Full outer & inner Borel PVM (`R2`, `ChapterScalarSpectralPvm.lean`):**
   Add `Pvm.map` in [`ChapterPvmMeasure.lean`](BookProof/InducedSystems/ChapterPvmMeasure.lean) and
   apply [`ChapterSpectralPvmGeneral.lean`](BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean)
   + [`ChapterBorelFunctionalCalculus.lean`](BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean)
   + `outerCayley_spectralMeasure_singleton_one_eq_zero` to construct **`outerPvm p`** and
   **`innerPvm p`** on `ℝ`, giving a `z = 1`-independent bounded Borel functional calculus
   (`e^{-itA}`, `e^{-tA}`, `(A - z)⁻¹`), `outerPvm p {0} = vacuumProj`,
   `outerPvm p (Set.Ioo 0 (contGap p)) = 0`, `outerPvm p (Set.Iio 0) = 0`, and
   `innerPvm p (Set.Iio (contGap p)) = 0` — closing the open scalar-measure boundary in
   `ChapterScalarSpectralMeasure.lean` and `ChapterScalarSpectral.lean`.
3. **Wire `Phi4` into `BookProof/Sirk/`, `ChapterUltrafinitistSirk`, and `ChapterOuterSemigroupFactorization` (`R3`):**
   - Instantiate [`ChapterCrouzeixSelfAdjoint.lean`](BookProof/Sirk/ChapterCrouzeixSelfAdjoint.lean)
     (`C = 1` on `[0, γ⁻¹]` for positive real shifts `(A + γ)⁻¹`), [`ChapterSirkPerSystem.lean`](BookProof/Sirk/ChapterSirkPerSystem.lean),
     and [`ChapterSirkPerSystemFlowBound.lean`](BookProof/Sirk/ChapterSirkPerSystemFlowBound.lean).
   - Compose [`ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean) (`window_solve_convergence`)
     with [`ChapterSirkSingleTimeShift.lean`](BookProof/Sirk/ChapterSirkSingleTimeShift.lean)
     (`singleTime_flow_tendsto_of_strongResAt`) to prove locally uniform convergence `e^{-it H_n} v → e^{-it H} v`.
   - Connect [`ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean)'s exact `ℚ`
     matrices to [`ChapterUltrafinitistSirk.lean`](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean)
     (`uSirk_isometry_decideGram`, `uSirk_ritz_residual_bound`, `uSirk_error_bound_leaky`) for a
     computable, Crouzeix-free rational certificate.
   - Instantiate [`ChapterOuterSemigroupFactorization.lean`](BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean)
     on `Model.inner_flow` and `outerStoneFlow p` (and document the `d = 4` real-symmetric Mehler
     semigroup connection to [`ChapterMehlerKernelSemigroup.lean`](BookProof/ReflectionPositivity/ChapterMehlerKernelSemigroup.lean)).
4. **Combined momentum+wall floor, sharp odd-`φ` floor (`39/64`), outer `Γ(P)` lift, and seeded Ritz bracket (`R4`):**
   Motivated by `momentum_support_tolerance_sweep` (`0.0779 < 7/64`) and `parity_gap_and_comparison_contrast`
   (`odd_ground > even_ground`), prove `dispersion_wall_combined_floor` (including high-`k` single-well
   closure `½√(k_eff² − λv²) + λv⁴/4` when `k_eff² ≥ λv²`), `harmonic_lower_bound_odd` (`(3α/2)‖ψ‖²`)
   and `momCont_inner_gap_odd` (`39/64` at `λ = v = 1`), the outer second-quantized parity lift `Γ(P)`,
   and `phi4_seeded_ritz_error` following [`ChapterYangMillsPacketFloor.lean`](BookProof/Qym/ChapterYangMillsPacketFloor.lean).
5. **Completed continuous-integral quartic Gram operator & continuous convolution theorems (`R6b`):**
   Directly resolving `ChapterScalarExchangeChain`'s `-2 m²` obstruction, define `packetQuarticGramFam`
   (`W_{jk} = (λ/4) ∫ ‖χ x‖² (f_j x)² (f_k x)²` on real Schwartz packets), prove `packetQuarticGram_posSemidef_of_real`,
   and apply [`ChapterFockCubicQuarticStability.lean`](BookProof/Toolbox/ChapterFockCubicQuarticStability.lean)'s
   `quart_form_eq` to prove `packetCompletedQuartic_quadForm_nonneg` and
   `packetFamilyOpWithCompletedQuartic_friedrichs_extension` in `ChapterScalarPacketQuarticCompletion.lean`,
   plus continuous Mehler–Hermite `(0,0)`/`(2,0)` convolution identities in `ChapterScalarFourierIntegral.lean`.

## Explicit Boundaries (Not Claimed)

Promoting the cross-momentum quartic convolution integral to an interacting self-adjoint
operator on all of $L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)$, constructing the unbounded
Borel functional calculus, establishing uniform-in-rank convergence rates for Hashimoto–SIRK,
and settling four-dimensional continuum $\lambda\varphi^4$ triviality remain outside what is
currently claimed or queued.
