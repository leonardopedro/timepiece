# Real scalar λφ⁴ in the nested Fock formalism

**Active work order (2026-12-04):** `R1`–`R9` below supersede `Q1`–`Q8` (completed 2026-11-28..12-02) and `P0`–`P13` (completed 2026-11-20..27), summarized in §4.
Every task MUST strictly adhere to the continuous-momentum SIRK / Mehler / nested-Fock formalism of [`book.tex`](book.tex) and [`../papers/Hashimoto.md`](../papers/Hashimoto.md): **only the Krylov space in the SIRK approximations is discrete, never space and never momentum space** ($\int_{\mathbb{R}^3} d^3k$). Lattice (`siteModel`, `twoSite`, `ScalarGrid`), static-jet (`jetModel`), and legacy Higgs (`sm_higgs_mechanism_sirk.rs`) artifacts are frozen comparisons only.

## Baseline & 2026-12-04 Cross-Repo Status Summary

`P0`–`P13`, `Q1`–`Q8`, and the 2026-12-01..03 spectral/PVM/exchange wave landed the continuous-momentum fibre benchmark `h_cont(k, φ) = ½ p_φ² + ½ |k|² φ² + (λ/4)(φ² − v²)²` on `L²(ℝ³_k × ℝ_φ)` across Lean 4, Cadabra2, and Rust:

- **Lean 4 ([`BookProof/Phi4/`](BookProof/Phi4/), [`Work/Phi4Audit.lean`](Work/Phi4Audit.lean)):**
  - [`ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean), [`ChapterScalarMomRankTwo.lean`](BookProof/Phi4/ChapterScalarMomRankTwo.lean), [`ChapterScalarMomOrbit.lean`](BookProof/Phi4/ChapterScalarMomOrbit.lean), [`ChapterScalarSectorOps.lean`](BookProof/Phi4/ChapterScalarSectorOps.lean), [`ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean): `momContModel`, rank-1 return loss (`17/8`, `553/32`), 11-mode `S₃` rank-2 Hashimoto–SIRK at shifts `(10, 5)` with `[319447/320000, 39999/40000]` at `t = 1/100`, `dΓ(h + cI) = dΓ(h) + c N_out`, `outerHam_oneParticle_eq`, and `window_solve_convergence`.
  - [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean) & [`ChapterScalarParityL2.lean`](BookProof/Phi4/ChapterScalarParityL2.lean): general-parameter `contAlpha`, `contGap = (7/32) contAlpha p` (`7/64` at `λ = v = 1`), `wall_completion`, `momCont_inner_gap`, `momCont_closure_floor`, `momCont_outer_gap`, `momCont_outer_gap_sub`, `shifted_well_comparison_false`, core `ℤ₂ × ℤ₂` parity commutation, and `L²(ℝ⁴)` unitaries `fieldParityL2` / `spatialParityL2` commuting with `clExt innerHam`.
  - [`ChapterScalarZeroVacuum.lean`](BookProof/Phi4/ChapterScalarZeroVacuum.lean), [`ChapterScalarSpectral.lean`](BookProof/Phi4/ChapterScalarSpectral.lean), [`ChapterScalarInnerSpectral.lean`](BookProof/Phi4/ChapterScalarInnerSpectral.lean), [`ChapterScalarSpectralMeasure.lean`](BookProof/Phi4/ChapterScalarSpectralMeasure.lean), [`ChapterScalarResolventIntegral.lean`](BookProof/Phi4/ChapterScalarResolventIntegral.lean): `momCont_vacuum_unique_ground`, `momCont_clExt_eq_zero_iff`, orthogonal vacuum projection `vacuumProj` (`P + (1 − P) = 1`, `A P = 0 = P A`), degenerate inner spectral picture (`momCont_inner_norm_gap`, no eigenvalue `< contGap p`), scalar Borel `outerSpectralMeasure ξ`, no-atom theorem at `z = 1` (`outerCayley_spectralMeasure_singleton_one_eq_zero`), and unconditional resolvent integral `∫ (λ + i)⁻¹ dμ_ξ = ⟪ξ, (A + i)⁻¹ ξ⟫`.
  - [`ChapterScalarFourierIntegral.lean`](BookProof/Phi4/ChapterScalarFourierIntegral.lean): `fourier_grad_energy_eq`, `localizedWall_energy`, `localizedWall_polarization`, and **unassumed** continuous dispersion & leakage floors (`dispersion_floor_composed_of_support`, `momentum_floor_of_fourier_support`, `grad_floor_of_support`, `dispersion_floor_composed_of_support_leakage` at `k₀√(1−δ)/2`, and `dispersion_floor_of_momentum_and_field_support`).
  - [`ChapterScalarPacketForm.lean`](BookProof/Phi4/ChapterScalarPacketForm.lean), [`ChapterScalarPacketFamily.lean`](BookProof/Phi4/ChapterScalarPacketFamily.lean), [`ChapterScalarExchangeNegativity.lean`](BookProof/Phi4/ChapterScalarExchangeNegativity.lean), [`ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean): continuous-`V` Schwartz packet family (`packetFamilyPSD_of_real`, `packetFamily_friedrichs_extension_of_real`) plus the proved negative theorem that the bare exchange hopping term `T = ∑_{j ≠ k} (a†_k)² a_j²` has `-2 chainCoef m ≤ -2 m² → −∞` on `|2m, 2m⟩ − |2m − 2, 2m + 2⟩` (`packetExchangeFam_two_unbounded_below`). *(Historical audit note: an earlier `A2` draft had marked `ChapterScalarPacketForm.lean` for retirement; that retirement was withdrawn on 2026-12-01 because the file is tracked, continuous-`V`, and the substrate of this chain.)*
- **Non-cyclic PVM & Borel calculus in corpus (landed 2026-12-02..03, not yet wired to `Phi4`):** [`BookProof/InducedSystems/ChapterPvmMeasure.lean`](BookProof/InducedSystems/ChapterPvmMeasure.lean), [`ChapterSpectralPvmGeneral.lean`](BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean), and [`ChapterBorelFunctionalCalculus.lean`](BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean) prove `spectralPvmGeneral` and bounded `borelCalculus` for **any** normal bounded operator without requiring a cyclic vector (`borelCalculus_indicator_eq_p`, `borelCalculus_eq_iff_independent`, `pvmMeasure_spectralPvmGeneral_eq_spectralMeasure`).
- **Cadabra2 ([`../unfer/docs/phi4_momentum_nested.cdb`](../unfer/docs/phi4_momentum_nested.cdb)):**
  41 `(0 = ok): 0` checks passing `scripts/verify_cdb_modules.sh --strict`, emitting [`../unfer/docs/fixtures/phi4_momentum_mehler.json`](../unfer/docs/fixtures/phi4_momentum_mehler.json), [`../unfer/docs/fixtures/phi4_localized_wall.json`](../unfer/docs/fixtures/phi4_localized_wall.json), and [`../unfer/docs/fixtures/phi4_momentum_convolution.json`](../unfer/docs/fixtures/phi4_momentum_convolution.json) (exact 3D continuous Mehler–Hermite convolutions `(0,0,0)*(0,0,0)`, `(2,0,0)*(0,0,0)`, `(2,0,0)*(0,2,0)` + Plancherel norms + `drop-cross-coordinate-factor` control).
- **Rust ([`../unfer/nested_fock_algebra/src/phi4_momentum.rs`](../unfer/nested_fock_algebra/src/phi4_momentum.rs), [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs), [`../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs), [`../unfer/fock_sirk/examples/phi4_momentum_sirk.rs`](../unfer/fock_sirk/examples/phi4_momentum_sirk.rs)):**
  `Q6`–`Q8` closed (`conjugate_nested` adjoint fix, step-wise degree-24 Taylor `amplitude_interval_terms`, rank-6 & rank-4 zero exclusion for both `λ: 1.0 → 1.1` and `width_k: 1.0 → 1.5` at `C = 12`, rank-3 negative finding, `C > 24` opt-in gate, continuous convolution tests). Dec 2026 engineering landed the coordinate window solve, Givens GMRES, Lanczos seed-column reference, AVX2/NEON SIMD kernels (`scripts/check-phi4-cross-target`, `scripts/compare-phi4-leaves`), resumable `scripts/sweep-phi4-cells`, the promoted 2026-12-02 44-cell record (`150.3 min`), `momentum_support_tolerance_sweep` (`1e-3..1e-9`, floor `0.077899 → 0.000777`), `scripts/check-phi4-doc-timings.py`, and 14 passing integration tests (`~44 s` release).

### Audited Opportunities & Remaining Soundness Gaps (2026-12-04, Closed by `R1`–`R9`)

| ID | Location | Finding / Cross-Repo Opportunity | Addressed By |
|---|---|---|---|
| **B1** | [`ChapterScalarSpectralMeasure.lean`](BookProof/Phi4/ChapterScalarSpectralMeasure.lean) vs [`InducedSystems/`](BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean) | `ChapterScalarSpectralMeasure` still stops at a **scalar** measure per vector, even though `ChapterSpectralPvmGeneral` + `ChapterBorelFunctionalCalculus` (Dec 2–3) now build `spectralPvmGeneral` and `borelCalculus` for arbitrary non-cyclic normal operators and `outerCayley_spectralMeasure_singleton_one_eq_zero` already excludes the `z = 1` atom for every vector. | `R2` |
| **B2** | [`BookProof/Sirk/`](BookProof/Sirk/ChapterSirkPerSystem.lean), [`ChapterUltrafinitistSirk.lean`](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean), [`sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs) | **0 of 46 `BookProof/Sirk/` chapters** currently instantiate `Phi4` (missing `ChapterCrouzeixSelfAdjoint`'s `C = 1` real-shift bound for positive `Phi4`, `ChapterSirkSingleTimeShift` + `window_solve_convergence` propagator convergence, `ChapterUltrafinitistSirk` rational certificate on `ChapterScalarMomRankTwo`, and `ChapterOuterSemigroupFactorization` on `outerStoneFlow`). Conversely, `sm_defect.rs`'s real-symmetric time-reversal identity `e^{+itH}ψ = conj(e^{-itH}ψ)` and signed Duhamel amplitude bound (`R1`) are not yet formalized in Lean. | `R1`, `R3`, `R8` |
| **B3** | [`VERIFY_PHI4_MOMENTUM.md`](../unfer/docs/VERIFY_PHI4_MOMENTUM.md) §8.5, [`ChapterScalarMomentumGap.lean`](BookProof/Phi4/ChapterScalarMomentumGap.lean), [`ChapterScalarParityL2.lean`](BookProof/Phi4/ChapterScalarParityL2.lean) | In the 2026-12-02 tolerance sweep, the pure-dispersion leakage floor `0.077899` (`δ = 1e-3`) sits below `contGap = 7/64 = 0.109375` because it ignores the quartic wall; combining `k_eff² = k₀²(1−δ)` with shifted `wall_completion` yields a strictly larger floor (and single-well closure `½√(k_eff²−λv²) + λv⁴/4` when `k_eff² ≥ λv²`). Also `parity_gap_and_comparison_contrast` compares the odd-`φ` sector against `7/64` instead of the sharp odd-parity harmonic floor `(3/2)α` (`39/64` at `λ = v = 1`), and `fieldParityL2` is not yet lifted to `Γ(P)` on `hbosonicFock`. | `R4`, `R5`, `R8` |
| **B4** | [`ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean) vs [`ChapterFockCubicQuarticStability.lean`](BookProof/Toolbox/ChapterFockCubicQuarticStability.lean) | Bare exchange `T = ∑_{j≠k} (a†_k)² a_j²` is unbounded below (`-2 m² → -∞`), because the diagonal normal-ordered `:φ⁴:` terms `(λ/4) W_{jj} (a†_j)² a_j²` were omitted. Completing the quartic with the continuous-integral Gram matrix `W_{jk} = (λ/4) ∫ |χ|² f_j² f_k² d³x ⪰ 0` and `ChapterFockCubicQuarticStability.quart_form_eq` restores positivity and Friedrichs self-adjointness; §7 of `phi4_momentum_nested.cdb` likewise omits odd-parity convolutions and the `Ψ_{αβ}` Gram matrix. | `R6`, `R9` |
| **B5** | [`sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs) (`amplitude_interval_terms`) & [`phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs) | `amplitude_interval_terms` does not assert/charge real symmetry of `(H, ψ)` or `orthogonality_defect` `‖V^*V − I‖`, collapses `coefficients` to `.hi` at line 832 before forming `residual`, integrates Taylor polynomials with plain-`f64` `gauss_legendre` instead of exact analytical interval polynomial integration `∑ c_k/(k+1)`, uses a heuristic `‖G‖²‖V‖ε` without checking `‖B⁻¹‖‖ΔB‖ < 1`, and prints `"sampled_values_enclosed": false`. Meanwhile, the test suite exercises only `n = 1` outer particle (`apply_outer_labels` unexercised), `t = 0.05` (no restarted SIRK to `t = 0.25..0.5`), and no real-shift `e^{-th}` benchmark. | `R7`, `R8`, `R9` |

---

## 1. Hard Framework Contract & Anti-Mixing Guardrails

Read this table before touching any file. **NEVER violate any row below:**

| Topic | **DO (Exact `book.tex` Continuous-Momentum Framework)** | **DO NOT (Forbidden Mixing)** |
|---|---|---|
| **Continuous momentum arena** | Work on continuous `L²(ℝ³_k × ℝ_φ)` with coordinates `(φ, k₁, k₂, k₃)` (`0 ↦ φ`, `1..3 ↦ k₁..k₃`), Mehler measure `e^{−(‖k‖²+φ²)/2}`, and continuous-variable product Hermites. Momentum integrals are `∫_{ℝ³} d³k`; **only the Krylov space in the SIRK approximations is discrete, not the momentum space**. Any finite Hermite truncation `C` in numerical resolvents is strictly a solver-internal basis truncation converging strongly as `C → ∞` (`Model.window_solve_convergence`). | **NEVER** discretize momentum space into finite mode spans (`q₀ e₀ + q₁ e₁`) or sums `∑_m` / `∑_Q` over a box. **NEVER** use a spatial lattice (`siteModel`, `ScalarGrid`) as the primary model. **NEVER** introduce spatial-derivative jet constraints for `λφ⁴`. |
| **Gradient & quartic potential** | In `h_cont`, the continuous quadratic gradient is `½ |k|² φ²` and the wall is `(λ/4)(φ² − v²)²` (**retaining `λv⁴/4`**). For the continuous cross-momentum localized wall on `𝓢(ℝ³)`, compute continuous Plancherel/convolution integrals `∫_{ℝ³} d³Q |B_χ(Q)|² = ∫_{ℝ³} d³x |χ(x)|² (φ(x)² − v²)²` with exact factor `6` (`3λ/2`) in `(a f₀ + b f₁)⁴`, background `(λv⁴/4) ∫ |χ|²`, and when including multi-packet normal-ordered quartics, keep the full continuous-integral Gram matrix `W_{jk} = (λ/4) ∫ |χ|² f_j² f_k² d³x ⪰ 0`. | **NEVER** decouple `k` from `φ` (`jetModel`), **NEVER** drop `λv⁴/4` or normal-order away contractions, **NEVER** Taylor-expand around `±v`, **NEVER** treat bare exchange `∑_{j≠k} (a†_k)² a_j²` without its diagonal `W_{jj}` terms as bounded below, and **NEVER** turn classical test integrals into a discrete 2-mode momentum Hamiltonian. |
| **Outer enclosure (Quadratic Ordering)** | Assemble the complete inner operator `h` first, then apply a **single** outer lift `H = dΓ(h) = ∫ d³k dφ a†(k,φ) h(k,φ) a(k,φ) = ∑ᵢⱼ ⟨eᵢ, h eⱼ⟩ C†(eᵢ) A(eⱼ)` (`book.tex` lines 4030–4059), where `{eᵢ}` is a countable orthonormal basis of continuous functions on `ℝ³_k × ℝ_φ` (NOT discrete momentum points). | **NEVER** replace `dΓ(B²)` by `dΓ(B)²`. **NEVER** add number-changing outer terms. **NEVER** pull Euclidean OS / lattice Wilson hierarchy into this track. |
| **CCR convention** | `Q = b† + b`, `P = i(b† − b)/2 = −i∂`, so `[Q, P] = +i`. Only `φ` (`0`) carries conjugate momentum `p_φ`; `(k₁, k₂, k₃) ∈ ℝ³` are continuous momentum multipliers. | **NEVER** decouple `φ` and `p_φ` into independent modes. |
| **Mass gap terminology** | Distinguish: (1) `H Ω = 0` (outer vacuum annihilation); (2) absolute inner lower bound `⟨ψ, hψ⟩ ≥ μ‖ψ‖²` (`μ > 0`) lifting to `nμ` on the `n`-particle outer sector and unique outer vacuum ground state; (3) odd–even inner excitation splitting and the odd-`φ` sector floor (`39/64` vs `7/64`). | **NEVER** call `E₁ − E₀` an outer vacuum gap. **NEVER** claim `h_cont`'s fibre gap settles cross-momentum QFT or 4D triviality. |
| **Hashimoto–SIRK numerics** | Use `JointKrylovMethod::ShiftInvert`, physical shifts `γ_j = (N − j d)/t` (`Hashimoto.md` §4), `B = V†(γI + iPHP)⁻¹V`, `G = γI − B⁻¹`, and unprojected defect `D = iVG − HV`. Conjugate `w(t-s)` for `e^{+i(t-s)H}ψ` on verified real-symmetric `(H, ψ)`, account for `orthogonality_defect`, integrate polynomial Taylor enclosures analytically (`∑ c_k/(k+1)`) in outward `Interval` arithmetic, and restart (`t/K`) when `‖G‖ t` grows. | **NEVER** call sampled floating-point trapezoid estimates `"certified"`. **NEVER** drop `orthogonality_defect` or `‖B⁻¹‖‖ΔB‖ < 1` checks from an interval enclosure. **NEVER** run `C > 24` sweeps at fixed rank `m ≤ 4` when inside-window error is Krylov-rank-limited. |
| **Cadabra2 rules** | Stems `≥ 4` chars before `_` inside `@(...)`; no trailing `#` on `:=`; print `(0 = ok): 0` and pin `len(...)` guards so `scripts/verify_cdb_modules.sh --strict` reports `[PASS]`. | **NEVER** link Cadabra2 into Rust or accept `[NOTE]` as pass. |
| **Lean 4 hygiene** | Lines `≤ 100` chars, no trailing whitespace, zero `sorry`, and `Work/Phi4Audit.lean` reports only `[propext, Classical.choice, Quot.sound]`. | **NEVER** invent axioms, `sorry`, or lines `> 100` chars. |

---

## 2. Exact Mathematical Reference

### 2.1 Continuous-Momentum Inner Model `momContModel` & Continuous Convolution Integrals (`P0`–`Q8`)

- **Inner Hamiltonian on continuous `L²(ℝ³_k × ℝ_φ)`:**
  $$h_{\mathrm{cont}}(\vec{k}, \phi) = \frac{1}{2} p_\phi^2 + \frac{1}{2}(k_1^2 + k_2^2 + k_3^2)\phi^2 + \frac{\lambda}{4}(\phi^2 - v^2)^2,$$
  with general lower-bound candidate `contAlpha p := min (1/(2 v²)) (min (1/2) (λ/2))`, `contGap p := (7/32) * contAlpha p` (`7/64` at `λ = v = 1`).
- **Continuous momentum-support dispersion floor:** on any $\psi$ in the quadratic-form domain with ball-mass fraction $\delta \in [0, 1)$ below radius $k_0$, $\frac{1}{2}\langle \psi, (p_\phi^2 + |\vec{k}|^2\phi^2)\psi\rangle \ge \frac{k_0\sqrt{1-\delta}}{2}\|\psi\|^2$ (`dispersion_floor_composed_of_support_leakage`), reducing to $\frac{k_0}{2}\|\psi\|^2$ at $\delta = 0$.
- **Continuous composite-pair quartic integral on $\mathcal{S}(\mathbb{R}^3)$:**
  With $\Psi_\phi(Q) = \int_{\mathbb{R}^3} \hat{\phi}(p)\,\hat{\phi}(Q - p)\,d^3p$ (`psiField φ Q`) and $B_\chi(\phi)(Q) = (\hat{\chi} * \Psi_\phi)(Q) - v^2 \hat{\chi}(Q)$ (`localizedWall_fourier`), Plancherel (`localizedWall_energy`) gives
  $$\frac{\lambda}{4}\int_{\mathbb{R}^3} |B_\chi(\phi)(Q)|^2\,d^3Q = \frac{\lambda}{4}\int_{\mathbb{R}^3} |\chi(x)|^2 \big(\phi(x)^2 - v^2\big)^2\,d^3x \ge 0.$$

### 2.2 New Cross-Pollinated Identities (`R1`–`R9`)

- **Real-symmetric time reversal & signed Duhamel amplitude bound (`R1`, `R5`, `R7`):**
  Let $J$ be complex conjugation in the real Mehler basis ($J = \mathrm{conjL2}$). Whenever $H$ is real-symmetric ($J H \subseteq H J$) and $J\psi = \psi$, $e^{+i\tau H}\psi = J(e^{-i\tau H}\psi)$. With $D = iVG - HV$, $\ell = (I - V V^*)\psi$, $r(s) = D e^{sG} V^*\psi$, $w(s) = V e^{sG} V^*\psi$, and $F(\tau) = \int_0^\tau \|r(s)\|\,ds$, Duhamel gives
  $$|\langle\psi, e^{-itH}\psi\rangle - \langle\psi, w(t)\rangle| \le \|\ell\| + \Big|\int_0^t \langle J w(t-s), r(s)\rangle\,ds\Big| + \int_0^t F(t-s)\|r(s)\|\,ds.$$
- **Combined momentum+wall completion & odd-`φ`-parity floor (`R4`, `R5`, `R8`):**
  With effective momentum-squared floor $k_{\mathrm{eff}}^2 = k_0^2(1-\delta)$ (`multiplier_floor_of_ball_mass`),
  1. For $0 < \alpha^2 \le k_{\mathrm{eff}}^2 + \lambda v^2$, completing the square around $\phi^2 - v^2 - (\alpha^2 - k_{\mathrm{eff}}^2)/\lambda$ gives
     $$\mu_{\mathrm{comb}}(\alpha, k_{\mathrm{eff}}) = \frac{\alpha}{2} + \frac{\lambda v^4}{4} - \frac{\lambda}{4}\left(v^2 + \frac{\alpha^2 - k_{\mathrm{eff}}^2}{\lambda}\right)^2$$
     (or when $k_{\mathrm{eff}}^2 \ge \lambda v^2$, choosing $\alpha = \sqrt{k_{\mathrm{eff}}^2 - \lambda v^2}$ cancels the quadratic term identically, leaving $\frac{1}{2}\sqrt{k_{\mathrm{eff}}^2 - \lambda v^2} + \frac{\lambda v^4}{4}$ — explicitly retaining $\lambda v^4/4$!).
  2. On the `φ`-odd subspace (`fieldParity ψ = -ψ`), the one-mode harmonic identity sharpens from $\alpha/2$ to $3\alpha/2$:
     $$\frac{3\alpha}{2}\|\psi\|^2 \le \frac{1}{2}\big(\|P_0 \psi\|^2 + \alpha^2 \|X_0 \psi\|^2\big),$$
     raising the unit-parameter floor (`λ = v = 1, α = 1/2`) from $7/64 = 0.109375$ to **$39/64 = 0.609375$** (`5.57×`).
- **Completed continuous-integral quartic Gram operator (`R6`, `R9`):**
  For any finite family of real Schwartz packets $\chi_j \in \mathcal{S}(\mathbb{R}^3)$, the localized quartic matrix $W_{jk} = \frac{\lambda}{4}\int_{\mathbb{R}^3} |\chi(x)|^2 \chi_j(x)^2 \chi_k(x)^2\,d^3x$ is a symmetric Gram matrix in $L^2(\mathbb{R}^3, |\chi|^2 dx)$, hence $W \succeq 0$. Restoring its diagonal terms turns the bare exchange operator of [`ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean) into the completed normal-ordered quartic
  $$Q_{\mathrm{comp}} = \sum_{j,k=0}^{n-1} W_{jk} (a_k^\dagger)^2 a_j^2, \qquad \langle u, Q_{\mathrm{comp}} u\rangle = \int_{\mathbb{R}^3} |\chi(x)|^2 \Big\|\sum_{j=0}^{n-1} \chi_j(x)^2 a_j^2 u\Big\|^2 d^3x \ge 0$$
  (verified algebraically via [`ChapterFockCubicQuarticStability.lean`](BookProof/Toolbox/ChapterFockCubicQuarticStability.lean)'s `quart_form_eq`).
- **Pushforward Borel PVM & positive real-shift Crouzeix (`R2`, `R3`, `R8`):**
  Pushing forward [`ChapterSpectralPvmGeneral.lean`](BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean)'s `spectralPvmGeneral (outerCayleyCLM p)` along `outerEnergy p` gives a projection-valued measure `outerPvm p : Pvm ℝ (hbosonicFock (L2dSpace 4))` whose Born measure agrees with `outerSpectralMeasure p ξ`; because `z = 1` carries zero spectral mass for every vector, `borelCalculus` is invariant at `z = 1`. Because `momContModel p` is strictly positive, real-shifted `(A + γ)⁻¹` has numerical range inside `[0, γ⁻¹]` and unconditional Crouzeix constant `C = 1` via [`ChapterCrouzeixSelfAdjoint.lean`](BookProof/Sirk/ChapterCrouzeixSelfAdjoint.lean).

### Bidirectional Cross-Pollination Map

| Source Discovery | Target Pillar | How One Motivates the Other (`R1`–`R9`) |
|---|---|---|
| Rust `sm_defect.rs` (`conjugate_nested` + signed overlap) | Lean (`R1`) & Cadabra (`R5`) | Formalize `e^{+itH}ψ = conj(e^{-itH}ψ)` and signed Duhamel amplitude bound (`R1`); check rank-2 signed-overlap sharpening in exact `ℚ` (`R5`) |
| Lean `R1` + `sm_defect.rs` audit (`B5`) | Rust (`R7`) | Assert real-symmetry & `orthogonality_defect`, keep `ComplexInterval` `coefficients`, replace `f64` Gauss–Legendre with exact analytical interval integration `∑ c_k/(k+1)` |
| Corpus `InducedSystems` (`ChapterSpectralPvmGeneral`, `ChapterBorelFunctionalCalculus`) | Lean (`R2`) | Upgrade `ChapterScalarSpectralMeasure` to full non-cyclic `outerPvm`/`innerPvm` + bounded Borel calculus on `ℝ` |
| Corpus `Sirk/` (`ChapterCrouzeixSelfAdjoint`, `ChapterSirkSingleTimeShift`), `ChapterUltrafinitistSirk`, `ChapterOuterSemigroupFactorization` | Lean (`R3`) & Rust (`R8`, `R9`) | Wire `Phi4` into `BookProof/Sirk/` (`C = 1` real shifts, propagator convergence, `ℚ` U-SIRK on `ChapterScalarMomRankTwo`, `Γ(e^{-ith})` factorization), and add Rust real-shift `e^{-th}`, restarted SIRK, and 2-particle outer factorization tests |
| Rust `momentum_support_tolerance_sweep` (`0.0779 < 7/64`) & `parity_gap` (`odd_ground > even_ground`) | Lean (`R4`) & Cadabra (`R5`) & Rust (`R8`) | Combine `k_eff² = k₀²(1−δ)` with shifted `wall_completion` (incl. `k_eff² ≥ λv²` single-well closure retaining `λv⁴/4`) and prove `39/64` odd-`φ` floor (`R4`, `R5`), then assert both in Rust (`R8`) |
| Lean `ChapterScalarExchangeChain` (`-2m² → -∞`) + `ChapterFockCubicQuarticStability` (`quart_form_eq`) | Cadabra (`R6a`), Lean (`R6b`), Rust (`R9`) | Restore diagonal `:φ⁴:` Gram matrix `W ⪰ 0` in Cadabra + Lean + Rust to contrast completed quartic (`≥ 0`) against bare exchange (`-2 chainCoef(m)`), and extend §7 continuous convolutions to odd parity + `Ψ_{αβ}` Gram |

---

## 3. Active Atomic Work Order (`R1`–`R9`)

Execute in dependency order (`R1`–`R4` can proceed in parallel after reading; `R5`–`R6` feed `R7`–`R9`; `R9` closes the cross-repo gate). Every task keeps momentum space **100% continuous** ($\int_{\mathbb{R}^3} d^3k$): only the SIRK Krylov space is discrete.

### `R1` — Real-Symmetric Time Reversal & Finite-Rank Signed Duhamel Amplitude Defect in Lean 4
- **Motivated by:** [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs) (`conjugate_nested`, `amplitude_terms`, `amplitude_interval_terms`) and [`../unfer/docs/VERIFY_PHI4_MOMENTUM.md`](../unfer/docs/VERIFY_PHI4_MOMENTUM.md) §8.2–§8.3.
- **Read:** `BookProof/Phi4/ChapterScalarSirk.lean`, `BookProof/Phi4/ChapterScalarMomOrbit.lean`, `BookProof/Phi4/ChapterScalarMomentumGap.lean`, `BookProof/Sirk/ChapterSirkTrotterKato.lean`.
- **Create / Edit:** new `BookProof/Phi4/ChapterScalarAmplitudeDefect.lean` (or extend `BookProof/Phi4/ChapterScalarSirk.lean`), `BookProof.lean`, `Work/Phi4Audit.lean` (lines `≤ 100` chars, zero `sorry`).
- **Prove:**
  1. Define the `L²(ℝᵈ)` complex-conjugation antiunitary `conjL2 : L2d d → L2d d` (extending coefficientwise polynomial conjugation on `polyGaussCore`) and prove it commutes with `(momContModel p).innerHam` and `clExt (momContModel p).innerHam`, yielding the time-reversal identity `e^{+iτ H} ψ = conjL2 (e^{-iτ H} ψ)` for any real-symmetric seed `conjL2 ψ = ψ`.
  2. Prove the general finite-rank Duhamel state & signed return-amplitude defect bounds for any self-adjoint `T : UnboundedSelfAdjoint H`, isometric (or near-isometric with explicit orthogonality defect) `V : ℂ^m → H`, reduced generator `G`, `D = i V G - T V`, `ℓ = ψ - V c`, `r(s) = D e^{sG} c`, `w(s) = V e^{sG} c`:
     - `‖e^{-itT} ψ - w(t)‖ ≤ ‖ℓ‖ + ∫₀ᵗ ‖r(s)‖ ds ≤ ‖ℓ‖ + t ‖D‖ ‖c‖ exp(ω_+ t)` where `ω_+ = max 0 (λ_max(Re G))`;
     - `|⟪ψ, e^{-itT} ψ⟫ - ⟪ψ, w(t)⟫| ≤ ‖ℓ‖ + |∫₀ᵗ ⟪conjL2 (w (t - s)), r(s)⟫ ds| + ∫₀ᵗ F(t - s) ‖r(s)‖ ds` (`F(τ) = ∫₀^τ ‖r‖`), plus the quadratic probability charge `| |a|² - |b|² | ≤ 2|a - b| + |a - b|²`.
  3. Register all new theorems in `Work/Phi4Audit.lean`.
- **Verify:**
  ```bash
  cd /home/leo/Projects/timepiece && export PATH="/home/leo/.elan/bin:$PATH" && \
    lake build BookProof.Phi4.ChapterScalarAmplitudeDefect Work.Phi4Audit
  ```

### `R2` — Full Non-Cyclic Borel PVM (`outerPvm`, `innerPvm`) & `z = 1`-Independent Borel Functional Calculus
- **Motivated by:** [`BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean`](BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean) and [`BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean`](BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean) (landed 2026-12-02..03).
- **Read:** `BookProof/InducedSystems/ChapterPvmMeasure.lean`, `BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean`, `BookProof/InducedSystems/ChapterBorelFunctionalCalculus.lean`, `BookProof/Phi4/ChapterScalarSpectralMeasure.lean`, `BookProof/Phi4/ChapterScalarResolventIntegral.lean`, `BookProof/Phi4/ChapterScalarSpectral.lean`, `BookProof/Phi4/ChapterScalarInnerSpectral.lean`.
- **Edit / Create:** `BookProof/InducedSystems/ChapterPvmMeasure.lean` (`Pvm.map`), new `BookProof/Phi4/ChapterScalarSpectralPvm.lean`, `BookProof.lean`, `Work/Phi4Audit.lean`, plus restate the closed boundaries in `ChapterScalarSpectralMeasure.lean` and `ChapterScalarSpectral.lean`.
- **Prove:**
  1. In `ChapterPvmMeasure.lean`, add `Pvm.map (P : Pvm X H) {f : X → Y} (hf : Measurable f) : Pvm Y H` (`E ↦ P.p (f ⁻¹' E)`) and `pvmMeasure_map`.
  2. In `BookProof/Phi4/ChapterScalarSpectralPvm.lean`:
     - Instantiate `spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)` and push forward along `outerEnergy p` (`measurable_outerEnergy`) to obtain **`outerPvm p : Pvm ℝ (hbosonicFock (L2dSpace 4))`**, identifying `pvmMeasure (outerPvm p) ξ = outerSpectralMeasure p ξ` via `pvmMeasure_spectralPvmGeneral_eq_spectralMeasure`.
     - Using `outerCayley_spectralMeasure_singleton_one_eq_zero` for every cyclic generator `ξ` together with `borelCalculus_eq_iff_independent`, prove that bounded Borel functional calculus `f ↦ borelCalculus (outerCayleyCLM p) _ (f ∘ outerEnergy p)` is **independent of the `z = 1` convention** (covering `e^{-itA}`, `e^{-tA}` for `t ≥ 0`, `(A - z)⁻¹`, and rational SIRK filters).
     - Identify the gap projections: `outerPvm p {0} = vacuumProj`, `outerPvm p (Set.Ioo 0 (contGap p)) = 0`, and `outerPvm p (Set.Iio 0) = 0`.
     - Build the parallel `innerPvm p : Pvm ℝ (L2d 4)` from `Model.inner_flow` and prove `innerPvm p (Set.Iio (contGap p)) = 0`.
  3. Register in `Work/Phi4Audit.lean`.
- **Verify:**
  ```bash
  cd /home/leo/Projects/timepiece && export PATH="/home/leo/.elan/bin:$PATH" && \
    lake build BookProof.InducedSystems.ChapterPvmMeasure BookProof.Phi4.ChapterScalarSpectralPvm Work.Phi4Audit
  ```

### `R3` — Wire `Phi4` into `BookProof/Sirk/`, `ChapterUltrafinitistSirk`, and `ChapterOuterSemigroupFactorization`
- **Motivated by:** the `0/46` `Phi4` coverage in `BookProof/Sirk/`, [`ChapterCrouzeixSelfAdjoint.lean`](BookProof/Sirk/ChapterCrouzeixSelfAdjoint.lean), [`ChapterSirkSingleTimeShift.lean`](BookProof/Sirk/ChapterSirkSingleTimeShift.lean), [`ChapterUltrafinitistSirk.lean`](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean), and [`ChapterOuterSemigroupFactorization.lean`](BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean).
- **Read:** `BookProof/Sirk/ChapterCrouzeixSelfAdjoint.lean`, `BookProof/Sirk/ChapterSirkPerSystem.lean`, `BookProof/Sirk/ChapterSirkPerSystemFlowBound.lean`, `BookProof/Sirk/ChapterSirkSingleTimeShift.lean`, `BookProof/Phi4/ChapterScalarWindows.lean`, `BookProof/Phi4/ChapterScalarMomRankTwo.lean`, `BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean`, `BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean`.
- **Edit / Create:** `BookProof/Sirk/ChapterSirkPerSystem.lean`, `BookProof/Sirk/ChapterSirkPerSystemFlowBound.lean` (or new `BookProof/Phi4/ChapterScalarSirkIntegration.lean` + `Work/Phi4Audit.lean`), `BookProof.lean`.
- **Prove:**
  1. **Positive real-shift Crouzeix (`C = 1`):** instantiate `ChapterCrouzeixSelfAdjoint.sirk_error_bound_selfAdjoint` on `(momContModel p).innerHam` / `outerSelfAdjoint p` for real-shifted `(A + γ)⁻¹` (`Σ = [0, γ⁻¹]`), plus `IsShiftInvertC` (`ChapterSirkSpectralGeometry`) from `Model.mehler_sirk` in `ChapterSirkPerSystem` / `ChapterSirkPerSystemFlowBound`.
  2. **Window propagator convergence:** compose `ChapterScalarWindows.window_solve_convergence` with `ChapterSirkSingleTimeShift.singleTime_flow_tendsto_of_strongResAt` to prove locally uniform convergence `e^{-it H_n} v → e^{-it H} v` of finite-window Stone flows on `L²(ℝ³_k × ℝ_φ)`.
  3. **Computable `ℚ` U-SIRK certificate:** feed `ChapterScalarMomRankTwo`'s exact rational matrices (`hWin`, `gram`, `res5`, `V`) into `ChapterUltrafinitistSirk` (`uSirk_isometry_decideGram`, `uSirk_ritz_residual_bound`, `uSirk_error_bound_leaky`) for a `noncomputable`-free, Crouzeix-free rational resolvent/Ritz certificate.
  4. **Outer semigroup factorization:** instantiate `ChapterOuterSemigroupFactorization` on `Model.inner_flow` and `outerStoneFlow p` (showing `Γ(e^{-it h})|_{𝓕^{(n)}}` agrees with `e^{-it dΓ(h)}`), and cross-reference `ChapterMehlerKernelSemigroup` (`d = 4` real-symmetric Euclidean Mehler semigroup).
- **Verify:**
  ```bash
  cd /home/leo/Projects/timepiece && export PATH="/home/leo/.elan/bin:$PATH" && \
    lake build BookProof.Sirk.ChapterSirkPerSystem BookProof.Sirk.ChapterSirkPerSystemFlowBound \
      BookProof.Phi4.ChapterScalarSirkIntegration Work.Phi4Audit
  ```

### `R4` — Combined Momentum+Wall Floor, Sharp Odd-`φ` Floor (`39/64`), Outer `Γ(P)` Lift, and Seeded Ritz Bracket
- **Motivated by:** [`../unfer/docs/VERIFY_PHI4_MOMENTUM.md`](../unfer/docs/VERIFY_PHI4_MOMENTUM.md) §8.5 (`0.0779 < 7/64` pure-dispersion leakage floor), [`../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`](../unfer/fock_sirk/tests/phi4_momentum_sirk.rs) (`parity_gap_and_comparison_contrast`), and [`BookProof/Qym/ChapterYangMillsPacketFloor.lean`](BookProof/Qym/ChapterYangMillsPacketFloor.lean) (`seeded_ritz_error`).
- **Read:** `BookProof/Phi4/ChapterScalarMomentumGap.lean`, `BookProof/Phi4/ChapterScalarFourierIntegral.lean`, `BookProof/Phi4/ChapterScalarParityL2.lean`, `BookProof/Qym/ChapterYangMillsPacketFloor.lean`.
- **Edit:** `BookProof/Phi4/ChapterScalarMomentumGap.lean`, `BookProof/Phi4/ChapterScalarFourierIntegral.lean`, `BookProof/Phi4/ChapterScalarParityL2.lean`, `Work/Phi4Audit.lean`.
- **Prove:**
  1. **`dispersion_wall_combined_floor`:** combine `multiplier_floor_of_ball_mass` (`k_eff² = k₀²(1 − δ)`) with shifted `wall_completion` (`α²` shifted by `k_eff²`) so the inner floor improves monotonically with `k_eff`, strictly beats `max(contGap p, k_eff/2)`, and at `k_eff² ≥ λv²` yields the single-well closure `½√(k_eff² − λv²) + λv⁴/4` (with `λv⁴/4` retained!).
  2. **`harmonic_lower_bound_odd` & `momCont_inner_gap_odd`:** on `fieldParity ψ = -ψ` (`φ`-odd polynomials on `polyGaussCore`, generalized to `parityL2`), prove `(3α/2) ‖ψ‖² ≤ ½(‖P₀ ψ‖² + α²‖X₀ ψ‖²)` via Hermite ladder parity (`⟨ψ, a₀† a₀ ψ⟩ ≥ 1` on odd polynomials) and deduce the sharp unit odd floor **`39/64`** (and general `(λ, v)` `contGapOdd p`).
  3. **Outer `Γ(P)` parity lift:** lift `fieldParityL2` and `spatialParityL2` to `hbosonicFock (L2dSpace 4)` via second-quantized unitary `Γ(U)` (`ChapterYangMillsSecondQuantizationFock` / `ChapterScalarOuter`), proving commutation with `outerSelfAdjoint p` / `outerPvm p`.
  4. **`phi4_seeded_ritz_error`:** port QYM's `seeded_ritz_error` bracket (`floor ≤ E ≤ E_seed ⇒ |E_ritz − E| ≤ E_seed − floor`) using `contGap p` (`contGapOdd p`) and `unitMomCont` seed expectation `17/8` (`59/8`).
- **Verify:**
  ```bash
  cd /home/leo/Projects/timepiece && export PATH="/home/leo/.elan/bin:$PATH" && \
    lake build BookProof.Phi4.ChapterScalarMomentumGap BookProof.Phi4.ChapterScalarFourierIntegral \
      BookProof.Phi4.ChapterScalarParityL2 Work.Phi4Audit
  ```

### `R5` — Cadabra2 Extensions: Combined Floor, Odd-Parity `39/64`, Rank-2 Signed Duhamel Integral, and 2-Particle Outer Check
- **Motivated by:** `R1`, `R4`, and [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs).
- **Read:** `../unfer/docs/phi4_momentum_nested.cdb`, `../unfer/docs/PHI4_ANALYTIC_PLAN.md`.
- **Edit:** `../unfer/docs/phi4_momentum_nested.cdb`, `../unfer/docs/fixtures/phi4_momentum_mehler.json` (or additive schema-compatible extension / separate section).
- **Implement inside `phi4_momentum_nested.cdb` (preserving all 41 existing `(0 = ok): 0` checks!):**
  1. Combined momentum+wall square completion in both `k_eff² < λv²` and `k_eff² ≥ λv²` regimes (`½√(k_eff² − λv²) + λv⁴/4`), plus a `distinguish` mutation control dropping `λv⁴/4` at high `k`.
  2. Odd-`φ`-parity `3α/2` identity on `He₁(φ)`, unit odd floor `39/64`, and full odd-seed variance from `act(He(1, x))` (verifying variance in exact `ℚ` against `59/8` mean).
  3. Exact rational rank-2 signed Duhamel amplitude-overlap polynomial integral on the 11-mode `S₃` benchmark at `t = 1/100` (computing the rational/Taylor bound on `|⟨w(t−s), r(s)⟩|` + replacement term and comparing against the state-error interval `[319447/320000, 39999/40000]`).
  4. Explicit 2-particle outer factorization check (`dΓ(h)` action on `|ψ, ψ⟩` vs `dΓ(h)²` and `Γ(e^{-ith})` factorized action to `O(t²)`).
- **Verify:**
  ```bash
  cd /home/leo/Projects/unfer && bash scripts/verify_cdb_modules.sh --strict | grep -E 'phi4_|VERDICT'
  ```

### `R6` — Completed Quartic Gram Operator (Resolving `ChapterScalarExchangeChain`) & Odd-Parity Continuous Convolutions (Cadabra2 + Lean 4)
- **Motivated by:** [`BookProof/Phi4/ChapterScalarExchangeChain.lean`](BookProof/Phi4/ChapterScalarExchangeChain.lean) (`packetExchangeFam_two_unbounded_below`) and [`BookProof/Toolbox/ChapterFockCubicQuarticStability.lean`](BookProof/Toolbox/ChapterFockCubicQuarticStability.lean) (`quart_form_eq`).
- **Read:** `BookProof/Phi4/ChapterScalarPacketFamily.lean`, `BookProof/Phi4/ChapterScalarExchangeChain.lean`, `BookProof/Toolbox/ChapterFockCubicQuarticStability.lean`, `BookProof/Phi4/ChapterScalarFourierIntegral.lean`, `../unfer/docs/phi4_momentum_nested.cdb`.
- **Implement:**
  1. **Cadabra2 (`R6a`, in `phi4_momentum_nested.cdb`):**
     - Compute the continuous-integral `2×2` localized quartic Gram matrix `W_{jk} = (λ/4) ∫_{ℝ³} |χ(x)|² f_j(x)² f_k(x)² d³x` (`W ≻ 0`), verify `⟨ψ_m, Q_comp ψ_m⟩ ≥ 0` on `ψ_m = |2m, 2m⟩ − |2m − 2, 2m + 2⟩` for `m = 1, 2, 3`, and add a `distinguish` mutation control dropping diagonal `W_{00}, W_{11}` that recovers `-2 chainCoef(m) < 0`.
     - Extend §7 of `phi4_momentum_nested.cdb` and `docs/fixtures/phi4_momentum_convolution.json` with odd-parity continuous Mehler–Hermite convolutions `(1,0,0)*(1,0,0)`, `(1,0,0)*(0,1,0)` and the `3×3` Gram matrix `∫_{ℝ³} Ψ_{αβ}(Q) Ψ_{γδ}(Q) d³Q` (`≻ 0`).
  2. **Lean 4 (`R6b`, new `BookProof/Phi4/ChapterScalarPacketQuarticCompletion.lean` + `ChapterScalarFourierIntegral.lean` + `Work/Phi4Audit.lean`):**
     - Define `packetQuarticGramFam` (`W_{jk} = (λ/4) ∫ ‖χ x‖² (f_j x)² (f_k x)²` on real Schwartz packets), prove `packetQuarticGram_posSemidef_of_real`, assemble `packetCompletedQuartic := ∑_{j,k} W_{jk} (a†_k)² a_j²`, and use `ChapterFockCubicQuarticStability.quart_form_eq` (`Re⟪u, a†² a² u⟫ = ‖a² u‖²`) to prove **`packetCompletedQuartic_quadForm_nonneg`** and **`packetFamilyOpWithCompletedQuartic_friedrichs_extension`**, directly resolving `ChapterScalarExchangeChain`'s bare-exchange obstruction.
     - Add closed-form `(0,0)`/`(2,0)` continuous Mehler–Hermite convolution lemmas in `ChapterScalarFourierIntegral.lean` matching `phi4_momentum_convolution.json`.
- **Verify:**
  ```bash
  cd /home/leo/Projects/unfer && bash scripts/verify_cdb_modules.sh --strict | grep -E 'phi4_|VERDICT'
  cd /home/leo/Projects/timepiece && export PATH="/home/leo/.elan/bin:$PATH" && \
    lake build BookProof.Phi4.ChapterScalarPacketQuarticCompletion BookProof.Phi4.ChapterScalarFourierIntegral Work.Phi4Audit
  ```

### `R7` — Harden `sm_defect.rs::amplitude_interval_terms` Against Audited Soundness Gaps (`B5`)
- **Motivated by:** `R1` and the 2026-12-04 audit of [`../unfer/fock_sirk/src/sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs).
- **Read:** `../unfer/fock_sirk/src/sm_defect.rs` (lines 700–1325), `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`.
- **Edit:** `../unfer/fock_sirk/src/sm_defect.rs`, `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`.
- **Implement:**
  1. Assert/charge **real symmetry** of `(H, ψ)` (or add the imaginary-part defect when non-real) and explicitly charge `orthogonality_defect` `‖V^*V − I‖` inside `amplitude_interval_terms` (removing the silent `V^*V = I` assumption).
  2. Preserve `ComplexInterval` for `coefficients` when constructing `residual` and `interval_coefficients` (removing the `.hi` collapse at line 832).
  3. Replace the plain-`f64` Newton `gauss_legendre` quadrature on the degree-`2(K − 1)` Taylor polynomials with **exact analytical interval polynomial integration** `∫₀¹ (∑_k c_k x^k) dx = ∑_k c_k / (k + 1)` in outward-rounded `Interval`/`ComplexInterval` arithmetic (eliminating node/weight rounding assumptions and accelerating evaluation).
  4. Verify the small-perturbation condition `‖B⁻¹‖ ‖ΔB‖ < 1` before applying Neumann-series shift-residual inflation (`1 / (1 − ‖B⁻¹‖‖ΔB‖)`), and update the stale `"sampled_values_enclosed": false` JSON field to accurately describe the enclosed interval vs point-evaluation tiers.
- **Verify:**
  ```bash
  cd /home/leo/Projects/unfer && cargo test -p fock_sirk --release sm_defect && \
    cargo test -p fock_sirk --release --test phi4_momentum_sirk
  ```

### `R8` — Lean-Inspired Numerical Probes: Real-Shift `e^{-th}`, Restarted SIRK, Certified Parity Certificates, and Combined Floor
- **Motivated by:** `R3` (`ChapterCrouzeixSelfAdjoint`, `ChapterSirkRestart`, `ChapterSirkCertificateReader`) and `R4` (`dispersion_wall_combined_floor`, `39/64` odd floor).
- **Read:** `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`, `../unfer/fock_sirk/examples/phi4_momentum_sirk.rs`, `../unfer/nested_fock_algebra/src/phi4_momentum.rs`.
- **Edit:** `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`, `../unfer/fock_sirk/examples/phi4_momentum_sirk.rs`.
- **Implement:**
  1. **Real-shift Euclidean semigroup benchmark:** solve `(h + γ)⁻¹` at `C = 8..12` for `e^{-t h}` (`t = 0.05, 0.25`) and verify monotonicity `⟨ψ, e^{-t h} ψ⟩ ≤ e^{-contGap t}` matching `ChapterCrouzeixSelfAdjoint` (`C = 1`).
  2. **Restarted Hashimoto–SIRK (`t = 0.25, 0.5`):** run `K = 5, 10` restarts of step `Δt = 0.05` at `C = 12, m = 4..6`, confirming `‖G‖ Δt` stays bounded while cumulative `amplitude_interval_terms` tracks the long-time return probability cleanly (`ChapterSirkRestart`).
  3. **Odd/even parity Ritz certificates:** emit `ChapterSirkCertificateReader`-compatible even and odd parity-sector Ritz + residual certificates, asserting the sharp `39/64` odd-sector floor (`R4`) and `phi4_seeded_ritz_error` bracket.
  4. **Combined momentum+wall floor & high-`k` single-well probe:** compute and record the `R4` combined floor beside `momentum_support` (showing it strictly exceeds `7/64`), plus a high-`k` (`width_k = 2.5`) test witnessing the `½√(k_eff² − λv²) + λv⁴/4` single-well regime.
- **Verify:**
  ```bash
  cd /home/leo/Projects/unfer && cargo test -p fock_sirk --release --test phi4_momentum_sirk
  ```

### `R9` — Bind `R5`/`R6` Fixtures, Contrast Completed Quartic vs Bare Exchange, Add 2-Particle Outer SIRK Test, and Run Cross-Repo Gate
- **Motivated by:** `R3` (`ChapterOuterSemigroupFactorization`), `R5`, `R6`, and `B5`.
- **Read:** `../unfer/nested_fock_algebra/src/phi4_momentum.rs`, `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`, `../unfer/docs/VERIFY_PHI4_MOMENTUM.md`.
- **Edit:** `../unfer/nested_fock_algebra/src/phi4_momentum.rs`, `../unfer/fock_sirk/tests/phi4_momentum_sirk.rs`, `../unfer/docs/VERIFY_PHI4_MOMENTUM.md` (append §9 with regenerated digests/timings when implemented).
- **Implement:**
  1. Bind `R5`/`R6` Cadabra2 fixture outputs (odd-parity continuous Mehler–Hermite convolutions, `3×3` `Ψ_{αβ}` Gram matrix, and `2×2` localized quartic Gram matrix `W`) in `nested_fock_algebra/src/phi4_momentum.rs`.
  2. Add a numerical `|2m, 2m⟩ − |2m − 2, 2m + 2⟩` witness contrasting bare exchange (`-2 chainCoef(m) < 0`) with the completed continuous-integral Gram quartic (`≥ 0`).
  3. Add a **2-particle outer factorization** SIRK test (`|ψ, ψ⟩` in `hbosonicFock`, verifying `P_2(t) = P_1(t)^2` to solver precision against `ChapterOuterSemigroupFactorization`, dynamically exercising `apply_outer_labels` and `dΓ(h)² ≠ dΓ(h²)`).
- **Final Cross-Repo Verification Gate (ALL must exit `0`):**
  ```bash
  # 1. timepiece (all Phi4 Lean 4 modules + Work.Phi4Audit + health + links + GitBook drift)
  cd /home/leo/Projects/timepiece && \
    export PATH="/home/leo/.elan/bin:$PATH" && \
    lake build BookProof.Phi4.ChapterScalarMehler BookProof.Phi4.ChapterScalarMomentum \
      BookProof.Phi4.ChapterScalarMomentumGap BookProof.Phi4.ChapterScalarParityL2 \
      BookProof.Phi4.ChapterScalarFourierIntegral BookProof.Phi4.ChapterScalarZeroVacuum \
      BookProof.Phi4.ChapterScalarSpectral BookProof.Phi4.ChapterScalarInnerSpectral \
      BookProof.Phi4.ChapterScalarSpectralMeasure BookProof.Phi4.ChapterScalarResolventIntegral \
      BookProof.Phi4.ChapterScalarSpectralPvm BookProof.Phi4.ChapterScalarMomRankTwo \
      BookProof.Phi4.ChapterScalarMomOrbit BookProof.Phi4.ChapterScalarSectorOps \
      BookProof.Phi4.ChapterScalarWindows BookProof.Phi4.ChapterScalarSirk \
      BookProof.Phi4.ChapterScalarAmplitudeDefect BookProof.Phi4.ChapterScalarSirkIntegration \
      BookProof.Phi4.ChapterScalarPacketForm BookProof.Phi4.ChapterScalarPacketFamily \
      BookProof.Phi4.ChapterScalarExchangeNegativity BookProof.Phi4.ChapterScalarExchangeChain \
      BookProof.Phi4.ChapterScalarPacketQuarticCompletion Work.Phi4Audit && \
    nix-shell -p python3 --run "bash scripts/health.sh" && \
    nix-shell -p python3 --run "python3 scripts/check-links" && \
    bash scripts/check-gitbook-drift

  # 2. unfer (Cadabra2 strict gate + Rust tests + doc/timings/attribution gates)
  cd /home/leo/Projects/unfer && \
    bash scripts/verify_cdb_modules.sh --strict && \
    cargo test -p nested_fock_algebra phi4 && \
    cargo test -p fock_sirk --release sm_defect && \
    cargo test -p fock_sirk --release --test phi4_momentum_sirk && \
    cargo run --release -p fock_sirk --example phi4_momentum_sirk > /tmp/phi4_sweep_check.json && \
    python3 -m json.tool /tmp/phi4_sweep_check.json > /dev/null && \
    python3 scripts/check-phi4-doc-timings.py && \
    python3 scripts/check-links && \
    bash scripts/check-attribution
  ```

---

## 4. Completed Baseline Reference (`P0`–`P13`, `Q1`–`Q8`, and 2026-12-01..03 Wave)

| Phase | Target | Outcome as of 2026-12-04 |
|---|---|---|
| `P0` | `nested_fock_algebra/src/phi4_scalar.rs` | **DONE**: Frozen lattice comparison quarantined; Gram tail weights fixed. |
| `P1`–`P3`, `Q4` | `phi4_momentum_nested.cdb`, `phi4_momentum_mehler.json`, `phi4_localized_wall.json`, `phi4_momentum_convolution.json`, `VERIFY_PHI4_MOMENTUM.md` | **PASS** (41 strict checks): continuous `h_cont`, `11×3` `S₃` table, rank-2 `[319447/320000, 39999/40000]`, localized wall, and 3D continuous Mehler–Hermite convolutions + Plancherel norms. |
| `P4`–`P10`, `Q1`–`Q3`, `Q5` | `ChapterScalarMehler`, `ChapterScalarMomentum`, `ChapterScalarMomentumGap`, `ChapterScalarFourierIntegral`, `ChapterScalarMomRankTwo`, `ChapterScalarMomOrbit`, `ChapterScalarSectorOps`, `ChapterScalarWindows`, `Work/Phi4Audit` | **PROVED**: general `(λ, v)` `momCont_inner_gap` (`7/64` at unit params), `momCont_closure_floor`, `momCont_outer_gap`, `momCont_dispersion_floor`, `dispersion_floor_composed_of_support` / `_leakage` (`k₀√(1−δ)/2`), `fourier_grad_energy_eq`, `localizedWall_polarization`, `outerHam_add_const`, `window_solve_convergence`. *(Retirement of `ChapterScalarPacketForm.lean` withdrawn 2026-12-01.)* |
| Dec 1–3 Spectral & Exchange Wave | `ChapterScalarParityL2`, `ChapterScalarZeroVacuum`, `ChapterScalarSpectral`, `ChapterScalarInnerSpectral`, `ChapterScalarSpectralMeasure`, `ChapterScalarResolventIntegral`, `ChapterScalarPacketForm`, `ChapterScalarPacketFamily`, `ChapterScalarExchangeNegativity`, `ChapterScalarExchangeChain` | **PROVED**: `L²` parities commuting with `clExt`, unique outer vacuum (`momCont_vacuum_unique_ground`), orthogonal `vacuumProj`, degenerate inner picture, scalar `outerSpectralMeasure` + no-atom at `z = 1` resolvent integral, continuous-`V` PSD packet family (`packetFamily_friedrichs_extension_of_real`), and bare-exchange unboundedness below (`packetExchangeFam_two_unbounded_below`). *(Dec 2–3 `ChapterSpectralPvmGeneral` + `ChapterBorelFunctionalCalculus` landed in `InducedSystems/`, ready for `R2`.)* |
| `P11`–`P13`, `Q6`–`Q8`, Dec 2026 | `phi4_momentum.rs`, `sm_defect.rs`, `tests/phi4_momentum_sirk.rs`, `examples/phi4_momentum_sirk.rs`, `phi4_momentum_sirk_sweep.json` | **EXECUTED**: `conjugate_nested` adjoint fix, `amplitude_interval_terms` excluding zero on both `λ` and `width_k` at ranks 6 and 4, continuous convolution tests, coordinate + Givens + Lanczos + AVX2/NEON solver, promoted 44-cell `150.3 min` sweep record + `momentum_support_tolerance_sweep`, 14 passing integration tests. |
