# Euclidean fields, Mehler coordinates and nested-Fock reconstruction

## 2026-12-19 Framework Reset: Continuous `book.tex` Formalism vs Mainstream Lattice Comparison (READ FIRST)

> **FRAMEWORK RESET (MANDATORY):** Earlier sections of `cftproof.md` drifted into **mainstream coordinate-space lattice discretization** — introducing spatial grids of spacing $a$ and box side $L$, site counts $D_{3\mathrm{D}}(a, L) = c(L/a)^3$ and $D_{4\mathrm{D}} = c T L^3/a^4$, Bałaban lattice blocking $a_q = a_0 2^{-q} \to 0$, spatial-box limits $L \to \infty$, mainstream momentum convolutions $\int \widehat A(q)\widehat A(k-q)\,d^3q$, and treating $N \to \infty$ time-sliced path integrals at "fixed spatial regulators $(a, L, R)$" as a prerequisite for continuous QFT existence.
> All primary constructive/reconstruction work MUST follow [`book.tex`](book.tex)'s **continuous SIRK / Mehler / nested-Fock formalism** (`CF1`–`CF5` below). The Wilson/Bałaban lattice archives (`../OpenAI-*`, `C0–C10`, and the `M ↔ a` dictionary) are **external mainstream-comparison bridges only** — never a prerequisite inside `book.tex`'s formalism.

Companion plans:
[PHI4 improvement plan](PHI4_IMPROVEMENT_PLAN.md) ·
[PHI4_ININ_FRG_PLAN.md](PHI4_ININ_FRG_PLAN.md) ·
[PHI4 analytic & 1-loop FRG plan](../unfer/docs/PHI4_ANALYTIC_PLAN.md) ·
[PLAN_LEAN_SPECIALIST_QYM_FLOW.md](PLAN_LEAN_SPECIALIST_QYM_FLOW.md) ·
[PLAN_LEAN_SPECIALIST_QED_FLOW.md](PLAN_LEAN_SPECIALIST_QED_FLOW.md) ·
[SM_ESA_COMPLETION_PLAN.md](SM_ESA_COMPLETION_PLAN.md) ·
[HONEST_BOUNDARIES_SM.md](HONEST_BOUNDARIES_SM.md) ·
[softmodes.md](softmodes.md) ·
[CFT_REVIEW.md](CFT_REVIEW.md)

### Hard Framework Contract (`DO / DO NOT`)

| Topic | **DO (Exact `book.tex` Continuous SIRK / Mehler / Nested-Fock Formalism)** | **DO NOT (Forbidden Mainstream / Lattice Mixing)** |
|---|---|---|
| **Direct continuous theory without lattice spacing** | [`book.tex`](book.tex) (lines 3716–3755, 3961–4059, 6486–6530, 7002–7120, 7412–7442) defines continuous QFT directly on decoupled $L^2(\mathbb{R}^3_k \times \mathbb{R}^d_{\mathrm{field}})$ (with spinor/ghost tensor factors where present) and lifts once via Quadratic Ordering $H = d\Gamma(h)$ (`BookProof/ChapterSecondQuantizationFriedrichs.lean`: $\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}$ unconditionally on `hbosonicFock`) — **zero lattice spacing $a$, zero spatial box $L$, zero UV renormalization prerequisite**. For matter-coupled gauge theories (QCD, EW+Higgs, SM), the inner space is $L^2(\mathbb{R}^3_k \times \mathbb{R}^{40}_Q) \otimes \mathcal{F}_{\mathrm{CAR}}(96)$ and second quantization uses the **Koszul-signed graded outer Fock space** $\Gamma_s(H_{\mathrm{even}}) \otimes \Gamma_a(H_{\mathrm{odd}})$ ([`ChapterSmGradedFockEsa.lean`](BookProof/Sm/ChapterSmGradedFockEsa.lean): `dGammaGraded_esa`, `smPhysical96_gradedOuter_esa`, `smPhysical96_gradedOuter_stone_flow`), not purely bosonic `hbosonicFock`. | **NEVER** claim continuous $\phi^4$, QED, QYM, QCD, EW, or SM existence in `book.tex`'s formalism awaits a lattice $a \to 0$ / $L \to \infty$ limit, and **NEVER** embed $(a, L)$ lattice regulators inside primary `book.tex` definitions. |
| **Quadratic derivatives → direct Fourier without convolution** | On decoupled $L^2(\mathbb{R}^3_x \times \mathbb{R}^d_{\mathrm{field}})$, $[\partial_{x_j}, \text{field}] = 0$ and $\partial_{x_j}^\dagger = -\partial_{x_j}$. In QYM, $\frac{1}{2}[W_{ia}, U_{ia}] = 0$ kills the cubic derivative cross term in $\frac{1}{2} B_{ia}^\dagger B_{ia}$; in QED, Maxwell $\frac{1}{2}|\nabla_x\times\vec{A}|^2$ is purely quadratic and Dirac $-i\vec{\alpha}\cdot\nabla_x \mapsto \vec{\alpha}\cdot\vec{k}$ is algebraic; in $\phi^4$, $|\nabla_x\phi|^2$ is quadratic; and in the full SM ([`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean), `smMomContModel`), $[W_r, U_r] = 0$ generalizes across **all 49 SM bosonic squares** (gluon $B^G$, weak $B^W$, hypercharge $B^B$, and all 12 realified Higgs covariant derivatives $D_i\varphi_a$). Thus 3D Fourier transform maps $\partial_{x_j} \mapsto i k_j$ directly into continuous $\vec{k}\in\mathbb{R}^3$ **without convolution**: [`ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean) (`momContModel`), [`ChapterYangMillsMomCont.lean`](BookProof/Qym/ChapterYangMillsMomCont.lean) (`ymMomContModel` `h_0 + g² V_4`), [`ChapterQedMomCont.lean`](BookProof/Qed/ChapterQedMomCont.lean) (`qedMomContModel`), and [`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean) (`smMomContModel`). | **NEVER** write mainstream momentum-space convolution $\int_{\mathbb{R}^3} \widehat A_i^b(q)\widehat A_j^c(k-q)\,d^3q$ as `book.tex`'s inner Hamiltonian, and **NEVER** replace continuous $\mathbb{R}^3_k$ by discrete momentum modes or spatial lattice sites $D(a,L) = c(L/a)^3$. |
| **Discrete solver budget vs continuous space/time** | **ONLY the SIRK Krylov rank $m$ and solver-internal Hermite degree cutoff $C \to \infty$ (plus dyadic CRT precision) are discrete.** Reuse proved time-discretization-free Shift-Invert SIRK + Friedrichs/Stone/PVM modules: [`ChapterHashimotoShiftInvert.lean`](BookProof/Sirk/ChapterHashimotoShiftInvert.lean), [`ChapterSirkSingleTimeShift.lean`](BookProof/Sirk/ChapterSirkSingleTimeShift.lean), [`ChapterYangMillsFriedrichsFlow.lean`](BookProof/Qym/ChapterYangMillsFriedrichsFlow.lean), [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean), [`ChapterYangMillsSpectralPvm.lean`](BookProof/Qym/ChapterYangMillsSpectralPvm.lean), [`ChapterYangMillsDynamicOps.lean`](BookProof/Qym/ChapterYangMillsDynamicOps.lean), [`ChapterYangMillsDynamicLiveCert.lean`](BookProof/Qym/ChapterYangMillsDynamicLiveCert.lean). | **NEVER** treat Krylov rank $m$, Hermite cutoff $C$, or $N$-slice Trotter time discretization as physical coordinate/momentum lattice cutoffs (`solver_never_refines_cutoff`). |
| **External Wilson/Bałaban archives (`../OpenAI-*`) & `H0–H6` scope** | Keep `H0–H3` (Mehler Feynman–Kac representation of the already-defined continuous $e^{-\tau h_F}$ at fixed $T > 0$) and `H5–H6` (global/scalar SSB via Mehler-center shift or `SpatialPrior.cond` respecting Elitzur's theorem) free of spatial lattice cutoffs $(a, L)$, while treating `../OpenAI-*` Wilson-lattice constructions, `C0–C10`, and the `M ↔ a` dictionary strictly as an **optional external mainstream-comparison bridge**. | **NEVER** mix Lean 4.32 archive axioms (`OpenAI-*`) into 4.28 `BookProof`, **NEVER** omit $Z \ge z > 0$ when normalizing Strang path integrals, and **NEVER** claim OS reconstruction / Euclidean equivalence implies a Yang–Mills mass gap (`ChapterEquivalenceNoGap.lean`). |
| **Gauge constraints, CAR ghosts & chiral Dirac boundary** | Impose non-abelian gauge constraints on the positive-definite CAR-ghost Weyl+Coulomb BRST ladder ([`ChapterYangMillsLongitudinalBrstDensity.lean`](BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean), [`ChapterQcdWeylBrstDensity.lean`](BookProof/Sm/ChapterQcdWeylBrstDensity.lean), [`ChapterEwWeylBrstDensity.lean`](BookProof/Sm/ChapterEwWeylBrstDensity.lean), [`ChapterSm1GenWeylBrstDensity.lean`](BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean)) using mixed density matrices diagonal in $(\vec{k}, A_\parallel^a)$ (`DensityMix` / `YmLongDiagMixedDensity`) while keeping transverse gauge modes ($G_\perp, W_\perp, B_\perp$), Higgs $\varphi$, and chiral fermions arbitrary in $H_\perp$; separate lower-bounded bosonic heat semigroups ($h_B^{\mathrm{cont}} \ge \mu_{\mathrm{SM}} > 0$) from first-order chiral Dirac $\sum_j k_j \otimes \alpha^j$, which is unbounded below along negative helicity (`smPhysical96_freeDirac_unbounded_below`). | **NEVER** claim longitudinal coherent states $\lvert\alpha_\parallel\rangle\langle\alpha_\parallel\rvert$ or non-normal $a_\parallel^a$ enforce the gauge constraint (`ymLongAnnih_nonNormal`, `cohMultiMode_longMomSq_ge`, `su2_ymCohFpMat_singular_imag`), **NEVER** invoke an indefinite Krein-metric obstruction on the positive-definite CAR-ghost Coulomb/longitudinal route (`genBrstGhostCAR`), and **NEVER** apply raw $e^{-\tau h}$ to the unprojected first-order chiral Dirac operator. |

### Reset Continuous Work Order (`CF1`–`CF5`)

| ID | Target & anchor modules | Continuous deliverable |
|---|---|---|
| **`CF1`** | [`ChapterMehlerTrajMeasure.lean`](BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean), [`ChapterWeightedPathMeasure.lean`](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean), [`ChapterStrangOperator.lean`](BookProof/OSReconstruction/ChapterStrangOperator.lean), [`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean) | **Continuous-space `H3` (`P0`–`P3`):** Close the Mehler–OU Feynman–Kac representation directly for the continuous lower-bounded bosonic inner operators (`momContModel`, `qedMomContModel`, `ymMomContModel`, and bosonic SM `smMomContModel` with $h_B^{\mathrm{cont}} \ge \mu_{\mathrm{SM}} > 0$) at fixed $T > 0$ without invoking spatial lattice parameters $(a, L)$. First-order chiral Dirac requires Dirac-sea polarization / Grassmann OS reflection rather than raw bosonic Feynman–Kac (`smPhysical96_freeDirac_unbounded_below`). |
| **`CF2`** | [`ChapterHashimotoShiftInvert.lean`](BookProof/Sirk/ChapterHashimotoShiftInvert.lean), [`ChapterHeatSemigroupBoundedTransfer.lean`](BookProof/Sirk/ChapterHeatSemigroupBoundedTransfer.lean), [`ChapterYangMillsDynamicOps.lean`](BookProof/Qym/ChapterYangMillsDynamicOps.lean) | **Unbounded Euclidean Trotter–Kato (`H4`):** Transfer strong-resolvent convergence $(K_n + \gamma)^{-1} \to (K + \gamma)^{-1}$ ($K_n \ge 0$) to continuous Euclidean heat semigroups $e^{-\tau K_n} \to e^{-\tau K}$, paired with real-shift $C = 1$ Shift-Invert SIRK contraction and `.T` Duhamel enclosures. |
| **`CF3`** | [`ChapterOverlapCollapse.lean`](BookProof/OSReconstruction/ChapterOverlapCollapse.lean), [`ChapterDisplacedMehlerMean.lean`](BookProof/OSReconstruction/ChapterDisplacedMehlerMean.lean), [`ChapterGaugeVariantVanishing.lean`](BookProof/ChapterGaugeVariantVanishing.lean), [`ChapterEwWeylBrstDensity.lean`](BookProof/Sm/ChapterEwWeylBrstDensity.lean) | **Continuous global/scalar SSB (`H5`–`H6`):** Lift overlap collapse and Weyl displacement $D(v)^\dagger h D(v)$ / `SpatialPrior.cond` (`book.tex` L6741–6749) on continuous $\phi^4$ double-well and the **4-component $SU(2)_L \times U(1)_Y$ Higgs doublet + 4 Hermitian Yukawa sector** (`ewBosGaussDer_covPhi`, `ewBosGaussDer_phiNormSq`, $(\lambda/4)(\lvert\varphi\rvert^2 - v^2)^2$, `sm_higgs_k0_excitation_gap`) while preserving Elitzur gauge non-breaking (`no_spontaneous_gauge_symmetry_breaking`) and keeping dynamical EWSB open. |
| **`CF4`** | [`ContinuumManifest.lean`](BookProof/OSReconstruction/ContinuumManifest.lean), [`ChapterBridgeGapInvariance.lean`](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean) | **Optional external Wilson/Bałaban comparison bridge (`C0–C10`):** Quarantine all $(a, L)$ lattice spacing, `D(a, L)` site counts, Bałaban blocking, and `../OpenAI-*` observable-matching dictionaries strictly as comparative translation theorems, never as `book.tex` existence prerequisites. |
| **`CF5`** | [`PHI4_IMPROVEMENT_PLAN.md`](PHI4_IMPROVEMENT_PLAN.md), [`PLAN_LEAN_SPECIALIST_QYM_FLOW.md`](PLAN_LEAN_SPECIALIST_QYM_FLOW.md), [`PLAN_LEAN_SPECIALIST_QED_FLOW.md`](PLAN_LEAN_SPECIALIST_QED_FLOW.md), [`SM_ESA_COMPLETION_PLAN.md`](SM_ESA_COMPLETION_PLAN.md), [`HONEST_BOUNDARIES_SM.md`](HONEST_BOUNDARIES_SM.md), [`softmodes.md`](softmodes.md) | **Honest boundary & cross-repo sync:** Keep `scripts/check-links` and `../unfer/scripts/check-non-claims` at `0` errors; anchor proved continuous realization, unshifted 1-Universe ground-energy floors ($\lambda_0(h) \ge \mu > 0$, `U4`), and global symmetries in [`ChapterYangMillsMomContGap.lean`](BookProof/Qym/ChapterYangMillsMomContGap.lean), [`ChapterYangMillsSUNSymmetry.lean`](BookProof/Qym/ChapterYangMillsSUNSymmetry.lean), [`ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean) (global $SU(N)$ vs `suNMomCont_local_shift_not_comm`), [`ChapterYangMillsK0ExcitationGap.lean`](BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean) / [`Work/YangMillsK0ExcitationGapAudit.lean`](Work/YangMillsK0ExcitationGapAudit.lean) (`SM8` / `Y13`), and [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean) ($\vec{P}_{\mathrm{tot}} = \vec{0}$ / `DensityMix`). **Proved qualitative Tier-3 rest-frame excitation mass gaps:** closed for all $SU(N)$ ($N \ge 2, g \neq 0$) in [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) / [`Work/YangMillsK0MassGapAudit.lean`](Work/YangMillsK0MassGapAudit.lean) (`suN_ymK0Inner_exists_excited_form_gap`, `suN_ymK0Inner_singlet_excited_mass_gap`, `suN_ymK0InnerPvm_excited_spectral_gap`, `su2_ymK0Inner_singlet_excited_mass_gap`, `su3_ymK0Inner_singlet_excited_mass_gap`) and sectorwise in [`ChapterSmExistenceUniqueness.lean`](BookProof/Sm/ChapterSmExistenceUniqueness.lean) / [`Work/SmFullFormalizationAudit.lean`](Work/SmFullFormalizationAudit.lean) (`sm_sector_mass_gap_dichotomy`: gapped QCD `sm_qcd_k0_singlet_mass_gap`, weak `sm_weak_k0_singlet_mass_gap`, radial Higgs `sm_higgs_k0_excitation_gap` vs. provably gapless unbroken $U(1)_{\mathrm{em}}$ photon `smMomCont_photon_ir_no_gap`). Record `Y4` (`HamControlsChargeOnCore`) as **REFUTED** on both QYM and SM jet cores (`not_hamControlsChargeOnCore`, `sm163_not_hamControlsChargeOnCore`), superseded by the 4-stage positive-definite CAR-ghost Weyl+Coulomb BRST + $A_\parallel$-diagonal ladder (QYM 78/78 → QCD 22/22 → EW+Higgs 31/31 → 1-Gen SM 30/30). Keep explicitly **OPEN**: quantitative infinite-space SIRK lower bounds (`SM7`), unbounded $L^2$ closure of $\Omega_{\mathrm{SM}}$ and Stone/Euclidean descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$ + outer graded-Fock lift, chiral-Dirac Euclidean continuation beyond Dirac-sea/Grassmann polarization, local 4D field $O(4)$ / `OS3` (`WR5`), `EF5`, and the Tier-4 Clay Millennium / Osterwalder–Schrader 4D continuum Yang–Mills mass gap. |


---

## 2026-12-30 Proof Plan: 4D Euclidean field theory from nested-Fock/Mehler with the 3-momentum constraint

This is the active proof plan for extending `book.tex`'s continuous nested-Fock/Mehler formalism to four-dimensional Euclidean field theory. It replaces slice-by-slice and numerical progress tracking. A gate closes only when its mathematical theorem is proved, with all hypotheses stated. Finite-time/time-sliced path lemmas and solver runs are supporting inputs, not the target and not progress by themselves. Section C lists what this repository already proves and which part of each gate is still missing.

### A. Fixed objects and the meaning of the 3-momentum constraint

1. **Inner one-particle space.** Use the continuous three-momentum space from `book.tex` and `momContModel`:
   $$ \mathfrak h = L^2(\mathbb R^3_k \times \mathbb R^d_\phi), \qquad k=(k_1,k_2,k_3), $$
   for the chosen field species: $\mathbb R^d_\phi=\mathbb R$ for a real scalar, and the corresponding colour/spinor factors for QED or Yang–Mills. For the full Standard Model, the inner space is $L^2(\mathbb R^3_k \times \mathbb R^{40}_Q) \otimes \mathcal F_{\mathrm{CAR}}(96)$, splitting into the lower-bounded bosonic sector `smMomContModel` on `L2d 43` ($h_B^{\mathrm{cont}} \ge \mu_{\mathrm{SM}} > 0$) and the full coupled chiral-Dirac operator `smPhysical96` ([`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean), [`ChapterSmMomContFullEsa.lean`](BookProof/Sm/ChapterSmMomContFullEsa.lean)). There is no spatial lattice spacing and no spatial box.
2. **Inner Hamiltonian and outer semigroup.** Let $h=h_0+V$ be the self-adjoint nonnegative inner Hamiltonian on a specified form domain, with $h_0$ the continuous-momentum kinetic/Gaussian part and $V$ the interaction. Define the nested-Fock Hamiltonian $H=d\Gamma(h)$ and its Euclidean semigroup $S(\tau)=e^{-\tau H}=\Gamma(e^{-\tau h})$ on each outer $N$-particle sector, with the empty outer vacuum fixed. For matter-coupled gauge theories (QCD, EW+Higgs, SM), the outer lift is the Koszul-signed graded Fock space $\Gamma_s(H_{\mathrm{even}}) \otimes \Gamma_a(H_{\mathrm{odd}})$ ([`ChapterSmGradedFockEsa.lean`](BookProof/Sm/ChapterSmGradedFockEsa.lean)); raw $e^{-\tau h}$ requires lower-boundedness, which holds automatically for $\phi^4$, QYM, and bosonic SM (`smMomContModel`), while first-order chiral Dirac $\sum_j k_j \otimes \alpha^j$ is unbounded below along negative helicity (`smPhysical96_freeDirac_unbounded_below`) and requires Dirac-sea polarization / Grassmann OS reflection. The reference/cyclic state is a specified translation-invariant state on the physical sector, not the empty outer vacuum.
3. **Total 3-momentum and its constraint (plus longitudinal gauge coordinates).** Spatial translation on the inner space is the unitary multiplication operator
   $$ U_1(a)=e^{i a\cdot k}, \qquad a\in\mathbb R^3, $$
   with outer lift $U(a)=\Gamma(U_1(a))$. Let $P_{\mathrm{tot}}$ be the self-adjoint generator of $U(a)$. Because $k=0$ has Lebesgue measure zero, $\mathfrak h$ has no nonzero vector with $P_{\mathrm{tot}}=0$ (`no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`). Therefore the rest-frame constraint is imposed mathematically on the **translation-invariant algebra and on the state**, not by projecting onto a nonexistent $P=0$ vector:
   $$ \mathcal A_0=\{A\mid U(a)AU(a)^*=A\ \forall a\in\mathbb R^3\}, \qquad \omega_0=\omega|_{\mathcal A_0}, $$
   where $\omega$ is a translation-invariant KMS, stationary, or finite translation-mixture (`DensityMix`/`translationMix`) state. Equivalently, after Fourier transform in the spatial separation, total momentum conservation is the distributional identity $\sum_j k_j=0$ on every $n$-point function. This is the precise 3-momentum constraint used below. In gauge theories (QYM, QCD, EW, SM), the **exact same measure-zero / non-normalizable obstruction repeats in the longitudinal gauge coordinates** $A_\parallel^a = (\vec{k}\cdot\vec{A}^a)/|k|$: neither non-normal $a_\parallel^a$ nor longitudinal coherent states work (`ymLongAnnih_nonNormal`, `cohMultiMode_longMomSq_ge`, `su2_ymCohFpMat_singular_imag`), so physical rest-frame gauge states are simultaneously diagonal in $(\vec{k}, A_\parallel^a)$ (`DensityMix` + `YmLongDiagMixedDensity`), keeping transverse gauge modes ($G_\perp, W_\perp, B_\perp$), Higgs $\varphi$, and fermions arbitrary in $H_\perp$ over positive-definite CAR ghosts (`genBrstGhostCAR`, no indefinite Krein metric).
4. **Schwinger functions in the rest frame.** For the physical field insertions $\Phi_j$ from the equal-time algebra, with spatial translations acting covariantly, define for ordered Euclidean times $\tau_1>\cdots>\tau_n$ and spatial positions $x_j\in\mathbb R^3$:
   $$ S_n^{\omega}(\tau_1,x_1;\dots;\tau_n,x_n)
      = \omega\!\left(\Phi_1(x_1)\,
        e^{-(\tau_1-\tau_2)(H-E_0)}\Phi_2(x_2)\cdots
        e^{-(\tau_{n-1}-\tau_n)(H-E_0)}\Phi_n(x_n)\right), $$
   with the stationary/KMS normalization and smearing by Schwartz test functions on $\mathbb R^4$ where insertions are distributions. The transfer form is the same `euclidWord`/`euclidMoment` hierarchy, but for the unbounded inner Hamiltonian and the full continuous 4D test algebra. Translation invariance in $x_j$ makes $S_n$ depend on relative positions and gives the momentum-conservation law above. Time translation gives stationarity; the Euclidean time reflection $\Theta:\tau\mapsto-\tau$ acts on the right half-space algebra. The exact symmetries are $\mathbb R_\tau\times\mathbb R^3\rtimes O(3)\times\mathbb Z_2^\Theta$; full $O(4)$ is a separate theorem, not part of the definition.
5. **Null total 3-momentum in some inertial referential $\iff$ timelike 4-momentum ($P^\mu P_\mu = M^2 > 0$, $P^0 > 0$, center-of-mass OS compatibility).** Following [`book.tex`](book.tex) L4305–4418, for any nonzero future-directed total energy-momentum 4-vector $P^\mu = (E, \vec{P})$, there exists an inertial reference frame in which the full system has null total 3-momentum ($\Lambda P = (M, \vec{0})$, $M > 0$) **if and only if** $P^\mu$ is strictly timelike ($P^\mu P_\mu = E^2 - |\vec{P}|^2 = M^2 > 0$, $E > 0$; equivalently, the system admits a center of mass). *Forward direction:* `exists_boost_massive` ([`ChapterWignerLittleGroup.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroup.lean)). *Converse & non-timelike impossibility:* `mass_invariant`, `energy_pos_of_act`, `future_cone_invariant`, `orbit_iff_massSq_eq`, `hermOfMom_eq_zero_iff` ([`ChapterWignerLittleGroupOrbits.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroupOrbits.lean)), and `minkSq_eq_of_sameOrbit` ([`ChapterWignerOrbitClassification.lean`](BookProof/WignerOrbit/ChapterWignerOrbitClassification.lean)) — any nonzero lightlike ($P^2 = 0$) or spacelike ($P^2 < 0$) 4-vector preserves `minkSq` under $SL(2,\mathbb C)$ and can never have $\vec{P}' = \vec{0}$ in any inertial frame, while $M = 0$ with $\vec{P}' = \vec{0}$ forces $P^\mu = (0, \vec{0})$ (the Poincaré-invariant vacuum). In the center-of-mass frame $P_{\mathrm{CM}}^\mu = (M, \vec{0})$, spacetime translations act via proper time $\tau(\gamma\vec{v}, x) = \gamma x_0 - \gamma\vec{v}\cdot\vec{x}$ and the exact Euclidean stabilizer is $E_{\mathrm{CM}} = \mathbb R_\tau \times (\mathbb R^3 \rtimes O(3)) \times \mathbb Z_2^\Theta$. Multi-photon (non-collinear) and photon+matter systems satisfy $P^2 > 0$ and belong to this sector; only strictly lightlike total-system states ($P^2 = 0$, e.g. an isolated single photon) lie outside it. Both energy conventions sit cleanly inside the timelike $+$ vacuum ($P^\mu = 0$) cone:
   - *Unshifted (`U4`):* $\Omega_{\mathrm{out}}$ sits at $P^\mu = 0$, while every populated 1-Universe state of $\phi^4$ (`momCont_closure_floor`), QYM (`suNMomCont_gauge_invariant_mass_gap`), and bosonic SM (`smMomCont_bosonic_closure_floor`) satisfies $M = H_{\mathrm{CM}} \ge \mu > 0$, hence $P^2 \ge \mu^2 > 0$ strictly.
   - *Ground-subtracted ($K_{\mathrm{phys}} = H_{\mathrm{CM}} - E_0 \ge 0$):* $E_0$ cancels identically in stationary Euclidean moments $\langle \omega_1, A_1 e^{-(\tau_1-\tau_2)(H_{\mathrm{CM}}-E_0)} A_2 \omega_1 \rangle$, placing $\omega_1$ at $P^\mu = 0$ and every excited state of pure $SU(N)$ QYM ([`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean)) and gapped SM bosonic sectors (`sm_sector_mass_gap_dichotomy`) strictly inside $P^2 \ge M_{\mathrm{phys}}^2 > 0$.
   - *OS GNS quotient reconciliation ([`book.tex`](book.tex) L4372–4375):* Although microscopic $L^2(\mathbb R^3_k)$ has no nonzero $P_{\mathrm{tot}} = 0$ vector (`no_translation_invariant_nonzero_vector`), restricting the reflection-positive state to the translation-invariant algebra $\mathcal A_0$ ([`ChapterRestFrameRestriction.lean`](BookProof/OSReconstruction/ChapterRestFrameRestriction.lean): `restFrameFunctional_reflectionPositive`) and taking the OS GNS quotient $\mathcal H_{\mathrm{OS}} = \overline{\mathcal A_0^+ / \mathcal N}$ ([`PhysicalSpace.lean`](BookProof/OSReconstruction/PhysicalSpace.lean), [`HilbertSpace.lean`](BookProof/OSReconstruction/HilbertSpace.lean)) yields a genuine normalizable, $\Theta$-invariant, stationary, $\vec{P}_{\mathrm{tot}} = \vec{0}$ cyclic vector $[\mathbf{1}] \in \mathcal H_{\mathrm{OS}}$ on which Wigner–Mackey induction acts directly.
   - *Wigner–Mackey OS-to-Poincaré lift (proved inputs in `./`):* Using [`ChapterWignerLittleGroup.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroup.lean) (`restMom`, `mass_invariant`, `littleGroup_rest`, `exists_boost_massive`, `littleGroup_massive_conj_SU2`), [`ChapterWignerLittleGroupOrbits.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroupOrbits.lean) (`future_cone_invariant`, `orbit_iff_massSq_eq`), [`ChapterA4c.lean`](BookProof/Textbook/ChapterA4c.lean) (`fixesTimeAxis_iff_unitary`, `massive_little_group`, `upsilon_little_group_lorentz`), and [`ChapterMackeyImprimitivity.lean`](BookProof/InducedSystems/ChapterMackeyImprimitivity.lean) / [`ChapterMackeyInducedSystem.lean`](BookProof/InducedSystems/ChapterMackeyInducedSystem.lean) (`mackey_imprimitivity`, `mackey_correspondence`), any OS-reconstructed CM Hilbert space $(\mathcal H_{\mathrm{OS}}, H_{\mathrm{CM}} > 0, U_{SU(2)/SO(3)})$ lifts uniquely to a unitary Poincaré representation on $\mathcal H_{P^2 > 0}$ obeying the forward-cone spectral condition $P^0 = \sqrt{H_{\mathrm{CM}}^2 + |\vec{P}|^2} > |\vec{P}|$ without requiring field-theoretic $O(4)$. Local field-operator $O(4)$ covariance and 4D spacelike microcausality remain separate obligations under `WR5`.

### B. Proof gates (`EF1`–`EF5`)

| Gate | Target theorem | Required proof input and exact boundary |
|---|---|---|
| **`EF1` — Inner Mehler core and second quantization** | For each continuous model, prove $h=h_0+V$ is self-adjoint and bounded below on its form domain, $H=d\Gamma(h)$ has the Friedrichs/closure realization, and $e^{-\tau H}\restriction_{\mathcal F^{(N)}}=(e^{-\tau h})^{\otimes N}$ for all $\tau\ge0$ and each finite particle sector, with $[H,U(a)]=0$ and $[H,P_{\mathrm{tot}}]=0$ on a common core. | Anchors: [`ChapterOuterSemigroupFactorization.lean`](BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean), [`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean), [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean), [`ChapterYangMillsMehlerBridge.lean`](BookProof/Qym/ChapterYangMillsMehlerBridge.lean). Already proved in `./` (see C): the $N$-sector flow group law and tensor-power identification at the core level (`sector_flow_is_tensor_power`, `fockOrbit_add`, `fockOrbit_zero_sector`), the bosonic Friedrichs realization and matching Stone unitary flows (`hbosonic_dGamma_friedrichs_eq_closure`, `gammaBosonic_stoneU_eq_friedrichs_stoneU`), and the free continuous-momentum translation commutation (`momContTranslationU_comm_innerStoneFlow`, `outerTranslationU_comm_outerStoneFlow`, `outerTranslationU_comm_outerPvm`). Remaining: the Euclidean semigroup equality $e^{-\tau H}=\Gamma(e^{-\tau h})$ on finite outer sectors beyond the proved Stone-flow equality; for a general continuous inner model beyond scalar `momContModel p`, self-adjointness/boundedness below and interaction commutation are separate obligations. For the scalar model, the self-adjoint extension (`innerStoneFlow_isSelfAdjointExtension`), the lower bound (`innerPvm_Iio_contGap_eq_zero` with `momCont_closure_floor`), and translation commutation (`momContTranslationU_comm_innerStoneFlow` for arbitrary `p : Parameters`) are already proved. Boundary: state the domain and form-sum hypothesis; do not use a lattice $(a,L)$, finite momentum cutoff, or a `P=0` vector on $L^2$. |
| **`EF2` — Free 4D Mehler Gaussian Euclidean field** | Construct the free scalar Euclidean Gaussian field on $\mathcal S'(\mathbb R^4)$ (cylinder measures are enough at first) with covariance in time-momentum variables $\widehat C_0(\tau,k;\tau',k')=\delta(k-k')\frac{e^{-\omega(k)|\tau-\tau'|}}{2\omega(k)}$, where $\omega(k)=\sqrt{|k|^2+m^2}$. Prove cylinder consistency, continuity in Schwartz tests, temperedness, the four-dimensional covariance function $\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\frac{e^{ik\cdot x-\omega(k)|\tau|}}{2\omega(k)}=\int\frac{d^4p}{(2\pi)^4}\frac{e^{ip\cdot(\tau,x)}}{p_4^2+|\vec p|^2+m^2}$, $E(3)$ and time-reflection covariance, and exact $O(4)$ covariance and OS0–OS3 reflection positivity of the Gaussian hierarchy. | Already proved in `./` (see C): the 4D product Hermite basis (`euclideanHermiteBasis4D`) and the one-time `O(4)`-invariant Gaussian measure on $\mathbb R^4$ (`mehlerMeasure4D`, `mehler4D_O4_invariant`); finite-spatial-mode Mehler covariance, second moment and cylinder reflection positivity (`law_isProbability`, `second_moment`, `rp_covariance`, `kernelLaw_reflectionPositive`); infinite-volume time-lattice banded covariance and reflection positivity (`bandedCovZ_posDef`, `bandedCovZ_doubled_reflectionPositive`); limit passage of reflection positivity (`reflection_positivity_continuum`). Remaining: the continuous 4D field covariance in time-momentum variables, its cylinder measure on $\mathcal S'(\mathbb R^4)$, temperedness, the Fourier identity, and field-level $O(4)$ covariance. Note that `mehlerMeasure4D` is a measure on $\mathbb R^4$, not on field configurations, and the finite-mode checks use `MehlerMode M`, not $L^2(\mathbb R^3_k)$. This is pure Gaussian measure theory and Fourier analysis. The free field is the exact calibration of `book.tex`'s Mehler kernel in 3+1 variables; the finite-mode product kernel [ChapterMehlerKernelSemigroup.lean](BookProof/ReflectionPositivity/ChapterMehlerKernelSemigroup.lean) and [ChapterMehlerTransitionDensity.lean](BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean) are finite-dimensional checks, not a substitute for the continuous construction. Negative control: no `P=0` normalizable vector is claimed; the covariance is translation invariant in the sense of momentum conservation. |
| **`EF3` — Interacting rest-frame 4D Schwinger functions** | For $h=h_0+V$ with $V$ bounded below and either bounded or form-bounded with relative bound $<1$, prove that the Euclidean words define a well-defined hierarchy $S_n^\omega$ on ordered times and Schwartz spatial test functions; prove translation invariance and total-momentum conservation $\sum_j k_j=0$ in Fourier space; prove continuity in the time gaps and the operator transfer identity to $e^{-(\tau_1-\tau_n)(H-E_0)}$; prove the restriction $\omega_0=\omega|_{\mathcal A_0}$ is positive and preserves every OS form on $\mathcal A_0$; and prove that the finite-weight `DensityMix`/`translationMix` gives the same rest-frame constrained moments as the representative translation-invariant state. | Anchors: [`EuclideanMomentHierarchy.lean`](BookProof/OSReconstruction/EuclideanMomentHierarchy.lean) for ordered words, [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean) for translation mixtures and the no-invariant-vector obstruction, [`ChapterStrangWeightedSliceRP.lean`](BookProof/OSReconstruction/ChapterStrangWeightedSliceRP.lean) for the finite-slice positivity input. Already proved in `./` (see C): bounded-generator ordered words and OS positivity (`euclidWord`, `euclidMoment`, `familyPair_cauchy_schwarz`, `reflectedForm_re_nonneg`); bounded-generator complex-time analyticity and real-gap continuity in every gap for both ordered words and moments (`analyticAt_euclidMomentC_cons`, `continuous_euclidWordC_cons`, `continuous_euclidMomentC_cons`, `continuous_euclidMoment_cons`, `analyticAt_euclidWordC_append_cons`, `continuous_euclidWordC_append_cons`, `continuous_euclidWord_cons`, `continuous_euclidWord_append_cons`, `analyticAt_euclidMomentC_append_cons`, `continuous_euclidMomentC_append_cons`, `continuous_euclidMoment_append_cons`); finite-slice Strang reflection positivity (`fkWeighted_reflectionPositive`, `strangWeight_reflection_factor`); preservation of translation-invariant states by the Heisenberg/mixture construction and the no-$P=0$-vector obstruction (`heisenberg_preserves_translation_invariant`, `outerTranslationMix_exp_eq_of_comm`, `no_translation_invariant_nonzero_vector`); convergence of weighted path-measure cylinder integrals for continuous potentials (`weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded`) and exact constant-potential limits (`weightedPositivePathMeasure_const_normalized_tendsto`); the multi-time finite-weight translation-mixture equality for bounded inner and outer translation-invariant observables and their ordered Heisenberg products (`innerHeisenberg`, `outerHeisenberg`, `innerHeisenbergProduct`, `outerHeisenbergProduct`, `innerHeisenberg_comm`, `outerHeisenberg_comm`, `translationMix_innerHeisenbergProduct_eq`, `outerTranslationMix_outerHeisenbergProduct_eq`); the abstract rest-frame restriction theorem (`SpatialTranslation`, `IsSpatialInvariant`, `restFrameAlgebra`, `restFrameFunctional`, `restFrameFunctional_positive`, `restFrameFunctional_reflectionPositive`, `restFrameFunctional_theta`, `restFrameFunctional_osForm_symm`) — for any spatial-translation action commuting with time reflection, the restriction of a positive reflection-positive state to the invariant algebra keeps positivity, time-reflection invariance, reflection positivity, and OS-form symmetry. Remaining: the hierarchy $S_n^\omega$ for the unbounded inner $h$, continuity in the time gaps for the unbounded inner $h$ (proved for the bounded generator in every gap by `continuous_euclidMoment_append_cons`), Fourier-space total-momentum conservation $\sum_j k_j=0$ for the unbounded inner $h$ and concrete translation group (the bounded-generator symmetry-phase selection is proved by `euclidMoment_eq_zero_of_phase_ne_one`, where a nonzero moment forces the product of insertion phases to be `1`), and construction of the spatial-translation action `S` for the concrete 4D rest-frame model (the restriction theorem itself is proved for any such `S`). The multi-time mixture equality is proved for bounded observables, not yet for unbounded field products. The interacting statement must be proved for the inner operator $h$; a finite-$N$ path-measure formula is an auxiliary representation, not the proof object. Boundary: the construction does not assert a 4D continuum limit and does not assume normalizable $P=0$ states. |
| **`EF4` — Osterwalder–Schrader package for the rest-frame theory** | From the `EF3` hierarchy, prove OS0 (analyticity/tempered growth in Schwartz tests and strip analyticity in time for KMS or stationary states), OS1 (exact $\mathbb R_\tau\times\mathbb R^3\rtimes O(3)\times\mathbb Z_2^\Theta$ covariance; full $O(4)$ only when separately proved), OS2 (reflection positivity on the positive-time algebra and the `Fields.Slabs` Gram bound), OS3 (equal-time Bose/graded symmetry and ordered-word adjoint reversal in the rest frame; local 4D spacelike microcausality kept separate under `WR5`), and reconstruct the Hilbert space $\mathcal H_{\mathrm{OS}}$, transfer semigroup $T_\tau$, cyclic vector, and the action of $P_{\mathrm{tot}}$ on the rest-frame sector, lifting via Wigner–Mackey induction to unitary Poincaré covariance and $P^0 > |\vec{P}|$ on $\mathcal H_{P^2 > 0}$. OS4 clustering/mass gap is conditional on a positive excitation gap $\lambda_1(h)-\lambda_0(h)>0$ and a simple ground state, as in `WR7`; keep it separate from the rest of OS. | Already proved in `./` (see C): OS form Cauchy–Schwarz and Hilbert-space reconstruction from an abstract reflection-positive functional (`osForm_cauchy_schwarz`, `Hphys`); reflection positivity of the lattice free/Wilson models and the passage to transfer-index observables (`latticeGFF_reflectionPositive`, `wilson_reflectionPositive`, `isReflectionPositive_of_fkKernelMeasure`); conditional clustering/gap equivalences and the $O(4)$ time-space swap (`spatial_decay_of_temporal`, `osNorm_evol_sq_le_of_clustering`, `genForm_gap_of_clustering`); complex-time analyticity and real continuity of the bounded-generator ordered words and moments in every gap (`analyticAt_euclidEvolC`, `analyticAt_euclidWordC_cons`, `analyticAt_euclidWordC_append_cons`, `continuous_euclidWordC_append_cons`, `continuous_euclidWord_cons`, `continuous_euclidWord_append_cons`, `analyticAt_euclidMomentC_cons`, `analyticAt_euclidMomentC_append_cons`, `continuous_euclidMomentC_append_cons`, `continuous_euclidMoment_append_cons`, `continuous_euclidEvol`, `euclidMomentC_toComplexWord`), the finite reflected Gram bound with arbitrary complex coefficients at the bounded-generator regulator (`weightedReflectedVector`, `reflectedGram`, `reflectedGram_eq_inner`, `reflectedGram_re_nonneg`, `reflectedGramPair`, `reflectedGramPair_eq_inner`, `reflectedGramPair_conj_swap`, `reflectedGramPair_cauchy_schwarz`), stationary time-translation covariance of bounded-generator moments in real and complex time (`exp_apply_eq_self_of_map_zero`, `euclidWordC_append`, `euclidEvol_apply_eq_self_of_map_zero`, `euclidEvolC_apply_eq_self_of_map_zero`, `euclidMoment_append_zero_eigenvector_eq`, `euclidMomentC_append_zero_eigenvector_eq`), adjoint-reversal/time-reflection symmetry of bounded-generator two-point moments (`conj_euclidMoment_eq_adjoint_reverse`, `conj_euclidMoment_selfAdjoint_eq_swap`, `conj_euclidMoment_selfAdjoint_pair`), and multi-point adjoint reversal (`adjointReverseParts`, `euclidWord_eq_mul_one`, `euclidWord_cons_eq`, `adjoint_euclidWord`, `conj_euclidMoment_eq_adjoint_reverse_word`). Remaining: OS0 analyticity/tempered growth, OS1 exact $E(3)\times\mathbb Z_2^\Theta\times\mathbb R_\tau$ covariance for the interacting rest-frame hierarchy (stationary time shifts are proved for the bounded generator by `euclidMoment_append_zero_eigenvector_eq`), OS2 the interacting Gram bound (proved for bounded-generator words by `reflectedGram_re_nonneg` and weighted Cauchy–Schwarz `reflectedGramPair_cauchy_schwarz`; open for the unbounded inner `h`) (the older `Fields.Slabs` name is not in this tree; the proved in-repo form bounds are `familyPair_cauchy_schwarz` and `reflectedForm_re_eq_normSq`), rest-frame OS3 equal-time symmetry and adjoint reversal (adjoint-reversal symmetry is proved for every bounded-generator ordered word by `conj_euclidMoment_eq_adjoint_reverse_word`), and OS4 clustering under a spectral gap (conditional exponential clustering is proved for bounded-generator two-point moments and ordered words under the semigroup gap bound `HasSemigroupGap` by `twoPoint_tendsto_product` and `euclidMoment_tendsto_split_gap`). The proof of OS2 must factor through self-adjointness of $e^{-\tau(H-E_0)}$ and reflection invariance of the state, not through a numerical positivity check. **Rest-frame / timelike-$P^2 > 0$ `OS3` (target of `EF4`):** equal-time Bose / Koszul-graded commutativity (`koszulSwapSign`) and multi-point adjoint-reversal symmetry (`conj_euclidMoment_eq_adjoint_reverse_word`), paired with Wigner–Mackey lifting of `EF4`'s $(\mathcal H_{\mathrm{OS}}, H_{\mathrm{CM}} > 0, U_{SO(3)})$ to unitary Poincaré covariance and causal energy-momentum support $P^\mu \in \overline{V_+}$ on $\mathcal H_{P^2 > 0}$. **Full local 4D `OS1` ($O(4)$) & `OS3` (spacelike microcausality $[\Phi(x),\Phi(y)] = 0$ for $(x-y)^2 < 0$):** explicitly separate local-field obligations (`WR5`), since standard OS reconstruction derives spacelike microcausality by combining full $O(4)$ with arbitrary-time permutation symmetry. |
| **`EF5` — 4D interacting continuum limit (open hard gate)** | State the exact limit theorem for the chosen 4D model: a sequence of continuous inner Hamiltonians $h_\rho$ with resolvent/heat-semigroup convergence, uniform Mehler/Gaussian domination and a uniform positive mass/partition lower bound, convergence of the rest-frame Schwinger hierarchy on a dense Schwartz test algebra, and hence an OS-positive 4D Euclidean theory on $\mathcal S'(\mathbb R^4)$ satisfying `EF4`. | This is the genuine 4D existence/renormalization problem. For scalar $\lambda\phi^4$ and 4D Yang–Mills it is not proved here and must not be assumed. The plan isolates the analytic inputs: uniform $L^p$/Gaussian domination, tightness/cylinder convergence, renormalization of local insertions, and preservation of the 3-momentum constraint in the limit. For chiral EW/SM continuum limits, `EF5` must also preserve the four exact chiral anomaly cancellations (`sm1Gen_anomaly_*`) and gauge-invariant Higgs/Yukawa structure under regularization and $L^2$ closure. Lattice spacing $(a,L)$ is not an object of this formalism; any external Wilson/Bałaban comparison stays under `CF4`. |

### C. Already proved in `./` (inputs, not substitutes)

Every declaration below is sorry-free and in the gated import cone. None of them closes a gate for a continuous interacting 4D model by itself; they are the proved inputs that the remaining gate steps must use.

| Gate | Proved in `./` | Does not prove |
|---|---|---|
| `EF1` | `BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean`: `dmap_add`, `tpow_add`, `fockOrbit_add`, `fockOrbit_zero_sector`, `sector_flow_is_tensor_power` — the one-particle flow group law and the tensor-power sector flow. `BookProof/ChapterSecondQuantizationFriedrichs.lean`: `hbosonic_dGamma_friedrichs_eq_closure`, `gammaBosonic_stoneU_eq_friedrichs_stoneU`, `outerFriedrichsUSA`, `hbosonicFriedrichsUSA` — the bosonic Friedrichs realization and its Stone flows. `BookProof/Phi4/ChapterScalarMomentumConstraint.lean`: `momContTranslationU_comm_innerStoneFlow`, `outerTranslationU_comm_outerStoneFlow`, `outerTranslationU_comm_outerPvm`, `no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`, `DensityMix`, `translationMix`, `outerTranslationMix`, `translationMix_exp_eq_of_comm`, `outerTranslationMix_exp_eq_of_comm`, `heisenberg_preserves_translation_invariant`, `outer_heisenberg_preserves_translation_invariant`, `translationMix_return_amplitude_eq`, `outerTranslationMix_return_amplitude_eq`. `BookProof/Phi4/ChapterScalarMomentum.lean`: `momContModel`, `unitMomCont_return_probability`, `unitMomCont_rankOne_error`. `BookProof/Qym/ChapterYangMillsMehlerBridge.lean`: `HasOneParticleFormGap`, `hasOneParticleFormGap_iff`, `abelian_no_one_particle_form_gap`, `no_absolute_gap_of_kernel_vector`, `qymCore`, `gaussRootN_mem_qymCore`, `ym_quadForm_le_norm_mul_graphNorm`. `BookProof/Sm/ChapterSmMomCont.lean`: `smMomCont_inner_esa`, `smMomCont_bosonic_closure_floor`, `smMomCont_outerStoneFlow_eq_gammaBosonic`. `BookProof/Sm/ChapterSmMomContFullEsa.lean`: `sm96_momCont_h_esa`, `sm96_momCont_dGamma_esa`. `BookProof/Sm/ChapterSmGradedFockEsa.lean`: `smPhysical96_freeDirac_unbounded_below`, `dGammaGraded_esa`, `koszulSwapSign`, `smPhysical96_gradedOuter_esa`, `smPhysical96_gradedOuter_stone_flow`. `BookProof/Sm/ChapterSmExistenceUniqueness.lean`: `smMomContTranslationU_comm_innerStoneFlow`, `smMomContOuterTranslationU_comm_outerStoneFlow`, `smTranslationMix_return_amplitude_eq`, `smMomCont_no_translation_invariant_nonzero_vector`, `sm163_not_hamControlsChargeOnCore`. | The form sum $h=h_0+V$ for a nonconstant $V$ on the continuous inner space; the unbounded equality $e^{-\tau H}=\Gamma(e^{-\tau h})$ beyond the core flow; interaction commutation $[h,U(a)]=0$. The momentum-constraint theorems hold for `momContModel p` and `smMomContModel` (`L2d 43`), so scalar and bosonic-SM translation commutation are already proved; they do not cover arbitrary species. The Euclidean semigroup factorization and its finite-sector tensor-power equality remain open, and `smPhysical96_freeDirac_unbounded_below` proves raw $e^{-\tau h}$ applies to lower-bounded bosonic sectors first, not unprojected first-order chiral Dirac. |
| `EF2` | `BookProof/EuclideanFock4D/CoreBasis.lean`: `euclideanHermiteBasis4D`, `euclideanHermiteBasis4D_orthonormal`, `euclideanHermiteBasis4D_total`, `euclideanHermiteNet4D`. `BookProof/EuclideanFock4D/MehlerMeasure.lean`: `mehlerMeasure4D`, `mehler4D_O4_invariant`, `sphereUniform4D`, `sphereUniform4D_O4_invariant` — a 4-fold product Gaussian on $\mathbb R^4$. `BookProof/OSReconstruction/GaussianMehlerControl.lean`: `variance`, `law_isProbability`, `second_moment`, `rp_covariance`, `bad_rp_fails` — finite-spatial-mode Mehler law and its reflection positivity. `BookProof/OSReconstruction/GaussianMehlerCylinderRP.lean`: `kernelLaw_reflectionPositive`, `sliceVariance_eq`. `BookProof/OSReconstruction/EuclideanMehlerCalibration.lean`: `sliceDiagonal`, `sliceCross`, `sliceDiagonal_eq_shiftVariance_add_noiseVariance`, `free_regulator_reproduces_slice_covariance`, `free_regulator_twoPoint_reflected_re_nonneg`. `BookProof/OSReconstruction/HalfSpaceInfiniteBandedCovariance.lean`: `bandedCovZ_posDef`, `bandedCovZ_translate`, `bandedCovZ_doubled_reflectionPositive` — the infinite-volume time-lattice banded covariance. `BookProof/ReflectionPositivity/Proof.lean`: `reflection_positivity_continuum`, `psiSeq_component_tendsto`. `BookProof/ReflectionPositivity/Involution.lean`: `timeReflection`, `timeReflection_measure_invariant`, `fieldReflection`. | The continuous 4D Gaussian field covariance $\widehat C_0(\tau,k;\tau',k')=\delta(k-k')\frac{e^{-\omega(k)|\tau-\tau'|}}{2\omega(k)}$; the cylinder measure on $\mathcal S'(\mathbb R^4)$, its temperedness and the Fourier identity; $O(4)$ covariance of the field law. The finite-mode covariance lives on `MehlerMode M`, not on $L^2(\mathbb R^3_k)$; `mehlerMeasure4D` is a single-time measure on $\mathbb R^4$, not a field measure. |
| `EF3` | `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `euclidWord`, `euclidMoment`, `euclidWord_append`, `euclidMoment_one_nil`, `twoPoint`, `reflectedForm_re_nonneg`, `familyForm_re_nonneg`, `familyForm_eq_normSq`, `familyPair_cauchy_schwarz`, `familyForm_eq_zero_iff`, `familyPair_eq_zero_of_null` — the bounded-generator ordered-word hierarchy and its OS form; `euclidEvolC`, `analyticAt_euclidEvolC`, `analyticAt_euclidWordC_cons`, `continuous_euclidWordC_cons`, `analyticAt_euclidWordC_append_cons`, `continuous_euclidWordC_append_cons`, `continuous_euclidWord_cons`, `continuous_euclidWord_append_cons`, `analyticAt_euclidMomentC_cons`, `continuous_euclidMomentC_cons`, `continuous_euclidMoment_cons`, `analyticAt_euclidMomentC_append_cons`, `continuous_euclidMomentC_append_cons`, `continuous_euclidMoment_append_cons` — complex-time analyticity and real-gap continuity of the bounded-generator words and moments in every gap; `weightedReflectedVector`, `reflectedGram`, `reflectedGram_eq_inner`, `reflectedGram_re_eq_normSq`, `reflectedGram_re_nonneg`, `reflectedGramPair`, `reflectedGramPair_eq_inner`, `reflectedGramPair_conj_swap`, `reflectedGramPair_cauchy_schwarz` — the finite reflected Gram bound with arbitrary complex coefficients and weighted Cauchy–Schwarz; `euclidWordC_append`, `exp_apply_eq_self_of_map_zero`, `euclidEvol_apply_eq_self_of_map_zero`, `euclidEvolC_apply_eq_self_of_map_zero`, `euclidMoment_append_zero_eigenvector_eq`, `euclidMomentC_append_zero_eigenvector_eq` — stationary time-translation covariance of bounded-generator moments in real and complex time; `conj_euclidMoment_eq_adjoint_reverse`, `conj_euclidMoment_selfAdjoint_eq_swap`, `conj_euclidMoment_selfAdjoint_pair` — adjoint-reversal and time-reflection symmetry of bounded-generator two-point moments; `adjointReverseParts`, `euclidWord_eq_mul_one`, `euclidWord_cons_eq`, `adjoint_euclidWord`, `conj_euclidMoment_eq_adjoint_reverse_word` — adjoint reversal of arbitrary bounded-generator ordered words. `BookProof/OSReconstruction/ChapterStrangWeightedSliceRP.lean`: `fkWeighted_reflectionPositive`, `strangWeight_reverse`, `strangWeight_even_split`, `strangWeight_reflection_factor`. `BookProof/OSReconstruction/ChapterWeightedPositivePathMeasure.lean`: `weightedPositivePathMeasure_integral_tendsto_of_continuousOn`, `weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded`, `continuumGridWeight_const`, `weightedPositivePathMeasure_const_normalized_tendsto`, `gridWeight_partition_pos` — weighted path-measure cylinder convergence for continuous potentials and exact constant-potential limits. `BookProof/OSReconstruction/ChapterStrangTransfer.lean`: `strangTransferStep`, `strangTransferStep_apply`, `measurable_strangTransferStep`, `strangTransferStep_bounded`, `strangWeight_succ`, `strangWeight_congr`, `pathMeasure_integral_last_split`, `pathMeasure_integral_strangWeight_endpoint`, `weightedPositivePathMeasure_integral_strangWeight_endpoint` — the finite-$N$ endpoint Strang transfer identity. `BookProof/OSReconstruction/ChapterStrangOperator.lean`, `ChapterTrotterProduct.lean`, `ChapterTrotterStrong.lean`, `ChapterDuhamelEstimate.lean`: `strang_product_tendsto`, `strang_product_expNeg_norm_le_third`, `trotter_product_tendsto`, `trotter_heat_tendsto`, `trotter_strong_of_contraction`, `trotter_expNeg_bounded_perturbation` — bounded-generator Trotter–Strang convergence. `BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean`: `partition_mass_of_action_event`, `normalized_insertion_error`, `normalized_insertion_limit`. `BookProof/Phi4/ChapterScalarMomentumConstraint.lean`: `translationMix_exp_eq_of_comm`, `outerTranslationMix_exp_eq_of_comm`, `heisenberg_preserves_translation_invariant`, `outer_heisenberg_preserves_translation_invariant`, `translationMix_return_amplitude_eq`, `outerTranslationMix_return_amplitude_eq`, `innerHeisenberg`, `outerHeisenberg`, `innerHeisenbergProduct`, `outerHeisenbergProduct`, `innerHeisenberg_comm`, `outerHeisenberg_comm`, `translationMix_innerHeisenbergProduct_eq`, `outerTranslationMix_outerHeisenbergProduct_eq` — translation mixtures, multi-time bounded rest-frame moment equality, and the no-$P=0$-vector obstruction. `BookProof/OSReconstruction/ChapterRestFrameRestriction.lean`: `SpatialTranslation`, `IsSpatialInvariant`, `isSpatialInvariant_add`, `isSpatialInvariant_mul`, `isSpatialInvariant_one`, `isSpatialInvariant_algebraMap`, `isSpatialInvariant_thetaObs`, `restFrameAlgebra`, `restFrameFunctional`, `restFrameFunctional_theta`, `restFrameFunctional_positive`, `restFrameFunctional_reflectionPositive`, `restFrameFunctional_osForm_symm` — the restriction of a positive reflection-positive state to the translation-invariant subalgebra keeps positivity and every OS form. | The Schwinger hierarchy $S_n^\omega$ for the unbounded inner $h=h_0+V$; continuity in time gaps for the unbounded inner $h$ (the bounded-generator lead-gap continuity is proved by `continuous_euclidMoment_cons`); Fourier-space total-momentum conservation $\sum_j k_j=0$ (the bounded-generator symmetry-phase selection `euclidMoment_eq_zero_of_phase_ne_one` proves that a nonzero ordered moment forces the product of insertion phases to be `1`); construction of the spatial-translation action `S` for a specific rest-frame model (the abstract restriction theorem is proved for any `S : SpatialTranslation`). The multi-time mixture equality is proved only for bounded observables, not for unbounded field products. The ordered-word results use a bounded generator; the path-measure convergence points are finite-time supporting inputs, not the 4D hierarchy. The `ChapterStrangTransfer` identity is the finite-$N$ endpoint statement, and its Trotter–Strang rate input uses bounded generators, not the unbounded interaction. *Gauge-BRST ladder added (positive-definite CAR ghosts, 4-stage algebraic level):* `BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean` (`ymLongAnnih_nonNormal`, `cohMultiMode_longMomSq_ge`, `su2_ymCohFpMat_singular_imag`, `YmLongDiagMixedDensity`), `BookProof/Sm/ChapterQcdWeylBrstDensity.lean` (`genBrstGhostCAR`, `qcdBrstOmega_nilpotent`, `qcdBrstHam_descends_unique`), `BookProof/Sm/ChapterEwWeylBrstDensity.lean` (`ewBosGaussDer_covPhi`, `ewBosGaussDer_phiNormSq`, `ewBrstOmega_nilpotent`, `ewBrstHam_descends_unique`), `BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean` (`sm1Gen_anomaly_grav_U1Y`, `sm1Gen_anomaly_U1Y_cubed`, `sm1Gen_anomaly_SU3_sq_U1Y`, `sm1Gen_anomaly_SU2_sq_U1Y`, `sm1GenBrstOmega_nilpotent`, `sm1GenBrstHam_descends_unique`). *Still open for gauge-BRST:* unbounded $L^2$ closure of $\Omega_{\mathrm{SM}}$ (no indefinite Krein-metric gap), semigroup descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$, outer graded-Fock lift, and 3-generation `Fin 3`/CKM/PMNS extension. |
| `EF4` | `BookProof/OSReconstruction/PhysicalSpace.lean`: `osForm`, `osForm_expand`, `osForm_cauchy_schwarz`, `Radical`, `osForm_well_defined`, `osNorm_triangle`. `BookProof/OSReconstruction/HilbertSpace.lean`: `OSState`, `physForm`, `physCore`, `physInnerProductSpace`, `Hphys`, `physEvol`, `physEvol_contractive`, `physEvolCompletion`, `norm_physEvolCompletion_le`. `BookProof/OSReconstruction/ReflectionKernel.lean`: `mk_thetaObs_eq_mk`. `BookProof/OSReconstruction/HalfSpaceState.lean`, `HalfSpaceHilbert.lean`: `HalfSpaceState`, `Hhalf`, `hsVacuum_norm`, `hsEvolCompletion_isSelfAdjoint`. `BookProof/ReflectionPositivity/LatticeFreeField.lean`: `latticeGFF_reflectionPositive`. `BookProof/ReflectionPositivity/WilsonLattice.lean`: `wilson_reflectionPositive`. `BookProof/ReflectionPositivity/HalfSpaceSplit.lean`: `isReflectionPositive_of_fkKernelMeasure`, `isReflectionPositive_of_wilsonKernelMeasure`. `BookProof/OSReconstruction/ChapterFiniteNOS.lean`: `weightedSlabMeasure`, `weightedSlabMeasure_eq_withDensity_strangWeight`, `finiteN_weighted_OS`, `finiteN_weighted_OS_of_bounded`, `finiteN_weighted_OS_bounded_combination`, `uniformSlabRho_sq_lt_one` — finite-$N$ weighted slab OS results. `BookProof/ReflectionPositivity/ChapterMehlerSliceReflectionPositivity.lean`: `fkOSForm_eq_kernel_square`. `BookProof/OSReconstruction/MomentumBasis.lean`: `reflection_positivity_momentum`, `covarianceForm_eq_dft`, `freePropagator_reflect_eq_transfer`, `freeOSForm_eq_momentum`, `free_reflection_positive`, `compressed_flow_tendsto`, `galerkin_compressed_flow_tendsto`. `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `euclidEvolC`, `euclidEvolC_ofReal`, `analyticAt_euclidEvolC`, `continuous_euclidEvolC`, `continuous_euclidEvol`, `euclidWordC`, `euclidMomentC`, `toComplexWord`, `euclidWordC_toComplexWord`, `euclidMomentC_toComplexWord`, `analyticAt_euclidWordC_const`, `analyticAt_euclidWordC_cons`, `analyticAt_euclidMomentC_cons` — complex-gap analyticity of the bounded-generator words and moments, and real-time continuity. `HasSemigroupGap`, `inner_orthogonal_projection_eq_zero`, `twoPoint_decompose_product`, `twoPoint_cluster_bound`, `twoPoint_tendsto_product`, `euclidWord_mul_left`, `euclidMoment_split_gap`, `euclidMoment_split_gap_bound`, `euclidMoment_tendsto_split_gap` — conditional OS4 temporal clustering at the bounded-generator regulator. `IsUnitaryOp`, `inner_fixed_left_of_unitary`, `wordPhase`, `euclidWord_intertwine`, `euclidMoment_intertwine`, `euclidMoment_eq_zero_of_phase_ne_one` — symmetry-phase intertwining and total-phase (momentum) selection for bounded-generator ordered words. `BookProof/OSReconstruction/Clustering.lean`: `eNorm_timePoint_eq_spacePoint`, `spatial_decay_of_temporal`, `connectedCorr_eq_schwinger_of_centred`, `osNorm_evol_sq_le_of_clustering`, `osNorm_evol_le_of_clustering`, `genForm_ge_of_contraction`, `genForm_gap_of_clustering`, `klCorr_nonneg`, `schwingerClustering_of_kl`, `laplace_le_of_massGap`. *Timelike-orbit Wigner–Mackey inputs:* `BookProof/WignerOrbit/ChapterWignerLittleGroup.lean` (`restMom`, `mass_invariant`, `littleGroup_rest`, `exists_boost_massive`, `littleGroup_massive_conj_SU2`), `BookProof/WignerOrbit/ChapterWignerLittleGroupOrbits.lean` (`energy_pos_of_act`, `future_cone_invariant`, `orbit_iff_massSq_eq`, `hermOfMom_eq_zero_iff`), `BookProof/WignerOrbit/ChapterWignerOrbitClassification.lean` (`minkSq`, `minkSq_eq_of_sameOrbit`), `BookProof/Textbook/ChapterA4c.lean` (`fixesTimeAxis_iff_unitary`, `massive_little_group`, `upsilon_little_group_lorentz`), `BookProof/InducedSystems/ChapterMackeyImprimitivity.lean` (`mackey_imprimitivity`), `BookProof/InducedSystems/ChapterMackeyInducedSystem.lean` (`mackey_correspondence`). | OS0 analyticity and tempered growth in Schwartz tests; OS1 exact $E(3)\times\mathbb Z_2^\Theta\times\mathbb R_\tau$ covariance for the interacting rest-frame hierarchy; the interacting OS2 Gram bound (there is no `Fields.Slabs` declaration in this tree; the proved in-repo bounds are `familyPair_cauchy_schwarz` and `reflectedForm_re_eq_normSq`); local 4D field `OS1` ($O(4)$) and `OS3` spacelike microcausality (`WR5`; note `Clustering.spatial_decay_of_temporal` assumes $O(4)$ time-space swap and belongs to the optional $O(4)$ extension `WR5`, not the pure $O(3)$ CM theorem); isolated lightlike $P^2 = 0$ states; OS4 without a spectral-gap hypothesis. The clustering and gap results are conditional on `SchwingerClustering` or a gap hypothesis. The finite-$N$ slab OS inequality is not the continuum `mu_T^V` theory. *Qualitative Tier-3 rest-frame excitation gaps added:* `BookProof/Qym/ChapterYangMillsK0MassGap.lean` (`suN_ymK0Inner_exists_excited_form_gap`, `suN_ymK0Inner_singlet_excited_mass_gap`, `suN_ymK0InnerPvm_excited_spectral_gap`, `su2_ymK0Inner_singlet_excited_mass_gap`, `su3_ymK0Inner_singlet_excited_mass_gap`) and `BookProof/Sm/ChapterSmExistenceUniqueness.lean` (`sm_sector_mass_gap_dichotomy`, `sm_qcd_k0_singlet_mass_gap`, `sm_weak_k0_singlet_mass_gap`, `sm_higgs_k0_excitation_gap`, `smMomCont_photon_ir_no_gap`). Qualitative OS4 spectral gaps are therefore proved for pure $SU(N)$ QYM and for the confining/massive SM bosonic sectors, while the unbroken $U(1)_{\mathrm{em}}$ photon is provably gapless (making SM `OS4` clustering sectorwise); quantitative infinite-space SIRK lower bounds (`SM7`) and Tier-4 4D continuum gaps remain open. |
| `EF5` | Nothing in this tree proves a 4D interacting continuum limit. `BookProof/ReflectionPositivity/Proof.lean` proves only the passage of reflection positivity along an already-convergent sequence (`reflection_positivity_continuum`), and `BookProof/BalabanRG/Convergence.lean` proves `balaban_rg_convergence` from a geometric increment bound, which is an input. | The uniform domination, renormalization, tightness and rest-frame limit theorem for a 4D interacting model. |

Additional open notes that must stay visible in the plan:

* `BookProof/OSReconstruction/ChapterWeightedPositivePathMeasure.lean` proves convergence of weighted cylinder integrals for a continuous potential $V$ under the almost-sure path continuity hypothesis (`weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded`). A general potential still needs that continuity hypothesis supplied (or an alternative proof). Constant $V$ is unconditional (`weightedPositivePathMeasure_const_normalized_tendsto`).
* `BookProof/ChapterSecondQuantizationFriedrichs.lean`, `ChapterWeightedPositivePathMeasure.lean`, `ChapterStrangTransfer.lean`, and `ChapterFiniteNOS.lean` build without `sorry`. The path-measure and solver modules are supporting inputs only.
* `evidence/axiom-ledger.tsv` has not been regenerated for the current working tree; do not cite it as the gate for these new declarations.

### D. Definition of done and reporting rule

`H3` is closed only by the theorem package `EF1`–`EF4` for a named model and state, with `EF5` either proved for that model or explicitly recorded as the remaining open existence gate. A proof status is reported by which of `EF1`–`EF5` is proved and which hypotheses remain. Do not report slice counts, numerical accuracy, solver budgets, or formal-only checks as progress on the 4D Euclidean theorem. The target has no spatial lattice $(a,L)$ in any primary definition. In the null-3-momentum-in-some-referential / timelike-$P^2 > 0$ sector (plus the $P^\mu = 0$ vacuum), closing `EF1`–`EF4` together with `M2b` (Wigner–Mackey induction) satisfies the Osterwalder–Schrader reconstruction package (`OS0`, timelike-sector `OS1` $\to$ unitary Poincaré $+$ $P^0 > |\vec{P}|$, full `OS2`, rest-frame `OS3`, and gapped-sector `OS4`), while local 4D field $O(4)$ / spacelike microcausality (`WR5`) and `EF5` remain explicit separate gates.

### E. Executed step · 2026-12-30

* **EF4 (OS0 analyticity, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `euclidEvolC`, `euclidEvolC_ofReal`, `analyticAt_euclidEvolC`, `continuous_euclidEvolC`, `continuous_euclidEvol`, `euclidWordC`, `euclidMomentC`, `toComplexWord`, `euclidWordC_toComplexWord`, `euclidMomentC_toComplexWord`, `analyticAt_euclidWordC_const`, `analyticAt_euclidWordC_cons`, and `analyticAt_euclidMomentC_cons`. Result: every bounded-generator ordered moment is analytic in its lead complex past/future time gap, and real-time evolution is continuous. The declarations are sorry-free and their axiom closure is `[propext, Classical.choice, Quot.sound]`. They are audited in `Work/EuclideanMomentAudit.lean` and checked in `Book/EuclideanMomentHierarchy.lean`.
* **EF4 (OS2 weighted Gram Cauchy–Schwarz, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `reflectedGramPair`, `reflectedGramPair_eq_inner`, `reflectedGramPair_conj_swap`, and `reflectedGramPair_cauchy_schwarz`. Result: the weighted Gram pairing of two finite insertion families is the inner product of their weighted reflected vectors, is conjugate-symmetric, and satisfies the weighted Cauchy–Schwarz bound. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS2 finite Gram bound, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `weightedReflectedVector`, `reflectedGram`, `reflectedGram_eq_inner`, `reflectedGram_re_eq_normSq`, and `reflectedGram_re_nonneg`. Result: for any finite family of bounded-generator words and arbitrary complex coefficients, the reflected Gram form is the squared norm of the weighted reflected vector and has nonnegative real part. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4/EF3 (every-gap word analyticity and continuity, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `analyticAt_euclidWordC_append_cons`, `continuous_euclidWordC_append_cons`, `continuous_euclidWord_cons`, and `continuous_euclidWord_append_cons`. Result: a bounded-generator ordered word is analytic and continuous in any chosen complex or real time gap, not only the lead gap. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS0 every-gap analyticity and EF3 every-gap continuity, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `analyticAt_euclidMomentC_append_cons`, `continuous_euclidMomentC_append_cons`, and `continuous_euclidMoment_append_cons`. Result: a bounded-generator moment is analytic in every chosen complex time gap and continuous in every chosen real time gap, not only the lead gap. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS1 complex-time stationary shift, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `euclidWordC_append`, `exp_apply_eq_self_of_map_zero`, `euclidEvolC_apply_eq_self_of_map_zero`, and `euclidMomentC_append_zero_eigenvector_eq`, and refactored the real stationary proof through `exp_apply_eq_self_of_map_zero`. Result: a stationary reference vector is fixed by complex-time Euclidean evolution, so appending a complex time shift leaves every complex-gap moment unchanged. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS1 stationary time-translation covariance, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `euclidEvol_apply_eq_self_of_map_zero` and `euclidMoment_append_zero_eigenvector_eq`. Result: a stationary reference vector (`K Ω = 0`) is fixed by every Euclidean evolution `e^{-sK}`, so appending an overall time shift leaves every bounded-generator moment unchanged. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS3 two-point reflection symmetry, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `conj_euclidMoment_eq_adjoint_reverse`, `conj_euclidMoment_selfAdjoint_eq_swap`, and `conj_euclidMoment_selfAdjoint_pair`. Result: complex conjugation reverses a bounded-generator two-point moment and replaces both insertions by their adjoints; for self-adjoint insertions it swaps them, and a self-adjoint pair moment is real. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS3 multi-point adjoint reversal, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `adjointReverseParts`, `euclidWord_eq_mul_one`, `euclidWord_cons_eq`, `adjoint_euclidWord`, and `conj_euclidMoment_eq_adjoint_reverse_word`. Result: complex conjugation of any bounded-generator ordered moment equals the moment of the adjoint-reversed word. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF3 (rest-frame restriction).** Added `BookProof/OSReconstruction/ChapterRestFrameRestriction.lean` with `SpatialTranslation`, `restFrameAlgebra`, `restFrameFunctional`, and theorems that the restriction keeps positivity (`restFrameFunctional_positive`), time-reflection invariance (`restFrameFunctional_theta`), reflection positivity (`restFrameFunctional_reflectionPositive`), and OS-form symmetry (`restFrameFunctional_osForm_symm`). The module is sorry-free and audited in `Work/RestFrameRestrictionAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF3 (bounded-generator time-gap continuity).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `continuous_euclidWordC_cons`, `continuous_euclidMomentC_cons`, and `continuous_euclidMoment_cons`. Result: bounded-generator words and moments are continuous in their leading complex gap, and real-gap moments are continuous in their lead time gap. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF3 (multi-time translation-mixture equality).** Added to `BookProof/Phi4/ChapterScalarMomentumConstraint.lean`: `innerHeisenberg`, `outerHeisenberg`, `innerHeisenbergProduct`, `outerHeisenbergProduct`, `innerHeisenberg_comm`, `outerHeisenberg_comm`, `translationMix_innerHeisenbergProduct_eq`, and `outerTranslationMix_outerHeisenbergProduct_eq`. Result: for any finite ordered product of Heisenberg-evolved bounded translation-invariant observables, the finite-weight translation mixture gives exactly the representative expectation. The module is sorry-free and the audit `Work/ScalarMomentumConstraintAudit.lean` shows closure `[propext, Classical.choice, Quot.sound]`.
* **EF4 (OS4 conditional temporal clustering, bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `HasSemigroupGap`, `inner_orthogonal_projection_eq_zero`, `twoPoint_decompose_product`, `twoPoint_cluster_bound`, `twoPoint_tendsto_product`, `euclidWord_mul_left`, `euclidMoment_split_gap`, `euclidMoment_split_gap_bound`, and `euclidMoment_tendsto_split_gap`. Result: if `K` is a bounded generator with `K Ω = 0`, `‖Ω‖ = 1`, and the Euclidean evolution contracts the orthogonal complement of `Ω` at rate `δ > 0` (the hypothesis `HasSemigroupGap K Ω δ`), then every bounded-generator two-point moment tends to the product of its one-point moments. Every ordered word split at a gap `h` has the same clustering, and its error is bounded by the orthogonal block remainder contracted by the semigroup gap. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **EF3/OS1 symmetry-phase selection and momentum constraint (bounded-generator regulator).** Added to `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`: `IsUnitaryOp`, `inner_fixed_left_of_unitary`, `wordPhase`, `euclidWord_intertwine`, `euclidMoment_intertwine`, and `euclidMoment_eq_zero_of_phase_ne_one`. Result: a unitary symmetry that fixes the reference vector, commutes with the Euclidean semigroup, and multiplies each insertion by a fixed phase `φ` multiplies the word operator by the product of the phases, and multiplies every ordered moment by the corresponding phase product. If the total phase product is not `1`, the ordered moment is zero. For translation characters `e^{i k_j a}` this is the bounded-generator form of total momentum conservation `Σ k_j = 0`. The declarations are sorry-free and audit in `Work/EuclideanMomentAudit.lean` with closure `[propext, Classical.choice, Quot.sound]`.
* **Boundary.** The analyticity step closes only the bounded-generator OS0 input. The restriction step is abstract: no specific spatial-translation action `S` is constructed for the 4D rest-frame model. The multi-time mixture equality covers bounded observables only. Time-gap continuity in every gap, the finite reflected Gram bound, stationary time-translation covariance in real and complex time, multi-point adjoint-reversal symmetry, conditional OS4 temporal clustering, and symmetry-phase selection are proved for the bounded-generator regulator only. The OS4 step assumes the semigroup gap bound `HasSemigroupGap`; it does not prove that an interacting model has such a gap. A concrete two-site bounded-generator model now gives a nontrivial order-two translation action and proves the gap hypothesis with rate `2` (`finiteTransK_gap`), so the phase-selection and clustering hypotheses are non-vacuous at the finite-mode regulator. Temperedness in Schwartz tests, strip analyticity for the unbounded inner `h`, total-momentum conservation for the unbounded inner `h` and concrete translation group, and the `EF3`/`EF4` hierarchy for `S_n^\omega` remain open.

### F. Lessons from QCD, Electroweak (+ Higgs), and Standard Model & Next Executable Milestones (2026-12-30)

1. **Direct-Fourier `[W_r, U_r] = 0` scales to all 49 SM bosonic squares** ([`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean)): gluon $B^G$, weak $B^W$, hypercharge $B^B$, and all 12 realified Higgs covariant derivatives $D_i\varphi_a$ eliminate cubic derivative cross-terms and bosonic momentum convolutions across QCD, EW, and full SM alike. This supersedes the refuted jet-core `HamControlsChargeOnCore` route (`not_hamControlsChargeOnCore`, `sm163_not_hamControlsChargeOnCore`).
2. **Parallel $(\vec{k}, A_\parallel^a)$ obstruction and the 4-stage positive-definite CAR-ghost Weyl+Coulomb BRST ladder** (QYM 78/78 → QCD 22/22 → EW+Higgs 31/31 → 1-Gen SM 30/30, audited in `Work/YangMillsLongitudinalBrstDensityAudit.lean`, `Work/QcdWeylBrstDensityAudit.lean`, `Work/EwWeylBrstDensityAudit.lean`, `Work/Sm1GenWeylBrstDensityAudit.lean`): longitudinal coherent states fail via $\sum_a \langle(\pi_\parallel^a)^2\rangle \ge N_c/2$ ($\ge 4$ for QYM/QCD, $\ge 2$ for EW, $\ge 6$ for SM) and spurious imaginary Gribov zeros (`ymLongAnnih_nonNormal`, `cohMultiMode_longMomSq_ge`, `su2_ymCohFpMat_singular_imag`). Physical rest-frame gauge states must be simultaneously $(\vec{k}, A_\parallel^a)$-diagonal (`DensityMix` / `YmLongDiagMixedDensity`), keeping $H_\perp$ (transverse gauge + Higgs + fermions) arbitrary. Positive-definite CAR ghosts (`genBrstGhostCAR`) eliminate any indefinite Krein-metric gap, leaving unbounded $L^2$ closure of $\Omega$, semigroup descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$, and outer graded-Fock lift as the sole open gauge-BRST target.
3. **Chiral fermions, `smPhysical96_freeDirac_unbounded_below`, and Koszul-signed graded outer Fock space** ([`ChapterSmGradedFockEsa.lean`](BookProof/Sm/ChapterSmGradedFockEsa.lean)): raw $e^{-\tau h}$ applies unconditionally to lower-bounded bosonic sectors ($h_B^{\mathrm{cont}} \ge \mu_{\mathrm{SM}} > 0$), whereas first-order chiral Dirac $\sum_j k_j \otimes \alpha^j$ is unbounded below along negative helicity. Full chiral-matter Euclidean reconstruction therefore requires Dirac-sea polarization / Grassmann OS reflection (respecting [`book.tex`](book.tex) L5303–5307's real Majorana obstruction), and the outer lift is $\Gamma_s(H_{\mathrm{even}}) \otimes \Gamma_a(H_{\mathrm{odd}})$ (`dGammaGraded_esa`, `koszulSwapSign`, `smPhysical96_gradedOuter_esa`, `smPhysical96_gradedOuter_stone_flow`).
4. **4-component Higgs doublet, 4 Hermitian Yukawas (`yu, yd, yν, ye`), and 4-way exact chiral anomaly cancellation** ([`ChapterEwWeylBrstDensity.lean`](BookProof/Sm/ChapterEwWeylBrstDensity.lean), [`ChapterSm1GenWeylBrstDensity.lean`](BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean)): `ewBosGaussDer_covPhi`, `ewBosGaussDer_phiNormSq`, and $(\lambda/4)(\lvert\varphi\rvert^2 - v^2)^2$ link EW/SM covariance to `CF3`/`H5`–`H6` (Elitzur-safe radial Higgs excitation gap `sm_higgs_k0_excitation_gap` vs. open dynamical EWSB), while `sm1Gen_anomaly_grav_U1Y`, `sm1Gen_anomaly_U1Y_cubed`, `sm1Gen_anomaly_SU3_sq_U1Y`, and `sm1Gen_anomaly_SU2_sq_U1Y` give exact algebraic anomaly cancellation that `EF5` must preserve under regularization and $L^2$ closure.
5. **Qualitative rest-frame excitation mass gaps are proved — sectorwise for the SM** ([`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean), [`ChapterSmExistenceUniqueness.lean`](BookProof/Sm/ChapterSmExistenceUniqueness.lean)): this immediately unlocks `WR7` on pure $SU(N)$ QYM ($N \ge 2, g \neq 0$) and proves SM `OS4` clustering is sectorwise — gapped confining QCD (`sm_qcd_k0_singlet_mass_gap`), weak (`sm_weak_k0_singlet_mass_gap`), and radial Higgs (`sm_higgs_k0_excitation_gap`) vs. the provably gapless unbroken $U(1)_{\mathrm{em}}$ photon (`smMomCont_photon_ir_no_gap`). Quantitative infinite-space SIRK lower bounds (`SM7`) and Tier-4 4D continuum gaps remain open.
6. **Lean 4.28 proof-engineering lessons from the QCD/EW/SM ladder** (reusable for `EF1`–`EF4` and `WR1`–`WR7`): keep opaque state wrappers + parametric helper lemmas (`sm1Gen_coupledGen_bracket`, `sm1Gen_ker_mem_of_comm`) so `isDefEq` never unfolds large `FermiFock`/sum expressions (`maxRecDepth`), factor standalone covariance lemmas (`ewBosGaussDer_covPhi`, `sm1GenBosGaussDer_covPhi_*`) to prevent heartbeat blowups, and run staged per-sector axiom audits restricted strictly to `[propext, Classical.choice, Quot.sound]` with explicit negative controls.

#### Next Executable Lean Milestones (`M1`–`M6`)

| ID | Gate | Concrete Lean milestone & anchor |
|---|---|---|
| **`M1`** | `EF1` / `WR1` | Unbounded lower-half-plane Borel semigroup $U_\kappa(t - i\tau)$ and finite-sector Euclidean factorization $e^{-\tau d\Gamma(h)} = \Gamma(e^{-\tau h})$ for lower-bounded bosonic models (`momContModel`, `ymMomContModel`, `smMomContModel`). |
| **`M2`** | `WR7` / `EF4` | **Immediately unlocked:** instantiate `ChapterRestFrameMassGapOS.lean` unconditionally on pure $SU(N)$ QYM via [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) (`suN_ymK0Inner_singlet_excited_mass_gap`, `suN_ymK0InnerPvm_excited_spectral_gap`) plus the SM sectorwise corollary (`sm_sector_mass_gap_dichotomy` vs. `smMomCont_photon_ir_no_gap`). |
| **`M2b`** | `EF4` / `WR1` | **Timelike-Sector Wigner–Mackey OS Bridge** (`BookProof/OSReconstruction/ChapterTimelikeWignerOS.lean` *(planned)*): compose [`ChapterRestFrameRestriction.lean`](BookProof/OSReconstruction/ChapterRestFrameRestriction.lean) + [`HilbertSpace.lean`](BookProof/OSReconstruction/HilbertSpace.lean) (`Hphys`, `physEvol`) + [`ChapterWignerLittleGroup.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroup.lean) (`exists_boost_massive`, `littleGroup_rest`) + [`ChapterMackeyInducedSystem.lean`](BookProof/InducedSystems/ChapterMackeyInducedSystem.lean) (`mackey_correspondence`) to prove that any OS-reconstructed CM Hilbert space with $H_{\mathrm{CM}} \ge m > 0$ and unitary $SU(2)/SO(3)$ action induces a unitary Poincaré representation on $\mathcal H_{P^2 > 0}$ satisfying the forward-cone spectral condition $P^0 > |\vec{P}|$. |
| **`M3`** | `EF3` / `EF4` | Concrete `SpatialTranslation` instances for [`ChapterRestFrameRestriction.lean`](BookProof/OSReconstruction/ChapterRestFrameRestriction.lean) (`momContModel`, `smMomContModel`) and lifting [`EuclideanMomentHierarchy.lean`](BookProof/OSReconstruction/EuclideanMomentHierarchy.lean) (`OS0`–`OS4`, total-momentum selection $\sum k_j = 0$) from bounded generators to unbounded $h_B^{\mathrm{cont}}$. |
| **`M4`** | `EF3b` | **Gauge-BRST $L^2$ closure:** unbounded $L^2$ closure of positive-definite CAR-ghost $\Omega$, semigroup descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$, and outer graded-Fock lift across `QYM → QCD → EW+Higgs → 1-Gen SM` (zero Krein-metric obstruction). |
| **`M5`** | `EF2` | Continuous 4D free Mehler Gaussian field on $\mathcal{S}'(\mathbb{R}^4)$ ($\widehat C_0(\tau, k; \tau', k')$, tempered cylinder law, Fourier identity, field-level $O(4)$). |
| **`M6`** | Chiral / `EF5` | Dirac-sea / Grassmann OS reflection for `smPhysical96` (resolving `smPhysical96_freeDirac_unbounded_below` respecting `book.tex` L5303–5307) + 3-gen `Fin 3`/CKM/PMNS + anomaly-preserving continuum closure under `EF5`. |


---

## 2026-12-20 In-In FRG, Wick Rotation, and Osterwalder–Schrader Compatibility Plan (WR1–WR7, updated 2026-12-22)

This section plans the extension of the nested-Fock center-of-mass real-time in-in / FRG formalism ([`PHI4_ININ_FRG_PLAN.md`](PHI4_ININ_FRG_PLAN.md), [`PHI4_ANALYTIC_PLAN.md`](../unfer/docs/PHI4_ANALYTIC_PLAN.md) §4.5) to Wick rotation, 4D Euclidean field theory, and the Osterwalder–Schrader axioms (`OS0`–`OS4`). It strictly separates theorems that follow unconditionally from positivity and second quantization, conditional survival regimes (stationary, KMS, and Mehler-damped strip continuations), and structural obstructions that must be tested rather than assumed away.

### 1. Why Naive Wick Rotation Fails for Arbitrary In-In States — and the Three Exact Survival Regimes

A raw real-time in-in correlator $\langle \Psi_{\mathrm{in}} | U(t_1)^\dagger A_1 U(t_1) \cdots | \Psi_{\mathrm{in}} \rangle$ mixes forward propagators $e^{-itH}$ (holomorphic on the lower half-plane $\mathrm{Im}\, z \le 0$ for $H \ge 0$) with backward propagators $e^{+itH}$ (holomorphic on the upper half-plane $\mathrm{Im}\, z \ge 0$). Blindly substituting $t \mapsto -i\tau$ ($\tau > 0$) turns $e^{+itH}$ into the unbounded exponential $e^{+\tau H}$, which diverges off analytic vectors. Three exact regimes nevertheless survive Wick rotation inside `book.tex`'s formalism:

1. **Lower-half-plane holomorphic Borel semigroup $U_\kappa(t - i\tau)$:**
   Using the proved nonnegative Friedrichs Borel PVMs ([`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean), [`ChapterQedSpectralPvm.lean`](BookProof/Qed/ChapterQedSpectralPvm.lean), [`ChapterYangMillsSpectralPvm.lean`](BookProof/Qym/ChapterYangMillsSpectralPvm.lean)), bosonic SM lower bound ([`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean): $h_B^{\mathrm{cont}} \ge \mu_{\mathrm{SM}} > 0$), and unconditional Friedrichs second quantization ([`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean)), define
   $$U_\kappa(z) = \int_{[0,\infty)} e^{-i z E}\, dP_\kappa(E), \qquad z = t - i\tau \quad (\tau \ge 0).$$
   Then $\|U_\kappa(z)\| \le 1$, $z \mapsto U_\kappa(z)$ is holomorphic on $\mathrm{Im}\, z < 0$, the real-time boundary $\tau = 0$ recovers the Stone unitary group $e^{-it H_{\kappa,F}}$, and the imaginary-time axis $t = 0$ yields the Euclidean contraction semigroup $S_\kappa(\tau) = e^{-\tau H_{\kappa,F}} = \Gamma(e^{-\tau h_{\kappa,F}})$ (extending [`ChapterOuterSemigroupFactorization.lean`](BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean)). *(Chiral-Dirac boundary: first-order chiral Dirac $\sum_j k_j \otimes \alpha^j$ in `smPhysical96` is unbounded below along negative helicity — `smPhysical96_freeDirac_unbounded_below` — so raw $e^{-\tau h}$ applies to lower-bounded bosonic sectors, while chiral matter requires Dirac-sea polarization / Grassmann OS reflection.)* By `pvm_comm_of_comm_unitary`, $U_\kappa(t - i\tau)$ commutes with every unitary symmetry of the real-time flow: $SO(3)$ rotations, spatial translations (`momContTranslationU` / `outerTranslationU`), field/spatial parity, charge conjugation, and global $SU(N)$ colour rotations (`ymColourRotationU` / `ymOuterColourRotationU`).

2. **Stationary, KMS, and Mehler-damped strip continuation of in-in correlators:**
   - *Stationary cyclic states ($H_\kappa \Omega = E_0 \Omega$, $H_\kappa - E_0 \ge 0$):* The backward factor $e^{+iE_0 t_1}$ cancels out against the left/right state action, so ordered Wightman functions $W_n(t_1, \dots, t_n)$ extend holomorphically to the forward tube $\mathcal{T}_n = \{ \mathrm{Im}(z_k - z_{k+1}) < 0 \}$ and restrict at $z_k = -i\tau_k$ ($\tau_1 > \dots > \tau_n$) to `euclidMoment` ([`EuclideanMomentHierarchy.lean`](BookProof/OSReconstruction/EuclideanMomentHierarchy.lean)). *(Explicit negative control: on the empty outer vacuum $\Omega_{\mathrm{out}}$, $d\Gamma(A)\Omega_{\mathrm{out}} = 0$ yields identically zero moments, so nontrivial Schwinger functions require a populated stationary state, a thermal KMS state $\rho_\beta$, or a Mehler-damped state.)*
   - *Mehler-damped states and KMS Schwinger–Keldysh–Matsubara contour:* For a Mehler-damped pure state $\Psi_\beta = e^{-\beta H_\kappa/2}\Psi_{\mathrm{in}}$ (or finite-weight `DensityMix` / `translationMix` ensemble thereof from [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean)) and for thermal KMS states $\rho_\beta = Z_\beta^{-1} e^{-\beta H_\kappa}$ on $\mathcal{C}_\beta = [0,T]_+ \cup [T,0]_- \cup [0,-i\beta]$, backward Euclidean shifts $e^{+\tau H_\kappa}\Psi_\beta = e^{-(\beta/2 - \tau)H_\kappa}\Psi_{\mathrm{in}}$ stay bounded for $|\tau| \le \beta/2$. Thus in-in correlators survive strip analytic continuation $|\mathrm{Im}\, t_j| < \beta/2$, and retarded/advanced propagators obey $G_\kappa^R(\omega) = -G_\kappa^E(-i(\omega + i 0^+))$.
   - *Sharp non-equilibrium boundary:* For an arbitrary non-stationary, non-KMS initial state $\Psi_{\mathrm{in}}$, the Keldysh occupation $1 + 2 n_{\mathrm{in}}(\vec{k})$ breaks Euclidean $\tau$-translation invariance and has no purely Euclidean counterpart unless $\rho_{\mathrm{in}}$ satisfies KMS ($1 + 2 n_{\mathrm{in}}(\omega) = \coth(\beta\omega/2)$, collapsing to $n_{\mathrm{in}} = 0$ as $\beta \to \infty$).

3. **Exact Wick-rotation survival & `OS2` advantage of the center-of-mass in-in Wetterich flow ([`PHI4_ININ_FRG_PLAN.md`](PHI4_ININ_FRG_PLAN.md), [`PHI4_ANALYTIC_PLAN.md`](../unfer/docs/PHI4_ANALYTIC_PLAN.md) §4.5):**
   Because the inner regulator $\Delta h_\kappa = \frac{1}{2} R_\kappa(|\vec{k}|)\,\varphi^2 \ge 0$ (Callan–Symanzik $\kappa^2$, Mehler Gaussian $\kappa^2 e^{-|\vec{k}|^2/\kappa^2}$, or 3D Litim) is **frequency-independent** (depends only on 3-momentum $|\vec{k}|$) and **strictly equal-time local**:
   - It introduces **zero extra poles** in the complex $q_0$-plane (unlike 4D Minkowski $R_\kappa(q_0^2 - |\vec{k}|^2)$ regulators). Consequently, in the vacuum ($n_{\mathrm{in}} = 0$) and KMS sectors, Cauchy contour rotation $q_0 = i q_4$ maps $\partial_\kappa \Gamma_\kappa = \frac{i}{2}\operatorname{Tr}_{\mathcal{C},\,\vec{k}}[\partial_\kappa \mathcal{R}_\kappa (\Gamma_\kappa^{(2)} + \mathcal{R}_\kappa)^{-1}]$ identically into the 4D Euclidean Wetterich flow $\partial_\kappa \Gamma_\kappa^E = \frac{1}{2}\operatorname{Tr}_{q_4,\vec{k}}[\partial_\kappa R_\kappa(|\vec{k}|)(\Gamma_\kappa^{E,(2)} + R_\kappa)^{-1}]$ — exact at 1-loop for $\Sigma^{E,(1)}$, $B^R(i P_4, \vec{0}) = B^E(P_4, \vec{0})$, and $\beta(\lambda_{\mathrm{std}}) = \frac{3\lambda_{\mathrm{std}}^2}{16\pi^2}$, and non-perturbatively whenever $\Gamma_\kappa^R(q_0, \vec{k}) + R_\kappa(|\vec{k}|)$ is zero-free in $\mathrm{Im}\, q_0 > 0$.
   - Crucially, standard 4D $O(4)$-symmetric FRG regulators $R_\kappa(q_4^2 + |\vec{k}|^2)$ are non-local in imaginary time $\tau$ and **violate `OS2` Reflection Positivity at every $\kappa > 0$**, whereas the equal-time center-of-mass regulator $H_\kappa = (d\Gamma(h_\kappa))_F \ge 0$ **preserves exact `OS2` Reflection Positivity at every scale $\kappa \ge 0$**.

### 1b. Null-3-Momentum / Timelike ($P^2 > 0$) Rest-Frame Simplification ($O(3)$ vs $O(4)$) & Consequences of Proved Qualitative `SM8` (Quantitative `SM7` Open)

- **Why $O(4)$ is unneeded inside the $\vec{P}_{\mathrm{tot}} = \vec{0}$ rest frame (null 3-momentum in some inertial referential $\iff$ timelike $P^2 > 0$, [`book.tex`](book.tex) L4305–4418):** The full system has null total 3-momentum $\vec{P}' = \vec{0}$ ($E' > 0$) in some inertial reference frame **if and only if** its total 4-momentum is future-directed timelike $P^\mu P_\mu = M^2 > 0$, $P^0 > 0$ — proved bidirectionally via `exists_boost_massive`, `mass_invariant`, `energy_pos_of_act`, `orbit_iff_massSq_eq`, and `minkSq_eq_of_sameOrbit`, with $M = 0$ giving the unique vacuum $P^\mu = 0$ via `hermOfMom_eq_zero_iff` (covering massive systems, non-collinear multi-photon states, and photon+matter systems, while excluding only strictly lightlike $P^2 = 0$ states such as an isolated single photon). Fixing $\vec{P}_{\mathrm{tot}} = \vec{0}$ explicitly breaks 4D Euclidean $O(4)$ to its exact stabilizer
  $$\operatorname{Stab}_{O(4)}(\vec{P}_{\mathrm{tot}} = \vec{0}) = O(3) \times \mathbb{Z}_2^\Theta$$
  (spatial $O(3)$ rotations plus time reflection $\Theta:\tau\mapsto -\tau$, together with $\mathbb{R}_\tau$ Euclidean time translations). Using the proved Wigner–Mackey modules ([`ChapterWignerLittleGroup.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroup.lean): `exists_boost_massive`, `littleGroup_rest`, `littleGroup_massive_conj_SU2`, `mass_invariant`; [`ChapterWignerLittleGroupOrbits.lean`](BookProof/WignerOrbit/ChapterWignerLittleGroupOrbits.lean): `future_cone_invariant`, `orbit_iff_massSq_eq`; [`ChapterA4c.lean`](BookProof/Textbook/ChapterA4c.lean): `fixesTimeAxis_iff_unitary`, `massive_little_group`; [`ChapterMackeyImprimitivity.lean`](BookProof/InducedSystems/ChapterMackeyImprimitivity.lean) / [`ChapterMackeyInducedSystem.lean`](BookProof/InducedSystems/ChapterMackeyInducedSystem.lean): `mackey_imprimitivity`, `mackey_correspondence`), global center-of-mass boosts $(M_n, \vec{0}) \mapsto (\sqrt{M_n^2 + |\vec{P}|^2}, \vec{P})$ lift the CM Hilbert space uniquely to a unitary Poincaré representation on $\mathcal H_{P^2 > 0}$ satisfying $P^0 > |\vec{P}|$. Both unshifted 1-Universe floors (`U4`: $M \ge \mu > 0$) and ground-subtracted excited gaps ([`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean), `sm_sector_mass_gap_dichotomy`: $M_{\mathrm{exc}} \ge M_{\mathrm{phys}} > 0$ above the $P^\mu = 0$ vacuum $\omega_1$) place the physical Hilbert space squarely inside the timelike $+$ vacuum cone. Dropping field-theoretic $O(4)$ inside the rest frame makes both **Wick rotation (`WR1`–`WR2`)** and **exact `OS2` Reflection Positivity** direct Hilbert-space theorems: for any stationary state $\omega$ ($H_\kappa \omega = E_0 \omega$, $H_\kappa - E_0 \ge 0$) and any finite sum $F = \sum_r c_r A_{r,1}(\tau_{r,1})\cdots A_{r,k}(\tau_{r,k})$ ($\tau_{r,1} > \dots > \tau_{r,k} \ge 0$), self-adjointness and the semigroup law of $S_\kappa(\tau) = e^{-\tau H_\kappa} = \Gamma(e^{-\tau h_\kappa})$ collapse the reflected form algebraically to
  $$\langle \Theta F, F \rangle_E = \left\|\sum_r c_r\,\Phi_r\right\|^2 \ge 0, \qquad \Phi_r = e^{-\tau_{r,k}(H_\kappa - E_0)} A_{r,k}^\dagger \cdots e^{-(\tau_{r,1}-\tau_{r,2})(H_\kappa - E_0)} A_{r,1}^\dagger \omega,$$
  at every scale $\kappa \ge 0$ with equal-time local $R_\kappa(|\vec{k}|)$, avoiding all 4D $O(4)$-regulator obstructions.
- **Spatial clustering under the momentum constraint:** Imposing $\vec{P}_{\mathrm{tot}} = \vec{0}$ via translation-invariant observables (or `translationMix`) eliminates unphysical CM wavepacket localization artifacts (`no_translation_invariant_nonzero_vector` in [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean)) so correlators depend purely on relative separation $\vec{a}$ via momentum-transfer $\vec{q}$ Fourier integrals. Three consequences follow directly, alongside two sharp QYM limits:
  - *Uniform-in-$\vec{q}$ non-$0^{++}$ gap:* Because $h(\vec{q}) = h(\vec{0}) + \frac{1}{2}\sum_a |\vec{q}\times\vec{A}_a|^2 \ge h(\vec{0})$, min–max yields $\lambda_n(\vec{q}) \ge \lambda_n(\vec{0})$; any channel orthogonal to the $0^{++}$ ground band $\psi_0(\vec{q})$ (e.g. $2^{++}, 0^{-+}$) has excitation energy $\ge M_{\mathrm{phys}} > 0$ uniformly in $\vec{q}$.
  - *Equal-time 1-Universe compact vanishing:* Spatially localized operators $f(\hat{x})\otimes\mathcal{O}_A$ and $g(\hat{x}-\vec{a})\otimes\mathcal{O}_B$ satisfy $A B(\vec{a}) = 0$ identically once $\operatorname{supp} f \cap (\operatorname{supp} g + \vec{a}) = \emptyset$.
  - *$\phi^4$ complex-$\vec{q}$ strip:* In `momContModel`, $\lambda\phi^4$ dominates $-\frac{1}{2}|\operatorname{Im}\vec{q}|^2\phi^2$ for all $\vec{q} \in \mathbb{C}^3$, so a spectral gap at $\vec{q}=\vec{0}$ yields a Kato–Rellich complex-$\vec{q}$ analytic strip and exponential spatial clustering $e^{-r|\vec{a}|}$.
  - *QYM limits kept explicit:* (a) $0^{++}$ operators overlapping the $\vec{q}$-shifted ground band $\psi_0(\vec{q})$ see the recoil branch $\lambda_0(\vec{q}) - \lambda_0(\vec{0}) \sim c_0 |\vec{q}|^2$ (Gaussian decay in $|\vec{a}|$ at fixed $\tau > 0$, $\tau^{-3/2}$ as $\tau \to \infty$ when overlap is nonzero); and (b) along commuting colour valleys where $V_4 = 0$, linear confinement (`suN_ymK0_confining_bound`) does not dominate the quadratic complexified $-\frac{1}{2}|\operatorname{Im}\vec{q}\times\vec{A}_a|^2$, so moments yield rapid $O(|\vec{a}|^{-N})$ decay while *exponential* spatial decay requires valley-tail bounds on $\psi_0$.
- **Consequences of the PROVED qualitative `SM8` gap (`WR7`, quantitative `SM7` still open):** Qualitative Tier-3 rest-frame excitation gaps $M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$ are **NOW PROVED** for all $SU(N)$ ($N \ge 2, g \neq 0$) in [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) / [`Work/YangMillsK0MassGapAudit.lean`](Work/YangMillsK0MassGapAudit.lean) (`suN_ymK0Inner_singlet_excited_mass_gap`, `suN_ymK0InnerPvm_excited_spectral_gap`) and sectorwise for the SM bosonic sectors in [`ChapterSmExistenceUniqueness.lean`](BookProof/Sm/ChapterSmExistenceUniqueness.lean) (`sm_sector_mass_gap_dichotomy`: gapped QCD / weak / radial Higgs vs. provably gapless unbroken $U(1)_{\mathrm{em}}$ photon `smMomCont_photon_ir_no_gap`). Items (1)–(3) below are therefore **immediately instantiable qualitatively** for pure $SU(N)$ QYM and the gapped SM bosonic sectors (while quantitative infinite-space SIRK lower bounds `SM7` and local 4D $O(4)$ / Tier-4 Clay YM remain open):
  1. *Resolves empty-$\Omega_{\mathrm{out}}$ triviality in `WR2` / `OS2`:* Compact resolvent + Perron–Frobenius simplicity construct the unique, strictly positive, normalized 1-Universe ground state $\omega_1 = C^\dagger(\psi_0)\Omega_{\mathrm{out}}$ ($H_{\mathrm{phys}}\omega_1 = 0$ for $H_{\mathrm{phys}} = d\Gamma(h(\vec{0}) - \lambda_0 I) \ge 0$). The backward propagator cancels identically on $\omega_1$, giving nontrivial, exact `OS2`-positive Schwinger moments (`euclidMoment`) with full forward-tube Wick rotation and **no** artificial $\beta$-damping.
  2. *Closes `OS4` temporal clustering and 1D vacuum uniqueness (`WR4`):* Intrinsic exponential clustering $|\langle\omega_1, A e^{-\tau H_{\mathrm{phys}}} B\omega_1\rangle - \langle\omega_1, A\omega_1\rangle\langle\omega_1, B\omega_1\rangle| \le \|A\omega_1\|\|B\omega_1\| e^{-M_{\mathrm{phys}}\tau}$ holds inside $N_{\mathrm{out}} = 1$ (bypassing [`CFT_REVIEW.md`](CFT_REVIEW.md)'s `H + μN` cancellation refutation), and `map_stationary_space` has a 1-dimensional stationary subspace $\mathbb{C}\omega_1$.
  3. *Uniform partition-mass floor, global singlet ground state, trace-class KMS & non-circular separation:* Positivity $\psi_0 > 0$ a.e. forces $\langle\psi_0, |0\rangle\rangle > 0$, yielding the uniform-in-$T$ lower bound $Z = \langle |0\rangle, e^{-T h_{\mathrm{phys}}}|0\rangle\rangle \ge |\langle\psi_0, |0\rangle\rangle|^2 > 0$ required by [`ChapterWeightedPathMeasure.lean`](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean) and exponential imaginary-time projection onto $\psi_0$ (`H5`–`H6`); uniqueness + commutation with `ymColourRotationU` / $O(3)$ make $\psi_0$ automatically a global $SU(N) \times O(3)$ singlet (no spontaneous global colour breaking); Rellich compact resolvent gives finite $0 < Z_\beta = \operatorname{Tr}(e^{-\beta h(\vec{0})}) < \infty$ KMS states converging in trace norm to $|\psi_0\rangle\langle\psi_0|$ at rate $e^{-\beta M_{\mathrm{phys}}}$; Galerkin convergence upgrades to norm-resolvent and uniform heat-semigroup convergence (`CF2` / `H4`); the gap supplies non-circular separation for [`CFT_REVIEW.md`](CFT_REVIEW.md) Claim A; and `WR3` gains a uniform IR resolvent ceiling $\|(h_{\mathrm{phys}}(\vec{0}) + \kappa^2)^{-1}|_{\omega_1^\perp}\| \le 1/M_{\mathrm{phys}}$ down to $\kappa = 0$.
- **Explicit boundary:** Boosting global rest-frame eigenstates $(M_n, \vec{0}) \mapsto (\sqrt{M_n^2 + |\vec{P}|^2}, \vec{P})$ via Wigner relativistic QM is strictly distinct from local 4D Wightman/OS microcausality and local field $O(4)$ covariance (`WR5`), and from the Clay Millennium 4D continuum Yang–Mills mass gap, both of which remain **OPEN**.

### 2. Osterwalder–Schrader Axioms (`OS0`–`OS4`) Compatibility Matrix (Null-3-Momentum / Timelike $P^2 > 0$ Center-of-Mass Sector)

| Axiom | What Holds from Wick-Rotated $S_\kappa(\tau) = e^{-\tau H_{\kappa,F}}$ (`WR1`–`WR4`) | Open / Structural Obstructions to Test (`WR5`) |
|---|---|---|
| **`OS0` (Analyticity & Temperedness)** | Lower-half-plane Borel holomorphicity $\|U_\kappa(t - i\tau)\| \le 1$, forward-tube analyticity for stationary/KMS ordered correlators, and strip continuation $\|\mathrm{Im}\, t_j\| < \beta/2$ for Mehler-damped $\Psi_\beta$. | Unbounded operator insertions on Schwartz test functions and uniform $c^n (n!)^\alpha$ factorial growth bounds across $n$-point Schwinger functions remain OPEN; literal continuous-$L^2$ $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ is non-trace-class (`ChapterScalarMomentumConstraint.lean`). |
| **`OS1` (Euclidean Covariance)** | **Rest-frame exact symmetry $+$ timelike-sector global Poincaré lift:** $E(3) = \mathbb{R}^3 \rtimes O(3)$ (`momContTranslationU`, `outerTranslationU`, $SO(3)$ in $\vec{k}$), time reflection $\mathbb{Z}_2^\Theta$, stationary $\mathbb{R}_\tau$ translations, global $SU(N)$ colour commutation (`ymColourRotationU`, `ymOuterColourRotationU`), global $SU(3)_C \times SU(2)_L \times U(1)_Y$ + positive-definite CAR-ghost Weyl+Coulomb BRST ([`ChapterSm1GenWeylBrstDensity.lean`](BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean)), and **1-loop $O(4)$ restoration** as $\kappa \to 0$ (`WR3`). Because null 3-momentum in some inertial referential $\iff$ timelike $P^2 > 0$ (plus the $P^\mu = 0$ vacuum), rest-frame `OS1` ($\mathbb{R}_\tau \times E(3) \times \mathbb{Z}_2^\Theta$) $+$ Wigner–Mackey induction (`exists_boost_massive`, `littleGroup_rest`, `mackey_correspondence`) acting on the OS GNS cyclic vector $[\mathbf{1}] \in \mathcal H_{\mathrm{OS}}$ built from $\omega_0 = \omega|_{\mathcal A_0}$ ([`ChapterRestFrameRestriction.lean`](BookProof/OSReconstruction/ChapterRestFrameRestriction.lean)) recover **full global unitary Poincaré covariance and the forward-cone spectral condition $P^0 > |\vec{P}|$** on $\mathcal H_{P^2 > 0}$ (covering all massive, multi-photon, and photon+matter states). | **Optional / separate boundary (`WR5`):** Local field-operator Lorentz transformation $U(\Lambda)\Phi(x)U(\Lambda)^{-1} = S(\Lambda)\Phi(\Lambda x)$, local field 4D $O(4)$ rotation invariance ($S_2(\tau,\vec{0}) \stackrel{?}{=} S_2(0,\vec{x})$ for $\|\vec{x}\|=\tau$) as $\kappa \to 0$, and isolated lightlike $P^2 = 0$ states are OPEN; `book.tex` lines 5303–5307 proves no $4\times 4$ real Majorana Clifford representation has Euclidean signature; local vs. global $SU(N)$ obeys `suNMomCont_local_shift_not_comm`. |
| **`OS2` (Reflection Positivity)** | **Identical to standard OS reflection positivity & exact at every $\kappa \ge 0$ (§1b):** `OS2` uses only $\Theta : (\tau,\vec{x}) \mapsto (-\tau,\vec{x}) \in E_{\mathrm{CM}}$ (never $O(4)$) and is preserved verbatim under restriction to $\mathcal A_0$ (`restFrameFunctional_reflectionPositive`). Equal-time local $H_\kappa = (d\Gamma(h_\kappa))_F \ge 0$ collapses $\langle \Theta F, F\rangle_E = \|\sum_r c_r \Phi_r\|^2 \ge 0$ directly for stationary states and positive-weight `DensityMix` ensembles (`euclidMoment`), avoiding the `OS2` violation of non-local 4D $O(4)$ FRG regulators $R_\kappa(q_E^2)$. Positive-definite CAR ghosts (`genBrstGhostCAR`) avoid indefinite Krein-metric `OS2` failures, and for pure $SU(N)$ QYM the simple ground state $\omega_1 = C^\dagger(\psi_0)\Omega_{\mathrm{out}}$ is now qualitatively constructed ([`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean)). | Empty outer vacuum $\Omega_{\mathrm{out}}$ yields $0$ (`dGamma(A)\Omega_{\mathrm{out}} = 0$); unbounded $L^2$ closure of $\Omega_{\mathrm{SM}}$ and descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$ remain open; first-order chiral Dirac requires Dirac-sea / Grassmann reflection rather than raw $e^{-\tau h}$ (`smPhysical96_freeDirac_unbounded_below`); dynamical time-sliced path-measure weights remain under `CF1`. |
| **`OS3` (Symmetry & Commutativity)** | **Rest-frame / timelike-sector `OS3`:** equal-time Bose symmetry of commutative field polynomials, Koszul-signed graded outer Fock statistics $\Gamma_s(H_{\mathrm{even}}) \otimes \Gamma_a(H_{\mathrm{odd}})$ (`koszulSwapSign`, [`ChapterSmGradedFockEsa.lean`](BookProof/Sm/ChapterSmGradedFockEsa.lean)) for matter-coupled theories, multi-point adjoint-reversal symmetry (`conj_euclidMoment_eq_adjoint_reverse_word`), Euclidean time-ordered permutation symmetry on the Wick-rotated sector, and causal energy-momentum support $P^\mu \in \overline{V_+}$ on $\mathcal H_{P^2 > 0}$. | **Local 4D spacelike microcausality & outer number conservation (`WR5`):** Standard OS derives spacelike microcausality $[\Phi(x),\Phi(y)] = 0$ for $(x-y)^2 < 0$ from full $O(4)$ plus arbitrary-time permutation symmetry; testing that and whether $[d\Gamma(h_{\mathrm{cont}}), N_{\mathrm{out}}] = 0$ obstructs interacting 4D local microcausality / connected $2 \to 4$ scattering is an explicit falsifiable target in **`WR5`**. |
| **`OS4` (Clustering & Mass Gap)** | Via [`Clustering.lean`](BookProof/OSReconstruction/Clustering.lean) and [`ChapterBridgeGapInvariance.lean`](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean), temporal clustering at rate $\mu_\kappa$ is equivalent to spectral gap $\mu_\kappa > 0$ on the cyclic sector above its ground state (`0` for massless QED `photon_no_one_particle_gap` and unbroken SM $U(1)_{\mathrm{em}}$ photon `smMomCont_photon_ir_no_gap`). Under $\vec{P}_{\mathrm{tot}} = \vec{0}$ (§1b / `WR7`), the **proved qualitative** rest-frame gaps (`ChapterYangMillsK0MassGap.lean`, `sm_sector_mass_gap_dichotomy`) yield temporal exponential clustering, 1D vacuum uniqueness, uniform-in-$\vec{q}$ non-$0^{++}$ gaps ($h(\vec{q}) \ge h(\vec{0})$), and $\vec{q}$-transfer spatial clustering (§1b) for pure $SU(N)$ QYM and the gapped SM bosonic sectors (QCD, weak, radial Higgs). | For QYM, `suNMomCont_gauge_invariant_mass_gap` (`Y2` / `U4`) proves only the **unshifted ground-energy floor** $\lambda_0(h) \ge \mu > 0$ (zero-Universe $\Omega_{\mathrm{out}}$ $\to$ one-Universe), while [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) closes the **qualitative** Tier-3 rest-frame excitation mass gap $\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$ for all $SU(N)$ ($N \ge 2, g \neq 0$). Note that `Clustering.spatial_decay_of_temporal` uses $O(4)$ time-space swap and belongs to the optional $O(4)$ extension **`WR5`**, not the pure $O(3)$ CM theorem. What remains **OPEN** is: quantitative infinite-space SIRK lower bounds ([`softmodes.md`](softmodes.md) **`SM7`**), sectorwise clustering beyond the provably gapless unbroken $U(1)_{\mathrm{em}}$ photon (`smMomCont_photon_ir_no_gap`), exponential spatial decay in QYM valleys without valley-tail bounds (§1b), local 4D $O(4)$ clustering (`WR5`), and the Clay Millennium / OS 4D continuum Yang–Mills mass gap. `Y4` (`HamControlsChargeOnCore`) is **REFUTED** on both QYM and SM jet cores (`not_hamControlsChargeOnCore`, `sm163_not_hamControlsChargeOnCore`). |

### 3. Executable Work Order (`WR1`–`WR7` across Lean 4, Cadabra2/SymPy, and Rust)

| ID | Anchor / planned targets | Deliverable & explicit negative controls |
|---|---|---|
| **`WR1`** | `BookProof/OSReconstruction/ChapterWickBorelSemigroup.lean` *(planned)*; [`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean); [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean); [`ChapterYangMillsSpectralPvm.lean`](BookProof/Qym/ChapterYangMillsSpectralPvm.lean); [`ChapterQedSpectralPvm.lean`](BookProof/Qed/ChapterQedSpectralPvm.lean); [`ChapterSmMomCont.lean`](BookProof/Sm/ChapterSmMomCont.lean) | **Lower-half-plane Borel semigroup $U_\kappa(t - i\tau)$ & symmetry transport:** Construct $U_\kappa(z) = \int_{[0,\infty)} e^{-izE}\,dP_\kappa(E)$ for $\mathrm{Im}\, z \le 0$ on lower-bounded bosonic models (including `smMomContModel` with $h_B^{\mathrm{cont}} \ge \mu_{\mathrm{SM}} > 0$), prove $\|U_\kappa(z)\| \le 1$, holomorphicity on $\mathrm{Im}\, z < 0$, real-time Stone boundary at $\tau = 0$, Euclidean contraction $S_\kappa(\tau) = \Gamma(e^{-\tau h_{\kappa,F}})$ at $t = 0$ (extending [`ChapterOuterSemigroupFactorization.lean`](BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean)), and commutation via `pvm_comm_of_comm_unitary` with `momContTranslationU`/`outerTranslationU` and `ymColourRotationU`/`ymOuterColourRotationU`. Negative control: unprojected first-order chiral Dirac (`smPhysical96_freeDirac_unbounded_below`) is unbounded below and excluded from raw $e^{-\tau h}$. |
| **`WR2`** | `BookProof/OSReconstruction/ChapterInInWickOS2.lean` *(planned)*; [`EuclideanMomentHierarchy.lean`](BookProof/OSReconstruction/EuclideanMomentHierarchy.lean); [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean); [`ChapterYangMillsLongitudinalBrstDensity.lean`](BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean); [`ChapterSm1GenWeylBrstDensity.lean`](BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean) | **In-in Wick continuation & exact `OS2` at every $\kappa \ge 0$:** Prove forward-tube holomorphicity of stationary ordered in-in correlators matching `euclidMoment`, **exact `OS2` Reflection Positivity at every $\kappa \ge 0$** (both stationary pure states and positive-weight `DensityMix` / `YmLongDiagMixedDensity` ensembles simultaneously diagonal in $(\vec{k}, A_\parallel^a)$ over positive-definite CAR ghosts), strip analytic continuation $\|\mathrm{Im}\, t_j\| < \beta/2$ for Mehler-damped $\Psi_\beta = e^{-\beta H_\kappa/2}\Psi_{\mathrm{in}}$, and $G_\kappa^R(\omega) = -G_\kappa^E(-i(\omega + i 0^+))$. Negative controls: (a) $\Omega_{\mathrm{out}}$ gives zero moments; (b) raw $e^{+\tau H}$ is unbounded; (c) a non-local-in-$\tau$ $O(4)$ regulator $R_\kappa(q_E^2)$ fails `OS2` on a concrete 2-time reflection test; (d) longitudinal coherent states $\lvert\alpha_\parallel\rangle\langle\alpha_\parallel\rvert$ fail gauge constraint enforcement (`cohMultiMode_longMomSq_ge`, `su2_ymCohFpMat_singular_imag`). |
| **`WR3`** | `BookProof/Phi4/ChapterScalarInInWickFrg.lean`, `../unfer/docs/phi4_inin_frg.cdb` (`IA6`) *(both planned)* | **In-in $\to$ Euclidean Wetterich contour identity & 1-loop $O(4)$ limit:** Prove Cauchy contour rotation $q_0 = i q_4$ equating vacuum/KMS center-of-mass in-in Wetterich flow (3-momentum $R_\kappa(|\vec{k}|)$) to 4D Euclidean Wetterich flow, plus 1-loop $O(4)$ restoration of $\Gamma_{\mathrm{ren}}^{(4),E}(P_E^2)$ as $\kappa \to 0$ (`B^R(i P_4, \vec{0}) = B^E(P_4, \vec{0})`). Negative controls: non-KMS $n_{\mathrm{in}}(\vec{k})$ breaks Euclidean reduction; 4D Minkowski $R_\kappa(q_0^2 - |\vec{k}|^2)$ hits light-cone poles blocking naive Wick rotation. |
| **`WR4`** | [`PhysicalSpace.lean`](BookProof/OSReconstruction/PhysicalSpace.lean); [`Clustering.lean`](BookProof/OSReconstruction/Clustering.lean); [`ChapterBridgeGapInvariance.lean`](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean); [`ChapterEquivalenceNoGap.lean`](BookProof/OSReconstruction/ChapterEquivalenceNoGap.lean) | **Positive-time OS Hilbert bridge & clustering $\iff$ spectral gap at fixed $\kappa$:** Feed `WR2`'s `OS2`-positive hierarchy at fixed $\kappa \ge 0$ into `PhysicalSpace` / `OsFockBridge`, proving transfer semigroup $T_\kappa(\tau)$ intertwines with $S_\kappa(\tau)$ on the cyclic sector and temporal clustering above a populated 1-Universe ground state holds at rate $M_{\mathrm{phys},\kappa} > 0$ iff $h_{\mathrm{phys},\kappa} = h_\kappa - \lambda_0(h_\kappa)I$ has an excitation spectral gap $M_{\mathrm{phys},\kappa} = \lambda_1(h_\kappa) - \lambda_0(h_\kappa) > 0$ (qualitatively **PROVED** for pure $SU(N)$ QYM in [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) and sectorwise for QCD/weak/radial Higgs in `sm_sector_mass_gap_dichotomy`; quantitative `SM7` lower bounds remain open; zero for massless QED and unbroken SM $U(1)_{\mathrm{em}}$ photon `smMomCont_photon_ir_no_gap`). |
| **`WR5`** | `BookProof/OSReconstruction/ChapterNestedFockO4Boundary.lean`, `../unfer/docs/phi4_inin_frg.cdb` (`IA7`), `../unfer/fock_sirk/tests/phi4_wick_os_check.rs` *(all planned)* | **Optional / separate from rest-frame OS reconstruction — falsifiable local 4D `OS1` ($O(4)$) & `OS3` (microcausality / $[d\Gamma(h), N_{\mathrm{out}}] = 0$) boundary test:** Tests local 4D field $O(4)$ and `OS3` equivalence beyond rest-frame $O(3)$ + global total-momentum relativistic QM boosts (§1b). Benchmark Shift-Invert SIRK real-shift $S_2(\tau, \vec{0})$ vs $S_2(0, \vec{x})$ ($\|\vec{x}\| = \tau$) and modified $O(4)$ Ward–Takahashi residuals as $\kappa \to 0$; formalize whether outer number conservation $[d\Gamma(h_{\mathrm{cont}}), N_{\mathrm{out}}] = 0$ creates a structural no-go obstruction against interacting 4D local $O(4)$/`OS3` equivalence (or isolate the exact effective-action bridge hypotheses if achieved at the level of $\Gamma_{\kappa \to 0}^E$). |
| **`WR6`** | `Work/WickOSCompatibilityAudit.lean` *(planned)* + cross-repo gates | **Audits & verification gates:** Ensure every theorem in `WR1`–`WR5` & `WR7` uses `[propext, Classical.choice, Quot.sound]` only (zero `sorry`), strict `cadabra2-cli` replay returns `PASS / FAIL 0`, `phi4_wick_os_check` passes in `--release`, `scripts/check-links` resolves all links, and `../unfer/scripts/check-non-claims` exits `0`. |
| **`WR7`** | `BookProof/OSReconstruction/ChapterRestFrameMassGapOS.lean` *(planned)*; [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean); [`ChapterSmExistenceUniqueness.lean`](BookProof/Sm/ChapterSmExistenceUniqueness.lean); [`Clustering.lean`](BookProof/OSReconstruction/Clustering.lean); [`ChapterWeightedPathMeasure.lean`](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean); [`ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean) | **Rest-frame OS consequences of a simple ground state $\psi_0 > 0$ with gap $M_{\mathrm{phys}} > 0$ (§1b) — immediately instantiable qualitatively on pure $SU(N)$ QYM:** Prove generically and instantiate on [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) (`suN_ymK0Inner_singlet_excited_mass_gap`, `suN_ymK0InnerPvm_excited_spectral_gap`) plus the SM sectorwise corollary (`sm_sector_mass_gap_dichotomy` vs. `smMomCont_photon_ir_no_gap`): (a) full forward-tube Wick rotation on $\omega_1 = C^\dagger(\psi_0)\Omega_{\mathrm{out}}$ without $\beta$-damping and nontrivial `OS2`-positive moments; (b) temporal `OS4` exponential clustering at rate $M_{\mathrm{phys}}$ and 1D stationary subspace $\mathbb{C}\omega_1$ (`map_stationary_space`); (c) uniform-in-$T$ partition-mass lower bound $Z \ge |\langle\psi_0, |0\rangle\rangle|^2 > 0$ and exponential vacuum projection onto $\psi_0$; (d) automatic global $SU(N) \times O(3)$ singlet invariance of $\psi_0$ (no spontaneous global colour breaking); (e) trace-class KMS convergence $\rho_\beta \to |\psi_0\rangle\langle\psi_0|$ at rate $e^{-\beta M_{\mathrm{phys}}}$; and (f) uniform-in-$\vec{q}$ non-$0^{++}$ gap via $h(\vec{q}) \ge h(\vec{0})$ (plus Kato–Rellich complex-$\vec{q}$ exponential spatial clustering in $\phi^4$ as the positive control vs QYM's linear valley-confinement boundary). |

### 4. Honest Boundaries & Verification Commands

- **What `WR1`–`WR7` do NOT claim:** Proving Wick-rotation survival for $U_\kappa(t - i\tau)$, rest-frame `OS2` Reflection Positivity at every $\kappa \ge 0$, 1-loop $O(4)$ restoration, and qualitative `WR7` instantiation on pure $SU(N)$ QYM / gapped SM bosonic sectors does **not** prove quantitative infinite-space SIRK lower bounds ([`softmodes.md`](softmodes.md) **`SM7`**), does **not** close unbounded $L^2$ BRST closure of $\Omega_{\mathrm{SM}}$ or semigroup descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$ (no indefinite Krein-metric gap on the positive-definite CAR-ghost route), does **not** give raw $e^{-\tau h}$ contraction for unprojected first-order chiral Dirac (`smPhysical96_freeDirac_unbounded_below`), does **not** imply a universal SM gap (the unbroken $U(1)_{\mathrm{em}}$ photon is provably gapless, `smMomCont_photon_ir_no_gap`), does **not** prove local 4D Wightman/OS field $O(4)$ covariance or `OS3` microcausality (`WR5`), does **not** prove `EF5` or the Clay Millennium / Osterwalder–Schrader 4D continuum Yang–Mills mass gap, records `Y4` (`HamControlsChargeOnCore`) as **REFUTED** on both QYM and SM jet cores (`not_hamControlsChargeOnCore`, `sm163_not_hamControlsChargeOnCore`), and preserves `book.tex` lines 5303–5307's obstruction against Euclidean real $4\times 4$ Majorana matrices.

```bash
# Lean 4 (timepiece — explicit targets only after WR modules are created; never bare lake build)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"
lake build Work.WickOSCompatibilityAudit
nix-shell -p python3 --run "python3 scripts/check-links"

# Cadabra2 & Rust (unfer — targeted release binaries only)
cd ../unfer
nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict
cargo test -p fock_sirk --release --test phi4_wick_os_check
bash scripts/check-non-claims
```

---

## Three continuum reference constructions

| Source | Result to reuse | Comparison to perform here |
|---|---|---|
| October Wilson Yang–Mills | For a simple group, choose a Wilson family, refine each prescribed increasing volume sequence and reconstruct a selected phase. A compact separated-test estimate controls an OPE remainder. | Fix the family, subsequence, phase and smeared insertion before testing the nested moment. Track the full mesh limit at fixed volume first. [Construction](../OpenAI-YM-20261028/Solution.lean) · [Compact estimate](../OpenAI-YM-20261028/verification/CompactCheck.lean) |
| November Wilson Yang–Mills | The existence and matching selectors have distinct statements. A `MatchedRun` carries one microscopic trajectory and an independent perturbative reference. Its correlation and ordinary OPE expansions use the run's selected refinement. `MatchedRun.realizes` recovers existence on that same run. | Use that projection to keep UV checks, Wilson moments and the phase on one witness. Compare a separated trace insertion with the same normalization. Identification with an October witness would require an additional comparison. [Matching contract](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching.lean) · [Existence proof](../OpenAI-YM-20261104/lean/Comparators/Existence/Solution.lean) |
| November massive QCD | For each positive tolerance and eventually large reference inverse coupling, a six-flavour SU(3) theory satisfies the stated calibration, Euclidean, PCAC, Ward, continuation and vacuum conditions on one scaling path. | Reuse the proof order that pays regulator-dependent comparison errors on the characters used for vacuum selection. The quark mass signals have no implication for the pure-gauge spectral edge. [Precise target](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Statement.lean) · [Closing proof](../OpenAI-QCD-20261104/proof/YM/Plata/Massive.lean) |

**Pinned sibling revisions and toolchain boundary.** All three reference archives pin **Lean 4.32.0**, while this repository pins **Lean 4.28.0**:
- `../OpenAI-YM-20261028` at `3456e5e75cf8d4cd558955a5c7638fba2d68f464` ([README](../OpenAI-YM-20261028/README.md))
- `../OpenAI-YM-20261104` at `c1bb5a5566b2bad9d593980d470439f815895317` ([README](../OpenAI-YM-20261104/README.md))
- `../OpenAI-QCD-20261104` at `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` ([Statement](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Statement.lean))

Treat all three strictly as external reference targets and interface contracts to match or port explicitly—never import them directly into the 4.28.0 build or postulate their conclusions as untracked axioms.

**How `cft_path.md` maps onto the three `../OpenAI-*` reference interfaces:**
1. *Time-slicing, slab transfer and unnormalized densities (`cft_path.md` Part I §§1–5 $\to$ **H0–H3**):* [WilsonBridge](../OpenAI-YM-20261028/WilsonBridge.lean) (`energy_eq`, `law_eq`, `moment_eq`, `smear_eq`, `fromWilson`) ties the plaquette law to the extracted table; [VolumeLimits](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/VolumeLimits.lean) (`SmoothMeshLimit`, `RepresentsTestLimits`) and [NativeLattice](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/NativeLattice.lean) (`AdmissibleLattice`, `NativeCoordinates`) enforce native lattice coordinates before volume limits; [Euclidean](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Euclidean.lean) (`Fields.gram`, `Fields.Slabs`) states reflection positivity and the Gram norm bound for prepending a time-slab word (`prepend a d p`); and [Tower](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Tower.lean) (`Run`, `Run.Carried`, `Run.Actual`) keeps full unnormalized densities with a shared positive partition mass $0 < Z$, matching `ChapterWeightedPathMeasure.lean`'s `normalized_insertion_error` and `partition_mass_of_action_event`.
2. *Operator ordering, Ward identities and stress-tensor check (`cft_path.md` Midpoint Rule $\to$ **H2, H7**):* [VacuumReconstruction](../OpenAI-YM-20261104/lean/YangMills/VacuumReconstruction.lean) (`ContinuedStress`: `wickAxis`, `minkowskiStress`, `conserved`, `implements`) and [Correlations](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/Correlations.lean) (`stressExpansion`) govern Euclidean-to-Minkowski continuation of the stress tensor, complemented in massive QCD by [Physics](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Physics.lean) (`Physics.Stress`, `Signals.PCAC`, `Signals.Masses`) and [Calibration](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Calibration.lean) (`SourceRead`, `TaperHol.Matches`).
3. *Vacuum projection, phase disintegration and symmetry breaking (`cft_path.md` Part II §§1–3 $\to$ **H5–H6**):* [Phases](../OpenAI-YM-20261104/lean/YangMills/Phases.lean) (`ObservablePhases.Law.trains`) proves that large Euclidean time separation $n \to \infty$ of cluster trains taken **after** mesh and volume limits recovers the `phaseMeasure` integral of character signatures (with `separates` distinguishing characters), while [Correlations](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/Correlations.lean) (`phaseAgreement`) shows distinct phases agree at short distances up to $r^\gamma$ ($\gamma < 4$), isolating VEV/phase selection strictly in the IR. [Wightman](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Wightman.lean) (`Vacua.Decomposes`) provides a full-support compact phase measure $\mu$ with measure-preserving `FlavorTorus` transport and $\mu$-a.e. Wightman reconstruction (`typical`), explicitly recording that ensemble vacuum selection does not prove bare-torus boundary conditions realize the selected phase; and [Massive](../OpenAI-QCD-20261104/proof/YM/Plata/Massive.lean) (`interacting_six`) enforces paying regulator-dependent comparison budgets on every character used for phase selection before closing Wightman/vacuum claims. [ChallengeSpec](../OpenAI-YM-20261028/ChallengeSpec.lean) (`Hierarchy.orderedTube`, `Hierarchy.imaginaryTimes`, `Hierarchy.Reconstructed`) and [Construction](../OpenAI-YM-20261028/Construction.lean) (`YangMills.constructed`) anchor the single-witness binding.

**First nested comparison.** Take one real, separated positive-time test on a fixed
phase. For the nested finite-slice measure write $Z=\int w\,d\mu$ and
$A=\int wF\,d\mu$. For an archive value $c$, a bound
$|\int w(F-c)\,d\mu|\le\epsilon$ and a lower bound $Z\ge z>0$ give
$|A/Z-c|\le\epsilon/z$. The new `normalized_insertion_error` proves this estimate
for integrable weights and weighted tests. `insertion_error_mono_eps` and
`insertion_error_antitone_z` record that the error bar `ε/z` grows with the residual bound and
shrinks with a stronger mass lower bound. `normalized_insertion_limit` allows a common
regulator filter when both integrals converge and the limiting mass is positive.
If the unnormalized mass decays in growing volume, rescale numerator and denominator
by the same known factor or estimate the residual relative to $Z$. The existing
upper bound on Strang mass supplies no lower bound. For $w=e^{-S}$,
`partition_mass_of_action_event` gives $Z≥μ(E)e^{-K}$ on any measurable event
where $S≤K$. Estimate the event probability along the chosen regulators. For a centered two-point
function, apply the comparison to the product and both one-point insertions on
the same state before centering; `centered_insertion_error` now carries that step out, bounding
$\langle(F-c_F)(G-c_G)\rangle_w-(c_{FG}-c_F c_G)$ by
$(\varepsilon_{FG}+|c_F|\varepsilon_G+|c_G|\varepsilon_F)/z$ with no spectral hypothesis.
To compare a nested insertion with an archive one, `normalized_insertion_diff_le` bounds their
difference by $|c_1-c_2|+\varepsilon_1/z_1+\varepsilon_2/z_2$ on two possibly different weighted
states, with no identification hypothesis beyond each mass lower bound.
[Finite-weight estimates](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean)

The product Gaussian reference now satisfies Wick's identity at every order, with
all joint coordinate cumulants of order at least three equal to zero. This gives a
free control for the moment code. For an interacting or composite insertion, compute
its weighted moments and their connected combination on the selected phase. Even
a nonlinear observable of a Gaussian can have a nonzero fourth cumulant. Matching a
single test starts the comparison. Reconstruction requires the positive-time algebra,
its OS form and the identified generator. Uniqueness across extractions and the
infrared mass gap remain open. [Reference cumulants](BookProof/OSReconstruction/GaussianChainScales.lean)

## Current continuum work order · 2026-11-26

The October archive proves existence of a Wilson family with a compatible extracted
hierarchy and the reconstruction properties in its public statement. Its quantifiers
allow choices of extraction and phase. Uniqueness of a vacuum within a reconstructed
representation leaves uniqueness across candidate continuum theories open. The
outstanding existence question here is whether the specified continuous-momentum
nested-Fock Hamiltonian and state produce that selected hierarchy.
[Existence proof](../OpenAI-YM-20261028/Solution.lean) ·
[Quantifiers](../OpenAI-YM-20261028/ChallengeSpec.lean)

1. **Compare an observable before identifying two theories.** Fix the Wilson family,
   extraction order, phase, token, test normalization and time reflection from one
   witness. Use `YangMills.moment_eq` to express
   a finite Wilson moment in archive variables, then `wilsonLimit` for its ordered
   extraction. On the nested side choose the corresponding gauge-invariant smeared
   observable and a populated stationary state. Compare the centered pair at separated
   positive times. Record a bound on their difference in the same tests as the mesh
   tends to zero and the volume grows in the archive order. The trace test includes
   its own centering and short-distance normalization. A cubic magnetic packet entry
   alone cannot realize it. Extend the comparison to a generating positive-time
   algebra before constructing an OS isometry.
   [Wilson moment identity](../OpenAI-YM-20261028/WilsonBridge.lean) ·
   [Hierarchy extraction](../OpenAI-YM-20261028/HierarchyBridge.lean) ·
   [Trace test](../OpenAI-YM-20261028/TraceBridge.lean)

2. **Keep three convergence questions distinct.** The free Mehler kernel composes
   exactly at fixed finite times. An infinite sequence of discrete transitions exists,
   and finite path measures admit a positive Strang weight and a domination estimate.
   For an interacting continuous-time measure, identify all the required cylinder
   marginals, prove convergence of the weights and identify the limiting semigroup on
   the physical form domain. A bound on a shifted SIRK solve at one regulator controls
   its numerical error. Removing the spatial and volume regulators still requires
   estimates uniform in the observable tests. Bałaban blocking and large-field bounds
   are candidates for that last step once their insertions and scale conventions match.
   [Free kernel](BookProof/ReflectionPositivity/ChapterMehlerKernelSemigroup.lean) ·
   [Discrete trajectories](BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean) ·
   [Weighted paths](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean)

3. **Transport the entire stationary space.** Given a surjective isometry intertwining
   forward semigroups, `map_stationary_space` identifies subspaces characterized by
   stationarity at all nonnegative times. `ground_projection_error_eq` then gives
   equality of the two operator norms of heat flow minus stationary projection, at
   every such time. This includes ground degeneracy. For a nonnegative self-adjoint
   relative generator this is the quantity that tests exponential decay on the ground
   complement. The older contraction estimate toward a *single vector* imposes a
   different condition on a linear semigroup. Testing it on the zero input forces
   that vector to vanish as soon as the contraction factor drops below one. A physical application requires the
   actual bridge, generator and decay bound. The three-profile mass estimate applies
   in its occupied packet sector; it provides no value for this continuum decay rate.
   [Projection transport](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean) ·
   [Generator on differentiable orbits](BookProof/OSReconstruction/ChapterGeneratorTransport.lean) ·
   [Spectral work order](softmodes.md)

For the first proposed Wilson insertion, also evaluate its nested representative
after a spatially varying colour rotation. The November 27 packet calculation
exhibits the failure of a magnetic half square computed with a constant projected
rotation. On the exact local orbit the spatial derivative of the colour angle
restores covariance. Use that identity when checking gauge invariance of a
candidate positive-time word; its agreement at one gauge representative alone
cannot establish the insertion dictionary. [Local gauge-orbit calculation](softmodes.md)

## Ultrafinitist-to-Kopperman ascent and the horizon–lattice coupling M ↔ a (2026-11-27, updated 2026-12-08)

### 1. Four-stage ascent blueprint: from `U-SMK` to Kopperman $L_{\omega_1,\omega_1}$

All active ultrafinitist continuum-ascent packets below (`U-C1`–`U-C4`, `H4`, and `C6`) now rest
**strictly on the `2M`-dimensional `±1`-commutator mirrored-tent theory** (`Fin (2 * M) → ℚ`,
`[a_M, a_M†] = ±I`, `‖tentCommMat M‖_op = 1`, `trace = 0`) formalized in
[ChapterGegenbauerCCR](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean) §6 and
[ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean) §8.
To connect the original real/complex Hashimoto–Nodera SIRK maximum-error bounds to this strictly
finite rational `U-SIRK` layer without capping scalar precision below any fixed ultrafinitist
ceiling, [ChapterSirkCrtPrecision](BookProof/Sirk/ChapterSirkCrtPrecision.lean) routes numerical
finite precision through **arbitrarily large (non-ultrafinitist) Chinese Remainder Theorem (CRT)
systems** (`CrtSystem k`, `exists_crtSystem_gt`), making real SIRK bounds explicitly depend on
`(P, S)` (`sirk_max_error_crt_explicit`, `sirk_error_le_budget_crt`) and matching Stage 0's exact
rational error up to `O(1/S)` (`real_vs_uSirk_error_diff_le`), collapsing to equality on
CRT-representable rational inputs (`real_eq_uSirk_error_of_exact_crt`).
Non-`±1`-commutator theories (`I - (2/M) N̂` in `ChapterDeformedCCR` and the `(M + 1)`-dim `-M`
sharp-ceiling `I - (M + 1) Π_M` in `ChapterGegenbauerCCR` §§3–5) are **excluded** from the active
proof plan and archived in [UltrafinitistAlternativeCCR](Book/UltrafinitistAlternativeCCR.lean);
`BitCube M` (`ChapterKrawtchoukTail`) and `MultiTail D M` (`ChapterUltrafinitistTensor`) remain
strictly finite dyadic probability and coordinate-capacity carriers, never CCR ladders.

The repository already formalizes an architectural bridge from this strictly finite,
computable dyadic theory (`BookProof/Ultrafinitism/`) through a countable dense core and a
separable Riesz–Fischer completion to the infinitary Kopperman $L_{\omega_1,\omega_1}$ / diffuse
Gaussian framework ([PaFreeHilbert](Book/PaFreeHilbert.lean),
[ChapterKopperman](BookProof/ChapterKopperman.lean)). Using that four-stage ascent as the
structural template for `cftproof.md` (`H0–H7` and `C0–C10`) clarifies which limits remove
finite-arithmetic / degree cutoffs, which limits remove physical spacetime regulators, and what
each stage can and cannot prove:

| Ascent stage | Foundation realization (`U-SMK` $\to$ Kopperman) | CFT continuum counterpart in `cftproof.md` (`H0–H7`, `C0–C10`) | Key boundary at this stage |
|---|---|---|---|
| **Stage 0: Strictly finite rational pre-limit (`2M` `±1`-commutator)** | `U-SMK_{D,M,ρ,B}` over $\mathbb{Q}$: `2M`-dimensional `±1`-commutator mirrored-tent Gegenbauer→Hermite (`Fin (2 * M) → ℚ`, `[a_M, a_M†] = ±I`, `tent_ccr_full`, `tent_ccr_involution`, `trace_tent_ccr_eq_zero`, `tentGegenbauerCommDiag_tendsto_pm_one`, `tentPoly_eq_probHermiteQ`, monotone `tentNumOp` vs. fold-back `tentCreOp_tentAnnOp_mirror`, `ChapterGegenbauerCCR` §6), dyadic probability/capacity carriers `BitCube M` / `MultiTail D M` (`ChapterKrawtchoukTail`, `ChapterUltrafinitistTensor`), `mehlerFeasEffect` (`ChapterMehlerFeasibility`), $O(m^3)$ `decideGram` (`ChapterGramPolyDecision`), Crouzeix-free `2M` `±1`-commutator `U-SIRK` (`tentNumMat`, `tentCommMat_opBound_one`, `tentShiftInvert_mirror_bound`, `tent_uSirk_*` in `ChapterUltrafinitistSirk` §8), and arbitrarily large CRT precision bridge `CrtPrecisionBudget` (`ChapterSirkCrtPrecision`: `sirk_max_error_crt_explicit`, `real_vs_uSirk_error_diff_le`, `real_eq_uSirk_error_of_exact_crt`) | Regulated finite-cutoff EFT at `(a, L, R)` with `D(a, L)` field modes, discrete time-slicing / Strang weights (**H0–H3**), and finite-order certified rational `2M` `U-SIRK` or CRT-quantized real SIRK solves at each cutoff (**H4 / C6**) | No $M\to\infty$ or $a\to 0$; physical-sector modes ($0 \le k < M$) satisfy `[a_M, a_M†] = +I` with exact `probHermiteQ` agreement, leaving $1/M$ solver tolerance, explicit $m/S$ CRT quantization term ($P = \prod m_i$ unbounded and non-ultrafinitist), $1/(M+\gamma)$ resolvent contraction and `(1+Mβ)⁻¹` Mehler damping across $M \le k < 2M$ |
| **Stage 1: Countable dense computable core** | Removing $M\to\infty$ at fixed $D$: under `ChapterGegenbauerCCR` §6 (`tentPoly_eq_probHermiteQ`, `tentCreOp_tentAnnOp_physical`, `tentNumMat_eq_tentCre_tentAnn_physical`), physical-sector grades $0 \le k < M_1$ recover the $M$-independent probabilistic Hermite pairing with `tentShiftInvert_mirror_bound` ($1/(M+\gamma)$) and `tent_mirror_mehler_suppressed` (`(1+Mβ)⁻¹`) damping $k \ge M$ (explicit `2M` physical-sector embedding `tentEmbedHorizon` with `tentPoly_bridge` / `schedule_tentPoly_bridge`, landed in `U-C2`), while `ChapterKrawtchoukTail` remains the literal $2^M$-outcome finite sample-space companion feeding $\mathbb{N}\to_0\mathbb{Q}$ (`ChapterEll2Separable`, `ChapterPaFreeCompletion`) | Fixed-volume UV refinement $a\to 0, R\to\infty$ on a countable dense generating algebra of rational-smeared positive-time words $\mathcal{A}_+^{\mathrm{dense}}$ (**C4–C5**) | Countable dense approximants give no norm-limit or OS semigroup without uniform summable/tightness bounds |
| **Stage 2: Complete separable Hilbert space** | Riesz–Fischer / Banach characterization `completeSpace_iff_summable_norm` (`ChapterRieszFischer`: `ell2_completeSpace`, `riesz_fischer_hasSum`, `completion_conservative_over_core`): Cauchy sequences $\leftrightarrow$ $\sum_n \|u_n\| < \infty$, plus closed `dΓ(A)` (`isClosed_graph_closureOp`) | Half-space OS quotient completion $\mathcal{H}_{\mathrm{OS}} = \overline{\mathcal{A}_+/\mathcal{N}}$ and cyclic nested-Fock completion (**C3e / C6 / C7–C8**), where summable RG increments $\sum_q \|S_{q+1}(F)-S_q(F)\| < \infty$ (`Convergence`) play the role of $\sum_n \|u_n\| < \infty$ | Separability lets countable words pin `OsFockBridge`, but completion alone implies neither uniqueness nor mass gap |
| **Stage 3: Infinitary Kopperman $L_{\omega_1,\omega_1}$ & diffuse Gaussian tail** | Infinite product tail $(\mathbb{R}^{\mathbb{N}}, \gamma)$ (`ChapterSolovayCoordinates`, `ChapterKopperman`, `PaFreeHilbert`): `Measure.noAtoms`, countable definability, and completeness $\neq$ logical decidability/uniqueness | Infinite-volume limit $L\to\infty$ (**H5–H7**, **C5 / C8 / C9**), `ObservablePhases.Law.trains` / `Vacua.Decomposes` phase disintegration, Kakutani orthogonality $\gamma_v \perp \gamma_0$ (`ChapterOverlapCollapse`), and separation of existence from IR mass gap (**C9**) | Infinitary continuum existence does not decide phase selection (`Wightman`), uniqueness, or an IR gap |

Reference links for Stage 0–3:
[UltrafinitistSMK](Book/UltrafinitistSMK.lean) ·
[UltrafinitistAlternativeCCR (archived non-±1 appendix)](Book/UltrafinitistAlternativeCCR.lean) ·
[Krawtchouk tail (dyadic probability carrier only)](BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean) ·
[Gegenbauer CCR §6](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean) ·
[Ultrafinitist tensor](BookProof/Ultrafinitism/ChapterUltrafinitistTensor.lean) ·
[Mehler feasibility](BookProof/Ultrafinitism/ChapterMehlerFeasibility.lean) ·
[Gram poly decision](BookProof/Ultrafinitism/ChapterGramPolyDecision.lean) ·
[Ultrafinitist SIRK §8](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean) ·
[CRT precision SIRK bridge](BookProof/Sirk/ChapterSirkCrtPrecision.lean) ·
[Separable ell2](BookProof/Definability/ChapterEll2Separable.lean) ·
[PA-free completion](BookProof/Definability/ChapterPaFreeCompletion.lean) ·
[Riesz–Fischer](BookProof/Definability/ChapterRieszFischer.lean) ·
[Solovay coordinates](BookProof/ChapterSolovayCoordinates.lean) ·
[Kopperman substrate](BookProof/ChapterKopperman.lean) ·
[PaFreeHilbert](Book/PaFreeHilbert.lean).

### 2. Horizon–lattice dictionary: relating $M$ and $a$ quantitatively

> **2026-12-19 Scope Quarantine:** Lattice spacing $a$, spatial box size $L$, and lattice site capacity $D(a, L) = c(L/a)^3$ below belong **strictly to the external Wilson/Bałaban mainstream-comparison side** (`../OpenAI-*`, `CF4`), NOT to [`book.tex`](book.tex)'s continuous nested-Fock formalism (where $\vec{k} \in \mathbb{R}^3$ and field amplitudes are already continuous and only the SIRK Krylov rank $m$, Hermite cutoff $C$, or dyadic $2M$-tent precision horizon are solver-internal parameters).

In `U-SMK_{D,M,ρ,B}`, the infinite-dimensional coordinate tail $(\mathbb{R}^{\mathbb{N}}, \gamma)$ is
replaced by `MultiTail D M` $= (\{-1,+1\}^M)^D$ with $M = 4^q = 2^{2q}$ ($q \in \mathbb{N}_+$). To
couple `U-SMK` cleanly to a regulated Euclidean field theory at lattice spacing $a$, box size $L$,
time horizon $T$, and inner occupation cutoff $R$, **keep the spatial coordinate capacity $D$ and
the per-coordinate bit/degree horizon $M$ strictly separate**:

* **Coordinate capacity $D = D(a, L)$** counts the active macroscopic field/momentum degrees of
  freedom (`MultiTail D M`): for a $3\mathrm{D}$ spatial lattice slice of physical side $L$ and
  local fibre dimension $c_{\mathrm{int}}$ ($c_{\mathrm{int}} = 24$ for $3$-space $\times$ $8$-colour
  Weyl-gauge $\mathrm{SU}(3)$), $D_{3\mathrm{D}}(a, L) = c_{\mathrm{int}}(L/a)^3$; on a $4\mathrm{D}$
  Euclidean spacetime slab of time extent $T$, $D_{4\mathrm{D}}(a, L, T) = c_{4\mathrm{D}} T L^3 / a^4$.
* **Per-coordinate degree/bit horizon $M = 4^q$** (`2M`-dim `±1`-commutator tent in
  `ChapterGegenbauerCCR` §6 and `ChapterUltrafinitistSirk` §8, paired with the finite dyadic sample
  carrier `BitCube M`) governs the dyadic Gaussian fourth-moment defect $2/M$
  (`dyadicGauss_fourth_moment`), the mirror resolvent contraction $1/(M+\gamma)$
  (`tentShiftInvert_mirror_bound`), the Mehler mirror suppression $(1+M\beta)^{-1}$
  (`tent_mirror_mehler_suppressed`), and the rational `2M` `U-SIRK` solver tolerance $1/M$
  (`tent_uSirk_converges_to_M_tol`). Crucially, in the `2M`-dimensional mirrored-tent
  Gegenbauer→Hermite formulation (`ChapterGegenbauerCCR` §6), the full commutator matrix is
  exact $\pm I$ with unit operator norm (`tent_ccr_full`, `tentCommMat_opBound_one`,
  `trace_tent_ccr_eq_zero`), physical modes $0 \le k < M$ satisfy exact `+1` CCR and `probHermiteQ`
  agreement (`tentPoly_eq_probHermiteQ`), and the Gegenbauer deformation converges pointwise at
  $O(1/\lambda)$ (`tentGegenbauerCommDiag_tendsto_pm_one`).

Fix a reference lattice scale $a_0 > 0$ and dyadic Bałaban blocking sequence $a_q = a_0\, 2^{-q}$. Two
explicit coupling regimes relate $M$ and $a$:

1. **Regime A — Baseline dyadic parity ($O(a^2)$ matching per mode).**
   Choosing the per-coordinate bit/tent horizon equal to the inverse-spacing square gives an exact
   bijection between the dyadic scale $q$, the integer Gaussian denominator $\sqrt{M} = 2^q$,
   and the dyadic RG spacing $a_q$:
   $$a(M) = \frac{a_0}{\sqrt{M}} = a_0 \cdot 2^{-q} \qquad \Longleftrightarrow \qquad M(a) = \left(\frac{a_0}{a}\right)^2 = 4^q, \qquad q = \log_2\!\left(\frac{a_0}{a}\right).$$
   Under this coupling:
   * $\sqrt{M} = 2^q = a_0 / a_q \in \mathbb{N}$, aligning `dyadicGauss q` directly with dyadic mesh
     refinement;
   * the finite dyadic fourth-moment error $2/M = 2(a_q/a_0)^2$ matches standard $O(a^2)$ Wilson/Strang
     discretization error, while the Berry–Esseen half-space error $O(1/\sqrt{M}) = O(a_q/a_0)$
     vanishes linearly in $a_q$;
   * `2M` `U-SIRK` reaches tolerance $1/M = (a_q/a_0)^2$ in only
     $m(a_q) = \lfloor \log_2 M \rfloor + 3 = 2q + 3 = 2\log_2(a_0/a_q) + 3 \ll 2M$ Krylov steps
     (`tent_uSirk_converges_to_M_tol`, logarithmic in $M$ and linear in the RG scale index $q$); and
   * by `tent_uSirk_order_mehler_feasible`, this Krylov order remains Mehler-feasible with truth value
     $\ge 1 - (2q+3)/4^q \to 1$.

   When the per-mode occupation cutoff $R(a)$ also grows slowly (e.g. $R(a) \sim \log^p(a_0/a)$ in
   small-field windows), interior physical modes ($0 \le k < M$) satisfy exact `+1` CCR and support
   clearance $R(a) + \deg(H) < M$ keeps all polynomial actions away from the mirror seam without
   needing $2R(a)/M$ bulk CCR inflation, while mirror amplitudes $M \le k < 2M$ contract by $1/(M+\gamma)$
   under `tentShiftInvert_mirror_bound` (and any finite-sphere Gegenbauer parameter $\lambda$ is
   controlled independently via `tentGegenbauerCommDiag_tendsto_pm_one`).

2. **Regime B — Mirror control & extensive local-lattice / Bałaban volume-safe coupling.**
   On the `2M`-dimensional `±1`-commutator tent space, interior physical modes ($k < M$) have exact
   `+1` commutator and the global commutator has unit norm `‖tentCommMat M‖_op = 1`, eliminating
   boundary commutator spikes across all $D(a, L)$ lattice sites. The extensive volume requirement for
   local nonlinear interactions (e.g. $\sum_x a^3 B_{ia}(x)^2$ or $\lambda \sum_x a^3 \phi(x)^4$)
   therefore reduces to enforcing interior support clearance ($R(a) + \deg(H) < M$) together with
   `tentShiftInvert_mirror_bound` ($1/(M+\gamma)$ resolvent contraction using monotone `tentNumMat`)
   and/or `tent_mirror_mehler_suppressed` (`(1 + M\beta)^{-1}` Mehler damping) across the mirror
   closure sector $M \le k < 2M$ on all $D(a, L)$ sites. When summing dyadic `BitCube M` fourth
   moments or finite-$\lambda$ sphere moments extensively over $D(a, L)$ sites (`MultiTail D M`),
   enforcing $D(a, L)\, R(a)^2 / M \lesssim (a/a_0)^2$ (or $\lambda$ in place of $M$) gives:
   $$M_{\mathrm{ext}}(a, L, R) = 4^q \ge C\, D(a, L)\, R(a)^2 \left(\frac{a_0}{a}\right)^2 \asymp \begin{cases} C\,\dfrac{L^3 a_0^2 R(a)^2}{a^5} & \text{(3D spatial slice)}, \\[8pt] C\,\dfrac{T L^3 a_0^2 R(a)^2}{a^6} & \text{(4D Euclidean slab)}, \end{cases}$$
   with inverse lattice scale
   $$a(M, L, R) \asymp \left(\frac{C\, L^3 a_0^2 R^2}{M}\right)^{1/5} \text{(3D)} \qquad \text{or} \qquad \left(\frac{C\, T L^3 a_0^2 R^2}{M}\right)^{1/6} \text{(4D)}.$$
   Even under this extensive polynomial scaling of $M$ in $L/a$, the `2M` `U-SIRK` Krylov order
   $m(M) = \lfloor\log_2 M\rfloor + 3 = O(\log(L/a) + \log R) \ll 2M$ remains logarithmic in
   inverse lattice spacing and volume and strictly feasible under `mehlerFeasEffect`.

### 3. Integration packets `U-C1`–`U-C4` connecting `U-SMK` to `H0–H7` and `C0–C10`

These four planning packets embed the $M \leftrightarrow a$ coupling cleanly into `cftproof.md`
without conflating numerical Krylov rank $m$, `2M`-tent horizon $M$, and physical cutoffs $(a, L, R)$:

* **`U-C1` (Coupled regulator schedule in `ContinuumManifest`).** **Landed 2026-12-06**, §6 of
  [ContinuumManifest](BookProof/OSReconstruction/ContinuumManifest.lean).  `HorizonSchedule`
  carries the finite horizon schedule `(a_q, L, R_q, D_q, M_q, m_q)` on the
  `2M_q`-dimensional `±1`-commutator tent space with $a_q = a_0 2^{-q}$, $M_q = 4^q$ and
  $m_q = \lfloor \log_2 M_q \rfloor + 3$, exposed as `toCutoff` / `toSolver`.  The coupled
  statements are `regimeA_coupling` ($a_q^2 M_q = a_0^2$), `krylovOrder_eq_two_q_add_three`,
  `krylovOrder_lt_two_horizon` ($m_q \ll 2 M_q$), `horizon_commutator_unitNorm`
  ($\| [a_M, a_M^\dagger] \|_{\mathrm{op}} = 1$) and `schedule_mehler_feasible`.  Both C0
  controls are re-proved at schedule level: `solver_never_refines_cutoff` (changing $m_q$ alone
  never refines $a_q$ or $L$) and `horizon_unique_of_cutoff_fixed` (changing $M_q$ alone at
  fixed $(a_q, L, R_q)$ is the same regulated Gaussian slice, not a second schedule).
  **Extended 2026-12-08 (§6b, `CrtPrecisionBudget`):** `crt_precision_not_continuum` proves that
  enlarging arbitrarily large CRT scale $S$ or dynamic range $P$ stays strictly on `SolverBudget`
  without changing $(a_q, L, R_q)$; setting `HorizonSchedule.dyadicCrtScale` ($S_q = m_q M_q$)
  matches the CRT rounding error $m_q / S_q$ to $1/M_q$ (`dyadicCrt_round_eq_inv_horizon`), while
  `exists_crtSystem_for_envelope` and `exists_crt_precision_refinement` supply wraparound-free
  residue systems (`2 S B + 1 < P`) for every schedule and tolerance $\varepsilon > 0$.
* **`U-C2` (Stage 0 $\to$ Stage 1 `2M`-tent Gegenbauer-to-Hermite bridge along $M(a)$). Landed
  2026-12-06**, §7 of [ContinuumManifest](BookProof/OSReconstruction/ContinuumManifest.lean):
  `tentNumMat_mulVec_tentEmbedHorizon` / `tentCommMat_mulVec_tentEmbedHorizon` /
  `tentShiftInvert_mulVec_tentEmbedHorizon` (on §7's `tentEmbedHorizon`), `tentPoly_bridge` /
  `tentNormSq_bridge`, `horizon_mono` / `spacing_antitone` / `schedule_tentPoly_bridge` /
  `schedule_physical_commutator_near_one`, `tentShiftInvert_support_bound`.  The packet bridges
  `ChapterGegenbauerCCR` §6 (`tent_ccr_full`, `tentGegenbauerCommDiag_tendsto_pm_one`,
  `tentPoly_eq_probHermiteQ`, `tentCreOp_tentAnnOp_physical`, `tent_mirror_mehler_suppressed`) and
  `ChapterUltrafinitistSirk` §8 (`tentNumMat`, `tentShiftInvert_mirror_bound`), paired with finite
  dyadic probability moments in `ChapterKrawtchoukTail` and an explicit `2M` physical-sector
  horizon-embedding intertwiner (`M_1 \le M_2` on $0 \le k < M_1$), quantitatively to `H1` / `C1`
  ([ChapterMehlerTransitionDensity](BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean),
  [ChapterHermiteProductBasis](BookProof/Toolbox/ChapterHermiteProductBasis.lean)), and proves that on
  interior modes ($0 \le k < M$) the commutator is $+I$, `probHermiteQ` matches identically,
  Gegenbauer convergence is $O(1/\lambda)$, and mirror modes ($M \le k < 2M$) contract by
  $1/(M+\gamma)$ under `tentShiftInvert_mirror_bound`.
* **`U-C3` (Stage 1 $\to$ Stage 2 summable Cauchy-increment factorization in `C3e` / `C6`).
  Landed 2026-12-06**, §7b of
  [ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean):
  `uSirk_horizon_tolerance_as_budget`, `uSirk_dyadic_inv_interval_bound`,
  `uSirk_dyadic_error_interval_bound`, `uSirk_epsilon_dyadic_bound`, `abs_sub_le_sum_Ico`,
  `uSirk_c6_increment_split`, `uSirk_c6_cauchy_increment_bound`,
  `tent_uSirk_c6_cauchy_increment_bound`.  It substitutes
  `uSirk_horizon_total_tolerance` and the **proved** `2M` `±1`-commutator & dyadic
  telescoping theorems ([ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean):
  `uSirk_dyadic_order_eq`, `uSirk_dyadic_inv_sum_eq`, `uSirk_dyadic_error_sum_bound`,
  `uSirk_c6_telescoping_bound`, **`tent_uSirk_c6_bound`**, and `uSirk_fullSpace_block_bound`)
  into `C6`'s scale-by-scale Cauchy certificate
  $$|S_{q+1}(F) - S_q(F)| \le |\widehat{S}_{q+1}(F) - \widehat{S}_q(F)| + \varepsilon_{q+1}(F) + \varepsilon_q(F).$$
  At dyadic scales $M_q = 4^{q+2}$ and $m_q = \lfloor\log_2 M_q\rfloor + 3 = 2q + 7$
  (`uSirk_dyadic_order_eq`), `uSirk_c6_telescoping_bound` and `tent_uSirk_c6_bound`
  **prove** that the solver-side remainder sum obeys $\sum_{q < n} (\varepsilon_{q+1} +
  \varepsilon_q) \le 1/6$ on the `2M`-dimensional `±1`-commutator tent space (`C_hor = 0` on
  physical modes, `‖C‖_op = 1`; $\le (1 + C_{\mathrm{hor}})/6$ in general) uniformly in $n$. This
  discharges the solver-summability half of `C6` and isolates the remaining Riesz–Fischer /
  [BalabanRG/Convergence](BookProof/BalabanRG/Convergence.lean) obligation cleanly to the physical
  multiscale increment $|\widehat{S}_{q+1}(F) - \widehat{S}_q(F)|$ (**C3b–C3d**) before OS/GNS
  completion (**C7–C8**).  The physical half is now named as
  `BookProof.BalabanRG.C6Certificate` (fields `physical`, `solver`, `physical_summable`,
  `solver_summable`, and the scale-by-scale `bound`), with `C6Certificate.summable_increments`,
  `C6Certificate.has_limit`, `C6Certificate.cauchy` and
  `c6Certificate_of_geometric` (geometric physical envelope $C r^q$) turning it into the
  Phase-2 limit `balaban_rg_convergence_of_c6`; `psiSeq_has_limit` / `psiSeq_cauchy` are now
  stated for any complete normed additive group.
  (**Landed 2026-12-06e; CRT extension landed 2026-12-08:** `C6CrtCertificate` adds an explicit
  summable CRT finite-precision remainder `m_{q+1}/S_{q+1} + m_q/S_q`, collapsed via
  `toC6Certificate`, while `dyadic_crt_remainder_summable` discharges summability whenever
  $m_q \le S_q / 4^q$ and `fixed_crt_scale_not_summable` rules out fixed scale $S$ across scales.)
* **`U-C4` (Stage 2 $\to$ Stage 3 strict limit order and Kopperman boundary).** Preserve the fourfold
  limit hierarchy corresponding to Stages 0 $\to$ 3:
  1. Krylov order $m_q = \lfloor\log_2 M_q\rfloor + 3 \ll 2 M_q$ and arbitrarily large CRT
     precision $(P_q, S_q)$ (always sub-horizon, Mehler-feasible, and strictly inside Stage 0's
     `SolverBudget` — refining CRT precision never refines $(a_q, L, R_q)$);
  2. UV/occupation refinement $(a_q \to 0,\; R_q \to \infty,\; M_q = M(a_q, L, R_q) \to \infty)$ at fixed
     spatial volume $L$ on the countable rational smeared algebra (`Stage 1` $\to$ `Stage 2`);
  3. Infinite-volume limit $L \to \infty$ ($D(a, L) \to \infty$) **before** external source removal
     $J \to 0^+$ (**H5–H6**); and
  4. Phase disintegration and OS reconstruction (`Stage 3`), maintaining the explicit honesty
     boundary from [PaFreeHilbert](Book/PaFreeHilbert.lean) and **C9** that Hilbert-space
     completeness / continuum existence settles neither uniqueness across phases nor an IR mass gap.

  **Landed 2026-12-06e** in `ContinuumManifest` §8: `AscentStage` + `rank` name the five stages
  through `rank_injective` and the four strict inequalities `solver_lt_uv`, `uv_lt_volume`,
  `volume_lt_source`, `source_lt_os`; `strict_limit_order` conjoins them with
  `krylovOrder_lt_two_horizon` for every `HorizonSchedule`.  Stage 2 is proved to be a genuine
  UV refinement: `exists_horizon_gt` (`A < 4^q`), `exists_spacing_lt` (`a₀ / 2^q < ε`) and
  `exists_schedule_uv` (one `q` does both, via `M_q = (a₀/a_q)²`).  The quantitative
  non-commutation behind the volume/source order is the existing H6
  `BookProof.ExternalSourceLimitOrder.limit_order_noncommute`, cited rather than re-proved.
  The Kopperman / **C9** boundary is `phase_unique_not_forced`, `irMassGap_not_forced` and
  `existence_settles_neither`: `Prop`-level witnesses that completion and OS reconstruction do
  not decide uniqueness or an IR gap.  Boundary: these are order/boundary statements, not a
  construction of the interacting continuum measure.

## Path-integral–Hamiltonian equivalence in the nested Fock / Mehler / SIRK formalism (2026-11-24, updated 2026-11-28)

**Strategy update.** This section updates the forward execution plan to follow the two-part
Hamiltonian-to-path-integral equivalence strategy of [cft_path.md](cft_path.md), adapted to the
nested Fock-space, Mehler-coordinate and SIRK formalism of [book.tex](book.tex) and the existing
`BookProof` corpus, and anchored to the three continuum reference constructions above
(`../OpenAI-YM-20261028`, `../OpenAI-YM-20261104`, `../OpenAI-QCD-20261104`). It
complements—rather than discards—the Bałaban/October-archive continuum-limit programme (**C0–C10**
and the 2026-11-24 work order below): **H0–H6** construct the regulated Hamiltonian
$\leftrightarrow$ Euclidean path-integral bridge, its SIRK certification and its broken-phase
vacuum-projection control directly from $H_\sigma = d\Gamma(h_\sigma)$, while **H7 / C3–C9**
handle UV/IR cutoff removal, three-archive compatibility, OS reconstruction and spectral gap
transfer. No Lean compilation, proof replay or numerical run is performed by this planning update.

### Why the textbook derivation must be adapted to this formalism

[cft_path.md](cft_path.md) lays out two classical pillars:
(I) time-slicing $e^{-i\hat{H}T/\hbar}$ (or its Euclidean Wick-rotated semigroup $e^{-T\hat{H}}$)
via the Lie–Trotter product formula, inserting complete sets of position and momentum eigenstates
$|q_j\rangle, |p_j\rangle$, integrating out the Gaussian momentum variables, taking $N \to \infty$
with midpoint/Weyl ordering for position–momentum cross-terms; and
(II) projecting onto vacuum expectation values by Euclidean damping $e^{-T\hat{H}}$ at
$\tau = \pm T$, which **fails** in infinite spatial volume $V_3 \to \infty$ whenever the true
vacuum has a non-zero VEV ($\langle\Omega_v|\phi=0\rangle \propto e^{-c v^2 V_3} \to 0$) unless
equivalence is restored by shifting the field ($\phi = v + h$) or by adding an external source $J$
with the strict limit order $V_3 \to \infty$ **before** $J \to 0^+$.

Adapting both pillars honestly to [book.tex](book.tex), `BookProof` and the `../OpenAI-*`
continuum contracts enforces five structural rules:

1. **Euclidean Feynman–Kac, not a $\sigma$-additive Minkowski path measure.**
   [book.tex](book.tex) explicitly rejects the oscillatory Minkowski Feynman path integral as a
   $\sigma$-additive measure ("not an integral", §*Quantization due to time-evolution*), while
   identifying imaginary-time evolution with a Wiener/Markov stochastic process (§*Reconstructing
   the classical trajectory*) and introducing continuous time-slicing through infinitesimal
   timepiece intervals (§*Statistical Source Field Theory*). Accordingly, the equivalence target
   is the **Euclidean semigroup** $e^{-\tau K_\sigma}$ ($\tau \ge 0$) and its Feynman–Kac /
   Mehler path measure, matching the positive-time Euclidean slabs and ordered imaginary-time tubes
   of [Euclidean](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Euclidean.lean)
   and [ChallengeSpec](../OpenAI-YM-20261028/ChallengeSpec.lean), with real-time unitarity
   recovered after identifying the self-adjoint generator (preserving the 2026-11-08
   forward-semigroup correction below).
2. **Time-slicing acts on the *inner* Hamiltonian $h_\sigma$ under $e^{-\tau d\Gamma(h_\sigma)} = \Gamma(e^{-\tau h_\sigma})$.**
   In [book.tex](book.tex) (§*Free field parametrization in Statistical Field Theory*, §*Pure
   SU(3) Yang-Mills theory*) and [ContinuumManifest](BookProof/OSReconstruction/ContinuumManifest.lean),
   the regulated Hamiltonian is outer-quadratic and number-conserving:
   $$H_\sigma = d\Gamma(h_\sigma) = \sum_{ij} \langle e_i, h_\sigma e_j \rangle\, C^\dagger(e_i) A(e_j),$$
   with all interactions living inside the **inner** operator $h_\sigma$. On the empty outer vacuum
   $\Omega_{\text{out}}$, $H_\sigma \Omega_{\text{out}} = 0$ identically; physical observables
   (normalized number-density propositions at resolved spatial supports) act on a **populated
   spatial prior / cyclic initial state** $\Psi_{\text{info}}$ (or $\omega_{\text{info}}$), with
   one outer particle per informed spatial point ([softmodes.md](softmodes.md),
   [ObservablePrior](BookProof/OSReconstruction/ObservablePrior.lean),
   [ContinuumPrior](BookProof/OSReconstruction/ContinuumPrior.lean)).
3. **Mehler/Hermite kernels replace flat $|q\rangle, |p\rangle$ eigenstates.**
   Non-normalizable $|q\rangle, |p\rangle$ eigenstates and divergent Lebesgue prefactors
   $(m/2\pi\epsilon)^{N/2}\prod dq_j$ are replaced by the unitary Mehler bridge
   $U f = \gamma^{1/2} f : L^2(\gamma) \to L^2(dx)$
   ([ChapterYangMillsMehlerBridge](BookProof/Qym/ChapterYangMillsMehlerBridge.lean)), the
   orthonormal Hermite basis ([ChapterHermiteFunctions](BookProof/Toolbox/ChapterHermiteFunctions.lean),
   [ChapterHermiteProductBasis](BookProof/Toolbox/ChapterHermiteProductBasis.lean)), and the
   normalized Markovian Mehler transition kernel $K_\rho$ ($\rho = e^{-\epsilon}$,
   [MehlerEigenfunction](BookProof/MCMC/MehlerEigenfunction.lean),
   [ChapterMehlerTransitionDensity](BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean)).
4. **SIRK complements Trotter rather than competing with it.**
   [ChapterSirkSingleTimeShift](BookProof/Sirk/ChapterSirkSingleTimeShift.lean) proves that SIRK
   evaluates the propagator at a **single finite time** using only the bounded shift-invert
   resolvent $(K_\sigma + \gamma)^{-1}$—with **no time discretization and no Trotter splitting**—and
   [ChapterHashimotoShiftInvert](BookProof/Sirk/ChapterHashimotoShiftInvert.lean) proves the
   Galerkin shift-invert limit selects the Friedrichs extension (`hashimoto_shiftInvert_selects_friedrichs`).
   Trotter / Mehler time-slicing therefore supplies the *analytic equivalence* to the Euclidean
   Feynman–Kac measure and reflection positivity, while SIRK supplies *time-discretization-free
   numerical/certified evaluation* and domain selection at fixed cutoffs $(a, L, R)$.
5. **Elitzur's theorem separates gauge symmetry from global/scalar SSB, and a single witness governs phase selection.**
   [book.tex](book.tex) (§*Gauge-variant gaussian measure and the phase diagram*, §*Spontaneous
   symmetry breaking*) and [ChapterGaugeVariantVanishing](BookProof/ChapterGaugeVariantVanishing.lean)
   (`no_spontaneous_gauge_symmetry_breaking`) establish that local/global *gauge* symmetry is never
   spontaneously broken in gauge-invariant expectations, whereas gauge-variant Gaussian reference
   measures and non-invariant cyclic initial states are mathematically valid. The VEV overlap
   catastrophe of [cft_path.md](cft_path.md) applies directly to **global/scalar SSB** (the Higgs
   multiplet of [ChapterSmHiggsVacuum](BookProof/ChapterSmHiggsVacuum.lean) and the $\phi^4$ double
   well of [ChapterScalarMehler](BookProof/Phi4/ChapterScalarMehler.lean)) and to any shifted
   Mehler reference measure $\gamma_v \perp \gamma_0$ in infinite volume; across the three
   continuum archives ([Phases](../OpenAI-YM-20261104/lean/YangMills/Phases.lean),
   [Wightman](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Wightman.lean)),
   phase/vacuum selection is an IR limit taken on one fixed family/witness after UV refinement.

---

### H0 — Inner/outer semigroup factorization and reference-state contract

*Adapts [cft_path.md](cft_path.md) §1 (Setup) to $H_\sigma = d\Gamma(h_\sigma)$.*

* **Bind the operator split and single-witness discipline.** Extend `NestedSpec` in
  [ContinuumManifest](BookProof/OSReconstruction/ContinuumManifest.lean) so the specified inner
  Hamiltonian carries an explicit decomposition $h_\sigma = h_{0,\sigma} + V_\sigma$ on a common
  core, where $h_{0,\sigma} \ge 0$ is the Mehler/Dirichlet reference kinetic operator and
  $V_\sigma$ is the interaction (magnetic curvature $B_{ia}^2$ in Weyl-gauge QYM, Higgs/$\phi^4$
  potential, or gauge-covariant matter/vielbein couplings). Retain the exact invariant
  $h_\sigma + cI \mapsto H_\sigma + c N_{\text{out}}$ (`finalHamiltonian_shift`,
  `shift_changes_model`), the separation of physical cutoffs $(a, L, R)$ from solver budget
  $(m, q, \text{precision})$ (`krylov_not_continuum`), and single-witness binding matching
  [WilsonBridge](../OpenAI-YM-20261028/WilsonBridge.lean),
  [PerturbativeMatching](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching.lean)
  (`MatchedRun.realizes`), and [Tower](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Tower.lean) (`Run.Actual`).
* **Close the QYM/QCD/EW/SM Gauss/BRST domain and local gauge-orbit checks.** The earlier
  jet-core `HamControlsChargeOnCore` / `hamClosure_comm_gaussClosure_core_seq` route
  ([ChapterYangMillsGaussHamiltonianDomain](BookProof/Qym/ChapterYangMillsGaussHamiltonianDomain.lean))
  was **refuted** on both QYM and SM jet cores (`not_hamControlsChargeOnCore`,
  `sm163_not_hamControlsChargeOnCore`) and superseded by the 4-stage positive-definite CAR-ghost
  Weyl+Coulomb BRST + $A_\parallel$-diagonal ladder
  ([ChapterYangMillsLongitudinalBrstDensity](BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean),
  [ChapterQcdWeylBrstDensity](BookProof/Sm/ChapterQcdWeylBrstDensity.lean),
  [ChapterEwWeylBrstDensity](BookProof/Sm/ChapterEwWeylBrstDensity.lean),
  [ChapterSm1GenWeylBrstDensity](BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean)). The exact open
  analytical target is unbounded $L^2$ closure of $\Omega$, semigroup descent onto
  $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$, and outer graded-Fock lift (with zero
  indefinite Krein-metric obstruction). Retain local colour-rotation covariance checks
  (`softmodes.md`) before matching Wilson insertions.
* **Factorize the outer Euclidean semigroup.**
  [ChapterOuterSemigroupFactorization](BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean)
  already proves core-level factorization of the Stone unitary flow on each $N$-particle sector
  (`sector_flow_is_tensor_power`, `fockOrbit_zero_sector`). Lift this to the unbounded
  Euclidean heat semigroup on $L^2$:
  $$e^{-\tau d\Gamma(h_\sigma)}\big|_{\mathcal F^{(N)}_{\text{out}}} = \big(e^{-\tau h_\sigma}\big)^{\otimes N} \qquad (\tau \ge 0),$$
  so $N$-point Euclidean evolution of a populated prior $\Psi_{\text{info}}$ reduces to the inner
  semigroup $e^{-\tau h_\sigma}$ on each informed spatial factor, while
  $e^{-\tau d\Gamma(h_\sigma)} \Omega_{\text{out}} = \Omega_{\text{out}}$ remains empty.
* **Acceptance:** a `sorry`-free $L^2$ heat-semigroup sector-factorization theorem tying
  `NestedSpec.finalHamiltonian` and `NestedSpec.relativeGenerator` to $\Gamma(e^{-\tau h_\sigma})$,
  joint-core domain compatibility with the closed Gauss charge, and a negative control confirming
  that $\Omega_{\text{out}}$ gives trivial expectations for number-density observables.

### H1 — Mehler/Hermite representation and the free Euclidean transition kernel

*Adapts [cft_path.md](cft_path.md) §§2 & 4 (Position/momentum resolutions of identity and Gaussian momentum integration).*

* **Use the Mehler bridge as the canonical chart.** Build on
  [ChapterYangMillsMehlerBridge](BookProof/Qym/ChapterYangMillsMehlerBridge.lean)
  (`conj_deriv`: $U\partial U^{-1} = \partial + x/2$; `conj_dirichlet`:
  $U(-\partial^2 + x\partial)U^{-1} = -\partial^2 + x^2/4 - 1/2$; `conj_mult`: $UVU^{-1} = V$)
  and its multi-coordinate Hermite basis
  ([ChapterHermiteProductBasis](BookProof/Toolbox/ChapterHermiteProductBasis.lean)).
* **Extend the landed 1D Mehler density to finite mode products with detailed balance.**
  [ChapterMehlerTransitionDensity](BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean)
  defines the one-dimensional Lebesgue-normalized kernel
  $K_\rho(x, z) = (\sqrt{\pi(1-\rho^2)})^{-1} \exp(-(z - \rho x)^2/(1-\rho^2))$ ($\rho^2 < 1$),
  matching `MehlerEigenfunction.mehlerOp` and `FeynmanKac.freeTransferKernel` (at stiffness
  $2/(1-\rho^2)$ and drift $\rho x$), and
  [ChapterMehlerKernelSemigroup](BookProof/ReflectionPositivity/ChapterMehlerKernelSemigroup.lean)
  proves exact Gaussian convolution $\int K_\rho(x, z) K_\sigma(z, y)\,dz = K_{\rho\sigma}(x, y)$.
  Because the stationary slice $K_0(x, z) = \pi^{-1/2} e^{-z^2}$ is independent of $x$ against
  Lebesgue measure, it is not yet symmetric in $(x, z)$. Next, pass to the **finite mode-product
  kernel** in the stationary Gaussian $\gamma(dy)$ convention:
  $$(e^{-\epsilon h_0} f)(x) = (T_{e^{-\epsilon}} f)(x) = \int \tilde{K}_\epsilon(x, y)\, f(y)\, \gamma(dy),$$
  with $\tilde{K}_\epsilon(x, y) > 0$, detailed-balance symmetry $\tilde{K}_\epsilon(x, y) = \tilde{K}_\epsilon(y, x)$,
  semigroup composition and $\gamma$-preservation $\int \tilde{K}_\epsilon(x, y)\,\gamma(dy) = 1$.
* **Bridge to 4D Gaussian controls and archive stencil calibration.** Calibrate the two-slice
  covariance against [GaussianMehlerControl](BookProof/OSReconstruction/GaussianMehlerControl.lean)
  and [EuclideanMehlerCalibration](BookProof/OSReconstruction/EuclideanMehlerCalibration.lean),
  and align physical field normalization conventions with `SourceRead` / `TaperHol.Matches` in
  [Calibration](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Calibration.lean)
  and `NativeCoordinates` in
  [NativeLattice](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/NativeLattice.lean).
* **Acceptance:** explicit closed-form Mehler kernel theorem on finite mode products with
  detailed balance in the stationary $\gamma$ measure, Chapman–Kolmogorov identity and
  positivity, eliminating flat-space normalization divergences.

### H2 — Euclidean Lie–Trotter product formula and midpoint/Weyl ordering

*Adapts [cft_path.md](cft_path.md) §3 (Trotter approximation) and the Note on Operator Ordering (Midpoint Rule).*

* **Formalize the Euclidean Lie–Trotter product formula.** The Lean corpus has the
  *Trotter–Kato resolvent-to-flow approximation theorem*
  ([ChapterSirkTrotterKato](BookProof/Sirk/ChapterSirkTrotterKato.lean)) and the exact
  Heisenberg/BCH Strang midpoint cancellation
  ([ChapterSymmetricTimeStepOrdering](BookProof/ChapterSymmetricTimeStepOrdering.lean)), **not**
  an operator-norm or unbounded Lie–Trotter product formula. Build it in two stages:
  1. *Finite-dimensional / bounded stage:* for bounded (or Hermite-truncated) operators $A, B$,
     prove $\|(e^{-\frac{T}{N}A} e^{-\frac{T}{N}B})^N - e^{-T(A+B)}\| = \mathcal{O}(T^2/N)$
     (and the symmetric Strang splitting $e^{-\frac{\epsilon}{2}V} e^{-\epsilon h_0} e^{-\frac{\epsilon}{2}V}$
     for $\mathcal{O}(T^3/N^2)$ and exact slice self-adjointness).
  2. *Unbounded nonnegative self-adjoint stage:* for $h_0 \ge 0$ and $V \ge 0$ (or $h_0$-form-bounded
     with relative bound $< 1$) on a common core, prove strong convergence
     $$(e^{-\frac{T}{N}h_0} e^{-\frac{T}{N}V})^N \psi \xrightarrow{N\to\infty} e^{-T(h_0 \dot{+} V)} \psi$$
     using the nonnegative semigroup machinery of
     [ChapterNonnegSemigroup](BookProof/ChapterNonnegSemigroup.lean) and Chernoff's product
     formula.
* **Enforce the midpoint / Weyl operator-ordering gate and continuum stress check.**
  * When $h_\sigma = h_{0,\sigma} + V_\sigma(q)$ has **no** first-order position–momentum
    cross-terms (e.g. pure Weyl-gauge QYM $h_W = -\frac{1}{2}\pi_a^i\pi_a^i - \frac{1}{2}B_{ia}^2$
    where the electric kinetic operator is purely quadratic in $\pi$ and $B_{ia}$ depends on $A$
    and spatial momentum convolutions, or pure $\phi^4$/Higgs scalar potentials), endpoint and
    Strang/midpoint splittings agree in the $N \to \infty$ limit.
  * When cross-terms appear—gauge-covariant matter kinetic terms $(p - eA(q))^2$, curved-space /
    QG vielbein kinetic operators, or non-constant field-space metrics—$\Delta q \sim \sqrt{\epsilon}$
    produces an $\mathcal{O}(\epsilon)$ ambiguity that survives $N\epsilon = T$. Require **midpoint
    discretization** $\bar{q}_j = \frac{1}{2}(q_{j+1} + q_j)$ (Stratonovich / Weyl ordering),
    connecting to [book.tex](book.tex) §*Quadratic Ordering* & §*Quantization due to time evolution*,
    [ChapterQuantizationWeyl](BookProof/ChapterQuantizationWeyl.lean) and
    [ChapterSymmetricTimeStepOrdering](BookProof/ChapterSymmetricTimeStepOrdering.lean). Keep Weyl
    ordering (which preserves operator exponentials in Trotter products) explicitly distinct from
    [book.tex](book.tex)'s Quadratic Ordering (which enforces number conservation and zero
    $\Omega_{\text{out}}$ expectation), and verify that operator-ordering prescriptions preserve
    the Euclidean-to-Minkowski stress Ward identities (`ContinuedStress`, `stressExpansion` in
    [VacuumReconstruction](../OpenAI-YM-20261104/lean/YangMills/VacuumReconstruction.lean) and
    [Correlations](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/Correlations.lean);
    `Physics.Stress` in
    [Physics](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Physics.lean)).
* **Acceptance:** a `sorry`-free Lie–Trotter theorem (bounded + unbounded nonnegative form-sum
  version) complementing the landed Heisenberg Strang cancellation, plus verification that
  cross-term discretization satisfies the target stress Ward/conservation relations.

### H3 — Time-sliced Mehler Feynman–Kac representation, unnormalized weights and reflection positivity

*Adapts [cft_path.md](cft_path.md) §§4–5 (Configuration-space path integral and $N\to\infty$ continuum-time limit).*

* **Time-sliced Markov path measure and unnormalized partition budget.** Finite $N$-slice
  probability measures (`pathMeasure_univ`), projective last-slice consistency
  (`pathMeasure_marginal`), an infinite discrete-time Mehler trajectory measure via Ionescu–Tulcea
  (`mehlerPathMeasure`), and Strang potential bounds (`strangWeight_le_of_floor`,
  `weighted_pathMeasure_le`) are now landed
  ([ChapterFinitePathMeasure](BookProof/OSReconstruction/ChapterFinitePathMeasure.lean),
  [ChapterPathMeasureInduction](BookProof/OSReconstruction/ChapterPathMeasureInduction.lean),
  [ChapterPathMeasureMarginal](BookProof/OSReconstruction/ChapterPathMeasureMarginal.lean),
  [ChapterMehlerTrajMeasure](BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean),
  [ChapterWeightedPathMeasure](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean),
  [ChapterContinuousTimeWeight](BookProof/OSReconstruction/ChapterContinuousTimeWeight.lean)),
  alongside exact all-order cumulants vanishing at order $\ge 3$ for the free reference law
  ([GaussianChainScales](BookProof/OSReconstruction/GaussianChainScales.lean)). Because an upper
  Strang mass bound supplies no lower bound on the partition function $Z = \int w\,d\mu$, adopt
  the unnormalized density discipline of
  [Tower](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Tower.lean)
  (`Run.Actual`, `0 < Z`) via `partition_mass_of_action_event` ($Z \ge \mu(E) e^{-K}$ where
  $S \le K$ on $E$) and `normalized_insertion_error` / `normalized_insertion_limit` in
  [ChapterWeightedPathMeasure](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean).
* **Continuous-time limit ($N \to \infty$ at fixed spatial cutoffs $(a, L, R)$).** Identify all
  finite cylinder marginals of `mehlerPathMeasure` with `pathMeasure`, attach the interacting
  Strang-symmetrized weight $\exp(-\frac{\epsilon}{2}V_\sigma(q_0) - \epsilon\sum_{j=1}^{N-1} V_\sigma(q_j) - \frac{\epsilon}{2}V_\sigma(q_N))$
  (or midpoint weight when cross-terms are present), and pass $N \to \infty$ via H2 to identify
  the inner matrix elements and ordered multi-time moments
  ([EuclideanMomentHierarchy](BookProof/OSReconstruction/EuclideanMomentHierarchy.lean):
  `euclidWord`, `euclidMoment`, `twoPoint`) with the Mehler/Ornstein–Uhlenbeck Feynman–Kac
  expectation:
  $$\langle \psi_b, e^{-T h_\sigma} \psi_a \rangle = \mathbb{E}_{\text{OU/Mehler}}\!\left[\overline{\psi_b}(X_T)\,\psi_a(X_0)\,\exp\!\left(-\int_0^T V_\sigma(X_s)\,ds\right)\right],$$
  comparing against `SmoothMeshLimit` / `RepresentsTestLimits` in
  [VolumeLimits](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/VolumeLimits.lean).
* **Regulator reflection positivity and slab bounds.** Lift one-slice reflection positivity
  ([ChapterMehlerSliceReflectionPositivity](BookProof/ReflectionPositivity/ChapterMehlerSliceReflectionPositivity.lean):
  `fkOSForm_eq_kernel_square`) to the interacting Strang-symmetric $N$-slice path measure and its
  $N \to \infty$ limit (`fk_reflectionPositive` in
  [FeynmanKac](BookProof/ReflectionPositivity/FeynmanKac.lean),
  [HalfSpaceSplit](BookProof/ReflectionPositivity/HalfSpaceSplit.lean),
  [GaussianMehlerCylinderRP](BookProof/OSReconstruction/GaussianMehlerCylinderRP.lean)), and
  establish the `Fields.Slabs` Gram norm bound for prepending positive-time slab words
  (`prepend a d p`, matching
  [Euclidean](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Euclidean.lean)).
* **Acceptance:** full finite-marginal identification of `mehlerPathMeasure`, $Z \ge z > 0$
  lower-bound control for normalized insertions, the continuum-time interacting Feynman–Kac
  identity without spatial lattice parameters $(a,L)$, and derived positive-time reflection
  positivity with slab Gram bounds.

#### H3 revised proof plan · 2026-12-30

The H3 target is the rest-frame four-dimensional Euclidean Schwinger theory built directly from the continuous nested-Fock/Mehler operator $h$ on $L^2(\mathbb R^3_k\times\mathbb R^d_\phi)$ with the 3-momentum constraint. The full object, exact definitions and proof gates are in the 2026-12-30 section above (`EF1`–`EF5`). This block replaces the earlier slice backlog and the fixed lattice-regulator acceptance text.

**H3 completion package.** At the stated form-domain hypotheses and a translation-invariant physical state $\omega$:

1. the inner Mehler Hamiltonian $h$ and its outer semigroup $e^{-\tau d\Gamma(h)}$ exist as self-adjoint semigroups, commute with spatial translations, and restrict to tensor powers on finite outer particle sectors (`EF1`);
2. the free 4D Euclidean Gaussian field has the exact momentum-space Mehler covariance, tempered cylinder law, $O(4)$ covariance and OS positivity (`EF2`);
3. the interacting ordered-word hierarchy $S_n^\omega$ is well defined, satisfies time/space translation covariance and total-momentum conservation $\sum_j k_j=0$, and agrees with the operator transfer identity on every ordered time slab (`EF3`);
4. $S_n^\omega$ satisfies the rest-frame OS package: OS0 analyticity/temperedness, OS1 $E(3)\times\mathbb Z_2^\Theta\times\mathbb R_\tau$ covariance, OS2 reflection positivity and the slab Gram bound, and rest-frame OS3 equal-time Bose/graded symmetry and adjoint reversal (lifting via Wigner–Mackey induction to unitary Poincaré covariance and $P^0 > |\vec{P}|$ on the timelike $P^2 > 0$ sector, while keeping local 4D $O(4)$ and spacelike microcausality separate under `WR5`); OS4 clustering remains conditional on a spectral gap (`EF4`);
5. the 4D interacting continuum limit is recorded separately as `EF5`, with its uniform domination, renormalization and tightness hypotheses explicit. It is not hidden inside the fixed-regulator identities.

Existing finite-$N$ path-measure and slice modules are supporting representations only. They do not close H3 and are not counted as progress toward the 4D Euclidean theorem. No primary definition in this plan uses a spatial lattice spacing $a$ or a spatial box $L$.

**Status against the EF gates (2026-12-30).** The P0–P3 text below is a historical path-measure log. It supplies supporting inputs; it does not close any `EF` gate. The current proved-input list is §C. In short: the free continuum bridge exists (`positivePathMeasure_exists`, `positivePathMeasure_isProbability`, `positivePathMeasure_cylinder` in `ChapterPathMeasureDyadic`); the finite-$N$ endpoint Strang transfer identity is proved in `ChapterStrangTransfer` (`pathMeasure_integral_strangWeight_endpoint`, `weightedPositivePathMeasure_integral_strangWeight_endpoint`); finite-$N$ weighted reflection positivity is proved in `ChapterFiniteNOS` (`finiteN_weighted_OS`, `finiteN_weighted_OS_of_bounded`, `finiteN_weighted_OS_bounded_combination`); and bounded-generator Trotter–Strang convergence is proved in `ChapterStrangOperator`, `ChapterTrotterProduct`, and `ChapterDuhamelEstimate`. The $N\to\infty$ interacting transfer, the $N\to\infty$ reflection-positivity passage, and the four-dimensional `EF3`–`EF5` statements remain open.

**Fix one time-slicing convention first.** Use $N$ transitions on $[0,T]$ with step
$\varepsilon_N = T/N$ and Mehler parameter $\rho_N = e^{-\varepsilon_N}$.  Then the free endpoint
kernel is exactly the continuum kernel at parameter $e^{-T}$, and the Strang weight uses the
same $\varepsilon_N$ at both endpoints and interior slices.  Do not mix this with the earlier
$N+1$-slice exponential schedule.  Fix a bounded measurable potential class and a floor
$m \le V_\sigma$ before proving convergence; relax one assumption at a time only after the
package is closed on that class.

**Critical path.**

1. **P0 — Free continuum bridge (blocking).** `mehlerPathMeasure` supplies discrete-time laws,
   not the continuum bridge.  Define the target free bridge on the chosen continuous path space
   (or its cylinder $\sigma$-algebra), prove consistency from the finite-slice laws, and prove
   convergence of finite-dimensional marginals under the fixed convention above.  No weight
   convergence statement can close H3 while the underlying free measure changes with $N$ and
   has no continuum limit theorem.
   **Status (2026-12-15).**  The continuous-time kernel `mehlerHeatKernel` and its semigroup
   law `mehlerHeatKernel_comp` are in place.  For the fixed uniform schedule, the exact law of
   coordinate $k+1$ is `pathMeasure_uniform_eval_succ`, and its density converges pointwise to
   the continuum kernel along times $T(k+1)/(k+1+d) \to s$ (`tendsto_uniform_eval_succ_kernel`).
   Still missing for P0: construction of the free continuum bridge measure itself.  One-coordinate measure
   convergence (test functions, not only the density) landed in the forty-first slice
   (`tendsto_uniform_eval_succ_integral`).  Two-coordinate joint laws and their
   measure-level limit landed in the forty-second slice (`pathMeasure_uniform_pair`,
   `tendsto_uniform_pair_integral`).     The forty-third slice defines the finite-time continuum
   bridge law for arbitrary ordered times (`contBridgeLaw`) and proves last-coordinate
   consistency (`contBridgeLaw_marginal`).  The forty-fourth slice proves total mass one
   (`contBridgeLaw_univ`) and iterated last-coordinate consistency
   (`contBridgeLaw_marginal_iter`).  The forty-fifth slice proves interior-coordinate
   consistency (`contBridgeLaw_marginal_interior`) and first-coordinate consistency
   (`contBridgeLaw_marginal_zero`).  The forty-sixth slice proves consistency under
   dropping an arbitrary subset of times: for every strictly monotone embedding
   `f : Fin (m + 1) → Fin (n + 1)`, pushing `contBridgeLaw x t` forward along
   `fun y i => y (f i)` gives `contBridgeLaw x (fun i => t (f i))`
   (`contBridgeLaw_marginal_embed`).  The forty-seventh slice proves the exact finite-tuple
   marginal identity for the uniform schedule (`pathMeasure_uniform_tuple_marginal`), and
   the forty-eighth slice passes to fixed continuum times: against bounded measurable
   compactly supported tests, selected uniform-schedule tuples converge to `contBridgeLaw`
   at the limiting ordered times (`tendsto_uniform_tuple_integral`).  The forty-ninth slice
   constructs a countable-time free continuum bridge measure `contBridgeSeqMeasure` on
   `ℕ → ℝ` for any fixed strictly increasing positive time sequence `t`, and identifies
   every finite prefix marginal with `contBridgeLaw` (`contBridgeSeqMeasure_firstFin`).
   The fiftieth slice extends this to any strictly increasing tuple of coordinate indices
   (`contBridgeSeqMeasure_coord`).  The fifty-first slice defines the midpoint conditional
   bridge density and its normalized measure (`mehlerBridgeMidpointDensity`,
   `mehlerBridgeMidpointMeasure`), and rewrites a three-time bridge density as the endpoint
   bridge times the midpoint density (`contBridgeDensity_midpoint_split`).  The fifty-second
   slice builds the conditional midpoint kernel (`mehlerBridgeMidpointKernel`) and the
   midpoint refinement identities (`contBridgeLaw_refine_midpoint`,
   `contBridgeLaw_refine_midpoint_kernel`).  The fifty-third slice defines the finite-level
   dyadic grid bridge laws (`dyadicTimes`, `dyadicBridgeMeasure`) and proves single-step
   refinement (`dyadicBridgeMeasure_refine`).  The fifty-fourth slice proves level-shift and
   subinterval consistency (`dyadicBridgeMeasure_refine_le`,
   `dyadicBridgeMeasure_subinterval`).  The fifty-fifth slice defines the bridge law on
   finite ordered dyadic tuples (`dyadicCylinderLaw`), proves that it is independent of the
   chosen grid level (`dyadicCylinderLaw_eq`), and proves that the dyadic time set is
   countable (`dyadicTimeSet_countable`).  The fifty-sixth slice defines the bridge law on a
   sorted finite set of dyadic times (`dyadicFinsetLaw`), proves it is a probability measure
   (`dyadicFinsetLaw_isProbability`), and identifies it with the tuple law
   (`dyadicFinsetLaw_eq_dyadicCylinderLaw`).  The fifty-seventh slice proves finite-set
   marginal consistency (`dyadicFinsetLaw_marginal`) using the sorted subset embedding
   `dyadicSubsetEmbedding`.  The fifty-eighth slice defines `dyadicProjMeasure` on every
   finite subset of the dyadic time set and proves that it is a probability measure
   (`dyadicProjMeasure_isProbability`).  The slices through the sixty-sixth close P0:
   the dyadic path measure `dyadicPathMeasure` exists on `[a, c]` (slice 65), and the
   generic projective-family argument yields `positivePathMeasure`, the free continuum
   bridge measure on all positive times, with the sorted bridge law on every finite subset
   of times as its marginal (slice 66).  What remains open is P1–P3.
2. **P1 — Interacting measure and mass.** Attach the Strang weight to the P0 approximants.
   Use uniform action bounds, domination, and a positive lower bound on $Z_T^V$ to prove
   convergence of total mass and of cylinder integrals.  The sampled-path convergence and
   dominated-convergence lemmas already landed are inputs to this gate; add another such lemma
   only if P0 or P1 names the exact convergence statement it unlocks.
   **Status (2026-12-29).**  The sixty-seventh slice attaches the uniform-schedule Strang
   weight to the positive-time free bridge measure: `weightedPositivePathMeasure` is
   measurable, finite, has total mass between $e^{-TM}$ and $e^{-Tm}$ for a potential between
   $m$ and $M$, and has strictly positive mass.  Slices 68–74 identify `gridWeight` with
   the finite-slice `pathMeasure` and prove $N \to \infty$ convergence of total mass, bounded
   observable integrals, and normalized expectations along paths whose extended potential
   is continuous on $[0, T]$ (with the explicit limit weight $\exp(-\int_0^T V)$ and the
   continuum mass bounds).  Almost-sure path continuity for `positivePathMeasure x` remains
   the open P1 input.
3. **P2 — Transfer identity.** Identify cylinder expectations of $\mu_T^V$ with the interacting
   Feynman–Kac formula for $h_\sigma$ and the H2 transfer.  Decide the proof route now:
   either identify finite-$N$ expectations with the Strang product operator and pass the limit
   through the H2 Trotter–Strang convergence, or prove the continuum Duhamel/Feynman–Kac
   identity directly and match it to the measure.  Choose one route and record its required
   convergence rate before starting.
   **Route chosen (2026-12-29).**  Route 1: the finite-$N$ Strang product route.  Slice 75
   proves the finite-$N$ endpoint identity against $(e^{-\varepsilon V/2}K_\varepsilon
   e^{-\varepsilon V/2})^N$; the remaining step is to pass $N \to \infty$ through the H2
   Trotter–Strang convergence.  Required rate: $O(1/N^2)$, with constant
   `strangErrorThirdConstant * T^3 / N^2` from `strang_product_expNeg_norm_le_third`
   (`ChapterStrangOperator.lean`).  Caveat: that theorem is for bounded generators while
   the free Mehler/OU operator is unbounded, so the final limit needs an
   unbounded-generator version or a bounded approximation argument.
4. **P3 — Reflection positivity and slab Gram bound.** First prove the finite-$N$ weighted OS
   inequality with the exact fixed schedule (using the DLS factorization already available),
   then pass it to $\mu_T^V$ by weak/cylinder convergence and closedness of the positive cone.
   Derive the `Fields.Slabs` bound from the limiting OS form, not from a separate lattice model.
   **Status (2026-12-30).**  Slice 76 proves the finite-$N$ weighted OS inequality for the
   uniformly scheduled two-sided slab (`ChapterFiniteNOS`):
   `strangWeight_slabSeq` factors the full Strang weight across the middle slice, and
   `finiteN_weighted_OS` is the nonnegative OS form via `fkWeighted_reflectionPositive`.
   Slice 77 normalizes the half-chain density (`halfDensity_integral`) and removes the
   assumed integrability conditions for bounded observables
   (`finiteN_weighted_OS_of_bounded`), with a finite linear-combination quadratic form
   (`finiteN_weighted_OS_bounded_combination`).  The passage to $\mu_T^V$ and the
   `Fields.Slabs` bound remain open.

**Definition of done.** Report status by `EF1`–`EF5` in §B and the proved inputs in §C. The
P0–P3 log above is retained only as a historical path-measure record; it is not the acceptance
target. No fixed lattice $(a,L,R)$ appears in the target theorem.

### H4 — SIRK certification without time-discretization error

*Integrates the project's SIRK/Hashimoto machinery into the [cft_path.md](cft_path.md) equivalence.*

* **Single-time Euclidean evaluation.** While H2–H3 use time-slicing $N \to \infty$ to *prove*
  equivalence with the path integral, evaluating or certifying finite-time Euclidean propagators
  $e^{-\tau K_\sigma} v$ and correlation words does **not** require time-slicing. Reuse
  [ChapterSirkSingleTimeShift](BookProof/Sirk/ChapterSirkSingleTimeShift.lean)
  (`sirk_single_time_shiftInvert_bound`),
  [ChapterCrouzeixSelfAdjoint](BookProof/Sirk/ChapterCrouzeixSelfAdjoint.lean)
  (`sirk_error_bound_selfAdjoint`) and
  [ChapterSirkTruncation](BookProof/Sirk/ChapterSirkTruncation.lean) to bound the rational-Krylov
  approximation of $e^{-\tau K_\sigma} v$ from the bounded shift-invert resolvent
  $(K_\sigma + \gamma)^{-1}$ ($\gamma > 0$) with **zero Trotter time-step error**.
* **Finite-horizon `2M` `±1`-commutator U-SIRK baseline.** Its strictly finite `U-SMK`
  counterpart [ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean) §8
  (`tentNumMat`, `tentCommMat_opBound_one`, `tentShiftInvert_mirror_bound`,
  `tent_uSirk_converges_to_M_tol`, `tent_uSirk_exact_at_full_horizon`,
  `tent_uSirk_order_mehler_feasible`, `tent_uSirk_U4_stopping`, `tent_uSirk_c6_bound`,
  `tent_uSirk_m2_id4_decideGram`, `uSirk_isometry_decideGram`, `uSirk_fullSpace_block_bound`)
  evaluates shift-transfer resolvents $(I - \tau X)^{-1}$ over $\mathbb{Q}$ on `Fin (2 * M) → ℚ`
  with **zero Crouzeix hypotheses** and unit commutator norm $\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1$,
  reaching tolerance $1/M$ in $m = \lfloor \log_2 M \rfloor + 3 \ll 2M$ Krylov steps along $M = M(a, L, R)$
  and closing the uniform $\le (1 + C_{\mathrm{hor}})/6$ solver remainder in **U-C3**, while
  leaving the continuum unbounded-operator transfer below as its separate analytic obligation.
* **Arbitrarily large CRT finite-precision SIRK & real↔`2M` U-SIRK bridge.**
  [ChapterSirkCrtPrecision](BookProof/Sirk/ChapterSirkCrtPrecision.lean) attaches explicit
  non-ultrafinitist CRT precision `(P, S)` to real/complex Hashimoto–Nodera SIRK
  (`sirk_max_error_crt_explicit`, `sirk_error_le_budget_crt`, `chart_sirk_error_le_budget_crt`),
  proves joint convergence as $m \to \infty$ and $m/S_m \to 0$ (`sirk_max_error_crt_tendsto_zero`)
  versus the fixed-precision floor $1/S$ (`sirk_fixed_precision_floor`), and bridges real SIRK error
  to `2M` `±1`-commutator `U-SIRK` (`tent_uSirk_to_real_sirk_exact`,
  `real_sirk_vs_ultrafinitist_crt_bridge`, `real_vs_uSirk_error_diff_le`,
  `crt_u4_transfer_from_uSirk`), recovering exact equality when rational inputs satisfy
  `q.den ∣ S` inside `2 S |q| + 1 < P` (`real_eq_uSirk_error_of_exact_crt`).
* **Friedrichs domain selection.** Use `hashimoto_shiftInvert_selects_friedrichs`
  ([ChapterHashimotoShiftInvert](BookProof/Sirk/ChapterHashimotoShiftInvert.lean)) to pin down
  the self-adjoint realization of $h_\sigma$ whose semigroup H2–H3 represent as a Feynman–Kac
  integral, eliminating domain ambiguity between formal differential expressions and their
  self-adjoint closures.
* **Unbounded Euclidean heat-semigroup Trotter–Kato transfer and regulator-budget order.**
  [ChapterHeatSemigroupBoundedTransfer](BookProof/Sirk/ChapterHeatSemigroupBoundedTransfer.lean)
  and [ChapterResolventToHeatSemigroup](BookProof/Sirk/ChapterResolventToHeatSemigroup.lean) now
  prove the bounded resolvent-norm-to-heat-semigroup transfer and joint continuity. Prove the
  **unbounded** nonnegative imaginary-time counterpart of
  [ChapterSirkTrotterKato](BookProof/Sirk/ChapterSirkTrotterKato.lean): strong resolvent
  convergence $(K_n + \gamma)^{-1} \to (K + \gamma)^{-1}$ ($\gamma > 0$, common lower bound
  $K_n \ge 0$) implies locally uniform strong convergence $e^{-\tau K_n} v \to e^{-\tau K} v$
  for $\tau \ge 0$. Combine with **U0–U6** of [softmodes.md](softmodes.md) for Hermite-tail and
  leakage control, and follow the `interacting_six` proof order of
  [Massive](../OpenAI-QCD-20261104/proof/YM/Plata/Massive.lean): pay all same-regulator
  comparison and SIRK tolerances on every character used for phase selection *before* closing
  continuum/Wightman claims.
* **Acceptance:** unbounded Euclidean heat-semigroup Trotter–Kato theorem, single-time SIRK error
  bound on `euclidMoment`, and explicit separation of solver error from physical cutoff error.

### H5 — Euclidean vacuum projection, phase disintegration and the infinite-volume overlap catastrophe

*Adapts [cft_path.md](cft_path.md) Part II §§1–2 (Projecting onto the vacuum state; why a Higgs / non-zero-VEV potential breaks naive equivalence).*

* **Physical ground-state projection ($T \to \infty$) and cluster-train phase extraction.** Lift
  the multiplier-model theorems of
  [MultiplierSelfAdjoint](BookProof/OSReconstruction/MultiplierSelfAdjoint.lean)
  (`norm_flowOfHCLM_sub_limitProjection`, `tendsto_opNorm_flowOfHCLM_sub_limitProjection_iff_gap`,
  `exists_time_norm_flowOfHCLM_sub_limitProjection_lt`) and the stationary-subspace projection
  transport (`map_stationary_space`, `ground_projection_error_eq` in
  [ChapterBridgeGapInvariance](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean)) from
  `MulModel` to the physical cyclic representation of
  $K_\sigma = (H_\sigma - E_0 I)|_{\mathcal H_{\text{ref}}} \ge 0$. Prove that for boundary
  states $\Psi_a, \Psi_b$ at $\tau = \pm T$,
  $$\lim_{T\to\infty} \frac{\langle \Psi_b, e^{-T K_\sigma} \mathcal{O}_1 e^{-\Delta\tau K_\sigma} \mathcal{O}_2 e^{-T K_\sigma} \Psi_a \rangle}{\langle \Psi_b, e^{-(2T+\Delta\tau) K_\sigma} \Psi_a \rangle} = \langle \Omega_v, \mathcal{O}_1 e^{-\Delta\tau K_\sigma} \mathcal{O}_2 \Omega_v \rangle$$
  holds **if and only if** the boundary states have **non-zero overlap** with the ground state
  ($\langle \Omega_v | \Psi_a \rangle \neq 0$, $\langle \Psi_b | \Omega_v \rangle \neq 0$) and
  the ground projection $P_0 = |\Omega_v\rangle\langle\Omega_v|$ is rank-one in the selected
  sector (otherwise the limit projects onto $P_0 \Psi_a, P_0 \Psi_b$). Compare this directly with
  `ObservablePhases.Law.trains` in [Phases](../OpenAI-YM-20261104/lean/YangMills/Phases.lean)
  (where separating cluster trains by Euclidean time $n \to \infty$ **after** mesh and volume
  limits extracts the `phaseMeasure` integral of character signatures, and `separates`
  distinguishes phases) and `Vacua.Decomposes` in
  [Wightman](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Wightman.lean);
  per [Correlations](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/Correlations.lean)
  (`phaseAgreement`), distinct phases agree at short distances up to $r^\gamma$ ($\gamma < 4$), so
  phase/VEV selection is purely an infrared effect. In [book.tex](book.tex) (L6616–6622,
  L7499–7506), finite-$T$ expectations in a general non-stationary populated prior
  $\Psi_{\text{info}}$ remain valid prior-dependent predictions even without taking $T \to \infty$.
* **Infinite-volume overlap collapse (Kakutani orthogonality).**
  [ChapterOverlapCollapse](BookProof/OSReconstruction/ChapterOverlapCollapse.lean) proves the
  Gaussian/coherent-state bound: the overlap of the unshifted reference with a spatially constant
  shift $v$ across $N$ modes is $\exp(-N v^2/2) \to 0$ as $N \to \infty$ for $v \neq 0$ (building
  on [ChapterCoherentOverlap](BookProof/Attention/ChapterCoherentOverlap.lean),
  [ChapterCoherentGeometry](BookProof/Attention/ChapterCoherentGeometry.lean) and
  [ChapterF3](BookProof/Textbook/ChapterF3.lean)). The finite-volume half is now proved in
  [ChapterOverlapCollapse](BookProof/OSReconstruction/ChapterOverlapCollapse.lean): the overlap is
  strictly positive at every finite $N$ (`coherentOverlap_zero_const_pos`), identically one when
  $v=0$ (`coherentOverlap_zero_const_eq_one`), strictly decreasing in $N$ for $v \neq 0$
  (`coherentOverlap_const_strictAnti`), and eventually below every $\varepsilon > 0$
  (`coherentOverlap_const_eventually_lt`). This is exactly the nonzero-overlap condition that
  `cft_path.md` requires of the boundary state before $T \to \infty$ projection: it holds at
  finite volume and fails only in the infinite-volume limit. Lift this bound from coherent
  Gaussian probes to the physical interacting Higgs/$\phi^4$ ground state $|\Omega_v\rangle$:
  $$|\langle \Omega_v | \phi = 0 \rangle| \le \exp(-c\, v^2\, V_3) \xrightarrow{V_3 \to \infty} 0.$$
* **Broken-phase failure modes on project models.**
  [ChapterSymmetrizedGaussianMean](BookProof/OSReconstruction/ChapterSymmetrizedGaussianMean.lean)
  proves the density-level symmetric-average result: the equally weighted mixture of $\pm v$
  Gaussians is sign-flip invariant and has zero first moment (and all odd moments zero), while its
  variance splits as $\sigma + v^2$. Lift both broken-phase obstructions to the static
  Mexican-hat Higgs potential of [ChapterSmHiggsVacuum](BookProof/ChapterSmHiggsVacuum.lean)
  (`higgsV_sq_form`, `higgsV_eq_min_iff`, `higgs_goldstone`, `higgs_radial`) and the double-well
  $\phi^4$ sector of [ChapterScalarMehler](BookProof/Phi4/ChapterScalarMehler.lean) and
  [ChapterScalarMomentumGap](BookProof/Phi4/ChapterScalarMomentumGap.lean) (`fieldReflMatrix`):
  1. *Symmetric averaging over vacua:* imposing naive Dirichlet / unshifted Mehler boundary
     conditions $\phi(\pm\infty) = 0$ sums symmetrically over $\pm v$ (connected by finite-volume
     tunneling/instanton sectors), producing $\langle \phi \rangle_{\text{PI}} = 0 \neq v$.
  2. *Tachyonic expansion around $\phi = 0$:* expanding around the unstable maximum
     $V''(0) = -\mu^2 < 0$ breaks positivity of the quadratic reference form and invalidates naive
     Gaussian-reference damping.
* **Preserve Elitzur's gauge-symmetry boundary.** In pure QYM and gauge sectors, retain
  [ChapterGaugeVariantVanishing](BookProof/ChapterGaugeVariantVanishing.lean)
  (`expectation_gauge_variant_eq_zero`, `no_spontaneous_gauge_symmetry_breaking`): gauge-variant
  operators have zero expectation in any gauge-invariant state, so the VEV obstruction above
  concerns **global/scalar order parameters** (Higgs/$\phi^4$, or global flavor rotations via
  `FlavorTorus` in `Vacua.Decomposes`) and gauge-fixed/gauge-variant Mehler reference measures
  ([book.tex](book.tex) L6652–6735), not spontaneous breaking of local gauge symmetry.
* **Acceptance:** physical-state lift of the landed overlap-collapse and symmetric-average-zero
  theorems, explicit non-zero-overlap hypothesis in the $T \to \infty$ projection theorem, and
  alignment with `ObservablePhases.Law.trains` / `Vacua.Decomposes`.

### H6 — Restoring equivalence in broken-symmetry / non-zero-VEV sectors

*Adapts [cft_path.md](cft_path.md) Part II §3 (Field shift $\phi = v + h$ and external source $J$ with $V_3 \to \infty$ before $J \to 0^+$).*

Implement both restoration mechanisms inside the Mehler / nested-Fock framework, explicitly
respecting the honest boundary of
[Wightman](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Wightman.lean)
(selecting a vacuum from an ensemble decomposition does **not** prove bare-torus boundary
conditions realize that selected phase):

1. **Route A — Mehler-center shift (displacement $D(v)$, $\phi = v + h$).**
   * [ChapterShiftedVacuumEquivalence](BookProof/Qym/ChapterShiftedVacuumEquivalence.lean) proves
     the algebraic Higgs input (positive radial curvature $\mu^2 \|v\|^2$, zero transverse
     quadratic term), and
     [ChapterDisplacedMehlerMean](BookProof/OSReconstruction/ChapterDisplacedMehlerMean.lean) proves
     the Gaussian reference shift (`integral_displaced`: $\int f\,d\gamma_v = \int f(\cdot+v)\,d\gamma_0$,
     mean $v$, zero fluctuation mean, unchanged variance, `displaced_reference_second_moment`).
   * Next, construct the unitary Weyl displacement operator $D(v)$ in finite volume, conjugate the
     interacting inner Hamiltonian $h_\sigma \mapsto h_{\sigma, v} = D(v)^\dagger h_\sigma D(v)$
     before constructing the Hermite basis, Mehler kernel (H1), Lie–Trotter split (H2) and SIRK
     compression (H4), and prove that the shifted Mehler state maintains non-zero overlap with
     $|\Omega_v\rangle$. Record that in infinite volume $V_3 \to \infty$, $\gamma_v \perp \gamma_0$
     (H5): the shift selects an inequivalent GNS / superselection sector rather than a unitary
     within the unshifted Fock space.
2. **Route B — External source $J$ / symmetry-breaking conditional prior with strict limit order.**
   * [ChapterExternalSourceLimitOrder](BookProof/ChapterExternalSourceLimitOrder.lean) proves the
     non-commuting limit order on the benchmark $m_V(J) = v \cdot VJ/(1 + VJ)$, and
     [ChapterGaussianSourceExpectation](BookProof/OSReconstruction/ChapterGaussianSourceExpectation.lean)
     lifts it to the Gaussian measure `sourceGaussian V J v σ`.
   * Lift this to the physical nested-Fock measure by adding a linear symmetry-breaking source
     $h_\sigma(J) = h_\sigma - J \int \phi$ (or conditioning the spatial prior on a
     symmetry-breaking event $C = 0$ via `SpatialPrior.cond` in
     [PriorRefinement](BookProof/OSReconstruction/PriorRefinement.lean), directly formalizing
     [book.tex](book.tex) L6741–6749's conditional-expectation definition of SSB):
     $$\lim_{J \to 0^+} \lim_{V_3 \to \infty} \langle \phi \rangle_{V_3, J} = v \neq 0, \qquad
       \lim_{V_3 \to \infty} \lim_{J \to 0^+} \langle \phi \rangle_{V_3, J} = 0.$$
   * Match the selected $J \to 0^+$ phase to the archive's `phaseMeasure` / `Vacua.Decomposes`
     disintegration (**C0 / C8**) and to Yang's long-range two-point criterion
     ([book.tex](book.tex) L6747–6749).
3. **Matter/PCAC extension template.** When extending from pure gauge / Higgs to fermionic or
   massive-QCD sectors, adopt `Signals.PCAC`, `Signals.Masses` and `MassFields` from
   [Physics](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Physics.lean)
   for renormalized mass calibration, keeping quark mass signals strictly separate from any
   pure-gauge mass gap.
* **Acceptance:** finite-volume Weyl conjugation of the interacting Hamiltonian (Route A), lift of
  the non-commuting $V_3 \to \infty$ vs. $J \to 0^+$ theorem to the interacting nested-Fock measure
  (Route B), and a negative control rejecting reversed limits, unshifted expansions around
  $V''(0) < 0$, or bare-torus phase claims without boundary/source selection.

### H7 — Continuum limit, three-archive compatibility and OS reconstruction

**H0–H6** establish the Hamiltonian $\leftrightarrow$ Euclidean path-integral equivalence, SIRK
certification and broken-phase boundary control **at regulated physical cutoffs $(a, L, R)$**
(with continuous Euclidean time $N \to \infty$ already taken in H3).
[ChapterBridgeGapInvariance](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean),
[ChapterGeneratorTransport](BookProof/OSReconstruction/ChapterGeneratorTransport.lean) and
[ChapterEquivalenceNoGap](BookProof/OSReconstruction/ChapterEquivalenceNoGap.lean) already supply
the conditional unitary transport of stationary spaces, ground-projection errors, right-derivative
generators and the sharp no-floor negative control. Passing to the 4D continuum theory connects
into **C0–C10** below and targets the three continuum reference contracts explicitly:

* **UV/IR cutoff removal:** supply uniform multiscale moment, tightness and renormalization bounds
  via **C3–C5** (Bałaban small/large-field packets) or prove compatibility of the regulated H3
  Euclidean hierarchy with one selected reference witness via **C0**:
  - *Pure YM existence + contact/trace bridge:*
    [OpenAI-YM-20261028](../OpenAI-YM-20261028/Solution.lean) (`YangMills.jointExistence`,
    `ContactBridge`, `TraceBridge`);
  - *Single-witness existence + all-orders $\overline{\mathrm{MS}}$ perturbative & OPE matching:*
    [OpenAI-YM-20261104](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching.lean)
    (`MatchedRun.realizes`, `SmoothMeshLimit`, `ContinuedStress`);
  - *Six-flavour massive SU(3) QCD + slab RP + `FlavorTorus` vacuum decomposition + PCAC:*
    [OpenAI-QCD-20261104](../OpenAI-QCD-20261104/proof/YM/Plata/Massive.lean)
    (`YM.Massive.interacting_six`, `Fields.Slabs`, `Vacua.Decomposes`).
* **OS reconstruction & unitary bridge:** apply **C7–C8** (half-space OS quotient, forward
  contraction semigroup, cyclic unitary $U : \mathcal H_{\text{OS}} \to \mathcal H_{\text{ref}}$)
  using `ChapterGeneratorTransport` and `ChapterBridgeGapInvariance` to identify the continuum OS
  generator with the limiting nested Hamiltonian $K$.
* **Mass gap & global uniqueness kept strictly separate:** **none** of the three reference
  archives proves a positive mass gap or global uniqueness of the infinite-volume limit or vacuum
  sector, and `ChapterEquivalenceNoGap` proves that Hamiltonian $\leftrightarrow$ Euclidean
  equivalence without a positive spectral/multiplier floor cannot certify a mass gap. Retain
  **C9** and [softmodes.md](softmodes.md) **U0–U6** for any spectral-edge claim.

### Readiness ledger and negative controls for H0–H7

| Packet | Implemented in `BookProof` | Next analytical identification | Reference interface in `../OpenAI-*` |
| --- | --- | --- | --- |
| **H0** | `ChapterOuterSemigroupFactorization` (Stone flow on tensor sectors, vacuum fixed); `ChapterYangMillsGaussHamiltonianClosure` / `Domain` / `Generator` / `Flow` (closed `[H, 𝒢_d] = 0` on core, skew-adjoint Gauss Stone flow); **4-stage positive-definite CAR-ghost Weyl+Coulomb BRST + $A_\parallel$-diagonal ladder:** `ChapterYangMillsLongitudinalBrstDensity`, `ChapterQcdWeylBrstDensity`, `ChapterEwWeylBrstDensity`, `ChapterSm1GenWeylBrstDensity`; **`ChapterYangMillsSecondQuantizationFockGraphNorm` / `GraphNorm` / `Stone` / `99`** (closable finite-particle `dΓ(A)`, dense `closureDom`, `isClosed_graph_closureOp`); **`ChapterYangMillsTransverseChart`** (`projectedVolume_conditional_of_quadratic`, `rankKTilt_volume_floor_of_unit_columns`, `rankKTilt_sirk_budget_le_chart`); `ContinuumManifest` | Prove $e^{-\tau d\Gamma(h)} = \Gamma(e^{-\tau h})$ on $L^2$; note jet-core `HamControlsChargeOnCore` is refuted (`not_hamControlsChargeOnCore`, `sm163_not_hamControlsChargeOnCore`), so close unbounded $L^2$ closure of $\Omega$, semigroup descent onto $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$, and outer graded-Fock lift (no Krein-metric obstruction), plus local colour-rotation covariance (`softmodes.md`) and the uniform $\sum_i \sin^2\theta_i \le 1 - \delta$ input on a physical transverse chart | [WilsonBridge](../OpenAI-YM-20261028/WilsonBridge.lean), [PerturbativeMatching](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching.lean) (`MatchedRun.realizes`), [Tower](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Tower.lean) (`Run.Actual`) |
| **H1** | `ChapterMehlerTransitionDensity` (1D Lebesgue Mehler density, `freeTransferKernel` bridge, `mehlerKernel_detailedBalance`, `mehlerKernel_stationary`, `mehlerOp_inner_symm` (conditional `L²(γ)` symmetry)); `ChapterMehlerKernelSemigroup` (exact convolution composition, stationary finite-mode product kernel closed form, Markov normalization/stationarity, detailed balance, additivity/homogeneity/constants, operator `mehlerProductOp`, conditional semigroup law, schedule multiplicativity & Euler limit); `ChapterYangMillsMehlerBridge`, `GaussianMehlerControl`, `EuclideanMehlerCalibration` | Calibrate physical field normalizations on the finite mode-product kernel and identify with the continuum regulator family | [Calibration](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Calibration.lean) (`SourceRead`, `TaperHol.Matches`), [NativeLattice](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/NativeLattice.lean) (`NativeCoordinates`) |
| **H2** | `ChapterSymmetricTimeStepOrdering` (Heisenberg/BCH Strang midpoint cancellation, Lie endpoint error, `endpoint_defect_norm_le`, `endpoint_minus_strang_norm_le`, commuting one-step Strang defect vanishing); `ChapterQuantizationWeyl`; `ChapterNonnegSemigroup`; `ChapterTrotterProduct` (bounded Euclidean Lie–Trotter product formula with explicit antitone `trotterErrorConstant · T²/N` rate tending to zero, commuting exactness, and nonnegative Strang step constant); `ChapterTrotterStrong` (Chernoff/strong product formula `(E (T/N))^N x → S T x`) | Open: the form-sum one-step Duhamel $O(s^2)$ estimate and Kato generator identification, the unbounded Strang $O(\epsilon^2)$ step estimate, and stress Ward conservation for cross-term splittings | [VacuumReconstruction](../OpenAI-YM-20261104/lean/YangMills/VacuumReconstruction.lean) (`ContinuedStress`), [Correlations](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/Correlations.lean) (`stressExpansion`), [Physics](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Physics.lean) (`Physics.Stress`) |
| **H3** | `ChapterMehlerSliceReflectionPositivity`, `ChapterStrangWeightedSliceRP` (`fkWeighted_reflectionPositive`, `strangWeight_even_split`/`reflection_factor`, `strangWeight ≤ 1` for nonnegative potential, antitone constant Strang weight); `ChapterFinitePathMeasure`, `ChapterPathMeasureInduction`, `ChapterPathMeasureMarginal` (iterated coordinate dropping & $N$-step projective marginals); `ChapterMehlerTrajMeasure` (Ionescu–Tulcea); `ChapterWeightedPathMeasure` (`partition_mass_of_action_event`, `normalized_insertion_error`/`diff_le`/`limit`, `insertion_error_mono_eps`/`antitone_z`); `ChapterContinuousTimeWeight`, `GaussianChainScales` (all-order cumulants $\ge 3$ vanish) | History marginals are identified (`mehlerPathMeasure_firstFin`); finite-slice partition mass is positive for bounded measurable Strang potentials (`weightedPathMeasure_partition_pos`) and for box-event-bounded measurable potentials bounded below globally (`weighted_pathMeasure_box_pos`); arbitrary-schedule endpoint marginal is identified with the exact Mehler kernel (`pathMeasure_last_schedule`, `pathMeasure_last_const`, `pathMeasure_last_exp_schedule`, `mehlerPathMeasure_endpoint_succ`); the Strang weight is attached to the infinite trajectory measure with finite marginals equal to the weighted finite-slice path measure, exact mass identity `weightedMehlerPathMeasure_univ_eq`, mass bound `weightedMehlerPathMeasure_univ_le`, finite total mass `weightedMehlerPathMeasure_isFiniteMeasure`, cylinder integral identity `weightedMehlerPathMeasure_integral_cyl`, normalized cylinder expectation `weightedMehlerPathMeasure_normalized_cyl`, the Strang-weighted `pathMeasure` integral form `weighted_pathMeasure_integral_eq` / `weightedMehlerPathMeasure_integral_cyl_pathMeasure` / `weightedMehlerPathMeasure_real_univ_eq` / `weightedMehlerPathMeasure_normalized_cyl_pathMeasure`, real mass lower bound and normalized cylinder error bound `weightedMehlerPathMeasure_real_univ_ge` / `weightedMehlerPathMeasure_real_univ_pos` / `weightedMehlerPathMeasure_normalized_cyl_error`, one-slice-beyond-horizon marginal `weightedMehlerPathMeasure_firstFin_succ`, arbitrary-horizon marginal `weightedMehlerPathMeasure_firstFin_add` and cylinder integral `weightedMehlerPathMeasure_integral_cyl_firstFin_add`, uniform-schedule action/weight convergence `strangAction_uniform_schedule` / `tendsto_strangAction_uniform_schedule` / `tendsto_strangWeight_uniform_schedule`, pathwise uniform-in-`N` action and weight bounds `strangAction_ge_of_range` / `strangAction_uniform_schedule_le` / `strangAction_uniform_schedule_ge` / `strangWeight_uniform_schedule_le_of_floor` / `strangWeight_uniform_schedule_ge_of_ceiling`, integrated uniform-schedule weight convergence `sampledStrangWeight` / `measurable_sampledStrangWeight` / `tendsto_integral_sampledStrangWeight` / `tendsto_integral_sampledStrangWeight_of_tendsto` / `tendsto_normalized_integral_sampledStrangWeight`, and positive total mass (`weightedMehlerPathMeasure`, `weightedMehlerPathMeasure_firstFin`, `weightedMehlerPathMeasure_univ_pos`); prove $N \to \infty$ interacting Feynman–Kac weight convergence, full positive-time RP and `Fields.Slabs` Gram bounds | [Euclidean](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Euclidean.lean) (`Fields.gram`, `Fields.Slabs`), [Tower](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Tower.lean) (`Run.Actual`), [VolumeLimits](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/VolumeLimits.lean) (`SmoothMeshLimit`) |
| **H4** | `ChapterSirkSingleTimeShift`, `ChapterHashimotoShiftInvert` (`hashimoto_shiftInvert_selects_friedrichs`), `ChapterCrouzeixSelfAdjoint`, `ChapterSirkTruncation`, `ChapterHeatSemigroupBoundedTransfer`, `ChapterResolventToHeatSemigroup` (bounded identity & time continuity, commuting bounded heat factorization, heat limit at zero, reflected-edge monotonicity/range arithmetic); **`ChapterUltrafinitistSirk` §8** (`2M` `±1`-commutator U-SIRK: `tentNumMat`, `tentCommMat_opBound_one`, `tentShiftInvert_mirror_bound`, `tent_uSirk_*`) | Prove unbounded strong-resolvent-to-heat Trotter–Kato transfer ($e^{-\tau K_n} \to e^{-\tau K}$) and pay regulator/`2M`-SIRK budgets per selected character before continuum closure | [Massive](../OpenAI-QCD-20261104/proof/YM/Plata/Massive.lean) (`interacting_six` budget order) |
| **H5** | `ChapterOverlapCollapse` ($\exp(-N v^2/2) \to 0$, translation invariance, two-shift positivity/equality case, strict antitonicity in mode count); `ChapterSymmetrizedGaussianMean` (all odd moments zero); `MultiplierSelfAdjoint`, `ChapterSmHiggsVacuum`, `ChapterEwWeylBrstDensity` (`ewBosGaussDer_covPhi`, `ewBosGaussDer_phiNormSq`), `ChapterSm1GenWeylBrstDensity` (4 Yukawas + 4 chiral anomaly cancellations `sm1Gen_anomaly_*`), `ChapterSmExistenceUniqueness` (`sm_higgs_k0_excitation_gap`), `ChapterScalarMehler`, `ChapterGaugeVariantVanishing` | Lift overlap collapse and symmetric-average $\langle\phi\rangle = 0$ to physical Higgs/$\phi^4$ ground states; prove $T \to \infty$ projection with $\langle\Omega_v|\Psi_a\rangle \neq 0$ | [Phases](../OpenAI-YM-20261104/lean/YangMills/Phases.lean) (`ObservablePhases.Law.trains`), [Correlations](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching/Correlations.lean) (`phaseAgreement`), [Wightman](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Wightman.lean) (`Vacua.Decomposes`) |
| **H6** | `ChapterShiftedVacuumEquivalence`, `ChapterDisplacedMehlerMean` (Route A) + `ChapterYangMillsHermiteAnalytic.dirichletPoly_translate`; `ChapterEwWeylBrstDensity` (`ewBosGaussDer_covPhi`, `ewBosGaussDer_phiNormSq`), `ChapterSm1GenWeylBrstDensity` (4 Yukawas + 4 chiral anomaly cancellations), `ChapterSmExistenceUniqueness` (`sm_higgs_k0_excitation_gap`); `ChapterExternalSourceLimitOrder`, `ChapterGaussianSourceExpectation` (Route B, shift/source/volume monotonicity & strict upper bound); `PriorRefinement` (`SpatialPrior.cond`) | Weyl-conjugate the interacting Hamiltonian $D(v)^\dagger h_\sigma D(v)$ (Route A) and lift the $V_3 \to \infty$-before-$J \to 0^+$ limit order to the interacting nested-Fock measure (Route B) | [Wightman](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Wightman.lean) (bare-torus BC caveat), [Physics](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Physics.lean) (`Signals.PCAC`, `Signals.Masses`) |
| **H7** | `ChapterBridgeGapInvariance` (`map_stationary_space`, `ground_projection_error_eq`), `ChapterGeneratorTransport`, `ChapterEquivalenceNoGap` | Match a single selected continuum witness across `OpenAI-YM-20261028` / `OpenAI-YM-20261104` / `OpenAI-QCD-20261104` and build the physical OS bridge; prove full-complement decay separately for any mass gap | [Solution](../OpenAI-YM-20261028/Solution.lean), [PerturbativeMatching](../OpenAI-YM-20261104/lean/YangMills/PerturbativeMatching.lean), [Statement](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Statement.lean) |

**Additional negative controls (extending C10):** reject any proof claiming that:
- (a) `ChapterSirkTrotterKato` is a Lie–Trotter product formula;
- (b) endpoint time-slicing reproduces a Weyl-ordered Hamiltonian with position–momentum cross-terms;
- (c) an oscillatory Minkowski path integral is a $\sigma$-additive probability measure;
- (d) $\Omega_{\text{out}}$ is the physical vacuum of a populated number-density algebra;
- (e) naive $\phi(\pm\infty)=0$ boundary conditions or reversed limits ($J \to 0^+$ before $V_3 \to \infty$) reproduce a broken-symmetry VEV;
- (f) finite-time SIRK accuracy replaces UV/IR cutoff removal;
- (g) existential witnesses can be mixed across `OpenAI-YM-20261028`, `OpenAI-YM-20261104` (`Existence` vs. `Matching`), and `OpenAI-QCD-20261104` without an explicit comparison theorem;
- (h) selecting a vacuum from `Vacua.Decomposes` proves that bare-torus boundary conditions realize that phase;
- (i) massive-QCD quark mass signals (`Signals.Masses`/`PCAC`) imply a pure-gauge spectral gap;
- (j) an upper bound on Strang mass normalizes weighted path expectations without a positive lower bound on $Z$ (e.g. `partition_mass_of_action_event` / `Run.Actual`);
- (k) theorems from the Lean 4.32.0 reference archives may be postulated as untracked axioms in the Lean 4.28.0 project;
- (l) taking the `2M`-tent horizon $M \to \infty$ (or sphere parameter $\lambda \to \infty$) at fixed $(a, L)$ constitutes a spacetime continuum limit (it recovers only the continuous Gaussian/Hermite slice at that same $(a, L)$, leaving UV/IR removal intact);
- (m) single-mode scaling $M = (a_0/a)^2$ controls extensive sums of nonlinear local interactions over $D(a, L)$ sites without cancellation/smearing estimates, interior clearance plus `tentShiftInvert_mirror_bound` / `tent_mirror_mehler_suppressed`, or extensive `M_{\mathrm{ext}}(a, L, R)` dyadic moment control;
- (n) the `2M`-dimensional `±1`-commutator tent (`ChapterGegenbauerCCR` §6) abolishes Wintner–Wielandt or removes mirror control — although $\operatorname{Tr}([a_M, a_M^\dagger]) = 0$ and $\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1$ (`tent_ccr_full`), $P_{M+1},\dots,P_{2M-1}$ are mirror closure modes rather than Gegenbauer/Hermite polynomials and $a_M^\dagger a_M$ folds back as $2M - k$ on $M \le k < 2M$ (`tentCreOp_tentAnnOp_mirror`), so free/interacting Hamiltonians must use monotone `tentNumOp`/`tentNumMat` together with interior clearance ($R+\deg(H)<M$), `tentShiftInvert_mirror_bound` ($1/(M+\gamma)$), or `tent_mirror_mehler_suppressed`; or
- (o) any active `U-C1`–`U-C4`, `H4`, or `C6` derivation depends on a non-`±1`-commutator ladder (`ChapterDeformedCCR` `I - (2/M) N̂` or `(M+1)` `I - (M+1) Π_M`), both archived in [UltrafinitistAlternativeCCR](Book/UltrafinitistAlternativeCCR.lean);
- (p) longitudinal coherent states $\lvert\alpha_\parallel\rangle\langle\alpha_\parallel\rvert$ or non-normal $a_\parallel^a$ enforce the gauge constraint (`ymLongAnnih_nonNormal`, `cohMultiMode_longMomSq_ge`, `su2_ymCohFpMat_singular_imag`);
- (q) raw $e^{-\tau h}$ defines a bounded contraction semigroup on unprojected first-order chiral Dirac (`smPhysical96_freeDirac_unbounded_below`); or
- (r) an indefinite Krein-metric obstruction blocks positive-definite CAR-ghost Coulomb/longitudinal BRST cohomology (`genBrstGhostCAR`), or a single universal mass gap holds for the full SM despite the provably gapless unbroken $U(1)_{\mathrm{em}}$ photon (`smMomCont_photon_ir_no_gap`); or
- (s) timelike-sector ($P^2 > 0$) global Poincaré covariance via Wigner–Mackey induction (`exists_boost_massive`, `littleGroup_rest`, `mackey_correspondence`) establishes local 4D field $O(4)$ covariance or spacelike microcausality (`WR5`), covers isolated lightlike $P^2 = 0$ states, or authorizes invoking $O(4)$ time-space swap (`Clustering.spatial_decay_of_temporal`) inside the pure $O(3)$ rest frame.

**Execution order:** **H0 → H1 → H2 → H3** (regulated Hamiltonian $\leftrightarrow$ Mehler
Feynman–Kac equivalence), in parallel with **H4** (Euclidean SIRK transfer) and **H5 → H6**
(vacuum projection, overlap collapse and broken-phase restoration), feeding into **H7 / C3–C9**
for the continuum limit.

### Landed status log (2026-11-25 to 2026-12-06)

**Status (2026-12-07l): the polymer Stone flows converge locally uniformly in time.**
The strong resolvent convergence at `i` used by 07k is factored out as
`polymerResolvent_strongConvergence`.  Trotter–Kato's uniform half
(`trotterKato_tendstoUniformlyOn`) then gives, for every vector `v` and every `T₀ ≥ 0`, uniform
convergence on `[-T₀, T₀]` of the polymer Stone flows to the free flow
(`polymerFriedrichs_flow_tendstoUniformlyOn`), with the realization and graph-core corollaries
`polymerFriedrichs_flow_tendstoUniformlyOn_of_selfAdjoint` and
`polymerFriedrichs_flow_tendstoUniformlyOn_of_graphCore`.  Boundary: uniform on each bounded
time interval only; no graph-core density for a specific OS core is proved.

**Status (2026-12-07k): the polymer Stone flows converge to the free flow by Trotter–Kato.**
Norm-resolvent convergence at the real shift `−1` is transferred to the Trotter–Kato point
`i`: for the self-adjoint Friedrichs resolvent `S = (A + 1)⁻¹`, the operator `1 - (1 + i)S`
has a bounded inverse with norm at most `√2` (`norm_sq_le_two_mul_norm_sq_complexShift`), so
`(A - i)⁻¹ = S (1 - (1 + i)S)⁻¹` (`resCLM_one_eq_friedrichsResolvent_comp`).  Continuity of
the inverse along the norm-convergent family gives norm convergence of the complex-shift
resolvents (`polymerResolvent_one_tendsto`), and Trotter–Kato yields strong convergence of
the polymer Stone flows to the free flow (`polymerFriedrichs_flow_tendsto`).  The
self-adjoint-realization and graph-core corollaries are
`polymerFriedrichs_flow_tendsto_of_selfAdjoint` and
`polymerFriedrichs_flow_tendsto_of_graphCore`.  Boundary: convergence is at each fixed finite
time `t`; no time-uniform statement and no graph-core density for a specific OS core is proved.

**Status (2026-12-07j): the graph-core condition is equivalent to essential self-adjointness.**
For a fixed self-adjoint extension `A` of a symmetric operator `T` on `D`,
`EssentiallySelfAdjointOn D T ↔ IsGraphCore D A` (`essentiallySelfAdjointOn_iff_isGraphCore`).
The forward direction `isGraphCore_of_essentiallySelfAdjointOn` uses uniqueness of the
self-adjoint extension: `A` is the closure, and the closure domain is a graph core for the
closure (`isGraphCore_clExt`, from the sequential description of the closed graph). Boundary
unchanged: existence of the self-adjoint extension, or graph-core density for a particular
core, stays an input.

**Status (2026-12-07i): the proper-core closedness input is a graph-core density statement.**
The 07h boundary — a symmetric operator on a proper core (`P.dom`) needs its own closedness
input — is now reduced to graph-norm density. If `A` extends the symmetric `PosSymOp P` to a
self-adjoint realization and `P.dom` is dense in the graph norm of `A` (`IsGraphCore P.dom A`),
then `P` is essentially self-adjoint on `P.dom`
(`essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore`, from
`BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_of_graphCore_selfAdjoint` plus agreement of
`restrictOp A` with `P.op`). The polymer corollary
`polymerFriedrichsResolvent_tendsto_of_graphCore` gives norm-resolvent convergence with no ESA
hypothesis. Boundary: `IsGraphCore P.dom A` is an input; it is not proved for a specific OS core.

**Status (2026-12-07h): a free operator given on its self-adjoint domain needs no closedness
hypothesis.**
The 07g input `EssentiallySelfAdjointOn P.dom P.op` is now discharged when the free `PosSymOp` is
given as a positive self-adjoint realization. `friedrichsPosSymOp` packages the Friedrichs extension
of a `PosSymOp Q` as a `PosSymOp` on its own domain `friedrichsDomain Q`,
`friedrichsOp_isSelfAdjointExtension` gives the positivity-free extension form, and
`essentiallySelfAdjointOn_friedrichsPosSymOp` invokes
`BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_dom_of_isSelfAdjointExtension` (a positive
self-adjoint extension is essentially self-adjoint on its own domain). The polymer corollary
`polymerFriedrichsResolvent_tendsto_of_selfAdjoint` then gives norm-resolvent convergence with no
ESA hypothesis for the Friedrichs realization. Boundary: a symmetric operator on a proper core
(`P.dom`) still needs its own closedness input; the graph-core transfer in
`ChapterSelfAdjointCoreEsa` reduces that to a graph-norm density statement.

**Status (2026-12-07g): the KLMN closedness input is derived, and the form-relative core has a
self-adjoint realization.**
The 07f boundary — density of `range (1 + Q_N)` carried as a hypothesis — is now a theorem downstream
of one scale-independent input. `exists_weak_graph_limit'` exposes the approximating domain sequence
and its quadratic-form convergence; positivity then replaces `im σ ≠ 0` in the deficiency argument,
so a positive essentially self-adjoint operator has trivial deficiency at `−1`
(`deficiencyTrivialAt_neg_one_of_positive_esa`) and dense shift range
(`dense_range_add_one_of_positive_esa`). Bounded Kato–Rellich carries essential self-adjointness
from `P` to `Q_N`, giving `polymerCore_shiftRange_dense_of_esa`, and hence
the operator equality `polymerNeumann_eq_friedrichsResolvent_of_esa` and norm convergence
`polymerFriedrichsResolvent_tendsto` from `EssentiallySelfAdjointOn P.dom P.op` alone. For a
form-relative perturbation with `a < 1`, Friedrichs applied to `relOp` gives the KLMN self-adjoint
realization (`relOp_isPositiveSelfAdjointExtension`), with domain inside the free form domain
(`friedrichsDomain_relOp_le_formDomain`) and unique there (`relOp_friedrichs_unique`). Density is
not derivable from `Dense P.dom` alone — with `B = 0` and `P` the minimal `−d²` on an interval the
shift range has a two-dimensional complement — so essential self-adjointness is the closedness
input, and essential self-adjointness of the *perturbed* core is not claimed (it is false in
general).

**Status (2026-12-07f): the Neumann resolvent is the polymer Friedrichs resolvent on the common core,**
**and form-domain stability reaches KLMN's relative bound.**
The two extensions are now compared where both are defined. `polymerCore P D N` is the scale-`N`
polymer core as a `PosSymOp` on the free domain, `(1 + Q_N)x = (1 + P)x + B_N x`
(`polymerCore_shiftMap_eq`), and both resolvents send `(1 + Q_N)x` to `x`
(`polymerNeumann_shift_core`, `friedrichsResolvent_shift`):
**`polymerNeumann_eq_friedrichsResolvent_core`** is the identification on the common core, which
lies in the common form domain. as bounded operators the equality
(`polymerNeumann_eq_friedrichsResolvent`) needs density of `range (1 + Q_N)`, carried explicitly
because it fails for a deficient core (minimal `−d²`: `eˣ ⊥ range (1 + P)`) and because supplying it
without the hypothesis is exactly the KLMN form-sum theorem; with it,
`polymerFriedrichsResolvent_tendsto` gives norm convergence at the polymer rate. Separately,
**`c6Certificate_tendsto_of_unique_subseq_limit`** derives the schedule limit from a `C6Certificate`
(the Cauchy half) plus the regulator-independence input. And `RelativeBoundFormDomain` extends
form-domain stability to KLMN's *form* relative bound `|⟪x, Bx⟫| ≤ a⟪Px, x⟫ + b‖x‖²`, `a < 1`:
`relOp` is positive on the free domain, `√(1 − a)‖x‖_P ≤ ‖x‖_Q ≤ √(1 + a + b + c)‖x‖_P`, and
`relFormDomain_eq` is `Q(Q) = Q(P)`. The operator-relative form of the hypothesis is not claimed:
`‖Px‖‖x‖` is not form-bounded. The self-adjointness half of Kato–Rellich/KLMN is not claimed.

**Status (2026-12-07e): the existence lemma is vector-valued, and the polymer form domain is the
free one.**
The 07d lemmas were scalar, and the schedule family is not. The compact-set form now lives in any
first-countable space: `tendsto_of_unique_subseq_limit_compact` and
`exists_tendsto_of_cofinal_subseq_unique_compact` replace "bounded in `[a, b]`" by "contained in a
compact `K`" (boundedness is not relative compactness outside finite dimensions), and the scalar
theorems are recovered as the `K = [a, b]` instance of `isCompact_Icc`. In a complete space the
hypothesis the corpus supplies is enough by itself: `tendsto_of_cauchy_of_unique_subseq_limit`
concludes convergence from `CauchySeq` plus agreement of the subsequential limits, because a Cauchy
range is totally bounded and its closure compact — the shape `C6Certificate.cauchy` has.
Separately, C7's Neumann/Friedrichs boundary is narrowed on the form side. `polymerOp` is the free
`PosSymOp` plus a bounded symmetric `V` and the shift `c ≥ ‖V‖`, so the form norms differ by a
bounded factor: `formNorm_sq_polymer` gives `‖x‖²_Q = ‖x‖²_P + Re ⟪x, V x⟫ + c ‖x‖²`,
`formNorm_le_polymer` and `formNorm_polymer_le` are `‖x‖_P ≤ ‖x‖_Q ≤ √(1 + c + ‖V‖) ‖x‖_P`, and
the identity map of the common carrier extends to a map of the form completions, so
`formDomain_polymerOp_le`, `formDomain_le_polymerOp` and **`formDomain_polymerOp_eq`** give
`Q(Q_N) = Q(P)`. That is Kato–Rellich form-domain stability for a bounded perturbation with explicit
constants; the relative-bound case for unbounded perturbations is not claimed, and no uniqueness of
extensions is asserted. The remaining identification is now an operator comparison on the common
form domain, and the `PolymerResolvent` header records that boundary.

**Status (2026-12-07d): independence plus a bound is existence.**
The 2026-12-06h boundary said the regulator theorems "do not prove that the interacting schedule
family converges in the first place". That gap is now exactly located, and it is smaller than it
reads: for a real family bounded in `[a, b]`, agreement of all cofinal-subsequence limits **is**
convergence. `IsCompact.tendsto_subseq` supplies a cluster point in `[a, b]`, and
`Filter.tendsto_of_subseq_tendsto` — every subsequence has a further subsequence converging to the
chosen limit — turns it into a limit, which is `tendsto_of_unique_subseq_limit`;
`exists_tendsto_of_cofinal_subseq_unique` states the same without naming the limit and places it
in `[a, b]`. Neither hypothesis is removable, and the witnesses are theorems: `altSeq` is bounded
in `[0, 1]` with two cluster points `0` and `1` (`altSeq_two_cluster_points`) and no limit
(`altSeq_not_tendsto`), while `n ↦ n` has no convergent cofinal subsequence at all and still no
limit (`natCast_not_tendsto`). So the open `C6`/`U-C3` input for the interacting tent family is its
bound — equivalently, the summability of its increments — not a separate convergence theorem.
Boundary: scalar-valued, so a vector-valued application needs a scalar observable or the
complete-space analogue; the identification of the Neumann operator with the Friedrichs extension
of the polymer core is untouched (the two shift-invert pairs live on different domains, so
`IsShiftInvert.sub_eq` does not apply across them; the missing input is form-domain identification
of a bounded perturbation), and no tent-family bound is proved.

**Status (2026-12-07c): the converse fails — a one-dimensional vacuum with no rate.**
The 2026-12-07b entry left one sentence as a boundary claim: a one-dimensional invariant subspace
is compatible with arbitrarily slow decay, so uniqueness does not give clustering. That is now
theorem §3 of `BookProof/OSReconstruction/PhaseUniqueness.lean`. The chart is the multiplier
model at counting measure on `ℕ` (`slowMeasure`), the density `slowDensity` is `0` at the atom `0`
and `1/(n+1)` elsewhere, and `ae_count_nat` (`∀ᵐ n ∂count, P n ↔ ∀ n, P n`, from
`Measure.count_singleton`) makes every a.e. statement pointwise. `slowFlow_eq_iff` identifies the
fixed space at any `τ > 0` as the classes vanishing off `0`, and
`slowFlow_invariant_eq_of_apply_zero` makes it one-dimensional (an invariant class is determined
by its value at `0`). No positive rate exists: `slowAtom N` is the indicator class of an atom with
`norm_slowAtom : ‖slowAtom N‖ = 1`, `slowFlow_slowAtom` scales it by `e^{−τ/(N+1)}`,
and **`slowFlow_no_flowGap`** proves `¬ FlowGapOn slowFlow 0 m C` for every `m > 0` and every `C`
— choose `N` with `1/(N+1) < m`, and the gap inequality becomes `e^{(m − 1/(N+1))τ} ≤ C`, false for
large `τ`. So the 07b criterion is an implication, not an equivalence.
Boundary: a diagonal multiplier semigroup on a counting-measure `L²`, not the interacting transfer
operator; no OS state is attached in this section, the clustering input is unchanged, and phase
selection is not addressed.
Verification: the module builds clean (`8055` jobs), no `sorry`; axioms on the six new theorems are
`propext`, `Classical.choice`, `Quot.sound` only; `axiom-audit --write` adds 16 rows and the run is
`[pass] 37,921` declarations, cone `1193/1193`, `BookProof/Qym 82/82`; the cone-fingerprint
`[FAIL]` against `HEAD` is the expected uncommitted-cone notice recorded under 07b; the book section
gains the witness paragraph and four `#check`s, and `check-katex` passes (`7,675` snippets).

**Status (2026-12-07b): phase uniqueness as a criterion — clustering pins the invariant vacuum.**
The 2026-12-06g audit's fourth absence — *no phase-uniqueness statement for the reconstruction* —
now has the one direction the OS framework can decide.
`BookProof/OSReconstruction/PhaseUniqueness.lean` defines `Invariant T F` (the Euclidean flow fixes
`F` at every `τ ≥ 0`; a phase's vacuum, or a second invariant vector) and proves:
`osNorm_eq_zero_of_invariant` — a centred invariant observable has zero OS norm under clustering at
any positive rate, because `‖T_τ F‖ ≤ √C e^{−mτ}‖F‖` has the same left side at every `τ` and
`τ → ∞` leaves `‖F‖ ≤ 0`; `invariant_sub_mem_radical` — two centred invariant observables differ
by an element of `Radical ω`, i.e. one vacuum in `𝔄/𝔑`, which is the uniqueness statement itself;
and `not_schwingerClustering_of_second_vacuum` — the contrapositive, that a second centred invariant
observable of positive norm excludes clustering at every positive rate, which is the phase-mixture
obstruction.  Satisfiability is checked on a degenerate model: the identity flow
`idTimeTranslation` and `OneParticleBridge`'s point-evaluation state `evalZeroLF`, whose rank-one
OS form makes the connected two-point function vanish identically, so `evalZero_clustering` holds at
every rate with constant `0` and `evalZero_no_second_vacuum` confirms the criterion's conclusion
there.  Boundary: the criterion, not the input — clustering is the Euclidean mass-gap estimate this
file records as open, the implication is one-way (a one-dimensional invariant subspace is compatible
with arbitrarily slow decay), and which phase a regulator selects is not decided
(`phase_unique_not_forced` still records that completion and OS reconstruction force neither).
Book: `Book/EuclideanMomentHierarchy.lean` gains "Clustering Pins the Vacuum: Phase Uniqueness as a
Criterion" with `#check`s for all seven declarations, and item 5(d) now says what the clustering
input would buy rather than that it holds.
`BookProof.lean` now imports the module (and `UVIRGuard`), so `lake build BookProof` compiles
both, and the lakefile was regenerated by `import_components --write-lakefile` with the four
sub-system views intact.
Verification: the module builds clean, no `sorry`; `#print axioms` is `propext`,
`Classical.choice`, `Quot.sound` only; `axiom-audit --write` regenerated the ledger (`+190` rows)
and the run is `[pass] 37,905` declarations, cone `1193/1193`, `BookProof/Qym 82/82`; the
cone-fingerprint check against `HEAD` reports the expected failure while this change is
uncommitted, and clears when the ledger and cone file are committed together; the book rebuild
passes `check-katex` (`7,675` snippets, `0` failures).

**Status (2026-12-07a): the UV/IR interchange guard, in Lean.**
`BookProof/OSReconstruction/UVIRGuard.lean` closes the last item of the 2026-12-06g audit's
four absences that was still open: U0 and C9 both forbid interchanging an inner excitation
spacing with the absolute outer-vacuum gap, and both halves of that warning are now theorems.
The inner space is the two-level model with ground energy `−1` and excited energy `M − 1`, read
as the quadratic form `guardEnergy`, with the one-particle number operator `guardNormSq`
playing `N_out`. The excitation mass is exactly `M` (`excitation_mass`), and on the unit sphere
every state with no ground component lies strictly above `−1` (`ground_lt_excited` — the
normalization is needed because the form is quadratic); no `δ > 0` bounds the space below
(`not_uniformly_positive`), and the vacuum at `0` is not its bottom (`vacuum_not_bottom`).
`excitation_mass_not_outer_gap` states the spacing and the missing positive floor for the same
Hamiltonian, and the converse that a positive floor does exclude a state below the vacuum is
`positive_bottom_has_no_negative_state`. The shift is `c N_out`, not `c I`:
`guardShiftedEnergy_vacuum` keeps the vacuum at `0`, `guardShiftedEnergy_ground` and
`shift_is_the_only_mover` move a one-particle energy by exactly `c`, and
`shift_sector_dependent` proves the two sectors move differently for `c ≠ 0`, so
`manufactured_gap` records that `c > 1` buys a positive one-particle energy for a *different*
operator.
Boundary: this is a guard about the implication, not a gap theorem for any interacting model,
and not the QYM-specific instance (which needs U0's inner operator, its ground projection and
`dΓ(h_g)`). Book: `Book/EuclideanMomentHierarchy.lean` gains "An Interchange Guard:
Excitation Mass Versus Vacuum Gap" with `#check`s for every new declaration.
Verification: `UVIRGuard.lean` builds clean, no `sorry`; `axiom-audit` is `[pass] 37,895`
declarations, cone `1193/1193`, `BookProof/Qym 82/82`, no drift after regenerating the ledger
and importing the module in `axiom_ledger.lean`; every new declaration closes over `propext`,
`Classical.choice`, `Quot.sound` only; `lake build BookProof` succeeds; the rebuilt book contains
the new section heading and passes `check-katex`.

**Status (2026-12-06h): the second resolvent identity, norm-resolvent convergence of the polymer family, a model gap theorem, and regulator independence of the OS limit.**
`BookProof/OSReconstruction/PolymerResolvent.lean` closes the operator-level leg of C7.  The second
resolvent identity is stated at the level of the corpus's bounded shift-invert: if `S` inverts
`A + γ` and `S'` inverts `A' + γ` on a common domain and `A' = A + B` there, then
`S' = S − S' B S` (`IsShiftInvert.sub_eq`), with `‖S' − S‖ ≤ ‖B‖ ‖S'‖ ‖S‖`
(`IsShiftInvert.norm_sub_le`) and `‖S' − S‖ ≤ ‖B‖ (γ γ)⁻¹` (`IsShiftInvert.norm_sub_le_gamma`).
For the polymer family the perturbation is the bounded `B_N = V_N + (C r^N)·1` (`polymerShift`,
`polymerShift_norm_le`, `polymerShift_norm_tendsto_zero`), so `1 + B_N S` is a unit
(`isUnit_one_add_polymerShift_mul`) and the Neumann resolvent `S'_N = S (1 + B_N S)⁻¹`
(`polymerNeumannResolvent`) inverts the shifted core exactly (`polymerNeumann_mul`,
`polymerNeumann_shift_core`) and obeys the identity-shaped `polymerNeumann_sub_eq`.  The defect is
bounded by `‖B_N‖ / (1 − ‖B_N‖)` (`polymerNeumann_norm_sub_le`) and tends to zero
(`polymerNeumann_tendsto`); `polymerNeumann_resolventAt` records the family in `ResolventAt` form.
Boundary: `S'_N` inverts `A_0 + B_N` on the *free* Friedrichs domain, and its identification with
the Friedrichs extension of the polymer core is **not** claimed — the corpus has no uniqueness
theorem for form-perturbed cores.
`BookProof/OSReconstruction/MultiplierGap.lean` proves a gap theorem for a specific model: a
density floor `δ ≤ f x` a.e. gives `‖(λ + H)⁻¹‖ ≤ (λ + δ)⁻¹` (`norm_resolventMulModel_le_gap`),
the exponential bound `‖e^{−τH} y‖ ≤ e^{−δτ}‖y‖` and `FlowGapOn` for the multiplier flow
(`norm_expFlow_le_gap`, `mulModel_flow_gap`, `mulModel_expFlow_gap`), the gap transported to the
reconstructed side (`mulModel_os_gap`), and, when the density is strictly positive everywhere,
vanishing limit projection (`limitProjection_eq_zero`, `limitMulL2_eq_zero`); `mulModel_densityGap`
bundles the four in one statement.
`BookProof/OSReconstruction/OSRegulatorIndependence.lean` states and proves independence of the
limit from the regulator: in a Hausdorff space every cofinal subsequence of a convergent sequence
has the same limit (`tendsto_subseq`, `subseq_limit_eq`, `cofinal_subseq_same_limit`), the
multiplier flow along any unbounded time sequence converges to `limitProjection D`
(`flow_tendsto_along_times`, `flow_times_subseq_independent`), and schedules are directed
(`HorizonSchedule.refine`, `horizon_le_refine`, `exists_common_refinement`,
`exists_schedule_realizing`), so grade-local tent data are schedule-free
(`tentPoly_schedule_independent`, `tentNormSq_schedule_independent`).  Boundary: independence of
the limit is proved; its existence remains the open interacting-continuum input.
Book: `Book/EuclideanMomentHierarchy.lean` replaces the stale "no second resolvent identity"
sentence and gains "The Second Resolvent Identity and Norm-Resolvent Convergence" and "A Model
Gap, and Independence of the Regulator Schedule", with `#check`s for every new declaration.
Verification: the three modules build (exit `0`, no warnings on the touched modules);
`#print axioms` on the 30 new declarations is `propext`, `Classical.choice`, `Quot.sound` only;
`axiom-audit` is `[pass] 37,874` (`+223` against the committed ledger — the 30 new declarations
and a `Qym` module whose stale olean had hidden its proofs), cone `1193/1193` after
`C9Separation`, `MultiplierC8` and the three new modules were added to `axiom_ledger.lean`'s
imports; `import_components BookProof --check` passes after regenerating `lakefile.toml` (its
roots predated several modules in HEAD) and reinstating the four targets the new import edges had
merged, as `SUB_SYSTEM_TARGETS` views; `doc_index` indexes `89` docs / `253` links and
`health.sh` is `3` pass / `0` warn / `0` fail; `check-links` resolves `575` links over `89` docs;
the rebuilt book passes `check-katex` (`7,670` snippets, `0` failures).

**Status (2026-12-06g): the interacting generator built at form level, `C8` closed with a concrete witness, and `C9`'s separation stated on the corpus's own objects.**
`BookProof/OSReconstruction/PolymerFriedrichs.lean` builds the scale-`N` interacting
generator as a Friedrichs extension. `PolymerForm` is the interaction family with the
operator-norm polymer bound `‖V N‖ ≤ C r^N`; `polymerOpMap` / `polymerOp` is the shifted
core `P.op + V N + (C r^N)·`, symmetric and positive because the shift dominates the
interaction's negative part, hence a `PosSymOp`; `polymerOp_quadForm_lower` gives the core
bound. `interactingGenerator_exists` applies `friedrichs_extension_form_gap` at the polymer
core: at every scale a positive self-adjoint extension `A_N` with shift-invert resolvent
`S_N` and `⟪A_N y, y⟫ ≥ −(C r^N)‖y‖²` on the whole domain; `polymer_form_bound_tendsto_zero`
shows the interaction norm and the form defect both go to `0`; `polymerResolventAt` puts
the extension's resolvent in `ResolventAt` shape.  Boundary: this is the *form* half of C7 —
norm-resolvent convergence `‖S_N − S_0‖ → 0` would need the second resolvent identity and is
not claimed; the polymer estimate is consumed, not proved.
`ContinuumManifest.C8Diagram` now names C8's five clauses as a predicate, and
`BookProof/OSReconstruction/MultiplierC8.lean` supplies two instances. For `MulModel`:
`c8_diagram_mulModel` (the diagram), `resolventAt_mulModel` (C7's resolvent shape for
`(λ + H)⁻¹`) and `c8_generator_mulModel` (`U (A y) = −U (H y)` on the resolvent range), bundled
in `c7_c8_mulModel`. Unconditionally: `c8_closed_oneParticle` is a `C8Diagram` on the
one-particle sector of the point-evaluation state, where `U = evalHphysU` is a definition —
the concrete witness the 2026-12-06f entry lacked.
`BookProof/OSReconstruction/C9Separation.lean` audits C9: `flowGapOn_tendsto` (a positive
exponential gap forces `Q τ y → z`), `flowGapOn_unique_fixed` (any fixed point equals `z`, so
a gap pins the vacuum uniquely), `not_flowGapOn_id`, and the two separations
`c9_gap_separates_existence` (the identity bridge satisfies the whole C8 diagram and has no
gap) and `c9_existence_separates_vacuum_uniqueness` (the same flow fixes every vector).
The `Prop`-level witnesses of 2026-12-06e (`phase_unique_not_forced`,
`irMassGap_not_forced`, `existence_settles_neither`) remain as the boundary record but are
superseded as content.  The audit records what is still missing: no gap theorem for a
specific interacting model, no phase-uniqueness statement for the reconstruction, no
operator-level convergence of the polymer family, and no Lean counterpart of the UV/IR
interchange guard (see `softmodes.md` U0–U6).  *Later:* the first, third and fourth were
closed by 2026-12-06h and 2026-12-07a (`MultiplierGap`, `PolymerResolvent`, `UVIRGuard`); the
phase-uniqueness statement was the one left open, and 2026-12-06h answers only its
independence-from-regulator form.  *Later (2026-12-07b):* the fourth absence now has its
criterion — `PhaseUniqueness` proves that clustering forces one invariant vacuum in `𝔄/𝔑`, and
that a second invariant vector of positive norm excludes clustering; the clustering hypothesis
itself remains the open mass-gap input, so this is a statement of what the input buys.
Book: `Book/EuclideanMomentHierarchy.lean` gains "The Polymer-Bounded Generator and a Concrete
C8 Witness" and "C9: What a Flow Gap Does and Does Not Buy", with `#check`s for every new
declaration.
Verification: all three modules build (exit `0`, no warnings on the touched modules);
`#print axioms` on every new declaration is `propext`, `Classical.choice`, `Quot.sound` only;
`import_components BookProof --check` passes; `axiom-audit` is `[pass] 37,651` (`+5`, no
drift, cone `1187/1187`); `doc_index` indexes `89` docs / `253` links and `health.sh` is
`2` pass / `1` baseline warn / `0` fail; `check-links` resolves `575` links over `89` docs;
the rebuilt book passes `check-katex` (`7,670` snippets, `0` failures).

**Status (2026-12-06f): `C7`–`C8` closed at their acceptance surface, the interacting physical envelope derived from Balaban's polymer bound, and the new book section tightened.**
`BookProof/OSReconstruction/ContinuumManifest.lean` §9 closes the C7–C8 acceptance surface:
`ResolventAt` bundles the pointwise resolvent properties (injectivity, dense range) and
`zero_not_resolventAt` proves the guard C7 names — the zero operator is not a resolvent on a
nontrivial space, so a strong limit `R_σ → 0` cannot be reported as a generator.
`c8_diagram` states C8's acceptance diagram in one theorem for a proved `OsFockBridge`:
intertwining of the forward flows, unitarity (injective + dense range, hence bijective),
agreement of inner products, gap transport in both directions
(`flowGap_bridge_iff`) and transport of the generator value
(`generator_image_unique`).  The assembly is new; each conjunct was already proved, and the
analytic existence of the bridge remains the input these items do not supply.
`BookProof/BalabanRG/Convergence.lean` derives the interacting physical envelope from the
polymer bound: `polymer_bound_envelope` (`‖Ψ_{N+1} − Ψ_N‖ ≤ C r^N` with `0 ≤ r < 1` makes
`C r^q` summable with sum `C/(1-r)` and the increments summable),
`c6Certificate_of_polymer` (the `C6` certificate with zero solver remainder) and
`balaban_rg_convergence_of_polymer` (the telescoping limit in any complete normed space,
in particular `FTotal`).  No separate physical summability hypothesis remains for a
tower that carries the polymer bound.
Book: the section "The Limit Order, the `C6` Certificate and the Reference Chain" was
reviewed in the rendered single-page HTML and tightened — the duplicated
physical/solver attribution is gone, the polymer-bound derivation now sits where the
physical half is discussed, and a new "The C7–C8 Completion Diagram" section documents
§9 with `#check`s.  Rendering was inspected as extracted text, not visually.
Verification: both modules build (exit `0`, no warnings on the touched modules);
`#print axioms` on the six new declarations is `propext`, `Classical.choice`,
`Quot.sound` only; `import_components BookProof --check` passes; `axiom-audit` is
`[pass] 37,646` (`+11`, no drift); `doc_index` indexes `89` docs / `253` links and
`health.sh` is `2` pass / `1` baseline warn / `0` fail; `check-links` resolves `575`
links over `89` docs; the rebuilt book passes `check-katex` (`7,670` snippets,
`0` failures).

**Status (2026-12-08): Arbitrarily large (non-ultrafinitist) CRT finite-precision SIRK error theory & `2M` `±1`-commutator U-SIRK bridge integrated across `U-C1`, `U-C3`, `U2–U4`, and `C6`.**
[BookProof/Sirk/ChapterSirkCrtPrecision.lean](BookProof/Sirk/ChapterSirkCrtPrecision.lean) formalizes
unbounded CRT residue systems (`CrtSystem k`, `exists_crtSystem_gt`), real/complex/matrix fixed-point
CRT quantization (`crt_sqMatrix_opNorm_le` at `m/S`), explicit CRT precision dependence in
Hashimoto–Nodera SIRK bounds (`sirk_max_error_crt_explicit`, `sirk_error_le_budget_crt`,
`sirk_max_error_crt_tendsto_zero`, `sirk_fixed_precision_floor`), and the isometric two-sided CRT
bridge to `2M` `±1`-commutator U-SIRK (`tent_uSirk_to_real_sirk_exact`,
`real_sirk_vs_ultrafinitist_crt_bridge`, `real_vs_uSirk_error_diff_le`,
`real_eq_uSirk_error_of_exact_crt`, and the `M=2, P=105, S=4` witness `crt_tent_m2_entry00_exact`).
Five downstream modules were upgraded to consume this bridge:
- [BookProof/Sirk/ChapterBudgetEnvelope.lean](BookProof/Sirk/ChapterBudgetEnvelope.lean) §4:
  `crtRoundingTerm`, `crtRoundingTerm_le`, `errorBudget_crt_nonGrowth`, and the fixed-scale
  blow-up negative control `fixed_crt_scale_unbounded`.
- [BookProof/BalabanRG/Convergence.lean](BookProof/BalabanRG/Convergence.lean): `C6CrtCertificate`
  (separating `physical`, `solver`, and `crt`), `toC6Certificate`, `dyadic_crt_remainder_summable`
  (when `m_q ≤ S_q / 4^q`), and `fixed_crt_scale_not_summable`.
- [BookProof/Qym/ChapterYangMillsResolventBudget.lean](BookProof/Qym/ChapterYangMillsResolventBudget.lean):
  `uniform_resolvent_envelope_crt`, `crt_u4_resolvent_gap_explicit`, `crt_u4_transfer_from_uSirk`,
  and `crt_uniform_mass_error_of_rayleigh_edges`.
- [BookProof/Qym/ChapterYangMillsTransverseChart.lean](BookProof/Qym/ChapterYangMillsTransverseChart.lean):
  `chart_sirk_error_le_budget_crt`.
- [BookProof/OSReconstruction/ContinuumManifest.lean](BookProof/OSReconstruction/ContinuumManifest.lean) §6b:
  `CrtPrecisionBudget`, `crt_precision_not_continuum`, `HorizonSchedule.dyadicCrtScale`,
  `dyadicCrt_round_eq_inv_horizon`, `exists_crtSystem_for_envelope`, and
  `exists_crt_precision_refinement`.
Honest boundary: this proves the finite-precision scaling, non-growth, and isometric bridge
identities unconditionally in standard Lean axioms (`[propext, Classical.choice, Quot.sound]`),
while constructing the gauge-invariant continuum operator and proving the Bałaban physical increment
envelope remain the open analytic tasks in C3/C7.

**Status (2026-12-06e): `U-C4` strict limit order + Kopperman boundary, the `C6` certificate structure and the reference-chain `C3d` increment series landed; `U-C1`–`U-C4` are now all closed.**
`BookProof/OSReconstruction/ContinuumManifest.lean` §8 adds `AscentStage` (`solver`,
`uvOccupation`, `infiniteVolume`, `sourceRemoval`, `osReconstruction`) with `rank`,
`rank_injective` and the four strict order lemmas (`solver_lt_uv`, `uv_lt_volume`,
`volume_lt_source`, `source_lt_os`); `strict_limit_order` bundles them with
`HorizonSchedule.krylovOrder_lt_two_horizon`.  The Stage-2 UV refinement is unbounded and
coupled: `exists_horizon_gt` (`∀ A, ∃ q, A < 4^q`), `exists_spacing_lt` (`∀ ε > 0, ∃ q,
a₀ / 2^q < ε`) and `exists_schedule_uv` (one scale does both).  The volume/source order is
backed quantitatively by the existing H6 `limit_order_noncommute`
(`BookProof/ChapterExternalSourceLimitOrder.lean`), not duplicated.  The Kopperman / **C9**
boundary is recorded as `phase_unique_not_forced`, `irMassGap_not_forced` and
`existence_settles_neither`, `Prop`-level witnesses that completion + OS reconstruction decide
neither phase uniqueness nor an IR mass gap.
`BookProof/BalabanRG/Convergence.lean` names the `C6` split as `C6Certificate` (scale sequence,
physical envelope, solver remainder, the pointwise `bound`, and the two summability fields),
with `summable_increments`, `has_limit`, `cauchy`, the instantiation
`c6Certificate_of_geometric` for a geometric physical envelope, and
`balaban_rg_convergence_of_c6` for `FTotal`.  `psiSeq_has_limit` and `psiSeq_cauchy` were
generalized to any `[NormedAddCommGroup E] [CompleteSpace E]` (existing `FTotal` uses
unchanged).
`BookProof/OSReconstruction/GaussianChainScales.lean` proves the physical half on the one
system where it is closed-form (reference chain, **C3d**): `streamCovariance_increment`
(`K_{n+1} - K_n = c^(2n)`), `summable_streamCovariance_increment` for `c² < 1`, and
`tsum_streamCovariance_increment` (`= 1/(1 - c²)`).
Verification: `lake build` of the three modules succeeds (`8028`/`8094` jobs, exit `0`, no
warnings on the touched modules); `#print axioms` on all 23 new/generalized declarations is
`propext`, `Classical.choice`, `Quot.sound` only.  Boundary: U-C4 is an order/boundary
statement, and C3d is the reference-chain inflow — neither constructs the interacting
continuum measure; the physical increment envelope for the interacting theory remains the
Bałaban/Riesz–Fischer input.

**Status (2026-12-06d): `U-C2` `2M`-tent Gegenbauer-to-Hermite bridge along `M(a)` and `U-C3` summable Cauchy-increment factorization landed; schedule documented in the book.**
`BookProof/OSReconstruction/ContinuumManifest.lean` §7 writes the explicit physical-sector
horizon embedding: on `ChapterGegenbauerCCR` §7's zero-padded physical-sector embedding
`tentEmbedHorizon`, `tentNumMat_mulVec_tentEmbedHorizon`,
`tentCommMat_mulVec_tentEmbedHorizon` and `tentShiftInvert_mulVec_tentEmbedHorizon` prove the
grade Hamiltonian, the `±1` commutator and the shift-invert resolvent commute with the
embedding (so the `+I` sector of `tent_ccr_full` is horizon-independent), and
`tentPoly_bridge` / `tentNormSq_bridge` prove the physical tent polynomial and its norm are
literally the `M`-independent `probHermiteQ` / `k!` at both horizons. Along the schedule, `horizon_mono`,
`spacing_antitone`, `schedule_tentPoly_bridge` and `schedule_physical_commutator_near_one`
(`O(1/λ)` Gegenbauer convergence) record the `M(a)` bridge, and
`tentShiftInvert_support_bound` gives the `1/(m + γ)` mirror contraction at any support
threshold. `BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean` §7b writes the `U-C3`
pieces: `uSirk_horizon_tolerance_as_budget` puts the proved `uSirk_horizon_total_tolerance`
right-hand side in `uSirkBudget` form; `uSirk_dyadic_inv_interval_bound` and
`uSirk_dyadic_error_interval_bound` prove `∑_{k ≤ q < n} (ε (q+1) + ε q) ≤ C / 6` uniformly on
every scale interval (the Cauchy form of solver-remainder summability); `uSirk_epsilon_dyadic_bound`
is the `(1 + C_hor) / 4^(q+2)` envelope; `abs_sub_le_sum_Ico`, `uSirk_c6_increment_split` and
`uSirk_c6_cauchy_increment_bound` give `|S n - S k| ≤ ∑_{k ≤ q < n} |Ŝ (q+1) - Ŝ q| +
(1 + C_hor) / 6`, and `tent_uSirk_c6_cauchy_increment_bound` specializes it to the `2M` tent
space (`C_hor = 0`, solver half `≤ 1/6`).  Boundary: the bridge is finite algebra along the
schedule (no `M → ∞` Cauchy statement for the physical approximants, no continuum Hilbert
space); `U-C3` controls only the solver half — the physical increment sum `∑ |Ŝ (q+1) - Ŝ q|`
remains the Riesz–Fischer / Bałaban RG input (**C3b–C3d**).  Both modules build (`8094` jobs,
exit `0`, no warnings on the touched modules); `#print axioms` on the new theorems is
`propext`, `Classical.choice`, `Quot.sound` only.  [EuclideanMomentHierarchy](Book/EuclideanMomentHierarchy.lean)
now documents `HorizonSchedule`, the `M(a) = (a₀/a)²` coupling and the §7 bridge.
`U-C4` remains open.

**Status (2026-12-06): `U-C1` coupled regulator schedule landed in `ContinuumManifest` §6.**
`BookProof/OSReconstruction/ContinuumManifest.lean` now carries `HorizonSchedule`: the dyadic
index `q ≥ 2`, the reference spacing `a₀ > 0`, the volume `L > 0`, the occupation cutoff
`R_q`, the coordinate capacity `D_q` and the precision as free data, with `spacing = a₀ / 2^q`,
`horizon = 4^q`, `tentDim = 2 M_q` and `krylovOrder = ⌊log₂ M_q⌋ + 3` derived, and
`toCutoff` / `toSolver` reading the C0 `PhysicalCutoff` / `SolverBudget`.  `regimeA_coupling`
proves Regime A's `a_q² M_q = a₀²`; `krylovOrder_eq_two_q_add_three` gives `m_q = 2q + 3` and
`krylovOrder_lt_two_horizon` the sub-horizon bound; `horizon_ge_sixteen` / `horizon_ge_eight`
put `M_q` in the tent theory's range; `horizon_commutator_unitNorm` is `‖[a_M, a_M†]‖_op = 1`
at the schedule's horizon; and `schedule_mehler_feasible` imports
`tent_uSirk_order_mehler_feasible` (`m_q ≤ M_q`, truth value `≥ 1 - m_q/M_q > 0`).  The two C0
controls hold at schedule level: `solver_never_refines_cutoff` (a solver change leaves
`(a_q, L, R_q)` fixed) and `horizon_unique_of_cutoff_fixed` (two schedules agreeing on
`(q, a₀, L, R_q)` agree on `M_q` and the cutoff, so varying `M_q` alone is the same regulated
Gaussian slice).  Boundary: the schedule is data with proved consistency — no `h_σ`
construction at each `q`, no extraction along it, no continuum claim, and Regime B's
extensive-volume floor is not imposed.  Module builds (`8094` jobs, exit `0`, no warnings);
`#print axioms` on the new theorems is `propext`, `Classical.choice`, `Quot.sound` only.
(`U-C2` / `U-C3` landed later the same day in 2026-12-06d; `U-C4` landed in 2026-12-06e.)

**Status (2026-12-05): `2M`-dimensional `±1`-commutator U-SIRK (`ChapterUltrafinitistSirk` §8) & quarantine of non-`±1` ladders.**
`BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean` Section 8 formalizes the concrete `2M`
`±1`-commutator U-SIRK theory (`tentNumMat`, `tentCommMat`, `tentShiftInvert`, `tentShiftedProp`,
`tentNumMat_mirror_ge`, `tentNumMat_lowerBounded`, `tentCommMat_opBound_one`,
`tentCommMat_mul_tentShiftInvert`, `tentShiftInvert_opBound`, `tentShiftInvert_mirror_bound`
giving `1/(M+γ)` mirror contraction, `tentShiftedProp_inv`, `tent_uSirk_exact_at_full_horizon` at
`m = 2M`, `tent_uSirk_converges_to_M_tol`, `tent_uSirk_order_mehler_feasible`,
`tent_uSirk_U4_stopping`, `tent_uSirk_c6_bound`, and the `M = 2` Gram replay `tent_uSirk_m2_id4_decideGram`),
[Book/UltrafinitistSMK.lean](Book/UltrafinitistSMK.lean) was refactored around this `±1`-commutator
U-SIRK formulation, and non-`±1`-commutator theories (`ChapterDeformedCCR` and `(M+1)` sharp-ceiling
Gegenbauer/U-SIRK) were moved to the appendix [Book/UltrafinitistAlternativeCCR.lean](Book/UltrafinitistAlternativeCCR.lean).

**Status (2026-11-30 to 2026-12-05): `H0–H6` graph closure, transverse-chart rank-`k` volume floor, and kernel/Strang/heat lemmas.**
Across `H0–H6`: (i) `ChapterYangMillsSecondQuantizationFockGraphNorm.lean` and
`ChapterYangMillsSecondQuantizationGraphNorm.lean` prove finite-particle graph closability, dense
`closureDom`, and `isClosed_graph_closureOp`; (ii) `ChapterYangMillsTransverseChart.lean` +
`Book/YangMillsSpectators.lean` + `scripts/check-mixed-slice-floor.py` (`898` checks) close the
non-diagonal overlap spectrum, Grassmannian slice, and sharp rank-`k` volume floor $\delta^{k/2}$
from unit columns and $\sum_i \sin^2\theta_i \le 1 - \delta$ alongside exact SIRK omitted-space
budget pricing; and (iii) `H1–H6` landed product-Mehler detailed balance/stationarity/multiplicativity,
commuting Strang defect vanishing, `strangWeight ≤ 1`, bounded heat semigroup factorization &
reflected-edge monotonicity, two-shift overlap bounds, and `dirichletPoly_translate` / response
monotonicity.

**Status (2026-11-29): `2M`-dimensional mirrored-tent Gegenbauer–Hermite ladder in `ChapterGegenbauerCCR`.**
Section 6 of `BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean` adds the `2M`-dimensional
mirrored-tent option (`tentWeight`, `tentGegenbauerCommDiag_trace_zero`,
`tentGegenbauerCommDiag_tendsto_pm_one`, `tentPoly_eq_probHermiteQ`,
`tentDot_tentCreOp_eq_tentAnnOp`, `tent_ccr_full`, `tent_ccr_involution`, `trace_tent_ccr_eq_zero`,
`tentCreOp_norm_sq_le`, `tentAnnOp_norm_sq_le`, `tent_mirror_mehler_suppressed`), eliminating the
`-M` boundary spike (`[a_M, a_M†] = +1` on `0 ≤ k < M` and `-1` on `M ≤ k < 2M`) while matching
`probHermiteQ k` identically for `0 ≤ k ≤ M` and damping all mirror modes `k ≥ M` by `(1 + M β)^{-1}`.

**Status (2026-11-28): López–Temme Gegenbauer→Hermite limit and constant-in-`M` interior CCR (`C_hor = 0`).**
`BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean` formalizes the pure-`ℚ` López & Temme (1999)
rescaled Gegenbauer→Hermite convergence (`gegenbauerRescaledQ_eq_factorial_mul`,
`lopez_temme_gegenbauer_to_hermite_rate`, `lopezCoeff_degree_bound`,
`lopezCoeff_degree_bound_zero`, `gegenbauerMoment_convergence_bound`,
`gegenbauerLadderSq_convergence_bound`) and constant-in-`M` interior CCR on `Fin (M + 1) → ℚ`
(`gaussDot_hermCreOp_eq_hermAnnOp`, `hermCreOp_hermAnnOp_eq_numOp`, `constant_ccr_interior`,
`constant_ccr_full`, `trace_constant_ccr_eq_zero`, `constant_ccr_horizon_invariant`,
`constant_ccr_ceiling_mehler_suppressed`). Three corollaries in
`BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean` (`krawtchoukNumMat_eq_hermCre_hermAnn`,
`uSirk_constant_ccr_U4_stopping`, `uSirk_constant_ccr_c6_bound`) specialize `U4` stopping to
`1 < (Δ_cert - E_tail) M` and dyadic `C6` solver remainders to `≤ 1 / 6`. Ceiling boundary `k = M`,
physical omitted-space norms, `C3b–C3d`, and continuum OS identification remain open targets.
*[Superseded in active proof plans on 2026-12-05 by the `2M` `±1`-commutator U-SIRK above; the `(M+1)` sharp-ceiling development is archived in `Book/UltrafinitistAlternativeCCR.lean`.]*

**Status (2026-11-27): U-SIRK finite-horizon convergence, `U2`–`U4`/`C6` bridge theorems, and $M \leftrightarrow a$ continuum-ascent blueprint.**
`BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean` lands the rational, Crouzeix-free `U-SIRK`
layer (`uHashimoto_shift_bound`, `uShiftInvert_perturbation_bound`,
`hashimoto_shift_transfer_identity`, `uKrylov_poly_transfer`, `uSirk_error_bound`,
`uSirk_error_bound_leaky`, `uSirk_converges_to_M_tol_log_steps`, `uSirk_exact_at_full_horizon`,
`uSirk_horizon_total_tolerance`, `uSirk_order_mehler_feasible`, `uSirk_isometry_decideGram`,
`uSirk_ritz_residual_bound`, `krawtchouk_uSirk_converges_to_M_tol`) together with the Section 7
`U2`–`U4` and `C6` bridge theorems (`opBound_transpose`, `uSirk_fullSpace_block_bound`,
`uSirkBudget`, `uSirkBudget_antitone_m`, `uSirkBudget_log_le`, `uSirkBudget_log_antitone_M`,
`uSirk_finite_M_certifies_U4_gap`, `uSirk_finite_M_certifies_U3_gap`,
`uSirk_schur_head_tail_positive`, `uSirk_U4_schur_head_tail_margin`, `uSirk_dyadic_order_eq`,
`uSirk_dyadic_inv_sum_eq`, `uSirk_dyadic_error_sum_bound`, `uSirk_c6_telescoping_bound`). This
discharges the rational block decomposition, non-growth, finite-`M` stopping, pure-`ℚ` Schur
coercivity, and uniform `≤ (1 + C_hor)/6` dyadic `C6` solver-summability arithmetic; physical
omitted-space norms, `C3b–C3d`, and continuum Bałaban / OS identification remain open targets.

**Status (2026-11-27): H0 QYM closed Hamiltonian, Gauss generator and Stone flow.**
`BookProof/Qym/ChapterYangMillsGaussHamiltonianClosure.lean` bridges the transported polynomial
Hamiltonian to `ymHamiltonian`, defines `hamClosure` as the unique self-adjoint extension from
ESA, and proves `[H̄, Ā] = 0` on the Gauss–polynomial core (`hamClosure_comm_gaussClosure_core`).
`BookProof/Qym/ChapterYangMillsGaussHamiltonianDomain.lean` proves bounded-operator domain
preservation (`bounded_preserves_closure_domain`) and reduces unbounded `[H̄, Ā] = 0` on `dom Ā`
to a joint-core Hamiltonian graph-norm density hypothesis
(`hamClosure_comm_gaussClosure_of_core_seq`).
`BookProof/Qym/ChapterYangMillsGaussRotationFlow.lean`,
`BookProof/Qym/ChapterYangMillsGaussGenerator.lean`,
`BookProof/Qym/ChapterYangMillsGaussFlow.lean` and
`BookProof/Qym/ChapterYangMillsGaussSkewAdjointDomain.lean` construct the residual colour rotation
flow `E(t) = exp(t • M)`, prove `𝒢_d` is its generator in `L²` via chain rule and dominated
convergence, kill the deficiency spaces `ker(Ā† ∓ 1) = 0`, and prove `Ā† = −Ā` (essential
skew-adjointness for Stone's theorem).  The joint-core graph-norm regularity input for `H̄` and
the ghost sector remain open.

**Status (2026-11-27): H3/C3 reference Gaussian cumulants and weighted normalization bounds.**
`BookProof/OSReconstruction/GaussianChainScales.lean` now proves Wick's recursion (`shellMoment_wick`)
and that all joint cumulants of order at least three vanish for the product Gaussian reference law
(`cumulant_shellMoment_eq_zero`, `cumulant_seven_eq_zero`).
`BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean` adds `partition_mass_of_action_event`
(`μ.real E * exp(−K) ≤ ∫ exp(−S) ∂μ` when `S ≤ K` on `E`), `normalized_insertion_limit`, and
`normalized_insertion_error` (`|∫ w F / ∫ w − target| ≤ ε / z` under `z ≤ ∫ w`).  Proving the
corresponding lower bound on $Z$ for the interacting Yang–Mills weight remains open.

**Status (2026-11-26): H7/C8 bridge gap invariance.**
`BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean` proves that an exponential
flow-gap estimate toward a fixed point is invariant under the cyclic unitary `OsFockBridge`:
`FlowGap P x m C ↔ FlowGapOn Q (U x) m C`, together with `map_stationary_space` and
`ground_projection_error_eq` transporting the full stationary subspace and operator-norm error.
The current work order uses the full stationary projection for the spectral claim.

**Status (2026-11-26): H7/C7 generator transport.**
`BookProof/OSReconstruction/ChapterGeneratorTransport.lean` proves that an `OsFockBridge`
intertwining two contraction flows carries a right derivative at `0` of the OS orbit to a right
derivative of the physical orbit (`generator_image`), that the right derivative is unique on
`Ici 0` (`generator_eq`), and hence that the transported generator value is unique
(`generator_image_unique`).  This is the infinitesimal (operator-level) half of C7, complementing
the flow-level gap invariance of C8; no generator self-adjointness or gap value is asserted.

**Status (2026-11-26): H7/C9 negative control.**
`BookProof/OSReconstruction/ChapterEquivalenceNoGap.lean` records the sharp separation: without
a positive floor on the multiplier density the transfer semigroup does not converge in norm to
the ground projection, so the Hamiltonian ↔ Euclidean equivalence data by itself cannot certify
a mass gap.  This is a negative control; no no-gap theorem for the physical theory is claimed.

**Status (2026-11-26): H6 Route B limit order.**
`BookProof/ChapterExternalSourceLimitOrder.lean` proves the non-commuting limit order and the
bounded response monotone in both volume and source (`finiteMagnet_nonneg`, `finiteMagnet_le_v`,
`finiteMagnet_mono_V`, `finiteMagnet_mono_J`, `finiteMagnet_mono_v`, and `finiteMagnet_lt_v`) on the
finite-volume benchmark `m_V(J) = v·VJ/(1+VJ)`: the source removed after the volume limit leaves
`v ≠ 0`, while the volume limit after removing the source leaves `0`.  The lift to the physical
nested-Fock measure is open.

**Status (2026-11-26): H6 Route B Gaussian expectation.**
`BookProof/OSReconstruction/ChapterGaussianSourceExpectation.lean` lifts the benchmark and its
bounds and source monotonicity (`sourceGaussian_expectation_nonneg`, `_le_v`, `_mono_V`,
`_mono_J`, `_mono_v`, `_lt_v`) to a
measure: `sourceGaussian V J v σ` is the Gaussian with mean `m_V(J)`, its expectation is exactly
`m_V(J)`, and it inherits both limit orders.  This is a measure-valued benchmark, not the
physical infinite-volume Higgs/φ⁴ expectation; no conditional prior or phase disintegration is
matched.

**Status (2026-11-26): H6 Route A finite-volume shift.**
`BookProof/Qym/ChapterShiftedVacuumEquivalence.lean` proves the algebraic input: at a Higgs
vacuum `v`, the radial curvature `μ²‖v‖²` is strictly positive and a transverse shift has no
quadratic term.  It now also proves that the radial factor is an exact square
(`1 + t + t²/4 = (1 + t/2)²`), hence the radial fluctuation never lowers the potential and
strictly raises it away from the two vacua `t = 0, −2` — the massive radial mode versus flat
Goldstone directions at finite volume.  The field redefinition at the Mehler/SIRK level and the
infinite-volume sector inequivalence remain open.

**Status (2026-11-26): H6 Route A Gaussian reference.**
`BookProof/OSReconstruction/ChapterDisplacedMehlerMean.lean` proves the Gaussian-reference
half of the field redefinition: the Gaussian centered at `v` is the translated centered
Gaussian, its mean is `v`, the fluctuation `h = φ − v` has mean zero and unchanged variance,
and its density is strictly positive at nonzero variance.  `integral_displaced` gives the Route A
change of variables `∫ f dγ_v = ∫ f(·+v) dγ_0`, and `displaced_reference_second_moment` gives
`∫ φ² dγ_v = σ + v²`.  The operator half of the redefinition is now exact on polynomials:
`ChapterYangMillsHermiteAnalytic.dirichletPoly_translate` (with `translatePoly` forming an additive
one-parameter action, with derivative commutation and the `translatePoly` form of the drift shift) gives
`dirichletPoly(p(·+v)) = (dirichletPoly p)(·+v) − v·(p'(·+v))`, i.e. the drift `X` becomes
`X − v` under translation — the algebraic counterpart of setting `φ = v + h`.  There is still no
Weyl conjugation of the interacting Hamiltonian, no nested-Fock vacuum `Ω_v` and no
infinite-volume sector result.

**Status (2026-11-26): H5 symmetric-boundary mean at density level.**
`BookProof/OSReconstruction/ChapterSymmetrizedGaussianMean.lean` proves that the equally
weighted mixture of the Gaussians centered at `±v` is a probability measure whose first moment
is zero, independently of `v` and `σ`.  The second moment is `σ + v²` (and hence the variance
is `σ + v²`, since the mean vanishes), separating the common Gaussian fluctuation from the
separation of the two centers.  `symmetrizedGaussian_neg_invariant` shows the mixture is
invariant under `x ↦ −x`, and `symmetrizedGaussian_odd_moment_eq_zero` deduces that every odd
moment vanishes — the distribution-level form of the symmetric average.  This is the
density-level form of the symmetric-average
`⟨φ⟩ = 0` mechanism; no physical ground state, infinite-volume sector or cluster statement is
implied.

**Status (2026-11-26): H5 overlap collapse.**
`BookProof/OSReconstruction/ChapterOverlapCollapse.lean` proves that the coherent overlap of the
unshifted reference with a spatially constant shift `v` across `N` modes is
`exp(−N v²/2)` and tends to zero as `N → ∞` for `v ≠ 0` — the Gaussian/coherent-level
Kakutani bound.  The quantitative threshold is also proved: for `ε > 0`, once
`N > 2·log(1/ε)/v²` the overlap lies below `ε` (`coherentOverlap_const_lt_of_large`, generalized to
`coherentOverlap_lt_of_norm_large` for any shift with `‖w‖² > 2·log(1/ε)`), while at every finite
`N` it is strictly positive.  `coherentOverlap_tendsto_zero_of_norm_sq_tendsto_atTop` removes the
constant-shift restriction: any sequence of shifts whose squared norm diverges has vanishing
overlap, by the Gaussian form alone.  For two constant shifts `q, k` the overlap is
`exp(−N(q−k)²/2)` and collapses whenever `q ≠ k`; `coherentOverlap_add_right` records the
translation invariance that reduces the two-shift case to the one-shift case;
`coherentOverlap_antitone_dist` makes the overlap antitone in the separation norm, and
`coherentOverlap_const_const_strictAnti` makes the two-shift overlap strictly decrease with the
mode count.  The lift to the physical Higgs/φ⁴ ground states and
the symmetric-average / tachyonic failure modes remain open.

**Status (2026-11-26): H4 bounded transfer.**
`BookProof/Sirk/ChapterHeatSemigroupBoundedTransfer.lean` proves the bounded-generator half of
the missing Euclidean transfer: operator-norm convergence `A_n → A₀` implies convergence of the
heat semigroups `exp(−τ A_n) → exp(−τ A₀)` at every fixed time, via continuity of
`NormedSpace.exp` with the `NormedAlgebra ℚ` restriction instance for `E →L[ℂ] E`.  `heatSemigroup_zero` and
`heatSemigroup_continuous_time` record the identity at time zero and continuity in the time
parameter at a fixed generator.  The unbounded strong-resolvent-to-heat theorem is still open;
the bounded result does not replace it.

**Status (2026-11-26): H4 resolvent-to-heat bridge (bounded).**
`BookProof/Sirk/ChapterResolventToHeatSemigroup.lean` connects H4's resolvent hypothesis to the
bounded transfer: since inversion is continuous at a unit of the Banach algebra `E →L[ℂ] E`
(`NormedRing.inverse_continuousAt`), norm convergence of `(A_n + γ)⁻¹` at one resolvent point
implies norm convergence of `A_n`, hence of the heat semigroups.  A quantitative bound
`‖A − A₀‖ ≤ ‖A₀+γ‖ ‖R₀−R‖ ‖A+γ‖` is also proved, and `heatSemigroup_continuous` /
`heatSemigroup_tendsto_joint` give joint continuity in time and generator.  This is still the
bounded case; each `A_n + γ` is assumed invertible and no unbounded/strong-resolvent theorem is
claimed.

**Status (2026-11-25): H0 landed (core level).**
`BookProof/OSReconstruction/ChapterOuterSemigroupFactorization.lean` proves that on each
$N$-particle outer sector the Stone flow of a self-adjoint one-particle operator is the
$N$-fold tensor power `Γ(U t)`: `tpow_add` gives the one-parameter group law,
`fockOrbit_add` carries it to the completed sector, `fockOrbit_zero_sector` pins the empty
vacuum, and `sector_flow_is_tensor_power` is the factorization statement itself (with
`ChapterFlowDGammaEsa.hasDerivAt_fockOrbit` supplying the sector derivation).  This is the
core-level factorization of H0's acceptance, not the unbounded operator equality
$e^{-\tau d\Gamma(h)}=\Gamma(e^{-\tau h})$ on $L^2$; H1–H7 remain open.

**Status (2026-11-25): H2 landed (midpoint ordering).**
`BookProof/ChapterSymmetricTimeStepOrdering.lean` proves in the exact Heisenberg/BCH model
that the symmetric Strang step $\exp(aX/2)\exp(bY)\exp(aX/2)$ equals $\exp(aX+bY)$ (no first
BCH commutator), while the endpoint Lie step differs by $\tfrac{ab}{2}Z$ — the negative
control against endpoint time-slicing of a Weyl-ordered cross-term Hamiltonian.  The bounded
operator-norm product formula now lands separately in `ChapterTrotterProduct`; the unbounded
form-sum version remains open, and `ChapterSirkTrotterKato` proves a different statement (strong
resolvent convergence of a family), as the readiness ledger requires us to note.

**Status (2026-11-27): H1 detailed balance of the Mehler kernel.**
`BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean` now proves the stationary-
Gaussian reversibility input in the convention of that kernel:
`mehlerKernel_detailedBalance` is the pointwise identity `exp(−x²)k(x,y) = exp(−y²)k(y,x)`, from
the symmetric reduced exponent `−(x² + y² − 2ρxy)/(1−ρ²)`; `mehlerKernel_stationary` integrates it
over the starting point to get `∫ exp(−x²)k(x,y) dx = exp(−y²)`.  The product-level half is also in place:
`mehlerProductKernel_detailedBalance` multiplies the one-coordinate identity over `Fin d`, and
`prod_gaussWeight_eq_exp_sum` writes the product stationary density as `exp(−Σx_i²)`;
`mehlerProductKernel_integral` and `mehlerProductKernel_stationary` then give Markov
normalization and stationarity on `Fin d → ℝ` by Fubini over the finite index type.
`mehlerProductOp_inner_symm` extends the conditional pairing symmetry to the finite-mode product
kernel, using `mehlerProductKernel_detailedBalance` and Fubini over the two product configurations.
`mehlerProductOp_nonneg_of_nonneg` and `mehlerProductOp_weighted_inner_nonneg` lift that same
order half to the finite-mode product kernel.  `mehlerOp_nonneg_of_nonneg` and
`mehlerOp_weighted_inner_nonneg` give the Markov/order half of
the same operator convention, and `mehlerProductKernel_pos` lifts kernel positivity to the finite
mode product.  At stationarity `mehlerProductKernel_zero_indep_start` makes the product kernel
independent of the start and `mehlerProductKernel_zero_eq` writes it as the product Gaussian
density.  `mehlerOp_inner_symm` lifts the pointwise balance to the `L²(γ)` pairing
`∫ γ·(Tf)·g = ∫ γ·f·(Tg)`, by Fubini plus detailed balance, **conditionally** on integrability of
the joint product integrand; an unconditional statement for all `L²(γ)` classes needs the
boundedness of `T` on that space.  The physical field normalization remains open.

**Status (2026-11-27): H2 exact time-slicing at midpoint and endpoint ordering.**
`BookProof/ChapterSymmetricTimeStepOrdering.lean` now carries the finite `N` version of
`cft_path.md`'s time-slicing step. `exp_Ngen_pow` makes the Heisenberg exponential a
one-parameter subgroup; `symmetric_time_step_pow` shows `N` midpoint (Strang) steps give exactly
`exp(N(aX+bY))` with no accumulated ordering error; `endpoint_time_step_eq_exp` and
`endpoint_time_step_pow` compute the plain Lie step and show its central Weyl cocycle accumulates
as `N·ab/2`; `endpoint_pow_ne_symmetric_pow` rules out endpoint slicing at every positive step
count when the commutator is nonzero.  This is the exact finite-dimensional analogue of the
continuum sum in `cft_path.md` §§1–3, complementary to the bounded product formula in
`ChapterTrotterProduct`; no unbounded form sum, Euclidean measure or physical Hamiltonian is
involved here.

**Status (2026-11-27): H3 finite marginals of the infinite path measure.**
`BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean` now identifies the law of the history
up to every time `n`: `trajMeasure_map_history` gives the general Ionescu–Tulcea formula
(initial law composed with `partialTraj κ 0 n`), `mehlerPathMeasure_history` specializes it to the
Dirac start and Mehler kernels, and `mehlerPathMeasure_history_projective` proves the family is
compatible under restriction to earlier times. This covers all `Iic n` marginals, not just times
`0` and `1`.  What remains open is the *identification* of these marginals with the `L`-indexed
finite-slice `pathMeasure` family, the interacting `N → ∞` weight limit and positive-time RP.

**Status (2026-11-25): H3 landed (one slice only).**
`BookProof/ReflectionPositivity/ChapterMehlerSliceReflectionPositivity.lean` identifies the
Mehler-kernel slice measure and proves its OS form nonnegative both directly (square of a
conditional expectation) and through `fkMeasure`/`fk_reflectionPositive`;
`fkOSForm_eq_kernel_square` is the exact identification of the two forms and
`mehlerSliceMeasure_univ` shows the slice kernel measure is a probability, and
`ChapterTwoSlicePathMeasure` builds the two-slice path measure and proves it a probability
by Tonelli, and `ChapterThreeSlicePathMeasure` extends this to three slices by two Tonelli
steps in path order.  Generalizing to arbitrary `N` was attempted with a recursive path type,
but the required measurable-space recursion (`Measurable (fun p => p.1)` into a `comap` space)
is not discharged by the available instances. A `Fin (N+1) → ℝ` path space was then developed:
`ChapterFinitePathMeasure` proves the base splitting at the last coordinate (`pathBase_split`)
and the kernel-product factorization (`pathDensity_last`) with zero-step normalization;
`ChapterPathMeasureInduction` closes the Tonelli induction, so the general `N`-slice path
measure is a probability for every admitted schedule (`pathMeasure_univ`), and
`ChapterWeightedPathMeasure` attaches the Strang weight, bounding its path integral by
`exp(−ε N m)` for a potential with floor `m` (`weighted_pathMeasure_le`), and
`ChapterContinuousTimeWeight` shows that at `ε = T/N` the constant-potential factor is exactly
`exp(−T c)` for every `N > 0`.  The measure convergence to continuous time remains open; and
`BookProof/ReflectionPositivity/ChapterMehlerKernelSemigroup.lean` proves the Gaussian
convolution law `∫ K_ρ(x,z)K_σ(z,y) dz = K_{ρσ}(x,y)` for the N-slice composition, iterated in
`mehlerKernel_integral_mul_three` to the three-slice path integral, and
`pathIntegral_eq` to any nonempty finite slice schedule (the nested path integral equals the
kernel at the product parameter), `pathIntegral_exp_schedule` shows the exponential schedule
$\rho_N=e^{-T/N}$ reproduces the continuous-time kernel exactly after $N$ slices, and
`tendsto_pathIntegral_linear` shows the Euler schedule $\rho_N=1-T/N$ converges to it as
$N\to\infty$, and `ChapterStrangPotentialWeight` gives the exact Strang weight
$\exp(-\epsilon V(q_0)/2 - \epsilon\sum_{j=1}^{N-1}V(q_j) - \epsilon V(q_N)/2)$ with its
endpoint/interior factorization and the constant-potential total factor `exp(−(εN·c))`.
The `N`-slice product **measure**, the $N\to\infty$
Feynman–Kac limit, the interacting potential weight and the full positive-time algebra are
**not** proved; H3 is not complete.

**Status (2026-11-26): H3 infinite Mehler path measure.**
`BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean` builds the Mehler one-step Markov
kernel (`mehlerStep`) and feeds it to Mathlib's Ionescu–Tulcea theorem
(`trajMeasure`), obtaining a probability measure `mehlerPathMeasure ρ hρ x` on infinite paths
`ℕ → ℝ`.  `mehlerPathMeasure_step` identifies the joint law of the history up to `n` and the
next position as the kernel-composition law.  `mehlerPathMeasure_eval_zero` (via the general
`trajMeasure_eval_zero`) pins the first coordinate to the starting Dirac `x`, the anchor of the
finite-marginal identification.  `mehlerPathMeasure_eval_one` further identifies the law of the
position at time `1` with the first Mehler kernel density, so the first two coordinates agree
with the two-slice `pathMeasure`.  This is the infinite discrete-time
measure only: the full finite marginals are not identified with `pathMeasure`, no continuum limit
`ε = T/N → 0` is taken, and the interacting Strang weight is absent.

**Status (2026-11-26): H3 projective consistency at the last slice.**
`BookProof/OSReconstruction/ChapterPathMeasureMarginal.lean` proves `pathMeasure_marginal`:
dropping the final time slice of `pathMeasure x ρ` by the coordinate projection gives exactly
`pathMeasure x (fun j => ρ j.castSucc)`, the measure with the final Mehler kernel removed.
This is the consistency relation the Ionescu–Tulcea extension needs to pass from the finite
family to a measure on infinite paths; it does not construct that limit measure or prove
convergence to continuous time.  `dropLastIter_apply` records that iterated dropping preserves
every retained coordinate, the pointwise counterpart of `pathMeasure_marginal_iter`.

**Status (2026-11-25): H1 landed (one-slice density).**
`BookProof/ReflectionPositivity/ChapterMehlerTransitionDensity.lean` defines
$K_\rho(x,z) = (\sqrt{\pi(1-\rho^2)})^{-1}\exp(-(z-\rho x)^2/(1-\rho^2))$ for $\rho^2<1$ and
proves positivity, unit mass, the identity with `FeynmanKac.freeTransferKernel` at stiffness
$2/(1-\rho^2)$ and drift $\rho x$, and that `mehlerOp ρ f x = ∫ f(z) K_\rho(x,z) dz`; the
stationary slice is $K_0(x,z)=(\sqrt\pi)^{-1}e^{-z^2}$, independent of $x$ (hence not symmetric
in the two configurations).  This is
the one-slice identity. H3 subsequently constructed finite path measures and the
discrete trajectory described above. Its interacting continuous-time identification
and physical reflection-positivity argument remain open.

---

## Balaban Yang–Mills and the continuous-momentum Hamiltonian

**Work order, 2026-11-24 (corrected 2026-12-19 for direct-Fourier `book.tex` QYM).** Reuse the October archive's existence theorem for its four-dimensional Wilson family strictly as an **external mainstream-comparison target** (`CF4`). The formalization comparison target on the nested side is the direct-Fourier continuous-momentum Hamiltonian `ymMomContModel` ([`ChapterYangMillsMomCont.lean`](BookProof/Qym/ChapterYangMillsMomCont.lean), `Y11` DONE). Two choices matter from the first lemma. Wilson links, plaquettes, mesh and volume belong solely to the Bałaban-side mainstream regulator. On `book.tex`'s decoupled inner space $L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)$, $[\partial_{x_j}, A_{k a}] = 0$ and $\partial_{x_j}^\dagger = -\partial_{x_j}$ make $\frac{1}{2}[W_{ia}, U_{ia}] = 0$ vanish identically, so spatial derivatives enter **strictly in quadratic order** and 3D Fourier transform maps $\partial_{x_j} \mapsto i k_j$ **directly into continuous spatial momentum $\vec{k} \in \mathbb{R}^3$ without any convolution** (`h_QYM^cont = h_0 + g² V_4`; any $\int \widehat A_i^b(q)\widehat A_j^c(k-q)\,d^3q$ convolution occurs only in classical-field / mainstream comparison pullbacks such as `qym_magnetic_packet`). Euclidean time remains available for reflection and the forward transfer semigroup. Independent derivative jets and a spatial lattice are unnecessary on this continuous-momentum side. Residual gauge/color symmetry (`Q_a^color`, `k·π_A`), `Y2`/`Y4` on `ymHamiltonian`, and positive physical states still keep their own explicit hypotheses.
[Hamiltonian and spectral targets](softmodes.md) · [Public existence theorem](../OpenAI-YM-20261028/Solution.lean)

1. **Retain the actual witness.** In the archive's pinned environment, specialize
   `YangMills.jointExistence` to a matching simple gauge group and representation.
   For the SU(3) target supply its simplicity data. The supplied SU(2) specialization
   is a useful first check. Keep the chosen Wilson family fixed *before* choosing the
   increasing volume order and its refinement. Carry the same hierarchy and selected
   character through reconstruction. The Wilson convergence statement concerns the
   unselected correlations. Passing to a particular phase requires the archive's
   phase disintegration and a matching nested state. Use the detailed construction
   when contact data or an OPE reader is needed. Uniqueness of the vacuum in a
   selected reconstruction leaves uniqueness across phases and models open.
   [Exact quantifiers](../OpenAI-YM-20261028/ChallengeSpec.lean) ·
   [Detailed witnesses](../OpenAI-YM-20261028/Construction.lean)
2. **Start with one gauge-invariant smeared insertion.** Select an actual archive
   token and its normalized stencil. Specify its proposed nested observable from
   smeared field strengths with color indices contracted, and prove its gauge
   invariance, normalization and vacuum centering. A magnetic component alone does
   not identify the archive's stress trace. Compare a pair at separated positive
   Euclidean times on smooth tests. Prove convergence of the difference between
   the Wilson smears and nested heat-semigroup matrix elements in the archive's
   mesh-then-volume order, with explicit uniformity in test seminorms. A first
   pair checks the dictionary. Identification requires compatible estimates on a
   generating family of words, reflection, state and time translations.
   [Wilson smearing](../OpenAI-YM-20261028/WilsonBridge.lean) ·
   [Ordered extraction](../OpenAI-YM-20261028/YM/Extraction/Limits.lean)
3. **Assign each error to the construction that produces it.** On the Wilson side
   prove or import bounds for the chosen blocking map, local gauge normalization,
   small-field estimates, large-field tails and running parameters with insertions.
   On the nested side define the closed physical inner operator, its bosonic outer
   lift for pure YM, and the populated stationary cyclic state
   used for expectations. Bound smearing, Hermite tails, rational-solve error and
   arithmetic independently. Use C3–C6 only with the hypotheses verified for the
   same observable and scales. The local summable-increment theorem assembles an
   input estimate. It supplies no gauge-theory increment bound by itself.
   [Local RG convergence lemma](BookProof/BalabanRG/Convergence.lean)
4. **Reconstruct, then state the spectral consequence at its proved scope.**
   Equality of the positive-time forms on the generating algebra induces an isometry
   of the OS quotients. Prove density on both sides and intertwining of the forward
   semigroups for all times. This identifies the relative self-adjoint generators in
   the selected cyclic representation. To transfer a positive gap also transport
   the entire ground projection. Alternatively prove a uniform exponential bound
   on the ground-complement heat semigroup there. A short-distance OPE, vacuum
   uniqueness or decay in a single trial channel supplies no such infrared bound.
   Existence and the comparison of theories can progress without a gap theorem.
   [Reconstruction bridge](../OpenAI-YM-20261028/HierarchyBridge.lean) ·
   [Strong-coupling and spectral coverage work](softmodes.md#continuous-momentum-hamiltonian-and-spectral-target)

The adapter is proposed. Keep the archive on Lean 4.32 and the local proof on its
pinned Lean 4.28 until an explicit port or checked correspondence exists. The separate
`balaban-lean` repository formalizes the low-temperature O(N) **spin** model. Its
estimates require new hypotheses to apply to Yang–Mills.
[Archive verification scope](../OpenAI-YM-20261028/README.md) · [Spin-model scope](../balaban-lean/README.md)

## Detailed continuum-limit programme (2026-11-15)

This is the execution guide for the **LLM-Lean4-specialist**. It supersedes the forward
ordering of E0–E5/B0–B3 and the historical task lists below; their proofs, corrections and
dated verification reports remain evidence. No compilation, proof replay or numerical
experiment is performed by this planning update. The QYM-first project priority remains.

The goal is a continuum **four-dimensional Euclidean field theory associated with the
specified nested Hamiltonian**, with one identified observable/state dictionary throughout.
Four-dimensional means three physical spatial coordinates and Euclidean time, not four
independent Gaussian coordinates. Mehler coordinates organize the regulated analysis;
Bałaban-style multiscale bounds control removal of physical cutoffs; SIRK controls solver
and compression errors; half-space OS reconstruction identifies the resulting dynamics.
Each has a different proof obligation.

### Existing existence theorem and the remaining identification problem

Use the existence result already supplied by
[the October archive](../OpenAI-YM-20261028/README.md), inspected at revision
`3456e5e75cf8d4cd558955a5c7638fba2d68f464`. In
[Solution.lean](../OpenAI-YM-20261028/Solution.lean), `YangMills.jointExistence` proves
`YangMills.JointExistence`. Its
[exact contract](../OpenAI-YM-20261028/ChallengeSpec.lean) chooses a Wilson family before
the volume order, then a refinement and **one hierarchy** satisfying Wilson convergence,
reconstruction, separated OPE and the trace test. The detailed
[construction](../OpenAI-YM-20261028/Construction.lean), `YangMills.constructed`, retains
phase, OPE-reader and contact data for the same witness. This is the existing
Wilson/Bałaban-side continuum-existence input, not a construction to start over from zero.

**Existence is available there; uniqueness of the continuum theory is not.** A selected
phase's unique invariant vacuum is not uniqueness of the phase, regulator limit, contact
prescription or theory. Keep inequivalent or nonstandard realizations compatible with
the stated contract in scope until a stronger theorem excludes them. Do not silently
replace mathematical uniqueness by a preference for the usual physical interpretation.
The archive explicitly leaves positive mass gap and general exclusion of continuous-mass
generalized free fields outside its public result. Its finite-Wick trace exclusions have
their stated, narrower comparison class.

The missing theorem here is identification: an existentially chosen Wilson hierarchy
need not be the continuum limit of our particular nested-Fock Hamiltonians. Work on two
compatible paths:

1. **Reuse and realize a selected existing witness.** Retain its family, extraction order,
   hierarchy, phase, field labels and contact prescription. Construct a Mehler/nested
   realization of its cyclic physical representation and prove the observable/flow bridge.
2. **Construct the nested regulator limit and compare.** Prove the uniform estimates for
   our actual family, then establish that its separated hierarchy equals an admissible
   selected archive hierarchy. A generic existence theorem cannot choose our prescribed
   family without such a compatibility theorem; absence of uniqueness makes this explicit.

A common Hilbert-space dimension, a fitted two-point function or a Hamiltonian gap is not
that bridge. Full agreement on a generating observable algebra with the relevant domains
can determine a cyclic representation without proving uniqueness among all continuum
limits. An abstract reformulation of the archive's OS Hamiltonian as `dGamma(h)` must
also identify the **specified** inner `h`; it cannot merely rename an unrelated generator.

### Source-present machinery and its actual scope

These are static source readings; their theorem assumptions must be checked again by the
specialist rather than inferred from a module's title.

- [ObservablePrior](BookProof/OSReconstruction/ObservablePrior.lean),
  [PriorRefinement](BookProof/OSReconstruction/PriorRefinement.lean) and
  [ContinuumPrior](BookProof/OSReconstruction/ContinuumPrior.lean) give normalized
  information propositions, joint correlations, marginal/refinement invariance and monotone
  support-exhaustion limits. `ContPrior` **takes a probability measure as input**. It does
  not construct an interacting Euclidean measure or a limit of field theories.
- [MehlerMeasure](BookProof/EuclideanFock4D/MehlerMeasure.lean) proves invariance of
  `gaussianE 4`. It is a finite-coordinate control. Product-Hermite and Mehler transfer
  results provide bases, cores and Gaussian conjugations, not spacetime covariance of
  an interacting field on `R^4`.
- [FeynmanKac](BookProof/ReflectionPositivity/FeynmanKac.lean) and
  [LatticeFreeField](BookProof/ReflectionPositivity/LatticeFreeField.lean) provide the
  boundary-conditioned mean-of-squares RP mechanism and a Gaussian lattice action split.
  Normalization, continuum covariance and the physical interacting-state identification
  still need their own proofs. Local non-Gaussian potentials can also split at the
  reflection plane; degree four is not a universal obstruction to this method.
- [HalfSpaceComplex](BookProof/OSReconstruction/HalfSpaceComplex.lean) already supplies
  the complex Hilbert-space carrier and completeness. Older prose calling complexification
  wholly absent is superseded. Concrete state/field/semigroup compatibility remains open.
  [MultiplierSelfAdjoint](BookProof/OSReconstruction/MultiplierSelfAdjoint.lean) and the
  half-space exponential modules construct or identify flows under their multiplier/flow
  hypotheses; they do not instantiate the physical interacting model.
- [BalabanRG/Convergence](BookProof/BalabanRG/Convergence.lean) converts a summable
  increment bound to a limit. Its `FTotal` is an `ell²` sum of fixed 64-coordinate sectors.
  [BlockOperator](BookProof/BalabanRG/BlockOperator.lean) averages component slots at a
  cell. Replace these prototypes by the actual spatial/gauge coarse maps before using
  their names as an RG construction. The physical summable bound is not proved there.
- [SirkTrotterKato](BookProof/Sirk/ChapterSirkTrotterKato.lean) transfers assumed strong
  resolvent convergence to locally uniform **real-time** flow convergence.
  [SirkTrotterKatoGalerkin](BookProof/Sirk/ChapterSirkTrotterKatoGalerkin.lean) and
  [YangMillsFriedrichsLimit](BookProof/Qym/ChapterYangMillsFriedrichsLimit.lean) have
  bounded-operator regimes; they are not unbounded interacting continuum-limit proofs.
  Heat-semigroup transfer under a common lower bound is an additional stated task.
- [SirkEndToEnd](BookProof/Sirk/ChapterSirkEndToEnd.lean), truncation, finite-precision
  and resolvent-transfer modules supply conditional approximation receivers. Seed/range
  invariance and rational-approximation inputs must be read literally. An ordinary Krylov
  subspace is not generally invariant under the full resolvent. Reuse
  [softmodes.md](softmodes.md) **U0–U6** for leakage, tails, spectral coverage and constants.

### Intermediate archive results to reuse, in order

Read the following source interfaces before porting large dependency cones. The declaration
names below exist **in the archive**; they are not local `BookProof` declarations.

1. [WilsonBridge](../OpenAI-YM-20261028/WilsonBridge.lean): `energy_eq`, `law_eq`,
   `moment_eq`, `smear_eq`, `fromWilson`. These explicitly tie action, normalized law,
   insertions and separated smearings to the public Wilson family. Use their commuting
   diagram as the template for our Hamiltonian-to-Euclidean dictionary. `fromWilson`
   consumes an `Ordered` extraction; it does not itself prove the multiscale estimates.
2. [Extraction/Limits](../OpenAI-YM-20261028/YM/Extraction/Limits.lean):
   `Order.upon` retains an `Ordered` witness under refinement, and `Order.determined`
   identifies two smooth separated kernels obtained from the **same family and order**.
   This conditional uniqueness is useful for our bridge despite the absence of global
   theory uniqueness. `Order.evaluated` needs the additional `Meshes` compact-uniform
   hypothesis to pass moving lattice points to point values; a smeared limit or smoothness
   of the limiting kernel alone does not supply it.
3. [HierarchyBridge](../OpenAI-YM-20261028/HierarchyBridge.lean): `regular`, `hierarchy`,
   `wilsonLimit`, `publicReconstruction`, `publicOPE`. The regularity interface includes
   insertion locality and the bare-coefficient/log-inverse-mesh asymptotics. The hierarchy
   records selected and unselected correlations separately. Reconstruction and OPE consume
   the corresponding completed data for the **same** `Final` witness and reader.
4. [YM/Nonperturbative/Continuum](../OpenAI-YM-20261028/YM/Nonperturbative/Continuum.lean):
   `contacts_on`, `continuum`, `continuum_with_position_tests`. Their important reusable
   structure is simultaneous extraction, reconstruction, OPE and contact resolution, with
   `M.basis = Q.port`. Preserve that equality and witness dependency through every adapter;
   do not combine independently selected continuum and OPE witnesses.
5. [ContactBridge](../OpenAI-YM-20261028/ContactBridge.lean): `contactDistribution` produces
   a continuous functional on compact smooth tests whose separated restriction is the
   stated hierarchy, assuming its contact data. Use it to avoid rebuilding that extension
   for the selected archive witness. It does not prove uniqueness of contact terms, raw
   lattice convergence at collisions, or unrestricted-test reflection positivity.
6. [TraceBridge](../OpenAI-YM-20261028/TraceBridge.lean): `publicTrace` transfers the centered
   stress-trace short-distance law and its specified finite-Wick exclusions. First identify
   our physical observable with that trace, including electric and magnetic contributions;
   a magnetic component or ordinary polynomial degree is not sufficient. The local
   [free-mode exclusion](BookProof/Sm/ChapterSmFreeModeExclusion.lean) is also a conditional
   diagnostic with a finite comparison class, not an all-model classification.
7. [CompactCheck](../OpenAI-YM-20261028/verification/CompactCheck.lean): `compactCoefficient`
   and `compactRemainder` turn the public OPE contract into compact separated-set bounds.
   They are useful for a uniform-observable error norm; they do not by themselves give
   tightness of fields or an infrared estimate.
8. [VerifyJoint](../OpenAI-YM-20261028/VerifyJoint.lean),
   [Usage](../OpenAI-YM-20261028/verification/Usage.lean) and the archive's negative controls
   show how to check exact endpoint types, reachable definitions and transitive axiom
   footprints. Port that evidence discipline as well as mathematics. A standard-axiom
   footprint alone does not establish that two endpoint definitions agree.

The archive pins Lean **4.32.0** and this project **4.28.0**. Prefer a small standalone
adapter/specification and the minimum useful lemmas; pin all source/dependency revisions
and inspect licenses. A cross-version correspondence is a theorem/proof artifact to build,
not a working import assumed by prose. External verification logs remain dated evidence;
no replay is claimed here. Do not add the archive's conclusion as an untracked axiom.

### C0 — bind the physical object, reference state and cutoffs once

Start with **pure nonabelian QYM**, using the concrete gauge group/representation of the
chosen local Hamiltonian and a matching archive specialization. A smaller SU(2) control
requires its own explicit coefficient/representation adapter; it does not silently replace
the existing SU(3)-indexed model. Fix a renormalized observable scale and normalization,
bare-coupling/counterterm trajectory, boundary condition, physical sector and gauge quotient.
The final regulated Hamiltonian remains

```text
H_sigma = dGamma(h_sigma)
        = sum_ij <e_i,h_sigma e_j> Cdag(e_i) A(e_j).
```

The complete specified interacting **inner** operator, with scalar terms, is enclosed
between outer creation on the left and annihilation on the right. The fixed
99-coordinate QYM realization supplies a comparison with independent jet variables.
Construct the nested momentum operator on packets. An equivalence claim for the
99-coordinate model would require a separate map of domains and actions. Track Wilson
spacing and volume on the archive side, smearing on both sides, and Mehler occupation
cutoff, Krylov rank, rational order and precision on the numerical side. Increasing
the rank of a fixed projected solve advances neither the Wilson limits nor removal of
a physical smearing.

Select the spatial information prior and its joint law. A nonempty reference state is
necessary for the manuscript's number-preserving observables: `H Omega_out=0` and such
observables annihilate the empty outer vacuum. A general informational prior need not be
stationary or a ground state. For vacuum OS reconstruction establish ground-state/positive
energy conditions in the chosen physical cyclic sector; for mixed or infinite-information
limits use a GNS state, not a normalized infinite-occupation vector in ordinary outer Fock.
On a ground sector use `K_sigma=(H_sigma-E_ref,sigma I)|cyclic >= 0` as **relative**
dynamics. This does not erase inner constants: `h+cI` changes `H` by `c N_out`.

**Acceptance:** one witness/manifest binds all these choices, the positive-time algebra,
field labels, renormalized smearings and the comparison archive hierarchy. Do not accept
an arbitrary reference vacuum or field law in place of the specified physical object.

**Landed 2026-11-15, in the finite form below.**
`BookProof/OSReconstruction/ContinuumManifest.lean` writes the binder down and proves the
identities and rejections it has to support. No `sorry`; axiom footprint of every theorem
below `{propext, Classical.choice, Quot.sound}` only (`Work/ContinuumManifestAudit.lean`).

* **The manifest.** `NestedSpec` binds the specified inner column family `h_sigma`, the
  **physical cutoff** `(a, L, R)` (`PhysicalCutoff`), the **solver budget** `(m, q,
  precision)` kept separate from it (`SolverBudget`), the renormalized scale, the colour
  rank and the reference energy. `NestedSpec.finalHamiltonian` is `H_sigma = dΓ(h_sigma)`
  and `numberOperator` is `N_out = dΓ(1)`, on the corpus's finite-mode Fock algebra — the
  same operator the manuscript writes as `Σ_ij ⟨e_i, h_sigma e_j⟩ C†(e_i) A(e_j)`.
* **`h + cI = H + c N_out`, and nothing else.**
  `NestedSpec.finalHamiltonian_shift` proves the shifted manifest's Hamiltonian is
  `dΓ(h_sigma) + c • dΓ(numberCol)`, and `NestedSpec.relativeGenerator_shift` that the
  reference subtraction `K_sigma = H_sigma − E_ref • 1` moves by the same `c N_out`.
  `NestedSpec.relativeGenerator_vac` records that `K_sigma Ω_out = −E_ref • Ω_out`: the
  subtraction is relative dynamics and does not erase the inner constant.
* **The inner object is recoverable.** `dGamma_injective` proves `dΓ` determines its
  one-particle matrix (via `dGamma_oneVec` and `onePartVec_apply`), hence
  `NestedSpec.inner_eq_of_finalHamiltonian_eq` and `NestedSpec.finalHamiltonian_eq_of_inner_eq`:
  "the same `dΓ`" is a statement about `h_sigma`, not about notation.
* **The negative controls.** `shift_changes_model` rejects a nonzero inner constant shift;
  `droppedInteraction_rejected` rejects any other inner column family (in particular the
  free part, i.e. a discarded interaction); `krylov_not_continuum` proves that enlarging
  the Krylov rank changes no physical cutoff, so `m → ∞` at fixed `a, L, R` is not a
  spacetime continuum limit; `unrelatedAdapter_rejected` and `mismatchedBasis_rejected`
  reject an archive adapter on a foreign family or with `M.basis ≠ Q.port`, and
  `ContinuumWitness` carries the compatibility proof with the witness so the archive side
  cannot be re-chosen later.
* **The observable dictionary.** `FieldLabel` names a smeared field observable together with
  the scale it is smeared against, and `HalfSpaceData` binds the positive-time half of each
  label to a `PositiveTimeAlgebra` element, with
  `HalfSpaceData.labels_mem_positiveTime` (`θ` sends the labels to the negative-time half),
  `HalfSpaceData.theta_labels_dependsOn_negTime`, and
  `HalfSpaceData.label_outside_algebra_rejected`. `ObservableDictionary n Ω` pairs that
  algebra data with the spatial prior and proves `labels_mem_positiveTime`,
  `prior_prop_normalized`, `prior_corr_eq` (the dictionary in integral form) and
  `label_outside_rejected`. `ContinuumWitness` now carries this dictionary together with
  `halfSpace_eq`, so the positive-time algebra and the field labels are part of the same
  witness as the Hamiltonian and the cutoff.

The archive side is an **inventory, not an import**: `../OpenAI-YM-20261028` is absent in
this workspace, so `ArchiveAdapter` records the data a real adapter must supply (the
Wilson family as columns, the extraction order, the basis and port labels) and no archive
theorem is assumed, ported or added as an axiom. Boundary: `NestedSpec.inner` is a
concrete finite-mode column family, not a self-adjoint operator with an identified domain;
the growing spatial regulator family, the gauge group/representation, the bare-coupling
trajectory, the boundary condition and the numerical law of the spatial prior are still
inputs (the dictionary binds which labels and positive-time algebra they act on, not the
prior's values), and C2–C10 are untouched.

### C1 — complete a genuine 4D Gaussian control in Mehler coordinates

Construct the massive scalar reference on distributions with covariance
`C0=(-Delta_4+m0²)^(-1)`, `m0>0`, as a control for the analytic infrastructure. For a real
Schwartz test `f`, its characteristic functional is `exp(-C0(f,f)/2)`. Check all cylinder
laws and moment normalizations against the variance convention of the chosen Mehler basis.

The field takes values in `S'(R^4)`, or another explicitly controlled distribution space.
Do not require `C0^(1/2)` to be globally Hilbert–Schmidt on `L²(R^4)` or the field to be
an `L²` function: those requirements exclude the intended continuum free field. A countable
Gaussian/Hermite representation needs weighted negative-Sobolev estimates and distributional
convergence. This corrects the suggested global-Hilbert–Schmidt step in some source headers.
Use a nuclear-space extension theorem or construct consistent coordinates and prove their
almost-sure continuity as distributions. Both routes need an actual proof, not `ContPrior`.

Prove reflected-covariance positivity on half-space tests and lift it to all polynomial
cylinders via Wick/chaos or the boundary-conditioned kernel. A positive covariance matrix
alone is insufficient. The banded Toeplitz counterexample in
[HalfSpaceInfiniteBandedCovariance](BookProof/OSReconstruction/HalfSpaceInfiniteBandedCovariance.lean)
illustrates this. Doubling two halves to force positivity is not a proof that one coherent
translation-covariant field law exists on all of spacetime.

A possible source for the Gaussian-only task is
[OSforGFF](https://github.com/mrdouglasny/OSforGFF), whose README and master declarations
provide a distribution-valued free-field/OS interface. Its inspected toolchain is
[4.33.0-rc1](https://github.com/mrdouglasny/OSforGFF/blob/main/lean-toolchain).
Treat this as a candidate for a pinned source/axiom/type audit and selective port, not an
already imported or locally verified theorem. It supplies no interacting QYM bridge.

**Acceptance:** a non-ultralocal 4D free covariance, normalized law, smeared moments, RP
and Euclidean covariance, with cutoff convergence. This is a completed control case,
not proof that the nonabelian interaction survives removal of cutoffs.

**Landed 2026-11-15, in the finite cutoff form below.**
`BookProof/OSReconstruction/GaussianMehlerControl.lean` constructs the control on two time
slices and a finite three-dimensional momentum box, in Mehler coordinates. No `sorry`; axiom
footprint `{propext, Classical.choice, Quot.sound}` only (`Work/GaussianMehlerAudit.lean`).

* **The covariance.** With `SpatialMode M = Fin M × Fin M × Fin M`,
  `spatialEigenvalue k = Σ_j (k_j + 1)²` and `variance m₀ p = 1/(m₀² + spatialEigenvalue
  (p.2) + (if p.1 then 1 else 3))`; `variance_pos` gives strict positivity. The two time
  slices are correlated, so the covariance is **not ultralocal** and is genuinely 4D (three
  spatial momenta times two time slices). `variance_symm_ge_antisymm` proves the symmetric
  Mehler mode dominates the antisymmetric one.
* **The normalized law.** `law m₀` is the product of one-dimensional Gaussians over modes and
  `law_isProbability` proves it is a probability measure.
* **Cylinder laws and moments.** `marginal` computes every one-mode cylinder law as
  `gaussianReal 0 (variance …)`; `charFun_one_mode` gives the one-mode characteristic
  functional `∫ exp(i t y_p) dμ = exp(−variance · t²/2)`; `second_moment` gives the smeared
  second moment `∫ y_p² dμ = variance m₀ p`.
* **Euclidean covariance and reflection.** `covBilin` is the diagonal Mehler covariance
  form, `covBilin_self_nonneg` its positivity, `reflectMehler` the time reflection
  (`y₊ ↦ y₊`, `y₋ ↦ −y₋`) with `reflectMehler_involutive`, and `reflection_invariant` the
  Euclidean-covariance clause `C(θf, θg) = C(f, g)`.
* **Reflected-covariance positivity on half-space tests.** `posTest` lifts a spatial test to
  the positive-time slice; `rp_covariance` proves `C(θf, f) ≥ 0` for `f = posTest g`, reducing
  to `∑_k (variance (true,k) − variance (false,k)) · g k²/4 ≥ 0`.
* **The negative control.** `badVariance` swaps the two Mehler eigenvalues while staying
  strictly positive, so `badCovBilin` is a positive-definite diagonal covariance; `bad_rp_fails`
  exhibits a spatial test with `badCovBilin (θf) f < 0`. A positive covariance matrix alone
  is therefore insufficient, matching
  [HalfSpaceInfiniteBandedCovariance](BookProof/OSReconstruction/HalfSpaceInfiniteBandedCovariance.lean).
* **Cutoff consistency.** `embedMehler` includes a mode into the next cutoff,
  `spatialEigenvalue_embed` and `variance_embed` show the variance is cutoff-independent on
  the common modes, and `marginal_embed` shows the one-mode cylinder laws of the `M` and
  `M + 1` cutoffs agree there.

Boundary: this is the finite-dimensional control, not the `S'(R⁴)` field. The lift of
reflected-covariance positivity from the covariance form to **all polynomial cylinders** is
the next paragraph; no globally Hilbert–Schmidt `C₀^{1/2}`, no `L²(R⁴)` field and no
`S'`-valued `M → ∞` limit is constructed here; only the consistent finite-dimensional
cylinder laws are.

**Landed 2026-11-15, all-degree lift via the boundary-conditioned kernel.**
`BookProof/OSReconstruction/GaussianMehlerCylinderRP.lean`. No `sorry`; axiom footprint
`{propext, Classical.choice, Quot.sound}` only (`Work/GaussianMehlerAudit.lean`).

* **Why not Wick.** Degree two collapses the Isserlis sum to a square
  (`ReflectionPositivity/QuadraticWick.lean`), but from degree three the pairing sum is a
  permanent of the reflected kernel and carries no sign in general; the *Wick* route therefore
  cannot be iterated. The all-degree mechanism is the kernel factorization of the free state.
* **The kernel form.** With `v₊ k = variance m₀ (true, k)` and `v₋ k = variance m₀ (false, k)`,
  the C1 covariance in the slice coordinates `x₀ = (y₊ − y₋)/√2`, `x₁ = (y₊ + y₋)/√2` is
  `[[A, B], [B, A]]` with `A k = (v₊ k + v₋ k)/2` and `B k = (v₊ k − v₋ k)/2 ≥ 0`
  (`variance_symm_ge_antisymm`). It is exactly the covariance of the shared-shift state
  `x₀ = T + X`, `x₁ = T + Y` with `T, X, Y` independent and `Var T k = B k`, `Var X k =
  Var Y k = v₋ k`; `shiftVariance`, `noiseVariance`, `shiftLaw`, `noiseLaw`, `kernelMap`,
  `kernelLaw` write it down, `kernelLaw_isProbability` proves it is normalized, and
  `sliceVariance_eq` records `B k + v₋ k = A k`.
* **The lift.** `kernelLaw_reflectionPositive` proves, for **every bounded measurable**
  cylinder observable `F` of one half, `0 ≤ ∫ z, F z.2 * F z.1 ∂(kernelLaw m₀)`. Conditioning
  on the shared shift makes the halves independent copies of `T + X`, so the OS form is the
  boundary average of `(∫ F (t + x) ∂γ)²`: one square, no degree restriction.
* **Polynomial cylinders.** `kernelLaw_reflectionPositive_of_integrable` replaces boundedness
  by integrability of the OS integrand, which is the form an unbounded polynomial takes:
  `P (T + X) * P (T + Y)` is a polynomial in Gaussian variables. Polynomials are therefore
  covered by the same inequality, with the polynomial-times-Gaussian moment input supplied as
  the hypothesis rather than recomputed.
* **The slice bridge.** `timeZero`, `timeOne` express the slices as functions of a Mehler
  configuration and `timeZero_reflect`/`timeOne_reflect` prove that the Mehler reflection
  swaps them, so the kernel state is the slice-coordinate form of the C1 covariance.

Boundary of the lift: the identification with the Mehler law is at the level of the
**covariance** (same two-point function, hence the same free `C₀`); equality of the two
Gaussian laws is not formalized, and the unconditional theorem is the bounded-observable one,
with polynomials entering through the integrability variant. The transfer operator is the
mixture average over the boundary law, not an interacting dynamics.

### C2 — construct the regulated interacting state and its Euclidean dictionary

At fixed `a,L`, close/select `h_sigma` and its outer lift on the specified common core.
Use the actual selection theorems; finite Hermite matrices are computational approximations
until unbounded tails and domains are controlled. Construct physical smeared observables,
adjoints, constraints and locality relations. Prove the reference-state conditions in C0.

For ordered Euclidean times, define the candidate moments by the corresponding products
of observables and `exp(-(t_(i+1)-t_i) K_sigma)` between reference vectors. Prove domain
and integrability for every word. Then establish their extension/permutation conventions,
stochastic positivity where a classical field law is asserted, and half-space OS positivity.
A positive self-adjoint Hamiltonian gives a contraction semigroup; it does **not** alone
supply a positive classical path measure or full Euclidean rotation covariance.

Where applicable, identify a configuration representation with a positivity-preserving
semigroup and a positive ground function. A ground-state transform can then supply a
Markov kernel and Feynman–Kac law, provided normalization and consistency are proved.
For gauge-invariant observables compare with positive group-valued Wilson measures and
retain the full gauge/constraint dictionary. A signed ghost or gauge-fixed density must
not be presented as a probability law. Otherwise work with the physical observable
hierarchy and its explicitly proved positivity axioms.

**Acceptance:** nonzero separated correlations with nontrivial time dependence, RP on the
physical positive-time algebra and the regulator-level moment/observable bridge. Independent
half-space replicas with identically zero connected cross correlations do not pass this gate.

**Landed 2026-11-15, first slice: the moment hierarchy at the regulator.**
`BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`. No `sorry`; axiom footprint
`{propext, Classical.choice, Quot.sound}` only (`Work/EuclideanMomentAudit.lean`).

* **Euclidean evolution.** `euclidEvol K t = e^{-tK}` for a **bounded** generator `K` on a
  complete complex Hilbert space, with `euclidEvol_zero` and the semigroup law
  `euclidEvol_add` (exponentials of commuting multiples of one generator), plus
  `commute_euclidEvol`.
* **Words and moments.** `euclidWord K A word` is the ordered product
  `A e^{-Δ₁K} A₁ ⋯ e^{-ΔₙK} Aₙ`, and `euclidMoment K Ω A word = ⟨Ω, (that product) Ω⟩`.
  `euclidWord_append` gives the **extension convention**: splitting a word at a gap composes
  the two operator products. `euclidMoment_nil` and `euclidMoment_one_nil` give the empty
  word and the normalization `⟨Ω, Ω⟩ = 1` of a unit reference vector.
* **Two-point positivity at coincident times.** `euclidMoment_zero_adjoint` proves
  `⟨Ω, A† A Ω⟩ = ‖A Ω‖²`, hence `euclidMoment_zero_adjoint_re_nonneg`: the regulator-level
  square the separated-time half-space form has to generalize.
* **Nonzero, time-dependent correlation.** The one-mode free regulator `scalarK m = m • 1`
  has `euclidMoment_scalarK`: `⟨1, e^{-tK} 1⟩ = e^{-tm}`; `euclidMoment_scalarK_re_pos` makes
  it strictly positive for every `t`, and `scalarMoment_ne_one` proves the time‑`1` and
  time‑`0` moments differ for `m ≠ 0`. That is the C2 acceptance's non‑triviality condition at
  the free regulator level.

Boundary of this slice: `K` is bounded, so this is the finite‑mode regulator with every
moment a finite scalar (domain and integrability hold by construction); the unbounded
`h_sigma` closure and its selection are not built. Half-space OS positivity at the
**interacting** regulator, the configuration/field-law representation, and the
positivity-preserving semigroup with ground function are not constructed: moments of a
positive `K` are not a classical path measure, and the scalar free moment is not evidence
that the interaction survives cutoff removal.

**Landed 2026-11-15, second slice: separated-time two-point functions and their
reflection positivity at the regulator.** Same module, same audit; axiom footprint
unchanged (`Work/EuclideanMomentAudit.lean` now covers 31 declarations).

* **Separated-time two-point functions.** `twoPoint K Ω A B h = ⟨Ω, A e^{-hK} B Ω⟩` — `A`
  inserted at time `0`, `B` at the later time `h`; `twoPoint_eq` unfolds it,
  `twoPoint_zero` is the coincident-time value, and `twoPoint_adjoint_zero`
  (`⟨Ω, A† A Ω⟩ = ‖A Ω‖²`) is the square at zero separation.
* **The reflected (OS) form.** For a finite family of insertions `(sᵢ, Aᵢ)` with
  `sᵢ ≥ 0`, time reflection sends `Aᵢ` at `+sᵢ` to `Aᵢ†` at `−sᵢ`; the reflected form is
  `reflectedForm K Ω f = Σᵢ Σⱼ ⟨Aᵢ Ω, e^{-(sᵢ+sⱼ)K} Aⱼ Ω⟩`. Its entries are exactly the
  separated-time two-point functions (`euclidMoment_adjoint_pair`,
  `euclidMoment_adjoint_eq_inner`).
* **Reflection positivity.** For a **self-adjoint** generator the evolution `e^{-sK}` is
  self-adjoint (`euclidEvol_isSelfAdjoint`), so `reflectedForm_eq_inner` collapses the
  double sum to `‖Σᵢ e^{-sᵢK}(Aᵢ Ω)‖²`, all degrees at once, and `reflectedForm_re_nonneg`
  gives nonnegativity. The explicit two-insertion statement is
  `twoPoint_reflected_eq_normSq` / `twoPoint_reflected_re_nonneg`: the four-term form is the
  squared norm of `e^{-sK}(A Ω) + e^{-tK}(B Ω)`. `reflectedForm_scalarK_re_nonneg` is the
  free-regulator instance.
* **Calibration against C1** (`BookProof/OSReconstruction/EuclideanMehlerCalibration.lean`).
  The C1 Mehler slice covariance is `C = [[A,B],[B,A]]` with `A = (v₊+v₋)/2`
  (`sliceDiagonal`) and `B = (v₊−v₋)/2` (`sliceCross`); `sliceCross_eq_shiftVariance` and
  `sliceDiagonal_eq_shiftVariance_add_noiseVariance` tie it to the boundary-conditioned
  kernel, and `sliceCross_pos` / `sliceCross_lt_sliceDiagonal` show `B/A ∈ (0,1)`. In the
  state `Ω = √A` the free one-mode regulator has `⟨Ω, e^{-hK} Ω⟩ = A e^{-hm}`
  (`euclidMoment_scalarK_sqrt`), so `free_regulator_reproduces_slice_covariance` produces a
  mass `m = −log(B/A) ≥ 0` for which the zero-separation moment is `A` and the unit-separation
  moment is `B`: **the C1 slice covariance is exactly a free-regulator two-point function**.
  `free_regulator_twoPoint_reflected_re_nonneg` is reflection positivity at that calibration.

Boundary of this second slice: the calibration is a statement about the **two-point
function** at one mode and unit separation, not equality of laws — the scalar regulator's
moments are not the Mehler path measure, and no field law or transfer operator is
identified. The mass is the free mass that reproduces the covariance ratio `B/A`, not the
physical cutoff mass. Self-adjointness of the generator is used for RP; positivity of the
diagonal moment `⟨A† e^{-hK} A⟩` at separated times is **not** claimed (it needs a positive
evolution, i.e. a spectral hypothesis, which this slice does not establish). Reflection
positivity here is the regulator statement `⟨θF, F⟩ = ‖·‖²`; the interacting half-space
OS inequality remains open.

**Landed 2026-11-15, third slice: the reflected form as a positive semidefinite form.**
Same module, same audit; axiom footprint unchanged (42 declarations now audited). This is the
first reconstruction step at the regulator: RP already *is* an inner product, so no measure
theory is needed to see that the positive-time pair form is well defined.

* **The reflected pairing.** `reflectedPair K Ω f g = Σᵢ Σⱼ ⟨Aᵢ Ω, e^{-(sᵢ+sⱼ)K} Bⱼ Ω⟩` for
two finite families, with the same index type or different ones; `reflectedPair_self` recovers
the reflected form on the diagonal, and `reflectedPair_eq_inner` identifies the pairing with
`⟪reflectedVector f, reflectedVector g⟫` (self-adjoint `K`). `reflectedPair_conj_swap` is
conjugate symmetry: `reflectedPair g f = conj (reflectedPair f g)`.
* **Null space.** `reflectedForm_re_eq_normSq` gives `(reflectedForm f).re = ‖reflectedVector f‖²`,
so `reflectedForm_eq_zero_iff` shows a family is null exactly when its reflected vector
vanishes, and `reflectedPair_eq_zero_of_null` shows null families pair to zero with everything:
the pairing descends to the quotient by null vectors, which is the reconstructed Hilbert space's
first well-definedness obligation at the regulator.
* **Cauchy–Schwarz.** `reflectedPair_cauchy_schwarz`: `‖reflectedPair f g‖ ≤ √(reflectedForm f).re · √(reflectedForm g).re`.
The distinguished corollary is `twoPoint_cauchy_schwarz`: for a self-adjoint generator
`‖⟨A† e^{-(s+t)K} B⟩‖² ≤ ⟨A† e^{-2sK} A⟩.re · ⟨B† e^{-2tK} B⟩.re`, i.e. the two-by-two reflected
matrix of a pair of insertions is positive semidefinite — the standard OS bound on the
separated-time two-point function, obtained without any spectral or positivity-of-evolution
hypothesis beyond self-adjointness.

Boundary of this third slice: this is the pairing of the **regulator**, built from bounded
observables and bounded `K`; the quotient space is constructed only as a set of null classes
(no completion, no topology, no measure), and Cauchy–Schwarz is proved through the explicit
norm identity rather than by abstract form theory. Everything stated is about the reflected
pairing of finitely supported families; the interacting half-space inequality, the
reconstruction theorem, and the field law remain open.

**Landed 2026-11-15, fourth slice: the reconstructed pre-Hilbert space at the regulator.**
Same module; axiom footprint unchanged (55 declarations now audited). The object built is
the regulator-level reconstruction itself: the quotient of families by null families carries
a genuine inner product, realized isometrically inside the regulator Hilbert space.

* **The reconstruction map.** Separating the insertion times from the operators,
  `familyVector K Ω s A = Σᵢ e^{-sᵢK}(Aᵢ Ω)` is additive (`familyVector_add`) and
  complex-homogeneous (`familyVector_smul`) in the operators, so it is the underlying map of
  a complex-linear map `familyVectorLM`. The reflected pairing is then the ambient inner
  product of images, `familyPair K Ω s A t B = ⟪familyVector K Ω s A, familyVector K Ω t B⟫`,
  with `familyForm` its diagonal; `familyPair_eq_reflectedPair` proves this is the same
  pairing as the section 6 double sum over separated-time two-point functions.
* **The inner-product axioms on classes.** Additivity in each family
  (`familyPair_add_left`/`familyPair_add_right`), `familyForm_eq_normSq`,
  `familyForm_re_nonneg`, positive definiteness modulo nulls (`familyForm_eq_zero_iff`),
  `familyPair_eq_zero_of_null`, and `familyPair_congr_left`: the pairing is a function of the
  class of the reflected vector. `familyForm_sub_re_eq_dist_sq` identifies the class distance
  with the ambient distance of reflected vectors, and `familyPair_cauchy_schwarz` is
  Cauchy–Schwarz for the class pairing.
* **The capstone.** `reflected_reconstruction` bundles these: the pairing is the inner
  product of the images of a linear map, that map's kernel is exactly the null families, the
  diagonal is nonnegative, and Cauchy–Schwarz holds. Completing the range therefore yields
  the reconstructed Hilbert space, and the quotient is a pre-Hilbert space isometric to it.

Boundary of this fourth slice: **pre-Hilbert, not Hilbert.** The quotient is realized as a
subspace of the regulator space rather than as its own type; no completion, no topology on
classes, no cyclic-vector or time-translation action on the reconstructed space is built.
The inner product is the ambient one, so the result is honest but structural — it exhibits
what RP already delivers at the regulator and does not address the interacting half-space
inequality, the OS reconstruction theorem, or any field law.

**Landed 2026-11-15, fifth slice: the coarse density of a block step (C3a, first packet).**
New module `BookProof/OSReconstruction/GaussianBlockCoarseDensity.lean`; axiom footprint
unchanged (76 declarations now audited, all `propext`/`Classical.choice`/`Quot.sound`). The
plan's density warning is now a theorem instead of a caution: the coarse density of `|Psi|²`
is `E[|Psi|² | G]`, and it is not `|E[Psi | G]|²`.

* **The reference system.** Two independent unit Gaussians, one coordinate per variable: the
  first is the block, the second the exterior field. Coarse graining is the partial integral
  `blockIntegral f y = ∫ x, f (x, y) ∂gamma`, and `integral_blockIntegral` is the tower
  identity `∫ f ∂(gamma ⊗ gamma) = ∫ (blockIntegral f) ∂gamma` — integrating the coarse
  density over the exterior fields recovers the joint integral.
* **The step as a map.** `blockIntegral_add`, `blockIntegral_nonneg`, `blockIntegral_const`,
  `blockIntegral_exterior`: additive on integrable slices, pointwise nonnegative, normalised at
  constants, and fixing observables of the exterior field. `blockIntegral_mul_exterior` is the
  characterising identity — pairing `blockIntegral f` against an exterior test function
  reproduces the joint integral of `f` times it — which is what makes the partial integral the
  conditional expectation, with no sigma-field ever chosen.
* **The two densities.** For the cylinder observable `Psi_c (x, y) = x + c y`,
  `blockIntegral_blockField` gives the conditional mean `c y` and
  `blockIntegral_blockField_sq` gives the coarse density `1 + c² y²`.
  `coarseDensity_eq_naiveDensity_add` identifies the gap as the conditional variance `1`, and
  `coarseDensity_ne_naiveDensity` shows the prescriptions genuinely differ (`1` versus `0` at
  `y = 0`). The totals separate too: `integral_naiveDensity` is `c²`, `integral_blockField_sq`
  is `1 + c²`, so `variance_decomposition` reads `∫ |Psi|² = ∫ naiveDensity + 1` and
  `integral_coarseDensity_eq_integral_blockField_sq` confirms the coarse density reproduces the
  mean of `|Psi|²` while the naive one cannot.

Boundary of this fifth slice: **one block, real fields, no RG map.** The system is two real
coordinates with a Gaussian reference law; no scale iteration, measure-level pushforward,
gauge transport, constrained covariance, Haar/coarea/Faddeev–Popov factor or boundary
condition is represented. The conditional expectation is the characterising identity on
cylinder test functions, not a `condExp` construction, and the coarse-versus-naive theorem is
a statement about this one Gaussian system, not a lower bound for interacting or gauge
theories. C3b (small fields), C3c (large fields) and C3d (running parameters) remain open, as
do the interacting half-space inequality, the OS reconstruction theorem and any field law.

**Landed 2026-11-16, sixth slice: the step iterated twice, and the C3b packet it supports.**
Same module `BookProof/OSReconstruction/GaussianBlockCoarseDensity.lean`; axiom footprint
grown from 76 to 96 audited declarations, all `propext`/`Classical.choice`/`Quot.sound`. The
step of the fifth slice is now a map that can be applied twice, and the small-field packet is
proved for it instead of promised.

* **The chain.** A three-coordinate reference law `blockChainLaw = (gamma ⊗ gamma) ⊗ gamma`,
  an inner block, a shell and the exterior field. `blockStep f z y = ∫ x, f (x, z, y)` is the
  fifth slice's partial integral, and `blockChainDensity f y = ∫ z, blockStep f z y` applies it
  to the shell, so the second step is literally the same map one scale down
  (`blockChainDensity_eq_iterated`). `integral_blockChainDensity` is the tower identity for the
  composition, and `blockChainDensity_const`/`_nonneg`/`_add`/`_exterior` re-establish the
  positive-unital-fixing-the-exterior structure for the composed map.
* **The cylinder field.** For `Psi_{c,d}(x, z, y) = x + c z + d y`,
  `blockStep_blockChainField` gives `c z + d y` after the first step and
  `blockChainDensity_blockChainField` gives `d y` after the second: the interior coupling `c`
  is invisible at the coarse scale (`blockChainDensity_blockChainField_independent`), which is
  the background-stability statement, and `blockChainDensity_blockChainField_sq` gives the
  density `1 + c² + d² y²`.
* **C3b on this system.** The accumulated covariance is `1 + c²`, exactly and uniformly
  (`blockChainCovariance_eq`), independent of the exterior background
  (`blockChainCovariance_independent_of_background`) and bounded between `1` and `2` under the
  small-field hypothesis `|c| ≤ 1` (`blockChainCovariance_small_field`): an explicit-constant
  local covariance bound, scale-uniform in the only sense available here. The activity norm is
  defined rather than assumed (`blockActivityNorm`, `blockChainActivityNorm`) and a coarse step
  contracts it: `integral_abs_partialIntegral_le` for a general block measure,
  `integral_abs_blockIntegral_le` for one step, `integral_abs_blockChainDensity_le` for the
  chain.

Boundary of this sixth slice: **two steps, still not an RG map.** The chain iterates the
operation but not the scale — every coordinate is a fresh independent Gaussian, so no
rescaling, translation, renormalisation or measure pushforward happens between the steps, and
no lattice or gauge structure is present. The C3b claims are correspondingly narrow: the
covariance bound is an identity with an explicit constant rather than an elliptic, derivative
or Hessian estimate for an interacting measure; the activity estimate is L¹ contraction, not a
polymer expansion with a summable activity ledger and localisation; no background stability for
a non-Gaussian law, no large-field complement (C3c), no running coupling trajectory (C3d) and
no observable limit estimate (C3e) is proved. The interacting half-space inequality, the OS
reconstruction theorem and any field law also remain open.

**Landed 2026-11-16, seventh slice: the totals and the large-field complement (C3c at reference
scale).** Same module; 96 → 103 audited declarations, all standard axioms. C3b bounds the
covariance where the *coupling* is small; this slice closes the bookkeeping of the chain and
disposes of the opposite regime, where the *background field* is large.

* **The totals.** `integral_blockChainDensity_sq` gives `∫ coarse = 1 + c² + d²` and
  `integral_blockNaiveChainDensity` gives `∫ naive = d²`, so
  `integral_blockChainDensity_eq_integral_naive_add` states `∫ coarse = ∫ naive + (1 + c²)`:
  the total excess is exactly the constant that bounds the covariance pointwise.
* **Where the naive error lives.** `blockNaiveChainDensity_zero_background` and
  `blockChainDensity_sq_zero_background`: at zero background the naive density is `0` while the
  coarse density is `1 + c²`. The naive prescription is therefore *most* wrong exactly where the
  small-field packet applies, which is why the complement must be a relative statement.
* **The complement.** `blockChainCovariance_le_coupling_sq`: `|c| ≤ M ⇒ cov ≤ 1 + M²` — quadratic
  degradation in field strength, no exponential growth in the coupling.
  `blockChainCovariance_le_mul_density`: if `√(2/ε) ≤ |d y|` and `|c| ≤ 1` then
  `cov ≤ ε · coarse density`, so for `ε = 1`, `|d y| ≥ √2`, the accumulated variance is at most
  half of the density it corrects. Large fields are easy because the covariance is a fixed
  constant, not a field-dependent fluctuation covariance.

Boundary of this seventh slice: **large fields are easy only because the reference covariance is
constant.** `blockChainCovariance_le_mul_density` does not bound a fluctuation covariance, does
not control a bad-block region or its entropy, and proves no summable tail — C3c in the plan's
sense (the complement of an *interacting* small-field region with a summable tail after
normalisation and insertions) is untouched. `blockChainCovariance_le_coupling_sq` is a quadratic
bound in the coupling, not a large-field expansion, and the small-field packet it complements
is still an exact identity for two steps of a reference Gaussian. Arbitrarily many UV scales
(C3d) and the observable limit estimate (C3e) remain open, as do the interacting half-space
inequality, the OS reconstruction theorem and any field law. The most valuable next item on this
thread is not another identity of the same system but the scale-indexed version: an `n`-step
chain with covariance `∑_{j<n} c^{2j}` and an `n`-uniform bound.

**Landed 2026-11-16, eighth slice: the step iterated through arbitrarily many scales (C3d, first
packet).** New module `BookProof/OSReconstruction/GaussianChainScales.lean`, importing the
coarse-density module; 103 → 118 audited declarations of this thread, all standard axioms. The
number of steps is now a parameter, and the C3d requirement is proved in the only form this
reference system supports: the local covariance bound does **not** degrade with the number of
scales.

* **Scale-indexed data.** `shellLaw n = gamma^{⊗ n}` on `Fin n → ℝ`; `shellDensity n f y` is the
  `n`-fold partial integral (first `n` coordinates out, last one held at `y`); `streamField c d n`
  obeys `Psi_n(z, g) = z + c * Psi_{n-1}(g)` with exterior weight `c^n d` — the geometric weights
  of a rescaling by `c` per scale, i.e. the coupling trajectory `d ↦ c d`.
* **The density identity.** `shellDensity_quadratic`: for every `n`, a quadratic functional of the
  field has coarse density the same functional at the *running* mean `c^n d y` with `K_n` in place
  of the one-step variance. Hence `shellDensity_streamField` (running mean `c^n d y`),
  `shellDensity_streamField_sq`, and `shellDensity_streamField_covariance`: the covariance after
  `n` steps is `K_n`, independent of the background field and of its coupling.
* **The covariance recursion and the `n`-uniform bound.** `streamCovariance_succ`:
  `K_{n+1} = 1 + c² K_n` — one unit per integrated scale; `streamCovariance_closed_form`:
  `K_n = ∑_{j<n} c^{2j}`; `streamCovariance_le_card`: `c² ≤ 1 ⇒ K_n ≤ n`; and
  `streamCovariance_le_inv`: `c² < 1 ⇒ K_n ≤ 1/(1 − c²)` **uniformly in `n`**. The total after
  `n` scales is `integral_shellDensity_streamField_sq`: `K_n + c^{2n} d²`.
* **The measure-level step.** `integral_shellLaw_cons`: the reference law of `n + 2` coordinates
  splits as `blockUnit ⊗ shellLaw (n + 1)`, so each step of the density recursion is a genuine
  partial integral over the reference law at every scale, not only a formal iteration.
* **The fixed point.** `K ↦ 1 + c² K` has the fixed point `K* = 1/(1 − c²)`, and the error is
  exact: `streamCovariance_inv_sub` gives `K* − K_n = (c²)^n/(1 − c²)`; hence
  `streamCovariance_lt_inv` (`c ≠ 0 ⇒ K_n < K*`) and `tendsto_streamCovariance`
  (`c² < 1 ⇒ K_n → K*`). `tendsto_integral_shellDensity_streamField_sq` carries the limit over
  to the total `K_n + c^{2n} d²` at fixed background. The `n`-uniform bound is thus the shadow of
  a convergent recursion, and the domain is preserved *because* the trajectory converges inside
  it.
* **The large-field tail at every scale.** C3c asks for control of the complement; at the
  reference scale that is Chebyshev inside the iterated integral. `shellDensity_congr` and
  `shellDensity_nonneg` supply the structural facts, and
  `shellDensity_affine_field_le` proves the induction: for any `a, b`,
  `P{M ≤ |a·(field − running mean) + b|} ≤ (a² K_n + b²)/M²`. The step multiplies `a` by `c` and
  adds the unit variance of the new coordinate, which is precisely `K_{n+1} = 1 + c² K_n` — the
  tail recursion *is* the covariance recursion. Hence `shellTail_le`: `P{M ≤ |field − mean|} ≤
  K_n/M²`, uniformly in `n` for `c² < 1`.

Boundary of this eighth slice: **a weight, not a renormalisation.** `streamField` multiplies by
`c` and `d ↦ c d` is a definition; the law remains a product of fresh independent Gaussians, so
nothing is rescaled, blocked or pushed forward and there is no effective action, counterterm,
marginal/irrelevant direction, volume or separation dependence, and no logarithmic running. The
`n`-uniformity — and its sharp form, geometric convergence to `K*` — is exactly what the
triviality of the reference recursion buys, and the bound degenerates as `c² → 1`, so it says
nothing about a critical point: the fixed point that is reached is that of `K ↦ 1 + c² K`, a
geometric series, not the critical fixed point of an interacting flow. One gap is closed and one
remains: the tower identity is now proved at every scale (the next entry), but only for bounded
observables, so the moment statements of this slice are still read as iterated integrals; and the
tail bound `shellTail_le` is Chebyshev on a second moment: it is a moment estimate with no
bad-block entropy, no polymer
expansion and no small-field/large-field decomposition of an interacting weight, and it carries no
gauge chart, volume or insertion dependence. C3e and the interacting C3a–C3d packets remain open,
as do the interacting half-space inequality, the OS reconstruction theorem and any field law.

**Landed 2026-11-16, ninth slice: the tower identity at every scale (C3d, measure-level
coherence).** The gap left by the previous two slices was the composition of the recursion: the
density is the iterated partial integral, and only the two-step tower
(`integral_blockChainDensity`) related it to a `shellLaw`-integral. It is now proved at every
`n`, for measurable **bounded** observables, and the previous slice's diagnosis was too
pessimistic: no Fubini permutation is needed. Thirteen declarations were added to the audit, all
on standard axioms.

* **The trick is an indexing choice, not a measure-theoretic one.** Fix the exterior coordinate
  as the *last* one (`Fin.snoc`) and split the product law at its *first* one: then the
  recursion's peel and the tower's split act on the same coordinate and compose with no swap.
  The proof is `shellDensity_eq_integral_snoc`
  (`shellDensity n f y = ∫ g, f (Fin.snoc g y) ∂shellLaw n`), by induction on `n`; the one `Fin`
  fact it needs is `fin_cons_snoc` (`cons z (snoc g y) = snoc (cons z g) y`), and the one measure
  fact is `integral_shellLaw_cons_succ`, the product-law splitting of `integral_shellLaw_cons`
  with an `m`-dimensional shell, so that it also covers `m = 0`.
* **The tower.** `integral_shellDensity_eq`: for measurable bounded `f`,
  `∫ y, shellDensity n f y ∂blockUnit = ∫ p, f p ∂shellLaw (n + 1)`. Integrability of the
  sections — which is what a Fubini proof would have bought, and what blocks the general case —
  is supplied here by a uniform bound through `Integrable.of_bound` and
  `abs_shellDensity_le` (`|f| ≤ B ⇒ |shellDensity n f y| ≤ B`), plus the measurability facts
  `measurable_fin_cons`, `measurable_fin_snoc`, `measurable_fin_snoc_prod`,
  `measurable_comp_fin_cons`, `measurable_comp_fin_snoc`.
* **What that buys.** The tail is no longer a formal iterated integral: `shellTail_eq_integral_snoc`
  writes `shellTail n c d y M` as the reference-law expectation of its indicator over the `n`
  inner coordinates at fixed exterior value, using `measurable_streamField`. The indicator is
  bounded, so the tower of this slice covers exactly the large-field object of the previous one.

Boundary of this ninth slice: **coherence of the definitions, not an estimate, and bounded
observables only.** The tower says that integrating one observable over a product of independent
Gaussians can be done inner-first or outer-first; it contains no blocks, pushforwards, effective
action or interacting weight, and it does not by itself bound anything. The polynomial field
moments (`integral_shellDensity_streamField_sq`, the fixed-point limit, `shellTail_le`) are *not*
covered: extending the tower to them requires `L¹` section hypotheses in place of a uniform bound,
or a joint-integrability development for polynomial observables, and until then those statements
remain statements about the iterated integral. The natural next step on this thread is precisely
that extension — the moment observables are the ones the plan's estimates are about, and they are
the only reason the boundedness hypothesis is there.

**Landed 2026-11-16, tenth slice: the law-level tail and tightness (C3e, first packet).** The
tail of the previous slices was a *density* at fixed exterior value, which is why it could not be
compared with a probability. Applying the tower to its indicator moves it to the level of the law,
and the estimate becomes a statement about a measure of a set. Sixteen declarations were added to
the audit, all on standard axioms.

* **The substitution.** `shellDensity_subst_last`: substituting the vector's last coordinate for
  the exterior parameter does not change the iterated partial integral, because the only vector
  the recursion finally applies the observable to already carries the exterior value in its last
  slot. That makes `renormField c d n p = streamField c d n p − c^n d · p(last)` the honest
  renormalised observable and `shellTail_eq_density_renorm` the identification of the density-
  level tail with the density of `renormField`'s large set.
* **The law-level tail.** `shellTailLaw n c d M` is `(shellLaw (n+1)).real {p | M ≤ |renormField
  p|}`, with `integral_shellTail_eq` (the tower at the indicator) and `shellTailLaw_eq_integral`
  (`integral_indicator_one`) tying it to the density-level tail; `shellTailLaw_nonneg` and
  `shellTailLaw_le_one` say it is in `[0, 1]`.
* **The estimate.** `shellTailLaw_le`: `P{M ≤ |renorm|} ≤ K_n/M²`; `shellTailLaw_le_inv`: for
  `c² < 1`, `≤ 1/((1 − c²)M²)`, *uniformly in `n`*. `exists_shellTailLaw_le` is the consequence
  C3e asks for first: for every `ε > 0` there is one threshold `M > 0` with
  `shellTailLaw n c d M ≤ ε` at every number of scales — **tightness** of the laws of the
  renormalised observables.

Boundary of this tenth slice: **tightness of one scalar sequence, not a limit theorem.**
`exists_shellTailLaw_le` supplies the analytic hypothesis of Prokhorov's theorem on the line;
Prokhorov's theorem itself, a limiting law, a summable Cauchy estimate for correlations and any
multi-point function remain open, so C3e is started and not reached. The renormalisation is the
subtraction of the damped background `c^n d` read off the exterior coordinate — a subtraction
chosen to make the second moment scale-uniform, not the subtraction of an interacting divergence,
and no observable is shown to converge. The interacting C3a–C3d packets, the half-space
inequality, the OS reconstruction theorem and any field law are untouched.


**Landed 2026-11-16, eleventh slice: the whole affine family, uniformly (C3e, second packet).**
Tightness for one scalar sequence is weaker than it looks: the observable a multiscale argument
actually thresholds is rarely the field itself but a *centred* version of it, or a difference of
two observables, and both are affine images. Seventeen declarations were added to the audit, all on
standard axioms, generalising the tenth slice from the single observable `renormField` to every
affine image of it.

* **The affine large set and its tail.** `shellAffineLargeSet c d n M a b = {p | M ≤ |a·renormField
  p + b|}` with `shellAffineTailLaw` its `shellLaw (n+1)`-measure. The tower applies verbatim —
  the indicator is bounded — giving `integral_shellAffineTail_eq` and
  `shellAffineTailLaw_eq_integral`.
* **The density input is already there.** `shellAffineTail_eq` says the iterated tail of an affine
  image *is* the density that `shellDensity_affine_field_le` (proved in the tail slice, for
  arbitrary `a`, `b`) bounds, so `shellAffineTail_le` costs nothing new. This is the payoff of
  having proved Chebyshev for affine thresholds rather than only for the shifted one.
* **The estimate, uniformly in the scale count.** `shellAffineTailLaw_le`: `≤ (a²K_n + b²)/M²`;
  `shellAffineTailLaw_le_inv`: for `c² < 1`, `≤ (a²/(1 − c²) + b²)/M²` *uniformly in `n`*;
  `exists_shellAffineTailLaw_le`: for every `ε > 0` one threshold `M = 2/ε + a²/(1−c²) + b² + 1`
  works at every scale. `shellAffineTailLaw_one_zero` records that the scalar packet is `a = 1`,
  `b = 0`, so this is a strict generalisation.

Boundary of this eleventh slice: **the same ceiling as the tenth, at higher generality.** The
estimate is a probability statement about an indicator of a bounded function; no expectation,
variance, covariance or correlation of an affine image is computed, because each of those needs the
`L¹` extension of the tower (section-integrability hypotheses in place of the uniform bound), which
is still the open step. In particular the `b²` in the numerator is *not* a variance: it is the
Chebyshev cost of the shift, and no statement is made that the laws of the affine images converge,
that their means converge, or that any limiting covariance exists. The interacting C3a–C3d packets,
the half-space inequality, the OS reconstruction theorem and any field law are untouched.

**Landed 2026-11-16, twelfth slice: the `L¹` moment identity (C3e, third packet).** The
boundedness hypothesis of the tower was never about the field: it was there because the
per-`y` identity could only be built from integrability of sections. At the level of *totals* the
obstruction disappears, and with it the gap that kept every expectation out of reach. Sixteen
declarations were added to the audit, all on standard axioms.

* **The truncation is dominated by the exact value.** `shellDensity_sq_min_le`: the density of the
  truncation `min (a·S + b)² N` is at most `a²K_n + (a·c^n·d·y + b)²` at *every* scale. The
  induction needs no monotonicity lemma and no section integrability — the majorant is explicit.
* **The truncation rises to it.** `tendsto_shellDensity_sq_min`: dominated convergence through the
  recursion, with that same quadratic as majorant, using the new parameter-measurability lemma
  `measurable_shellDensity_param` (a jointly measurable family has a density measurable in the
  parameter) and `measurable_shellDensity` (a bounded observable's density is measurable in `y`,
  via the tower itself).
* **The monotone limit.** `truncated_moment_eq` (bounded tower at the truncation),
  `lintegral_shellLaw_sq` (`∫⁻` equality after `lintegral_iSup`, `iSup_ofReal_min`,
  `ofReal_iSup_of_tendsto`), hence `integrable_sq_affine` — the square is integrable — and the
  moment identity `integral_shellLaw_sq`:
  `∫ (a·S_n + b)² ∂shellLaw(n+1) = a²K_n + (a·c^n·d)² + b²`.
* **Expectation and variance.** `integral_shellLaw_streamField`: the mean is **zero** (the drift
  multiplies the exterior coordinate, whose average vanishes; the moment formula at `b = t` and at
  `b = 0` then forces the cross term to vanish). `integral_shellLaw_centered_sq`: the variance is
  `K_n + (c^n·d)²`. `variance_shellLaw_le`: for `c² < 1` it is at most `1/(1 − c²) + d²`,
  *uniformly in `n`*.

Boundary of this twelfth slice: **the totals, not the sections.** What is proved is that the
law-level integral of a quadratic of the field exists and equals the explicit number; the per-`y`
identity `shellDensity_eq_integral_snoc` remains a statement about bounded observables, so no
conditional expectation is constructed and no section-level statement is recovered. The variance is
that of `streamField`, *not* of the renormalised observable `renormField`: the latter would need the
cross moment `E[S · p_last]`, which is the first item of the two-point function and is not
computed. There is no Gaussianity statement (the second moment is not a distribution), no
correlation, no Prokhorov limit and no interacting observable; C3a–C3d, the half-space inequality,
the OS reconstruction theorem and any field law are untouched.

### C3 — use Bałaban's multiscale method for the physical uniform estimates

Bałaban's approach is a principal source of the analytic estimates, alongside reuse of the
already constructed archive witness. It must be applied to the **same family** in C0/C2.
If using Wilson-side estimates, first prove the action/law/observable comparison; a coordinate
change or a Fock representation alone does not identify the renormalization transformation.

Build scale-indexed gauge-covariant spatial/spacetime block maps, local gauge charts and
conditional fluctuation measures. Relate their Gaussian fluctuation coordinates to the
Mehler/Hermite representation. Represent the RG action as pushforward/integration of
measures or expectation functionals, with the effective action defined afterwards.
For a reference Gaussian `gamma` and coarse sigma-field `G`, the coarse density is
`E_gamma[|Psi|² | G]`, not `|E_gamma[Psi | G]|²`. Preserve conditional means and their
covariances when integrating over exterior fields; a chosen Hessian alone is not the
interacting covariance.

Split the difficult estimate into reviewable packets:

- **C3a — exact step and fluctuations.** Specify the gauge transports, constrained
  covariance, boundary conditions, Haar/coarea/Faddeev–Popov factors, domains and the
  conditional Gaussian comparison. Prove identities before estimates; no gauge determinant
  or normalization factor is absorbed into an unspecified constant.
- **C3b — small fields.** Prove scale-uniform local elliptic/covariance/derivative bounds,
  stability of the chosen background and a polymer-activity estimate in an explicitly
  defined norm. Keep relevant/marginal couplings, observable renormalization and field
  redefinitions in the induction; do not assume a global strictly convex magnetic potential.
- **C3c — large fields.** Control the complement, its gauge charts and bad-block entropy
  with a summable tail after normalization and observable insertions. Small-field control
  alone is not a theorem about the full interacting expectation.
- **C3d — running parameters and induction.** Prove the chosen coupling/counterterm
  trajectory stays in the induction domain through arbitrarily many UV scales. Track
  dependence on insertion number, physical separation, volume and phase. In four dimensions
  marginal running can be logarithmic; do not impose a geometric error `r^k` unless proved.
- **C3e — observable limit estimate.** Derive the moment/tightness bounds of C4 and either
  compactness or an actual summable Cauchy estimate for renormalized observables. A stable
  partition function by itself does not establish these correlation limits.

An exact coarse map preserves RP when its pullback preserves the positive-time algebra,
products, conjugation and reflection and the coarse state is its pushforward. Reflection
commutation of a vector contraction alone is insufficient. If an intermediate RG action
or approximate solver does not preserve RP, carry exact regulator RP to the final limit
through convergent reflected moments instead.

Use [Bałaban's large-field step](https://doi.org/10.1007/BF01257412) as a source to inspect
for the gauge construction. Dimock's exposition
[small fields](https://arxiv.org/abs/1108.1335),
[large fields](https://arxiv.org/abs/1212.5562) and
[convergence](https://arxiv.org/abs/1304.0705) is a useful staged proof model, explicitly
for scalar `phi^4` in **three** dimensions. Its conclusions are not a 4D gauge theorem.
The local [YM4 working manuscripts](../Yang--Mills-LLM-experiment/README.md) offer further
analytic candidates; their own unclosed NB/RS/LF/RC/B/CP interfaces and tentative status
must remain visible. Reuse the October archive's completed source lemmas wherever their
hypotheses actually match, rather than reopening its entire construction.

**Acceptance:** a named estimate for each packet with quantifiers and constants adequate
for C4/C5, or a precise conditional result identifying what remains. `balaban_rg_convergence`
may assemble a proved bound; assuming its bound is not completion of C3.

### C4 — prove uniform moments, continuity and the renormalization conditions

Choose one common space of renormalized smeared physical observables. For a classical
field-law route, aim first for a uniform second-moment seminorm bound
`E_sigma |Phi_sigma(f)|² <= C p(f)²`, and weighted distribution-space norm bounds with
compact embeddings for tightness. Control every field/component being claimed. Add higher
moment/uniform-integrability bounds for the polynomial words to be passed to the limit.
The constants must be uniform in the cutoff being removed, with explicit volume scope.

For the all-field reconstruction route, state an arity-dependent growth envelope and test
seminorm orders meeting the **precise corrected OS reconstruction theorem** being used;
existence of each isolated moment is weaker. Keep separated tests, product tests and tests
meeting collision diagonals distinct. Use the existing contact theorem for a selected
archive witness; constructing the same contact prescription for nested observables still
requires its identification and the required positivity/regularity checks.

Fix physical renormalization conditions so rescaling fields to zero cannot manufacture a
limit: exhibit a prescribed nonzero centered two-point pairing at separated physical supports,
or another genuinely nonconstant surviving observable.
Normalized information indicators also need care when their informing masses shrink with
cell volume: keep fixed resolved supports of positive mass or prove the smeared/renormalized
limit, rather than taking unsmeared density ratios at a point.

**Acceptance:** a uniform bound ledger indexed by cutoff, volume, arity, test seminorm and
observable identity, plus nonvanishing physical normalization. No finite-coordinate degree
bound or low matrix residual replaces these estimates.

### C5 — extract a continuum hierarchy, then a law where the positivity permits it

For the nested Hamiltonian path, use spatial boxes with continuous Euclidean time and take
`a -> 0` at fixed physical box, then a volume subsequence `L -> infinity`. A discrete time
step, if introduced, is an additional regulator with its own transfer-kernel consistency.
The archive's Wilson path instead has its stated four-dimensional finite-volume mesh limit
and subsequent volume refinement. Match the paths by a theorem, not by silently exchanging
their limit order. An infinite-volume-first Bałaban variant requires its own uniformity.

First extract on a countable dense set of smearings/words; C4's continuity estimates extend
it to the claimed test topology. Preserve normalization, ordinary positivity and OS RP by
limits of the **same** finite Gram forms. Uniform integrability, not weak convergence alone,
passes unbounded moments. If compactness yields only a subsequence, report subsequential
existence. A proved summable increment estimate can upgrade the chosen trajectory to a
full limit; it does not establish regulator or phase universality.

For commuting real fields, construct the limiting positive-definite characteristic
functional, prove continuity at zero in the nuclear test topology, and apply a proved
Minlos/coordinate-extension theorem to obtain a law on distributions. Alternatively
prove tightness and weak convergence there directly. OS positivity is distinct from the
ordinary positivity needed for that probability law. An abstract noncommutative or graded
hierarchy must retain its own construction; it cannot simply be declared a scalar measure.

**Acceptance:** one actual normalized continuum hierarchy with its field/state identities,
RP, test continuity and nonzero normalization, and a distribution-valued probability law
when claimed. Existence does not wait for uniqueness, a positive mass gap, or an exclusion
of every possible nonstandard model. Those are later, precisely stated properties.

### C6 — make SIRK a certified part of the convergence argument

Use SIRK for `R_sigma=(K_sigma+zeta)^(-1)`, `zeta>0`, or the corresponding bounded
heat-function calculus, after C2 fixes the operator. Separate physical cutoff error,
Hermite/occupation tails, Krylov/rational/leakage error and arithmetic error. A bound
uniform in Krylov rank alone is not uniform in spacing or volume.

For bounded insertions with norms `M_i`, telescoping an ordered correlation product gives
bounds of the form `product_i M_i * sum_j epsilon_j` for the propagator errors, together
with the separately bounded state and insertion errors. For unbounded fields first prove
energy-weighted insertion bounds and heat smoothing for separated times; control the
short-time/contact limit in C4. A seed-only propagation estimate does not control all
vectors created by successive insertions. Use a growing certified word family or a
proved energy-window/tail estimate rather than an unjustified supremum over the whole space.

A useful three-term Cauchy certificate on a declared test/word norm separates the physical increment,
the exact-rational `2M` `U-SIRK` solver remainder, and the CRT finite-precision rounding term:

```text
|S_(n+1)(F) - S_n(F)|
  <= |S_hat_(n+1)(F) - S_hat_n(F)| + (eps_(n+1)(F) + eps_n(F)) + (m_(n+1)/S_(n+1) + m_n/S_n).
```

To infer existence from this route, prove all three right-hand terms are summable for **all**
scales with uniform test seminorm control. Finitely many good numerical comparisons are
not that theorem. Over $\mathbb{Q}$, the `2M` `±1`-commutator U-SIRK half of this Cauchy step is
now **proved** in [ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean)
§8: along $M_q = 4^{q+2}$ and $m_q = \lfloor\log_2 M_q\rfloor + 3 = 2q + 7$
(`uSirk_dyadic_order_eq`), `uSirk_dyadic_error_sum_bound`, `uSirk_c6_telescoping_bound`, and
**`tent_uSirk_c6_bound`** prove the uniform remainder bound $\le (1 + C_{\mathrm{hor}})/6$
($\le 1/6$ on the `2M`-dimensional `±1`-commutator tent space of
[ChapterGegenbauerCCR](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean) §6 with `‖C‖_op = 1`
and `C_hor = 0` on physical modes `0 ≤ k < M`), while `uSirk_fullSpace_block_bound` supplies the
rational block decomposition. On the non-ultrafinitist CRT execution side,
`C6CrtCertificate` ([Convergence](BookProof/BalabanRG/Convergence.lean)) packages all three terms
with `dyadic_crt_remainder_summable` proving summability whenever `m_q ≤ S_q / 4^q` (inside
modular wraparound thresholds provided by `exists_crtSystem_gt` /
`HorizonSchedule.exists_crtSystem_for_envelope`), while `fixed_crt_scale_not_summable` confirms
that holding CRT scale `S` fixed across scales breaks summability. The Bałaban estimates still control unresolved scales (`C3b–C3d`),
while `2M` U-SIRK certifies finite heads and supplies the summable solver-side remainder.

Do not demand finite-rank convergence in full operator norm to a unitary on an infinite
space. Norm convergence of finite-rank resolvents also requires compactness that cannot
be presumed in infinite volume. Strong or observable/energy-local convergence is the
appropriate general goal. Positive-time heat convergence is not obtained by substituting
imaginary time into a theorem about real-time strong convergence.

**Acceptance:** a solver-to-observable estimate with leakage and tails instantiated and
its constants uniform in exactly the limits used. SIRK supplies quantitative control; the
multiscale/tightness/state compatibility estimates carry the continuum existence claim.

### C7 — construct and identify the limiting generator

Where representations differ, compare them through the common observable algebra and its
GNS spaces, or explicit identification maps with proven norm/inner-product consistency.
A single global `L²(gamma)` amplitude limit is optional: interacting/infinite-volume laws
may be singular relative to a chosen Gaussian reference and admit inequivalent cyclic
representations. Do not assume a unitary identification between regulators to prove one.

Two viable analytic routes are a densely defined closable limiting energy form with both
Mosco inequalities (liminf and recovery sequence), or compatible resolvents with a proved
resolvent identity, injectivity and dense range. The latter conditions prevent the
spurious limit `R_sigma -> 0` from being called a densely defined Hamiltonian. Use a common
lower bound for the relative generators. If a form-domain core is used, prove it is a
core for the interacting form, not merely dense in the free Hilbert norm.

The varying-Hilbert-space framework in
[Kuwae–Shioya](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cag/2003/0011/0004/CAG-2003-0011-0004-a001.pdf),
§2, supplies a reference for form/resolvent/semigroup compatibility. It is a theorem to
port and instantiate, not an assumed local API. On a common Hilbert space, use the
existing `StrongResolventConvergence`/Trotter–Kato results for their actual real-time
conclusion, and prove the nonnegative heat-semigroup version needed here. Strong
resolvent convergence by itself does not control unbounded fields or reference states;
C4 and the word-domain estimates remain necessary.

**Acceptance:** a constructed positive self-adjoint relative generator and convergence
of the actual positive-time correlation words, or a precise missing form/representation
estimate. Renormalization shifts must still respect `h+cI -> H+c N_out` before taking
sector-relative or GNS dynamics.

### C8 — reconstruct and bridge one selected hierarchy

Use the positive-time algebra, quotient by its OS null **subspace**, and complete. Reuse
`HalfSpaceState`, `HalfSpaceHilbert` and `HalfSpaceComplex`; prove the concrete state's
translation, reflection, continuity and null-space hypotheses. Euclidean evolution is a
symmetric contraction **semigroup for t>=0**, not a two-sided contractive self-adjoint group.

For the selected archive hierarchy, reuse its reconstruction and analytic-continuation
results through the audited adapter rather than reproving them without need. For the
nested path, establish the corrected OS regularity, Euclidean covariance, permutation
and locality/continuation requirements. A scalar subsector does not certify all gauge
fields; finite Mehler-coordinate rotations do not supply spacetime rotations or boosts.
The [corrected OS reconstruction paper](https://doi.org/10.1007/BF01608978) is the reference
for the exact reconstruction contract, beyond an informal list of axioms.

Prove clustering/ergodicity of the selected phase if the reconstruction target requires
one invariant vacuum; a mixture can remain a valid continuum hierarchy without that
property. A symmetry-compatible phase selection is an additional task, not a consequence
of tightness alone. Exponential clustering or a positive mass gap is stronger than the
asymptotic clustering used for vacuum uniqueness.

Construct the map from a positive-time observable word class to that word on the chosen
reference state. Prove equality of inner products/null spaces and dense cyclic range,
then complex-linearity, field intertwinement and semigroup identity. For a mixed reference
use its GNS cyclic vector. The target is the **physical cyclic space**, not automatically
all outer Fock sectors. `OsFockBridge` packages consequences of this map; it does not
construct it. Generator equality follows only with the relevant closed/domain identification.

**Acceptance:** one diagram ties the retained archive/nested witness, physical observable
algebra, state, fields, forward flow and relative generator together. This identifies a
realization; it leaves open whether other regulator families or phases give equivalent ones.

### C9 — separate nontriviality, uniqueness and mass gap from existence

Pass the fixed nonzero normalization from C4 first. For the stronger physical comparison,
identify the centered stress-trace observable and test its short-distance law and stated
finite-Wick exclusions against the selected archive witness. A nonzero connected fourth
cumulant excludes a Gaussian law for that field; it does not exclude a composite observable
of an underlying free field. A positive Hamiltonian or nonlinear coordinate expression
also does not establish interacting continuum physics.

Keep uniqueness questions separate: limit along the selected trajectory, independence
of subsequence, regulator/counterterm universality, phase uniqueness and contact-prescription
uniqueness. Equality of a complete Schwinger hierarchy can give cyclic reconstruction
uniqueness while these broader questions remain open. Specify the extra properties needed
to distinguish a proposed nonstandard realization instead of assuming they are excluded.

A mass gap requires the full ground projection and cutoff-uniform spectral/decay estimates
for the chosen generator. The archive's positive-energy theorem is not that gap. Use
softmodes U0–U6 for a strong-coupling witness and spectral coverage. For an asymptotically
free UV trajectory, a fixed strong **bare** lattice coupling need not approach the required
continuum regime: identify a physical/coarse scale and prove transport of the claimed
bound under the renormalization flow. Do not interchange infrared gap and ultraviolet
stability, or an inner excitation spacing and the absolute outer-vacuum gap.

### C10 — sector scope, specialist execution and negative controls

QYM is the first interacting target. QED needs its own charge/gauge and infrared contracts;
no positive photon gap is assumed. An extension to QG retains the **vielbein R²** record,
the full potential `M^4/(16 alpha) (1-exp(-sqrt(2/3) phi/M))²` and every interaction.
A Taylor polynomial, densitized comparison or scalaron-only model is not that record.
QG also needs its own physical positivity and covariance analysis. For QG and NS,
coordinate-space products involving spatial derivatives are represented by the specified
momentum convolutions, with cross-mode terms retained. A diagonal parcel approximation
cannot establish the full operator bridge. NS's positive eliminated Hamiltonian and signed
Koopman generator are distinct; NS does not acquire relativistic OS axioms by analogy.

Across sectors keep `dGamma(B²)` separate from `dGamma(B)²`. Full interacting inner
Hamiltonians can have outer-quadratic enclosures without giving Gaussian field laws.

Execution order: **C0 and the archive adapter inventory first; C1/C2 as concrete controls;
C3a–e and C4 for the new family's analytic estimates; C5/C6 and C7; then C8**. The
already-proved external existence/reconstruction path can proceed to identification while
new nested-family estimates are developed. Do not make a mass gap or global uniqueness
a prerequisite for the first existence/bridge deliverable. C9 records additional claims.

Proposed Lean modules/identifiers are implementation tasks, not declarations claimed to
exist. Each specialist packet records the exact theorem type and physical definitions,
remaining assumptions, source/dependency hashes and which limit constants are uniform.
The specialist later runs targeted elaboration, the axiom audit and relevant bridge checks;
this documentation task runs none of those compilation commands.

Negative controls must reject: a measure merely supplied to `ContPrior`; a fixed-dimensional
Gaussian called a 4D field; an unrelated archive witness; mismatched OPE/contact bases;
vanishing or ultralocal-only correlations; a changed inner constant or discarded interaction;
a signed density called a probability; covariance positivity substituted for RP; a
summability hypothesis reported as an instantiated Bałaban estimate; a zero limit
resolvent; and a seed/rank residual presented as a spacetime cutoff bound. Preserve valid
conditional theorems with their missing inputs named rather than marking the whole
continuum problem complete.

## Source audit and bridge work order (2026-11-11)

This revision replaces the earlier external-source commentary as the reading guide for that
commentary. The E0–E5 construction and dated implementation record below remain useful.
The two formalisms have separate endpoints: the nested-Fock/Mehler Hamiltonian is the object
of [softmodes.md](softmodes.md) and [the SM plan](SM_ESA_COMPLETION_PLAN.md); Euclidean
correlations and Wightman reconstruction are an additional route studied **in this file**.
Neither endpoint is a definition of the other. Combining them is a proposed theorem programme.
The priority decision in [CURRENT_WORK_ORDER.md](CURRENT_WORK_ORDER.md) remains in force.

### Physical prior and spatial outer occupation (clarified 2026-11-11)

The empty outer vacuum represents mathematical emptiness. Physical predictions use the
specified non-outer-vacuum prior: one outer particle at each informed point of 3D space.
Information about fields at several points can therefore require several outer particles;
there is no global `N_out = 1` restriction. Outer-free evolution retains the interactions
inside each particle's inner state. An outer particle here is not an elementary SM particle.

Reference: [book.tex](book.tex), “Free field parametrization in Statistical Field Theory”,
especially the recursive second-quantization paragraph and the proposition at distinct
points `x₁,…,xₙ`, expressed as a product of number densities. The text explicitly requires
normalization of these densities into propositions and describes local tensor factors
with at most one point. “Gauge-variant gaussian measure and the phase diagram” separately
uses the cyclic **initial state** to define gauge-invariant expectation functionals.

B0 must specify spatial localization, the local prior factors and their joint state,
including correlations; local occupation does not imply a product prior. Start with
finitely many resolved, distinct spatial supports and give their embedding into the
existing space containing spatial, field, derivative and graded coordinates. Refinement
must implement the manuscript's conditional-probability meaning of spatial points, rather
than assuming point-evaluation vectors in `L²`. Keep the continuous/infinite-information
representation and its consistency estimates as explicit further deliverables.

Write the physical state as `ω_info(A)`, represented when applicable by a normalized
vector `Ψ_info` or density operator `ρ_info`. Correlations are `ω_info(A₁⋯Aₙ)` on their
stated domains. Number-preserving observables can have nonzero correlations in this state.
Their vanishing on the empty `Ω_out` does not obstruct this physical construction and
does not require adding outer-number-changing observables.

### Sources, versions and what was actually inspected

The following are local source readings, not new builds or independent verification runs.
The revisions identify the inspected snapshots; external logs retain their original dates.

* [October submission](../OpenAI-YM-20261028/README.md), revision
  `3456e5e75cf8d4cd558955a5c7638fba2d68f464`: `PublicTheory.lean`,
  `PublicWilson.lean`, `ChallengeSpec.lean`, and the verification usage audit.
* [Results and review](../YM/README.md), revision
  `55ba9fc36293b3f4d52c6b1f813169a0be76ee98`: the 10 November assessment
  (`docs/assessment-1.pdf`), plus the October package's `docs/checks.md`,
  `checks/AcceptanceSpec.lean`, `checks/OPESpec.lean` and dated `evidence/`.
* [Balaban manuscripts](../Yang--Mills-LLM-experiment/README.md), revision
  `c7fef8b21b5846e1b5806a7d4f915737b9130c27`: the YM4 assembly overview PDF,
  YM4 source outlines and RP1's Theorem A. The README explicitly treats mathematical
  claims as tentative and not satisfactorily vetted; QED3/YM3 are manuscript claims too.

The October package uses Lean 4.32.0; this repository pins 4.28.0. Reuse of an external
proof would require an explicit port, dependency/license review and local proof checks.
No external theorem has been imported or made an extra axiom by this planning revision.

### Correct scope of the reusable examples

**One witness for many claims.** `JointExistence` chooses one Wilson family before the
volume order, then a subsequence and hierarchy. The review's `CombinedAcceptance` similarly
binds one table and `Spec.Final` witness for its lattice, phase, Ward, operator-content and
trace clauses. This prevents independent existential claims from silently choosing different
theories. Adopt that dependency structure for the bridge below.

**Two limit orders, two projects.** In the October source, `WilsonFamily.Converges` asserts
full mesh convergence at each suitable fixed physical volume, then convergence along a
volume subsequence. The Balaban YM4 overview instead chooses an infinite-volume Gibbs state
at each fixed spacing, then a subsequential continuum limit. Its target is a scalar SU(2)
action-density theory at small reference coupling. These orders cannot be interchanged
without a new uniformity theorem. Record one route in E2; any agreement is a separate result.

**Reconstruction is a reference target, not an imported local construction.** The review's
independent `PhaseAndOS` bridge concerns the selected centered stress-trace scalar family
on zero-diagonal Schwartz tests, including arity-linear growth and actual integral pairings.
The source has broader reconstruction conclusions, attached as `SourceConclusions`; this
is distinct from an independent all-field OS check. E3 must state its own test domain,
regularity, covariance and positivity hypotheses. Contact extensions do not automatically
supply unrestricted-test RP or raw lattice convergence on collision diagonals.

**Vacua and spectra.** W0 includes positive energy and a unique invariant vacuum in each
selected reconstructed theory. The unselected limit is a phase average; neither global
phase uniqueness nor a unique thermodynamic limit follows. Positive energy is
`energyMomentum.projection forwardConeᶜ = 0`; the nonzero vacuum still sits at momentum
zero. An energy gap means `E_H((0,m)) = 0`, or the E5 decay estimate off the full ground
projection. It does not mean that a ball containing the vacuum has zero projection.

**Grading and non-freeness.** External field grades form a filtration, not a proof of exact
scaling dimensions or conformal invariance (`OPESpec.lean` says so explicitly). Our
`totalDegree_magWeight_le` bounds ordinary polynomial degree in independent coordinates;
it does not identify a gauge-invariant local label. A proposed dictionary must distinguish
coordinate degree, engineering weight and quotient relations. The trace law
`r⁸ log²(1/r) C(r) → 3 dim(g)/π⁴` excludes specified finite Wick profiles; it supplies no
infrared gap. If a nested model is to represent that particular theory, its selected
observable must pass the same test. An abstract Hilbert-space isomorphism is insufficient.

**Landed 2026-11-11, in exactly that finite form.**
`BookProof/Sm/ChapterSmFreeModeExclusion.lean` states it as code rather than as prose:
`shortNorm r = r⁸ log²(1/r)` (the exponent is the weight of two grade-4 insertions,
`weight = 4 + 4`), `modeKernel E t c r = c · E^t · exp(−rE)` for the external
`(1/2E) E^timeOrder num(p) exp(−rE)` at fixed momentum, `wickSum` for the finite `List`, and
`not_eventuallyEq_wickSum` for the exclusion itself. The analytic half is proved
(`tendsto_shortNorm_modeKernel`: the normalisation kills one mode, hence
`tendsto_shortNorm_wickSum` kills a finite sum). The trace coefficient enters as a
**hypothesis** on `F`, so the module assumes nothing about any nested model's observable, and it is
finite-list only — `not_eventuallyEq_modeKernels` is the form an S3 candidate must fail.

### Two routes and the proposed common acceptance object

Keep E0–E3 as the Euclidean construction route. Keep S0–S4 of `softmodes.md` and P0–P8
of the SM plan as Hamiltonian routes with their own success criteria. The following bridge
packets refine E4; their names describe **proposed deliverables**, not existing declarations.

1. **B0 — observable and prior dictionary.** Fix a single nested Hamiltonian, statistics,
   spatial occupation/prior, physical sector, closure and common invariant domain. Select
   normalized propositions and smeared physical
   observables on it. Give their adjoints, reflection/time convention and gauge relations.
   Construct a candidate Euclidean hierarchy from these data, with domains/integrability
   for each product. A bare magnetic component is not automatically an invariant label;
   a magnetic energy alone is not the full covariant stress trace.
2. **B1 — state and time agreement.** For a chosen Euclidean limit/phase, prove equality
   of its separated smeared moments with the chosen nested reference-state moments at ordered
   imaginary times. Specify an extension to coincidence diagonals only if proved. Prove
   positivity, time translation and the null-space identities needed on the common algebra.
   Either construct the Euclidean state from the Hamiltonian or compare with an external
   construction; E0's Wilson benchmark alone does not identify the manuscript model.
   An arbitrary information prior need not be stationary, a ground state or invariant
   under spacetime symmetries. Verify the particular state hypotheses required for the
   selected Euclidean/OS theorem; retain general prior-dependent predictions separately.
3. **B2 — construct the unitary.** Send an OS word class to the corresponding nested
   observable word applied to the selected reference vector `Ψ_ref`, not the empty
   `Ω_out`. B1 must identify inner products and null vectors. For a mixed reference state
   use its GNS representation and cyclic vector; do not assume it is a vector in the
   original outer space. Complete onto that **physical cyclic space**. A number-preserving
   algebra acting on a fixed-number prior remains in that sector; full-Fock surjectivity
   is not required. Intertwine fields, reference states and forward semigroups on their
   specified domains. Generator equality follows from
   the semigroup identity; a formal core equality needs closure/core arguments instead.
4. **B3 — covariant completion and spectral transfer.** Construct spatial translations
   and covariance/locality for the represented observables, or explicitly retain these
   as open hypotheses. Transport the full ground projection through B2 before a gap or
   clustering assertion. Wightman claims require the entire reconstruction contract;
   ESA and a Hamiltonian gap alone do not provide boosts, locality or a momentum spectrum.

The common acceptance object must bind the spatial prior/reference state, phase,
observable dictionary, core,
unitary, semigroup and ground projection once. An OPE result obtained from a separate
existential witness needs an explicit identification: the review's separate OPE endpoint
is itself documented as not automatically sharing the combined endpoint's chosen witness.
A successful bridge relates the two formalisms; failure to construct it leaves valid
Hamiltonian and Euclidean results separately labeled.

**First B0 acceptance test:** calculate a normalized proposition and a nontrivial
correlation in the stated spatial prior, retaining joint information at different
points. On the outer one-particle sector, `dΓ(O)` acts as the inner `O`, so products
recover inner operator products on their common domain. On many-particle states retain
the cross-particle terms; use the book's normalization of number-density propositions.
Testing only `Ω_out` tests emptiness and cannot validate or invalidate these predictions.

### Analytic ideas to adapt with their hypotheses

The Balaban overview labels NB, RS, LF, RC, B and CP not closed. Its other boxes are
conditional on their inputs, not stand-alone construction theorems. CP is useful as a
checklist for a **proposed** conditional Gaussian comparison: identify the exterior
sigma-field, charts, full interacting density, coarea/Haar and gauge factors, constrained
Hessian, boundary terms, retained activities and exterior force before comparing covariance.
Its requirement to average histories before normalization and retain covariances of
conditional means prevents replacing the interacting law by a chosen Gaussian Hessian.

RP1's Theorem A assumes an actual random-distribution probability measure, exponential
moment control, translation invariance and RP for coordinate **and diagonal** mirrors,
with a restricted tensor representation (planar weights in `{-2,-1,0,1,2}`). Its conclusion
concerns rotation covariance of moments on disjoint-support tuples. The YM4 overview also
lists angular/plate and flat-test extension inputs. E2 must choose and verify the applicable
criterion, including its domain; one reflection plane or finite Mehler-coordinate rotations
cannot replace it. The absence of a continuum measure in the October endpoint blocks
a direct application of the random-distribution version until that measure is constructed.

### Verification packets and stopping rules

Reuse `scripts/axiom-audit`; supplement future bridge work with a manifest of endpoint
**types and reachable definitions**, source/dependency hashes, complete commands and dated
logs. What that script already enforces (landed 2026-11-11): `axiom_ledger.lean` writes one row
per theorem — `name` and its transitive axiom closure — to `evidence/axiom-ledger.tsv`, and the
gate fails on anything outside `{propext, Classical.choice, Quot.sound}`, on a ledger shorter than
its coverage baseline, and on an axiom **added** to a named declaration against the committed
baseline. It is wired into `axiom-gate.yml`. What it cannot do is the second half of the sentence
above: it checks axiom footprints, not that the endpoint type is the intended one, which is why the
negative controls must reject a changed proposition and a changed physical operator definition as
well as an added axiom. The October usage audit distinguishes endpoint-reachable declarations from
unrelated compiled modules. Axiom cleanliness alone does not detect a wrong target.
The review records separate combined/OPE Comparator runs, cache reuse and macOS development
mode without an external kernel; do not describe those records as a fresh local replay.

Next local deliverable: B0 for one concrete observable and B1 at a finite regulator, with
an explicit unproved continuum estimate. Keep the full E2 limit and B2 unitary conditional
until their inputs exist. Hashimoto/SIRK applies after the self-adjoint operator is fixed;
its approximation error neither constructs a Euclidean law nor proves any bridge packet.

**Landed 2026-11-12, in exactly that finite form.** `BookProof/OSReconstruction/ObservablePrior.lean`
states the two packets as code, `sorry`-free and with axiom footprint
`{propext, Classical.choice, Quot.sound}` only.

* **B0.** `SpatialPrior n Ω` is the stated prior: a probability law `μ` on a finite information
  space together with `n` resolved, distinct supports `inf : Fin n → Ω → Bool`. The law is an
  arbitrary *joint* law, so local occupation does not imply a product prior. `SpatialPrior.prop`
  is the **normalized number-density proposition** at a support, and `SpatialPrior.expect_prop`
  proves `ω (prop i) = 1` for every prior with positive mass there — the one-point functions
  therefore carry no prior information at all. `SpatialPrior.corr_eq` identifies the two-point
  function as `joint i j / (mass i · mass j)`, and `SpatialPrior.corr_eq_one_iff` turns that into
  the dictionary statement **correlation `1` ⇔ joint information factorizes**. The first
  acceptance test is `correlatedInformation`: two distinct supports whose informed sets coincide,
  where `correlatedInformation_corr` is `2` and `correlatedInformation_corr_ne_one` says it is
  not the uncorrelated value. The empty outer vacuum is `emptyVacuum`, and
  `emptyVacuum_cannot_distinguish` is the plan's remark made precise — its values vanish for
  every prior, so it validates nothing.
* **The one-particle sector.** `dGamma_diag_one_particle` is
  `dGamma_one_particle` specialized to a diagonal column, and `dGamma_diag_mul_one_particle` is
  the product statement B0 asks for: `dΓ(f) (dΓ(g) e_k) = dΓ(f · g) e_k`, so products recover
  inner operator products on their common domain.
* **B1 at the finite regulator**, on `gibbsHalfSpaceState` of `HalfSpaceFreeState`.
  `gibbsFun_posTime_eq` gives the one-point function as the boundary average,
  **`gibbs_separated_moment_factorises`** gives
  `⟨F, G⟩_OS = ω F · ω G`, and `gibbs_connected_corr_zero` concludes that the connected
  two-point function vanishes identically. The equality B1 asks for therefore holds at the
  regulator, but only because both sides are the empty correlation: the regulator's two halves
  are independent draws, and its time translation (`regulatorTimeTranslation`) is trivial.
* **The unproved continuum estimate** is `B1ContinuumEstimate ω T F m C` — a `def … : Prop`, not
  an axiom: after the continuum limit the connected two-point function of the chosen observable
  decays at rate `m > 0`. `b1ContinuumEstimate_of_clustering` shows it is exactly the
  specialization of the corpus's `SchwingerClustering` to one observable, i.e. the shape
  `osNorm_evol_le_of_clustering` and `genForm_gap_of_clustering` consume. The decay itself is
  **not** proved here; it is Bałaban's infrared input.

Boundary of the module, recorded there as well: finitely many resolved supports and a finite
information space (the continuous/infinite-information representation and its consistency
estimates are not built and no point-evaluation vectors in `L²` are assumed); the propositions are
normalized indicators rather than products of independent number densities; and B2/B3 are
untouched — no unitary `U : ℋ_OS → ℱ` is built (the corpus's `OsFockBridge` still states the
conditions and proves only their consequences).

**Landed 2026-11-12, the rest of B0's clause.** `BookProof/OSReconstruction/PriorRefinement.lean`
takes the three remaining items the paragraph above names — the conditional reading of a spatial
point, refinement, and the infinite-information representation with its consistency estimate — and
states them as code, `sorry`-free, axiom footprint `{propext, Classical.choice, Quot.sound}` only.

* **Conditional probability at a spatial point.** `SpatialPrior.massOn` / `jointOn` are the prior
  masses of an arbitrary event and of a conjunction; `massOn_inf` and `jointOn_inf` show the B0
  quantities are the case `A = inf i`, so no new notion is introduced. `SpatialPrior.cond` is the
  conditioned law (`cond_sum_one`: it is again a probability law), `cond_mass` reads the conditional
  mass at a point as `jointOn A (inf i) / massOn A`, `cond_expect` is Bayes' rule, and
  `cond_massOn_self` says conditioning makes `A` certain. `cond_expect_prop` records that B0's
  normalization survives conditioning. This is the manuscript's conditional meaning of a spatial
  point, with no point-evaluation vector in `L²` anywhere.
* **Refinement consistency.** `PriorRefinement` splits the information space as `Ω × Γ` with an
  arbitrary *joint* law on the product (the "no product prior" requirement is kept) and reads the
  resolved supports off the coarse factor; `PriorRefinement.coarse` is its marginal. Then
  `mass_refined_eq_coarse`, `joint_refined_eq_coarse`, `corr_refined_eq_coarse` and
  `expect_refined_eq_coarse` prove that splitting the information space changes no B0 number —
  the finite consistency estimate.
* **Infinite information.** `InfSpatialPrior n Ω` drops `[Fintype Ω]`: `Ω` is arbitrary, the law is
  an `ℝ`-valued mass function, and the *resolved* information is an explicit finite support
  `s : Finset Ω` (states outside `s` are unresolved, not `L²` vectors). `expect_prop`, `corr_eq`
  and `corr_eq_one_iff` transfer the whole dictionary, `ofFinite_corr` shows the finite packet is
  the case `s = univ`, and `correlatedInformationNat` repeats the acceptance test on the infinite
  information space `ℕ`, with `corr = 2 ≠ 1`.

Boundary recorded there: the refinement is the product `Ω × Γ` (not a general coarsening map), and
`InfSpatialPrior` has a finite *resolved* support inside an infinite information space — the
continuous law with no atomic support is still not constructed and remains an input, as does the
continuum estimate `B1ContinuumEstimate`.

**Landed 2026-11-12, the continuum regularization.** `BookProof/OSReconstruction/ContinuumPrior.lean`
closes the "continuous law" half of that boundary: the information space now carries a genuine
probability **measure**, and the dictionary is stated with integrals instead of fiber sums. Axiom
footprint of every headline theorem: `{propext, Classical.choice, Quot.sound}`; no `sorry`.

* **The measure-theoretic prior.** `ContPrior n Ω` is `μ : Measure Ω` with `IsProbabilityMeasure μ`
  and `n` measurable resolved supports; `ContPrior.mass` / `.joint` are `μ.real` of the informing
  event and of the conjunction, `.prop` is the normalized indicator, `.expect` is the integral
  against `μ`. `ContPrior.expect_prop` proves `∫ prop i ∂μ = 1` for every prior of positive mass,
  and `ContPrior.corr_eq` / `corr_eq_one_iff` restate the B0 dictionary (`joint / (mass * mass)`,
  unit correlation iff the joint measure factorizes). Nothing here is a point-evaluation vector in
  `L²`.
* **Refinement invariance (pushforward).** `ContRefinement` refines `Ω` to `Ω × Γ` with an arbitrary
  probability measure on the product — the tag may stay correlated with the coarse information —
  pulls the supports back along `Prod.fst`, and takes `ContRefinement.coarse` to be the pushforward
  `Measure.map Prod.fst`. Then `mass_refined_eq_coarse`, `joint_refined_eq_coarse`,
  `corr_refined_eq_coarse` and `expect_refined_eq_coarse` say marginalization changes no B0 number;
  the proofs are `Measure.map_apply` / `integral_map`, the exact analogue of the finite fiber sums.
* **Exhaustion/truncation consistency.** For a monotone exhaustion `A k ↑ inf i`,
  `ContPrior.tendsto_mass_of_iUnion` gives `μ.real (A k) → μ.real (inf i)`, `tendsto_pair_of_iUnion`
  does the same with both supports exhausted at once, and the bundled
  `ContPrior.tendsto_dictionary_of_iUnion` states the whole dictionary in one `Tendsto`: the mass
  vector, the joint matrix and the correlation matrix of the truncations converge coordinatewise to
  the continuum values (the correlations under the hypothesis that the limiting masses are
  positive). So the finite regulator's numbers are limits of the continuum ones — the finite packet
  is a genuine regularization of this object.
* **Acceptance test on a continuum information space.** `unitIntervalLaw` (Lebesgue measure
  restricted to `[0,1]`, a genuine probability measure) with both supports `[0, 1/2]`:
  `correlatedInfoCont_corr : corr 0 1 = 2` and `correlatedInfoCont_corr_ne_one` reproduce the finite
  acceptance test with integrals rather than sums.

Boundary recorded there: the continuum *law* is still an input — `IsProbabilityMeasure` is assumed,
never derived, and no Euclidean measure is constructed; supports are measurable sets of positive
finite measure, and the propositions are normalized indicators (not products of independent number
densities). The bundled exhaustion statement converges the dictionary coordinatewise, not in a
single operator topology, and the correlation clause needs the limiting masses to be positive. No
spatial translation, no unitary `ℋ_OS → ℱ`; B2/B3 remain conditional, and `B1ContinuumEstimate` is
still an explicit input.

**Landed 2026-11-12, B2 on the one-particle sector.** `BookProof/OSReconstruction/OneParticleBridge.lean`
gives `OsFockBridge` an inhabitant **whose `U` is constructed rather than assumed**, which was the
one thing the bundle's two previous inhabitants (`OsFockBridge.id`, `osFockBridgeOfMulModel`) never
did. Axiom footprint `{propext, Classical.choice, Quot.sound}`; no `sorry`.

* **A concrete state.** `evalZeroState` is the point-evaluation functional `ω F = F 0` on the full
  observable algebra — additive and homogeneous for *every* observable, θ-invariant because
  `fieldReflection` fixes `0`, and reflection positive because its OS form factorizes:
  `evalZero_osBilin : ⟨F,G⟩ = F(0)·G(0)`, hence `⟨F,F⟩ = F(0)² ≥ 0`.
* **Its OS space is the one-particle line, and the isometry is built.** The radical is the kernel of
  evaluation at `0` (`evalZero_mem_radical_iff`); evaluation descends to the quotient as `evalQuot`,
  which is an isometry onto `ℝ` (`evalQuot_norm : ‖[F]‖ = |F(0)|`, `evalQuot_surjective`), so
  `𝔄/𝔑 ≃ₗᵢ ℝ`. `LinearMap.extendOfNorm` along the dense embedding gives
  `evalHphysU : ℋ →ₗᵢ[ℝ] ℝ` (`evalHphysMap_norm`), onto (`evalHphysU_denseRange`).
* **The bridge.** `oneParticleBridge P : OsFockBridge ℝ P (oneParticleFlow P)` for an arbitrary
  transfer semigroup `P`, with all three fields proved: `U` is the constructed isometry, its range
  is dense, and on a one-dimensional sector every vector is `x = U x • Ω`, so linearity gives
  `U (P τ x) = c τ · U x` with `c τ = U (P τ Ω)` (`oneParticleScalar`) — the Fock-side flow is the
  scalar flow `c τ • id` (`oneParticleFlow`). The two-point function becomes
  `⟪x, P τ x⟫ = c τ · ‖x‖²` (`oneParticleBridge_twoPoint`) and `‖P τ x‖ = |c τ| ‖x‖`
  (`oneParticleBridge_norm`); `oneParticleBridge_unitary` records that the identification is a
  unitary.

Boundary recorded there, and it is the honest reading: the instance is non-conditional in `U`, but
it is a **degenerate model**. The point-evaluation state is a character of the observable algebra,
which is *why* its form is rank one and its Hilbert space is a line — there is no multi-particle
content to identify. `F = ℝ` is the one-particle sector of the Fock space over a one-dimensional
one-particle space and `oneParticleFlow` is `dΓ` of `c τ • id` there; it is not the manuscript's
inner `h_F`, no complex structure, spatial translation or identification with `ℱ_out` is built, and
`P` stays an input as for every bridge. The interacting B2 — a unitary `ℋ_OS → ℋ_ref ⊆ ℱ_out`
intertwining the smeared fields and the actual heat semigroup — remains open; this module only
records that the bundle is satisfiable by a constructed map, so B2's difficulty is the model, not
the bundle.

**Landed 2026-11-13, a physical (non-character) instance.**
`BookProof/OSReconstruction/FiniteVolumeGibbsBridge.lean` (namespace `TwoStateGibbs`) gives the same
bundle an inhabitant whose state is a **finite-volume Gibbs state** — not a character — with a
**two-dimensional** OS Hilbert space and a constructed isometry onto `ℝ²`. Axiom footprint
`{propext, Classical.choice, Quot.sound}`; no `sorry`.

* **The state.** The ensemble is the two *constant* field configurations `φ_t = const a_t`,
  `a = (0, 1)`. A constant field is fixed by `fieldReflection` whatever the component encoding is
  (`fieldReflection_constConfig`), so `θ` acts trivially on the support and
  `gibbs_osBilin : ⟨F,G⟩ = Σ_t w_t · F(φ_t) · G(φ_t)` is reflection positive *termwise*
  (`gibbs_reflectionPositive`). Boltzmann weights `w_t = exp(−β a_t²)/Z` are positive
  (`gibbsWeight_pos`) and normalized (`gibbsWeight_sum`); `gibbsState β` is the resulting `OSState`.
* **Finite support is forced, not a convenience.** `LinearFunctional` asks for additivity on *all*
  observables `Config → ℝ`, and Lean's Bochner integral is not additive off the integrable
  functions, so a Gibbs measure with infinite support cannot be a `LinearFunctional`. A
  finite-support Boltzmann law can, and `Σ_t w_t δ_{φ_t}` is the Gibbs measure of that
  sub-ensemble.
* **Non-character.** The indicators of the two configurations have disjoint support, so
  `gibbs_not_multiplicative : ω(δ₀ δ₁) = 0 ≠ w₀ w₁ = ω δ₀ · ω δ₁` — exactly what the
  point-evaluation state cannot exhibit.
* **The space.** The radical is `{F | F(φ₀) = F(φ₁) = 0}` (`gibbs_mem_radical_iff`), so `𝔄/𝔑` is
  two-dimensional; `gibbsCoord F = (√w_t · F(φ_t))_t` annihilates it exactly
  (`gibbsCoord_eq_zero_iff`), descends to an isometry `gibbsQuot` (`gibbsQuot_norm`,
  `gibbsQuot_surjective`), and `LinearMap.extendOfNorm` extends it to
  `gibbsU β : ℋ →ₗᵢ[ℝ] ℝ²` (`gibbsHphysMap_norm`, `gibbsU_denseRange`).
* **The bridge.** `gibbsBridge β E : OsFockBridge ℝ² (gibbsTransfer β E) (gibbsFlow E)`, both
  flows scalar (the two configurations are degenerate in energy), with
  `⟪x, P τ x⟫ = exp(−τE) ‖x‖²` (`gibbsBridge_twoPoint`) and `‖P τ x‖ = |exp(−τE)| ‖x‖`
  (`gibbsBridge_norm`).

Boundary recorded there: the state is a **two-point** sub-ensemble of the lattice Gibbs measure, not
the full Gaussian Gibbs measure; the genuine lattice Gibbs state of E3 (`gibbsFun V`) is not a state
of this carrier at all — its full-algebra OS form `Σ_{x,y} w x w y F(y,x) G(x,y)` is indefinite
(take `F(1,2) = 1`, `F(2,1) = −1`), and reflection positivity there holds only on `𝔄₊`, where the
OS space is a line again. Both configurations carry the same energy, so the transfer semigroup is a
scalar and no nontrivial dynamics is exhibited; `P` remains an input, as for every occupant of the
bundle; no spatial translation, complex structure or identification with `ℱ_out` is built. B2 in
general remains open.

**Landed 2026-11-14, the `Config`-side reflection positivity of item 3.** `BookProof/ReflectionPositivity/HalfSpaceSplit.lean`
§8 carries out the one bookkeeping step `gffConfigMeasure` left open, and it does so in the form the
lattice theorem needs — the OS *integral* rather than the measure — so the step costs three short
lemmas rather than a `Measure.map`-through-`withDensity` fight. No `sorry`; axiom footprint of every
theorem below `{propext, Classical.choice, Quot.sound}` only (`Work/HalfSpaceSplitAudit.lean`).

* **`gffHalfDensity`** is `exp(−h)`, one half of `configGibbsDensity`, with `gffHalfDensity_pos`,
  `measurable_halfMassAction` and `measurable_gffHalfDensity` supplying what the density argument
  needs.
* **`integral_splitMap_gffConfigMeasure`** — for any `G`,
  `∫ G d(splitMap (gffConfigMeasure m)) = ∫ a y₋ · a y₊ · G dLeb` on `(Y × Y)` with `a = gffHalfDensity m`.
  The proof is `integral_withDensity_eq_integral_toReal_smul`, which is unconditional in the
  integrand, plus `ENNReal.toReal_ofReal` — no integrability hypothesis on `G`.
* **`gffConfigMeasure_osForm_nonneg`** — hence `0 ≤ ∫ fkOSForm f ((), ·) d(splitMap ω)` for **every**
  future-half observable `f`, with no hypothesis on the state and none on `f`. This is §6's `hsplit`
  consumed at the one place `fkKernel_reflectionPositive` uses it: `fkKernel_inner` evaluated at the
  single boundary point `()`, where the product `ν ⊗ ν` *is* the Feynman–Kac square.
* **`gffConfigMeasure_isReflectionPositive`** — therefore the `hRP` of `reflection_positivity_continuum`
  holds for the functional `F ↦ ∫ F d(gffConfigMeasure m)` on the future-half observables, via
  `isReflectionPositive_of_splitIntegral`. Reflection positivity is not assumed anywhere in the
  chain; it is derived.

Boundary, in the same shape as §7's: the state is the **mass (ultralocal)** Gibbs measure on `Config`,
not the nearest-neighbour one, and it is unnormalised (positivity is invariant under a positive
rescaling, which is all that is used, so `m` is arbitrary). The coupled case stays the input its
module records: a nearest-neighbour action has no `ν ⊗ ν` split, which is exactly why the free-field
OS theorem is stated on the `2n+1`-slice model with a boundary slice and law `ρ ⊗ ν_z ⊗ ν_z`. No
spatial translation, no infinite-volume limit, and no unitarity `ℋ_OS → ℱ_out` is added here; E2 and
B2/B3 are untouched.

## Revised work order (2026-11-08)

This section supersedes the architecture, priority list and completion claims below **as a
reading guide for this file**. The earlier dated material is retained as implementation
history. It does not change the programme priorities in `CURRENT_WORK_ORDER.md` or claim
a continuum Yang–Mills construction, a mass gap, or conformal invariance. “4D Euclidean
to 3D” means reconstruction on a spatial slice with real-time evolution in $3+1$
dimensions; it is not a reduction to a three-dimensional spacetime theory.

This is a source-level documentation audit, not a fresh Lean build. Use **U** for an
existing result within its stated model, **C** for a missing hypothesis/identification,
**N** for an invalid inference, and **B** for a boundary of scope. Existing theorem
names such as `continuum` or `unconditional` do not erase their binders.

### Sources and conventions

* [book.tex](book.tex): the recursive second-quantization paragraph beginning “Since the
  second-quantization procedure can be applied recursively”, “Relation with the BRST
  formalism”, and “Pure SU(3) Yang-Mills theory”. These fix the nested field algebra
  and the role of observables; they do not identify an arbitrary Euclidean measure
  with the manuscript's Hamiltonian realization.
* [Book/FreeField.lean](Book/FreeField.lean), the Mehler-limit section, and
  [Book/SolovayTensor.lean](Book/SolovayTensor.lean), “Only the Mehler Measure on the
  Infinite Part”: Gaussian coordinate laws and Hilbert-space parametrization.
* [Book/YangMillsQuantization.lean](Book/YangMillsQuantization.lean), “The Weyl-Gauge
  Quadratic Form and the Friedrichs Route”: the inner Hamiltonian and its outer lift.
* [Hashimoto–Nodera](../papers/Hashimoto.md), Definition 2.4 and Theorem 4.1: bounded
  resolvents and approximation of operator $\phi$-functions, not an infrared gap theorem.
* [softmodes.md](softmodes.md), “Revised work package (2026-11-08)”: representation
  bridges, independent spectral exclusion, and the distinction between the absolute
  inner edge and inner excitation separation. Its S0–S4 obligations apply here too.
* [docs/euclidean_cft_proof.md](docs/euclidean_cft_proof.md): the detailed implementation
  record. Its older absence claims must be read against the newer modules listed here.

Keep four spaces distinct: the Euclidean configuration measure space $\mathscr X_E$;
its reference amplitude space $L^2(\gamma)$; the reconstructed OS space $\mathcal H_{OS}$;
and the manuscript's outer graded Fock space $\mathcal F_{out}$ over an inner space
$\mathcal K$. A Gaussian-chaos Fock representation of $L^2(\gamma)$, when constructed,
is another identification to prove, not a synonym for all four spaces.

Use $\theta$ for geometric reflection and
$\Theta F=\overline{F\circ\theta}$ for its action on complex observables. Reserve
$\Omega_{OS}=[1]$ for the reconstructed cyclic vector, $\Omega_{out}$ for empty outer
space, $\Psi_{info}$ for a vector prior when available, and $Q_{BRST}$ for the auxiliary
charge. An OS vacuum interpretation needs the chosen state hypotheses; it does not
identify that vector with empty outer space. BRST cohomology and the OS null-space
quotient serve different purposes and cannot replace one another.

### Corrections that govern the route

**N — finite coordinate rotation is not Euclidean field invariance.**
`EuclideanFock4D.mehlerMeasure4D = gaussianE 4` is a law on $\mathbb R^4$.
`mehler4D_O4_invariant` proves orthogonal invariance of that law, not invariance of a
random connection $A_\mu(x)$ under spacetime translations and rotations. Specify the
covariance and the action on spacetime, vector and colour indices. Rotational symmetry
alone also says nothing about reflection positivity of that covariance.

**N — nesting, scale decomposition and direct sum are different constructions.**
The manuscript's nested lift is $H=d\Gamma(h)$ with an interacting **inner** $h$.
A decomposition $\mathfrak h=\bigoplus_k\mathfrak h_k$ has a Fock tensor-factorization
only after the appropriate Fock functor and reference vacua have been specified.
It does not identify $\bigoplus_k\mathcal F_k$ with
$\bigotimes_k\mathcal F_k$ or with recursively nested Fock space. In the current
`BalabanRG` model, `Sector k` is the same $64$-dimensional real coordinate space at
every scale. `blockAveragingOp` projects the four component slots at each cell to
their common value; it is not yet physical gauge-covariant spatial block averaging.

**N — contraction does not preserve Born normalization.** Conditional expectation is
an $L^2$ contraction, not generally an isometry. For a coarse sigma-algebra $\mathcal G$,
the coarse density of $|\Psi|^2d\gamma$ is
$E_\gamma[|\Psi|^2\mid\mathcal G]$, not
$|E_\gamma[\Psi\mid\mathcal G]|^2$. The positive square-root amplitude update is
generally nonlinear. RG pushforward is linear on measures, while an effective-action
update involving a logarithm is not linear on amplitudes.

**N — commutation with reflection alone does not preserve RP.** To push RP through a
coarse map, prove its pullback sends the coarse positive-time algebra into the fine
positive-time algebra, intertwines reflection and preserves products/conjugation; then
identify the coarse state with the pushed-forward state. A bounded vector operator
$Q\Theta=\Theta Q$ alone supplies none of these state identities.

**N — the Wick obstruction is not a degree-three threshold.** The historical example
$\theta X=-X$ gives $E[(\theta X)X]=-E[X^2]<0$ already at degree one. For a centred
real Gaussian with compatible reflection symmetry, positivity of the **reflected
covariance on positive-time test functions** supports RP on the whole polynomial
algebra via Wick/chaos decomposition. There is no universal failure at degree three.
For ordinary quadratic monomials retain the same-half/disconnected contractions;
a formula containing only cross-plane contractions needs Wick ordering or centering.
The Markov/Feynman–Kac route remains a useful sufficient proof, not the only possible one.

**N — full-algebra RP is stronger than physical OS positivity.**
`ReflectionPositivity.IsReflectionPositive` quantifies over every `Observable`.
`OSReconstruction.OSState` consumes that stronger predicate and `Hphys` quotients the
full algebra. `ReflectionKernel.mk_thetaObs_eq_mk` shows the reflection becomes the
identity in that quotient under its hypotheses. Physical reconstruction instead uses
$\mathcal A_+$ only. Do not feed a theorem of RP **on** `PositiveTimeAlgebra` into
`OSState` as if it proved the stronger predicate. Reuse the quotient proof patterns
after restricting their carrier and hypotheses.

**N — Euclidean time is a forward semigroup.** Contractivity at every real time plus
the group law forces isometries; adding self-adjoint transfer maps makes the family
trivial (`TransferSelfAdjoint.physEvolCompletion_eq_one`). Use $\tau\ge0$,
$P(\tau)=e^{-\tau H}$ and the right generator $A=-H$, not a two-sided contractive
group or Stone's unitary-group converse. Real-time unitarity comes after identifying $H$.

### E0 — select and identify the concrete Euclidean model

Start with a finite-volume lattice benchmark with a specified compact gauge group,
links, plaquettes, boundary conditions and normalized Haar product measure. Define
$\mu_{a,L}=Z_{a,L}^{-1}e^{-S_{a,L}}\nu_{a,L}$ and the gauge-invariant observable
algebra. Separate this from a scalar Gaussian benchmark with a chosen covariance $C$.
A Gaussian coordinate prior does not by itself define the interacting measure or its
gauge-invariant correlations; a gauge-fixed vector Gaussian need not be RP on all components.

For a Mehler description choose a nuclear test space/cylindrical coordinate system,
a positive covariance and compatible finite marginals. If using a distribution-valued
field, prove the realization there. Standard independent Gaussian coordinates do not
produce identity-covariance Gaussian probability on $\ell^2$, and a pointwise “uniform
measure on the unit sphere of a Hilbert space” is not the needed construction.
At each finite cutoff establish the unitary chart and field identities. Hermite **functions**
need their Gaussian weights and normalization; bare Hermite polynomials are not an
orthonormal basis for Lebesgue $L^2$. A Gaussian chart does not add an oscillator
confinement term to the physical Hamiltonian (softmodes S0).

**Acceptance:** a model contract giving the measure, expectation, reflection, positive-time
test functions, field/loop observables and embeddings. Distinguish spatial volume $L$,
lattice spacing $a$, basis cutoff $\Lambda$ and RG depth $n$.

### E1 — assemble finite-model RP, then preserve it under actual coarse maps

Use a site-reflection/conditional-boundary benchmark first. With past/future conditional
laws matched by reflection, prove

$$d\mu(z,y_-,y_+)=d\rho(z)\,d\nu_z(y_-)\,d\nu_z(y_+),\qquad
\omega((\Theta F)F)=\int\left|\int F(z,y)\,d\nu_z(y)\right|^2d\rho(z)\ge0.$$

Supply integrability, positivity and normalization of the boundary law. For link-plane
reflections or actions with cross-plane plaquettes, prove the appropriate positive-kernel
or character-expansion identity; pointwise positivity of a Boltzmann weight is insufficient.
Transport vector signs for $A_0$ and reversal/inversion of oriented links explicitly.

Existing building blocks are `LatticeFreeField`, `HalfSpaceSplit`, `WilsonLattice`,
`WilsonLinkLattice`, `WilsonPastClass`, `HaarReference`, `GFFNormalization` and
`WilsonPartition` under `BookProof/ReflectionPositivity/`. Read their actual parameters:
`WilsonLinkLattice.Site L = Fin 3 → Fin L` is a three-coordinate box, not yet a
four-dimensional Euclidean gauge lattice. `HaarReference` is parametric in a compact
group and a measurable matrix representation; instantiate the intended non-abelian group
and prove the required a.e. unitarity/integrability. `WilsonPartition` proves normalized
probability and RP under its reference-probability and holonomy hypotheses. A closed-form
partition function is unnecessary; $0<Z<\infty$ suffices.

**Acceptance:** RP on the actual positive-time observable algebra for the normalized
finite model, including its concrete measure/geometry identification. Then prove each RG
pullback satisfies the algebra, support and state identities above. No full-algebra RP
assumption is allowed as a substitute.

### E2 — construct continuum expectations with the right convergence topology

Define coarse-graining maps and gauge transport before invoking Bałaban-type estimates.
State the bare coupling/counterterm trajectory and the precise norm in which the
small-field/large-field polymer estimate is sought. The existing
`BalabanRG.Convergence.balaban_rg_convergence` is the implication from a summable
increment estimate to a limit; it does not prove that estimate for Yang–Mills RG.

Prefer compatible expectations/Schwinger distributions on a common test algebra, with
tightness and uniform moment bounds where needed. A global amplitude $\Psi_\infty$ in
one reference $L^2(\gamma)$ is optional and needs absolute-continuity and embedding
proofs. Infinite-volume or continuum laws may be singular with respect to that reference.
Even when $\Psi_n\to\Psi$ in $L^2$ and all are normalized, the resulting $L^1$ density
convergence controls bounded observables; polynomial observables need additional moment
or uniform-integrability bounds. An unspecified vector norm limit does not imply all
Schwinger-function limits.

Pass RP through convergence of each reflected product $(\Theta F)G$ on a common
positive-time algebra. Prove limiting Euclidean translation/rotation covariance,
regularity and nontriviality separately; a finite regulator generally preserves only a
discrete subgroup. State which order of UV and thermodynamic limits is justified and
which constants are uniform. Existence and uniqueness of the limit for one Cauchy
sequence is not universality across regulators, boundary conditions or RG trajectories.

**Acceptance:** a normalized nontrivial limiting functional with half-space RP and
documented moment, covariance and continuity estimates. UV stability alone is not an
infrared clustering estimate. Keep the missing analytic estimates as named hypotheses.

### E3 — reconstruct on the positive-time algebra and build forward evolution

Construct the complex sesquilinear form
$\langle F,G\rangle_{OS}=\omega((\Theta F)G)$ on $\mathcal A_+$, its null
**subspace** $\mathcal N$, and the completion of $\mathcal A_+/\mathcal N$.
Do not call $\mathcal N$ an algebra ideal without proving ideal stability. Include the
unit to define $\Omega_{OS}=[1]$ and prove $\|\Omega_{OS}\|=1$.
The existing real bilinear quotient/completion is a reusable prototype; complexification
and the restriction to the half-space carrier remain explicit bridge work.

On positive-time smearings prove forward translation preserves support and the null
space. Derive symmetry, contractivity and strong continuity from the concrete state's
translation/reflection/regularity properties. These are inputs beyond RP in isolation.
Require $P(0)=I$, $P(s+t)=P(s)P(t)$ for $s,t\ge0$ and $P(t)^*=P(t)$.
Construct the dense right-generator domain, prove its range condition and identify the
positive self-adjoint $H=-A$. Use the symmetric contraction-semigroup theorem or a
verified resolvent/multiplication model; Hille–Yosida without symmetry gives a generator,
not automatically a self-adjoint Hamiltonian.

**Newer existing results:** `TransferSemigroupRight` and `SemigroupGenerator` provide
forward evolution, right derivatives, closedness/dissipativity and a resolvent estimate
under their bundled hypotheses. `MultiplierGenerator` and `MultiplierSelfAdjoint`
construct a positive self-adjoint `hamiltonianMulModel`, its resolvent and transfer flow
**given `MulModel`**. That bundle assumes a nonnegative measurable density, an isometry
onto a dense range in $L^2(\nu)$ and the exponential multiplier law. Producing those data
for the concrete half-space theory is still required. Thus “no generator exists anywhere
in the corpus” is stale, while “the physical interacting generator is identified” is unproved.

**2026-11-09:** `HalfSpaceState` / `HalfSpaceHilbert` now cover the half-space half of this
list — the quotient of `𝔄₊` with `Ω_OS = [1]`, `‖Ω_OS‖ = 1`, forward support and null-space
preservation (as hypotheses), and `P(0)=I`, `P(s+t)=P(s)P(t)`, `P(t)*=P(t)` with strong
continuity at `0⁺` on the completion. The concrete state (a measure on the lattice
configurations) and the generator domain/resolvent on `𝔄₊/𝔑₊` are still open, and the
constructed space is real.

**Acceptance:** a half-space state/space and a nontrivial strongly continuous symmetric
forward contraction semigroup, with its generator domain and resolvent identified.
Full Wightman reconstruction additionally needs the selected OS theorem's regularity,
Euclidean covariance, permutation/locality and clustering hypotheses, distributional
fields and analytic continuation. A Hilbert space and a heat semigroup alone do not
establish Lorentz covariance or locality.

### E4 — identify the reconstructed theory with the manuscript's nested fields

For a pure reference state satisfying B1, construct an isometry onto its physical
cyclic space $U:\mathcal H_{OS}\to\mathcal H_{ref}\subseteq\mathcal F_{out}$.
Align the OS cyclic vector with the selected spatial reference prior and intertwine
the smeared observable representations and heat semigroups. In the ground-vector case:

$$U\Omega_{OS}=\Psi_{ref},\qquad
UP(\tau)=e^{-\tau H_{ref}}U\quad(\tau\ge0),$$

$$H_{ref}=(H_{out}-E_{ref}I)|_{\mathcal H_{ref}},\qquad
H_{out}=d\Gamma(h_F).$$

Prove that this cyclic space reduces the dynamics, that `H_out Ψ_ref = E_ref Ψ_ref`
and that `H_ref ≥ 0` there. The reference-energy subtraction describes relative dynamics
on that space; it does not redefine the physical `h_F` by an outer number term. For a
general mixed prior use its GNS cyclic space. Without the required reference-state
properties retain a prior-dependent theory rather than assert a vacuum OS bridge.

`OSReconstruction/FockIntertwining.lean` defines `OsFockBridge` and proves consequences
of an assumed flow intertwiner. It does not construct this $U$. A real-linear bridge
also needs complex-structure compatibility before claiming a complex unitary field
identification. Gauge fixing or agreement of formal Hamiltonian expressions does not
identify the spaces, their domains, vacua or correlations. If the Euclidean construction
is not equivalent to this nested model, retain the two results as separate theories.

Keep inner composition and outer multiplication separate:
$d\Gamma(B^2)\ne d\Gamma(B)^2$ in general; likewise
$d\Gamma(I)=N_{out}$ while its square is $N_{out}^2$.
The inner interactions remain inside $h_F$ when its outer lift is quadratic. A density
for a non-Gaussian interacting measure does not become a free Gaussian field merely
because its Hilbert space has a Fock representation.

**Acceptance:** the concrete unitary/observable/flow diagram, or an explicit statement
that the bridge remains conditional. Do not transfer a gap or clustering rate before it.

### E5 — prove an infrared gap and only then attach certified numerics

Choose the spectral target and vacuum first. For an OS vacuum gap, prove
$\ker H=\mathbb C\Omega_{OS}$ (or state the full ground projection $P_0$) and

$$\|e^{-\tau H}(I-P_0)\|\le e^{-m\tau},\qquad m>0.$$

For the physical-prior bridge of E4, `H` here is the identified reference generator
`H_ref`, and `P₀` is its full ground projection. A gap above the empty outer sector is
a separate statement. A general time-dependent spatial prior need not define this
vacuum reconstruction, but still supplies prior-dependent predictions in the nested model.

Equivalently, after constructing the spectral measure, prove it has no support in
$(0,m)$ off the ground space. Pointwise strong convergence of the heat flow to $P_0$
does not give operator-norm convergence or a gap: positive masses can accumulate at zero.
`MultiplierSelfAdjoint` proves both the conditional norm-decay theorem and no-gap
obstructions in the multiplier model. Its symbol gap is an analytic input, not a result
about the Yang–Mills measure.

To infer a gap from clustering require a uniform estimate on a dense vacuum-complement
class, controlled by Hilbert norms, not decay of one chosen two-point function. With
a self-adjoint generator and a fixed finite prefactor, large-time decay excludes spectral
support below $m$. Do not discard that prefactor in a small-time difference quotient.
`Clustering` and `KallenLehmannModel` supply conditional Laplace-transform machinery;
the interacting infrared estimate remains open. Scalar radial time/space transfer requires
actual limiting $O(4)$ covariance; tensor/loop observables must be transformed with it.
The Mehler coordinate rotation theorem alone cannot supply that hypothesis.

If using softmodes S2 to prove $h_F\ge mI$ on **all** inner states, its outer lift
gives the outer-vacuum bound. An inner excitation gap above $E_0$ instead needs the
correct ground projection and the E4 identification. Shifting $h_F\mapsto h_F+\mu I$
adds $\mu N_{out}$, changes the model and does not manufacture physical inner clustering.
Never subtract two lower spectral bounds; use an independent ground upper bound or
direct coercivity. The occupation-diagonal surrogate still needs its physical form bridge.

For Hashimoto set $A=-H$ (or a declared time-rescaled version), so
$X_\gamma=(\gamma I+H)^{-1}$ has norm at most $1/\gamma$ for $\gamma>0$.
For the paper's Theorem 4.1 retain $\gamma_j=N_{shift}-sj>0$,
$m_{Krylov}<N_{shift}/s$, matrix invertibility, numerical-range and function-admissibility
hypotheses, and the full rational approximation factor:

$$\|\phi_k(A)v-u_{m_{Krylov}}\|\le2C\|v\|e^{-s m_{Krylov}}
\inf_{r\in\mathcal R^{SIRK}_{m_{Krylov}-1}}
\|f_{k,N_{shift}}-r\|_{\infty,\Sigma}.$$

The exponential alone is not an unlimited-depth convergence bound with fixed shift budget.
Carry rational approximation, inexact solve, rounding, basis-tail and continuum errors
separately. A solve defect $r$ yields inverse-action error at most $\|r\|/\gamma$;
a compressed-matrix eigenvector residual still omits $(I-P_\Lambda)Hu$.
Resolvent compression is not the inverse of Hamiltonian compression in general.
Strong resolvent convergence does not turn a finite gap into a continuum gap without
the independent uniform exclusion/form estimate. Keep the mass-gap sector gate §M4.9
in `CURRENT_WORK_ORDER.md` before any continuum interpretation of certificates.

**Temple acceptance:** an operator/domain/sector identification, normalized trial vector,
full residual $\eta$, and independently justified $\beta>\theta$ excluding the rest
of that sector's spectrum. Then $\theta-\eta^2/(\beta-\theta)\le E_0\le\theta$.
The operator-function approximation theorem does not supply that exclusion.

### Execution and validation

| Gate | Existing reusable content | Missing concrete input |
|---|---|---|
| E0 | Gaussian laws, Hermite bases | Euclidean field law and chart |
| E1 | Kernel RP, lattice splits, Haar/partition results | One matched 4D gauge model |
| E2 | Summable increments imply convergence | Actual RG estimates and limits |
| E3 | Half-space state/quotient (`HalfSpaceState`), forward semigroup (`HalfSpaceHilbert`), half-space generator with `H = −A` (`HalfSpaceGenerator`), finite-volume Gibbs state and its measure on the split lattice (`HalfSpaceFreeState`), complexification, complex OS form and `HilbertSpace ℂ` carrier (`HalfSpaceComplex`), quotients, multiplier generators, the bounded exponential `e^{−τH}` with its semigroup/contractivity/continuity laws (`HalfSpaceExponential`), its identification with the abstract `hsEvolCompletion` (`HalfSpaceExpIdentification`), the unbounded Hamiltonian in the multiplier model (`HalfSpaceUnboundedExp`) with dense domain and self-adjointness (`HalfSpaceMultiplierAdjoint`), the concrete lattice shift with the negative result on positive-time preservation (`HalfSpaceLatticeTranslation`), the two-point form of `hflow` (`HalfSpaceFlowMatrixElement`), the one-sided `ℕ`-indexed API (`HalfSpaceDiscreteSemigroup`) with an inhabiting half-preserving step and `HsHinvNat` for the Gibbs state (`HalfSpaceLatticeShiftSemigroup`), and the ultralocal infinite-volume free-field state via Ionescu–Tulcea (`HalfSpaceInfiniteVolumeGaussian`) with its reflection positivity on general positive-time cylinders (`HalfSpaceInfiniteVolumePositivity`), the two-site non-diagonal covariance pushforward matching `λ • (−Δ+m²)⁻¹` (`HalfSpaceCovariancePushforward`), the banded `n`-site chain covariance with its Hilbert–Schmidt norm (`HalfSpaceChainCovariance`), reflection positivity for a coupled covariant state (`HalfSpaceCovariantReflectionPositivity`), the covariance matrix `[[Cov T + 1, Cov T], [Cov T, Cov T + 1]]` of that state with its banded (`chainLaw`) and width-`k` (`bandLaw`) instantiations (`HalfSpaceCovStateCovariance`, `HalfSpaceChainBandCovariance`) | An infinite-volume *interacting* state and the *infinite* Hilbert–Schmidt pushforward by `(−Δ+m²)⁻¹`; the carrier identification `Hhalf Λ ≃ₗᵢ L²(ν)`; `hflow` itself (only its two-point consequence is proved) |
| E4 | `OsFockBridge` consequences, plus constructed (non-conditional) instances: the one-particle sector (`OneParticleBridge`) and a two-state finite-volume Gibbs state (`FiniteVolumeGibbsBridge`) | Physical spatial prior, field and flow bridge for the interacting theory |
| E5 | Conditional clustering and certificate receivers | Uniform infrared exclusion |

Execute **E0 → E1 → E2 → E3 → E4 → E5** as dependency gates; abstract E3 work and E5
error bookkeeping can progress before the continuum estimates. This ordering applies to
the Euclidean route, not to completion of the separate nested Hamiltonian plans. Reuse
the existing half-space interfaces; the new bridge task is B0's observable and spatial-prior
test, then B1 at a finite regulator. A finite-model measure/RP contract remains necessary
for the chosen Euclidean model.
Proposed new modules, not existing proofs, are
`BookProof/OSReconstruction/HalfSpaceState.lean` and
`BookProof/OSReconstruction/HalfSpaceHilbert.lean`.

**2026-11-09: both modules exist and build** (`lake build BookProof`).
`HalfSpaceState` supplies the half-space state (`HalfSpaceState`: `θ`-invariant linear
functional, reflection positive on `PositiveTimeAlgebra` only, `ω 1 = 1`), the OS form
`hsBilin` on `𝔄₊ × 𝔄₊` with bilinearity, symmetry (from `θ`-invariance, not positivity),
quadratic expansion and Cauchy–Schwarz, the null **subspace** `HsRadical` (no ideal claim)
with `mem_hsRadical_of_self_eq_zero` and descent, the quotient `HsSpace`, its inner-product
structure, the completion `Hhalf`, and the vacuum `hsVacuum = [1]` with `hsVacuum_norm`.
`HalfSpaceHilbert` supplies `PreservesPositiveTime`, the restricted evolution `hsEvol`, the
one-sided hypothesis `HsHinv`, `hsRadical_invariant` (forward translation preserves the null
space), the descended `hsQuotMap` with contractivity, `P(0) = I`, `P(s+t) = P(s)P(t)`, the
completion `hsEvolCompletion`, strong continuity at `0⁺` from matrix-element continuity, and
`hsEvolCompletion_isSelfAdjoint` — **`P(τ)* = P(τ)`** — from the dense two-point symmetry
hypothesis `HsSymmetric`.

**2026-11-09, follow-up (three modules, all building):** the generator/state/complexification
work listed as missing above now exists.

* `HalfSpaceGenerator` **ports** `SemigroupGenerator` to the half-space carrier: the difference
  quotient `hsDiffQuot`, the one-sided domain `HsHasGen`/`hsGenDomain`/`hsGenValue`, the
  restricted-evolution estimates `hsEvolCompletionFun_zero`, `dist_hsEvolCompletionFun_le`
  (contraction), `continuousOn_hsEvolCompletionFun`, `intervalIntegrable_hsEvolCompletionFun`,
  `hsEvol_sub_eq_integral` and `tendsto_average_hsEvol` (strong continuity in integral form),
  then closedness (`hsGenerator_isClosed`), dissipativity
  (`hsGenerator_inner_le_zero`), the resolvent bound `hsGenerator_resolvent_bound` and
  injectivity, and finally the identification `hsGenerator_eq_neg` / `hsGenerator_inner_eq_neg`:
  **`H = −A`** on the dense domain, self-adjointness carried by the symmetric-contraction
  hypotheses. The `H = −A` identification is conditional on
  `∀ z, HasDerivWithinAt (fun τ => hsEvolCompletionFun Λ hT hinv τ z) (-(H z)) (Ioi 0) 0`, the
  local form of `P(τ) = e^{−τH}`. (That shape is now realised by a constructed family —
  `hsExpOp_hasDerivWithinAt_zero` below — though the family itself is not identified with
  `hsEvolCompletionFun`.)
* `HalfSpaceFreeState` **instantiates `HalfSpaceState` with a concrete state**: the finite-volume
  Gibbs functional `gibbsFun (V : GibbsVolume)` on the block lattice, with the configuration
  split `Config ≃ (HalfIdx → ℝ) × (HalfIdx → ℝ)` (`cellsPerBlock = 16 = 8 + 8`, no reflection
  slice, so `flipCell` is the half swap), `dependsOn_posTimeCoords_iff` (`𝔄₊` is exactly the
  observables that do not see the negative half), `gibbsFun_one` (`ω 1 = 1`),
  `gibbs_reflectionPositive` from the **finite-volume Feynman–Kac identity as a square**
  `gibbsFun_osForm : ω(θF·F) = (Σ_x ρ(x) F(x,0))²`, and the packaged `gibbsHalfSpaceState`
  with `gibbsVacuum_norm`, and **the state as a genuine measure on `Config`**: `gibbsAtom`,
  `gibbsMeasure` (the finitely supported law `Σ_{x,y} w x · w y · δ_{(x,y)}`), `gibbsMeasure_univ`
  and the `IsProbabilityMeasure` instance, the domination lemmas `gibbsAtom_le_row`/`gibbsRow_le`/
  `gibbsAtom_le`, and `integral_gibbsMeasure : ∫ F d(gibbsMeasure V) = gibbsFun V F` on the
  integrable observables — so the Gibbs functional is the integral state of its measure. The grid
  weights are the samples of the Gaussian density, and `freeFieldMeasure` (the product Gaussian
  `∏ N(0, 1/2)`) is recorded as the block-lattice reference law *without* an identification.
* `HalfSpaceComplex` **complexifies `Hhalf` and restates the OS form as a complex sesquilinear
  form**: carrier `HhalfC Λ = Hhalf Λ × Hhalf Λ` with `ofReal`/`ofImag`, the complex structure
  `cSMul (a+bi)(x+iy) = (ax−by) + i(bx+ay)` and its `Module ℂ` instance; the complex OS form
  `hsComplexForm z w = ⟪z₁,w₁⟫ + ⟪z₂,w₂⟫ + i(⟪z₁,w₂⟫ − ⟪z₂,w₁⟫)`, with the `ℂ`-sesquilinear
  laws (`hsComplexForm_smul_left` in Mathlib's `c̄ ⟪z,w⟫` convention, `hsComplexForm_smul_right`),
  conjugate symmetry `hsComplexForm_conj_symm`, realism of the diagonal
  `hsComplexForm_self_re : (⟪z,z⟫).re = ‖z₁‖² + ‖z₂‖²` with `hsComplexForm_self_nonneg`, and
  definiteness `hsComplexForm_self_eq_zero_iff`; `hsComplexForm_ofReal` records that the real
  OS form is the restriction of the complex one; `hsComplexPreCore`, `hsComplexSeminormed` and
  `instInnerProductSpaceHhalfC` register the complex inner product space; and **the carrier is
  complete**, so `instHilbertSpaceHhalfC : HilbertSpace ℂ (HhalfC Λ)` is attached. The proof is
  for the *core* (ℓ²) norm, not the product max norm: `HhalfC` is a `def`, so no `Prod` instance
  can compete, and `norm_sq_hhalfC : ‖z‖² = ‖z₁‖² + ‖z₂‖²` makes the coordinate bounds
  `norm_fst_le`/`norm_snd_le` and the ℓ¹ reassembly `norm_le_add_coord` available;
  `hhalfC_complete` takes coordinate Cauchy limits from the completeness of `Hhalf` and rebuilds
  the limit with `norm_eq_zero_iff_hhalfC`.

**Landed 2026-11-14, the exponential `e^{−τH}` of E3.** `BookProof/OSReconstruction/HalfSpaceExponential.lean`
constructs the family the generator identification names, for a **bounded**
`H : Hhalf Λ →L[ℝ] Hhalf Λ`, as `hsExpOp Λ H τ = NormedSpace.exp (τ • (-H))`, and proves the
semigroup laws on it rather than assuming them. No `sorry`; axiom footprint of every theorem below
`{propext, Classical.choice, Quot.sound}` only (`Work/HalfSpaceExponentialAudit.lean`).

* **`hsExpOp_zero`, `hsExpOp_add`** — `P(0) = I` and `P(s+t) = P(s)P(t)`, the latter from
  `exp_add_of_commute_of_mem_ball` applied to the two commuting scalar multiples `s • −H`, `t • −H`
  (`commute_smul_neg`); the ball condition is free because `expSeries_radius_eq_top` makes the
  radius `⊤`.
* **`hsExpOp_isSelfAdjoint`** — **`P(τ)* = P(τ)`** for self-adjoint `H`, via `NormedSpace.star_exp`
  and `star (τ • −H) = τ • −H`. Symmetry is therefore derived from `H`, not postulated as it is
  (`HsSymmetric`) for the abstract `hsEvolCompletion`.
* **`hasDerivAt_hsExpOp`, `hasDerivAt_hsExpOp_apply`, `hsExpOp_hasDerivWithinAt_zero`** — the
  operator derivative `P'(τ) = P(τ)·(−H)`, the orbit derivative `d/dτ P(τ)z = −H(P(τ)z)`, and hence
  `d/dτ P(τ)z = −H z` at `0` **from the right, with no condition on `z`**. The last statement is
  literally the `hflow` hypothesis of `hsGenerator_eq_neg`, so that hypothesis is non-vacuous: it is
  discharged by `fun _ => hsExpOp_hasDerivWithinAt_zero …` once the two families are identified.
* **`norm_hsExpOp_antitone`, `norm_hsExpOp_le`** — **contractivity** for `τ ≥ 0` under the quadratic
  form condition `∀ z, 0 ≤ ⟪H z, z⟫` (for self-adjoint `H` this *is* `H ≥ 0`): the derivative of
  `‖P(τ)z‖²` is `−2⟪H(P(τ)z), P(τ)z⟫ ≤ 0`, so `‖P(·)z‖` is antitone.
* **`continuous_hsExpOp`, `tendsto_hsExpOp_zero`** — **strong continuity at `0⁺`**, `P(τ)z → z`.

Boundary: `H` is bounded; the exponential of the unbounded physical Hamiltonian is not constructed
(that is the multiplier/spectral-theorem job `MultiplierSelfAdjoint` does inside its `MulModel`, and
E3's remaining infinite-volume work). What was established at that point is that the exponential
exists, is a symmetric strongly continuous contraction semigroup, and has generator `−H` — the input
`hsGenerator_eq_neg` was missing. The identification with `hsEvolCompletion` and the unbounded case
were landed the same day; see the next two paragraphs.

**Landed 2026-11-14, the identification of the semigroup with the exponential.**
`BookProof/OSReconstruction/HalfSpaceExpIdentification.lean`. Under the very hypothesis
`hsGenerator_eq_neg` assumes (`hflow`), the abstract semigroup **is** the exponential: no separate
uniqueness theorem for `ẋ = −H x` has to be built, Grönwall supplies it. No `sorry`; axiom footprint
`{propext, Classical.choice, Quot.sound}` only (`Work/HalfSpaceExpIdentificationAudit.lean`).

* `hsEvolCompletionFun_comp_neg` — the semigroup commutes with `H` (`A P(τ) = P(τ)A` for `A = −H` on
  all of `Hhalf`), by pushing the difference quotient through the continuous `P(τ)`.
* `hasDerivWithinAt_hsEvol_flow` — hence the orbit's right derivative at every `τ ≥ 0` is `−H(P(τ)z)`,
  and `Ici`/`Ioi` are interchanged through `hasDerivWithinAt_iff_tendsto_slope` (they cut out the
  same punctured neighbourhood).
* `hsEvolCompletionFun_eq_hsExpOp` — `P(τ)z = e^{−τH}z` for `τ ≥ 0`: both orbits solve `v' = −H v`
  from `0`, so `norm_le_gronwallBound_of_norm_deriv_right_le` with `δ = ε = 0` gives `‖v‖ ≤ 0`.
* `hsGenerator_eq_neg_exp` — `hsGenerator_eq_neg` plus the identification in one statement: every
  `z` is in the domain, `A z = −H z`, **and** the semigroup at `z` is the exponential.
* `hsExpOp_iff_flow` — `hflow` holds **iff** `P` is the exponential. The hypothesis is therefore not
  independent information about the flow: it pins it down completely.

Boundary: `hflow` is still an assumption (nothing derives the flow from the lattice translation), and
`H` is still bounded.

**Landed 2026-11-14, the unbounded Hamiltonian in the multiplier model.**
`BookProof/OSReconstruction/HalfSpaceUnboundedExp.lean`, on top of `L2Multiplier`. `NormedSpace.exp`
is never applied to an unbounded operator: the exponential of the multiplication operator `M_f` *is*
the multiplier `e^{−τ f}`, and an isometric equivalence `e : Hhalf Λ ≃ₗᵢ[ℝ] L²(ν)` transports it back
to the half-space carrier. No `sorry`; axiom footprint `{propext, Classical.choice, Quot.sound}` only
(`Work/HalfSpaceUnboundedExpAudit.lean`).

* `HsMulModel` — the datum: `ν`, a measurable `f ≥ 0` a.e., and `e`. The family
  `HsMulModel.flow τ = e⁻¹ ∘ (multiplication by e^{−τf}) ∘ e` is **constructed**, not assumed.
* `flow_zero`, `flow_comp`, `flow_contractive`, `flow_tendsto` — `P(0)=I`, `P(s+t)=P(s)P(t)`,
  contraction, strong continuity at `0⁺` (the last on the natural domain, which is all the corpus's
  `tendsto_expFlow_zero` requires).
* `HsMulModel.domain` — the natural domain `{z | f · e z ∈ L²(ν)}`, a submodule; `opValue` is `−M_f z`
  and `e_opValue` records `e (opValue z) = −f · e z`.
* `hasDerivWithinAt_flow` — **the unbounded generator statement**: `d/dτ P(τ)z = −M_f z` at `0⁺` for
  every `z` in that domain, the unbounded analogue of `hsExpOp_hasDerivWithinAt_zero`.
* `mem_domain_of_bounded` — when `f` is essentially bounded the domain is everything, so the bounded
  exponential of `HalfSpaceExponential` is the special case.

Boundary: `HsMulModel` assumes the carrier *is* `L²(ν)` (an isometric equivalence), which is
stronger than the dense-range `MulModel.U`; producing that equivalence for the concrete half-space
theory remains open. Density of the domain and self-adjointness of `M_f`, which were open here, are
closed by the next paragraph.

**Landed 2026-11-14, density and self-adjointness of the unbounded Hamiltonian.**
`BookProof/OSReconstruction/HalfSpaceMultiplierAdjoint.lean`. For **every** measurable real `f` — no
boundedness, no positivity, no `HinvRight`, no multiplier law — the domain is dense and the operator
is self-adjoint. No `sorry`; axiom footprint `{propext, Classical.choice, Quot.sound}` only
(`Work/HalfSpaceMultiplierAdjointAudit.lean`).

* `dense_domain` — the truncations `1_{|f| ≤ n} · u` lie in the domain and converge to `u` in `L²`:
  dominated convergence on `(u_n − u)²` (pointwise convergence is *everywhere*, because a real-valued
  `f` is finite at each point), then `‖v‖² = ∫ v²` (`norm_sq_eq_integral`) turns it into norm
  convergence; the isometric equivalence carries the dense set back to `Hhalf Λ`.
* `isFormalAdjoint_hamiltonian` — symmetry, from reality of `f`: `∫ (f u) v = ∫ u (f v)`.
* `le_adjoint_hamiltonian` — the non-trivial inclusion `H† ≤ H`, by the comparison multiplier
`φ = (1 + |f|)⁻¹`. Since `f φ` is bounded by one, `g = e⁻¹ (φ · u) ∈ dom H` for every `u ∈ L²`, so
the adjoint relation gives `∫ u · (φ(e w) + φ f (e v)) = 0` for all `u`; testing on the bracket
itself forces it to vanish, and `φ > 0` a.e. gives `f · e v = −(e w)` a.e. Hence `v ∈ dom H` and
`H v = w`.
* `hamiltonian_isSelfAdjoint` — `IsSelfAdjoint H`, combining the two inclusions with
`IsFormalAdjoint.le_adjoint`.

So the multiplier Hamiltonian is a genuine self-adjoint operator, not a formally symmetric one; what
`HsMulModel` still assumes is only the identification of the carrier with `L²(ν)`.

Two further E3 results settle what `hflow` can and cannot rest on.
`BookProof/OSReconstruction/HalfSpaceLatticeTranslation.lean` builds the translation the lattice
actually supplies — the cyclic cell rotation, lifted to an automorphism `obsShift k` (`k : ℤ`) of
the observable algebra — and proves `PreservesPositiveTime` is **false** for it: the last
positive-time cell rotates onto the first negative-time cell, so
`not_preservesPositiveTime_of_shift` rules out any `TimeTranslation` whose time-one map is the
shift. The hypothesis quantifies over all real `τ`, while the lattice gives a `ℤ`-action, so this
is an API mismatch rather than a missing proof.
`BookProof/OSReconstruction/HalfSpaceFlowMatrixElement.lean` proves the weaker form that does
follow: `hflow` implies the two-point derivative `d/dτ ⟪y, P τ z⟫ = ⟪y, −H z⟫` at `0⁺`
(`hasDerivWithinAt_inner_hsEvol`), in derivative and slope form. The converse fails in general
(weak convergence plus a norm bound is not strong convergence), so matrix elements cannot replace
`hflow`.

Three further E3 modules act on that API decision and on the infinite-volume question.
`BookProof/OSReconstruction/HalfSpaceDiscreteSemigroup.lean` weakens the evolution API from the
`ℝ`-indexed `TimeTranslation` to an `ℕ`-indexed semigroup `DiscreteTimeTranslation`
(`map_zero`, `map_add`, `discreteTimeTranslation_semigroup`), with `PreservesPositiveTimeNat`,
`hsEvolNat` and the contractivity hypothesis `HsHinvNat`; the old API embeds in it by
restriction (`ofTimeTranslation`, `hsEvolNat_ofTimeTranslation`, `hsHinvNat_of_hsHinv`), so nothing
is lost. `BookProof/OSReconstruction/HalfSpaceLatticeShiftSemigroup.lean` **inhabits the weakened
API**: `cellHalfRotate` rotates each time half internally (so
`preservesPositiveTimeNat_halfRotateTranslation` holds — exactly what the cyclic shift cannot
deliver), the step commutes with the reflection (`siteHalfRotate_reflectCoord`,
`thetaObs_obsHalfRotate`), and the finite-volume Gibbs state is invariant under it, so
`hsHinvNat_gibbsHalfSpaceState` proves `HsHinvNat` as an **equality** `⟨T n F, T n F⟩ = ⟨F, F⟩`
for any grid closed under the rotation (`IsHalfRotateInvariant`, a hypothesis on `V.support`).
`BookProof/OSReconstruction/HalfSpaceInfiniteVolumeGaussian.lean` builds the infinite-volume
free-field reference state `freeFieldInfinite` on `ℕ → Config`: the Ionescu–Tulcea product of the
block laws, shown to be `Measure.infinitePiNat` itself (`freeFieldInfinite_eq_infinitePiNat`), with
its cylinder marginals (`freeFieldInfinite_restrict`, `freeFieldInfinite_pi`) and the one-block
pushforward `map_blockProj_freeFieldInfinite : (freeFieldInfinite).map (blockProj k) =
freeFieldMeasure`. With independent blocks the covariance is the identity, so this is the
ultralocal free field, not `(−Δ+m²)⁻¹` and not the interacting Gibbs measure.

Two more E3 modules close the ambient statement and the covariance question as far as the
available measure theory allows. `BookProof/OSReconstruction/HalfSpaceInfiniteVolumePositivity.lean`
proves **reflection positivity of the infinite-volume free-field state**: with the state written in
half coordinates (`splitFreeField`), the reflection swapping the halves of every block
(`chainReflect`, an involution), and a positive-time cylinder observable — a finite product over
time slices of functions of the positive half — `0 ≤ ∫ θF · F` (`posCylinder_reflectionPositive`),
by `integral_restrict_infinitePi` plus Fubini over the finite product of blocks. The hypothesis
`IsHalfRotateInvariant` of `hsHinvNat_gibbsHalfSpaceState` is also discharged: the constant grid
`constGrid m` is rotation invariant (`isHalfRotateInvariant_constGrid`), so
`hsHinvNat_constGrid` and `constGrid_transfer_contractive` hold with no hypothesis left.
`BookProof/OSReconstruction/HalfSpaceCovariancePushforward.lean` builds a **non-diagonal covariance
pushforward** on the two-site truncation: the Cholesky map `p ↦ (p.1, ρ p.1 + s p.2)` pushes the
product of two unit Gaussians to a state with covariance `ρ` off the diagonal and `1` on it
(`corrLaw_cov`, `corrLaw_var`), covariance matrix of finite Hilbert–Schmidt norm `2 + 2ρ²`
(`covMatrix_hsNormSq`), and for `ρ = 1/(1+m²)` exactly `λ • (−Δ+m²)⁻¹` entrywise
(`covMatrix_eq_lapInv`).

Three further E3 modules extend that. `BookProof/OSReconstruction/HalfSpaceChainCovariance.lean`
carries the non-diagonal covariance from two sites to an `n`-site **chain**: for a permutation `σ` of
the sites, the additive-neighbour pushforward `Y i = X i + ρ X (σ i)` of white noise has covariance
`δ_{ij} + ρ(δ_{σ i,j} + δ_{i,σ j}) + ρ²δ_{ij}` (`chainLaw_cov`), which **vanishes off the band**
`{i, σ i, σ⁻¹ i}` (`chainCov_eq_zero`; the diagonal is `1 + ρ²`) and whose squared Hilbert–Schmidt
norm is `card ι · ((1+ρ²)² + 2ρ²)` (`chainCov_hsNormSq`), instantiated on the `(n+1)`-site cycle as
`cycleChain_cov_hsNormSq`. The banded matrix is the nearest-neighbour *truncation* of
`(−Δ+m²)⁻¹` (the inverse of a chain Laplacian is dense), so only the two-site case is an exact
multiple of `(−Δ+m²)⁻¹`; and the chain is finite, so no infinite covariance operator is involved.
The positivity module was also widened from slice products to the **whole positive-time algebra**:
`map_pi_prod_pi` proves that a finite product of pair laws separates into the product of the two
half-marginals (from `Measure.pi_eq_generateFrom` on measurable rectangles), and hence for an
*arbitrary* measurable `G` of the positive halves the OS form is `(∫ G)² ≥ 0`
(`posCyl_reflectionPositive`). Finally `BookProof/OSReconstruction/HalfSpaceCovariantReflectionPositivity.lean`
proves reflection positivity for a state that is **not a product of its halves**: the two halves are
white noise shifted by a common random vector `T` (`covState`), so they are coupled, and for a
bounded measurable observable of one half `0 ≤ ∫ θF · F` (`covState_reflectionPositive`), because
conditioning on `T` makes the halves independent and the OS form becomes the `ν`-average of
`(∫ F (t + x) ∂γ)²`.

That state's covariance matrix was described there only informally; it is now **proved**
(`BookProof/OSReconstruction/HalfSpaceCovStateCovariance.lean`).  For any shift law `ν` with finite
second moments the blocks of `covState ν` are `Cov T + 1` on the diagonal
(`covState_cov_fst_fst`, `covState_cov_snd_snd`) and `Cov T` off it (`covState_cov_fst_snd`), i.e.
`[[Cov T + 1, Cov T], [Cov T, Cov T + 1]]`, the `+1` being the white noise of the halves — the proof
is the observation that a covariance only reads the marginal it uses
(`covariance_fst_fst_prod`, `covariance_snd_snd_prod`).  Instantiating at the chain law makes the
coupling a banded equality rather than a posit: the cross-covariance of the two halves of
`covState (chainLaw σ ρ)` is `chainCov σ ρ` and vanishes off `{i, σ i, σ⁻¹ i}`
(`covState_chainLaw_cov_fst_snd_eq_zero`).  The band width is also no longer restricted to one:
`BookProof/OSReconstruction/HalfSpaceChainBandCovariance.lean` pushes white noise forward by
`1 + ρ ∑_{a=1}^{k} P_σ^a`, whose covariance
`δ_{ij} + ρ ∑_a (δ_{σ^a i,j} + δ_{i,σ^a j}) + ρ² ∑_{a,b} δ_{σ^a i,σ^b j}` (`bandLaw_cov`) is
supported exactly on `{σ^d i : |d| ≤ k}` (`bandCov_eq_zero`), has diagonal `1 + ρ²k` on a site with
no short cycle (`bandCov_diag`), and returns `chainCov` at `k = 1` (`bandCov_one`); at width `k` the
coupled state's off-diagonal block vanishes off that band
(`covState_bandLaw_cov_fst_snd_eq_zero`).  The width-`k` coefficients and the Hilbert–Schmidt
norm are proved in `HalfSpaceChainBandHSNorm` (`bandCov_comm`, `bandCov_forward`,
`bandCov_backward`, `bandCov_row_sum`, `band_sum_closed`, `bandCov_hsNormSq`, and
`bandCov_hsNormSq_one` matching `chainCov_hsNormSq`).  The bi-infinite width-`k` kernel is
recorded in `BookProof/OSReconstruction/HalfSpaceInfiniteBandedCovariance.lean` (`bandedCovZ` with
`bandedCovZ_self`, `bandedCovZ_forward`, `bandedCovZ_back`, `bandedCovZ_comm`,
`bandedCovZ_banded`), whose squared `ℓ²` row norm summed over all of `ℤ`
(`bandedCovZ_row_tsum`) is the same per-site factor as `bandCov_hsNormSq`
(`bandedCovZ_row_tsum_closed`; `bandedCovZ_row_tsum_one` and `bandedCovZ_row_tsum_zero` at widths
`1` and `0`) and agrees with the finite row sum `bandCov_row_sum`
(`bandedCovZ_row_tsum_eq_bandCov_row_sum`); it is also positive definite, being the
autocorrelation of the one-sided weight `1, ρ, …, ρ` (`bandedCovZ_eq_weight_sum`) with quadratic
form an explicit sum of squares (`bandedCovZ_quadForm_eq_sum_sq`, `bandedCovZ_posSemidef`) that
vanishes only on the zero test function (`bandedCovZ_posDef`), so positivity of the Toeplitz symbol
is no longer the missing ingredient — only the extension theorem is.  The kernel is Toeplitz
(`bandedCovZ_translate`) but **not** reflection positive on a half-line for `θ i = -i`
(`bandedCovZ_not_reflectionPositive`): RP is a property of the doubled `covState`, where the
white-noise block cancels the cross block — and that doubled form is nonnegative for this kernel
too, for any finitely supported test-function pair (`doubledOSForm_eq_folded`,
`bandedCovZ_doubled_reflectionPositive`).  The finite-volume cycle has the same statement
(`HalfSpaceChainBandReflectionPositivity`: `bandCov_posSemidef` via the variance of `bandLaw`, and
`bandCov_doubled_reflectionPositive` for any reflection preserving `bandCov`).  A banded Toeplitz matrix is still not
Hilbert–Schmidt on `ℓ²(ℤ)`.  What remains unbuilt is the Gaussian *measure* on `ℤ → ℝ` with that
kernel and any Hilbert–Schmidt square root of it.

The chain is collected, link by link with its remaining hypotheses, in
[E3_RECONSTRUCTION_CHAIN.md](E3_RECONSTRUCTION_CHAIN.md); its §4.2 surveys what an infinite-volume
state would require and inventories the Mathlib projective-limit/Ionescu–Tulcea machinery that is
already available.

Still missing at E3: an infinite-volume *interacting* or continuum state — the ultralocal free-field
reference state now exists, but `gibbsMeasure` is supported on the declared finite grid, is not a
marginal of `freeFieldInfinite`, and is not identified with `freeFieldMeasure`; the Hilbert–Schmidt
pushforward by the *infinite* non-diagonal covariance `(−Δ+m²)⁻¹`, which is what would couple the
blocks — only a banded `n`-site truncation and a coupled (covariant) state with proved positivity
exist; the carrier identification
`Hhalf Λ ≃ₗᵢ L²(ν)` that `HsMulModel` takes as datum; `hflow` itself (the lattice shift cannot
witness `PreservesPositiveTime`, and only the two-point consequence is proved); and surjectivity of
`λ − A` (Lumer–Phillips' range condition). Separability of the
complexified carrier, support preservation, contractivity and two-point symmetry remain named
hypotheses, as `HinvRight` and `∀ τ, IsSelfAdjoint (P τ)` already are in the corpus.

Use the local `lean-toolchain` (currently v4.28.0). A proof port from another toolchain
must compile here before it is counted as implemented; verify sibling paths rather than
relying on the historical `../timepiee331/` spelling. MM0 export is a separate deliverable
requiring supported statement and proof translation; emitting theorems as new axioms is
not proof conversion.

For a later implementation, build affected modules, audit final theorem binders and
axioms, and distinguish abstract tests from instantiations of the interacting model.
For this documentation-only revision, check relative links, whitespace and doc-index
freshness. No numerical certificate, Lean compilation or book-rendering result is claimed.

## Historical architecture and status (2026-10-29 to 2026-11-05)

The revised work order above controls the interpretation of all completion claims below.
In particular the full-algebra OS receiver, the Wick degree-threshold claim, the old
generator absence claims and the proposed softmodes separation are superseded by the
specific corrections and dependencies above.

The original proposal was a modular research plan for formalizing **Bałaban’s constructive
Euclidean approach** using the **nested Fock-space framework**, constructing a Euclidean
statistical theory before deriving its Hamiltonian by reflection-positive reconstruction.

Note that you can produce the proofs in any version  of Lean4 it is more convenient to you , you can also use the the 4.33.1 version of these proofs in ../timepiee331/ , since the end goal is to convert everything to MM0.

---

### Conceptual Architecture

```
                    4D Euclidean Spacetime (No Hamiltonian)
            ┌────────────────────────────────────────────────────────┐
            │  Configuration space: A ∈ S'(ℝ⁴, 𝔰𝔲(N))                │
            │  Prior: 4D Rotation-Invariant Mehler / Gaussian       │
            │  Nested Fock-Space: ℱ_E = ⨂_{scale k} ℱ_k              │
            └───────────────────────────┬────────────────────────────┘
                                        │
                         Bałaban Multiscale RG Operators
                                        │
            ┌───────────────────────────▼────────────────────────────┐
            │  Block-averaging: Q_k : ℱ_k → ℱ_{k+1}                  │
            │  State sequence: Ψ_N = ⨂_{k=0}^N Q_k Ψ_0              │
            │  Convergence in ℱ_E: Ψ_∞ = lim_{N→∞} Ψ_N (Cauchy)       │
            └───────────────────────────┬────────────────────────────┘
                                        │
                          Reflection Positivity Check
                                        │
            ┌───────────────────────────▼────────────────────────────┐
            │  Time-reflection: θ(x₀, x) = (-x₀, x)                  │
            │  Half-space algebra 𝒜₊ (x₀ > 0)                        │
            │  Theorem: ⟨Ψ_∞, π(θ(F)* F) Ψ_∞⟩ ≥ 0                    │
            └───────────────────────────┬────────────────────────────┘
                                        │
                       Osterwalder–Schrader Reconstruction
                                        │
            ┌───────────────────────────▼────────────────────────────┐
            │  Physical Hilbert Space: ℋ_Mink = 𝒜₊ / 𝒩               │
            │  Emergent Hamiltonian: e^{-τ H} [F] = [T_τ F]          │
            │  Relativistic Wightman Theory on ℝ^{1,3}               │
            └────────────────────────────────────────────────────────┘
```

---

### Phase 1: 4D Euclidean Nested Fock Space & $O(4)$ Invariant Measure
**Goal:** Define the 4D Euclidean field substrate without breaking space and time into a $3+1$ split, using the Mehler measure on an infinite-dimensional sphere.

#### 1.1. 4D Euclidean Configuration Core
* In Hamiltonian field theory, one works with $(A_i, \pi_i)$ on $\mathbb{R}^3$ [1.1]. In the 4D Euclidean theory, the field coordinate is a 4-vector $A_\mu(x) = (A_0, A_1, A_2, A_3)(x)$ on $\mathbb{R}^4$ taking values in $\mathfrak{su}(N)$.
* Construct the configuration space using the 4D product Hermite basis on $L^2(\mathbb{R}^4 \otimes \mathfrak{su}(N))$:
  $$\phi_{\alpha, \mu, a}(x) = H_{\alpha_0}(x_0) H_{\alpha_1}(x_1) H_{\alpha_2}(x_2) H_{\alpha_3}(x_3) T_a$$
* **Lean 4 Target File:** `BookProof/EuclideanFock4D/CoreBasis.lean`
  ```lean
  def EuclideanHermiteBasis4D (N : ℕ) : OrthonormalBasis (ℕ⁴ × Fin 4 × Fin (N^2 - 1)) ℝ (L2 (ℝ⁴ × Fin 4 × Fin (N^2 - 1)))
  ```

#### 1.2. The 4D Mehler Measure and $O(4)$ Invariance
* Generalize `PhysHSGaussian` [1.1] to dimension 4: Define the free Euclidean Gaussian measure $d\gamma_0(A)$ on the sphere $S^\infty$.
* Prove that $d\gamma_0$ is invariant under the full 4D Euclidean rotation/reflection group $O(4)$:
  ```lean
  theorem mehler4D_O4_invariant (R : EuclideanIsometry 4) :
    Measure.map (liftIsometry R) (mehlerMeasure4D) = mehlerMeasure4D
  ```

---

### Phase 2: Bałaban Multiscale RG as Nested Fock Operators
**Goal:** Translate Bałaban’s functional block-spin transformations into bounded linear operators acting between sectors of a nested Fock space.

#### 2.1. Scale Decomposition of the Nested Fock Space
* Instead of treating the multiscale expansion as an infinite sequence of unregularized path integrals, define the total Euclidean space as a **nested, graded Fock space over scales**:
  $$\mathcal{F}_{\text{total}} = \bigoplus_{k=0}^\infty \mathcal{F}_k, \quad \text{where } \mathcal{F}_k \cong \Gamma^s(L^2(\text{Block}_k \times \mathfrak{su}(N)))$$
* Scale $k$ corresponds to effective lattice cells of volume $L^{4k} a^4$.
* **Lean 4 Target File:** `BookProof/BalabanRG/MultiscaleSpace.lean`

#### 2.2. The Block-Averaging Operator
* Bałaban’s block transformation $Q$ averages gauge fields over a 4D hypercube $B_k(y)$ of size $L$:
  $$(Q A)_\mu(y) = \frac{1}{L^4} \int_{B_k(y)} A_\mu(x) \, dx + \text{gauge-connection corrections}$$
* In the wave-function parametrization, this averaging is an **isometric conditional expectation operator**:
  $$\mathbb{Q}_k : \mathcal{F}_k \to \mathcal{F}_{k+1}$$
* Prove that $\mathbb{Q}_k$ is bounded and preserves the Born probability normalization:
  ```lean
  def blockAveragingOp (k : ℕ) : ℱ k →L[ℝ] ℱ (k + 1)
  theorem blockAveragingOp_norm_le (k : ℕ) : ‖blockAveragingOp k‖ ≤ 1
  ```

#### 2.3. The State Sequence and Continuum Convergence
* The regularized state at cutoff $N$ (lattice spacing $a = L^{-N}$) is the product wave-function:
  $$\Psi_N = \left( \prod_{k=0}^{N-1} \mathbb{Q}_k \right) \Psi_{\text{bare}}$$
* Formalize Bałaban’s small-field/large-field polymer contraction as an operator Cauchy estimate:
  $$\|\Psi_{N+1} - \Psi_N\|_{\mathcal{F}_{\text{total}}} \le C \cdot L^{-\epsilon N}$$
* By completeness of the Hilbert space (`completeSpace_iff_summable_norm`) [1.1], deduce that $\Psi_N$ converges to a **unique continuum state vector $\Psi_\infty \in \mathcal{F}_{\text{total}}$**:
  ```lean
  theorem balaban_state_cauchy : CauchySeq (fun N => psiSeq N)
  theorem balaban_continuum_state_exists : ∃ (Ψ_∞ : ℱ_total), Tendsto psiSeq atTop (𝓝 Ψ_∞)
  ```

---

### Phase 3: Reflection Positivity (Osterwalder–Schrader Positivity)
**Goal:** Prove that the 4D static measure $d\mu_\infty(A) = |\Psi_\infty(A)|^2$ satisfies reflection positivity across the $x_0 = 0$ hyperplane.

#### 3.1. Euclidean Time Reflection
* Define the reflection operator $\theta$ on $\mathbb{R}^4$:
  $$\theta(x_0, x_1, x_2, x_3) = (-x_0, x_1, x_2, x_3)$$
* On the gauge connection, $\theta$ acts with the proper parity sign on the temporal component:
  $$(\theta A)_0(x) = -A_0(\theta x), \quad (\theta A)_j(x) = A_j(\theta x) \quad (j=1,2,3)$$
* Lift $\theta$ to a unitary involution $\Theta$ on $\mathcal{F}_{\text{total}}$:
  ```lean
  def timeReflection : ℱ_total →L[ℝ] ℱ_total
  theorem timeReflection_involution : timeReflection ∘L timeReflection = ContinuousLinearMap.id ℝ ℱ_total
  ```

#### 3.2. The Half-Space Observable Algebra $\mathcal{A}_+$
* Define the subalgebra $\mathcal{A}_+$ of cylindrical observables supported strictly on the positive Euclidean time half-space:
  $$\operatorname{supp}(F) \subset \{x \in \mathbb{R}^4 : x_0 > 0\}$$
* **Lean 4 Target File:** `BookProof/ReflectionPositivity/HalfSpaceAlgebra.lean`
  ```lean
  def PositiveTimeAlgebra : Subalgebra ℝ (CylindricalObservables ℱ_total)
  ```

#### 3.3. Proof of Reflection Positivity
* For the bare Wilson lattice action, reflection positivity across site/link boundaries is an established algebraic identity:
  $$\langle \theta(F) F \rangle_a \ge 0 \quad \forall F \in \mathcal{A}_{+, a}$$
* Prove that Bałaban's block-spin averaging $\mathbb{Q}_k$ commutes with time reflection:
  $$\Theta \mathbb{Q}_k = \mathbb{Q}_k \Theta$$
* Conclude that reflection positivity is preserved at every RG step $k$, and passes to the continuum limit:
  ```lean
  theorem reflection_positivity_continuum (F : PositiveTimeAlgebra) :
    0 ≤ innerProduct ℱ_total (timeReflection (observableOp F Ψ_∞)) (observableOp F Ψ_∞)
  ```

---

### Phase 4: Wick Rotation and Osterwalder–Schrader Reconstruction
**Goal:** Reconstruct the physical Minkowski Hilbert space $\mathcal{H}_{\text{Mink}}$, the vacuum state $\Omega$, and the physical Hamiltonian $H_{\text{phys}}$ directly from the reflective Euclidean state $\Psi_\infty$.

#### 4.1. Construction of the Physical Minkowski Hilbert Space
* Define the positive semi-definite form on $\mathcal{A}_+$:
  $$\langle F_1, F_2 \rangle_{\text{phys}} := \langle \Psi_\infty, \pi(\theta(F_1)^* F_2) \Psi_\infty \rangle$$
* Define the null space:
  $$\mathcal{N} = \{ F \in \mathcal{A}_+ : \langle F, F \rangle_{\text{phys}} = 0 \}$$
* Define the physical Minkowski space as the metric completion of the quotient:
  $$\mathcal{H}_{\text{Mink}} := \overline{\mathcal{A}_+ / \mathcal{N}}$$
* **Lean 4 Target File:** `BookProof/OSReconstruction/PhysicalHilbertSpace.lean`
  ```lean
  def PhysicalNullSpace : Submodule ℝ PositiveTimeAlgebra
  def PhysicalPreHilbert := PositiveTimeAlgebra ⧸ PhysicalNullSpace
  def MinkowskiHilbertSpace := UniformSpace.Completion PhysicalPreHilbert
  ```

#### 4.2. Emergence of the Physical Hamiltonian $H_{\text{phys}}$
* Notice that **no Hamiltonian was postulated in 4D Euclidean space**. The physical Hamiltonian emerges through the Euclidean time translation semigroup:
  $$T_\tau(x_0, \mathbf{x}) = (x_0 + \tau, \mathbf{x}) \quad (\tau \ge 0)$$
* For any $F \in \mathcal{A}_+$ and $\tau \ge 0$, $T_\tau F \in \mathcal{A}_+$.
* By reflection positivity and the Cauchy–Schwarz inequality, $T_\tau$ induces a symmetric, contraction semigroup on $\mathcal{H}_{\text{Mink}}$:
  $$P(\tau)[F] = [T_\tau F], \quad \|P(\tau)\| \le 1$$
* Using the Hille–Yosida theorem (or Stone's theorem for symmetric semigroups, already formalizable from `BookProof.ChapterStoneResolvent` [1.1]):
  $$P(\tau) = e^{-\tau H_{\text{phys}}}$$
* Deduce that the infinitesimal generator $H_{\text{phys}}$ is **automatically self-adjoint and positive**:
  ```lean
  theorem emergent_hamiltonian_selfAdjoint : IsSelfAdjoint H_phys
  theorem emergent_hamiltonian_nonnegative (ψ : MinkowskiHilbertSpace) :
    0 ≤ innerProduct MinkowskiHilbertSpace ψ (H_phys ψ)
  ```

---

### Phase 5: Connecting the Mass Gap
With the 4D Euclidean theory reconstructed into Minkowski spacetime, the mass gap is the spectral gap of the emergent operator $H_{\text{phys}}$:

1. **Spatial vs. Temporal Clustering:**
   Because the Euclidean theory has full $O(4)$ invariance (from Phase 1), exponential decay of Schwinger functions in the Euclidean time direction $\tau$:
   $$\langle \mathcal{O}(\tau, \mathbf{0}) \mathcal{O}(0, \mathbf{0}) \rangle - \langle \mathcal{O} \rangle^2 \le C e^{-m \tau}$$
   is strictly equivalent to exponential spatial decay at distance $r = |\mathbf{x}|$.
2. **Transfer to SIRK / Temple:**
   The emergent operator $H_{\text{phys}}$ on the reconstructed space $\mathcal{H}_{\text{Mink}}$ now serves as the input to the existing `BookProof.SirkCertifiedGap` pipeline [1.1], allowing certified interval calculation of the lowest mass $m > 0$.

---

### Lean 4 File Hierarchy for the Project

| Module Path | Primary Theorem / Definition | Proof Mechanism |
| :--- | :--- | :--- |
| `BookProof/EuclideanFock4D/CoreBasis.lean` | `EuclideanHermiteBasis4D` | 4D product Hermite functions [1.1] |
| `BookProof/EuclideanFock4D/MehlerMeasure.lean` | `mehler4D_O4_invariant` | Projective limit of Gaussians on $S^\infty$ [1.1] |
| `BookProof/BalabanRG/BlockOperator.lean` | `blockAveragingOp` | Gauge-covariant kernel on blocks |
| `BookProof/BalabanRG/Convergence.lean` | `balaban_continuum_state_exists` | Cauchy sequence in $\mathcal{F}_{\text{total}}$ via polymer bound |
| `BookProof/ReflectionPositivity/Involution.lean` | `timeReflection` | Parity lift: $A_0 \mapsto -A_0, A_j \mapsto A_j$ |
| `BookProof/ReflectionPositivity/Proof.lean` | `reflection_positivity_continuum` | $\mathbb{Q}_k \Theta = \Theta \mathbb{Q}_k$ + lattice OS identity |
| `BookProof/OSReconstruction/PhysicalSpace.lean` | `MinkowskiHilbertSpace` | Quotient by null ideal + metric completion [1.1] |
| `BookProof/OSReconstruction/Hamiltonian.lean` | `emergent_hamiltonian_selfAdjoint` | Hille–Yosida / Stone generator of time shifts [1.1] |

### Why This Research Plan Works
**Superseded rationale:** the claims in this historical subsection are objectives, not
established compatibility or existence theorems. E0–E5 state their missing inputs.

* **Eliminates the Gauge-Fixing Conflict:** Working in 4D Euclidean space avoids the temporal gauge $A_0 = 0$ (which ruins 4D Euclidean covariance) while avoiding non-local Coulomb gauges [1.1].
* **No Premature Hamiltonian:** The physical Hamiltonian $H_{\text{phys}}$ is not constructed by hand with operator ordering problems; it **emerges dynamically** from the Euclidean translation semigroup via reflection positivity.
* **Direct Compatibility with *Timepiece*:** The entire construction relies solely on objects already validated in `BookProof`: separable Hilbert spaces, the Mehler measure, Riesz–Fischer completions, and Stone's flow machinery [1.1].

---

## Implementation status (2026-10-29)

This section records what of the plan above is actually implemented in **this** repository
(`timepiece`, Lean v4.28.0), with the declaration names to read.  The module-by-module record
lives in `docs/euclidean_cft_proof.md`; this is the plan-side mirror.  `lake build BookProof`
is the verification gate; no module below contains `sorry`.

### Phase → module → declaration

| Phase | Module | Declarations | Status |
| :--- | :--- | :--- | :--- |
| 1.1 | `BookProof/EuclideanFock4D/CoreBasis.lean` | `euclideanHermiteBasis4D`, orthonormality, totality, `euclideanHermiteNet4D`, `colourBasis` | **PROVED** |
| 1.2 | `BookProof/EuclideanFock4D/MehlerMeasure.lean` | `mehlerMeasure4D := gaussianE 4`, `mehler4D_O4_invariant`, `sphereUniform4D` | **PROVED** (the measure is the 4-fold product Gaussian on the Hermite core; no projective limit is built — see Boundary) |
| 2.1 | `BookProof/BalabanRG/MultiscaleSpace.lean` | `Sector k`, `FTotal` (an `ℓ²` sum over scales), `rgOnTotal`, `rgOnTotal_norm_le`, `psiSeq` | **PROVED** |
| 2.2 | `BookProof/BalabanRG/BlockOperator.lean` | `blockConst`, `blockAveragingOp`, **`blockAveragingOp_norm_le`** (`‖Q_k‖ ≤ 1`), idempotence, image in the coarse sector | **PROVED** |
| 2.3 | `BookProof/BalabanRG/Convergence.lean` | `summable_of_increment_bound`, `psiSeq_has_limit`, `psiSeq_cauchy`, **`balaban_rg_convergence`** | **PROVED, conditional** on the geometric increment bound (Bałaban's polymer estimate) — the bound itself is the open analytic input |
| 3.1 | `BookProof/ReflectionPositivity/Involution.lean` | `timeReflection` (`θ² = 1`, coordinate formula), **`timeReflection_measure_invariant`**, `flipCell`, `fieldReflection` | **PROVED** |
| 3.1 | `BookProof/ReflectionPositivity/BlockCommute.lean` | **`blockOf_reflectCoord`**, `mem_blockConst_fieldReflectionSector`, **`theta_commutes_blockAveraging`** (`Θ Q_k = Q_k Θ`) | **PROVED** |
| 3.2 | `BookProof/ReflectionPositivity/HalfSpaceAlgebra.lean` | `PositiveTimeAlgebra`, `CylindricalObservables`, `positiveTimeAlgebra_cylindrical`, `thetaObs`, **`thetaObs_dependsOn_negTime`** | **PROVED** |
| 3.3 | `BookProof/ReflectionPositivity/Proof.lean` | `osForm`, `IsReflectionPositive`, **`reflection_positivity_continuum`**, `psiSeq_component_tendsto` | **PARTIAL**: the passage to the continuum limit from pointwise convergence is proved; the *lattice OS identity itself* is a hypothesis |
| 3.3 | `BookProof/OSReconstruction/MomentumBasis.lean` | `dft_mul_eq_convolution`, **`reflection_positivity_momentum`**, `covarianceForm_eq_dft`, `freePropagator_reflect_eq_transfer`, `freeOSForm_eq_momentum` | **PROVED** for the free field, degree one (two-point function) |
| 3.3 | `BookProof/ReflectionPositivity/FeynmanKac.lean` | `freeTransferKernel` with **`freeTransferKernel_pos`** and **`fkKernelProduct_pos`** (the pointwise positive kernel), `freeAction` with **`freeAction_cross_vanishes`** (the Markov property: no past–future coupling) and **`freeAction_reflect`**, `freeDensity_factorises`, `fkMeasure` (`= ρ ⊗ ν ⊗ ν`), `fkOSForm`, **`fk_integral_eq`** and **`fk_reflectionPositive`** | **NEW (2026-10-30)**: the Feynman–Kac route — the transfer kernel is pointwise positive, the action splits at the reflection slice, and reflection positivity of `ρ ⊗ ν ⊗ ν` holds for *every* integrable half-space observable (polynomials included), with no degree restriction. The identification of the concrete lattice Gaussian with this product form is in the row below |
| 3.3 | `BookProof/ReflectionPositivity/LatticeFreeField.lean` | `fkKernelDensity`, **`fkKernelMeasure`** (`ρ ⊗ ν_z ⊗ ν_z`, boundary-*dependent* half-space law), **`fkKernel_integral_eq`**, **`fkKernel_reflectionPositive`**, `chain`, `halfAction`, `boundaryTerm`, `latticeAction`, `latticeGFFMeasure`, **`latticeGFFMeasure_eq_fkKernelMeasure`**, **`latticeGFF_integral_eq`**, **`latticeGFF_reflectionPositive`** | **NEW (2026-10-30)**: the **identification**. The free field's half-space law depends on the boundary slice (`ν = ν_z`), which `fkMeasure` cannot express, so the FK theorem is proved in kernel form; then the concrete lattice Gaussian free field on `2n+1` slices with the nearest-neighbour action splits as `S = h(z,y₋) + h(z,y₊) + d(z)`, i.e. it *is* `ρ ⊗ ν_z ⊗ ν_z` with `ρ = exp(−d)` and `ν_z = exp(−h(z,·))`. Reflection positivity of the free field therefore holds for every half-space observable with integrable moments. Boundary: the normalising constant `Z` is not evaluated (it cancels), so no `m > 0` and no finiteness is claimed |
| 3.3 | `BookProof/ReflectionPositivity/WilsonLattice.lean` | `plaqDensity`, **`re_trace_le_card`**, `plaqDensity_nonneg`, **`plaqDensity_le_one`**, `plaqWeight`, **`plaqWeight_pos`**, **`plaqWeight_le_one`**, **`wilsonAction`**, **`wilson_mixed_difference_zero`**, **`wilson_density_factorises`**, **`wilsonAction_reflect`**, **`wilsonMeasure_eq_fkKernelMeasure`**, **`wilson_reflectionPositive`** | **NEW (2026-10-30)**: the interaction does **not** spoil the slice split. The plaquette bound `Re tr U ≤ N` (`|tr U| ≤ N` for `U` unitary, from row-orthonormality) makes every plaquette contribute `0 < weight ≤ 1`; a plaquette uses only past, only invariant, or only future links, so `S = A(z,y₋) + A(z,y₊) + b(z)` and the **mixed difference vanishes identically** — the interacting analogue of `freeAction_cross_vanishes`. Hence the Wilson measure *is* `ρ ⊗ ν_z ⊗ ν_z` with the interacting kernel `ν_z = exp(−A(z,·))`, and is reflection positive for every half-space observable with integrable moments. Boundary: the lattice geometry (which links a plaquette uses) is an input, the group measure is not modelled (a fixed reference measure, not Haar), and `Z` of the interacting measure is not evaluated |
| 3.3 | `BookProof/ReflectionPositivity/GFFNormalization.lean` | `sqSum`/`layerSq`/`latticeSq`, **`integral_exp_neg_mul_sqSum`** (`∫ exp(−c‖x‖²) = (√(π/c))^{\|S\|}`), **`integral_exp_neg_mul_layerSq`**, **`integral_exp_neg_mul_latticeSq`** (`= (√(π/c))^{(2n+1)\|S\|}`), `lintegral_exp_neg_mul_latticeSq`, **`latticeAction_ge_mass`**, **`latticeAction_le`**, `latticeGFFMass`, **`latticeGFFMass_le`**, **`latticeGFFMass_ge`**, **`latticeGFFMass_pos`**, **`latticeGFFMass_lt_top`**, `latticeGFFZ_eq_toReal`, **`latticeGFFMass_zero`**, **`latticeGFFProbability`**, **`isProbabilityMeasure_latticeGFFProbability`**, **`latticeGFFProbability_reflectionPositive`** | **NEW (2026-10-30)**: the normalising constant. The reference Gaussians are evaluated exactly, with their constants (Fubini over the sites plus `integral_gaussian`); the action is sandwiched, `(m/2)‖φ‖² ≤ S ≤ (8n + m/2)‖φ‖²`, giving `(√(π/(8n+m/2)))^{(2n+1)\|S\|} ≤ Z ≤ (√(2π/m))^{(2n+1)\|S\|}`, so **`Z` is finite and non-zero** and `latticeGFFMeasure` normalised by it **is a probability measure** (for `m > 0`), still reflection positive because a positive rescaling is. Boundary: *this* chapter proves only the sandwich; the exact closed form `(2π)^{N/2}/√det K` needs the slice recursion `μ₀ = m/2`, `μ_{j+1} = m/2 + μ_j/(1+μ_j)` and is proved in `ChainPartition` (`chainZ_closed_det` + `latticeGFFMass_eq_chainZ`, next rows). The single-slice value `Z = (2π/m)^{\|S\|/2}` is exact here (`latticeGFFMass_zero`) |
| 3.3 | `BookProof/ReflectionPositivity/WilsonLinkLattice.lean` | `Site`, `stepSite`, `Link`, `time`, `theta`, **`theta_involutive`**, **`time_theta`**, `Plaquette` with `c10`/`c01`/`c11`/`siteSet`, **`timeSet_subset`**, `IsPastSide`, `IsFutureSide`, `IsInvariant`, **`plaq_cover`**, **`plaq_classification`**, `reflectTime`, **`pastSide_image_iff`**, **`Plaquette.holonomy`**, **`Plaquette.holonomy_mem_unitaryGroup`**, `re_trace_inv_of_mem_unitaryGroup`, **`Plaquette.plaqDensity_holonomy_inv`**, `Plaquette.plaquetteWeight_holonomy_inv`, **`Plaquette.pastSide_link_time`**, **`Plaquette.futureSide_link_time`**, **`wilsonLatticeAction`**, `pastSideWeight`/`futureSideWeight`/`invariantWeight`, **`wilsonLatticeAction_split`**, **`reflectT_link0`**–**`reflectT_link3`**, **`reflectT2_link0`**–**`reflectT2_link3`**, **`reflectT_c10`/`_c01`/`_c11`**, **`reflectT2_c10`/`_c01`/`_c11`**, **`holonomy_reflectT`**, **`holonomy_reflectT2`**, **`trace_holonomy_reflectT`**, **`trace_holonomy_reflectT2`**, **`trace_holonomy_reflectPlaq`**, **`reflectPlaq_involutive`**, **`wilsonLatticeAction_reflectConfig`** | **NEW (2026-10-30, temporal cases closed 2026-10-31, action invariance 2026-10-31)**: the plaquette classification is now *derived* from an explicit lattice instead of assumed. On the `L × L × L` box with oriented links, every plaquette's time support is contained in `{t, t+1}` (`timeSet_subset`: spatial plaquettes sit at one time, temporal ones span exactly one step); consequently every plaquette is on the past side or the future side of the reflection plane (`plaq_cover`) and the two sides cover while intersecting exactly in the reflection-invariant (boundary) class (`plaq_classification`); and the reflection `t ↦ L−1−t` (an involution, `theta_involutive`, `time_theta`) carries the past side onto the future side (`pastSide_image_iff`) — the input `wilsonAction_reflect` used to take. The four links are now attached to the corner data as genuine `Link` values (`Link.ofStep`, `link0`–`link3`: `base → c10 → c11` and `base → c01 → c11`, with `link_targets`/`link_endpoints_mem` and the square closing at `stepSite_c01`). The holonomy is built from the four links (`U0·U1·U2⁻¹·U3⁻¹`), is unitary for unitary link variables, and its Wilson weight does not see the orientation of the square (`Re tr` of a unitary inverse equals `Re tr`). Past-side plaquettes use only links at time ≤ M, future-side ones only links at time ≥ M (`pastSide_link_time`/`futureSide_link_time`), and the action of the box — summed over *all* plaquettes — splits as `S = past + future − invariant` (`wilsonLatticeAction_split`), the shape `wilsonAction` takes as an input. **All three cases of the reflection are closed**: the four link identities of the reflected square are proved for the spatial case (`reflectS_link0`–`link3`, where the holonomy is *literally* equal, `holonomy_reflectS`) and for both temporal cases (`reflectT_link0`–`link3`, `reflectT2_link0`–`link3`, through the corner lemmas `reflectT_c10`/`_c01`/`_c11`, `reflectT2_c10`/`_c01`/`_c11`), where the reflected holonomy is the cyclic rotation `u₁u₂⁻¹u₃⁻¹u₀` (time first) or `u₃⁻¹u₀u₁u₂⁻¹` (time second) of `u₀u₁u₂⁻¹u₃⁻¹` — one `trace_rot_inv` / `trace_rot` from it, so the **trace identity `Re tr h_{θp} = Re tr h_p` holds in every case** (`trace_holonomy_reflectS`/`_reflectT`/`_reflectT2`, umbrella `trace_holonomy_reflectPlaq`), with the double inverse of a time link unwrapped by `inv_inv_of_mem_unitaryGroup`. The trace identity is lifted to the action: `reflectPlaq` **is an involution** of the plaquette set (`reflectPlaq_involutive`, through `eq_of_data` which reduces a plaquette equality to its base and two directions), so the sum reindexes and **`wilsonLatticeAction_reflectConfig`** gives `S(U_θ) = S(U)` exactly — the reflection invariance the reflection-positivity argument needs. Its remaining gap — identifying the past sum with a measurable function of `(z, y₋)` alone — is closed in the next row. |
| 3.3 | `BookProof/ReflectionPositivity/WilsonPastClass.lean` | **`timeSet_reflectPlaq`**, `siteSet_reflectS`/`_reflectT`/`_reflectT2`, **`IsPastSide_reflectPlaq`**, **`IsInvariant_reflectPlaq`**, **`pastSideWeight_reflectConfig`**, **`futureSideWeight_reflectConfig`**, **`invariantWeight_reflectConfig`**, **`wilsonLatticeAction_reflectConfig_of_split`**, **`measurable_of_inv_apply`**, `PastLink`/`BoundaryLink`/`PastConf`/`BoundConf`, `pastLinkVar`/`pastConfig`/`pastHolonomy`, **`measurable_pastHolonomy_apply`**, **`measurable_weight_pastConfig`**, **`pastSideObservable`**, **`measurable_pastSideObservable`**, **`pastSideWeight_eq_observable_of_eq`** | **NEW (2026-10-31)**: the concrete past-class weight, both halves of the gap recorded in `WilsonLinkLattice`. **Reflection identity.** The reflected plaquette's corner set is the `θ`-image of the original's in all three cases (spatial, time-first, time-second), so its time support is the original's under `t ↦ L−1−t` (`timeSet_reflectPlaq`); with the middle reflection plane `L = 2M+1` the reflection therefore carries the past side onto the future side (`IsPastSide_reflectPlaq`) and preserves the invariant slice (`IsInvariant_reflectPlaq`). Reindexing the sum by the involution `reflectPlaq` and using the trace identity gives **`pastSideWeight β N (reflectConfig U) M = futureSideWeight β N U M`**, with the future (`reflectConfig_involutive`) and invariant companions, and — assembled through `wilsonLatticeAction_split` — `S(U_θ) = S(U)` as an identity between the three class sums (`wilsonLatticeAction_reflectConfig_of_split`), matching the unconditional `wilsonLatticeAction_reflectConfig`. **Measurability packaging.** The half-space configuration space is explicit: past links (time ≤ M), boundary links (time = M), with the link variable `pastLinkVar` reading the past configuration below the slice and the boundary one in it. The entries of `A ↦ A⁻¹` are measurable from `A⁻¹ = det A⁻¹ • adjugate A` (`measurable_of_inv_apply`) — *not* from continuity of the inverse, which fails at singular matrices — and the past-class holonomy's entries are assembled by `measurable_entry_mul` rather than `fun_prop`, so no measurable structure on `Matrix` is needed. The past-class sum is then the measurable function `pastSideObservable` of `(y, z)` (**`measurable_pastSideObservable`**), identified with `pastSideWeight` of any configuration agreeing below the slice (`pastSideWeight_eq_observable_of_eq`) — the `hmeas` input of `wilson_reflectionPositive`. Boundary: the reference measure is instantiated as Haar measure in `HaarReference` (see the next row); gauge invariance is not used, and `Z` is not evaluated |
| 3.3 | `BookProof/ReflectionPositivity/ChainPartition.lean` | `sliceFactor`, `chainForm`, `chainZ`, **`chainForm_cons`**, **`chainForm_linear`**, **`lintegral_exp_neg_mul_sqSum`**, **`lintegral_exp_neg_slice_step`**, **`chainZ_succ`**, `effSeq`, **`effSeq_shift`**, **`chainZ_closed`**, **`chainZ_closed_half`**, `halfAction_split`, **`chainForm_chain`**, **`latticeAction_chain`**, **`lintegral_fkKernel_eq_chainZ`**, `chainMatrix`, **`chainMatrix_zero`**, **`chainMatrix_one`**, **`det_corner_schur`**, **`chainMatrix_succ_det`**, **`chainMatrix_det`**, **`chainMatrix_det_half`**, **`chainZ_closed_det`**, **`chainForm_symm`**, **`chainForm_symm_rev`**, `foldIdx`, **`foldChainEquiv`**, **`volume_preserving_foldChainEquiv`**, **`sum_foldChain_sqSum`**, **`foldChainEquiv_past_chain`**, **`foldChainEquiv_future_chain`**, **`sum_foldChain_diffSq`**, **`latticeAction_eq_chainForm`**, **`latticeGFFMass_eq_chainZ`** | **NEW (2026-10-30, determinant closed 2026-10-31, lattice relabelling closed 2026-10-31)**: the effective-mass recursion itself. The one-slice Gaussian identity (`integral_exp_neg_slice_step`, from `GFFNormalization` §5) is iterated along a chain of `N+1` slices in `ℝ≥0∞` (Tonelli, so no integrability is assumed), giving the recursion `Z_{N+1}(c) = (√(π/(1+c)))^{\|S\|} · Z_N(m/2 + δ(c))` with `δ(c) = c/(1+c)`, and its closed form `Z_N(c) = (∏_{j<N}(√(π/(1+c_j)))^{\|S\|})·(√(π/c_N))^{\|S\|}`, `c₀ = c`, `c_{j+1} = m/2 + δ(c_j)`; with `c = m/2` the `c_j` are exactly `effMass m j`, i.e. `μ₀ = m/2`, `μ_{j+1} = m/2 + μ_j/(1+μ_j)`. The two translations around that recursion are now proved: at the level of measures, `∫⁻ (z,y), ρ(z)·ν_z(y) = chainZ m (m/2) n` (**`lintegral_fkKernel_eq_chainZ`**), and at the level of the operator, the tridiagonal determinant identity `det (chainMatrix m c N) = ∏_{j<N}(1 + c_j)·c_N` (**`chainMatrix_det`**, `= ∏(1+μ_j)μ_N` in **`chainMatrix_det_half`**), by block elimination at the `1 × 1` corner (**`det_corner_schur`**, the Schur complement of the outermost slice) plus induction. **The lattice itself is now a chain**: `foldChainEquiv` presents the `2n+1` slices as a chain (past half backwards, reflection slice, future half; measure preserving by **`volume_preserving_foldChainEquiv`**), the **mass** term matches (**`sum_foldChain_sqSum`**) and so do the **links** (`foldChainEquiv_past_chain`/`_future_chain` slice the two halves, **`sum_foldChain_diffSq`** matches the `2n` links), whence the lattice action *is* the chain form of the folded slices (**`latticeAction_eq_chainForm`**) and **`latticeGFFMass m n = chainZ m (m/2) (2n)`** (**`latticeGFFMass_eq_chainZ`**) — the whole-lattice partition function in closed form, `Z = π^{(2n+1)\|S\|/2}/(det K_{2n})^{\|S\|/2}`. Boundary: this is the *free* (Gaussian) action; the interacting Wilson measure is not relabelled this way, since its density does not factorise along the links |
| 3.3 | `BookProof/ReflectionPositivity/WilsonPartition.lean` | **`plaqDensity_le_two`**, **`wilsonHalfAction_le`**, **`wilsonAction_nonneg`**, **`wilsonAction_le`**, `exp_neg_wilsonAction_le_one`, **`wilsonMass`**, **`wilsonMass_le`**, **`wilsonMass_ge`**, **`wilsonMass_eq_top`**, **`wilsonMass_pos_of_univ_eq_one`**, **`wilsonProbability`**, **`isProbabilityMeasure_wilsonProbability`**, **`wilsonProbability_reflectionPositive`** | **NEW (2026-10-30)**: the interacting partition function. The plaquette density lies in `[0,2]` (`\|Re tr U\| ≤ \|tr U\| ≤ N`), so the action is *bounded*, `0 ≤ S ≤ 4β#P + sup b`, and the Boltzmann weight is squeezed uniformly, `exp(−(4β#P + M)) ≤ exp(−S) ≤ 1`. Hence `Z` is a multiple of the reference volume: `exp(−(4β#P+M))·μ(univ) ≤ Z ≤ μ(univ)`. Against Lebesgue that forces `Z = ⊤` (**`wilsonMass_eq_top`**) — a bounded interaction cannot damp an infinite reference measure, so the model *needs* the finite Haar measure of the compact gauge group; with a normalised reference measure (`μ(univ) = 1`) the same bound gives `0 < Z ≤ 1` and `Z⁻¹ • wilsonMeasure` **is a probability measure**, still reflection positive. Boundary: Haar itself is not constructed and `β, N, P, U` are fixed |
| 3.3 | `BookProof/ReflectionPositivity/QuadraticWick.lean` | `osQuadForm`, `kern`, **`pairing_swap`**, **`osQuadForm_eq_two_mul_kern`**, `kern_transfer`, **`osQuadForm_eq_two_sum_sq`**, **`osQuadForm_nonneg`** | **NEW (2026-10-30)**: the degree-two lift — the Isserlis sum of a quadratic half-space observable equals `2 Σ_{y x} w_x w_y (Σ a_{i j} u_{x i} u_{y j})²`, and is nonnegative for `w ≥ 0`. Degrees ≥ 3 are obstructed (see item 2 below) |
| 3.3 | `BookProof/ReflectionPositivity/HalfSpaceSplit.lean` | `PosTime`/`NegTime`, `negToPos`, `configSplitFun`/`configJoinFun`, **`configSplit`** (`Config ≃ (PosTime → ℝ) × (PosTime → ℝ)`), `configJoin_split`/`configSplit_join`, **`configSplit_fieldReflection`**, **`thetaObs_split`**, **`osForm_split`**, **`osForm_liftHalf_eq`**, **`isReflectionPositive_of_fkOS`**, **`measurable_configSplitFun`**, `splitMap`, **`integral_splitMap`**, **`osForm_eq_integral_splitMap`**, **`isReflectionPositive_of_splitIntegral`**, **`measurable_mk_unit`**, **`mk_unit_snd_eq_id`**, **`map_snd_map_mk`**, **`integral_snd_fkKernel`**, **`isReflectionPositive_of_fkKernelMeasure`**, **`isReflectionPositive_of_wilsonKernelMeasure`** | **NEW (2026-11-04)**: the half-space splitting of the *index set*, so the lattice OS theorems land on the observables `reflection_positivity_continuum` quantifies over. `cellsPerBlock = 16` is even, hence `isPosTime i = (coordOf i).2.val < 8` has no fixed point and every component lies in exactly one half; reading the past half through `θ` indexes both factors by the future half, so the reflection becomes the plain swap `((cs x).2, (cs x).1)` (`configSplit_fieldReflection`) — the same shape as `reflectConf`. Then `ω(θF·F)` for a future-half observable is `ω(fkOSForm f)` in split coordinates, and after pushing the measure (`splitMap ω = ω.map configSplit`) it is the product-model integral `∫ fkOSForm f ∂(splitMap ω)`; `isReflectionPositive_of_splitIntegral` therefore discharges `hRP` from exactly the conclusion of `fkKernel_reflectionPositive`/`wilson_reflectionPositive`. **The identification of `splitMap ω` with the lattice kernel measures is the second half of the row.**  The boundary factor is trivial (`PUnit`, because the reflection has no fixed point), so the index arithmetic `PosTime × PosTime ≃ Z₀ × (Y × Y)` collapses: `map_snd_map_mk` shows that reading the kernel measure on its future half and re-inserting the trivial boundary returns the same measure, `integral_snd_fkKernel` identifies the split-coordinate OS integral with `∫ fkOSForm f ∂(fkKernelMeasure ρd νd)`, and **`isReflectionPositive_of_fkKernelMeasure`** concludes `hRP` from `fkKernel_reflectionPositive` — no hypothesis on the OS form, only measurability of the density and integrability of the OS integrand.  The Wilson case is the same statement with the interacting weights through `wilsonMeasure_eq_fkKernelMeasure` (**`isReflectionPositive_of_wilsonKernelMeasure`**).  Boundary: what is still not constructed is the measure `ω` *itself* on `Config` whose split is that kernel law, and the odd-slice geometry in which the boundary carries a non-trivial law; the reflection has no fixed point here |
| 3.3 | `BookProof/OSReconstruction/ReflectionKernel.lean` | `IsReflectionPositiveOn`, `isReflectionPositiveOn_of_factorization`, `osBilin_sub_theta_self_eq_zero`, **`mk_thetaObs_eq_mk`** | **PROVED**: explains why the hypothesis must be the half-space one. The factorisation route is the uncorrelated (white-noise) case only |
| 4.1 | `BookProof/OSReconstruction/PhysicalSpace.lean` | `osForm` bilinearity, `osForm_expand`, **`osForm_cauchy_schwarz`**, `Radical`, **`osForm_well_defined`**, `osNorm_triangle` | **PROVED** |
| 4.1 | `BookProof/OSReconstruction/HilbertSpace.lean` | `physForm`, **`physCore`**, **`physInnerProductSpace`**, **`Hphys`** (`UniformSpace.Completion`), `physNorm_mk`, `physNorm_eq_zero_iff` | **PROVED** (`Hphys` is the plan's `MinkowskiHilbertSpace`; the plan's `PhysicalNullSpace` is `Radical Λ.ω`) |
| 4.2 | `BookProof/OSReconstruction/Hamiltonian.lean` | `TimeTranslation`, `timeTranslation_semigroup`, **`osNorm_evolution_antitone`**, `radical_invariant`, `timeEvolution_well_defined` | **PROVED** (contractive semigroup part) |
| 4.2 | `BookProof/OSReconstruction/HilbertSpace.lean` | `physEvol`, **`physEvol_contractive`**, `physEvol_zero`, `physEvol_add`, `physEvolCompletion`, **`norm_physEvolCompletion_le`**, **`physEvolCompletion_zero`**, **`physEvolCompletion_add`** | **PROVED** (contractive extension to `Hphys`, and — 2026-11-04 — the semigroup law on it: `P(0) = 1` and `P(s+t) = P(s)∘P(t)` by density of `𝔄/𝔑`, from `timeTranslation_zero` / `timeTranslation_semigroup` through the quotient) |
| 4.2 | — | `emergent_hamiltonian_selfAdjoint`, `emergent_hamiltonian_nonnegative` | **NOT CLAIMED** — but the *reason* has changed, so the row reads: Stone theory is now proved in this repository in both directions (`ChapterStoneResolvent` → `ChapterStoneTheorem`, converse `WeakMeasurableUnitaryGroup.gen_stoneU_eq`), so "Mathlib has no spectral theorem" is no longer accurate. What is missing is the **converse for contraction semigroups** (Lumer–Phillips/Hille–Yosida: symmetric + strongly continuous + contractive ⇒ self-adjoint generator), plus complexification and separability of the real space `Hphys`. Feasibility written up in open item 4 above. The positivity *content* that is proved remains `osNorm_evolution_antitone` |
| 5 | `BookProof/Sirk/ChapterRitzCertificate.lean` | `rayleigh`, `resid`, `SpectralSeparation`, **`temple_lower_bound`**, `temple_band_mem`, `fock_mass_gap_of_temple_certificates` | **PROVED** (the SIRK/Temple receiver) |
| 5 | `BookProof/OSReconstruction/Clustering.lean` | `schwinger`, `connectedCorr`, `SchwingerClustering`, **`schwinger_symm`**, **`osNorm_evol_le_of_clustering`**, `osNorm_evol_iterate_le`, `cluster_decay_tendsto_zero`, **`eNorm_timePoint_eq_spacePoint`**, **`spatial_decay_of_temporal`**, **`osBilin_le_mul_osNorm`**, `osNorm_sub_le`, **`osNorm_sub_evol_ge`**, `genForm`, `one_sub_exp_neg_ge`, **`genForm_ge_of_contraction`**, **`genForm_gap_of_clustering`** | **NEW (2026-10-30)**: Euclidean clustering at mass `m` ⇔ decay of the transfer operator at rate `m` off the vacuum; `O(4)` time→space transfer; and the *separation*: the norm gap `1 − √C e^{−mτ}` of `I − T_τ` and the form gap `m(1 − ε)` of the effective generator `(I − T_τ)/τ`. The clustering bound itself is the hypothesis (see Boundary) |
| 5 (Temple feed) | `BookProof/Sirk/ChapterTempleContinuumGap.lean` | **`gapAt_of_separation`**, `gapAt_of_form_domination`, **`gap_survives_norm_limit`**, `notMem_spectrum_of_separation_limit`, `continuum_gap_of_form_domination` | **NEW (2026-10-30)**: the plan's `SpectralSeparation` becomes a quantitative `GapAt` at the window centre and survives an operator-norm limit, leaving a `c₁Δ_ref/2` hole in the limit's spectrum |
| 4.1′ | `BookProof/OSReconstruction/GaussianMoments.lean` | `productGauss`, **`isserlis_productGauss`**, `integral_prod_coord_productGauss`, `integral_pow_gaussianReal_one_moment` | **NEW (2026-10-29)**: the Gaussian/Wick step the corpus previously lacked — standard covariance only |
| 3.3 + 4.1 (bridge) | `BookProof/OSReconstruction/YangMillsBridge.lean` | `loopProd`, **`thetaObs_loopProd`**, **`osBilin_gram`**, `osBilin_gram_nonneg`, **`complex_sum_quadform`**, **`isReflectionPositive_yangMills`**, `isReflectionPositiveOn_loopProd` | **NEW (2026-10-29)**: the dictionary between the platform's `YangMills.IsReflectionPositive` on correlation functionals of dyadic loops and the state-level `IsReflectionPositiveOn PositiveTimeAlgebra` — the loop observables and their positivity are hypotheses, the equivalence of the two statements is proved |

### Boundary (recorded, never assumed)

* **Phase 2.3**: `balaban_rg_convergence` is the implication *increment bound ⟹ limit*. The
  geometric bound `‖Ψ_{N+1} − Ψ_N‖ ≤ C L^{-εN}` for the actual block operators is Bałaban's
  hard estimate and is not proved (nor is gauge-connection covariance of `Q_k` beyond the
  block-constant model).
* **Phase 3.3**: the lattice Wilson OS identity `⟨θ(F) F⟩_a ≥ 0` for the interacting measure is
  a hypothesis (`IsReflectionPositive`).  For observables supported on one half its *coordinate*
  content is no longer assumed (2026-11-04, `HalfSpaceSplit`): the split of the index set, the
  intertwining `configSplit ∘ θ = swap ∘ configSplit`, and the identity between `osForm` and the
  product-model integral in split coordinates (`osForm_eq_integral_splitMap`, with the
  pushed-forward measure `splitMap ω`, up to the ae-strong-measurability side condition that the
  lattice theorems' `Integrable` hypotheses supply) are proved, so
  `isReflectionPositive_of_splitIntegral`
  reduces the hypothesis to precisely what `fkKernel_reflectionPositive` and
  `wilson_reflectionPositive` prove.  **The identification is proved too** (§6 of the same file):
  the boundary factor is `PUnit`, and `splitMap ω = (fkKernelMeasure ρd νd).map Prod.snd` *is* the
  hypothesis of `isReflectionPositive_of_fkKernelMeasure`, which returns `hRP` from
  `fkKernel_reflectionPositive` alone; the Wilson weights are the same statement via
  `wilsonMeasure_eq_fkKernelMeasure`.  What remained was the construction of the measure itself,
  and a first case is now in place (§7 of the same file, 2026-11-05): `gffConfigMeasure m` is the
  Gibbs measure of the mass (ultralocal) action `S(x) = (m/2) Σ_i (x i)²` on `Config`, written as
  a density against Lebesgue measure on `Config`; `configAction_eq_split` proves `S` separable
  across the halves with the *same* half action on both, Lebesgue measure on `Config` is proved
  invariant under the split (`measurePreserving_configSplitEquiv`), and
  **`splitMap_gffConfigMeasure`** identifies the split law as the product `ν ⊗ ν` of the same
  half-space Gibbs density — the kernel law with a trivial boundary factor.  Two things were still
  open: rewriting that product into the exact `(fkKernelMeasure (Z₀ := PUnit) …).map Prod.snd`
  shape §6 consumes (bookkeeping over the trivial base measure), and the coupled
  case — a nearest-neighbour action does *not* split this way, its cross-plane edge couples the
  halves, which is why the free-field theorem uses the `2n+1`-slice model with a boundary slice
  where the boundary carries a non-trivial law.  The first is now closed (§8 of the same file,
  2026-11-14; see the landing above): the OS form of the mass model on `Config` is nonnegative for
  every future-half observable, with no hypothesis on the state.  What is proved is its
  preservation under limit
  (`reflection_positivity_continuum`), the momentum-space form for a free field — degree one in
  `MomentumBasis`, degree two in `QuadraticWick`, and  all degrees in `FeynmanKac` *given* the Markov/product structure of the measure — **that
  structure holding for the concrete lattice free field in the kernel form `ρ ⊗ ν_z ⊗ ν_z`
  (`LatticeFreeField`) and, given the plaquette link classification, for the interacting Wilson
  measure too (`WilsonLattice`)**, and that the full-algebra strengthening would trivialise the
  reflection (`mk_thetaObs_eq_mk`).  What remains an input for the interacting measure is the
  lattice geometry (which links each plaquette uses) and the group measure (a fixed reference
  measure stands in for Haar); the normalisation of the free measure is settled in
  `GFFNormalization` (a probability measure for `m > 0`), the closed-form partition function and
  the interacting normalisation are not.
* **Phase 1.2 / Fock**: `ℱ_k` is modelled by its one-particle content; the `S^∞` projective
  limit and the scale measures `dγ_k` are not built (`dγ₀ = mehlerMeasure4D` only).
* **Phase 4.2**: the emergent generator is not constructed; no self-adjointness or
  nonnegativity of `H_phys` is claimed (see the row above).
* **Phase 5**: the *equivalence machinery* is now proved in `OSReconstruction.Clustering` —
  clustering at mass `m` gives `‖T_τ F‖ ≤ √C e^{−mτ}‖F‖` off the vacuum, iterates to
  `(√C e^{−mτ})^n`, and `O(4)` invariance transfers temporal decay at `(τ,0,0,0)` to spatial
  decay at `(0,r,0,0)` at the same rate.  The step *from* that decay *to* a spectral separation is
  also proved (2026-10-30), on the bounded side: `osNorm_sub_evol_ge` (the gap of `I − T_τ` at fixed
  `τ`) and `genForm_ge_of_contraction` / `genForm_gap_of_clustering` (the form gap `m(1 − ε)` of the
  effective generator `(I − T_τ)/τ`, with `τ → 0` recovering `m`).  What is **not** proved is the
  clustering bound itself (Bałaban's infrared analysis) and the identification of the rate with the
  bottom of the spectrum of the *unbounded* `H_phys`.  Note that the spectral theorem is *not* a missing ingredient: it
  is in this repository (`ChapterSpectralMultiplication`, `ChapterSpectralDirectSum`,
  `ChapterUnboundedSpectralModel`, `ChapterStoneConverse`) and in `physlib/`
  (`SelfAdjointSpectralTheorem.lean`, `CayleySpectralData/SpecTheorem.lean`).  On the bounded
  side, `BookProof/Sirk/ChapterTempleContinuumGap.lean` turns a spectral separation into a
  quantitative gap and carries it across an operator-norm limit; `softmodes.md` Phase 5.2's
  certificate arithmetic (`continuum_gap_unconditional`) is in
  `BookProof/Sirk/ChapterTempleSeparationBound.lean`.

### Current plan / todo list for the contents of this file

Ordered by what unblocks the rest; each item names the module it lands in.

1. **Wick/Isserlis, general covariance** (`BookProof/OSReconstruction/GaussianMoments.lean`) —
   **DONE**: `isserlis_gaussLaw` and `isserlis_multivariateGaussian` prove exactly the pairing
   form `E[∏_k X(p k)] = ∑_{σ ∈ pairings (2m)} ∏_{k < σ k} C (p k) (p σ k)` for a Gaussian of
   covariance `A Aᵀ`, resp. `K ⪰ 0` (see that module's header and `Boundary`).  Kept here for the
   record of the route, which is what item 2 consumes.
   Extend `isserlis_productGauss` from the standard measure (covariance `δ`) to a field
   `X p = Σ_a v a p * y a` with covariance `C p q = Σ_a v a p * v a q`, giving
   `E[∏_k X(p k)] = Σ_{pairings σ} ∏_{pairs {a,b}} C (p a) (p b)`. Two steps: the linear-image
   moment formula (multinomial expansion + the coordinate factorisation already proved), then
   the invariant-theoretic double count. The combinatorics to port are in
   `../physlib/Physlib/Mathematics/ForMathlib/Fin/Involutions.lean`
   (`involutionNoFixedZeroEquivProd`, `involutionNoFixed_card_mul_two : card = (2n−1)‼`) and
   `../physlib/Physlib/QFT/PerturbationTheory/WickContraction/Card.lean` (`cardFun`,
   `card_eq_cardFun`); the Lean versions differ (physlib is v4.35), so this is a port.
2. **Phase 3.3, the RP lift** — **degrees 1 and 2 done; from degree 3 the Isserlis route is
   obstructed, and the obstruction is structural rather than a matter of labour.**  Checked on
   2026-10-30; the route specified for this item (expand, apply Isserlis, match the transfer form)
   is carried out as far as it goes, and where it stops is now a theorem, not an estimate.
   * Degree 1 *is* the transfer form: `freeOSForm_eq_momentum` (with
     `freePropagator_reflect_eq_transfer`, `transferForm_eq`) is exactly "Isserlis sum = Källén–Lehmann
     modulus squares" for a smeared **linear** field.
   * **Degree 2 is now proved** — `BookProof/ReflectionPositivity/QuadraticWick.lean`.  For a
     quadratic half-space observable `F = Σ_{i j} a_{i j} φ_i φ_j` (symmetric `a`) and reflected
     covariance `K_{i k} = ω(φ(θi) φ_k)`, the Isserlis sum is the two pairings
     `Σ a_{i j} a_{k l} (K_{i k}K_{j l} + K_{i l}K_{j k})` (`osQuadForm`).  `pairing_swap` merges
     them (the relabelling `k ↔ l`), `osQuadForm_eq_two_mul_kern` collapses them to
     `2 Σ_{i j} a_{i j}(KAK)_{i j}`, and for a covariance in transfer form
     `K_{i j} = Σ_x w_x u_{x i}u_{x j}`,
     **`osQuadForm_eq_two_sum_sq`** gives
     `ω(θF·F) = 2 Σ_{x y} w_x w_y (Σ_{i j} a_{i j} u_{x i} u_{y j})²`, with **`osQuadForm_nonneg`**
     the `w ≥ 0` positivity.  This is the degree-two match of `transferForm_eq`, but note its
     *form*: the weight multiplies the **square of the bilinear pairing of two modes**, not a single
     `|Σ_p F p u_a p|²`.  The degree-1 statement is the diagonal `x = y` picture; it does not lift
     verbatim, and this is the correct degree-2 statement instead.
   * **Correction (2026-11-08): the following obstruction claim is superseded.**
     Its example fails linear RP already; with a reflection-positive Gaussian covariance,
     an all-degree Wick/chaos proof remains possible. See the revised correction above.
     Historical claim: **from degree 3 the Wick route fails, and cannot be repaired.**
     At degree `2m` the same
     substitution gives products of `m` pairings with no collapse into one square, and positivity
     genuinely fails for a `θ`-invariant Gaussian: on the odd subspace, where the reflection acts
     as `φ(θp) = −φ(p)` and the covariance is `θ`-invariant by construction, the cubic half-space
     monomial `F = φ(p)³` satisfies `θF = −F`, hence `ω(θF·F) = −ω(F²) < 0`.  So
     `IsReflectionPositiveOn PositiveTimeAlgebra ω` is **false** for a θ-invariant free measure in
     general, and no Isserlis/Wick manipulation can prove it.  (Earlier notes put this threshold at
     degree 2; `QuadraticWick` shows degree 2 is in fact positive for symmetric `a` and symmetric
     `K`, so the correction is that the counterexample lives at degree 3 and above.)
   * **The Feynman–Kac structure is now built** — `BookProof/ReflectionPositivity/FeynmanKac.lean`.
     The three inputs the free measure actually uses, none of which is Wick's theorem:
     - the **pointwise positive transfer kernel**: `freeTransferKernel lam z z'` is the Gaussian
       weight `exp(-(lam/2) Σ_i (z' i - z i)²)` of one Euclidean time step, with
       **`freeTransferKernel_pos`** (`0 < K`) and **`fkKernelProduct_pos`** (`0 <` the `n`-step
       product) — positivity of the kernel, not just of the operator;
     - the **Markov property**: `freeAction` is the action `Σ_{i j} φ i A i j φ j`, and
       **`freeAction_cross_vanishes`** shows that block-tridiagonality (no past–future entry in
       the precision matrix) kills every term pairing a past with a future coordinate — so the
       Gibbs weight factorises (`freeDensity_factorises`) and the two half-spaces are
       conditionally independent given the boundary slice;
     - **reflection invariance**: `freeAction_reflect` — the action is symmetric, so the past and
       future conditional laws agree, which is what makes the OS form a *single* square rather
       than a product of two different integrals.
     From these, **`fk_integral_eq`** is the Feynman–Kac identity for the measure
     `fkMeasure ρ ν = ρ ⊗ ν ⊗ ν`: `∫ θF·F d(ρ ⊗ ν ⊗ ν) = ∫ z, (∫ y, F z y ∂ν)² ∂ρ`, and
     **`fk_reflectionPositive`** is its nonnegativity.  That holds for **every** measurable
     half-space observable with integrable moments — every polynomial half-space observable whose
     Gaussian moments are finite — so the degree restriction of `QuadraticWick` is exactly what
     the Markov structure removes.
   * **The identification is now done** — `BookProof.ReflectionPositivity.LatticeFreeField`.  The
     half-space law of the free field depends on the boundary (`ν = ν_z`, a kernel rather than a
     fixed measure), so the FK theorem is restated in kernel form (`fkKernelMeasure ρd νd`, the
     measure with density `ρd z · νd z y₋ · νd z y₊`) with its own Fubini identity
     `fkKernel_integral_eq` and positivity `fkKernel_reflectionPositive`.  The concrete lattice
     Gaussian free field on `2n+1` slices (`latticeGFFMeasure`) satisfies the density identity
     `exp(−S) = exp(−d) · exp(−h(z,y₋)) · exp(−h(z,y₊))` — `fkKernelDensity_lattice`, the Markov
     property in density form, with the *same* half-action on both sides — whence
     **`latticeGFFMeasure_eq_fkKernelMeasure`** and **`latticeGFF_reflectionPositive`**.

     Two of the three follow-ups named here are now closed.  The **interacting Wilson measure**
     does satisfy the same kernel form — not because the quartic term factorises like a Gaussian,
     but because a plaquette can use only past, only invariant or only future links, so the
     mixed difference of the action vanishes identically (`wilson_mixed_difference_zero`) and
     `wilsonMeasure_eq_fkKernelMeasure`, `wilson_reflectionPositive` follow from the plaquette
     bound `Re tr U ≤ N`; and the **normalising constant** of the free field is now pinned:
     `(√(π/(8n+m/2)))^{(2n+1)|S|} ≤ Z ≤ (√(2π/m))^{(2n+1)|S|}`, so `Z ∈ (0,∞)` and
     `latticeGFFProbability` is a probability measure (`GFFNormalization`), and the
     effective-mass recursion `μ₀ = m/2`, `μ_{j+1} = m/2 + μ_j/(1+μ_j)` is now *carried out* along
     a chain of slices (`ChainPartition`: `chainZ_succ`, `chainZ_closed`, `chainZ_closed_half`).
     Both translations around that recursion are now proved: `∫⁻ (z,y), ρ(z)ν_z(y) =
     chainZ m (m/2) n` (`lintegral_fkKernel_eq_chainZ`) and `det K_N = ∏_{j<N}(1 + c_j)·c_N`
     (`chainMatrix_det`, `chainMatrix_det_half`), the latter through the block elimination
     `det_corner_schur` and the peeling step `chainMatrix_succ_det`.  Combining them gives the
     textbook closed form for a chain of `N+1` slices,
     `Z_N = π^{(N+1)|S|/2}/(det K_N)^{|S|/2}` (`chainZ_closed_det`, i.e.
     `(2π)^{(N+1)|S|/2}/√det K` for the standard operator `K = 2·chainMatrix`).  The relabelling
     of the whole `2n+1`-slice `latticeGFFMass` as such a chain is proved as well
     (`latticeGFFMass_eq_chainZ`, through the measure-preserving `foldChainEquiv` and the mass and
     link sums `sum_foldChain_sqSum` / `sum_foldChain_diffSq`), so the free-field partition
     function is closed: `Z = π^{(2n+1)|S|/2}/(det K_{2n})^{|S|/2}`.  Still open: the normalising
     constant of the *interacting* measure.

   Consequence for this file's status table: the `3.3` free-field row now reads "degrees 1 and 2
   proved, higher degrees not", and `isReflectionPositiveOn_of_factorization` stays the
   *uncorrelated* (white-noise) case it says it is.  The hyperlink between the two is the
   independence hypothesis, not a theorem about correlated Gaussians.
3. **Phase 3.3, the interacting identity** (`BookProof/ReflectionPositivity/LatticeOS.lean`).
   The Wilson lattice OS identity for `ω_a(F) = ∫ F dμ_a` on the block-constant algebra, plus
   its preservation under `Q_k` (the commutation `theta_commutes_blockAveraging` is already
   proved). This is the hypothesis `reflection_positivity_continuum` consumes.

   **Feasibility check (2026-11-01).**  The mathematics of this item is done; what is missing is
   an identification between two *different* modelings of "configuration space" that the
   development never made.

   *What is proved.*  Both lattice reflection-positivity theorems exist and are `sorry`-free:
   `latticeGFF_reflectionPositive` (the free field, `GFFNormalization`) and
   `wilson_reflectionPositive` (the interacting Wilson plaquette action).  The second is proved
   from exactly two facts — every plaquette weight is positive (`Re tr U ≤ N`,
   `re_trace_le_card`) and the plaquettes classify into past / invariant / future
   (`wilson_mixed_difference_zero`) — so the measure is `ρ ⊗ ν_z ⊗ ν_z` with a positive kernel
   (`wilsonMeasure_eq_fkKernelMeasure`) and `fkKernel_reflectionPositive` applies.  The `Q_k`
   side of the item is closed as well: `theta_commutes_blockAveraging` is proved
   (`ReflectionPositivity.BlockCommute`).  And the limit passage the item exists to feed,
   `reflection_positivity_continuum`, is proved in `ReflectionPositivity/Proof.lean`.

   *What is missing, precisely.*  `reflection_positivity_continuum` consumes states
   `ω : Observable → ℝ` where `Observable = Config → ℝ`, `Config = Fin latticeDim → ℝ`, with
   `thetaObs F x = F (fieldReflection x)` and `fieldReflection x i = x (reflectCoord i)`.  The
   two lattice theorems, by contrast, are stated on the *product* configuration spaces
   `Z₀ × (Y × Y)` (free) and `Gz × (Gy × Gy)` (Wilson), with the reflection
   `reflectConf γ = (γ.1, (γ.2.2, γ.2.1))` swapping the two half-space factors and leaving the
   boundary factor alone.  Turning `latticeGFF_reflectionPositive` /
   `wilson_reflectionPositive` into the hypothesis `hRP : ∀ N F, 0 ≤ osForm (ω N) F F` therefore
   requires an equivalence `Config ≃ Z₀ × (Y × Y)` (resp. `Gz × (Gy × Gy)`) intertwining
   `fieldReflection` with `reflectConf`, i.e. the lattice-geometry statement that the component
   index splits as *boundary × past-half × future-half* with `reflectCoord` acting as the flip
   on the last two factors.  Nothing in `BalabanRG.MultiscaleSpace` provides that split:
   `coordOf` exposes only the *cell* of a component (`μ`, cell), which is exactly enough for
   `blockOf_reflectCoord` (block stability) and not enough for a half-space factorisation.
   `wilson_reflectionPositive` also carries an integrability hypothesis against *Lebesgue
   volume* on `Gz × (Gy × Gy)`, which the `Config` model does not equip with a measure at all.

   *Consequence.*  `LatticeOS.lean` should not be written as if the OS identity were a Lean
   bookkeeping gap: the identity is a theorem in the product model, and the remaining work is a
   modelling choice (fix the half-space splitting of `Fin latticeDim`, transport the two
   theorems along it, and equip `Config` with the transported measure).  Until that choice is
   made, `reflection_positivity_continuum` keeps `hRP` as a hypothesis — which is the honest
   status, since the RP of the lattice measure *is* the nontrivial theorem of the subject and
   the file that proves it (`WilsonLattice.lean`) proves it in its own model.
4. **Phase 4.2, the generator** (`BookProof/OSReconstruction/Hamiltonian.lean`). From
   `physEvolCompletion` (a *contractive one-parameter semigroup* on the complete space `Hphys` —
   the semigroup law itself is now proved, 2026-11-04: `physEvol_zero` / `physEvol_add` on the
   quotient and `physEvolCompletion_zero` / `physEvolCompletion_add` on `Hphys`, so what stays a
   hypothesis is only strong continuity at `0`, since an arbitrary `TimeTranslation` need not be
   continuous) invoke the Stone/Lumer–Phillips machinery in
   `BookProof/Toolbox/ChapterStoneResolvent.lean` (`UnboundedSelfAdjoint`, `ofBounded`,
   `trotterKato_tendsto`) to obtain `H_phys`, `IsSelfAdjoint H_phys`, `H_phys ≥ 0`.

   **Feasibility check (2026-11-01).**  Two things about this item have changed, in opposite
   directions.

   *The stated blocker is half outdated.*  The reason `Hamiltonian.lean` gives for not claiming
   these theorems is that "(ii)–(iii) [the spectral theorem and Stone/Lumer–Phillips theory do]
   not exist in Mathlib".  Stone's theorem now exists *in this repository*, in full generality
   and `sorry`-free, in both directions: `ChapterStoneResolvent` (resolvents of an unbounded
   self-adjoint `T`, `shift_bijective`, `resCLM`, `‖(A − il)⁻¹‖ ≤ 1/|l|`) →
   `ChapterStoneEvolution`/`ChapterStoneGenerator`/`ChapterStoneUnitary` (the Yosida group
   `stoneU`, strongly continuous and unitary) → `ChapterStoneConverse` (the converse:
   `WeakMeasurableUnitaryGroup.gen_stoneU_eq`) → `ChapterStoneTheorem` (`stone_bijection`), with
   `ChapterStoneBridge` packaging the predicate form.  The non-negative side is there too:
   `ChapterNonnegResolvent` → `ChapterNonnegUnitaryGroup` (`e^{-itT}`) → `ChapterNonnegSemigroup`
   (the heat semigroup `e^{-tT}`), and `ChapterNumericalRangeSemigroup` has the half-plane
   estimate (`NumReLE`, `norm_exp_le_one` = the contraction bound, `norm_resolvent_le` = the
   Hille–Yosida resolvent bound).  So an outdated "no Stone theory" should not be left as the
   recorded reason.

   *What still blocks it.*  Three things, none of them bookkeeping.

   1. **`Hphys` has no topology.**  `OSReconstruction/HilbertSpace.lean`'s physical space is a
      bare `HilbertSpace`-bundled object; the operator it carries is a map into `Hphys` rather
      than a densely defined operator on a complex Hilbert space, so it cannot be fed to
      `UnboundedSelfAdjoint` (which needs a `Submodule ℂ H` domain, `IsSymmetricOn`,
      `IsSelfAdjointOn`).  A Hilbert-space structure with the OS inner product, plus a dense
      domain, would have to be built first.
   2. **No strong continuity.**  `TimeTranslation` is a group of *linear maps on the
      observables* with no continuity hypothesis whatsoever; `physEvolCompletion` therefore
      takes `IsContractive` as a hypothesis, and `ChapterStoneConverse` needs a *weakly
      measurable* one-parameter group (`WeakMeasurableUnitaryGroup`) in the first place.  An
      arbitrary `TimeTranslation` is none of these.  The plan says as much: strong continuity
      is "currently a hypothesis since an arbitrary `TimeTranslation` need not be continuous".
   3. **`H ≥ 0` needs more than contractivity.**  `ChapterNumericalRangeSemigroup`'s
      `norm_exp_le_one` gives `‖e^{-tT}‖ ≤ 1`, i.e. accretivity of the generator.  Nonnegativity
      of the *Hamiltonian* in the OS sense is the positivity of the transfer matrix, and in this
      development that input is `osNorm_evolution_antitone` / `radical_invariant` in
      `Hamiltonian.lean` — already proved, but at the level of the OS seminorm on observables,
      not as `H ≥ 0` on a self-adjoint operator, and bridging the two needs (1) and (2).

   So the honest reading of this item is: the *machinery* is complete and `sorry`-free; the
   gap is that the OS side never produced the analytic objects (a topological physical space, a
      strongly continuous contraction group on it) that the machinery consumes.  Those are
   modelling/analysis tasks on `OSReconstruction/HilbertSpace.lean`, not steps in a proof
   that can be filled from what is here.

   *The actual gap is narrower but real, and it is the wrong direction of the theorem.*  Every
   one of those modules runs **from** a self-adjoint `T` **to** the group or semigroup.  Item 4
   needs the converse **from** `physEvolCompletion` **to** `H_phys`, and there the repo has only
   the *unitary group* converse (`gen_stoneU_eq`).  `physEvolCompletion` is neither:

   * it is a **contraction semigroup on `τ ≥ 0`**, not a unitary group — `gen_stoneU_eq` does not
     apply to it, and the converse for contraction semigroups (Lumer–Phillips / Hille–Yosida:
     symmetric + strongly continuous + contractive ⇒ self-adjoint generator) is not in the
     repository.  `norm_exp_le_one` and `norm_resolvent_le` run in the other direction again
     (bounded generator ⇒ bounds), so they do not substitute for it;
   * `Hphys` is a **real** Hilbert space (`physInnerProductSpace` is an
     `InnerProductSpace ℝ (PhysSpace Λ)`, completed from `Submodule ℝ Observable`), while all of
     the above is over `InnerProductSpace ℂ H`.  No complexification of `Hphys` exists in the
     corpus;
   * `gen_stoneU_eq` additionally needs `TopologicalSpace.SeparableSpace H`, not established for
     `Hphys`;
   * symmetry of the evolution and strong continuity at `0` are still hypotheses, as the plan
     already says.

   So the work item 4 still needs, stated precisely: (a) complexify `Hphys` (or run a
   real-Hilbert-space Stone analogue); (b) prove symmetry of `physEvolCompletion` from OS
   positivity and record strong continuity; (c) supply the contraction-semigroup converse, or
   extend the evolution to a unitary group so that the existing `gen_stoneU_eq` applies.  (c) is
   the missing theorem; (a)–(b) are scaffolding.  Until (c) exists, `emergent_hamiltonian_
   selfAdjoint` and `emergent_hamiltonian_nonnegative` cannot be claimed, and the boundary
   `Hamiltonian.lean` records stays correct — but for *this* reason, not for "Mathlib lacks the
   spectral theorem".
5. **Phase 2.3, the polymer bound** (`BookProof/BalabanRG/Convergence.lean`). Supply the
   increment estimate for the concrete `Q_k` of `BlockOperator.lean`, which is what
   `balaban_rg_convergence` consumes.

   **Done (2026-11-01), in the only form this model permits — and the reason is worth stating.**
   The estimate is supplied, with explicit constants, but its proof is a fact about the *model*
   rather than a proof of Balaban's bound.

   The modelled `Q_k` is `blockConst.starProjection` at every scale, so it is idempotent:
   **`blockAveraging_idempotent`** (`BlockOperator.lean`), from
   `starProjection_eq_self_iff` applied to `blockAveragingOp_mem`.  The recursion
   `Ψ_{N+1} = Q_N Ψ_N` acts componentwise at each scale as `(Q_k)^N`, which is `Q_k` for every
   `N ≥ 1` — **`psiSeq_component_eq`**, `Ψ_{n+1} k = Q_k(ψ₀ k)` — hence
   **`psiSeq_succ_eq_of_idempotent`**: `Ψ_{N+2} = Ψ_{N+1}`, the iteration stabilises after a
   single step.  The increment hypothesis then reads off directly
   (**`psiSeq_increment_bound_of_idempotent`**):

   `‖Ψ_{N+1} − Ψ_N‖ ≤ ‖ψ₀ − Q ψ₀‖ · r^N`  for any `0 ≤ r`,

   with the `N = 0` term the whole of it and every later term zero.  Feeding that into
   `balaban_rg_convergence` gives **`balaban_rg_convergence_blockAveraging`**: for the concrete
   `Q_k`, with `C = ‖ψ₀ − Q ψ₀‖` and `r = 1/2`, `∃ Ψ_∞, Tendsto Ψ_N atTop (𝓝 Ψ_∞)` — the
   convergence of Phase 2.3 is now a theorem about `FTotal`, not an assumption.

   **What it does not say.**  In Balaban's construction the coarse graining genuinely loses
   degrees of freedom at each step (the block lattice is smaller than the fine one), so `Q_k` is
   *not* idempotent and the geometric `C L^{−εN}` decay is analytic — that is the polymer bound.
   In `MultiscaleSpace` every sector carries the same carrier `EuclideanSpace ℝ (Fin latticeDim)`
   by design (see its module docstring, which records why: `Q_k` has to be a map *between*
   sectors that can be iterated inside `F_total`), and that is exactly what makes `Q_k` a
   projection.  So the plan's genuinely geometric content stays the input its boundary names;
   what is added is that for the operator the corpus actually defines, the hypothesis degenerates
   to a single-step estimate and nothing further is needed.  A `Q_k` that carried scale
   information (a genuinely dimension-dependent sector carrier, with transport of norms along
   `dimBlock k → dimBlock (k+1)`) would make this item non-trivial, and is the modelling change
   it would take.
6. **Phase 5, clustering ⇒ mass gap** (`BookProof/OSReconstruction/Clustering.lean`) — *formulated
   and half-proved (2026-10-30).*  `SchwingerClustering ω T m C` is the plan's decay bound, and
   `osNorm_evol_le_of_clustering` / `osNorm_evol_iterate_le` derive from it the operator decay
   `‖T_τ F‖ ≤ √C e^{−mτ}‖F‖` off the vacuum at every iterate; `spatial_decay_of_temporal` is the   `O(4)` step.  **(ii) is now done in bounded form (2026-10-30):** `osNorm_sub_evol_ge` turns the
   contraction into the norm gap `‖(I − T_τ) F‖ ≥ (1 − √C e^{−mτ}) ‖F‖` at every fixed `τ`, and
   `genForm` / **`genForm_ge_of_contraction`** / **`genForm_gap_of_clustering`** turn it into the
   form gap of the *generator*: for every `ε ∈ (0,1)` there is `τ > 0` with
   `m(1 − ε)‖F‖² ≤ (‖F‖² − ⟨F, T_τ F⟩)/τ` off the vacuum (`one_sub_exp_neg_ge` is the elementary
   `1 − e^{−x} ≥ x/(1+x)` behind the `τ → 0` limit).  So the clustering rate `m` *is* the bottom of
   the emergent generator's form spectrum, in the only form the corpus can state it — the operator
   `H_phys` itself is not constructed, so the separation is stated for `(I − T_τ)/τ`.
   Remaining: (i) the decay bound for the actual Bałaban measure, (ii′) the identification of the
   bounded separation with a `SpectralSeparation` of the *unbounded* generator, (iii) the
   Temple feed, whose arithmetic is done in `ChapterTempleSeparationBound.continuum_gap_unconditional`
   with `c₁ Δ_ref` from `softmodes.md`.

   **Correction (2026-11-08):** this paragraph's claim that the physical separation constant
   is established is superseded by softmodes S0–S2. Its comparison thresholds do not
   identify actual spectral levels; the concrete form, sector and margin remain inputs.
   The newer multiplier/operator results also supersede generic absence claims below.

   **Historical (iii) assessment — 2026-11-04.** `softmodes.md` Phase 4 now certifies
   `c₁ Δ_ref` on the `L²` form of record (`closed_yangMillsGap`) *and*, for an off-diagonal
   interaction, on the core (`hopping_farisLavine`), so the constant is no longer the obstruction.
   What `continuum_gap_unconditional` consumes is different in kind: its hypothesis is
   `SpectralSeparation A l b`, i.e. `l ≤ b ∧ ∀ t ∈ spectrum ℝ A, t = l ∨ b ≤ t` for a **bounded
   self-adjoint operator** `A`, while the certificate is about a **quadratic form** on `ℓ²`.  Two
   things are therefore missing, and neither is arithmetic: the operator `A` on `L²` whose
   Rayleigh form is `closedForm (yangMillsSymbol) x` (the diagonal multiplication operator, which
   is bounded only when the symbol is), and the identification
   `spectrum ℝ A = closure (range (symbol))` for that operator, from which a *spectral* gap off the
   vacuum would follow.  Mathlib has no spectrum computation for diagonal operators on `ℓ²`, and a
   form gap does not imply a spectral one without the spectral measure — the form gap holds on the
   vacuum-orthogonal sector, where Rayleigh quotients of *mixtures* `Ω + e` can still take any
   intermediate value.  So item (iii) is blocked on the same operator⇄form bridge as (ii′), and
   `ChapterTempleSeparationBound`'s honest boundary ("the transfer across the strong-resolvent
   limit is not proved") should be read as covering this too.

**Landed 2026-11-16, thirteenth slice: the two-point functions, and the renormalised variance
(C3f).** The twelfth slice computed the moments of `streamField` but had to say that the variance of
the *renormalised* observable `renormField = streamField − c^n·d·p_last` was out of reach, because
it needs the cross moment `E[S · p_last]`. That moment is now computed. Twelve declarations were
added to the audit; all rest on standard axioms.

* **Coordinates.** `integral_shellLaw_coord` and `integral_shellLaw_coord_sq`: a single coordinate
  has mean `0` and second moment `1` under the reference law, with `integrable_shellLaw_coord`
  and `integrable_shellLaw_coord_sq` supplying the integrability. Both come from Mathlib's
  `integral_comp_eval` (`∫ f (x i) ∂Measure.pi μ = ∫ f ∂μ i`) and the one-dimensional moment
  `∫ z² ∂blockUnit = 1`.
* **The cross moment.** `integral_shellLaw_streamField_mul_last`: `E[S_n · p_last] = c^n·d`.
  Proved by induction on the number of scales, splitting the product law at the first coordinate
  (`integral_shellLaw_cons_succ`, which is stated for *integrable* functions — this is the Fubini
  step the density tower deliberately avoided). The newly integrated coordinate `z` multiplies
  `g_last`, whose mean is zero, so each step only reads off its own drift. Integrability of the
  product is `integrable_streamField_mul_last`, dominated by `(S² + p_last²)/2`.
* **Decorrelation.** `integral_shellLaw_renormField_mul_last = 0`: the drift the renormalisation
  subtracts is *exactly* the field's correlation with the exterior coordinate. Consequently
  `integral_shellLaw_renormField_sq = K_n` and its mean-subtracted form
  `integral_shellLaw_renormField_centered_sq = K_n`; with `c² < 1` the variance is at most
  `1/(1 − c²)` uniformly in `n` (`variance_renormField_le`). `covariance_pair_shellLaw` packages the
  `2×2` covariance matrix of `(streamField, p_last)` with its diagonal and off-diagonal.

Boundary of this thirteenth slice: **the pair, and only the pair.** The two-point function is
computed for the field against a single coordinate, including the drift coordinate it is
renormalised against; the interior cross moments `E[p_i·p_j]` for two coordinates, the covariance
`E[S_n · S_m]` between two different scales, and the four-point function are not computed, so no
cluster expansion, no second-moment matrix in the multi-scale sense and no Gaussianity statement
follows. The renormalisation is still the subtraction of the damped background read off the
exterior coordinate, not a renormalisation of an interacting observable. No conditional
expectation is constructed (the per-`y` identity stays bounded-only), and C3a–C3d, the half-space
inequality, the OS reconstruction theorem and any field law are untouched.

**Landed 2026-11-16, fourteenth slice: the interior cross moments and the second-moment calculus
(C3g).** The thirteenth slice computed the two-point function of the field against a single
coordinate, but only for the exterior one, and said so. The interior pairings are now proved and the
whole second-moment calculus of linear statistics follows. Eight declarations were added to the
audit; all rest on standard axioms.

* **The interior cross moments.** `integral_shellLaw_coord_mul_coord`: `E[p_i·p_j] = 1` when
  `i = j` and `0` otherwise, with `integrable_shellLaw_coord_mul` supplying integrability by
  domination with `(p_i² + p_j²)/2`. The proof splits the product law at the first coordinate and
  runs four explicit cases through `Fin.cases`: the newest coordinate multiplies itself (one unit of
  variance), a distinct new coordinate (zero mean), or two older coordinates (the induction
  hypothesis).
* **The coefficient vector.** `streamCoeff c d n` is `c^j` on the interior coordinates and `c^n·d`
  on the exterior one, and `streamField_eq_sum_coeff` proves the field *is* that linear statistic.
  The induction rewrites the recursion as `coeff_{n+1}(j.succ) = c · coeff_n(j)` plus
  `coeff_{n+1}(0) = 1`.
* **The kernel.** `integral_shellLaw_linear_mul_coord` (a statistic against a coordinate),
  `integral_shellLaw_linear_mul_linear` (two statistics against each other: the inner product of
  their coefficient vectors) and `integral_shellLaw_streamField_mul_linear` (the field against an
  arbitrary statistic). Every two-point function of a linear statistic — the field, the
  renormalised field, affine images — is now an inner product rather than an estimate.

Boundary of this fourteenth slice: **still no three- or four-point function and no cross-scale
pairing.** The kernel is a bilinear form on coefficient vectors, so it says nothing about
`E[p_i·p_j·p_k·p_l]`, which needs the pairings (i,j)(k,l), (i,k)(j,l), (i,l)(j,k) and hence a
four-index induction this slice does not do; it also says nothing about `E[S_n · S_m]` for
`m ≠ n`, because the smaller field must first be transported into the `n`-scale space along
`Fin.castLE` and the resulting inner product is a different sum. Gaussianity is still not proved —
a complete two-point kernel is necessary but not sufficient for it — and there is no conditional
expectation, no multi-point cluster estimate, and no change to C3a–C3d, the half-space inequality,
the OS reconstruction theorem or any field law.

**Landed 2026-11-26, fifteenth slice: the cross-scale covariance and the factorization of every
coordinate moment (C3h).** The fourteenth slice left two items open and named both. This slice
closes the cross-scale one and, in doing so, replaces the induction route to multi-point functions
with a one-line factorization, which changes what the four-point function now costs. Six
declarations were added to the audit; all rest on standard axioms.

* **The cross-scale covariance.** `integral_shellLaw_streamField_mul_smaller`: for `m < n`,
  `E[S_n · S_m] = K_m + c^(2m)·d`, where the smaller field is read in the `n`-scale space through
  `Fin.castLE`. The route is three new pieces — `truncCoeff` lifts a coefficient vector along the
  inclusion and reads the extra coordinates with weight `0`, `sum_truncCoeff_mul` proves the lifted
  pairing is the small-space pairing (a filtered-`Finset` argument, not a new induction), and
  `sum_streamCoeff_mul_pow` evaluates the resulting pairing against the powers `c^j` as
  `K_m + c^(2m)·d`. With `integral_shellLaw_streamField_mul_coord` (the field against one
  coordinate is that coordinate's coefficient) the kernel is now closed under inclusion.
* **The exponent.** The correct answer is *not* `K_m + (c^m d)²`, the smaller field's own second
  moment. Its exterior coefficient `c^m·d` meets the larger field's *interior* coefficient `c^m`,
  because in the larger space coordinate `m` is no longer the exterior one. The correction is the
  drift the larger field assigns to a coordinate the smaller one treats as background, so
  cross-scale covariance is a property of the trajectory and not of either field alone. This is the
  formula the previous slice's boundary paragraph anticipated in the wrong exponent; the Lean
  statement is the one above.
* **Every coordinate moment at once.** `integral_shellLaw_prod_coord_pow`:
  `∫ ∏ i, (p i)^(e i) = ∏ i, ∫ z, z^(e i)`, by a single application of
  `integral_fintype_prod_eq_prod` to the product law. No induction over the number of coordinates,
  no truncation, no domination. This is a stronger standard than the pair-restricted kernel: every
  coordinate moment of the reference law is now a product of one-dimensional moments.

Boundary of this fifteenth slice: **the `δ`-form of the four-point function is not a Lean
statement.** The factorization gives it as `∏ i, ∫ z^(e i)` for the exponent vector supported on
the four indices, and evaluating that product to
`δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk` is arithmetic on the multiplicity pattern —
`(1,1,1,1) → 0`, `(2,2) → 1`, `(2,1,1) → 0`, `(3,1) → 0`, `(4) → 3`. What is missing is the case
analysis over the six equalities among `i, j, k, l` that turns the one into the other, and while it
is elementary it is not yet done. There is also still no three-point function as a Lean statement,
no Gaussianity proof (the factorization is consistent with it but does not assert it), no
conditional expectation, no multi-point cluster estimate, and no change to C3a–C3d, the half-space
inequality, the OS reconstruction theorem or any field law.

**Landed 2026-11-27, sixteenth slice: the three- and four-point functions of the reference law
(C3i).** The fifteenth slice left one item open and named it: the factorization gives the
four-point function as a product of one-dimensional moments, but the `δ`-form was arithmetic on
the multiplicity pattern and needed a case analysis over the six equalities among `i, j, k, l`.
This slice closes it — and the case analysis is not needed, because the pattern can be read
through the *pairings* instead of through the multiplicities. Eleven declarations were added to the
audit; all rest on standard axioms.

* **The bridge.** `shellLaw_eq_productGauss`: `shellLaw m` *is*
  `productGauss (Fin m) = Measure.pi (fun _ ↦ gaussianReal 0 1)`, by `rfl`. The reference law is
  therefore exactly the product Gaussian whose moments `GaussianMoments` computes, and Isserlis'
  theorem there applies at the level of sites rather than coordinate exponents.
* **The factorization, indexed by sites.** `integral_shellLaw_prod_coord`: for any
  `f : Fin M → Fin m`, `∫ p, ∏ t, p (f t) = ∏ a, ∫ z, z^(#{t | f t = a})`.
  This is the site-indexed form of
  `integral_shellLaw_prod_coord_pow` (an exponent vector is a multiplicity vector), and it is the
  "factorization lemma" the rest of the slice is a corollary of.
* **The four-point function.** `integral_shellLaw_coord_four`:
  `E[p_i p_j p_k p_l] = δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk`. The route is two steps, neither of
  which looks at the equalities among the four indices. First
  `wickSum_identity_eq_prod_doubleFactorial` identifies the multiplicity product with the weighted
  pairing sum — this is the only place the factorization is used. Then `Fin 4` has exactly three
  pairings, so the pairing sum is three terms: `pairingSet_four` lists them (`(0 1)(2 3)`,
  `(0 2)(1 3)`, `(0 3)(1 2)` as `pairingSwap01/02/03`, checked by `decide`), `pairingProd01/02/03`
  evaluate each filtered product to one contraction, and `wickSum_four` sums them. Substituting
  `f = ![i, j, k, l]` turns the three contractions into `δ_ij δ_kl`, `δ_ik δ_jl`, `δ_il δ_jk`.
* **The three-point function.** `integral_shellLaw_coord_three`:
  `E[p_i p_j p_k] = 0`. Three sites cannot all occur an even number of times: their multiplicities
  sum to `3` (`exists_odd_card_fiber_three`, by `Finset.sum_fiberwise` and the fact that a sum of
  evens is even), so one factor of the multiplicity product is an odd power of a centred Gaussian,
  and `integral_pow_odd_blockUnit` — the odd half of `integral_pow_gaussianReal_one_moment` — makes
  that factor zero, whence `Finset.prod_eq_zero`.

Boundary of this sixteenth slice: **these are the moments of this law, not a characterization of
it.** `integral_shellLaw_coord_four` is Isserlis for the covariance `1`: nothing here shows that a
law with these three- and four-point functions is Gaussian (the converse is false without extra
hypotheses), no cumulant, connected correlation or clustered moment is computed, and no moment
above the fourth exists as a Lean statement — a five-point function, or the general-`M` Wick
recursion on `shellLaw` itself, is not proved (the general recursion stays in `GaussianMoments`,
on `productGauss`). The multiplicity evaluations run through `decide` on the concrete index types
`Fin 3` and `Fin 4`; no uniform-in-`M` combinatorial statement is extracted. There is still no
conditional expectation, no multi-point cluster estimate, no limiting law, and no change to
C3a–C3d, the half-space inequality, the OS reconstruction theorem or any field law.

**Verification.** `lake env lean BookProof/OSReconstruction/GaussianChainScales.lean` is clean and
`lake build BookProof.OSReconstruction.GaussianChainScales` succeeds (8028 jobs).
`lake build BookProof` currently stops in `BookProof.Qym.ChapterYangMillsPacketCharge` (two
`unsolved goals`, at `BookProof/Qym/ChapterYangMillsPacketCharge.lean:272` and `:315`), a module
last touched by commit `6a5ab20` and unrelated to this slice, so the whole-library gate did not run
to completion on this tree; the Gaussian chain module and the audit are independent of it.
`lake env lean Work/EuclideanMomentAudit.lean` reports `[propext, Classical.choice, Quot.sound]` for
all eleven new declarations (304 rows in the ledger). `./patches/build-book.sh` under
`nix-shell -p python3` renders the book and asserts `OK: no <base>; fragment links present`.

**Landed 2026-11-27, seventeenth slice: the five- and six-point functions, uniformly in the
number of fields (C3j).** The sixteenth slice closed the `δ`-form of the four-point function but
named three things as still open: a five-point function, a moment above the fourth, and the
general-`M` Wick recursion "on `shellLaw` itself" (it lived only in `GaussianMoments`, on
`productGauss`). This slice closes all three in one step, because the right object is not the
five-point or the six-point function but the moment at an *arbitrary* tuple of sites. Twenty-three
declarations were added to the audit; all rest on standard axioms.

* **The uniform statement, first.** `integral_shellLaw_prod_coord_eq_wickSum`: for every
  `f : Fin M → Fin m`,
  `∫ p, ∏ t, p (f t) = wickSum (fun a b ↦ if f a = f b then 1 else 0) univ`.
  The multiplicity product of `integral_shellLaw_prod_coord` is turned into the pairing sum by
  `wickSum_identity_eq_prod_doubleFactorial` in one rewrite; `M` is a parameter, so the theorem is
  uniform in the number of fields and neither the five-point nor the six-point case is a separate
  computation.
* **Both parities, from the pairing set.** `integral_shellLaw_prod_coord_odd`
  (`f : Fin (2k+1) → Fin m`) is zero because `pairingSet_univ_odd` says the pairing set of an odd
  number of sites is empty, and `integral_shellLaw_prod_coord_even` (`f : Fin (2k) → Fin m`) is the
  sum over `pairings (2k)` because `pairingSet_univ_even` says the pairing set is the full one. Both
  are the same one-line rewriting of the uniform Wick form; neither re-proves a moment.
* **The five-point function.** `integral_shellLaw_coord_five`:
  `E[p_i p_j p_k p_l p_r] = 0`. It is the odd case at `k = 2` after `Fin.prod_univ_five` reads
  `p_i p_j p_k p_l p_r` as `∏ t, p (![i, j, k, l, r] t)`. No parity argument over multiplicities is
  repeated: the vanishing is the emptiness of the pairing set.
* **The six-point function.** `integral_shellLaw_coord_six`:
  `E[p_i p_j p_k p_l p_r p_s] = δ_ij δ_kl δ_rs + … (fifteen terms)`. It is the even case at
  `k = 3`. The pairings of six sites are the fifteen perfect matchings of `{0, …, 5}` — `5 · 3 · 1`
  — and the slice uses the same route as at four sites: `pairingSet_six` lists the fifteen
  permutations (`pairingSix01` … `pairingSix15`, products of three disjoint swaps, checked by
  `decide`), `pairingSet_six_card` records the count `15`, `pairingProdSix01` … `pairingProdSix15`
  evaluate each filtered product to its three contractions, `wickSum_six` sums the fifteen terms,
  and substituting `f = ![i, j, k, l, r, s]` turns each contraction into a `δ`. The orientation
  filter `{a | a < σ a}` is the one used at four sites.
* **Reference cross-check.** The two QYM developments were consulted for the convention in which a
  pairing is a perfect matching and each pair is oriented by its smaller member:
  `../OpenAI-YM-20261028/YM/Push/STRESS_FLUX/Pairing.lean` proves its two-point contractions by
  summing over matchings of `Occ` oriented by `corners`, and
  `../OpenAI-YM-20261104/lean/YM/Maxwell/Wick.lean` gives the general `Matching`/`corners`/`graph`
  presentation, `∑ over matchings of ∏ over corners`. This slice's `pairingSet`/`filter (a < σ a)`
  is the same shape, and the fifteen-term sum is the `n = 6` instance of it. Those developments do
  not contain a Gaussian-moment theorem, so nothing is imported or reused from them; the reference
  is for the matching convention, not for a proof.

Boundary of this seventeenth slice: **the moments are still those of the reference law, and the
uniformity stops where the combinatorics is evaluated.** The odd/even and pairing-sum statements
are uniform in `M`, but the per-pairing evaluation at four and six sites is a finite `decide`
computation on `Fin 4` and `Fin 6`; no closed form for the number of pairings at arbitrary `M`
(e.g. `(M-1)‼` on `shellLaw`) is derived, and no `M`-uniform algorithm for the `δ`-form is
extracted. The six-point display is fifteen explicit contractions rather than a single indexed
formula. There is still no cumulant, connected correlation, clustered moment, or Gaussianity
criterion: Isserlis for covariance `1` computes the moments of *this* product law and says nothing
about a law merely having them, and no interacting-theory statement follows. C3a–C3d, the
half-space inequality, the OS reconstruction theorem and every field law are unchanged.

**Verification.** `lake env lean BookProof/OSReconstruction/GaussianChainScales.lean` is clean and
`lake build BookProof.OSReconstruction.GaussianChainScales` succeeds (8028 jobs).
`lake env lean Work/EuclideanMomentAudit.lean` reports `[propext, Classical.choice, Quot.sound]` for
all twenty-three new declarations (327 rows in the ledger). `./patches/build-book.sh` under
`nix-shell -p python3` renders the book and asserts `OK: no <base>; fragment links present`.

**Landed 2026-11-27, eighteenth slice: the connected four-point function vanishes (C3k).** The
seventeenth slice ended by naming the cumulants as still open: "no cumulant, connected correlation
or clustered moment". This slice computes the fourth joint cumulant of the reference law — the
first cumulant above the two-point function — and proves it zero. Twelve declarations were added
to the audit; all rest on standard axioms.

* **The cumulant, by its partition formula.** `connectedFour` is the fourth joint cumulant as the
  Möbius sum over the partitions of the four positions: `m₁₂₃₄`, minus the three partitions into
  two pairs, minus the four partitions into a singleton and a triple, plus twice the six
  partitions into a pair and two singletons, minus six times the four singletons — the
  coefficients `(−1)^(k−1)(k−1)!` of a partition into `k` blocks. This is the four-point analogue
  of `connectedThree` in the QYM development
  (`../OpenAI-YM-20261104/lean/MSPositionLabels.lean`), and `../QCD` carries the frozen reference
  copy of the same development (`provenance/supplied-comparator/frozen/reference/YM/...`); that
  development defines the three-point cumulant by exactly this inclusion–exclusion, and the
  definition here follows it rather than inventing a convention. Neither development states a
  Gaussian cumulant theorem, so nothing is imported or reused.
* **The face functional and the centring.** `shellFace m f s = ∫ p, ∏ t ∈ s, p (f t)` is the
  joint moment of the positions in `s`, with `shellFace_empty` (the empty product integrates to
  one) and `shellFace_singleton` (a single coordinate has mean zero, `integral_shellLaw_coord`).
  The cumulant of the law is `connectedFourShell m f = connectedFour (shellFace m f)`.
* **The derivation.** `connectedFourShell_eq` evaluates the singleton terms to zero and
  `connectedFourShell_eq_pair` states the result in moment language:
  `κ = m₁₂₃₄ − m₁₂ m₃₄ − m₁₃ m₂₄ − m₁₄ m₂₃`. Only the partition into two pairs survives, because
  every other partition has a singleton block and the law is centred. `connectedFour_coord_eq`
  reads the same identity at four coordinates.
* **The vanishing.** `connectedFourShell_eq_zero` (and `connectedFour_coord_eq_zero`) substitute
  the Isserlis forms: the four-point function is δ₁₂δ₃₄ + δ₁₃δ₂₄ + δ₁₄δ₂₃ and each pair moment is
  a δ, so the cumulant is `(δδ + δδ + δδ) − δδ − δδ − δδ`, which `ring` closes to `0`. The
  reference law has no connected four-point part.

Boundary of this eighteenth slice: **one cumulant of one law, and its vanishing is not a
Gaussianity criterion.** The computation shows that *this* product law has zero fourth cumulant —
the property every Gaussian has — but not that a law with vanishing fourth cumulant is Gaussian,
and no converse is attempted. No cumulant above the fourth is defined, no connected correlation at
separated points is computed, and no clustering estimate follows: the vanishing is the algebraic
cancellation of Isserlis pairings, not a decay statement. The cumulant is defined by its explicit
fifteen-term partition formula on `Fin 4`, not by a general moment–cumulant transform, and no
partition-lattice machinery is built. Everything remains a statement about the reference law;
C3a–C3d, the half-space inequality, the OS reconstruction theorem and every field law are
unchanged.

**Verification.** `lake env lean BookProof/OSReconstruction/GaussianChainScales.lean` is clean and
`lake build BookProof.OSReconstruction.GaussianChainScales` succeeds (8028 jobs).
`lake env lean Work/EuclideanMomentAudit.lean` reports `[propext, Classical.choice, Quot.sound]` for
all twelve new declarations (339 rows in the ledger). `./patches/build-book.sh` under
`nix-shell -p python3` renders the book and asserts `OK: no <base>; fragment links present`.

**Status (2026-11-27): pairing-count recursion (C3j).**
`BookProof/OSReconstruction/ChapterPairingCount.lean` specializes the existing `wickSum_rec`
bijection to the constant weight one: `wickSum_one_eq_card` identifies the Wick sum with
`(pairingSet s).card`, and `card_pairingSet_rec` counts pairings by the partner of the least site
and the pairings of the remaining sites. Strong induction on the cardinality then gives the
closed form: `card_pairingSet_eq_doubleFactorial` states `card (pairingSet s) = (s.card−1)‼` for
even `s.card` (odd sets have no pairings, by `Equiv.Perm.two_dvd_card_support`), and
`card_pairings_even` specializes to `card (pairings (2m)) = (2m−1)‼`;
`pairingSet_six_card_closed` cross-checks the explicit six-site enumeration against the closed
form (15).  This closes the counting
item from the seventeenth slice; an `M`-uniform δ-algorithm on `shellLaw` is still open.

**Verification note (2026-11-27).** `lake build BookProof` is green at 9127 jobs after repairing
two elaboration failures in `BookProof/Qym/ChapterYangMillsPacketCharge.lean` (commit `6e62952`),
and `scripts/health.sh` reports 3 pass, 0 warn, 0 fail after registering the `ChapterPairingCount`
and `ChapterYangMillsGaussRotationFlow` roots.

**Landed 2026-11-27, nineteenth slice: the connected five-point function vanishes (C3l).** The
eighteenth slice computed the fourth cumulant and recorded "no cumulant above the fourth" as open.
This slice computes the fifth joint cumulant of the same reference law — again by the Möbius
partition formula — and proves it zero. Twelve declarations were added to the audit; all rest on
standard axioms.

* **The cumulant, by its partition formula.** `connectedFive` is the fifth joint cumulant as the
  Möbius sum over all fifty-two partitions of the five positions (`Bell 5 = 52`), with the same
  coefficient `(−1)^(k−1)(k−1)!` per partition into `k` blocks: one partition into one block,
  fifteen into two (five singleton + quadruple, ten pair + triple), twenty-five into three, ten
  into four, and one into five singletons. `connectedFive_one` checks the list: with every face
  equal to one the sum is `1 − 15 + 50 − 60 + 24 = 0`, the partition-lattice identity
  `Σ_π μ(π, ⊤) = 0` that has to hold for `n ≥ 2`.
* **The structural vanishing condition.** `shellFace5 m f s = ∫ p, ∏ t ∈ s, p (f t)` is the joint
  moment of the positions in `s`, with `shellFace5_singleton` giving the centred one-point
  function. `connectedFive_eq_zero` states the criterion on the face alone: if every face of
  cardinality one and of cardinality three is zero, and the full face is zero, then the Möbius sum
  is zero. That is the whole content of the odd case — on five positions every partition has a
  block of one, three or five elements, so every product in the sum carries a zero factor.
* **The three block lemmas.** `shellFace5_card_one` (the centred law), `shellFace5_card_three`
  (from `integral_shellLaw_coord_three`, after reading a three-element block as three
  coordinates) and `shellFace5_univ_eq_zero` (from `integral_shellLaw_coord_five`, via
  `shellFace5_univ`). No reduction to pair moments is needed: the odd blocks vanish on their own.
* **The vanishing.** `connectedFiveShell_eq_zero` instantiates the structural lemma at
  `connectedFive (shellFace5 m f)`, and `connectedFive_coord_eq_zero` reads it at five
  coordinates. The reference law has no connected five-point part.

Boundary of this nineteenth slice: **one more cumulant, still only odd-block vanishing.** The
cumulant is defined by its explicit fifty-two-term partition formula on `Fin 5`, not by a general
moment–cumulant transform, and no partition-lattice machinery is built. No cumulant of arbitrary
order is defined; in particular the even case is untouched, where the surviving partitions at six
points (`6`, `4+2`, `2+2+2`) have non-vanishing Möbius coefficients and a genuine Isserlis
cancellation would have to be computed rather than an odd block observed. No separated connected
correlation and no clustering estimate is derived: the vanishing here is algebraic, not decay. It
is still not a Gaussianity criterion — vanishing fourth and fifth cumulants do not make a law
Gaussian, and no converse is attempted. Everything remains a statement about the reference law;
C3a–C3d, the half-space inequality, the OS reconstruction theorem and every field law are
unchanged.

**Verification.** `lake env lean BookProof/OSReconstruction/GaussianChainScales.lean` is clean and
`lake build BookProof.OSReconstruction.GaussianChainScales` succeeds (8028 jobs).
`lake env lean Work/EuclideanMomentAudit.lean` reports `[propext, Classical.choice, Quot.sound]` for
all twelve new declarations (351 rows in the ledger). `./patches/build-book.sh` under
`nix-shell -p python3` renders the book and asserts `OK: no <base>; fragment links present`.

**Landed 2026-11-27, twentieth slice: the connected six-point function vanishes (C3m).** The
nineteenth slice computed the fifth cumulant and named the even case as the frontier: at six
positions the surviving partitions (`6`, `4+2`, `2+2+2`) have non-zero Möbius coefficients, so the
odd-block count cannot finish the job. This slice computes the sixth joint cumulant of the same
reference law and proves it zero, this time by a genuine Isserlis cancellation. Thirteen
declarations were added to the audit; all rest on standard axioms.

* **The cumulant, by its partition formula.** `connectedSix` is the sixth joint cumulant as the
  Möbius sum over all two hundred and three partitions of the six positions (`Bell 6 = 203`), with
  the coefficient `(−1)^(k−1)(k−1)!` per partition into `k` blocks: one partition into one block,
  thirty-one into two, ninety into three, sixty-five into four, fifteen into five and one into six.
  `connectedSix_one` checks the list: with every face equal to one the sum is
  `1 − 31 + 180 − 390 + 360 − 120 = 0`, the same partition-lattice identity `Σ_π μ(π, ⊤) = 0`.
* **The reduction.** `connectedSix_eq_reduced` states the criterion on the face alone: if every face
  of cardinality one and every face of cardinality three is zero, the Möbius sum is the whole-set
  face minus the fifteen `4+2` products plus twice the fifteen `2+2+2` products. A block of five
  positions is not a hypothesis: it always leaves a singleton, so its product carries a zero
  factor. Only the even partitions survive.
* **The moment lemmas.** `shellFace6 m f s = ∫ p, ∏ t ∈ s, p (f t)` is the joint moment of the
  positions in `s`, with `shellFace6_singleton`/`shellFace6_card_one` for the centred one-point
  function and `shellFace6_card_three` for a three-element block (read as three coordinates,
  `integral_shellLaw_coord_three`). `shellFace6_univ` reads the whole set as the six-point
  integral, `shellFace6_four` reads a four-element block as a four-point integral — the four
  distinctness facts are derived from `({a, b, c, d}).card = 4`, not assumed — and `shellFace6_pair`
  reads a pair.
* **The vanishing.** `connectedSixShell_eq_zero` applies the reduction, rewrites every surviving
  face as an integral, expands the six-point function into its fifteen Isserlis pairings
  (`integral_shellLaw_coord_six`) and each four-point function into its three
  (`integral_shellLaw_coord_four`), and closes the resulting identity in the fifteen `δ`-atoms with
  `ring`: each of the fifteen matchings of six sites appears once in `m123456`, three times in the
  `4+2` sum (once for each choice of the pair that is the two-block) and once with coefficient `2`
  in the `2+2+2` sum, so every matching contributes `1 − 3 + 2 = 0`.
  `connectedSix_coord_eq_zero` reads the result at six coordinates.

Boundary of this twentieth slice: **the first cumulant whose vanishing is a cancellation rather
than a count.** The cumulant is still one explicit two-hundred-and-three-term partition formula on
`Fin 6`, not a general moment–cumulant transform, and no partition-lattice machinery is built. The
cancellation is proved as a finite polynomial identity in the fifteen pairing indicators, not by a
structural bijection between matchings and partitions, and no matching count at general order is
derived. No cumulant of arbitrary order is defined; the odd case beyond six points and the even
case beyond six would each need their own partition list. No separated connected correlation and no
clustering estimate is derived: the vanishing is algebraic, not decay. It remains not a Gaussianity
criterion — vanishing cumulants up to order six do not make a law Gaussian, and no converse is
attempted. Everything remains a statement about the reference law; C3a–C3d, the half-space
inequality, the OS reconstruction theorem and every field law are unchanged.

**Verification.** `lake build BookProof.OSReconstruction.GaussianChainScales` succeeds (8028 jobs)
with no new warnings. `lake env lean Work/EuclideanMomentAudit.lean` reports
`[propext, Classical.choice, Quot.sound]` for all thirteen new declarations (364 rows in the
ledger). `lake build BookProof` succeeds (9135 jobs). `./patches/build-book.sh` under
`nix-shell -p python3` renders the book and asserts `OK: no <base>; fragment links present`.
`scripts/health.sh` reports 3 pass, 0 warn, 0 gap, 0 fail; `check-links` resolves 273 relative
links over 88 documents and the doc index is fresh (88 docs, 252 links).

**Landed 2026-11-27, twenty-first slice: cumulants of arbitrary order, and the vanishing of all
higher ones (C3n).** The twentieth slice computed the sixth cumulant and closed it with the
matching cancellation `1 − 3 + 2 = 0`, and named two boundaries: no cumulant of arbitrary order,
and the cancellation itself locked inside one arity. This slice removes both. The joint cumulant is
defined for every order as the Möbius inversion of the moments over the partition lattice, the
vanishing of every cumulant of order at least three is proved as a single theorem, the matching
cancellation is extracted as a standalone statement about the `wickSum` moments, and the seventh
cumulant (the odd-order case, including the `3+2+2` partitions) is discharged by the general
result. Nineteen declarations were added to the audit; all rest on standard axioms.

* **The cumulant over the partition lattice.** `cumulant face s` is the Möbius sum
  `Σ_π μ(π, ⊤) ∏_{B ∈ π} face B` — equivalently the `(−1)^(k−1)(k−1)!` sum over the `k`-block
  partitions of `s` — computed by the standard recursion that splits off the block of the least
  position: `κ s = face s − Σ_{t ⊆ s, min s ∈ t, t ≠ s} κ t · face (s \ t)`
  (`cumulant_unfold`, with `cumulant_empty` fixing the empty-set convention). Enumerating the
  partitions of `s` is exponential in `card s`, so this is the form that scales past six.
  `moment_eq_sum_cumulant` records the inverse relation (the moment is the cumulant plus the proper
  blocks), `cumulant_singleton` and `cumulant_pair_of_lt` compute the one- and two-element blocks
  (`κ {x, y} = face {x, y} − face {x} face {y}`), and `sum_two_block` is the reindexing that turns
  the surviving two-element blocks into a sum over `s.erase (min s)`: this is the only genuinely
  new combinatorial step, and it is what makes the induction run at every order.
* **All higher cumulants vanish.** `cumulant_eq_zero_of_wick` proves, by induction on `card s`,
  that a moment function with unit total mass, vanishing odd moments and the Wick recursion
  `face s = Σ_{b ∈ s.erase (min s)} c (min s) b · face (s \ {min s, b})` has **every** cumulant of
  order at least three equal to zero. No partition list is inspected: odd moments kill the odd
  blocks and the induction kills every even block except the two-element ones, whose sum is exactly
  the Wick recursion.
* **The matching cancellation, standalone.** `pairingSet_eq_empty_of_odd` (an involution has even
  support, so an odd `s` carries no pairing) and `wickSum_eq_zero_of_odd` give the odd-moment
  hypothesis for the `wickSum` moment sequence, `wickSum_rec` is its Wick recursion and
  `wickSum_empty` its total mass. `cumulant_wickSum_eq_zero` is therefore the cancellation as a
  statement about the pairing sum at **every** order, and `cumulant_wickSum_six_eq_zero` is its
  order-six instance — the `1 − 3 + 2 = 0` of the twentieth slice, now a corollary of a general
  theorem rather than a `ring` computation on `Fin 6`.
* **The reference law at every order.** `shellMoment m f s = ∫ p, ∏ t ∈ s, p (f t) ∂shellLaw m`
  is the joint moment of a finite set of positions. `shellMoment_eq_wickSum` is Isserlis' theorem
  in pairing form at every order, `E[∏_{t ∈ s} p (f t)] = wickSum (fun a b ↦ if f a = f b then 1
  else 0) s`, proved from the general Wick recursion for linear forms `wick_pi` (unit vectors at
  the sites) and not from an enumeration of pairings. `shellMoment_empty`, `shellMoment_odd` and
  `shellMoment_wick` supply the three hypotheses, and `cumulant_shellMoment_eq_zero` concludes that
  **every joint cumulant of the reference law of order at least three vanishes at every order**,
  the eleventh, the hundredth and so on included.
* **The seventh cumulant, and the `3+2+2` partitions.** `cumulant_seven_eq_zero` is the order-seven
  instance, `κ univ = 0` for seven positions. It needs no cancellation: every partition of seven
  positions has a block of odd cardinality, and the `3+2+2` partitions are killed by their block of
  three (`integral_shellLaw_coord_three`), `5+2` by its block of five, and the one-block partition
  by the odd seven-point function. The twenty-first slice therefore records a correction to the
  twentieth's guess: `3+2+2` does not survive the odd-block test. The `1 − 3 + 2` cancellation is
  not the last one either — at order eight the general theorem again replaces a hand-built
  partition list.

Boundary of this twenty-first slice: **the vanishing is general in the order, not in the law.** The
cumulant is the Möbius sum over the partition lattice, but it is computed by the recursion, not by
a formalised `Finpartition` Möbius function: no `μ(π, ⊤) = (−1)^(k−1)(k−1)!` is proved from the
partition lattice's own Möbius theory, and the equivalence between the recursion and an explicit
partition sum is not formalised in general (it is checked in `connectedSix_one` and its
predecessors only through the vanishing of the coefficient sum). The vanishing is proved for the
reference law — the product standard Gaussian — through its three moment properties; it is not a
Gaussianity criterion, no converse is attempted, and no connected correlation at separated points
is computed. `cumulant_wickSum_eq_zero` is algebraic: it says nothing about decay, clustering or
the interacting theory. Everything remains a statement about the reference law; C3a–C3d, the
half-space inequality, the OS reconstruction theorem and every field law are unchanged.

**Verification.** `lake build BookProof.OSReconstruction.GaussianMoments` and
`...GaussianChainScales` succeed (8028 jobs) with no new warnings; `lake env lean
Work/EuclideanMomentAudit.lean` reports `[propext, Classical.choice, Quot.sound]` for all nineteen
new declarations (383 rows in the ledger). `lake build BookProof` succeeds (9128 jobs).
`./patches/build-book.sh` under `nix-shell -p python3` renders the book and asserts
`OK: no <base>; fragment links present`. `scripts/health.sh` reports 3 pass, 0 warn, 0 gap, 0 fail;
`check-links` resolves 273 relative links over 88 documents and the doc index is fresh.

**Landed 2026-11-27, twenty-second slice: the bounded Euclidean Lie–Trotter product formula
(H2).** The H2 packet asked for two things — the finite-dimensional/bounded product formula with
its `O(T²/N)` error, and the unbounded nonnegative form-sum version — and named the corpus gap
precisely: `ChapterSirkTrotterKato` is a resolvent-to-flow transfer, not a product formula, and
`ChapterSymmetricTimeStepOrdering` proves the exact algebraic Strang identity, not a convergence
rate. This slice lands the first half in the only form that needs nothing beyond `Mathlib`'s
Banach-algebra exponential. Seven declarations were added to the audit; all rest on standard
axioms.

* **The statement.** `trotter_product_tendsto`: for `a b` in a real Banach algebra and `T ≥ 0`,
  `(exp ((T/N) • a) * exp ((T/N) • b))^N → exp (T • (a + b))`. No commutativity, no finite
  dimension, no self-adjointness, no positivity: the theorem is about the algebra of the
  semigroup, which is what `cft_path.md` §3's `e^{-(i/ℏ)(T̂+V̂)ε} ≈ e^{-(i/ℏ)T̂ε} e^{-(i/ℏ)V̂ε}`
  actually uses. `trotter_heat_tendsto` is the Euclidean sign, `exp (-(T/N) • a)` against
  `exp (-(T/N) • b)`, which is the form the H3 path measure will consume.
* **The two halves of the proof.** The single step is a derivative statement: the product
  `ε ↦ exp (ε a) exp (ε b)` and `ε ↦ exp (ε (a + b))` agree to first order at `0` because both
  have derivative `a + b` there (from `hasDerivAt_exp_smul_const` and `HasDerivAt.mul`), so the
  one-step defect is `o(ε)`. The `N`-fold step is the norm telescoping
  `norm_pow_sub_pow_le`: `‖x^n - y^n‖ ≤ n ‖x - y‖ M^{n-1}` for `‖x‖, ‖y‖ ≤ M`, so the product
  error is at most `N ‖S_N - Y_N‖ M^{N-1}`. With `‖S_N‖, ‖Y_N‖ ≤ exp (ε (‖a‖ + ‖b‖ + ‖a+b‖))`
  the power is bounded uniformly in `N`, and the accumulated error is `T · o(1)`.
* **The only non-triangle estimate.** `norm_exp_sub_one_sub_id_le`: `‖exp x - 1 - x‖ ≤ ‖x‖² exp ‖x‖`,
  proved from the exponential series by shifting the sum two places
  (`hasSum_nat_add_iff`) and comparing `(n+2)!⁻¹ ≤ n!⁻¹`. `norm_exp_le` (`‖exp x‖ ≤ exp ‖x‖`)
  and `hasSum_exp_norm` record the two series facts it rests on.
* **The commuting check.** `trotter_product_of_commute`: if `a` and `b` commute the product is
  exactly `exp (T • (a + b))` at every `N ≥ 1`, so the theorem's content is precisely the
  non-commuting case — the analogue, for the product formula, of the negative controls the plan
  lists for the ordering claims.

Boundary of this twenty-second slice: **bounded, and only bounded.** The unbounded form-sum
statement — `h₀ ≥ 0`, `V ≥ 0` on a common core, strong convergence of
`(e^{-(T/N)h₀} e^{-(T/N)V})^N` to the semigroup of the form sum — is not proved; it is the rest
of the H2 packet, and it is what `ChapterNonnegSemigroup` plus a Chernoff argument would have to
supply. The symmetric Strang product `e^{-εV/2} e^{-εh₀} e^{-εV/2}` is not covered: its exact
algebra is in `ChapterSymmetricTimeStepOrdering`, but no `O(ε²)` step estimate is assembled here,
so nothing in this slice distinguishes endpoint from midpoint discretisation, and the
midpoint/Weyl ordering requirement for position–momentum cross-terms remains a separate
obligation (a product formula for a fixed pair `(a, b)` cannot encode an ordering correction).
The convergence is proved, not a stated rate: the proof's quantitative content is
`N ‖S_N - Y_N‖ e^{Tc}` with `‖S_N - Y_N‖ = o(T/N)`, i.e. `T · o(1)`, and no explicit `C T²/N`
constant is extracted even though the second-order remainder bound needed for one is available.
Stress Ward conservation for cross-term splittings is untouched. Nothing here constructs a path
measure, identifies a marginal of `mehlerPathMeasure`, proves reflection positivity or touches
the C3 moment chain; and it does not upgrade `ChapterSirkTrotterKato` into a product formula —
the two remain different theorems.

**Verification.** `lake build BookProof.OSReconstruction.ChapterTrotterProduct` succeeds
(8026 jobs) with no warnings. `lake env lean Work/EuclideanMomentAudit.lean` reports
`[propext, Classical.choice, Quot.sound]` for all seven new declarations (390 rows in the
ledger). `lake build BookProof` succeeds (9135 jobs). `./patches/build-book.sh` under
`nix-shell -p python3` renders the book and asserts `OK: no <base>; fragment links present`.
`scripts/health.sh` reports 3 pass, 0 warn, 0 gap, 0 fail; `check-links` resolves the corpus
links and the doc index is fresh.

**Landed 2026-11-27, twenty-third slice: the explicit `C T²/N` constant, the strong (Chernoff)
product formula, and the Strang-weighted `N`-slice reflection-positivity lift.** Three follow-up
requests were answered in two new modules and one extension; twelve declarations were added to
the audit, all resting on standard axioms.

* **The explicit constant (`ChapterTrotterProduct`).** `trotterStepCoefficient a b T` is the sum
  of the seven terms produced by expanding both sides through `exp z = 1 + z + R z`: the product
  defect `x y`, the remainders `R x`, `R y`, the cross terms `x R y`, `R x y`, `R x R y`, and the
  remainder of the sum, each carrying its `T`-dependent factor. `norm_step_sub_le` proves
  `‖e^{εa} e^{εb} − e^{ε(a+b)}‖ ≤ trotterStepCoefficient a b T · ε²` for `0 ≤ ε ≤ T` — the
  estimate the previous slice only asserted to be `o(ε)`. `trotterErrorConstant a b T` multiplies
  it by the uniform power bound `exp (T (‖a‖ + ‖b‖ + ‖a+b‖))`, and `trotter_product_norm_le`
  states the rate in the form the plan asks for:
  `‖(e^{(T/N)a} e^{(T/N)b})^N − e^{T(a+b)}‖ ≤ trotterErrorConstant a b T · T²/N` for `N ≥ 1`.
  `trotter_heat_norm_le` is the heat sign. The argument is the previous telescoping bound plus
  `N · (T/N)² = T²/N`: no new analysis, but the constant is now a named object rather than a
  claim of existence.
* **The strong form (`ChapterTrotterStrong`).** `norm_pow_sub_pow_le_of_contraction` gives the
  operator-norm telescoping `‖P^n − Q^n‖ ≤ n‖P − Q‖` for contractions on a real Banach space, and
  `trotter_strong_of_contraction` is Chernoff's product formula: for a contraction semigroup `S`
  (`S 0 = 1`, `S(s+t) = S s * S t`, `‖S t‖ ≤ 1`) and any family `E` of contractions with
  `‖S s x − E s x‖ ≤ C s² ‖x‖`, the products `(E (T/N))^N x` converge to `S T x` with
  `‖·‖ ≤ C T²/N ‖x‖`. Nothing in the proof uses a bounded generator: the semigroup may be that
  of an unbounded nonnegative operator (`ChapterNonnegSemigroup.semigroupS`), so this is the exact
  interface into which the form-sum estimate plugs.
* **The Strang-weighted slice lift (`ChapterStrangWeightedSliceRP`).** Two facts. First,
  `fkWeightedMeasure ρ ν g` reweights the free Feynman–Kac measure `ρ ⊗ ν ⊗ ν` by
  `g z y₋ · g z y₊` (the Dyson–Lieb–Simon density of `V = V₊ + θV₊`), and
  `fkWeighted_reflectionPositive` proves the reweighted measure is reflection positive by
  absorbing `g` into the observable. Second, `strangWeight_even_split` proves the exact
  factorization `strangWeight ε V (2M) q = strangWeight ε V M q · strangWeight ε V M (j ↦ q(M+j))`
  with no symmetry hypothesis — the boundary weight `ε/2 V(q M)` appears once in each factor —
  and `strangWeight_reverse` plus `strangWeight_reflection_factor` rewrite the second factor over
  the reflected half, so that the Strang weight is literally `g(past) · θg(past)`. Together they
  say the interacting Strang-weighted `N`-slice measure is reflection positive.

Boundary of this twenty-third slice: **the unbounded form-sum theorem is not proved.** What is
proved is the strong product formula *given* a one-step second-order estimate; for the form sum
`h₀ \dot+ V` that estimate is the Duhamel bound on `u ↦ e^{-(s-u)h₀} e^{-u(h₀+V)}`, and the
identification of the limit's generator with the form sum is Kato's theorem — neither is
formalized, and no `sorry`-free statement of `(e^{-(T/N)h₀} e^{-(T/N)V})^N → e^{-T(h₀ \dot+ V)}`
is claimed. The Strang lift is a lift of the *factorized-weight* mechanism: the free half-space
law is `ν` on both halves, `g` is bounded and measurable, the identification of the weighted
measure with a Gibbs measure after integrating out the kinetic factor is not redone, the
`N → ∞` limit is untouched, and no `Fields.Slabs` Gram bound is proved. The symmetric Strang
`O(ε²)` step estimate is also still open: `strangWeight_even_split` is the algebra of the weight,
not the operator estimate. Midpoint/Weyl ordering, stress Ward conservation and the C3 moment
chain are unchanged.

**Verification.** `lake build BookProof.OSReconstruction.ChapterTrotterStrong` succeeds
(8029 jobs) and `...ChapterStrangWeightedSliceRP` succeeds (8028 jobs), both with no warnings.
`lake env lean Work/EuclideanMomentAudit.lean` reports `[propext, Classical.choice, Quot.sound]`
for all twelve new declarations (402 rows in the ledger). `lake build BookProof` succeeds
(9137 jobs). `./patches/build-book.sh` under `nix-shell -p python3` renders the book and asserts
`OK: no <base>; fragment links present`. `scripts/health.sh` reports 2 pass, 1 warn (the known
import-components baseline), 0 gap, 0 fail; `check-links` resolves 402 relative links over 88
documents.

**Landed 2026-12-15, twenty-fourth slice: the third-order Strang step and the global `O(1/N²)`
rate (H2).** The twenty-third slice left the symmetric Strang scheme with only its second-order
`O(ε²)` step estimate (`strang_local_le`), and named the missing `O(ε³)` cancellation as open
because `noncomm_ring`/`module` did not normalize the distributed scalar coefficients.  This
slice lands that third-order estimate in `BookProof/OSReconstruction/ChapterStrangOperator.lean`
for an arbitrary real Banach algebra, with a bounded Hilbert-space specialization.  All new
declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **The cubic exponential remainder.** `norm_exp_sub_quadratic_le` proves
  `‖e^z − 1 − z − ½z²‖ ≤ ‖z‖³ e^{‖z‖}`, by shifting the exponential series by three places
  exactly as the existing second-order remainder is proved with a two-place shift.
* **Expansion through the commutator.** `exp_mul_exp_sub_exp_add_eq_third` writes
  `e^P e^Q − e^{P+Q}` as `½(PQ − QP)` plus the explicit cubic polynomial terms
  `½PQ² + ½P²Q + ¼P²Q²` and the remainders `(1+P+½P²)R_Q + R_P(1+Q+½Q²) + R_P R_Q − R_{P+Q}`.
  `norm_exp_mul_exp_sub_exp_add_third_le` bounds the defect from `½(PQ − QP)` by
  `20 ρ³ (1+ρ)⁴ e^{2ρ}` for `‖P‖,‖Q‖ ≤ ρ`.  The scalar identity is proved by `noncomm_ring`
  followed by `module`, which normalizes the `ℝ`-scalar coefficients.
* **Cancellation in the symmetric triple product.** `strang_decomp_third` splits
  `e^P e^Q e^P − e^{P+Q+P}` into the three remainder terms plus `½(PQ−QP)P`, and
  `norm_strang_exp_third_le` proves `‖e^P e^Q e^P − e^{P+Q+P}‖ ≤ 4000 ρ³ (1+ρ)⁴ e^{4ρ}`.
  The two leading commutator contributions `½(PQ−QP)` and `½((P+Q)P − P(P+Q))` cancel exactly.
* **The third-order step and global rate.** `norm_strang_step_third_le` gives the explicit
  constant `strangStepThirdCoefficient a b T` with
  `‖e^{(ε/2)a} e^{εb} e^{(ε/2)a} − e^{ε(a+b)}‖ ≤ K₃(a,b,T) ε³` for `0 ≤ ε ≤ T`;
  `strang_product_norm_le_third` telescopes the `N`-fold symmetric product to
  `O(T³/N²)` with `strangErrorThirdConstant`, and `strang_heat_norm_le_third` gives the heat
  sign.  In the bounded Hilbert-space section, `strang_local_third_le` and
  `strang_product_expNeg_norm_le_third` state the same estimates directly for
  `BookProof.NonnegSemigroup.expNeg`.
* **The module boundary is updated.** The bounded hypothesis remains: the new theorems are
  finite Banach-algebra estimates for `a, b : F →L[ℂ] F` (or elements of a Banach algebra), not
  the unbounded form-sum semigroup or Kato identification.  No path measure, reflection
  positivity or midpoint/Weyl cross-term ordering claim is added.
* **Book note.** `Book/EuclideanMomentHierarchy.lean` replaces the old second-order-only
  sentence with the third-order declarations and adds `#check`s for them.

**Verification.** `lake build BookProof.OSReconstruction.ChapterStrangOperator` succeeds with no
warnings; `lake build Book.EuclideanMomentHierarchy` succeeds.  `#print axioms` on the nine new
main declarations reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was
not regenerated in this environment, since a full `axiom-audit` run needs the committed
worktree and a cold `BookProof` cone.

**Landed 2026-12-15, twenty-fifth slice: the finite marginals of `mehlerPathMeasure` are the
`pathMeasure` family (H3).** The twenty-third slice left the identification of the finite
marginals of the Ionescu–Tulcea Mehler path measure with the `Fin`-indexed finite-slice
`pathMeasure` family open; this slice proves it.  All new declarations close over
`[propext, Classical.choice, Quot.sound]` only.

* **Last-coordinate splitting (`ChapterPathMeasureInduction`).**
  `pathMeasure_split_last` proves that pushing `pathMeasure x ρ` through
  `MeasurableEquiv.piFinSuccAbove` at the last coordinate yields
  `(volume.prod (pathMeasure x tail)).withDensity` with density the final Mehler kernel
  `mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1`.  The proof reindexes the density
  with `density_symm_last`, transports the base measure with `pathBase_split`, and uses
  `prod_withDensity_right` and `lintegral_withDensity_eq_lintegral_mul`.
* **Finite marginal identification (`ChapterMehlerTrajMeasure`).**
  `iicEquivFin` and `histEquiv` reindex the history space `Finset.Iic n → ℝ` by
  `Fin (n + 1) → ℝ`, with `firstFin` the restriction of an infinite path.  The helper
  `map_swap_compProd_mehlerStep` identifies the swapped one-step kernel law with the
  last-coordinate density form.  Then `mehlerPathMeasure_firstFin` proves by induction on `n`
  that
  `(mehlerPathMeasure ρ hρ x).map (firstFin n) = pathMeasure x (fun j : Fin n => ρ j)`.
* **Boundary.** The identification is for the free Mehler transitions at discrete time only:
  it does not take the continuum limit `ε = T/N → 0`, does not add the interacting Strang
  weight, and does not prove a lower bound on the partition function `Z`, full positive-time
  reflection positivity, or the `Fields.Slabs` Gram bounds.  The Markov kernel family remains
  `mehlerStep ρ hρ` for arbitrary `ρ` with `(ρ n)^2 < 1`.
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records `mehlerPathMeasure_firstFin` and
  `pathMeasure_split_last`, with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureInduction` succeeds
with the pre-existing unscoped-option warning only; `lake build
BookProof.OSReconstruction.ChapterMehlerTrajMeasure` succeeds with no new warnings.
`lake build Book.EuclideanMomentHierarchy` succeeds.  `#print axioms` on
`pathMeasure_split_last`, `mehlerPathMeasure_firstFin`, `map_swap_compProd_mehlerStep`, and
`histEquiv` reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not
regenerated, since a full `axiom-audit` run needs the committed worktree and a cold `BookProof`
cone.

**Landed 2026-12-15, twenty-sixth slice: finite-slice partition lower bound for bounded Strang
potentials (H3).**  The twenty-fifth slice left the lower bound `Z ≥ z > 0` open.  This slice
proves it for a Strang potential bounded between `m` and `M` on the finite-slice path measure.
All new declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **Ceiling estimate (`ChapterWeightedPathMeasure`).**  `strangWeight_ge_of_ceiling` proves
  `exp(−ε N M) ≤ strangWeight ε V N z` when `V ≤ M` and `0 ≤ ε`, mirroring
  `strangWeight_le_of_floor`.
* **Measurability and integrability.**  `measurable_pathToSeq_apply` and
  `measurable_strangWeight_pathToSeq` show the composed weight is measurable for measurable
  `V`; `strangWeight_integrable_of_floor` proves it is integrable against `pathMeasure` under
  a lower bound on `V`.
* **Partition lower bound.**  `weighted_pathMeasure_ge_of_ceiling` gives the ENNReal integral
  bound, and `weighted_pathMeasure_real_ge` gives
  `∫ z, strangWeight ε V N (pathToSeq z) ∂pathMeasure x ρ ≥ exp(−ε N M)` from the lower and
  upper bounds on `V`.  `weightedPathMeasure_partition_pos` records the strict positivity
  `0 < Z`.
* **Boundary.**  The potential must be bounded between `m` and `M` and measurable; an
  event-based lower bound for an unbounded potential (using `partition_mass_of_action_event`
  and a positive-probability action event) is still open.  The continuum limit, interacting
  reflection positivity, and the `Fields.Slabs` Gram bounds are unchanged.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the ceiling estimate and the
  partition positivity theorem, with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on the seven new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated, since a
full `axiom-audit` run needs the committed worktree and a cold `BookProof` cone.

**Landed 2026-12-15, twenty-seventh slice: event-based partition positivity for box-bounded
potentials (H3).**  The twenty-sixth slice proved `Z > 0` for a potential bounded between `m`
and `M` everywhere.  This slice replaces the global upper bound with an upper bound only on
the box `[−R, R]`, via an explicit positive-measure path event.  All new declarations close
over `[propext, Classical.choice, Quot.sound]` only.

* **Box event and density floor.**  `pathDensityReal` and `pathDensity_eq_ofReal` expose the
  finite-slice density as a real product of Mehler kernels.  `pathBox`, `measurableSet_pathBox`
  and `pathBase_box` compute the box event and its base mass `(2R)^N` when the start `x` is in
  the box.  `continuous_pathDensityReal` and `exists_pathDensityReal_floor` produce a strict
  positive density floor on the compact cube.  `pathMeasure_box_ge` and `pathMeasure_box_pos`
  turn that floor into positive `pathMeasure` mass of the box.
* **Action ceiling on the box.**  `strangAction` is the Strang exponent, with
  `strangWeight_eq_exp_neg_strangAction`.  `strangAction_le_of_range` bounds the action by
  `ε N M` when `V ≤ M` on the finite slice range.
* **Event lower bound.**  `weighted_pathMeasure_box_lower` applies
  `partition_mass_of_action_event` to the box event and gives
  `μ(box) exp(−ε N M) ≤ ∫ w d(pathMeasure)`.  `weighted_pathMeasure_box_pos` adds positivity
  of the box mass and records `0 < ∫ w d(pathMeasure)`.
* **Boundary.**  The potential is still required to be measurable and bounded below globally;
  its upper bound is needed only on `[−R, R]`, and the path must start in the box for the
  positivity conclusion.  The continuum limit, interacting reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the box mass and event-based
  partition positivity, with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on the fourteen new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated, since a
full `axiom-audit` run needs the committed worktree and a cold `BookProof` cone.

**Landed 2026-12-15, twenty-eighth slice: the constant-schedule endpoint marginal is the
closed Mehler kernel (H3).**  The twenty-seventh slice bounded the finite-slice partition
mass.  This slice identifies the endpoint law of the free finite-slice path measure and links
it to the continuous-time kernel of `ChapterMehlerKernelSemigroup`.  All new declarations
close over `[propext, Classical.choice, Quot.sound]` only.

* **Kernel convolution and marginal step (`ChapterPathMeasureMarginal`).**
  `integrable_mehlerKernel_mul` proves integrability of a product of two Mehler kernels;
  `lintegral_mehlerKernel_mul` turns the convolution law into an ENNReal integral, and
  `lintegral_mehler_withDensity` integrates a Mehler kernel against a Mehler density.
  `endpoint_density_step` computes the first-coordinate marginal of a product measure weighted
  by a final Mehler kernel, via Tonelli and `lintegral_map`.
* **Endpoint marginal.**  `pathMeasure_last_const` proves by induction that after `N + 1`
  identical steps the final slice has density `mehlerKernel (ρ ^ (N + 1)) x`.  With the
  exponential schedule `ρ = exp(−T/(N+1))`, `pathMeasure_last_exp_schedule` gives exactly
  `mehlerKernel (exp(−T)) x` for every `N`, the measure-level counterpart of
  `pathIntegral_exp_schedule`.
* **Boundary.**  The schedule is constant and the potential is absent; the interacting
  Feynman–Kac weight, its measure-valued `N → ∞` transfer, full positive-time reflection
  positivity, and the `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the two endpoint theorems with
  `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds
with the pre-existing unscoped-option and flexible-`simp` warnings only; `lake build
Book.EuclideanMomentHierarchy` succeeds.  `#print axioms` on the six new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated, since a
full `axiom-audit` run needs the committed worktree and a cold `BookProof` cone.

**Landed 2026-12-15, twenty-ninth slice: arbitrary-schedule and trajectory endpoint law
(H3).**  The twenty-eighth slice proved the endpoint law for a constant schedule.  This slice
generalizes it to an arbitrary non-constant schedule and transfers it to the infinite Mehler
trajectory measure.  All new declarations close over `[propext, Classical.choice, Quot.sound]`
only.

* **General schedule endpoint (`ChapterPathMeasureMarginal`).**  `prod_sq_lt_one` proves that a
  finite product of parameters with squares below `1` still has square below `1`;
  `pathMeasure_last_schedule` proves by induction that the endpoint marginal of
  `pathMeasure x ρ` has density `mehlerKernel (∏ i, ρ i) x`.  The constant-schedule theorem
  `pathMeasure_last_const` is now its corollary.
* **Trajectory endpoint (`ChapterMehlerTrajMeasure`).**  `mehlerPathMeasure_endpoint_succ`
  combines `mehlerPathMeasure_firstFin` with `pathMeasure_last_schedule`: at time `N + 1` the
  endpoint law of `mehlerPathMeasure ρ hρ x` has density
  `mehlerKernel (∏ j : Fin (N + 1), ρ j) x`.
* **Boundary.**  The endpoint law is still free (no Strang weight) and the time step is fixed;
  the interacting continuum transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the general-schedule and
  trajectory endpoint theorems with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` and
`lake build BookProof.OSReconstruction.ChapterMehlerTrajMeasure` succeed with pre-existing
warnings only; `lake build Book.EuclideanMomentHierarchy` succeeds.  `#print axioms` on
`prod_sq_lt_one`, `pathMeasure_last_schedule`, `pathMeasure_last_const`, and
`mehlerPathMeasure_endpoint_succ` reports `[propext, Classical.choice, Quot.sound]` only.
The axiom ledger was not regenerated.

**Landed 2026-12-15, thirtieth slice: Strang-weighted trajectory measure and its finite
marginals (H3).**  The twenty-ninth slice identified the free trajectory endpoint law.  This
slice attaches the finite-time Strang weight to the infinite Mehler trajectory measure and
proves that its finite coordinate marginals are the weighted finite-slice measures.  All new
declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **Density transfer (`ChapterWeightedPathMeasure`).**  `map_withDensity_comp` pushes a density
  through a measurable factor map.  `pathToSeq_firstFin_apply` and `strangWeight_firstFin`
  show that the Strang weight depends only on the first `N + 1` trajectory coordinates.
* **Weighted trajectory measure.**  `weightedMehlerPathMeasure` is the density
  `strangWeight ε V N` on `mehlerPathMeasure`.  `weightedMehlerPathMeasure_firstFin` proves
  that its pushforward under `firstFin N` is the finite-slice `pathMeasure` weighted by the
  same Strang factor.  `weightedMehlerPathMeasure_univ_pos` proves that this weighted
  trajectory measure has strictly positive total mass for any bounded measurable potential.
* **Boundary.**  The slice still works at one fixed finite `N`; the interacting continuum
  transfer, full positive-time reflection positivity, and the `Fields.Slabs` Gram bounds
  remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the weighted trajectory
  definition, marginal identity, and partition positivity with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `#print axioms` on the six new
declarations reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not
regenerated.

**Landed 2026-12-15, thirty-first slice: weighted trajectory mass and cylinder expectations
(H3).**  The thirtieth slice attached the Strang weight to the infinite Mehler trajectory
measure.  This slice identifies its total mass and its cylinder integrals.  All new
declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **Mass identity (`ChapterWeightedPathMeasure`).**  `weightedMehlerPathMeasure_univ_eq`
  proves that the total weighted trajectory mass equals the finite-slice Strang partition
  integral `∫ strangWeight ∂pathMeasure` as an ENNReal.  For a potential bounded below by `m`
  and `0 ≤ ε`, `weightedMehlerPathMeasure_univ_le` bounds the mass by `exp(−ε N m)`, and
  `weightedMehlerPathMeasure_isFiniteMeasure` records finiteness.
* **Cylinder expectations.**  `weightedMehlerPathMeasure_integral_cyl` proves that integrating
  a measurable function `F` of the first `N + 1` coordinates against the weighted trajectory
  measure equals `∫ F ∂ν_N`, where `ν_N` is the weighted finite-slice path measure.
  `weightedMehlerPathMeasure_normalized_cyl` divides by the total mass on both sides.
* **Boundary.**  The slice still works at one fixed finite `N` and only for cylinder
  functions of the first `N + 1` coordinates; the interacting continuum transfer, full
  positive-time reflection positivity, and the `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the mass identity, mass bound,
  finiteness, and cylinder expectation theorems with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `#print axioms` on the five new
declarations reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not
regenerated.

**Landed 2026-12-15, thirty-second slice: finite-time weighted trajectory expectations in
path-integral form (H3).**  The thirty-first slice identified cylinder integrals against the
weighted finite-slice measure.  This slice rewrites them as Strang-weighted `pathMeasure`
integrals.  All new declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **Density integral (`ChapterWeightedPathMeasure`).**  `weighted_pathMeasure_integral_eq`
  proves `∫ F ∂(μ.withDensity (ofReal ∘ strangWeight)) = ∫ strangWeight · F ∂μ` for the
  finite-slice path measure `μ`.
* **Path-integral form.**  `weightedMehlerPathMeasure_integral_cyl_pathMeasure` gives the
  cylinder integral of the weighted trajectory measure as a Strang-weighted `pathMeasure`
  integral.  `weightedMehlerPathMeasure_real_univ_eq` identifies the real total mass with the
  finite-slice partition integral.  `weightedMehlerPathMeasure_normalized_cyl_pathMeasure`
  states the normalized cylinder expectation as a ratio of Strang-weighted `pathMeasure`
  integrals.
* **Boundary.**  The identities hold at one fixed finite `N` and for cylinder observables of
  the first `N + 1` coordinates; the interacting continuum transfer, full positive-time
  reflection positivity, and the `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the density integral and the
  path-integral form with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `#print axioms` on the four new
declarations reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not
regenerated.


**Landed 2026-12-15, thirty-third slice: real mass lower bound and cylinder error bar (H3).**
This slice turns the positive-mass result into an explicit lower bound and transports the
finite-slice insertion error to the weighted trajectory measure.  All new declarations close
over `[propext, Classical.choice, Quot.sound]` only.

* **Real mass lower bound.**  `weightedMehlerPathMeasure_real_univ_ge` proves
  `exp(−ε N M) ≤ mass` for a bounded measurable Strang potential; `_real_univ_pos` is the
  strict positivity corollary.
* **Cylinder error.**  `weightedMehlerPathMeasure_normalized_cyl_error` gives the normalized
  cylinder expectation error bound `δ / exp(−ε N M)` from a finite-slice residual bound `δ`.
* **Boundary.**  The error bound is at one fixed finite `N` and for cylinder observables; the
  interacting continuum transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the three declarations with
  `#check`s.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `#print axioms` on the three new
declarations reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not
regenerated.


**Landed 2026-12-15, thirty-fourth slice: weighted trajectory marginal one slice past the weight
horizon (H3).**  The Strang weight of horizon `N` depends only on the first `N + 1` coordinates.
`weightedMehlerPathMeasure_firstFin_succ` proves that the marginal on `Fin (N + 2)` is the
finite-slice path measure on `N + 1` steps weighted by that same horizon-`N` weight after
truncating the last coordinate.  It is the free Mehler extension of the weighted finite-slice
law by one transition.  The declaration closes over `[propext, Classical.choice, Quot.sound]`
only; the book note records it with a `#check`.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `#print axioms` on
`weightedMehlerPathMeasure_firstFin_succ` reports `[propext, Classical.choice, Quot.sound]`
only.  The axiom ledger was not regenerated.

**Landed 2026-12-15, thirty-fifth slice: weighted trajectory marginal and cylinder integral at
any horizon past the weight horizon (H3).**  The thirty-fourth slice extended the weighted
trajectory marginal by one free Mehler transition past the weight horizon.  This slice extends
the identification to every later horizon `N + k` and gives its cylinder integral in
path-integral form.  All new declarations close over `[propext, Classical.choice, Quot.sound]`
only.

* **Arbitrary-horizon marginal (`ChapterWeightedPathMeasure`).**
  `truncFin` truncates `Fin (N + k + 1) → ℝ` to the first `N + 1` coordinates;
  `weightedMehlerPathMeasure_firstFin_add` proves that the marginal of the horizon-`N`
  weighted trajectory measure on `Fin (N + k + 1)` is the finite-slice path measure on
  `N + k` steps weighted by the horizon-`N` Strang weight of the truncated coordinates.
* **Cylinder integral.**  `pathMeasure_integral_withDensity` rewrites a general
  `ofReal ∘ w` density integral over `pathMeasure` as the `w`-weighted integral, and
  `weightedMehlerPathMeasure_integral_cyl_firstFin_add` gives the cylinder integral of a
  measurable function of the first `N + k + 1` coordinates as the truncated-weight
  `pathMeasure` integral.
* **Boundary.**  The results hold at one fixed finite horizon and weight horizon `N`; the
  interacting continuum transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the arbitrary-horizon
  marginal and cylinder integral with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `#print axioms` on the seven new
declarations reports `[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not
regenerated.

**Landed 2026-12-15, thirty-sixth slice: uniform-schedule Strang action and weight convergence
(H3).**  The thirty-fifth slice identified weighted trajectory marginals at any horizon.  This
slice starts the `N → ∞` weight comparison at fixed total time `T = ε N`, along a sampled
continuous path.  All new declarations close over `[propext, Classical.choice, Quot.sound]`
only.

* **Trapezoidal form (`ChapterWeightedPathMeasure`).**  `strangAction_uniform_schedule` proves
  that with `ε = T / N` and sampled values `q (T j / N)`, the Strang action is exactly the
  `N`-trapezoid rule `trapezoidal_integral (fun t => V (q t)) N 0 T`.
* **Action and weight convergence.**  For a `C²` potential along the path with bounded second
derivative, `tendsto_strangAction_uniform_schedule` applies the Mathlib trapezoidal error bound
  and proves convergence to `∫₀ᵀ V(q t) dt`; `tendsto_strangWeight_uniform_schedule` exponentiates
  it to convergence of the Strang weight to `exp(−∫₀ᵀ V(q t) dt)`.
* **Boundary.**  This is pointwise convergence along one sampled continuous path with a `C²`
  derivative bound; the measure-valued `N → ∞` transfer, full positive-time reflection
  positivity, and the `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the uniform-schedule action and
  weight convergence with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on the three new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-15, thirty-seventh slice: uniform-in-`N` pathwise action and weight bounds
(H3).**  The thirty-sixth slice proved pointwise convergence of the uniform-schedule Strang
action and weight along a sampled `C²` path.  This slice adds `N`-independent enclosure bounds
on that action and weight under pathwise floor and ceiling assumptions.  All new declarations
close over `[propext, Classical.choice, Quot.sound]` only.

* **Range action bound (`ChapterWeightedPathMeasure`).**  `strangAction_ge_of_range` is the
  lower counterpart of `strangAction_le_of_range`: a floor `m` on the first `N + 1` sampled
  values gives `ε N m ≤ strangAction ε V N z`.
* **Sampled interval and action bounds.**  `sampled_mem_Icc` places every sample point
  `T j / N` (`j ≤ N`, `T ≥ 0`) in `[0, T]`.  From it, `strangAction_uniform_schedule_ge` and
  `strangAction_uniform_schedule_le` bound the uniform-schedule action below by `T m` and above
  by `T M` when the potential along the path satisfies `m ≤ V(q t)` and `V(q t) ≤ M` on
  `[0, T]`.
* **Weight domination.**  Exponentiating gives the two-sided `N`-independent bounds
  `exp(−T M) ≤ strangWeight (T/N) V N (sampled q) ≤ exp(−T m)`
  (`strangWeight_uniform_schedule_ge_of_ceiling`,
  `strangWeight_uniform_schedule_le_of_floor`).  These are the domination estimates a
  dominated-convergence step needs for the measure-valued `N → ∞` transfer.
* **Boundary.**  The bounds are pathwise, not yet integrated against a changing path measure;
  the measure-valued `N → ∞` transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the pathwise action bounds and
  weight enclosure with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on the six new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-15, thirty-eighth slice: integrated uniform-schedule weight convergence on a
fixed path space (H3).**  The thirty-seventh slice added the `N`-independent pathwise weight
bounds.  This slice uses them to pass the `N → ∞` limit through an integral against a fixed
finite path measure.  All new declarations close over `[propext, Classical.choice, Quot.sound]`
only.

* **Sampled weight and measurability (`ChapterWeightedPathMeasure`).**  `sampledStrangWeight`
  names the uniform-schedule weight sampled along a path.  If every coordinate
  `ω ↦ V(path ω t)` is measurable, `measurable_sampledStrangWeight` proves the sampled weight
  is measurable in `ω` for each `N`.
* **Dominated convergence.**  `tendsto_integral_sampledStrangWeight` assumes that almost every
  path in a fixed finite measure has `C²` potential `t ↦ V(path ω t)` on `uIcc 0 T` with a
  pathwise bounded second derivative, and that a common floor `m ≤ V(path ω t)` holds almost
  everywhere on `[0, T]`.  For bounded measurable `F`, dominated convergence gives
  `∫ sampledStrangWeight T V N (path ω) · F ω dμ → ∫ exp(−∫₀ᵀ V(path ω t) dt) · F ω dμ`.
* **Boundary.**  The path measure is fixed and finite; the free Mehler path law still changes
  with `N`, so the measure-valued transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the sampled weight, its
  measurability, and the integrated convergence with `#check`s added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on the three new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-15, thirty-ninth slice: normalized expectation convergence on a fixed path
space (H3).**  The thirty-eighth slice passed the `N → ∞` weight limit through an unnormalized
integral on a fixed finite path measure.  This slice divides by the weighted mass and proves
the corresponding normalized expectation limit.  The new declaration closes over
`[propext, Classical.choice, Quot.sound]` only.

* **Normalized limit (`ChapterWeightedPathMeasure`).**
  `tendsto_normalized_integral_sampledStrangWeight` applies the unnormalized convergence to
  both `F` and `1`, then uses `Tendsto.div`.  Under the same fixed-path-space assumptions and
  a positive limiting mass `0 < ∫ exp(−∫₀ᵀ V(path ω t) dt) dμ`, it proves
  `(∫ w_N · F dμ) / (∫ w_N dμ) → (∫ w_∞ · F dμ) / (∫ w_∞ dμ)`.
* **Boundary.**  The path measure is fixed and finite; the free Mehler path law still changes
  with `N`, so the measure-valued transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the normalized expectation
  convergence with a `#check` added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on `tendsto_normalized_integral_sampledStrangWeight` reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-15, fortieth slice: integrated convergence with an `N`-dependent bounded
observable (H3).**  The thirty-eighth slice passed the `N → ∞` weight limit through an
integral against a fixed finite path measure.  This slice allows the observable to depend on
the mesh, as a cylinder evaluation at a moving time slice does.  The new declaration closes
over `[propext, Classical.choice, Quot.sound]` only.

* **Moving observable (`ChapterWeightedPathMeasure`).**
  `tendsto_integral_sampledStrangWeight_of_tendsto` takes measurable `F N` with a common bound
  `|F N ω| ≤ C` and pointwise convergence `F N ω → f ω`.  Under the same sampled-path
  assumptions and pathwise floor `m`, dominated convergence gives
  `∫ w_N · F N dμ → ∫ exp(−∫₀ᵀ V(path ω t) dt) · f dμ`.
* **Boundary.**  The path measure is fixed and finite; the free Mehler path law still changes
  with `N`, so the measure-valued transfer, full positive-time reflection positivity, and the
  `Fields.Slabs` Gram bounds remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the moving-observable
  convergence with a `#check` added.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPathMeasure` succeeds
with the pre-existing unscoped-option warning only; `lake build Book.EuclideanMomentHierarchy`
succeeds.  `#print axioms` on `tendsto_integral_sampledStrangWeight_of_tendsto` reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-19, forty-first slice: measure-level continuum limit of a single
uniform-schedule coordinate (H3 / CF1 P0).**  The fortieth slice left P0's one-coordinate
convergence at the density level only.  This slice passes the density limit through bounded
compactly supported test functions and gives convergence of the coordinate measure itself.
All new declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **Density rewrite (`ChapterPathMeasureMarginal`).** `measurable_mehlerKernel_y` proves
  measurability of the kernel in its spatial argument, and
  `integral_withDensity_mehlerKernel` rewrites `∫ F d(volume.withDensity (ofReal K_ρ))` as
  `∫ K_ρ(y) F(y) dy`.
* **Uniform kernel ceiling.** `mehlerKernel_le_of_exp_bound` proves that if `0 < ρ ≤ c < 1`,
  then the Gaussian exponent is at most `0` and `mehlerKernel ρ x y ≤
  (√(π(1 − c²)))⁻¹`, uniformly in `x, y`.
* **Coordinate measure convergence.** `tendsto_uniform_eval_succ_integral` takes
  `T(k+1)/(k+1+d) → s > 0` and any bounded measurable `F` supported in `[−R, R]`, and proves
  `∫ F d(law_N) → ∫ F d(volume.withDensity (ofReal (mehlerHeatKernel s x)))` where `law_N` is
  the uniform-schedule coordinate-`k+1` law of `pathMeasure_uniform_eval_succ`.  Eventual
  `ρ_N = exp(−T(k+1)/(k+1+d)) ≤ exp(−s/2) < 1` gives the uniform ceiling; dominated
  convergence on the compact support of `F` then applies `tendsto_uniform_eval_succ_kernel`.
* **Boundary.**  This is still one coordinate at a time and free (no Strang weight): every
  finite time tuple, consistency of the cylinder laws, construction of the free continuum
  bridge measure, the interacting measure and positivity, and the `Fields.Slabs` Gram bounds
  remain open.
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the density rewrite, uniform
  ceiling and measure-level convergence with `#check`s added; `Work/EuclideanMomentAudit.lean`
  audits the four new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds
with pre-existing warnings only; `#print axioms` on the four new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-19, forty-second slice: joint law and measure-level limit of two
uniform-schedule coordinates (H3 / CF1 P0).**  The forty-first slice gave one coordinate.
This slice computes the joint law of two moving coordinates and passes the pair density
limit to bounded compactly supported test functions.  All new declarations close over
`[propext, Classical.choice, Quot.sound]` only.

* **Joint-last-slice step (`ChapterPathMeasureMarginal`).** `joint_endpoint_step` gives
  the joint law of the old endpoint and the new endpoint when one transition is appended
  to a finite endpoint law.  `joint_tracked_endpoint_step` generalizes this to any
  measurable tracked coordinate of the old path.
* **Two-slice path laws.** `pathMeasure_last_two_schedule` identifies the last two
  coordinates of `pathMeasure x ρ` as the two-slice Mehler density.  The convolution lemma
  `pair_density_step` appends one more Mehler kernel to a joint pair density by the
  semigroup law `lintegral_mehlerKernel_mul`.  Induction on the number of steps gives
  `pathMeasure_pair_const`, and dropping a trailing suffix gives
  `pathMeasure_uniform_pair`: on `k + 1 + (d + 1) + e` uniform steps, coordinates `k+1`
  and `k+1+(d+1)` have density `K_{ρ^(k+1)}` times `K_{ρ^(d+1)}` with
  `ρ = exp(−T/N)`.
* **Two-coordinate measure convergence.** `integral_withDensity_mehlerKernel_pair`
  rewrites a two-dimensional pair integral as a Lebesgue integral against the product
  density.  `tendsto_uniform_pair_integral` takes times
  `T(k+1)/N → s₁` and `T(k+1+(d+1))/N → s₂` with `0 < s₁ < s₂`, any bounded measurable
  `F` supported in `[−R, R] × [−R, R]`, and proves convergence of the pair test integral
  to the two-point continuum bridge law with density
  `K_{s₁}(x, y₁) K_{s₂−s₁}(y₁, y₂)`.  The proof uses the two kernel ceilings from
  `mehlerKernel_le_of_exp_bound`, dominated convergence on the compact box, and the
  pointwise parameter limit from `continuousAt_mehlerKernel`.
* **Boundary.** This covers two coordinates at a time and remains free (no Strang weight).
  Tuples of three or more times, consistency of the cylinder laws, construction of the free
  continuum bridge measure, the interacting measure and positivity, and the `Fields.Slabs`
  Gram bounds remain open.
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records the two-coordinate path law,
  density rewrite, and pair convergence with `#check`s added;
  `Work/EuclideanMomentAudit.lean` audits the ten new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy`
succeed; `#print axioms` on the ten new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-19, forty-third slice: finite-time continuum bridge laws and
last-coordinate consistency (H3 / CF1 P0).**  The forty-second slice handled two continuum
coordinates.  This slice defines the continuum bridge law for any finite number of ordered
times and proves that marginalizing the last time slice gives the law on the earlier slices.
All new declarations close over `[propext, Classical.choice, Quot.sound]` only.

* **Finite-time bridge law (`ChapterPathMeasureMarginal`).** `contBridgeDensity x t` is the
  product of the first Mehler heat kernel `mehlerHeatKernel (t 0) x (y 0)` and the consecutive
  bridge kernels `mehlerHeatKernel (t (i+1) − t i) (y i) (y (i+1))`. `contBridgeLaw x t`
  integrates this density against the product Lebesgue measure on `Fin (r+1) → ℝ`.  The
  auxiliary lemmas `continuous_mehlerHeatKernel_pair`, `contBridgeDensity_nonneg` and
  `measurable_contBridgeDensity` supply continuity, nonnegativity and measurability on
  strictly increasing positive times.
* **Last-coordinate splitting.** `contBridgeDensity_split_last` separates the final bridge
  kernel from the prefix density, and `piFinSuccAbove_symm_last_eq_snoc` identifies the
  inverse last-coordinate splitting with `Fin.snoc`.
* **Cylinder consistency.** `contBridgeLaw_marginal` proves that the pushforward of
  `contBridgeLaw x t` under `dropLast` equals the bridge law on the earlier slices.  The proof
  splits the base product measure at the last coordinate, integrates the final kernel to one
  by `mehlerKernel_lintegral`, and rewrites the remaining density with
  `contBridgeDensity_split_last`.
* **Boundary.** This gives finite-time continuum laws and consistency when dropping the last
  time slice.  Convergence of arbitrary finite tuple laws from the uniform schedule beyond
  pairs, consistency under dropping an interior or arbitrary subset of times, probability
  normalization of `contBridgeLaw`, and construction of the path-space free bridge measure
  remain open.
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records the finite-time bridge law,
  split lemma and consistency theorem with `#check`s added; `Work/EuclideanMomentAudit.lean`
  audits the eight new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy`
succeed; `#print axioms` on the eight new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-20, forty-fourth slice: bridge-law normalization and iterated
last-coordinate consistency (H3 / CF1 P0).**  This slice proves that the finite-time
continuum bridge law has total mass one and that dropping any number of final slices gives
the bridge law on the earlier slices.

* **Normalization (`ChapterPathMeasureMarginal`).** `contBridgeLaw_univ` proves
  `contBridgeLaw x t Set.univ = 1` for positive strictly increasing times.  The base case
  integrates the one-slice Mehler heat kernel to one with `mehlerKernel_lintegral`;
  the inductive step transfers total mass through `contBridgeLaw_marginal`.
* **Iterated consistency.** `contBridgeLaw_marginal_iter` composes last-coordinate
  consistency `d` times, so marginalizing away any number of final time slices leaves
  `contBridgeLaw` on the retained prefix.
* **Boundary.** Convergence of arbitrary finite tuple laws beyond pairs, consistency under
  dropping an interior or arbitrary subset of times, and construction of the path-space
  free bridge measure remain open.
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records the normalization and iterated
  consistency results with `#check`s added; `Work/EuclideanMomentAudit.lean` audits both new
  declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy`
succeed; `#print axioms` on the two new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.


**Landed 2026-12-20, forty-fifth slice: interior- and first-coordinate consistency for the
continuum bridge laws (H3 / CF1 P0).**  This slice removes the remaining single-coordinate
consistency gaps: deleting an interior time slice merges the two adjacent Mehler heat kernels,
and deleting the first time slice merges the starting kernel with the first bridge kernel.

* **Interior consistency (`ChapterPathMeasureMarginal`).** `contBridgeLaw_marginal_interior`
  proves that marginalizing away coordinate `j` of `contBridgeLaw x t` gives `contBridgeLaw`
  on the retained times.  The density split lemma
  `contBridgeDensity_piFinSuccAbove_interior` isolates the two adjacent kernels; the
  one-dimensional integral `lintegral_mehlerHeatKernel_mul` merges them by the heat-kernel
  semigroup law.  The split uses `Fin.prod_univ_succAbove` twice and checks the tail edge match
  through `Fin.succAbove`.
* **First-coordinate consistency.** `contBridgeLaw_marginal_zero` gives the analogous statement
  at coordinate `0`.  `contBridgeDensity_piFinSuccAbove_zero` isolates the starting kernel and
  the first bridge kernel; the same heat-kernel semigroup integral merges them into the kernel
  at the next time.
* **Boundary.** Convergence of arbitrary finite tuple laws beyond pairs, consistency under
  dropping an arbitrary subset of times (obtained by composing the last-, interior- and
  first-coordinate deletions), and construction of the path-space free bridge measure remain
  open.
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records the interior and first-coordinate
  consistency theorems with `#check`s added; `Work/EuclideanMomentAudit.lean` audits all new
  declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
`#print axioms` on the new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-20, forty-sixth slice: arbitrary-subset consistency for the continuum
bridge laws (H3 / CF1 P0).**  This slice removes the remaining single-subset gap in
consistency.  For every strictly monotone embedding `f : Fin (m + 1) → Fin (n + 1)`,
retaining the coordinates indexed by `f` and marginalizing away the others gives the
bridge law on the retained times.

* **Arbitrary-subset consistency (`ChapterPathMeasureMarginal`).**
  `contBridgeLaw_marginal_embed` proves
  `(contBridgeLaw x t).map (fun y i => y (f i)) = contBridgeLaw x (fun i => t (f i))`
  for `t : Fin (n + 1) → ℝ` with `0 < t 0` and `StrictMono t`.  The proof inducts on `n`.
  When `m < n`, it chooses one missing index `j`, applies the existing first, interior, or
  last single-coordinate marginal theorem at `j`, reindexes the remaining embedding through
  the order isomorphism `finSuccAboveOrderIso j`, and recurses.  When `m = n`, the embedding
  is the identity by `strictMono_fin_eq_id`.
* **Auxiliary order facts.** `strictMono_fin_val_ge` and `strictMono_fin_eq_id` show that a
  strictly monotone self-map of `Fin n` is the identity, using the reverse order symmetry
  `Fin.rev`.
* **Boundary.** Convergence of arbitrary finite tuple laws from the uniform schedule beyond
  pairs and construction of the path-space free bridge measure remain open.  The interacting
  measure and mass, transfer identity, and reflection positivity remain open (P1–P3).
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records arbitrary-subset consistency
  with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the three new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
`#print axioms` on the new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-20, forty-seventh slice: finite tuple laws for the uniform schedule
(H3 / CF1 P0).**  This slice extends the two-coordinate uniform-schedule law to every
finite ordered tuple and identifies it exactly with the continuum bridge law at scaled
times.

* **Tuple Mehler laws (`ChapterPathMeasureMarginal`).**
  `mehlerTupleDensity` and `mehlerTupleLaw` define the density and law of `r + 1` Mehler
  coordinates with parameters `a : Fin (r + 1) → ℝ`.  Its positivity, measurability, and
  density integral are `mehlerTupleDensity_pos`, `mehlerTupleDensity_nonneg`,
  `measurable_mehlerTupleDensity`, and `integral_withDensity_mehlerTuple`.
  `continuous_mehlerKernel_param` gives joint continuity of the Mehler kernel at fixed
  parameter `ρ` with `ρ² < 1`.
* **Appending one coordinate.**  `finSnocEquiv` identifies
  `(Fin r → ℝ) × ℝ` with `Fin (r + 1) → ℝ`; `mehlerTupleDensity_last` and
  `mehlerTupleDensity_piFinSuccAbove_last` split off the last coordinate;
  `mehlerTupleLaw_append` appends one Mehler kernel with parameter `c` to a tuple law.
  The pushforward lemmas `map_withDensity_comp`, `map_withDensity_leftInverse`,
  `map_withDensity_measurableEquiv`, and `map_swap_withDensity_prod` supply the measure
  identities for that step.
* **Bridge law as a tuple law.**  `contBridgeParams t` collects the heat-kernel
  parameters of `t`; `contBridgeDensity_eq_mehlerTupleDensity` and
  `contBridgeLaw_eq_mehlerTupleLaw` rewrite the continuum bridge law as
  `mehlerTupleLaw x (contBridgeParams t)`.  `contBridgeParams_sq_lt_one` and
  `contBridgeParams_snoc` check the parameter bound and the appended parameter;
  `contBridgeLaw_append` appends one heat kernel at the last time, and
  `contBridgeLaw_one_eq` identifies the one-slice law with the constant pushforward of the
  one-coordinate Mehler law.  `exp_neg_pow_eq` rewrites `(exp(−c))^m` as
  `exp(−(c m))`.
* **Uniform-schedule tuple marginal.**  `pathMeasure_uniform_tuple_marginal` proves that
  for `c > 0`, any `N`, and any strictly increasing `idx : Fin (r + 1) → ℕ` with
  `0 < idx 0` and `idx i ≤ N`, the pushforward of the uniform-schedule path measure along
  the coordinate selection is exactly
  `contBridgeLaw x (fun i => c * (idx i : ℝ))`.  The proof inducts on `N`, uses
  `pathMeasure_marginal` while the last index is below the endpoint, and uses
  `pathMeasure_last_const`, `contBridgeLaw_one_eq`, and `contBridgeLaw_append` at the
  endpoint.
* **Boundary.**  The measure-level passage as `N → ∞` at fixed continuum times, and
  construction of the path-space free bridge measure remain open.  The interacting measure
  and mass, transfer identity, and reflection positivity remain open (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the tuple laws and
  `pathMeasure_uniform_tuple_marginal` with `#check`s added; `Work/EuclideanMomentAudit.lean`
  audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
`#print axioms` on the new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-20, forty-eighth slice: fixed-time limits of finite uniform-schedule tuples
(H3 / CF1 P0).**  This slice passes from the exact finite-tuple marginal identity to the
measure-level limit at fixed continuum times.

* **Time-continuity inputs (`ChapterPathMeasureTupleLimit`).**
  `continuousOn_mehlerKernel_joint` proves joint continuity of the Mehler kernel in its
  parameter and both spatial coordinates on `ρ² < 1`.  `continuous_contBridgeParams` proves
  continuity of `contBridgeParams`, and `continuousOn_mehlerTupleDensity` proves joint
  continuity of the tuple Mehler density in its parameter vector and coordinates.
  `bridgeGap`, `contBridgeParams_eq_exp_neg_gap`, and `bridgeGap_pos` name the positive gap
  vector whose exponentials are the bridge parameters.
* **Box bound.**  `mehlerTupleDensity_le_of_bound` gives the product ceiling
  `∏ i, (√(π(1 − c i²)))⁻¹` for the tuple density when each parameter `a i` satisfies
  `0 < a i ≤ c i < 1`.
* **Time limit of bridge integrals.**  `tendsto_contBridgeLaw_integral` takes ordered time
  vectors `s n` converging coordinatewise to an ordered time vector `t`, and proves that
  integrals of every bounded measurable test function supported in a box against
  `contBridgeLaw x (s n)` converge to the integral against `contBridgeLaw x t`.  The proof
  uses dominated convergence with the box ceiling above.
* **Fixed-time tuple limit from the uniform schedule.**  `tendsto_uniform_tuple_integral`
  combines `pathMeasure_uniform_tuple_marginal` with `tendsto_contBridgeLaw_integral`.
  When `T * idx n i / N n → t i`, the selected tuple of the uniform-schedule path measure
  converges against every bounded measurable compactly supported test function to
  `contBridgeLaw x t`.
* **Boundary.**  Construction of the path-space free bridge measure remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the fixed-time limit theorems
  with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureTupleLimit` succeeds;
`lake build BookProof.OSReconstruction.ChapterPathMeasureMarginal Work.EuclideanMomentAudit
Book.EuclideanMomentHierarchy` pass; `#print axioms` on the new declarations reports
`[propext, Classical.choice, Quot.sound]` only.  The axiom ledger was not regenerated.

**Landed 2026-12-20, forty-ninth slice: countable-time free continuum bridge path measure
(H3 / CF1 P0).**  This slice constructs an actual path measure for the free continuum bridge
on a fixed strictly increasing sequence of positive times.

* **Initial law and transitions (`ChapterPathMeasureContinuum`).**
  `contBridgeStartLaw x t0` is the heat-kernel density from `x` at time `t0`;
  `contBridgeStartLaw_isProbability` proves it is a probability measure from
  `contBridgeLaw_one_eq` and `contBridgeLaw_univ`.  `contBridgeRho t n` is
  `exp (−(t (n + 1) − t n))`, with `contBridgeRho_sq_lt_one` and the Markov kernel
  `contBridgeStep` built from `mehlerStep`; `contBridgeStep_isMarkov` records its Markov
  property.
* **Countable-time bridge measure.**  `contBridgeSeqMeasure x t ht0 ht` applies
  Mathlib's Ionescu–Tulcea `trajMeasure` to the initial heat-kernel law and the continuum
  bridge transitions.  `contBridgeSeqMeasure_isProbability` proves it is a probability
  measure, and `contBridgeSeqMeasure_step` gives its one-step Markov identity.
* **Finite prefix marginals.**  `contBridgeLaw_split_last` splits the last coordinate of
  a finite-time continuum bridge law.  `contBridgeSeqMeasure_firstFin` then proves that for
  every `n`, pushing the countable-time bridge to its first `n + 1` coordinates gives
  `contBridgeLaw x (fun j : Fin (n + 1) => t j.val)`.
* **Boundary.**  The full continuum path measure on all positive times (the cycle
  `(0, T]` or all `ℝ`) remains open.  The interacting measure and mass, transfer identity,
  and reflection positivity remain open (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the countable-time bridge with
  `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureContinuum` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
the audit reports `[propext, Classical.choice, Quot.sound]` for the new declarations.  The
axiom ledger was not regenerated.

**Landed 2026-12-20, fiftieth slice: arbitrary finite-coordinate marginals of the
countable-time bridge (H3 / CF1 P0).**  This slice removes the prefix restriction on the
finite marginal identification.

* **Arbitrary coordinate selection (`ChapterPathMeasureContinuum`).**
  `contBridgeSeqMeasure_coord` takes any strictly increasing `idx : Fin (r + 1) → ℕ` and
  proves that pushing `contBridgeSeqMeasure` along `fun ω i => ω (idx i)` gives
  `contBridgeLaw x (fun i => t (idx i))`.  The proof factors through `firstFin N` at
  `N = idx (Fin.last r)` and applies `contBridgeLaw_marginal_embed` to the induced strict
  monotone embedding into `Fin (N + 1)`.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the arbitrary-coordinate
  marginal theorem with a `#check`; `Work/EuclideanMomentAudit.lean` audits it.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureContinuum` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
the audit reports `[propext, Classical.choice, Quot.sound]` for the new declaration.  The
axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-first slice: midpoint conditional kernels for dyadic bridge
refinement (H3 / CF1 P0).**  This slice supplies the conditional midpoint law needed to
insert dyadic time points into a continuum bridge.

* **Midpoint density (`ChapterPathMeasureDyadic`).**  `mehlerBridgeMidpointDensity s t u v z`
  is `K(s, u, z) * K(t, z, v) / K(s + t, u, v)`.  `mehlerBridgeMidpointDensity_pos` proves
  positivity, `continuous_mehlerBridgeMidpointDensity` and
  `measurable_mehlerBridgeMidpointDensity` give continuity and measurability,
  `integrable_mehlerBridgeMidpointDensity` proves integrability, and
  `integral_mehlerBridgeMidpointDensity` proves unit integral from
  `mehlerHeatKernel_comp`.  `mehlerBridgeMidpointMeasure` is the resulting probability
  measure (`mehlerBridgeMidpointMeasure_isProbability`).
* **Three-slice split.**  `pairTimes`, `tripleTimes`, `pairValues`, and `tripleValues` name
  the two- and three-point coordinate vectors.  `contBridgeDensity_midpoint_split` proves
  that the three-time bridge density equals the two-endpoint bridge density times the
  midpoint density.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the midpoint density and
  three-slice split with `#check`s; `Work/EuclideanMomentAudit.lean` audits the new
  declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
the audit reports `[propext, Classical.choice, Quot.sound]` for the new declarations.  The
axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-second slice: midpoint refinement identity and conditional kernel
(H3 / CF1 P0).**  This slice turns the midpoint density into a Markov kernel and proves that
inserting a midpoint gives the three-time continuum bridge.

* **Conditional midpoint kernel (`ChapterPathMeasureDyadic`).**
  `continuous_mehlerBridgeMidpointDensity_uncurry` proves joint continuity of the midpoint
  density in both endpoint values and the middle value.  `mehlerBridgeMidpointKernel s t hs ht`
  is the kernel on endpoint pairs `(u, v)` with midpoint law density
  `mehlerBridgeMidpointDensity s t u v z`; `mehlerBridgeMidpointKernel_isMarkov` proves it is
  a Markov kernel.
* **Coordinate rearrangement.**  `fin3OptionEquiv`, `triplePairEquiv`,
  `triplePairEquiv_apply`, and `triplePairEquiv_symm_apply` rearrange a triple into the pair
  of outer endpoints and the middle value.  `map_triplePairEquiv_pi_volume` proves that this
  rearrangement maps three independent Lebesgue coordinates to the product of two independent
  Lebesgue coordinates and one Lebesgue coordinate.
* **Refinement identities.**  `contBridgeLaw_refine_midpoint` proves that for ordered times
  `a < b < c`, the rearranged three-time bridge law is the two-time bridge law at `a, c`
  times the midpoint density.  `contBridgeLaw_refine_midpoint_kernel` rewrites this in kernel
  form: composing the endpoint bridge law with `mehlerBridgeMidpointKernel` and pushing back to
  the ordered triple gives `contBridgeLaw` at the three times.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the midpoint kernel and
  refinement identities with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new
  declarations.

**Verification.**  `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit` and `lake build Book.EuclideanMomentHierarchy` pass;
the audit reports `[propext, Classical.choice, Quot.sound]` for the new declarations.  The
axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-third slice: finite-level dyadic grid bridge measures and
refinement consistency (H3 / CF1 P0).**  This slice defines the dyadic time grid between
two ordered positive times and constructs its finite bridge laws.

* **Dyadic times (`ChapterPathMeasureDyadic`).**  `dyadicTimes a c N` is
  `a + (c - a) * k / 2 ^ N` on `Fin (2 ^ N + 1)`.  `dyadicTimes_zero` and
  `dyadicTimes_last` identify the endpoints, and `dyadicTimes_strictMono` proves the grid
  increases strictly when `a < c`.
* **Even embedding and midpoints.**  `dyadicEvenEmbedding N` keeps the even vertices of the
  level-`N + 1` grid, with `dyadicEvenEmbedding_strictMono` and `dyadicTimes_even` proving
  that it preserves order and gives the level-`N` times.  `dyadicMidIndex` names each odd
  level-`N + 1` vertex, and `dyadicTimes_midpoint` proves it is the midpoint of its two
  neighbouring level-`N` vertices.
* **Dyadic bridge laws and consistency.**  `dyadicBridgeMeasure x a c N` is `contBridgeLaw`
  on the level-`N` dyadic grid, and `dyadicBridgeMeasure_isProbability` proves it is a
  probability measure.  `dyadicBridgeMeasure_refine` proves that restricting the
  level-`N + 1` law to the even vertices recovers the level-`N` law.  The full continuum
  path measure on all positive times remains open; the interacting measure and mass,
  transfer identity, and reflection positivity remain open (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the dyadic grid measures with
  `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.**  `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger was
not regenerated.

**Landed 2026-12-20, fifty-fourth slice: dyadic level-shift and subinterval consistency
(H3 / CF1 P0).**  This slice proves that the dyadic grid bridge laws are consistent under
coarser-refinement restriction and under restriction to dyadic subintervals.

* **Level-shift embedding (`ChapterPathMeasureDyadic`).**  `dyadicGridEmbedding N d` embeds
  the level-`N` index set into the level-`N + d` index set as `2 ^ d * k`.  It is strictly
  monotone (`dyadicGridEmbedding_strictMono`), and `dyadicTimes_shift` proves that the
  embedded vertices have the level-`N` times.
* **Level refinement consistency.**  `dyadicBridgeMeasure_refine_le` states that pushing
  the level-`N + d` bridge law forward along the level-shift embedding recovers
  `dyadicBridgeMeasure x a c N`.  This generalizes the single-step
  `dyadicBridgeMeasure_refine` to any refinement depth `d`.
* **Subinterval embedding and consistency.**  For level-`N` vertices `i < j`,
  `dyadicSubEmbedding N d i j` places the level-`d` grid of `[t_i, t_j]` inside the
  level-`N + d` grid between `a` and `c`.  It is strictly monotone, and `dyadicTimes_sub`
  identifies the embedded times with the subinterval dyadic times.  The theorem
  `dyadicBridgeMeasure_subinterval` proves that restricting the level-`N + d` law on
  `[a, c]` to this subinterval grid recovers the dyadic bridge law on that subinterval.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.** `Book/EuclideanMomentHierarchy.lean` records the level-shift and
  subinterval consistency theorems with `#check`s added; `Work/EuclideanMomentAudit.lean`
  audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-fifth slice: level-independent dyadic cylinder laws
(H3 / CF1 P0).**  This slice defines the bridge law on finite ordered tuples of dyadic
vertices and proves that it is independent of the grid level.

* **Common-level embedding (`ChapterPathMeasureDyadic`).**  `dyadicGridEmbeddingLe d M hd`
  embeds the level-`d` grid into the level-`M` grid when `d ≤ M`; it is strictly monotone
  (`dyadicGridEmbeddingLe_strictMono`), and `dyadicTimes_shift_le` preserves the time values.
  `dyadicTimes_injective` and `dyadicIndex_eq_at_commonLevel` show that equal dyadic times
  have equal indices at a common upper level.
* **Dyadic cylinder laws.**  `dyadicCylinderLaw x a c d m f` is `contBridgeLaw` on a finite
  ordered tuple of level-`d` dyadic vertices.  `dyadicCylinderLaw_eq_of_embed` proves that
  refining every vertex to a higher common level leaves the law unchanged, and
  `dyadicCylinderLaw_eq` proves that two representations of the same dyadic times at
  different levels have the same law.
* **Dyadic time set.**  `dyadicTimeSet a c` is the set of all dyadic grid times between `a`
  and `c`; `dyadicTimeSet_mem` records grid membership and `dyadicTimeSet_countable` proves
  countability.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the dyadic cylinder laws and
  countability with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new
  declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-sixth slice: bridge laws on finite sets of dyadic times
(H3 / CF1 P0).**  This slice defines the bridge law on sorted finite dyadic subsets.

* **Dyadic times lie in the interval (`ChapterPathMeasureDyadic`).**  `dyadicTimes_mem_Icc`
  proves that every dyadic grid time lies in `[a, c]` when `a < c`, and
  `dyadicTimeSet_subset_Icc` records the set-level inclusion.
* **Finite-set bridge laws.**  `dyadicFinsetLaw x a c S m hcard` is `contBridgeLaw` on the
  sorted times of a finite set `S` with `S.card = m + 1`.  `dyadicFinsetLaw_isProbability`
  proves it is a probability measure when `S` consists of dyadic times.  The theorem
  `dyadicFinsetLaw_eq_dyadicCylinderLaw` proves that a strictly increasing dyadic tuple with
  range `S` gives the same law.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the finite-set bridge laws
  with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-seventh slice: finite-set marginal consistency
(H3 / CF1 P0).**  This slice proves that the finite-set dyadic bridge laws are consistent
under inclusion of finite sets.

* **Sorted subset embedding (`ChapterPathMeasureDyadic`).**  For finite sets `S ⊆ T` with
  fixed cardinalities, `dyadicSubsetEmbedding` is the order-preserving embedding of the
  sorted `S`-indices into the sorted `T`-indices.  `dyadicSubsetEmbedding_strictMono`
  proves it is strictly monotone, and `orderEmbOfFin_dyadicSubsetEmbedding` proves that it
  sends each sorted `S`-time to its position in the sorted `T`-times.
* **Marginal consistency.**  `dyadicFinsetLaw_marginal` proves that restricting the bridge
  law on `T` to the `S`-coordinates along `dyadicSubsetEmbedding` gives the bridge law on
  `S`, provided `T` consists of dyadic times.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records finite-set marginal
  consistency with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new
  declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-eighth slice: measures on finite subsets of dyadic times
(H3 / CF1 P0).**  This slice packages the sorted finite-set bridge laws as measures indexed
by finite subsets of the dyadic time set.

* **Dyadic index type and finite-subset measure (`ChapterPathMeasureDyadic`).**
  `DyadicTimeIndex a c` is the subtype of dyadic times in `[a, c]`.  `dyadicProjMeasure x a c
  J` is a measure on the product `J → ℝ` over a finite subset `J`: for nonempty `J` it is
  `contBridgeLaw` on the sorted times, reindexed to `J` by `orderIsoOfFin`; for empty `J` it
  is the Dirac measure at the unique empty-product point.
* **Probability property.**  `dyadicProjMeasure_isProbability` proves that every
  finite-subset measure is a probability measure when `a` is positive and `a < c`.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the finite-subset measures
  with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, fifty-ninth slice: projective consistency of the finite-subset dyadic
measures (H3 / CF1 P0).**  This slice proves that the finite-subset dyadic measures form a
projective family.

* **Projective family (`ChapterPathMeasureDyadic`).**  `dyadicProjMeasure_projective` proves
  `MeasureTheory.IsProjectiveMeasureFamily (dyadicProjMeasure x a c)`: for finite dyadic
  sets `J ⊆ I`, the restriction of `dyadicProjMeasure x a c I` to the `J`-coordinates is
  `dyadicProjMeasure x a c J`.  The nonempty case transports the finite-set marginal
  identity through the sorted enumerations; the empty case uses that every probability
  measure on the empty-product singleton is its Dirac measure.
* **Auxiliary lemmas.**  `orderEmbOfFin_orderIsoOfFin_symm` relates the sorted embedding
  and the finite-set order isomorphism, and `measure_eq_dirac_of_subsingleton` proves every
  probability measure on a nonempty subsingleton space is a Dirac measure.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records projective consistency with
  `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, sixtieth slice: finite-subset dyadic measures as finite-level grid
marginals (H3 / CF1 P0).**  This slice connects the finite-subset dyadic measures to the
finite-level dyadic grid measures.

* **Explicit grid marginal (`ChapterPathMeasureDyadic`).**
  `dyadicProjMeasure_eq_grid_marginal_of` proves that if an order-preserving selection
  `g : J → Fin (2 ^ N + 1)` matches the dyadic times of a nonempty finite set `J`, then
  pushing `dyadicBridgeMeasure x a c N` along `g` gives `dyadicProjMeasure x a c J`.
  The proof applies `contBridgeLaw_marginal_embed` along the sorted enumeration of `J`.
* **Existence of a common level.**  `dyadicProjMeasure_exists_grid_marginal` proves that
  every finite set `J` of dyadic times admits a level `N` and such a selection `g`, by
  taking the maximum of the dyadic levels of its elements and embedding each element's
  grid index into level `N`.  The empty set uses level `0` and the empty selection.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note.**  `Book/EuclideanMomentHierarchy.lean` records the grid-marginal results
  with `#check`s added; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the
audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.
The axiom ledger was not regenerated.

**Landed 2026-12-20, sixty-first slice: cylinder content of the dyadic projective family
(H3 / CF1 P0).**  This slice builds the additive cylinder content generated by the
finite-subset dyadic family and evaluates it on finite-level grids.

* **Content (`ChapterPathMeasureDyadic`).**  `dyadicProjContent` is Mathlib's
  `projectiveFamilyContent` for `dyadicProjMeasure_projective`.  It is an additive content
  on measurable cylinders in `DyadicTimeIndex a c → ℝ`.
* **Cylinder values.**  `dyadicProjContent_cylinder` gives the finite-subset measure on
  every cylinder; `dyadicProjContent_congr` shows the value does not depend on the cylinder
  representation; `dyadicProjContent_empty` and `dyadicProjContent_univ` give values `0`
  and `1`.
* **Additivity and bounds.**  `dyadicProjContent_union` is finite additivity on disjoint
  cylinders, `dyadicProjContent_mono` is monotonicity, and `dyadicProjContent_iUnion_le` is
  countable subadditivity on finite unions.
* **Grid evaluation.**  `dyadicProjContent_cylinder_grid` evaluates a cylinder as a
  finite-level grid event for an explicit order-preserving selection, and
  `dyadicProjContent_cylinder_exists_grid` supplies a level and selection for every finite
  set of times.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the content
  results with `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.

**Landed 2026-12-20, sixty-second slice: countable additivity on cylinders over a fixed finite
dyadic set (H3 / CF1 P0).**  This slice proves the countable measure properties of the dyadic
cylinder content on cylinders over one fixed finite set of times.

* **Union of cylinders (`ChapterPathMeasureDyadic`).**  `dyadicCylinder_iUnion` proves that a
  countable union of cylinders over one finite set `I` is the cylinder over the union of the
  underlying events.
* **Countable additivity.**  `dyadicProjContent_cylinder_iUnion_disjoint` proves countable
  additivity of the content for pairwise disjoint measurable events on `I`, and
  `dyadicProjContent_cylinder_iUnion_le` proves countable subadditivity for arbitrary countable
  families.
* **Continuity.**  `dyadicProjContent_cylinder_iUnion_of_monotone` proves continuity from below
  for increasing events, and `dyadicProjContent_cylinder_iInter_of_antitone` proves continuity
  from above for decreasing events.  Both follow from the finite-subset measure and the
  corresponding measure-continuity theorem.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the countable-content
  results with `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.

**Landed 2026-12-29, sixty-third slice: basic content properties and common finite support
(H3 / CF1 P0).**  This slice proves finiteness and complement/difference additivity of the
dyadic cylinder content, and extends countable additivity to cylinders supported in one
common finite dyadic set.

* **Finiteness and bounds (`ChapterPathMeasureDyadic`).**  `dyadicProjContent_ne_top` proves
  every measurable cylinder has finite content, and `dyadicProjContent_le_one` bounds every
  content by one.
* **Complement and difference.**  `dyadicProjContent_compl` gives
  `content s + content sᶜ = 1`, and `dyadicProjContent_diff_add` gives
  `content (s \ t) + content t = content s` for cylinders with `t ⊆ s`.
* **Support normalization.**  `cylinder_subset_support` rewrites a cylinder over a finite
  set `J` as a cylinder over any larger finite set `I` with the pulled-back event, and
  `dyadicProjContent_cylinder_subset_support` preserves its content.  The helper
  `disjoint_sets_of_disjoint_cylinder_I` transfers disjointness of cylinders back to their
  events on `I`.
* **Common finite support.**  `dyadicProjContent_iUnion_eq_tsum_of_subset_support` proves
  countable additivity for pairwise disjoint measurable cylinders whose individual finite
  sets need only be subsets of one common finite set `I`.
* **Boundary.**  The full continuum path measure on all positive times remains open.  The
  interacting measure and mass, transfer identity, and reflection positivity remain open
  (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the content results
  with `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.

**Landed 2026-12-29, sixty-fourth slice: common-support continuity and projective-limit
uniqueness (H3 / CF1 P0).**  This slice extends continuity from below and above to common
finite support and packages the projective-limit condition for the dyadic path space.

* **Common-support continuity (`ChapterPathMeasureDyadic`).**
  `dyadicCylinder_iInter` turns a countable intersection of cylinders over one finite set
  into the cylinder of the intersected events.  `subset_of_cylinder_subset_I` transfers
  inclusion of cylinders back to their events.  With these,
  `dyadicProjContent_iUnion_of_monotone_of_subset_support` and
  `dyadicProjContent_iInter_of_antitone_of_subset_support` prove continuity from below and
  from above for monotone families of cylinders whose finite sets are all subsets of one
  common finite set.
* **Dyadic path measures.**  `IsDyadicPathMeasure` says that a measure on the full dyadic
  path space has the finite-subset dyadic family as its marginals.  Such a measure is a
  probability measure (`IsDyadicPathMeasure.isProbabilityMeasure`), agrees with
  `dyadicProjContent` on every measurable cylinder
  (`IsDyadicPathMeasure.measure_eq_content`), and is unique
  (`dyadicPathMeasure_unique`).
* **Boundary.**  The full continuum path measure on all positive times remains open: the
  uniqueness statement applies once existence is proved.  The interacting measure and mass,
  transfer identity, and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results
  with `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.

**Landed 2026-12-29, sixty-fifth slice: compact cylinders and existence of the dyadic path
measure (H3 / CF1 P0).**  This slice proves continuity of the cylinder content at the empty
set and constructs a measure on the full dyadic path space with the finite-subset dyadic
marginals by Carathéodory extension.

* **Compact cylinders (`ChapterPathMeasureDyadic`).**
  `nonempty_iInter_of_compact_cylinder` proves the finite-intersection property for a
  decreasing sequence of compact cylinders, and `exists_compact_cylinder_iInter_finset`
  shows that every finite intersection of compact cylinders is a compact cylinder over the
  union of their supports.
* **Continuity at the empty set.**  `dyadicProjContent_tendsto_zero` proves that a decreasing
  sequence of measurable cylinders with empty intersection has content tending to zero.  The
  proof approximates each cylinder from inside by a compact cylinder using inner regularity
  of the finite-subset dyadic measure, then uses the compact-cylinder intersection property.
* **Carathéodory extension.**  `dyadicProjContent_isSigmaSubadditive` proves σ-subadditivity
  of the dyadic cylinder content.  The Carathéodory measure `dyadicPathMeasure` has the
  finite-subset dyadic family as its marginals
  (`dyadicPathMeasure_isDyadicPathMeasure`), so a dyadic path measure exists
  (`dyadicPathMeasure_exists`) and is a probability measure (by
  `IsDyadicPathMeasure.isProbabilityMeasure`).
* **Boundary.**  The continuum path measure on all positive times remains open; this slice
  constructs the measure on the dyadic time set in `[a, c]`.  The interacting measure and
  mass, transfer identity, and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.


**Landed 2026-12-29, sixty-sixth slice: free continuum bridge measure on all positive times
(H3 / CF1 P0).**  This slice generalizes the cylinder-content argument to an arbitrary
projective family of finite-product probability measures and constructs the free continuum
bridge measure on all positive times.

* **Generic projective-family content (`ChapterPathMeasureDyadic`).**
  `projectiveFamilyContent_tendsto_zero` proves continuity at the empty set for the cylinder
  content of any projective family of probability measures on finite products, and
  `projectiveFamilyContent_isSigmaSubadditive` gives σ-subadditivity.  `projectiveFamilyMeasure`
  is the resulting Carathéodory measure, and `projectiveFamilyMeasure_isProjectiveLimit`
  identifies its finite-set marginals.
* **Positive times.**  `PositiveTime` is the type of positive real times.  `positiveProjMeasure`
  is the sorted continuum bridge law on each finite subset of positive times;
  `positiveProjMeasure_isProbability` and `positiveProjMeasure_projective` show it is a
  projective family of probability measures.
* **The path measure.**  `positivePathMeasure` is the free continuum bridge measure on
  `PositiveTime → ℝ`.  It is a probability measure
  (`positivePathMeasure_isProbability`), its cylinder values are the positive-time bridge
  measures (`positivePathMeasure_cylinder`,
  `positivePathMeasure_isProjectiveLimit`), it is unique
  (`positivePathMeasure_unique`), and it exists (`positivePathMeasure_exists`).  This closes
  the construction of the free continuum bridge measure on all positive times.
* **Boundary.**  The interacting weighted measure and mass, the transfer identity, and
  reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterPathMeasureDyadic` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.


**Landed 2026-12-29, sixty-seventh slice: Strang-weighted positive-time path measures
(H3 / CF1 P1).**  This slice attaches the finite-slice uniform-schedule Strang weight to the
free continuum bridge measure on all positive times and proves its basic mass bounds.

* **Grid sampling (`ChapterWeightedPositivePathMeasure`).**  `gridTime` is the `k`-th positive
  grid time `T * (k + 1) / N` in `(0, T]`, and `gridPath` combines the fixed initial value `x`
  at time `0` with the path values at those grid times.  `measurable_gridPath_apply` gives
  coordinate measurability.  `sampledGridWeight` is the Strang weight sampled on this grid,
  and `measurable_sampledGridWeight` proves it is measurable for measurable potentials.
* **Weighted positive-time measure.**  `weightedPositivePathMeasure` is `positivePathMeasure x`
  reweighted by the sampled grid weight.  For a potential bounded below by `m`, its total mass
  is at most `exp(-T m)` (`weightedPositivePathMeasure_univ_le`); for a potential bounded above
  by `M`, it is at least `exp(-T M)` (`weightedPositivePathMeasure_univ_ge`).  Thus the
  measure is finite (`weightedPositivePathMeasure_isFiniteMeasure`) and, for a bounded
  potential, has strictly positive total mass (`weightedPositivePathMeasure_univ_pos`).  For
  the zero potential it equals the free bridge measure
  (`weightedPositivePathMeasure_zero`).
* **Boundary.**  The `N → ∞` convergence of the total mass and of cylinder integrals, the
  interacting transfer identity, and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, sixty-eighth slice: grid factorization, monotonicity, and the constant
potential law for the weighted positive-time measure (H3 / CF1 P1).**  This slice packages
the uniform grid values as a finite tuple, factors the sampled Strang weight through that
tuple, and proves monotonicity and the exact constant-potential law.

* **Grid tuple and weight factorization (`ChapterWeightedPositivePathMeasure`).**  `gridTuple`
  is the tuple `(x, ω(T/N), ..., ω(T))` on `Fin (N + 1) → ℝ`, with `gridTuple_zero`,
  `gridTuple_succ`, and `measurable_gridTuple`.  `gridPath` is `pathToSeq` of this tuple
  (`gridPath_eq_pathToSeq_gridTuple`), so `sampledGridWeight` factors as `gridWeight`
  (`sampledGridWeight_eq_gridWeight_comp`, `measurable_gridWeight`).
* **Grid pushforward and integral identity.**  `weightedPositivePathMeasure_map_gridTuple`
  proves that pushing the weighted positive-time measure to the grid tuple gives the free
  bridge pushforward reweighted by `gridWeight`.  `weightedPositivePathMeasure_integral_gridTuple`
  transfers grid-observable integrals to that weighted pushforward.
* **Monotonicity and constant potential.**  `strangWeight_antitone` and
  `weightedPositivePathMeasure_antitone` show that the weight and the weighted measure are
  antitone in the potential.  For a constant potential `c`, `sampledGridWeight_const`,
  `weightedPositivePathMeasure_const`, and `weightedPositivePathMeasure_const_univ` give the
  exact law: the free bridge measure scaled by `exp(-(T * c))`, with total mass
  `exp(-(T * c))`.
* **Boundary.**  The identification of the grid pushforward with the finite-slice uniform
  `pathMeasure`, the `N → ∞` convergence of the total mass and cylinder integrals, the
  interacting transfer identity, and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, sixty-ninth slice: grid pushforward is the finite-slice uniform path
measure (H3 / CF1 P1).**  This slice identifies the grid pushforward of `positivePathMeasure`
with the finite-slice uniform-schedule `pathMeasure`.

* **Grid set and marginal (`ChapterWeightedPositivePathMeasure`).**  `gridSet` is the finite set
  of positive grid times, with `gridTime_val`, `gridTime_strictMono`, `gridSet_card`,
  `gridTime_mem_gridSet`, and `gridOrderEmbOfFin`.  `map_gridTimes_positivePathMeasure`
  computes the positive-time grid marginal of `positivePathMeasure x` as the continuum bridge
  law on the uniform grid.
* **Support uniqueness.**  `splitZeroEquiv` splits a finite path into its starting coordinate
  and its tail.  `measure_eq_of_zero_eq_and_tail_eq` shows that two measures supported on
  `z 0 = x` with the same tail marginal are equal.
* **Grid pushforward.**  `map_gridTuple_positivePathMeasure` proves
  `(positivePathMeasure x).map (gridTuple x T h N) = pathMeasure x (fun _ : Fin N =>
  exp(-(T / N)))`, using the grid marginal, the uniform tuple marginal
  `pathMeasure_uniform_tuple_marginal`, and support uniqueness.
* **Boundary.**  The `N → ∞` convergence of the total mass and cylinder integrals, the
  interacting transfer identity, and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, seventieth slice: weighted grid pushforward over the uniform finite-slice
path measure (H3 / CF1 P1).**  This slice rewrites the weighted grid pushforward in terms of
the uniform finite-slice `pathMeasure` and identifies the total mass with the Strang partition
integral.

* **Weighted grid pushforward (`ChapterWeightedPositivePathMeasure`).**
  `weightedPositivePathMeasure_map_gridTuple_pathMeasure` combines the grid pushforward with
  `map_gridTuple_positivePathMeasure`: pushing `weightedPositivePathMeasure` to the grid tuple
  equals the uniform finite-slice `pathMeasure` with density `gridWeight`.
* **Grid-observable integrals.**  `weightedPositivePathMeasure_integral_gridTuple_pathMeasure`
  writes such integrals as `gridWeight`-weighted `pathMeasure` integrals, and
  `weightedPositivePathMeasure_normalized_gridTuple_pathMeasure` writes the normalized grid
  expectation as a ratio of finite-slice integrals.
* **Partition mass.**  `weightedPositivePathMeasure_univ_eq_pathMeasure` and
  `weightedPositivePathMeasure_real_univ_eq_pathMeasure` identify the total mass of
  `weightedPositivePathMeasure` with the finite-slice Strang partition integral; for a
  bounded potential `gridWeight_partition_pos` shows this integral is strictly positive.
* **Boundary.**  The `N → ∞` convergence of the total mass and cylinder integrals, the
  interacting transfer identity, and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, seventy-first slice: density integral identity and conditional `N → ∞`
convergence for the weighted positive-time measure (H3 / CF1 P1).**  This slice passes the
`N → ∞` limit through bounded observables and the total mass under an almost-sure
convergence hypothesis on the sampled grid weights.

* **Density integral identity (`ChapterWeightedPositivePathMeasure`).**
  `weightedPositivePathMeasure_integral_eq` writes the integral of a measurable observable
  against `weightedPositivePathMeasure` as a `sampledGridWeight`-weighted integral against
  `positivePathMeasure`.  `sampledGridWeight_nonneg` and
  `sampledGridWeight_le_exp_floor` give pointwise nonnegativity and the uniform-in-`N`
  domination bound `exp(-(T * m))` from a floor `m`.
* **Conditional convergence.**  `weightedPositivePathMeasure_integral_tendsto` proves
  convergence of bounded measurable observables to the limiting-weight integral when the
  sampled grid weights converge almost surely.  `weightedPositivePathMeasure_real_univ_tendsto`
  gives the matching convergence of the real total mass, and
  `weightedPositivePathMeasure_normalized_integral_tendsto` gives convergence of normalized
  expectations when the limiting weight has positive total mass.
* **Boundary.**  An almost-sure limit weight for the positive-time bridge measure is not yet
  constructed; the transfer identity and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, seventy-second slice: continuous-path trapezoidal convergence and the
explicit continuum limit weight (H3 / CF1 P1).**  This slice replaces the abstract limit
weight in the slice-71 convergence theorems by the explicit continuum weight
`exp(-∫₀ᵀ V(ω(t)) dt)` and proves the sampled grid weight converges to it along every path
whose extended potential is continuous on `[0, T]`.

* **Path extension and grid factorization (`ChapterWeightedPositivePathMeasure`).**
  `pathValue` extends a positive-time path to all real times by the initial value `x` at
  `t ≤ 0` (`pathValue_of_pos`, `pathValue_nonpos`).  `gridPath` agrees with this extension on
  the grid (`gridPath_eq_pathValue`), so `sampledGridWeight` is the uniform Strang weight of
  the extended path (`sampledGridWeight_eq_strangWeight_pathValue`).
* **Trapezoidal convergence.**  `abs_trapezoidal_error_one_le` bounds the one-step error on a
  subinterval by `2 * (b - a) * η` when the potential stays within `η` of its left endpoint.
  `tendsto_trapezoidal_integral_of_continuousOn` proves the trapezoidal rule converges to the
  interval integral for continuous functions on `[0, T]`.
* **Continuum limit weight.**  `continuumGridAction` is the action integral
  `∫₀ᵀ V(ω(t)) dt` and `continuumGridWeight` is `exp(-continuumGridAction)`.
  `tendsto_sampledGridWeight_of_continuousOn` proves the sampled grid weight converges to
  `continuumGridWeight` along a path with continuous extended potential, and
  `ae_tendsto_sampledGridWeight_of_continuousOn` upgrades this to almost-sure convergence.
* **Continuity-conditional convergence.**  The slice-71 theorems instantiate with this explicit
  weight: `weightedPositivePathMeasure_integral_tendsto_of_continuousOn`,
  `weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn`, and
  `weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn` give convergence of
  bounded observable integrals, the real total mass, and normalized expectations under
  almost-sure continuity of the extended potential.
* **Boundary.**  Almost-sure path continuity for `positivePathMeasure x` is not yet proved, and
  the transfer identity and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, seventy-third slice: cylinder-observable identity and conditional cylinder
convergence for the weighted positive-time measure (H3 / CF1 P1).**  This slice names the
finite-time cylinder integrals of P1 explicitly and proves their integral identity and
conditional `N → ∞` convergence.

* **Cylinder observables (`ChapterWeightedPositivePathMeasure`).**  `cylinderObservable I f`
  evaluates a function `f` of the path values on a finite positive-time set `I`.
  `measurable_cylinderObservable` proves measurability and `cylinderObservable_bounded` gives
  the uniform bound.
* **Finite-subset integral identity.**  `integral_cylinderObservable_positivePathMeasure`
  identifies the expectation of a cylinder observable under `positivePathMeasure x` with its
  integral against the finite-subset bridge measure `positiveProjMeasure x I`, using the
  projective-limit marginal and `integral_map`.
* **Conditional cylinder convergence.**  `weightedPositivePathMeasure_cylinder_integral_tendsto_of_continuousOn`
  proves convergence of weighted cylinder integrals to the `continuumGridWeight`-weighted
  integral.  `weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn` gives
  convergence of the normalized cylinder expectations when the limiting total mass is
  positive.
* **Boundary.**  Almost-sure path continuity for `positivePathMeasure x`, the transfer identity,
  and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Landed 2026-12-29, seventy-fourth slice: continuum mass bounds and unconditional normalized
convergence for the weighted positive-time measure (H3 / CF1 P1).**  This slice bounds the
continuum total mass for a bounded potential and removes the extra positivity hypothesis from
the normalized convergence theorems.

* **Mass bounds (`ChapterWeightedPositivePathMeasure`).**  `weightedPositivePathMeasure_real_univ_le`
  and `weightedPositivePathMeasure_real_univ_ge` convert the finite-slice mass bounds to real
  bounds `exp(-T * M) ≤ μ.real univ ≤ exp(-T * m)` for `m ≤ V ≤ M`.
* **Continuum weight bounds.**  `sampledGridWeight_ge_exp_ceil` gives the matching lower bound
  for the sampled weight, and `continuumGridWeight_bounds_of_continuousOn` transfers both bounds
  to the continuum weight `exp(-∫₀ᵀ V)` along a path with continuous extended potential.
* **Continuum mass interval and positivity.**  `integral_continuumGridWeight_bounds_of_continuousOn`
  proves the limiting total mass lies in `[exp(-T * M), exp(-T * m)]`, and
  `integral_continuumGridWeight_pos_of_continuousOn` proves it is strictly positive.
* **Normalized convergence without a positivity hypothesis.**
  `weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn_bounded` and
  `weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded` discharge
  the `hZ` hypothesis of the slice-72/73 normalized convergence theorems under `m ≤ V ≤ M`.
* **Boundary.**  Almost-sure path continuity for `positivePathMeasure x`, the transfer identity,
  and reflection positivity remain open (P1–P3).
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure`
succeeds; `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit
reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom
ledger was not regenerated.


**Supplementary 2026-12-30 record: constant-potential P1 limit in the merged weighted positive-time module (H3 / CF1 P1).** The `ChapterWeightedPositivePathMeasure` module now also closes the first unconditional case of the P1 `N → ∞` limit for a constant potential.

* **Restored module (`ChapterWeightedPositivePathMeasure`).** The source provides the grid-time and grid-tuple API, grid pushforward and uniform finite-slice marginal identities, density-integral identities, mass bounds, cylinder observables, and the continuity-conditional convergence theorems used by the H3 P1 book note and audit.
* **Constant potential limit.** `continuumGridWeight_const` and `tendsto_sampledGridWeight_const` identify the continuum limit weight for a constant potential. `weightedPositivePathMeasure_const_real_univ_tendsto`, `weightedPositivePathMeasure_const_integral_tendsto`, and `weightedPositivePathMeasure_const_normalized_tendsto` give unconditional convergence of total mass, weighted integrals of every observable, and normalized expectations for a constant potential.
* **Boundary.** The general potential still needs the almost-sure continuity input for `positivePathMeasure x`; the transfer identity (P2) and reflection positivity with slab Gram bounds (P3) remain open.
* **Book note and audit.** `Book/EuclideanMomentHierarchy.lean` and `Work/EuclideanMomentAudit.lean` record and audit the new constant-potential declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure` and `lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` succeed; the audit reports `[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger was not regenerated.
**Landed 2026-12-29, seventy-fifth slice: finite-`N` endpoint Strang transfer identity
(H3 / CF1 P2).**  This slice implements the chosen finite-`N` Strang product route for
endpoint observables: the finite-slice Strang-weighted expectation equals the `N`-fold
iterate of the one-step Strang-weighted Mehler transfer operator, and the identity lifts to
the weighted positive-time measure on the uniform grid.

* **One-step transfer operator (`ChapterStrangTransfer`).**
  `strangTransferStep ε V ρ f x` is
  `exp(-(ε/2) V x) * ∫ y, exp(-(ε/2) V y) * mehlerKernel ρ x y * f y`.
  `strangTransferStep_apply` unfolds it, `measurable_strangTransferStep` proves
  measurability for measurable `V` and `f`, and `strangTransferStep_bounded` gives a uniform
  bound for bounded measurable `f` when `0 ≤ ε` and `V ≥ m`.
* **Weight recursion, splitting, and integrability.**  `strangWeight_succ` appends one slice
  to the Strang weight, and `strangWeight_congr` identifies weights of paths that agree on
  the coordinates the weight reads.  `pathMeasure_integral_last_split` splits a
  `pathMeasure` integral at the final coordinate into `volume × pathMeasure` against the
  final Mehler kernel.  `integrable_mehlerKernel_prod` and
  `integrable_strangWeight_mehler_prod` supply the product integrability needed for Fubini.
* **Finite-`N` endpoint identity.**  `pathMeasure_integral_strangWeight_endpoint` proves, for
  `N ≥ 1`, `ρ² < 1`, `ε ≥ 0`, `V ≥ m`, and bounded measurable `φ`,
  `∫ z, strangWeight ε V N (pathToSeq z) * φ (z (Fin.last N)) ∂ pathMeasure x (fun _ : Fin N => ρ)
  = ((strangTransferStep ε V ρ)^[N] φ) x`.
  The proof is induction on `N`: the base is the one-step Gaussian integral; the step splits
  the last coordinate, evaluates the inner integral using
  `strangWeight_pathToSeq_piFinSuccAbove_symm`, and applies the induction hypothesis to
  `strangTransferStep ε V ρ φ`.
* **Positive-time lift.**  `gridTuple_last` identifies the final grid coordinate with
  `ω ⟨T, h_T⟩`, and `weightedPositivePathMeasure_integral_strangWeight_endpoint` proves the
  matching identity for `weightedPositivePathMeasure x T hT V N hN` with `ε = T/N` and
  `ρ = exp(-(T/N))`.
* **Boundary.**  This is only the finite-`N` endpoint half of P2: the passage `N → ∞` to the
  H2 semigroup matrix element is not proved here.  Also
  `strang_product_expNeg_norm_le_third` is stated for bounded generators while the free
  Mehler/OU operator is unbounded, so an unbounded-generator or bounded-approximation
  argument is still required.  Almost-sure path continuity, cylinder/multi-time transfer
  identities, and P3 remain open.
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterStrangTransfer` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.


**Landed 2026-12-30, seventy-sixth slice: finite-`N` weighted OS inequality for the uniform slab
(H3 / CF1 P3).**  This slice proves the finite-`N` reflection-positivity gate with the exact
uniform schedule, using the Dyson–Lieb–Simon factorization already proved in
`ChapterStrangWeightedSliceRP`.

* **Slab paths and half weights (`ChapterFiniteNOS`).**  `slabSeq z u v` assembles a
  `2(M+1)`-step path from the boundary value `z` and two half paths `u, v : Fin (M+1) → ℝ`.
  `halfDensity ρ z u` is the Mehler-chain density of one half, and `halfStrangWeight ε V z u` is
  the Strang weight of the half path `z, u 0, …, u M`.  Positivity and measurability of the half
  weights are proved.
* **Weight factorization.**  `strangWeight_slabSeq` proves
  `strangWeight ε V (2 * (M + 1)) (slabSeq z u v) =
   halfStrangWeight ε V z u * halfStrangWeight ε V z v`.
  The proof splits at the middle slice (`strangWeight_reflection_factor`) and identifies each
  half with the reversed half path (`strangWeight_reverse`, `strangWeight_congr`).
* **Weighted slab measure.**  `weightedSlabMeasure` is the `fkWeightedMeasure` with boundary
  measure `μ`, half measure `volume` on `Fin (M+1) → ℝ`, and NNReal half weight `halfWeightNN`.
  `weightedSlabMeasure_eq_withDensity_strangWeight` shows its density is the free slab density
  times the Strang weight of the assembled path.
* **Finite-`N` OS inequality.**  `finiteN_weighted_OS` proves, for `ρ² < 1` and measurable `V`
  and integrable one-half observables,
  `0 ≤ ∫ p, F p.1 p.2.1 * F p.1 p.2.2 ∂(weightedSlabMeasure μ ρ hρ ε V M)`.
  The proof is `fkWeighted_reflectionPositive` with the factorized half weight.
  `uniformSlabRho T M = exp(−T / (2(M+1)))` names the exact uniform schedule and
  `uniformSlabRho_sq_lt_one` proves `ρ² < 1` for `T > 0`.
* **Boundary.**  This is the finite-`N` slab inequality, not the continuum `mu_T^V` theory: the
  passage to the interacting measure by weak/cylinder convergence and the `Fields.Slabs` Gram
  bound remain open.  The observable integrability is assumed as in
  `fkWeighted_reflectionPositive`.  P1 almost-sure path continuity and the P2 `N → ∞` transfer
  limit also remain open.
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterFiniteNOS` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.


**Landed 2026-12-30, seventy-seventh slice: half-chain normalization and bounded-observable
finite-`N` OS corollaries (H3 / CF1 P3).**  This slice closes the normalization and
integrability gaps left in the finite-`N` slab statement.

* **Half-density normalization.**  `halfDensity_cons` factors one Mehler step from the front
  of the half chain.  `halfDensity_integral_and_integrable` proves, by induction on `M`,
  that `∫ u, halfDensity ρ z u = 1` and that the half density is integrable; the projections
  `halfDensity_integral` and `integrable_halfDensity` expose the two halves.
* **Lower-bound weight control.**  For `ε ≥ 0` and `m ≤ V`, `halfStrangWeight_le_floor`
  bounds the half Strang weight by `exp(−ε (M+1) m)`, and `halfWeightDensity_le_floor`
  transfers this to the half weight density.  The product-measure integrability lemmas
  `integrable_halfDensity_prod`, `integrable_halfWeightDensity_prod`,
  `integrable_halfDensity_pair` and `integrable_halfWeightDensity_pair` follow by Fubini and
  the normalization.
* **Bounded-observable OS inequality.**  `finiteN_weighted_OS_of_bounded` proves
  `0 ≤ ∫ p, F p.1 p.2.1 * F p.1 p.2.2 ∂(weightedSlabMeasure μ ρ hρ ε V M)` for finite
  boundary measures `μ`, measurable `V` bounded below, and measurable `F` bounded by `C`,
  with no extra integrability hypotheses.  `finiteN_weighted_OS_bounded_combination` extends
  the inequality to finite linear combinations of bounded observables (the finite-`N` Gram
  quadratic form).
* **Boundary.**  These are still finite-`N` slab statements.  The continuum limit to
  `mu_T^V`, the `Fields.Slabs` Gram bound, P1 almost-sure path continuity and the P2
  `N → ∞` transfer limit remain open.
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.ChapterFiniteNOS` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger
was not regenerated.


**Landed 2026-12-30, seventy-eighth slice: conditional OS4 temporal clustering under a
semigroup gap bound (EF4).** This slice records the bounded-generator clustering theorem of the
Euclidean moment hierarchy.

* **Semigroup gap bound.**  `HasSemigroupGap K Ω δ` states that `e^{-tK}` contracts vectors
  orthogonal to `Ω` at the exponential rate `δ`.  `inner_orthogonal_projection_eq_zero` shows
  that `v - ⟪Ω, v⟫ • Ω` is orthogonal to a unit vector `Ω`.
* **Two-point clustering.**  `twoPoint_decompose_product` splits a two-point moment with
  `K Ω = 0` into its product part plus an orthogonal remainder.  `twoPoint_cluster_bound` bounds
  the remainder by the reflected block norm times `e^{-δ h}`.  `twoPoint_tendsto_product` proves
  that the two-point moment tends to the product of its one-point moments as `h → +∞` for
  `δ > 0`.
* **Ordered-word clustering.**  `euclidWord_mul_left` and `euclidMoment_split_gap` express the
  moment of a word split at a gap as the two-point moment of the two block operators.
  `euclidMoment_split_gap_bound` bounds the clustering error, and `euclidMoment_tendsto_split_gap`
  proves exponential clustering of every ordered word split at a gap.
* **Boundary.**  These are conditional results at the bounded-generator regulator.  The
  semigroup gap bound is an assumption; the slice does not prove a gap for any interacting model,
  and does not extend to the unbounded inner `h`, temperedness, total-momentum conservation, or
  the continuum `mu_T^V` theory.
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.EuclideanMomentHierarchy` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger was
not regenerated.


**Landed 2026-12-30, seventy-ninth slice: bounded-generator symmetry-phase selection and
momentum constraint (EF3 / EF4 OS1).** This slice records the unitary-symmetry action on
ordered moments and the resulting total-phase selection rule.

* **Unitary symmetry.**  `IsUnitaryOp U` records an inner-product-preserving bounded operator;
  `inner_fixed_left_of_unitary` shows that a unitary operator fixing `Ω` leaves `⟪Ω, U x⟫`
  unchanged.
* **Phase intertwining.**  `wordPhase φ word` is the product of insertion phases along a word.
  `euclidWord_intertwine` proves that a unitary `U`, commuting with `euclidEvol` and satisfying
  `U A = lamA • (A U)` and `U B = φ B • (B U)` for each insertion `B`, intertwines the word
  operator by the phase product.  `euclidMoment_intertwine` transfers this to ordered moments.
* **Momentum selection.**  `euclidMoment_eq_zero_of_phase_ne_one` proves that an ordered moment
  vanishes when the total phase product is not `1`.  For translation characters `e^{i k_j a}`,
  a nonzero moment forces `Σ k_j = 0`.  This is the bounded-generator finite-mode form of the
  total-momentum constraint.
* **Boundary.**  The result assumes a concrete unitary symmetry with the stated intertwining
  and commutation properties.  It does not construct the spatial-translation action for the
  4D rest-frame model, does not cover the unbounded inner `h`, and does not prove the continuum
  hierarchy.
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results with
  `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.EuclideanMomentHierarchy` succeeds;
`lake build Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` pass; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations.  The axiom ledger was
not regenerated.


**Landed 2026-12-30, eightieth slice: concrete two-site bounded-generator translation model
(EF3 / EF4 OS1).** This slice constructs a concrete finite-dimensional model that
instantiates the bounded-generator translation action, momentum selection, and the
semigroup gap hypothesis.

* **Concrete model.**  On `finiteTransSpace := EuclideanSpace ℂ (Fin 2)`,
  `finiteTransSwap` is the order-two coordinate swap, so it is unitary and involutive
  (`finiteTransSwap_unitary`, `finiteTransSwap_invol`), and it fixes
  `finiteTransOmega = (1, 1)` (`finiteTransSwap_omega`).  The generator
  `finiteTransK = 1 - finiteTransSwap` annihilates `finiteTransOmega`
  (`finiteTransK_omega`) and commutes with the translation (`finiteTransK_comm_swap`).
  The momentum-sign insertion `finiteTransDiag = diag(1, -1)` satisfies
  `finiteTransSwap * finiteTransDiag = (-1) • (finiteTransDiag * finiteTransSwap)`
  (`finiteTransSwap_diag_phase`).
* **Positive semigroup gap.**  `finiteTransK_gap` proves
  `HasSemigroupGap finiteTransK finiteTransOmega 2`.  The proof uses
  `euclidEvol_comm_of_commute`, the eigenvector exponential formula
  `exp_apply_eq_smul_of_apply_eq_smul`, `finiteTransK_apply_of_inner_zero`, and
  `finiteTransEvol_apply_of_inner_zero`.  The OS4 semigroup-gap hypothesis is therefore
  non-vacuous in a concrete bounded-generator model.
* **Momentum selection and neutral sector.**  `finiteTransMoment_phase_not_one` proves
  that the one-insertion moment of the momentum-odd insertion vanishes in this model.
  `finiteTransMoment_invariant_eq` computes the momentum-neutral two-insertion moment as
  `2 e^{-2h}`, so the momentum-zero sector is nonzero.
* **Boundary.**  This is a finite-dimensional two-site bounded-generator model only.  It
  is not the continuous 4D rest-frame model, not the unbounded inner `h`, not
  Fourier-space total-momentum conservation, and not a continuum limit.
* **Book note and audit.**  `Book/EuclideanMomentHierarchy.lean` records the new results
  with `#check`s; `Work/EuclideanMomentAudit.lean` audits the new declarations.

**Verification.** `lake build BookProof.OSReconstruction.EuclideanMomentHierarchy Work.EuclideanMomentAudit Book.EuclideanMomentHierarchy` succeeds; the audit reports
`[propext, Classical.choice, Quot.sound]` only for the new declarations; `grep -cw sorry`
returns `0`; the axiom ledger was not regenerated.
