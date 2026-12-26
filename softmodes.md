# Soft modes in the Mehler / nested-Fock Yang–Mills formalism

## 2026-12-19 Framework Reset: Continuous SIRK / Mehler / Nested-Fock Soft Modes (READ FIRST)

> **FRAMEWORK RESET (MANDATORY):** Earlier drafts of `softmodes.md` drifted into **mainstream coordinate-space field discretization and classical spatial-packet Galerkin truncation** — expanding $A_i^a(x)$ over localized bump/stream profiles $w, u, v$ on coordinate balls $\|x\| < 2, 3, 4$, widening $A_L(x) = L^{-1} A(x/L)$ in coordinate space, computing classical $L^2(\mathbb{R}^3)$ gauge-orbit metrics $h_A(V, V) = \inf_\omega \|V - D_A \omega\|_2^2$, and writing mainstream momentum convolutions $\int \widehat A(q)\widehat A(k-q)\,d^3q$.
> All active soft-mode analysis MUST stay strictly inside [`book.tex`](book.tex)'s **continuous SIRK / Mehler / nested-Fock formalism** (`SM1`–`SM8` below). The spatial-packet / stream-chart sections archived below remain **comparison controls only** — never the primary continuous QYM formalism.

Companion cross-repo plans:
[PLAN_LEAN_SPECIALIST_QYM_FLOW.md](PLAN_LEAN_SPECIALIST_QYM_FLOW.md) ·
[QYM analytic plan](../unfer/docs/QYM_ANALYTIC_PLAN.md) ·
[QYM numerical plan](../unfer/docs/QYM_NUMERICAL_PLAN.md) ·
[cftproof.md](cftproof.md) ·
[CFT_REVIEW.md](CFT_REVIEW.md)

### Hard Framework Contract (`DO / DO NOT`)

| Topic | **DO (Exact `book.tex` Continuous SIRK / Mehler / Nested-Fock Formalism)** | **DO NOT (Forbidden Coordinate-Space / Mainstream Mixing)** |
|---|---|---|
| **Continuous arena vs discrete solver** | Work directly on continuous $L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)$ ([`ChapterYangMillsMomCont.lean`](BookProof/Qym/ChapterYangMillsMomCont.lean): `ymMomContModel`, `su2MomContModel` 12 coords, `su3MomContModel` 27 coords) and continuous `L²(ℝ⁹⁹ × ℤ₂³¹)` real-jet [`ymHamiltonian`](BookProof/Qym/ChapterYangMillsHermite.lean). **ONLY the SIRK Krylov rank $m$ and solver-internal Hermite cutoff $C \to \infty$ are discrete — NEVER coordinate space, NEVER momentum space, NEVER a spatial lattice $(a, L)$, and NEVER a finite spatial-packet basis.** | **NEVER** expand continuous QYM over localized spatial bump/stream profiles (`w, u, v` on balls $\|x\| < 2, 3, 4$) as the physical theory, **NEVER** discretize $\vec{k}\in\mathbb{R}^3$ or coordinate space onto a grid/lattice, and **NEVER** widen $A_L(x) = L^{-1}A(x/L)$ in coordinate space as a substitute for continuous-momentum soft modes. |
| **Quadratic derivatives → direct Fourier without convolution** | On [`book.tex`](book.tex)'s decoupled inner Hilbert space $L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)$, $[\partial_{x_j}, A_{k a}] = 0$ and $\partial_{x_j}^\dagger = -\partial_{x_j}$. Splitting $B_{ia} = U_{ia} + W_{ia}$ into anti-Hermitian $U_{ia} = \varepsilon_{ijk}\partial_{x_j}A_{ka}$ and Hermitian $W_{ia} = -\frac{g}{2}\varepsilon_{ijk}f_{abc}A_{jb}A_{kc}$ kills the cubic cross term $\frac{1}{2}[W_{ia}, U_{ia}] = 0$ in $\frac{1}{2}B_{ia}^\dagger B_{ia}$. Thus spatial derivatives appear **strictly in quadratic order** and $\mathcal{F}_x$ ($\partial_{x_j}\mapsto i k_j$) gives $h_{\mathrm{QYM}}^{\mathrm{cont}} = h_0 + g^2 V_4$ **without convolution** and without 72 static derivative-jet coordinates. | **NEVER** write mainstream momentum-space convolution $\int_{\mathbb{R}^3} \widehat A_i^b(q)\widehat A_j^c(k-q)\,d^3q$ as `book.tex`'s inner Hamiltonian, and **NEVER** claim `ymMomContModel` omits a spatial-derivative cubic convolution. |
| **True `book.tex` soft modes vs archived packet controls** | Classify soft directions directly on `ymMomContModel` (IR $|\vec{k}| \to 0$ transverse branch `ymMomCont_transverse_potential` and parallel commuting-color valleys `[A_j, A_k] = 0` `ymMomCont_valley_potential_zero` vs nonabelian Simon quartic wall `ymMomCont_su2_wall` in [`ChapterYangMillsMomCont.lean`](BookProof/Qym/ChapterYangMillsMomCont.lean), plus exact color-rotation `[Q_a^color, h_QYM^cont] = 0`) and via `0 < ritzInf` reduced to antisymmetric $f_{abc}$ (`exists_antisymm_ritzInf_eq` in [`ChapterYangMillsFieldStrengthSplit.lean`](BookProof/Qym/ChapterYangMillsFieldStrengthSplit.lean)). | **NEVER** confuse archived classical spatial-packet controls (`ChapterYangMillsPacketBracket`, `GaussDilation`, `WeightedSpectator`, `FourthPacket`, `StreamTrace`, `Aligned*`) or 2-mode `weyl_expression` / lattice `qym_lattice_validation` with continuous `book.tex` soft modes. |
| **Reuse 2026-12-18/19 continuous theorems** | Reuse proved unconditional outer lift $\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}$ ([`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean), [`ChapterYangMillsFriedrichsFlow.lean`](BookProof/Qym/ChapterYangMillsFriedrichsFlow.lean)), Borel PVMs ([`ChapterYangMillsSpectralPvm.lean`](BookProof/Qym/ChapterYangMillsSpectralPvm.lean)), time-discretization-free 4-layer Shift-Invert SIRK + CRT certificates ([`ChapterYangMillsDynamicOps.lean`](BookProof/Qym/ChapterYangMillsDynamicOps.lean), [`ChapterYangMillsDynamicLiveCert.lean`](BookProof/Qym/ChapterYangMillsDynamicLiveCert.lean)), and Fock Lie algebra / Dyson bounds ([`ChapterYangMillsFockAlgebra.lean`](BookProof/Qym/ChapterYangMillsFockAlgebra.lean), [`ChapterYangMillsDysonPerturbation.lean`](BookProof/Qym/ChapterYangMillsDysonPerturbation.lean)). | **NEVER** re-derive coordinate-space Trotter/packet bounds where unconditional `hbosonicFock` Stone flows or Shift-Invert 4-layer Duhamel enclosures already hold, and **NEVER** drop the `18` odd-pair `deg = 4` states from `YangMillsMomCont`'s conserved total-`k`/total-`A` parity sector. |
| **Honest boundaries** | Keep four distinct levels strictly separate: (1) empty outer vacuum $\Omega_{\mathrm{out}}$ (`n = 0`, zero Universes, $d\Gamma(h)\Omega_{\mathrm{out}} = 0$); (2) proved **unshifted 1-Universe ground-state energy floor** $\lambda_0(h) \ge \mu > 0$ (`Y2` / `U4`); (3) physical 1-Universe rest-frame excitation mass gap $M_{\mathrm{phys}} = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$ of $h_{\mathrm{phys}} = h - \lambda_0(h)I$ — **qualitative positivity PROVED unconditionally 2026-12-25 for all $SU(N)$ ($N \ge 2, g \ne 0$)** in `SM8` / `Y14` ([`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean)); **quantitative SIRK lower bound `SM7` / `Y15b` / `YA8(a)-(b)` remains OPEN**; and (4) **OPEN** formal Clay/OS 4D continuum Yang–Mills wording (`WR5` local 4D $O(4)$ covariance / `OS3` microcausality in [`cftproof.md`](cftproof.md) — mathematically distinct, though the rest-frame $\vec{P}_{\mathrm{tot}} = \vec{0}$ theory with global total-momentum relativistic QM boosts covers all physical systems admitting a center-of-mass frame; also keep artificial `H + μN` shift separation in [`CFT_REVIEW.md`](CFT_REVIEW.md) separate). | **NEVER** call an unshifted ground-energy floor $\lambda_0(h) \ge \mu$, a truncated matrix gap, a finite packet floor, or an artificial outer number shift a proof of the physical 1-Universe excitation mass gap or the continuum Millennium mass gap. |

### Active Continuous Soft-Mode Work Order (`SM1`–`SM8`)

| ID | Target & anchor modules | Continuous deliverable |
|---|---|---|
| **`SM1`** | [`ChapterYangMillsMomCont.lean`](BookProof/Qym/ChapterYangMillsMomCont.lean), [`ChapterYangMillsMomContGap.lean`](BookProof/Qym/ChapterYangMillsMomContGap.lean), [`ChapterYangMillsSUNSymmetry.lean`](BookProof/Qym/ChapterYangMillsSUNSymmetry.lean), [`ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean) | **DONE (`U4` unshifted ground-energy floor & arbitrary-$SU(N)$ symmetry on `ymMomContModel`):** Direct 2-coordinate bilinear uncertainty slicing (`bilinear_slice_lower_bound`, `commForm_bilinear_decomp`) gives an unconditional **unshifted 1-Universe ground-state energy floor** $\lambda_0(h) \ge \mu > 0$ above empty $\Omega_{\mathrm{out}}$ (`n = 0`, zero Universes) on `L²(ℝ³_k × ℝ^{3 N_c}_A)` without spatial packets: `ymMomCont_inner_gap`, `ymMomCont_closure_floor`, `ymMomCont_outer_gap` (`su2MomCont_outer_gap` with `μ = (g²/32)^{1/3} > 0` for `g ≠ 0`, `su3MomCont_outer_gap`), complemented by arbitrary-$SU(N)$ / Gell-Mann $SU(3)$ closure (`suNGen_closes`, `su3gen_closes`, `su3_ym_fock_mass_gap_unconditional`), `suNMomCont_gauge_invariant_mass_gap`, unconditional global colour-rotation Stone/PVM commutation (`gaussFlow_eq_blockAdFlow`, `ymColourRotationU_comm_ymInnerPvm`, `ymOuterColourRotationU_comm_ymOuterPvm`, `ymGaussStone_comm_ymInnerStone`), and the sharp local-vs-global boundary (`ymMomCont_abelian_local_gauss_comm` vs `suNMomCont_local_shift_not_comm`), audited in [`Work/YangMillsSUNSymmetryAudit.lean`](Work/YangMillsSUNSymmetryAudit.lean). **Does NOT prove the physical 1-Universe excitation mass gap $\lambda_1(h) - \lambda_0(h) > 0$ of $h_{\mathrm{phys}} = h - \lambda_0(h)I$ (see `SM7`).** |
| **`SM2`** | [`ChapterYangMillsDynamicOps.lean`](BookProof/Qym/ChapterYangMillsDynamicOps.lean), [`ChapterYangMillsDynamicLiveCert.lean`](BookProof/Qym/ChapterYangMillsDynamicLiveCert.lean) | **4-layer Shift-Invert SIRK budget on continuous `ymMomContModel` (2026-12-25 forensic catches `Y16a`–`Y16d`; `Y16c` port DONE 2026-12-26):** Transfer the degree-`+4` Hermite boundary-band decay $O((C+1)^{-k} t)$, real-shift $C = 1$ Euclidean contraction, signed Duhamel `.T` overlap, and CRT dyadic enclosure directly onto continuous $L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)$ (retaining all `18` odd-pair `deg=4` vacuum-column states; zero spatial lattice, zero convolution). Fix [`PLAN_LEAN_SPECIALIST_QYM_FLOW.md`](PLAN_LEAN_SPECIALIST_QYM_FLOW.md) **`Y16a`–`Y16d`**: `ym_flowSymbol` damped-Euclidean sign bug & missing `(r/R)^m` Krylov decay factor, non-decaying `(C+1)^{L/2}` window constant, missing `ymMomContModel` dynamic/live-cert modules, and PHI4 `W3`-style zero-hypothesis `(V, HV, G, c)` + off-diagonal two-seed transition certification. |
| **`SM3`** | [`ChapterYangMillsMomContGap.lean`](BookProof/Qym/ChapterYangMillsMomContGap.lean), [`ChapterYangMillsFieldStrengthSplit.lean`](BookProof/Qym/ChapterYangMillsFieldStrengthSplit.lean), [`ChapterYangMillsIdxDBound.lean`](BookProof/Qym/ChapterYangMillsIdxDBound.lean), [`ChapterYangMillsGaussDominationBoundary.lean`](BookProof/Qym/ChapterYangMillsGaussDominationBoundary.lean) | **`99`-coord real-jet unshifted ground-energy floor (`Y2` DONE) & `Y4` REFUTED:** `magPoly_bilinear_decomp`, `ymHamiltonian_inner_gap`, `ym_ritzInf_pos`, and `ym_ritzInf_pos_iff_not_symm` prove $\lambda_0(H_1) \ge \mu > 0$ unconditionally whenever `∃ a b c, fabc a b c ≠ fabc a c b` (`Work/YangMillsMomContGapAudit.lean`) — again an **unshifted zero-Universe $\to$ one-Universe floor (`U4`)**, NOT $\lambda_1(H_1) - \lambda_0(H_1)$ (`SM7`). `Y4` (`HamControlsChargeOnCore`) is **REFUTED on the `99`-coordinate jet core** by `not_hamControlsChargeOnCore` (parallel to `not_monomialDomination` and `not_quartic_relativeBound`); Clay/OS continuum limits stay OPEN. |
| **`SM4`** | [`ChapterYangMillsFriedrichsFlow.lean`](BookProof/Qym/ChapterYangMillsFriedrichsFlow.lean), [`ChapterYangMillsSpectralPvm.lean`](BookProof/Qym/ChapterYangMillsSpectralPvm.lean), [`ChapterYangMillsMomContGap.lean`](BookProof/Qym/ChapterYangMillsMomContGap.lean) | **Unconditional outer lift & Borel PVM spectral transfer (`U4` floor):** `ym_fock_mass_gap_unconditional` combines `ym_fock_mass_gap_of_one_particle_form_gap` (Friedrichs extension of `dΓ(H₁)`, `dΓ(H₁) Ω_out = 0`, positive vacuum-orthogonal energy) with `(ymInnerPvm fabc).p (Set.Ioo 0 μ) = 0`, alongside `ymMomCont_outer_gap` / `ym_outerStoneFlow_eq_gammaBosonic` — proving the unshifted $\lambda_0(H_1) \ge \mu > 0$ floor above empty $\Omega_{\mathrm{out}}$, NOT the 1-Universe excitation gap above the ground state of $h_{\mathrm{phys}} = h - \lambda_0(h)I$ (`SM7`). |
| **`SM5`** | [`PLAN_LEAN_SPECIALIST_QYM_FLOW.md`](PLAN_LEAN_SPECIALIST_QYM_FLOW.md), [`QYM_ANALYTIC_PLAN.md`](../unfer/docs/QYM_ANALYTIC_PLAN.md), [`QYM_NUMERICAL_PLAN.md`](../unfer/docs/QYM_NUMERICAL_PLAN.md) | **Cross-repo verification:** Keep Lean audits (`[propext, Classical.choice, Quot.sound]` only), `YangMillsMomCont` `h_0 + g² V_4` Van Loan Dyson vs Shift-Invert SIRK checks, Cadabra2 `[W_{ia}, U_{ia}] = 0` / `67`-term vacuum checks, and link/non-claim gates green. |
| **`SM6`** | [`PHI4_ININ_FRG_PLAN.md`](PHI4_ININ_FRG_PLAN.md), [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean), [`QYM_ANALYTIC_PLAN.md`](../unfer/docs/QYM_ANALYTIC_PLAN.md) (`YA6`), [`QYM_NUMERICAL_PLAN.md`](../unfer/docs/QYM_NUMERICAL_PLAN.md) (`YN11`) | **Hybrid Center-of-Mass In-In FRG Effective-Theory Track:** Complementary to `SM1`/`SM3` (the unshifted `U4` ground-energy floor) and `SM7` (the physical 1-Universe excitation gap; never a substitute for `Y2`, `SM7`, or a workaround for `Y4`'s refutation `not_hamControlsChargeOnCore`, and making no Clay/OS continuum mass-gap claim), build the center-of-mass Schwinger–Keldysh Wetterich flow with Mehler Gaussian regulator on `L²(ℝ³_k × ℝ^{3 N_c}_A)` using center-of-mass $\vec{P}_{\mathrm{tot}} = \vec{0}$ `DensityMix` translation-averaged ensembles (`no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, avoiding the non-trace-class continuous-$L^2$ literal $\int \lvert x\rangle\langle x\rvert p(x)\,dx$) and respecting `suNMomCont_local_shift_not_comm` vs global `ymGaussStone_comm_ymInnerStone`, to derive 1-loop asymptotic freedom $\beta(g) = -\frac{11 N_c}{48\pi^2}g^3$, monitor modified Slavnov–Taylor identities (mSTIs), and compare composite glueball correlators against Shift-Invert SIRK. |
| **`SM7`** | [`ChapterSirkCertifiedGap.lean`](BookProof/Sirk/ChapterSirkCertifiedGap.lean), [`ChapterTempleContinuumGap.lean`](BookProof/Sirk/ChapterTempleContinuumGap.lean), [`ChapterMassErrorArithmetic.lean`](BookProof/Sirk/ChapterMassErrorArithmetic.lean), [`ChapterYangMillsLuscherScaling.lean`](BookProof/Qym/ChapterYangMillsLuscherScaling.lean), [`ChapterYangMillsGlueballSeeds.lean`](BookProof/Qym/ChapterYangMillsGlueballSeeds.lean), [`ChapterYangMillsDynamicOps.lean`](BookProof/Qym/ChapterYangMillsDynamicOps.lean), [`ChapterYangMillsExcitationGapCert.lean`](BookProof/Qym/ChapterYangMillsExcitationGapCert.lean) | **OPEN (finite-core `YN13` witness DONE; infinite-space `YA8(a)-(b)` OPEN) — Physical 1-Universe Excitation Mass Gap $M_{\mathrm{phys}}(g) = \lambda_1(h_g) - \lambda_0(h_g) > 0$ via Certified SIRK Maximal Error (Upgrading `U0`–`U6`):** Because $\Omega_{\mathrm{out}}$ (`n = 0`) holds no physical Universe, the physical Universe ground state sits at `n = 1` with energy $\lambda_0(h_g) = \inf\sigma(h_g)$; shifting $h_{\mathrm{phys}} := h_g - \lambda_0(h_g) I \ge 0$ sets it to $0$, leaving the actual mass gap $M_{\mathrm{phys}}(g) := \inf\sigma(h_g\vert_{P_0^\perp}) - \lambda_0(h_g) > 0$. Substeps: **`SM7a`** prove compact resolvent $(h(\vec{k}) + \kappa I)^{-1}$ on the $\vec{k} = 0$ Lüscher core (`k0_core_hamiltonian` on $L^2(\mathbb{R}^{3 N_c}_A)$ — **DONE unconditionally 2026-12-25 in `SM8` for all $SU(N)$!**) and each fixed-$\vec{k}$ fibre of `ymMomContModel` so $\lambda_0(\vec{k}) < \lambda_1(\vec{k}) \le \dots$ are discrete (explicitly separating continuous-$\vec{k}$ fibrewise subtraction $h(\vec{k}) - \lambda_0(\vec{k})I$ from a single constant $\lambda_0(\vec{0})$ which leaves a continuous $\vec{k}$-band starting at $0$; on $\vec{k} = 0$, `ChapterYangMillsLuscherScaling.lean` lifts a witness at $g_\star = 1$ to all $g \ne 0$ as $g^{2/3} M_{\mathrm{phys}}(1)$); **`SM7b`** bound whole-space SIRK maximal resolvent error $e_R = \|R_g - \widehat{R}_{g,C,m}\|$ (`U1`+`U2`) via `uSirk_fullSpace_block_bound` ($\|V^* R_g V - \widehat{B}\| + 2\|Q R_g P\| + \|Q R_g Q\|$) using Hermite tail coercivity on $Q = I - P_C$ (`YA8(a)` **OPEN**), $C$-decaying degree-$+4$ boundary-band leakage $\|Q R_g P\|$ (`YA8(b)` / `Y16b` **OPEN**), Schur solve correction (`ChapterShiftInvertBookkeeping.compression_ne_resolvent`, `ChapterYangMillsResolventBudget.lean` **DONE**), and dyadic CRT scheduling (`ChapterSirkCrtPrecision.lean`, `ChapterUltrafinitistSirk.lean`) non-growing in $m$; **`SM7c`** apply min–max / Weyl (`U3` stopping rule $\widehat{\mu}_0 - \widehat{\mu}_1 > 2 e_R$, or orthogonal colour-singlet $J^{PC}$ sectors via `certified_parity_gap` / `gap_survives_strongResolvent`) and `mass_pos_of_uniform` / `positive_margin` to prove $M_{\mathrm{phys}}(g) \ge s(g)[(\widehat{\mu}_1 + e_R)^{-1} - (\widehat{\mu}_0 - e_R)^{-1}] > 0$; **`SM7d`** finite-core dyadic Shift-Invert SIRK witnesses (`YN13`) are **DONE** in `fock_sirk/tests/qym_excitation_gap_cert.rs` and [`ChapterYangMillsExcitationGapCert.lean`](BookProof/Qym/ChapterYangMillsExcitationGapCert.lean) (`Work/QymExcitationGapAudit.lean`: `SU(2)` `η_lower = 0.606258430`, `SU(3)` `η_lower = 22.208670909`), awaiting infinite-space `YA8(a)-(b)` tail/leakage discharge (`Y15`/`YN16`); **`SM7e`** keep coupled multi-mode dimensional transmutation ($\Lambda_{\mathrm{YM}}$), local 4D field $O(4)$ covariance (`WR5` in [`cftproof.md`](cftproof.md)), and the formal Clay/OS 4D continuum Yang–Mills wording strictly separate and OPEN mathematically, while rest-frame OS reconstruction (`WR1`–`WR4`, `WR7` in [`cftproof.md`](cftproof.md)) needs only $O(3) \times \mathbb{Z}_2^\Theta \times \mathbb{R}_\tau$. |
| **`SM8`** | [`ChapterYangMillsK0ExcitationGap.lean`](BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean), [`Work/YangMillsK0ExcitationGapAudit.lean`](Work/YangMillsK0ExcitationGapAudit.lean) | **PARTIAL DONE (`Y13`) — `book.tex` 1-Universe ($\vec{P}_1 = \vec{k} = \vec{0}$) Gauge-Constraint Concentration & Arbitrary-$SU(N)$ Confining Bound:** **PROVED** (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`): (Step 1) `ymK0Model` on $L^2(\mathbb{R}^{3 N_c}_A)$ (`ymK0_inner_esa`, `ymK0_outer_esa`); (Step 2, form level) `ymMomCont_k0_concentration` — for every gauge-field polynomial $P_A$ and $\varepsilon > 0$, a core state $\Psi$ on $L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)$ normalized to $\|\Psi\| = \|P_A\|$ satisfies $Q_{k=0}(P_A) \le Q_{\mathrm{cont}}(\Psi) \le Q_{k=0}(P_A) + \varepsilon$; (Step 3a) arbitrary-$SU(N)$ ($N \ge 2$) trivial center and compact-sphere $\ell^1$ adjoint coercivity (`suNFabc_ad_injective`, `suNFabc_ad_l1_lower_bound`), giving Simon's confining $\|A\|_2$ operator lower bound `suN_ymK0_confining_bound`: $c_1 \sum_m \|\pi_m p\|^2 + c_2 \int \|A\| |p|^2 \le Q_{k=0}(p)$ for all $N \ge 2$, $g \ne 0$; (Step 3a+) unconditional positive $k = 0$ inner form gap `ymK0_inner_gap` / `suN_ymK0_inner_gap`, closed-domain floor `ymK0_closure_floor` / `suN_ymK0_closure_floor`, and outer Fock gap `ymK0_outer_gap` / `ymK0_outer_gap_sub` / `suN_ymK0_outer_gap` (transferred from `ymMomContModel` via `ymMomCont_k0_concentration`, all `[propext, Classical.choice, Quot.sound]` only); (Step 3a++) closed-operator spectral consequences `ymK0_closure_norm_gap`, `ymK0_clExt_eq_zero_iff`, `ymK0_no_low_eigenvalues`, `suN_ymK0_closure_norm_gap`, `suN_ymK0_no_low_eigenvalues`, and the bundled Friedrichs self-adjoint realization `ymK0PosSymOp` / `ymK0PosSymOp_dense` / `ymK0InnerFriedrichsUSA` inheriting the gap and coercivity (`ymK0_formSpace_norm_bound`, `ymK0_friedrichs_form_gap`, `ymK0_friedrichs_coercive`, `suN_ymK0_friedrichs_form_gap`, `suN_ymK0_friedrichs_coercive`); (Step 3b compact-resolvent interface) `formRieszCLM`, `friedrichsResolvent_eq_formExt_comp_formRiesz`, `isCompactOperator_friedrichsResolvent_of_formExt`, `galerkinFormExt`, `galerkinFormExt_range_le`, `isCompactOperator_galerkinFormExt`, `isCompactOperator_formExt_of_tail_tendsto`, and the named Step 3b compactness input `ymK0CompactFormEmbedding` with `ymK0_compactFormEmbedding_of_tail_tendsto`, `ymK0_compact_resolvent_of_compact_formExt`, `ymK0_compact_resolvent_of_tail_tendsto` (the Galerkin-tail condition is isolated, not yet discharged; the toolbox theorem `isCompactOperator_tendsto_norm_sub_starProjection_comp` gives a vanishing Galerkin tail for every compact operator, and `ymK0_compactFormEmbedding_iff_tail_tendsto` shows the `k = 0` Galerkin-tail condition is equivalent to compactness of the form embedding, so the remaining Step 3b input is Rellich compactness itself); (Step 3b discharge) the Hermite-tail compactness proof `htrunc_tail_bound_of_ann`, `htruncCLM`, `cutCLFun`, `annCutLp`, `approxFormExt`, `norm_formExt_sub_approxFormExt_dom_le`, `norm_formExt_sub_approxFormExt_le`, `approxFormExt_seq_bound`, `tendsto_formExt_sub_approxFormExt_seq`, `isCompactOperator_formExt_of_confining`, and the unconditional arbitrary-$SU(N)$ compactness results `ymK0_compactFormEmbedding_of_confining`, `suN_ymK0_compactFormEmbedding`, and `su2_ymK0_compactFormEmbedding` (for $g \ne 0$, via cutoff approximation and Hermite truncation, with no Rellich input left); (Step 3e) the `k = 0` inner spectral PVM `ymK0InnerCayleyCLM`, `ymK0InnerEnergy`, `ymK0InnerPvm`, `pvmMeasure_ymK0InnerPvm`, `HasK0InnerFriedrichsFormGap`, `ymK0Inner_coercive_of_formGap`, conditional gap projection `ymK0InnerPvm_Ioo_zero_gap_eq_zero`, and unconditional projections `ymK0InnerPvm_Ioo_zero_gap_eq_zero_of_gap` / `suN_ymK0InnerPvm_Ioo_zero_gap_eq_zero` (empty inner spectral mass on `(0, μ)`), positivity and no-zero-mass results `ymK0InnerPvm_Iio_zero_eq_zero`, `ymK0InnerPvm_singleton_zero_eq_zero`, and the strengthened projection `ymK0InnerPvm_Iio_gap_eq_zero` / `ymK0InnerPvm_Iio_zero_gap_eq_zero_of_gap` / `suN_ymK0InnerPvm_Iio_gap_eq_zero` (empty inner spectral mass on `(-∞, μ)`); (Step 3c ingredients) the variational minimizer-to-eigenvector theorem `ground_state_eigenvector_of_formGap` and its `k = 0` specialization `ymK0Inner_ground_state_of_minimizer`, plus the bottom-energy spectral projection results `ymK0InnerPvm_singleton_ground_eq_self` / `ymK0InnerPvm_ground_minimizer_eq_self` / `ymK0InnerPvm_ground_minimizer_ne_zero` (the PVM projection at `{μ}` fixes every `μ`-eigenvector and is nonzero at a unit minimizer), the characterization `ymK0InnerPvm_singleton_eq_self_iff_eigen` (`p {μ} ψ = ψ` for a domain vector iff it is a `μ`-eigenvector), `ymK0InnerPvm_singleton_range_eigen` (every fixed vector of `p {μ}` is a domain `μ`-eigenvector), the conditional simplicity results `HasK0InnerSimpleGroundState` / `ymK0InnerPvm_eq_inner_smul_of_simple_ground` / `ymK0InnerPvm_rank_one_of_simple` (a simple unit ground state makes `p {μ}` the rank-one projection `φ ↦ ⟪ψ, φ⟫ ψ`), and the simple-ground-state geometry results `ymK0InnerPvm_simple_ground_range_eq_span` / `ymK0InnerPvm_simple_ground_apply_eq_zero_iff` / `ymK0InnerPvm_simple_ground_excited_support` (the ground projection has range `ℂ • ψ` and kernel `ψ⊥`, and vectors orthogonal to `ψ` are fixed by the spectral projection onto `(μ, ∞)`) and the strict-gap / uniqueness / converse results `ymK0Inner_simple_ground_strict_gap_off_ground` / `ymK0Inner_minimizer_unique_up_to_phase` / `ymK0Inner_simple_ground_of_rank_one` (under a form gap and simple ground state at `μ`, nonzero vectors orthogonal to `ψ` have quadratic form strictly above `μ ‖φ‖²`, unit minimizers are unique up to phase, and the rank-one projection condition conversely gives a simple ground state), plus `ymK0InnerPvm_simple_ground_excited_projection_eq_sub` / `ymK0Inner_quadForm_inf_eq` (the projection onto `(μ, ∞)` is `φ ↦ φ - ⟪ψ, φ⟫ ψ`, and `μ` is the infimum of the quadratic form over unit Friedrichs-domain vectors); the resolvent bridge `friedrichsResolvent_numericalRange_bound` / `friedrichsOp_eigen_to_resolvent_eigen` / `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving` (the Friedrichs resolvent inherits the top-of-numerical-range bound `1 / (μ + 1)` from the form gap, `μ`-eigenvectors of the Friedrichs operator are `1 / (μ + 1)`-eigenvectors of the resolvent, and a form gap `μ > 0` plus positivity improving of the resolvent and a nonnegative unit `μ`-eigenvector imply `HasK0InnerSimpleGroundState`) and its concrete form `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`, with the concrete conjugation law `conjL2_friedrichsResolvent_ymK0PosSymOp` and helper `friedrichsResolvent_friedrichsOp_add`, the real-eigenvector-to-nonnegative-eigenvector lemma `exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector`, `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector` (the concrete bridge with only a real unit `μ`-eigenvector assumed), the conjugation-invariance lemma `exists_l2Real_eigenvector_of_conjInvariant`, and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector` (the concrete bridge needing only a unit `μ`-eigenvector; realness and nonnegativity are derived), the converse resolvent-to-operator eigenvector results `friedrichsResolvent_eigen_to_friedrichsOp_eigen` / `friedrichsResolvent_real_eigen_to_friedrichsOp_eigen` / `ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen` (a nonzero/unit resolvent eigenvector at real `lam ≠ 0` gives a unit inner eigenvector at energy `lam⁻¹ - 1`), the compact-operator eigenvector existence theorem `exists_unit_eigenvector_of_isCompactOperator_pos` (a compact positive self-adjoint operator has a unit eigenvector at its norm) with specializations `friedrichsResolvent_exists_unit_eigenvector_of_compact` / `ymK0Inner_exists_unit_eigenvector_of_compact_resolvent` / `ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding` (compactness of the `k = 0` inner resolvent or form embedding yields a unit inner eigenvector at a real energy), with direct `SU(2)` specializations `su2_ymK0Inner_exists_unit_eigenvector_of_compact_resolvent` / `su2_ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding`; the abstract compact positive self-adjoint spectral-gap theorem `compact_pos_selfAdjoint_gap_of_simple` (using the CFC estimate `norm_sq_le_opNorm_mul_re_inner_of_pos`) and, with compact resolvent (or compact form embedding) plus simplicity, a uniform quadratic-form gap on the ground-state orthogonal complement via `friedrichsOp_form_gap_of_compact_resolvent_simple` / `ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple` / `ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple`, with direct `SU(2)` specializations `su2_ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple` / `su2_ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple`, (Step 3d) QED ($g = 0$) negative control `ymK0_abelian_no_gap` (form infimum $0$); (Step 2b) abstract positive-form-perturbation strong-resolvent continuity (`posSquarePerturb`, `posSquarePerturb_quadForm`, `re_inner_posSquarePerturb_le`, `tendsto_inner_posSquarePerturb`, `tendsto_friedrichsResolvent_posSquarePerturb`) and its concrete fixed-direction momentum cross-potential instantiation on the $k = 0$ core (`kFiberCrossForm`, `kFiberCrossOp`, `kFiberCrossOp_sym`, `kFiberCrossOp_nonneg`, `ymK0_shiftRange_dense`, `ymK0_fiber_strong_resolvent_continuity`, with `SU(2)` specialization `su2_ymK0_fiber_strong_resolvent_continuity`, the fixed-momentum fibre model `ymK0FiberForm` / `ymK0FiberModel` identified on the core by `kFiberCrossOp_quadForm`, `ymK0FiberModel_quadForm_eq`, `ymK0FiberModel_quadForm_eq_posSquarePerturb`, `kFiberCrossForm_smul`, `ymK0FiberPosSymOp`, `ymK0FiberModel_quadForm_eq_fiberPosSymOp`, the operator-level identification `ymK0FiberModelPosSymOp` / `ymK0FiberPosSymOp_op_eq` / `ymK0FiberPosSymOp_eq_fiberModelPosSymOp`, and the fibre model's own strong-resolvent continuity `ymK0_fiberModel_strong_resolvent_continuity` / `su2_ymK0_fiberModel_strong_resolvent_continuity` / `ymK0_fiberModel_op_strong_resolvent_continuity` / `su2_ymK0_fiberModel_op_strong_resolvent_continuity`, upgraded to all-direction momentum `q → 0` continuity by the abstract family results `tendsto_posPerturb_on_shift_range` / `tendsto_inner_posPerturb` / `tendsto_friedrichsResolvent_posPerturb` and the concrete theorems `ymK0_fiberModel_strong_resolvent_continuity_all_directions` / `ymK0_fiberModel_op_strong_resolvent_continuity_all_directions` / `su2_ymK0_fiberModel_strong_resolvent_continuity_all_directions`, the convergent `k = 0` concentration sequence `ymMomCont_k0_concentration_seq`, the exact gauge-field polynomial observable identification `ymMomCont_k0_observable_expectation` (every normalized constrained state `liftK K * liftA P` has the same field-polynomial expectations as the `k = 0` core state `P`), the exact fibre-form identity `ymMomCont_k0_fiber_quadForm_eq`, the energy error bound `ymMomCont_k0_energy_error_bound`, the combined constrained-state sequence `ymMomCont_k0_constrained_sequence` (also with vanishing momentum first-moment sum), the affine-in-momentum observable identity `ymMomCont_k0_affine_observable_expectation`, the affine observable limit `ymMomCont_k0_affine_observable_limit`, the quadratic-in-momentum observable identity `ymMomCont_k0_quadratic_observable_expectation`, and the quadratic observable limit `ymMomCont_k0_quadratic_observable_limit`, and each fixed-momentum fibre inherits the positive `k = 0` form gap (`ymK0FiberModel_inner_gap`, `ymK0FiberModelPosSymOp_inner_gap`, `ymK0FiberPosSymOp_inner_gap`) together with its bundled Friedrichs realization (`ymK0FiberModelPosSymOp_dense`, `ymK0FiberModelFriedrichsUSA`, `ymK0FiberModel_friedrichs_form_gap`, `ymK0FiberModel_friedrichs_coercive`), its form-completion norm bound and resolvent numerical-range bound (`ymK0FiberModel_formSpace_norm_bound`, `ymK0FiberModel_friedrichsResolvent_numericalRange_bound`), and their `SU(2)` specializations (`su2_ymK0FiberModel_friedrichs_form_gap`, `su2_ymK0FiberModel_friedrichs_coercive`, `su2_ymK0FiberModel_friedrichsResolvent_numericalRange_bound`), and its closure inherits the floor in norm form with no zero-energy or sub-gap closure eigenvalues (`ymK0FiberModel_closure_floor`, `ymK0FiberModel_closure_norm_gap`, `ymK0FiberModel_clExt_eq_zero_iff`, `ymK0FiberModel_no_low_eigenvalues`, `su2_ymK0FiberModel_closure_floor`, `su2_ymK0FiberModel_closure_norm_gap`, `su2_ymK0FiberModel_no_low_eigenvalues`), and its bundled Friedrichs operator has no zero-energy state and no sub-gap eigenvalue (`ymK0FiberModel_friedrichs_op_eq_zero_iff`, `ymK0FiberModel_friedrichs_no_low_eigenvalues`, `su2_ymK0FiberModel_friedrichs_op_eq_zero_iff`, `su2_ymK0FiberModel_friedrichs_no_low_eigenvalues`), and the `q = 0` fibre endpoint is identified with the `k = 0` model at operator level (`ymK0FiberPosSymOp_zero`, `ymK0FiberModelPosSymOp_zero_eq`, `ymK0FiberModel_zero_innerHam_eq`, `ymK0FiberModel_zero_friedrichsResolvent_eq`, `ymK0FiberModel_zero_inner_esa`, `ymK0FiberModel_zero_outerHam_eq`, `ymK0FiberModel_zero_outer_esa`, `ymK0FiberModel_zero_friedrichs_domain_eq`, `su2_ymK0FiberModelPosSymOp_zero_eq`, `su2_ymK0FiberModel_zero_friedrichsResolvent_eq`, `su2_ymK0FiberModel_zero_inner_esa`, `su2_ymK0FiberModel_zero_outerHam_eq`, `su2_ymK0FiberModel_zero_outer_esa`, `su2_ymK0FiberModel_zero_friedrichs_domain_eq`)). The momentum-vector continuity is now proved at full-vector level: `re_inner_posSquarePerturb_mono`, `norm_sub_posSquarePerturb_sq_le`, `tendsto_friedrichsResolvent_of_dominated_posSquarePerturb`, `kFiberCoordOp` (`kFiberCoordOp_sym`, `kFiberCoordOp_nonneg`, `kFiberCoordOp_quadForm`), `kFiberCrossOp_quadForm_le_coord` / `kFiberCrossOp_quadForm_le_coord_core`, and `ymK0_fiberModel_strong_resolvent_continuity_momentum` / `su2_ymK0_fiberModel_strong_resolvent_continuity_momentum` (strong-resolvent convergence as the whole momentum vector $q \to 0$). **Global $SU(N)$ colour-rotation symmetry (proved):** the spatial-colour orthogonal matrix `ymK0ColorMat` applies `adFlow G d t` on each spatial colour multiplet; the inner Hamiltonian is covariant (`rotPoly_ymK0Color_X`, `ymK0Model_innerHam_pgLp`, `ymK0ColorFlowOp_comm_innerHam`) and the induced unitary `ymK0ColorFlowOp` commutes with the inner Stone flow and inner PVM (`ymK0ColorFlowOp_comm_stoneFlows`, `ymK0ColorFlowOp_comm_innerStoneFlow`, `ymK0ColorFlowOp_comm_ymK0InnerPvm`), preserves real vectors (`ymK0ColorFlowOp_l2Real`), composes additively (`ymK0ColorFlowOp_comp`), and fixes a simple real ground eigenvector for every rotation (`ymK0_simpleGround_real_colorInvariant`), all audited `[propext, Classical.choice, Quot.sound]` only. **OPEN** (remaining steps to the physical 1-Universe excitation mass gap $\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$): Step 2b only for the full `book.tex` momentum-constraint measure / observable-limit identification of $h(\vec{k}) \to h(\vec{0})$ beyond the proved positive cross-potential perturbation (including the full $q \to 0$ strong-resolvent continuity), the convergent $k = 0$ concentration sequence, the exact gauge-field polynomial observable factorization, and the affine- and quadratic-in-momentum observable limits (degree-$\ge 3$ momentum and general bounded observables remain open), Step 3c (positivity-improving Perron–Frobenius simplicity of $\lambda_0(h(\vec{0}))$ — positivity improving of the concrete resolvent remains open; existence of a unit inner eigenvector now follows from the proved Step 3b compactness `suN_ymK0_compactFormEmbedding` / `su2_ymK0_compactFormEmbedding` via `ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding` — yielding qualitative $\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$), `SM7` quantitative SIRK lower bounds, $n \ge 2$ relative momenta, and the Clay/OS 4D continuum Yang–Mills mass gap; closing Steps 2b, 3b, 3c immediately feeds [`cftproof.md`](cftproof.md) **`WR7`** (rest-frame `OS2`/`OS4` closure on $\omega_1$). |


---

### Adapted two-step SU(2) mass-gap template (2026-12-22)

This adapts the standard scalar-Schrödinger proof of $E_1 - E_0 > 0$ for
$\hat H = -\Delta + V$ on $L^2(\mathbb R^3)$ (slicing confining bound → compact resolvent →
isolated bottom eigenvalue; then positivity improving semigroup → nodeless ground state →
non-degenerate ground state) to the **`SU(2)` `k = 0` core** of `SM8`/`Y13`,
`ymK0Model 3 g su2Fabc` on $L^2(\mathbb R^{9}_A)$ (`N_c = 3`), with inner form
$h(0, A) = \tfrac12 |\pi_A|^2 + (g^2/8)\sum_{i,a}(\varepsilon_{ijk} f_{abc} A_{j,b} A_{k,c})^2$
from [`ChapterYangMillsK0ExcitationGap.lean`](BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean).
The adapted route separates exactly the two steps below; **Step 1 (Rellich compact resolvent & existence of a positive-energy ground unit eigenvector) is NOW PROVED UNCONDITIONALLY (2026-12-25) for all $SU(N)$ ($N \ge 2, g \ne 0$)** (`ymK0_compactFormEmbedding_of_confining`, `suN_ymK0_compactFormEmbedding`, `su2_ymK0_compactFormEmbedding`, `su2_ymK0_friedrichsResolvent_isCompactOperator`, `su2_ymK0Inner_exists_unit_eigenvector_pos`), leaving **only Step 2's positivity improving** (`K0SemigroupPositivityImproving`) open for the qualitative $k = 0$ excitation gap.

**Step 1 (compact resolvent and isolated bottom eigenvalue).** For the scalar model on
$\mathbb R^3$ with Hamiltonian $p_x^2 + p_y^2 + p_z^2 + x^2y^2 + x^2z^2 + y^2z^2$,
fixing one coordinate and using the 2D slice operator
$-\partial_x^2 - \partial_y^2 + (y^2 + z^2)x^2 \ge c\,(y^2 + z^2)^{1/3}$ gives a slicing
lower bound. Cyclic averaging over $(x, y, z)$ gives
$\hat H \ge C\bigl((x^2+y^2)^{1/3} + (y^2+z^2)^{1/3} + (z^2+x^2)^{1/3}\bigr) \ge C'|r|^{2/3}$,
and Rellich's criterion then gives compact resolvent and purely discrete spectrum.
For `SU(2)`, replace the three scalar coordinates $x, y, z$ by the gauge-field components
with spatial index $i = 1, 2, 3$: $x \leftrightarrow A_{1,a}$, $y \leftrightarrow A_{2,a}$,
$z \leftrightarrow A_{3,a}$, with colour index $a = 1, 2, 3$ (`N_c = 3`, nine real coordinates
`ymK0Coord 3 i a`). The quartic terms become the magnetic commutator terms
$\sum_{i,a}(\varepsilon_{ijk} f_{abc} A_{j,b} A_{k,c})^2$, so a slice fixes one
spatial-colour component `ymK0Coord 3 i a` and pairs the other spatial index with it.
The analogue of the slice bound is already formalized for all $SU(N)$, $N \ge 2$:
the trivial-center / adjoint-injectivity step `suNFabc_ad_injective`, the compact-sphere
$\ell^1$ bound `suNFabc_ad_l1_lower_bound`, and Simon's confining bound
`suN_ymK0_confining_bound`
($c_1 \sum_m \|\pi_m p\|^2 + c_2 \int \|A\| |p|^2 \le Q_{k=0}(p)$ for $g \ne 0$).
The `SU(2)` specializations are now also stated directly in
[`ChapterYangMillsK0ExcitationGap.lean`](BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean):
`su2_ymK0_confining_bound`, `su2_ymK0_inner_gap`, `su2_ymK0_outer_gap`,
`su2_ymK0_closure_floor`, `su2_ymK0_friedrichs_form_gap`, and
`su2_ymK0_friedrichs_coercive` (all `[propext, Classical.choice, Quot.sound]` only).
The `SU(2)` Step 3b interfaces are also stated directly: `su2_ymK0CompactFormEmbedding`,
`su2_ymK0_compactFormEmbedding_of_tail_tendsto`,
`su2_ymK0_compactFormEmbedding_iff_tail_tendsto`,
`su2_ymK0_compact_resolvent_of_compact_formExt`, and
`su2_ymK0_compact_resolvent_of_tail_tendsto`; they specialize the compact-embedding /
Galerkin-tail criterion to `SU(2)`, while the Galerkin-tail hypothesis itself stays open.
Two differences from the pasted proof matter. First, $V(A)$ vanishes on a higher-dimensional commuting-valley set
(`ymMomCont_valley_potential_zero`), not only on coordinate axes; the confining bound therefore
uses the centre/adjoint argument, not single-coordinate scaling. Second, the passage from the
confining lower bound to **compact resolvent / discrete spectrum** (`SM8` Step 3b) is now
**DISCHARGED UNCONDITIONALLY (2026-12-25)** via cutoff approximation and Hermite truncation
(`htrunc_tail_bound_of_ann`, `approxFormExt`, `isCompactOperator_formExt_of_confining`,
`ymK0_compactFormEmbedding_of_confining`, `suN_ymK0_compactFormEmbedding`, and
`su2_ymK0_compactFormEmbedding`), yielding `su2_ymK0_friedrichsResolvent_isCompactOperator` and
the unconditional positive-energy unit ground eigenvector
`su2_ymK0Inner_exists_unit_eigenvector_pos` (`g ≠ 0`), with arbitrary-$SU(N)$ lifting of the
`su2_*` eigenvector/gap corollaries remaining mechanical under `Y14b`.

**Step 2 (non-degeneracy of the ground state via positivity improving).** For the scalar
model, $V \ge 0$ scalar and the strictly positive free heat kernel give, by Trotter's
product formula, that $e^{-t\hat H}$ is positivity improving. A real ground state then has
nodeless absolute value; two orthogonal ground states cannot both be strictly one-signed,
so the bottom eigenspace is one-dimensional and $E_1 - E_0 > 0$. On the `SU(2)` `k = 0` core
the same mechanism is the natural candidate: `ymK0Model` is a finite-dimensional
$L^2(\mathbb R^9)$ Schrödinger form with a scalar non-negative magnetic potential and
Laplacian kinetic part, so Trotter positivity improving can be stated directly for the
`k = 0` inner Friedrichs realization. The Lean ingredients already present are the spectral
PVM `ymK0InnerPvm`, the variational minimizer-to-eigenvector theorem
`ground_state_eigenvector_of_formGap` / `ymK0Inner_ground_state_of_minimizer`, and the
simplicity interface `HasK0InnerSimpleGroundState`,
`ymK0InnerPvm_eq_inner_smul_of_simple_ground`, `ymK0InnerPvm_rank_one_of_simple`,
`ymK0InnerPvm_simple_ground_range_eq_span`, `ymK0InnerPvm_simple_ground_apply_eq_zero_iff`,
and `ymK0InnerPvm_simple_ground_excited_support`. The elementary `L²` cone ingredient is now
proved: `L2Nonnegative`, `L2StrictlyPositive`, `ne_zero_of_l2StrictlyPositive`,
`inner_re_pos_of_strict_positive_nonnegative`, `l2Nonnegative_of_l2StrictlyPositive`,
`inner_re_pos_of_l2StrictlyPositive`, and `inner_ne_zero_of_l2StrictlyPositive` (two strictly
positive states have positive real inner product and are not orthogonal). The semigroup
interface `K0SemigroupPositivityImproving` is now defined, with scale preservation
`l2Nonnegative_smul_of_pos` / `l2StrictlyPositive_smul_of_pos` and the conditional
consequences `l2StrictlyPositive_of_positivityImproving_scale`,
`l2StrictlyPositive_of_positivityImproving_ground_eigenvector`,
`inner_re_pos_of_positivityImproving_ground_eigenvectors`, and
`inner_ne_zero_of_positivityImproving_ground_eigenvectors`: a positivity-improving semigroup
makes a nonnegative nonzero ground eigenvector strictly positive and makes two such
eigenvector candidates non-orthogonal. The real-eigenvector decomposition `L2Real` /
`l2Real_eq_posReal_sub_negReal` (with disjoint positive and negative parts) and the
Perron–Frobenius uniqueness theorem `l2_eigenvector_proportional_of_positivityImproving`
(a positivity-improving operator at the top of its numerical range has at most one
real-valued eigenvector there), with semigroup specialization
`l2_eigenvector_proportional_of_positivityImproving_semigroup` and
`l2_eigenvector_proportional_of_positivityImproving_nonnegative`, add the cone-level
uniqueness step. The real/imaginary decomposition `l2RealPart` / `l2ImagPart`
(`eq_l2RealPart_add_smul_l2ImagPart`) and
`l2_eigenvector_proportional_of_positivityImproving_conjInvariant` extend that
uniqueness from real-valued eigenvectors to every complex eigenvector of a
conjugation-invariant operator. The resolvent bridge is now proved:
`friedrichsResolvent_numericalRange_bound` gives the top-of-numerical-range bound for
`(P + 1)⁻¹` from a core form gap, `friedrichsOp_eigen_to_resolvent_eigen` transfers
`μ`-eigenvectors of the Friedrichs operator to `1 / (μ + 1)`-eigenvectors of
`(P + 1)⁻¹`, and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving`
concludes `HasK0InnerSimpleGroundState` from a form gap `μ > 0`, positivity improving and
conjugation invariance of the Friedrichs resolvent, and the existence of a nonnegative unit
`μ`-eigenvector. Conjugation invariance of the concrete `k = 0` inner Friedrichs
resolvent is now proved (`conjL2_friedrichsResolvent_ymK0PosSymOp`), so the bridge
also holds without that hypothesis
(`hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`).
The real-eigenvector lemma `exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector`
produces a nonnegative unit eigenvector from a real one, so
`hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector`
needs only a real unit `μ`-eigenvector. The conjugation-invariance lemma
`exists_l2Real_eigenvector_of_conjInvariant` turns any nonzero `μ`-eigenvector of a
conjugation-invariant operator into a real unit eigenvector, so
`hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector` needs
only a unit `μ`-eigenvector. The compact-operator theorem
`exists_unit_eigenvector_of_isCompactOperator_pos` gives a unit eigenvector at `‖T‖` for any
compact positive self-adjoint operator; its specializations
`friedrichsResolvent_exists_unit_eigenvector_of_compact`,
`ymK0Inner_exists_unit_eigenvector_of_compact_resolvent`, and
`ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding` turn compactness of the
`k = 0` inner resolvent (or its form embedding) into existence of a unit inner eigenvector
at a real energy. Still open: prove positivity improving (or an
equivalent Perron–Frobenius theorem on the `k = 0` inner semigroup), hence rank-one ground
projection and a qualitative positive excitation gap. Two honest caveats remain. (i) The physical 1-Universe `SU(2)` gap is not
the `k = 0` core gap alone: Step 2b (`k → 0` strong-resolvent continuity under the
`book.tex` concentration/observable limit) and the `P_tot = 0` gauge-reduced sector still
have to be carried. (ii) Global colour-singlet restriction: **`ymK0_simpleGround_real_colorInvariant`** (proved
2026-12-25) shows that any simple real ground eigenvector is automatically global-$SU(N)$
colour-invariant — so once full-space positivity improving gives a simple nodeless ground state
$\psi_0$ and gap $\delta > 0$ on $\psi_0^\perp$, restricting to the global colour-singlet sector
automatically retains $\psi_0$ and inherits $\lambda_1^{\mathrm{singlet}} - \lambda_0 \ge \delta > 0$
(no separate positivity-improving proof on the projected sector is required; formalizing that
short corollary is `Y14c` in [`PLAN_LEAN_SPECIALIST_QYM_FLOW.md`](PLAN_LEAN_SPECIALIST_QYM_FLOW.md)).

**Lean targets in order.** (1) **DONE:** the `SU(2)` specialization of
`suN_ymK0_confining_bound` and its gap consequences are the six `su2_ymK0_*` theorems above.
(2) **DONE (2026-12-25):** Step 3b compact resolvent is unconditionally discharged for all
$SU(N)$ ($N \ge 2, g \ne 0$) via `htrunc_tail_bound_of_ann`, `approxFormExt`,
`isCompactOperator_formExt_of_confining`, `ymK0_compactFormEmbedding_of_confining`,
`suN_ymK0_compactFormEmbedding`, and `su2_ymK0_compactFormEmbedding`, yielding
`su2_ymK0_friedrichsResolvent_isCompactOperator` and `su2_ymK0Inner_exists_unit_eigenvector_pos`
(mechanical arbitrary-$SU(N)$ lifting of `su2_*` is tracked under `Y14b`). (3) **PARTIAL — ONLY `K0SemigroupPositivityImproving` (+ arbitrary-$SU(N)$ lift & colour-singlet corollary `Y14`) remains:** the `L²` cone ingredient is proved (`L2Nonnegative`, `L2StrictlyPositive`,
`inner_re_pos_of_strict_positive_nonnegative`, `inner_ne_zero_of_l2StrictlyPositive`), and
the semigroup predicate `K0SemigroupPositivityImproving` together with its conditional
strict-positivity and non-orthogonality consequences
(`l2StrictlyPositive_of_positivityImproving_ground_eigenvector`,
`inner_re_pos_of_positivityImproving_ground_eigenvectors`) is formalized, together with the
real-eigenvector positive/negative decomposition, the conjugation lemmas `coeFn_star_l2`,
`star_add_l2`, `star_sub_l2`, `star_smul_l2`, `star_star_l2`, and the positivity-improving
eigenvector uniqueness theorems `l2_eigenvector_proportional_of_positivityImproving` /
`l2_eigenvector_proportional_of_positivityImproving_conjInvariant`; the resolvent bridge `friedrichsResolvent_numericalRange_bound` / `friedrichsOp_eigen_to_resolvent_eigen` / `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving` connects the top-of-numerical-range bound and the Perron–Frobenius uniqueness theorem to `HasK0InnerSimpleGroundState`; the concrete conjugation invariance `conjL2_friedrichsResolvent_ymK0PosSymOp` (using the helper `friedrichsResolvent_friedrichsOp_add` and the real-coefficient core conjugation `BookProof.Phi4.conjL2_extension_intertwines`) is proved, and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete` drops the conjugation-invariance hypothesis from the bridge; `exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector` turns a real top eigenvector into a nonnegative unit eigenvector, and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector` drops the nonnegativity assumption from the existence hypothesis; `exists_l2Real_eigenvector_of_conjInvariant` turns any nonzero real-eigenvalue eigenvector of a conjugation-invariant operator into a real unit eigenvector, and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector` drops the realness assumption, needing only a unit eigenvector at `μ`; conversely, `friedrichsResolvent_eigen_to_friedrichsOp_eigen` / `friedrichsResolvent_real_eigen_to_friedrichsOp_eigen` / `ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen` turn resolvent eigenvectors at real `lam ≠ 0` into inner unit eigenvectors at energy `lam⁻¹ - 1`; a unit minimizer of the `k = 0` inner quadratic form supplies that unit eigenvector via `ymK0Inner_ground_state_of_minimizer`, so `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer` concludes `HasK0InnerSimpleGroundState` from positivity improving plus such a unit minimizer. Both Step 3c bridges are also specialized to the `SU(2)` core on `L²(ℝ⁹)` as `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector` and `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer`, with the `SU(2)` minimizer-to-eigenvector bridge `su2_ymK0Inner_ground_state_of_minimizer` and the concrete conjugation-free bridge `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`; the resolvent-to-eigenvector bridge is specialized as `su2_ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen`, and the converse eigen-to-resolvent bridge is specialized as `su2_ymK0Inner_eigen_to_resolvent_eigen`; the resolvent numerical-range bound is specialized as `su2_ymK0_friedrichsResolvent_numericalRange_bound`, and compactness plus positivity improving gives a nonnegative top eigenvector via `su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector`; the resolvent norm is positive via `su2_ymK0_friedrichsResolvent_norm_ne_zero`, and compactness plus positivity improving then give a nonnegative unit inner eigenvector at energy `‖(P + 1)⁻¹‖⁻¹ - 1` via `su2_ymK0Inner_exists_nonnegative_unit_eigenvector_of_resolvent_compact_positivityImproving`. The remaining existence input (a unit inner eigenvector) now follows from compactness of the `k = 0` inner resolvent via `friedrichsResolvent_exists_unit_eigenvector_of_compact` / `ymK0Inner_exists_unit_eigenvector_of_compact_resolvent` / `ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding`. Since the `SU(2)` Step 3b compactness `su2_ymK0_compactFormEmbedding` is unconditional for `g ≠ 0`, its direct compositions `su2_ymK0_friedrichsResolvent_isCompactOperator` and `su2_ymK0Inner_exists_unit_eigenvector` also hold unconditionally for `g ≠ 0`; the unconditional inner form gap then gives a positive-energy unit inner eigenvector `su2_ymK0Inner_exists_unit_eigenvector_pos` (`g ≠ 0`) and a unit concrete resolvent eigenvector `su2_ymK0Inner_exists_resolvent_unit_eigenvector` at an eigenvalue in `(0, 1)`; unconditional compactness then discharges the compactness hypothesis in `su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector_of_positivityImproving` and in the positive-energy nonnegative unit inner eigenvector `su2_ymK0Inner_exists_nonnegative_unit_eigenvector_pos_of_positivityImproving`, upgraded to strictly positive vectors by `su2_ymK0_friedrichsResolvent_top_eigenvector_strictlyPositive_of_positivityImproving` / `su2_ymK0Inner_exists_strictlyPositive_unit_eigenvector_pos_of_positivityImproving`, to a simple top resolvent eigenvector by `su2_ymK0_friedrichsResolvent_top_eigenvector_unique_of_positivityImproving`, to an explicit top-energy `HasK0InnerSimpleGroundState` at `‖(P + 1)⁻¹‖⁻¹ - 1` by `su2_hasK0InnerSimpleGroundState_top_of_positivityImproving`; the top energy is strictly positive for `g ≠ 0` by `su2_ymK0_friedrichs_form_gap_top_pos`, and the sharp top-energy form gap `su2_ymK0_friedrichs_form_gap_top` combines with compact resolvent and the simple top state to give an excited-state orthogonal-complement form gap `su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving` (`δ > 0`, `g ≠ 0`, positivity improving still the only remaining Step 3c input); the operator corollaries `su2_ymK0Inner_no_excited_eigenvalue_below_gap_of_positivityImproving` (no orthogonal-complement real eigenvalue below `μ + δ`), `su2_ymK0Inner_excited_coercive_of_positivityImproving` (`(μ + δ − λ)‖y‖ ≤ ‖A y − λ y‖` off the top ground vector), and `su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving` (explicit contraction constant `1 / (μ + δ + 1)` for the concrete resolvent on the orthogonal complement of the top ground vector, in operator-norm and numerical-range form) follow. The zero-momentum fibre model inherits the same bound via its domain and resolvent equalities, giving `su2_ymK0FiberModel_zero_excited_resolvent_bound_of_positivityImproving`, and the fibre form-gap, no-eigenvalue and coercivity corollaries transfer by the same domain/operator comparison `su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe` as `su2_ymK0FiberModel_zero_exists_excited_form_gap_of_positivityImproving`, `su2_ymK0FiberModel_zero_no_excited_eigenvalue_below_gap_of_positivityImproving`, and `su2_ymK0FiberModel_zero_excited_coercive_of_positivityImproving`; at the top energy `μ = ‖(P + 1)⁻¹‖⁻¹ - 1`, the `SU(2)` inner PVM package `su2_ymK0InnerPvm_top_ground_projection_of_positivityImproving` records `p (Iio μ) = 0`, `p (Ioo 0 μ) = 0`, the rank-one projection at `{μ}`, and the complementary projection on `(μ, ∞)`; the geometric iterate decay `su2_ymK0Inner_excited_resolvent_iterate_bound_of_positivityImproving` / `su2_ymK0FiberModel_zero_excited_resolvent_iterate_bound_of_positivityImproving` gives `‖(P + 1)⁻¹ ^ n u‖ ≤ (1 / (μ + δ + 1))^n ‖u‖` on `ψ⊥` for every `n`. **2026-12-25 `Y14` UPDATE — QUALITATIVE `k = 0` EXCITATION MASS GAP PROVED UNCONDITIONALLY FOR ALL $SU(N)$ ($N \ge 2, g \ne 0$):** [`ChapterYangMillsK0FreeResolvent.lean`](BookProof/Qym/ChapterYangMillsK0FreeResolvent.lean) and [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) (audited in [`Work/YangMillsK0MassGapAudit.lean`](Work/YangMillsK0MassGapAudit.lean): 18/18 theorems strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`) unconditionally discharge `Y14` (`ymK0_friedrichsResolvent_positivityImproving`) with no Brownian motion, Feynman–Kac, or Trotter formula (Gaussian heat kernel, truncated-potential Neumann series, support commutation, 1D `H¹`-slice connectedness), proving the qualitative physical 1-Universe rest-frame (`k = 0`) excitation mass gap $M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$, global-$SU(N)$ colour-singlet sector inheritance, and PVM spectral gap for all $SU(N)$ (`N ≥ 2, g ≠ 0`), plus explicit `SU(2)` and `SU(3)` specializations. Quantitative SIRK lower bounds (`SM7`/`Y15b`/`YA8(a)-(b)`), unshifted `U4` ground-energy floor separation, empty $\Omega_{\mathrm{out}}$, and the formally distinct Clay/OS 4D continuum Yang–Mills Millennium statement remain strictly separate and OPEN.

Still in the `ChapterYangMillsK0ExcitationGap.lean` ledger: Step 2b only for general bounded observables (now closed for bounded continuous-in-`k` observables under `Y15a` in `ChapterYangMillsExistenceUniqueness.lean`), `SM7` quantitative SIRK lower bounds, $n \ge 2$ relative momenta, and the Clay/OS 4D continuum Yang–Mills mass gap; closing `Y14` immediately feeds [`cftproof.md`](cftproof.md) **`WR7`** (rest-frame `OS2`/`OS4` closure on $\omega_1$). |

---

### Rest-frame center-of-mass scope, experimental relevance & bridge to `cftproof.md` (`WR1`–`WR7`, 2026-12-22)

- **Experimental physics vs. formal Clay Millennium wording (center-of-mass scope):**
  - Every real experimental / physical system admits a center-of-mass reference frame ($\vec{P}_{\mathrm{tot}} = \vec{0}$). The only excluded kinematics is a strictly isolated lightlike particle (such as a single isolated photon, which needs no interacting field theory anyway); multi-photon systems and photons interacting with matter admit a center-of-mass frame and are fully covered in this formalism.
  - Fixing $\vec{P}_{\mathrm{tot}} = \vec{0}$ reduces 4D Euclidean $O(4)$ to its exact stabilizer $\operatorname{Stab}_{O(4)}(\vec{P}_{\mathrm{tot}} = \vec{0}) = O(3) \times \mathbb{Z}_2^\Theta$ (spatial rotations + time reflection) together with $\mathbb{R}_\tau$ Euclidean time translations. Boosting global rest-frame eigenstates $(M_n, \vec{0}) \mapsto (\sqrt{M_n^2 + |\vec{P}|^2}, \vec{P})$ to other inertial frames is handled at the level of global relativistic quantum mechanics on total 4-momentum (already formalized in `Book/`), without requiring local field-theoretic 4D $O(4)$ covariance.
  - Therefore, the distinction between our rest-frame target (`SM8` + `SM7` + [`cftproof.md`](cftproof.md) `WR1`–`WR4`, `WR7`) and the formal Clay Millennium Prize wording (local 4D Wightman/OS $O(4)$ covariance + local microcausality `WR5` across all frames) is **irrelevant for experimental physics**; **mathematically**, both boundaries remain strictly separate in Lean statements and non-claim gates so no theorem is overstated beyond its proved hypotheses.
- **Direct consequences for [`cftproof.md`](cftproof.md) (`WR1`–`WR4`, `WR7`) once `SM8` closes:**
  - *Simplified Wick rotation & exact `OS2` Reflection Positivity:* Without forcing 4D $O(4)$-symmetric regulators $R_\kappa(q_4^2 + |\vec{k}|^2)$, equal-time 3-momentum regulators $R_\kappa(|\vec{k}|)$ preserve exact `OS2` ($\langle \Theta F, F \rangle_E = \|\sum_r c_r \Phi_r\|^2 \ge 0$) at every scale $\kappa \ge 0$, and the unique strictly positive 1-Universe ground state $\omega_1 = C^\dagger(\psi_0)\Omega_{\mathrm{out}}$ resolves the empty-$\Omega_{\mathrm{out}}$ triviality in `WR2` with full forward-tube Wick rotation and no artificial $\beta$-damping.
  - *Temporal `OS4` clustering, vacuum uniqueness, and spatial clustering under $\vec{P}_{\mathrm{tot}} = \vec{0}$:* Supplies intrinsic exponential temporal clustering at rate $M_{\mathrm{phys}} > 0$ inside $N_{\mathrm{out}} = 1$ (bypassing [`CFT_REVIEW.md`](CFT_REVIEW.md)'s `H + μN` cancellation refutation) and a 1D stationary subspace $\mathbb{C}\omega_1$. Under $\vec{P}_{\mathrm{tot}} = \vec{0}$, monotonicity $h(\vec{q}) \ge h(\vec{0})$ gives uniform-in-$\vec{q}$ gaps $\ge M_{\mathrm{phys}}$ for non-$0^{++}$ channels (e.g. $2^{++}, 0^{-+}$), while keeping explicit QYM's $0^{++}$ recoil branch and linear valley-confinement vs. complexified-$\vec{q}$ boundary ([`cftproof.md`](cftproof.md) §1b).
  - *Global-$SU(N)$ singlet ground state (refining Step 2 caveat (ii)):* Once Step 2 proves uniqueness of the full-$L^2$ ground state $\psi_0$ (`HasK0InnerSimpleGroundState`), commutation of $h(\vec{0})$ with `ymColourRotationU` ([`ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean)) and triviality of 1D characters of connected simple $SU(N)$ automatically force $\psi_0$ to be a **global $SU(N) \times O(3)$ colour singlet**; restricting to the global-colour-singlet subspace therefore preserves $\psi_0$ and cannot shrink the excitation gap $\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$ (local gauge projections remain separate as noted in caveat (ii)).
  - *Additional `cftproof.md` unlocks (`WR7`):* Uniform-in-$T$ partition-mass lower bound $Z \ge |\langle \psi_0, |0\rangle\rangle|^2 > 0$ ([`ChapterWeightedPathMeasure.lean`](BookProof/OSReconstruction/ChapterWeightedPathMeasure.lean)), exponential imaginary-time vacuum projection (`H5`–`H6`), trace-class KMS states ($0 < Z_\beta < \infty$), norm-resolvent convergence (`CF2`/`H4`), non-circular separation for [`CFT_REVIEW.md`](CFT_REVIEW.md) Claim A, and uniform IR resolvent stability $\le 1/M_{\mathrm{phys}}$ down to $\kappa = 0$ (`WR3`).

---

## Which Gauss calculation can enter a gap bound?

> **Scope note (2026-12-19, updated 2026-12-22):** The `2026-11-27..12-10` spatial-packet, stream-chart, and `2M`-tent sections below are **archived classical coordinate-space spatial-profile / finite-envelope comparison controls** (`ChapterYangMillsPacketBracket`, `GaussDilation`, `WeightedSpectator`, `FourthPacket`, `StreamTrace`, `Aligned*`). For the primary continuous `book.tex` nested-Fock QYM work order, follow **`SM1`–`SM8`** above rather than extending localized spatial-bump packet reductions.

The finite 99-coordinate Mehler realization now has a closed skew-adjoint generator
for each of its eight colour charges and a Stone flow for the self-adjoint charge.
Use this result when testing invariance under those rotations. A spatially varying
gauge parameter also translates the connection and multiplies it by a nonconstant
function. On Schwartz fields, `gaussTangent_fourier` gives both the derivative of
the parameter and the convolution with the connection.
[Finite charge and flow](BookProof/Qym/ChapterYangMillsGaussGenerator.lean) ·
[Spatial tangent and packet compression](BookProof/Qym/ChapterYangMillsMagneticPacket.lean)

A two-colour test now quantifies the distinction. On the scalar spatial profile
$w=e^{-\pi|x|^2}$ take parameters $wT^1,wT^2$ and input colour $T^2$. Compressing each
colour rotation separately replaces multiplication by $w$ by its mean $a$ in the
normalized $w^2 dx$ measure. Taking the commutator first uses the second moment $b$.
For the rotation part, the first colour component of the difference in the ordering of
`two_colour_projection_defect` is $-g^2(b-a^2)$, where $b-a^2=1/\sqrt8-8/27>0$.
These are moments of the scalar profile. The transverse profiles below have different moments.
The defect survives an increase of Krylov rank on this same spatial span.

### Current proof order · implementation review, 2026-12-08

**Proved at fixed width for $wT^1,wT^2$.** The bracket convention is $DF_2F_1-DF_1F_2$.
Differentiating the two affine fields gives a rotation by the product profile and the
translation $g\nabla(w^2)T^3$. For an orthogonal spatial projector $P$, $Q=I-P$, the
difference between projecting the bracket and bracketing the projected fields on a
retained input $A$ is $PL_2QF_1(A)-PL_1QF_2(A)$. Its norm is at most
$\|L_2\|\|QF_1(A)\|+\|L_1\|\|QF_2(A)\|$. For a fixed input the defect tends to zero
along nested subspaces with dense union. `tangentBracket_self` records that a field brackets to
zero with itself, and `tangentBracket_smul` that a common rescaling makes the bracket quadratic.
`packetBracketDefect_eq_zero_of_mem` (and its whole-space case `packetBracketDefect_top`) identify
a sufficient condition for zero defect. The two omitted terms can also cancel.
[Spatial bracket proofs](BookProof/Qym/ChapterYangMillsPacketBracket.lean)

1. **The signed output on the three packets is now computed.** Write $d=\nabla w$,
   $J=\|d\|^2$, $a=\int w|d|^2/J$ and $b=\int w^2|d|^2/J$. Both transverse
   pairings of $\nabla(w^2)$ vanish pointwise. Its orthogonal projection onto
   $\operatorname{span}(u,v,d)$ is $2a d$, with $2a=(8/9)\sqrt{2/3}$. The squared error
   per unit $J$ at a candidate $c d$ is $4(b-a^2)+(c-2a)^2$;
   `longitudinal_bracketGradient_error_min` and `longitudinal_bracketGradient_error_at_min`
   identify $c=2a$ as the minimizer with residual $4(b-a^2)$. The earlier $5/64$ is the
   curvature-energy integral $\int|u\times d|^2$. Use the signed projection for the
   charge calculation. [Three-packet projection](BookProof/Qym/ChapterYangMillsPacketBracket.lean) ·
   [Curvature integral](BookProof/Qym/ChapterYangMillsMagneticPacket.lean)
2. **One bracket is exact after finite spatial refinement.** Let $W$ multiply a spatial
   vector field by $gw$. Given a $D$-dimensional real trial space $U$, take
   $S=WU+\operatorname{span}(d)$ and $K=U+S+WS$. Then $\dim K\le3D+2$. Compress both
   tangents to $K$, or to any larger closed space. Their bracket agrees with the full
   field for every three-colour input over $U$. The bound counts spatial vector profiles
   per colour. For the two transverse profiles it gives at most eight. This is exact
   simultaneously on the fixed trial, independently of its Hermite occupation or SIRK rank.
   [Finite enrichment theorem](BookProof/Qym/ChapterYangMillsPacketBracket.lean)
3. **Repeated rotations require new spatial directions.** The fields $w^n d$, $n\ge0$,
   are linearly independent in spatial $L^2$. A polynomial relation would hold pointwise
   by continuity, and on the positive coordinate axis it forces the polynomial to vanish
   at infinitely many distinct values of $w$. Consequently, for $g\ne0$, every finite span
   containing $d$ loses some direction under $W$. Use the finite enrichment to evaluate a
   specified bracket. Control repeated actions by approximation on a stated domain.
   [Finite-span obstruction](BookProof/Qym/ChapterYangMillsPacketBracket.lean)

**The main open question is the energy of a physical lift.** There is now an explicit
noncommuting transverse ray whose energy on its induced curve tends to zero after minimizing
the spatial metric over every real SU(2) Schwartz gauge tangent. Its compact amplitude wave
has finite energy and positive norm. The physical U4 question is whether normalized states
in the domain of the full inner form can approach those energies. One two-dimensional test now survives the full local Gauss minimization. At fixed spatial
width, `nestedStreamPlane_horizontal` preserves the ambient metric on an entire
noncommuting plane. The two packets have positive masses and positive mixed curvature for
every $g\ne0$. `nestedStreamPlane_floor` gives a positive absolute energy on the induced
plane for every smooth compactly supported complex amplitude. The test for a physical lift
now concerns the conditional measure and energy when the other coordinates are restored.
[Construction and horizontal metric][spectator] · [Induced energy floor][measured-spectator]

- **Weighted spectator floors & complex closure**
  ([Weighted spectator](BookProof/Qym/ChapterYangMillsWeightedSpectator.lean)):
  `weighted_spectator_floor_cbrt`, `weighted_spectator_floor_complex`,
  `exists_measured_spectator_floor_complex`, and `orbit_spectator_floor_uniform` lift the
  two-mode cube-root floor to complex amplitudes and sequential closure, and confirm the
  one-parameter orbit chart holds uniformly in background radius at fixed width.
- **Transverse chart, Grassmannian slice, rank-$k$ volume floor & SIRK budget pricing**
  ([Transverse chart](BookProof/Qym/ChapterYangMillsTransverseChart.lean),
  [Spectator chapter](Book/YangMillsSpectators.lean), checked numerically by
  [check-mixed-slice-floor.py](scripts/check-mixed-slice-floor.py)):
  `projectedGram_det_eq_prod_eigenvalues` evaluates the non-diagonal overlap spectrum without a
  diagonal ansatz; `projectedVolume_conditional_of_quadratic`, `projectedMeasure_bounds_of_quadratic`,
  and `projectedKinetic_bounds_of_quadratic` derive the measure and kinetic-form sandwiches from the
  quadratic-form test and total removed length; `grassmannSlice_quotient_measure` separates the
  vanishing orbit slice from the transverse quotient; `tiltFamily_volume_ge_sqrt_pow` gives
  $(\sqrt{\delta})^n$ on per-mode tilts and `mixTilt_volume_uniform` gives $\sqrt{\delta}$
  independent of mode count; and the rank-$k$ tilt family `rankKTilt_volume_floor_of_unit_columns`
  derives $\delta^{k/2}$ purely from unit columns and $\sum_i \sin^2\theta_i \le 1 - \delta$
  (proved sharp on the constant spectrum `rankKTilt_volume_constantCoefficients`, sharp for the
  quantitative eigenvalue gap $\sqrt{\delta^{k-1}(\delta+\varepsilon)}$ via
  `rankKTilt_volume_gapCoefficients`, realized at prescribed angles via
  `rankKTilt_volume_floor_scaledConstant`, and tied directly to the omitted-space SIRK budget by
  `rankKTilt_sirk_budget`, `rankKTilt_sirk_budget_le_chart`, and `chart_sirk_error_le_budget`).
  **Honest boundary:** on a physical local gauge projection, the uniform total-removed-length input
  $\sum_i \sin^2\theta_i \le 1-\delta$ and uniqueness of the physical quotient measure remain to
  be discharged.
- **Closed second-quantized `dΓ(A)` and `2M`-dimensional `±1`-commutator U-SIRK**
  ([Fock graph closure](BookProof/Qym/ChapterYangMillsSecondQuantizationFockGraphNorm.lean),
  [Tensor graph closure](BookProof/Qym/ChapterYangMillsSecondQuantizationGraphNorm.lean),
  [Stone product flow](BookProof/Qym/ChapterYangMillsSecondQuantizationStone.lean),
  [Ultrafinitist SIRK §8](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean),
  [UltrafinitistSMK](Book/UltrafinitistSMK.lean)):
  both Fock routes now prove closability of the finite-particle graph
  (`closure_finGraph_single_valued`), dense `closureDom`, and a closed linear graph
  (`isClosed_graph_closureOp`). Meanwhile, the ultrafinitist spectral-ascent and U-SIRK plan
  below now rests **solely on the `2M`-dimensional `±1`-commutator mirrored-tent theory**
  (`Fin (2 * M) → ℚ`, `[a_M, a_M†] = ±I`, `‖tentCommMat M‖_op = 1`); all non-`±1`-commutator
  theories (`I - (2/M) N̂` and `(M+1)` `I - (M+1) Π_M`) are archived in
  [UltrafinitistAlternativeCCR](Book/UltrafinitistAlternativeCCR.lean).
- **Arbitrarily large (non-ultrafinitist) CRT finite-precision SIRK & real↔`2M` U-SIRK bridge**
  ([CRT precision bridge](BookProof/Sirk/ChapterSirkCrtPrecision.lean),
  [Budget envelope](BookProof/Sirk/ChapterBudgetEnvelope.lean),
  [Resolvent budget](BookProof/Qym/ChapterYangMillsResolventBudget.lean),
  [Transverse chart](BookProof/Qym/ChapterYangMillsTransverseChart.lean)):
  models numerical finite precision by arbitrarily large CRT residue systems
  (`CrtSystem k`, `exists_crtSystem_gt` — no ultrafinitist scalar ceiling), making the original
  real/complex Hashimoto–Nodera maximum error depend explicitly on `(P, S)`
  (`sirk_max_error_crt_explicit`, `sirk_error_le_budget_crt`, `chart_sirk_error_le_budget_crt`),
  with vanishing limit as `m / S_m → 0` (`sirk_max_error_crt_tendsto_zero`) and fixed-precision
  floor `1/S` (`sirk_fixed_precision_floor`, `fixed_crt_scale_unbounded`). Isometrically lifts
  rational `2M` `±1`-commutator `U-SIRK` into complex Hilbert space (`tent_uSirk_to_real_sirk_exact`)
  with a two-sided `O(1/S)` bridge (`real_sirk_vs_ultrafinitist_crt_bridge`,
  `real_vs_uSirk_error_diff_le`) that collapses to exact equality on CRT-representable rational
  inputs (`real_eq_uSirk_error_of_exact_crt`; `M = 2`, `P = 105`, `S = 4` witness
  `crt_tent_m2_entry00_exact`), alongside explicit U2/U3/U4 CRT transfer gates
  (`errorBudget_crt_nonGrowth`, `uniform_resolvent_envelope_crt`, `crt_u4_resolvent_gap_explicit`,
  `crt_u4_transfer_from_uSirk`, `crt_uniform_mass_error_of_rayleigh_edges`).

[Widening after local Gauss minimization](#widening-after-local-gauss-minimization) ·
[Two spectator modes](#magnetic-energy-of-two-spectator-modes) ·
[Finite `2M` tent U-SIRK](#ultrafinitist-to-kopperman-spectral-ascent-and-the-horizonkrylov-coupling-m--m--2026-11-27-updated-2026-12-06)

On a proposed physical core, identify the quotient measure and closed kinetic form. Test
the background dependence of its conditional density on the fixed-width pair. The fixed-input
bracket estimate controls a spatial $L^2$ error. For the independent solver proof use the `2M`-tent
physical-sector residual and `tentShiftInvert_mirror_bound`. The moment and diagonal replays are
routine follow-up work.
[Packet charge](BookProof/Qym/ChapterYangMillsPacketCharge.lean) ·
[Two-horizon comparison](#compare-a-shifted-solve-at-two-2m-tent-horizons)

**A strategy for U4 and its failure test.** Keep one interacting spectator pair at a
fixed physical width $\ell$ while widening the head to $L$. For this pair the mixed
curvature $K$ stays positive. The flat two-variable inequality is already uniform in
the frozen connection. The missing estimate concerns the actual conditional form on
these two coordinates in the gauge quotient. Test it first with the widened stream as
background, allowing an arbitrary correlated complex amplitude.

1. In a finite regular quotient chart, disintegrate both norm and form over the same
   remaining coordinates $z$. Compute the conditional density $\rho_z(s,t)$, including
   the chart Jacobian, and justify the two kinetic coefficients by the cotangent bound.
   Verify that fibre restrictions of the physical core lie in the domain of the plane
   inequality. If a chart ends at a gauge-slice boundary, its boundary conditions enter
   this step.
   For a positive reference density with a known fibre floor, bound the oscillation of
   $\log(\rho_z/\rho_{\rm ref})$ on the whole fibre. A bound $C$ costs a factor
   $e^{-C}$ and allows arbitrary normalization depending on $z$. For a determinant
   density the derivative to test is $\tfrac12\operatorname{tr}(G^{-1}\partial G)$
   plus the derivative of the log Jacobian. The weighted drift estimate is another
   sufficient test when a density ratio is unbounded.
2. On the third-colour background below the raw minimum eigenvalue fails, but the
   conditional drift and the energy floor are uniform for one compact gauge generator.
   The common-plateau calculation below extends that bound across noncommuting
   gauge refinements, including repeated brackets. For unrestricted local Gauss
   minimization on the same three amplitudes, Lean verifies a positive trace capacity,
   a two-sided relative density bound and a fixed-width conditional energy floor for
   complex test functions, uniform in the frozen amplitude. This floor also holds with
   a fourth independent first-colour packet spatially orthogonal to the inner stream.
   Aligning the fourth profile with the inner stream produces two collapsing directions.
   The next measure comparison must account for both.
   The width $\ell$ must be available along the matched physical trajectory.
3. Keep the energy origin of the physical one-particle Hamiltonian in this comparison.
   If a reference subtraction is present, include its full cost. A fixed spectator
   can contribute the same energy to the trial and the reference, as
   `magnetic_spectator_reference_difference` shows for decoupled magnetic modes.
   A positive floor after that accounting, uniform in $z,L$ and the regulator at
   matched physical parameters, integrates to a floor on the physical core if the
   selected fibres cover it. For the density-ratio test the numerical target is
   $\inf(e^{-C}m_{\rm ref}-E_{\rm sub}-E_{\rm loc})>0$ in physical energy units.
   Here $E_{\rm sub}$ bounds any subtraction actually present, and $E_{\rm loc}$ bounds
   the localization error if several charts are patched by a partition of unity.
   A single global disintegration has $E_{\rm loc}=0$. Check remaining sectors and
   extend the inequality from a core to the closed form.
4. If instead normalized lifts of widened trials into the **same full physical form**
   have energies tending to zero, its absolute positive floor is impossible. The
   induced-plane $1/L$ estimate supplies trial marginals for this test. Increasing
   occupation or Krylov order at fixed spatial span does not decide the lift cost.
   For a verified absolute floor $\mu$, the outer sector estimate gives $n\mu$ in
   particle number $n$. Identification with the reconstructed continuum generator
   is a further requirement for the Yang–Mills gap.

[Magnetic reference difference][spectator] · [Conditional form comparison][measured-spectator] ·
[Continuum generator and reconstruction](cftproof.md)

**From the physical form to a mass witness.** For the outer vacuum, U4 needs an absolute floor on
the whole physical one-particle space. For an inner excitation, U3 needs the edge above
the entire ground space. Supply spectral coverage and an error budget uniform in the
claimed ranks and spatial limits before applying the U5 margin test.
The three archival targets and their quantifiers
are listed in the [continuum work order](cftproof.md#three-continuum-reference-constructions).
At a proposed coupling, if the estimator $θ$ has total error at most $ε$, then
$θ>ε$ certifies positivity. To certify the stronger claim that the true mass exceeds
$ε$, exhibit a separate lower bound above $ε$, or prove $θ>2ε$ with that same budget.
Use October's separated trace test or a specified November matched-run insertion
to identify a physical channel. The massive QCD target fixes calibrated quark data
and leaves the particle spectrum open. [October trace](../OpenAI-YM-20261028/TraceBridge.lean) ·
[November hierarchy](../OpenAI-YM-20261104/lean/YangMills/Existence.lean) ·
[QCD target](../OpenAI-QCD-20261104/comparator/frozen/reference/YM/Massive/Target/Statement.lean)

## Local Gauss reduction of the soft trials · 2026-11-27

The original widened Gaussian has a detectable local charge at every width. A second
trial, with two transverse spatial profiles and all three colours, passes every
*projected* local charge test while its energy tends to zero. Restoring an omitted
longitudinal direction distinguishes these two tests of physicality.

**The original trial.** Let $f_L(x)=f_1(x/L)$ and let $X$ denote the raw coefficient
of $A_1^1$ along $f_L$, extracted by division by $M_L=\int f_L^2$. Choose the real
Schwartz gauge parameter $\omega_L=(x_1/L)f_L T^1$. Rotation about $T^1$ leaves
the measured colour component unchanged. Integration by parts gives
$$
\frac{1}{M_L}\int f_L\,\partial_1[(x_1/L)f_L] = \frac{1}{2L}.
$$
The trial has $\operatorname{sd}(X)=1/L$. Unit gauge time thus shifts the law of
$LX$ from $N(0,1)$ to $N(1/2,1)$. At time $2\pi$ its bounded test $e^{iLX}$ changes
in expectation by magnitude $2e^{-1/2}$. On a common charge domain, the weak
commutator and Cauchy–Schwarz give $\|G_{\omega_L}\psi_L\|\ge1/4$ for a unit trial
with this deviation. An invariant regular lift retaining that raw Gaussian marginal
is excluded. A physical quotient can eliminate the gauge coordinate altogether.
The smearing varies with $L$. Keeping $\omega_1$ fixed gives
$|L\,\delta X|\le 1/(M_1L^4)$, by moving the derivative onto $f_L$ and integrating
$x_1^2e^{-\pi|x|^2}$. At $L=8$ the measured standardized shifts are 0.5 and
0.00007531, respectively. [Schwartz pairing and Ward identities](BookProof/Qym/ChapterYangMillsPacketCharge.lean)

**A transverse test with an interaction.** At unit width put $w=e^{-\pi|x|^2}$,
$u=(-x_2,x_1,0)w$, $v=(0,-x_3,x_2)w$ and $A_i=u_i X+v_i Y$ for two colour triples.
The profiles are divergence-free, orthogonal, and have equal squared norm $M$.
For every Schwartz gauge parameter the projected gradient vanishes by integration
by parts. The projected colour rotation is skew, so the isotropic Gaussian in the
six standardized amplitudes is annihilated by all these charges. The cubic vanishes
by colour orthogonality, while $|X\times Y|^2$ contributes a positive quartic.
With $C=5\pi M$, $W=\int|u\times v|^2=5/(512\pi^2)$ and $M=2^{-3/2}/(2\pi)$,
the full trial energy on widened profiles is
$[6/(8M)+3C+3g^2W]/L$. At $g=2$ this gives $15.99217282/L$ in one occupied outer
sector. Add the profile $(\nabla w)(x/L)T^1$ and give its raw amplitude the same
deviation $1/L$. For the gauge parameter $w(x/L)T^1$ this amplitude translates
by $1/L$. The rotation still annihilates the seed and the charge norm is now
exactly $1/2$. [Ladder replay](../unfer/fock_sirk/tests/qym_magnetic_packet.rs) ·
[Continuous integrals](../unfer/scripts/check_qym_magnetic_packet.py)

**The price of freezing the local rotation.** For a unit-width field $A_i=u_i T^2$,
follow the gauge orbit generated by $wT^1$ for time $\tau$. In the full field,
$T^2$ rotates through angle $g\tau w(x)$ and the connection gains
$\tau\partial_i w\,T^1$. Differentiating that angle cancels the new curvature
commutator pointwise. Compressing the rotation to a constant angle loses the
cancellation. The magnetic half square increases by $5g^2\tau^2/128$, using
$\int |u\times\nabla w|^2=5/64$. For a field widened and scaled by $1/L$ the
excess is divided by $L$. Thus the naive seven-coordinate magnetic energy even
depends on the chosen representative of this one projected orbit.
[Curvature identities](BookProof/Qym/ChapterYangMillsMagneticPacket.lean) ·
[Exact rotation and integrals](../unfer/docs/qym_magnetic_packet.cdb)

**An exact slice for one gauge parameter.** Let $\ell=\nabla w$ and take
$\chi(A)=\langle \ell,A^1\rangle/\|\ell\|^2$, summed over spatial components.
The finite colour action obeys the group law and $\chi(A_\tau)=\chi(A)+\tau$.
Thus $\tau=-\chi(A)$ is the unique representative time giving $\chi=0$;
the Faddeev–Popov derivative along this orbit is one. This holds for every
field for which the pairing exists. Retain the position-dependent rotation
in the resulting orbit chart. At unit width its first two normalized multiplier moments are
$a=(2/3)^{5/2}$ and $b=2^{-5/2}$. The omitted squared norm per unit input is
$b-a^2=0.0450894525$. Let $r$ be the norm of the colour rotation of $(X,Y)$,
$J=\int |\nabla w|^2$, and $D=J+Mbg^2r^2$. The induced metric pairs an amplitude
velocity parallel to that rotation with the orbit velocity by $Magr$. Minimizing
over the orbit velocity gives the horizontal coefficient $M-(Magr)^2/D$,
between $M(1-a^2/b)$ and $M$. The other amplitude directions retain coefficient
$M$. There are two volume factors worth distinguishing when constructing the
quantum kinetic form. With $S=J+M(b-a^2)g^2r^2$, the orbit-chart volume density
per unit Haar parameter $d\tau$ is $M^3\sqrt S$; the horizontal Riemannian
density is $M^3\sqrt{S/D}$. Their ratio $\sqrt D$ is the orbit speed.
Identify the measure dictated by the physical Gauss construction and prove
the corresponding closed kinetic form. Use the two-smearing bracket above to test the energy on the enlarged span
and estimate the tails of further actions in the physical form norm.
The lower bound of 18.5 below applies to the original three fixed profiles.
[Metric bounds](BookProof/Qym/ChapterYangMillsMagneticPacket.lean)

### Widening after local Gauss minimization

At fixed bare coupling set $A_L(x)=L^{-1}A(x/L)$ and $V_L(x)=L^{-1}V(x/L)$. Define the
squared horizontal length by taking the infimum of $\|V-D_A\omega\|_2^2$ over all three
real Schwartz colour components of $\omega$. Pullback by $x\mapsto x/L$ is a bijection of
that gauge-parameter space. The derivative and commutator in $D_A\omega$ both acquire
$L^{-1}$, the curvature acquires $L^{-2}$, and spatial volume acquires $L^3$. Lean proves
the following identities for every $L>0$ without assuming that a minimizer exists.
$$
  h_{A_L}(V_L,V_L)=L\,h_A(V,V),\qquad B(A_L)=B(A)/L .
$$
Here $B(A)=\frac14\sum_{ija}\int |F_{ij}^a|^2$. Both identities concern the spatial
continuum in the real SU(2) block. [Spatial dilation proofs][gauss-dilation]

**A ray that survives the Gauss test.** Take a smooth compact stream function $u$ equal to
$x_2$ near the origin. Put $(\partial_2 u,-\partial_1 u,0)$ in the first colour and
$(0,-\partial_3 u,\partial_2 u)$ in the second. These fields are divergence-free,
and $[A_1,A_3]^3(0)=1$. At every amplitude $q$, integration by parts kills the gradient
pairing with $A$, and $\langle A_i,[qA_i,\omega]\rangle=0$ pointwise. Hence
$\|A-D_{qA}\omega\|_2^2=\|A\|_2^2+\|D_{qA}\omega\|_2^2$ for every local parameter.
The radial metric is the positive constant $\|A\|_2^2$. For the smooth amplitude bump
centered at $q=2$, the induced arclength density cancels in the Rayleigh quotient, and both
the inverse-metric kinetic term and the magnetic term scale as $1/L$.
`exists_soft_transverse_ray` gives a width beating any proposed positive floor on these
induced curves. On a regular $n$-parameter packet chart with a positive horizontal metric
$G$, the same normalization cancels $\sqrt{L^n}$ from its Riemannian volume.
[Transverse witness and finite-chart theorem][gauss-dilation]

**The measure changes the lift.** In a transported orthonormal spatial basis, an $L^2$
profile $e$ becomes $L^{-3/2}e(x/L)$. The widened connection $L^{-1}A(x/L)$ therefore
has coefficients $\sqrt L$ times its old coefficients. On the book's countable standard
Gaussian tail, the empirical mean of the first $N$ squared coefficients tends almost surely
to one. Multiplying every coordinate by $\sqrt L$ changes this limit to $L$. For $L>1$,
Lean proves mutual singularity, also for any absolutely continuous reweighting and its image.

There is a different outcome when only the finite head changes. Any head probability law
absolutely continuous with respect to the reference head admits a unit $L^2$ amplitude on
the unsplit Mehler space. Its squared amplitude has exactly the specified head law times
the original spectator law after coordinate splitting. This supplies a reference trial
before testing the physical form. Applying either result to QYM requires identifying its
measured coordinates and their law.
[Mehler lift and singularity][gauss-dilation] · [Coordinate split][coordinate-tail]

**Decision test for the full inner form.** Construct normalized Gauss-physical lifts
$\Psi_L$ on a common realization. If their energies are at most $E_1/L+\delta_L$ with
$\delta_L\to0$, a positive absolute floor is impossible there. Conversely, a claimed
uniform floor $\mu>0$ forces any such upper-error estimate to satisfy
$\delta_L\ge\mu-E_1/L$. Compute this cost using the physical measure, transverse kinetic
terms and head–tail couplings. The finite-head lift supplies a normalized reference trial.
Its physical form domain and energy still require proof.

### Magnetic energy of two spectator modes

Fix a Schwartz background connection $A$ and two real SU(2) fields $S,T$.
Suppose $[S_i,S_j]=[T_i,T_j]=0$ for every $i,j$, as happens for single-colour fields.
Let their independent centred coefficients $s,t$ have variances $v,w$. Write
$N(U)=\tfrac14\sum_{ija}\|U_{ij}^a\|_2^2$, put
$X_{ij}=g([S_i,T_j]+[T_i,S_j])$, and denote the first variations of curvature at $A$
in the two directions by $D_A S,D_A T$. The curvature of $A+sS+tT$ is exactly
$F(A)+sD_A S+tD_A T+stX$. The four coefficient functions $1,s,t,st$ are pairwise
orthogonal in the product law, so Lean gives the absolute magnetic energy
$$
  \mathbb E B(A+sS+tT)
  = B(A)+vN(D_A S)+wN(D_A T)+vwN(X).
$$
The proof establishes product integrability from the two second moments. The lower bound
$vwN(X)$ survives integration against any independent head probability law with finite
averaged energy. [Product identity and head average][spectator]

For a positive witness take the two colour projections of the compact transverse stream
above. Each is divergence-free. In zero-based indices $X_{02}^{2}(0)=g$, so $N(X)>0$
for $g\ne0$ by continuity. With these profiles and fixed $g$, a product lift with
$\mathbb E B\le C/L$ must satisfy $vw\le C/(L N(X))$. The book's Gaussian coordinates
have $v=w=1$. So do the standardized finite bit coordinates at every horizon
$M=4^q$. The finite proof uses the rational identities $\sum f=0$ and
$\sum f^2=\#\Omega$ on the uniform cube. No fourth-moment or limit estimate enters.
[Positive witness and finite-law bridge][spectator] ·
[Dyadic Gaussian moments](BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean)

The energy origin matters for the nested Fock step. When the head has zero mixed
curvature with each spectator, subtracting the same spectator energy at $A=0$ leaves
exactly $B(A)$. The positive constant occurs already in that reference. U4 uses the
absolute inner Hamiltonian in $d\Gamma(h)$. To apply this test there, identify two such
profiles and their conditional law in the physical Gauss quotient, together with the
energy convention of $h$.
[Reference difference][spectator] ·
[Outer energy convention](#u4-supply-the-absolute-bound-when-the-final-claim-is-the-outer-vacuum-gap)

**Correlated trials with flat kinetic energy.** There is a stronger test when two fixed
transverse coordinates carry Lebesgue measure and the kinetic form dominates
$\alpha\|\partial_s\Psi\|^2+\beta\|\partial_t\Psi\|^2$, with $\alpha,\beta>0$.
Put $K=N(X)>0$. For every background $A$ the *unshifted* flat form then satisfies
$$
   E_A(\Psi)\ \ge\ (\alpha\beta K/4)^{1/3}\|\Psi\|_2^2 .
$$
Here $\Psi$ can be any smooth compactly supported two-variable wave. Its squared amplitude
may correlate $s$ and $t$. The estimate extends to the closure of this test form.

1. Complete the curvature square in $t$ at fixed $s$. Its leading coefficient is
   $N(D_A T+sX)$. Completing that square in $s$ gives a centre $c$ with
   $N(D_A T+sX)\ge K(s-c)^2$. Thus for every $s$ there is $d_s$ with
   $B(A+sS+tT)\ge K(s-c)^2(t-d_s)^2$ for all $t$, including at $s=c$.
2. On each $t$ slice, expand
   $\|\sqrt\beta\,\partial_t u+\sqrt K\,|s-c|(t-d_s)u\|_2^2\ge0$
   and integrate by parts. The $t$ kinetic and magnetic terms together dominate
   $\lambda |s-c|\|u\|_2^2$, where $\lambda=\sqrt{\beta K}$. The centre disappears
   before integration over $s$.
3. For $r>0$ and $y=(s-c)/r$, expand $\|r u'+\sin(y)u\|_2^2$ on the $s$ slice.
   Integration by parts gives $r^2\|u'\|^2\ge\int(\cos y-\sin^2 y)|u|^2$.
   Since $1-\cos y\le |y|$ and $\sin^2 y\le |y|$, the right side is at least
   $\|u\|^2-(2/r)\int |s-c||u|^2$. Take $r^3=2\alpha/\lambda$. Multiplying by
   $\alpha/r^2$ and integrating the two slice bounds gives the displayed constant.
   Real and imaginary parts contribute additively. [Curvature and slice inequalities][spectator]

The real two-dimensional estimate, including both orders of integration, is proved in
Lean for arbitrary smooth compactly supported waves. Applying it separately to real
and imaginary parts gives the complex estimate because mass, kinetic energy and
magnetic energy add. [Two-coordinate form estimate][measured-spectator]

**Inverse metric in a regular chart.** Let $G$ represent the full horizontal metric in a
finite packet chart. For two distinct-colour modes of positive squared spatial lengths
$M,N$, testing the Gauss infimum at zero bounds the horizontal length of $sS+tT$ by
$Ms^2+Nt^2$. If $G$ is positive definite, testing its dual quadratic form at amplitudes
$(p_i/M,p_j/N)$ in those two slots gives
$$
      p^T G^{-1}p \ \ge\ p_i^2/M+p_j^2/N .
$$
This holds for every covector, even if other columns overlap the selected pair. In
the plan's kinetic convention the two coefficients are $\alpha=1/(2M)$ and
$\beta=1/(2N)$. [Quotient and cotangent estimates][measured-spectator]

**Density loss and the absolute floor.** For a smooth positive conditional density
$\rho$, write $\ell=\log\sqrt\rho$ and $u=e^\ell\Psi$. The norm and the magnetic
term become the flat ones for $u$. Integration by parts in the kinetic energy adds
the multiplication potential
$$
   V_\rho=\sum_{j=s,t} a_j
   \big((\partial_j\ell)^2+\partial_j^2\ell\big),\qquad(a_s,a_t)=(\alpha,\beta).
$$
A finite uniform bound $V_\rho\ge-D$, $D\ge0$, suffices at every $K>0$. To see why,
let $m=(\alpha\beta K/4)^{1/3}$ and spend a fraction $z^3$ of the nonnegative
weighted kinetic energy. With the full magnetic term, the flat estimate gives
$z^2m$ and the density costs at most $z^3D$. Taking $z=m/(m+2D)$ gives the explicit
absolute lower bound $z^2m/2>0$. A certified smaller $m>0$ with
$4m^3\le\alpha\beta K$ also works by reducing one of the derivative coefficients.
The fraction applies only to kinetic energy. Any independent additive subtraction from
the Hamiltonian must be deducted in full. [Density transport and floor][measured-spectator]

**Two checks of the measure comparison.**

- The standard two-coordinate Mehler density has
  $V_\rho=\alpha(s^2/4-1/2)+\beta(t^2/4-1/2)$. Thus $D=(\alpha+\beta)/2$
  works even when it exceeds the unit-fraction flat floor.
- In the [one-parameter orbit chart](#local-gauss-reduction-of-the-soft-trials),
  choose two unit colour-amplitude directions perpendicular to the rotation axis,
  on distinct spatial profiles and in distinct colours with nonzero mixed bracket.
  Fix the other amplitudes. The squared rotation radius is then $R^2+s^2+t^2$.
  Put $C_1=M(b-a^2)g^2$, $C_2=Mbg^2$, and $J_i=J+C_i R^2$. Up to a constant
  the horizontal density is $\sqrt{P_1/P_2}$ with $P_i=J_i+C_i(s^2+t^2)$.
  Each diagonal second derivative of $\tfrac14\log P_i$ has magnitude at most
  $C_i/(2J_i)$. Keeping the nonnegative gradient squares gives the common bound
  $D=(\alpha+\beta)(C_1+C_2)/(2J)$ for every fixed head $R$. For the density per
  unit Haar parameter, $\sqrt{P_1}$, use $C_2=0$. These are two calculations for
  the specified one-parameter reduction at fixed spatial width.
  [Orbit metric](BookProof/Qym/ChapterYangMillsMagneticPacket.lean) ·
  [Gaussian and orbit density bounds][measured-spectator]

**A determinant test for enlarging the gauge space.** On a finite regular chart,
first whiten the ambient packet Gram matrix and let $G$ be the resulting horizontal
Gram matrix. Suppose the conditional density relative to the reference volume is
$\sqrt{\det G}$ up to a factor depending only on the frozen background. For positive
eigenvalues $\lambda_i\le1$, test two quantities at every point of the chart:
$$
   \min_i\lambda_i\ge\delta>0,\qquad \sum_i(1-\lambda_i)\le L .
$$
The second quantity is $\operatorname{tr}(I-G)$, the sum of squared lengths lost to
the gauge projection over an ambient orthonormal packet basis. Since
$\log\lambda_i\ge -(1-\lambda_i)/\delta$, the conditional density lies between
$\exp(-L/(2\delta))$ and one after removing the background factor. Comparing numerator
and norm in the same Rayleigh quotient therefore preserves at least
$\exp(-L/(2\delta))$ times the reference floor for a nonnegative kinetic-plus-magnetic
integrand. This method needs no density derivatives. Both inequalities must hold
uniformly in the cutoff to give a uniform estimate. Controlling only $\delta$ allows
a product as small as $\delta^{n/2}$ in $n$ dimensions. A common constant cancels
under normalization, so variation over each conditioned plane is what matters.
[Gram determinant and density comparison][measured-spectator]

**Which packet spaces can pass this test?** At every background $A$ the gauge velocity
$X=D_A\eta$ has positive ambient mass for the explicit parameter
$\eta=(\mathrm{testStream},0,0)$. Its first-colour derivative at the origin equals one.
Suppose the union of raw packet velocity spaces approximates this $X$ in spatial $L^2$.
For any $\delta>0$ choose $V$ in the union with
$$
   \|V-X\|^2<\min\{\|X\|^2/4,\,\delta\|X\|^2/4\}.
$$
Then $\|V\|^2>\|X\|^2/4$ and testing the Gauss infimum at $\eta$ gives
$h_A(V,V)\le\|V-X\|^2<\delta\|V\|^2$. Thus an ambient-dense raw exhaustion fails
the minimum-eigenvalue condition even at a single background. In a nested family each
such velocity remains available at all later cutoffs. The two-coordinate cotangent
estimate still applies on every regular chart.

For the determinant route, compute the Gram matrix on a transverse chart after removing
gauge redundancy. With ambient orthonormal columns $U$ and orthogonal projection $P_A$
onto the span of the gauge velocities, the finite-cutoff matrix is
$G=I-U^*P_AU$. The two tests become an upper bound below one on
$\|U^*P_AU\|$ and an upper bound on $\sum_j\|P_A U_j\|^2$.
Include the chart Jacobian when identifying the physical measure. If the determinant
has a small factor constant along the two selected coordinates, divide it out of the
conditional density before testing its variation.
[Gauge-approximation obstruction][measured-spectator]

**A plane with zero removed length under every local gauge tangent.** Choose smooth
compact streams $f,h$ that equal the second coordinate near zero. Take $h$ supported
in the closed ball of radius two and $f=x_2$ on the ball of radius three. The first
colour $S$ has spatial profile $(\partial_2 f,-\partial_1 f,0)$ and the second colour
$T$ has profile $(0,-\partial_3 h,\partial_2 h)$. Both are divergence-free. Wherever
$T$ can be nonzero, $S$ points along the first spatial axis, so their spatial dot
product vanishes pointwise. At the origin their spatial wedge and colour bracket are
both nonzero. These are precisely the two different contractions entering the proof.

For $A=sS+tT$ and $V=uS+vT$, integration by parts kills the gradient pairing.
The colour-rotation pairing against every local gauge parameter is proportional to the
spatial dot product of the two profiles and vanishes. Hence $h_A(V,V)=\|V\|^2$ for
all four amplitudes and every coupling. Writing $M_S=\|S\|^2$, $M_T=\|T\|^2$, the
induced metric is $\operatorname{diag}(M_S,M_T)$ and its normalized Gram determinant
is one. With $K=\tfrac14\sum_{ija}\|X_{ij}^a\|^2$ for the mixed curvature $X$,
the induced form at fixed width has absolute floor $(K/(16M_SM_T))^{1/3}$ for $g\ne0$.
Its constant volume density cancels in the Rayleigh quotient. Under spatial widening
both masses scale by $L$ and the squared mixed curvature by $L^{-1}$, so this floor
scales by $L^{-1}$. `nestedStreamPlane_widen_metric` supplies the metric input to
`chartEnergy_widen`, which scales the induced Rayleigh quotient by the same factor.
To test a physical lift, enlarge this plane by a frozen background
$A_0$. The new pairing to estimate is $\sum_i\langle V_i,[A_{0,i},\omega]\rangle$.
The conditional density also includes the other directions' Gram determinant.
[Exact horizontal plane and mixed curvature][spectator] · [Complex form floor][measured-spectator]

**A frozen background that defeats the raw metric bound.** Write $T=vT^2$ for the
inner stream above and freeze $A_0=R vT^3$. Choose a smooth compact cutoff $\chi$
equal to one on the support of $v$. In the real SU(2) bracket convention, for
$gR\ne0$ take $\omega=\chi T^1/(gR)$. Then
$$
   D_{A_0}\omega=T+\frac{\nabla\chi}{gR}T^1,\qquad
   h_{A_0}(T,T)\le\frac{\|\nabla\chi\|_2^2}{(gR)^2}.
$$
The same packet has strictly positive, fixed ambient mass. Increasing $|R|$ at fixed
$g\ne0$ therefore rules out a background-uniform lower Gram eigenvalue for this raw
coordinate even before adding more gauge generators. The inverse metric can increase
as that eigenvalue shrinks. For the energy test, compute the **full chart's** conditional
volume along the fibre, including all retained directions, and its kinetic form.
A small tangent length by itself decides neither the normalized density nor the
Rayleigh quotient. The Lean statement is `frozenStreamColour_horizontal_bound`.
[Compact gauge-rotation bound][spectator]

**The conditional energy on this background for one gauge generator.** Keep all three
coordinates in $A=sS+tT+RB$, where $B=vT^3$. Write $M_S=\|S\|^2$, $M=\|T\|^2$,
$J=\|\nabla\chi\|^2>0$ and $D=J+Mg^2(R^2+t^2)$. The exact cost at velocity
$(u,v_1,w)$, minimizing over the parameter $q\chi T^1$, is the infimum of
$$
 M_S u^2+M\big[(v_1-qgR)^2+(w+qgt)^2\big]+Jq^2 .
$$
The gradient is orthogonal by integration by parts. The rotation part uses $\chi=1$
on the inner stream support. Completing the square gives the three-dimensional
horizontal Gram $G$. Its determinant and the dual form at any covector $p$ are
$$
  \det G=M_S M^2 J/D,\qquad
  p^\top G^{-1}p=p_s^2/M_S+(p_t^2+p_R^2)/M+g^2(Rp_t-tp_R)^2/J .
$$
Conditioning this volume on $R$ gives density proportional to $D^{-1/2}$ in
$(s,t)$. Taking the determinant after deleting the $R$ row and column would give
the additional factor $\sqrt{(J+Mg^2t^2)/J}$ and a different conditional law.
The volume per unit orbit parameter for the full three-amplitude chart is constant,
since its squared density is $D\det G$.

For the horizontal volume the log square root is $-\tfrac14\log D$ up to a constant.
At each fixed $R$ and $g\ne0$ the density tends to zero as $|t|\to\infty$, so its
log ratio to flat volume has unbounded oscillation. The drift test still applies.
Only $t$ contributes. With $C=Mg^2$ and $\beta=1/(2M)$, its contribution is
$\beta[-C/(2D)+5C^2t^2/(4D^2)]\ge-\beta C/(2J)$ for every $R$.
Thus the conditional energy has one positive lower bound for all frozen amplitudes,
including $|R|\to\infty$, at fixed width and $g\ne0$. The norm and the energy use the
same horizontal volume. The small tangent coefficient in the preceding test is compatible
with this estimate. Lean proves the spatial minimization in `streamChart_rotation_metric`,
the inverse form in `streamRotationGram_cotangent`, and the energy estimate in
`streamChart_conditional_floor`. [Exact spatial cost][spectator] ·
[Gram matrix, drift and complex conditional floor][measured-spectator]

**Gauge refinement on a common plateau.** Allow the first-colour smearing $f$ to
vary outside the inner ball while it takes the constant value $q$ on $\|x\|<3$ and
vanishes on $\|x\|>4$. Give the second and third colours independent Schwartz
smearings $b,c$. On the three-amplitude stream chart the exact cost is
$$
 M_S u^2+M[(v_1-qgR)^2+(w+qgt)^2]
       +\|\nabla f\|_2^2+\|D_A(0,b,c)\|_2^2 .
$$
The last square retains all cross terms between $b$ and $c$. The stream velocities
are divergence-free, their two spatial profiles have zero pointwise dot product,
and $\nabla f$ vanishes near the inner stream support. Together these facts kill the
pairing between $D_A(0,b,c)$ and the first-colour residual. In particular a second
smearing $\chi T^2$ and the bracket profile $\chi^2 T^3$ contribute zero after
minimization. A repeated bracket can introduce $\chi^3 T^1$ and change the
minimum translation energy. Pointwise colour brackets preserve the common plateau
and support in all three colours at every depth. [Spatial cost and bracket closure][spectator]

For any first-colour linear space $E$ with these properties and $\chi\in E$, put
$$
 J_E=\inf\{\|\nabla f\|_2^2:f\in E,\ f=1\text{ on }\|x\|<3\}.
$$
Every admissible nonzero value $q$ costs at least $q^2J_E$, and rescaling a minimizing
sequence of unit profiles attains this infimum in energy. At $q=0$ the zero profile
attains zero. Thus the exact Gram above uses $J_E$ in place of $J$, independently of
the second- and third-colour spaces. This also applies to the Lie algebra generated
by $\chi T^1,\chi T^2$: each iterated bracket is supported in a single colour, and
its scalar profile belongs to the plateau space.

There is a common positive lower bound on $J_E$. Take the fixed bump $b_0$ valued in
$[0,1]$, equal to one on the unit ball and supported in the ball of radius two. Every
unit profile satisfies $\|b_0\|_2^2\le\|f\|_2^2$. Integration by parts with $x_1 f$
gives $\|f\|_2^2=-2\int x_1 f\,\partial_1 f$. Using $|x_1|\le4$ on the support and
Cauchy–Schwarz yields
$$
 0<J_*:=\|b_0\|_2^2/64\ \le\ J_E\ \le\ \|\nabla\chi\|_2^2 .
$$
Consequently the horizontal conditional density has drift loss at most
$\beta Mg^2/(2J_*)$ simultaneously for every such $E$ and every frozen $R$.
One positive fixed-width energy floor works at all these gauge refinements.
`streamChart_refined_metric` and `streamChart_uniform_capacity_floor` take the
infimum over the smearings before testing the conditional energy.
[Capacity bound][spectator] · [Refined Gram and energy floor][measured-spectator]

**Unrestricted local Gauss minimization on these three amplitudes.** Write
$d=R^2+t^2$, $W=(0,R,-t)$ in velocity coordinates, and $h=h_A(W,W)$. For any
$V=(u,v_1,w)$ set $\theta=(Rv_1-tw)/d$ off the axis and $\theta=0$ on it.
$V-\theta W$ is divergence-free and its pairing with every local colour rotation
vanishes after summing the spatial components. This gives
$$
 h_A(V,V)=\|V\|^2+\theta^2(h-Md).
$$
Lean proves this identity for the infimum over all three Schwartz components in
`horizontalSq`. The resulting determinant is
$M_S M h/d$ for $d>0$ and $M_S M^2$ on the axis. This is the metric induced on the three
retained amplitudes.
[Full Gauss quadratic form][spectator] · [Angular Gram and determinant][measured-spectator]

**A spatial estimate for the remaining angular length.** Set
$Q=[-2,2]^3$, let $v$ be the inner spatial profile ($T=vT^2$), and let
$f=\omega^1$ be an arbitrary real Schwartz smearing. Define
$$
 m=M^{-1}\int |v|^2 f,\qquad M=\int |v|^2.
$$
Write $Y=W-D_A\omega$ in spatial fields and let $E_1$ be the sum of squared $L^2$
norms of its first-colour components. Two features of the actual packets give control
of $f$. Along the first spatial axis, $v_1=0$ and $A_1$ has only first colour, so
$Y_1^1=-\partial_1 f$ everywhere. In the half-space $x_1\ge5$ both packets vanish
and $Y^1=-\nabla f$. The component identities hold already for $x_1>2$
(first colour only). Thus $E_1$ bounds both $\|\partial_1 f\|_2^2$ and
$\int_{x_1\ge5}|\nabla f|^2$, uniformly in $s,t,R,g$.

Translate $Q$ by $7e_1$ to $P=[5,9]\times[-2,2]^2$. The fundamental theorem of
calculus on each segment and Cauchy–Schwarz give
$$
 \int_Q f^2\le 2\int_P f^2+98\|\partial_1 f\|_2^2.
$$
For $x\in P$, integrate from $x$ to infinity on the ray $\lambda x$. Schwartz
decay and $\int_1^\infty\lambda^{-2}\,d\lambda=1$ give
$|f(x)|^2\le |x|_2^2\int_1^\infty\lambda^2|\nabla f(\lambda x)|^2d\lambda$.
Here $|x|_2^2\le89$. After Tonelli and $y=\lambda x$ the remaining weight is
$d\lambda/\lambda$. For fixed $y$ in the dilated box,
$\lambda\in[y_1/9,y_1/5]\cap[1,\infty)$ and $y_1\ge5$. Hence
$$
 \int_P f^2\le89\log(9/5)\int_{y_1\ge5}|\nabla f|^2.
$$
The support of $v$ lies in $Q$. Cauchy–Schwarz on its weighted mean now yields
$E_1\ge J_0m^2$, where one can take
$$
 J_0=\min\!\left\{J,\frac{M^2}{(98+178\log(9/5))\int |v|^4}\right\}>0,
 \qquad J=\|\nabla\chi\|_2^2 .
$$
The denominator is finite and positive because $v$ is compact, continuous and
nonzero at the origin.

Lean verifies a second trace estimate with an explicit, coarser constant. Write
$k=|v|^2$, $B=\|k\|_{L^2(Q)}$ and $E=E_1$. Translate the average
$\int_Q k(x)f(x+u e_1)\,dx$ from $u=0$ to $7$. Its derivative has magnitude at
most $B\sqrt E$. For $0<z\le1$ put
$$
 H(z)=\int_Q k(x) f\bigl(z^{-2}(x+7e_1)\bigr)\,dx .
$$
The three-dimensional Jacobian gives $|H(z)|\le Bz^3\|f\|_2$. Each point sampled
lies in the exterior half-space. Each coordinate of $x+7e_1$ has magnitude at most
nine, so Cauchy–Schwarz bounds the derivative in the dilation factor by
$27Bz^3\sqrt E$. The chain rule cancels $z^3$ and gives $|H'(z)|\le54B\sqrt E$.
Taking $z\downarrow0$ and translating back yields $|Mm|\le61B\sqrt E$. In particular
$$
 K=\min\!\left\{J,\left(\frac{M}{1+61B}\right)^2\right\}>0,
 \qquad K m^2\le E_1
$$
for every Schwartz gauge parameter and every $g,s,t,R$. The term $1+61B$ lets
the proof use only nonnegativity of the weight norm. The sharper $J_0$ above
comes from the exterior-ray calculation on paper. [Verified trace estimate][stream-trace]

For the other two colours, integration by parts kills the pairing of $W$ with the
gradient part of $D_A\omega$. In the rotation part, $S\cdot v=0$ pointwise, giving
$\langle W,D_A\omega\rangle=gMd\,m$. Since $W$ has zero first colour and
$\|W\|^2=Md$, Cauchy–Schwarz bounds the remaining squared residual by
$Md(1-gm)^2$ from below for $d>0$. These two estimates use separate colour
components of the same residual. Minimizing $Md(1-gm)^2+J_0m^2$ over $m$ and
testing the upper bound with $q\chi T^1$ give
$$
 \frac{MdJ_0}{J_0+Mg^2d}\le h\le\frac{MdJ}{J+Mg^2d}.
$$
The axis already has its ambient metric. Off the axis, the determinant identity
therefore bounds the full three-amplitude horizontal density relative to the
one-generator density between $\sqrt{J_0/J}$ and one. The inverse metric dominates
the ambient cotangent form. The one-generator floor uses precisely those flat
derivative coefficients and a nonnegative magnetic integrand, so the density
comparison preserves at least $\sqrt{J_0/J}$ times that floor for all frozen $R$.
With $K$ in place of $J_0$, Lean checks the componentwise cost, the scalar minimization
and the unrestricted volume comparison, including the axis. The relative density
constant is independent of all amplitudes and the coupling. For each fixed $g\ne0$,
`streamChart_full_conditional_floor` integrates the ambient derivative and magnetic
energies against the actual horizontal volume. It proves a single positive floor for
smooth, compactly supported complex tests on every frozen-$R$ fibre. The volume is
measurable because the angular length is an infimum of continuous tangent costs.
[Gauss cost split][spectator] · [Unrestricted density and conditional form][measured-spectator]

For a finite SIRK calculation, let $b\ge0$ denote an omitted-space allocation already
priced in the one-generator density $\rho_{\rm ref}$. With $a=\sqrt{K/J}$,
`streamFullVolume_relative_budget` gives $\rho_{\rm ref} b\le\rho_{\rm full}(b/a)$.
The extra factor $1/a$ is uniform over this chart and independent of the horizon and
Krylov order. The Mehler-tail, transfer, solve and rounding errors that enter $b$
still require their own estimates at the matched physical parameters.
[Relative budget][measured-spectator] ·
[SIRK allocation](BookProof/Qym/ChapterYangMillsTransverseChart.lean)

**A fourth spatial packet, including its velocity.** Write $X$ for the outer stream
and $Y$ for the inner spatial profile. Add $bZ T^1$ to the connection with
$\operatorname{div}Z=0$, $Z\cdot Y=0$ pointwise, $\langle Z,X\rangle_{L^2}=0$
and $N=\|Z\|_2^2>0$. At the enlarged connection, $Z T^1$ pairs to zero with every
local Gauss tangent. The Gram is exactly $G_3(h_b)\oplus[N]$, where $h_b$ is the
angular infimum **at that connection**. The first-colour residual and the compact
test rotation still give the same bounds on $h_b$. The fourth row multiplies the
reference and unrestricted volumes by $\sqrt N$. The inverse Gram controls the
four ambient cotangent coefficients. Consequently one positive energy floor at fixed
width and fixed $g\ne0$ works for every such $Z$, every $b,R$ and every smooth
compactly supported complex test on the conditioned plane. Lean checks the metric,
the density with all four rows and the integrated floor. A concrete witness is the
curl $(\partial_2 u,-\partial_1 u,0)$ of a cutoff times $x_1$ supported in the
radius-$1/2$ ball. All three profiles are nonzero at the origin. The spatial dot
product and the integrated orthogonality allow overlapping supports.
[Four-coordinate metric, witness and energy floor][fourth-packet]

**Where one angular density fails.** Keep $Z$ divergence-free and allow
$Z\cdot Y\ne0$. Let $(q,v,w)$ be the velocities of $(b,t,R)$ and
$c=(q,v,w)\times(b,t,R)$. Integration by parts gives the exact pairing
$$
 \langle V,D_A\eta\rangle =
 g\int \big[c_1\eta^1|Y|^2+(c_2\eta^2+c_3\eta^3)(Z\cdot Y)\big].
$$
The outer amplitude and its velocity drop out through $X\cdot Y=0$. The coefficient
map has rank two away from the colour axis origin. For $Z=Y$, at $s=t=R=0$,
take the compact gauge parameter $\chi(0,w,-v)/(gb)$ for $gb\ne0$. Lean proves
$$
 h_{bY T^1}(Y(vT^2+wT^3))\le J(v^2+w^2)/(gb)^2.
$$
The failure also occurs **within one conditioned fibre**. Freeze $b=R=0$, set
$s=0$ and let $|t|$ grow. The rotations now approximate $Y(qT^1+wT^3)$ with
squared cost at most $J(q^2+w^2)/(gt)^2$. The other two squared coordinate lengths
are bounded by their ambient masses $M_S,M$. Hadamard's inequality gives
$\rho_4\le\sqrt{M_SM}\,J/(gt)^2$, while the one-generator reference on these
four coordinates is $\sqrt M\sqrt{M_S M^2 J/(J+Mg^2t^2)}$. Their ratio tends to
zero. Any positive normalization depending only on the frozen coordinates is constant
on this fibre. The failure persists for essential lower bounds: fix the two rotation
parameters at any one of these points. Their tangent costs vary continuously in
$(s,t)$ and still bound the respective diagonal entries nearby. Every strict violation
therefore holds on an open set. The angular cost estimates are formalized; this
determinant and essential-infimum deduction is on paper. This rules out a particular
density comparison. The conditional energy with a two-rotation reference remains open.
[Exact rotation pairing and angular-plane bound][fourth-packet]

**A trace estimate with arbitrary background.** Set $E=\|V-D_A\eta\|_2^2$. Suppose
the first spatial component of $V$ vanishes everywhere and $V$ vanishes on $x_1>2$.
These are conditions on the velocity alone. For
$f_\varepsilon=\sqrt{|\eta|^2+\varepsilon^2}-\varepsilon$, antisymmetry gives
$\eta\cdot\partial_i\eta=\eta\cdot D_i\eta$, so that
$|\partial_i f_\varepsilon|\le |D_i\eta|$. Apply the scalar translation and
dilation trace estimate in the controlled directions. Since
$0\le |\eta|-f_\varepsilon\le\varepsilon$, this yields
$$
 \int |Y|^2 |\eta|\le61\,\||Y|^2\|_2\sqrt E
$$
for every Schwartz connection $A$ and every Schwartz gauge parameter. Lean proves
this estimate without a support or size assumption on $A$. [Covariant trace][stream-trace]

For the aligned profile $Z=Y$ write $a=(b,t,R)$ and take $V_i=Y_i p$ with
$p\in\mathbb R^3$. Let $M=\int |Y|^2$, $B=\||Y|^2\|_2$ and
$m=M^{-1}\int |Y|^2\eta$. Projecting the residual on the three orthogonal test
fields $Y T^j$ gives $|p-g\,a\times m|\le\sqrt{E/M}$, using
$\operatorname{div}Y=0$ and $X\cdot Y=0$. The trace bound gives
$|m|\le61B\sqrt E/M$. The triangle inequality and the infimum over $\eta$ give
the manuscript bound
$$
 h_A(Yp)\ \ge\
 \frac{|p|^2}{(M^{-1/2}+61B\,|g|\,|a|/M)^2}.
$$
Lean proves this as `alignedStream_lower_bound` in
[aligned bound][aligned-bound], including the covariant trace input: the aligned
profile has zero first spatial component and is supported in the radius-two ball.
It is uniform in the outer amplitude $s$. On the pure $b$ line it matches the
power $|b|^{-2}$ of the verified upper bound on both angular squared lengths.
The two-sided comparison for the aligned four-coordinate chart is proved for the whole
$(s,t)$ fibre, including the second angular direction and the frozen-coordinate
normalisation. With $S$ the outer packet mass, `alignedStream_four_direction_bounds`
shows, for every $(s,t,R,b)$ and every velocity $(u,v,w,q)$,
$$
 S u^2+\frac{q^2+v^2+w^2}{D^2}\ \le\ h_A\big(uX+Y(qT^1+vT^2+wT^3)\big)\ \le\
 S u^2+M\,(v^2+w^2+q^2),
$$
where $D=M^{-1/2}+61B\,|g|\,|a|/M$. The two sides come from the aligned lower bound
and the ambient mass, and both hold uniformly in the frozen amplitudes, so the
comparison does not go through the one-generator reference that collapses along the
fibre. The form splits off the outer coordinate
(`alignedStream_horizontalSq_split`) because that velocity pairs with no gauge tangent
at the enlarged connection (`fieldPair_outer_aligned`), and the exact ambient mass of
the chart is `alignedStream_four_mass`. Read as a conditional weight, the same
inequality is `alignedStream_density_bounds`:
$$
 e^{-(S u^2+M(v^2+w^2+q^2))}\ \le\ e^{-h_A(V)}\ \le\
 e^{-(S u^2+(q^2+v^2+w^2)/D^2)},
$$
so the aligned chart's unnormalised conditional density is squeezed between the
ambient-mass weight and the aligned lower-form weight at every frozen amplitude.
[Aligned bound][aligned-density]
The chart's Gauss Gram is also settled: `fieldPair_chart_velocity` computes the four
coordinate pairings exactly, so with $S$ the outer packet mass and $M$ the aligned mass
the Gram is $\mathrm{diag}(S,M,M,M)$ (`alignedChartGram`, determinant $S M^3$ by
`alignedChartGram_det`). Its Gaussian normalisation is explicit — the four-dimensional
integral of the ambient weight is $\pi^2/\sqrt{\det}$ (`alignedChart_normalisation`) —
and integrating the pointwise squeeze against it gives the *normalised* volume of the
chart, `alignedStream_density_volume_bounds`, between the chart volume of the ambient
Gram and that of the aligned lower form. At vanishing coupling the squeeze is an
equality: `alignedStream_four_horizontalSq_zero` computes the form there,
$h_A(V)=S u^2+M(v^2+w^2+q^2)$, and `alignedStream_volume_zero_coupling` identifies the
chart's normalised volume with the ambient Gauss normalisation exactly. At nonzero
coupling the form is computed along the chart's own direction: the pointwise colour
pairing collapses to `streamWeight` times $p\times a$ (`alignedVelocity_bracket_pointwise`),
so the aligned velocity keeps its full ambient value whenever $p$ is parallel to
$a=(b,t,R)$ (`horizontalSq_alignedVelocity_of_parallel`), and any non-parallel $p$ loses
strictly more than its length (`horizontalSq_alignedVelocity_lt`). The value is therefore
exactly $M|p|^2$ on the line $p\parallel a$ and strictly smaller off it
(`horizontalSq_alignedVelocity_eq_iff`); the transverse value itself is not computed.
The loss is quantitative: every velocity loses at least the squared pairing over the
tangent's own mass (`fieldMass_sub_horizontalSq_ge_pairMargin`) — the exact one-parameter
optimum of the tangent cost — and the cutoff tangent in the $p\times a$ direction gives
the explicit positive margin `horizontalSq_alignedVelocity_margin`
(`alignedVelocity_margin_pos`). On the exact line
the pointwise density squeeze is an equality at every coupling
(`alignedStream_density_eq_ambient_iff`), and the line's own normalised volume is
$\sqrt{\pi/M}/|a|$ (`alignedStream_line_volume`).
[Aligned horizontal][aligned-horizontal]
Extension to the physical core still needs coverage, the energy origin and a
uniform SIRK omitted-space budget as the spatial regulator is removed.

**Remaining physical test.** The finite-dimensional transverse-chart, Grassmannian-slice,
rank-$k$ volume-floor (`rankKTilt_volume_floor_of_unit_columns`, sharp on constant and
single-gap spectra), measure/kinetic sandwich, and SIRK omitted-space budget pricing theorems are
now proved in [Transverse chart](BookProof/Qym/ChapterYangMillsTransverseChart.lean) and
[Spectator chapter](Book/YangMillsSpectators.lean) (and numerically checked in
[check-mixed-slice-floor.py](scripts/check-mixed-slice-floor.py)). What remains open on the
physical gauge projection is to construct the transverse chart after quotienting by the full local
gauge group, obtain the uniform quadratic-form and trace bounds on admissible charts, or control the
normalized conditional density by the alternative above, upgrade frame
invariance to the unique physical quotient measure, and pass $M, N, K$ and the density loss
through the closed physical inner form. The existing `isClosed_graph_closureOp`
concerns the second-quantized graph. The one-parameter calculation
permits arbitrary spectator amplitudes and background radius at its fixed width
(`orbit_spectator_floor_uniform`).

[measured-spectator]: BookProof/Qym/ChapterYangMillsWeightedSpectator.lean
[fourth-packet]: BookProof/Qym/ChapterYangMillsFourthPacket.lean
[stream-trace]: BookProof/Qym/ChapterYangMillsStreamTrace.lean
[aligned-bound]: BookProof/Qym/ChapterYangMillsAlignedBound.lean
[aligned-density]: BookProof/Qym/ChapterYangMillsAlignedDensity.lean
[aligned-volume]: BookProof/Qym/ChapterYangMillsAlignedVolume.lean
[aligned-horizontal]: BookProof/Qym/ChapterYangMillsAlignedHorizontal.lean
[spectator]: BookProof/Qym/ChapterYangMillsGaussianSpectator.lean
[gauss-dilation]: BookProof/Qym/ChapterYangMillsGaussDilation.lean
[coordinate-tail]: BookProof/ChapterSolovayCoordinates.lean

## Ultrafinitist-to-Kopperman spectral ascent and the horizon–Krylov coupling M ↔ m · 2026-11-27 (updated 2026-12-08)

### Finite packet checks before the spectral certificate

All active ultrafinitist solver and ladder plans below now rest **strictly on the `2M`-dimensional
`±1`-commutator mirrored-tent theory** (`Fin (2 * M) → ℚ`, `[a_M, a_M†] = ±I`,
`‖tentCommMat M‖_op = 1`, `trace = 0`), implemented in
[Gegenbauer CCR §6](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean) and
[Ultrafinitist SIRK §8](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean). Non-`±1`-commutator
theories (`I - (2/M) N̂` and `(M+1)` `I - (M+1) Π_M`) are quarantined in
[UltrafinitistAlternativeCCR](Book/UltrafinitistAlternativeCCR.lean). The finite cube `BitCube M`
and tensor `MultiTail D M` remain strictly as finite dyadic probability and coordinate-capacity
carriers, never as CCR ladders.
[Solovay tensor construction](Book/SolovayTensor.lean) ·
[Ultrafinitist construction](Book/UltrafinitistSMK.lean)

1. **Check the transverse interaction at unit width (U0).** Give the six standardized
   amplitudes $X,Y\in\mathbb R^3$ independent dyadic coordinates on six blocks of $M=4^q$
   bits. Each has mean zero and variance one. For $i\ne j$, independence gives
   $\mathbb E[(X_iY_j-X_jY_i)^2]=1+1-0=2$. Summing the three components gives
   $\mathbb E|X\times Y|^2=6$ at **every** horizon. Thus the amplitude factor in the
   magnetic half square gives $3g^2W$ as soon as the spatial integral $W$ is supplied.
   As a control, the same finite dyadic law has $\mathbb E X_1^4=3-2/M$. Exact enumeration gives
   $(6,1)$ at $M=1$ and $(6,5/2)$ at $M=4$ for the two observables. The Lean deliverable
   is the six-block identity from `dyadicGauss_variance`, `dyadicGauss_mean` and product
   expectation: `cubeExpect_blockProd` factors the concatenated-cube expectation over the
   blocks, `tent_sixBlock_cross` gives the component value $2$, and
   `tent_sixBlock_cross_total` sums the three components to $6$ at every horizon. The
   one-coordinate control is `cubeExpect_sixGauss_fourth`, which reuses
   `dyadicGauss_fourth_moment`.
   Evaluate the electric term and signed spatial derivative pairings separately.
   [Finite dyadic moments (probability carrier only)](BookProof/Ultrafinitism/ChapterKrawtchoukTail.lean) ·
   [Product expectations](BookProof/Ultrafinitism/ChapterUltrafinitistTensor.lean)

2. **Expose one longitudinal coordinate in the same finite law (U0–U1).** Start with the
   six amplitudes as the observed coordinates and reserve one independent block for the
   longitudinal amplitude. Apply `ultra_enlarge_expect_eq` with $k=1$ to move that
   block into the observed coordinates. Verify that the old quartic still has mean six.
   Then include the new coordinate when computing the translated trial's charge, using
   the actual normalized gradient pairing. The regrouping preserves expectations exactly.
   The translation generator acts on the `2M`-dimensional tent core (`tentPoly_eq_probHermiteQ`
   on physical grades `0 ≤ k < M`) and needs its own identification.
   For a polynomial comparison, record the input grade and the maximum number of creations
   before evaluating the matrix element, checking interior clearance $L_{\mathrm{occ}} + \deg(H) < M$
   at every step and never applying raw `a_M† a_M` on mirror modes $M \le k < 2M$
   (`tentCreOp_tentAnnOp_mirror`). For an observable smoothed by the Mehler channel across
   mirror modes $k \ge M$, apply `tent_mirror_mehler_suppressed` (`(1-β)^M ≤ (1+Mβ)⁻¹`) and
   bound the change relative to the unsmoothed observable.
   [Finite tensor enlargement and `2M` Mehler action](Book/UltrafinitistSMK.lean) ·
   [Translation on the packet core](BookProof/Qym/ChapterYangMillsPacketCharge.lean)

3. **Replay SIRK where the omitted block is known exactly (U2–U3).** Use the `2M`-dimensional
   `±1`-commutator monotone number matrix `tentNumMat M = diag(0, ..., 2M - 1)` on
   `Fin (2 * M) → ℚ` (e.g. `M = 16`, dimension `2M = 32`; the `M = 2`, dimension `4` case
   `tent_uSirk_m2_entry00`, `tent_uSirk_m2_prop00`, `tent_uSirk_m2_id4_decideGram` is already
   proved in Section 8 of `ChapterUltrafinitistSirk`). Choose `tentShiftInvert M 2 = (tentNumMat M + 2I)⁻¹`,
   $\tau=1$, the seed $e_0+e_1$ and the rational isometry $V=[e_0,e_1]$. By
   `tentCommMat_opBound_one`, the commutator matrix has norm `‖tentCommMat M‖_op ≤ 1` and
   `tentShiftInvert_mirror_bound` contracts all mirror modes $M \le k < 2M$ by $1/(M+2)$.
   The contraction is $1/2$. Every Krylov iterate stays in these two columns, including all seven
   orders requested by the logarithmic schedule (`m(M) = ⌊log₂ M⌋ + 3 = 7`). The shifted
   target `(I - X)⁻¹ X = (tentNumMat M + I)⁻¹` has retained diagonal $(1,1/2)$. With $P=VV^\top$
   and $Q=I-P$, the seed error and cross block vanish, while the omitted block has norm
   $1/3$, attained at $e_2$. The rational replay at `M = 16` (`dim = 32`) now recovers all
   three numbers — `tent_uSirk_m16_retained_diag` (retained diagonal $(1,1/2)$),
   `tent_uSirk_m16_omitted_block` ($\le 1/3$ from grade two, attained at $e_2$),
   `tent_uSirk_m16_mirror_contraction` ($1/18 = 1/(M+2)$) — together with the two-column
   isometry (`tentM16V_isometry`) and the seven-order Krylov invariance of the seed
   (`tent_uSirk_m16_krylov`; the diagonal support lemma is `tentShiftInvert_pow_support`).
   For an interacting packet, assemble the inner magnetic square and pair terms
   before compression. In unnormalized `2M`-tent coordinates the inner product `tentDot` carries
   `tentNormSq` weights (matching factorial weights on `0 ≤ k ≤ M` via `tentPoly_eq_probHermiteQ`).
   Exhibit the isometry into the metric used by the solver, or prove the corresponding weighted
   compression bound. Enclose the spatial integral coefficients when passing from the physical
   form to a rational matrix.
   [`2M` U-SIRK shift transfer and block estimate](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean) ·
   [`2M` tent pairing](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean) ·
   [Solver and physical projectors](Book/SirkReliability.lean)

4. **Test the outer lift on that same example (U4).** For `tentNumMat M`, the first inner
   excitation lies one unit above grade zero (and mirror modes satisfy $k \ge M$ by
   `tentNumMat_mirror_ge`). A single outer particle in inner state $e_0$ has energy zero. A
   correct certificate therefore reports inner separation one and absolute one-particle floor
   zero, even with an exact solve. For QYM, first identify the inner form and its closed domain
   with the ones used in the lift. The second-quantized graph has its own closure theorem.
   Supply an absolute bound $h\ge\mu I$, $\mu>0$, including the omitted physical directions. Only
   then apply the sector bound $d\Gamma(h)|_n\ge n\mu I$. The implemented QYM theorem takes its
   form hypothesis on the 99-coordinate core. Using it for a spatially refined Gauss quotient also
   requires a form identification or a lift on that quotient.
   [One-particle restriction](Book/YangMillsQuantization.lean) ·
   [Sector bound](Book/SecondQuantizationEsa.lean) ·
   [Fock graph closure](BookProof/Qym/ChapterYangMillsSecondQuantizationFockGraphNorm.lean) ·
   [QYM lift signature](BookProof/Qym/ChapterYangMillsFockGapChain.lean)

### Compare a shifted solve at two `2M`-tent horizons

**First spectral proof.** Fix the spatial trial, coupling and shift. Let $J$ zero-pad the
physical-sector `2M`-tent coefficients (`0 ≤ k < M`) from `Fin (2 * M) → ℚ` to
`Fin (2 * M') → ℚ` ($M' > M$). Because `tentPoly_eq_probHermiteQ` identifies the physical sector
with `probHermiteQ` independently of $M$, $J$ preserves `tentDot` on support cleared below $M$.
For $A_M=H_M+\gamma I$ (`H_M` built from monotone `tentNumOp` / `tentPosOp` / `tentCreOp` / `tentAnnOp`)
and a computed column $y$ with right-hand side $v$, form
$$
r'=A_{M'}Jy-Jv
   =J(A_My-v)+(H_{M'}J-JH_M)y .
$$
The first summand measures the solver residual in the small `2M` space. The second measures the
action lost at its boundary/mirror interface, evaluated on the **solution**. If $A_{M'}\ge\alpha I$
for a certified $\alpha>0$, multiplication by its inverse gives $\|Jy-A_{M'}^{-1}Jv\|\le\|r'\|/\alpha$
in the same tent norm. §U2 can reuse `uSirk_error_bound` after identifying the metric and inverse.
For a cleared ladder word, `tentWordApply_tentEmbedHorizon` proves exact intertwining
when the initial support leaves room for its creations. An inverse applied to a cleared
right-hand side can populate the entire tent. [Tent ladders][ladders] · [Shifted solve error][shift]

**Exact two-horizon solve.** For $A_M=\sigma I-(a_M^\dagger+a_M)$, $M\ge1$, the map
$J$ retains precisely the grades below $M$. On any column $y$ the defect
$A_{M'}Jy-JA_My$ has only two entries. At grade $M-1$ it equals $M y_M$, the omitted
lowering term. At grade $M$ it equals $-y_{M-1}$, the creation across the cut. For an
exact small solve the squared residual in the enlarged tent pairing is therefore
$$
  (M-1)!\,(M y_M)^2+M!\,y_{M-1}^2 .
$$
This holds at every $M'\ge M$, including when $y$ has other mirror components.
For $\sigma=5$ and right-hand side $e_0$, the full solutions are
$(110,24,5,1)/526$ at $M=2$ and $(2170,478,110,24,5,1)/10372$ at $M'=3$.
The embedded residual is $(0,10,-24,0,0,0)/526$, with squared norm $313/69169$.
The first four leading minors at $M=2$ are $5,24,110,526$; at $M'=3$ they are
$5,24,110,478$. Only the first two and three grades, respectively, are physical.
`tentShiftedPos_embed_defect`, `tentShiftedPos_embed_residual_sq` and
`tentShiftedPos_two_horizon_replay` check the formula and both solves.
`tentShiftedPos_lower_bound` gives $\|A_{M'}z\|\ge(\sigma-B)\|z\|$ for rational
$0<B\le\sigma$ and $B^2\ge4M'$. Thus $B=7/2$ bounds the solution error for this
replay by $\tfrac23\sqrt{313/69169}$. The diagonal number-resolvent estimate
`tentShiftInvert_mirror_bound` applies to a different operator. [Weighted tent proofs][ladders]

**From one column to a retained block.** For a matrix of right-hand sides $V$ and computed
solutions $Y$, set $E=A_{M'}JY-JV$. In rational coordinates let $G'$ be the enlarged `2M'`
tent Gram matrix (`tentDot`) and $G_V=V^\top G_M V>0$ the input Gram matrix. Certifying
$\eta^2G_V-E^\top G'E\succeq0$ bounds the residual on *every* retained combination. Feed
the symmetric rational matrix to `decideGram` at capacity equal to its dimension and use
`isRatPSD_of_decideGram`. Take $\eta\ge0$. For real amplitudes the factorization is a sum of
positive multiples of real squares. The inverse estimate then gives a head solve error
$\eta/\alpha$. This certifies solutions at $M'$ on the chosen inputs. The physical U2
budget also needs bounds beyond $M'$, on omitted spatial directions, mirror modes `k >= M`, and
the complementary resolvent block (`chart_sirk_error_le_budget`).
[Rational Gram decision][gram] · [Block estimate][sirk]

### Controlling the `2M` mirror sector: resolvent contraction and Mehler damping

Unlike the archived `(M+1)` sharp-ceiling theory (which incurred a boundary commutator spike
$-(M+1)\Pi_M$ at $k = M$, see [UltrafinitistAlternativeCCR](Book/UltrafinitistAlternativeCCR.lean)),
the `2M`-dimensional mirrored-tent algebra satisfies `[a_M, a_M†] = +I` on $0 \le k < M$ and
`-I` on mirror closure modes $M \le k < 2M$ (`tent_ccr_full`). Consequently, the commutator
matrix `tentCommMat M` is an involution of exact operator norm one (`tent_ccr_involution`,
`tentCommMat_opBound_one`, `trace_tent_ccr_eq_zero`), completely removing the $O(M)$ boundary
commutator blow-up.

Mirror modes $M \le k < 2M$ are instead controlled by two proved tools in `ChapterGegenbauerCCR`
§6 and `ChapterUltrafinitistSirk` §8:

1. **Resolvent mirror contraction without smoothing (`tentShiftInvert_mirror_bound`):**
   using the **monotone** energy operator `tentNumMat` (`tentNumMat_mirror_ge`, eigenvalue $k \ge M$
   on mirror modes; **never** `a_M† a_M`, which folds back as $2M - k$), the shifted resolvent
   `tentShiftInvert M γ = (tentNumMat M + γ I)⁻¹` automatically contracts every mirror amplitude by
   $1 / (M + \gamma)$ for $\gamma > 0$.
2. **Mehler damping across the mirror sector (`tent_mirror_mehler_suppressed`, `tent_uSirk_order_mehler_feasible`):**
   whenever a Mehler smoothing factor $\rho = 1 - \beta$ ($\beta \in (0, 1)$) is applied, mirror
   modes $M \le k < 2M$ suffer attenuation $(1 - \beta)^k \le (1 - \beta)^M \le (1 + M\beta)^{-1}$;
   at $\beta = 1/N$ with $M = N^2$, `(1 - 1/N)^{N^2} ≤ 2^{-N}` while `tent_uSirk_order_mehler_feasible`
   keeps scheduled Krylov grades $m(M) = \lfloor \log_2 M \rfloor + 3 \le M$ Mehler-feasible with
   truth margin $\ge 1 - m(M)/M \to 1$. Any observable smoothing still requires recording $T_\rho$
   and bounding the removal cost on the tested physical observable.

**Outer-sector check.** After identifying the physical inner Hamiltonian and its domain, a bounded self-adjoint one-particle
assembly error $D$ with $\|D\|\le\epsilon$ contributes at most $n\epsilon$ on the $n$-particle
symmetric sector by `dGammaSector_opNorm_le`. An absolute one-particle floor $\mu$ therefore
leaves $n(\mu-\epsilon)$ there if $\epsilon<\mu$. This uses a bound on the Hamiltonian difference
on a common space. A resolvent error must first pass U3 or U4's edge conversion. The
99-coordinate `yangMills_bosonicFock_l2Bridge` gives a derivative on finite-particle vectors under
its domain and extension hypotheses. The physical quotient (uniform total removed length on the
transverse chart) and its absolute floor remain the analytic work. [Symmetric sector estimate][sector] ·
[99-coordinate domain bridge][bridge] · [Nested operator](Book/SirkReliability.lean)

[ladders]: BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean
[shift]: BookProof/Sirk/ChapterShiftInvertBookkeeping.lean
[gram]: BookProof/Ultrafinitism/ChapterGramPolyDecision.lean
[sirk]: BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean
[sector]: BookProof/Qym/ChapterYangMillsSecondQuantizationTensorCLM.lean
[bridge]: BookProof/Qym/ChapterYangMillsSecondQuantizationSymmetricFock.lean

### 1. Four-stage spectral ascent: from truncated SIRK gaps to Kopperman $L_{\omega_1,\omega_1}$

The occupation-10 reflection model has a two-block inertia interval $[77/64,79/64]$.
The $37/2$ estimate is an oscillator form bound at every Hermite
degree on three fixed spatial profiles. Use the former to test a finite count and the latter
to test an inner form comparison.
[Two-block count](BookProof/Sirk/ChapterFiniteModelWitness.lean) ·
[Three-profile form floor](BookProof/Qym/ChapterYangMillsPacketFloor.lean)

The book's four stages change what objects one can construct. Each spectral step has
a separate acceptance condition. [Foundational construction](Book/UltrafinitistSMK.lean) ·
[Hilbert completion](Book/PaFreeHilbert.lean) · [Continuum work order](cftproof.md)

1. **Finite model.** Fix the spatial profiles, the **`2M`-dimensional `±1`-commutator mirrored-tent
   ladder** (`Fin (2 * M) → ℚ`, `tentNumMat`, `tentCommMat_opBound_one`,
   `tentShiftInvert_mirror_bound`), the finite dyadic probability companion `BitCube M` (moments
   only), the physical occupation cutoff, and the solver input. Record the `tentDot` pairing and
   operators entering the calculation (`tentNumOp`, never raw `a_M† a_M` on mirror modes). A
   square isometry (`m = 2M`, `tent_uSirk_exact_at_full_horizon`) and exact shifted solves exhaust
   the chosen finite matrix. Spatial bracket leakage still has its own test.
2. **Countable core.** At fixed spatial profiles, `tentPoly_eq_probHermiteQ` preserves the
   probabilistic Hermite identity on $0 \le k \le M$ while `tentShiftInvert_mirror_bound` contracts
   mirror modes by $1/(M+\gamma)$ on the free monotone number operator. For shifted solves across horizons
   provide the embedded residual on the solutions.
   The dyadic budget along $M_q=4^{q+2}$, $k_q=2q+7$ (`tent_uSirk_c6_bound`) controls the sum of
   errors *if* each increment satisfies the stated bound. Widening the unreduced profiles gives
   trial energies proportional to $1/L_{\rm box}$ even with every inner occupation available.
3. **Hilbert completion.** Riesz–Fischer provides a limit for summable increments, and
   `isClosed_graph_closureOp` closes `dΓ(A)` on both Fock routes. Identify the Gauss-reduced
   measure (`projectedMeasure_bounds_of_quadratic`, `rankKTilt_volume_floor_of_unit_columns`,
   `rankKTilt_sirk_budget_le_chart`) and closed inner form on that completion. To certify an edge,
   U2 needs a retained-block error, the coupling to its orthogonal complement and an estimate there.
   U4 can instead use the form inequality $b^2<a_{\rm head}d_{\rm tail}$ with both diagonal lower
   bounds positive. Finite-rank norm convergence to a noncompact resolvent is obstructed.
4. **Continuum transfer.** The countable Gaussian construction and Kopperman language
   supply the setting. Transfer of a gap needs a uniform physical lower bound, transport of
   the stationary space and a matched coupling $g_\star(a)$ as the lattice spacing vanishes
   and then $L_{\rm box}$ grows. These are H7 and C9 in the continuum work order.

[ChapterGegenbauerCCR §6](BookProof/Ultrafinitism/ChapterGegenbauerCCR.lean) ·
[UltrafinitistSMK](Book/UltrafinitistSMK.lean) ·
[UltrafinitistAlternativeCCR (archived non-±1 appendix)](Book/UltrafinitistAlternativeCCR.lean) ·
[Ultrafinitist SIRK §8](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean) ·
[Transverse chart](BookProof/Qym/ChapterYangMillsTransverseChart.lean) ·
[YangMillsSpectators](Book/YangMillsSpectators.lean) ·
[Mehler feasibility](BookProof/Ultrafinitism/ChapterMehlerFeasibility.lean) ·
[Gram poly decision](BookProof/Ultrafinitism/ChapterGramPolyDecision.lean) ·
[Separable ell2](BookProof/Definability/ChapterEll2Separable.lean) ·
[PA-free completion](BookProof/Definability/ChapterPaFreeCompletion.lean) ·
[Riesz–Fischer](BookProof/Definability/ChapterRieszFischer.lean) ·
[Kopperman](BookProof/ChapterKopperman.lean) ·
[Solovay coordinates](BookProof/ChapterSolovayCoordinates.lean) ·
[PaFreeHilbert](Book/PaFreeHilbert.lean) ·
[Balaban convergence](BookProof/BalabanRG/Convergence.lean) ·
[Gap invariance](BookProof/OSReconstruction/ChapterBridgeGapInvariance.lean) ·
[Equivalence no-gap](BookProof/OSReconstruction/ChapterEquivalenceNoGap.lean) ·
[Finite-rank obstructions](BookProof/Sirk/ChapterFiniteRankObstructions.lean) ·
[Budget envelope](BookProof/Sirk/ChapterBudgetEnvelope.lean) ·
[Resolvent budget](BookProof/Qym/ChapterYangMillsResolventBudget.lean).

### 2. Horizon, Krylov order and retained dimension (`2M` `±1`-commutator U-SIRK)

Use $k$ for the number of Krylov powers required by the error theorem and $m$ for the
number of columns of $V$. The proof requires $X^jv\in\operatorname{ran}V$ for $0\le j<k$.
A run can choose $m=k$ when those powers are independent. Early closure can give $m<k$,
as in the two-column replay above. The notation $m(M)$ below denotes the scheduled order.
[Finite `2M` SIRK §8](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean)

1. **Logarithmic schedule for $q_{\mathrm{sirk}}=\tau r\le1/2$ and $M=4^q\ge8$.**
   By `tent_uSirk_converges_to_M_tol` (`uSirk_converges_to_M_tol_log_steps` on `Fin (2 * M)`),
   matching the Krylov truncation error $2 q_{\mathrm{sirk}}^m / (1 - q_{\mathrm{sirk}}) \le 4 \cdot 2^{-m}$
   to the $1/M$ horizon resolution gives the sufficient schedule on dyadic horizons:
   $$m(M) = \lfloor \log_2 M \rfloor + 3 = 2q + 3 \qquad \Longleftrightarrow \qquad M_{\mathrm{eff}}(m) = 2^{m - 3} \quad (\text{dyadic } 4^{\lfloor (m-3)/2 \rfloor}).$$
   At this pairing, $m(M) \le M$ (`log_krylov_order_bound`), the rational `2M` U-SIRK error
   for a unit seed satisfying the Krylov-range hypothesis obeys $\varepsilon_{\mathrm{SIRK}} \le 1/M = 2^{-(m-3)}$ over $\mathbb{Q}$ with zero
   Crouzeix hypotheses (and `‖tentCommMat M‖_op ≤ 1`), while `tent_uSirk_order_mehler_feasible`
   guarantees that grade $m(M)$ remains Mehler-feasible under `mehlerFeasEffect M (1 - 1/M)` with
   truth value $\ge 1 - m(M)/M \to 1$.

2. **General contraction rate $q_{\mathrm{sirk}} = 1 - \beta \in (0, 1)$.**
   * *Exponential form:* equating $\frac{2(1-\beta)^m}{\beta} \le \frac{1}{M}$ gives
     $$m(M; \beta) = \left\lceil \frac{\ln(2M/\beta)}{|\ln(1-\beta)|} \right\rceil \qquad \Longleftrightarrow \qquad M_{\mathrm{eff}}(m; \beta) = \left\lfloor \frac{\beta}{2}(1-\beta)^{-m} \right\rfloor.$$
   * *Logarithm-free rational Bernoulli form (`uSirk_converges_at_horizon`):* choosing linear
     matching $m(M) = M \iff M(m) = m$ gives an exact rational error $\le \frac{2}{\beta(1 + M\beta)}\|v\|$
     (slower $O(1/M)$ Krylov efficiency, zero transcendental functions).

3. **Full-horizon exactness (`tent_uSirk_exact_at_full_horizon`) & multi-mode capacity (`uSirk_isometry_decideGram`).**
   On a single **`2M`-dimensional** `±1`-commutator tent coordinate space (`Fin (2 * M) → ℚ`), a
   full orthonormal basis at $m = 2M$ with exact shifted inverses (`tentShiftInvert M γ`)
   eliminates Krylov error identically ($\varepsilon_{\mathrm{SIRK}} = 0$, instantiated at `M = 2`,
   `dim = 4` by `tent_uSirk_m2_id4_decideGram`). On $D$ active spatial/field modes up to total
   degree $L_{\mathrm{occ}}$, any isometric Krylov basis of rank $m$ embeds inside ambient
   capacity $R_{\mathrm{amb}}$, verified in $O(m^3)$ rational Schur operations by
   `decideGram (Vᵀ * V) R_amb = true` whenever $m \le R_{\mathrm{amb}}$ (`uSirk_isometry_decideGram`).

4. **Triple chain $a \leftrightarrow M \leftrightarrow m$ (`cftproof.md` Regimes A & B).**
   Composing $M(a)$ from [cftproof.md](cftproof.md#2-horizonlattice-dictionary-relating-m-and-a-quantitatively)
   with $m(M) = \lfloor\log_2 M\rfloor + 3$:
   * *Regime A ($M = (a_0/a)^2 = 4^q$):* on the `2M`-dimensional `±1`-commutator tent space,
     interior physical modes $0 \le k < M$ carry exact $+1$ commutator and `probHermiteQ` agreement,
     giving $m(a) = 2\log_2(a_0/a) + 3 = 2q + 3 \iff a(m) = a_0\, 2^{-(m-3)/2}$ with
     $L_{\mathrm{occ}} + \deg(H) < M$;
   * *Regime B (mirror control / extensive lattice $D(a, L)$):* prices mirror modes $M \le k < 2M$
     across $D(a, L)$ sites via `tentShiftInvert_mirror_bound` ($1/(M+\gamma)$) and
     `tent_mirror_mehler_suppressed` ($(1 + M\beta)^{-1}$) with unit commutator norm
     $\|C\|_{\mathrm{op}} = 1$ (and extensive dyadic companion `M_ext` when summing spatial
     moments over `MultiTail D M`), keeping $m(a, L_{\mathrm{box}}, L_{\mathrm{occ}}) = O(\log(L_{\mathrm{box}}/a) + \log L_{\mathrm{occ}}) \ll 2M$.
5. **Arbitrarily large (non-ultrafinitist) CRT precision bridge ($m \leftrightarrow S \leftrightarrow P$).**
   Using [ChapterSirkCrtPrecision](BookProof/Sirk/ChapterSirkCrtPrecision.lean), original
   real/complex Hashimoto–Nodera SIRK maximum-error bounds carry explicit finite-precision
   dependence `(P, S)` over `CrtSystem k` (where `exists_crtSystem_gt` provides unbounded
   dynamic range $P = \prod_i m_i$, outside any ultrafinitist ceiling):
   * *Explicit real SIRK dependence & vanishing/floor regimes:* `sirk_max_error_crt_explicit` and
     `sirk_error_le_budget_crt` add $m / S$ inside the modular-wraparound threshold
     $2 S |B_{ij}| + 1 < P$. Joint refinement $m \to \infty$ with $m / S_m \to 0$ drives the total
     error to $0$ (`sirk_max_error_crt_tendsto_zero`, `exists_crt_precision_sirk_lt`), whereas any
     fixed scale $S$ hits an irreducible floor $\ge 1/S$ (`sirk_fixed_precision_floor`) and breaks
     dimension-independent U2 non-growth once $m$ grows (`fixed_crt_scale_unbounded`).
   * *Scheduled CRT precision scaling:* Keeping $S_m \ge m / F_0$ preserves rank-uniform U2/U3
     non-growth (`errorBudget_crt_nonGrowth`, `uniform_resolvent_envelope_crt`), while matching
     $S_q = m_q M_q$ on `HorizonSchedule` (`dyadicCrtScale`, `dyadicCrt_round_eq_inv_horizon`)
     equates the matrix CRT rounding term $m_q / S_q$ to the `2M` tent tolerance $1 / M_q$.
   * *Isometric lift and two-sided comparison to `2M` `±1`-commutator U-SIRK:*
     `tent_uSirk_to_real_sirk_exact` lifts the rational `2M`-tent bound $(1/M)\|v\|$ isometrically
     into `EuclideanSpace ℂ (Fin (2*M))`; `real_sirk_vs_ultrafinitist_crt_bridge` and
     `real_vs_uSirk_error_diff_le` bound $|E_{\mathrm{real}} - E_{\mathrm{ultra}}|$ linearly in the
     CRT operator, matrix, and seed mismatches $(\delta_{\mathrm{op}}, \delta_{\mathrm{approx}}, \delta_{\mathrm{seed}})$;
     when rational inputs satisfy $q.\mathrm{den} \mid S$ inside $2 S |q| + 1 < P$, quantization
     error vanishes (`crtRound_exact_of_dvd`), recovering $E_{\mathrm{real}} = E_{\mathrm{ultra}}$
     (`real_eq_uSirk_error_of_exact_crt`, witnessed at $M=2, P=105, S=4$ by
     `crt_tent_m2_entry00_exact`).

### 3. Plugging $m(M)$ into `U2–U5` and the finite-$(M_\star, m_\star)$ stopping rule

The following inequality is the **target physical budget** for the positive shifted resolvent. The rational theorem
`tent_uSirk_converges_to_M_tol` bounds the error on a seed $v \in \mathbb{Q}^{2M}$ satisfying
`InKrylovRange V X m v`. To enter U2, certify the compressed block in operator norm
for the chosen reconstruction and bound both omitted blocks (including mirror modes and transverse
chart density loss via `chart_sirk_error_le_budget`, `chart_sirk_error_le_budget_crt`, and
`rankKTilt_sirk_budget_le_chart`) on the same physical space.
When using finite-precision CRT execution, pair `uniform_resolvent_envelope_crt` (requiring
`m ≤ F₀ · S_crt m` so CRT rounding stays bounded by `F₀`) with `crt_u4_resolvent_gap_explicit`,
`crt_u4_transfer_from_uSirk` (transferring `2M` U-SIRK bounds to real resolvents via `δ_op, δ_approx`),
and `crt_uniform_mass_error_of_rayleigh_edges`.
Then `uSirk_fullSpace_block_bound` combines the three estimates in the rational model.
For a same-space Hamiltonian perturbation, the theorem compares the second inverses
$(I-\tau R)^{-1}$ and includes the amplification $\tau/[(1-\tau r)^2(e+\gamma)^2]$.
For a change of horizon use the embedded residual above. When charging it as a single
error, count its small-space solve and boundary contribution only once.
[Finite rational estimates][sirk] ·
[Transverse-chart SIRK budget](BookProof/Qym/ChapterYangMillsTransverseChart.lean) ·
[Hilbert-space block and edge estimates](BookProof/Qym/ChapterYangMillsResolventBudget.lean)

Apply the following stopping rules **after** bounding the actual full resolvent error in
resolvent units. Suppose it is at most the rational budget with fixed
$0\le q_{\rm sirk}\le1/2$, $C_{\rm hor}\ge0$ and total remainder $E_{\rm tail}\ge0$.
The remainder includes the bounded costs of omitted space (including chart density loss
`chartDensityLoss` / `rankKDensityLoss`), mirror modes (`tentShiftInvert_mirror_bound`), solves,
Gram errors and rounding still outstanding. At $M\ge8$ and order $k=\lfloor\log_2 M\rfloor+3$,
`uSirkBudget_log_le` gives $e\le(1+C_{\rm hor})/M+E_{\rm tail}$. Monotonicity in $M$
holds for these fixed constants. Setting $C_{\rm hor}=0$ requires an exact `2M`-horizon
comparison for the operator and inputs entering this budget.

* **U4, one absolute edge (`tent_uSirk_U4_stopping`).** For the U4 normalization with shift $\kappa$,
  take the margin $\Delta_{\rm cert}=\kappa^{-1}-\widehat\mu_0$ below the zero-energy threshold.
  On the `2M`-dimensional `±1`-commutator tent space (`tentCommMat_opBound_one`), if
  $1 < M(\Delta_{\rm cert}-E_{\rm tail})$ (or $1 + C_{\rm hor} < M(\Delta_{\rm cert} - E_{\rm tail})$),
  `tent_uSirk_U4_stopping` / `uSirk_finite_M_certifies_U4_gap` guarantees the upper bound on the
  true top resolvent edge lies strictly below $\kappa^{-1}$, and U4 converts the edge to a
  positive energy.
* **U3, two ordered edges (`uSirk_finite_M_certifies_U3_gap`).** For identified resolvent edges
  with estimates $r_0>r_1>0$, require $2(1+C_{\rm hor})<M(r_0-r_1-2E_{\rm tail})$. Both error bars
  consume margin. Then $r_1+e<r_0-e$ and the inverse difference is strictly positive.
  The ground-space identification and complement exclusion enter before this arithmetic.

If the remainder exhausts the relevant margin, improve its limiting term before raising the
scheduled order. [Finite stopping rules][sirk]

### 4. Integration packets `U-S1`–`U-S4` and negative controls

* **`U-S1` (finite `2M` `±1`-commutator input).** Fix the **`2M`-dimensional `±1`-commutator
  mirrored-tent ladder** (`Fin (2 * M) → ℚ`) exclusively, recording the coupling, spatial and
  occupation cutoffs, horizon $M$, actual Krylov rank $m$, and scheduled order $\lfloor\log_2 M\rfloor+3$.
  Ensure `tentNumMat`/`tentNumOp` (never `a_M† a_M` on mirror modes) governs the Hamiltonian,
  check physical-sector clearance $L_{\mathrm{occ}} + \deg(H) < M$, price mirror modes by
  `tentShiftInvert_mirror_bound` ($1/(M+\gamma)$) and/or `tent_mirror_mehler_suppressed`, and record
  enlarged-horizon residuals. The physical-sector embedding, weighted isometry and cleared-word intertwining
  are proved in §7. The shifted-quadrature replay above prices both boundary entries.
  For an interacting Hamiltonian, compute its own embedded residual on the retained block.
  [Tent embedding and shifted quadrature][ladders] · [Budget estimates][sirk]
* **`U-S2` (resolvent, transverse-chart & CRT precision budget).** Apply `uSirk_fullSpace_block_bound` with a
  bound on the whole retained block and estimates of $2\|QR_gP\|+\|QR_gQ\|$ on the same physical
  space, integrating `chart_sirk_error_le_budget` / `chart_sirk_error_le_budget_crt` /
  `rankKTilt_sirk_budget_le_chart` once the physical gauge projection supplies
  $\sum_i \sin^2\theta_i \le 1 - \delta$, together with `crt_uniform_mass_error_of_rayleigh_edges`
  and `crt_u4_transfer_from_uSirk` (`δ_op`, `δ_approx`, `m/S ≤ F₀`, $2 S |B_{ij}| + 1 < P$). The two-horizon
  Gram comparison covers the solve on its named inputs; the local Gauss form and its omitted-space estimates still need an
  identification on the physical Hilbert space before they enter `E_tail`. [Finite block theorem][sirk] · [CRT bridge][crt]
* **`U-S3` (absolute energy).** On the rational `2M`-tent finite head with Hamiltonian matrix
  $H$ (`tentNumMat_lowerBounded` for the free diagonal) and positive Gram matrix $G$ (`tentDot`),
  check $H^\top G=GH$ and certify $GH-aG\succeq0$ for a trial lower bound $a>0$. This tests the
  bottom on every head direction (a Ritz residual alone permits lower unseen levels). Independently
  bound the entire complementary form below by $d>0$ and its coupling by $b\ge0$. If $b^2<ad$,
  `uSirk_U4_schur_head_tail_margin` gives the rational form floor $(ad-b^2)/(a+d)$. Pass these
  inequalities to the closed physical form through a common form core. The graph closure
  theorem for second quantization concerns the outer operator.
  [Gram decision][gram] · [Finite Schur theorem][sirk]
* **`U-S4` (Stage 2 $\to$ Stage 3 continuum gap transfer via [cftproof.md](cftproof.md) `U-C1`–`U-C4`):**
  obtain a width-uniform floor on the full physical form, including the cost of the
  transverse directions, and connect it to summable multiscale increments.
  Apply **`tent_uSirk_c6_bound`** and `uSirk_c6_telescoping_bound` once the increment inequalities
  have been verified for the chosen observables. Transport the stationary space with
  `ground_projection_error_eq` along a matched running coupling $g_\star(a)$.

**Negative controls:** reject any argument that:
- **(i)** promotes a positive gap certified at truncated $(M, m)$ to the continuum theory without
  pricing $E_{\mathrm{tail}}$, local Gauss reduction (`projectedVolume_conditional_of_quadratic`), and
  $1/L_{\mathrm{box}}$ widening;
- **(ii)** treats $m \to 2M$ or $M \to \infty$ at fixed spatial span as continuum or IR gap removal;
- **(iii)** conflates `m(M)`'s Krylov-subspace tolerance with full-operator-norm convergence of
  finite-rank matrices to a non-compact resolvent;
- **(iv)** ignores mirror-mode fold-back on the `2M`-dimensional `±1`-commutator tent (`tent_ccr_full`,
  $\|[a_M, a_M^\dagger]\|_{\mathrm{op}} = 1$, $\operatorname{Tr} = 0$): $P_{M+1},\dots,P_{2M-1}$ are
  mirror closure modes rather than Hermite polynomials and $a_M^\dagger a_M$ folds back to
  $2M - k$ on $M \le k < 2M$ (`tentCreOp_tentAnnOp_mirror`), so free and interacting Hamiltonians
  must use monotone `tentNumOp`/`tentNumMat` together with mirror contraction
  `tentShiftInvert_mirror_bound` ($1/(M+\gamma)$) or Mehler damping `tent_mirror_mehler_suppressed`,
  plus explicit `2M'`-space residual checks across horizons and bias accounting for any $T_\rho$; or
- **(v)** depends on any non-`±1`-commutator ladder (`ChapterDeformedCCR` `I - (2/M) N̂` or the
  `(M+1)` sharp-ceiling spike `I - (M+1) Π_M`), both archived in
  [UltrafinitistAlternativeCCR](Book/UltrafinitistAlternativeCCR.lean); or
- **(vi)** holds CRT finite-precision scale `S` fixed while growing Krylov rank `m` (breaking U2
  non-growth via `fixed_crt_scale_unbounded` and trapping real SIRK error above `1/S` via
  `sirk_fixed_precision_floor`), or omits the modular no-wraparound condition `2 * S * |x| + 1 < P`.
[Two-horizon solve](#compare-a-shifted-solve-at-two-2m-tent-horizons) ·
[Mirror control](#controlling-the-2m-mirror-sector-resolvent-contraction-and-mehler-damping)
[crt]: BookProof/Sirk/ChapterSirkCrtPrecision.lean

## Three-profile execution record · 2026-11-26

At coupling $g=2$ the three-profile magnetic Hamiltonian has an absolute energy
floor that exceeds a common error bound for its lowest variational Ritz level. This
statement covers every Hermite degree on **three fixed continuous spatial profiles**.
The physical Yang–Mills mass gap remains open. Spatial packet resolution, Gauss
reduction and Krylov rank are three distinct limits in this argument.

### What the mass and the error measure

Write $H=d\Gamma(h)$, with one outer creation operator to the left of $h$ and
one outer annihilation operator to the right. The empty outer state has energy zero.
For positive $h$, a lower edge $E=\inf\sigma(h)>0$ is the gap above that vacuum
on the bosonic lift. A difference between two inner Ritz levels answers a different
question. If the edge is continuous, it is a threshold and need not have an eigenvector.

1. **A floor at all Hermite degrees for the three profiles.** In the amplitude
   coordinates $X,Y,Z$, let $M_j$ be the spatial profile norms squared, $c_j$
   their curl coefficients, $K$ the cubic entry below, and $b,w>0$ the
   $X^2Y^2,X^2Z^2$ wall coefficients. Complete the magnetic square
   $$
   \frac{c_3 Z^2}{2}+gKXYZ+\frac{g^2b X^2Y^2}{2}
     =\frac{(c_3-K^2/b)Z^2}{2}+\frac{(gbXY+KZ)^2}{2b}.
   $$
   The other wall stays positive. The three remaining stiffnesses dominate
   $M_j\nu_j^2$ for $\nu=(6,12,19)$. Applying the Mehler-core oscillator inequality
   to each $P_j^2/(2M_j)+M_j\nu_j^2 X_j^2/2$ gives a form floor of $37/2$ for
   every real $g$. Lean proves the form inequality and instantiates the exact decimals.
   Cadabra checks the Gaussian metric and curl identities, and a separate rational
   checker verifies the inequalities for the unrounded integral formulas. The core
   bound passes to the Friedrichs form closure. At $g=2$ the normalized inner
   Gaussian seed has energy below 32. Hence $37/2\le E\le E_m<32$ for every
   exact Ritz space containing that seed, and $0\le E_m-E<27/2<37/2$.
   This compares the absolute mass with a maximum error common to all such ranks.
   To apply it to an inexact Ritz value, add its independently bounded energy error.
   [Mehler form proof](BookProof/Qym/ChapterYangMillsPacketFloor.lean) ·
   [Symbolic coefficients](../unfer/docs/qym_magnetic_packet.cdb) ·
   [Continuous coefficient bounds](../unfer/scripts/check_qym_magnetic_packet.py)

2. **Independent finite check.** At total occupation at most 3, there are 20
   one-outer-particle states. Exact rational elimination on the matrix defined by the
   decimal coefficients gives 0 and 1 negative pivots at $1181/50$ and $189/8$.
   Multiplication by the positive diagonal Hermite Gram matrix makes this a symmetric
   inertia calculation. Products act before compression. With the seed Rayleigh quotient
   below $788/25$, every seed-containing exact Ritz mass has error below $79/10$.
   The Rust solver gives $23.62315084$ for the dense finite edge. The older
   occupation-10 reflection splitting below refers to another operator.
   [Exact finite check](../unfer/scripts/check_qym_packet_floor.py) ·
   [Lean implication from counts](BookProof/Sirk/ChapterFiniteModelWitness.lean)

3. **A fixed target across ranks.** For a positive shifted resolvent written $T^*T$,
   the exact energy-space Galerkin error is $\|(1-P_m)T\|^2$. Lean proves it is
   nonincreasing for nested energy trial spaces. The real-time SIRK code computes a
   compression of $R=(\gamma+i h)^{-1}$. For this algorithm, fix the final shift across
   ranks and measure the head error $\delta_m=\|P_m R P_m-A_m\|$. Lean proves
   $$
   \|R-A_m\|\le\|(1-P_1)R\|+\|R(1-P_1)\|+\delta_m,\qquad P_1\le P_m .
   $$
   At $g=2,\gamma=4$, ranks 1–3 on the 20-state window give whole-window errors
   0.027931232 (positive variational) and 0.031198539 (complex SIRK), at the displayed
   precision. The two initial complex tails sum to 0.062397078. The Rust test checks
   subspace inclusion and the lifted solve against dense inverses. These floating-point
   diagnostics illustrate why a return amplitude can improve while the largest error
   stays flat. A varying final shift requires a separate bound on the change of target.
   [Operator-norm proofs](BookProof/Qym/ChapterYangMillsResolventBudget.lean) ·
   [Fixed-shift solver replay](../unfer/fock_sirk/tests/qym_magnetic_packet.rs)

4. **Spatial widening at fixed bare coupling.** Let each entire profile become
   $f(x/L)$, including the polynomial factor of the third profile. The volume
   Jacobian gives $M_j(L)=L^3M_j$, each curl square gives $c_j(L)=L c_j$, and
   the cubic and wall coefficients are $L^2K$ and $L^3(b,w)$. In this amplitude
   chart use a normalized Gaussian of standard deviation $1/L$. Its field and
   momentum variances are $1/L^2$ and $L^2/4$. The cubic has zero expectation by
   parity and both quartic expectations scale as $1/L^4$. Its full energy is
   exactly the unit-width seed energy divided by $L$. Thus for every positive
   proposed floor a sufficiently wide **unreduced three-profile** model has a
   Gaussian trial below it, even at $g=2$. A squeezed Gaussian generally occupies
   arbitrarily high Hermite degrees in the original chart. This test requires
   neither a coordinate lattice nor an assumption about high-rank SIRK behavior.
   [Dilation theorem](BookProof/Qym/ChapterYangMillsPacketFloor.lean) ·
   [Gaussian integrals and dilation checks](../unfer/docs/qym_magnetic_packet.cdb)

The local tests and the outstanding reduction step are recorded at the top of this
page. Transfer to the selected continuum phase also requires the stationary-space
identification in [cftproof.md](cftproof.md).

**Interaction check.** Use the positive Weyl-gauge energy, $f^3{}_{12}=+1$ and one
external factor of $g$. For $f_j=e^{-\pi|x|^2}\cos(2\pi j x_3)$, take
$A_1^1=X f_1$, $A_2^2=Y f_2$, $A_2^3=Z x_1 f_3$. The real packet amplitudes have
independent unit Mehler variance. The empty and triple-Hermite *inner* states each
belong to one occupied outer sector. Their matrix element is $gK$, where
$$
K=\frac{1+e^{-4\pi/3}+e^{-16\pi/3}+e^{-12\pi}}{12\sqrt3}
\in[0.048842133090274,0.048842133090275].
$$
The two signed colour contributions give $2K/3$ and $K/3$. The Fourier derivative
uses cycles per unit length and the undifferentiated product uses transfer $k-q$.
The enclosing interval follows from rational bounds on the Gaussian formula. Independent
continuous quadrature and the Rust ladder action reproduce it. At fixed cutoff 3, going
from rank 2 to 3 improves the return against dense evolution, while the largest reported
column tail *increases* from 2.87 to 6.04. This example explains why U2 asks for a bound
on the resolvent over the entire relevant space. A transverse one-colour packet of
momentum width $w$ has normalized curl energy $5\pi w^2/2$, tending to zero. The electric
term and interacting quantum fluctuations still enter the physical Hamiltonian.
[Packet identities](BookProof/Qym/ChapterYangMillsMagneticPacket.lean) ·
[Symbolic calculation](../unfer/docs/qym_magnetic_packet.cdb) ·
[Quadrature and enclosure](../unfer/scripts/check_qym_magnetic_packet.py) ·
[Occupied-packet SIRK test](../unfer/fock_sirk/tests/qym_magnetic_packet.rs)

**Proof and evidence review.** U1's finite-rank obstructions, U2's conditional
non-growth envelope and U3's reciprocal error arithmetic already have Lean proofs.
The full block estimate, Rayleigh edge stability and two-edge mass bound can be reused
once estimates for this physical operator are available. The min–max result gives a
one-sided inequality on a specified complement. The older diagonal floor and the three-profile interacting floor above have
different domains. The witness census reproduces ten distinct solves, twenty
manifest rows and zero positive lower endpoints. The separate count at $g=2$, occupation
cutoff 10, concerns the finite reflection operator. Its negative inner energies and
sector splitting cannot supply an absolute lower bound for the outer-vacuum gap.
[Finite-rank obstructions](BookProof/Sirk/ChapterFiniteRankObstructions.lean) ·
[Rank envelope](BookProof/Sirk/ChapterBudgetEnvelope.lean) ·
[Energy arithmetic](BookProof/Sirk/ChapterMassErrorArithmetic.lean) ·
[Operator bounds](BookProof/Qym/ChapterYangMillsResolventBudget.lean) ·
[Witness census](BookProof/Sirk/ChapterWitnessCensus.lean)

**Execution results and next dependency.**

1. **U0, residual Gauss symmetry.** Giving all three profiles all three colours
   produces $gK\det[X;Y;Z]$. The six signed Hermite words are orthogonal.
   The normalized constant-colour singlet has matrix element $\sqrt6\,gK$,
   about $0.119638304020279$ at $g=1$. A spatially varying transformation
   already leaves the enlarged ansatz at zero connection. Take
   $\omega=x_3 e^{-\pi |x|^2}T^1$. The third component of its gradient at the origin is
   $T^1$, whereas every ansatz field has $A_3=0$. The natural enlargement on the
   classical side is the Schwartz class. There $D_i\omega=\partial_i\omega+
   g[A_i,\omega]$ has an exact Fourier derivative and convolution, and the
   pointwise curvature variation is $g[F_{ij},\omega]$ in the signed SU(2) block.
   The magnetic half square has zero first variation. For orthonormal real
   Schwartz packets, the projected local charge is symmetric on a common dense
   Mehler core. Its commutator with a coordinate recovers the affine Gauss
   tangent. On the inner Gaussian only the projected gradient creates a first
   Hermite excitation. For the single profile $w=e^{-\pi|x|^2}$, projecting
   multiplication by $w$ back onto its span loses the strictly positive squared
   norm $\sqrt{1/8}-8/27$ per unit input. Increasing Hermite degree or solver rank
   leaves this spatial omission in place.
   [Local charge](BookProof/Qym/ChapterYangMillsPacketCharge.lean) ·
   [Exact spatial projection defect](BookProof/Qym/ChapterYangMillsMagneticPacket.lean)

   For the 99-coordinate residual colour rotation, `hasDerivAt_gaussFlowOp_gaussCharge`
   proves the generator equation on the polynomial core and `gaussFlowOp_eq_stoneU`
   identifies the explicit rotation with the Stone flow. For unbounded Hamiltonian-domain
   commutation, `hamClosure_comm_gaussClosure_of_core_seq` takes joint graph convergence
   hypotheses. For the two Gaussian smearings the translation and the projected bracket
   are computed above. Transferring them to the physical quotient still needs its form domain.
   [Generator and flow identification](BookProof/Qym/ChapterYangMillsGaussGenerator.lean) ·
   [Adjoint-domain theorem](BookProof/Qym/ChapterYangMillsGaussSkewAdjointDomain.lean) ·
   [Rotation flow](BookProof/Qym/ChapterYangMillsGaussRotationFlow.lean) ·
   [Hamiltonian domain theorem](BookProof/Qym/ChapterYangMillsGaussHamiltonianDomain.lean) ·
   [BRST domain transfer](BookProof/ChapterBrstReducedTransferUnbounded.lean)
2. **U3, ordered finite comparison.** For the $g=2$, occupation-10 diagnostic,
   the dimension is 420 odd plus 581 even. Sparse inertia on the assembled blocks
   gives the following counts strictly below each common threshold.

   | Threshold | Even | Odd |
   |---:|---:|---:|
   | $-10.25$ | 0 | 0 |
   | $-10.234375$ | 1 | 0 |
   | $-9.03125$ | 1 | 0 |
   | $-9.015625$ | 1 | 1 |

   Thus the lowest finite level is even and the second is odd, counting multiplicity.
   Their difference belongs to $[77/64,79/64]$. This independently checks the position
   of the Temple estimate $1.22183460836$. The Lean theorem takes the four combined
   counts as hypotheses; the executable inertia checker supplies them for the numerical
   matrices. Operator assembly, removal of the occupation cutoff and identification
   with the physical continuum are additional steps. The original Temple row retains
   its own fixture and replay.
   [Ordered-level theorem](BookProof/Sirk/ChapterFiniteModelWitness.lean) ·
   [Two-block counts](../unfer/fock_sirk/tests/fixtures/finite_model_witness/qym_g2_n10_ordered.ndjson) ·
   [Drift check](scripts/check-finite-model-witness)
3. **U2–U5, full operator.** `uniform_mass_error_of_rayleigh_edges` now derives the
   rank-independent mass error from a common operator-norm bound and the Rayleigh suprema
   of the exact and reconstructed resolvents on the full space and the same ground
   complement. It accommodates thresholds and an arbitrary ground multiplicity.
   `StrongCouplingWitness` checks a tuple of real numbers at one row. Its fields alone
   do not tie the numbers to an operator or quantify over a family of reconstructions.
   On the identified physical space estimate the off-block
   couplings and the omitted resolvent, or derive a coercive estimate on the complete
   form. Apply the inverse-map margin to the same target at every admitted rank.
   An inner splitting requires coverage above the entire ground space. An outer-vacuum
   claim requires the absolute bottom of the unchanged inner operator. Try a specified
   strong coupling only with these estimates in hand. Bałaban transfer additionally
   needs the positive-time generator and phase identification along a matched trajectory.
   [Continuum work order](cftproof.md)

## Continuous-momentum Hamiltonian and spectral target

> **2026-12-19 Correction (No Momentum Convolution in `book.tex`):** The convolution integral $\int_{\mathbb{R}^3}\widehat A_i^b(q)\widehat A_j^c(k-q)\,d^3q$ recorded below belongs to **mainstream classical-field QFT**, not [`book.tex`](book.tex)'s decoupled-coordinate formalism. On $L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)$, $[\partial_{x_j}, A_{ka}] = 0$ and $\partial_{x_j}^\dagger = -\partial_{x_j}$ make $\frac{1}{2}[W_{ia}, U_{ia}] = 0$ vanish identically, so spatial derivatives enter **strictly in quadratic order** and 3D Fourier transform maps $\partial_{x_j}\mapsto i k_j$ **directly into momentum without convolution** — yielding `ymMomContModel` (`h_QYM^cont = h_0 + g² V_4`, landed in [`ChapterYangMillsMomCont.lean`](BookProof/Qym/ChapterYangMillsMomCont.lean)). Keep the convolution formula below strictly as a mainstream-QFT contrast only!

1. **Bind U0 to the primary `book.tex` direct-Fourier operator (`ymMomContModel`).** Under $\mathcal{F}_x$ ($\partial_{x_j}\mapsto i k_j$) on decoupled $L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)$, $\frac{1}{2} B_{ia}^\dagger B_{ia} = \frac{1}{2} U_{ia}^\dagger U_{ia} + \frac{1}{2} W_{ia}^2$ has zero cross term (`[W_{ia}, U_{ia}] = 0`), giving the direct-Fourier continuous-momentum Hamiltonian **without convolution** (`ChapterYangMillsMomCont.lean`):
   $$
   h_{\mathrm{QYM}}^{\mathrm{cont}}(\vec{k}, A)
   = \frac{1}{2}\sum_{j,a}\pi_{j a}^2
   + \frac{1}{2}\sum_a |\vec{k}\times\vec{A}_a|^2
   + \frac{g^2}{8}\sum_{i,a}\bigl(\varepsilon_{ijk} f_{abc} A_{jb} A_{kc}\bigr)^2
   = h_0 + g^2 V_4.
   $$
   (Contrast only — in mainstream QFT where $A(x)$ is not decoupled from $x$, the curvature kernel reads $\widehat F^a_{ij}(k)=2\pi i(k_i\widehat A_j^a(k)-k_j\widehat A_i^a(k)) + g\sum_{bc} f^a{}_{bc}\int_{\mathbb{R}^3}\widehat A_i^b(q)\widehat A_j^c(k-q)\,d^3q$ with Fourier-convolution $g V_3$; that classical pullback appears in [`qym_magnetic_packet.cdb`](../unfer/docs/qym_magnetic_packet.cdb) strictly as a comparison control.)
   In both settings, $B_i^a=\epsilon_{ijk}F^a_{jk}/2$ uses the positive-energy convention $h_g=\tfrac12\int(\pi^\dagger\pi+B^\dagger B)$ with all quadratic, ordered cross, and quartic terms assembled inside `h` before a single outer lift `dΓ(h)`. There is no independent spatial-jet constraint to solve in `ymMomContModel`. Weyl gauge still leaves residual Gauss/color symmetry (`Q_a^color` commutes with `h_QYM^cont` for all `g`, and `k·π_A` commutes at `g = 0`). Identify the physical reducing space, inner product and closed operator there (distinct from the `99`-coordinate jet realization `ymHamiltonian`, whose `72` independent derivative slots retain the local polynomial cubic term).
2. **Prove a rank-independent error in energy units (U1–U4).** Fix the physical
   scale, smearing, coupling and admissible shift schedules. Discretize the Hermite
   window and rational Krylov rank while keeping spatial momentum continuous. For
   each admitted rank bound the error of the reconstructed resolvent on the declared
   spectral space, including full off-window action, packet-integration tails,
   non-invariant subspace leakage and arithmetic. Supply an independent exclusion
   estimate on the complement if only a low-energy window is certified. Price the
   conversion to energy intervals using the positive inverse-map margin in U3.
   The output is a common upper bound on the mass error for all admitted ranks.
   A small residual on the seed, a converging return probability, and monotonic Ritz
   values each leave untested directions. Probe normalized transverse packets with
   support approaching $k=0$ and commuting-color directions as controls for a proposed
   coercive estimate. The analytic estimate must cover the whole relevant complement.
3. **Exhibit the strong-coupling witness (U5–U6).** At one declared renormalized
   scale, specify $g_\star$ in the strong-coupling regime and certify
   $\widehat M(g_\star)-\overline E_{\rm mass}(g_\star)>0$ for the same operator,
   spectral sector and units. For the gap above the unique empty outer vacuum the
   required edge is the **absolute** bottom of $h_g$. For a populated physical ground
   the target is the edge above its *whole* ground projection and both energy errors
   enter unless the ground energy is exact. Exclude lower unseen spectrum in either
   case. A spectral edge can be a threshold in infinite volume. Calling it a particle
   eigenstate requires a further theorem. No strong-coupling witness for the full
   momentum operator is established by the existing two-mode reflection-sector data.
4. **Transfer to a Bałaban theory only for a matched phase.** To report this gap
   for a selected Wilson continuum witness, identify its positive-time cyclic space
   and relative generator with the named physical nested sector. Transport the
   projection and prove uniformity in any physical cutoffs actually removed.
   A coarse renormalized $g_\star$ must match the running Wilson trajectory in physical
   units. A fixed strong bare lattice coupling supplies no such matching.
   [Continuum identification](cftproof.md#balaban-yangmills-and-the-continuous-momentum-hamiltonian) ·
   [Numerical and symbolic handoff](../unfer/PLAN_MASS_GAP.md)

## Spectral certificate U0–U6: uniform SIRK error and a strong-coupling witness (2026-11-15)

> **2026-12-21 Status & Priority Update:** **`U4`** (the unshifted inner bottom floor $\inf\sigma(h_g) \ge \mu > 0$) is now proved unconditionally by `ChapterYangMillsMomContGap.lean` / `ChapterYangMillsSUNSymmetry.lean` (`ymHamiltonian_inner_gap`, `ym_fock_mass_gap_unconditional`, `su3_ym_fock_mass_gap_unconditional`, `suNMomCont_gauge_invariant_mass_gap`), which bounds only the zero-Universe ($\Omega_{\mathrm{out}}$, `n = 0`) $\to$ one-Universe ground-state energy. Once $\lambda_0(h_g)$ is subtracted inside $h$ ($h_{\mathrm{phys}} := h_g - \lambda_0(h_g)I$, setting the 1-Universe ground state to energy $0$), that floor cancels out. The **physical 1-Universe excitation mass gap** $M_{\mathrm{phys}}(g) = \lambda_1(h_g) - \lambda_0(h_g) > 0$ is **`U3` + `U5` (Inner Target 2)** and remains **OPEN**, governed by **`SM7`** above.

This section gives the S2–S4 proof specifications. Consult the execution record above for status. It refines the
2026-11-15 consolidated P2/P3 packets and supersedes the older S3 recommendations below on
uniform error, shift schedules and the final positivity test. Keep the S0/S1 operator and
physical-sector obligations. Existing dated results remain proof history; their hypotheses
must be read from source. This update performs no compilation or numerical experiment.

The intended proof has two quantitative outputs: a certified maximum error whose upper
bound does not grow with Krylov dimension, and **one specified strong coupling** where a
certified first-excitation mass exceeds its entire error budget. These are tasks to prove,
not consequences already supplied by the generic exponential factor. One successful finite
certificate can suffice, provided its error and spectral coverage concern the full operator.

### U0. Fix the mass, the operator and the quantifiers

Retain the complete gauge-fixed inner QYM operator `h_g`, including the kinetic and full
magnetic square, cubic cross terms, quartic terms, ordering constants and intended physical
restriction. Prove that restriction reduces the closure on its stated core when it is used.
The final nested Hamiltonian remains

$$H_g=d\Gamma(h_g)=\sum_{ij}\langle e_i,h_g e_j\rangle C^\dagger(e_i)A(e_j).$$

For the **outer-vacuum gap**, the first nonvacuum energy is the absolute bottom of the
inner `h_g`; a positive lower bound on that entire inner space is the target. For an **inner
excitation mass**, identify the complete ground projection `P_g`, its multiplicity and
energy `E_0(g)`, and set `M(g)=inf σ(h_g|P_g^⊥)-E_0(g)`. Call it a first excited eigenstate
only after proving that this edge is an eigenvalue. Degenerate grounds use the whole
projection. The two masses need separate theorem names and certificates.

`H_g Ω_out=0` is structural, but an inner zero mode produces a nonvacuum outer zero mode.
An inner excitation certificate alone therefore does not prove the outer-vacuum gap.
Adding `cI` inside `h_g` adds `c N_out` outside and changes the model; it cannot be used
to manufacture the required absolute gap. Preserve the populated-prior interpretation below.

Record coupling `g`, Mehler occupation window `L`, retained Krylov dimension `m`,
and rational/shift order `q`. Separately name physical smearing, volume, any UV
scale and packet-integration error. Record the shift budget `N` separately
from all four and from outer particle number. Start with a fixed physical operator and
admissible schedules. Uniformity in `m` is not uniformity in `L`, `g`, time or rounding
precision. A claim about the continuum requires full-space estimates or an explicitly
proved transfer in every removed cutoff, including any physical regulator. Uniformity
in the Hermite window alone controls only that approximation.

### U1. Define the maximum error on a space where it can be controlled

Use a positive scale `s(g)` only as a **multiplicative** change of units: `K_g=h_g/s(g)`.
Choose a fixed dimensionless shift `κ>0` and use the self-adjoint positive resolvent
`R_g=(K_g+κI)⁻¹`, with `‖R_g‖≤1/κ` following from nonnegativity, without assuming a gap.
The desired spectral error is the supremum over all unit vectors,

$$e_R(g,L,m)=\|R_g-\widehat R_{g,L,m}\|,$$

where `Rhat` is the explicitly defined, certified self-adjoint SIRK reconstruction, possibly
with an analytically controlled tail completion. A supremum need not be attained; "maximum"
means this norm. Retained-block error and the residual on `ran V_m` are useful intermediate
quantities, but neither is automatically this whole-space error.

Two checks prevent an impossible or circular target:

- A finite-rank reconstruction of an infinite-dimensional **unitary propagator** has
  whole-space norm error at least `1`: test a unit vector in the reconstruction's kernel.
  Its seed-wise convergence cannot prove a vanishing worst-case unitary-flow error.
- Whole-space norm convergence of finite-rank reconstructions of `R_g` to zero error would
  imply compactness of `R_g`. Do not assume compact resolvent for the unreduced 99-coordinate
  model. Either prove it, use a controlled noncompact tail completion, certify a finite
  low-energy window with complementary spectral exclusion, or settle for a finite positive
  error sufficient for the final witness. No `e_R→0` assertion is required merely to prove
  `Mhat > E_gap` at one coupling.

**Source audit.** `ChapterH6.sirk_error_bound_antitone` and
`sirk_error_decay_exponential` concern the expression `2 C Dmin exp(-hstep q)` with fixed
constants. `ChapterSirkEndToEnd.sirk_error_opNorm_le` assumes a bound for **every** ambient
vector. In contrast, `sirk_end_to_end` also needs `hv : V(V* v)=v` and invariance of the
retained range; `ChapterSirkPerSystemFlowBound.IsSirkScheme` retains that invariance.
A generic finite Krylov space has boundary leakage. Prove its error or replace the exact
invariance premise; do not infer the all-vector premise from the seed theorem. The
per-system numerical-range segment is already available and should be reused, but its
existence alone does not construct a rational scheme or bound the omitted block.

### U2. Prove a dimension-independent envelope, including the omitted space

The deliverable is a concrete bound, for all admitted `m≥m0`,

$$e_R(g,L,m)\le B(g,L,q_m)
 =2\bar C\bar D e^{-a q_m}
  +T(g,L)+S(g,L)+O(g,L)+F(g,L),\qquad a>0.$$

Here `T` bounds physical truncation and omitted-space effects, `S` the accumulated solves,
`O` orthogonality/Gram truncation and rational-transfer defects, and `F` certified rounding
and assembly. These are nonnegative **operator-norm** bounds for this same resolvent
scheme, rather than empirical residual averages. Their allocation must be valid for every
admitted dimension. Require `q_m` to be nondecreasing. Then
`B(g,L,q_m)≤B(g,L,q_m0)=Ebar_R(g,L)` for every admitted `m≥m0`; this is the
explicit non-growth guarantee. Define the actual scalar rational approximation error
separately and prove the deformation estimate that feeds the `2 C Dmin` term for this
particular target function; a propagator theorem does not automatically approximate `R_g` itself.

Reuse `ChapterSirkPerSystem.ym_sirk_crouzeix_domain`: positivity puts the numerical ranges
of `R_g` and every isometric compression in the common segment `[0,1/κ]`. For this
self-adjoint case, a proved functional-calculus sup-norm estimate can replace a generic
Crouzeix input where available. For shift-transfer resolvents $(I - \tau R_g)^{-1}$ over
$\mathbb{Q}$, [ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean)
(`uSirk_converges_to_M_tol_log_steps`, `uSirk_error_bound_leaky`, `uSirk_isometry_decideGram`)
already discharges the Crouzeix term completely at Krylov order $m(M) = \lfloor\log_2 M\rfloor + 3$
(**U-S2**). Supply an explicit admissible rational approximant with
scalar error bounded on that common segment. Nested admissible rational classes give a
non-increasing **best-error envelope**; they do not make every computed Ritz residual or
raw floating-point error monotone.

The constants must satisfy **upper bounds** `C_{L,m}≤Cbar`, `D_{L,m}≤Dbar`, and a positive
lower bound on `hstep`. In the implemented `sirkBound`, `Dmin` multiplies the bound.
The older S3.3 requirement `inf Dmin_m>0` has the wrong direction for bounding this product;
its asserted interpretation as a minimum of sampled function values is not established by
`ChapterH6`. Any denominator nonvanishing condition is a separate proof obligation.
Bound actual rational errors and pole distances, not the variable name.

For the older real schedule `γ_j=N-sj>0`, prove its admissibility at every step and retain
`q<N/s`. A fixed budget admits finitely many orders. If the budget grows, redo the bounds
for the resulting functions, domain, shifts and denominator inverses uniformly along that
schedule. Decreasing `exp(-s q)` alone says nothing if its prefactor grows faster. Also,
`q<N/s` bounds that exponential factor; it is **not a lower bound on the actual error**.

A concrete way to expose the missing full-space estimate is to prove `V*V=I`, then set
`P=VV*`, `Q=I-P` and prove the block estimate, for `Bhat` approximating `V*R_g V`,

$$\|R_g-V\widehat B V^*\|
 \le \|V^*R_gV-\widehat B\|+2\|QR_gP\|+\|QR_gQ\|.$$

Over $\mathbb{Q}$, this block decomposition (`uSirk_fullSpace_block_bound` via
`opBound_transpose`) and the Crouzeix-free rational budget non-growth rules
(`uSirkBudget_antitone_m`, `uSirkBudget_log_le`, `uSirkBudget_log_antitone_M`) are now
**proved** in [ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean),
leaving the physical omitted-space block norms (`δ_QP`, `δ_QQ`) and local Gauss orbit metric as
U2's open obligations.

Price the off-block leakage and tail analytically, or replace the zero tail by a certified
completion and bound its difference. Schur row/column bounds or form/Schur-complement
estimates can avoid spurious factors `m` from summing entrywise bounds. Reuse
`ChapterSchurGershgorinGap` and `ChapterTruncationGapLift` where their hypotheses hold;
polynomial band width alone does not prove the needed row sums or tail coercivity.
`V*R_g V` also differs in general from `(V*K_g V+κI)⁻¹`: use
`ChapterShiftInvertBookkeeping.compression_ne_resolvent` and include a certified Schur
complement/solve correction before substituting the finite inverse.

For finitely many solves or rounded matrix entries, allocate tolerances by operator norm and CRT
precision. Over an arbitrarily large (non-ultrafinitist) CRT residue system `sys : CrtSystem k` at
scale `S > 0` satisfying `2 S |B_{ij}| + 1 < sys.modulus`, `crt_sqMatrix_opNorm_le` proves
`‖matToCLM B - matToCLM (crtQuantMatrix sys S B)‖ ≤ m / S`, feeding directly into
`sirk_max_error_crt_explicit`, `sirk_error_le_budget_crt`, and `chart_sirk_error_le_budget_crt`.
Accordingly, holding `S` fixed lets `m / S` grow without bound (`fixed_crt_scale_unbounded`,
`sirk_fixed_precision_floor`), whereas scheduling `S_m` so that `m ≤ F₀ · S_m` maintains
rank-uniform non-growth (`errorBudget_crt_nonGrowth`, `uniform_resolvent_envelope_crt`,
`crt_uniform_mass_error_of_rayleigh_edges`), and `m / S_m → 0` drives real+CRT error to zero
(`sirk_max_error_crt_tendsto_zero`). For example, `m` solve-column errors of norm at most `ε/√m`
give a Frobenius bound at most `ε`; `m²` entry errors at most `ε/m` (or CRT scale `S ≥ m² / ε`) do
likewise. These are sufficient budgets, not fixed precision promises: increase `S` and `P` (via
`exists_crtSystem_gt`) or reorthogonalize as needed, certify discarded Gram directions, and include
their cost. Fixed per-entry tolerance makes the total error grow with `m`. A common non-increasing
**guarantee** is the acceptance criterion; monotonicity of the actual latest approximation is a
stronger, unnecessary claim.

### U3. Convert the bound to mass error and exclude unseen levels

Carry error units explicitly. A resolvent norm error is not an energy or mass error.
For a simple inner ground and an identified first excited level, let `μhat_0≥μhat_1>0`
be the two largest eigenvalues of the certified resolvent approximant. Prove a min–max
or spectral-projector counting theorem giving ordered true resolvent values `μ_i` with
`|μ_i-μhat_i|≤e`, `i=0,1`, from the **full-space** error `e_R≤e`. Its spectral assumptions
must establish existence, multiplicity and ordering, including any essential spectrum.
A nearest-eigenvalue residual theorem alone is not that counting theorem. For a ground
of multiplicity `r`, use the whole ground cluster and the next ordered edge, not index `1`.

One sufficient finite-rank setting is a positive compact `R_g`, a positive self-adjoint
`Rhat`, `μhat_1>e`, and `μhat_0-μhat_1>2e`; derive the ordered bounds and simple-ground
identification using min–max. Compactness is an input to prove for that realization, not a
property supplied by QYM positivity. If compactness fails, replace this setting by a
proved low-window count and complementary spectral exclusion or the form route in U4.

With `e<μhat_1` the inverse-resolvent arithmetic yields

$$E_i(g)\in s(g)\left[
 \frac1{\widehat\mu_i+e}-\kappa,
 \frac1{\widehat\mu_i-e}-\kappa\right],$$

$$M(g)\ge s(g)\left[
 \frac1{\widehat\mu_1+e}-\frac1{\widehat\mu_0-e}\right].$$

The second expression is positive when `μhat_0-μhat_1>2e`. Alternatively define

$$\widehat M=s(g)(\widehat\mu_1^{-1}-\widehat\mu_0^{-1}),\qquad
 \delta_i=\frac{s(g)e}{\widehat\mu_i(\widehat\mu_i-e)},\qquad
 E_{\rm gap}=\delta_0+\delta_1.$$

Then prove `|M-Mhat|≤E_gap`. The requested stopping rule is precisely
**`Mhat > E_gap`**, with a recorded positive rational margin. If each level has error
at most `E_level`, the sufficient test is `Mhat>2 E_level`. Use a single level error
only when the correct ground energy and full ground projection are known exactly.
Changing `g` can move the inner ground as well as the first excited level.

To make the **energy-error** bound uniform in Krylov dimension too, prove a denominator
margin, for example `μhat_1(g,L,m)≥u0>Ebar_R(g,L)` for every admitted `m≥m0`.
Then both level errors are bounded by
`s(g) Ebar_R/[u0(u0-Ebar_R)]`, so the single dimension-independent gap-error bound is
`Ebar_gap=2 s(g) Ebar_R/[u0(u0-Ebar_R)]`. A uniform resolvent error without this
inverse-map margin can still give an unbounded energy uncertainty. The direct interval
formula can give a sharper individual certificate than this common envelope.
`ChapterMassErrorArithmetic` now records the envelope's elementary arithmetic:
`uniformGapError_nonneg`/`_pos`, monotonicity in the error `e` (`uniformGapError_mono_e`)
and antitonicity in the margin `u0` (`uniformGapError_antitone_u0`), and `mass_pos_of_uniform` composes them with
`mass_error_bound` and `positive_margin` into the dimension-independent stopping rule, and
`massHat_pos`/`massHat_nonneg` record positivity of the certified mass from ordered resolvent
values, and `levelError_nonneg`/`_pos` and `gapError_nonneg`/`_pos` record positivity of the
per-level and total error budgets, and `resolvent_inv_interval_width`/`energy_interval_width`
compute the inverse-interval and energy-window widths with the shift `κ` cancelling.

These formulas are targets for short Lean arithmetic lemmas after the ordered spectral
bounds, not claims that existing finite certificates already establish those bounds.
The reflected-Temple alternative remains useful: reuse
`ChapterResolventTransfer.reflected_membership_order_of_sirkBound` and its second-edge
compression input. Keep `θ<b`, a positive denominator margin and the physical edge
identification. Do not choose the bottom as the Temple level or insert the desired gap
as the unproved separation assumption. `gap_interval_of_reflected_bands` prices both
edges; comparison thresholds alone cannot be subtracted to obtain an excitation gap.

### U4. Supply the absolute bound when the final claim is the outer-vacuum gap

A certificate for the top resolvent value gives the direct absolute test

$$\inf\sigma(h_g)\ge s(g)\left[
 \frac1{\widehat\mu_0+e}-\kappa\right]>0
 \quad\hbox{if}\quad \widehat\mu_0+e<\kappa^{-1},$$

provided U3's top-edge/whole-space identification is proved. This concerns the **inner
ground**, hence the first nonvacuum outer energy. No subtraction of an inner ground energy
is permitted here. A cheap norm upper bound on the complete resolvent can also suffice;
it must improve strictly on `1/κ` for the specified operator, rather than assume a gap.

There is an alternative that avoids compact-resolvent and ordered-eigenvalue machinery.
Split the **inner form** into a finite block and its full orthogonal tail. Certify lower
bounds `a>0`, `d>0` on the two diagonal forms and a cross bound
`|q(x,y)|≤b‖x‖‖y‖`, `b≥0`. If the SIRK finite-block lower-edge error is `δ`, use
`a=Ehat_head,0-δ`, after identifying the bottom of that entire block. The complete form
is then bounded below by

$$\frac{a+d-\sqrt{(a-d)^2+4b^2}}2\,(\|x\|^2+\|y\|^2).$$

The margin is positive if `b²<ad`. This is a small-matrix Schur comparison, not an
assumption of the final mass gap; U2 must supply the actual tail and coupling estimates.
Over $\mathbb{Q}$, both the scalar/vector Schur coercivity margin (`c = (ad - b²)/(a + d) > 0`,
`uSirk_schur_head_tail_positive`, `uSirk_U4_schur_head_tail_margin`) and the finite-`M` stopping
rules (`uSirk_finite_M_certifies_U4_gap`, `uSirk_finite_M_certifies_U3_gap`) are now **proved** in
[ChapterUltrafinitistSirk](BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean).
A proposed failure of Gershgorin in one basis calls for a different weighted/block form
bound, not deletion of cross or quartic terms. Reuse the existing core-to-closed-form
transfer and `ym_fock_mass_gap_of_one_particle_form_gap` after this strict absolute bound
lands. For inner target 2, an analogous comparison needs an independently identified
ground-complement decomposition and its projection error. Do not deflate an unknown ground
without pricing that error.

### U5. Find and certify one strong coupling with a positive margin

First normalize the complete operator by a proved unitary dilation, if useful. Derive its
coupling dependence on the actual kinetic and passive coordinates; do not assume that all
99 coordinates scale as a scalar quartic oscillator. Even in the schematic family
`-Δ+g²x⁴`, the dilation gives energy scale `g^(2/3)`, not `g²`. Mixed magnetic terms,
flat channels, ghost factors and ordering constants require their own exact identities.

Specify a dimensionless strong-coupling threshold `g_sc>0` for this normalization before
the search. The numerical candidate search should return a rational `g_star≥g_sc`, scale
`s(g_star)`, shift `κ`, cutoff `L`, admitted `(m,q,N)`, interval-valued spectral data and
all U2 error terms. Search on the complete gauge-fixed operator with informed starts covering
the low physical sectors. An outer vacuum start has rank one and cannot find the relevant inner
levels. Reflection sectors are useful only with a proof of low-spectrum coverage and
ordering. Lattice `g²/2` scaling and scalar-stripped negative floors are not candidates
for this unchanged operator. A search failure is data, not a no-gap theorem.

Prove, using interval/rational bounds with outward rounding, one of these **witnesses**:

- Inner target 2: `Mhat(g_star,L,m)-E_gap(g_star,L,m)≥η>0`, with the full spectral count
  and continuum/tail hypotheses discharged for that same row.
- Outer target 1: U4's absolute lower bound is at least `η>0`, with every finite-block,
  tail and coupling error included, hence `H_gstar≥η(I-P_Ω)` after the justified lift.

To justify searching at strong coupling rather than merely trying larger numbers, derive
bounds on signal **and error**. For example, an independently certified approximation
mass bound `Mhat(g)≥A g^p-B` and error envelope `E_gap(g)≤C g^q+D`, with
`A>0`, `B,C,D≥0`, `p>q≥0`, give an eventual positive margin. This is an analytic
work item, not a known QYM scaling law. If `p=q`, compare the leading constants; if the
error grows faster, stronger coupling does not justify the strategy. Under normalization
by `s(g)`, both the physical mass and energy error may grow proportionally to `s(g)`.
Then their ratio does not improve with `g`; improve the normalized approximation or tail
estimate instead. Never compare a growing energy with a fixed dimensionless residual.

For the requested non-growth guarantee, prove U2 with constants uniform over all admitted
`m` at this `g_star` (and over `L` only if a continuum passage is claimed). Choose one
finite `m_star` with positive margin; no infinite Krylov limit is required. Retain that
certificate if a later raw solve is worse. On nested spaces the accepted smaller-rank
approximant can be embedded in a larger space; changing shifts can destroy nesting and
must be treated as a new scheme. This gives a reproducible successful witness, rather
than an unsupported claim that every larger raw run improves the mass. A witness at
one coupling is an existence theorem for that specified model; it does not establish all
couplings or removal of spatial/ultraviolet/infrared regulators without the stated transfers.

### U6. Ordered Lean work and acceptance

1. **Definitions and arithmetic.** Bind the physical closure, target, scale and schedule to
   the existing U3/U6 inverse-interval and U5 positive-margin lemmas. Identify the scalar
   supplied by this calculation as either the inner separation or the absolute lower edge.
2. **Projection and leakage.** Reuse the U1 finite-rank counterexamples and the U2 block
   bound. Establish the weighted residual comparison across horizons, then supply the
   physical cross and tail estimates for this compression.
3. **Uniform rational and arithmetic budgets:** instantiate the shared QYM segment,
   constructive rational error, shift admissibility and `Cbar,Dbar,a`; certify solves,
   orthogonality, Gram cutoff and precision with bounds uniform in admitted `m`. Packets
   **U-S1**–**U-S4** above supply the finite-horizon rational $m(M)$ baseline feeding **U2**–**U5**,
   leaving the omitted-space block norms and physical Gauss/continuum transfers as the open
   analytic obligations.
4. **Spectral coverage:** prove the required min–max/counting/projector result, or execute
   U4's direct form route. Reuse the existing second-edge Temple and form-lift modules
   where applicable. No residual-to-nearest-eigenvalue lemma substitutes for this packet.
5. **Strong-coupling witness:** certify actual parameters and a strict positive margin;
   distinguish a fixed finite model, the full inner realization and its outer lift.
   Prove a uniform-in-`L` transfer only where required, with common cores and projections.
6. **Specialist verification:** compile the affected/new modules, audit their axioms and
   export the successful concrete certificate for the existing nanoda/regeneration lane.
   Run numerical suites only for the solver/certificate changes actually implemented.
   Report any remaining hypothesis explicitly; do not claim the mass gap from an
   uninstantiated `UniformError` or a named `StrongCouplingWitness` assumption.

Use the proved two-smearing refinement and its finite-span obstruction.
Identify the physical form for U2 and the chosen U3 or U4 spectral test. Reuse the basis
bridge, enumeration, ESA, residual seam and second-edge example for their stated operators.

## External-source audit for the nested Hamiltonian (2026-11-11)

This section replaces the earlier external-source commentary. The mathematical work order
remains S0–S4 below, in the nested-Fock/Mehler/Hashimoto/SIRK formalism. Its endpoints are
an absolute inner form bound (target 1), or separation above an identified inner ground
space (target 2), followed by the appropriate outer lift and certified approximation.
Neither target requires a Wightman construction or a four-dimensional Euclidean measure.
The optional comparison with those theories follows the selected-witness work order in [cftproof.md](cftproof.md).

### Physical state: one outer particle per informed spatial point

The empty outer vacuum represents mathematical emptiness. The physical prior has one
outer particle at each point of 3D space about which field information is specified;
information at several points can give a many-outer-particle state. `N_out = 1` is a
single spatial contribution, not a global restriction on the real-world model. The
outer-free Hamiltonian retains the interacting field content inside each inner state.

Read [book.tex](book.tex), “Free field parametrization in Statistical Field Theory”:
recursive second quantization; the number-density proposition at finitely many distinct
spatial points; and its normalization using local tensor factors with at most one point.
Specify joint priors and spatial localization as well as the local occupation. In a
finite resolved implementation use stated spatial supports and embeddings into the
existing spatial/field/jet coordinates; refinement is a separate representation task.

Physical expectations are taken in that populated prior, not in empty outer space.
`dΓ(O)` and products of number densities can have nonzero expectations there. Their
annihilation of `Ω_out` is not an obstruction and requires no number-changing repair.
Distinguish the energy to populate empty outer space (target 1) from an excitation gap
inside a populated physical sector (target 2 with the relevant sector and ground space).
Neither identifies a generic information prior with a ground or stationary state.

### What the three folders contribute

For snapshot revisions and the exact scope of the review, see `cftproof.md`,
“Sources, versions and what was actually inspected”. We inspected the
[October source](../OpenAI-YM-20261028/README.md), the
[independent review](../YM/README.md), and the
[Balaban drafts](../Yang--Mills-LLM-experiment/README.md), including the YM4 assembly PDF.
These provide proof-contract examples and candidate analytic techniques. No external
construction is identified with our inner operator, physical space or outer Hamiltonian.
In particular, absence of a gap theorem there does not prove or refute coercivity here.
The draft corpus warns that its claims remain tentative, including QED3/YM3.

* The October `PublicTheory.lean` separates positivity from a spectral gap, and
  `ChallengeSpec.lean` binds multiple properties to the same witness. Reuse the discipline,
  without adding its Wightman axioms to S2's assumptions or acceptance criteria.
* The review's `AcceptanceSpec.lean` fixes normalization and observable identities before
  accepting conclusions. For S0–S4 the corresponding contract is the **actual nested**
  `h`, its Mehler realization, core, physical sector and outer lift, held fixed throughout.
* The Balaban conditional-law checklist suggests how to audit a future Gaussian
  comparison, but its CP box is not closed. Its volume-first scalar SU(2) construction
  and its reflection hypotheses are not hypotheses of this Hamiltonian programme.

### Corrections to the earlier analogy

**The two targets are not the external open-question list.** An inner Hilbert space used
as the one-particle input to `dΓ_out` need not be a relativistic one-particle mass-shell
subspace. Identifying such a space would require translations, dispersion and observable
intertwiners. Our target 2 is an inner excitation separation; it is not construction of
Wightman single-particle states. Target 1 gives an outer-vacuum gap within the nested
model, independently of whether any Euclidean/Wightman identification can be proved.

**Retain the vacuum in gap statements.** For `H = dΓ(h)` a successful target 1 yields
`H ≥ m N_out ≥ m(I − P_Ω)`, and therefore no spectrum in `(0,m)`.
A claim that the joint energy–momentum projection of a ball containing zero vanishes
would incorrectly remove the vacuum. For a degenerate ground space use its full
projection. Positive energy and non-freeness are neither replacement bounds nor evidence
for either S2 target. A short-distance exclusion of finite Wick profiles is not a spectral
exclusion suitable for Temple's inequality.

**Coordinate degree and local-field weight are different.** The source-present
`totalDegree_magPoly_le ≤ 2` and `totalDegree_magWeight_le ≤ 4` count ordinary polynomial
degree in 99 independent coordinates. `idxD` is one such coordinate, of polynomial
degree one; it is not an extra differentiation operation on a spacetime label. The
external curvature/derivative filtration and its gauge/Bianchi quotient require a new
dictionary in cftproof B0. No OPE exponent or stress-trace coefficient follows from our
degree bounds. Retain the bounds as growth-class inputs to S2, not as analytic domination.

### Refined S0–S4 deliverables

1. **S0 contract:** record the normalized Mehler measure, unitary, actual momentum action,
   common core and closure. Match `B = L + Q` and all constants to that same operator.
   Existing conjugation/norm identities are reusable; Gaussian representation alone adds
   no confinement and does not identify the physical kinetic form with Hermite degree.
2. **S1 channel audit:** classify zero/flat directions of the complete magnetic form and
   kinetic operator together. For each proposed confinement mechanism state which variables
   carry derivatives, which are parameters, and whether a physical reduction is used.
   This is the relevant lesson from separating background construction, linear inversion
   and Gaussian integration in the Balaban diagram: a local Hessian bound does not yet
   control the global physical operator. Prove any averaging or Schur-complement error.
3. **S2 estimate packet:** choose target 1 or 2 before estimating. Supply the positive
   constant, invariant sector/ground projection, dependence on coupling and dimension,
   extension from core to closed form, and an explicit theorem for the unchanged `h`.
   Keep graph-norm domination and absolute lower-edge coercivity separate: each needs
   its own proof. Quartic degree, ESA and nonnegative form data alone prove neither gap.
4. **S3 approximation packet:** bind Hashimoto/SIRK's generator and bounded resolvent
   to that same closure. Retain rational approximation, solve defects, orthogonality,
   rounding and full basis tails separately. Select shifts from the actual spectral or
   numerical-range bounds; retain the paper's finite shift-budget restrictions below.
   Keep an independently proved separation threshold for Temple; a positive lattice
   probe or short-distance coefficient from the external construction cannot provide it.
   Record the populated spatial prior used as initial data and its outer occupation;
   the empty outer start alone cannot test physical field predictions. A multi-point
   prior requires the corresponding many-particle evolution and joint observables.
5. **S4 acceptance packet:** use one identified operator/core/sector for both the
   analytic bound and numerical certificate. Check the outer lift and full ground space,
   then follow §M4.9 before §M4.3. Record endpoint binders, axiom closure and source hashes.
   Give reference-model diagnostics their own labels rather than calling them physical
   certificates. No Euclidean reconstruction is an additional S4 completion requirement.

The next task remains the QYM analytic row of
[CURRENT_WORK_ORDER.md](CURRENT_WORK_ORDER.md). A useful candidate method may be adapted
from a draft only after its hypotheses are proved for this inner operator. If the method
also gives the SM graph estimate, pass its precise statement and constants to P4 of
[SM_ESA_COMPLETION_PLAN.md](SM_ESA_COMPLETION_PLAN.md); a QYM gap alone does not supply it.

## Revised work package (2026-11-08)

This revision supersedes the roadmap and completion claims of the dated phases below **as a
reading guide for this file**. Those notes remain implementation history. It does not replace
the programme ordering in `CURRENT_WORK_ORDER.md`: the non-abelian one-particle form bound
remains open, and the mass-gap certificate route still has its sector gate (§M4.9 before M4.3).
No Lean proof was compiled for this revision. **U** below denotes an existing mathematical
interface/result within its stated model, **C** a missing hypothesis or bridge, **N** an invalid
inference, and **B** a scope boundary. A theorem's binders, not its name, determine its scope.

### Sources and the object to be bounded

Read these sources by heading rather than by mutable line number:

* [book.tex](book.tex): the recursive second-quantization paragraph beginning “Since the
  second-quantization procedure can be applied recursively”; “Relation with the BRST
  formalism”; “Pure SU(3) Yang-Mills theory”. These fix the nested construction, the
  auxiliary role of BRST, and the $99=3+24+72$ continuous coordinates with ghost grading.
* [Book/FreeField.lean](Book/FreeField.lean): “Why the Gaussian Is the Uniform Measure on
  the Infinite Sphere: the Mehler Limit”; [Book/SolovayTensor.lean](Book/SolovayTensor.lean):
  “Only the Mehler Measure on the Infinite Part”. These supply the Gaussian coordinate
  substrate, not a dynamical Yang–Mills gap.
* [Book/YangMillsQuantization.lean](Book/YangMillsQuantization.lean): “The Weyl-Gauge
  Quadratic Form and the Friedrichs Route”. Read its energy-origin discussion together
  with the $\mu N$ boundary below; a change of one-particle origin changes outer dynamics.
* [Hashimoto–Nodera](../papers/Hashimoto.md), Definition 2.4, §4 and Theorem 4.1:
  bounded resolvents and rational approximation of operator $\phi$-functions.
* [BookProof.lean](BookProof.lean): the live proof-source inventory. The generated
  `YANG_MILLS_MASS_GAP_LEAN.md` corpus snapshot is produced on demand, is not tracked in this
  repository and is absent from this tree; check its declarations against the source modules and
  distinguish abstract implications from concrete instantiations.

Use $\mathcal K$ for the inner field/configuration Hilbert space and $h$ for its
gauge-fixed Hamiltonian. Its implemented bosonic core is the Gauss–polynomial core in
$L^2(\mathbb R^{99})$. The manuscript also has discrete ghost/graded factors; the bosonic
core alone does not implement the entire graded theory. Use $C^\dagger,A$ for the **outer**
ladders, $\Omega_{\rm out}$ for their vacuum, and $Q$ for the BRST charge. The final
number-preserving operator of record is

$$H=d\Gamma(h)=\sum_{j,k}\langle e_j,h e_k\rangle C^\dagger(e_j)A(e_k),
\qquad H\Omega_{\rm out}=0.$$

The inner Hamiltonian retains its pair terms and interactions. Making the outer expression
quadratic does not diagonalize $h$. On the implemented core its positive convention is
$q_h(u)=\tfrac12\sum\|\pi u\|^2+\tfrac12\sum\|B u\|^2$; reconcile signs and coupling
normalizations with the manuscript when identifying operators.

There are **two distinct targets**:

1. **Outer-vacuum gap:** prove $q_h(u)\ge m\|u\|^2$ for **all** inner core vectors,
   with $m>0$, extend to the Friedrichs form domain, then lift to
   $H\ge m N_{\rm out}\ge m(I-P_{\Omega_{\rm out}})$. Here the target is the absolute
   bottom of $h$, including any inner ground/squeezed state.
2. **Inner excitation separation:** identify a ground eigenspace $G$ at $E_0$ and prove
   $q_h(u)-E_0\|u\|^2\ge\Delta\|u\|^2$ for $u\perp G$, $\Delta>0$.
   This can support Temple certificates for that inner sector. It does not imply target 1
   when $E_0=0$: an inner zero mode is a non-vacuum zero-energy outer one-particle state.

**B:** replacing $h$ by $h+\mu I$ replaces $H$ by $H+\mu N_{\rm out}$, not by a scalar
vacuum offset. The resulting artificial gap must be labeled a modified model.
`RequestProject/NestedFock.lean` makes this distinction explicit. Even/odd Ritz separation
also requires a proof that those sectors exhaust the relevant low spectral subspace;
reflection symmetry alone does not establish this.

### Corrections that gate every later phase

**N — lower bounds cannot be subtracted.** From
$\lambda_0(h)\ge L_0=c_1\mu_0-c_2$ and
$\lambda_1(h)\ge L_1=c_1\mu_1-c_2$, one cannot conclude
$\lambda_1(h)-\lambda_0(h)\ge L_1-L_0$. For example,
$h_{\rm ref}=\operatorname{diag}(0,1)$ and $h=\operatorname{diag}(M,M+\varepsilon)$
with $M\ge1$, $0<\varepsilon<1$ satisfy $h\ge h_{\rm ref}$ but have gap $\varepsilon$.
In `BookProof/YangMillsFormDomination.lean`, `certified_separation` is an algebraic equality
between comparison thresholds; `certified_gap_eq` isolates their difference as `c₁·refGap` (the
shift `c₂` cancels) and `certified_gap_pos` proves it positive.  `FormDomination.weaken` allows
lowering the ratio and raising the additive shift while keeping a certificate.
Neither identifies the actual interacting ground level or its orthogonal complement.

Valid alternatives are: an absolute bound $L_0>0$ for target 1; a min–max lower bound $L_1$
and independent ground **upper** bound $U_0<L_1$ for target 2; or a direct coercive estimate
on the complement of an identified invariant ground space. If using the reference vacuum's
complement, prove that it is the correct invariant sector. A condition `c 0 = 0` alone does
not identify the interacting ground complement.

**N — Gaussian representation is not confinement.** Multiplication by the square root of
a Gaussian density is a unitary representation change. In one coordinate, with
$d\gamma=(2\pi)^{-1/2}e^{-x^2/2}dx$ and $Uf=\gamma^{1/2}f$,
$U\partial U^{-1}=\partial+x/2$. Thus the Gaussian Dirichlet operator
$\partial^*\partial=-\partial^2+x\partial$ transports to
$-\partial^2+x^2/4-1/2$, an oscillator number operator, **not** the free Laplacian.
The Hermite degree form is not automatically the physical $\tfrac12\sum\pi^2$ form.
Prove the conjugation identity for the actual momentum convention before comparing forms.

**N — lift products after inner composition.** On the outer one-particle sector
$d\Gamma(M)d\Gamma(N)=d\Gamma(MN)$, but on general bosonic sectors their difference
has a normally ordered two-particle contribution. Already
$d\Gamma(I)^2=N_{\rm out}^2\ne N_{\rm out}=d\Gamma(I^2)$.
Use $d\Gamma(B^2)$ when lifting an inner magnetic square; do not replace it by
$d\Gamma(B)^2$. A defined inner-composition algebra must be explicitly distinguished
from ordinary outer operator multiplication. The historical sandwich statements below
do not remove this obligation.

**C — a diagonal surrogate needs an intertwiner.** The occupation forms `degreeForm`,
`quarticDegreeForm` and `yangMillsForm T g`, and the identity
`sandwich_diag_magComp`, are useful models. The split of the concrete `magPoly` into
derivative and commutator pieces does not prove that its square is diagonal, or equal to
$:N^2:$. Require a unitary/core map $J$, its domain properties, and either
$q_h(Jc)=q_{\rm model}(c)$ or a proved inequality with explicit error constants.
No equality of those forms follows just from both being called “Yang–Mills”.

### Work package S0 — identify the Mehler realization and its domains (first)

Specify the Gaussian finite-coordinate measures, inner Hilbert space, graded factors,
cylindrical core and the Lebesgue/Gaussian/Hermite unitary maps. Distinguish a Hermite
**basis cutoff** $\Lambda$ in a fixed $99$-coordinate realization from adding field/spatial
degrees of freedom, changing volume $L$, or removing a regulator $a$. Give embeddings
and a form core for each limit actually claimed. Infinite product Gaussian sequences are
not an identity-covariance Gaussian probability on $\ell^2$; use the coordinate measure
space and its $L^2$ space rather than asserting that its samples lie in $\ell^2$.

**Existing U:** `ChapterMehlerUniqueness.mehler_unique_by_finite_marginals` identifies the
coordinate law under its Gaussian-marginal hypothesis. It is not uniqueness of a vacuum,
a Hamiltonian, or its self-adjoint extension. A Mehler/Ornstein–Uhlenbeck reference semigroup
can organize estimates, but its reference gap is not yet a gap of $h$.

**Acceptance:** a diagram of the concrete core embeddings with norm, momentum and magnetic
operator identities; an explicit list of form-domain and self-adjoint-extension inputs.
Proposed deliverable: `BookProof/Qym/ChapterYangMillsMehlerBridge.lean` (new work, not
an existing declaration). Reuse `ChapterHermiteProductCore` and `ChapterYangMillsHermite`.

### Work package S1 — classify soft directions on the actual configuration space

Work with the full $B=B_{\rm deriv}+gB_{\rm comm}$, independent derivative coordinates
and any imposed tie/compatibility conditions. For a non-abelian theory a general pure
gauge is a gauge transform of zero, not an arbitrary $A_i=\partial_i\phi$; the latter
description is abelian/linearized. Commuting constant Cartan fields are candidate valleys
only after boundary conditions and the derivative constraints have been specified.

The book uses BRST primarily to simplify **observable** equivalence classes, without
quotienting its gauge-variant wave-function. Do not impose a Hilbert cohomology quotient
as an automatic definition of the manuscript's state space. If choosing that route, state
the additional realization, positive Hilbert norm, closed charge, domain invariance and
strong commutation assumptions. Algebraic nilpotency and constant-gauge commutators alone
do not prove those analytic assumptions for the full dynamics.

For a channel argument, separate Cartan, root, spatial translation and jet directions.
Prove a transverse oscillator estimate on each chart, including root hyperplanes with
enhanced stabilizer; then an IMS/localization bound paying for partition gradients.
Do not assume
$\|B_{\rm deriv}+gB_{\rm comm}\|^2\ge g^2\|B_{\rm comm}\|^2$:
the cross term can be negative. A valid starting estimate is
$\|X+Y\|^2\ge(1-\epsilon)\|X\|^2-(\epsilon^{-1}-1)\|Y\|^2$
for $0<\epsilon<1$, with the loss controlled separately.

**Acceptance:** a global estimate for the concrete $q_h$, with all localization and
domain errors accounted for. Finite-dimensional channel confinement can prove compactness
only under its extra hypotheses; it supplies neither an explicit separation constant nor
uniformity under new degrees of freedom or infinite volume. Spatial translations may
leave continuous spectrum even when internal channels are confined.

### Work package S2 — prove the bound needed by the chosen target

For target 1 seek $q_h\ge m\|\cdot\|^2$ on the entire inner core. For target 2 seek
$q_h-E_0\|\cdot\|^2\ge\Delta\|(I-P_G)\cdot\|^2$, with $G$ identified and reducing.
A reference estimate $q_h\ge c_1q_{\rm ref}-c_2\|\cdot\|^2$ gives
$m=c_1\mu_0-c_2$ for target 1 only if this number is positive. For target 2 one may use
$\Delta\ge c_1\mu_1-c_2-U_0>0$ under the min–max hypotheses and a certified $U_0$.
Record dependence on coupling, volume, coordinate count and cutoffs; fix the physical
energy origin before interpreting $m$ as an outer mass scale.

Retain the oscillator reference with the consistent normalization
$h_{\rm ref}=\sum_i\omega_i(N_i+1/2)$, gap $\min_i\omega_i$. Its Schrödinger realization
is $\tfrac12\sum_i(-\partial_i^2+\omega_i^2x_i^2)$ in units $\hbar=1$.
Do not add a parity penalty or oscillator potential to $h$ to obtain the desired answer.
For off-diagonal terms a bound $|q_K|\le a q_{\rm ref}+b\|\cdot\|^2$, $a<1$, must
apply to the **actual** interaction; the ladder model's sharp constants are not yet that
estimate. Extend core inequalities to closed forms and identify their Friedrichs operators.
ESA and a commutator estimate establish operator control, not a positive gap by themselves.

**Acceptance:** a concrete positive $m$, or $L_1-U_0$, with a theorem connecting it to
the selected operator and sector. This is the analytic gate before claiming Temple separation.

### Work package S3 — use Hashimoto for approximation, with a separate spectral gate

Take the paper's generator to be $A=-h_F$ (or a declared rescaling $-t h_F$), where $h_F$
is the chosen positive self-adjoint realization. For $\gamma>0$,
$X_\gamma=(\gamma I-A)^{-1}=(\gamma I+h_F)^{-1}$ is bounded with norm at most
$1/\gamma$, irrespective of whether a positive mass gap has been proved.
The paper's Definition 2.4 uses $f_\gamma(z)=f(\gamma-z^{-1})$ on the bounded
resolvent; verify the functional-calculus admissibility for the function being used.
For Theorem 4.1 retain the real shifts $\gamma_j=N_{\rm shift}-sj>0$ and
$m_{\rm Krylov}<N_{\rm shift}/s$. Use different notation for these parameters and
the outer number operator. Its estimate has the form

$$\|\phi_k(A)v-u_m\|\le
2C\|v\|e^{-sm}\inf_{r\in\mathcal R^{\rm SIRK}_{m-1}}
\|f_{k,N_{\rm shift}}-r\|_{\infty,\Sigma}.$$

This includes the rational best-approximation factor and invertibility/numerical-range
hypotheses. The exponential factor alone is not a convergence proof as $m\to\infty$:
the fixed shift budget bounds admissible $m$. A changing budget requires new uniform
estimates. Complex shifts in the Lean corpus are a separate extension, not this paper's
§4 schedule. Neither a $\phi_k(A)v$ error nor a semigroup approximation error is
automatically a Temple eigenvector residual or a certificate excluding unseen spectrum.

The rate itself is now a theorem rather than a target — see the 2026-11-13i section — and the two
things that section names as missing are proved in the 2026-11-13j one: the residual seam
`sirk_ritz_resid_le` and the reflection `A' = \gamma^{-1} - X_\gamma` with its gap transfer
`gap_transfer`. In one sentence: run the certificate on the resolvent, not on `h_F`. The
2026-11-13m section closes the composition — the SIRK bound becomes a residual *of* `A'` and
Temple runs there (`sirk_reflected_gap_certificate`). The 2026-11-13o section then takes the one
input that composition still states, `hsep`, and moves it to a form bound on the complement of
the certified eigenvector (`SpectralSplitting.deflated_re_inner_ge`). The 2026-11-13p section
supplies the spectrum union that reduction needs — `spectrum A ⊆ spectrum (A ∘ Q) ∪ {l}`, proved
as the factorization `t • 1 − A = (t • 1 − A ∘ Q)(1 − (l/t) • P)`. It does **not** close the
reduction, and the 2026-11-13q section says why: `A ∘ Q` kills the eigenvector, so `0` is always
in the deflated spectrum and a deflated-spectrum bound forces `b ≤ 0`. The form bound therefore
has to be read on the *compression* of `A'` to `yᗮ`, not on the deflation — and the
2026-11-13r section builds that operator (`SpectralSplitting.compressed`) and proves
`spectrum A ⊆ spectrum (compressed) ∪ {lam}`; the 2026-11-13s section then derives `hsep`
itself from the complement form bound
(`SpectralSplitting.spectralSeparation_of_compressionBound`), so the only remaining input is
`b ‖z‖² ≤ re ⟪z, A' z⟫` on `yᗮ` — and the 2026-11-13t section supplies it from an
operator-norm measurement `‖A - c • 1‖ ≤ c - b`, and the 2026-11-13u section feeds that from
the shift-invert itself: `‖R‖ ≤ γ⁻¹ - b` gives `‖A' - γ⁻¹ • 1‖ ≤ γ⁻¹ - b` and the end-to-end
certificate with no separation hypothesis left.  The 2026-11-13v section then makes the level
strictly positive: a bottom edge `e` gives `‖R‖ ≤ (e + γ)⁻¹ = γ⁻¹ - resolventEdge γ e`, so the
separation runs at `b = resolventEdge γ e > 0`, and the two-sided Temple band closes around
`sInf (spectrum ℝ A') = λ'`.  The 2026-11-13w section makes the choice of input explicit: a single
type `ReflectedSeparationSource` accepts *either* that bottom edge or the `13s` complement form
bound, and `spectralSeparation_of_source` discharges both into the same separation; it also puts
the band into the per-coupling gap table (`ReflectedBandRow`, `reflected_band_table`) and shows the
edge cannot be replaced by positivity plus a certified eigenvector
(`bottomEdge_not_implied_by_positivity`).

For an approximate resolvent solve $(h_F+\gamma)y\approx v$ with defect $r$, use
$\|y-X_\gamma v\|\le\|r\|/\gamma$. Carry these solve errors, orthogonality loss,
rounding enclosures and basis tails into the final residual bound. For a Galerkin vector,
$\|(h_F-\theta)u\|$ includes $(I-P_\Lambda)h_Fu$; the residual inside the compressed
matrix omits that tail. Also distinguish $P_\Lambda X_\gamma P_\Lambda$ from
$(P_\Lambda h_F P_\Lambda+\gamma)^{-1}$; their equality is not automatic.

After S2 supplies a genuine lower bound $\beta$ for the rest of the relevant spectrum,
verify $\theta<\beta$ and apply Temple:

$$\theta-\frac{\eta^2}{\beta-\theta}\le E_0\le\theta.$$

Use an independently established $\beta-\theta\ge d>0$ for a uniform error estimate.
Never define $\beta=\theta+c_1\Delta_{\rm ref}$ solely from reference domination.
Strong resolvent convergence alone does not turn a finite matrix gap into a limit gap;
transfer a uniform continuum form/spectral estimate with its explicit hypotheses.

### Work package S4 — lift and verify without changing the model

Use `ym_fock_gap_of_one_particle_form_gap` and the Friedrichs extension machinery only
after the concrete S2 bound covers all inner states used by that lift. If a physical
reduction is used, prove its compatibility with the outer lift. A zero inner ground space
requires an explicitly changed one-particle space or a different ground-sector theorem;
it cannot be silently removed to obtain the outer-vacuum statement.

For the certificate campaign, retain the current §M4.9 sector gate and label existing
finite-truncation results as diagnostics until the sector and continuum inputs are met.
Keep an error budget by source (form comparison, basis tail, rational approximation,
linear solve, floating-point enclosure). Numerical agreement checks the implementation;
it does not discharge S2. Follow the repository regeneration/nanoda workflow only when
solver, Hamiltonian or certificate artifacts change.

### Lean reuse and completion ledger

Source paths below are relative to `BookProof/`.

* `ChapterMehlerUniqueness.mehler_unique_by_finite_marginals`: U, Gaussian coordinate
  law; C, concrete dynamical intertwiner.
* `Qym/ChapterYangMillsHermite.lean`, `ymHamiltonian`: U, positive symmetric concrete
  core operator; C, coercive bound for this operator.
* `ChapterReferenceGap.lean`, `href_spectral_gap`: U, oscillator reference form gap;
  C, sector alignment and comparison margin.
* `YangMillsFormDomination.lean`, `ground_bound`, `excited_bound`: U, model form
  inequalities; N, subtracting their lower thresholds as actual levels.
* `YangMillsFormClosureNonDiagonal.lean`: U, model relative-form estimates;
  C, identify physical kernel and close its realization.
* `Qym/ChapterYangMillsFieldStrengthSplit.lean`: U, concrete polynomial split;
  C, global channel estimate, not equality to a diagonal symbol.
* `Sirk/ChapterHashimotoShiftInvert.lean`, `exists_isShiftInvert`: U, the shift-invert is
  bounded, unique, and determines the operator (`shiftInvert_determines`); C, a *computed*
  rational approximant with verified errors.
* `Textbook/ChapterH4.lean`–`ChapterH6.lean`, `Sirk/ChapterSirkEndToEnd.lean`: U, the error
  bound *as a function of the Krylov order* — `sirkBound C Dmin h nv m = 2 C Dmin e^{-hm} nv`
  is antitone (`sirk_error_bound_antitone`), tends to `0` (`sirk_error_decay_exponential`),
  is attained end-to-end at a seed (`sirk_end_to_end`) and in operator norm
  (`sirk_error_opNorm_le`, `sirk_opNorm_error_tendsto_zero`), and *is a Ritz residual*
  (`sirk_ritz_resid_le`: `resid X (V y) ≤ ‖X − sirkApprox V psiB‖` at a reduced eigenpair,
  no factor 2, via `resid_le_norm_sub_smul`); C, the rate's two source-paper inputs
  (Crouzeix's `C` and the deformation `hdecay : D ≤ e^{-hm} Dmin`).
* `Sirk/ChapterResolventTransfer.lean`: U, the two transfers from the shift-invert to `h_F` —
  the eigenvector reflection (`resolvent_reflection_eigenvector`: `A' = γ⁻¹ 1 − X_γ` has the
  eigenvalue `resolventEdge γ e = e/(γ(e+γ))`, strictly increasing on `[0, ∞)`), the inversion
  `resolventEdge_inv`, and the gap transfer `gap_transfer`: `g ≥ γ² g_X`; the assembly
  `sirk_reflected_gap_certificate` (SIRK bound → `resid` of `A'` → Temple on `A'` → `γ² λ' ≤ e`);
  C, that `γ` is a *real* shift and that the separation `s_X` is a property of the selected
  operator (S2).
* `Sirk/ChapterSirkTruncation.lean`: U, a rank-truncated Gram costs `‖r_X‖·δ`, with `δ` the
  discarded part of the seed (`sirk_end_to_end_truncated`); C, the tolerance → `δ` link.
* `Sirk/ChapterSirkRestart.lean`: U, `n` restarts cost `n·sirkBound`; N, that is linear in the
  restart count, so restarting buys no rate.
* `Sirk/ChapterTempleSeparationNecessary.lean`: N, residual-only edge inference;
  C, independent full-space separation.
* `Qym/ChapterYangMillsFockGapChain.lean`: U, conditional concrete outer lift;
  C, positive one-particle form input.
* `Qym/ChapterYangMillsOuterFockFL.lean`: U, abelian parcel ESA result;
  B, not the non-abelian gap theorem.
* `Qym/ChapterYangMillsHermiteAnalytic.lean`, `dirichletPoly`,
  `norm_polyLp_iterate_hermiteR`: U, the polynomial form core of `gaussDirichlet`, diagonal in the
  Hermite basis, with `TᵐH_n = nᵐH_n` and the `L²(γ dx)` norm bound; C, an operator on
  `Lp ℝ 2 gaussMeasure` whose *domain* is that core (`gaussOp`'s domain is the `C²` core).
* `Toolbox/ChapterNelsonAnalyticVectors.lean`, `essentiallySelfAdjointOn_of_dense_geometric`: U,
  Nelson's criterion for a dense set of vectors with a common geometric ratio, on the Faris–Lavine
  deficiency propagation; N, Nelson's theorem with per-vector radii.  The eigenbasis criteria
  `essentiallySelfAdjointOn_of_dense_span_eigenvectors` (dense *span*, the usable one) and
  `…_of_dense_eigenvectors` (dense set) need neither summability nor symmetry.  For per-vector data
  the module proves Nussbaum's reduction instead,
  `essentiallySelfAdjointOn_of_dense_vectorsOfUniqueness` (dense set of vectors of uniqueness at
  `±i`); U there is Carleman's analytic ⟹ vector of uniqueness, which is the missing theorem.
* `Qym/ChapterYangMillsPolyCore.lean`: U, nothing — the polynomial core of `gaussDirichlet` as an
  operator on classes is now proved self-adjoint at the closure (`isSelfAdjoint_polyOp_closure`,
  `isSelfAdjoint_gaussOp_closure` in `Qym/ChapterYangMillsPolySelfAdjoint.lean`).  Its earlier ℂ
  specialization (`polyDomC`/`polyOpC`/`polyCore_essentiallySelfAdjoint`) is retired and removed; the
  remaining open item is the S0 *book* prose, not a theorem.
* `Toolbox/ChapterDiagonalSelfAdjoint.lean`, `isSelfAdjoint_closure_diagOp_symm`: U, nothing — a
  symmetric, densely defined operator diagonal in an orthonormal Hilbert basis with real eigenvalues
  has self-adjoint closure (closability is derived, not assumed).  This is the reusable form of the
  S0 argument; `Qym/ChapterYangMillsPolySelfAdjoint` is its instance at `hermiteBasisR` with
  eigenvalues `n`.

Execution order is **S0 → S1 → S2 → S3 → S4**; approximation bookkeeping in S3 can proceed
while S2 remains open. The next reviewable deliverable is the S0 representation bridge
and an explicit S2 theorem signature for the selected target, not another abstract
“domination implies gap” wrapper. For any later Lean change, build the affected modules
and audit final theorem axioms and binders. For this documentation revision, verify paths,
formula consistency, relative links and doc-index freshness; no book HTML build is needed.

### Status after the S0 bridge (2026-11-08)

`BookProof/Qym/ChapterYangMillsMehlerBridge.lean` now carries the part of S0 that the
“Corrections” section gates on, together with the S2 signature (the next section records the
second-order and multiplication identities and the norm identity added afterwards):

* **U** — `gaussRoot_sq` (`(γ^{1/2})² = γ`, the isometry input), `hasDerivAt_gaussRoot`,
  `deriv_gaussRoot`, `hasDerivAt_invGauss`, `hasDerivAt_invGauss_mul`, **`conj_deriv`**
  (`U ∂ U⁻¹ = ∂ + x/2`), **`gaussRoot_vacuum`** (`a = ∂ + x/2` kills the weight, so the corpus's
  `momOp = −i • (pderiv − ½ X ·)` is the Gaussian convention), `hasDerivAt_deriv_gaussRoot`, and
  **`gaussRoot_oscillator_ground`** (`−(γ^{1/2})'' + x²/4·γ^{1/2} − ½·γ^{1/2} = 0`): the Gaussian
  Dirichlet operator is unitarily the oscillator, so the reference gap `½` is the oscillator's and
  never a gap of `q_h`.
* **S2 signature** — `HasOneParticleFormGap e fabc m` states target 1 as a named `Prop` on the
  concrete Gauss–polynomial core. `abelian_no_one_particle_form_gap` shows it is false for
  `fabc = 0`, so it is not a vacuous wrapper, and `no_absolute_gap_of_kernel_vector` records that a
  nonzero kernel vector defeats every positive constant: target 2 does not imply target 1. The
  signature is exactly a lower bound on the Ritz bottom of the concrete operator
  (`hasOneParticleFormGap_iff_le_ritzInf`), so the open input is the single inequality
  `0 < ritzInf` (`exists_pos_hasOneParticleFormGap_iff_ritzInf_pos`); the abelian instance sits at
  the threshold `0` (`ym_abelian_ritzInf_eq_zero`). The signature and the bottom do not depend on
  the mode enumeration — `hasOneParticleFormGap_iff_poly` and `ritzInf_coreRepBasis_eq_poly`
  identify every `e` with the canonical `coreRepPoly 99` — so the open input has the basis-free
  form `0 < ritzInf (ymHamiltonian (coreRepPoly 99) fabc) polyGaussCore`
  (`exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos`).
* **C, unchanged by this module** — the second-order identity `U (−∂² + x∂) U⁻¹ = −∂² + x²/4 − ½`
  on a dense core and its `99`-coordinate product form; the `L²` isometry itself (only its
  pointwise input `gaussRoot_sq` is here); the form core and the self-adjoint-extension inputs. The
  module is one-coordinate analysis plus one abstract linear-algebra statement: it makes no
  spectral claim about `h` and does not by itself move S2.  (The second-order half of that `C` is
  discharged in the next section; the product form is not, and the reason is recorded there.)

Axioms audited: `propext`, `Classical.choice`, `Quot.sound` only. The module builds with no
warnings and no line over 100 characters.

### Status after the S0 identities and the S1 cross term (2026-11-09)

#### S0 — the remaining one-coordinate identities

`BookProof/Qym/ChapterYangMillsMehlerBridge.lean` now also carries, all `sorry`-free and with axioms
`propext`, `Classical.choice`, `Quot.sound`:

* **U — second order.** `conj_dirichlet` is the plan's formula
  `U (−∂² + x∂) U⁻¹ = −∂² + x²/4 − 1/2` for any `f` with two derivatives (stated through the
  weighted Dirichlet operator `gaussDirichlet f = −f'' + x f'`), and `conj_dirichlet_smooth` is the
  same statement on the smooth core, where the two derivatives are `deriv f` and `deriv (deriv f)`.
  The proof is `conj_deriv` **twice** — the drift `x/2` of the first-order identity supplies the
  `x²/4`, its derivative supplies the `−1/2` — which is a concrete confirmation of the plan's
  correction: the derivation of the oscillator from the Gaussian is a statement about `∂` only.
* **U — multiplication.** `conj_mult` (`U (mult V) U⁻¹ = mult V`) and `conj_mult_deriv` (the drift
  multiplies `V` rather than differentiating it).  Together with the second-order identity these
  are exactly the "momentum and magnetic operator identities" of the S0 acceptance list: the
  transform manufactures `x²/4` out of the derivative and moves no potential, so it can neither
  create nor destroy a magnetic gap.
* **U — norm.** `lintegral_norm_sq_conj`: `∫ |γ^{1/2} f|² dx = ∫ |f|² d(γ dx)` in `∫⁻` form, with
  `γ dx` realized as `volume.withDensity (fun x => ofReal (gaussRoot x ^ 2))`.

**N — a correction to this file's earlier ledger, not to the plan.** The previous section said the
`99`-coordinate product form "follows by applying the one-coordinate identity coordinatewise".
That is an invalid inference as stated: coordinatewise application covers only functions depending
on a single coordinate.  The `99`-coordinate statement needs the operator to be a *sum* of
one-coordinate operators that survives the conjugation, i.e. either the tensor decomposition
`U_{99} = ⨂_i U_i` on `⨂_i L²(γ)` with `D_{99} = Σ_i D_i` commuting with it, or the Laplacian
Leibniz rule `Δ(gF) = gΔF + 2⟨∇g, ∇F⟩ + FΔg` together with the `d`-dimensional Gaussian identity
`Δγ^{1/2} = (|x|²/4 + d/2)γ^{1/2}`.  Neither is assembled, so the coordinate-count factor `−99/2`
is **not** proved here, and the product form stays `C`.

The remaining S0 acceptance items are likewise unchanged: the `Lp`-level statement that
multiplication by `γ^{1/2}` is a `LinearIsometryEquiv` (only the integral identity is proved), the
concrete core-embedding diagram, and the closure/Friedrichs list.  That list, made explicit as the
plan's acceptance asks, is — none of it a consequence of the conjugation identities, all of it a
hypothesis about the *domain*:

1. **Closability.** `−Δ + x·∇` densely defined and closable on `C_c^∞` inside `L²(γ dx)`, with the
   Dirichlet form `∫ γ|∇f|² dx` as its closed form and `H¹(γ)` as the form domain.  The smooth
   core must be shown to be a form core, not merely a set on which the identity holds.
2. **Transport to `L²(dx)`.** The unitary at space level (item `C` above), so that the Friedrichs
   operator is the `L²(dx)` operator of `conj_dirichlet` and not only the integral identity.
3. **Product form.** The `99`-coordinate sum needs item 2's product version; the `−99/2` factor and
   the `99`-coordinate domain are part of that statement, not of the one-coordinate analysis.
4. **Corpus pieces that would carry it.** `Toolbox/ChapterFriedrichsExtension` (closed form →
   self-adjoint operator) and `Qym/ChapterYangMillsFriedrichs` (the concrete Yang–Mills slot);
   `Sirk/ChapterHashimotoShiftInvert.IsShiftInvert` supplies the bounded resolvent and its
   `‖R‖ ≤ γ⁻¹` once the form is closed.

Those are inputs S2 must *assume*, not consequences of the identities; the reference oscillator's
spectrum is not `h`'s.

#### S1 — the cross term of the magnetic split

`BookProof/Qym/ChapterYangMillsSoftDirections.lean` turns the plan's two S1 statements about
`B = B_deriv + g B_comm` into theorems, at the level of two abstract vectors:

* **U.** `norm_add_sq_ge_split`: for `0 < ε < 1`,
  `‖X + Y‖² ≥ (1 − ε)‖X‖² − (ε⁻¹ − 1)‖Y‖²`, proved from Cauchy–Schwarz and AM–GM (the AM–GM step
  is `ε(‖X‖ − ε⁻¹‖Y‖)² ≥ 0`).  `norm_add_smul_sq_ge_split` is the shape the plan uses,
  `‖X + g • Y‖² ≥ (1 − ε)‖X‖² − (ε⁻¹ − 1)g²‖Y‖²`, and `norm_add_sq_ge_half` is the `ε = 1/2` case.
* **N.** `no_norm_add_smul_lower_bound`: `‖X + g Y‖² ≥ g²‖Y‖²` is false already for scalars
  (`X = 1`, `Y = −1`, `g = 2` gives `1 < 4`).  So the plan's "do not assume" is a theorem, and the
  counterexample uses no structure constants — non-abelianity is not the source of the failure.

**The outer algebra itself is now small algebra in the corpus.**
`Toolbox/ChapterFockNumberPreservingGap.lean` carries the S1 identities on `dΓ`:
`dGamma_shiftPlus` is the scalar shift in additive form `dΓ(h + c·1) = dΓ(h) + cN` (the
subtractive `dGamma_shiftCol` was already there), `dGamma_comp_one_particle` is composition on the
one-particle sector, `dΓ(M) dΓ(N)|e_k⟩ = dΓ(M·N)|e_k⟩` with `colMul` the column product, and
`dGamma_comp_defect` is the multi-particle defect as a theorem: on two quanta `N² = 4` while
`dΓ(1·1) = N = 2`, so `N² ≠ N`.  Nothing there is conditional.

**What S1 still needs, and what this does not do.** The estimate is a *norm* inequality between two
vectors, so it inherits every `C` of the concrete split: the derivative and commutator parts of
`magPoly` must be identified as vectors in this shape — the squares now do add up
(`Qym/ChapterYangMillsFieldStrengthSplit.magEnergy_eq_parts`, the full `Σ B²` is quadratic plus
cubic plus quartic), but that is an identity, not a domination — the loss
`(ε⁻¹ − 1)g²‖B_comm‖²` must be dominated by the reference form — the `a < 1` input of
`YangMillsFormClosureNonDiagonal` — and no IMS/localization statement is made, so partition
gradients are still unpaid.  The abelian `A_i = ∂_i φ` description of a pure gauge is untouched:
the inequality is agnostic between the abelian and non-abelian readings, and the corpus's
`BrstLongitudinal.gaussVec_eq_longitudinal_add_comm` remains the record that the orbit is larger for
`f ≠ 0`.

S3 and S4 are untouched; S2 is the next subsection.

#### S2 — the relative bound, and the coercivity constant it leaves

`Qym/ChapterYangMillsFieldStrengthSplit.lean` §3c now applies the norm estimate to the concrete
magnetic split and isolates the remaining analytic input.

* **U, unconditional — the cross term.** `magOps_eq_split` is `B = ∂A + [A,A]` for the magnetic
  *operators* on the core (`magDerivOps`, `magCommOps`), and `magEnergy_form_ge_split` is
  `(1 − ε)Σ‖∂A‖² − (ε⁻¹ − 1)Σ‖[A,A]‖² ≤ Σ‖B‖²` for every `ε > 0`: `norm_add_sq_ge_split` summed
  over the `24` field components.  The cubic cross term is thus charged `ε` of the quadratic
  energy and the remainder to the quartic one, and no information about the interaction enters.
* **U, unconditional — the identity.** `magEnergy_form_eq` is the exact decomposition
  `Σ‖B‖² = Σ‖∂A‖² + 2Σ Re⟪∂A, [A,A]⟫ + Σ‖[A,A]‖²`, and `ymHamiltonian_quadForm_split` is the
  physical-core energy identity `⟪x, H₁x⟫ = ½Σ‖πx‖² + ½(that)`.  This is §3b's decomposition of
  `ΣB²` read component by component, so the comparison calculation now carries the full
  interacting energy in its own slot instead of only the quadratic Cartan part.
* **U, unconditional — the quartic weight against the energy.** Exchanging the two parts gives
  the opposite trade, `magEnergy_form_ge_comm`: `(1 − ε)Σ‖[A,A]‖² − (ε⁻¹ − 1)Σ‖∂A‖² ≤ Σ‖B‖²`.
  It is the only unconditional comparison in which the quartic can enter as a lower bound, and it
  bounds the quartic weight *above* by the energy plus the derivative weight
  (`ymHamiltonian_quadForm_ge_comm`, `ymHamiltonian_quadForm_ge_comm_half` at `ε = 1/2`); at a
  Ritz minimiser that is `quarticWeight_le_ritzInf_of_minimiser`.  The relative-bound direction
  needed by the next bullet is not implied by it.
* **U, conditional on one input — the assembly.** `magEnergy_form_ge_of_quart_bound`: if the
  quartic part obeys a relative bound `Σ‖[A,A]‖² ≤ κΣ‖∂A‖² + b‖x‖²`, then for `0 < ε < 1`
  `(1 − ε − (ε⁻¹ − 1)κ)Σ‖∂A‖² − (ε⁻¹ − 1)b‖x‖² ≤ Σ‖B‖²`.  `magEnergy_form_ge_quarter` is the
  plan's `ε = 1/2`, `κ = 1/4` case, leaving `¼Σ‖∂A‖² − b‖x‖²`, and
  `ymHamiltonian_quadForm_ge_of_quart_bound` adds the kinetic half, which is the S2 shape
  `c₁q_ref − c₂‖·‖²` on the core.
* **C, isolated rather than claimed.** The relative bound `κ < 1` for the *quartic* part is the
  hypothesis of the assembly, not a theorem of the split.  On the concrete core `[A,A]²` is a
  quartic potential; bounding it by the quadratic energy is the Kato-type estimate the coefficient
  model supplies (`YangMillsMagneticQuartic.magnetic_le_quartic`, and
  `YangMillsEffectiveBarrier.barrierBound_quartic`, which dominates the free degree form plus
  Simon's barrier up to an explicit shift), and what is still missing is the mode identification
  between that model and the `99`-coordinate core — already recorded elsewhere in this file as
  unformalised.  So the algebraic gate of S2 is closed *given that relative bound*: a strict
  relative bound now yields a positive coefficient on the quadratic energy with the shift carried
  explicitly.  No unconditional `m > 0` and no `L₁ − U₀` is claimed, and no cutoff uniformity or
  IMS/localisation statement is made.

Axioms audited on the ten new theorems: `propext`, `Classical.choice`, `Quot.sound` only.

#### S2 — only the antisymmetric part of `fabc` is physical

`Qym/ChapterYangMillsFieldStrengthSplit.lean` §3b.1b and
`Qym/ChapterYangMillsFockGapChain.lean` §7b record a reduction of the open input that costs no
analysis: the magnetic commutator is an `ε`-contraction of the structure constants, so it sees only
the antisymmetrisation in the two colour slots.

* **U — the antisymmetrisation.** `antisymmStruct fabc = (f_{abc} − f_{acb})/2`, and
  `magBilin_antisymmStruct` is the bilinear form of the antisymmetrised constants written out as
  `(2:ℂ)⁻¹ • (magBilin fabc j k a − magBilin fabc k j a)` (the summation swap is
  `sum_swap_color`).  Contracting with `ε` then gives `magComm_antisymmStruct`: the commutator
  component is unchanged, `magComm (antisymmStruct fabc) i a = magComm fabc i a`, and with the
  derivative half untouched (`magPoly_eq_deriv_add`) every magnetic component is,
  `magPoly_antisymmStruct`; the polynomial energy `Σ B²` is a sum of their squares, so it inherits
  the invariance, `magEnergy_antisymmStruct`.
* **U — the operator and the bottom.** `ymHamiltonian_antisymmStruct` is the operator identity
  `H₁(antisymmStruct fabc) = H₁(fabc)` (`magOps` is a `funext` over the `24` components), and
  `ritzInf_antisymmStruct` transports it to the canonical core: the Ritz bottom is a function of
  `f_{abc} − f_{acb}` alone.
* **U — the symmetric threshold.** `ritzInf_eq_zero_of_symm`: if `f_{abc} = f_{acb}` the
  antisymmetric part vanishes, so the bottom is the abelian one, `0`
  (`ym_abelian_ritzInf_eq_zero`).
* **U — the WLOG form.** The antisymmetrisation is antisymmetric in its two slots
  (`antisymmStruct_antisymm`) and fixed by a second application (`antisymmStruct_idem`), so
  `exists_antisymm_ritzInf_eq` states the input on the antisymmetric subspace: every `fabc` has an
  antisymmetric `g` with the same Ritz bottom.  The open inequality may be assumed to carry
  `f_{abc} = −f_{acb}`.

So the open inequality `0 < ritzInf (ymHamiltonian (coreRepPoly 99) fabc) polyGaussCore` of the
previous subsection is a statement about the antisymmetric part only, and no symmetric shift of the
structure constants can supply the missing positivity.  The abelian case and the symmetric case
both sit exactly at the threshold, which is consistent with the coefficient model's warning above:
positivity has to come from an analytic lower bound for the genuinely non-abelian part, not from
the algebraic split.  This is a reduction, not progress on that bound; the `C` of §3c is unchanged.

Axioms audited on the eleven new theorems: `propext`, `Classical.choice`, `Quot.sound` only.
The book chapter's *Summary and Honest Boundaries* carries the basis-free form of the input and
names `0 < ritzInf (H₁, polyGaussCore)` as the boundary item.

#### S2 — the mode identification, and why the relative bound is not the route

§3c's assembly takes a quartic relative bound as its hypothesis.  That hypothesis is **false** on
the coefficient model, and `Qym/ChapterYangMillsFieldStrengthSplit` §3d proves it:

* **N — `not_quartic_relativeBound`.**  For every `κ` and `b`, some `c : CoreCoeff d` has
  `quarticDegreeForm c > κ · degreeForm c + b · ‖c‖²` (take one mode of occupation `N`:
  quartic `(dN)²` against degree `dN`).  The quartic `:N²:` form grows like `N²` where the degree
  form grows like `N`, so no relative bound in the direction `quartic ≤ κ·quadratic + b‖·‖²`
  exists.  Since §3c needs exactly that direction to pay for the cross term, the norm-inequality
  route cannot produce coercivity; the quartic has to enter through a *lower* bound.

**The genuine half of the mode identification.**  `softmodes.md` and
`YangMillsMagneticQuartic` both recorded "the mode expansion is not formalised".  Two pieces of it
are now proved:

* `modeVec`, `modeIndex`, **`coeffToCore_norm_sq`** — the adapted product-Hermite basis
  `coreBasis e` is indexed by `ℕ ≃ (Fin d →₀ ℕ)`, and the coefficient vector `c` is sent to
  `∑ n, c n · ψ_n`; that map is an isometry, `‖coeffToCore c‖² = coreNormSq c`.  So the model's
  coefficient space *is* a subspace of `L²(ℝᵈ)` with the model's norm, concretely and without
  hypotheses.
* **`totalDegree_occMonomial`** — the monomial of a mode, `∏ i, X i ^ nᵢ`, has total degree
  `∑ i, nᵢ`: the model's multi-index is the field-space degree vector.

**The interface, and what it yields.**

* `ModeIdentification Φ fabc` bundles an isometric map of coefficient vectors into the core whose
  magnetic-energy form is the model's `magneticEnergyForm diagA`.  The form half is the remaining
  mode-expansion step (the Wick/Mehler identification of the multiplication form)
  `∑_m ‖[A,A]_m x‖²` with the diagonal `:N²:` weight `∑_n (∑_a B_a(n)²)‖c n‖²`); the structure has
  no inhabitant in the corpus, and the next subsection shows that the abelian sector provably
  cannot supply one.
* **`magEnergy_ge_of_identification`** — given one, the coefficient model's barrier bound transfers
  to the core: `1/24 · (degreeForm + barrierForm − quarticShift ‖x‖²) ≤ ∑_m ‖B_m x‖²`.  The factor
  `24` is `quarticDegreeForm_le_magnetic` (Cauchy–Schwarz), read in the useful direction.
* **`ymHamiltonian_quadForm_ge_of_identification`** — the S2 shape on the core, with no further
  hypothesis on the interaction: `1/48 · (degreeForm + barrierForm − shift ‖x‖²) ≤ ⟪x, H₁x⟫`.
* **`s2_gap_constant`** — the derived constant: on the identified core
  `c₁/48 · q_ref − ((c₁ μ₀ + quarticShift)/48) ‖x‖² ≤ ⟪x, H₁x⟫`, i.e. the certification ratio is
  `c₁/48` and the shift is `(c₁ μ₀ + K + (1+K)²/4)/48`, `K = rootCount T · g/2`, where `c₁` is
  the free/oscillator ratio with `0 < c₁` and `c₁ωᵢ ≤ 1`; with `c₁ = 1`, `ω ≡ 1` that is
  `m = 1/48 ≈ 0.0208` on the reference form.

So S2's *constant* is now an explicit number rather than an existence claim, and the only missing
input is a single identification statement — not an estimate.  What is still not claimed: that
`ModeIdentification` holds (the form half is unformalised), and hence not any unconditional
`m > 0` for the core.

Axioms audited on the six new theorems: `propext`, `Classical.choice`, `Quot.sound` only.

#### S2 — the abelian sector is a counterexample, not an inhabitant, and the constant as a certificate

The natural try is to inhabit `ModeIdentification` where the commutator vanishes (`fabc = 0`), since
there the magnetic field is only `∂A`.  That is **impossible**, and §3d.1 proves it:

* **`not_modeIdentification_abelian`.**  The `:N²:` magnetic form is normal-ordered, so it vanishes
  on the vacuum mode: `magneticEnergyForm diagA (δ₀) = 0` because `magComp diagA a 0 = 0`.  The
  abelian magnetic operator is not zero there — `magOps_abelian_injective` shows the `0`-th one is
  injective, since its polynomial `∑ j k, levi i j k • X (idxD j k a)` is nonzero
  (`magPoly_zero_ne`, by evaluating at the coordinate `idxD 1 2 0`, where the coefficient is
  `levi 0 1 2 = 1`) and `MvPolynomial` is a domain (`mulOp_eq_zero_imp`).  Combined with the
  isometry of `coeffToCore`/`MI.norm_sq`, `toCore δ₀ ≠ 0`, so the sum of squares cannot be `0`.
  The abelian energy therefore carries exactly the constant that the `:N²:` model has dropped, and
  the identification fails on the vacuum vector — not for an analytic reason, but by normal
  ordering.

**The normal-ordering identity itself.**  Two statements, both unconditional:

* `YangMillsFieldStrength.hopWord_pair_reverse` — the reversed pair `c_j c_j†` acts on `n` by
  `n_j + 1`, while `hopWord_pair_same` gives `n_j` for `c_j†c_j`: the difference is the constant
  `1`, the vacuum subtraction, present per mode in every state.  This is the sandwich-model form of
  the normal-ordering statement, and it is why the ordered pair needs no subtraction.
* `YangMillsMagneticQuartic.quartic_eq_magnetic_add_cross` — the two-component identity
  `quarticDegreeForm c = magneticEnergyForm diagA c + 2 ∑_n n₀n₁‖c n‖²`, i.e.
  `(n₀+n₁)² = n₀² + n₁² + 2n₀n₁`: the `:N²:` weight is the normal-ordered magnetic energy plus the
  cross term, and the cross term is the non-abelian piece.  Dropping it is what makes the model
  coercive, and in the abelian sector it is absent — which is the same fact as
  `not_modeIdentification_abelian`, read in the coefficient model.

**The constant as a certificate (§3d.2).**  `s2FormDomination` is the S2 ratio packaged as a
`BookProof.YangMillsFormDomination.FormDomination` on the identified core, with `c₁ = c₁/48` and
`c₂ = (c₁μ₀ + quarticShift)/48`, so the certificate machinery applies verbatim:
`s2_ground_threshold` is `−(quarticShift/48)‖x‖² ≤ ⟪x, H₁x⟫` on the whole core, and
`s2_excited_threshold` is `((c₁ Δ_ref − quarticShift)/48)‖x‖² ≤ ⟪x, H₁x⟫` on the vacuum-orthogonal
sector.  The excitation threshold is positive exactly when `c₁ Δ_ref > quarticShift`; that is the
honest form of the S2 number, and it shows the shift — the barrier price, not the normal-ordering
constant — is what the constant has to beat.

Axioms audited on the nine new theorems: `propext`, `Classical.choice`, `Quot.sound` only.

#### S2 — the mode expansion on the non-abelian root sector

The identification `ModeIdentification` isolates one statement: `∑_m ‖[A,A]_m x‖²` equals the
diagonal `:N²:` weight on every mode.  Half of it is now unconditional — the *one-pair* amplitude on
the root sector, and with it the split of the weight itself.

**The root pair hops.**  `YangMillsFieldStrength.hopWord_pair_offdiag`: for `i ≠ j` the pair
`c_i† c_j` does not act diagonally.  It moves one quantum from mode `j` to mode `i`,

`c_i† c_j |n⟩ = √((nᵢ+1) nⱼ) |n − eⱼ + eᵢ⟩`,

and `hopWord_pair_offdiag_ne` records that the index really changes when `nⱼ ≠ 0` — so no
off-diagonal component is diagonal in the occupation basis, in contrast with the Cartan
`sandwich_diag_magComp`.  The squared amplitude is `offdiag_amp_normSq`, `(nᵢ+1) nⱼ`, and
`offdiag_amp_decomp` splits it as `nᵢ nⱼ + nⱼ`: the **cross term** of the two distinct occupations
plus the diagonal occupation.  The `+1` is the normal-ordering constant that survives *off* the
diagonal, precisely because the annihilation and the creation act on different modes; on the
diagonal it is absent (`hopWord_pair_same`).  Summed over the ordered pairs,
`sum_offdiag_amp_sq` gives `∑_{i≠j} nᵢ nⱼ + (d−1) ∑_j nⱼ`: the root share of the weight plus
`d − 1` copies of the occupation per quantum.

**The weight splits accordingly.**  `YangMillsMagneticQuartic.rootCrossWeight` is
`∑_{i≠j} nᵢ nⱼ`; `sum_sq_eq_diag_add_root` is `(∑ i, nᵢ)² = ∑ i, nᵢ² + (that)`, and
`quarticDegreeForm_eq_magnetic_add_root` sums it against `‖c n‖²`:

`quarticDegreeForm c = magneticEnergyForm diagA c + ∑_{n∈supp} rootCrossWeight n · ‖c n‖²`.

So the `:N²:` weight is the normal-ordered magnetic weight plus the root-pair weight, with `d`
components at a time; `rootCrossWeight_two` shows the `d = 2` case is exactly
`quartic_eq_magnetic_add_cross` (`2 n₀ n₁`), so the two-component identity is a special case and
not a separate accident.

**Boundary.**  This is the *one-pair* half of the form expansion.  What `ModeIdentification` still
needs is the amplitude of a *product* of two root pairs — `∑_m ‖[A,A]_m ψ_n‖²` — i.e. the passage
from `c_i† c_j` to the commutator square; that is a genuine two-particle (Mehler) computation and
is not done, here or elsewhere.  Nothing about `ModeIdentification`'s inhabitation status changes:
the abelian sector still cannot supply one, and the root-sector amplitude above is why the
non-abelian sector is where one would have to be built.

Axioms audited on the nine theorems of this subsection: `propext`, `Classical.choice`,
`Quot.sound` only.

#### S2 — the abelian vacuum energy is `1/2` per component: the constant, evaluated

§3d.1 showed the abelian sector fails the identification *because* of a constant, but left the
constant unnamed.  It is `1/2` per field component, and that is now a theorem.

`YangMillsFieldStrength` §5 adds the coefficient model's vacuum, `vacuumCoeff`, and the oscillator
chain on it:

* `vacuum_lower_zero` — `a_j Ω = 0`, the `ℓ²` statement (the lowering amplitude is `√(nⱼ) = √0`).
* `vacuum_raise_normSq` — `‖a_j† Ω‖² = 1`.
* `vacuum_field_raw` — hence `(a_j† + a_j) Ω = |e_j⟩` with squared norm `1`, *before* any field
  normalisation is chosen.
* `fieldOp`, `fieldOp_vacuum` — with the standard oscillator normalisation
  `A_j = (a_j + a_j†)/√2` (the `1/√2` is the only place a convention enters, and `‖A_j Ω‖² = 1/2`
  is then a computation, not a definition: `coreNormSq_smul` and `(1/√2)² = 1/2`), the vacuum
  magnetic energy is `1/2` per component.
* `sum_fieldOp_vacuum` — `∑_j ‖A_j Ω‖² = d/2`: one half for each of the `d` components, with no
  cross terms, since the components are independent at the vacuum.
* `magneticEnergyForm_vacuum` (`YangMillsMagneticQuartic`) — the normal-ordered `:N²:` form on the
  *same* state is `0`, because `B_a(n) = n_a` vanishes at zero occupation.
* `abelian_vacuum_energy` — the two side by side: `‖A_j Ω‖² = 1/2` and
  `magneticEnergyForm diagA Ω = 0`.

So the abelian magnetic energy is `1/2` per component and the normal-ordered model gives zero; the
difference is the constant that `not_modeIdentification_abelian` detects, now with its value.  It
also explains the shape of `s2FormDomination`: the `c₂` shift is the *barrier* price, while this
`1/2` per component is the part of the abelian energy that is state-independent and therefore has
to be subtracted before any `:N²:` comparison can be made.

Axioms audited on the eleven theorems of this subsection: `propext`, `Classical.choice`,
`Quot.sound` only.

#### S2 — the certificate driven through the gap chain

`s2FormDomination` is an ordinary `FormDomination`, so it needs no separate development: the
chapter's chain applies to it, and §3d.2 now records the instantiations.

* `s2FormDomination_c₁`, `s2FormDomination_c₂` — the certificate's data are the derived numbers:
  ratio `c₁/48`, shift `(c₁μ₀ + quarticShift)/48`.  (The `rfl`-proofs are the point: no second
  constant is introduced anywhere in the chain.)
* `s2_certified_separation` — `certified_separation` at the S2 certificate: the ground and excited
  comparison thresholds differ by `c₁/48 · Δ_ref`.
* `s2_separation_pos` — that difference is strictly positive, since `c₁ > 0` and `Δ_ref > 0`.
* `s2_certified_gap` — the separation in the same shape as `quartic_certified_gap`: on the
  vacuum-orthogonal sector `c₁Δ_ref/48 · ‖c‖² ≤ q(c) + (quarticShift/48)‖c‖²`.
* `s2_gap_threshold_pos` — the excited threshold is positive **iff the barrier is smaller**:
  `quarticShift < c₁ Δ_ref`.  This is the honest condition; nothing in the chain turns a lower
  comparison bound into a spectral gap, and the chapter is explicit about that.

So the S2 number is no longer a side result: it is the ratio of a certificate the existing chain
consumes, and the only nontrivial quantitative condition left is `quarticShift < c₁ Δ_ref`.

Axioms audited on the six theorems of this subsection: `propext`, `Classical.choice`,
`Quot.sound` only.

#### S2 — the root-sector structure, with the obstruction isolated

The abelian refutation and the vacuum value `1/2` per component say *where* the obstruction lives;
§3d.3 of `Qym/ChapterYangMillsFieldStrengthSplit` turns that into a structure and an isolation
theorem.

* `rootSector c : Prop := c 0 = 0` — no vacuum component: the sector where the `:N²:` weight pays for
  the norm.
* `RootModeIdentification` — the same data as `ModeIdentification` (`toCore`, the isometry), with
  `mag_eq` required only on the root sector.  `toRootModeIdentification` shows every unrestricted
  identification restricts, so the structure is not a weakening invented for convenience: it is
  exactly `ModeIdentification` minus the vacuum case.
* `vacuumCoeff_not_rootSector` — the witness of `not_modeIdentification_abelian` is the vacuum
  coefficient, which is outside the sector.  So the abelian argument cannot be replayed against the
  restricted structure: its only counterexample is excluded by hypothesis.
* `magneticEnergyForm_ge_normSq` (in `YangMillsMagneticQuartic`) — off the vacuum the `:N²:` weight
  dominates the norm, because a nonzero mode has some occupied coordinate, whose square is `≥ 1`.
  Hence `root_sector_magnetic_pos`: no nonzero root-sector state has vanishing weight, i.e. there is
  no root-sector analogue of the obstruction.
* `magEnergy_ge_of_rootIdentification` — the S2 barrier transfer (`1/24` of degree + barrier − shift)
  only ever applies the form identity to one `c`, so it holds on the root sector with the *weaker*
  structure.  The vacuum case is needed only to state the identification globally, not for the
  analytic chain.

The S2 chain then carries the restricted structure to the usable number:
`ymHamiltonian_quadForm_ge_of_rootIdentification` (shape inequality on the root sector),
`s2_gap_constant_root` (ratio `c₁/48`, shift `(c₁ μ₀ + quarticShift)/48`), and
`s2_excited_threshold_root` (`(c₁ Δ_ref − quarticShift)/48 · ‖x‖²`, from `href_spectral_gap`).
The whole-core `FormDomination` certificate `s2FormDomination` is not restated: its `dom` field
quantifies over every coefficient, including vacuum mixtures, so it legitimately needs the
unrestricted structure.  The root-sector theorems are pointwise and therefore sound.

#### S2 — the ℝ²⁴ → ℝ⁹⁹ embedding and the ε contraction

Two of the pieces the inhabitant needed are built (§3d.0 and the energy contract).

* `colourIndex m = idxA (decodeSpace m) (decodeColor m)` is injective: the 24 gauge coordinates sit
  inside the 99.  `embedIndex e n = e.symm (mapDomain colourIndex n)` reads mode `n` into the
  `ℝ⁹⁹` adapted basis, and `modeVec99_orthonormal` follows from injectivity.
* `embedL2 e c = ∑ n, c n • modeVec99 e n` is an **isometry**: `embedL2_norm_sq` gives
  `‖embedL2 e c‖² = coreNormSq c` from orthonormality alone — no Mehler kernel, no Gaussian
  integral.  `embedL2_mem_polyGaussCore` puts the image on the Gauss–polynomial core, so
  `embedCore` is a concrete `toCore` candidate and `embedCore_norm_sq` is its `norm_sq` field.
* `levi_contract` is the sharp `∑_i ε_{ijk}ε_{ilm} = δ_{jl}δ_{km} − δ_{jm}δ_{kl}`.
  `eps_contract_poly` lifts it: `∑_i (εP)(εQ) = ∑_{jk}(P_{jk}Q_{jk} − P_{jk}Q_{kj})` for arbitrary
  bilinear polynomial forms.  `magEnergy_eq_contract` applies it to
  `magFullBilin = ∂A + f[A,A]`: `Σ_{ia}B_{ia}² = Σ_{a,j,k}(P² − P·Pᵀ)`.  The ε weights vanish and
  the f weights are inside `P`; the transposed term is where the commutator survives.
* `RootFormDomination` / `root_ground_bound` / `root_excited_bound` / `s2RootFormDomination` — the
  certificate with `dom` on the root sector only, built from `s2_gap_constant_root`.

#### S2 — the root gap, the colour factor, and the contraction

* **The gap on its domain.**  `rootSector` is linear (kernel of evaluation at the vacuum), so it is a
  submodule `rootDomain`; `rootDomain_ne_top` keeps the vacuum out.  On it the certificate's excited
  threshold applies everywhere and `root_spectral_gap` gives
  `(c₁ Δ_ref − quarticShift)/48 · ‖c‖² ≤ q(c)` — a genuine positive gap, where `s2_ground_threshold`
  is only a whole-core lower bound spoilt by the vacuum.  No closure argument is required: the
  comparison is pointwise on the domain.
* **Structure constants as hypotheses.**  `IsAntisymmetric` and `SatisfiesJacobi` are *added*, since
  the polynomial model carries `fabc` as a free tensor.  Derived: `fabc_self_eq_zero`,
  `colourTensor_cyclic` (Jacobi = cyclic vanishing of `K_{abcd}`), and
  `colour_contraction_double`: `Σ(P² − P·Pᵀ) = 2Σ P²` for antisymmetric `P` — the factor `2` of the
  quartic colour energy.  The numerical Casimir is *not* derived; it needs the `su(N)` constants.
* **The contraction.**  `pderiv_X_mul`: `∂ᵢ(Xᵢ p) = p + Xᵢ ∂ᵢ p`, i.e. `[∂ᵢ, Xᵢ] = 1`
  (`normalOrder_contraction` at operator level).  With `coeff_zero_magPoly` this yields
  `magPoly_mul_monomial_ne`: `B_{ia}` has zero diagonal at every monomial.  So `:N²:` is the
  contracted `Σ B†B − (contraction)`, not the diagonal of `magOps`.

* **The root domain is the excited span, and the gap is closed.**  `rootDomain` is the kernel of
  evaluation at the vacuum, and in the coefficient model that is exactly the vacuum-orthogonal core:
  `norm_sq_apply_zero_le_coreNormSq` bounds the vacuum coefficient by the core norm, and
  `rootDomain_eq_span_excited` shows a core vector has no vacuum component iff it is a finite
  combination of the *excited* occupation basis vectors.  So the density here is **algebraic** — the
  excited span *is* the orthogonal core — not analytic.  The only topology the coefficient model
  supports is `coreNormSq`: `rootDomain_closed_of_tendsto` (a norm limit of root-domain vectors keeps
  the vanishing vacuum coefficient, because `‖c 0‖² ≤ coreNormSq c`) and `closure_rootDomain_iff`
  (the closure is the domain), hence `root_spectral_gap_on_closure`: the S2 gap holds for every point
  of the closure.  No limiting argument on the quartic form is used or claimed —
  `quadForm (ymHamiltonian …)` is not known to be continuous in `coreNormSq`, which is exactly why the
  closure-is-the-domain identification, not a continuity argument, is the honest route here.

* **The completion: density is analytic there, and only the reference gap extends.**  The algebraic
  statement above is not the analytic one, and this bullet is the difference.  `coreLp d` is
  `lp (Fin d → ℕ → ℂ) 2`, `coreToLp` embeds the finitely supported core in it, and
  `norm_coreToLp_sq : ‖coreToLp c‖² = coreNormSq c` says the embedding is isometric — so the
  `coreNormSq` limits of the previous bullet *are* ℓ² limits, and the two closures meet.  `vacuumOrthogonal`
  (`f 0 = 0`) is closed (`isClosed_vacuumOrthogonal`, evaluation at the vacuum is `1`-Lipschitz), and
  finite-support **root-domain** vectors are dense in it (`mem_closure_rootDomain_image`, off
  `lp.hasSum_single`), so `closure_rootDomain_image_eq : closure (coreToLp '' rootDomain) =
  vacuumOrthogonal`.  That density uses completeness, which is exactly what the coefficient model lacks.
  The gap: `refEnergy` is unbounded, so the reference form lives on its own domain, `refFormLp ω f =
  ∑' n, refEnergy ω n ‖f n‖²`, and `ref_spectral_gap_closure` carries `href_spectral_gap` there (a
  `tsum` comparison, summability as hypothesis).  **B:** the quartic form `quadForm (ymHamiltonian …)`
  still has no ℓ² *domain* — it is degree four and unbounded, and no closure of the form is
  constructed.  What is closed is the **bound**, which is the half a Friedrichs-type argument needs:
  `gap_closed_in_coreLp` says `K‖·‖² ≤ q` survives an ℓ² limit whenever the sequence converges in
  `coreLp` and the form values converge to `L` — only convergence *along the sequence* is used, never
  continuity of `q`.  Two corollaries: `root_spectral_gap_closed` (the S2 gap at the limit) and
  `root_ground_bound_closed` (the ground threshold of any `RootFormDomination`).  This is lower
  semicontinuity of the bound, not a self-adjoint extension.

**The `su(2)` instantiation, and the colour factor computed.**  The free tensor is now instantiated:
`su2Struct` is `f_{abc} = ε_{abc}` on the first three colour indices (the `su2Slot`s) and `0` off
them — `su(2) × U(1)⁵` in place of the free `fabc`.  It satisfies both hypotheses
(`su2Struct_antisym`, `su2Struct_jacobi`), so §3b.2 applies with nothing left open, and the colour
quantities become explicit: `K_{abcd} = δ_ac δ_bd − δ_ad δ_bc` (`colourTensor_su2`), the adjoint
Casimir `Σ_{ab} f_{abe}f_{abd} = 2δ_{ed}`, i.e. `C_A = 2` (`su2_casimir_adjoint`,
`su2_casimir_adjoint_value`), and `Σ_{abc} f_{abc}² = C_A·dim(adj) = 6` (`su2_colourWeight_sum`).
The fundamental Casimir is derived too, now that the chapter carries the representation it needs:
§3b.2c defines `pauli` (`σ^a`) and `fundRep` (`T^a = σ^a/2` on `ℂ²`), shows it closes on the same
tensor (`fundRep_commutator_su2Struct`, against `su2Struct`), and computes
`Σ_a T^a T^a = (3/4)·1` (`su2_casimir_fundamental`) plus `tr(T^a T^b) = δ^{ab}/2`
(`fundRep_trace_mul`).  So `C_A = 2` and `C_F = 3/4` are both computed from the instantiating `ε`,
each in its own representation.  And the mode factor is now carried: `fundMode d` is
`lp (fun _ => Fin 2 → ℂ) 2` — the occupation core with a colour fibre — `colourModeVec c v` is a core
vector with a colour vector attached, and `colourEnergy` applies the Casimir on the fibre.  Then
`colourEnergy_colourModeVec` is the statement that had been missing: on `c ⊗ v` the Casimir
multiplies `v` by `C_F = 3/4` and leaves the Fock coefficients `c n` untouched, via
`casimir_mulVec` (`(Σ_a T^a T^a).mulVec v = (3/4) • v`).  The colour energy is also an operator now:
`colourEnergy_eq_smul` gives `colourEnergy f = fun n => (3/4) • f n` for *every* `f` in
`fundMode d`, not only on mode vectors, so `colourEnergyOp` is a continuous linear map on the
completion; its norm is exactly `3/4` (`norm_colourEnergyOp_eq`), the upper bound attained on a
single nonzero mode vector.  The factors are also folded into the *field* form now: the core carries
a colour fibre (`colourSpace N`, `colouredCore N D`), `colouredHamiltonian` is `H ⊗ 1 + 1 ⊗ C`
acting componentwise, and on the elementary tensor `colourFibre x v` the form is
`‖v‖² (quadForm H x + C ‖x‖²)` (`colouredHamiltonian_smul_one_quadForm`); with the two Casimirs this
reads `quadForm (ymHamiltonian …) x + (3/4)‖x‖²` on `ℂ²`
(`colouredHamiltonian_fundamental_quadForm`) and `+ 2‖x‖²` on `ℂ³`
(`colouredHamiltonian_adjoint_quadForm`).  Nor is that an elementary-tensor-only statement: the
colour-diagonal Hamiltonian is diagonal in the components, so the form splits componentwise on the
whole coloured core (`colouredHamiltonian_smul_one_quadForm_core`, and
`colouredHamiltonian_fundamental_quadForm_core`/`..._adjoint_quadForm_core`), every core element is a
finite sum of elementary tensors (`colourFibre_repr`, `colourSum`, with components
`∑ k, v k i • x k` by `colourSum_ofLp`), and the form of such a sum is
`colouredHamiltonian_smul_one_quadForm_sum` — the cross terms live in the mixed components, so it is
not a sum of per-tensor values.  The coloured *actions* are bounded operators too: `‖T^a v‖ = ‖v‖/2`
pointwise (`norm_fundRep_mulVec`), so `colourAct` extends to `colourActCLM` with constant `1/2`
(`colourActCLM_norm_le`) and `colourEnergy` to `colourEnergyCLM = (3/4) • 1`; composing the operators
composes the matrices (`colourActOp_comp_apply`), so `[A^a, A^b] = i ε^{abc} A^c`
(`colourActCLM_commutator`) and `Σ_a (A^a)² = colourEnergyCLM` (`sum_colourActCLM_comp`) hold on
`fundMode d` with no domain hypothesis — the colour factor is a representation of `su(2)`, not just a
scalar.  Closedness of the colour operators is not claimed.

The gluon factor is carried on the same footing: `adjRep` is
the adjoint representation on `ℂ³` (`(T^a)_{bc} = −i ε^{abc}`), it closes on the same algebra
(`adjRep_commutator`: `[T^a, T^b] = i ε^{abc} T^c`) and its Casimir is a matrix identity,
`Σ_a (T^a)² = 2 · 1` (`adjRep_casimir`), i.e. `C_A = 2`; so `adjModeVec c v` carries `2 v`
(`adjColourEnergy_adjModeVec`) and the two factors stand in the ratio `C_A/C_F = 8/3`
(`casimir_ratio`).  **B:** the fold into `quadForm (ymHamiltonian …)` is proved on the whole coloured
core — for a diagonal colour energy `µ • 1` (`colouredHamiltonian_smul_one_quadForm_core`, which
gives `µ.re ∑ᵢ‖uᵢ‖²`) and for a **general** colour matrix, where the colour part is the
double sum `Σ_i Σ_j C_ij ⟨u_i, u_j⟩` (`colouredHamiltonian_inner_core`), whose real part is
the form's colour term (`colouredHamiltonian_quadForm_core`); with `C = [[0, 1], [1, 0]]` that is
`quadForm H u₀ + quadForm H u₁ + 2 Re ⟨u₀, u₁⟩` (`colouredHamiltonian_swap_quadForm`), a
cross term no `µ • 1` can produce.  For a **Hermitian** `C` the colour part is real and
symmetric: the double sum equals its own star (`colourTerm_star_eq`), the `(j, i)` and `(i, j)`
off-diagonal contributions agree (`colourPair_re_symm`), the diagonal coefficient is real
(`colourDiag_re`), and the form splits as `Σ_i (quadForm H u_i + (C_ii).re ‖u_i‖²)` plus the
off-diagonal real parts (`colouredHamiltonian_quadForm_re_split`), with the off-diagonal sum equal
to twice its `i < j` part (`colourPairSum_eq_two_mul_upper`).  That is a statement about the
form; the *operator* is symmetric too, on the whole coloured core
(`colouredHamiltonian_symmetricOn`), but symmetry on a core is not essential self-adjointness.
The route to the latter is the direct-sum instrument `dsOp_essentiallySelfAdjointOn` fed by
`ym_h_esa` — not the nested-Fock lift `ym_dGamma_esa`, which is a different operator, and not a
Faris–Lavine hypothesis, since the colour mixing is bounded.  That is now proved, not just
routed: `colouredHamiltonian_esa` in `Qym/ChapterYangMillsNonAbelianEsa.lean` (single-component
deficiency argument plus `deficiencyTrivialAt_of_symmetric_perturbation`; the `PiLp`/`lp`
isometry is not needed after all).
Nothing is claimed for the norm of the coloured operator,
and the occupation completion carrying `colourEnergyOp` is still a separate model from the field
fibre.  **Singlet:** the `ℂ² ⊗ ℂ³` fibre is built — `colourVec 6` with the row-major colour
index (`pairSlotFst`, `pairSlotSnd`) carries the total action `pairRep a = T^a ⊗ 1 + 1 ⊗ T^a`,
and `colourSinglet` is the set of vectors it annihilates — and its singlet space is **trivial**
(`colourSinglet_eq_bot`): `2 ⊗ 3 = 4 ⊕ 2` has no trivial summand, six diagonal entries of the three
actions pinning every coordinate to zero, so a fundamental mode and an adjoint mode over one field
core are never colour-neutral together (`colourSinglet_fibre_trivial`).  The pairs that do carry a
singlet are the two squares, and both are built: the meson `ℂ² ⊗ ℂ²` (`mesonRep` on
`colourVec 4`, singlet space `mesonSinglet`) with `ε` as the singlet (`mesonCoeff_mem`) and the
glueball `ℂ³ ⊗ ℂ³` (`glueballRep` on `colourVec 9`, `glueballSinglet`) with the trace `δ`
(`glueballCoeff_mem`).  Both spaces are exactly one line (`mesonSinglet_eq_span`,
`glueballSinglet_eq_span`), the singlet vectors are nonzero, and `2 ⊗ 2 = 3 ⊕ 1` versus
`3 ⊗ 3 = 5 ⊕ 3 ⊕ 1` is the content: a colour-neutral state is a property of the pair of irreps.
For the meson square the remainder of that content is now proved: the slot swap (`mesonFlipIdx`)
gives disjoint symmetric and antisymmetric parts that span the fibre (`meson_disjoint`,
`meson_sup`, `meson_isCompl`), the antisymmetric part is exactly `span{ε}`
(`mesonAlt_eq_span`, `mesonAlt_finrank`) and the symmetric part has dimension `3`
(`mesonSymm_finrank`) — the decomposition `1 ⊕ 3` — and both parts are closed under every total
action (`mesonAct_mem_symm`, `mesonAct_mem_alt`), the action being swap-symmetric
(`mesonRep_flip_row`).  The glueball square is split the same way: the slot swap gives `Λ² ⊕ Sym²`
(`glueball_isCompl`, dimensions `3` and `6` via `glueballAlt_finrank`, `glueballSymm_finrank`),
and inside the symmetric part the trace line has a traceless complement
(`glueballTrace_sup`, `glueballTrace_disjoint`), so `ℂ³ ⊗ ℂ³ = Λ² ⊕ (trace line) ⊕ Sym²₀`
with dimensions `3`, `1`, `5`, every summand invariant — `glueballAct_mem_alt` and
`glueballAct_mem_symm` for `Λ²` and `Sym²`, and `glueballAct_mem_traceless` for the traceless part,
which follows not from the dimension `5` but from `glueballTrace_act_eq_zero`: the trace functional
annihilates the image of *every* total action (`glueballTrace_coeff`), so a symmetric traceless
vector stays so.  The trace vector `δ` is annihilated outright (`glueballAct_singletVec`).  A
second, independent witness to the split is the quadratic Casimir `Σ_a (A^a)²`, computed entrywise
(`glueballCasimirMat_apply`, `mesonCasimirMat_apply`: `4·1 + 2·(slot transpose) − 2·(trace)·1` on
`ℂ³ ⊗ ℂ³` and `1 + (slot transpose)` on `ℂ² ⊗ ℂ²`): it is `2` on `Λ²` and on the meson triplet
(`glueballCasimir_alt`, `mesonCasimir_symm`), `0` on the trace line and on the meson singlet
(`glueballCasimir_singletVec`, `mesonCasimir_alt`) and `6` on `Sym²₀`
(`glueballCasimir_traceless`), with `glueballCasimir_eigenspaces` showing the three summands span
the square — the `3`, `1`, `5` recovered as eigenvalues rather than counted.  The Casimir is natural
and not merely diagonal in some basis: it commutes with every total action (`glueballCasimir_act`,
from the closed form `glueballCasimir_eq` together with `glueballAct_flip`,
`glueballTrace_act_eq_zero` and `glueballAct_singletVec`; `mesonCasimir_act` for the meson square),
it is self-adjoint on each summand (`glueballCasimir_symmetric_alt`, `_traceless`, `_traceLine` and
`mesonCasimir_symmetric_symm`, `_alt`, through `inner_smul_real_scalar` and the reality of the
eigenvalue `2`, `0`, `6`), and `glueball_decompose` splits any vector of the square as
`u + c·δ + z` along the three eigenspaces, `glueball_decompose_casimir` reading the Casimir off as
`2•u + 6•z` — that split being not a choice but a function of the vector
(`glueball_decompose_unique`: the trace functional kills `Λ²` and `Sym²₀` and reads `3` on `δ`, so
`c = trace v / 3`, and two decompositions differ by a vector both antisymmetric and symmetric, hence
zero by `glueballAlt_inf_symm`).  The `5` is irreducible, not merely invariant:
`glueballTraceless_irreducible` shows a subspace of `Sym²₀` preserved by all three total actions is
`0` or the whole summand, by the `su(2)` weight argument — weights `2, 1, 0, -1, -2`
(`glueballWeightVec_eigen`), Lagrange projectors reading off one weight coordinate
(`glueballLagrange`, `glueballWeightProjection`), the basis `glueballWeightBasis`, and the pure
ladders `A¹ ∓ i A⁰` (`glueballLadderUp`, `glueballLadderDown`) that carry a weight vector to a
nonzero multiple of its neighbour.  The antisymmetric `3` is irreducible by the same argument one
dimension lower: `glueballAlt_irreducible`, with weights `1, 0, -1`
(`glueballAltWeightVec_eigen`), the Lagrange projector `glueballAltWeightProjection`, the basis
`glueballAltWeightBasis`, and the same ladders — the `0`-weight vector goes to each end with
coefficient `1` (`glueballLadderDown_alt_zero`, `glueballLadderUp_alt_zero`) and each end comes back
to twice it (`glueballLadderUp_alt_one`, `glueballLadderDown_alt_two`), so every invariant subspace
containing one weight vector contains all three.  The meson square `ℂ² ⊗ ℂ² = 3 ⊕ 1` carries the
same packets: `mesonSymm_irreducible` (the same three weights and projectors, with the meson ladders
`mesonLadderRaise`, `mesonLadderLower` whose steps have coefficients `i`, `2i`, `-i`), the singlet
`mesonAlt_irreducible` by dimension, and the existence and uniqueness of the split `v = s + a`
(`meson_decompose`, `meson_decompose_unique`).  The identification of the two `3`s is
stronger than a dimension count: the
`ε`-contraction `glueballAltEquiv` is a linear isomorphism of `Λ²` onto the adjoint `ℂ³` and
`glueballAltMap_intertwines` shows it carries the total action to `adjRep`, as
`mesonSymmMap_intertwines` does for the Pauli-coordinate map of the meson symmetric part — so
`mesonSymm_glueball_iso` states that the two `3`s are one `su(2)`-module, and `mesonAltEquiv`
makes that an isomorphism of representations: a linear equivalence `mesonSymm ≃ₗ glueballAlt` that
commutes with all three total actions (`mesonAltEquiv_intertwines`) and carries the weights
`1, 0, -1` to weight vectors of the same weights (`mesonAltEquiv_weightVec`).  No Clebsch–Gordan
expansion is used anywhere: the summands come from the slot swap and the trace functional.  **Representation:** the total
action `pairRep` obeys `[A^a, A^b] = i ε^{abc}A^c` (`pairRep_commutator`).  The proof runs on the
product basis `pairRepProd` (`T^a ⊗ 1 + 1 ⊗ T^a` as a Kronecker sum), where `pairRepProd_mul`
expands a product into four terms and the two mixed terms `T^a ⊗ T^b`, `T^b ⊗ T^a` are equal in
the two orders, so they cancel and only the two factor commutators survive
(`pairRepProd_commutator`); `pairEquiv` is the row-major relabelling that carries the identity
to `colourVec 6` (`pairRep_eq_reindex`).  No `6 × 6` entry check is used.

**Why `mag_eq_root` is not derivable (§3b.1).**  The derivative coordinates `∂_j A_{k,a}` are
*independent* coordinates, so `magPoly` is a multiplication operator made of coordinate functions.
`mulOp_X_monomial` (`X i * monomial m z = monomial (m + e_i) z`) and `mulOp_X_monomial_ne` (the
raised exponent differs, so no monomial is an eigenvector) show that `magOps` raises the occupation
of every mode: it is **not** diagonal in the occupation basis.  The `:N²:` identity
`Σ_m ‖B_m ψ_n‖² = (Σ_a n_a²)‖ψ_n‖²` therefore needs the normal-ordered Wick contraction of these
multiplication operators, not their diagonal part — and it already fails in the abelian sector
(§3d.1).  So `RootModeIdentification` stays a hypothesis, with the obstruction now a proved
computation.

**Boundary.**  `RootModeIdentification` still has no inhabitant.  The `f` side of the contraction is
not a Casimir identity — this model hypothesises no antisymmetry or Jacobi identity for `f_{abc}`,
so the contraction stops at the transposed term.

Axioms audited on the theorems of this subsection (including the three S2-carry theorems):
`propext`, `Classical.choice`, `Quot.sound` only.

#### S2 — the mode expectation of `:B²:`, computed for the linear half

`magPoly_mul_monomial_ne` says `B_{ia}` has no eigenmode, so the mode-by-mode expectation has to be
computed for the *normal-ordered* square, and only where the Wick contraction closes.  The linear
half is the case where it does, and it is now exact.

* **The mode expectation.**  In the monomial-orthonormal representation the mode state is the monomial
  `modeState m = monomial m 1`, a unit vector for the coefficient inner product, so the expectation
  of an endomorphism `T` in it is the single coefficient `modeExp m T = (T ψ_m)_m` — no analytic
  inner product and no `ModeIdentification` is needed to *state* it.
* **The contraction.**  `pderiv_X_eq_ite` is `∂_i X_j = δ_{ij}`; `coeff_X_mul_pderiv_monomial` and
  `coeff_X_mul_pderiv_modeState` are annihilation-after-creation (`n`, no `+1`);
  `coeff_pderiv_X_mul` is the ordered product, `⟨ψ_m, ∂_l X_{l'} ψ_m⟩ = δ_{ll'}(1 + m_l)`.  The `1`
  is `[∂, X] = 1` and the `m_l` is the occupation: this single lemma is the whole computation.
* **Linear fields.**  `linField c l = ∑_t c_t X_{l_t}` with real `c_t` and adjoint
  `linFieldAdj c l = ∑_t c_t ∂_{l_t}`.  For injective `l`, the cross terms `l_t ≠ l_{t'}` are
  off-diagonal and `modeExp_linField_adj_comp` gives `∑_t c_t²(1 + m_{l_t})`, whence
  `modeExp_linField_normalOrdered`: subtracting `∑_t c_t²` leaves `∑_t c_t² m_{l_t}`.  **Normal
  ordering is exactly "replace `1 + n` by `n`"**, component by component — the abstract statement
  `magPoly_mul_monomial_ne` only gestures at.
* **The derivative half of `B`.**  `magDeriv = ε_{ijk} ∂_j A_{k,a}` *is* a linear field in `(j,k)`
  (`magDeriv_eq_linField`, injectivity by `idxD_pair_injective`), so
  `modeExp_magDeriv_sq` reads `⟨ψ_m, (B^∂_{ia})† B^∂_{ia} ψ_m⟩ = 2 + ∑_{jk} ε_{ijk}² m_{∂_jA_{k,a}}`:
  the contraction of one magnetic component is `2` (`levi_sq_sum_magnetic`), the two transverse
  polarisations.  Summed: `6` per colour index (`levi_sq_sum_total`) and `48 = 24 · 2` over the
  `24` field components (`levi_sq_sum_all_complex`) — precisely the constant normal ordering
  removes (`modeExp_magSum_normalOrdered`, `modeExp_magAll_normalOrdered`).
* **Boundary, stated as a boundary.**  The derivative half is linear, so its square is quadratic and
  two-field Wick closes.  The commutator half `f_{abc}A_bA_c` is quadratic, so its square is
  quartic, and its normal-ordered expectation is a *four-field* contraction — not the two-field one
  proved here, and not implied by it.  `RootModeIdentification` is untouched by this subsection: it
  needs the quartic contraction.

Axioms audited on all twenty new declarations: `propext`, `Classical.choice`, `Quot.sound` only.

#### S2 — the cross weight is dominated by the count factor `d − 1`

The split `(∑ i, nᵢ)² = ∑ i, nᵢ² + rootCrossWeight n` becomes useful when one weight can pay for
the other.  `YangMillsMagneticQuartic` now has the sharp bound:

* `rootCrossWeight_le_sq_sum` — `rootCrossWeight n ≤ (d − 1) · ∑ a, n_a²`.  The `d − 1` is *not* a
  guess: Cauchy–Schwarz gives `(∑ nᵢ)² ≤ d ∑ nᵢ²`, and the diagonal part of that same bound is
  already `∑ nᵢ²`, so the cross weight inherits exactly `d − 1` copies.  Equivalently it is the
  number of *other* components each pair can hop into, which is what
  `sum_offdiag_amp_sq`'s `nᵢ nⱼ + nⱼ` counts.
* `rootCrossForm_le_magnetic` — summed against `‖c n‖²`:
  `∑_n rootCrossWeight n ‖c n‖² ≤ (d − 1) · magneticEnergyForm diagA c`.
* `magneticEnergyForm_le_quartic`, `magnetic_quartic_count_sandwich` — the two directions together:

  `q_mag ≤ (∑ n)² ≤ d · q_mag`,

  so the magnetic and quartic weights are the same form up to the explicit count factor, and the
  cross weight sits between them.
* `not_sq_sum_le_rootCross` — the converse is **false**: on `d = 2` with one occupied component,
  `∑ a, n_a² = 1` while the cross weight is `0`.  So the count factor cannot be dropped or inverted;
  the diagonal part of the weight is not payable by the cross part.

This is the quantitative form of the earlier observation that dropping the cross term is what makes
the `:N²:` model coercive: on the canonical background the cross weight is a bounded fraction of
the magnetic weight, with the bound `d − 1` improving to `0` exactly when only one component is
occupied.

Axioms audited on the four theorems of this subsection: `propext`, `Classical.choice`,
`Quot.sound` only.

#### S2 — the two-pair amplitude on a single mode

The one-pair amplitude left the *product* of two root pairs as the outstanding piece of the mode
expansion.  `YangMillsFieldStrength` §6 computes it.

* `hopWord_two_pairs` — for four distinct indices, `c_i† c_j c_k† c_l` acts on `|n⟩` by two hops
  with amplitude

  `√((nᵢ+1)nⱼ) · √((n_k+1)n_l)`,

  the **product** of the two one-pair amplitudes (the second evaluated at the mode reached by the
  first).  Distinctness is the only hypothesis: it is what makes the intermediate occupations
  independent of the hops.
* `two_pairs_normSq` — the squared amplitude: `(nᵢ+1)nⱼ · (n_k+1)n_l · ‖z‖²`.  So the quartic weight
  of two distinct pairs **factorises** into the root weights of §4.
* `hopWord_two_pairs_same` — the same pair twice is *not* the square: the second hop sees the
  shifted mode, giving `√((nᵢ+2)(nⱼ−1))·√((nᵢ+1)nⱼ)`, and `two_pairs_same_normSq` squares it.  The
  `−1` is the quantum the first pair removed from mode `j` — this is where the two-particle
  structure actually enters, and where a commutation argument would go wrong.
* `hopWord_two_pairs_diag` — the diagonal pair twice acts by `nⱼ · nⱼ = nⱼ²`, which is exactly one
  summand of the per-mode magnetic weight `∑ a, n_a²` in `magneticEnergyForm_diag`.

So the diagonal part of the mode expansion reproduces the `:N²:` weight *as an operator statement*
(not merely as a formula for a form), and the off-diagonal part contributes the cross weight
`∑_{i≠j} nᵢ nⱼ` of `quarticDegreeForm_eq_magnetic_add_root`.  **Boundary.**  What remains for
`ModeIdentification` is the assembly: summing over the `24` components with the `ε`/`f` weights and
matching to `magneticEnergyForm diagA` through the isometry `coeffToCore`.  The amplitudes are now
proved; the colour contraction over the core is not.

Axioms audited on the six theorems of this subsection: `propext`, `Classical.choice`,
`Quot.sound` only.

### Status after the `99`-coordinate product form and the `Lp`-level identity (2026-11-09)

This section supersedes the previous section on three points: the coordinate-count factor `−99/2`
**is** now proved (so the product form is no longer `C`), acceptance item 2 — the `Lp`-level
statement — now has its bundled `LinearIsometryEquiv`, not merely the integral identity, and
acceptance item 1 is most of the way in: the Dirichlet form **and** its operator identity are now in
the corpus, with only closability proper and core density open.

#### S0 — the product form, with `−99/2`

`BookProof/Qym/ChapterYangMillsMehlerProduct.lean` (namespace
`BookProof.YangMillsMehlerProduct`) builds the `d`-coordinate statement without the Laplacian
Leibniz rule — and therefore without needing `Δγ^{1/2} = (|x|²/4 + d/2)γ^{1/2}` as an input.  It
conjugates a *coordinate derivative* twice, exactly as the one-coordinate chapter does:

* `gaussRootVec` / `invGaussVec` are `exp(−|x|²/4)` and `exp(|x|²/4)` on `Fin d → ℝ`;
  `sum_sq_update` is `Σⱼ (update y i t)ⱼ² = Σⱼ yⱼ² − yᵢ² + t²`, and `gaussRootVec_update` /
  `invGaussVec_update` are the resulting factorization of the weight along a coordinate line into a
  one-dimensional Gaussian root times a constant.
* `pd` / `pd2` are the partial derivatives along the line `xᵢ ↦ t`, so they are ordinary
  one-variable `deriv`s; `pd_update` and `pd_pd` record that moving the base point does not change
  the line and that `pd2` is `pd` of `pd`.
* `conj_partial` is `U ∂ᵢ U⁻¹ = ∂ᵢ + xᵢ/2` in `d` coordinates; `pd2_invGaussVec_mul` is
  `U ∂ᵢ² U⁻¹`; `conj_dirichletVec_coord` is `U (−∂ᵢ² + xᵢ∂ᵢ) U⁻¹ = −∂ᵢ² + xᵢ²/4 − ½`.
* `conj_dirichletVec` sums these: `U (Σᵢ Dᵢ) U⁻¹ = −Δ + |x|²/4 − d/2` with
  `laplaceVec F = Σᵢ ∂ᵢ²F`, and `conj_dirichletVec99` is the `d = 99` instance with its `−99/2`.
  `sum_drift` is the step where the per-coordinate `−½` becomes `−d/2`; the coordinate count enters
  nowhere else.

Hypotheses: one-variable differentiability of `F` along every coordinate line (`h1`) and of `pd F i`
along the same lines (`h2`).  All proofs are `sorry`-free with axioms `propext`,
`Classical.choice`, `Quot.sound`.  The module proves the identity on functions; it is still not a
statement about `L²` domains, form cores or self-adjoint extensions, so acceptance items 1 and 4 of
the list above are untouched, item 3 is discharged, and item 2 is addressed at the level now
noted.

#### S0 — the `Lp` level, now including the bundled equivalence

`BookProof/Qym/ChapterYangMillsMehlerLp.lean` lifts the squared integral identity to `Lp` and
bundles it:

* `gaussMeasure` is `volume.withDensity (ofReal ∘ γ^{1/2}²)`, i.e. `γ dx`;
  `enorm_sq_eq_ofReal_sq` converts `‖y‖ₑ ^ 2` into `ofReal (y²)`.
* `eLpNorm_gaussRoot_mul`: `‖γ^{1/2}f‖_{L²(dx)} = ‖f‖_{L²(γ dx)}`, with no integrability
  hypothesis (both sides are `∞` together); `eLpNorm_gaussRoot_mul_ae` is the a.e.-measurable form.
* `memLp_gaussRoot_mul`: `γ^{1/2}f ∈ L²(dx)` **iff** `f ∈ L²(γ dx)`; `memLp_gaussRoot_mul_lp` and
  `memLp_invGauss_mul_lp` are the two membership maps on `Lp` elements.
* `eLpNorm_invGauss_mul` is the reverse weight identity
  `‖γ^{-1/2}g‖_{L²(γ dx)} = ‖g‖_{L²(dx)}` (the pointwise step is `γ^{1/2}²·(γ^{-1/2}g)² = g²`,
  read through `withDensity`).
* `norm_toLp_mehler` is the norm equality on `Lp` elements, and **`mehlerLpEquiv` is the bundled
  `LinearIsometryEquiv (Lp ℝ 2 gaussMeasure) (Lp ℝ 2 volume)`** — forward map multiplication by
  `γ^{1/2}`, inverse by `γ^{-1/2}`.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Acceptance item 2 is discharged at the `Lp` level.  What remains true is that mathlib has no
*generic* density-change isometry: its `Lp` isometry API is the `compMeasurePreserving` family, which
needs a measure-preserving map `α → β` (`ν = μ.map f`), and a density is not an image measure.
So the equivalence here is bespoke, with every field paid for: `Lp.ext` plus pointwise identities
for `map_add'` and `map_smul'` (this mathlib has no `MemLp.toLp_smul`), `gaussRoot * invGauss = 1`
and `invGauss * gaussRoot = 1` on the nose for the inverse laws, and `Lp.norm_def` plus the
`eLpNorm` identity for `norm_map'`.  It says nothing about domains, forms or spectra — items 1 and 4
of the acceptance list are still open.

#### S0 — the Dirichlet form, started (acceptance item 1)

`BookProof/Qym/ChapterYangMillsGaussForm.lean` (namespace `BookProof.YangMillsGaussForm`) begins
item 1 of the acceptance list at the form level, deliberately below any domain choice:

* `gaussWeight` is the density `γ^{1/2}² = exp(−x²/2)` of `γ dx`, with `gaussWeight_pos`, and
  `hasDerivAt_gaussWeight` is `(γ^{1/2}²)' = −x γ^{1/2}²`.  That identity is the reason the drift
  `x·∇` sits in `−Δ + x·∇` at all: the `x` is the weight's, and the sequence is
  `γ^{1/2}² f' g' = −(γ^{1/2}² f')' g + γ^{1/2}² f'' g`, so the operator that the form represents is
  `gaussDirichlet f = −f'' + x f'` (`ChapterYangMillsMehlerBridge`), while the form is the
  *positively* signed `∫ γ^{1/2}² f' g'`.
* `gaussForm f g = ∫ x, γ^{1/2}(x)² · f'(x) · g'(x) dx` is the one-coordinate form;
  `gaussForm_comm` is symmetry and `gaussForm_self_nonneg` the nonnegative diagonal.  Both hold for
  *every* pair of functions, because the Bochner integral is total: symmetry is a pointwise `ring`
  identity under `∫`, and the diagonal integrand is the density times a square.  So these are
  statements about the form, not about a form domain — an integrability hypothesis would be needed
  only to say the value is not the `0`-by-convention integral.
* `MemGaussForm` names that integrability domain (`γ^{1/2}² f'² ∈ L¹`), and `gaussForm_self_of_mem`
  records the finiteness obligation on it.
* **`gaussForm_eq_integral_gaussDirichlet` is the operator identity**: for `f` of class `C²` with
  compact support and `g` of class `C¹`,
  `gaussForm f g = ∫ x, γ^{1/2}(x)² · (−f''(x) + x f'(x)) · g(x) dx`, with `gaussDirichlet` the
  operator of the bridge chapter.  So the form *is* the form of `−Δ + x·∇` on the compactly
  supported core, not merely a quadratic functional; the proof is one
  `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (integrability of the three products comes
  from compact support of `f`, so no growth condition on `g`), plus `deriv_mul` and
  `deriv_gaussWeight`.
  The regularity is `C²`/`C¹` rather than `C^∞` because the corpus's `ContDiff ℝ ⊤` is mathlib's
  *analytic* order `ω`: an analytic function on `ℝ` with compact support is identically zero, so a
  `ContDiff ℝ ⊤` hypothesis with `HasCompactSupport` would make the identity vacuous.  (The same
  observation applies to `Toolbox/ChapterDegEnergyEstimate.integral_dcoord_mul` and
  `Toolbox/ChapterHermiteGraphApprox.integral_conj_dd_mul`, which do use `ContDiff ℝ ⊤` with a
  compact-support hypothesis; they are not touched here, and it is recorded as an open audit item.)
* **`integral_gaussDirichlet_mul_comm` is the symmetry of the operator** in `L²(γ dx)` on that
  core: `⟨−Δf + x·∇f, g⟩_{L²(γ)} = ⟨f, −Δg + x·∇g⟩_{L²(γ)}`.  It is form symmetry read through the
  operator identity in both orders, and it is the hypothesis a closability argument consumes —
  symmetry of the operator, not only of the form.
* **The operator lives on `L²(γ dx)` classes, not just on functions.**  A closure argument needs
  three things from the core, and all three are now proved:
  `isOpenPosMeasure_gaussMeasure` (the density is strictly positive, so `gaussMeasure` is positive
  on nonempty opens — `AbsolutelyContinuous.isOpenPosMeasure` applied to
  `absolutelyContinuous_volume_gaussMeasure`); `eq_of_ae_eq_gaussMeasure` (a continuous function
  that is zero `γ`-a.e. *is* zero, i.e. `Measure.eq_of_ae_eq` plus that open-positivity, so "zero
  a.e." becomes "zero on a dense set"); and `gaussDirichlet_eq_zero_of_ae_eq_zero`, which is the
  well-definedness statement `T` needs — the operator kills a.e.-zero functions, so its value does
  not depend on the representative chosen.  On the image side, `hasCompactSupport_gaussDirichlet`
  (both summands are supported in `supp f' ∪ supp f''`) and `memLp_gaussDirichlet` put the core
  inside `L²(γ dx)`: multiplying by `γ^{1/2}` swaps the weighted norm for the Lebesgue norm
  (`memLp_gaussRoot_mul`), and `γ^{1/2}·gaussDirichlet f` is continuous with compact support, hence
  square-integrable against `volume`.
* **`gaussOp` is `T` as a `LinearPMap` on `L²(γ dx)`.**  `gaussCore` is the core as a submodule of
  `L²(γ dx)` (a class is in it when it has a `C²`-compactly-supported representative) and
  `gaussCoreRep` chooses a representative; the value on a class is
  `gaussOpFun f = toLp (T (gaussCoreRep f))`.  The choice is invisible:
  `gaussOpFun_eq_toLp` computes `toLp (T F)` for *any* admissible representative `F`, because
  `gaussDirichlet_congr_ae` upgrades a.e. equality of continuous representatives to equality of
  images.  Linearity at the function level is `gaussDirichlet_add`/`gaussDirichlet_smul`; at the
  `Lp` level addition is `MemLp.toLp_add` (in mathlib, `rfl`), and the one glue lemma mathlib lacks
  is `memLp_toLp_const_smul`.  Then `gaussOpFun_add`/`gaussOpFun_smul` make `gaussOpFun` a linear
  map on the core and `gaussOp` the resulting `LinearPMap` (domain `gaussCore`).
* **`gaussOp` is densely defined**: `dense_gaussCore`, i.e. `dense_gaussOp_domain`.  This is the one
  place where genuine analysis is needed, and none of it is specific to `γ`:
  `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` gives a continuous compactly supported
  approximation in `L²(dx)`; such a function is uniformly continuous
  (`Continuous.uniformContinuous_of_tendsto_cocompact`), so
  `UniformContinuous.exists_contDiff_dist_le` smooths it in the sup norm; a `ContDiffBump` that is
  `1` on `tsupport g` (and `≤ 1` everywhere) cuts the smooth approximation back to compact support
  without losing that bound, and `eLpNorm_le_of_forall_notMem` integrates the sup bound to
  `ε · (volume (tsupport χ))^{1/2}` — this is
  `exists_contDiff_hasCompactSupport_eLpNorm_sub_lt`.  Then `mehlerMapInv_toLp_mem_gaussCore` says
  the Mehler isometry's inverse sends those classes into the core (their representative is
  `γ^{-1/2} φ`, smooth and compactly supported because `φ` is), and `dense_gaussCore` carries the
  density across `mehlerLpEquiv` by isometry plus `memLp_of_hasCompactSupport`.
* **`gaussOp` is symmetric as a pairing and closable.**  `gaussOp_inner_comm` is
  `⟪T f, g⟫ = ⟪f, T g⟫` on the core: `integral_gaussDirichlet_mul_comm` read through `L2.inner_def`
  on `toLp` images, with `integral_gaussMeasure_eq_integral_gaussWeight`
  (`∫ · d(γ dx) = ∫ γ · dx`) doing the measure translation.  So
  `gaussOp_isFormalAdjoint : gaussOp.IsFormalAdjoint gaussOp`, hence
  `gaussOp_le_adjoint : gaussOp ≤ gaussOp†`, and since the adjoint of a densely defined operator is
  closed (`LinearPMap.adjoint_isClosed`), `IsClosable.leIsClosable` gives
  `gaussOp_isClosable : gaussOp.IsClosable`.  Note that this route needs **no** weak-derivative or
  `H¹(γ)` API — it is exactly why the adjoint is the cheap way in.

The `99`-coordinate form is the sum of these over coordinates (`laplaceVec`/`pd` in
`ChapterYangMillsMehlerProduct`), so the module is not coordinate-count specific.

**Where S0 acceptance item 1 stands.**  It is closed.  The form is defined, symmetric and
nonnegative; the operator identity holds on the `C²`-compactly-supported core; the operator is
packaged as `gaussOp : Lp ℝ 2 gaussMeasure →ₗ.[ℝ] Lp ℝ 2 gaussMeasure` with domain `gaussCore`;
the domain is dense; the operator is closable, so `LinearPMap.closure` exists; and the closure is
self-adjoint (`isSelfAdjoint_gaussOp_closure`), because it *is* the self-adjoint closure of the
polynomial core (`polyOp_closure_eq_gaussOp_closure'`).

The **polynomial form core** is recorded in `Qym/ChapterYangMillsHermiteAnalytic.lean` (diagonal on
the Hermite classes, `‖TᵐH_n‖ = nᵐ‖H_n‖` in `L²(γ dx)`), and it is a real operator on classes in
`Qym/ChapterYangMillsPolyCore.lean`: the Hermite span with `polyOpH`, whose Hermite classes are
eigenvectors with the real eigenvalues `n`, plus the global extension `coreExt` that makes the
symmetry computation bilinear.  `Qym/ChapterYangMillsPolyBasis.lean` turns the family into the
Hilbert basis `hermiteBasisR`, and `Qym/ChapterYangMillsPolySelfAdjoint.lean` reads the diagonal
structure: `polyOp.closure` is self-adjoint, and the graph-norm approximation of
`ChapterYangMillsPolyAnnulus` identifies it with `gaussOp.closure`.  The core is still *not* the
domain of `gaussOp`, whose core is the compactly supported `C²` one — but their closures agree, which
is the content of the identification.

What the closure itself is known to satisfy (`ChapterYangMillsGaussForm`):

* `gaussOp_closure_isClosed` — it is closed (by construction);
* `dense_gaussOp_closure_domain` — its domain contains the dense core;
* `gaussOp_closure_hasCore` — the `C²` core is a **core for the closure**: the closure of the
  restriction `gaussOp.closure.domRestrict gaussCore` is `gaussOp.closure` itself
  (`LinearPMap.closureHasCore` applied to `gaussOp`);
* `gaussOp_closure_le_adjoint` — it is contained in the adjoint, `gaussOp.closure ≤ gaussOp†`: the
  adjoint is a closed extension and the closure is the smallest one.

**`gaussOp` is bounded below in the form sense** (`gaussOp_inner_self_eq`, `gaussOp_quadForm_nonneg`):
`⟪f, gaussOp f⟫ = gaussForm (gaussCoreRep f) (gaussCoreRep f) ≥ 0` for every `f` in the core, because
the operator identity at `g = f` plus the measure translation `∫ · d(γ dx) = ∫ γ · dx` exhibit the
quadratic form as the Dirichlet form, whose integrand is a density times a square
(`gaussForm_self_nonneg`).  Together with `gaussOp_inner_comm` this is exactly the `SymmetricOn` +
`0 ≤ quadForm` pair that the Friedrichs construction consumes.

### Essential self-adjointness of `−Δ + x·∇` in `L²(γ dx)`: the three classical routes

**The statement.**  `gaussOp.adjoint ≤ gaussOp.closure` — equivalently, every pair `(h, g)` with
`h ∈ D(gaussOp†)` and `g = gaussOp† h` lies in the closure of the graph of `gaussOp`; equivalently
`HasCore gaussOp† gaussCore` (the `C²` core is a core for the **adjoint** as well as for
`gaussOp.closure`); equivalently `gaussOp.closure.IsSelfAdjoint`, i.e.
`gaussOp.closure = gaussOp†`.  One half is elementary: `gaussOp.closure ≤ gaussOp†`
(`gaussOp_closure_le_adjoint`).  The other half is the classical theorem “`−Δ + x·∇` is essentially
self-adjoint on `C_c^∞` in `L²(γ dx)`”; it is now proved (`isSelfAdjoint_gaussOp_closure`) by the
diagonal argument on the polynomial core, without any of the three classical routes below.

The three routes are recorded because they are the textbook proofs and each is blocked by a specific
missing API — useful to know if a proof that does not go through the eigenbasis is ever wanted:

**Route A — deficiency indices (the classical route; Weidmann, *Linear Operators in Hilbert
Spaces*, §3.3).**  Complexify (`L²(γ) ⊗ ℂ`), take `T = −Δ + x·∇` with domain `C_c^∞`, and show
`ker(T† − z) = 0` for `z = ±i`.  Concretely, `f ∈ ker(T† − z)` solves, in the weak sense and then
classically (the coefficients are smooth, so distributional solutions are classical),

    −f'' + x f' = z f,     z = ± i,

and essential self-adjointness is the assertion that the only `L²(γ dx)` solution is `0`.  The
standard reduction: substitute `f = γ^{-1/2} u`, i.e. `u = γ^{1/2} f = e^{-x²/4} f`; then `u ∈ L²(dx)`
and the equation becomes the Hermite-type equation

    −u'' + (x²/4) u = (1/2 + z) u,

whose solutions for `Im z ≠ 0` behave like `exp(∓x²/4)` at `±∞` — one decaying, one growing, so each
end admits a one-dimensional space of `L²` solutions, and both deficiency indices vanish once one
checks that no solution is square-integrable at *both* ends (equivalently `Im z ≠ 0` forces
`Im(z ‖f‖²) = 0` from the integration-by-parts identity for `⟪T†f, f⟫`).  *What is missing to
formalize:* the analytic theory of second-order ODEs with a complex parameter (existence,
uniqueness, asymptotics of the two fundamental solutions), which mathlib does not have at all —
`Mathlib/Analysis/ODE` is only the basic `IsPicardLindelof`/`IsIntegralCurve` layer.

**Route B — elliptic regularity.**  `h ∈ D(gaussOp†)` means `∫ γ h · (−Δφ + x·∇φ) = ∫ γ g φ` for all
test `φ ∈ C_c^∞`: the weak form of `−Δh + x·∇h = g`.  Elliptic regularity gives `h ∈ H²_loc` with the
local estimate `‖h‖²_{H²(K)} ≤ C_K(‖h‖² + ‖g‖²)`, and then a cut-off plus mollification shows
`h` is a graph-norm limit of `C_c^∞` functions, which is exactly
`gaussOp.adjoint ≤ gaussOp.closure`.  *What is missing to formalize:* weak derivatives, `H¹`/`H²`,
`L²`-mollification and the interior `H²` estimate.  Mathlib has **no** weak-derivative or
distribution API, so the hypothesis “`T†h = g` weakly” cannot even be stated; this route is furthest
away.

**Route C — analytic vectors (Nelson's theorem, the route the corpus is closest to).**  In `L²(γ dx)`
the Hermite polynomials are eigenfunctions of `T`: with `A = U T U^{-1} = −∂² + x²/4 − 1/2` under
`U = ` multiplication by `γ^{1/2}` (the conjugation `U ∂ U^{-1} = ∂ + x/2` is
`ChapterYangMillsMehlerBridge.conj_deriv`), the eigenfunctions `H_n` of `A` with eigenvalue `n`
correspond to the polynomials `H_n` in `L²(γ dx)`, and the eigen-relation is exactly the Hermite ODE
`−H_n'' + x H_n' = n H_n` (`ChapterHermiteFunctions.hermiteR_ode`).  Polynomials are dense in
`L²(γ dx)` and they are analytic vectors for `T` (`Σ t^n ‖T^n p‖/n! < ∞` since `T^n p` is a
polynomial of degree `n`), so `T` is essentially self-adjoint by Nelson's analytic-vector theorem.
*What was missing to formalize:* (iii) **Nelson's theorem itself** — mathlib has no analytic-vector or
semigroup-generated self-adjointness theory.  This is the route with the least analysis and the most
bookkeeping.  (iii) is now in the corpus, in the common-radius form, and it turned out *not* to close
the route for this operator — the Hermite radii are unbounded — so the closure is by the eigenbasis
criterion instead; see (iii″) below.

*Done* for (i) and (ii) in `BookProof/Qym/ChapterYangMillsHermiteSpectrum.lean` (no `sorry`; axioms
`propext`, `Classical.choice`, `Quot.sound`): `gaussDirichlet_hermiteR` is the eigen-relation as an
identity of functions on the real weighted Dirichlet operator of `ChapterYangMillsMehlerBridge`, and
`dense_span_polyLp` is the density of the polynomial classes `polyLp p` in `Lp ℝ 2 gaussMeasure`.
`integral_moment_eq` + `ae_eq_zero_of_moments_gaussMeasure` are the moment problem for `γ dx` in
closed form.  Three traps: (a) the eigenvalue is `n` and the eigenfunction is `hermiteR n` itself,
**not** `H_n(x/√2)` with eigenvalue `2n` — that is the physicists' convention, while `hermiteR` is
the probabilists' `Polynomial.hermite`, so no rescaling belongs in the statement; (b) `rw [gaussMeasure]`
*fails* in any goal that mentions an `Lp ℝ 2 gaussMeasure` element (the coercion's instance
arguments carry the measure), so the measure is moved with
`integral_withDensity_eq_integral_toReal_smul` applied to a zero-defeq `volume.withDensity …`;
(c) the moment hypothesis must be moved to `volume` *before*
`HermiteCore.ae_eq_zero_of_moments` applies, and the resulting `γ^{1/2} w = 0` divides through by the
nowhere-vanishing `gaussRoot`.

**(iii) Nelson's criterion, in the form the corpus can prove.**
`BookProof/Toolbox/ChapterNelsonAnalyticVectors.lean` carries the analytic-vector vocabulary —
`InvariantOn`, the iterates `orbitD`/`orbit`, the geometric bound `IsGeometric`, the analytic
condition `IsAnalytic`, and `isAnalytic_of_isGeometric` (a geometric bound makes the factorial series
`Σ rᵐ/m! ‖Tᵐx‖` converge) — plus the two computations the deficiency argument is made of: the orbit
identity `inner_orbit` (`⟪Tᵐx, w⟫ = zᵐ⟪x, w⟫` at a deficiency vector) and
`inner_eq_zero_of_isGeometric` (`x ⟂ w` when the ratio of `x` is below `|z|`).  On top of the
Faris–Lavine lemmas already in the corpus (`dense_range_of_deficiencyTrivialAt`,
`deficiencyTrivialAt_of_dense_range`), which carry triviality from `±d i`, `d > r`, to `±i`, this
gives `essentiallySelfAdjointOn_of_dense_geometric`: Nelson's criterion for a dense set of vectors
with a **common** geometric ratio `r`.  It is deliberately *not* called Nelson's theorem — the
classical statement allows a different radius for each vector, and getting from per-vector radii to a
single one is the constancy of the deficiency index on each half plane, which the corpus does not
have.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.

**(iii\') The quantitative input, and the polynomial form core.**
`BookProof/Qym/ChapterYangMillsHermiteAnalytic.lean` puts `T = −∂² + x∂` on polynomials,
`dirichletPoly p = −p'' + X·p'`; `dirichletPoly_eval` shows it agrees with `gaussDirichlet` on the
representative (so the polynomial classes are a core it maps into itself), and
`dirichletPoly_hermiteR` makes it diagonal there, `dirichletPoly (H_n) = n • H_n`.  Because the
operator is diagonal, nothing grows but the eigenvalue: `dirichletPoly_iterate_hermiteR` is
`Tᵐ(H_n) = nᵐ H_n`, `norm_polyLp_iterate_hermiteR` is the bound `‖Tᵐ(H_n)‖_{L²(γ)} = nᵐ ‖H_n‖`, and
`hermiteR_summable` is the convergence of `Σ rᵐ/m! ‖Tᵐ(H_n)‖` for every `r > 0` — the analytic
vector condition, at radius `n`.  The trap: the radius is `n`, so the Hermite classes have **no
common radius**, and the polynomial core meets Nelson's hypothesis but not the common-radius
sufficiency above.  So Nelson's theorem, in the only form the corpus can prove, does **not** close
Route C for this operator; the eigenbasis route below does.

**(iii″) Route C closed: the polynomial core is self-adjoint, by diagonalization.**
`BookProof/Qym/ChapterYangMillsPolyCore.lean` (no `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`) supplies what the two modules above still lacked — an operator *on classes* whose domain
is the Hermite span, and a diagonal structure that needs no radius.  Its inputs are
`polyLp_injective` (a polynomial class that vanishes is a.e. zero by `MemLp.toLp_eq_toLp_iff`, then
everywhere by continuity and `IsOpenPosMeasure gaussMeasure` via `IsOpen.eq_empty_of_measure_zero`,
then by `Polynomial.funext`) and `mem_span_hermiteR` (the Hermite polynomials span `Polynomial ℝ`
because `hermiteR n` is monic of degree `n`), which with `dense_span_polyLp` gives
`dense_hermiteSpan`.  Construction: `polyRange`/`polyEquiv` (the class map as an isomorphism onto its
range), `polyOpRange` (`p ↦ −p'' + X p'` carried across it — well defined precisely because the class
map is injective), `polyOpRange_hermiteR` (`= n • H_n`), then `polyOpH` on the Hermite span and the global extension `coreExt`.
`Qym/ChapterYangMillsPolyBasis.lean` reads `⟪H_m, H_n⟫` as `hermiteInner m n`, normalizes and
turns the family into the Hilbert basis `hermiteBasisR`; `Qym/ChapterYangMillsPolySelfAdjoint.lean`
then proves `IsSelfAdjoint polyOp.closure` from the diagonal basis.  The earlier ℂ specialization
(`polyDomC` with the componentwise operator `polyOpC`, and `polyCore_essentiallySelfAdjoint` by
Nelson's eigenbasis criterion) is **retired and removed**: it was a statement over `ℂ` about a
different operator on a different space, it proved nothing about `gaussOp.closure`, and no
complexification equivalence for `LinearPMap`/adjoint exists to transport it.  Over `ℝ` there is no
`i` to test, so the operator is diagonalized instead.

The criterion itself needed one correction to be usable, and this is the trap of Route C: a *dense set
of eigenvectors* is not what a simple spectrum supplies — the union of the eigenlines `ℂ • v_n` is
nowhere near dense — so `ChapterNelsonAnalyticVectors` also carries
`essentiallySelfAdjointOn_of_dense_span_eigenvectors`, stated for the **span** of the eigenvectors,
where `⟪x, w⟫ = 0` propagates by conjugate-linearity and dense sets are what a complete eigenbasis
actually gives.  It needs no symmetry and no summability.  The criterion remains the right tool when a diagonal
operator is only known on a complex space; for S0 it is no longer on the critical path, since the
real diagonal argument closes the identification directly.

**(iii‴) The per-vector case, and why the deficiency estimate cannot reach it.**
`ChapterNelsonAnalyticVectors` also carries Nussbaum's reduction:
`IsVectorOfUniqueness T z x` (the vector lies in the closure of the range of `T − z`),
`inner_eq_zero_of_isVectorOfUniqueness` (such a vector annihilates the deficiency space at `z̄`),
`deficiencyTrivialAt_of_dense_vectorsOfUniqueness` (Nussbaum's lemma) and
`essentiallySelfAdjointOn_of_dense_vectorsOfUniqueness` — a dense set of vectors, each of which is
one at both `±i`, already forces essential self-adjointness, with **no radius and no summability**
anywhere in the hypothesis.  That is the shape Nelson's theorem takes for per-vector data, and the
reason it is not the geometric theorem with `r_x` in place of `r` is arithmetic: the only decay in
`|⟪x, w⟫| ≤ ‖Tⁿx‖/|z|ⁿ` comes from a *geometric* bound, while an analytic vector satisfies the
factorial bound `‖Tⁿx‖ ≤ C n!/ρⁿ`, for which `C n!/|z|ⁿ` grows at every fixed `z`.  Deficiency-index
constancy does not repair this: it propagates triviality between points of a half plane once one point
is known, and unbounded radii give no first point.  The classical bridge from analyticity to the
hypothesis is Carleman's determinacy criterion (Simon, *The classical moment problem as a
self-adjoint finite difference operator*, Cor. 2.16), which is the one ingredient the corpus does not
have.  So the per-vector statement is formalized *modulo* that step, with the per-vector data in the
hypothesis rather than in a missing theorem.

**The `99`-coordinate lift, and where it already is.**  The `d`-coordinate product of the
one-coordinate statement is already in the corpus, by the same criterion and with the same product
structure: `BookProof/Qg/ChapterQgHermiteOscillatorEsa.harmonicCore_essentiallySelfAdjoint` is
`EssentiallySelfAdjointOn (polyGaussCore d) harmCore` for **every** `d`, so `d = 99` is an
instantiation and not a separate proof.  The eigenbasis is the product Hermite family with
eigenvalues `|α| + d/2` (`harmCore_hermiteMvLp`), the core is dense (`polyGaussCore_dense`), and
the polynomial-side identity is `kinPoly_add_harmPoly_hermiteMv`.  This is the S0 operator in the
**Mehler-conjugated** gauge on `L²(ℝ^d)`: `harmCore = −Δ + ‖x‖²/4 = U (Σᵢ Dᵢ) U⁻¹`, coordinate by
coordinate from `conj_dirichletVec` in `ChapterYangMillsMehlerProduct`, and
`isSelfAdjoint_polyOp_closure` above is its `d = 1` unconjugated twin.  So the lift is not
missing analysis or a criterion.  What a *literal* `99`-coordinate statement in the unconjugated
gauge would still need is bookkeeping mathlib does not package: the `d`-dimensional Mehler isometry
`L²(γ^{⊗d}) ≅ L²(ℝ^d)` — `mehlerLpEquiv` is one-dimensional, and there is no product Gauss measure
in the corpus.

**What identifying the two cores actually costs.**  The identification of `polyOp` with
`gaussOp.closure` is *one* approximation, not two theorems.  `polyOp.closure` is self-adjoint, and a
self-adjoint operator has
no proper symmetric extension — this is now a theorem, not a remark:
`BookProof.SelfAdjointMaximal.eq_of_le_of_isSelfAdjoint` (`BookProof/Toolbox/ChapterSelfAdjointMaximal.lean`)
states that `A ≤ B` with `A` self-adjoint and `B` symmetric forces `A = B`, elementwise through
`B ⊆ B* ⊆ A* = A`; its form for closures, `closure_eq_of_le`, is the one S0 uses.  So it suffices that every
polynomial class lies in the domain of the closure of `gaussOpC` — a graph-norm approximation of a polynomial by compactly supported `C²` classes — and
then `gaussOp.closure = polyOp.closure`, one self-adjoint operator described by both cores.  The
reverse approximation is unnecessary.  That one direction is now half formalized.  `BookProof.YangMillsPolyTail.exists_lintegral_tail_lt`
is the tail bookkeeping that was missing: the `γ`-mass of a squared polynomial on `{R ≤ |x|}` is
arbitrarily small, from antitone indicator integrals and `lintegral_iInf`, with `memLp_eval` supplying
the finiteness that limit needs.  `BookProof.YangMillsPolyGraphNorm` states the approximation for the
actual operators — `polyOp` on the Hermite span, `PolyGraphApprox` the graph-norm condition — and
proves it gives `polyOp ≤ gaussOp.closure` (`polyOp_le_gaussOp_closure`, through
`le_closure_of_forall_approx`), hence `polyOp = gaussOp.closure` once `polyOp` is self-adjoint
(`polyOp_eq_gaussOp_closure`).  The annulus estimate is now proved too: on the support of
`−2χ_R' p' − χ_R'' p + x χ_R' p` the tails of `p`, `p'`, `p''` supply the smallness, and
`|χ_R'| ≤ C/R`, `|χ_R''| ≤ C/R²` turn the fixed cutoff into a uniform-in-`R` bound.
`BookProof.YangMillsPolyCutoff` builds exactly that `χ_R = smoothTransition (2 - x²/R²)`, with the
collar at `x² = R²` and `x² = 2R²` and both derivative bounds.

`BookProof.YangMillsPolyAnnulus` carries out the `L²` assembly.  The identity
`T(χ_R p) − T p = −χ_R'' p − 2χ_R' p' + x χ_R' p + (χ_R − 1) T p` (`gaussDirichlet_cutFn_mul_sub`)
is the product rule twice; the derivative bounds collapse on the annulus to the `R`-independent
constants `|χ_R'| ≤ 4C₁/R`, `|x χ_R'| ≤ 4C₁` and `|χ_R''| ≤ 8C₂ + 2C₁` for `R ≥ 1`
(`abs_deriv_cutFn_le`, `abs_mul_deriv_cutFn_le`, `abs_deriv2_cutFn_le`), so the squared difference
is dominated on the tail by `2(8C₂ + 6C₁)² p² + 256C₁² p'² + 4 (T p)²` — the constant
`annulusConst` (`sq_gaussDirichlet_cutFn_mul_sub_le`).  The pointwise bound on the operator itself,
`|T p| ≤ |p''| + |x p'|` (`abs_dirichletPoly_eval_le`), and the finiteness of the Gaussian mass of
every polynomial (`lintegral_ofReal_sq_lt_top`, `annulus_terms_finite`) are what make the domination
integrable; `exists_cutFn_tail` then picks one radius for all three tails, `lintegral_sq_sub_le`
integrates, and `approximable_polyLp` performs the `ε`-assembly.  So `PolyGraphApprox` holds
outright (`polyGraphApprox_holds`), and the inclusion `polyOp ≤ gaussOp.closure` has no unproved
analytic input left.
`BookProof.YangMillsPolyLpNorm` supplies the two facts that assembly needs: `polyOpH_coe` and
`polyOpH_coeFn` put `T` on polynomial *classes* (`T` of a Hermite-span class is the class of
`dirichletPoly p`, represented by `gaussDirichlet (p.eval)`), and `enorm_toLp_sub` /
`norm_toLp_sub_eq` / `ofReal_norm_toLp_sub_sq` say the norm of a difference of classes only sees the
difference of representatives, squared into a `lintegral` of `ofReal` — the shape
`exists_lintegral_tail_lt` bounds.  `polyOp_closure_le_gaussOp_closure` and
`polyOp_closure_eq_gaussOp_closure` restate the identification over `polyOp.closure`, since
essential self-adjointness makes the *closure* self-adjoint and not `polyOp` itself.  That route
left `IsSelfAdjoint polyOp.closure` as a parameter — the ℂ criterion was a statement about
`polyOpC` on `Cx (Lp ℝ 2 γ)`, while the conclusion is about the real `LinearPMap`, and no
complexification equivalence for `LinearPMap`/adjoint exists to transport one to the other (the ℂ
specialization has since been retired).  The diagonal route closes it, and needs no transport: over `ℝ` there is no `i`
to test against, so the operator is diagonalized instead.  `BookProof.YangMillsPolyBasis` reads
`⟪H_m, H_n⟫` as `hermiteInner m n` (`inner_polyLp_hermiteR`), applies `hermiteInner_eq`
(`inner_polyLp_hermiteR_eq`), normalizes to `orthonormal_hermiteLpR`, notes that rescaling does
not change the span (`span_hermiteLpR`) and hands `dense_hermiteSpanSet` to `HilbertBasis.mk`,
obtaining `hermiteBasisR`.  `BookProof.YangMillsPolySelfAdjoint` then runs the two halves.
Symmetry is the diagonal one — `polyOp b_n = n b_n` in an orthonormal family, so
`⟪T b_m, b_n⟫ = m δ_{mn} = ⟪b_m, T b_n⟫`, and `coreExt_inner_comm_span` propagates it through
`Submodule.span_induction₂`; `closure_isFormalAdjoint` transfers it to the closure by taking two
graph sequences and letting both indices go to infinity in `⟪T xₖ, yₗ⟫`.  The adjoint inclusion is
the diagonal argument: the adjoint relation at `b_n` gives `⟪b_n, T† y⟫ = n ⟪b_n, y⟫`
(`inner_adjoint_hermiteLpR`), so the partial sums of the basis expansion of `y` lie in the domain
and their images are the partial sums of the expansion of `T† y`; both converge, and the closed
graph gives `T† ≤ T` (`closure_adjoint_le`).  Both halves are instances of
`BookProof.DiagonalSelfAdjoint.adjoint_le_closure_of_diag` /
`isSelfAdjoint_closure_of_diag_symm` (`Toolbox/ChapterDiagonalSelfAdjoint.lean`), whose only
inputs are symmetry and a Hilbert basis of real eigenvalues (closability is then derived, since a
densely defined symmetric operator sits inside its adjoint).  With `SymmetricOp.le_adjoint` this is
`isSelfAdjoint_polyOp_closure`, and since `gaussOp.closure` is symmetric by the same sequence
argument (`gaussOp_closure_isSymmetric`), maximality gives
`polyOp_closure_eq_gaussOp_closure'` — the identification of the two cores with no hypotheses at
all — and hence `isSelfAdjoint_gaussOp_closure`.

The `ℂ` form was a transport: `polyOpC` and `gaussOpC` live on
`Cx (Lp ℝ 2 γ)` and `Lp ℂ 2 γ`, and no equivalence between the two has been built, so the
identification is stated over `ℝ`, where `gaussOp` lives.  With the real diagonal proof in place the
transport is not needed, and the ℂ specialization of the core has been removed.

**Why the complexification matters here.**  Deficiency spaces are a complex notion: over `ℝ` there is
no `i`.  So Route A (and the Friedrichs/deficiency vocabulary of `ChapterYangMillsFriedrichs`)
speaks about a complex Hilbert space.  The corpus has its own complexification for this,
`BookProof/Realification/Complexification.lean` (`Cx W`, with `InnerProductSpace ℂ`, `cxMapₗ`, the
`norm_sq` splitting and completeness), and `ChapterYangMillsPolyCore` *was* built on it: the real
operator was extended to a global `coreExt` by a left inverse of the Hermite span's inclusion and
complexified with `cxMapₗ`, so ℂ-linearity of `polyOpC` held by construction.  `coreExt` is still
there and is what the real symmetry proof uses; the complexification layer over it is gone.

**Why the ℂ lift is not just bookkeeping either.**  Mathlib has no complexification of real Hilbert
spaces (`Complexification` does not exist in this version) and no bundled `Lp.re`/`Lp.im` maps, only
the function-level `MeasureTheory.memLp_re_im_iff`.  So `Lp ℂ 2 gaussMeasure` cannot be reached from
`gaussOp` by transport: a ℂ-valued `gaussDirichlet`, ℂ `MemLp` of its image, ℂ-linear well-definedness
and ℂ inner-product symmetry must be built directly.  The derivative decomposition needed is
`(deriv f x).re = deriv (fun y => (f y).re) x` (from `Complex.reCLM.comp_hasDerivAt`), and the ℂ
symmetry then splits into four applications of the real symmetry `integral_gaussDirichlet_mul_comm`;
the ℂ integrals must be split with `integral`-`re`/`im` lemmas and integrability side conditions.

**Done** in `BookProof/Qym/ChapterYangMillsGaussFormComplex.lean` (no `sorry`; the only axioms are
`propext`, `Classical.choice`, `Quot.sound`): `gaussDirichletC`, the componentwise splitting
`gaussDirichletC_re`/`_im`, `memLp_gaussDirichletC`, the weighted ℂ symmetry
`integral_gaussWeight_innerC_comm`, and — on classes — the ℂ-linear partial map `gaussOpC` with
`gaussOpC_inner_comm` (symmetry), `gaussOpC_inner_self_eq_re` + `gaussOpC_quadForm_nonneg`
(positivity) and `gaussOpC_symmetric` + `gaussOpC_form_closable` (the Friedrichs handoff).
Two API traps cost the time: `⟪_,_⟫_ℂ` **does not exist** in this mathlib (the complex notation is
plain `⟪x, y⟫` under `open scoped ComplexInnerProductSpace`, and opening `RealInnerProductSpace`
too makes `⟪gaussDirichletC F x, G x⟫` ambiguous), and `integral_re`/`integral_im` are unusable as
rewrites against `z.re` — `RCLike.re_to_complex` keys on `reC` and `RCLike.re` does not match it
syntactically — so the split uses `Complex.reCLM`/`imCLM.integral_comp_comm` instead.

**Also done, over `ℝ`** — the *other* route of gap 1 below, which turns out to be shorter than the ℂ
lift for everything except the deficiency analysis.  `BookProof.YangMillsFriedrichsReal`
(appended to `ChapterYangMillsFriedrichs`) is Part B at `[InnerProductSpace ℝ F]`:
`SymmetricOn`, `quadForm`, `formInner`, `formNormSq`, the expansions
`formNormSq_add`/`_sub`/`_add_smul`, Cauchy–Schwarz `formInner_sq_le`, and `form_closable`.
Every proof is the complex one with `starRingEnd`, `Complex.add_re` and `continuous_re`
deleted; the two places that do *not* simplify mechanically are the swap `⟪H x, y⟫ = ⟪x, H y⟫`
(this mathlib has `real_inner_comm`, `⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ`, and no `inner_comm`) and the limiting step
of `form_closable`, where `innerSL ℝ v` must be turned into a
*plain* continuity statement (`continuous_const.inner continuous_id`) rather than `simpa`d
through the `ContinuousLinearMap` coercion.  The instantiation lives in
`BookProof/Qym/ChapterYangMillsGaussFormReal.lean`, a separate leaf module because the import graph
already runs `ChapterYangMillsGaussForm → … → ChapterYangMillsFriedrichs`: importing the Gaussian
chapter from inside the Friedrichs chapter is a build cycle, not a style question.  It provides
`gaussOp_symmetricOn_real`, `gaussOp_quadForm_nonneg_real` and `gaussOp_form_closable_real` —
`form_closable` on `gaussOp` with no complexification anywhere in statement or proof.

Item 2 is discharged at the `Lp` level and item 3 is discharged.

**What `ChapterYangMillsFriedrichs` still needs.**  That chapter is a self-contained Friedrichs
construction over an *abstract* complex Hilbert space (`F`, `D : Submodule ℂ F`), with
`formInner H x y = ⟪x,y⟫ + ⟪x, H y⟫`, `formNormSq`, `form_closable`, and the classical Friedrichs
theorem entering as the explicit hypothesis `friedrichs` of
`friedrichs_extension_of_semibounded`.  It has never been instantiated on the Gaussian operator.  The
gap list, in order of difficulty:

1. **Real-to-complex shim.**  `gaussOp` lives on `Lp ℝ 2 gaussMeasure`; the chapter is `ℂ`-valued
   (`SymmetricOn D H`, `quadForm H x = (⟪x, H x⟫ : ℂ).re`, `IsPositiveSelfAdjointExtension`).  Either
   complexify (`Lp ℂ 2 gaussMeasure` with the `ℂ`-linear extension of `gaussOp`) or port Part B of
   the chapter to `ℝ`.  **Closed both ways**: the first by
   `ChapterYangMillsGaussFormComplex.gaussOpC : Lp ℂ 2 gaussMeasure →ₗ.[ℂ] Lp ℂ 2 gaussMeasure`
   with the ℂ-valued `C²` core `gaussCoreC`, the second by `BookProof.YangMillsFriedrichsReal` and
   `ChapterYangMillsGaussFormReal.gaussOp_form_closable_real`.  The real route is kept because
   closability does not need `i` — only the deficiency spaces do.
2. **`SymmetricOn gaussCore gaussOp`** — **closed**: `gaussOpC_inner_comm`, in the `SymmetricOn`
   form as `gaussOpC_symmetric`.
3. **Positivity on the core**, `0 ≤ quadForm gaussOp x`, i.e. `0 ≤ ⟪x, T x⟫_γ` — **closed**:
   `gaussOpC_quadForm_nonneg`, from `gaussOpC_inner_self_eq_re` (the real part of the diagonal is
   `gaussForm F.re F.re + gaussForm F.im F.im`) and the corpus' `gaussForm_self_nonneg`.
4. **Closure of the form** — **closed**: `gaussOpC_form_closable` is `form_closable` applied to
   (2) and (3), already instantiated on this operator.
5. **Identification** — the extension Friedrichs produces is *some* positive self-adjoint extension;
   calling it `gaussOp.closure` needs exactly the essential-self-adjointness statement above (or the
   domain identification “form domain of `gaussForm` = `H¹(γ)`”, which is the same gap in another
   dress).  And the classical theorem itself stays a hypothesis: the chapter documents it as an
   admitted theorem (Reed–Simon II, Thm X.23), never as an axiom.

So `ChapterYangMillsFriedrichs` does not lack closability any more — it lacks the instantiation
(1)–(3) on `gaussOp` and, for the *identification* of its output with `gaussOp.closure`, the same
essential-self-adjointness theorem that S0 item 1 still needs.

#### S3 — the solve-error bookkeeping

`BookProof/Sirk/ChapterShiftInvertBookkeeping.lean` (namespace
`BookProof.HashimotoShiftInvertBookkeeping`) supplies the two S3 pieces that the shift-invert
estimates presuppose, and no spectral claim:

* **Solve error.** `norm_solve_error_le` bounds the error of an inexact linear solve by the
  residual; `IsShiftInvert.solve_error_le` specializes it to the shift-invert operator, so a
  residual-level solve is enough for the approximation S3 asks for.
* **Compressed ≠ compressed resolvent.** `exactSolve` is `(2/3, −1/3)` and `compressedSolve` is
  `(1/2, 0)` for the `2 × 2` model with `X = (A+1)⁻¹`; both solve their own problems
  (`exactSolve_solves`, `compressedSolve_solves`) yet differ by `X` applied to the defect
  (`defect_image_eq_error`, `compressed_solve_error_eq_defect_image`), so
  `compression_ne_resolvent` is not a numerical artifact.  This is the S3 bookkeeping the plan's
  "approximation, with a separate spectral gate" wording depends on: the gate is still separate,
  and no Hashimoto-band statement (S42) is claimed here.

### Status after the SIRK error-bound review (2026-11-13i)

This section supersedes the S3 paragraph of the work package and the `Sirk/` rows of the
completion ledger on one question only: what is proved about the error as the Krylov order grows,
and what the mass-gap route should do next. It changes nothing in S0, S1, S2 or S4.

#### The rate is proved; what is missing is a seam

The bound the work package asks for — the maximum error bounded as the order increases — is in
the corpus, in the conditional form the source paper supplies:

* `ChapterH4.sirk_error_bound_decay` gives
  `‖φ_k(A)v − V ψ(B) V∗v‖ ≤ 2 C e^{−hm} Dmin ‖v‖`, from Crouzeix's inequality (`C`) and the
  paper's Theorem 5 deformation `hdecay : D ≤ e^{−hm} Dmin`.
* `ChapterH6.sirkBound C Dmin h nv m := 2 C Dmin e^{−hm} nv` is that right-hand side as a
  function of `m`; `sirk_error_bound_antitone` (non-increasing in `m`) and
  `sirk_error_decay_exponential` (`→ 0` for `h > 0`) are proved, and `sirk_error_tendsto_zero`
  is the `ε`-form.
* `ChapterSirkEndToEnd.sirk_end_to_end` discharges the rational-transfer hypothesis at the seed,
  so the bound is a theorem about the *computed* reduced flow, not a hypothesis about the
  transfer; `sirk_flow_error_tendsto_zero` and `sirk_flow_error_uniform_in_time` are its
  convergence corollaries.
* **New in this review.** `sirk_error_opNorm_le` takes the supremum over the unit sphere:
  `‖flow − sirkApprox V psiB‖ ≤ sirkBound C Dmin h 1 m`, from the pointwise estimate by
  `ContinuousLinearMap.opNorm_le_bound`, and `sirk_opNorm_error_tendsto_zero` gives the same
  conclusion for the worst-case error. The *maximum* error over the whole space, not the error
  at one seed, is what a residual certificate consumes.
* `ChapterSirkTruncation.sirk_end_to_end_truncated` adds the one term rank truncation costs,
  `‖r_X‖ · δ` with `δ` the discarded part of the seed, and `ChapterSirkRestart` prices `n`
  restarts at `n · sirkBound`.

So the shape `ε_m ≤ 2 C Dmin e^{−hm}` is available, and its monotonicity and convergence are
proved. Two inputs stay named: `C` (Crouzeix) and the deformation `hdecay`. The corpus does not
compute either for the QYM operator.

#### What the bound does not yet give

`ε_m` controls `φ_k(A)v` in the state norm. A spectral certificate consumes the residual of a
Ritz pair, `‖(A − θ)u‖`, for the vector actually handed to Temple. No theorem converts one into
the other, so the chain stops one link short:

* `ChapterBandEnclosure.ritz_band_enclosure_of_nested` closes the *limit*: nesting, convergence
  of the Ritz values, and `ritz_m ∈ [lo m, hi m]` put `sInf (spectrum ℝ A)` in every band. Its
  `hritz` is an enclosure hypothesis, not a rate, so it does not say how wide the band at a given
  `m` is.
* `ChapterRitzCertificate.fock_mass_gap_of_temple_certificates` needs
  `hres : Tendsto (fun m => resid A (x m)) atTop (𝓝 0)` plus one emitted band. The SIRK bound has
  exactly that shape and is not yet connected to it.

#### S3.1 — the residual seam (do this first)

One lemma, pure linear algebra, no new analysis:

```
sirk_ritz_resid_le : psiB y = μ • y → ‖y‖ = 1 → V∗V = 1 →
  ‖X − sirkApprox V psiB‖ ≤ ε → ‖(X − μ) (V y)‖ ≤ ε
```

because `sirkApprox V psiB (V y) = V (ψ(V∗V y)) = μ (V y)` and `‖V y‖ = 1`. Instantiating
`ε = sirkBound C Dmin h 1 m` turns the convergence theorem into the finite-`m` statement
`resid X (V y) ≤ ε_m`, which is `ChapterRitzCertificate`'s input verbatim. This is the cheapest
item in the whole S2–S4 programme and the one that makes the rate spendable.

#### S3.2 — run the certificate on the resolvent, not on `h_F`

Two structural reasons.

1. **The error is an error in `X_γ`.** Hashimoto's theorem approximates the shift-invert
   `X_γ = (γ − A)^{−1}` (real `γ`; non-real shifts are the separate `ChapterHashimotoComplexShifts`
   extension), so a bound on `X_γ` is exactly what S3.1 consumes. On `h_F` the same error would
   first have to be transported through an unbounded operator.
2. **Gaps transfer with explicit constants.** With `A ≥ 0` self-adjoint and `γ > 0` the
   eigenvalues are `μ = 1/(e + γ)`, so
   `g_X = μ₀ − μ₁ = g / ((e₀+γ)(e₁+γ))`, hence `g = g_X (e₀+γ)(e₁+γ) ≥ γ² g_X`. A certified gap
   `g_X` at level `γ` is a certified gap `γ² g_X` for `h_F`.

Temple's inequality is a *bottom*-edge statement, and `X_γ`'s edge is its **largest** eigenvalue,
so reflect once: `A' := γ^{−1} − X_γ = h_F/(γ(h_F+γ))` is bounded, positive, has the same
eigenvectors, and its eigenvalues `e/(γ(e+γ))` increase with `e`. Run `temple_lower_bound` on
`A'`, then recover `e = λ' γ²/(1 − λ' γ)` from the inverse of `e ↦ e/(γ(e+γ))`. Both transfers
are order arithmetic on `1/(e+γ)`; neither needs more than the eigenbasis hypothesis that
`fock_mass_gap_of_temple_certificates` already takes.

The payoff is the error budget. Temple on `A'` with residual `ε_m` and separation `s_X` locates
the edge to within `ε_m²/s_X`, so **positivity** of the certified gap needs only `ε_m < s_X`
(linear), and its **value** to accuracy `q` needs `ε_m < √(q s_X)` (square root). Both are far
weaker than `ε_m` below the gap itself, and `ε_m` decays exponentially. Illustrative arithmetic,
not a measurement: `C = 4`, `Dmin = 1`, `s = 1/2` give `ε_m = 8 e^{−m/2}`; a separation
`s_X = 0.1` is reached at `m > 2 ln 80 ≈ 8.8`, i.e. `m = 9`, and value accuracy `10^{−2}` at
`m = 12`. Tens of Krylov vectors — provided the constants are what this paragraph assumes.

#### S3.3 — the shift budget, not the Krylov size, is the order parameter

The paper's real shifts are `γ_j = N_shift − s j > 0`, admissible only while `m < N_shift/s`.
Hence `s m < N_shift`: the exponent in `e^{−sm}` is capped by the **number of shifts**, not by the
Krylov dimension. Four consequences the earlier S3 text did not draw.

* At fixed budget, refining `m` past `N_shift/s` is not merely useless, it is inadmissible, and
  the bound floors at `2 C Dmin e^{−N_shift}`.
* "Error → 0 as `m` → ∞" must be read as a joint limit `N_shift(m) = s m + N₀` with `s` fixed.
  `sirkBound` already has that shape (its `m` is free), so the only new hypothesis for a
  growing-budget theorem is uniformity along the schedule: `sup_m C_m < ∞` and
  `inf_m Dmin_m ≥ d₀ > 0`.
* `Dmin = min_j |f_{k,N}(γ_j)|` is the fragile constant, not `C`: a shift near a zero of the
  approximand makes `Dmin` small. Convexity of the Crouzeix domain bounds `C`; nothing bounds
  `Dmin`. Shift placement is a *correctness* decision, not a tuning knob.
* A campaign should report the triple `(m, N_shift, ε_m)` and stop at `s m ≈ N_shift`, so the
  reported error is again one number per budget, as the paper's estimate says.

#### S3.4 — a finite-`m` certificate, and why the limit is not needed

`certifiedGap_sound` is what makes this route worth more than the rate suggests: a *single* `m`
with a positive certified value is a proof, with no limit and no nesting. The chain:

1. compute the reduced pair `(θ, y)` and bound `ε_m` with the S3.3 constants;
2. reflect to `A'` and apply Temple at `λ' = γ^{−1} − 1/(θ+γ)` with separation `s_X`; the
   residual is unchanged and the width is `ε_m²/s_X` (S3.1, S3.2);
3. transfer `g ≥ γ² (s_X − ε_m²/s_X)` and `e₀ = λ' γ²/(1 − λ' γ)`;
4. lift with `fock_mass_gap_of_certified_bands` (one-particle) and
   `ym_fock_gap_of_one_particle_form_gap` (outer), exactly as S4 already prescribes.

Step 3 is where S2 remains binding: `s_X` is a separation of the *physical* operator, and the
SIRK error cannot manufacture it (`ChapterTempleSeparationNecessary` stands — residual data alone
cannot exclude an unseen lower eigenvalue). This route changes *where* the error enters, not
whether S2 is needed.

#### Boundary

Nothing here proves a gap. `C` and `hdecay` are named source-paper inputs, never axioms, and the
corpus does not compute them for `ymHamiltonian`; a *verified* numerical error therefore also
needs the finite-precision enclosures (`ChapterSirkFinitePrecision`, `ChapterSirkGramCutoff`) and
the Gram-tolerance → `δ` link, which `ChapterSirkTruncation`'s own boundary puts outside the
exact-arithmetic formalization. `s_X` remains an S2 input. Everything certified this way is the
truncated/selected operator (`finiteModeRestrict`); the continuum transfer is untouched. And
`P_Λ X_γ P_Λ ≠ (P_Λ h_F P_Λ + γ)^{−1}` is still a real distinction: S3.1 is stated for `X_γ`
itself, so the argument uses the invariance of the Krylov range, not that identity.

**Ordering.** S3.1 and S3.2 are pure linear algebra and can be done before S2; S3.3 is schedule
arithmetic; S2 is the only item that can fail. The recommendation of this review is therefore to
spend the next Lean block on `sirk_ritz_resid_le` and the two resolvent-transfer lemmas, not on a
sharper band.

### S3.1 and S3.2 are now theorems (2026-11-13j)

The two items the 2026-11-13i review named as missing are proved; the entry is `13j` in
`CONSOLIDATED_PLAN.md`.

**S3.1 — `sirk_ritz_resid_le`** (`Sirk/ChapterSirkEndToEnd.lean`). For a reduced eigenpair
`psiB y = μ y` with `‖y‖ = 1`, an isometric embedding (`V∗ V = 1`) and `X` self-adjoint,

`resid X (V y) ≤ sirkBound C Dmin h 1 m`  whenever  `‖X − sirkApprox V psiB‖ ≤ sirkBound …`,

so the operator-norm error of `sirk_error_opNorm_le` *is* a Ritz residual, and
`ChapterRitzCertificate.temple_lower_bound` applies to `V y` with `ε = ε_m`. No factor 2 is
lost, because the geometric input is not a triangle inequality but
`resid_le_norm_sub_smul`: `resid A x ≤ ‖A x − c x‖` for every real `c`, the Rayleigh quotient
`θ = ⟪x, A x⟫` being the *best* approximation of `A x` by multiples of `x`. The step
`sirkApprox V psiB (V y) = μ (V y)` is where the isometry is spent — outside the retained
subspace the approximation is not an eigenpair and the seam gives nothing.

**S3.2 — the reflection and the gap transfer** (`Sirk/ChapterResolventTransfer.lean`).

* `shiftInvert_apply_eigenvector`: from `A y = e y` (`y` in the domain) and
  `IsShiftInvert A γ R`, `R y = (e + γ)⁻¹ y`. Only the two algebraic identities of
  `IsShiftInvert` are used — no spectral theorem.
* `resolvent_reflection_eigenvector`: hence `A' = γ⁻¹ 1 − R` has the *same* eigenvector with
  eigenvalue `resolventEdge γ e = e/(γ(e+γ))`, which is `γ⁻¹ − (e+γ)⁻¹`
  (`resolventEdge_eq`).
* `resolventEdge_strictMonoOn`: `e ↦ resolventEdge γ e` is strictly increasing on `[0, ∞)`,
  so reflection *reverses* the ordering: the top of `X_γ` becomes the bottom of `A'`, which
  is exactly what a bottom-edge (Temple) certificate needs.
* `gap_transfer`: `γ² (λ'₁ − λ'₀) ≤ e₁ − e₀`, i.e. `g ≥ γ² g_X`, and `resolventEdge_inv`
  reads the edge back as `e = λ' γ²/(1 − λ' γ)`.
* `resolventEdge_nonneg` and `resolventEdge_lt_inv_gamma`: a nonnegative edge reflects into
  `[0, γ⁻¹)`, the range needed for the Temple denominator.

Together: with `X_γ` bounded (`ChapterHashimotoShiftInvert.exists_isShiftInvert`, `‖R‖ ≤ 1/γ`),
the SIRK error bound on `R`, and `sirk_ritz_resid_le` run on `A'`, Temple's inequality yields
a certified band for the edge of `h_F`, widened by the two transfers rather than by a new
analytic estimate.

**Boundary.** `γ` must be a real positive shift (the complex-shift extension is
`ChapterHashimotoComplexShifts` and is not used here); `s_X` remains the S2 input, and the
gap transfer does not create separation, only rescales it. The eigenpair `(μ, y)` of `ψ(B)` is
an *input*: nothing here says a Galerkin eigendecomposition produced one, nor that `y` is
well-conditioned. Self-adjointness of `A'` is `isSelfAdjoint_reflection`, from the
self-adjointness of the resolvent that `ChapterHashimotoShiftInvert.IsShiftInvert.isSelfAdjoint`
supplies; the eigenvector statement alone does not need it. As always, this certifies the
selected/truncated operator and claims no mass gap.

### The certificate now runs on the reflected operator (2026-11-13m)

Entry `13m` (the parallel track holds `13i`–`13l` of its own, so this one is numbered past them). The two halves of `13j` met at a gap: `sirk_ritz_resid_le` produced a residual for
`X`, while the operator Temple has to be run on is `A' = γ⁻¹ 1 − X_γ`. Closing it needs no new
analysis — only the observation that reflection moves the scalar and nothing else.

**`resid_reflection_le`.** For a self-adjoint `R`, a unit `x` and **any** real `c`,

`resid (γ⁻¹ 1 − R) x ≤ ‖R x − c x‖`,

because `A' x − (γ⁻¹ − c) x = −(R x − c x)`: reflecting sends `c` to `γ⁻¹ − c` and flips the sign,
and the inequality is `resid_le_norm_sub_smul` applied to `A'`.

**`sirk_resid_reflection_le`.** Substituting the SIRK data — `V` isometric, `psiB y = μ y`,
`‖V y‖ = 1`, and the operator-norm bound — gives

`resid (γ⁻¹ 1 − R) (V y) ≤ sirkBound C Dmin h 1 m`

with the *same* constant as `sirk_ritz_resid_le`: the reflection costs nothing.

**`sirk_reflected_gap_certificate`.** The composition, as a single theorem. From `A y = e y`
with `0 ≤ e` and `y ∈ Dom`, `IsShiftInvert A γ R`, self-adjoint `R`, the SIRK operator-norm
bound, the spectral separation of `A'` at `λ' = resolventEdge γ e`, and `θ < b`:

* `A' y = λ' y` — the reflected edge is an eigenvalue (`resolvent_reflection_eigenvector`);
* `resid A' (V y) ≤ sirkBound C Dmin h 1 m` — the order-`m` error *is* the residual;
* `θ − resid A' (V y)²/(b − θ) ≤ λ'` — Temple on `A'`, the lower end of the certified band;
* `γ² λ' ≤ e` — the same edge, read back on `A`.

So the order-`m` data certifies a band around the bottom of `A'`, and the transfer turns that into
a statement about `A` for the price `γ²`. Nothing in the chain is a new estimate: it is
`resid_le_norm_sub_smul`, `temple_lower_bound` and `gap_transfer` composed.

**Boundary.** `hsep` — `SpectralSeparation A' λ' b` — is the one input a two-sided enclosure
cannot avoid, and it is *stated*, not derived; `γ` is a real positive shift; the reduced eigenpair
`(μ, y)` remains an input. Self-adjointness of `A'` is now `isSelfAdjoint_reflection`, from the
self-adjointness of `R` that `IsShiftInvert.isSelfAdjoint` supplies. As before, this certifies the
selected/truncated operator and claims no mass gap.

**Verification.** `lake build BookProof.Sirk.ChapterResolventTransfer` succeeds;
`#print axioms` on `isSelfAdjoint_reflection`, `resid_reflection_le`,
`sirk_resid_reflection_le` and `sirk_reflected_gap_certificate` gives
`[propext, Classical.choice, Quot.sound]`; no line of the module exceeds 100 code points.

### The separation input is deflated to a form bound (2026-11-13o)

Track A. The `13m` section closed on one stated side condition — `hsep :
SpectralSeparation A' λ' b`. It cannot be *derived*: `ChapterTempleSeparationNecessary` shows
that for every `M` a bounded self-adjoint operator can have a unit **exact** eigenvector
(`rayleigh = resid = 0`, the best finite data there is) while `sInf (spectrum ℝ ·) ≤ −M`. What can
be done is to move the hypothesis from spectral points to **forms on the complement of the
certified eigenvector**, which is a statement a computation can check. The new module
`Sirk/ChapterSpectralSplitting.lean` supplies the linear algebra that reduction needs.

**Projections.** `eigenLine y = ℂ ∙ y`, `eigenProjection y` and `complementProjection y` onto it
and onto `yᗮ`, with `P + Q = 1` (`eigenProjection_add_complementProjection`) and `Q y = 0`.

**Invariance.** If `A` is self-adjoint and `A y = lam • y`, then `mapsTo_orthogonal` gives
`A '' yᗮ ⊆ yᗮ`, because `inner ℂ (A x) y = inner ℂ x (A y) = lam * inner ℂ x y = 0` for `x ∈ yᗮ`;
`complementProjection_commutes` upgrades this to `Q ∘ A = A ∘ Q`.

**Deflation.** `deflated A y = A ∘ Q` kills the eigenvector (`deflated_apply_self`), has range in
`yᗮ` (`deflated_apply_mem`) and is self-adjoint when `A` is (`isSelfAdjoint_deflated`), since
`(A Q)† = Q† A† = Q A = A Q`. The operator splits as `A = lam • P + A ∘ Q`
(`eq_smul_eigenProjection_add_deflated`).

**The cross term vanishes, so the bound transfers.** `inner_eigenProjection_deflated` shows
`inner ℂ (P x) (A (Q x)) = 0`; hence `deflated_re_inner_ge`: a bound
`b ‖z‖² ≤ re (inner ℂ z (A z))` for `z ∈ yᗮ` becomes `b ‖Q x‖² ≤ re (inner ℂ x ((A ∘ Q) x))` on
the whole space.

**Boundary.** `spectralSeparation_of_complementBound` is **not** stated. Its missing step is the
spectrum union `spectrum A ⊆ spectrum (A ∘ Q) ∪ {lam}`; mathlib has no block-spectrum lemma for a
complemented invariant subspace of a bounded operator on an abstract Hilbert space, and
`ChapterSirkRitzMinMax` records that min–max at `k = 1` is open (only `k = 0` is identified). The
module docstring says so, and no theorem here is numbered as if the gap were closed.

**Verification.** `lake build BookProof.Sirk.ChapterSpectralSplitting` → `(8068 jobs)`; `#print
axioms` on the five named theorems gives `[propext, Classical.choice, Quot.sound]`; no `sorry`, no
new axiom, no line above 100 code points.

### The spectrum union is a factorization, not a spectral theorem (2026-11-13p)

Track A. The `13o` section moved the separation input of the certificate down to a bound on
the deflated operator `A ∘ Q`, but the reduction had one unchecked step:
`spectrum A ⊆ spectrum (A ∘ Q) ∪ {l}`. mathlib has no block-spectrum lemma for a
complemented invariant subspace of a bounded operator on an abstract Hilbert space. It turns
out one is not needed — the union follows from the same two algebraic facts the `13o` layer
already established, `A = l • P + A ∘ Q` and `(A ∘ Q) ∘ P = 0`.

**The factorization.** For `t ≠ 0`,

`t • 1 − A = (t • 1 − A ∘ Q) * (1 − (l/t) • P)`

(`sub_smul_one_eq_mul`): the product expands to `t • 1 − (l/t)·t • P − A ∘ Q + (A ∘ Q) ∘ P · (l/t)`,
the last term vanishes, and `t · (l/t) = l` turns the middle one into `l • P`.

**The rank-one factor.** `1 − a • P` is a unit for every idempotent `P` and `a ≠ 1`, with
inverse `1 + (a/(1−a)) • P`: pointwise the two products are `1 + (−a + (b − a b)) • P` and
`1 + (−a + (b − b a)) • P` at `b = a/(1−a)`, and both coefficients vanish
(`isUnit_one_sub_smul_of_mul_self`). So a point `t` in the resolvent of the deflation with
`t ≠ l` lies in the resolvent of `A`.

**The point `t = 0`.** It is never in the resolvent of the deflation: `(A ∘ Q) y = 0` with
`y ≠ 0`, so a unit would carry `y` to `0` and back to a nonzero vector.

Together: `spectrum_subset_union_deflated`, stated for **any** bounded `A` with
`A y = l • y`. Self-adjointness is genuinely unused — it entered `13o` through the invariance
of `yᗮ`, which this argument does not need — so the hypothesis was dropped rather than
carried unused.

**What this buys.** `spectralSeparation_of_complementBound` is proved:
`(∀ t ∈ spectrum ℝ (A ∘ Q), b ≤ t)` plus `l ≤ b` gives `SpectralSeparation A l b`. And
`ChapterResolventTransfer.sirk_reflected_gap_certificate_of_deflated` is the `13m`
certificate with `hsep` replaced by that hypothesis, the eigenvalue equation of `A'` coming
from `resolvent_reflection_eigenvector`.

**What it does not buy** (corrected by the `13q` section, which see): the bridge from the *form*
bound of the `13o` section to a *spectrum* bound. The bridge itself already exists —
`ChapterSirkRitzSpectrum.le_rayleigh_iff_le_spectrum` is exactly "form bound ⟺ spectrum bound"
for a self-adjoint operator — but it does not compose with the deflation, because `A ∘ Q` kills
`y` and therefore always has `0` in its spectrum. So the certificate's input is not "strictly
weaker than `hsep`"; it is degenerate for a positive gap.

**Verification.** Both modules build with no warning and no line above 100 code points;
`#print axioms` on the seven new declarations and on
`sirk_reflected_gap_certificate_of_deflated` gives `[propext, Classical.choice, Quot.sound]`;
`lake build BookProof` is green at 9004 jobs.

### The deflation cannot carry a positive gap (2026-11-13q)

Track A, correction of `13o`/`13p`. Those sections reduced the separation input of the
reflected-gap certificate to a bound on the spectrum of the deflated operator, and called that
input "strictly weaker than `hsep`". It is not, and the reason is one line.

**The obstruction.** `A ∘ Q` annihilates the certified eigenvector: `(A ∘ Q) y = 0` with
`y ≠ 0`. Hence `0 ∈ spectrum ℝ (A ∘ Q)` — `zero_mem_spectrum_deflated`: if `A ∘ Q` were a unit,
`u.inv (u y) = u.inv 0` would give `y = 0`. So any bound "every spectral point of `A ∘ Q` is
`≥ b`" forces `b ≤ 0` (`le_zero_of_spectrum_ge_deflated`), and `λ' ≤ b` then leaves
`λ' = b = 0`: the certificate's deflated form is satisfiable only in the vacuum case `e = 0`.
It is kept as a theorem because the reduction is correct and reusable, but it is not promoted
to the primary certificate — making a vacuously-instantiated statement primary would be worse
than leaving `hsep` stated.

**The misdiagnosis in `13p`.** That section named min–max at `k = 1` as the missing step from a
form bound to a spectrum bound. Wrong on both counts. The form-to-spectrum implication for a
self-adjoint operator is `ChapterSirkRitzSpectrum.le_rayleigh_iff_le_spectrum`, already proved,
and it is a *bottom*-level statement (`k = 0`) — exactly what a bottom-edge certificate needs.
What blocks the reduction is the object, not the level: `A ∘ Q` is the compression of `A` to
`yᗮ` extended by `0` on `ℂ ∙ y`, and the extended `0` is a genuine spectral point that no
hypothesis on the deflation can remove.

**Where the form bound actually belongs.** On the compression `A'|yᗮ : yᗮ →L[ℂ] yᗮ`, for which
`le_rayleigh_iff_le_spectrum` would apply verbatim once its spectrum is related to `A'`'s. The
remaining work is therefore: build that operator, prove
`spectrum A' ⊆ spectrum (A'|yᗮ) ∪ {λ'}` (a block decomposition on the summand, not on all of
`F`), and run Temple on it. Nothing in `13o`/`13p` is wasted — the union and the rank-one
linear algebra are correct — but the certificate's input cannot come from the deflation.

**Verification.** Both modules build with no warning and no line above 100 code points;
`#print axioms` on `zero_mem_spectrum_deflated` and `le_zero_of_spectrum_ge_deflated` gives
`[propext, Classical.choice, Quot.sound]`; `lake build BookProof` is green at 9004 jobs.


### The compression carries the gap the deflation could not (2026-11-13r)

Track A, the step `13q` named as the remaining route. That section ended with the compression
`A'|yᗮ : yᗮ →L[ℂ] yᗮ` as the object a positive gap has to be read off, since the deflation
`A' ∘ Q` carries a spurious `0` that no hypothesis removes. This section supplies that object
and its block spectrum.

**The operator.** `SpectralSplitting.compressed A hA hy : yᗮ →L[ℂ] yᗮ` is `z ↦ A z`, i.e.
`A ∘ subtypeL` codomain-restricted along `mapsTo_orthogonal` — a self-adjoint `A` with
`A y = lam • y` maps `yᗮ` into itself. `compressed_apply_coe` records that the underlying vector
is `A z`. Moving between `F` and the subspace uses `complementProjectionCod y : F →L[ℂ] yᗮ`
(the complement projection with restricted codomain) and the inclusion `sub : yᗮ →L[ℂ] F`, with
`Q̃ ∘ sub = 1` (`complementProjectionCod_comp_subtype`) and `sub ∘ Q̃ = Q`
(`subtype_comp_complementProjectionCod`).

**The block decomposition and the block spectrum.** `eq_smul_eigenProjection_add_compressed`
gives `A = lam • P + sub ∘ compressed ∘ Q̃`, which is `13o`'s `A = lam • P + A ∘ Q` with the
deflation replaced by the compression. `spectrum_subset_union_compressed` then gives

  `spectrum ℝ A ⊆ spectrum ℝ (compressed A hA hy) ∪ {(lam : ℝ)}`,

under `y ≠ 0`, self-adjointness and `A y = (lam : ℂ) • y` only. The proof is elementary: for
`t ≠ lam` the operator `A − t` is the block diagonal `(lam − t) • P + sub ∘ (C − t) ∘ Q̃`, the
cross terms vanish (`P ∘ sub = 0`, `Q̃ ∘ P = 0`) and `Q̃ ∘ sub = 1` makes the two blocks
compose to the identity, so
`(lam − t)⁻¹ • P + sub ∘ (C − t)⁻¹ ∘ Q̃` is a two-sided inverse of `A − t`. The block product
under `g ∘ f = 1` is factored out as `comp_sub_comp_mul`.

**What it does and does not do.** A form bound on `yᗮ` now moves to the spectrum of
`compressed`, where `le_rayleigh_iff_le_spectrum` is a bottom-level statement — the input
`13o`'s `spectralSeparation_of_complementBound` asks for, without the spurious `0` that made
the deflated version degenerate in `13q`. The certificate itself is unchanged:
`sirk_reflected_gap_certificate` still takes `hsep`, and the remaining step is the wrapper
turning a compression-form bound plus this union into `SpectralSeparation`, then promoting that
wrapper to primary.

**Prior art checked before building.** Mathlib exposes no spectrum for an operator restricted
to a submodule: there is no `Submodule.spectrum`, no
`ContinuousLinearMap.spectrum_restrict` and no `spectrum.subset_restrict`, and there is no
block-product spectrum either (`spectrum.prod` does not exist), so the union cannot be
assembled from library pieces.  What *is* available, and what the construction uses, is the
transport layer — `Submodule.subtypeL`, `ContinuousLinearMap.codRestrict`,
`Submodule.starProjection`, and the generic `spectrum.mem_iff` interface — rather than any
spectral statement.  The nearest structural analogue,
`Subalgebra.spectrum_sUnion_connectedComponentIn`, is spectral permanence for a closed
*subalgebra* and does not apply: the compression is not the image of `A` under an algebra map,
since the inclusion is not multiplicative and `A` itself does not kill the line.

**Verification.** The module builds with no warning and no line above 100 code points;
`#print axioms` on the thirteen new declarations gives `[propext, Classical.choice,
Quot.sound]` for each; `lake build BookProof` is green at 9004 jobs.


### `hsep` is derived from a form bound on the compression (2026-11-13s)

Track A, closing the loop `13o`–`13r`. `13o` moved the separation input of the reflected-gap
certificate to the complement of the certified eigenvector, `13p` proved the spectrum union the
reduction needs, `13q` showed the deflated form of the input is degenerate, `13r` built the
compression. This section uses the compression to *derive* the separation.

**The separation lemma.** `SpectralSplitting.spectralSeparation_of_compressionBound`: from
`y ≠ 0`, `A y = (l : ℂ) • y`, `l ≤ b` and the form bound
`b ‖z‖² ≤ re ⟪z, compressed A hA hy z⟫` for every `z ∈ yᗮ`, conclude
`SpectralSeparation A l b`. The composition is the one `13q` identified: the compression is
self-adjoint (`isSelfAdjoint_compressed`, proved by coercing to `F` where `A` is symmetric),
`yᗮ` is closed hence complete so `le_rayleigh_iff_le_spectrum` applies on the subspace and
turns the form bound into `b ≤ μ` on `spectrum ℝ (compressed)`; then
`spectrum_subset_union_compressed` sends each `t ∈ spectrum ℝ A` to the compression or to the
singleton `{l}`.

**The certificate.** `sirk_reflected_gap_certificate_of_compression` **replaces**
`sirk_reflected_gap_certificate_of_deflated`, which is removed: that one took a spectrum bound
on `A' ∘ Q`, and `13q` showed such a bound forces `b ≤ 0`. The new input is

  `b ‖z‖² ≤ re ⟪z, A' z⟫` for every `z ∈ yᗮ`, with `A' = γ⁻¹ • 1 − R`,

plus `λ' ≤ b`; the `E`-level bound converts to the subspace-level one by
`Submodule.coe_norm`, `Submodule.coe_inner` and `compressed_apply_coe`. The conclusion is
unchanged, the input is now satisfiable with `b > 0`. `sirk_reflected_gap_certificate` keeps
taking `hsep` as the general-purpose form; the compression certificate is its derived special
case.

**What remains.** The complement form bound itself — the statement that the complement of the
certified eigenvector has nothing below `b` — is still an input a finite computation must
supply (Temple/Lanczos on the compression, or a Sobolev-type estimate). The *reduction* is
closed: no spurious `0`, no min–max at level `k ≥ 1`, no spectral theorem.

**Verification.** Both modules build with no warning and no line above 100 code points;
`#print axioms` on `isSelfAdjoint_compressed`, `spectralSeparation_of_compressionBound` and
`sirk_reflected_gap_certificate_of_compression` gives `[propext, Classical.choice,
Quot.sound]`; no `sorry`; no remaining occurrence of `sirk_reflected_gap_certificate_of_deflated`
in `BookProof/`; `lake build BookProof` is green at 9004 jobs.


### The form bound from a measurement, and what cannot give it (2026-11-13t)

Track A, following `13s`. The form bound `b ‖z‖² ≤ re ⟪z, compressed z⟫` on `yᗮ` was left as
an input; this section settles where it can come from.

**Residual data cannot supply it.** `ChapterTempleSeparationNecessary.separation_necessary`
exhibits, for every `M`, a self-adjoint operator on a two-dimensional space and a unit trial
vector with Rayleigh quotient and residual both `0` while the spectrum reaches `-M`. So "the
residual bounds the complement spectrum" is false, not merely unproved.

**Galerkin quotients cannot supply it, but they obey it.** `le_minmaxLevel_of_formBound`
(`ChapterSirkRitzMinMax`): `c ‖x‖² ≤ rayleighVal T x` for all `x` implies `c ≤ minmaxLevel T k`
for every `k` with a nonempty value set. At `T = compressed A hA hy` the separation says `b`
lies below *every* Courant–Fischer level of the compression. The converse fails structurally:
the Ritz levels are upper bounds (`minmaxLevel_le_minmaxLevelIn`), so a finite Galerkin
computation can refute the bound by exhibiting a trial vector below `b`, never establish it;
`galerkin_minmaxLevel_tendsto` gives convergence from above.

**What works: an operator-norm measurement.** `formBound_of_norm_sub_le`: if
`‖T - c • 1‖ ≤ c - b` then `b ‖z‖² ≤ re ⟪z, T z⟫` for every `z`, since
`re ⟪z, (T - c•1) z⟫ ≥ -‖T - c•1‖ ‖z‖²`. Restricting to `yᗮ` is
`formBound_compressed_of_norm_le`, and `spectralSeparation_of_norm_le` composes it with `13s`,
leaving no spectral hypothesis about the complement. This is the SIRK-shaped input: the
measured quantity is the numerical-range/flow distance of `A'` from a scalar.

**Worked instance** (section 12 of the chapter): on `EuclideanSpace ℂ (Fin 2)`,
`A = 2 • 1 + 3 • P` is `diag (5, 2)` in the `(vTrial, vOther)` basis. `vOther` has eigenvalue
`2`, the compression has eigenvalue `5`, and `norm_num` checks `3 ≤ 5` on the complement
(`bound_on_complement`) and `3 ≰ 2` off it (`fails_off_complement`).

**Verification.** Both modules build with no warning and no line above 100 code points;
`#print axioms` on the five new theorems gives `[propext, Classical.choice, Quot.sound]`; no
`sorry`; `lake build BookProof` is green at 9004 jobs.


### The shift-invert bound feeds the certificate (2026-11-13u)

Track A, following `13t`. That section reduced the separation to `‖A' - c • 1‖ ≤ c - b` but left
the measurement unconnected to SIRK data; this one connects it.

**The distance is `‖R‖`.** With `A' = γ⁻¹ • 1 − R`, `reflected_sub_smul_one` proves
`(A' - γ⁻¹ • 1) = -R`, so `reflected_norm_sub_smul_one_le` turns any `‖R‖ ≤ ρ` into
`‖A' - γ⁻¹ • 1‖ ≤ ρ` — a number about the operator the algorithm applies, with no spectral
hypothesis anywhere.

**What the existing bound gives.** `IsShiftInvert.opNorm_le` (`‖R‖ ≤ γ⁻¹` for positive `A`) is
the per-system flow bound; via `reflected_norm_sub_smul_one_le_inv` it gives the `b = 0` endpoint.
A positive `b` needs the strict bound `‖R‖ ≤ γ⁻¹ - b` — a quantitative gap statement, since
`‖R‖ = (e + γ)⁻¹` at the bottom edge and `γ⁻¹ - (e + γ)⁻¹ = resolventEdge γ e`. The generic bound
cannot supply it.

**End to end.** `sirk_reflected_gap_certificate_of_shiftInvertNorm`: same conclusion as
`sirk_reflected_gap_certificate` (eigenvector identity, residual bound, Temple band,
`γ² λ' ≤ e`), with `hsep` derived from `‖R‖ ≤ γ⁻¹ - b` through
`reflected_norm_sub_smul_one_le` → `spectralSeparation_of_norm_le` → the certificate. Neither the
`13s` form bound nor the `13t` norm hypothesis remains as an input.

**The finite side, with numbers.** `galerkin_refutes_level_six`: in the `diag (5, 2)` instance the
Galerkin vector `vTrial` has Rayleigh quotient `5`, so `b = 6` fails there (`6 > 5`) — a finite
trial vector refutes a level and cannot establish one.

**Verification.** Both modules build with no warning and no line above 100 code points;
`#print axioms` on the six new theorems gives `[propext, Classical.choice, Quot.sound]`; no
`sorry`; `lake build BookProof` is green at 9004 jobs.


### The bottom edge makes the level positive (2026-11-13v)

Track A, continuing `13u`. That section left one quantity unconnected: the level `b`. This one
derives it from the ground-state energy, so `b` stops being a free parameter and is strictly
positive whenever the edge is.

**The strict per-system bound.** `norm_shiftMap_ge_edge` is `norm_shiftMap_ge` with the edge added
on both sides: if `e * ‖x‖² ≤ quadForm A x` on the domain of `A`, then
`‖(A + γ)x‖ ≥ (e + γ)‖x‖`. `IsShiftInvert.norm_apply_le_edge` and `IsShiftInvert.opNorm_le_edge`
turn that into `‖R u‖ ≤ (e + γ)⁻¹ ‖u‖` and `‖R‖ ≤ (e + γ)⁻¹`, strictly below `γ⁻¹` for `e > 0` —
the strict case `13u` recorded positivity cannot reach. The hypothesis is not free: it *is* the
bottom edge, the quantity a mass-gap claim would certify. What the route gains is that no separate
spectral statement about `yᗮ` is needed.

**The level is the reflected edge.** `inv_sub_inv_eq_resolventEdge` and `sub_resolventEdge_eq_inv`
identify `γ⁻¹ - (e + γ)⁻¹` with `resolventEdge γ e` in both directions, so the strict bound *is*
the norm hypothesis `‖R‖ ≤ γ⁻¹ - b` at `b = resolventEdge γ e`; `resolventEdge_pos` records that
`e > 0` makes that level positive, and `shiftInvert_opNorm_le_of_bottom` packages
`‖R‖ ≤ γ⁻¹ - resolventEdge γ e`.

**End to end, at a positive level.** `sirk_reflected_gap_certificate_of_bottomEdge` is
`sirk_reflected_gap_certificate` with `hsep` derived and with `b = resolventEdge γ e`; the one
extra input is the lower bound `e ‖x‖² ≤ re ⟪x, A x⟫` on the domain.

**The two-sided Temple band.** `sirk_reflected_temple_band_of_shiftInvertNorm` adds the
Rayleigh–Ritz half the one-sided statement omits: Temple's lower bound together with
`sInf_spectrum_le_rayleigh` encloses `sInf (spectrum ℝ A')` in `Set.Icc (θ - ε²/(b-θ)) θ`, where
`θ = rayleigh A' (V yy)` and `ε = resid A' (V yy) ≤ sirkBound C Dmin h 1 m` is bounded by the SIRK
operator-norm error, and `γ² λ' ≤ e` transfers the edge back. The separation also pins the edge
down: every spectral point is `λ'` or at least `b`, so `sInf (spectrum ℝ A') = resolventEdge γ e` —
the infimum is computed from the finite data, not assumed.
`sirk_reflected_temple_band_of_bottomEdge` specialises the level to `resolventEdge γ e`.

**The arithmetic on `diag (5, 2)`.** `diag52_bottomEdge_arithmetic`: with `γ = 1`, bottom edge `2`
and complement level `5`, the strict bound is `(2 + 1)⁻¹ = 1/3`, the level is
`1 - 1/3 = 2/3 = resolventEdge 1 2 > 0`, the reflected values are `2/3` and `5/6`, and their
difference `1/6` equals `resolventEdge_sub`'s `(5 - 2)/((2 + 1)(5 + 1))` — the level sits strictly
below the reflected trial value by exactly the transferred gap.

**Verification.** `lake build BookProof.Sirk.ChapterHashimotoShiftInvert`,
`BookProof.Sirk.ChapterResolventTransfer` and `BookProof` succeed with no warning and no line above
100 code points; `#print axioms` on all twelve new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`; `lake build BookProof` is green at 9004
jobs.

### Either input, one certificate; and the band in the table (2026-11-13w)

Track A, continuing `13v`, which ran on the bottom edge `e`. Three follow-ups: merge the two
spectral inputs into one certificate, put the two-sided band into the per-coupling gap table, and
settle whether the bottom edge can after all be manufactured from what a finite computation has.

**One type for two inputs.** `ReflectedSeparationSource A γ R e y : ℝ → Prop` has two
constructors. `ofBottomEdge` carries a lower bound `e ‖x‖² ≤ re ⟪x, A x⟫` on the domain and
certifies the level `resolventEdge γ e`; `ofCompression` carries the form bound
`b ‖z‖² ≤ re ⟪z, A' z⟫` on `yᗮ` and certifies its own `b`. `spectralSeparation_of_source`
dispatches: the first branch through `shiftInvert_opNorm_le_of_bottom` and the norm route, the
second through `spectralSeparation_of_compressionBound`. Both land in the same
`SpectralSeparation A' (resolventEdge γ e) b`, so `sirk_reflected_gap_certificate_of_source` is the
single certificate that consumes either. Neither input implies the other: the edge is global data
about `A`, the compression bound is data about `A'|yᗮ`.

**The band becomes a table row.** `ReflectedBandRow` carries `(g, γ > 0, lo, hi, lo ≤ hi)` and
`ReflectedBandRow.ofTemple` builds it from exactly the emitted band, `lo = θ - ε²/(b-θ)`,
`hi = θ`. `reflected_band_table` then states, per coupling, both `λ' ∈ Set.Icc lo hi` and the
transferred `γ² lo ≤ e`, and `reflected_band_row_positive` draws the consequence the lower-endpoint
table could not: if `0 < lo` then the coupling's edge is strictly positive. The honest limit is
recorded in the theorem's docstring — `gap_transfer` is one-sided, so `hi` bounds `λ'` and not `e`;
an upper bound on `e` needs a separate bound on the shifted eigenvalues, which no band on `λ'`
supplies.

**The bottom edge is not finite data.** `A2` is positive (`A2_inner_re_nonneg`:
`re ⟪x, A2 x⟫ = 2‖x‖² + 3 normSq ⟪vTrial, x⟫`) and `vTrial` is a unit eigenvector with eigenvalue
`5`, yet `5 ‖x‖² ≤ re ⟪x, A2 x⟫` fails at `vOther`, where the form is `2`
(`bottomEdge_not_implied_by_positivity`). So positivity plus a certified eigenvector is not the
bottom edge: an eigenvector pins one point of the spectrum, the edge is its infimum. Positivity
alone yields `e = 0`, i.e. the `b = 0` endpoint of the generic route. The hypothesis therefore
remains an input — of the same kind as the certified gap it feeds, not something smaller.

**Verification.**  `BookProof.Sirk.ChapterHashimotoShiftInvert` is unchanged;
`ChapterSpectralSplitting`, `ChapterResolventTransfer` and `ChapterSirkGapTable` build with no
warning and no line above 100 code points; `#print axioms` on the six new theorems gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`; `lake build BookProof` is green at 9004
jobs.

### The gap's upper end, a recorded row, and why the tag is needed (2026-11-13x)

Track A, closing out `13w`. Three loose ends: the band's upper end, a row with real data, and what
exactly the source type's constructor tag buys.

**The upper end.** `gap_transfer` is one-sided because `resolventEdge_sub` is an *identity*,
`λ'₁ - λ'₀ = (e₁ - e₀)/((e₀ + γ)(e₁ + γ))`; the gap is the reflected gap times the two shifted
eigenvalues. `edge_sub_le_of_upperBounds` turns that into
`e₁ - e₀ ≤ (λ'₁ - λ'₀)(E₀ + γ)(E₁ + γ)` given `e_i ≤ E_i`, and
`gap_interval_of_reflected_bands` combines both halves:
`γ²(lo₁ - hi₀) ≤ e₁ - e₀ ≤ (hi₁ - lo₀)(E₀ + γ)(E₁ + γ)`. So a reflected band's `hi` does reach an
upper bound on `e` — at the price of one further input, the upper bounds `E_i` on the two edges.
That price is not removable: the factor `(e₀ + γ)(e₁ + γ)` depends on `e`, and no band on `λ'`
determines it.

**A row with data.** `qcdG2M4BandRow γ hγ` puts the recorded `g = 2`, `m = 4` solve into the
reflected table: its band is the ledger's window (`qcdG2M4BandRow_band`: `Set.Icc 1.932 2.043`) and
`qcdG2M4BandRow_positive` reads a strictly positive gap off it. Two honest limits are in the
docstrings: the ledger stores the window and not `(θ, ε)`, so the row is transcribed rather than
rebuilt by `ofTemple`; and the entry records no shift, so the row is parametric in `γ > 0` instead
of inventing one.

**Why the tag.** `compressionInput_holds_wholeSpaceInput_fails`: on `diag (5, 2)` with `vOther` the
eigenvector of eigenvalue `2`, the level `3` satisfies the complement form bound (at `vTrial` the
form is `5`, and `inner_trial_other` puts `vTrial` in `vOtherᗮ`) and fails the whole-space bound (at
`vOther` the form is `2`). The docstring is explicit about what that does *not* say: the two
certificates are not logically independent, since a separation on `A'` makes `λ'` the bottom of the
reflected spectrum; what fails is interchangeability of the *hypotheses* at one numeric level. That
is why `ReflectedSeparationSource` tags its constructor instead of collapsing both to a single
inequality.

**Verification.** `ChapterResolventTransfer`, `ChapterSpectralSplitting` and `ChapterSirkGapTable`
build with no warning and no line above 100 code points; `#print axioms` on the five new
declarations gives `[propext, Classical.choice, Quot.sound]`; no `sorry`; `lake build BookProof` is
green at 9004 jobs.

### The two-sided interval, checked on the instance (2026-11-13y)

Track A. `13x` stated `gap_interval_of_reflected_bands`; this entry evaluates it on the running
`diag (5, 2)` instance so the arithmetic is checked rather than asserted.

`diag52_gap_interval` applies the theorem with `γ = 1`, edges `e₀ = 2` (`A2_other`) and `e₁ = 5`
(`A2_trial`), the degenerate bands at the exact reflected edges (`resolventEdge 1 2 = 2/3`,
`resolventEdge 1 5 = 5/6`) and the edges as their own upper bounds (`E₀ = 2`, `E₁ = 5`), then reads
off both ends:

* lower: `1² · (5/6 − 2/3) = 1/6 ≤ 3 = e₁ − e₀` — the `γ²`-scaled half, deliberately lossy (it must
  hold for every band, since the transfer only sees the endpoints);
* upper: `3 ≤ (1/6)((2 + 1)(5 + 1)) = 3` — *tight*, because both the bands and the `E`'s are exact
  here, which is also why the degenerate bands are legitimate for this instance and not for a real
  solve (where they would be the Temple bands of `13v`).

**Verification.** `lake build BookProof.Sirk.ChapterResolventTransfer` succeeds with no warning and no
line above 100 code points; `#print axioms diag52_gap_interval` gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`; `lake build BookProof` is green at 9004 jobs.

### One table theorem, two row kinds (2026-11-13z)

Track A. The gap table held two unrelated row types: `CouplingCertificate` (a T11 solve window) and
`ReflectedBandRow` (a reflected Temple band). This entry gives them one interface, so a single
theorem consumes either.

**The row type.** `CertificateRow` is `ofSolve c` or `ofBand r`, with projections `g`, `lo`, `hi`, and
— the piece that makes one statement possible — `scale`: `1` for a solve row, whose window is already
in gap units, and `γ²` for a band row, whose lower end transfers through `gap_transfer`. Its
`Certifies x v` is what each kind can honestly claim: `c.lo ≤ v` for a solve row, `γ² lo ≤ v` for a
band row. `CertificateRow.scale_mul_lo_le` turns either into `scale * lo ≤ v`.

**The two supplies.** `certifies_of_solve` builds the solve case from the two sector enclosures (as
`certified_gap_table` does), `certifies_of_band` builds the band case from band membership plus the
one-sided transfer. So each route feeds the same `Certifies`, from its own data.

**The one theorem.** `certified_gap_table_unified` consumes a `Fin n`-family of either kind and
concludes `scale * lo ≤ val` per row. `certified_gap_table_of_unified` recovers the T11 lower bound as
its solve-only case, which is the consistency check that the unification lost nothing on the rows the
old theorem covered.

**The missing half is deliberate.** There is no unified upper end, and the docstring says why: for a
solve row `hi` bounds the gap, but for a band row `hi` bounds the *reflected* edge; turning that into
an upper bound on the edge needs the `E`'s of `gap_interval_of_reflected_bands`. A single `hi`
combining both would be a distinct claim, not a unification — so it is not made.

**Verification.** `ChapterSirkGapTable` builds with no warning and no line above 100 code points;
`#print axioms` on the five new declarations gives `[propext, Classical.choice, Quot.sound]`; no
`sorry`; `lake build BookProof` is green at 9004 jobs.

### The enclosure closes, at a rate (2026-11-13aa)

Track A. Sections 10–16 fixed a band around the reflected edge `λ'` at each order `m`. This entry
states the limit those per-order certificates are usually asked for, together with the rate.

**The width.** `templeBandWidth θ ε b m = ε m ^ 2 / (b - θ m)` is the width `ε²/(b − θ)` of the
Temple band `ReflectedBandRow.ofTemple` carries, written as a function of the order.
`templeBandWidth_le` bounds it by `ε²/δ` whenever `θ m ≤ b − δ`, because the denominator is never
below `δ`; the width therefore inherits the *square* of the residual, not the residual itself.

**Two convergence steps.** `templeBandWidth_tendsto_zero` squeezes the widths between `0` and
`ε²/δ`, so `ε m → 0` gives `templeBandWidth → 0`. `band_closes_of_width_tendsto_zero` then takes a
nested `λ ∈ [lo m, hi m]` with `hi m − lo m → 0` and concludes `lo → λ` and `hi → λ`: the intervals
shrink *onto* the edge. That second step is the one that says the enclosure closes rather than
merely tightens, and it is stated for sequences only — no operator appears in it.

**Where the residual comes from.** `reflected_band_closes_of_sirk` does not assume `ε → 0`. From the
SIRK data (`V`, `psiB`, `V†V = 1`, the eigenpair `psiB (y m) = μ m • y m`, normalised
`‖V (y m)‖ = 1`) and the operator-norm bound `‖R − sirkApprox V psiB‖ ≤ sirkBound C Dmin h 1 m`, it
extracts `resid ≤ sirkBound …` at each order via `sirk_resid_reflection_le` and hands the bound to
`sirk_error_decay_exponential`. The widths then vanish like `e^{−2hm}/δ` and both ends of the band
converge to `λ'`.

**What stays an input.** The `δ`-separation `θ m ≤ b − δ` for one fixed `δ > 0`. No rate replaces
it: if the Rayleigh quotients approach `b` the denominator `b − θ m` degenerates and the bound says
nothing at all — the same requirement as `b = resolventEdge γ e > 0` in §10. The hypothesis is kept
visible in the statements rather than folded into the limit.

**Verification.** `ChapterResolventTransfer` builds with no warning and no line above 100 code
points; `lake build BookProof` is green at 9004 jobs; `#print axioms` on the five new
declarations gives `[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The interaction as a convergent expansion of the weight (2026-11-16c)

The 2026-11-16a statement covers one factorized weight. Nothing in its proof uses that there is
only one term, so a nonnegative *series* of them is covered too:

* `intStateSum ν g = ∑' i, intState ν (g i)`: the mixture state, of density
  `ρ(z) = ∑' i, (g i) z₁ * (g i) z₂`;
* `intStateSum_univ`: its mass is `∑' i, ∫⁻ ρᵢ`, so it is not a probability measure;
* `intStateSum_reflectionPositive`: `0 ≤ ∫ z, F z.2 * F z.1 ∂(intStateSum ν g)` when each
  `g i` is bounded by `D i` and `∑' i, C² Dᵢ²` converges — the exact condition that makes the
  total form finite, which is where `lintegral_sum_measure` and `integral_sum_measure` enter.

The density of the mixture need not be bounded (the `D i` grow), so this is an unbounded `V₊`
written as a sum of bounded pieces. It is **not** a general interaction: the weight must
decompose into matched factorized pairs, so a density outside the cone generated by the `g₁g₂`,
and the `L²` closure of the positive-time algebra, remain open.

**Verification.** `lake build BookProof.OSReconstruction.HalfSpaceInteractingReflectionPositivity`
and `lake build Book.EuclideanMomentHierarchy` succeed with no warning from either file and no line
above 100 code points; `lake build Work.EuclideanMomentAudit` audits 105 declarations, all
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The gap is an edge difference, and the limit is the edge (2026-11-13ab)

Track A. Section 17 left the `δ` in `θ m ≤ b − δ` free and stated the closure as a limit of
sequences. This entry derives that `δ` where it can be derived, and states the limit as the edge.

**The derived `δ`.** Taking the level at the next reflected edge, `b = resolventEdge γ e₁`, the
denominator becomes `resolventEdge γ e₁ - resolventEdge γ e₀` — nothing left to choose.
`resolventEdge_gap_pos` gets its positivity from `resolventEdge_strictMonoOn` (the edges order once
`0 ≤ e₀ < e₁`), and `templeBandWidth_le_edgeGap` feeds that to `templeBandWidth_le`.

**The price.** The hypothesis is `θ m ≤ resolventEdge γ e₀`, while Rayleigh–Ritz only gives `θ` at
or above the bottom edge — so the derived-`δ` form holds exactly when the Rayleigh quotient is
pinned at the edge, the degenerate case again. A trial vector strictly inside `(λ', b)` still needs
§17's per-order hypothesis. The docstrings say so instead of letting the theorem look unconditional.

**The `diag (5, 2)` numbers.** `diag52_edgeGap` evaluates the gap:
`resolventEdge 1 5 - resolventEdge 1 2 = 1/6`. With residuals `2^{-m}`, `diag52_bandWidth_le` gives
`width ≤ 6 · 4^{-m}` — the `6` is the reciprocal of the edge gap — and `diag52_bandWidth_closes`
sends it to `0`; `diag52_band_ends_converge` closes `[2/3 - 6·4^{-m}, 2/3]` at both ends. As with
§13's degenerate bands this is arithmetic on the bound: `θ = λ'` with a nonzero residual is not
attained by a non-eigenvector, and what the instance checks is the constant.

**The limit is the edge.** `sInf_range_eq_of_tendsto` and `sSup_range_eq_of_tendsto` are the
order-theoretic counterparts of the convergences (infimum of the upper ends, supremum of the lower
ends, both `λ`), and `band_limit_is_edge` packs them: `sSup (range lo) = λ` and
`sInf (range hi) = λ`, so `⋂ m, [lo m, hi m]` is the point `{λ'}` — read at the level of the two
number families, not of `Set.iInter`.

**Verification.** `ChapterResolventTransfer` builds with no warning and no line above 100 code
points; `lake build BookProof` is green at 9004 jobs; `#print axioms` on the nine new declarations
gives `[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The per-order gap, and a level equal to the edge carries nothing (2026-11-13ac)

Track A. Section 18 removed the freedom in `δ` but kept `θ m ≤ λ'`, which Rayleigh–Ritz forces to
`θ m = λ'`. Section 19 drops that too: the quotients may sit strictly inside `(λ', b)` and converge
to `λ'`, and the isolated eigenvalue `λ' < b` supplies the gap.

**The per-order gap.** `eventually_half_gap_le`: `θ → l` and `l < b` give `b - θ m ≥ (b - l)/2`
from some order on. `templeBandWidth_le_half_gap` turns that into
`width ≤ ε m²/((b-l)/2) = 2 ε m²/(b-l)`, and `templeBandWidth_tendsto_zero_of_tendsto` concludes
`width → 0` from `ε → 0` alone. The gap `δ m = b - θ m` is defined by the data; no `δ` is chosen and
no per-order hypothesis on `θ` is asked for.

**On the data.** `reflected_band_closes_of_sirk_of_tendsto` is §17's theorem with `hgap` replaced by
`resolventEdge γ e < b` plus convergence of the Rayleigh quotients to the edge; the residual bound
is still `sirk_resid_reflection_le`. `reflected_band_closes_at_nextEdge` takes the level at the next
edge, where `resolventEdge_gap_pos` gives `λ' < b` — §18's setting without the pinning. On
`diag (5, 2)`, `diag52_band_closes_nonDegenerate` runs `θ m = 2/3 + 2^{-m}`, strictly inside
`(2/3, 5/6)` at every order.

**The audit of §10.** `sirk_reflected_gap_certificate_of_bottomEdge` sets `b = resolventEdge γ e`,
and §10 proves `sInf (spectrum ℝ A') = resolventEdge γ e`; the hypothesis `θ < b` then reads
`θ < sInf`, which contradicts Rayleigh–Ritz, so the theorem is vacuous as an implication.
`not_rayleigh_lt_sInf` is the general statement, and the §10 docstring now names what survives: the
separation at the edge and `‖R‖ ≤ γ⁻¹ - λ'`. The general two-parameter theorem is not affected;
only its bottom-edge instantiation is.

**Verification.** `ChapterResolventTransfer` builds with no warning and no line above 100 code
points; `#print axioms` on the seven new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The quotient reaches the edge (2026-11-13ad)

Track A. §19 left two inputs on the table: convergence of the Rayleigh quotients to the bottom
edge, and a level strictly above it. Both are now derived, and §10's bottom-edge band gets a
non-vacuous replacement at the second reflected edge.

**The squeeze.** `rayleigh_tendsto_sInf` (`ChapterRitzCertificate`): Rayleigh–Ritz bounds the edge
from above by `θ m`, Temple bounds it from below by `θ m − ε m²/(b − θ m)`, and `θ m ≤ b − δ`
turns the subtracted term into `ε m²/δ → 0`. Hence `θ m → sInf (spectrum ℝ A)` from vanishing
residuals plus one fixed distance to the level. `temple_band_eventually_mem` is the companion: at a
level strictly above the edge, `θ m < b` holds eventually, so the band `[θ − ε²/(b−θ), θ]`
encloses the edge from some order on.

**Derived for SIRK.** `reflected_resid_tendsto_zero` is the residual limit for
`A' = γ⁻¹ • 1 − R` (`sirk_resid_reflection_le` pointwise, `sirk_error_decay_exponential` in the
limit). `reflected_rayleigh_tendsto_edge` applies the squeeze on `A'` and rewrites `sInf` to
`resolventEdge γ e`, so `hθ` in §19 is not data. `reflected_band_closes_of_sirk_of_resid` composes
it with the convergence-form width theorem: the widths vanish with no hypothesis on `θ`, the
strictness `λ' < b` coming from Rayleigh–Ritz and `θ m ≤ b − δ`.

**Second edge.** `secondEdge_lt_level` gives `resolventEdge γ e₀ < resolventEdge γ e₁` for
`0 ≤ e₀ < e₁`. `reflected_band_closes_at_secondEdge` runs the band at `b = resolventEdge γ e₁`
and proves both halves — widths → 0 and `∀ᶠ m`, `sInf (spectrum ℝ A') ∈ [θ − ε²/(b−θ), θ]` — with
`θ m < b` supplied by convergence. That is the honest counterpart of
`sirk_reflected_temple_band_of_bottomEdge`, where the level is the edge and `hlt` is unsatisfiable.
In `ChapterRitzCertificate`, `temple_nested_certificate` and `fock_mass_gap_of_temple_certificates`
still take `0 < δ` with `θ ≤ b − δ`; that is inhabited data and is left alone.

**The sweep.** No chapter outside `ChapterResolventTransfer` instantiates a Temple level at an edge
value: `hlt : rayleigh … < resolventEdge γ e` and `hlt : … < b` with `b` an edge occur only in the
two bottom-edge certificates there. `ChapterTempleContinuumGap` (`0 < (b − l)/2`),
`ChapterTempleSeparationBound` (`0 < c`, `c ≤ b − rayleigh A x`) and `ChapterRitzCertificate`'s
nested certificate (`0 < δ`) all keep the level free. Both vacuous instantiations now carry the
audit note and point at `not_rayleigh_lt_resolventEdge`.

**Verification.** `ChapterRitzCertificate` and `ChapterResolventTransfer` build with no warning and
no line above 100 code points; `#print axioms` on the eight new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The second-edge band, discharged and instantiated (2026-11-13af)

Track A. Three short steps: §19's separation is derived from the compression form bound, the
eventual enclosure becomes a one-order rate, and the second-edge band is instantiated on a concrete
diagonal operator.

**No `hsep` input.**  The theorem
`spectralSeparation_at_secondEdge_of_compressionBound` builds
`SpectralSeparation A' (resolventEdge γ e₀) (resolventEdge γ e₁)` from
`ChapterSpectralSplitting.spectralSeparation_of_compressionBound`: the eigenvector `y` at the
bottom edge, `l ≤ b` read off `secondEdge_lt_level`, and a form bound
`resolventEdge γ e₁ ‖z‖² ≤ re ⟪z, A' z⟫` on `yᗮ`.  Composing it with §19 gives
`reflected_band_closes_at_secondEdge_of_formBound`, which runs with no spectral input at all.

**Rate instead of a limit.** `ChapterRitzCertificate.temple_membership_rate`: if `θ ≤ b − δ` and
`ε² ≤ δ η` then `sInf (spectrum ℝ A) ∈ [θ − η, θ]`. The enclosure no longer waits for a limit;
the threshold `ε ≤ √(δ η)` is what a finite run checks.

**The instance.** §20 of `ChapterResolventTransfer` puts `Aedge = 5/6 − (1/6) P_{vOther}` on
`EuclideanSpace ℂ (Fin 2)` — `diag (5/6, 2/3)` in the `(vTrial, vOther)` frame, i.e. the reflected
operator of `diag (2, 5)` at `γ = 1`. Facts proved: `Aedge` is self-adjoint; the spectrum is
bounded below by `2/3` in form; `2/3` is attained, so `Aedge_sInf : sInf (spectrum ℝ Aedge) = 2/3`.
The mixed vector `wMix = (3/5) vTrial + (4/5) vOther` is a unit vector with `Aedge wMix`
`= (1/2) vTrial + (8/15) vOther`, hence `rayleigh = 109/150` and `resid² = 4/625`; at the level
`b = 5/6` the band is `[109/150 − (4/625)/(5/6 − 109/150), 109/150] = [2/3, 109/150]`, so the edge
sits exactly on its lower end — `Aedge_band_membership` and `Aedge_band_membership_num`, both
proved by `norm_num`.

**Verification.** `ChapterRitzCertificate` and `ChapterResolventTransfer` build with no warning and
no line above 100 code points; `#print axioms` on the three new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The second-edge band at one order (2026-11-13ag)

Track A. The `13af` instance was a parallel computation; here it becomes the general lemma applied,
its gap becomes sharp, and the Temple enclosure is certified at an order read off the SIRK step.

**The instance is the lemma.** `Aedge_sep : SpectralSeparation Aedge (2/3) (5/6)` reads `Aedge` as
the reflection `1⁻¹ • 1 − (1 − Aedge)` of `1 − Aedge = diag (1/6, 1/3)` at `γ = 1`, takes
`y = vOther`, and discharges the compression form bound with `Aedge_orth` (the operator is `5/6` on
the complement). The result is `spectralSeparation_at_secondEdge_of_compressionBound` at
`e₀ = 2`, `e₁ = 5`, then the arithmetic `resolventEdge 1 2 = 2/3`, `resolventEdge 1 5 = 5/6`.
Nothing about the concrete case is proved on its own any more.

**The gap is `1/6`, and it is sharp.** `Aedge_sep_gap` states the separation at `2/3 + 1/6` together
with `resolventEdge 1 5 − resolventEdge 1 2 = 1/6`. `Aedge_five_sixths_mem` puts `5/6` in the
spectrum (at `vTrial`), so `Aedge_gap_sharp : SpectralSeparation Aedge (2/3) b → b ≤ 5/6`:
no level above `5/6` separates, and `1/6` is the exact distance to the rest of the spectrum.

**The order instead of the limit.** `RitzCertificate.geom_le_sqrt_at_ceil` gives `C rᴺ ≤ √(δη)` at
`N = ⌈log(√(δη)/C) / log r⌉` (`0 < r < 1`), and `temple_membership_order` feeds it into
`temple_membership_rate`: `resid (x m) ≤ C rᵐ` certifies `sInf ∈ [θ m − η, θ m]` for all `m ≥ N`.
The SIRK bound is geometric — `sirkBound_eq_geom : sirkBound C Dmin h nv m = 2 C Dmin nv rᵐ`
with `r = e^{−h}`, so `reflected_membership_order_of_sirkBound` composes
`sirk_resid_reflection_le` and states the whole band — separation from the compression bound, order
from `e^{−hstep}` — in one theorem: no limit, no `hsep`.

**A number, not a formula.** §20's sequence `xOrd` — `wMix` at order `0`, `vOther` afterwards — is
run at `δ = 1/10`, `η = 1/50`: `Aedge_membership_from_order_one` places `sInf = 2/3` in
`[θ m − 1/50, θ m]` for every `m ≥ 1`, `Aedge_band_order_not_zero` shows the threshold
`δ η = 1/500` fails at order `0` (`resid (wMix)² = 4/625`), and `Aedge_band_order_least` makes `1`
the least order that meets it. The ceiling is evaluated too, and agrees: with `C = 2/25`, the true
`resid (xOrd 0)`, and `r = 1/2`, `Aedge_ceiling_eq_one` proves
`⌈log(√(δη)/C) / log r⌉ = 1`; `Aedge_ceiling_eq_four` proves the same ceiling reads `4` when `C` is
inflated to `2/5`, which is where the draft's `4` came from. Neither proof uses a decimal bound on
`log 2` — both reduce to `4 < 5 ≤ 16`. `Aedge_membership_from_order_four` keeps the coarser
statement.

**Verification.** `ChapterRitzCertificate` and `ChapterResolventTransfer` build with no warning and
no line above 100 code points. `lake build BookProof` failed at
`BookProof/Sm/ChapterSmQuartet.lean` after merge `c843571` (changed shapes of
`inner_self_eq_norm_sq_to_K` and `inner_conj_symm`); a commit repairs it. The later merge of
`a976803` conflicted there on those same three proofs, was resolved to the local scripts, and the
whole project then builds (`9013 jobs`). That file keeps pre-existing long-line warnings.
`#print axioms` on the twelve new declarations (`Aedge_membership_from_order_one`,
`Aedge_membership_from_order_four`, `Aedge_band_order_not_zero`, `Aedge_band_order_least`,
`Aedge_ceiling_eq_one`, `Aedge_ceiling_eq_four` included) and the `xOrd` family gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The omitted space is priced, not assumed (2026-11-15j)

U2's "concrete way to expose the missing full-space estimate" is now a theorem.
`ChapterSirkEndToEnd` §8 defines the complement `Q = 1 − V V∗` of the
reconstruction `P = V V∗` and proves, for isometric `V` and self-adjoint `R`,

  `‖R − V B V∗‖ ≤ ‖V∗ R V − B‖ + 2 ‖Q R P‖ + ‖Q R Q‖`
  (`sirk_fullSpace_error_le`).

Exact invariance of `ran V` — the premise `sirk_end_to_end` cannot justify for a
generic Krylov space — would make the last two terms vanish; the estimate prices
them instead. The corner norms are equal (`sirk_offblock_norm_eq`), because `P R Q`
and `Q R P` are adjoints when `R` is self-adjoint, so the leakage is paid once
with a factor `2` and no `m`-term row sum appears. Nothing assumes `V∗V = 1`.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no
warning and no line above 100 code points; `#print axioms` on the new
theorems gives `[propext, Classical.choice, Quot.sound]`; no `sorry`. What is
still open is U2's allocation itself: `T`, `S`, `O`, `F` are not yet attached to
these norms, and the compression-versus-resolvent correction still has to be
composed before the first term may carry the finite shift-invert inverse — both are
supplied in the 2026-11-15k section below.

### The finite inverse is priced, and `T`, `S`, `O` are numbers (2026-11-15k)

U2's remaining two demands are now met in `ChapterSirkEndToEnd` §9–§10.

**The compression correction (§9).** The substitution `V∗R_g V ↦ (V∗K_g V + κ)⁻¹` is paid
for by an identity rather than an estimate: for `R = (H − z)⁻¹` and `B` a left inverse of
`V∗(H − z)V`,

  `V∗ R V − B = − B · V∗((H − z) Q R V)`
  (`sirk_block_error_eq_correction`).

The gap *is* the leakage, transported by `B` — no Schur-complement hypothesis beyond the two
sided inverses is needed, and `compression_ne_resolvent`'s `1/6` witness is the special case.
`sirk_block_error_le_of_inverse` reads it as `‖B‖ ‖(H − z)Q‖ ‖R P‖`, and
`sirk_fullSpace_error_le_shiftInvert` substitutes that into the §8 bound, which then contains
no `V∗ R V` at all.

**The four allocations (§10).** `sirk_error_le_budget` states U2's envelope for this scheme:

  `‖R − V Bhat V∗‖ ≤ O + T + (S + F)`,

with `T = sirkTailBudget = 2‖Q R P‖ + ‖Q R Q‖` (the §8 leakage and tail), `O =
sirkTransferBudget = ‖B‖‖(H − z)Q‖‖R P‖` (the §9 correction), `S = sirkSolveBudget m ε = ε`
and `F` the certified rounding-and-assembly budget. The `m`-independence of `S` is a proof,
not a convention: `solve_columns_budget` shows `m` columns of norm `ε/√m` carry squared
Frobenius mass exactly `ε²`, so a fixed `ε` does not grow with `m` while a fixed per-column
tolerance would.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` and
`lake build BookProof.MCMC.KernelContract` succeed with no warning and no line above 100 code
points; `lake build BookProof` succeeds (`9015 jobs`). `#print axioms` on the eight new
declarations gives `[propext, Classical.choice, Quot.sound]`; no `sorry`. **Still open:** the
`2C̄D̄e^{−a q_m}` rational term for `R_g` itself, the analytic bounds turning `T` and `O`
into functions of `(g, L)` (`ChapterSchurGershgorinGap` / `ChapterTruncationGapLift` under
their hypotheses), and the unbounded-generator form, which needs graph-norm control.

### The coupling, the marker and the Fubini bridge (2026-11-15l)

Three follow-ups on the 2026-11-15k section.

**`T` from the tail and the coupling (§11).** Compressing `Q R (H − z) P = Q P = 0` and using
that `V B V∗` is a right inverse of `P (H − z) P` gives

  `‖Q R P‖ ≤ ‖Q R Q‖ · ‖Q (H − z) P‖ · ‖B‖`,
  `T ≤ (2‖Q (H − z) P‖ ‖B‖ + 1) · ‖Q R Q‖`

(`sirk_leakage_le_of_tail_coupling`, `sirkTailBudget_le_of_tail_coupling`). The coupling is the
off-diagonal block a Schur row/column test bounds (`ChapterSchurGershgorinGap.abs_inner_block_le`),
the tail is what `ChapterTruncationGapLift` lifts, and neither is an entrywise sum — so `T` carries
no factor `m`. Instantiating the two for the Fock model remains the modelling step; this section
only makes the dependence explicit.

**The scalar marker on the common segment (§12).** `geomMarker q t = Σ_{j<q}(−t)^j` approximates
`1/(1 + t)` with the *exact* remainder `(−t)^q/(1 + t)` (`geomMarker_remainder`), so on
`0 ≤ t ≤ ρ` the error is `≤ ρ^q` (`geomMarker_error_le`). With `C = 1`, `D = ρ^q` that is the
`2 C D` term of `sirk_error_bound_at` (`geomMarker_twoCD`), and `ρ^q = e^{−a q}` with `a = −log ρ`
(`geomMarker_rate`). Taking `t = x/γ` on Hashimoto's `[0, 1/κ]` turns this into the scalar half of
`2 C̄ D̄ e^{−a q_m}`. The deformation estimate that carries it to the operator `R_g`, and `R_g`'s
operator form, are not claimed.

**The Fubini bridge (`KernelContract` §4).** This Mathlib version has `lintegral_bind` but no
`integral_bind`; `integral_bind_of_kernel` builds the real-valued identity from
`Kernel.integral_comp` with `Kernel.const Unit μ`, and `kernelOp_l2_contraction` then proves the
general `L²(π)` contraction for bounded measurable observables under an arbitrary
`Kernel.Invariant κ π` — stationarity only, no reversibility or self-adjointness.

**Verification.** Both modules build with no warning and no line above 100 code points;
`lake build BookProof` succeeds (`9016 jobs`); `#print axioms` on the eight new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The Fock coupling and tail, and the unbounded `L²` case (2026-11-15m)

Two follow-ups on the 2026-11-15l section: `ChapterSirkEndToEnd` §13 instantiates the tail number
for the Fock model, and `KernelContract` §5 drops boundedness from the contraction.

**`T` as a function of `(g, mu, lam)` (§13).** For `H = A + g·W` split by `P = V V∗`,
`Q = 1 − P`, the two norms §11 leaves abstract are computed rather than assumed.

* An orthogonal projection is a contraction: `‖Q x‖ ≤ ‖x‖` (`norm_projection_le`, from
  `‖Q x‖² = ⟪x, Q x⟫.re`), so no factor `‖Q‖` enters the estimates.
* If the free part is block diagonal, `Q A P = 0`, then for every shift
  `Q (H − z) P = g · Q W P` (`fock_coupling_le`), hence
  `‖Q (H − z) P‖ ≤ ‖g‖ ‖W‖ ‖P‖` — the off-diagonal block is the interaction alone, linear in the
  coupling and independent of `m`.
* If `H Q = Q H`, `H` is coercive on the discarded block with gap `mu`, and the shift is
  `z = −lam < 0`, then `‖Q R Q‖ ≤ (mu + lam)⁻¹` (`fock_tail_le`). The proof is the coercivity
  estimate on `v = Q R w` alone: `(mu + lam)‖v‖² ≤ ⟪v, w⟫ ≤ ‖v‖‖x‖`. No symmetry of `H` is used,
  only the commutation with `Q`.
* `sirkTailBudget_le_fock` feeds both into §11:
  `sirkTailBudget V R ≤ (2‖g‖‖W‖‖P‖‖B‖ + 1)(mu + lam)⁻¹`.

So `T` is a concrete function of the coupling, the interaction norm and the complement gap; only
`‖B‖` remains the reduced-system datum. The structural inputs stay visible hypotheses: block
diagonality of the free part, invariance of the split, and coercivity on the complement.

**The contraction without boundedness (`KernelContract` §5).** `integrable_kernelOp_norm_sq`
proves `a ↦ P(‖f‖²)(a)` is `π`-integrable for measurable `f` that is square-integrable against
`π` and in each fiber, transferring the `ℝ≥0∞` mass by `lintegral_bind`;
`kernelOp_l2_contraction_of_integrable` then gives `∫ ‖P f‖² dπ ≤ ∫ ‖f‖² dπ` for such `f`. The
integrability obligations are hypotheses, not consequences of a bound — the Fubini identity alone
does not supply them — and the docstring's `Boundary` section now says exactly that.

**Verification.** Both modules build with no warning and no line above 100 code points;
`lake build BookProof` succeeds (`9021 jobs`); `#print axioms` on the nine new declarations
(`opNorm_le_one_of_orthogonalProjection`, `fock_coupling_le`, `re_inner_projection`,
`norm_projection_le`, `fock_tail_le`, `sirkReconstruction_idem`, `sirkComplement_idem`,
`sirkComplement_adjoint_eq`, `sirkTailBudget_le_fock`) gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### Correction: the commutation hypothesis, and `O` without it (2026-11-15n)

The 2026-11-15m section instantiated `T` under `H Q = Q H`.  That hypothesis is vacuous: with
`P = 1 − Q` and `Q² = Q`, `H Q = Q H` gives `Q (H − z) P = Q H P = Q H (1 − Q) = Q H − H Q = 0`,
so the coupling term of `sirkTailBudget_le_fock` is identically zero and the bound collapses to
`sirkTailBudget ≤ ‖Q R Q‖`.  `comp_shift_eq_zero_of_comm` states this in Lean and
`sirkTailBudget_le_of_invariant_split` records what exact invariance actually buys.  A SIRK split
is not invariant — that is why the method exists — so the combined §13 bound does not cover the
case of interest.

The transfer allocation does not need invariance.  For `H = A + g·W`,
`(H − z) Q = (A − z) Q + g · W Q`, so `‖(H − z) Q‖ ≤ ‖(A − z) Q‖ + ‖g‖‖W‖` (using
`‖Q‖ ≤ 1`) and `sirkTransferBudget_le_fock` gives
`O ≤ ‖B‖ (alpha + ‖g‖‖W‖) ‖R P‖`, with `alpha` the free part's norm on the discarded sector.
That is affine in the coupling and true for every split.

**What is not delivered.**  The concrete `ymHamiltonian Φ fabc` is a `LinearMap` on a core
`D ⊂ L2d 99`, not a continuous operator on a Hilbert space, so §13–§14 cannot be instantiated
with it; and coercivity with `mu > 0` on the interacting complement is exactly the mass-gap
statement this project declines to claim for the continuum theory.  Both the Fock instantiation
and the graph-norm generalisation remain open; only the free-part and coupling-side data are
available.

**Verification.** The module builds with no warning and no line above 100 code points;
`#print axioms` on the three new declarations gives `[propext, Classical.choice, Quot.sound]`;
no `sorry`.

 . "## Historical phases and implementation notes" (2026-10-30 to 2026-11-04)

The revised work package above governs their interpretation. In particular, “DONE”,
“unconditional”, “form of record” and “certified gap” below describe the cited model's
actual theorem statements only; they do not discharge its missing physical bridges.

The original motivation is to establish an **analytical lower bound for the spectral
separation $\beta_\infty>\theta_\infty$**. `ChapterTempleSeparationNecessary.lean` shows
that **Rayleigh data and local residuals alone cannot exclude unseen lower eigenvalues.**

To prevent the Temple uncertainty $\delta = \frac{\eta^2}{\beta - \theta}$ from blowing up as the basis/truncation order $n \to \infty$, the separation $\beta_\infty - \theta_\infty \ge c > 0$ must be derived **analytically from the structural geometry of the continuous Hamiltonian**, rather than extracted numerically from truncated matrices.

---

### Research Roadmap Overview

```
[Phase 1: Geometric Characterization]
Identify flat directions of the Weyl potential V(A) = 1/2 B²
                     │
                     ▼
[Phase 2: Quantum Channel Taming (B. Simon Mechanism)]
Prove transverse zero-point energy lifts classical flat directions
                     │
                     ▼
[Phase 3: Construction of Gapped Reference Operator H_ref]
Build solvable comparison operator with certified discrete gap c_ref > 0
                     │
                     ▼
[Phase 4: Relative Form Bounding in Lean 4]
Prove H_YM ≥ c₁ H_ref - c₂ on the BRST physical core
                     │
                     ▼
[Phase 5: Spectral Isolation & Transfer to SIRK/Temple Pipeline]
Discharge hypothesis in ChapterRitzCertificate & SpectralGapStability
```

---

### Phase 1: Isolating the Soft-Mode Degeneracies

#### 1.1. The Origin of the Soft Modes
In the 3D Weyl-gauge Yang–Mills Hamiltonian:
$$H_W = \frac{1}{2} \sum_{i, a} \pi_{ia}^2 + \frac{1}{2} \sum_{i, a} B_{ia}^2$$
the magnetic potential is:
$$V(A) = \frac{1}{2} \sum_{i, a} \left( \epsilon_{ijk} \partial_j A_{ka} - \frac{1}{2} g f_{abc} \epsilon_{ijk} A_{jb} A_{kc} \right)^2$$
The potential $V(A)$ vanishes along the classical **flat directions**:
1. **Longitudinal gradients:** $A_i=\partial_i\phi$ in the abelian/linearized theory.
   A general non-abelian pure gauge is a gauge transform of zero, not an arbitrary gradient.
2. **Abelian constant fields:** $A_i \in \mathfrak{t}$ (the Cartan subalgebra of $\mathfrak{su}(N)$), where $[A_j, A_k] = 0$.

Along the Cartan flat directions, $V(A) = 0$ extends to infinity in configuration space. In naive classical mechanics, this would allow particles to escape to infinity with zero potential energy, threatening a continuous spectrum starting at $\theta_\infty$ (i.e., $\beta_\infty - \theta_\infty = 0$).

#### 1.2. Milestone 1: BRST Reduction of the Pure-Gauge Directions
* **Task:** Show that the physical subspace $\mathcal{H}_{\text{phys}} = \ker \Omega / \overline{\operatorname{ran} \Omega}$ contains no longitudinal soft zero-modes.
* **Formalization:** Use `BookProof.BrstReducedTransfer` and `BookProof.QuantumGravityBrstCharge.glin_sq` to project the state space onto the transverse divergence-free subspace, eliminating the $\partial_i \phi$ flat directions before spectral analysis.

#### 1.3. Status (2026-10-31): the charge exists and is nilpotent; the *reduction* does not

This phase is the one place in the plan where the status line has to be negative, so it is worth
being precise about what is already in the corpus and what Milestone 1 still needs.  Nothing below
is an assumption of the later phases — it is a list of missing inputs.

**What is done** (all `sorry`-free, `axiom`-free; `lake build BookProof` compiles):

* `BookProof/ChapterBookBrstYangMills.lean` — the book's charge is **realized, not assumed**:
  `Ω(x) = π^μ_a ∂_μ ψ†_a − π^μ_a f_{abc} A_{μb} ψ†_c − (i/2) f_{abc} ψ†_a ψ†_b ψ_c` as operators
  on a concrete graded state space, with the canonical relations proved (`bookCCR`, `bookGhostCar`),
  the **Gauss-law algebra derived** from them (`gaussGen_bracket`,
  `[𝒢_c, 𝒢_e] = Σ_h f_{ceh} 𝒢_h`), and **`bookOmega_nilpotent`** = `Ω² = 0` for the full charge.
  `bookOmega_eq_brstCharge` identifies it with `i` times the abstract charge of
  `BookProof.QuantumGravityBrstCharge`, which is where `glin_sq` (the square of the constraint
  part) lives.
* `BookProof/ChapterBRSTNilpotent.lean` — `brst_charge_nilpotent`: the cubic ghost term squares to
  zero from the CAR plus the Jacobi identity alone (normal ordering: a quartic term killed by
  fermionic antisymmetry, two contractions killed by Jacobi).
* `BookProof/ChapterBrstReducedTransfer.lean` — the **descent to cohomology** for an abstract
  *bounded* nilpotent `Ω` commuting with a strongly continuous unitary group: `transfer` is a
  one-parameter group of linear automorphisms of `Cohomology Ω = ker Ω ⧸ closure (range Ω)`
  (`transfer_comp`, `transfer_bijective`), and the quotient norm is preserved
  (`infDist_exactStates_eq_of_comm_explicit`), with the Stone instance `stoneTransfer` for an
  unbounded self-adjoint Hamiltonian.
* `BookProof/ChapterBrstTruncationLeakage.lean` and `ChapterBrstUnboundedLeakage.lean` — the
  *leakage* side: for an unbounded exact generator and the compression `P T P` to a
  finite-dimensional retained subspace, `leakage_le` bounds `‖Ω(e^{-itB}x)‖` by `‖Ωx‖ + ‖Ω‖Kt`,
  and the exact dynamics itself does not leak.

So the algebra of §1.1 is *not* the gap: the non-abelian charge, its nilpotency, and the Gauss law
are all proved.  **What Milestone 1 needs is the passage from that algebra to a statement about
`H_phys` as a Hilbert space**, in four steps.  Step 2 is done, for a bounded charge and for a
closed densely defined one (see its status note); step 1 is done — decomposition *and* descent,
for a closed densely defined `Ω` (see its status note); steps 3 and 4 carry status notes too
(2026-11-02 and 2026-11-01).  All four are therefore addressed below, each with what it proves
*and* what it does not:

1. **An unbounded charge.**  `ChapterBrstReducedTransfer` needs `Ω` *bounded* (it uses `Ω` as an
   element of `H →L[ℂ] H`).  The field-theoretic `Ω` is a cubic differential operator, so the
   reduction lemmas have to be reproved for `Ω` closed and densely defined with `Ω² = 0` on a core
   invariant under the dynamics, and with `[H, Ω]` expressed as strong commutation of `e^{-itH}`
   with `Ω` on that core.  Until then the two chapters do not compose: one has a concrete `Ω` and
   no `H`, the other an abstract bounded `Ω` and an abstract `H`.  (The bounded `Ω` is now only
   needed for the *descent*, not for the decomposition — see the status note below.)

   **Status (2026-10-31): the norm side is done for a closed densely defined `Ω`.**
   `BookProof/ChapterBrstUnbounded.lean` (`BookProof.ChapterBrstUnbounded`, no `sorry`) reproves
   the harmonic decomposition for a partially defined charge `Om : H →ₗ.[ℂ] H` with **closed
   graph** (`HasClosedGraph`), **dense domain** and `Ω² = 0` on its domain (`IsNilpotent`, with the
   domain clause that a partial map needs).  Three things change relative to the bounded chapter:
   `isClosed_physicalStates` — the kernel of a closed operator is closed, by pulling the closed
   graph back along `x ↦ (x, 0)`, where the bounded case used continuity; the adjoint is now built
   by hand (`adjointDomain`, `adjointFun`, `adjoint`) because no bounded adjoint exists, and
   **density** is exactly what makes it a function (`adjoint_unique`: two representing vectors
   differ by a vector orthogonal to the dense domain), giving
   `exactStates_orthogonal` (`(closure (range Ω))ᗮ = ker Ω†`) and
   `range_orthogonal_eq_adjointKernel`; and the quotient-norm machinery carries over verbatim —
   `sup_exact_harmonic`, `disjoint_exact_harmonic`, `hodge_decomposition`
   (`harmonic ⊔ exact ⊔ coexact = ⊤`), `harmonicPart_mem`, `harmonicPart_eq_of_sub_mem_exact`,
   `exists_harmonic_decomposition` and `infDist_eq_norm_harmonicPart`
   (`infDist x (exactStates Ω) = ‖harmonicPart x‖`, still attained).

   **Status (2026-11-01): the descent is now done too.**
   `BookProof/ChapterBrstReducedTransferUnbounded.lean`
   (`BookProof.BrstReducedTransferUnbounded`, no `sorry`) closes what the note below used to call
   the bounded-only remainder.  For a partially defined `Ω` the commutation hypothesis
   `[H, Ω] = 0` cannot be one equation — `Ω (U y)` is not even a term unless `U y` is known to lie
   in the domain — so it splits in two, and neither half can be dropped:
   `DomPreserve Om U` (the evolution maps the domain into itself) and
   `StrongCommute Om U hdom` (`U (Ω y) = Ω (U y)` for `y` in the domain, read at `hdom y`).
   From those two, everything the bounded chapter proved carries over:
   `physicalStates_invariant` (nilpotency *not* needed: `Ω x = 0` is transported to
   `Ω (U x) = U (Ω x) = U 0 = 0`), `exactStates_invariant` (where it is **continuity of `U`**,
   not boundedness of `Ω`, that carries the range into its closure — the evolution is a
   continuous linear map throughout, which is exactly why the argument survives), `reducedMap`,
   the group `transfer` with `transfer_zero`, `transfer_comp`, `transfer_apply_transfer`,
   `transfer_bijective`, the quotient-norm preservation `infDist_exactStates_eq_of_comm_explicit`,
   and the Stone instance `stoneTransfer` with `stoneTransfer_zero` / `stoneTransfer_comp` /
   `stoneTransfer_bijective`, `stoneU_mem_physicalStates_of_comm_explicit`,
   `stoneU_sub_mem_exactStates_of_comm_explicit` and
   `infDist_exactStates_stoneU_eq_of_comm_explicit`.  The binder discipline of the bounded
   chapter (the hypotheses written in each theorem's binder list, so that a textual re-export
   cannot drop them and assert norm preservation for an arbitrary isometric family) is
   reproduced verbatim.

   Von Neumann's closed-range theorem `closure (range Ω†) = (ker Ω)ᵮ` is now proved for the
   unbounded chapter, in `BookProof/ChapterBrstUnbounded.lean` §7:
   `closure_range_adjoint_eq_coexact` (with `range_adjoint_orthogonal`: `(range Ω†)ᵮ = ker Ω`,
   `adjoint_adjoint_eq`: `Ω†† = Ω`, and `adjoint_domain_dense`: closedness and density pass to
   `Ω†`).  The proof is the graph rotation of `Submodule.adjoint` in `WithLp 2 (H × H)`: rotation
   is an involution on closed graphs (`adjoint_adjoint_of_isClosed`) and
   `Ω†.graph = Ω.graph.adjoint` (`graph_adjoint`), so the coexact sector defined as `(ker Ω)ᵮ`
   *is* `closure (range Ω†)`.  The earlier inclusion `range_adjoint_le_coexact` is now the easy
   half of an equality, and the third summand of the Hodge decomposition is named as in the
   bounded chapter.  (The harmonic sector, the exact sector and the quotient norm never depended
   on this identification.)
   The two chapters still do not *compose*, for the reason item 1 states: `[H, Ω] = 0` for a
   concrete `H` is not proved, so `hdom` / `hcomm` are hypotheses, not theorems, in a specific
   model.  The concrete `H` itself is no longer missing: the corpus carries the Yang–Mills and
   Standard-Model Hamiltonians in the nested Fock space — `ymHamiltonian`
   (`BookProof/Qym/ChapterYangMillsHermite.lean`, the Gauss–polynomial core of `L²(ℝ⁹⁹)`) and
   `smHamiltonian` (`BookProof/Sm/ChapterSmHamiltonian.lean`, `d = 163`) — so what is missing is
   the commutation with `Ω`, not the operator to commute with.  (The gauge/BRST symmetry it must
   commute with is in the corpus too: `ChapterBookBrstYangMills` and
   `ChapterBookBrstGaugeFixing`.)

   **Progress on the missing commutation (2026-11-03).**
   `BookProof/ChapterBrstYmCommute.lean` (`BookProof.BrstYmCommute`, no `sorry`, no `axiom`)
   now carries the **constraint half** of `[ymHamiltonian, Ω] = 0` for the concrete model, on
   the `99 = 3 + 24 + 72` coordinate space of `book.tex:7045`:

   * the Gauss generators `𝒢_d` realized as derivations of `ℂ[X_0…X_98]` extended to the **jet
     coordinates** `∂_j A_{ka}` — the extension is not cosmetic: a constraint that rotates only
     the `A`-slots leaves `X_D · (f A A)` cross terms in `[Σ_m B_m², 𝒢_d]` uncancelled;
   * `ymGaussDer_bracket` / `ymGaussPoly_bracket` / `ymGauss_bracket`:
     `[𝒢_c, 𝒢_e] = Σ_h f_{ceh} 𝒢_h`, reduced to the contracted field identity
     `field_identity_C` and applied block-by-block;
   * `ymConstraintAlgebra` and `ymOmega_nilpotent` — `Ω = i • brstCharge G.f 𝒢 χ β` on
     `ℂ[X_0…X_98] ⊗ Λ(ℂ⁸)` and `Ω² = 0`.

   **What this still does not give.**  The two Casimir lemmas the Hamiltonian half needs are
   not there, so `hdom` / `hcomm` remain hypotheses:
   `[Σ_m π_m², 𝒢_d] = 0` (needs the vector relation `[∂_{jc}, 𝒢_d] = Σ_b f_{bcd} ∂_{jb}`,
   hence `∂_i (ymGaussVec G d k)` by coordinate case split) and
   `[Σ_m B_m², 𝒢_d] = 0` (needs `𝒢_d(B_{ia}) = Σ_g f_{agd} B_{ig}`, i.e. the scalar
   contraction `Σ_e f_{aec}f_{ebd} + Σ_e f_{abe}f_{ecd} = Σ_g f_{agd}f_{gbc}` from
   `G.jacobi` + `G.antisymm` + `G.cyclic`).  Given those, `ymOmega_comm_ymH` is one
   application of `brstCharge_comm_of_comm`, and the module header records that route.  The
   regime is the constant gauge algebra `G.D = 0`, the same hypothesis
   `gaussDer_casimirPoly` / `casimir_bookOmega_comm` already carry.
2. **A quotient norm that exists.**  `infDist x (exactStates Ω)` is the norm of the class `[x]` in
   the quotient *only* when `exactStates Ω = closure (range Ω)` is a closed subspace of a Hilbert
   space.  On the ghost sector the natural form is indefinite, so the quotient norm has to come
   from the **harmonic (invariant) representative** — a Hodge-type decomposition
   `H = ker Ω ∩ ker Ω* ⊕ range Ω ⊕ range Ω*` — rather than from `infDist`.  This is the one
   genuinely functional-analytic (not merely bookkeeping) input of the phase; with it,
   `physicalStates_invariant` / `exactStates_invariant` transfer verbatim, without it they do not.

   **Status (2026-10-31): DONE for a bounded nilpotent `Ω`, and the decomposition is a theorem,
   not a redefinition.**  `BookProof.ChapterBrstHarmonicDecomposition`
   (`BookProof/ChapterBrstHarmonicDecomposition.lean`, no `sorry`) proves the Hodge decomposition
   on a complex Hilbert space from `Ω†` alone — the two orthogonal complements are
   `exactStates_orthogonal` (`(closure (range Ω))ᗮ = ker Ω†`, via `orthogonal_range` and
   `orthogonal_closure`) and `coexactStates_orthogonal` (`(closure (range Ω†))ᗮ = ker Ω`), so the
   harmonic states `harmonicStates = ker Ω ⊓ ker Ω†` are a *direct complement* of the exact ones
   inside the physical subspace (`sup_exact_harmonic`: `exact ⊔ harmonic = physicalStates`,
   `disjoint_exact_harmonic`) and the three summands span the space with pairwise orthogonal
   parts (`hodge_decomposition`: `harmonic ⊔ exact ⊔ coexact = ⊤`, with
   `disjoint_exact_coexact`, `disjoint_harmonic_coexact`).  The harmonic representative
   `harmonicPart x = x − P_{exact} x` is explicitly constructed, is harmonic for closed `x`
   (`harmonicPart_mem`), differs from `x` by an exact state (`sub_harmonicPart_mem_exact`), and
   depends only on the class (`harmonicPart_eq_of_sub_mem_exact`).  The plan's point 2 is then the
   **identity** `infDist_eq_norm_harmonicPart`:
   `infDist x (exactStates Ω) = ‖harmonicPart x‖` — the infimum is *attained*, so the harmonic norm
   is a norm on cohomology and agrees with `infDist`; and `exists_harmonic_decomposition` states
   the decomposition of a closed state with its orthogonality explicit.  The passage to a closed
   densely defined charge is now in `ChapterBrstUnbounded` (see the status note of item 1 above),
   which reproves the same statements for `Ω : H →ₗ.[ℂ] H` with closed graph and dense domain.
   The ghost-sector indefiniteness is not addressed in either chapter: both work with the
   Hilbert-space inner product, which is exactly why the decomposition exists.
3. **“Longitudinal = exact”.**  The claim “`H_phys` contains no longitudinal soft zero-mode” is the
   identification `closure (range Ω) = span{∂_i φ}` (the pure-gauge directions are *precisely* the
   BRST-exact states), followed by the observation that a longitudinal plane wave is not harmonic,
   i.e. is not in `ker Ω ∩ ker Ω*`.  At present the charge is realized on a graded polynomial
   algebra and `range Ω` is not identified with any longitudinal span; there is also no
   `H_phys` — no completion, no inner product — to speak of a zero-mode *in*.

   **Status (2026-11-02): the identification is a theorem at the level the algebraic realization
   carries it, and the observation half is a theorem too.**
   `BookProof/ChapterBrstLongitudinal.lean` (`BookProof.BrstLongitudinal`, no `sorry`) closes the
   algebraic half in the realization of `book.tex`, on the graded state space the corpus already
   works on, and sits on the gauge/BRST symmetry work already in `timepiece/BookProof/`:
   `ChapterBookBrstYangMills` (the charge realized with `bookCCR`, the Gauss-law algebra and
   `bookOmega_nilpotent`) and `ChapterBookBrstGaugeFixing` (gauge-invariant observables commute
   with the charge — `bookOmega_comm_of_comm` — and descend to `brstCohomology`,
   `mem_exactStates_of_comm`).

   * The gauge orbit of `A_{μa}` splits into the longitudinal gradient and the non-abelian
     remainder (`gaussVec_eq_longitudinal_add_comm`): `longitudinalGaugeVec` is the
     field-independent `−∂_μ α_a` — constant as a polynomial, which is what makes it a gradient
     (`longitudinalGaugeVec_eq_zero_iff` reads it off `G.D` alone) — and `commGaugeVec` is the
     `Σ_g f_{agc} X (μ, g)` bracket, which vanishes identically for `f = 0`
     (`commGaugeVec_eq_zero_of_abelian`).  So for an abelian gauge algebra the orbit *is* the
     longitudinal span: an equality, not an inclusion.
   * In that case the charge collapses to its derivative term (`bookOmega_abelian`), and the
     canonical relation `bookCCR` then fixes its commutator with the field:
     **`comm_bookOmega_Afield`** is `[Ω, A_{μa}] = −i · dChi G μ a`, with *no* commutator piece —
     the BRST variation of the field *is* the ghost-dressed longitudinal direction
     (`dChi_eq_longitudinal_dress`), so the directions the reduction removes are precisely the
     ones the charge produces.
   * The payoff is `longitudinal_mem_exactStates_of_physical`: applied to a BRST-closed `v`,
     `Ω (A_{μa} v) = −i · dChi G μ a v`, so the ghost-dressed longitudinal direction maps into
     `exactStates` and its class in `brstCohomology` is zero — "no longitudinal soft zero-mode"
     as far as the algebraic realization carries it.  The *observation* half — a longitudinal
     plane wave is not harmonic — is `ChapterBrstHarmonicDecomposition.no_longitudinal_zero_mode`:
     for any `L ≤ exactStates`, a state of `L` lying in `ker Ω ∩ ker Ω†` is zero, from
     `disjoint_exact_harmonic` alone, so it needs no field model.
   * The Hamiltonians this charge would have to commute with are in the corpus as well, in the
     nested Fock space: `ymHamiltonian` (`BookProof/Qym/ChapterYangMillsHermite.lean`, `L²(ℝ⁹⁹)`)
     and `smHamiltonian` (`BookProof/Sm/ChapterSmHamiltonian.lean`, `d = 163`).  `[H, Ω] = 0` for
     either is not proved here; that is the composition item 1 still records as open.

   **Honest boundary.**  What is proved is one direction, in the abelian case, as an identity of
   operators: `longitudinal ⊆ gauge orbit = exact`.  The converse — `closure (range Ω) =
   span{∂ᵢφ}` as an equality of *subspaces* — needs the gauge field to be a function on
   spacetime; `BookState N` carries no inner product and no completion, so it is not an equality
   of closures yet.  For `f ≠ 0` the orbit is strictly larger than the longitudinal span: the
   commutator picks up the `Σ_{bc} f_{abc} A_{μb} ψ†_c` term from applying `bookCCR` to the
   `f`-carrying summand of `bookOmega` — a shape, not a theorem.  And neither half speaks of a
   completed `H_phys`: the realization is algebraic on `BookState`, while the Hilbert-space
   statement lives in `ChapterBrstHarmonicDecomposition` (bounded) / `ChapterBrstUnbounded`
   (closed densely defined).

   **Status (2026-11-06): the equality of closures is now a theorem in a model that has both a
   derivative and a Hilbert space.**  `BookProof/BrstLongitudinalExact.lean` (no `sorry`) works on
   the periodic lattice, fields `Fin (n+1) → ℂ` with the cyclic difference
   `∂f(j) = f(j+1) − f(j)`, and the nilpotent charge `Ω(x, y) = (0, ∂x)` on
   `(fields) × (ghosts)` — the abelian derivative-gauge charge of `ChapterBrstLongitudinal` with
   the ghost dressing kept and the gauge algebra trivialized.

   * **`range_derivLin`**: `range ∂ = {f | ∑ⱼ f(j) = 0}`.  One inclusion is `sum_deriv` (a
     gradient has no zero mode); the other is explicit — the cumulative sum `cumFun f` of a
     mean-zero field satisfies `∂(cumFun f) = f` (`derivLin_cumFun`, with the wrap-around at the
     last site paid for by `∑ f = 0`).  So the right-hand side is genuinely `span{∂ᵢφ}`, not
     merely a space the gradients sit inside.
   * **`brstCharge_nilpotent`**: `Ω² = 0` — the ghost factor raises once and the second
     application differentiates zero.
   * **`exactStates_eq_longitudinal`**: `exactStates Ω = ⊥ × {f | ∑ f = 0}`, i.e. the BRST-exact
     states *are* the ghost-raised longitudinal fields — `closure (range Ω) = span{∂ᵢφ}` in the
     model, with the closure nothing but `topologicalClosure` of a closed range.
   * **`longitudinal_le_exactStates`** and **`physicalStates_eq`**: every longitudinal state is
     exact (hence zero in the cohomology), and the BRST-closed states are those whose gauge-field
     part is constant (`∂x = 0`) — the surviving gauge-field mode is the zero mode, which is
     exactly "no longitudinal soft zero-mode".  `disjoint_exact_constants` records that the
     constant sector and the exact sector meet only at zero.

   **Boundary.**  This is the periodic one-dimensional model with a bounded charge and one ghost.
   The physical statement is about the cubic charge of the 3+1 continuum theory on a field Hilbert
   space, where `Ω` is unbounded and the gauge algebra non-abelian (the `commGaugeVec` term of
   `comm_bookOmega_Afield_nonabelian`).  The identification theorem is now proved where both
   sides are defined objects; the continuum version still needs the field Hilbert space and the
   closed unbounded `Ω`, i.e. the same inputs as item 1, and it says nothing about a continuum
   `H_phys`.
4. **Stability of the bottom under the elimination.**  Phases 2–5 bound the bottom and the first
excited level of the operator on the *unreduced* core (`degreeForm`, `barrierForm`, and the
   `FormDomination` certificate).  For the elimination to be legitimate those numbers must be those
   of the reduced operator: one needs that restriction to the transverse sector does not lower
   `θ∞`, or equivalently that the eliminated directions carry no spectral weight near the bottom.
   Without this, Phase 1 could remove exactly the directions that dominate the bottom and Phases
   2–5 would be bounding a different operator.

   **Status (2026-11-01): the statement is now a theorem for the diagonal forms of this corpus,
   and the reason it is short is itself the content.**  In `BookProof.YangMillsFormClosure`
   (section 5, no `sorry`):

   * `formBottom f = sInf (Set.range f)` is the bottom of the symbol, with
     `formBottom_le_of_bddBelow` reading it off.  `ℝ` is only *conditionally* complete, so there
     is no `⨅` into `ℝ`; every statement is therefore equally available in the "any lower bound
     `θ`" form, which is the form the plan's `c₁Δ_ref` already takes.
   * **`diagonalForm_ge_of_le_symbol`** / **`closedForm_ge_of_le_symbol`** — `θ · ‖·‖² ≤ q(x)`
     for every `θ ≤ f n`, on the core and on `L²`, and hence
     **`diagonalForm_ge_formBottom`** / **`closedForm_ge_formBottom`** at `θ = formBottom f`.
   * **`sector_bottom_ge_of_le_symbol`** / **`sector_bottom_ge_formBottom`** — for *any* set `S`
     of normalised retained states, `ofReal θ ≤ sInf (closedForm f '' S)`: the Rayleigh infimum
     over a sector is bounded below by the *same* constant as over the whole space.  That is
     exactly "restriction to the transverse sector does not lower `θ∞`", and it is where the
     plan's "the eliminated directions carry no spectral weight near the bottom" lands.

   **Why it is short, and what that costs.**  The bound is *symbolwise*: every term of
   `closedForm f x = ∑' n, ofReal (f n) · ofReal (‖x n‖²)` is indexed by one multi-index, so the
   form never mixes retained with eliminated directions and restriction cannot improve on a
   symbolwise estimate.  Diagonality is a property of the free, quartic and barrier forms the
   corpus models — it is the same hypothesis under which `formDomination_closed` transfers, and
   the same one its honest boundary says does not cover a magnetic interaction that mixes
   multi-indices.  So the item is closed *for the forms Phases 2–5 actually bound*; for an
   interacting form with off-diagonal blocks, "no spectral weight near the bottom in the
   eliminated directions" is a genuine statement about those blocks, and it is not proved here.
   The reduced space itself — the quotient `H/(exact ⊕ harmonic)` — is built in
   `ChapterBrstReducedTransfer` / `ChapterBrstUnbounded`; what is missing there is item 3 above,
   the identification `closure (range Ω) = span{∂_i φ}`, not the stability of the bottom.

   **The off-diagonal half (2026-11-04).**  The sentence above leaves one case open: a form whose
   blocks mix multi-indices, where the symbolwise argument has nothing to read.  It is closed for
   any interaction with finite Hilbert–Schmidt constant, in §4 of
   `BookProof.YangMillsFormClosureNonDiagonal`: the form bound `abs_kernelForm_le_of_hs` gives
   `kernelForm_ge_neg_of_hs` (`−σ‖c‖² ≤ qK`), so **`diagonalForm_add_kernelForm_ge`** bounds the
   interacting form below by `θ − σ` on the core whenever `θ` bounds the diagonal symbol, and
   **`sector_bottom_ge_interacting`** is the sector statement: over any nonempty set of
   *normalised* retained core states, `sInf` of the interacting form is at least `θ − σ`, with no
   hypothesis on which indices the kernel couples and no hypothesis on the sector.  So restriction
   cannot lower the bottom by more than the Hilbert–Schmidt constant of the interaction — the same
   constant `hopping_farisLavine` charges to the shift, and for the hopping matrix unit
   (`hopping_sector_bottom`) it is exactly `1`.

   **The `L²` lift (2026-11-04).**  §5 of the same module closes the lift this item was missing.
   Truncations were never the right tool here: `closedForm_eq_iSup_truncate` lifts the diagonal
   part because `closedForm` is the supremum of its truncations, and a non-diagonal kernel form is
   not monotone along truncations.  What replaces it is the operator: `closedKernelForm K x` is the
   weighted double series over **all** of `Idx d × Idx d`, absolutely convergent for every
   `x ∈ ℓ²`, and `abs_closedKernelForm_le` gives `|closedKernelForm K x| ≤ σ‖x‖²` with the *same*
   `σ` — one Cauchy–Schwarz with exponents `2, 2` in `ℓ²(Idx d × Idx d)` between the kernel and the
   product of the two coefficient rows (`tsum_sq_kernel_le`: the `σ²` is the total Hilbert–Schmidt
   mass, not a partial sum; `tsum_sq_weight_le`: the weight mass is `‖x‖⁴`).  On the core it *is*
   the core form (`closedKernelForm_coreEmbed`), so this is an extension and not a different form;
   `closed_diagonal_add_kernelForm_ge` gives `θ − σ ≤ closedForm f x + closedKernelForm K x` on the
   form domain (`closedForm f x ≠ ⊤`), and `closed_sector_bottom_ge_interacting` /
   `closed_hopping_sector_bottom` carry the sector statement to `L²`, so the reduced space itself
   can be a closed subspace of `ℓ²` and not only a set of core states.  Note what the hypothesis
   costs: finiteness of the total Hilbert–Schmidt mass holds at a **fixed cut-off**, where the
   interaction is an honest finite matrix, and it is not uniform in the cut-off — the number of
   coupled multi-indices and the magnetic matrix elements grow with the mode index, so no single
   `σ` survives the continuum limit, where the magnetic term is only relatively form bounded with
   `a < 1`.   Boundedness is a *sufficient* condition for closability (the interaction is then a
   continuous perturbation of the closed diagonal form, and the sum is closed on the same domain),
   the `a = 0` case of the Faris–Lavine branch; it is not the necessary one.  **The comparison is
   now stated on `L²` too (2026-11-04)**: §6 gives `closed_farisLavine_domination` — ratio
   `(1 − a)c₁ > 0`, shift `(1 − a)c₂ + b`, for a relative bound `a < 1` — with the finiteness of
   the closed forms as the only extra hypothesis, and `closed_dom_of_scaled_symbol` *derives* that
   hypothesis from a symbolwise inequality `c₁ f ≤ g + C` rather than assuming it (`toReal` of `⊤`
   is `0`, so the finiteness cannot be dropped).  What neither section supplies is a bound uniform
   in the cut-off: §7 computes it on a model — `magCutoffKernel_hs_mass` gives the magnetic ladder
   mass at most `d² C Λ^(d+1)`, i.e. a constant at most `d √C Λ^{(d+1)/2}` — which is a power of
   the cut-off and not a uniform `σ`, so the continuum still needs the `a < 1` branch with `a`
   bounded away from `1` uniformly.  The **ratio** is in fact uniform for free —
   `ladder_relative_bound_uniform` (§8) takes `a` as a free parameter, so `a(Λ) < 1` at every
   cut-off, because at fixed cut-off the ladder is bounded — so what fails in the continuum is the
   constant, not the ratio.  And the finiteness hypothesis of the comparison is not an extra
   assumption for the Yang–Mills symbol: `closed_dom_of_scaled_symbol_auto` derives it from the
   symbolwise inequality whenever the ratio is positive, and `magnetic_closed_dom_of_scaled` (§9)
   applies it to `magSymbol`, the symbol of `magneticEnergyForm` of `YangMillsMagneticQuartic`.
   One scope note, because the continuum *is* formalized elsewhere: the space-time derivative is an
   outer-Fock operator (`dGamma`, `momOp`) and coincident-point products of outer fields are never
   formed — they are the momentum convolutions of `dft_samePointProduct`,
   `momentumCol_samePointProduct`, `samePointProduct_form_eq_momentum`.  The reduced form here is
   diagonal (`yangMillsForm_eq_diagonalForm`), so the ladder is a model of the coupling rather than
   the eliminated theory's magnetic slot, and carrying `σ(Λ)` across needs the off-diagonal part of
   the reduced Hamiltonian — not done.

   The **sharp** bound is available at the cut-off: `ladder_form_norm_le` (§10) proves
   `‖q_K(x)‖ ≤ ½·Q(x) + ½·(Σᵢ Aᵢ²)·‖x‖²` with `Q(x) = Σₙ (Σᵢ (nᵢ+1))‖x n‖²`, and **no constant
   depends on `Λ`**.  The reason is structural rather than computational: the ladder is a sum of
   `√(nᵢ+1)`-weighted raises, each raise is a partial isometry with `Sᵢ*Sᵢ = Aᵢ²·diag(nᵢ+1)` and
   `SᵢSᵢ* ≤ Aᵢ²·1`, so unit-weight AM–GM puts the occupation piece on the reference form with ratio
   `1/2` and the shift piece is bounded by `Aᵢ²‖x‖²` because raising one occupation is injective
   (`sum_raiseIdx_le`, `update_succ_inj`).  Rescaling the AM–GM weight moves along the family
   `(a, b) = (ε/2, (Σ Aᵢ²)/(2ε))`, so `a = 1/2` is the unit-weight member.

   And the Hilbert–Schmidt constant does transfer to the outer-Fock picture after all, on the
   momentum side: `momentumCol_hs_mass` shows the momentum-transfer matrix of a symbol has *exactly*
   the symbol's `ℓ²` mass (`∑_k ∑_i ‖momentumCol V k i‖² = ∑_x ‖V x‖²`, via `(k,i) ↦ k−i` and
   Plancherel), and `momentumCol_samePointProduct_hs_mass` specialises it to a coincident-point
   product: mass `∑_x ‖F x‖²‖G x‖²`.  So `samePointProduct_form_hs_bound` bounds the form by
   `√(∑_x ‖F x‖²‖G x‖²)·‖f̂‖²` — the position-space `σ`, read on the momentum-transfer form.  On the
   BRST side the identification fails for a stated reason rather than an omission:
   `gaugeReduce_extTorsionCoef` writes every reduced torsion coefficient as `if x.1 = k then …`,
   i.e. the reduced one-particle matrix is *diagonal in momentum* and its off-diagonal block is zero
   (`gaugeReduce_extTorsionCoef_offDiag_eq_zero`), whereas the ladder moves one quantum between
   modes.  Different objects.

   Three refinements of that reading are now also proved.  The weight is visible as a family:
   `amgm_weight_family` shows `2st ≤ ε s² + t²/ε` for every `ε > 0`, so the member used above is
   `ε = 1`; `amgm_weight_half` (`ε = 1/2`) gives the same ladder the bound `|q| ≤ ¼Q + (ΣAᵢ²)‖x‖²`.
   The ratio `1/2` is therefore a choice of weight on the trade-off `(a, b) = (ε/2, ΣAᵢ²/(2ε))`, not
   an optimal constant, and `ε → 0` trades it against a growing shift.  The ratio is also what the
   closed form consumes, not only the cut-off matrix: `ladder_closed_domination_sharp` spells out
   `closed_farisLavine_domination` at `a = 1/2`, i.e. `½c₁·closedForm μ − (½c₂+σ)‖x‖² ≤
   closedForm g + closedKernelForm K` on the `L²` domain.  And the mass identity is not special to
   two factors: `chain_hs_mass`, `momentumCol_chain_hs_mass` and `chain_form_hs_bound` iterate it to
   any finite chain, with mass `∑_x ∏_j ‖F_j x‖²`, so a chain of same-point outer fields reads as a
   momentum-transfer form with the product's Hilbert–Schmidt constant and no distribution product.

   The same results are connected to the closed form and to the four-torus.  The cut-off box
   `Fin d → Fin Λ` embeds componentwise in `Idx d = Fin d → ℕ`, and `boxKernel` continues the ladder
   by zero off the box with the cut-off mass itself as its Hilbert–Schmidt constant
   (`boxKernel_hs_finset`, exact and not a bound), so `ladder_closed_domination_box` applies the `L²`
   domination with ratio `1/2` and shift `½c₂ + √m_Λ` with nothing left to assume about the box,
   the mass or the support.  What is still open is the uniform constant: `m_Λ` grows like
   `Λ^{d+1}`, so the ratio is uniform in the cut-off and the shift is not.  The weight family is a
   genuine frontier rather than a sufficient condition: `amgm_pareto_iff` shows that
   `2st ≤ 2as² + 2bt²` for all `s, t` holds exactly when `ab ≥ 1/4`, `amgm_min_shift` shows `1/(4a)`
   is the least shift admissible at ratio `a` and that it is attained at `s = t/(2a)`, and every `ε`
   member satisfies `(ε/2)·(1/(2ε)) = 1/4` (`amgm_weight_frontier_product`), so no member of the
   family is a weakening of another — choosing `ε` moves along the frontier.  On the four-torus the
   chain is carried as far as that section supplies: `chain_hs_massT4` makes the mass of a chain at
   a point of `(ℤ/n)⁴` multiplicative and `chain_form_eq_momentumT4` identifies the chain's form with
   `momentumColT4 (∏ j, F j)`; there is no `momentumCol_hs_mass` analogue on the 4-torus, so there
   the chain is read through the form rather than through the mass.

   The ladder identity itself is carried past the cut-off box.  `magCutoffOp_eq_sum_cre` is an
   identity of finite sums on `Box d Λ`; on the dense core `CoreCoeff d` of `ℓ²(Idx d)` the ladder
   is an endomorphism `creCore` and `magCore A = ∑ᵢ Aᵢ • creCore i` has matrix elements
   `∑ᵢ Aᵢ·creCoeff i β α` for every `β : Idx d` (`magCore_single_apply`), with no box and no `Λ`.
   The raised vector sits one degree higher (`magCore_support_occDeg`), which is why the
   Hilbert–Schmidt and relative-bound results bound the *form* and not the operator: closing
   `magCore` to a self-adjoint operator on `ℓ²` is not formalized — and cannot be, for `magCore`
   itself: the matrix `magKernel A m n = ∑ᵢ Aᵢ·creCoeff i m n` is not symmetric (`magKernel_asymm`:
   the entry at a raise is `Aᵢ√(nᵢ+1)` while at the corresponding lowering it is `0`), so the
   symmetric object is `magSymKernel A m n = magKernel A m n + magKernel A n m`.  That is the
   kernel whose form `closedKernelForm` sees, and the domination of `ladder_closed_domination_sharp`
   is what a self-adjoint realization would have to consume; turning a closed, bounded-below form
   into its operator is the KLMN step, which the corpus does not have.

   The cut-off dependence of §7 is also settled rather than estimated.  The ladder's entries are
   `Aᵢ√(nᵢ+1)`, so `norm_sq_magCutoffKernel_raise` gives the entry at a raise exactly and
   `magCutoffKernel_hs_mass_unbounded` shows that **no** `σ` bounds the Hilbert–Schmidt mass at every
   cut-off — along the ray family the mass is at least `Aᵢ²·N(N+1)/2` at `Λ = N+2`.  This is a
   statement about the *norm* of the ladder, not its form: the same `nᵢ+1` is charged to `Q` in the
   relative bound, which is exactly why the ratio `1/2` there carries no cut-off.  The bounded-form
   reading (`a = 0`) is cut-off-local, and the continuum needs the relative statement.

   On the four-torus the corresponding gap is closed as well: `momentumColT4_hs_mass` is the
   analogue of `momentumCol_hs_mass` (`∑_k ∑_i ‖momentumColT4 V k i‖² = ∑_x ‖V x‖²`, from Plancherel
   on `(ℤ/n)⁴` and the fact that each transfer is hit `n⁴` times), and
   `momentumColT4_chain_hs_mass` carries it to a chain of coincident-point factors.  So the four-torus
   chain now has an actual Hilbert–Schmidt bound and not only a form identity.

   The frontier of §11 is the frontier of the *weight*, not the ladder's sharp constant, and that
   distinction is now a theorem instead of a caveat.  `ladder_form_norm_le_of_ratio` gives the
   ladder-level bound at **every** ratio `a > 0`, `‖q‖ ≤ a·Q + (Σᵢ Aᵢ²/(4a))·‖x‖²`, and it is a
   dilation: `ladder_form_norm_le` applied to the field strength `A/(2a)` (linearity in `A` is
   `magShiftTerm_smul`, `magCutoffKernel_smul`, `ladder_form_smul`) and multiplied by `2a`.  So the
   curve `(a, S/(4a))` of `amgm_min_shift` is one theorem plus a rescaling, and `a = 1/2` is just
   the `a = 1/2` point of it.  The ladder's actual sharp shift at ratio `a` is smaller, and the
   smallest section where this shows is two modes: `δ_n` and `δ_{n+eᵢ}` with the other occupations
   zero, where `Q = dα² + (d+1)β²`, the form is `2Aᵢαβ`, and the sharp constant is the top of a
   `2 × 2` problem, `twoModeShift A a d = √(A² + a²/4) − a(2d+1)/2` (`twoModeShift_key` its
   determinant identity, `twoModeShift_le` the bound, `twoModeRatio_shift` attainment at
   `(α, β) = (A, ad + γ)`).  At `A = 1`, `a = 1/2`, `d = 1` that is `(√17 − 3)/4 ≈ 0.2808` against
   the termwise `A²/(4a) = 1/2`, so the sum over directions does beat the sum of the termwise
   bounds: `S/(4a)` is the least *termwise* shift, not the global constant.  The comparison is now
   a theorem with no hypothesis on `A`: `twoModeShift_lt_termwise` proves
   `twoModeShift A a d < A²/(4a)` for every `d ≥ 1` and `a > 0`, because
   `√(A² + a²/4) ≤ A²/(4a) + 3a/2` is strict — the gap is
   `((A² − 2a²)² + 28a⁴)/(16a²)` after clearing the positive denominator — and
   `a(2d+1)/2 ≥ 3a/2`.  Since `twoModeShift` is decreasing in `d` (`a > 0`), the bound holds for
   every dimension, not only the smallest sector, so the improvement over the termwise bound is
   uniform in `d`.

   **The global constant on `Q(N^{1/2})`: what the two-mode optimum is, and what it is not
   (2026-11-04).**  §11.2 of `YangMillsFormClosureNonDiagonal` splits the question instead of
   leaving it open, and the split is a theorem.  The ladder form is a sum over directions,
   `q(x) = ∑ᵢ qᵢ(x)` with `qᵢ(x) = ∑ₙ Aᵢ√(nᵢ+1) conj(x(n+eᵢ)) x n` (`ladderDirForm`,
   `ladder_form_eq_sum_dir`), and so is the reference form `Q = ∑ᵢ Qᵢ`, `Qᵢ = ∑ₙ (nᵢ+1)‖x n‖²`
   (`dirWeight`); each `qᵢ` sees only the `i`-th occupation, the other coordinates merely slice it.
   Hence **`ladder_form_le_of_directional`**: any family of directional bounds
   `‖qᵢ‖ ≤ a Qᵢ + Sᵢ‖·‖²` yields `‖q‖ ≤ a Q + (∑ᵢ Sᵢ)‖·‖²`.  So the multidirectional constant —
   the "global constant on `Q(N^{1/2})`" — is **at most the sum of the directional constants**, and
   no improvement can come from the coupling of directions.  The termwise family
   `Sᵢ = Aᵢ²/(4a)` is admissible (`ladderDirForm_norm_le`), which is exactly why §10's AM–GM bound
   is the `∑ᵢ` of the directional shifts; and no admissible directional constant lies below the
   two-mode optimum (**`twoModeShift_le_of_twoModeBound`**: the kernel vector of
   `twoModeRatio_shift` is a directional state, `Qᵢ = α² + 2β²`, form `Aᵢαβ`, i.e. `A = Aᵢ/2`,
   `d = 1` in §11's normalization).  With `twoModeShift_lt_termwise` the directional constant is
   therefore sandwiched, for every `d`,
   `twoModeShift (Aᵢ/2) a 1 ≤ Sᵢ < Aᵢ²/(4a)`,
   and the sum of those gives the corresponding bracket for the whole form.  What the two-mode
   optimum is *not* is the global constant, and the reason is again exact rather than a caveat: the
   sharp `Sᵢ` is the top of the **ray** problem `√(n+1)x_{n+1}x_n` against `a(n+1)x_n²`, which
   carries no ambient dimension, no cut-off and no other coordinate.  That question is now answered
   (2026-11-04): `YangMillsFormClosureNonDiagonal` §11.3 proves the ray constant is
   **`B²/(4a) − a`** — one mass unit below the termwise `B²/(4a)`, because the shift `α = B/(2a)`
   removes exactly one mass unit from the occupation form and `a` is what one mass unit costs — and
   that it is sharp (`rayForm_le_sharp`, `ray_form_bound_iff`): the truncated Poisson vectors
   `α^m/√(m!)` satisfy the recurrence `√(m+1)u_{m+1} = αu_m` term by term, so the sum of squares
   vanishes and only `(B²/(4a))u_N²` is left uncovered, which is `o(‖u‖²)`.  Hence
   `twoModeShift (Aᵢ/2) a 1 ≤ Sᵢ ≤ Aᵢ²/(4a) − a`, and the global constant is at most
   `∑ᵢ (Aᵢ²/(4a) − a)`.  The transfer to the box is §11.4 of the same file: charging every raised
   edge to its head reindexes `Σ_{nᵢ+1<Λ}(nᵢ+1)‖x(n+eᵢ)‖²` as `Σ_m mᵢ‖x m‖² = Qᵢ − ‖x‖²`
   (`raiseWeightSum_eq`, `dirWeight_sub_mass`), which is where the single mass unit comes from, so
   the directional bound holds with `Sᵢ = Aᵢ²/(4a) − a` (`ladderDirForm_norm_le_ray`) and the global
   one with `∑ᵢ (Aᵢ²/(4a) − a)` (`ladder_form_norm_le_ray`).

What Phase 1 does **not** need, and what the plan does not ask of it: any statement about the
*interacting* theory or about the existence of a mass gap.  Those remain Phases 4–5, and the
separation `β∞ − θ∞ ≥ c₁Δ_ref` is still an input there (see the status of Phase 4).

---

### Phase 2: Quantum Channel Taming (The B. Simon Mechanism)

#### 2.1. Analytical Principle
For non-Abelian gauge models, classical flat directions do **not** imply a continuous spectrum in quantum mechanics. 
* By **Barry Simon’s Theorem** (*Some Quantum Mechanical Problems with a Clean Spectrum*, 1983), potentials of the form $V(x, y) = x^2 y^2$ on $L^2(\mathbb{R}^2)$ have **purely discrete spectrum** despite the infinite cross-shaped valleys along the $x$- and $y$-axes.
* **Physical Mechanism:** As $|x| \to \infty$ along a valley, the transverse potential $V_x(y) = x^2 y^2$ becomes an oscillator in $y$ with frequency $\omega(x) = |x|$. By the Heisenberg uncertainty principle, the zero-point energy of the transverse motion is:
  $$E_0(x) = \frac{1}{2} \hbar \omega(x) = \frac{1}{2} g |x| \xrightarrow{|x| \to \infty} \infty$$
* The "cross-sectional width" of the valley shrinks so rapidly ($w(x) \sim 1/\sqrt{g|x|}$) that quantum wave-packets cannot penetrate deeply into the valley without paying an infinite kinetic energy penalty.

#### 2.2. Mathematical Formulation for $SU(N)$ Field Space
**Correction (2026-11-08):** items 2–4 below are the original channel ansatz, not a proved
global inequality for `magPoly`. In particular the derivative/commutator cross term
prevents dropping the derivative piece from the square. S1 specifies the missing
localization, root-chart and error estimates.

For Yang–Mills on the product Hermite core $L^2(\mathbb{R}^{d_N})$:
1. Split the gauge fields into **Cartan modes** $A_{\parallel} \in \mathfrak{t}$ and **off-diagonal root modes** $A_{\perp} \in \mathfrak{su}(N) \setminus \mathfrak{t}$.
2. Expand the magnetic potential:
   $$V(A) = V_{\text{linear}}(A) + \frac{1}{4} g^2 \sum_{j, k} \|[A_j, A_k]\|^2 \ge \frac{1}{4} g^2 \sum_{\alpha \in \text{roots}} (\alpha(A_{\parallel}))^2 \|A_{\perp, \alpha}\|^2$$
3. Treat $A_{\perp}$ as an oscillator in the background of $A_{\parallel}$. The effective zero-point Hamiltonian on the Cartan subspace is:
   $$H_{\text{eff}}(A_{\parallel}) = -\frac{1}{2} \Delta_{\parallel} + \frac{1}{2} g \sum_{\alpha \in \text{roots}} |\alpha(A_{\parallel})|$$
4. Since $\sum_{\alpha} |\alpha(A_{\parallel})| \to \infty$ whenever $\|A_{\parallel}\| \to \infty$ outside the origin, $H_{\text{eff}}$ is **strictly confining** in all directions.

#### 2.3. Milestone 2: Formalizing the Effective Confining Barrier
* **Task:** Prove the functional inequality in Lean 4:
  $$\langle \psi, H_W \psi \rangle \ge \langle \psi, \left( -\frac{1}{2} \Delta + c_g \|A\| - C_0 \right) \psi \rangle \quad \forall \psi \in \mathcal{D}_{\text{Hermite}} \cap \mathcal{H}_{\text{phys}}$$
* **Deliverable:** A Lean module `BookProof.YangMillsEffectiveBarrier.lean` establishing that $H_W$ is bounded below by a globally coercive operator.
* **Status (2026-10-30): the mechanism is DONE; the domination inequality is the input, as an interface.**
  `BookProof.YangMillsEffectiveBarrier` (`BookProof/YangMillsEffectiveBarrier.lean`, no `sorry`)
  carries the Cartan/root split of the degree form of `BookProof.YangMillsFormDomination` —
  `parallelDegree` (the Cartan occupation `N` of a multi-index), `perpDegree`, `rootCount`, with
  `parallelDegree_add_perpDegree` splitting `∑ i, nᵢ` — and Simon's barrier at one root mode:
  `zeroPoint g N = ½ g √(N + ½) = transFreq/2`.  The mechanism's content is the growth, and that
  is proved: `zeroPoint_nonneg`, `zeroPoint_lt` (strictly increasing in the background) and
  **`zeroPoint_coercive`** — for every target `M` there is `K` with `M ≤ zeroPoint g N` for all
  `N ≥ K`.  On the field side this is `effPotential T g N = rootCount · zeroPoint g N` and
  **`simon_valley_lifted`**: with at least one root direction and `g > 0`, the effective energy
  along the Cartan valley exceeds any bound, so the valley is confined.  In its original
  two-dimensional form the model `simonPotential g x y = g²x²y²` has an *exactly* flat valley
  (`simonPotential_flat`) whose effective energy `simonEffective g x = zeroPoint g |x|` is coercive
  (`simonEffective_coercive`) — Simon's theorem's phenomenon, without its discreteness conclusion.
  The barrier is sublinear (`sqrt_le_add_quarter`, `zeroPoint_le_linear`: `√x ≤ x + ¼`), which is
  why it never competes with the kinetic term, and the transverse/longitudinal trade-off is
  `two_mul_sqrt_le`.  On the core the barrier is the quadratic form `barrierForm` (nonnegative for
  `g ≥ 0`, `barrierForm_zero_g` at zero coupling).
  The coupling is not a free parameter here: the quartic `:N²:` interaction contains the Cartan/root
  cross term `2 N_∥ N_⊥` (`crossDegreeForm`, and `quarticDegreeForm_ge_crossDegreeForm` proves the
  quartic form dominates it), which at background occupation `N` is an oscillator of frequency
  `√(2N + 1)` (`transFreq_sqrt_two`); with `g = √2` the barrier is exactly its zero-point energy
  (`zeroPoint_sqrt_two`).  So `zeroPoint (√2)` — not an arbitrary `g` — is the barrier the magnetic
  potential itself produces, which is what §2.2 item 2 (`½g²∑‖[A_j,A_k]‖²`) asserts.
  The §2.3 inequality is packaged as the structure `IsBarrierBound T g q`
  (`q ≥ degreeForm + barrierForm − C‖·‖²` on the Gauss–polynomial core); `formDomination_of_barrier`
  turns it into the Phase-4 `FormDomination` certificate (ratio `c₁`, shift `c₁μ₀ + C`), and
  `barrier_gap` gives the separation `c₁ Δ_ref` with the barrier included.

  **The inequality now holds for the Yang–Mills form `q_W` itself** (2026-10-30) —
  `BookProof.YangMillsMagneticQuartic` (`BookProof/YangMillsMagneticQuartic.lean`, no `sorry`).
  The magnetic energy of the field strength is, per mode, the sum of the squares of its components,
  `q_mag(c) = ∑_n (∑_a B_a(n)²)‖c n‖²` with `B_a(n) = ∑_i A_{a i} nᵢ` (`magComp`,
  `magneticEnergyForm`); in the canonical Cartan basis the components are the occupations
  themselves (`magComp_diag`).  Cauchy–Schwarz and `0 ≤ B_a ≤ N` give the two comparisons with the
  normal-ordered `:N²:` form,
  `quarticDegreeForm c ≤ d · q_mag(c)` (`quarticDegreeForm_le_magnetic`) and
  `q_mag(c) ≤ d · quarticDegreeForm c` (`magnetic_le_quartic`), i.e. the magnetic form *is* the
  quartic `:N²:` form up to the explicit factor `card`.  Since `q_W = degreeForm + q_N² + barrier`
  on the core, `barrierBound_quartic` transfers to `q_W`: **`barrierBound_yangMillsForm`** is
  `IsBarrierBound T g (yangMillsForm T g)` with the *same* explicit shift `C = K + (1 + K)²/4`,
  `K = rootCount T · g/2`, and **`yangMillsForm_certifiedGap`** is the §4.1 separation
  `c₁ Δ_ref ‖c‖² ≤ q_W(c) + C‖c‖²` on the vacuum-orthogonal sector.  So the interface is
  inhabited by `q_W` itself, not by a model of its interaction.  What remains is deriving the
  components `B_a` from the concrete potential (the `∂A + g[A,A]` normal ordering of
  `ChapterFockInteractionStability`) and the root-mode normal form; the form comparison no longer
  depends on either.

  **The Cartan components `B_a` are now derived, not assumed** (2026-10-30) —
  `BookProof.YangMillsFieldStrength` (`BookProof/YangMillsFieldStrength.lean`, no `sorry`).  The
  potential component is a *nested pair* `c† diag(A_a) c` — an outer creation–annihilation pair
  with the inner self-adjoint operator in between (`sandwich`).  **No normal ordering is needed**:
  the nested algebra multiplies pairs by composing the inner operators, so the contraction of
  Wick's theorem *is* the inner matrix product and the double-creation term is not in the algebra;
  and the one constant that could hide — the `+1` distinguishing `c c†` from `c†c` — is absent,
  since **`hopWord_pair_same`** shows the ordered pair acts on `n` by exactly `n_j`, with no
  constant term.  Consequently **`sandwich_diag_single`** gives the diagonal pair's eigenvalue
  `∑ j, m_j n_j` and **`sandwich_diag_magComp`** gives `B_a(n) = magComp A a n`; the energy form
  `½ ∑_a B_a²` is `magneticEnergyForm` read componentwise (`magneticEnergyForm_eq_sum`).

  **The assembly `F = ∂A + g[A,A]` and the root sector are now done, on the corpus's own
  operator** (2026-10-30) — `BookProof.Qym.ChapterYangMillsFieldStrengthSplit`
  (`BookProof/Qym/ChapterYangMillsFieldStrengthSplit.lean`, no `sorry`), which works with the
  field strength already in the repository rather than a model of it: `magPoly` of
  `BookProof.YangMillsHermite` (`B_{ia} = ε_{ijk}(∂_j A_{k,a} + f_{abc}A_{j,b}A_{k,c})` on the
  Gauss–polynomial core of `L²(ℝ⁹⁹)`, the `B` of `ymHamiltonian`) and the same shape in
  `BookProof.Sm.ChapterSmHamiltonian` (`smMagG`, `smMagW`, `smMagB` with the coupling `g_s`
  explicit).  Results: **`magPoly_eq_deriv_add`** splits it into `magDeriv` (linear in the
  configuration) plus `magComm` (the `g[A,A]` term); **`magOps_apply_eq`** is the same identity for
  the operators on the core, and both halves are symmetric (`magOpsDeriv_symmetricOn`,
  `magOpsComm_symmetricOn`) since both have real coefficients; **`two_smul_levi_contract`** shows
  the `ε`-contraction of *any* bilinear form is the contraction of its antisymmetrisation, so the
  non-abelian term is `½ ε_{ijk}[A_j,A_k]` and **`magComm_eq_zero_of_symmetric`** kills it on the
  commuting (Cartan) sector — which is exactly why the components there are the *linear* forms
  `magComp`.  Off the Cartan directions the root sector is quartic: in the `su(2)` root plane
  `[a₁E₊ + b₁E₋, a₂E₊ + b₂E₋] = (a₁b₂ − b₁a₂)H` (**`rootField_commutator`**) and the magnetic
  energy of that component is the **square** of the root determinant, `½‖[A₁,A₂]‖² =
  ‖a₁b₂ − b₁a₂‖²` (`root_energy`, `root_energy_real`), zero exactly on parallel amplitudes
  (`root_energy_eq_zero_iff`) and equal to `4 (Im(a₁\bar a₂))²` for hermitian fields
  (`root_energy_hermitian`).  And the reason no normal ordering arises in the potential is
  explicit: multiplication operators compose exactly, `mulOp (p * q) = mulOp p ∘ mulOp q`
  (`mulOp_mul`), so the quartic `A_{j,b}A_{k,c}` needs no Weyl symmetrisation — unlike the `πA`
  cross terms, where `[A_j, π_j] = i`.  Not claimed: that a general `f_{abc}` decomposes into
  `su(2)` root blocks, or any dynamical statement.

  **The split is carried to the Standard Model field strengths of record** (2026-10-30) —
  `BookProof.Sm.ChapterSmFieldStrengthSplit` (`BookProof/Sm/ChapterSmFieldStrengthSplit.lean`, no
  `sorry`), on `smMagG` (gluons, `f_{abc}` with `g_s`) and `smMagW` (weak bosons, `ε_{mbd}` with
  `g`) — the `B`'s that enter `smHamiltonian = ½ Σ π² + ½ Σ B²`.  **`smMagG_eq_deriv_add`** and
  **`smMagW_eq_deriv_add`** split each into `smDerivG`/`smDerivW` (linear) plus
  `smCommG`/`smCommW` (the `g[A,A]` term).  Each half has real coefficients
  (`realCoeff_smDerivG`, `realCoeff_smCommG`, and the `W` pair), so each is a *symmetric
  multiplication operator* on the Gauss–polynomial core (`smDerivG_symmetricOn`,
  `smCommG_symmetricOn`, `smDerivW_symmetricOn`, `smCommW_symmetricOn`), and the split is an
  identity of operators, not only of polynomials (`smFieldG_apply_eq`, `smFieldW_apply_eq`).
  `two_smul_levi_contract` is proved for the lattice dimension of the Standard Model as well, so
  **`smCommG_eq_quarter_bracket`** / **`smCommW_eq_quarter_bracket`** identify the non-abelian
  terms as `¼ ε_{ijk} g [A_j,A_k]` — the outer `½` is the one in the definition of `B`, the inner
  one comes from antisymmetrising the `ε`-contraction — and
  **`smCommG_eq_zero_of_symmetric`** / **`smCommW_eq_zero_of_symmetric`** kill them on the
  commuting (Cartan) sector, where the field strength is the derivative part alone.  Left as they
  are: the hypercharge `smMagB` (abelian, already linear, no commutator part) and the Higgs
  covariant derivative `smCovD` (a bilinear form whose non-abelian structure is the generator
  action `tgen`/`ygen` on the doublet, a multiplication by given matrices, needing no bracket
  identity).  The fermions are not part of `smHamiltonian`, so they play no role here either.

  **But the §2.3 inequality is now proved unconditionally for the quartic `:N²:` form**
  (2026-10-30) — the form the magnetic potential itself produces (see the cross-term computation
  above).  `barrierForm_le_linear` bounds the barrier linearly in the occupation
  (`rootCount·zeroPoint g N ≤ K (N+1)`, `K = rootCount·g/2`, from `zeroPoint_le_linear`), and
  **`barrierBound_quartic`** (`BookProof/YangMillsEffectiveBarrier` §6) is the instance
  `IsBarrierBound T g (quarticDegreeForm)` with the explicit shift `C = K + (1 + K)²/4`: the quartic
  grows like `N²` and pays for the kinetic degree form *and* the `√N` barrier at once.  Through the
  existing chain this gives `quarticFormDomination` (a `FormDomination` for the pure interaction
  form, ratio `c₁`, shift `c₁μ₀ + C`) and **`quartic_certified_gap`**: on the vacuum-orthogonal
  sector `c₁ Δ_ref · ‖c‖² ≤ q_N²(c) + C‖c‖²`.  So in the `:N²:` model the separation `c₁ Δ_ref` no
  longer depends on the unproved estimate; what remains is the identification `q_W = q_N²` itself.
  Nothing here claims a discrete spectrum for `H_W`.

---

### Phase 3: Construction of a Solvable Gapped Reference Operator $H_{\text{ref}}$

Rather than attempting to calculate the spectrum of $H_W$ exactly, construct a reference operator $H_{\text{ref}}$ that satisfies three conditions:
1. It is explicitly solvable on the product Hermite core (e.g., an anisotropic harmonic oscillator or a radially symmetric gapped system).
2. Its eigenvalues and spectral gaps are known in closed form:
   $$\sigma(H_{\text{ref}}) = \{\mu_0, \mu_1, \mu_2, \dots\}, \quad \mu_1 - \mu_0 \ge \Delta_{\text{ref}} > 0$$
3. It lower-bounds $H_W$ at the quadratic-form level.

#### 3.1. Construction of $H_{\text{ref}}$
On the $d_N$-dimensional Gauss–polynomial core (PDF Ch. 27.9, where $d_3 = 99$ for $SU(3)$):
$$H_{\text{ref}} = \sum_{k=1}^{d_N} \left( -\frac{\partial^2}{\partial x_k^2} + \omega_k^2 x_k^2 \right) + V_0(P)$$
where:
* $\omega_k > 0$ are the harmonic frequencies of the background Gaussian measure (`PhysHSGaussian`).
* $V_0(P)$ is a parity/charge projection that assigns energy $0$ to the vacuum state $\Omega$ and energy at least $\Delta_{\text{ref}} = \min_k \omega_k$ to any state orthogonal to $\Omega$ (or odd under parity).

#### 3.2. Milestone 3: Closed-Form Spectrum of $H_{\text{ref}}$
* **Task:** Formalize the spectrum of $H_{\text{ref}}$ in Lean 4 using the existing harmonic oscillator theorems (`BookProof.HarmonicOscillator.harmonicOscOp`):
  ```lean
  theorem href_spectral_gap (k : ℕ) :
    ∀ ψ ∈ D(H_ref), ψ ⊥ Ω → ⟨ψ, H_ref ψ⟩ ≥ (μ₀ + Δ_ref) ‖ψ‖²
  ```
* **Deliverable:** `BookProof.ChapterReferenceGap.lean`.
* **Status (2026-10-30): DONE**, `BookProof.ReferenceGap` (`BookProof/ChapterReferenceGap.lean`, no `sorry`).
  The `d`-dimensional symbol `refEnergy ω n = ∑ i, ωᵢ (nᵢ + ½)` is a port of physlib's
  `QuantumMechanics.HarmonicOscillator.eigenEnergy` (`ℏ = 1`, general `ω`) together with
  `refEnergy_strictMono`; at `d = 1`, `ω = 1` it is this repository's `harmonicSymbol`
  (`refEnergy_one_eq_harmonicSymbol`), so it sits on `harmonicOscOp`.  The gap is
  `refGap ω = min_k ω_k`, positive and attained (`refGap_pos`, `exists_refGap_eq`), and every
  excited level clears the vacuum by it (`refEnergy_ge_vacuum_add_gap`).  On the
  Gauss–polynomial core (finite coefficient families `(Fin d → ℕ) →₀ ℂ`) the milestone is
  `href_spectral_gap` with `coreNormSq`/`coreForm` as `‖ψ‖²` and `⟨ψ, H_ref ψ⟩`, the parity
  sector is `href_spectral_gap_of_parity`, and the bound is attained at the vacuum
  (`coreForm_vacuum`), so `Δ_ref` is the exact gap there.  Not done here: the `L²` closure
  of the core (basis expansion/summability) and the Phase-4 form domination.

---

### Phase 4: Relative Form Bounding in Lean 4

Once $H_{\text{ref}}$ is constructed, the analytical lower bound on the separation $\beta_\infty$ is derived by proving that $H_W$ dominates $H_{\text{ref}}$ in the sense of quadratic forms.

#### 4.1. The Form-Domination Inequality
Prove that there exist constants $c_1 > 0$ and $c_2 \in \mathbb{R}$ such that on the common core $\mathcal{D}$:
$$q_{H_W}(\psi) \ge c_1 \, q_{H_{\text{ref}}}(\psi) - c_2 \|\psi\|^2 \quad \forall \psi \in \mathcal{D}$$

By the variational minimax principle (Courant–Fischer):
* Ground state: $\lambda_0(H_W) \ge c_1 \mu_0 - c_2$.
* First excited state (or lowest state in the orthogonal/odd sector): 
  $$\lambda_1(H_W) \ge c_1 \mu_1 - c_2$$
* **Correction (2026-11-08): these two lower bounds cannot be subtracted.** With an
  independent ground upper bound $\lambda_0(H_W)\le U_0$, min–max instead gives
  $$\lambda_1(H_W)-\lambda_0(H_W)\ge c_1\mu_1-c_2-U_0.$$
  This is useful only when its right-hand side is positive and the relevant min–max
  levels and invariant sector have been identified. See S2 for the separate absolute
  one-particle bound needed by the outer-vacuum gap theorem.

#### 4.2. Leveraging Existing *Timepiece* Modules
This step directly integrates into existing modules:
* Use `BookProof.ChapterFockFieldPerturbation.lean` to control the cross-terms between linear gradients and the cubic/quartic non-Abelian potential.
* Use `BookProof.ChapterFockInteractionStability.lean` to convert relative form bounds into explicit spectral shift inequalities.

#### 4.3. Milestone 4: Form-Domination Certificate
* **Task:** Prove in Lean 4:
  ```lean
  theorem ym_form_dominates_href :
    ∃ (c₁ : ℝ) (c₂ : ℝ), c₁ > 0 ∧
    ∀ ψ ∈ D_core, quadForm H_W ψ ≥ c₁ * quadForm H_ref ψ - c₂ * ‖ψ‖²
  ```
* **Deliverable:** `BookProof.YangMillsFormDomination.lean`.* **Status (2026-11-04): the implication, the domination inequality on the Gauss–polynomial core,
 the `L²` closure of that core, the Faris–Lavine comparison for a non-diagonal interaction, and
 the `L²` lift of the *interacting* form — its bottom bound *and* its Faris–Lavine comparison
 with relative bound `a < 1`, on the form domain — are DONE** (`BookProof.YangMillsFormClosure`,
 `BookProof.YangMillsFormClosureNonDiagonal`); what remains open is the *uniformity in the
 cut-off* of the Hilbert–Schmidt / relative bound, as described at the end of this item.
  `BookProof.YangMillsFormDomination` (`BookProof/YangMillsFormDomination.lean`, no `sorry`)
  carries the certificate as a structure, `FormDomination ω q` = ratio `c₁ > 0`, shift `c₂`, and
  `∀ c, c₁ · coreForm ω c − c₂ · coreNormSq c ≤ q c` on the Phase-3 core.
  `coreForm_ge_vacuum` puts the vacuum at the bottom of the reference form, so domination also
  bounds the ground level: `ground_bound` gives `c₁μ₀ − c₂`, `excited_bound`
  (`c 0 = 0`) gives `c₁(μ₀ + Δ_ref) − c₂`, and `certified_separation`/`certified_gap_pos` show
  the difference is exactly `c₁ Δ_ref > 0` — the uniform separation `β_∞ − θ_∞`.  The certificate
  is inhabited (`formDomination_self`, `q_ref` dominates itself), so the structure is not
  vacuous.  A **concrete, non-self-referential inhabitant** is `freeFormDomination`: the free
  (quadratic) part's form on the Hermite core — the *degree* form
  `degreeForm c = ∑ n, (∑ i, nᵢ)‖c n‖²`, i.e. the form of `−Δ` in oscillator units — dominates
  the reference form with ratio `c₁` and shift `c₂ = c₁μ₀` whenever `0 < c₁` and `c₁ωᵢ ≤ 1`
  (`scaled_refEnergy_sub_zero_le_degree` is the pointwise inequality; `exists_free_ratio`
  shows such a `c₁` always exists).  That instance yields a concrete gap:
  `degreeForm_ge_gap` — on the vacuum-orthogonal sector the kinetic form is at least
  `c₁Δ_ref · ‖c‖²`.  The **interacting (quartic) part** enters through monotonicity, not through a
  new estimate: the magnetic term is a sum of squares, so its form is nonnegative, and
  `FormDomination.mono` (a certificate for `q` is one for any `q' ≥ q`) shows it cannot spoil the
  comparison — `interactingFormDomination` is the certificate for
  `degreeForm + quarticDegreeForm` (`quarticDegreeForm` is the normal-ordered `:N²:` quartic),
  and `interactingForm_ge_gap` keeps the gap.  The Yang–Mills form itself is the last piece, and it
  is supplied by Phase 2, not by a new estimate: `yangMillsFormDomination`
  (`BookProof/YangMillsMagneticQuartic.lean`, the section “The consequence for `q_W`”) is the certificate
  `BookProof.YangMillsFormDomination.FormDomination ω (yangMillsForm T g)` with ratio `c₁` and shift
  `c₂ = c₁μ₀ + quarticShift T g`, `quarticShift T g = K + (1 + K)²/4`, `K = rootCount T · g/2`, so
  the plan's `ym_form_dominates_href` is inhabited by the Yang–Mills form of record and not by a
  model of it.
  The route that produces it is Phase 2: `BookProof.YangMillsEffectiveBarrier.formDomination_of_barrier`
  shows that a bound `q_W ≥ degreeForm + barrierForm − C‖·‖²` (`IsBarrierBound`, the §2.3 milestone
  with Simon's zero-point barrier included) already yields the certificate, with shift `c₁μ₀ + C`,
  and `barrier_gap` then gives the same `c₁ Δ_ref` separation.  So the remaining inequality may be
  taken in either form; the barrier version is the one the physics argument naturally produces,
  and it is now *proved* for the quartic `:N²:` form (`barrierBound_quartic`) **and for `q_W` itself**
  (`barrierBound_yangMillsForm`, §2.3 above), so neither the interface nor its `q_W` instance is an
  assumption any more; it also holds with shift `0` (`barrierBound_yangMillsForm_zeroShift`: the
  quartic form is nonnegative and sits in `q_W` beside both terms the inequality needs).

  **What the completed inequality does *not* depend on, and what is still open.**  The components
  are derived, not assumed: `B_a` is `magComp` read off the nested pair `c† diag(A_a) c`
  (`sandwich_diag_magComp`, §2.3), `F = ∂A + g[A,A]` splits on the corpus's own `magPoly`
  (`magPoly_eq_deriv_add`, `magComm_eq_zero_of_symmetric`, and the `smMagG`/`smMagW` twins), and
  the root sector is quartic with energy `‖a₁b₂ − b₁a₂‖²` (`rootField_commutator`, `root_energy`,
  `root_energy_eq_zero_iff`) — so the field-strength components and the root-mode structure are not
  inputs of §4.3, and the inequality needs neither the unbounded charge of Phase 1 nor the
  perturbation theory of §4.2.  The **`L²` closure of the Gauss–polynomial core** — the step this
  paragraph used to name as open — is now proved in `BookProof.YangMillsFormClosure`
  (`BookProof/YangMillsFormClosure.lean`, no `sorry`).  `L2 d = ℓ²(Idx d, ℂ)` receives the core by
  `coreEmbed` with `‖coreEmbed c‖² = coreNormSq c` (`norm_sq_coreEmbed`) and dense range
  (`dense_range_coreEmbed`, from `lp.hasSum_single` and the truncations).  All forms of the
  chapter are diagonal in the multi-index, `diagonalForm f c = ∑ n ∈ c.support, f n ‖c n‖²`, and
  the closed form `closedForm f x = ∑' n, ofReal (f n) · ofReal (‖x n‖²)` is *the closure of the
  core form*: it extends it (`closedForm_coreEmbed`), it is lower semicontinuous
  (`lowerSemicontinuous_closedForm`), and it is the supremum of the core forms of the truncations
  (`closedForm_eq_iSup_truncate`).  Domination transfers with no loss: `formDomination_symbol`
  reads a certificate as the symbolwise inequality `c₁μ(n) − c₂ ≤ g(n)`, and
  `formDomination_closed` gives
  `ofReal c₁ · closedForm μ x ≤ closedForm g x + ofReal (max c₂ 0) · closedNormSq x` for every
  `x : L²`.  The form of record is covered: `yangMillsForm T g` is diagonal
  (`Barrier.yangMillsForm_eq_diagonalForm`), so `yangMillsForm_closed` transfers its certificate
  and `closed_yangMillsGap` gives the `c₁Δ_ref` separation on the whole vacuum-orthogonal sector
  of `L²`.  What the closure still does not supply is the statement about the *spectrum* of `H_W`
  — discreteness and a mass gap need the self-adjoint operator, not only its closed form.

  **The non-diagonal interaction, on the core and on `L²` (2026-11-04).**  The second half of that boundary —
  "not for a magnetic interaction mixing multi-indices" — is addressed in
  `BookProof.YangMillsFormClosureNonDiagonal` (`BookProof/YangMillsFormClosureNonDiagonal.lean`, no
  `sorry`), and by the *Faris–Lavine* route rather than the termwise one.  The interaction is a
  kernel `K : (Fin d → ℕ) → (Fin d → ℕ) → ℂ` with kernel form
  `kernelForm K c = ∑ m ∈ supp c, ∑ n ∈ supp c, Re(K m n · c n · conj(c m))`, which couples
  distinct multi-indices whenever `K` is off the diagonal — the magnetic terms the diagonal theory
  cannot see.  The form bound the interaction enters through is a **Hilbert–Schmidt** one:
  `kernelForm_sq_le` is the two-index Cauchy–Schwarz inequality (square of the absolute form ≤
  Hilbert–Schmidt sum × `coreNormSq²`), so a kernel whose finite-square sums are bounded by `σ²`
  obeys `abs_kernelForm_le_of_hs`: `|kernelForm K c| ≤ σ · coreNormSq c` for **every** core state,
  with no support restriction.  `farisLavine_domination` is the comparison itself: if `q'`
  dominates the reference form with ratio `c₁` and shift `c₂`, and `|qK| ≤ a q' + b‖·‖²` with
  relative bound `a < 1`, then the **sum form** `q' + qK` dominates with ratio `(1 − a)c₁ > 0` and
  shift `(1 − a)c₂ + b` — the interaction may lower the form, and the factor `1 − a` is what that
  costs; the ratio never reaches zero, so the certified separation survives.  The bounded case is
  separate and sharper in the ratio: `farisLavine_of_bounded_interaction` (`a = 0`) keeps `c₁`
  unchanged and adds only `b` to the shift.  A concrete, genuinely off-diagonal instance is
  `hoppingKernel m₀ n₀` (the matrix unit at `(m₀, n₀)`): its Hilbert–Schmidt sums are bounded by
  `1` (`hoppingKernel_sq_sum_le`), so `abs_hoppingForm_le` gives the form bound with `σ = 1`, and
  **`hopping_farisLavine`** concludes that the Yang–Mills certificate plus the hopping interaction
  still dominates with the *same* ratio `c₁` and shift `c₂ + 1`.  `hopping_couples` shows the
  interaction really does read a product of coefficients rather than moduli — at `a₀ = b₀ = 1` it is
  `1`, at `a₀ = 1, b₀ = i` it is `0`, although both states have the same coefficient moduli — so no
  diagonal form can represent it.  **The `L²` lift of the interacting form is proved (2026-11-04)**:
  §5 of the same module defines `closedKernelForm K x` as the weighted double series over all of
  `Idx d × Idx d` (absolutely convergent for every `x : L²`), bounds it by `σ‖x‖²` for the *same*
  `σ` (`abs_closedKernelForm_le`, Hölder with exponents `2, 2`), identifies it with `kernelForm` on
  the core (`closedKernelForm_coreEmbed`), and proves the bottom bounds on the form domain:
  `closed_diagonal_add_kernelForm_ge` and `closed_sector_bottom_ge_interacting`.  So, *when the
  total Hilbert–Schmidt mass is finite*, the off-diagonal interaction is a bounded form
  perturbation of the closed diagonal form — continuous, hence closed on the same domain — and
  Phase 5's bottom statements hold on `L²`, not only on the core.  The **ratio** is carried over
  as well, in §6: `closed_farisLavine_domination` states `c₁ (closedForm μ x).toReal ≤
  (closedForm g x).toReal + closedKernelForm K x + shifts` with the relative bound `a < 1` intact,
  the finiteness `closedForm g x ≠ ⊤` being the only extra hypothesis.  **The cut-off uniformity is now
  proved on the box (2026-11-05).**  §11.4's ray decomposition gives the ladder the constant
  `Σᵢ (Aᵢ²/(4a) − a)` with the relative bound `a` *chosen* rather than measured, and §12.1 of the
  same module carries it to the cut-off: `sum_dirWeight_eq` identifies the sum of the directional
  reference forms with the degree symbol `Σₙ (|n| + d)‖x n‖²`, so `ladder_form_le_degree` bounds
  the ladder form by `a · degree + (Σᵢ (Aᵢ²/(4a) − a)) · mass`, and at `a = 1/2`
  (`ladder_form_le_degree_half`) the shift is `(Σᵢ Aᵢ²)/2 − d/2`.  **Neither constant mentions `Λ`**,
  so the relative bound is uniformly bounded away from `1` and the Hilbert–Schmidt branch — whose
  constant was `√(m_Λ)`, of order `Λ^{(d+1)/2}` — is no longer what the cut-off argument rests on.
  The `L²` transfer is proved as well (§12.2 of the same
  module, 2026-11-05): `abs_closedKernelForm_boxKernel_le` bounds
  `closedKernelForm (boxKernel Λ A) x` by `a · (closedForm degree x).toReal
  + max (Σᵢ (Aᵢ²/(4a) − a)) 0 · ‖x‖²`, and `closed_farisLavine_boxKernel` hands that bound to §6's
  `closed_farisLavine_domination`, so the ladder interaction enters the comparison at ratio
  `(1 − a)c₁ > 0` with `a ∈ (0,1)` chosen and a shift free of `Λ`.  **The cut-off uniformity of the
  relative bound is therefore closed end to end, on the closed form.**  So
  Phase 5's `c₁Δ_ref` is certified on the core for the off-diagonal case, and on `L²` for the
  diagonal one at full strength — with the interacting term bounded below on `L²` by `−σ‖x‖²`,
  which preserves the *bottom* and not yet the *ratio* of the separation.

---

### Phase 5: Discharging Hypotheses in the Verification Pipeline

Assume an actual continuum spectral exclusion and positive Temple denominator have
been established analytically (S2–S3), rather than inferred from reference thresholds.
The formulas below require that additional input; they do not construct it.

#### 5.1. Supplying the Missing Input to Temple's Inequality
In `BookProof.ChapterRitzCertificate.lean`, replace the open hypothesis with the analytical bound:
$$\beta_\infty := \theta_\infty + c_1 \Delta_{\text{ref}}$$
The Temple denominator is now uniformly bounded away from zero for **all** approximation orders $n$:
$$\beta_n - \theta_n \ge \frac{1}{2} c_1 \Delta_{\text{ref}} > 0 \quad \forall n \ge n^*$$
Consequently, the Temple uncertainty:
$$\delta_n = \frac{\eta_n^2}{\beta_n - \theta_n} \le \frac{2 \eta_n^2}{c_1 \Delta_{\text{ref}}}$$
is strictly controlled. 

* **Status (2026-10-30): §5.1 is DONE; §5.2's arithmetic is DONE, its analytic transfer is not.**
  `BookProof.TempleSeparationBound` (`BookProof/Sirk/ChapterTempleSeparationBound.lean`) now carries
  the uniform residual bound: `temple_uncertainty_le_of_residual` proves §5.1's
  `δ_n = ε_n²/(β_n − θ_n) ≤ ε_n²/c ≤ η_n²/c` under `β − θ ≥ c`, and
  `certified_edge_of_uniform_residual` is the certificate statement `θ − η²/(c₁Δ_ref) ≤ l` with
  the analytic constant.  §5.2's displayed inequality is
  **`continuum_gap_unconditional`**: with `c₁, Δ_ref > 0`, a uniform residual `η_max` on the
  odd-sector vector and the variational upper bound `l_even ≤ θ_even`, the gap obeys
  `(θ_odd − θ_even) − 2η_max²/(c₁Δ_ref) ≤ l_odd − l_even`, and `continuum_gap_positive` shows it
  is strictly positive once the Ritz separation exceeds the correction — so the denominator no
  longer degrades with the order.  The transfer across the limit is in
  `BookProof.TempleContinuumGap` (`BookProof/Sirk/ChapterTempleContinuumGap.lean`): a spectral
  separation gives a *quantitative* gap at the window centre, `gapAt_of_separation`
  (`((β−l)/2)‖x‖ ≤ ‖(A − (l+β)/2)x‖`, from Pythagoras plus the Temple factor
  `factor_nonneg_of_separation`), at the plan's constant `gapAt_of_form_domination`
  (`c₁Δ_ref/2` at `l + c₁Δ_ref/2`), and by `SpectralGapStability.gapAt_of_tendsto` it survives an
  **operator-norm** limit unchanged (`gap_survives_norm_limit`), leaving a hole
  `c₁Δ_ref/2` in the limit's spectrum (`notMem_spectrum_of_separation_limit`,
  `continuum_gap_of_form_domination`).  The **strong-resolvent** mode of the same hypothesis is
  proved too (§6 of the chapter, 2026-10-31): `certifiedResolvent` is the left inverse of
  `A − λ` the gap guarantees, with `certifiedResolvent_left` and `certifiedResolvent_norm`
  (`‖Rξ‖ ≤ ‖ξ‖/d`); `gap_survives_strongResolvent` turns **pointwise** convergence of those
  certified resolvents to a left inverse of `B − (l+b)/2` into `GapAt B ((l+b)/2) ((b−l)/2)`,
  **without** assuming the uniform bound (it is `certifiedResolvent_norm`, read off the
  separation), and `continuum_gap_of_form_domination_strongResolvent` is the same at the plan's
  constant `c₁Δ_ref/2`, together with the spectral hole
  (`notMem_spectrum_of_strongResolvent_limit`).  The uniform bound is therefore free in both modes;
  what is still conditional is the uniform `SpectralSeparation` at the analytic constant, as §5.1
  assumes, and the fact that the truncation family converges at all — in either mode.

#### 5.2. Transferring Across the Strong-Resolvent Limit
Because $H_n \to H_F$ strongly in the resolvent sense (`weyl_hashimoto_selects_friedrichs`), apply the strong-resolvent spectral theorem (derived from Reed–Simon VIII.24 as discussed in the previous section):
```lean
theorem continuum_gap_unconditional :
  gap(H_F) ≥ (θ_odd - θ_even) - (2 * η_max² / (c₁ * Δ_ref)) > 0
```
**Correction (2026-11-08):** this is a historical schematic target, not an unconditional
continuum theorem. Its separation, residual, sector and limit hypotheses must be supplied.
The outer `dGamma` lift additionally needs a strictly positive absolute one-particle form
bound; an even/odd inner excitation gap alone does not supply it. See S2–S4.

* **Status (2026-10-31): the nested-Fock lift, the coincident-point product and both convergence
modes (operator-norm and strong-resolvent) are now proved; the analytic separation and the fact
that the truncations converge are not.**  `BookProof.TempleContinuumGap`
  (`BookProof/Sirk/ChapterTempleContinuumGap.lean`) §3–4 put the lift on the actual Timepiece
  structure rather than beside it:
  - *nested Fock space / number conservation.*  A separation `spec T ⊆ {l} ∪ [β, ∞)` bounds the
    one-particle operator below (`sub_const_nonneg`, `form_gap_of_separation`), and
    `nestedFock_gap_of_separation` / `nestedFock_gap_of_certified_edge` lift it to the nested Fock
    space: `dΓ(opCol b A)` — built from `a†_j a_k` only, hence outer-particle-conserving —
    annihilates the vacuum and has Fock gap `l` on every vacuum-orthogonal finite-occupation
    state.  At the plan's constant the same theorem also delivers the one-particle `GapAt` of
    §5.1, so the two sides meet in one statement.
  - *the same-point product of outer fields.*  The interaction is a polynomial in the fields, so
    its coefficients contain products at a coincident Euclidean point, where a product of
    distributions is ambiguous.  The formalism never forms it: `dft_samePointProduct` (the
    product-to-convolution theorem) makes the momentum transform of the same-point product the
    convolution `n⁻¹ Σ_p F̂(p) Ĝ(k−p)`; `dft_mul_momentumCol` shows multiplication by a symbol is
    the momentum-transfer matrix `(k,i) ↦ n⁻¹V̂(k−i)` — an ordinary number-preserving
    one-particle matrix; `momentumCol_samePointProduct` shows the coefficient of a product of two
    fields is itself the convolution `n⁻² Σ_{p+q=k−i} F̂(p) Ĝ(q)`, every term carrying conserved
    momentum; `samePointProduct_form_eq_momentum` identifies the *form* the Phase-4 domination
    evaluates with that momentum convolution (Plancherel, `sum_conj_dft_mul_dft`); and
    `samePointProduct_real_self_form_nonneg` gives the positivity of the squared real field, i.e.
    the `IsPosCol`-shaped input the `dΓ` lift consumes.
  - *the strong-resolvent mode of the transfer.*  Both modes of §5.2's hypothesis are now proved:
    the operator-norm one (`gap_survives_norm_limit`) and the strong-resolvent one (§6:
    `gap_survives_strongResolvent`, `notMem_spectrum_of_strongResolvent_limit`,
    `continuum_gap_of_form_domination_strongResolvent`), the latter from pointwise convergence of
    the certified resolvents alone — strong-resolvent convergence is *weaker* than norm
    convergence, so this is the mode a truncation family actually delivers.
  - *the uniform separation at the operator level (2026-11-05).*  `BookProof.YangMillsFormClosureND`
    §13 now builds the operator the cut-off closed forms define: `diagCLM c hM` on `L²`,
    self-adjoint (`diagCLM_isSelfAdjoint`), whose form on the cut-off `s` is exactly
    `diagonalForm c (truncate x s)` (`re_inner_diagCLM_cutoff`) — for a bounded symbol the form is
    closed as it stands, so its Friedrichs extension is the operator itself.  The minimax statement
    is proved pointwise, without any spectrum computation, because the Rayleigh quotients of a
    diagonal operator are the symbol values: a symbol that is `l` or at least `l + c₁Δ` everywhere
    gives `GapAt A (l + c₁Δ/2) (c₁Δ/2)` (`gapAt_diagCLM_of_symbol_separation`), and
    `cutoff_operator_uniform_gap` gives the cut-off family a self-adjoint operator with gap
    `c₁Δ/2` at `c₁Δ/2` whose constants do **not** involve the cut-off `s`.
    `cutoff_operator_interacting` adds a bounded self-adjoint interaction and loses exactly `‖K‖`
    (the Faris–Lavine step in the bounded mode).
  - *the convergence, and the gap of the limit (2026-11-05).*  §14 supplies the left end §5.2 was
    missing.  The cut-off family does **not** converge in operator norm — the symbol changes on an
    ever larger box, so `‖A_s − A‖` is governed by the symbol outside `s` — hence the mode is strong
    convergence.  `coordBox` is a monotone cofinal family of boxes, `tendsto_tail_coordBox` proves
    that the cut-off tail of a state vanishes (the partial sums over a cofinal family converge to
    the whole `∑'`), `tendsto_diagCLM_cutoff` assembles the strong limit, and
    `gapAt_of_strong_tendsto` transfers a uniform `GapAt` because a lower bound valid at every
    approximant passes to the limit of norms.  The result is `gapAt_cutoffLimit` (`GapAt` at
    `c₁Δ/2`) and `notMem_spectrum_cutoffLimit` (the window centre is not in the spectrum), with no
    cut-off in the constants.  §15 then removes §13's global bound: `cutoffBound` bounds a cut-off
    of an unbounded symbol by a finite sum, so the §12.2 degree symbol enters the operator picture
    (`re_inner_diagCLM_cutoffSymbol`), and `gapAt_cutoffDegreeSymbol` reads its box gap `d/2`.
    §16 states Kato–Rellich at a relative bound below one: `katoRellich_gap` turns
    `‖K x‖ ≤ a‖A x‖ + b‖x‖` with `a < 1` into self-adjointness plus a gap
    `(1 − a)dd − (a|lam| + b)`, and `cutoffLimit_interacting` applies it to §14's limit.
  - *the limit operator, and the resolvent mode (2026-11-05).*  §17 constructs the operator the
    cut-offs are cut-offs *of*: multiplication by the unbounded symbol on the states with summable
    weighted squares.  It is symmetric on that domain, and its resolvent is a **bounded** operator
    (`‖R ξ‖ ≤ δ⁻¹‖ξ‖`) because `(c n − lam)⁻¹` is bounded once the symbol keeps its distance from
    `lam`; both inverse identities hold, so the gap holds on the domain and the degree symbol's
    operator is gapped by `d/2` at `d/2` — the same constant as the box gaps of §15.  §18 then
    discharges §5.2's hypothesis *literally*: the cut-off resolvents are the reciprocal-symbol
    operators, they converge pointwise to the limit resolvent (the symbols agree on the box and are
    both bounded off it), and with the limit's left inverse the strong-resolvent transfer lemma
    yields the gap and the spectral hole with **no hypothesis remaining**.  The same convergence
    holds for the degree cut-offs, whose limit is the unbounded resolvent.
  - *self-adjointness of the unbounded operator (2026-11-05).*  §19 supplies what §17 left open, and
    it does so by **Faris–Lavine**, not by a Friedrichs form: the criterion needs a positive `N` on
    the same domain and a commutator bound, and no closability or semiboundedness of a form.  The
    symbol is real, so `N = T` makes the commutator form vanish identically and the bound hold with
    constant `0`; the two hypotheses that remain are the paper's — the form is nonnegative (where
    the symbol is assumed nonnegative) and `T + 1` is onto (the resolvent at `−1` in disguise, the
    reciprocal of `c n + 1` being bounded by `1`).  The conclusion is trivial deficiency, hence a
    self-adjoint operator on a domain containing the operator's own domain and agreeing with it
    there; the finite-support states are dense, so the extension theory applies.  The degree
    symbol's operator is the instance.
  - *the spectrum of the unbounded symbol (2026-11-05).*  §20 needs no extension theory: the
    diagonal operator is self-adjoint on its **maximal** domain.  Testing the representing identity
    of the adjoint domain against coordinate vectors reads off `c n · φ n = η n`, so the adjoint
    domain sits inside the domain (`memDom_of_mem_adjointDomain`) and, by §17's symmetry, equals it:
    `adjointDomain_diagSubLin`.  The bundled `UnboundedSelfAdjoint` `diagUnbSelfAdjoint` is then the
    input of the workspace's unbounded spectral theorem — `unbounded_multiplication_model_general`
    of `BookProof.ChapterUnboundedSpectralModel`, the Cayley route — applied as
    `diagUnb_multiplication_model`.  The concrete spectral statement is elementary and exact:
    `InResolventSet` (bounded two-sided invertibility of `T − lam`) is equivalent to a positive
    distance between `lam` and the symbol's range (`inResolventSet_iff_exists_gap`), so the spectrum
    is the **closure of the range of the symbol** (`closure_range_eq_compl_resolvent`).
  - *form→operator, the Yang–Mills operator, and Källén–Lehmann (2026-11-05).*  §21 supplies the
    step §5–§6 recorded as missing: for a bounded symmetric perturbation the sum form
    `q_c + q_K` **is** the quadratic form of the self-adjoint operator `T + K` on the maximal
    domain (`diagSumLin_isSelfAdjointOn`, `re_inner_diagSum`), its form domain `∑ |c n| ‖x n‖² < ∞`
    contains the operator domain and is dense, and the lower bound `θ − σ` is read off on it.  §22
    then identifies the Yang–Mills one-particle operator: the form of record is diagonal, its symbol
    is `N + N² + rootCount·zeroPoint` in the occupation, and the closed form of that symbol *is*
    `q_W` on the core and the quadratic form of `diagUnb` of it on the domain — so the operator is
    the diagonal one, not an abstract `T` the form merely dominates.  Its spectrum is
    `{B} ∪ [B + 2, ∞)` with `B = rootCount·g/(2√2)` the vacuum barrier: **the gap above the vacuum
    is exactly `2`**, and the barrier shifts the spectrum without changing the spacing.  `OSReconstruction.Clustering` §6 closes
    the Källén–Lehmann direction for atomic spectral measures — masses above `m` decay the
    two-point function at rate `m` with the sharp constant, and decay at rate `m` forces every
    positively weighted mass to be at least `m`, so the rate *is* the bottom of the mass spectrum —
    and turns such a representation of the connected correlators into `SchwingerClustering`.
  - *Kato–Rellich at `a < 1`, non-atomic Källén–Lehmann, and the reduced sector (2026-11-05).*
    `BookProof.YangMillsFormKLMN` §23 proves the **KLMN theorem at form level** for diagonal forms:
    the form norm is finite exactly on `formDom` (`formENN_ne_top_iff`), it is lower semicontinuous
    in `L²` (`formENN_le_of_tendsto`, `formTsum_lsc`, `formDom_of_tendsto` — Fatou on the monotone
    partial sums of the sign-free series), the sum form's domain is the *unperturbed* one whenever
    `|b n| ≤ a c n + β` with `a < 1` (`formDom_add_of_relativeBound`,
    `formDom_of_relativeBound_add`), it is bounded below by `(1 − a)θ − β` on that domain
    (`formSum_ge_formDom`), and it is the quadratic form of the self-adjoint `diagUnb (c + b)`
    (`klmn_selfAdjoint`, `klmn_form_eq_inner`, `klmn`).  So the branch the continuum needs is a
    theorem about the form, not a hypothesis.  §24 identifies the **reduced sector's magnetic
    slot** with §22's diagonal one: the transverse sector is invariant under the diagonal operator
    (`diagUnb_mem_reducedSector` — no coordinate mixing, hence no off-diagonal ladder can appear by
    restriction), the barrier is the constant vacuum value there (`yangMillsSymbol_on_sector`), and
    the gap `2` survives the restriction with a strictly positive rate (`sector_gap`,
    `sector_gap_pos`).  `OSReconstruction.Clustering` §7 removes atomicity from the
    Källén–Lehmann step: for an arbitrary finite Borel measure, `laplace_le_of_massGap` gives decay
    at the gap's rate and `measure_Iio_eq_zero_of_laplace_decay` forces a measure to vanish below
    the rate, so the rate is the bottom of the *support* of `dρ`; `laplace_map_withDensity` gives
    the representation in a multiplication model, `∫ w x e^{−τ f x} ∂μ` — the measurable functional
    calculus `e^{−τM_f} = M_{e^{−τ f}}` as a KL representation, which is the shape
    `ChapterSpectralMultiplication` produces for a normal bounded operator with a cyclic vector, and
    which has no atomicity hypothesis anywhere.  - *The cut-off-uniform relative bound (2026-11-06).*  The relative form bound is uniform in the
    cut-off, and the chapter now says so.  §10's AM–GM pays the ladder in the reference form rather
    than in `‖x‖²` — `Sᵢ^*Sᵢ = Aᵢ²diag(nᵢ+1)` and `SᵢSᵢ^* ≤ Aᵢ²` because a raise is injective
    (`sum_raiseIdx_le`) — giving `‖q_K(x)‖ ≤ ½Q(x) + ½(ΣᵢAᵢ²)‖x‖²` with **no** `Λ` in either
    constant (`ladder_form_norm_le`, `ladder_form_abs_re_le`); §11 records the trade-off
    `(a, b) = (ε/2, ΣAᵢ²/(2ε))` as a Pareto frontier (`amgm_pareto_iff`, `amgm_min_shift`), so
    `1/2` is a weight choice, not a forced ratio.  §12.1–12.2 transfer the bound to the closed form
    with the *degree* symbol as reference (`sum_dirWeight_eq`, `ladder_form_le_degree`,
    `abs_closedKernelForm_boxKernel_le`, `closed_farisLavine_boxKernel`), and
    `closed_farisLavine_boxKernel_half` is the unit-weight member: ratio `1/2`, shift
    `max ((ΣᵢAᵢ²)/2 − d/2) 0`, the same numbers at every `Λ`.  So `a(Λ) = 1/2` is one number below
    `1` rather than a family indexed by the cut-off; what §7's `σ(Λ) ≍ Λ^{(d+1)/2}` shows is only
    that the *bounded-perturbation* reading cannot produce it.
  - *Strong continuity of the transfer semigroup (2026-11-06).*  `ℋ` is assembled
    (`OSReconstruction.HilbertSpace`) and the semigroup on it is now **strongly continuous at
    `0`**: `tendsto_physEvolCompletion` proves `τ ↦ P(τ)z` is continuous at `0` for every
    `z ∈ ℋ` from continuity of the two-point function `τ ↦ ⟨T(τ)F,F⟩` — the OS axiom — together
    with contractivity.  The two ingredients are `osBilin_evol_self`: contractivity at `τ` and at
    `−τ` sandwich `‖T(τ)F‖`, so the evolution is an isometry on `𝔄/𝔑`; and then
    `‖T(τ)x − x‖² = 2(⟨x,x⟩ − ⟨T(τ)x,x⟩)` (`continuous_norm_physEvol_sub`) is continuous in `τ`,
    vanishing at `0`.  Density of `𝔄/𝔑` in `ℋ` plus contractivity finish by `ε/3`.  So strong
    continuity is *derived*, not assumed of `T`.  In the Fock realization of the corpus the
    continuity hypothesis is exactly what the ESA/Faris–Lavine route gives: the inner Hamiltonian
    is sandwiched between outer creation and annihilation operators, the closed form dominates the
    perturbation (`closed_farisLavine_boxKernel`), and the resulting Friedrichs/Stone object is
    strongly continuous by construction, so its matrix elements are continuous.  The Fock side also
    has a *proved* link to the 4d theory, at the level of Hamiltonians: in the Weyl gauge `A₀ = 0`
    the BRST gauge-fixing term vanishes (`BookBrstGaugeFixing.bookGfTerm_eq_zero_of_Afield0`, QYM
    instance `su2_bookGfTerm_eq_zero_of_Afield0`), the 4d Hamiltonian reduces to the 3d sum of
    squares (`YangMillsHermite.ymHamiltonian_quadForm`), and `QymTimeIndependent.ymFock_weylGauge_timeIndependent`
    gives that operator a fixed self-adjoint generator with unitary propagator.  What is missing is
    the Hilbert-space map `ℋ ≅ Γ(H₁)`, not the operator identification.
  - *The generator (2026-11-06).*  `OSReconstruction.Generator` constructs it.  The domain is
    convergence of the difference quotient — `HasGen`/`genDomain`, closed under the vector
    operations because a limit of sums is the sum of limits (`hasGen_add`, `hasGen_smul`).  The
    limit is along `𝓝[≠] 0`, not `𝓝 0`: at `τ = 0` the quotient `τ⁻¹ • (P(τ)z − z)` is junk
    (`0⁻¹ = 0`), so including that point would force the limit to vanish and shrink the domain to
    the common fixed points of the `P(τ)`.  The
    value is `Classical.choose` of the limit, with linearity recovered from
    `tendsto_nhds_unique` (`genValue_add`, `genValue_smul`) rather than from the definition.  The
    result is `generator : ℋ →ₗ.[ℝ] ℋ`, characterised by `generator_apply_tendsto` and unique by
    `generator_apply_eq_of_tendsto`.  That it is the generator *of this family* is
    `generator_evol`: `P(t)` preserves the domain and `A P(t) z = P(t) A z`, because the quotient
    of an evolved vector is the evolved quotient (`diffQuot_evol`, using `P(t)P(τ) = P(τ)P(t)`).
    Given `∀ τ, IsSelfAdjoint (P τ)`, the generator is **symmetric** (`generator_isSymmetric`):
    `⟪τ⁻¹•(P(τ)z − z), w⟫ = ⟪z, τ⁻¹•(P(τ)w − w)⟫` pointwise (`inner_diffQuot_comm`) and the two
    sides pass to the limit, with no integral representation anywhere.  Note the hypothesis: the
    OS axioms give contractivity in both directions, i.e. *unitarity* of `P(τ)`, and a unitary
    need not be symmetric; self-adjointness of the transfer operator is the realization fact
    `P(τ) = e^{−τH}` for the self-adjoint `H` of the ESA/Faris–Lavine route.
  - *Källén–Lehmann on `ℋ` (2026-11-06).*  `OSReconstruction.KallenLehmannModel` attaches §7's
    representation to the physical two-point function instead of leaving it in a model: for an
    isometry `U : ℋ →ₗᵢ[ℝ] L²(ν)` under which `P(τ)` is multiplication by `e^{−τ f}`,
    `kl_physEvol` proves `⟪z, P(τ)z⟫ = laplace (ẑ²dν ∘ f⁻¹) τ` — `L².inner_def` computes the
    matrix element as an integral (`inner_toLp_eq_integral`) and `laplace_map_withDensity` turns it
    into the Laplace transform.  `physEvol_twoPoint_nonneg` reads OS positivity off a Laplace
    transform of a positive measure (`laplace_nonneg`), and the decay/support lemmas of §7 then
    apply to the physical correlator directly.  The multiplication model is the single hypothesis:
    producing it is the spectral theorem for the generator, which §5.2 has only as a symmetric
    `LinearPMap`.
  - *The `L²` multiplier and its generator (2026-11-06).*  `OSReconstruction.L2Multiplier` builds
    the operator the KL model had been postulating.  `mulL2` is bounded multiplication on `L²(ν)` by
    an essentially bounded function — Hölder in the exponent form `(⊤, 2, 2)`, the same
    `ContinuousLinearMap.holderL` construction the wave chapter uses — and `expFlow` is the
    multiplier family `e^{−τf}`, defined for all real `τ` (identity off `τ ≥ 0`) so it can be a
    bridge's `Q`, with `expFlow_zero` and `expFlow_comp` proved from `Real.exp_add` pointwise.  With
    it `kl_physEvol_uniform` gives the KL representation at *every* `τ ≥ 0` from one representative
    and one spectral measure — exactly the `hkl` input of `continuousOn_physEvol_twoPoint` — and
    `osFockBridgeOfMulModel` fills `OsFockBridge` with `Q := expFlow`, so the bridge's flow is
    constructed rather than assumed.  `tendsto_expFlow_slope` identifies the generator of that
    flow: `τ⁻¹(Q(τ)z − z) → −f z` in `L²(ν)` for `f z ∈ L²(ν)`, by dominated convergence on the
    square with the pointwise bound `|(e^{−τc} − 1)/τ| ≤ c` for `c ≥ 0`.  The flow is contractive
    (`expFlow_contractive`, and `‖expFlow τ‖ ≤ 1` from the essential-supremum bound on the
    multiplier), and `tendsto_expFlow_zero` turns the difference quotient into norm strong
    continuity at `0⁺`.  `inner_physEvol_eq_inner_expFlow` and
    `klMeasure_same_for_physEvol_and_expFlow` show that `P` and the flow have the same matrix
    elements, hence one KL measure `klMeasure ν f zh`, and `expFlow_twoPoint_nonneg` reads
    positivity off it.  The measure is finite and supported on `[0, ∞)` (`klMeasure_univ_lt_top`,
    `klMeasure_support`), its mass is `‖z‖²` (`klMeasure_mass_eq_norm_sq`), and `laplace_le_mass` /
    `twoPoint_le_klMass` bound the transform and the two-point function by that mass; with the
    contraction bound this gives `abs_twoPoint_le_norm_sq`, `|⟪z, P(τ)z⟫| ≤ ‖z‖²`, while
    `tendsto_expFlow_at` extends strong continuity to every `τ ≥ 0`; `tendsto_physEvol` carries it
    back to `P` itself through the isometry (for every vector when `f` is essentially bounded), and
    `twoPoint_antitoneOn` makes the two-point function decreasing on `[0, ∞)` from the KL
    representation and `twoPoint_convexOn` makes it convex there; a gap `m` upgrades the mass bound
    to `twoPoint_le_norm_sq_mul_exp`, `⟪z, P(τ)z⟫ ≤ ‖z‖² e^{−mτ}`; `tendsto_physEvol_slope` gives
    the right difference quotient `τ⁻¹(P(τ)y − y) → −M` with `UM = M_f(Uy)`, i.e. the generator is
    `−M_f` in the multiplier model (`hasDerivWithinAt_twoPoint` is its derivative form: `τ ↦ ⟪x,
    P(τ)y⟫` has right derivative `−⟪x, M⟫` at `0`); `klMeasure_absolutelyContinuous` places the KL
    measure under the push-forward `ν.map f`, and `klMeasure_finite` records it as finite and
    supported on `[0, ∞)`. Beyond the mass gap, the support is the essential range of `f` for the
    weight `z² dν`. Unconditional: `support_klMeasure_subset_closure_range` (support inside
    `closure (range f)`), `support_klMeasure_subset_Ici_zero`, and the tail bounds
    `twoPoint_le_norm_sq_mul_exp_of_support` / `_sInf` at or below the support. Dependent on the
    essential-range hypothesis (weight positive on opens meeting `range f`):
    `support_klMeasure_eq_closure_range`, its infimum form `sInf_support_klMeasure_eq` — exponent
    `sInf (closure (range f))` — and `twoPoint_le_norm_sq_mul_exp_range`. That hypothesis is not
    free: `support_klMeasure_eq_closure_range_of_measure` derives it from properties of `ν`
    itself (`z ≠ 0` a.e. and positive `ν`-mass on the preimages of opens meeting the range).
    Not claimed *here*: that the transfer
    semigroup `P` *is* this flow.  That is the theorem for the generator, and it is now proved at the
    generator level — `generatorRight` is the transported generator of the flow — in
    `OSReconstruction.MultiplierGenerator` (2026-11-07, the bullet below); the *flow* itself remains
    the hypothesis of this section.
  - *Time continuity of the KL transform (2026-11-06).*  `Clustering.continuousOn_laplace` proves
    the Laplace transform of a finite measure supported on `[0, ∞)` is Lipschitz in `τ` with the
    first moment `∫ λ dρ` as constant — `e^{−τλ}` is `1`-Lipschitz in the exponent and `λ` is
    integrable, so no dominated convergence is needed — hence continuous on `[0, ∞)`.
    `KallenLehmannModel.continuousOn_physEvol_twoPoint` carries this to `τ ↦ ⟪z, P(τ)z⟫`:
    continuity in time, in matrix-element form, from the spectral measure alone.  Norm continuity of
    `P` and the identification `generatorRight = −M_f` are *not* claimed from this: they need the
    `L²` difference-quotient limit `((e^{−τf} − 1)/τ) z → −f z` for the transfer semigroup itself,
    which `L2Multiplier.tendsto_expFlow_slope` supplies only for the constructed multiplier flow.
  - *Closedness of the generator (2026-11-06).*  `OSReconstruction.GeneratorClosed` proves the graph
    is closed: if `uₙ → z₀` in `ℋ` and `A uₙ → y`, then `z₀` lies in the domain and `A z₀ = y`
    (`generator_isClosed`), by the integral representation the earlier draft recorded as missing.
    The orbit of a domain vector has derivative `P(t)A z` at `t` (`hasDerivAt_physEvol`, from
    `generator_apply_tendsto` and `P(t)P(s) = P(t + s)`), and the fundamental theorem of calculus
    gives `P(τ)z − z = ∫₀^τ P(s)A z ds` (`physEvol_sub_eq_integral`).  No `ℋ`-valued Bochner
    integral is needed: the identity is compared with the difference quotient of a *fixed* `y`,
    where the two integrands differ by `P(s)(A uₙ − y)` and contractivity bounds the integral of
    that difference by `|τ| ‖A uₙ − y‖`; dividing by `τ` and letting `n → ∞` closes the graph.  The
    companion limit statement is `tendsto_average_physEvol`: the average of a strongly continuous
    curve tends to its value at `0`, again by contractivity (`Metric`-`ε`/`δ`, not dominated
    convergence).  Closedness plus symmetry gives a *closed symmetric* operator; self-adjointness
    is the remaining step.
  - *Strong continuity without the negative-time isometry (2026-11-06).*
    `OSReconstruction.SemigroupContinuity` re-derives `tendsto_physEvolCompletion` from the OS
    axiom alone.  Contractivity at the single time being approached gives the inequality
    `‖P(τ)x − x‖² ≤ 2(⟨x,x⟩ − ⟨P(τ)x,x⟩)` (`norm_physEvol_sub_sq_le`) in place of the isometry
    equality, so the right-hand side tends to `0` by matrix element continuity
    (`tendsto_norm_physEvol_sub_right`, then `tendsto_physEvolCompletion_right` on `ℋ`, both along
    `𝓝[>] 0`).  The abstract form is `tendsto_of_contractive_weak`: a contraction family with
    continuous matrix elements is strongly continuous — no isometry and no group law.  This is the
    continuity half of the transfer semi-group; the rest is the open item below.
  - *Two-sided contractivity forces a trivial evolution (2026-11-06).*
    `OSReconstruction.TransferSelfAdjoint` shows that the hypothesis `∀ τ, IsSelfAdjoint (P τ)` is
    satisfiable only by the trivial evolution.  Contractivity at `τ` and at `−τ` makes `P(τ)` an
    isometry (`norm_physEvolCompletion_eq`); a self-adjoint isometry is an involution
    (`comp_self_eq_one_of_isometry_isSelfAdjoint`); and `τ = τ/2 + τ/2` then gives `P(τ) = 1`
    (`physEvolCompletion_eq_one`).  Consequently every vector is in the domain
    (`genDomain_eq_top_of_selfAdjoint`) and the generator vanishes identically
    (`generator_apply_eq_zero_of_selfAdjoint`).  So `P(τ) = e^{−τH}` *is* a theorem in this
    framework, but with `H = 0`: the hypothesis of `generator_isSymmetric` is not merely hard to
    discharge, it is inconsistent with nontrivial dynamics, and so is the KL multiplication model
    with `f ≠ 0` (`KallenLehmannModel`).  The physical input is wrong at negative Euclidean time:
    the OS transfer matrix is `e^{−τH}` for `τ ≥ 0`, a contraction, while `e^{τH}` is unbounded.
    The repair is to assume contractivity for `τ ≥ 0` only, rebuild `physEvolCompletion` as a
    semi-group, and re-derive strong continuity from matrix element continuity without the `−τ`
    sandwich; self-adjointness then comes from positivity (Friedrichs/Faris–Lavine), not from
    Stone's unitary group.  Two of the three layers are now in place: continuity is
    `SemigroupContinuity` (contraction bound, filter `𝓝[>] 0`) and the generator with its closedness
    is `SemigroupGenerator` (`genDomainRight`, `generatorRight`, `generatorRight_isClosed`, driven by
    the right-derivative fundamental theorem of calculus).  That generator is also dissipative,
    `generatorRight_inner_le_zero` -- `⟪A z, z⟫ ≤ 0`, from contractivity and Cauchy–Schwarz -- which
    is the one-sided statement that survives in place of symmetry; its quantitative form is the a
    priori bound `generatorRight_resolvent_bound`, `λ‖z‖ ≤ ‖λ z − A z‖` for `λ > 0`, which makes
    `λ − A` injective (`generatorRight_resolvent_injective`) -- the estimate half of
    Lumer–Phillips.  The type-level half is now done as well: `OSReconstruction.TransferSemigroupRight`
    states contractivity as `HinvRight` (`0 ≤ τ` only), descends the evolution to `𝔄/𝔑` as
    `physEvolRight`, extends it to `ℋ` as `physEvolCompletionRight` with `0 ≤ τ` as an argument,
    and proves `P(0) = 1`, `P(s + t) = P(s)P(t)` for `s, t ≥ 0`, `‖P(τ)‖ ≤ 1` and strong
    continuity at `0⁺` (`tendsto_physEvolCompletionRightFun`) from the contraction inequality
    alone; `physEvolCompletionRight_eq` shows the forward semigroup is the restriction of the old
    one whenever the two-sided hypothesis holds, so nothing is lost.  The generator itself is now built on that semigroup: `SemigroupGenerator` defines `diffQuot` on
    `physEvolCompletionRightFun` with `HinvRight`, so `generatorRight`, `genDomainRight` and
    `HasGenRight` take no two-sided hypothesis; its closedness proof uses the right derivative at
    `t ≥ 0` and orbit continuity on `[0, ∞)` (`continuousOn_physEvolCompletionRightFun`) instead of
    shifting by a negative time.  What remains two-sided is the group-level layer, renamed
    `Generator.diffQuotGroup` (`HasGen`, `genDomain`, `generator`), together with `physEvol` and
    `physEvolCompletion` of `HilbertSpace`, whose subject is the family `P : ℝ → B(ℋ)` itself.
  - *The generator of `P` is `−M_f`, not only the flow's (2026-11-07).*  The sentence that used to
    stand here — `generatorRight = −M_f` is asserted for the flow only — is now superseded, and the
    proof needs no spectral theorem.  `BookProof/OSReconstruction/MultiplierGenerator.lean` (no
    `sorry`, registered in `BookProof.lean`) observes that a bridge is an *isometry*, so the
    difference quotient passes through it exactly:
    `U (τ⁻¹ • (P(τ)z − z)) = τ⁻¹ • (Q(τ)(U z) − U z)` for `τ ≥ 0` (`map_diffQuot`).  Everything else
    is that identity read in two directions:

    * `hasGenRight_of_bridge` — a limit of the `Q`-side quotient pushes forward through the inverse
      unitary, so the forward-time **domain** is the preimage of the flow's generator domain;
      `generatorRight_bridge` — and its **value** is the transported one, `U (generatorRight z) = w`,
      by uniqueness of limits in the target space.  Both are stated for an arbitrary
      `OsFockBridge`, so this is not a multiplier-model accident: a bridge identifies generators,
      not only two-point functions.
    * `exists_generatorRight_mulModel` — the multiplier instance.  With the multiplier law
      `U (P(τ)x) = expFlow τ (U x)` and `f·zy ∈ L²(ν)`, the vector `y` is in `genDomainRight` and
      `U (generatorRight y) = −M_f(U y)`.  The auxiliary vector `M` that
      `tendsto_physEvol_slope` had to be *given* is now produced from the bridge's surjectivity
      (`OsFockBridge.surjective`), which is why that theorem's `hM` hypothesis disappears here.
    * `inner_generatorRight_mulModel` — the quantitative form: on that domain
      `⟪A y, y⟫ = −∫ f |zy|²`, so **dissipativity is exactly `f ≥ 0` a.e.**
      (`inner_generatorRight_mulModel_nonpos`), recovering `generatorRight_inner_le_zero` with its
      value.  The sign convention is now a theorem rather than a convention: `H = M_f ≥ 0` is the
      Hamiltonian and `A = −H` the Euclidean generator, which is *why* the one-sided contractivity
      hypothesis `HinvRight` is the correct one and the two-sided family of `TransferSelfAdjoint`
      cannot be nontrivial.

    * `exists_resolvent_mulModel` / `range_sub_generatorRight_mulModel` — the Lumer–Phillips
      **range condition** `ran(λ − A) = ℋ` for `λ > 0`, the half `SemigroupGenerator` recorded as
      missing.  It is not postulated: the solution is written down.  With
      `g = (λ + f)⁻¹` — bounded by `1/λ` *because* `f ≥ 0` (`inv_anti₀`) — and
      `y = U⁻¹ (g · U x)`, the three things to check are that `g·U x` is in the multiplier domain
      (`f g ≤ 1`, a bilinear `MemLp` with exponents `(⊤,2,2)`), that its preimage is in the
      forward-time domain (the bullet above), and that `(λ + f) g = 1` a.e.  The quadratic-form
      identity gives `λ y − A y = x` directly.
    * `norm_resolvent_mulModel` — and the estimate on the explicit solution, `λ‖y‖ ≤ ‖x‖`, i.e.
      `generatorRight_resolvent_bound` read on it.  So both Lumer–Phillips hypotheses are theorems
      in the multiplier model, and the generator's resolvent is `(λ + f)⁻¹` as an operator
      identity rather than a formal analogy.

    **Boundary.**  The multiplier law is still the hypothesis, and it is the spectral theorem for
    `P`: the module identifies the generator and its resolvent *given* the flow, it does not build
    the flow from the OS axioms.  Also open at the time of writing was the existence of an
    unbounded self-adjoint `H` with `A = −H`; that half is now closed in `MultiplierSelfAdjoint`
    (see the 2026-11-08 bullet), which builds `H` from `(λ + f)⁻¹` and proves `H† = H`, `H ≥ 0`.
    What this module proves on its own is that `λ − A` is onto with a bounded inverse of norm at
    most `1/λ` — the range condition — which is the statement `SemigroupGenerator` needed.
    `../physlib`'s multiplication-operator module was checked first and does not transfer: its
    `mulOperator`/`mulOperator_isSelfAdjoint_ofReal` live on the complex `SpaceDHilbertSpace d μ`
    over `Space d` with no exp flow, so the reusable input was instead the in-repo
    `tendsto_physEvol_slope` of `L2Multiplier`.
  - *The multiplier resolvent is the resolvent of a self-adjoint `H ≥ 0` (2026-11-08).*
    `BookProof/OSReconstruction/MultiplierSelfAdjoint.lean` (no `sorry`, registered in
    `BookProof.lean`) closes the operator-level half of the previous bullet's boundary, by the
    classical shift-invert route in `ℝ`.  `resolventMulModel` is the bounded `R = (λ + f)⁻¹` read
    through the bridge — multiplication by `resolventFun`, with `‖R‖ ≤ 1/λ` from
    `‖(λ + f)⁻¹‖ ≤ 1/λ` in the essential supremum — and `resolventMulModel_law`,
    `λ·U(R x) + f·U(R x) = U x` in `L²(ν)`, is what makes it an inverse.  Symmetry of `R` is the
    real-multiplier calculation `resolventMulModel_inner_comm`; injectivity and dense range follow
    from the same law.

    The Hamiltonian is then `hamiltonianMulModel = R⁻¹ − λ` on `ran R`:
    `hamiltonianMulModel_apply` reads `H (R x) = x − λ R x`, and `hamiltonianMulModel_image` gives
    `U (H (R x)) = mulImage D λ x` — the vector `exists_generatorRight_mulModel` names as
    `−U (generatorRight (R x))`.  So `H` is symmetric (`hamiltonianMulModel_isFormalAdjoint`) with
    dense domain (the range of `R`), i.e. `H ≤ H†`.  The reverse inclusion is the von Neumann
    argument, isolated once for an abstract real Hilbert space:
    `le_adjoint_of_shift_surjective` — a symmetric `T` with `ran(λ + T) = ℋ`, `λ > 0`, satisfies
    `T† ≤ T`, because `z` solving `λ z + T z = T† v + λ v` makes `v − z` orthogonal to
    `ran(λ + T)`.  Instantiated at `hamiltonianMulModel_resolvent` (`λ + H` is onto by
    construction) it gives `hamiltonianMulModel_isSelfAdjoint`, `H† = H`.  The lemma is kept
    generic on purpose: the same argument written against `ℋ` unfolds the
    `UniformSpace.Completion` in every tactic step and hits the heartbeat limit at a million,
    while at the abstract level it is immediate.  Positivity is quantitative:
    `hamiltonianMulModel_inner_nonneg`, `⟪H y, y⟫ = ∫ f (U y)² ≥ 0`, so `H ≥ 0`.  Finally
    `hamiltonianMulModel_resolvent` and `resolvent_hamiltonianMulModel` say `R` is *the* resolvent
    of `H` at `λ` in both directions, so the explicit family `(λ + f)⁻¹` is a genuine resolvent,
    not a formal analogue.

    `generatorRight_eq_neg_hamiltonianMulModel` then puts the two halves together: on `dom H` the
    forward generator exists and `U (generatorRight y) = −U (H y)`, both sides being
    `mulImage D λ a`.  The two modules carried `f · U y` with different membership proofs; the
    theorem exists because those presentations differ only by associativity, so they are a.e. equal
    and `MemLp.toLp_congr` identifies them.

    The flow itself is now *defined* rather than postulated: `flowOfH D τ x = U⁻¹ (e^{−τf} · U x)`,
    with `U_flowOfH`, `flowOfH_zero`, the semigroup law `flowOfH_add`, contractivity
    `flowOfH_contractive`, and `physEvol_eq_flowOfH` — which is exactly the multiplier law read
    back, so the physical semigroup is this flow precisely when `MulModel.hlaw` holds.  The natural
    definition would be the functional calculus of the *bounded* resolvent (`R` is bounded,
    self-adjoint, `‖R‖ ≤ λ⁻¹`, so `e^{−τH} = φ_τ(R)` with `φ_τ r = exp(−τ(1/r − λ))` bounded and
    continuous), but Mathlib has no continuous functional calculus on a real Hilbert space; the
    conjugation above gives the same family and the laws above verify it.

    The flow is now an operator family, not just a family of vectors: `flowOfHCLM D τ : ℋ →L[ℝ] ℋ`,
    with `flowOfHCLM_apply` and `norm_flowOfHCLM_le_one`.  Strong continuity needs no
    generator-domain hypothesis — for *every* `x`, `τ ↦ e^{−τH} x` is continuous at every `τ ≥ 0`
    (`continuousOn_flowOfHCLM`), because `‖e^{−τf}u − u‖ → 0` is dominated convergence with the
    bound `4 (u x)²` (`tendsto_expFlow_nhdsGE_zero`; the older `tendsto_expFlow_zero` needed
    `f·u ∈ L²`, which generic semigroup theory must not assume).  Symmetry is the reality of the
    multiplier: `inner_mulL2_comm` gives `⟪W u, v⟫ = ⟪u, W v⟫` for real `W`, and the bridge is an
    isometry, so `IsSelfAdjoint (flowOfHCLM D τ)` for `τ ≥ 0` (`isSelfAdjoint_flowOfHCLM`) and the
    bundle `flowOfHCLM_isContractionSelfAdjointSemigroup` records identity, semigroup law, norm
    bound and self-adjointness together.  Finally the generator statement now reads from the flow
    side: `tendsto_flowOfH_slope` proves `τ⁻¹ • (e^{−τH}(R a) − R a) → −H (R a)` directly from the
    model's `tendsto_expFlow_slope` carried through the bridge, without passing through
    `physEvolCompletionRightFun` or `HasGenRight`.

    That last point is where the two routes part.  `dom H = ran R` is where the multiplier chart can
    compute the slope itself; the *forward* domain of the transfer generator is larger, and there
    `f · u` need not be square-integrable, so the model slope need not converge.  The flow still
    generates the same operator there: `tendsto_flowOfH_slope_of_hasGenRight` shows the flow's
    quotient converges on every `z` with `HasGenRight D.hinv z`, with limit
    `generatorRight D.hinv z`, and `hasGenRight_iff_tendsto_flowOfH_slope` gives the converse, so
    the flow's forward domain *equals* the transfer generator's — the flow generates nothing
    larger.  `tendsto_flowOfH_slope_of_mem_domainH` then recovers the `dom H` value `−H` from that
    general statement via `generatorRight_eq_neg_hamiltonianMulModel` and injectivity of `U`.
    The single ingredient this route borrows is the multiplier law (`physEvol_eq_flowOfH`); the
    `dom H` route does not borrow it.

    Positivity is the semigroup face of `f ≥ 0`.  On the chart the flow is multiplication by
    `e^{−τf} ≥ 0`, so it preserves the a.e. nonnegative cone (`expFlow_nonneg`, `flowOfH_nonneg`),
    and since `τ ≥ 0` and `f ≥ 0` force `e^{−τf} ≤ 1` it also pulls a nonnegative vector down
    (`expFlow_apply_le_of_nonneg`, `flowOfH_apply_le_of_nonneg`).  Together with
    `hamiltonianMulModel_inner_nonneg` (`H ≥ 0`) this is the order theory of the model; the corpus
    has no order on `ℋ` other than the chart cone, which is why the statement is phrased through
    `U`.

    The forward domain is now *densely defined and closed*, the two structural properties of a
    generator.  Density is `dense_flowForwardDomain`: the domain contains `dom H = ran R`, which is
    dense because `R` has dense range (`dense_range_resolventMulModel`), and `dom H` lies inside it
    by `tendsto_flowOfH_slope`.  Closedness is `closed_flowForwardDomain`: if `uₙ` in the forward
    domain converge and the generator's values `A uₙ` converge, the limit is again in the domain
    with value the limit, and — read flow-side — the flow's quotient at the limit point converges
    to that value.  It is inherited from `generatorRight_isClosed` and keeps that theorem's
    matrix-element continuity hypothesis `hcont` (`∀ F, Continuous (τ ↦ ⟪T τ F, F⟫)`):
    `LinearFunctional` has no continuity field, so `hcont` is an OS input that cannot be read off
    the model.  The flow's *strong* continuity does not replace it, because the graph argument
    integrates the transfer representation `physEvol_sub_eq_integral_right`, which assumes `hcont`.
    `flowGenerator_dense_domain_closed` bundles the two.

    Large time is answered pointwise, which is what the chart can give.  `e^{−τf}` is *strictly*
    positive, so the flow is **not** positivity improving: `expFlow_support` proves the support is
    preserved exactly — `e^{−τH}u` vanishes precisely where `u` did, so mass never spreads into a
    set the initial vector missed.  Strict positivity is preserved (`expFlow_pos_of_pos`,
    `flowOfH_pos`), and where `f x > 0` the chart decreases strictly (`expFlow_apply_lt_of_pos`) and
    decays to zero, `e^{−τ f x} u x → 0` (`tendsto_expFlow_mul_atTop`, a.e. under `0 < f` in
    `tendsto_expFlow_apply_atTop`), while `expFlow_apply_of_f_eq_zero` freezes the part over
    `{f = 0}`.  So the large-time limit is the projection onto the kernel of the density: ergodic on
    `{f > 0}`, trivial on `{f = 0}`.

    The pointwise law upgrades to a norm statement by dominated convergence, and the domination is
    the same estimate as contractivity: `e^{−τf x} ≤ 1` for `τ ≥ 0`, so
    `(e^{−τf x} u x)² ≤ (u x)²`, and `(u x)²` is integrable because `u ∈ L²`.  That gives
    `‖e^{−τH}u‖² = ∫ (e^{−τf}u)² → 0` (`tendsto_norm_sq_expFlow_atTop`), hence
    `‖e^{−τH}u‖ → 0` by `√` of the squared norm (`tendsto_norm_expFlow_atTop`), and on `ℋ` the same
    through the isometry bridge (`tendsto_norm_flowOfH_atTop`).  The one extra hypothesis is
    `0 < f` a.e., and it is not a technical convenience: where `f = 0` the flow freezes
    (`expFlow_apply_of_f_eq_zero`), so a density vanishing on a set of positive measure leaves a
    nonzero part in the limit and the norm cannot tend to `0`.

    That caveat points at the sharper statement, which needs no hypothesis on the density at all:
    the flow's limit is the *projection* rather than `0`.  Pointwise, `e^{−τ f x} → 1` where
    `f x = 0` and `→ 0` where `f x > 0`, so the multiplier converges to the indicator of
    `{f = 0}`, and that indicator is bounded by one, so dominated convergence applies to the
    differences too — with the same bound `(u x)²`, since `|e^{−τ f x} − 1_{f = 0}| ≤ 1`
    (`abs_exp_neg_sub_kernelIndicator_le_one`).  Thus `‖expFlow τ u − limitMulL2 D u‖ → 0`
    (`tendsto_norm_expFlow_sub_limitMulL2_atTop`), where `limitMulL2` is multiplication by the
    indicator class (`kernelIndicator`).  On `ℋ` the same gives
    `tendsto_flowOfHCLM_atTop : flowOfHCLM D τ y → limitProjection D y`, and `limitProjection` is
    an **orthogonal projection**: idempotent (`limitProjection_idem`, from the indicator's `w² = w`)
    and self-adjoint (`isSelfAdjoint_limitProjection`, the same symmetry argument as the flow, via
    `inner_mulL2_comm`), bundled in `limitProjection_isOrthogonalProjection`.  So the large-time
    limit *is* the projection onto the kernel of the density, and the `‖·‖ → 0` statement is its
    special case where that kernel is negligible.

    Self-adjoint plus idempotent does not by itself say *which* subspace is projected onto, so the
    next step identifies it on the chart.  `limitProjection_eq_iff` says `limitProjection D y = y`
    exactly when `U y` vanishes where `f ≠ 0` — the vectors living on the kernel of the density —
    and `limitProjection_eq_zero_iff` says `limitProjection D y = 0` exactly when `U y` vanishes
    where `f = 0`, so the kernel is the complementary part of `ℋ`.  The residual is orthogonal to
    the range (`inner_sub_limitProjection_limitProjection`: on the chart the residual carries
    `1_{f ≠ 0}` and the projection `1_{f = 0}`, so the pointwise product is zero), hence range and
    kernel are orthogonal (`inner_limitProjection_ker`), and the range is characterised as a set in
    `range_limitProjection` with the kernel in `mem_ker_limitProjection`; the residual is itself a
    kernel vector (`residual_mem_ker_limitProjection`), so every vector splits as
    `limitProjection D y` plus a kernel vector — an orthogonal direct sum.
    `limitProjection_isOrthogonalProjectionOntoDensity` bundles the whole operator statement: the
    flow converges strongly to the orthogonal projection onto the part of `ℋ` supported where the
    Hamiltonian density vanishes.

    That subspace is literally `ker H`.  `H` is multiplication by `f` on the chart,
    `U (H (R a)) = f · U (R a)` (`hamiltonianMulModel_image`), so `mulImage_eq_zero_iff` turns
    `H (R a) = 0` into the a.e. condition that `U (R a)` vanish where `f ≠ 0`
    (`hamiltonianMulModel_eq_zero_iff`), which by `limitProjection_eq_iff` is exactly the fixed
    space of the limit (`hamiltonianMulModel_eq_zero_iff_limitProjection`).  So the flow's
    asymptotic state is the `ker H` component, and the `‖·‖ → 0` statement is the case `ker H = 0`.

    Operator-norm convergence is a different matter and needed a correction: it holds with rate
    `e^{−τδ}` when the density has a gap `δ > 0` above zero
    (`norm_flowOfHCLM_sub_limitProjection`, `tendsto_opNorm_flowOfHCLM_sub_limitProjection_atTop`),
    but it is **false** without a gap.  The norm of multiplication by `g_τ = e^{−τf} − 1_{f = 0}` is
    the essential supremum of `|g_τ|`, and a density with values arbitrarily close to zero —
    Lebesgue measure on `(0, 1)` with `f x = x`, for instance — keeps `|g_τ|` at `1` on sets of
    positive measure for every `τ`, so `‖e^{−τH} − P‖ = 1` for all `τ` while `e^{−τH} → P` still
    holds strongly.  The section header records this, so the corpus does not claim an
    unconditional operator-norm limit it cannot have.

    Three follow-ups turn that caveat into theorems about the same operator.  (i) The
    `ker H` identification is now an equality of **submodules**, not a pointwise statement on the
    domain: `kerHamiltonianMulModel` carries the domain in its carrier, and
    `kerHamiltonianMulModel_eq_range_limitProjection` proves `ker H = range P` in
    `Submodule ℝ ℋ`.  The pointwise form alone cannot give this, because `dom H = ran R` is dense
    but proper; the missing half is `range_limitProjection_subset_domain` — a chart living on
    `{f = 0}` satisfies `(λ + f)·U y = λ·U y`, and `λ • U y` is again a chart because the range of
    an isometry is a subspace — so the range of `P` sits inside the domain after all.  The witness
    is explicit (`exists_resolventMulModel_eq_of_limitProjection` records both `R a = y` and
    `U a = λ • U y`), and `resolventFun_mul_smul_of_eq_zero` / `eq_zero_of_eq_mul_resolventFun`
    are the two halves of the scalar arithmetic `(λ + f)⁻¹(λ v) = v` that make it work in both
    directions.

    (ii) The counterexample is now a theorem rather than prose.
    `not_tendsto_opNorm_flowOfHCLM_of_noGap` takes the negation of a gap — every `δ > 0` has a set
    of positive finite measure carrying `0 < f < δ` — and proves that
    `‖flowOfHCLM D τ − limitProjection D‖` does not tend to `0`.  The estimate is
    `norm_expFlow_sub_limitMulL2_ge`: the indicator of that set is a nonzero `L²` class and the
    multiplier is at least `e^{−τδ}` on it, so the model-side norm is at least `e^{−τδ}`; with
    `δ = log 2/(2τ)` the bound is `1/2` at every `τ ≥ 1`.  It transfers to `ℋ` only because the two
    operator norms are equal, `norm_flowOfHCLM_sub_limitProjection_eq`, which needs the density of
    `ran U` (`‖S‖ ≤ ‖T‖` is immediate from the isometry; density upgrades it to equality).  So the
    gap in the rate theorem is a hypothesis on the truth, not on the proof.

    (iii) Strong convergence is quantified.  The two-scale bound splits at `δ > 0`: where `f ≥ δ`
    the multiplier is at most `e^{−τδ}`, where `0 < f < δ` it is at most one, and where `f = 0` it
    vanishes, so `‖e^{−τH}y − P y‖ ≤ e^{−τδ}‖y‖ + ‖1_{0<f<δ}·U y‖`
    (`norm_flowOfHCLM_sub_limitProjection_le_two_scale`, via the pointwise
    `abs_exp_neg_sub_kernelIndicator_le_two_scale` and `Lp.norm_le_norm_of_ae_le`).  The tail
    `tailMul D δ u` is a genuine `L²` class that does not depend on `τ`, and it vanishes as
    `δ ↓ 0` (`tendsto_norm_tailMul`, dominated convergence with `{0 < f < δ} ↓ ∅`, and
    `exists_tailMul_norm_lt` picks the split).  Choosing the split first and then the time gives
    the explicit bound `norm_flowOfHCLM_sub_limitProjection_lt_of_time`: from
    `max 0 (-log (ε / (2(‖y‖+1))) / δ)` on, the flow is within `ε` of the projection, so
    `exists_time_norm_flowOfHCLM_sub_limitProjection_lt` is the quantified form of the asymptotic
    statement.  The rate is explicit in `δ, ε, ‖y‖`; only `δ` comes from a limit, and that is the
    sense in which a rate exists without a gap — pointwise in `y`, never uniformly.

    (iv) Two refinements close the pair.  Sharpness: the two-scale bound is attained, not merely an
    upper estimate.  If the density equals the split on the support of the vector,
    `tailMul_eq_zero_of_eq_on_support` empties the tail and the multiplier is exactly `e^{−τδ}`
    there, so `norm_expFlow_sub_limitMulL2_eq_of_eq_on_support`, and its flow-side form
    `norm_flowOfHCLM_sub_limitProjection_eq_two_scale`, turn the estimate into an equality.  The
    explicit witness is `barrier_sharp`: the barrier density `δ` on `[0,1]`, zero elsewhere
    (`barrierDensity`), tested on the class of its own indicator (`barrierVector`), gives equality
    for every `τ ≥ 0` — the gapped rate is the truth where it applies.  No uniformity:
    `not_exists_uniform_rate_of_noGap` shows there is no rate function `r` with `r τ → 0` bounding
    `‖(e^{−τH} − P)y‖` for every `‖y‖ ≤ 1`, because a unit-ball bound is a bound on the operator
    norm (`opNorm_le_of_unit_ball_bound`, by homogeneity) and such an `r` would make the norm
    converge.  The rate of (iii) is therefore pointwise in `y` by necessity, not because of the
    shape of the proof.

    (v) The two halves are now a single equivalence: `tendsto_opNorm_flowOfHCLM_sub_limitProjection_iff_gap`
    says `‖e^{−τH} − P‖ → 0` iff `∃ δ > 0, f ≠ 0 → δ ≤ f` a.e.  The gap direction is the existing
    `tendsto_opNorm_flowOfHCLM_sub_limitProjection_atTop`; the converse is the contrapositive of
    `not_tendsto_opNorm_flowOfHCLM_of_noGap`, and the only new ingredient is measure-theoretic: the
    a.e. failure of the gap is turned into the split form's positive *finite*-measure set by
    `Measure.exists_subset_measure_lt_top`, which is where `σ`-finiteness of `ν` enters.  This is
    the general spectral fact in the normal form the spectral theorem supplies (multiplication by
    `f` on `L²(X, ν)`, spectrum = essential range of `f`); what is formal is the normal form, not
    the spectral theorem itself — `ChapterSpectralMultiplication` has the multiplication model only
    for a bounded normal operator with a cyclic vector, and Mathlib has no unbounded spectral
    theorem.  Note the direction of the inference this fixes: norm convergence *is* the gap, so a
    proof of norm convergence for Yang–Mills would be a proof of the mass gap, not a consequence of
    the reconstruction.

    **Boundary.**  The multiplier law `U (P(τ)x) = expFlow τ (U x)` remains the
    hypothesis that supplies the flow.  That law is *not* an OS consequence: the axioms supply only
    a one-parameter contractive semigroup on `ℋ` together with its two-point functions, and the
    law says that `U` diagonalizes its generator with the simple spectrum given by `f`.  Two
    different `f` (or a multiplicity `> 1`) give the same OS axioms with different `H`, so the
    identification is model data — the choice of the KL multiplier realization — and the missing
    ingredient for deriving it is the spectral theorem for the generator (equivalently Stone's
    theorem), not another estimate.  What the corpus does derive *from* the law is the whole
    matrix-element layer (`klMeasure`, `inner_physEvol_eq_inner_expFlow`,
    `expFlow_twoPoint_nonneg`), and the 2026-11-08 bullet derives the operator behind it.
  - *What is still open.*  Two things, plus one identification.  (i) **The Euclidean generator**, not the Hamiltonian.  Closedness is proved in the semi-group
    setting (`generatorRight_isClosed` on `genDomainRight`), as are dissipativity
    (`generatorRight_inner_le_zero`), the a priori estimate `λ‖z‖ ≤ ‖λ z − A z‖`
    (`generatorRight_resolvent_bound`) and injectivity of `λ − A`
    (`generatorRight_resolvent_injective`).    Lumer–Phillips would add the range condition
    `ran(λ − A) = ℋ`, which contractivity alone does not supply, but which is `ran(λ + H) = ℋ`
    and therefore follows once `H ≥ 0` is self-adjoint.  That condition is now a theorem *in the
    multiplier model* without passing through self-adjointness of an unbounded operator —
    `range_sub_generatorRight_mulModel`, with the inverse `(λ + f)⁻¹` and the bound `1/λ`
    (`norm_resolvent_mulModel`); see the bullet above.  That is the Wick-rotated picture:
    `A = −H`, while in real time `H` is self-adjoint by positivity plus essential
    self-adjointness (Faris–Lavine / Friedrichs), with the unitary flow from Stone's theorem --
    in this corpus `qgOuterFock_esa`, `smFockHam_esa`, `exists_stone_flow_of_esa`, on the nested
    Fock space whose sector operators are inner Hamiltonians sandwiched between outer creation
    and annihilation (`sandwich`, `secHam_matrix_element`).  The degeneracy of the previous
    bullet concerns the Euclidean family at *all* real times, not `H`, so deficiency indices are
    not needed for `H`.  An earlier version of this bullet added that the adjoint of an unbounded
    operator was *blocked on Mathlib* on real inner product spaces; that is wrong —
    `LinearPMap.adjoint` is real-valued and is what the 2026-11-08 bullet below uses to prove
    `H† = H`.  What Mathlib does lack is the spectral theorem for an unbounded self-adjoint
    operator (equivalently Stone's theorem for a unitary group), which is the step the multiplier
    law needs.    What is genuinely missing is a unitary `U` from the abstract `ℋ` onto the nested Fock space
    intertwining `P(τ)` with `e^{−τH}` for a self-adjoint `H ≥ 0`.  The condition is now a formal
    hypothesis bundle rather than a slogan: `OsFockBridge`
    (`OSReconstruction.FockIntertwining`) has exactly three fields — an isometry
    `U : ℋ →ₗᵢ[ℝ] F`, dense range, and `U (P τ x) = Q τ (U x)` for `τ ≥ 0` — and the module proves
    what they force: `U` is a unitary (`toIsometryEquiv`), the two-point functions agree
    (`⟪x, P τ y⟫ = ⟪U x, Q τ (U y)⟫`, `inner_intertwines`), and contractivity, isometry, fixed
    points, symmetry and the semigroup law transfer in both directions.  The bundle is inhabited
    (`OsFockBridge.id`), so its content is the map, not the axioms.  On the Fock side the nested
    Fock space itself is the target — no Balaban or lattice-observable input is needed: the corpus
    has `ymFock_weylGauge_timeIndependent`, `qgOuterFock_esa` and `smFockHam_esa`, and the object
    that is missing is a map `U`, not a model.  What remains is to *build* `U` from the OS data
    (`ℋ` is a completion of `𝔄 ⧸ 𝔑`, so `U` is defined on the dense image and extended by
    `LinearMap.extendOfNorm`) and to identify `Q(τ)` with `e^{−τH}` for the Friedrichs extension of
    the Fock Hamiltonian.  Without it the KL representation still attaches to a *closed symmetric*
    generator on `ℋ`.  (ii) The
    **identification of the ladder**: `a < 1` is uniform, and the *matrix-entry* half is now
    proved.  `YangMillsLadderTransport` transports the Hermite creation ladder from the
    `Finsupp` multi-indices of `crePoly_hpsi` to the occupation functions `Idx d = Fin d → ℕ` that
    `magCutoffKernel` is indexed by: `creCoeff` is the ladder's matrix element in that index,
    `crePoly_hpsi_apply` restates the ladder relation in it (the only nonvanishing entry out of
    `α` is at `α + eᵢ`, with weight `√(αᵢ+1)`), `boxEmbed_update` carries the cut-off box through
    the raise, and `magCutoffKernel_eq_ladder` / `boxKernel_eq_ladder` identify every entry of the
    cut-off kernel with `Aᵢ` times that matrix element.    So `boxKernel Λ A` *is* the matrix of the ladder in the Hermite basis, not merely shaped like
    it.  The operator-level half is now proved on the cut-off: `YangMillsLadderOperator` defines
    the creation operator `creOp` and the kernel-sum operator `magCutoffOp` on the truncated Fock
    space `Box d Λ = Fin d → Fin Λ`, and proves the identity of operators
    `magCutoffOp Λ A = ∑ i, Aᵢ • a†ᵢ` (`magCutoffOp_eq_sum_cre`) together with the vanishing of
    the degree-preserving part at every degree, `proj_N ∘ magCutoffOp ∘ proj_N = 0`
    (`occProj_comp_magCutoffOp_comp_occProj`) — the operator form of "purely off-diagonal in the
    occupation grading".  Still open: that this operator is a *restriction* of §24's reduced
    second-quantized magnetic operator to the transverse sector, which needs the box-to-continuum
    limit (`ℓ²(Idx d)`, unbounded) and the BRST quotient.  (iii) The **BRST quotient**: `closure (range Ω) =
    span{∂_i φ}` is now a theorem in the periodic-lattice model of
    `BookProof/BrstLongitudinalExact` (`exactStates_eq_longitudinal`, `range_derivLin`), but the
    3+1 continuum version still needs the field Hilbert space and the closed unbounded charge, so
    the identification of §24's transverse sector with `H/(exact ⊕ harmonic)` is model-level on
    both sides.  No strictly positive mass gap of the physical continuum Hamiltonian is claimed: the rate `2`
    is proved for the diagonal one-particle operator of §22 and for its reduced sector, not for the
    physical continuum theory.

---

### Summary of Tasks and Timeline

**Historical summary only:** use S0–S4 above for the revised execution order and acceptance
criteria. In particular Phase 4's shifted comparison is not by itself a spectral gap.

| Phase | Mathematical Objective | Lean 4 Target Module | Key Tools / References |
| :--- | :--- | :--- | :--- |
| **Phase 1** | Project out longitudinal gauge zero-modes via BRST cohomology | `BookProof.BrstReducedTransfer` | Nilpotent BRST charge $\Omega^2 = 0$ |
| **Phase 2** | Prove Simon channel-taming along Cartan flat directions | `BookProof.YangMillsEffectiveBarrier` | Transverse zero-point energy $\sim g|A|$ |
| **Phase 3** | Construct solvable gapped comparison operator $H_{\text{ref}}$ | `BookProof.ChapterReferenceGap` | `HarmonicOscillator.lean`, $SU(N)$ Hermite basis |
| **Phase 4** | Establish form-domination $q_{H_W} \ge c_1 q_{H_{\text{ref}}} - c_2$ | `BookProof.YangMillsFormDomination` | `ChapterFockFieldPerturbation.lean` |
| **Phase 5** | Inject analytical $\beta_\infty$ into SIRK/Temple certificate | `BookProof.SpectralGapStability` | `ChapterRitzCertificate.lean`, Trotter–Kato |

The open task is to derive a coercive estimate for the concrete inner Hamiltonian, with
the sector and margin required by the selected target. The model barrier calculations
and numerical approximations support that task but do not yet provide its constant.

### Retiring the invariant tail: the Schur complement of the compressed shift (2026-11-15o)

The 2026-11-15n correction left §13's tail hypothesis with no replacement: invariance is
vacuous, and the transfer allocation `O` was repaired while `T` was not.  The invariant-free
tail is the Schur complement of the compressed shift.  With `P = 1 − Q`, `A = H − z` and `U` a
one-sided inverse of the `P`-block on `range P` (`U (P A P) = P`), the block equations of
`A R = 1` give `S (Q R Q) = Q` for `S = Q A Q − (Q A P) U (P A Q)`: the `Q`-row of the resolvent
equation is `A21 R12 + A22 R22 = Q`, and the `P`-row, inverted by `U`, is
`R12 = −(U A12) R22`, so the coupling `Q A P` lands *inside* `S` instead of being multiplied by
zero.

* `schur_comp_eq` proves that identity from `A R = 1`, `U (P A P) = P` and `Q² = Q` — no
  commutation of `H` with `Q`, and no symmetry of `H`.
* `resolvent_tail_le_of_schur` turns coercivity of `S` on `range Q`
  (`mu ‖Q v‖² ≤ Re⟪Q v, S (Q v)⟫`) into `‖Q R Q‖ ≤ mu⁻¹`, by the same real-part argument as
  `fock_tail_le` but with `S v = w` replacing `H v + lam·v = w`.
* `sirkTailBudget_le_fock_schur` feeds the §13 coupling bound and the Schur tail into §11:
  `T ≤ (2‖g‖‖W‖‖P‖‖B‖ + 1) mu⁻¹` with no `hcomm`, where `mu` is the gap of `S` and already
  contains the shift `z`.

The shift therefore no longer needs to be written as `z = −lam`: it is inside `S`.  `fock_tail_le`
and `sirkTailBudget_le_fock` are kept — they are true, and §14 needs them to exhibit the
degenerate regime — but both docstrings now mark them superseded.  What is still not delivered is
the same as before: `mu > 0` for the interacting complement is a spectral-gap claim the project
does not make, and `ymHamiltonian` is a `LinearMap` on a core rather than `E →L[ℂ] E`.

**Verification.** `lake build BookProof` succeeds (`9022 jobs`); the module produces no warning
from the edited file and no line above 100 code points; `#print axioms` on `schur_comp_eq`,
`resolvent_tail_le_of_schur` and `sirkTailBudget_le_fock_schur` gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The SIRK budget on a core: graph norms (2026-11-15p)

The 2026-11-15n/o entries left the unbounded case open: §11–§15 want `H : E →L[ℂ] E`, but the
concrete Yang–Mills Hamiltonian is `ymHamiltonian Φ fabc : D →ₗ[ℂ] L2d 99`, a linear map on a
core.  §16 keeps `D` explicit and measures everything in the graph norm
`‖u‖_G = ‖u‖ + ‖H u‖`.

* `graphNorm_res_le`: if `res : E → D` solves `(H − z) res y = y` exactly, then
  `H (res y) = y + z • res y`, so `‖res y‖_G ≤ (1 + ‖z‖)‖res y‖ + ‖y‖`.  The graph norm costs
  exactly one `‖z‖`.
* `resolvent_graphNorm_le`: a *vector-norm* bound `‖res y‖ ≤ mu⁻¹‖y‖` therefore upgrades to
  `‖res y‖_G ≤ ((1 + ‖z‖)mu⁻¹ + 1)‖y‖`.
* `sirkGraphTail_le`: composing with `Q = sirkComplement V` costs nothing (`‖Q‖ ≤ 1`), giving the
  graph-norm tail `‖Q R Q‖_G ≤ (1 + ‖z‖)mu⁻¹ + 1` — the unbounded analogue of `‖Q R Q‖ ≤ mu⁻¹`.
* `sirkGraphBudget_le`: `Q (H − z) P` is not a continuous operator, but for a section
  `P : E → D` into the core it is pointwise defined and only its norm matters,
  `‖Q ((H − z) (P x))‖ ≤ c`; then
  `(2‖Q (H − z) P‖‖B‖ + 1)‖Q R Q‖_G ≤ (2c‖B‖ + 1)((1 + ‖z‖)mu⁻¹ + 1)‖x‖`.

What is still not proved is physical rather than analytic: `mu` is the spectral gap of the
interacting complement, which the project does not claim, and closedness is carried by the section
`res` (a hypothesis) instead of being derived.  The *type* mismatch that blocked the concrete
instantiation is gone: every hypothesis of §16 has the shape of an assertion about
`ymHamiltonian Φ fabc`.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from
the file and no line above 100 code points; `#print axioms` on the five new declarations
(`graphNorm_nonneg`, `graphNorm_res_le`, `resolvent_graphNorm_le`, `sirkGraphTail_le`,
`sirkGraphBudget_le`) gives `[propext, Classical.choice, Quot.sound]`; no `sorry`.

### An explicit two-mode YM model: block diagonality and oscillator coercivity (2026-11-15q)

§13–§16 assume `Q A P = 0` and coercivity with `mu > 0`, and §16's closing remark left both as
hypotheses.  §17 exhibits a finite model where they are theorems.  The mode space is
`EuclideanSpace ℂ (Fin 2)`; mode `0` is kept and mode `1` discarded; the free Hamiltonian is
diagonal, `freeMode w x = Σ_i (w i) • x_i e_i`, with `keepMode`, `discardMode` the coordinate
projections.

* `freeMode_keep_discard` and `freeMode_discard_keep`: both off-diagonal blocks of the free part
  vanish.  This is exactly the `Q A P = 0` of `fock_coupling_le`, and the `A21 = 0` case of §15.
* `freeMode_inner_discard`: `⟪d, H_free d⟫ = w 1 · ⟪d, d⟫` for `d` in the discarded mode — the
  diagonal action reads off a single frequency.
* `oscillator_coercive_discard`, `oscillator_coercive_keep`: `w i ‖x‖² ≤ Re⟪x, H_free x⟫` on each
  block, with the explicit gap `w i` and no appeal to a spectral theorem.
* `oscillator_gap_discard`: `0 < w 1` gives a witness for `mu > 0`.

The model is two-dimensional on purpose: it verifies that the hypotheses of the abstract budget
are consistent and computable, and it says nothing about the interacting gap `mu > 0` for
`H_free + g·W`, which remains the physical input.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from
the file and no line above 100 code points; `#print axioms` on the six new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### §15 instantiated: a two-mode YM model with nonzero coupling (2026-11-15r)

§17 checked the hypotheses of §13–§16 on the *free* model, where `Q A P = 0`.  §18 turns the
coupling on and shows §15's Schur route still applies: `H = H_free + g·W` on
`EuclideanSpace ℂ (Fin 2)`, with `W` the exchange of the two modes and the free part diagonal.

* Block structure, now as operators rather than vectors: `freeOp_discardOp_keepOp` and
  `freeOp_keepOp_discardOp` (the free part is block diagonal), `keepOp_freeOp_keepOp = (w 0) • P`,
  `discardOp_freeOp_discardOp = (w 1) • Q`, `keepOp_exchangeOp_keepOp = 0`,
  `discardOp_exchangeOp_discardOp = 0`, `keepOp_add_discardOp = 1`, and the two projections are
  self-adjoint (`keepOp_adjoint`, `discardOp_adjoint`).
* `discardOp_hamOp_keepOp = g • (Q W)`, hence `discardOp_hamOp_keepOp_ne_zero` for `g ≠ 0`: the
  coupling really is nonzero, so §14's `H Q = Q H` fails here and only §15's route is available.
* `Uinv_comp`: `U = (w 0)⁻¹ P` inverts `P H P = (w 0) P` on `range P`.
* `schurOp_eq`: the Schur complement collapses to `(w 1 − g²/w 0) • Q`.  The second-order
  downfolding term is exactly what §13's commuting bound could not see.
* `schur_identity`: §15's `schur_comp_eq` with this data; `schurOp_coercive`: coercivity of the
  Schur complement with `mu = schurGap w g = w 1 − g²/w 0`; `tail_le_schur`: §15's
  `resolvent_tail_le_of_schur`, giving `‖Q R Q‖ ≤ mu⁻¹`.
* `resolventOp = Δ⁻¹ (w1 P + w0 Q − g W)` with `Δ = w0 w1 − g²`, and `hamOp_comp_resolventOp`
  checks `H R = 1`: the resolvent is the genuine inverse at `z = 0`, not an assumed operator.

Not proved: that the downfolded gap `w 1 − g²/w 0` stays positive for the continuum operator.  The
two-mode model exhibits the identity and makes the gap computable; it does not bound it.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from the
file and no line above 100 code points; `#print axioms` on the nine new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The Schur gap derived from the free gap and the coupling norm (2026-11-15s)

§15 asked for coercivity of the Schur complement — a hypothesis about the very object whose size is
being bounded.  §19 shows it is not primitive.  Write `S = Q A Q − (Q A P) U (P A Q)`
(`schurCompOp`, with the coupling term `couplingCompOp`); taking real parts of the quadratic form
gives `Re⟪Q v, S (Q v)⟫ ≥ (muF − c)‖Q v‖²` whenever `Q A Q` has gap `muF` and the coupling term is
bounded by `c` in quadratic form.

* `schur_coercive_of_free`: that inequality — coercivity of `S` with the *derived* gap `muF − c`,
  with no hypothesis on `S`;
* `couplingComp_re_le`: an operator-norm bound `‖(Q A P) U (P A Q)‖ ≤ c` supplies the coupling
  constant, so `c` is read off from `‖Q A P‖`, `‖U‖`, `‖P A Q‖`;
* `sirkTailBudget_le_fock_schur_of_gap`: §15's tail budget with `hScoer` and `hpos` replaced by the
  free gap, the coupling constant and `muF > c`; the conclusion carries `(muF − c)⁻¹`.

The two-mode model makes the bound tight: `model_couplingOp_eq` gives `(Q H P) U (P H Q) =
(g²/w 0) • Q`, `free_gap_discard` gives the free gap `w 1`, so `schurOp_coercive_derived` recovers
§18's gap `w 1 − g²/w 0` from the general lemma instead of assuming it.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from the
file and no line above 100 code points; `#print axioms` on the seven new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### §15 on a core: the Schur gap controls the unbounded resolvent (2026-11-15t)

§16's graph-norm tail assumed the *vector-norm* resolvent bound `‖res y‖ ≤ mu⁻¹‖y‖` on the kept
sector, i.e. a global estimate `‖R‖ ≤ mu⁻¹`.  §20 derives it from §15's Schur data instead, for
`H : D →ₗ[ℂ] E` on a core with a section `res : E →ₗ[ℂ] D` of `H − z`:

* `resolvent_tail_le_of_schur_core`: the section-level Schur identity `S (Q (res (Q y))) = Q y`
  plus coercivity of `S` with gap `mu` (and nothing else about `S`) give
  `‖Q (res (Q x))‖ ≤ mu⁻¹‖Q x‖` — §15's `‖Q R Q‖ ≤ mu⁻¹` without closedness or boundedness of `H`;
* `res_eq_projection_of_invariant`: invariance of the kept sector,
  `(1 − Q) (res (Q y)) = 0`, turns that into `res (Q y) = Q (res (Q y))`, so the compressed bound
  bounds the full resolvent value;
* `graphNorm_res_le_of_schur`: the graph-norm estimate
  `‖res (Q x)‖_G ≤ ((1 + ‖z‖)mu⁻¹ + 1)‖Q x‖` (the graph norm costs exactly one `‖z‖`, as in §16);
* `sirkGraphTail_le_of_schur`: with `Q = sirkComplement V`, §16's tail bound with `mu` the gap of
  the interacting complement only, so the discarded sector no longer needs its own resolvent
  estimate.

What remains assumed is the section-level identity `hS` itself — the unbounded counterpart of
§15's `S (Q R Q) = Q`.  For a concrete `ymHamiltonian` it would have to be obtained by solving the
block equation on the core; this section does not do that.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from the
file and no line above 100 code points; `#print axioms` on the four new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### §16's hypothesis package, discharged on an explicit model (2026-11-15u)

§16 assumes a core, a generator `H : D →ₗ[ℂ] E`, a section `res : E → D` of `H − z`, a bound and a
positive gap.  §21 discharges the whole package on the two-mode model, so none of the hypotheses is
vacuous:

* `modelCore := ⊤`, `modelH w g` = `hamOp w g` restricted to it, `modelRes w g` = §18's
  `resolventOp` as a map into the core;
* `model_res_section`: `(H − 0) (res y) = y`, from `hamOp_comp_resolventOp` — the section property
  is a theorem here, not an assumption;
* `model_res_bound`: `‖res y‖ ≤ mu⁻¹‖y‖` with the explicit `mu = (1 + ‖res‖)⁻¹`;
* `exchangeOp_adjoint`: the mode exchange is self-adjoint, hence unitary
  (`exchangeOp.adjoint.comp exchangeOp = 1`);
* `model_sirkGraphTail`: `sirkGraphTail_le` with every hypothesis discharged by the above.

Not done: constructing `res` for `ymHamiltonian Φ fabc : D →ₗ[ℂ] L2d 99`.  There the section is the
analytic resolvent of the interacting Hamiltonian; §21 shows the *shape* of the hypothesis package
is consistent and decidable in a model, not that the YM resolvent exists with a gap.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from the
file and no line above 100 code points; `#print axioms` on the four new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The graph-norm gap from the free gap and the coupling norm (2026-11-15v)

§16's and §20's graph-norm tails carried coercivity of the Schur complement as a hypothesis.  §22
removes it in that setting too: with `S = schurCompOp A Q U`, §19's reduction gives coercivity of
`S` with gap `muF − c` from the free-part gap `muF` and a coupling constant `c`.

* `graphNorm_res_le_of_free`:
  `graphNorm H (res (Q x)) ≤ ((1 + ‖z‖)(muF − c)⁻¹ + 1)‖Q x‖`, from `hres`, the section-level Schur
  identity, free-part coercivity, the coupling bound and `muF > c` — no `mu` and no `hcoer`;
* `sirkGraphTail_le_of_free`: the same with `Q = sirkComplement V`, `muF > c` replacing `0 < mu`.

What is left is the free-part gap (a property of the *free* compressed Hamiltonian) and the
coupling constant, which §19's `couplingComp_re_le` reads off `‖(Q A P) U (P A Q)‖`.  The graph norm
still costs exactly one `‖z‖`.

**Verification.** `lake build BookProof.Sirk.ChapterSirkEndToEnd` succeeds with no warning from the
file and no line above 100 code points; `#print axioms` on both new declarations gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The interacting half-space inequality for a factorized weight (2026-11-16a)

The chapter named the interacting half-space OS inequality as open, and it stays open for a general
interaction — but not for the Dyson–Lieb–Simon class, where the weight factorizes across the
reflection plane: `ρ(z) = g z₁ * g z₂`.

* `intState ν g`: the covariant state reweighted by that weight; `intState_univ` gives its mass as
  `∫⁻ ρ`, so it is not a probability measure unless `g` is normalized;
* `intState_reflectionPositive`: `0 ≤ ∫ z, F z.2 * F z.1 ∂(intState ν g)` for bounded measurable
  `g ≥ 0` and a bounded cylinder observable `F` of one half;
* `intState_expectation_re_nonneg`: the same after dividing by the mass.

The mechanism is the factorization, not an expansion: `⟨θF F⟩_int = ∫ θ(F g)(F g) dμ₀ ≥ 0` by the
free theorem `covState_reflectionPositive` applied to `F g`. What remains open is a general
reflection-invariant density, an unbounded `V₊` and the `L²` closure of the positive-time algebra.

**Verification.** `lake build BookProof.OSReconstruction.HalfSpaceInteractingReflectionPositivity`
and `lake build Book.EuclideanMomentHierarchy` succeed with no warning from either file and no line
above 100 code points; `lake build Work.EuclideanMomentAudit` audits 102 declarations, all
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

### The form-finite statement, and why a general density has no such argument (2026-11-16d)

**The `L²` step, taken as far as it goes.** The boundedness of the observable in
`covState_reflectionPositive` and `intState_reflectionPositive` was doing exactly one job: making
the triple product integrable. Stating that integrability as the hypothesis removes every bound:

* `covState_reflectionPositive_of_integrable`: `0 ≤ ∫ z, H z.2 * H z.1 ∂covState ν` for
  *measurable* `H` whose triple product is `Integrable` over `ν × (γ × γ)`;
* `intState_reflectionPositive_of_integrable`: the same for `intState ν g` with a *measurable*,
  *unbounded* `g ≥ 0` and a *measurable, unbounded* `F`, the hypothesis being the finiteness of
  `F z.2 * F z.1 * ρ(z)` in the state.

The proof is unchanged — `⟨θH H⟩ = ∫ (S_t H)² dν` with `S_t H = ∫ H (t + x) dγ` — so what is
missing for the `L²` closure of the positive-time algebra is not a mechanism but the
bounded-truncation argument that discharges finiteness from `MemLp`.

**A general reflection-invariant density has no such argument — and does not need one, because
the statement is false.** Reflection positivity is a *positivity* condition on the reflected
kernel, whereas reflection invariance is a *symmetry* of it. Concretely, in exactly the state
framework of these modules: let `ρ(z) = 1 − ε h(z₁) h(z₂)` with `|h| ≤ 1`, `∫ h dγ = 0`,
`∫ h² dγ = 1` and `0 < ε < 1`. Then `ρ ≥ 1 − ε > 0` pointwise, so `ρ d(γ⊗γ)` is a probability
density, and `ρ` is reflection invariant by symmetry of `h(z₁)h(z₂)`. But

  `⟨θh, h⟩_ρ = ∫ h(z₂) h(z₁) (1 − ε h(z₁)h(z₂)) dγdγ = (∫h)² − ε (∫h²)² = −ε < 0`,

so reflection positivity fails for the admissible test function `F = h`. For a shared random shift
the same computation gives `∫_t [(∫ h dγ)² − ε (∫ h² dγ)²] = −ε`, so the failure is not an
artefact of the product state. Replacing `1 − ε h₁h₂` by `1 + ε h₁h₂` restores positivity: the
sign of the coefficient of the rank-one term *is* the statement.

**What this says about the class we proved.** The densities that work are the nonnegative sums of
matched rank-one products, `ρ = Σ_i w_i (g_i)₁ (g_i)₂` with `w_i ≥ 0` (signed `g_i` are allowed as
long as the sum is nonnegative), because then the OS form is a sum of squares
`Σ_i w_i (∫ F g_i dμ)²`. That is the positive semidefinite cone of the reflected kernel — the cone
the two theorems of 2026-11-16a and 2026-11-16c generate — and not a large-`V` statement.

**Consequence for the plan.** A general interaction cannot acquire reflection positivity from
reflection invariance plus work on this mechanism. It needs an additional positivity structure —
the standard ones being `V = V₊ + θV₊` (the class proved here), a decomposition of `V` into terms
each individually reflection positive with nonnegative coefficients (GKS/Griffiths type), or an
analytic continuation with a convergent expansion in a regime where the reflection-positive cone is
stable. **None of these is available in this corpus for a general `V`, and the counterexample above
shows that no argument of the "invariance ⟹ positivity" shape can exist.** The counterexample is a
three-line computation and is *not* yet formalized in Lean; it needs a concrete `h` on the
two-site space and the product-measure Fubini computation, which `covState_reflectionPositive`'s
proof already contains the pieces for.

**Verification.** `lake build BookProof.OSReconstruction.HalfSpaceInteractingReflectionPositivity`,
`lake build Book.EuclideanMomentHierarchy` and `lake build Work.EuclideanMomentAudit` succeed;
the audit reports `[propext, Classical.choice, Quot.sound]` for both new declarations; no `sorry`;
no line above 100 code points in the two edited Lean files.

### Counterexample and the product-state case, formalized (2026-11-16e)

The 2026-11-16d analysis is now Lean, in the same module:

* `generalWeight_pos`, `generalWeight_swap`, `generalWeight_osForm`: the weight `1 - ε h z₁ h z₂`
  is strictly positive, reflection invariant, and its OS form on `h` is `-ε` (two applications of
  `integral_prod_mul`, one per half);
* `not_reflectionPositive_of_generalWeight`: the packaged negative statement — a strictly positive
  invariant weight with a negative OS form, so invariance does not imply positivity;
* `productState_reflectionPositive`: for a product state the form is a square
  `(∫ H)²`, so **every** function of one half is admissible — no measurability, bound or
  integrability. That is the complete answer to the `L²` question at the `ν = δ₀` end.

The shared shift is what blocks the general `L²` statement, not unboundedness: with a shift the
form is a mean of squares of *integrals*, and the truncation route cannot close it because the
truncations' dominated convergence needs the integrand's integrability — the very hypothesis being
discharged. The `MemLp` route needs `MemLp` of each half under `ν ⊗ γ ⊗ γ`, which needs a
marginal-lifting lemma for `(t, x, y) ↦ (t, x)` that mathlib does not have under the names tried;
`MemLp.integrable_mul` would then finish it in three lines.

### The marginal lift: `MemLp` closes the shifted-state `L²` case (2026-11-16f)

The 2026-11-16e entry recorded the `L²` gap as "needs `MemLp.integrable_mul` after a marginal lift
mathlib does not provide". It provides the pieces instead, and they are two lines each:

* `measurePreserving_covMarginal_left` / `_right` — the projections `(t, x, y) ↦ (t, x)` and
  `(t, x, y) ↦ (t, y)` push `ν ⊗ (γ ⊗ γ)` onto `ν ⊗ γ`. Both are `Prod.map id Prod.fst`/`Prod.snd`,
  so `Measure.map_prod_map` plus `map_fst_prod`/`map_snd_prod` reduce them to the marginal law of
  one Gaussian, which is `γ` because `γ` is a probability;
* `covState_reflectionPositive_of_memLp` — `0 ≤ ∫ H z.2 * H z.1 ∂covState ν` from
  `H(· + ·) ∈ L²(ν ⊗ γ)` and measurability of `H`: no bound, no integrability hypothesis, no
  finiteness hypothesis. `MemLp.comp_measurePreserving` lifts it to the triple product and Hölder
  multiplies the halves.

The truncation route is not merely unnecessary but circular — its dominated convergence needs an
integrable majorant of `(S_t H)²`, which is the finiteness being proved.

The interacting state then costs one line rather than a second proof. `intState` is `covState`
reweighted by the product `g z.1 * g z.2`, so the weighted OS form *is* the free form of `F * g`;
`intState_reflectionPositive_of_memLp` is `covState_reflectionPositive_of_memLp` applied to that
product, with `L²(g F)` on `ν ⊗ γ` as the hypothesis.

For the weights C2/E3 actually uses, that hypothesis needs no separate work: they are bounded,
and a bounded nonnegative factor can only shrink a norm, so `memLp_shift_mul_of_bound` derives
`L²(g F)` from `L²(F)` by `MemLp.of_le` against the constant multiple `D * F`.
`intState_reflectionPositive_of_memLp_of_bounded` is the resulting statement — bounded factorized
weight, unrestricted measurable `L²` observable, no finiteness assumption — and it strictly
generalizes `intState_reflectionPositive`, whose sup-norm hypothesis on `F` existed only to make
the form finite. Still open: an unbounded `V₊`, and the closure of the positive-time algebra.

**Verification.** The three declarations build with no `sorry` and no new warnings; the audit
reports `[propext, Classical.choice, Quot.sound]`; no line above 100 code points in the new text.

### The reconstruction space: completed, and closed under products (2026-11-16i)

Section 7 of `EuclideanMomentHierarchy` realized the quotient of families by null families inside
`E`. Two gaps remained, and both were cheap once stated precisely.

*Completion.* The realized vectors are closed under addition and scaling — addition is
`familyVector_sum` and a scalar multiple rescales the operators — so they form a submodule
`reconPreHilbert`, and the span of section 7 is that submodule, not something larger. Its
topological closure `reconSpace` is then closed by definition, hence complete
(`reconSpace_complete`), dense over the pre-Hilbert space (`closure_reconPreHilbert`), and minimal
among closed subspaces containing the classes (`reconSpace_minimal`), which is what makes the
completion canonical rather than an arbitrary choice. The inner product is the ambient one.

*Products.* `familyProduct` is the joint insertion family on `ι ⊕ κ`. The identity that carries the
closure is `familyVector_sum`: the reflected vector of a product is the *sum* of the two vectors.
So a product of families is again a family, its form is the squared norm of that sum and hence
nonnegative with no hypothesis, and `norm_familyVector_le_add` gives the continuity that lets the
product descend to the completion.

Two things this is not: the product is the OS product of insertion families, not pointwise
multiplication of `L²` functions, and the index types are `Type` rather than an arbitrary universe.

### Unbounded `V₊`, the pointwise product, and the definition audits (2026-11-16j)

*An unbounded weight.* `memLp_shift_mul_of_bound` could not reach it, because with `g` unbounded
`MemLp (g F)` genuinely does not follow from `MemLp F`. The bound was never the point: Hölder is.
`memLp_shift_mul_of_memLp` multiplies two `L⁴` functions into an `L²` (`MemLp.mul'`), and
`intState_reflectionPositive_of_memLp_unbounded` is the interacting inequality with a measurable
*unbounded* weight. For a Gaussian every polynomial growth is in every finite `Lᵖ`, so
`V₊ = λ‖x‖^k` is covered at either sign of the coupling.

`HolderTriple 4 4 2` has no numeral instance and `norm_num` cannot invert in `ℝ≥0∞`; the arithmetic
`((4)⁻¹ + (4)⁻¹)⁻¹ = 2` goes through `ℝ≥0` by `ENNReal.coe_inv`/`coe_add`, with each `coe_inv`
carrying its `≠ 0` side condition, and the class field follows by `inv_inv`.

*The pointwise product.* It closes only against an essentially bounded factor — Hölder at
`(2, ∞)`, i.e. `memLp_mul_of_memLp_top`. `L² × L² → L²` is false, not open, and the witness is
formalized: on `volume.restrict (Set.Ioo 0 1)`, `memLp_rpow_neg_third` puts `x ↦ x^(-1/3)` in `L²`
(exponent `-2/3 > -1`) while `not_memLp_rpow_neg_third_mul_self` keeps its pointwise square out
(exponent `-4/3 < -1`), packaged as `l2_not_closed_under_pointwise_mul`. The engine is
`memLp_two_iff_integrable_sq` plus `integrableOn_Ioo_rpow_iff`. So the `L²` closure is a module
over the essentially bounded observables, not an algebra under pointwise multiplication.

Two rpow traps: `IntegrableOn.congr_fun` needs the goal stated as `IntegrableOn` (a bare
`Integrable` on `μ.restrict s` is only definitionally that), and `Real.rpow_mul`'s exponent is `ℝ`
while `(x ^ y) ^ 2` is a natural power — so `← Real.rpow_two` has to convert the natural power to a
real one before the multiplication law applies.

*Audits.* Every definition of `EuclideanMomentHierarchy` and `GaussianChainScales` now carries an
`#audit_axioms` line, so a definition that pulled in an axiom could no longer hide behind the
theorems' reports.

### The U3/U6 mass arithmetic is a lemma packet (2026-11-24)

U6 step 1 asks for the inverse-interval, two-level error and positive-margin lemmas before
any coupling witness.  `BookProof/Sirk/ChapterMassErrorArithmetic.lean` (namespace
`BookProof.ChapterMassErrorArithmetic`) now carries them, over `ℝ` with no physics import:

* **`resolvent_inv_interval`** / **`energy_interval`** — U3's first display: from
  `|mu − muhat| ≤ e`, `0 < e < muhat`, `1/(muhat+e) ≤ 1/mu ≤ 1/(muhat−e)`, and the
  energy window after `E = s(1/mu − κ)` for `s ≥ 0`;
* **`mass_lower_bound`** / **`mass_lower_bound_pos`** —
  `M ≥ s[1/(muhat₁+e) − 1/(muhat₀−e)]`, positive when `muhat₀ − muhat₁ > 2e`;
* **`level_error_bound`**, **`mass_error_bound`** — `|M − Mhat| ≤ E_gap` with U3's
  `Mhat` and `δ₀ + δ₁`, and **`positive_margin`** / **`gapError_le_two`** implementing
  the stopping rules `Mhat > E_gap` and `Mhat > 2 E_level`;
* **`levelError_uniform`** / **`gapError_uniform`** — the dimension-independent
  `Ebar_gap = 2 s e/(u0(u0 − e))` under a denominator margin `u0 > e`.

**Boundary.** The ordered true resolvent values (the min–max/counting output), the
whole-space bound `e_R ≤ e` and the uniform margin `u0` are *hypotheses*, not theorems
here.  Nothing in this module instantiates U5 or claims a gap; it is the arithmetic the
SIRK/Temple chain will consume once those inputs are supplied.

**Verification.** `lake build BookProof.Sirk.ChapterMassErrorArithmetic` succeeds
(`8026 jobs`), no warning from the file and no line above 100 characters; `#print axioms`
on the five main theorems gives `[propext, Classical.choice, Quot.sound]`.

### The U5 witness contract is a soundness theorem (2026-11-24b)

`BookProof/Sirk/ChapterStrongCouplingWitness.lean` (namespace
`BookProof.SirkStrongCouplingWitness`) defines **`StrongCouplingWitness`**: the declared
threshold `g_sc`, the coupling `g_star ≥ g_sc`, the four distinct parameters
`L, m, q, N_shift`, scale `s > 0` and shift `κ > 0`, the scalar error allowance `e`,
the denominator margin `u0`, the estimated and true resolvent values, and a
positive real margin `η`. Its fields include the two scalar level errors,
`e < u0 ≤ muhat₁ ≤ muhat₀` and `η ≤ Mhat − Ebar_gap`. An operator-backed instance
must derive those errors from spectral coverage and the whole-space estimate. Record the
rational certificate margin and its cast to ℝ when supplying numerical data.

Soundness composes with the 2026-11-24 arithmetic packet: `certifiedMass_pos`,
`uniform_error`, `certifiedMass_le_mass`, **`mass_positive`** (also via
`mass_positive_of_margin`), the two energy windows and `mass_lower_bound_of_witness`.
An inhabited witness therefore proves a strictly positive inner excitation mass at its
own coupling.

**Boundary.** `g_sc` is a declared threshold, not the lattice `g²/2` value, which U5
excludes for the unchanged operator.  No numerical row is instantiated here:
`qcdG2M4Row` is a truncated/reflection diagnostic, not an inhabitant.  The spectral
count, `e_R ≤ e` and `u0` stay hypotheses; all couplings, regulator removal and U4's
absolute outer-vacuum bound are untouched.

**Verification.** `lake build BookProofMassError` (`8028 jobs`) and `lake build BookProof`
(`9070 jobs`) succeed, no warning from the file and no line above 100 characters;
`#print axioms` on the three main theorems gives `[propext, Classical.choice, Quot.sound]`.
The two modules are their own independent part (`BookProofMassError`), so the
import-components gate stays at baseline.

### The U1 counterchecks are formal examples (2026-11-24c)

U6 step 2 asks for the two U1 warnings as small examples, so no later theorem silently
asks for an impossible norm limit.  `BookProof/Sirk/ChapterFiniteRankObstructions.lean`
(namespace `BookProof.FiniteRankObstructions`) supplies them:

* **`finiteRank_has_kernel`** — a finite-rank operator on an infinite-dimensional space
  has a nonzero kernel vector;
* **`finiteRank_isometry_norm_sub_ge_one`** (and `..._identity_...`) — `1 ≤ ‖U − F‖`
  for an isometric `U` and finite-rank `F`, so seed-wise Krylov convergence cannot give a
  vanishing worst-case unitary-flow error;
* **`finiteRank_isCompactOperator`** and **`isCompactOperator_of_tendsto_finiteRank`** —
  finite-dimensional range is compact, and so is a norm limit of finite-rank operators;
* **`not_tendsto_finiteRank_to_isometry`** / **`..._to_identity`** — an isometry on an
  infinite-dimensional space is not such a limit.

**Boundary.**  No claim that `R_g` is non-compact: the obstructions only say an
`e_R → 0` assertion for finite-rank reconstructions of the unreduced operator would be a
compact-resolvent claim, which U1 forbids without proof.  Pricing the leakage/tail or
using a finite positive error for U5 stays the route.

**Verification.** `lake build BookProof` succeeds (`9071 jobs`), no warning from the file
and no line above 100 characters; `#print axioms` on the four main theorems gives
`[propext, Classical.choice, Quot.sound]`.

### The U2 non-growth envelope is arithmetic (2026-11-24d)

`BookProof/Sirk/ChapterBudgetEnvelope.lean` (namespace `BookProof.BudgetEnvelope`) lands
the order/arithmetic half of U6 step 3.  With `rationalBudget = 2 Cbar Dbar e^{−a q}` and
`errorBudget = rationalBudget + T + S + O + F`:

* **`rationalBudget_antitone`** / **`errorBudget_nonGrowth`** — for `a > 0` and a
  nondecreasing schedule `q_m`, `B(g,L,q_m) ≤ B(g,L,q_m₀)` for `m₀ ≤ m`: the explicit
  non-growth guarantee U2 asks for;
* **`powBudget_nonGrowth`** — the same in the `ρ^q` form of `geomMarker_rate`;
* **`shift_positive_of_lt_div`**, **`admitted_order_le_ceil`**,
  **`finite_admitted_orders`** — `γ_j = N − s j > 0`, `q < N/s`, finitely many orders;
* **`dmin_lower_bound_does_not_control`** — a lower bound on `Dmin` cannot bound a product
  in which `Dmin` multiplies, so the old `inf Dmin_m > 0` has the wrong direction.

**Boundary.** No instantiation: no `Cbar, Dbar, a`, shift budget or allocation is computed
for `ymHamiltonian`, and the scalar rational error remains `geomMarker_error_le`.

**Verification.** `lake env lean BookProof/Sirk/ChapterBudgetEnvelope.lean` and
`lake build BookProof` succeed; no warning from the file and no line above 100 characters;
`#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

### The U5 search census over the recorded campaign (2026-11-25)

U5 asks for one coupling whose certified mass exceeds its error budget.  The search
actually on record is the gauge-fixed campaign in
`../unfer/fock_sirk/tests/fixtures/mass_gap_campaign/`: 20 manifest rows (ten distinct
solves at `g ∈ {0, 1/2, 1, 2, 3}`, `m ∈ {10, 12}`, cross-checked at `N = 6, 8`), **all**
with `certified_positive: false`.

`BookProof/Sirk/ChapterWitnessCensus.lean` transcribes the ten solves and proves
`census_lo_le_zero`, `census_gap_le_zero`, `row_margin_le_zero` and `no_positive_margin`:
no positive `η` can satisfy the witness field `η ≤ Mhat − Ebar_gap = gap − delta` on any
recorded row.  The one positive window `[1.932, 2.043]` is isolated as
`latticeEraDiagnostic` — the lattice-era `g = 2, m = 4` solve of `qcdG2M4Row`, emitted
`physical: false` and proved `diagnostic_not_in_campaign`.

`scripts/check-witness-census` re-parses the Lean transcript and the NDJSON fixtures to
catch drift (10 solves / 20 manifest rows / zero certified-positive).

**Boundary.** This is a search result, **not a no-gap theorem**.  The exact truncated gaps
are positive and grow with `g` (≈ 0.09 at `g = 1`, ≈ 1.24 at `g = 2`); the certificate
fails because the squeezed ground's Parlett residuals make the window far too wide.  U5
still needs a solve whose signal exceeds its budget; no continuum or regulator claim is
made, and no witness is instantiated.

**Verification.** `lake build BookProofMassError` (8029 jobs) and `lake build BookProof`
(9073 jobs) succeed; `scripts/check-witness-census` reports
`[ok] census matches 10 solves / 20 manifest rows, 0 certified_positive`; no warning and no
line above 100 characters; `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

### Three bounded mass-gap steps (2026-11-25b)

Done in order, without claiming the continuum theorem:

1. **Finite-model witness.** `ChapterFiniteModelWitness.FiniteModelCert` bundles the cutoff
   `N`, operator data, count level `β` and positive margin; `gap_pos` composes Temple with
   `gap_of_temple_bounds` to prove the gap of `H_N` positive.  `qymG2N10Row` transcribes the
   `g = 2, N ≤ 10` Lanczos-60 row (certified 1.221834608) and its arithmetic is checked;
   the operator-level hypotheses remain fields, not asserted here.
2. **Courant–Fischer count.** `ChapterMinMaxCount` proves that a form bound on `yᗮ` forces
   `b ≤ minmaxLevel A 1` (two-dimensional subspace meets `yᗮ`) — the `k = 1` inequality the
   plan records as missing.  It is an inequality, not an eigenvalue count.
3. **Absolute one-particle floor.** `ChapterAbsoluteFormBound` shows that with a root
   direction and `g > 0`, `m = rootCount T · g/(2√2) > 0` bounds the Yang–Mills symbol and
   its core/closed forms and spectrum.  This is the diagonal model, not the full `h_g`; the
   `dΓ` lift still takes its one-particle gap as a hypothesis.

**Verification.** `lake build BookProof` succeeds (9076 jobs); no warning from the new
files and no line above 100 characters; `#print axioms` gives `[propext, Classical.choice,
Quot.sound]`.  The modules join `BookProofOperatorCore`; its target roots were updated.

### The finite-model witness row is emitted and drift-checked (2026-11-25c)

`unfer/fock_sirk/tests/finite_model_witness_emission.rs` emits the count-certified
`g = 2, N ≤ 10` row to
`fock_sirk/tests/fixtures/finite_model_witness/qym_g2_n10_count.ndjson`: sector blocks of
`H_N`, `β` from `certify_spectrum`, exact in-sector ground vectors (residual ~1e-13),
Temple, with positive/sound assertions before writing.  Emitted:
`θᵒ₀ = -9.02285258839461`, `rᵒ = 1.0810843612259794e-13`,
`θᵉ₀ = -10.244687196756285`, `β = -7.5819940659713465`,
`temple = exact = 1.2218346083616751`, `physical: false`.

`qymG2N10Row` in `ChapterFiniteModelWitness.lean` now transcribes those exact numbers, and
`scripts/check-finite-model-witness` fails on drift.  The full-operator census remains
unchanged (20/20 `certified_positive: false`).

**Boundary.** A rigorous gap for `H_N` at one cutoff, emitted `physical: false` — not the
continuum theorem and not an inhabitant of the full-operator `StrongCouplingWitness`.

**Verification.** `cargo test --release -p fock_sirk --test finite_model_witness_emission`
passes; `python3 scripts/check-finite-model-witness` reports `[ok]`;
`lake build BookProof` succeeds.


### Kinetic Casimir of the Gauss constraint (2026-11-25f)

`BookProof/ChapterBrstYmCommute.lean` recorded the Hamiltonian half of `[H, Ω] = 0` as
two missing Casimir lemmas.  The first now exists:
`BookProof/Qym/ChapterYangMillsGaussCasimir.lean` proves `momSq_comm`,
`[Σ_{(j,b)} π², 𝒢_d] = 0` on the Gauss–polynomial core, for every colour `d`.

The route is direct rather than through the raw `∂`/`x` pair: `mulOp_X_comm_deriv` and
`pderiv_comm_deriv` (built on `pderiv_pderiv` and the concrete `∂_i (ymGaussVec G d k)`,
`pderiv_vec_eq`) give the adjoint action on the deformed ladders `derOp = ∂ − ½ x`,
`derOp_comm_gauss`; `sum_sq_comm_of_adjoint` then cancels the squares because the
coefficient matrix is antisymmetric (`G.antisymm`).  `derOpSq_comm` is the `derOp` form
and `momSq_comm` the `π = −i ∂` form.

**Boundary.** `ymGauss_comm_magSq`, `[Σ B², 𝒢_d] = 0`, is still open: it needs the field
strength to transform in the adjoint, `𝒢_d(B_{ia}) = Σ_g f_{agd} B_{ig}`, whose scalar
content is the contracted Jacobi identity.  So `[H, Ω] = 0` itself, `ymOmega_comm_ymH`
and the `physicalStates`/`exactStates` membership corollaries remain open, and the
`ymPolyH` packaging the module docstring used to promise does not exist.

**Verification.** `lake build BookProof.Qym.ChapterYangMillsGaussCasimir` succeeds (8067
jobs); `#print axioms` on `momSq_comm`, `derOpSq_comm`, `derOp_comm_gauss` and
`pderiv_vec_eq` gives `[propext, Classical.choice, Quot.sound]`.

#### The magnetic half's identity, reduced

`ymGauss_comm_magSq` needs `𝒢_d(B_{ia}) = Σ_g f_{agd} B_{ig}`.  Expanding `magPoly`
(product rule on `A_jb A_kc`) leaves exactly one scalar identity, the docstring's
contracted Jacobi statement

`Σ_e f_{aec} f_{ebd} + Σ_e f_{abe} f_{ecd} = Σ_g f_{agd} f_{gbc}`,

and it is not an extra hypothesis: `G.jacobi a b c d` says the left side equals
`−Σ_e f_{bce} f_{ead}`, and `G.cyclic` rewrites that to `Σ_e f_{ebc} f_{aed}`, which is the
right side after `G.antisymm`.  Checked numerically against the su(3) structure constants
over all 4096 index tuples before attempting the proof (0 failures).

**Landed** in `BookProof/Qym/ChapterYangMillsGaussCasimir.lean`: `mulOp_comm_deriv` (the
`[mulOp f, 𝒢] = −mulOp (𝒢 f)` form), the two coordinate evaluations
(`ymGaussDer_X_idxA` / `ymGaussDer_X_idxD`), the cubic contraction `ymGaussDer_magCubic`
organised by two summation swaps (`sum_swap_idx`, plus the index rotations
`sum_rotate3` / `sum_rotate5`), the reordering `magPoly_adjoint_sum`, and `magSq_comm`
through `sum_sq_comm_of_adjoint` with the coefficient matrix `rotCoeff`.  No separate
sign swap is needed: the `−` from `[mulOp B, 𝒢] = −mulOp (𝒢 B)` is exactly `G.antisymm`,
so the same `rotCoeff` that served the kinetic half serves here.  With `momSq_comm`,
`ymHamPoly_comm` follows, then `ymOmega_comm_ymH` (via `brstCharge_comm_of_comm`) and
the membership corollaries `ymH_mem_physicalStates` / `ymH_mem_exactStates`.

### Executed: the Gauss-Casimir slice re-verified from the tree (2026-11-26b)

The two entries above were re-run against the committed tree rather than trusted from the log. The
2026-11-25f boundary paragraph still lists `ymGauss_comm_magSq` (and, after it, `ymOmega_comm_ymH`
and the membership corollaries) as open; the reductions that follow it landed all of them, so that
paragraph is superseded — the names to use are `magSq_comm`, `ymHamPoly_comm`,
`ymOmega_comm_ymH`, `ymH_mem_physicalStates` and `ymH_mem_exactStates`, in
`BookProof.Qym.ChapterYangMillsGaussCasimir`.

**Verification.** `lake build BookProof` succeeds (9126 jobs) and
`#print axioms` on `momSq_comm`, `magSq_comm`, `ymHamPoly_comm`, `ymOmega_comm_ymH`,
`ymH_mem_physicalStates` and `ymH_mem_exactStates` each reports
`[propext, Classical.choice, Quot.sound]`, as the module docstring claims. Two boundaries stand
unchanged and are not closed by any of this: the `ymPolyH` packaging the earlier docstring
promised still does not exist, and the physical Yang-Mills mass gap remains open.
