# pCNL: Mehler operators, nested Fock representations and convergence certificates

## Active work order: R15 bidirectional formalization & simulation loop (S7–S11) · 2026-12-04

This section supersedes the `2026-11-27` `S0–S6` work order (now completed and axiom-clean
across **38** `BookProof/MCMC/` modules at `timepiece` `6721fa8`, including the 2026-12-02 §3
named-sampler additions `pcnSweep` and `pcnSamplerOp` in
[ApproximateKernelError.lean](BookProof/MCMC/ApproximateKernelError.lean) and
[PredictiveErrorFromGap.lean](BookProof/MCMC/PredictiveErrorFromGap.lean)). The `2026-11-27`
and `2026-11-20` sections remain preserved below as completed baseline and historical detail.

This revision inspects Lean source (`timepiece` `6721fa8`), Rust source and recorded logs
(`../unfer` `74a7ef8`), and documentation (`../test` `ba734fa`); it runs no new Lean build or
numerical experiment and claims no newly proved theorems beyond those already built at `6721fa8`.
**RLCD / Edge0 is permanently discontinued and scheduled for full code, test, example, and CI
removal in `../unfer/pcnl/RESEARCH_PLAN.md` §R15.6** (per 2026-12-04 user direction); zero
Lean proofs are scheduled for RLCD or Edge0.
[R15 plan](../unfer/pcnl/RESEARCH_PLAN.md) ·
[Results ledger](../unfer/docs/PCNL_STATUS.md) ·
[R14 gate logs](../unfer/logs/pcnl_r14_gates/README.md) ·
[R15 gate logs](../unfer/logs/pcnl_r15_gates/README.md) ·
[P6 written review](../unfer/docs/PCNL_P6_REVIEW.md) ·
[Aligned deep learning chapter](Book/AlignedDeepLearning.lean) ·
[nGPT documentation](../test/unfer/ngpt.md)

### Bidirectional loop: simulations ↔ Lean formalization (2026-12-04)

| Empirical / formal bridge | Simulation finding → Lean target (`S7–S11`) | Lean theorem → Rust `R15` experiment |
|---|---|---|
| **Curved-shell wall & hit-and-run** | `R14` (`0/1800`) and `R15.4` Phase 1 (`0/80`) pCNL stalls, `κ = 2e6` in `57,378` dims, and `+0.001978 ± 0.000275` OOD drift motivate **`S7`** (boundary-layer mass scaling in `(d, κ)` and exact 1-D hit-and-run / subspace-mixture slice invariance). | [GaussianProductGap.lean](BookProof/MCMC/GaussianProductGap.lean) (`gaussianTiltPiPCNOp_norm_le`), [PCNGaussianFloor.lean](BookProof/MCMC/PCNGaussianFloor.lean) (`pcnBallConst_no_uniform_floor`), and [PriorRefreshDoeblin.lean](BookProof/MCMC/PriorRefreshDoeblin.lean) (`mixtureStepKernel_l2_contraction`) motivate `R15.3`'s **subspace-split pCN**, **complement prior shrinkage** OOD audit, and low/medium-dim **subspace prior-refresh mixture** `K_ω`. |
| **Distillation memorization gap** | `R14`'s `0.005657` train fidelity vs. `0.387652` test RMSE and `0.178` 90% coverage on 240 fit rows motivates **`S8`** (transfer-to-population PAC-Bayes risk composing `S3` + `S4`, plus closed-form heteroscedastic Gaussian-KL unique minimizer). | [PacBayesBasin.lean](BookProof/MCMC/PacBayesBasin.lean) (`pacBayes_sqrt_bound`, `gaussKLDiag`), [IntraBasinSWA.lean](BookProof/MCMC/IntraBasinSWA.lean) (`swa_variance_bound_of_reversible`), and [GlobalLipschitz.lean](BayesianTransformer/Transformer/GlobalLipschitz.lean) (`normalized_fderiv_le`) motivate optimizing exact **Gaussian KL** (`R15.1`), logging student `gaussKLDiag / N_transfer`, checking SWA lag-1 `(2 − γ̂)/(K γ̂)`, and comparing `Variant::Cosine` vs `Variant::Standard` student OOD stability (`R15.2`). |
| **RL return-floor & boundary collapse** | `R14` `H = 2` (`+0.4774 ± 0.0786` on 15-param linear policy) vs. `R15.4` Phase 1 `FeasibleReturn` collapsing all members onto `L ≈ τ` (`TV 0.0437`, `moves = 400` dropping TV to `0.0189`) motivates **`S9`** (multi-step `R̂_H` proper-target regularity + **N** KKT boundary-collapse obstruction when `⟨∇R̂, ∇L⟩ > 0`). | `S9`'s boundary-collapse obstruction ends ad-hoc constrained-wall heuristics in `R15.4` Phase 2, redirecting effort to interior sampling, compact `d = 4` vs `d = 8` capacity, and larger corpora (`examples/r15_transformer_rl.rs`). |
| **Seed-induced knee vs. Gibbs MCMC** | `R14` knee ensembles beating hit-and-run on OOD by `~7 SE` and `R15.4` Phase 1 knee retaining `3×` diversity (`0.1309` vs `0.0437`) motivate **`S10`** bridging [ChapterDeepLearningSampling.lean](BookProof/Attention/ChapterDeepLearningSampling.lean) / [ChapterDeepLearningEnsemble.lean](BookProof/Attention/ChapterDeepLearningEnsemble.lean) (`inducedPrior`, `posterior_expectation_eq_seed_ratio`) to [SatisficingTarget.lean](BookProof/MCMC/SatisficingTarget.lean)'s `satDensity` (finite-seed self-normalized importance weighting & Kish ESS). | `ChapterDeepLearningEnsemble` motivates adding **self-normalized importance-weighted knee ensembles** (`w_m ∝ exp(−Φ(θ_m))`, Kish ESS) as an explicit comparator alongside MCMC in `R15.1`–`R15.3` and pinning it in `R15.0`. |
| **Off-visitation RL covariate shift** | `R15.4` Phase 1's `0.002756` visited KL vs. `0.068018` uniform KL and `−0.1650 ± 0.0771` paired rollout return drop motivate **`S11`** (sharpening [PolicyDistillationReturn.lean](BookProof/MCMC/PolicyDistillationReturn.lean) §5 `distilled_return_bound_offpolicy` to S4's one-sided `KL(π₁‖π₂)/2` + empirical-vs-true visitation support-mismatch bound). | `PolicyDistillationReturn` §5 (`hreachKL : ∀ t, ...`, `½ R_span H(H+1) √K`) fixes `R15.4` Phase 2's diagnostic (adding the missing `½ H(H+1)` horizon factor, tracking `max_{t < H}` teacher- and student-visitation KL, and testing mixed visitation + perturbed/DAgger transfer pools). |
| **Named-sampler `S6` & continual carry** | Dec 2 §3 `pcnSweep` / `pcnSamplerOp` plus `R14`'s non-binding `36/36` ceiling-stop stream feed `R15.0` parity (`tests/r15_parity.rs`) and `R15.5` binding document-shift streams (`ultrabert_20ng4` → `ultrabert_agnews`). | `pcnSweep_tv_contraction`, `pcnSampler_mcError_le`, `gaussKLDiag`, and `GaussianProductGap` guide tracking sequential `gaussKLDiag(Q_t ‖ Q_{t-1})` and comparing `DiagonalPosterior` vs. `LowRankPosterior` under non-zero-mean prior carry (`R15.5`). |

### Proposed Lean 4 packets S7–S11 (active proof order, 2026-12-04)

Execute **S7 → S8 → S9 → S10 → S11** under `BookProof/MCMC/` (`sorry`-free under `lake build`,
passing `scripts/axiom-audit` with `propext`, `Classical.choice`, `Quot.sound` only). Proposed
module paths below are in backticks until created and compiled.

1. **S7 (`` `BookProof/MCMC/ShellBoundaryLayer.lean` ``, `` `BookProof/MCMC/HitAndRunSlice.lean` ``) — Curved-shell boundary-layer scaling & slice invariance:**
   - **C (`ShellBoundaryLayer`):** On radial/Gaussian shell targets $\{L(\theta) \le \tau\}$ under
     $\Phi_{\tau,\kappa,\alpha}$, bound excess shell mass $\mathbb{E}[\max(0, L-\tau)]$ and
     isotropic-proposal acceptance degradation as functions of confinement $\kappa$ and ambient
     dimension $d$ (**B:** exact radial/quadratic shells first, complementing `R15.3`'s
     empirical $\kappa \times d$ sweeps).
   - **U (`HitAndRunSlice`):** Prove stationarity (`π`-invariance) of abstract 1-D conditional
     slice updates along symmetric ray distributions—covering isotropic rays, orthonormal
     subspace-mixed rays (`B Bᵀ + complement`), and Neal's stepping-out/shrinkage interval on
     quasi-concave/bounded level sets (**B:** exact conditional slice law; finite-step
     `max_expand`/`max_shrink` truncation remains a Rust numerical check).
2. **S8 (`` `BookProof/MCMC/DistillationGeneralization.lean` ``) — Transfer-to-population distillation risk & Gaussian-KL head:**
   - **U (Heteroscedastic Gaussian KL):** For positive variances $v_t, v_s > 0$ and means
     $\bar f, \mu_s \in \mathbb{R}$, prove the closed-form Gaussian KL
     $\frac{1}{2}\big[\log(v_s/v_t) + (v_t + (\mu_s - \bar f)^2)/v_s - 1\big] \ge 0$ with
     unique minimizer $(\mu_s, v_s) = (\bar f, v_t)$, extending [PosteriorDistillation.lean](BookProof/MCMC/PosteriorDistillation.lean)
     from finite alphabets to heteroscedastic vector heads (`R15.1`).
   - **U/B (Transfer-to-population risk):** Compose [PacBayesBasin.lean](BookProof/MCMC/PacBayesBasin.lean)
     (`pacBayes_sqrt_bound`) with [PosteriorDistillation.lean](BookProof/MCMC/PosteriorDistillation.lean)
     (`student_triangle_transfer` / `tvFin_le_sqrt_half_kl`) to separate population student risk
     into (i) teacher population risk, (ii) finite-transfer-pool PAC-Bayes complexity
     $\sqrt{(\mathrm{KL}(Q_{\text{stu}}\|P_0)+\log(1/\delta))/(2 N_{\text{pool}})}$, and
     (iii) empirical transfer discrepancy on $N_{\text{pool}}$ samples (**B:** assumes i.i.d.
     bounded/sub-Gaussian draws on the transfer distribution; OOD support mismatch outside the
     transfer law stays explicit).
3. **S9 (`` `BookProof/MCMC/ReturnFloorObstruction.lean` ``) — Multi-step return-floor regularity & KKT wall-collapse obstruction:**
   - **U (Regularity):** For bounded finite-horizon tree return $\hat R_H(\theta) \in [R_{\min}, R_{\max}]$,
     combine [SatisficingTarget.lean](BookProof/MCMC/SatisficingTarget.lean) and
     [PolicyDistillationReturn.lean](BookProof/MCMC/PolicyDistillationReturn.lean) to prove
     nonnegativity and proper-target normalization ($0 < Z \le 1$) of
     $\Phi_{\text{RL}} = \kappa\psi(L-\tau) + \alpha L + \kappa_R\psi(R_{\text{floor}} - \hat R_H)$.
   - **N (Wall-collapse obstruction):** Prove that whenever $\hat R_H$ has strictly positive
     directional derivative outward across the boundary of a smooth feasible set $\{L \le \tau\}$
     ($\langle\nabla\hat R_H, \nabla L\rangle > 0$), no interior point can be a local maximizer
     of $\hat R_H$ on $\{L \le \tau\}$, so any monotonic feasible-ascent sampler concentrates on
     the wall $\{L = \tau\}$—formalizing `R15.4` Phase 1's `FeasibleReturn` collapse (`TV 0.0437`,
     `moves = 400` dropping TV to `0.0189`).
4. **S10 (`` `BookProof/MCMC/SeedInducedImportance.lean` ``) — Seed-induced knee ensembles & self-normalized importance:**
   - **U:** Bridge [ChapterDeepLearningSampling.lean](BookProof/Attention/ChapterDeepLearningSampling.lean)
     and [ChapterDeepLearningEnsemble.lean](BookProof/Attention/ChapterDeepLearningEnsemble.lean)
     (`inducedPrior`, `posterior_expectation_eq_seed_ratio`) to [SatisficingTarget.lean](BookProof/MCMC/SatisficingTarget.lean)
     (`satDensity`): given $M$ independent prior/knee draws with weights
     $w_m \propto e^{-\Phi(\theta_m)}$, prove exact finite-sample expectation ratio identity,
     Jensen/variance bounds in Kish's effective sample size
     $\mathrm{ESS} = (\sum_m w_m)^2 / \sum_m w_m^2 \in [1, M]$, and exact collapse to unweighted
     knee averaging when $\Phi(\theta_m) = 0$ inside a Huberized $\alpha = 0$ plateau (**B:**
     finite-seed conditioning on the reachable knee map, not global equilibrium over $\mathbb{R}^d$).
5. **S11 ([PolicyDistillationReturn.lean](BookProof/MCMC/PolicyDistillationReturn.lean) §5b / `` `BookProof/MCMC/PolicyShiftBound.lean` ``) — Sharp one-sided off-policy return & support-mismatch bound:**
   - **U:** Upgrade `PolicyDistillationReturn.distilled_return_bound_offpolicy` (currently using
     two-sided `(KL(π₁‖π₂) + KL(π₂‖π₁))/4`) to S4's sharp one-sided `klFin π₁ π₂ / 2` via
     `tvFin_le_sqrt_half_kl`, and add the explicit empirical-vs-true visitation mismatch decomposition
     bounding $|V^{\pi_{\text{stu}}} - V^{\pi_{\text{ens}}}|$ by empirical visited KL plus
     visitation distribution TV $\mathrm{TV}(d_{\text{visit}}, \hat d_{\text{emp}})$ (**B:**
     finite-horizon undiscounted MDP with bounded rewards $[0, R]$).

### Cross-repository R15 coordination table (2026-12-04)

| Rust R15 packet (`../unfer/pcnl/`) | Landed Lean (`S0–S6` & transformer) | Proposed Lean (`S7–S11`) | Primary Rust verification surface |
|---|---|---|---|
| **R15.0** Parity & manifest | `S0–S6` (incl. `pcnSweep`, `pcnSamplerOp`), `ChapterDeepLearningEnsemble` | `S10` bridge | `tests/r15_parity.rs` (proposed), `src/manifest.rs` |
| **R15.1** Vector distillation gap | `S2` (`swa_variance_bound_of_reversible`), `S3` (`gaussKLDiag`, `pacBayes_sqrt_bound`), `S4` | `S8` (`DistillationGeneralization`) | `src/distill.rs`, `examples/r15_distill_gap.rs` (proposed) |
| **R15.2** Categorical KL & cosine vs std | `S4` (`jsd_identity`, `tvFin_le_sqrt_half_kl`), [GlobalLipschitz.lean](BayesianTransformer/Transformer/GlobalLipschitz.lean) | `S8` | `src/model.rs`, `src/text_head.rs`, `examples/r15_categorical_kl.rs` (proposed) |
| **R15.3** Curved shells & subspace hit-run | `S0`, `S1` (`gaussianTiltPiPCNOp_norm_le`, `mixtureStepKernel_l2_contraction`) | `S7`, `S10` | `src/vector_model.rs`, `src/subspace.rs`, `examples/r15_shell_geometry.rs` (proposed) |
| **R15.4** Transformer RL (Ph. 1 live, Ph. 2 prop.) | `S0`, `S5` (`distilled_return_bound_one_sided`, `distilled_return_bound_offpolicy`) | `S9`, `S11` | `examples/r15_policy_scaling.rs` (live), `examples/r15_transformer_rl.rs` (proposed) |
| **R15.5** Binding shift continual stream | `S1`, `S3` (`gaussKLDiag`), `S6` (`pcnSweep_tv_contraction`) | `S7` | `src/continual.rs`, `src/vector_model.rs`, `examples/r15_shift_stream.rs` (proposed) |
| **R15.6** CI gates, doc sync & RLCD removal | `lake build`, `scripts/axiom-audit` | `S7–S11` audit | `check-pcnl-r14-gates`, `check-pcnl-r15-gates`, RLCD removal |

---

## Active work order: data/RL satisficing pCNL, intra-basin SWA, and inter-basin distillation · 2026-11-27

> **Completed S0–S6 baseline (2026-12-02); superseded as the active work order by the 2026-12-04 R15 / S7–S11 section above.** (Historical note: RLCD/Edge0 referenced below was subsequently scheduled for full removal in `R15.6` on 2026-12-04.)

This section supersedes the `2026-11-20` work order, the R12 signed-rotation priority, and
the `2026-11-15` R9/Edge0-RLCD requirement as the active reading guide. Earlier dated sections
remain preserved below as historical detail, and the mathematical machinery of Q0–Q6 and T0–T5
remains reusable inside the active **S0–S6** proof packets below.

This revision inspects Lean source (`timepiece` `58642e7`), Rust source and recorded logs
(`../unfer` `a53714f`), and documentation (`../test` `454bb7a`); it runs no new Lean build or
numerical experiment and claims no newly proved theorem.
[R14 research plan](../unfer/pcnl/RESEARCH_PLAN.md) ·
[R14 development plan](../unfer/pcnl/DEVELOPMENT_PLAN.md) ·
[Results ledger](../unfer/docs/PCNL_STATUS.md) ·
[nGPT documentation](../test/unfer/ngpt.md)

Use **U** (unconditional within its stated model), **C** (conditional / proposed target),
**N** (negative result or obstruction), and **B** (scope boundary).

### Track disposition and retirement of RLCD

- **Retired (2026-11-25) — R9 / Edge0-RLCD:**
  [EDGE0_RLCD_PLAN.md](../unfer/pcnl/EDGE0_RLCD_PLAN.md) and `../unfer/pcnl/src/edge0_*.rs`
  are frozen and no longer pursued. By explicit project direction, no likelihood or penalty
  uses Edge0 latent-MoE or four-path REINFORCE Brier U-statistics; empirically, RLCD trailed
  the supervised CE+Brier comparator (`+0.00223 ± 0.00184` Brier excess across 5 seeds;
  `+0.00096 ± 0.00020` in the six-arm state-gate follow-up). Do not schedule Lean proofs for
  Edge0 four-path RLCD identities.
- **Deprioritized / historical — R12 signed rotation head:**
  `../unfer/pcnl/src/rotation_head.rs` (Born $\cos^2(t)$ likelihood) remains recorded
  evidence only. On 20 Newsgroups, its 32k preconditioned pilot accepted 57,523 of 64,000
  proposals yet left predictive $\hat{R} = 1.152$ and parameter $\hat{R} = 2.125$; the
  4-chain raw probe had pooled TV `0.0336` masking row-level TV `0.3476`; parallel
  tempering reversed across seeds. It is no longer the primary Lean proof target.
- **Active likelihood contract:** Target potentials derive exclusively from **(a)** a
  supervised data loss $L_{\text{data}}(\theta) \ge 0$ (regression MSE / Gaussian NLL or
  classification cross-entropy), or **(b)** a differentiable reinforcement-learning training
  penalty $L_{\text{RL}}(\theta) \ge 0$ (behavior-regularized offline RL loss, Bellman/TD
  residual, or differentiable policy-gradient surrogate on `../unfer/pcnl/src/mdp.rs` and
  `../unfer/pcnl/src/policy_model.rs`).

### Present formalization and empirical status (2026-11-27)

| Source | Verified current state (`58642e7` / `a53714f` / `454bb7a`) | Scope / implication for active plan |
|---|---|---|
| **Lean `BookProof/MCMC/`** (27 modules, `sorry`-free) | **U:** Scalar Gaussian pCN operator, complete Hermite eigenbasis ($\rho^n$), sharp gap $1-|\rho|$, compactness, spectrum $\{0\}\cup\{\rho^n\}$, resolvent series, and bounded-deviation TV convergence (`gaussianPCN_spectral_theorem`, `isCompactOperator_gaussianPCNOp`, `spectrum_gaussianPCNOp_eq_insert_zero`, `gaussianPCN_tv_geometric_convergence_of_bounded`) in [KernelContract.lean](BookProof/MCMC/KernelContract.lean), [LpKernelOperator.lean](BookProof/MCMC/LpKernelOperator.lean), [GaussianPCNGap.lean](BookProof/MCMC/GaussianPCNGap.lean). | Reusable reference kernel and $L^2(\pi)$ contraction machinery for product and Doeblin extensions (`S1`, `S6`). |
| **Lean SG-pCNL & Floor** | **U:** Exact unadjusted AR mean bias `b(1+ρ)/2` vs posterior `b` and unstable quadratic canary in [GaussianARBenchmark.lean](BookProof/MCMC/GaussianARBenchmark.lean), [GaussianARIterated.lean](BookProof/MCMC/GaussianARIterated.lean); box/floor MH-pCN stationarity, normalized probability target, `pcnPriorMass_gaussLike_eq`, conditional rate `pcnAbsorbingStep_rate_prob`, and **N** obstruction `pcnBallConst_no_uniform_floor` in [PCNGaussianFloor.lean](BookProof/MCMC/PCNGaussianFloor.lean); finite-state Doeblin contraction in [PositivityCone.lean](BookProof/MCMC/PositivityCone.lean). | Rules out naive global box minorization and confirms unadjusted bias must be priced (`S6`) and intra-basin AR variance controlled (`S2`). |
| **Lean Core & Geometry** | **U:** Polynomial ladder/core bounds, conjugate Rayleigh equivalence, and geometric-ergodicity receivers in [FockLangevinOperator.lean](BookProof/MCMC/FockLangevinOperator.lean), [GroundStateConjugation.lean](BookProof/MCMC/GroundStateConjugation.lean), [GeometricErgodicity.lean](BookProof/MCMC/GeometricErgodicity.lean), [ConvergenceTheorem.lean](BookProof/MCMC/ConvergenceTheorem.lean); architecture estimates `scaleInvariant_gradient_orthogonal`, `sphereProj_deriv_opNorm_le` in [ScaleInvariance.lean](BayesianTransformer/Analysis/ScaleInvariance.lean), [SphereProj.lean](BayesianTransformer/Analysis/SphereProj.lean), [NGPTArchitecture.lean](BayesianTransformer/Transformer/NGPTArchitecture.lean). | **B:** None establish a nonlinear transformer posterior gap. Provides architectural regularity and convergence receivers once a concrete gap is supplied. |
| **Rust `../unfer/pcnl` R13 gates** | **U (measured):** Exact mixing passes on 1-D unequal mixture (`known_target.rs`: $\hat{R}\le 1.0055$, bulk ESS $\ge 1148$, left mass `0.7338` vs `0.7386`) and 34-dim `ReadoutTarget` (HMC $\hat{R}=1.00935$, bulk ESS `3000.0`, tail `906.4`; exact-dense CN $\hat{R}=1.00616\to 1.00274$, ESS `620.9 → 3920.6`). CI-gated by `logs/pcnl_r13_gates/` and `scripts/check-pcnl-gates`. | Validates the MH/CN/HMC mechanics on low-dim and conditional posteriors; exposes the full-network sharp-Gibbs wall below. |
| **Rust R13 `0.158` coverage & 57k wall** | **N (measured, 2026-11-23..25):** Full 57,378-dim sharp Gibbs stalls across HMC, pilot/hessdiag/lowrank-32, PT (`0–1/240` swaps at $\Delta U \approx 6\times 10^3\text{–}10^4$), and hit-and-run ($\hat{R}\in[2.01,3.03]$, ESS `4.5–5.3`). Readout 90% test coverage is `0.158` (`38/240`) despite `480/480` train coverage because full-convergence Adam memorized train (`0.000286` vs test `0.099276`, $\sigma=0.05$). | Directly motivates R14 (2026-11-25): abandon $T\to 0$ memorization and $O(10^4)$ sharp Gibbs for a bounded-energy satisficing plateau / knee floor. |
| **Rust multimodality & R14 pivot** | **U (measured):** After fixing inert $W_q/W_k$ via `init_flat_prior` (`--start-scale prior`), `vector_basins.rs` finds distinct basins of comparable test RMSE (`0.070–0.087`) at relative distance `1.92–2.21`; `vector_stream.rs` retains prior blocks (`0.002–0.003` vs reset `0.18–0.28`). Active R14 specifies $\Phi_{\tau,\kappa,\alpha}$ (`P0–P7`). | Empirical basis for multi-basin resampling (`Stage 4`) and satisficing diffusion (`Stage 2`). |
| **Docs `../test/unfer/ngpt.md`** | **2026-11-22..24:** Exact basin-mass odds $\pi_T(B_1)/\pi_T(B_2)$, optimizer-endpoint vs Gibbs distinction, anisotropic quadratic SGD counterexample (`1:9` noise ratio matches no scalar Gibbs law), Maurer PAC-Bayes Gaussian-mixture bound, SWA, ReLU permutation barrier, and squared-error distillation ambiguity identity. | Supplies the analytical statements targeted by `S2`, `S3`, and `S4`. |

### The five-stage pipeline and its mathematical boundaries

The active learning and inference architecture combines R14's satisficing basin target with
intra-basin SWA and inter-basin posterior distillation to capture multi-basin Bayesian
uncertainty at $1\times$ single-model serving cost:

| Stage | Operation | Loss-landscape / Bayesian role | Mathematical status & boundary (`U`/`C`/`N`/`B`) |
|---|---|---|---|
| **1. Architecture** | Deep & narrow normalized transformer (`vector_model.rs`, `model.rs`, `policy_model.rs`) with `init_flat_prior` | Keeps $W_q/W_k$ active (`--start-scale prior`) and fixes prior parameterization $P_0 = N(m,C)$ | **C/B:** Prior skew toward wide hierarchical macro-basins is an empirical hypothesis, not an axiom; flatness alone does not prove generalization without specifying $P_0$ (Dinh et al.). |
| **2. Knee / Satisficing Floor ($T > 0$)** | Halt warm entry at first entry into $\{L \le \tau\}$ (or slowdown knee); sample/diffuse under $\Phi_{\tau,\kappa,\alpha}$ | Avoids $T\to 0$ memorization (`0.158` coverage failure); keeps energy $O(1)\text{–}O(10)$ so $P_0$ weights wide plateau volume | **U (`S0`):** $\Phi_{\tau,\kappa,\alpha}\ge 0$ defines a proper target $0 < Z \le 1$. **N/B:** Constant-LR SGD is *not* isotropic scalar-temperature Langevin (`1:9` anisotropic noise obstruction); plain SGD knee stops sample an optimizer-endpoint distribution, whereas explicit-noise pCNL/SGLD targets $\pi_{\tau,\kappa,\alpha}$. |
| **3. Intra-Basin Compression (SWA)** | Average checkpoints $\theta_{\text{SWA}} = K^{-1}\sum_{k=1}^K \theta_k$ along a single connected flat floor at constant $\eta$ ($T>0$) | Cancels thermal edge-bouncing and centers weights in the wide floor at $1\times$ inference cost | **U (`S2`):** Valid on convex floors and quadratic basins (variance $\le \frac{2-\gamma}{K\gamma}\operatorname{Tr}\Sigma$). **B/N:** Nonlinear transformer curvature can separate $f_{\theta_{\text{SWA}}}(x)$ from $K^{-1}\sum f_{\theta_k}(x)$; report straight-line barriers and compare weight mean vs output mean. Unaligned inter-basin averages fail across barriers (Git Re-Basin is a gated comparator only). |
| **4. Inter-Basin Resampling** | Restart $M$ independent `init_flat_prior` runs to the knee / floor + within-basin pCNL (optionally SWA-centered) | Captures distinct functional abstraction modes $\{\theta_1,\dots,\theta_M\}$ across separated basins (`vector_basins.rs`) | **B:** Independent local chains in 57k dims do *not* certify global multi-basin equilibrium weights $\pi(B_m)\propto\int_{B_m} e^{-\Phi}dP_0$; exact equilibrium mass recovery is certified separately on low-dim plateau-vs-spike targets with prior-refresh MH-pCNL ($r>0$). |
| **5. Inter-Basin Distillation** | Form $p_{\text{ens}}(y\mid x) = M^{-1}\sum_{m=1}^M p(y\mid x,\theta_m)$ (or mean+spread for vectors) and train $\theta_{\text{student}}$ via KL minimization | Transfers "dark knowledge" (multi-basin epistemic uncertainty) and blocks sharp $0/1$ memorization at $1\times$ serving latency | **U (`S4`, `S5`):** KL minimum occurs uniquely at $p_{\text{ens}}$; entropy gap equals mean KL to $p_{\text{ens}}$; finite-horizon RL return error bounds via Pinsker. **B:** Transfers only on the transfer input support (OOD can diverge); mean-only vector distillation collapses spread (`+v`/`-v` $\to 0$) unless a spread head is also fit; continual updates must retain evidence prefixes and original ensemble/chain state. |

For Stage 2, given a declared nonnegative supervised data loss or differentiable RL penalty
$L(\theta) \ge 0$, proper prior $P_0 = N(m, C)$, ceiling $\tau > 0$, confinement $\kappa > 0$,
smoothing $\delta > 0$, and gentle tilt $0 \le \alpha \ll \kappa$, the satisficing potential and
target are:

$$\Phi_{\tau,\kappa,\alpha}(\theta) = \kappa\,\psi_\delta\big(L(\theta) - \tau\big) + \alpha\,L(\theta),\qquad
\pi_{\tau,\kappa,\alpha}(d\theta) = Z^{-1}\exp\!\big[-\Phi_{\tau,\kappa,\alpha}(\theta)\big]\,P_0(d\theta),$$

with $\psi_\delta$ either softplus $\delta\log(1+e^{u/\delta})$ or $C^1$ Huberized
$\frac{1}{2}\max(0,u)^2$.

### Lean 4 formalization packets S0–S6 (active proof order)

Execute **S0 → S1 → S2 → S3 → S4 → S5 → S6** under `BookProof/MCMC/`. Every module must build
`sorry`-free under `lake build` and pass `scripts/axiom-audit` (`propext`, `Classical.choice`,
`Quot.sound` only). Keep Q6 (SIRK / Fock spectral certificates) optional and off the critical path.

**Status (2026-12-01):** all seven packets are built and axiom-clean (`#print axioms` on every
listed declaration gives exactly the allowed three). The per-packet `Built` notes below name the
declarations and keep each packet's `B` boundaries explicit; the remaining work in this section is
the modelling on the `B` lines, not a missing theorem.

1. **S0 (`BookProof/MCMC/SatisficingTarget.lean`) — Satisficing potential & plateau-vs-spike odds:**
   - Define softplus and $C^1$ Huberized $\psi_\delta$, $\Phi_{\tau,\kappa,\alpha}$, and
     $\pi_{\tau,\kappa,\alpha}$ for nonnegative measurable $L$ (data loss or RL penalty).
   - Prove $\Phi_{\tau,\kappa,\alpha} \ge 0$, $e^{-\Phi} \le 1$, proper-target normalization
     $0 < Z \le 1$ when $\{L < \infty\}$ has positive $P_0$-measure, and explicit lower bound
     $Z \ge P_0(A)\exp(-\sup_A \Phi)$.
   - Prove the plateau-vs-spike odds bound
     $\pi_T(B_{\text{plat}})/\pi_T(B_{\text{spike}}) \ge (P_0(B_{\text{plat}})/P_0(B_{\text{spike}}))\exp(-(\phi_1-\phi_2)/T)$
     and the exact Huberized $\alpha=0$ specialization where odds inside $\{L \le \tau\}$ equal
     the pure prior-volume ratio $P_0(B_{\text{plat}})/P_0(B_{\text{spike}})$.
   - Prove the chain-rule gradient $\nabla\Phi_{\tau,\kappa,\alpha} = (\kappa\psi_\delta'(L-\tau)+\alpha)\nabla L$,
     vanishing identically on $\{L < \tau\}$ for Huberized $\alpha=0$.
2. **S1 (`BookProof/MCMC/PriorRefreshDoeblin.lean`, `BookProof/MCMC/GaussianProductGap.lean`) — Prior-refresh Doeblin & product gap (executes Q1 + Q2/T2/T3):**
   - Prove independence-MH minorization $K_{\text{ind}}(x,\cdot) \ge (Z/M)\pi(\cdot)$ on
     $\{L > 0\}$ (including the rejection atom), TV and centred $L^2(\pi)$ contraction $1-Z/M$,
     and mixture contraction $c_\omega = \omega Z/M$ for $K_\omega = (1-\omega)K_{\text{local}} + \omega K_{\text{ind}}$.
     Note explicitly how S0's $O(1)$ plateau avoids sharp Gibbs's $e^{-O(10^4)}$ collapse on
     low-dimensional and product benchmarks.
     **Executed (2026-11-30):** the centred $L^2(\pi)$ contraction is
     `BookProof.MCMC.doeblin_l2_contraction`
     ([KernelContract.lean](BookProof/MCMC/KernelContract.lean)),
     for any Markov kernel that dominates $c\cdot\pi$, with the a.e. form
     `doeblin_l2_contraction_ae` beside it.  The independence step reaches the hypothesis only
     a.e. — `priorTarget_ae_pos` and `indStep_minorant_ae` supply exactly that — and the step is a
     Markov `Kernel` (`indStepKernel`, fibers `indStep`) that is **stationary**:
     `indStepKernel_invariant`, by detailed balance
     $L x\,\min(1, L y/L x) = \min(L x, L y)$ and a telescoping of the accepted and rejection
     flows (`lintegral_indStep`).  The contraction is therefore instantiated for the sampler:
     `indStepKernel_l2_contraction` gives $\|Pf\|_2 \le (1 - Z/M)\|f\|_2$ for centred bounded
     observables, with $Z/M < 1$ (i.e. $Z < M$, the likelihood not a.e. at its ceiling) as the
     only non-degeneracy; that $c$ is small is a property of S0's plateau, not a proof gap.
     The mixture $K_\omega = (1-\omega)K_{\text{local}} + \omega K_{\text{ind}}$ is packaged as a
     `Kernel` too (`mixtureStepKernel`, built as the sum of two `withDensity` kernels so the
     measurability field is automatic): `mixtureStepKernel_invariant` gives stationarity from
     stationarity of the two factors, `mixtureStepKernel_isMarkov` needs $\omega \le 1$, and
     `mixtureStepKernel_minorant_ae` carries $\omega Z/M$ as the a.e. minorant.  The contraction
     is therefore instantiated at the mixture as well: `mixtureStepKernel_l2_contraction` gives
     $\|Pf\|_2 \le (1 - \omega Z/M)\|f\|_2$ for centred bounded observables.  §7 makes the rate
     numeric: the uniform prior on `Bool` with likelihood `1, 2` has $Z = 3/2$
     (`priorZ_stickyPrior`), and the sticky sampler — local kernel `Kernel.id`, so with weight
     $1-\omega$ the chain stays put (`stickyMixture_apply`) — at $\omega = 1/2$ has coefficient
     $\omega Z/M = 3/8$ and rate $5/8$ per step (`stickyMixture_contraction`:
     $\int\|Pf\|^2 \le (5/8)^2 \int\|f\|^2$).
   - Lift [GaussianPCNGap.lean](BookProof/MCMC/GaussianPCNGap.lean) to product targets
     $\pi_r \otimes \mu_n$ ($\Phi(z,w)=\Phi_r(z)$) with complement-dimension-independent absolute
     gap $\min(\gamma_r, 1-|\rho|)$, and complete T3's bounded-oscillation lazy MH-pCN bound
     $\frac{1}{2}e^{-B}(1-\rho)$.  **Started (2026-11-30):**
     [GaussianProductGap.lean](BookProof/MCMC/GaussianProductGap.lean) has the mode arithmetic
     (`prod_eigen_le`, `product_gap_eq_one_sub_min`) and, for the complement itself, the
     $n$-coordinate modes $\alpha : \mathrm{Fin}\,n \to \mathbb{N}$ with eigenvalue
     $\prod_j |\rho|^{\alpha_j} = |\rho|^{\sum_j \alpha_j}$: `complement_mode_le_one`,
     `complement_mode_le_abs_rho` (any $\alpha \ne 0$ contracts by at most $|\rho|$) and
     `product_eigenvalue_bound_fin`, which states the gap for every $n$ with no $n$ in the bound.
     T3's lazy bound is `lazy_absolute_gap_*`.  The mode bound is lifted to an operator norm in
     §1b: `tsum_norm_repr_sq` is Parseval in the coordinates of a Hilbert basis,
     `norm_apply_le_of_repr_diagonal` bounds a map that is diagonal on a Hilbert basis by its
     eigenvalues, and `productBasis_norm_le` gives the product instance — on a basis indexed by
     the product modes $\iota \times (\mathrm{Fin}\,n \to \mathbb{N})$ and diagonal with the
     product eigenvalues $a_i \prod_j |\rho|^{\alpha_j}$, $T$ contracts the orthogonal complement
     of the constant mode by $1 - \min(\gamma, 1-|\rho|)$, for every $n$.  **B:** the basis
     vectors are an input to that bound; the bound uses only the eigenvalue structure, so it does
     not depend on the choice.  **Built (2026-11-30):**
     [GaussianProductBasis.lean](BookProof/MCMC/GaussianProductBasis.lean) supplies the basis.
     `norm_prodMk` ($\|a \otimes c\| = \|a\|\,\|c\|$, from the Fubini identity `inner_prodMk`),
     `continuous_prodMk_left`/`_right`, `orthonormal_prodMk_family`, and `prodBasis_dense_span`,
     whose span is dense because generators with factors in the two dense spans are dense and
     `denseRange_prodTensor` closes the argument; `prodBasis` is the resulting
     `HilbertBasis (ι × κ)` of $L^2(\mu \otimes \nu)$, with `coeFn_prodBasis` (each basis vector
     is a.e. the pointwise product) and `gaussianProdHermiteBasis`, the two-variable product
     Hermite basis of $L^2(\gamma \otimes \gamma)$ with orthonormality
     (`inner_gaussianProdHermiteBasis`).  **B:** $\mu_n$ has $n$ coordinates, so the
     $n$-coordinate complement still needs this construction iterated along `Measure.prod` (or
     the `piMeasure` tensor-power basis transported through `tensorPowUnitary`); the
     orthonormality and density argument above is reused unchanged.  **Built (2026-11-30):**
     [ProductPCNKernel.lean](BookProof/MCMC/ProductPCNKernel.lean) is the product kernel on
     the product target: `prodKernel κ η` (the first kernel reads only the first coordinate)
     and `kernelIntegral_prodKernel`, its coordinatewise action (Fubini);
     `markovOpLp_prodKernel_prodMk` lifts it to `L^{2}`, `markovOpLp_prodBasis_diagonal` shows
     the product operator scales the product basis vector $p$ by $\lambda_{p_1}\gamma_{p_2}$
     (**diagonal on the product modes**), and `repr_of_diagonal` with
     `markovOpLp_prodBasis_repr_diagonal` gives the coordinate form
     $\llbracket b\rrbracket(Tx)_p = (\lambda_{p_1}\gamma_{p_2})\llbracket b\rrbracket(x)_p$,
     i.e. exactly the `hdiag` input of `productBasis_norm_le`.  The two-coordinate Gaussian
     instance is `gaussianProdPCNOp` with `gaussianProdPCNOp_hermiteBasis` (eigenvalue
     $\rho^m\rho^n$ on the product Hermite modes).  **B:** the invariance of the product kernel
     for the product measure and its absolute continuity are parameters `hπ`, `hac`; deriving
     them needs “two σ-finite measures agreeing on measurable rectangles are equal”, which
     Mathlib lacks.  The $n$-coordinate complement iteration was the remaining item;
     **Built (2026-12-01)** just below.
     **Instantiated (2026-11-30):** §1c reads the abstract bound at the concrete two-coordinate
     target.  `reindexBasis` carries `gaussianProdHermiteBasis` from
     $\mathbb{N}\times\mathbb{N}$ to the $\mathrm{Fin}\,1\to\mathbb{N}$ complement index (Mathlib
     has no reindexing for `HilbertBasis`, so it is rebuilt from orthonormality and density), and
     `gaussianProdPCNOp_norm_le` applies `productBasis_norm_le` to `gaussianProdPCNOp`:
     $\|Tx\| \le \rho\|x\|$ on the orthogonal complement of the constant mode.  The rate is the
     one-coordinate pCN rate and nothing else — `gaussianProdPCNOp_hermiteBasis` gives the mode
     $(0,1)$ the eigenvalue $\rho$ — so adding the second target coordinate costs no contraction.
     **Built (2026-12-01):** the $n$-coordinate complement iteration is `piBasis` in
     [GaussianProductBasis.lean](BookProof/MCMC/GaussianProductBasis.lean).  From a basis of
     $L^2(\mu)$ indexed by $\mathbb{N}$ it builds `HilbertBasis (Fin n → ℕ) ℂ (Lp ℂ 2 (piPow μ n))`
     for every $n$, where `piPow μ n = Measure.pi (fun _ : Fin n => μ)`; the step applies
     `prodBasis` to the first-coordinate factor and the $n$-coordinate basis, then carries the
     result along the unitary `piSplitEquiv : L²(μ ⊗ μ^{⊗n}) ≃ₗᵢ L²(μ^{⊗(n+1)})` that splits off
     coordinate $0$ (`measurePreserving_piFinSuccAbove`) and reindexes `ℕ × (Fin n → ℕ)` to
     `Fin (n+1) → ℕ`.  The empty product is `piBasisZero`: `L²(V⁰)` is spanned by the constant
     `1` (`onePow`, `norm_onePow`, `coeFn_onePow`), because `V⁰` is a singleton
     (`eq_smul_onePow`).  `piBasis_succ_coeFn` records the a.e. product formula for a basis
     vector, and `gaussianPiHermiteBasis` is the resulting $n$-coordinate Hermite basis of
     $L^2(\gamma^{\otimes n})$.  Two generic tools were added on the way: `mapBasis` (transport
     a Hilbert basis along a linear isometry equivalence) and `lpCompEquiv` (composition with a
     measure-preserving equivalence is an $L^2$ linear isometry equivalence); `reindexBasis`
     moved here from `GaussianProductGap`, which imports this module.
     **Built (2026-12-01):** the $n$-coordinate product pCN kernel is `piKernel` in
     [ProductPCNKernel.lean](BookProof/MCMC/ProductPCNKernel.lean).  It is the coordinatewise
     product of $n$ copies of $\kappa$: `piKernel κ 0` is `Kernel.id`, and `piKernel κ (n+1)`
     splits coordinate $0$ off with `piSplitMeas` (the `piFinSuccAbove` equivalence), applies the
     two-coordinate `prodKernel` to the pair, and pushes the product state back onto
     $\mathrm{Fin}\,(n+1) \to V$ (`piKernel_succ_apply`); it is Markov whenever $\kappa$ is
     (`isMarkovKernel_piKernel`).  `kernelIntegral_piKernel_succ` is the Fubini recursion: the
     integral against an $(n+1)$-coordinate state is the integral against the *product* state of
     the split coordinates.  The resulting operator is **diagonal on the $n$-coordinate basis**:
     `markovOpLp_piKernel_piBasis_diagonal` proves
     $\llbracket b\rrbracket(Tx)_m = \prod_{j} \lambda_{m_j} \llbracket b\rrbracket(x)_m$ for
     every $n$ and every mode $m : \mathrm{Fin}\,n \to \mathbb{N}$, by induction on $n$: the
     step expands the basis vector with `piBasis_succ_coeFn`, integrates with
     `kernelIntegral_piKernel_succ`, factorizes by `kernelIntegral_prodKernel`, and identifies
     the two factors with the one-coordinate operator and the induction hypothesis.  The empty
     product is the base case `markovOpLp_id_of_subsingleton` (on a subsingleton state space the
     identity kernel acts as the identity on $L^2$).  `gaussianPiPCNOp` is the Gaussian instance,
     with `gaussianPiPCNOp_hermiteBasis` giving the eigenvalue $\prod_j \rho^{m_j}$ on
     `gaussianPiHermiteBasis`.  **Instantiated (2026-12-01):** `gaussianPiPCNOp_norm_le` in
     [GaussianProductGap.lean](BookProof/MCMC/GaussianProductGap.lean) applies
     `productBasis_norm_le` to that operator at the $n$-coordinate basis (with a trivial
     one-element $z$-block, so $\gamma = 1$), giving $\|Tx\| \le \rho\|x\|$ on the orthogonal
     complement of the constant mode — **uniformly in $n$**, since the bound
     $1 - \min(1, 1-|\rho|) = \rho$ has no $n$ in it.
     **Discharged (2026-12-01):** `hπ`/`hac` are no longer inputs.
     [ProductPCNKernel.lean](BookProof/MCMC/ProductPCNKernel.lean) derives them from the factor
     statements: `prodKernel_invariant` evaluates the bound measure on a rectangle, where Fubini
     gives $(\pi\,\texttt{bind}\,\kappa)(s)\,(\mu\,\texttt{bind}\,\eta)(t)$, and rectangle
     uniqueness for σ-finite measures (`Measure.prod_eq`) identifies it with $\pi \otimes \mu$;
     `prodKernel_absolutelyContinuous` is `AbsolutelyContinuous.prod` of the two factor
     statements.  `piKernel_invariant` and `piKernel_absolutelyContinuous` carry both to every
     $n$ by induction along the measure-preserving splitting `piSplitMeas` (the empty product is
     the identity kernel on a probability space), so `gaussianPiPCNOp` and `gaussianProdPCNOp`
     now take only $\rho, s$ and the two side conditions.
     **Built (2026-12-01, same day):** the full product target is `prodPiPCNOp_norm_le` in
     [GaussianProductGap.lean](BookProof/MCMC/GaussianProductGap.lean).
     `prodPiPCNOp` is the Markov operator of `prodKernel κz (piKernel κ n)` on
     $\nu \otimes \mu^{\otimes n}$, and the bound reads `productBasis_norm_le` at the product
     basis `prodBasis bz (piBasis μ bv n)`, whose index $\iota \times (\mathrm{Fin}\,n \to
     \mathbb{N})$ has the *tilt mode set* $\iota$ as its first factor: the contraction is
     $1 - \min(\gamma, 1-|\rho|)$, with neither $n$ nor $\iota$ in it.  The Gaussian instance is
     `gaussianTiltPiPCNOp` (coordinate $0$ at rate $\rho_z$, the remaining $n$ at $\rho$) with
     `gaussianTiltPiPCNOp_norm_le` giving $\|Tx\| \le \max(\rho_z, \rho)\,\|x\|$ on the
     orthogonal complement of the constant product mode.
3. **S2 (`BookProof/MCMC/IntraBasinSWA.lean`) — Intra-basin SWA centering & obstructions:**
   - **U (convex floor):** On any convex basin floor $U$ where $L$ is convex,
     $\theta_{\text{SWA}} = K^{-1}\sum_{k=1}^K \theta_k \in U$ satisfies
     $L(\theta_{\text{SWA}}) \le K^{-1}\sum L(\theta_k)$ and
     $\Phi_{\tau,\kappa,\alpha}(\theta_{\text{SWA}}) \le K^{-1}\sum \Phi_{\tau,\kappa,\alpha}(\theta_k)$.
   - **U (quadratic basin variance reduction):** Extending [GaussianARBenchmark.lean](BookProof/MCMC/GaussianARBenchmark.lean),
     for a stationary reversible chain with absolute gap $\gamma > 0$ exploring a quadratic basin
     at $T > 0$, prove $\mathbb{E}\|\theta_{\text{SWA}} - \theta^*\|^2 \le \frac{2-\gamma}{K\gamma}\operatorname{Tr}(\Sigma)$.
   - **N (anisotropic SGD obstruction):** Formalize the 2-D isotropic-Hessian / 1:9-noise
     quadratic counterexample showing constant-LR SGD stationary covariance $\frac{\eta}{2-\eta}V_B$
     matches no scalar-temperature Gibbs law.
   - **N (inter-basin barrier obstruction):** Formalize the 2-unit ReLU swap
     $f(x)=\operatorname{ReLU}(x)-\operatorname{ReLU}(-x)=x$ whose unaligned midpoint
     $\frac{1}{2}(\theta_A+\theta_B)$ collapses to $0$.
     **Built (2026-12-01):** all four statements are in
     [IntraBasinSWA.lean](BookProof/MCMC/IntraBasinSWA.lean): §1 `convex_swa_le` and
     `satPot_swa_le`, §2 `swa_quadratic_variance_bound`, §3 `no_scalar_temperature`, §4
     `relu_swap_midpoint_collapse` with its error `relu_swap_midpoint_error`.  **Extended
     (2026-12-01):** §2b derives the geometric autocovariance model instead of assuming it.
     `norm_iterate_le`/`abs_inner_iterate_le` decay a lag autocovariance under a contraction of
     ratio $r$; `sum_range_dist_pow` proves the counting identity
     $\sum_{i,j<K} r^{|i-j|} = 2\,\texttt{geomCoeff}\,K\,r - K$ (via `geomCoeff_succ` and
     `sum_range_pow_sub`); and `swa_norm_sq_le` bounds $\|\theta_{\text{SWA}}\|^2$ by
     `swaMeanSq` from $|\langle p_i, p_j\rangle| \le \sigma r^{|i-j|}$, so
     `swa_variance_bound_of_gap` reaches $\frac{2-\gamma}{K\gamma}\sigma$ from the chain's gap
     alone.  **Discharged (2026-12-01):** the pairwise bound is no longer a model hypothesis.  §2c
     takes the chain's operator as a self-adjoint contraction `T` of ratio $1-\gamma$ — exactly
     the stationary reversible reading — and proves the bound from it: `inner_iterate_pair`
     shows $\langle T^{[i]} f, T^{[j]} f\rangle = \langle f, T^{[i+j]} f\rangle$,
     `abs_inner_iterate_pair_le` gives $|\langle T^{[i]} f, T^{[j]} f\rangle| \le r^{|i-j|}\|f\|^2$
     (using $r^{i+j} \le r^{|i-j|}$ for $r \le 1$), and
     **`swa_variance_bound_of_reversible`** states
     $\mathbb{E}\|\theta_{\text{SWA}} - \theta^*\|^2 \le \frac{2-\gamma}{K\gamma}\|f\|^2$ with no
     autocovariance hypothesis left.
4. **S3 (`BookProof/MCMC/PacBayesBasin.lean`) — PAC-Bayes & Gaussian-mixture KL bounds:**
   - Prove the Gibbs variational identity
     $\mathrm{KL}(Q\|\pi_T) = \mathrm{KL}(Q\|P_0) + \mathbb{E}_Q[U]/T + \log Z_T$.
   - Prove exact basin conditioning cost $\mathrm{KL}(P_0|_A \| P_0) = -\log P_0(A)$.
   - Prove mixture KL convexity $\mathrm{KL}(M^{-1}\sum_m Q_m \| P_0) \le M^{-1}\sum_m \mathrm{KL}(Q_m \| P_0)$
     and exact diagonal-Gaussian KL matching `unfer/pcnl` P3.
   - Prove Maurer/McAllester's finite-sample bound for bounded scores $b \in [0,1]$ on $N$ i.i.d.
     examples (**B:** i.i.d. bounded score only).
     **Built (2026-12-01):** all four statements are in
     [PacBayesBasin.lean](BookProof/MCMC/PacBayesBasin.lean), in the density-level language of
     KL against a base measure `μ` (`klDens`).  §1 gives `klDens_self` and `klDens_nonneg`; §2
     proves the Gibbs variational identity as `klDens_gibbs` on the Gibbs density `gibbsDens`
     $Z^{-1}e^{-U/T}p_0$ (with `gibbsDens_mass` normalizing it) and its inequality form
     `gibbs_variational_ineq`; §3 is the exact conditioning cost `klDens_conditioning`, whose
     constant is $-\log m$ with $m = \mu(A)$ (`condDens` the restricted density); §4 is the
     finite-alphabet mixture convexity `klFin_pointwise_le` and `klFin_mixture_le`; §5 is the
     diagonal-Gaussian KL `gaussKL` with its split into variance and mean terms (`gaussKL_eq_split`),
     its zero set (`gaussKL_eq_zero_iff`) and the diagonal specialization `gaussKLDiag` matching
     `unfer/pcnl` P3; §6 derives Donsker–Varadhan `dv_inequality` from the tilted-density
     decomposition, then formulates the finite-sample bound as
     `pacBayes_bound` (the `N`-sample Chernoff input $\lambda(\mathrm{E}_Q b - \mathrm{E}_Q\hat b) \le
     A + \lambda^2/(8N)$ implies $\mathrm{E}_Q b \le \mathrm{E}_Q\hat b + A/\lambda +
     \lambda/(8N)$) and its optimized form `pacBayes_sqrt_bound`,
     $\mathrm{E}_Q b \le \mathrm{E}_Q\hat b + \sqrt{A/(2N)}$ with $A = \mathrm{KL}(Q\|P_0) +
     \log(1/\delta)$.  **B:** the Chernoff/Bernstein concentration input itself is the hypothesis
     (i.i.d. bounded score), and the bound is stated at the level of the two expectations rather
     than of a hypothesis-class uniform structure.
5. **S4 (`BookProof/MCMC/PosteriorDistillation.lean`) — Inter-basin KL distillation & ambiguity:**
   - For finite-alphabet distributions $p_{\text{ens}}(y\mid x) = M^{-1}\sum_m p(y\mid x,\theta_m)$
     and student $q(\cdot\mid x)$: prove $\mathrm{KL}(p_{\text{ens}}\|q) = H(p_{\text{ens}},q) - H(p_{\text{ens}}) \ge 0$
     (unique minimizer $q=p_{\text{ens}}$), the dark-knowledge Jensen–Shannon identity
     $$H(p_{\text{ens}}(\cdot\mid x)) - \frac{1}{M}\sum_{m=1}^M H(p(\cdot\mid x,\theta_m))
       = \frac{1}{M}\sum_{m=1}^M \mathrm{KL}\big(p(\cdot\mid x,\theta_m)\,\|\,p_{\text{ens}}(\cdot\mid x)\big) \ge 0,$$
     and Pinsker's inequality $\mathrm{TV}(p_{\text{ens}},q) \le \sqrt{\frac{1}{2}\mathrm{KL}(p_{\text{ens}}\|q)}$.
   - For vector outputs: prove the exact squared-error ambiguity identity
     $\|\bar f(x)-y\|^2 = M^{-1}\sum_m \|f_{\theta_m}(x)-y\|^2 - M^{-1}\sum_m \|f_{\theta_m}(x)-\bar f(x)\|^2$,
     student triangle transfer, and the `+v`/`-v` mean-only variance-collapse counterexample.
     **Built (2026-12-01):** both halves are in
     [PosteriorDistillation.lean](BookProof/MCMC/PosteriorDistillation.lean), in the finite-alphabet
     density language of S3's `klFin`.  §1 defines `entropy` and `crossEntropy` and proves
     `klFin_eq_crossEntropy_sub_entropy` ($\mathrm{KL}(p\|q) = H(p,q) - H(p)$), `klFin_nonneg`
     (Gibbs' inequality) and `klFin_eq_zero_iff`: the minimiser is unique, `q = p`, which is the
     ensemble when `p = p_{\text{ens}}`.  §2 is the dark-knowledge identity `jsd_identity`
     ($H(p_{\text{ens}}) - \sum_m \omega_m H(p_m) = \sum_m \omega_m \mathrm{KL}(p_m\|p_{\text{ens}})$)
     for the mixture `mix ω p`, with `mix_pos` and `mix_mass` supplying positivity and unit mass,
     and `jsd_nonneg` as the nonnegativity.  §3 is the total-variation side: `tvFin p q = ½ Σ |p − q|`,
     the logarithmic Padé bound `log_ge_pade` (from `hasDerivAt_padeAux` by monotonicity of
     $\log r - 2(r-1)/(r+1)$ on $r \ge 1$), its pointwise form `pade_term`, and
     `tvFin_sq_le_kl`, $\mathrm{TV}(p,q)^2 \le (\mathrm{KL}(p\|q) + \mathrm{KL}(q\|p))/4$, with the
     square-root consequence `tvFin_le_sqrt_kl`.  §4 is the vector half: `meanVec`, the exact
     **`sq_ambiguity_identity`** in any real inner product space, `student_triangle_transfer`, and the
     `±v` pair — `mean_plus_minus` (its mean is zero) and `mean_only_collapse` (its mean squared
     member error is $\|v\|^2$) — i.e. a mean-matching student sees none of the disagreement.
     **Built (2026-12-01, sharp one-sided Pinsker):** §3 now proves the packet's constant as well.
     `tvFin_sq_le_half_kl` is $\mathrm{TV}(p,q)^2 \le \mathrm{KL}(p\|q)/2$ and
     `tvFin_le_sqrt_half_kl` is $\mathrm{TV} \le \sqrt{\mathrm{KL}(p\|q)/2}$, one-sided in the
     forwarded divergence; the symmetric `tvFin_sq_le_kl` / `tvFin_le_sqrt_kl` stay (they are what
     the pointwise Padé bound gives, and S5's earlier composition consumes them).  The proof is the
     classic reduction: aggregate onto $\{q \le p\}$ and its complement — total variation is
     preserved, the divergence is contracted blockwise by the log-sum inequality
     `sum_mul_log_div_ge` — and then `binary_pinsker`,
     $2(a-b)^2 \le a\log(a/b) + (1-a)\log((1-a)/(1-b))$ for $0 < b \le a < 1$, which follows from
     the nonnegative second derivative $1/(a(1-a)) - 4$ of the binary divergence minus $2(a-b)^2$
     (`hasDerivAt_pinskerAux`, `hasDerivAt_pinskerAuxDeriv`, monotonicity of the slope).
     **B (modelling only):** that a softmax head *is* the finite-alphabet distribution of the packet
     remains an assumption of the chapter, not a theorem.
6. **S5 (`BookProof/MCMC/PolicyDistillationReturn.lean`) — Non-RLCD RL penalty & distilled return stability (upgrades Q5):**
   - Prove the finite-horizon MDP coupling bound
     $|V^{\pi_1} - V^{\pi_2}| \le \frac{1}{2} R_{\text{span}} H(H+1) \delta$ under uniform
     action-TV error $\delta$.
   - Combine with S4's Pinsker inequality to bound the distilled student's rollout return:
     $$|V^{\pi_{\text{stu}}} - V^{\pi_{\text{ens}}}|
       \le \frac{1}{2} R_{\text{span}}\, H(H+1)\sqrt{\tfrac{1}{2}\sup_{h,s}\mathrm{KL}\big(\pi_{\text{ens}}(\cdot\mid s_h)\,\|\,\pi_{\text{stu}}(\cdot\mid s_h)\big)}.$$
   - **B:** Keep uniform reachability separate from off-policy average KL, keep return bounds
     relative to $\pi_{\text{ens}}$ (not policy optimality), and keep per-step BMA, distilled
     student, per-episode draw, and argmax policies distinct.
     **Built (2026-12-01):** all three statements are in
     [PolicyDistillationReturn.lean](BookProof/MCMC/PolicyDistillationReturn.lean).  §1 is the MDP
     layer — `expect`, `qFun`, the backward-recursion `val` and the action TV `tvAct`.  §2 is the
     one-step coupling `abs_expect_diff_le`: rewards in `[0, B]` centred at `B/2` plus
     $\sum (p - q) = 0$ give $|\mathrm{E}_{\pi_1} f - \mathrm{E}_{\pi_2} f| \le B\,\mathrm{tvAct}$.  §3 is
     `qFun_abs_le`, `value_abs_le` ($|V_n| \le R n$) and **`value_diff_bound`**: a uniform
     action-TV error $\delta$ moves the $H$-step value by at most $R\,(H(H+1)/2)\,\delta$ statewise
     — the packet's $\frac{1}{2} R H(H+1)\delta$.  §4 is the composition: `tvAct_eq_tvFin` (the action
     TV *is* S4's `tvFin`) and **`distilled_return_bound`**, which feeds `tvFin_le_sqrt_kl` into §3,
     so a budget $K$ on $\sqrt{(\mathrm{KL}(\pi_1\|\pi_2) + \mathrm{KL}(\pi_2\|\pi_1))/4}$ — the two-sided
     rate S4 exports — costs at most $R\,(H(H+1)/2)\,K$ in return.
     **Added (2026-12-01):** `distilled_return_bound_one_sided` is the packet's own composition,
     with the budget on the one-sided $\sqrt{\mathrm{KL}(\pi_1\|\pi_2)/2}$ from S4's sharpened
     Pinsker inequality, i.e. the ensemble-to-student divergence alone rather than the sum of both
     directions.  §5 adds the off-policy reading the
     `B` note asks to keep separate: the visit weights `pushW` (`pushW_nonneg`, `pushW_sum` and
     `pushW_iterate_sum` preserving mass, `weighted_transfer`), `value_diff_bound_reach` bounding the
     $w_0$-average error by the visit-weighted action TV, and `avg_tv_le_sqrt_avg_kl` with
     `distilled_return_bound_offpolicy` replacing the uniform $\delta$ by a reachability-weighted KL
     budget; the uniform and averaged hypotheses are different, not interchangeable.
7. **S6 (`BookProof/MCMC/PredictiveErrorFromGap.lean`, `BookProof/MCMC/ApproximateKernelError.lean`) — Correlated MC error & SG bias pricing (executes Q3/Q4/T5):**
   - Prove stationary correlated variance bound
     $\mathbb{E}\|\widehat F_N - \pi F\|^2 \le \frac{2-\gamma}{N\gamma}\operatorname{Tr}\Gamma_0$
     and perturbation recurrences
     $\|\nu_t - \pi\|_{\mathrm{TV}} \le (1-c)^t\|\nu_0-\pi\|_{\mathrm{TV}} + \sum_{j<t}(1-c)^{t-1-j}\varepsilon_j$
     to price scalable unadjusted SG-pCNL (`../unfer/pcnl/src/sampler.rs`) against reference
     MH-pCNL (`../unfer/pcnl/src/approx_pricing.rs`).
     **Built (2026-12-01):** both halves are in
     [PredictiveErrorFromGap.lean](BookProof/MCMC/PredictiveErrorFromGap.lean) and
     [ApproximateKernelError.lean](BookProof/MCMC/ApproximateKernelError.lean).  The first defines
     `mcMeanSq`, the mean-square error of the `N`-sample average under the geometric graph model
     $\operatorname{Cov}(F_0,F_k) = \Gamma_0 (1-\gamma)^k$, and proves
     **`correlated_mc_variance_bound`**, $\mathbb{E}\|\widehat F_N - \pi F\|^2 \le
     \frac{2-\gamma}{N\gamma}\operatorname{Tr}\Gamma_0$, by reading S2's
     `swa_quadratic_variance_bound` at the sample average — the weighted geometric sum is the same
     one, with SWA weights becoming sample weights and the basin variance the stationary trace —
     plus its budget form `mc_error_decay`, $\le 2\operatorname{Tr}\Gamma_0/(N\gamma)$.  The second
     is the recurrence half: `tv_recursion_bound` closes $e_{t+1} \le (1-c)e_t + \varepsilon_t$ to
     the packet's $e_t \le (1-c)^t e_0 + \sum_{j<t}(1-c)^{t-1-j}\varepsilon_j$;
     `tv_error_bound` turns a uniform injection into $(1-c)^t e_0 + \varepsilon/c$ (through S2's
     `geom_sum_range_le`); `unadjusted_price` bounds the unadjusted scheme's excess over the
     corrected one by $\varepsilon/c$; and **`total_error_budget`** is the additive budget
     $\texttt{mcMeanSq} + (e_t - (1-c)^t e_0) \le 2\operatorname{Tr}\Gamma_0/(N\gamma) + \varepsilon/c$.
     **Derived (2026-12-01):** §2 of the first file now derives the autocovariance model instead
     of defining it.  `mcSampleMean N T f` is the sample average of the iterates `T^[k] f` of a
     centred observable, so its squared norm *is* the Monte-Carlo error;
     **`mcError_bound_of_reversible`** bounds it by $((2-\gamma)/(N\gamma))\|f\|^2$ for a
     self-adjoint contraction `T` of ratio $1-\gamma$ — a stationary reversible chain's Markov
     operator on centred observables, with spectral gap $\gamma$ — with **no autocovariance
     hypothesis** (it consumes S2's `swa_variance_bound_of_reversible`).
     **`mcError_le_mcMeanSq`** then exhibits `mcMeanSq N ‖f‖² γ` as that bound's closed form, so
     the geometric weight sum is a computed envelope rather than the definition of the error, and
     **`mcTraceError_bound`** is the trace reading: summing over a finite family whose stationary
     variances add to $\sigma$ gives $((2-\gamma)/(N\gamma))\,\sigma$ with
     $\sigma = \operatorname{Tr}\Gamma_0$.
     **Derived (2026-12-02):** the recurrence half now exhibits a kernel instead of assuming one.
     §2 of [ApproximateKernelError.lean](BookProof/MCMC/ApproximateKernelError.lean) defines the
     Doeblin reset kernel `resetKernel c π` on `Fin n` — keep the current state with probability
     $1-c$, otherwise redraw from `π` — with one sweep `kernelStep`; `resetKernel_row_sum`,
     `resetKernel_stationary` and `resetKernel_nonneg` make it a Markov kernel with stationary law
     `π`.  One sweep acts as $\nu P = (1-c)\nu + c\pi$ (`kernelStep_resetKernel`), so
     **`tvFin_resetKernel`** proves the exact contraction
     $\mathrm{TV}(\nu P,\pi) = (1-c)\,\mathrm{TV}(\nu,\pi)$ and
     **`resetKernel_satisfies_recurrence`** concludes
     $e_{t+1} \le (1-c)e_t + \varepsilon_t$ for this kernel's TV distance and every
     $\varepsilon_t \ge 0$ — the hypothesis of `tv_recursion_bound`, discharged by a kernel.
     **Built §3 (2026-12-02):** both modules now instantiate named pCNL operators instead of
     abstract kernels alone. §3 of [PredictiveErrorFromGap.lean](BookProof/MCMC/PredictiveErrorFromGap.lean)
     defines the uniform pCNL operator `pcnSamplerOp m t` (`step_uniformStep_of_mass_zero`,
     `pcnSamplerOp_contraction`, `pcnSamplerOp_symm`) and proves **`pcnSampler_mcError_le`**
     and **`pcnSampler_mcError_le_mcMeanSq`** at $\gamma = (m+1)t$; §3 of
     [ApproximateKernelError.lean](BookProof/MCMC/ApproximateKernelError.lean) defines the
     Metropolis-filtered pCN occupation sweep `pcnSweep m ρ π` (`pcnSweep_rowStoch`,
     `pcnSweep_minorant`, `pcnSweep_stationary`) and proves **`pcnSweep_tv_contraction`**
     ($1 - (\min(\rho, 1-\rho))^m$), **`pcnSweep_satisfies_recurrence`**, and
     `pcnSweep_tv_iter_le`.
     **B:** §3's `pcnSamplerOp` covers the flat-target uniform step in Euclidean pairing and
     `pcnSweep` lives on the finite occupation space `Fin (m+1)` (exponential in $m$, the
     honest price of Doeblin minorization); identifying those quantities with the high-dim
     sampler remains a Rust-side check in `../unfer/pcnl/src/approx_pricing.rs`.

### Cross-repository coordination and acceptance gates

| Pipeline stage | Lean packet (`BookProof/MCMC/`) | Rust R14 packet (`../unfer/pcnl/`) | Docs & pedagogical counterpart |
|---|---|---|---|
| Stage 1 (Architecture) | `BayesianTransformer/` (`ScaleInvariance`, `SphereProj`, `NGPTArchitecture`) | `P0`/`P2` (`vector_model.rs`, `model.rs`, `policy_model.rs`, `init_flat_prior`) | [Book/BayesianTransformer.lean](Book/BayesianTransformer.lean) |
| Stage 2 (Knee / $\Phi_{\tau,\kappa,\alpha}$) | `S0`, `S1`, `S6` | `P0`–`P2` (`target.rs`, `sampler.rs`, `approx_pricing.rs`) | [ngpt.md](../test/unfer/ngpt.md) §2–§4, §6.5 |
| Stage 3 (Intra-basin SWA) | `S2`, `S3` | `P3`/`P4`/`P6` (online SWA + barrier & PAC-Bayes checks) | [ngpt.md](../test/unfer/ngpt.md) §"Averaging weights..." |
| Stage 4 ($M$-basin resampling) | `S0`, `S1`, `S3` | `P1`, `P3`–`P5` (multi-start + functional rank, non-RLCD RL) | [ngpt.md](../test/unfer/ngpt.md) §"What temperature says..." |
| Stage 5 (Distillation) | `S4`, `S5` | `P4`–`P6` (KL student for categorical/RL; mean+spread for vectors) | [ngpt.md](../test/unfer/ngpt.md) §"Averaging weights..." |

- **Lean gate:** Each new `BookProof/MCMC/` module compiles with `lake build` and passes
  `scripts/axiom-audit` with zero `sorry` and only standard axioms.
- **Rust / numerical gates:** R14 `P1` plateau-vs-spike quadrature passes $\hat{R} < 1.01$,
  bulk ESS $\ge 400$, and masses within MCSE; `P3` functional diversity / effective rank
  catches permutation-copy ensembles (zero functional variance despite parameter distance);
  SWA reports straight-line barrier checks and compares weight mean vs output mean; `P4`/`P5`
  matched-compute comparisons evaluate **SWA** and the **distilled single student** alongside
  the 6 R14 comparators (with paired intervals and trajectory-clustered SEs for non-RLCD RL
  MDPs).

> **Cross-repo sync note (for follow-up edits outside `timepiece`):**
> 1. In `../unfer/pcnl/{RESEARCH_PLAN,DEVELOPMENT_PLAN}.md` (R14), elevate intra-basin SWA
>    and inter-basin posterior distillation (KL distillation for categorical/RL policies;
>    mean+spread distillation for vectors) from deferred `P6` notes into explicit `P4`/`P5`
>    matched-compute deployment comparators, keeping RLCD retired and `P6` for gated
>    heterogeneous architectures / Git Re-Basin / functional repulsion.
> 2. In `../test/unfer/ngpt.md`, update the Reading Guide and §9 roadmap (which still cite R13
>    and R9/RLCD in §9.3) to align with R14, the retirement of RLCD, the 2026-11-25 `0.158`
>    memorization finding, and the unified five-stage SWA + distillation pipeline.

## Specialist work order and critical review · 2026-11-20

> **Superseded (2026-11-27).** Superseded as the active work order by the `2026-11-27` section
> above. R9/Edge0-RLCD is retired and R12 signed-rotation priority is demoted to historical
> evidence; retain the mathematical observations below as background only.

The sharp scalar Gaussian reference rate is now in Lean source. The highest-value
open proof is to connect a *particular nonconstant likelihood*, its implemented
transition and a predictive error bound. The best application evidence so far is for
averaging a small head on frozen embeddings. The experiments also supply two useful
lessons. A properly scored RL objective can lose to supervised
training, and correct state normalization can coexist with poor predictions and mixing.

This review uses timepiece `fa22e6f` and the local unfer tree based on `b0aaa7c`,
including its working changes to the rotation head, tests and results ledger. Numerical
values below are recorded experiments. The unfer results ledger's **R12 cross-chain
retention and mixing audit** supersedes earlier draw summaries and the unfixed-retention
description in the R12 plan. Q0–Q7 below give the mathematical details for this order.
[Research plan](../unfer/pcnl/RESEARCH_PLAN.md) · [Results ledger](../unfer/docs/PCNL_STATUS.md)

### What the results establish

**Scalar Gaussian pCN.** For standard Gaussian reference, `ρ²+s²=1` and `s≠0`,
the actual Markov operator acts on complex Gaussian L². Its complete Hermite basis
has eigenvalues `ρⁿ`. The degree-one mode attains the centred operator norm `|ρ|`,
giving the sharp absolute gap `1−|ρ|`. For constructed measures with a centred
density deviation whose representative is bounded in modulus by one,
`gaussianPCN_tv_geometric_convergence_of_bounded` gives a TV rate. Reuse this result
for the independent-complement product proof. A point start or neural likelihood
requires further arguments. [Operator construction](BookProof/MCMC/LpKernelOperator.lean) ·
[Gap and TV statements](BookProof/MCMC/GaussianPCNGap.lean)

**Unadjusted SG-pCNL.** Tilt a standard-normal prior by a linear log likelihood
of slope b. At a fixed nonzero step the stable scalar update has unit stationary
variance and mean `b(1+ρ)/2`, while the posterior mean is b. The source also
exhibits a normalizable quadratic target with an unstable update. Use the signed
mean bias as a regression check for the implemented drift. Annealing changes the
kernel at every step. A proof for that branch must account for total mobility,
batch noise, clipping when enabled, and the weights used to average predictions.
[Gaussian AR benchmark](BookProof/MCMC/GaussianARBenchmark.lean) ·
[Rust schedule and step](../unfer/pcnl/src/sampler.rs)

**Adjusted references and R8.** Lean supplies finite-state MH minorization and
a separate normalized box model with stationarity and conditional rates. Rust
supplies evidence and predictive enclosures on tiny examples, a product benchmark
and a one-direction Edge0 chart. The global neural likelihood floor gives a
practically vacuous constant. Instantiate the continuous independence-MH theorem
on the tiny target using its evidence bound, then identify the kernel and work per
step for the proposed local/refresh mixture. Carry the numerical assumptions on
supplied node values explicitly. [Finite model](BookProof/MCMC/PositivityCone.lean) ·
[Box model](BookProof/MCMC/PCNGaussianFloor.lean) ·
[Rust witnesses](../unfer/pcnl/tests/d_track.rs)

The Mehler/Fock description diagonalizes the Gaussian reference. Adding a likelihood
introduces an acceptance probability and a rejection atom, and changes the equilibrium
measure. A band estimate on a polynomial core or a few Ritz values supplies neither
that operator identification nor a lower bound on its full-space gap. High acceptance
can also accompany tiny moves. Measure effective draws of the *predictions* per unit
cost. [Core estimates](BookProof/MCMC/FockLangevinOperator.lean) ·
[Scope of the numerical spectral certificate](../unfer/pcnl/src/operator_cert.rs)

### What is worth pursuing in unfer

- **Edge0 with RLCD (R9)** implements typed probabilities, a four-path marginal and
  a Brier estimator checked by finite enumeration. Decision paths are sampled *inside*
  the model. Posterior parameter draws would average different models. The stored
  five-seed, 2,000-update campaign gives RLCD minus supervised Brier excess
  **+0.00223 ± 0.00184** (paired 95% t half-width, one world split, lower is better).
  The later six-arm state-gate experiment also favored supervision, **+0.00096 ±
  0.00020**. Keep the required RLCD arm and exact marginal control. Its advantage
  in calibrated decisions remains speculative until a held-out score or utility
  gain survives a matched budget. R7's decision-transformer NLL stop still stands.
- **Frozen text heads (R10/R11)** offer a plausible use for posterior averaging when
  the point fit is overconfident. On 32 AG News training rows the R10 rank-8 full-head
  run reduced test NLL from 1.9535 to 0.7842 with accuracy moving from 72.50% to
  73.33%. The encoder was fixed. Brier- and NLL-target controls performed similarly.
  For continual learning, carrying a Gaussian summary plus replay sometimes improves
  on reset. The calibrated joint fit won on NLL and Brier on all five matched
  four-class 20 Newsgroups resplits. Price the compression and the replay budget
  against a calibrated joint reference before claiming a continual-learning benefit.
- **Signed rotation head (R12)** already composes orthogonal maps per parameter draw,
  reopens a checkpoint and scores the accumulated event prefix. The corrected
  80-cell readout allocates draws across both chains. In raw AG News at width 8
  its base NLL moved from 1.6467 to **1.4281**; the tuned softmax achieved **0.4691**.
  Fifteen of sixteen configuration-level mean split R-hats on draw NLL exceeded
  1.05, using only five draws per chain. The scores describe this budget. They
  cannot identify the stationary predictive, a sign-sensitive learning advantage,
  or a failure of all rotation architectures. The current CLI consumes embeddings
  or fixture rows, and the reported shallow fits used a single batch update.
  English ingestion, the planned four-hidden-layer delivery and predictive gains on
  a labelled stream each need a separate demonstration.

### Next proof and experiment, in dependency order

1. **Identify the rotation transition at its stored endpoints.** Fix the basis,
   event prefix, temperature, empirical or independent prior centre and diagonal
   covariance C. For positive temperature the target density relative to that prior
   is proportional to the product of observed squared amplitudes raised to that
   temperature. Show positive evidence on a common positive-likelihood set. At a
   Born zero the log loss is infinite and its gradient is singular. Specify the
   support and rejection rule. In `mh_pcn_centered_step` the shrinkage is followed
   by a drift using the gradient of the **total** negative log density. At constant
   likelihood its centred proposal coefficient is `ρ−β²/2`; the proposed
   likelihood-gradient reference has coefficient `ρ`. Both can use MH with their
   respective Gaussian densities. Derive detailed balance for the specified ideal
   kernel, then compare to the Rust forward density evaluated from the sampled
   innovation before rounding and the reverse density at stored endpoints. Acceptance
   one at constant likelihood is a test of the likelihood-only reference.
   [Implemented proposal](../unfer/pcnl/src/rotation_head.rs)
2. **Give the specialist an exact Born example.** For one angle t with prior
   N(0,v), v positive, class-zero probability cos²(t) and one class-zero
   observation at unit temperature, the evidence is (1+exp(−2v))/2 by the Gaussian
   characteristic function. The posterior prediction for a second class-zero
   observation is E[cos⁴(t)]/E[cos²(t)]. Prove both integrals and compare the
   retained-draw readout with quadrature and its Monte Carlo standard error (MCSE).
   Distinguish two observations from two rotations of the same draw before one
   measurement, whose likelihood is cos²(2t). This tests event counting and
   composition with a known answer. For Q1 use the evidence in the reference
   bound c = ω Z/M and report the step budget implied by (1−c) raised to that
   budget. Transfer Q2 only across a genuinely independent Gaussian complement.
3. **Measure prediction error and decide what to fund.** First run dispersed
   chains with per-chain provenance and enough retained draws to estimate MCSE for
   class probabilities, log score and composed outcomes. Predeclare precision smaller
   than the improvement worth detecting. Compare the frozen text head to temperature
   scaling and a compute-matched ensemble on fresh documents. Compare R12 prefix
   updates to an independent full-prefix fit and a reset arm with equal data. Test
   signed composition against an intermediate measurement on sequence labels that
   distinguish them. Advance Edge0/RLCD to a decision-utility claim only after a
   paired, world-clustered comparison on new worlds. If score differences disappear
   under these controls, retain the project as a measured inference benchmark.

## Q0–Q7 programme: certify the target, the kernel and useful predictions (2026-11-15)

> **Reading note (2026-11-27).** The mathematical machinery of Q0–Q6 remains reusable inside
> active packets **S0–S6** above. The R9/Edge0-RLCD requirement in the paragraph below is
> **retired** (2026-11-25); all likelihoods derive exclusively from supervised data loss or
> non-RLCD differentiable RL penalties.

These research packets supply the mathematical details for the specialist work order above.
They refine T0–T5 and supersede older priorities that make a Fock drift bound the only missing
step. Coordinate it with the active programme in
[the crate research plan](../unfer/pcnl/RESEARCH_PLAN.md) and
[the new development plan](../unfer/pcnl/DEVELOPMENT_PLAN.md).
The required new application track is **R9**, specified in
[the Edge0/RLCD plan](../unfer/pcnl/EDGE0_RLCD_PLAN.md) and executed through development
packets **E0–E7**. It adapts the local `../Edge0/` latent MoE architecture to a small typed
probability model. RLCD includes an explicit proper-score policy-gradient update;
supervised CE+Brier supplies the comparator and warm start. The Rust identities have
fixture tests. The Lean tasks are to prove finite
simplex, proper-score, mixture-estimator and policy-gradient identities. The optional
parameter posterior then uses Q0–Q7 below; latent decision paths are not posterior draws.

Earlier results and experiments retain their stated scopes. This update runs no compiler
or numerical experiment and asserts no new theorem about the transformer implementation.

“Good theoretical properties” means a sequence of specific claims: a proper target;
a correctly invariant reference kernel; a nonzero, quantified convergence rate on an
identified space; controlled errors from approximation, dimension reduction and finite
sampling; and a separately tested predictive/decision benefit. A theorem proving only the
first few is useful. It does not imply the last one or a practical runtime bound.

### Q0. Bind every claim to one implemented target and transition

The source already contains `SubspaceTarget<P: Potential>`, `mh_pcn_z`, scaled/rotated
pCN proposals, classifier `FullTarget` block moves, the unadjusted `SgPcnlState`, and DT
model/readout cells. The DT likelihood uses the generic restricted target; do not assume
the classifier-typed full-target interface already supports every DT experiment.
The measured record is [PCNL_STATUS.md](../unfer/docs/PCNL_STATUS.md), including its R7
negative and calibration/score-only branches. Existing source or a historical passing test
is not a fresh verification of this documentation wave.

Use `Ψ(z)=λ n_terms mean_loss(θ_ref+C_half Bz)` for the **likelihood potential**, and
`J(z)=Ψ(z)+‖z‖²/2` for the **total Lebesgue potential**. The code's `ZPotential::phi`
returns the latter. The intended target is

$$\pi(dz)=Z^{-1}e^{-\Psi(z)}\mu_0(dz),\qquad \mu_0=N(0,I_r).$$

For `mh_pcn_z`, the implemented real-arithmetic MH log ratio is
`J(z)-J(z')+(‖z'‖²-‖z‖²)/2=Ψ(z)-Ψ(z')`. Preserve the proposal-density term when
passing `J`; omitting it counts the Gaussian prior twice. This also corrects the old
shorthand that applies the likelihood-only ratio to a total potential. Keep prior
covariance, temperature, chart, gradient convention, adaptation freeze and data hashes
in the same contract. A frozen chart changes the statistical model; a new proposal scale
at the same chart and target changes the kernel.

Prove `0<Z<∞`. For the categorical nonnegative NLL at `λ≥0`, `e^-Ψ≤1` gives finiteness;
positivity needs a set of positive prior measure with finite loss. Other likelihoods,
including variable-variance continuous-action densities, require their own integrable
upper bound. Rejecting nonfinite proposals does not prove every initial state is valid.
A data-selected anchor or basis is an empirical-Bayes model choice unless a conditional
or cross-fitting analysis justifies a different interpretation.

**Deliverable:** a target/kernel manifest and a source-to-math dictionary, including
sum/mean scaling and `NormGrad::Exact` versus `Stopped`. Use the existing kernel API
and T0's almost-everywhere `L²` construction, not a new unrelated stochastic matrix.

### Q1. Get the first global certificate from an exact prior refresh

There is a short theorem available before a difficult transformer-specific spectral
analysis. Suppose `L=e^-Ψ`, `0<Z=∫L dμ0`, and `0≤L≤M<∞`. Propose `y~μ0` and accept
with `min(1,L(y)/L(x))` for current states with `L(x)>0`. Then

$$\alpha(x,y)\ge L(y)/M,\qquad
 K_{\rm ind}(x,\cdot)\ge (Z/M)\pi(\cdot).$$

Prove the inequality including the rejection atom and support conditions. Thus the
independence MH chain has a whole-state-space Doeblin coefficient `c=Z/M`, stationarity,
uniqueness and TV contraction `1-c`. Its invariant `L²` action contracts centred functions
by at most `1-c`, via the decomposition `K_ind=cΠ+(1-c)Q` for `c<1`; handle `c=1`
as exact refresh. No spherical limit, posterior Hessian or inner/outer Fock identification
is needed for this certificate.

For a fixed stationary MH local kernel preserving the same `π`, introduce the **proposed**
mixture `K_ω=(1-ω)K_local+ωK_ind`, `0<ω≤1`. Its certificate is `c_ω=ω Z/M`.
This is a new optional sampler mode to implement, not a theorem about the current
unadjusted engine. `mh_pcn_z(beta=1)` already supplies the real-arithmetic prior-refresh
primitive in a restricted chart. A full-target refresh must refresh all prior blocks
jointly and use the full likelihood. Adapt/freeze the local proposal before using the
homogeneous-kernel theorem.

Make the rate explicit: on a verified set `A`, `μ0(A)≥a>0` and `Ψ≤b` imply
`Z≥a exp(-b)`. Certify these quantities by low-rank quadrature with tail enclosures,
or by an analytic ball/likelihood bound; sampled minima or an importance estimate with
unproved overlap are not lower-bound certificates. For categorical losses use `M=1`.
The rate may be exponentially small in data size or rank. Report that rather than call
it an efficiency theorem. Uniformity in ambient dimension additionally needs a uniform
lower bound on `Z/M`. This first certificate provides a correct reference and a useful
fallback even when its bound is too pessimistic for production.

### Q2. Prove sharper dimension statements on controlled families

Reuse the completed scalar Gaussian kernel and its Hermite gap, then formalize the exact informed-product
benchmark. If `Ψ(z,w)=Ψ_r(z)` and the prior is `μ_r⊗μ_n`, the posterior factors as
`π_r⊗μ_n`. For a simultaneous product of reversible kernels with absolute gaps `γ_r`
and `1-ρ` (with `0 ≤ ρ < 1`), the full absolute gap is `min(γ_r,1-ρ)`, independent of complement dimension
`n`. Reuse Hermite tensorization and the actual invariant density, not the coefficient
form `pcn_gap_uniform` alone. The prior-refresh coefficient also stays independent of
`n` in this exact factorized case because its evidence is an `r`-dimensional integral.

For a coupled target, each full-target block MH move can preserve `π`; their deterministic
composition is invariant but need not be reversible. Do not apply a self-adjoint gap
theorem to that composition without proving it. A proposed random-scan mixture of the
two reversible block kernels gives a simpler reversible reference. If their conditional
gaps are uniformly at least `γ_z,γ_w` and

$$\operatorname{Var}_\pi f\le C_{AT}\left[
 E_\pi\operatorname{Var}(f\mid w)+E_\pi\operatorname{Var}(f\mid z)\right],$$

then derive its Poincaré gap at least
`min(ω γ_z,(1-ω)γ_w)/C_AT`. Use an explicit lazy version for an absolute gap if needed,
and price the factor `1/2`. The conditional uniformity and variance factorization are
new analytic inputs to prove; local curvature probes do not establish them. Parameters
approaching a frozen move, such as `beta→0`, can make the rate vanish even at fixed rank.

For bounded likelihood-potential oscillation, complete T3's density/Dirichlet comparison
as another short route. For unbounded potentials, use a drift/small-set or weak-Harris
programme with all constants named; a positive Hessian near one mode does not prove it.
[Hairer–Stuart–Vollmer](https://arxiv.org/abs/1112.1392) provides a primary reference for
pCN gap results under specified hypotheses. Audit those hypotheses for this target before
claiming discretization robustness. [DILI](https://arxiv.org/abs/1411.3688) motivates the
informed/complement design; it is not a gap theorem for the crate's arbitrary learned charts.

### Q3. Price model reduction, kernel approximation and schedules separately

Freezing `w=0` defines a lower-dimensional **slice model**, singular relative to a
continuous full posterior. Its full-space TV/KL error is not small merely because the
rank is large or the local Hessian spectrum decays. Compare predictive pushforwards or
introduce a full-support approximation. One principled ridge likelihood is

$$\bar L(z)=\int L(z,w)\mu_n(dw),\qquad
 \widetilde\pi(dz,dw)=Z^{-1}\bar L(z)\mu_r(dz)\mu_n(dw).$$

It preserves the true `z` marginal and replaces the conditional complement by its prior;
it is neither the frozen slice `L(z,0)` nor `exp(-E_w Ψ(z,w))`. Bound its approximation
error under a stated conditional inequality and a certified neglected-gradient tail.
[Certified dimension reduction](https://arxiv.org/abs/1807.03712) gives a candidate
KL-bound route using log-likelihood gradient information. Its measure, regularity and
sampling-error assumptions must be instantiated, not inferred from one empirical Fisher
matrix. As an elementary benchmark, a proved global `|Ψ-Ψtilde|≤δ` gives a normalized
density-ratio bound and `KL(π||πtilde)≤2δ`; add tail probabilities if the bound is local.

For approximate dynamics, use a metric on a common state space. Q1's exact kernel with
TV contraction `1-c` and a proved one-step perturbation at most `ε_t` yields

$$\|\nu_t-\pi\|_{TV}\le(1-c)^t\|\nu_0-\pi\|_{TV}
 +\sum_{j<t}(1-c)^{t-1-j}\varepsilon_j.$$

For constant error this leaves a floor at most `ε/c`. Uniformly bounded potential-value
errors `η` at both endpoints give an acceptance error at most `2η` with an identical
proposal, using the Lipschitz map `a↦min(1,exp a)`. Prove the hypothesis for the actual
oracle. Unbiased mini-batch loss or log loss does not give an exact MH decision. A
pseudo-marginal alternative would require a nonnegative unbiased **likelihood** estimator
and an extended-state proof; it is a separate design, not a relabeling of SG-pCNL.

The source casts proposals and states to `f32`. Exact Gaussian/MH algebra is an ideal
real-arithmetic statement; it is not literal detailed balance on rounded cells. A discrete
law and an absolutely continuous law can have TV distance `1`, so a small rounding norm
alone cannot supply the TV perturbation premise above. Choose a common reconstruction,
a Wasserstein/observable coupling bound with regularity, or the actual discrete proposal
probabilities. Define the precision-to-statistical-error interface before claiming a
machine-exact posterior. A tested MH ratio is still valuable evidence for the ideal kernel.

The unadjusted `SgPcnlState` needs T1's separate stability and invariant-bias analysis,
including state-dependent gradient noise, the exact drift, clipping and the prior term.
Start with the analytic Gaussian AR canaries already specified in T1: they exhibit a
positive mixing gap for the wrong invariant law and a proper target with an unstable
update. Fixed steps/floors, unfloored decays, cycles and continuing adaptation are distinct
processes. For changing targets add target-change terms to the perturbation recurrence;
Robbins–Monro exponent arithmetic alone is not a posterior convergence theorem.

### Q4. Turn a certified rate into a prediction-error and cost statement

For a stationary chain with absolute `L²` gap `γ` and square-integrable observable `F`,
reuse T5 to prove

$$E|\widehat F_N-\pi F|^2\le
 \frac{2-\gamma}{N\gamma}\operatorname{Var}_\pi F.$$

Add a proved burn-in/warm-start correction when stationarity is unavailable. Distinguish
MC uncertainty from model-reduction bias, approximate-kernel bias, and target/readout
error. Price work in full-data potential evaluations, gradient evaluations, wall time
and memory, including basis construction and warm-up. A dimension-independent rate does
not make a transformer forward pass dimension-independent in cost.

For BMA probabilities, bounded prediction coordinates give a tractable observable class.
A finite empirical distribution of parameter draws is singular relative to a continuous
posterior, so its TV error is not the posterior TV mixing error. Bound the empirical
predictive itself with covariance/concentration estimates; finite test histories permit
a union bound, whereas a uniform continuum/history claim needs additional regularity
and coverage. Loss-only ESS or a plug-in MCSE is not a certified operator lower gap.

For Brier risk, separate the posterior-predictive risk from the correlated MC variance.
A lower proper score is not by itself a calibration theorem or a guarantee of superiority
to a point optimizer. For log score, a probability floor supplies Lipschitz control, but
clipping the predictive changes the readout; price the floor's bias and label it.
For held-out DT data, steps share trajectories: implement trajectory-clustered uncertainty
and independent-seed comparisons rather than treating tokens as independent replicates.
Parameter-chain correlation, test-data correlation and rollout noise are three different
variance sources. The crate now supplies `trajectory_clustered_delta` for paired trajectory-level inference.
Use it for decisions and audit parameter-draw MCSE separately.

### Q5. Connect policy approximation to return without promising policy optimality

The DT target is return-conditioned behavior modeling. A posterior over it does not
supply a likelihood that actions are optimal. Keep resampling from the BMA each step,
a single posterior draw for an episode, and argmax decoding as distinct policies.

A useful proposed theorem is a finite-horizon coupling bound. If rewards lie in an
interval of width `R_span`, and two stochastic policies have action-TV distance at most
`δ` **uniformly over the relevant histories**, then derive

$$|V^{\pi_1}-V^{\pi_2}|\le
 R_{span}\,H(H+1)\delta/2.$$

Use the actual shared environment and initial law. An averaged action-score difference
on a finite off-policy dataset is not this uniform premise. Bound errors from finite
posterior-draw policy averaging separately; the current rollout decoder's draw subsample
cannot inherit the full BMA's per-step score. Argmax is discontinuous and needs an action
margin to transfer a probability approximation. These statements bound approximation
relative to the declared posterior policy; they do not make that policy optimal or safer
than its baseline. Report paired return uncertainty and proper action scores separately.

The measured R7 record already includes a stopped rank-4 arm, a failure to establish the
prespecified next-action-NLL improvement, and later proper-score-only observations.
Preserve those stopping decisions. Better theory or corrected uncertainty may explain
that outcome without reopening an unlimited search for a favorable seed or decoder.

### Q6. Use spectral computation only where it adds a certificate

For the invariant observable operator `P`, use its true equilibrium projection `Π` in
`L²(π)` and the centred operator, or a justified conjugate whose ground is `sqrt(dπ/dμ0)`.
A coefficient-space vacuum is not automatically this ground. Reuse T4's retained/tail
block form certificate for a lazy reversible kernel, with `A=I-P` and every coupling
and numerical error included. For a nonreversible scan, use a proved norm or multi-step
contraction instead of an assumed self-adjoint spectrum.

If SIRK approximates a bounded transfer/resolvent, use the **uniform-error and coverage**
checks in [softmodes.md](softmodes.md), current U1–U3, with statistical target/kernel
units. Price rational errors, leakage, basis tails and floating-point effects. A positive
finite matrix gap does not certify the entire chain. Neither finite-rank operator-norm
convergence nor compactness of an arbitrary Markov operator may be assumed. The exact
minorization and comparison paths above can provide a rate without spectral numerics;
keep Fock/diffusion realization and spherical limits off that first certificate's path.

### Q7. Execution order and concrete completion artifacts

Execute **Q0 → Q1 → Gaussian/product Q2 → Q3 → Q4**, with coupled-target Q2 and Q5 as
extensions. Q6 is optional unless it yields a sharper verified bound. T0–T5 remain useful
subproof packets under this order. Proposed Lean deliverables are target well-posedness,
continuous prior-refresh minorization and mixture contraction using the existing scalar Gaussian `L²` action,
product/conditional comparison, kernel perturbation, predictive MC error and policy-value
stability. Search and reuse local declarations before introducing any new API. The
`PCNGaussianFloor` box/ball, stationarity and normalized-target results are available;
they are not global dimension-free constants for the unrestricted transformer kernel.

The first successful **reference certificate** must carry target and source identities,
`Z_lo/M`, mixture weight, a positive rate and an explicit cost/tolerance bound on a tiny
nonconstant-likelihood model. The next certificate should hold with fixed informed rank
while an independent Gaussian complement grows. A transformer acceptance packet must
then either instantiate its assumptions or report the missing estimates and retain only
the reference-model claim. Empirical ESS/Rhat cannot fill those estimates.

The crate development plan owns implementation and experiment acceptance; this file owns
the mathematical statements and Lean proof obligations. The specialist should compile
new modules, audit axioms and connect exported statements to the measured kernels only
when those changes are executed. This planning wave does none of that. Negative results,
loose rates and corrected target definitions remain valuable completed research outcomes.

## Revised research and formalization work order (2026-11-08)

At its November 8 snapshot this section superseded the architecture, milestone ordering and completion claims below
**as a reading guide for this file**. Earlier dated notes remain implementation history.
It does not change the programme ordering in `CURRENT_WORK_ORDER.md`. The task is to
identify a concrete Markov operator, prove its gap under explicit assumptions, and connect
that result to the correct implementation. No full transformer pCNL gap is claimed here.
This revision inspects source statements; it does not rerun Lean or numerical experiments.

**Implementation refinement (2026-11-08, subsequent review):** the “Executable proof
packets” below turn P0–P6 into concrete interfaces, analytic benchmarks and acceptance
artifacts. They refine this work order without superseding its mathematical corrections.

### Sources and division of responsibilities

* [book.tex](book.tex), the recursive second-quantization paragraph beginning “Since the
  second-quantization procedure can be applied recursively”: an inner interacting operator
  can be enclosed in outer creation/annihilation operators. That operation is not a proof
  of reversibility or a spectral gap for a statistical sampler.
* [Book/FreeField.lean](Book/FreeField.lean), the Mehler-limit section, and
  [Book/SolovayTensor.lean](Book/SolovayTensor.lean), “Only the Mehler Measure on the
  Infinite Part”: Gaussian coordinates and representation. Coordinate-law uniqueness
  does not imply uniqueness of a posterior or of its invariant transition kernel.
* [Book/BayesianTransformer.lean](Book/BayesianTransformer.lean): the geometry/noise
  development and its operator-bridge boundary. Its old reported BMA values and compile
  status must be checked against the current implementation before being reused.
* [Hashimoto–Nodera](../papers/Hashimoto.md), Definition 2.4 and Theorem 4.1: resolvent
  functional calculus and rational approximation errors, not automatic gap certificates.
* [softmodes.md](softmodes.md), “Revised work package (2026-11-08)”: form/operator
  identification, ground-sector alignment and independent spectral exclusion.
* [ngpt.md](../test/unfer/ngpt.md), §3.2, §4.3, §6.5.9, §6.6 and §9: the experimental
  motivation, epsilon/schedule corrections, dimension-budget hypothesis and readout tasks.
* [unfer/pcnl/RESEARCH_PLAN.md](../unfer/pcnl/RESEARCH_PLAN.md): the crate execution
  plan R0–R6. It owns numerical audits and experiments; this file owns the mathematical
  operator/representation contracts and Lean targets. Keep their conclusions consistent.

Use **U** for an existing result within its stated model, **C** for an unproved bridge
or hypothesis, **N** for an invalid inference, and **B** for a scope boundary. Read theorem
types rather than names or headers. Several module comments still repeat older claims
that their actual declarations do not prove.

### P0 — fix the kernel, measure and convergence target first

For a finite-dimensional Gaussian reference `mu0 = N(0,C)`, define
$q=d\pi/d\mu_0=Z^{-1}e^{-\Phi}$ with $0<Z<\infty$. State the covariance, energy
scaling, dimension, batch law, epsilon normalization and parameter domain. An
infinite-dimensional Hilbert Gaussian additionally needs trace-class covariance; white
product coordinates live on a different measure space, not almost surely in $\ell^2$.

There are four different operator problems:

| Kernel | Invariant measure / symmetry | Initial theorem target |
|---|---|---|
| Gaussian pCN proposal | `mu0`, reversible | Exact Mehler benchmark |
| Fixed-angle sphere walk | Haar, reversible | Spherical operator identity and gap |
| Correct MH-pCNL | `pi`, reversible | Target-specific absolute gap |
| Fixed-step unadjusted SG-pCNL | Must establish its own invariant law | Bias and contraction |

For a kernel $K$, use $(Pf)(x)=\int f(y)K(x,dy)$ on **observables** in $L^2(\pi)$.
Prove stationarity and detailed balance before asserting self-adjointness. Density ratios
evolve by $P^*$; only in the reversible case can they be written as $P^m g_0$.
A nonreversible Markov contraction need not be normal. Its analysis may use a norm bound
on the centred subspace, $P^*P$, or a multi-step contraction; do not apply a self-adjoint
spectral theorem solely because the transition is linear.

Unadjusted fixed-step and mini-batch kernels do not automatically preserve `pi`, and
there is no generic $O(\beta)$ bias statement without assumptions, a metric and a proof.
Annealed/cyclical steps define time-inhomogeneous products, not powers of one operator.
State these targets separately from a fixed-step MH theorem.

**Acceptance:** a proposed `BookProof/MCMC/KernelContract.lean` with a measurable kernel,
stationary law, associated $L^2$ operator, adjoint/density action and reversibility lemma
for a concrete benchmark. This is new work, not an existing module. Follow crate R0's
gradient, exact-ratio and diagnostic audits before binding the contract to Rust.

### P1 — establish the Gaussian Mehler benchmark without a spherical detour

In finite dimension, $x'=\rho x+\sqrt{1-\rho^2}\xi$, $\xi\sim N(0,C)$,
already has a Gaussian/Hermite diagonalization. For $0\le\rho<1$, its degree-$n$
chaos eigenvalue is $\rho^n$ and its norm on mean-zero observables is $\rho$.
This identity does **not** require $d\to\infty$. Complete the finite-product tensor
argument, normalization and basis-isometry bridge from the existing one-dimensional
Mehler integral to a bounded operator on the chosen Gaussian $L^2$ space.

`MehlerEigenfunction.mehlerOp_physHermite` uses density $e^{-x^2}/\sqrt\pi$
(variance $1/2$). Record the rescaling to standard normals and the actual prior `C`.
Hermite polynomials in Gaussian $L^2$ and Hermite functions in Lebesgue $L^2$ are related
by multiplication by the square root of the Gaussian density; they are not the same basis.
For variance one, Gaussian adjoints satisfy $D_j^*=x_j-D_j$, with
$N=\sum_jD_j^*D_j$; numerical ladder factors must follow that convention.

The fixed-angle **spherical** proposal instead takes uniform unit tangent noise and has
the candidate zonal eigenvalues
$\Lambda_n^{(d)}=C_n^{((d-2)/2)}(\rho)/C_n^{((d-2)/2)}(1)$ for $d>2$.
`GegenbauerEigenvalue` proves quotient identities and fixed-degree limits; it does not
construct the spherical Markov operator or prove its addition theorem/completeness.
The circle needs its own Fourier/Chebyshev treatment. Random geodesic step lengths in
the implemented sphere sampler are yet another kernel, not this fixed-angle proposal.

**N:** fixed-degree convergence $\Lambda_n^{(d)}\to\rho^n$ cannot interchange
$d\to\infty$ with $\sup_{n\ge1}|\Lambda_n^{(d)}|$. A polynomial marginal limit
also does not prove strong convergence of unbounded generators on changing spaces.
For a spherical-generator limit specify radius, time scaling, embeddings, common cores
and a semigroup/resolvent convergence theorem. Keep that optional work off the critical
path of the finite-dimensional Gaussian pCN theorem.

**Acceptance:** proposed `GaussianKernelBridge.lean` linking the real transition to
`UnadjustedPCNGap`'s coefficient norm estimate. Its `pcn_gap_uniform` concerns the
defined weights $\rho^{2N}$; the squared-norm loss $1-\rho^2$ and the absolute
operator gap $1-\rho$ must remain distinct.

### P2 — use the correct density-ratio convergence theorem

Let $\Pi f=\int f\,d\pi$ and prove
$\|P-\Pi\|_{L^2(\pi)\to L^2(\pi)}\le1-\gamma$, $0<\gamma\le1$.
For self-adjoint $P$, this controls the **absolute** spectrum on the mean-zero subspace:
both its upper edge and negative edge matter. A Poincare bound on $I-P$ controls only
the upper edge. One clean option is explicit lazification $P_L=(I+P)/2$, which changes
the implementation's clock and must be reported; it puts the spectrum in $[0,1]$.

With $g_0=d\nu_0/d\pi\ge0$, $\int g_0d\pi=1$ and $g_0-1\in L^2(\pi)$,
reversibility and the gap give

$$\|\nu_0K^m-\pi\|_{TV}\le\tfrac12\|g_0-1\|_{L^2(\pi)}(1-\gamma)^m.$$

`GeometricErgodicity.norm_iterate_sub_invariant_le` proves the Hilbert-space decay
**given** the contraction. `ConvergenceTheorem.tvDist_le_half_l2` and
`pcnl_mcmc_geometric_convergence` provide the density-ratio-to-TV receiver. Connect
them through an actual kernel and its density evolution; the receiver does not prove
the invariant law, gap or smoothing of a point initialization.

In $L^2(\pi)$ the invariant vector is $1$. When $q>0$ almost everywhere for $\mu_0$,
the unitary $Uf=\sqrt q\,f$ onto $L^2(\mu_0)$ sends it to $\sqrt q$. For a
restricted-support target use its supported range instead of asserting surjectivity. Thus
$T=UPU^{-1}$ fixes $\sqrt q$, but $U g_0=g_0\sqrt q$ is generally **not** the
square root of $d\nu_0/d\mu_0$. Markov evolution is linear on densities; it does
not generally evolve Born square-root amplitudes by the same linear map.
Normalization gives $\langle\sqrt q,U g_0\rangle=1$, not a statement about arbitrary
unit wavefunctions. Use spectral measures for a general operator, not an assumed
countable eigenbasis/discrete spectrum.

**B:** $\delta_x$ need not have an $L^2$ density. A rejected MH chain can retain an
atom at its initial state at finite time. Provide a warm-start or minorization/smoothing
argument before claiming the bound for every deterministic `u0`.

**Acceptance:** a kernel-level convergence theorem carrying its warm-start constant,
ground projection, absolute gap and density-action identity explicitly.

### P3 — derive a target gap, not merely a drift-size estimate

Start with exact MH-pCN as a tractable benchmark, separate from MH-pCNL's drifted
proposal. When $\operatorname{osc}\Phi\le B<\infty$, prior reversibility gives
$\pi(dx)K_{MH}(x,dy)=\min(q(x),q(y))\mu_0(dx)K_0(x,dy)$ off the diagonal.
Derive a Dirichlet-form comparison and target-variance comparison to obtain the
Poincare gap bound $e^{-B}(1-\rho)$. For its lazy version this yields an absolute
gap at least $\tfrac12e^{-B}(1-\rho)$. Formalize the assumptions and comparisons;
these are proposed proofs, not current declarations. The constant may be unusably small
or depend strongly on dataset size, architecture and dimension.

For unbounded potentials or drifted proposals, supply the appropriate target-specific
Dirichlet-form comparison, conductance, Lyapunov/minorization or other quantitative
argument. The [pCN construction](https://arxiv.org/abs/1202.0709) and
[Hairer–Stuart–Vollmer](https://arxiv.org/abs/1112.1392) are primary references to audit
for their exact hypotheses and notion of gap before porting a theorem. Do not transfer
a theorem about pCN, a Wasserstein metric or a function-space discretization directly
to finite-sphere MH-pCNL or unadjusted transformer sampling.

**N:** bounded $\nabla\Phi$ alone supplies neither a small operator-norm perturbation
of the pCN transition nor a useful gap. On the current `FockLangevinOperator` core,
`driftOpCoeff` takes **constant coefficients** `b : Fin d → R`.
`driftFormBound_holds` does not replace them by state-dependent multiplication operators.
`polyDrift` separately expands polynomial coefficients, with sector-dependent estimates.
An nGPT cross-entropy potential is not a polynomial; an approximation needs tail,
derivative and operator/form-error control, not just a finite-band truncation.

**N:** the KLMN conclusion in the history needs correction. For real couplings the
constant field `creVec - annVec` is skew-symmetric on its natural core, not symmetric.
An absolute bound on its quadratic pairing does not make `N + driftField` self-adjoint
by the symmetric KLMN theorem. A variable-coefficient transport drift is not symmetric
in the Gaussian inner product either. Prove the adjoint/domain relation for the actual
operator before choosing a symmetric-form or sectorial-generator theorem.

The exact MH operator is
$Pf(x)=\int\alpha(x,y)f(y)Q(x,dy)+r(x)f(x)$ with
$r(x)=1-\int\alpha(x,y)Q(x,dy)$. Only the holding term is multiplication.
The accepted off-diagonal term changes too. Writing `P0 + K_drift + K_reject` requires
an actual remainder identity; a first-order differential drift is not an exact additive
correction to a finite-step Markov transition.

**Acceptance:** a proposed `MetropolisGapComparison.lean` for the bounded-oscillation
benchmark, then a separately justified full pCNL target estimate. Following softmodes S2,
do not subtract two lower spectral bounds, confuse a reference vacuum with the true
ground state, or call closability/semiboundedness a positive gap.

### P4 — derive the diffusion/Fock bridge with all Gaussian terms included

For a separate finite-dimensional, whitened, smooth benchmark let
$V(x)=|x|^2/2+\Phi(x)$, $\pi(dx)\propto e^{-V(x)}dx$, and
$Lf=\Delta f-\nabla V\cdot\nabla f$. State the closed Dirichlet form,
domain, integrability and integration-by-parts hypotheses. The ground-state transform
$Wf=Z_V^{-1/2}e^{-V/2}f$ gives, on a verified core,

$$H=-WLW^{-1}=-\Delta+\tfrac14|\nabla V|^2-\tfrac12\Delta V
=N+\tfrac12x\cdot\nabla\Phi+\tfrac14|\nabla\Phi|^2-\tfrac12\Delta\Phi,$$

where $N=-\Delta+|x|^2/4-d/2$. The earlier expression containing only derivatives of
$\Phi$ omits the Gaussian prior and cross term. For nonidentity covariance first prove
the whitening/preconditioning transformation, with its domains and constants.
`N + polyDrift Phi` is not automatically this self-adjoint transformed generator.

A Hessian criterion is $\nabla^2V\ge\kappa I$, $\kappa>0$, with the usual diffusion
assumptions, not an unexplained `Hess Phi` criterion for every discrete pCNL kernel.
If the target is nonconvex, state another justified Poincare estimate. A diffusion
gap gives heat-flow decay; finite-step MH or unadjusted convergence needs a separate
discretization/operator comparison with a quantitative error.

Tests of the formula should include $\Phi=0$, a linear potential (shifted Gaussian,
same diffusion gap), and $\Phi=\eta|x|^2/2$ with $\eta>-1$ (gap $1+\eta$).
Build polynomial matrix elements using `polyMul_mul`, `polyMul_derivative`,
`polyDrift_eq_hopWords`, the band and letter-norm lemmas, but check symmetry of the
**transformed** operator rather than assigning that property to a drift by its name.

Under a Gaussian-chaos isometry, $L^2(\mu_0)$ has a symmetric-Fock representation and
the free OU operator is its number operator. The manuscript's **outer** nested enclosure
of a chosen inner $h$ is another construction:
$H_{out}=d\Gamma(h)=\sum h_{ij}C^\dagger(e_i)A(e_j)$.
Prove the isometry, matrix elements, core transport and restriction to the one-outer-
particle sector before using it for the original chain. Outer quadraticity retains the
inner interactions; it does not diagonalize the posterior operator.

In particular the inner equilibrium has energy zero. Its occupation in an outer
one-particle sector is different from the outer vacuum; arbitrary copies give additional
zero-energy outer states. A gap above the full kernel is not isolation of the outer
vacuum. Do not add $\mu N_{out}$ or silently discard inner equilibrium states to claim
the original chain mixes. Also $d\Gamma(B^2)\ne d\Gamma(B)^2$ in general.

**Acceptance:** proposed `LangevinGroundTransform.lean` with operator/core identity,
correct Gaussian normalization, self-adjoint realization and a named target gap input.
The optional nested lift should state exactly which sector recovers the MCMC problem.

### P5 — make Hashimoto approximation and gap certification separate gates

For a verified positive self-adjoint $H$, use the paper's generator $A=-H$ and bounded
$X_\gamma=(\gamma I+H)^{-1}$ with $\|X_\gamma\|\le1/\gamma$.
Definition 2.4 requires admissibility of $f_\gamma(z)=f(\gamma-z^{-1})$ on the
resolvent's numerical range. Theorem 4.1 additionally needs its projected-matrix
invertibility, real shift schedule $\gamma_j=N_s-sj>0$, and $m<N_s/s$:

$$\|\phi_k(A)v-u_m\|\le2C\|v\|e^{-sm}
\inf_{r\in\mathcal R^{SIRK}_{m-1}}\|f_{k,N_s}-r\|_{\infty,\Sigma}.$$

Keep the approximation factor and finite shift budget. Complex-shift Lean results and
the book's inversion-free polynomial shortcut require their own equivalence hypotheses;
they are not automatically this rational approximation theorem.
For a discrete reversible chain, $H=I-P$ is positive but $e^{-t(I-P)}$ is a
Poissonized chain, not $P^m$. Its decay does not control eigenvalues of $P$ near $-1$;
use lazification or a separate negative-spectrum bound.

Follow softmodes S3: certify the **full** residual, including the omitted basis tail;
distinguish compressed resolvent from inverse compressed Hamiltonian; propagate solve,
rounding, quadrature and operator-approximation errors. A solve defect $r$ yields
inverse-action error at most $\|r\|/\gamma$. Reference eigenvalues and small Ritz
residuals alone do not exclude unseen modes near zero. Deflation requires the actual
ground projection, and Temple separation must be justified independently.

A finite-degree gap needs a uniform tail/coercivity and coupling estimate before it is
a full-operator gap. `ChapterSirkDiffusiveDecay.isCoercive_compress` preserves supplied
coercivity; it does not discover it. Strong resolvent convergence alone or convergence
of each displayed matrix entry does not complete this exclusion.

**Acceptance:** a certificate listing operator, measure, ground sector, cutoff, tail
estimate, absolute/one-sided gap, and the complete error budget. Separate the certified
mathematical model from the floating-point Rust transition. Empirical diagnostics still
check whether that model and its claimed assumptions describe the run.

### P6 — bind the formal result to ngpt experiments without changing the target

Use ngpt §6.5.9's exact cap-law measurements to select **candidate** ranks and radii,
not to assert a theorem about the number of informative directions. Local curvature,
random-ray contrasts and high ESS on observed prior draws do not establish a global
posterior-mass exclusion. The crate plan distinguishes a frozen-complement subspace
posterior from a full posterior sampled with informed proposals; keep that distinction
in the Lean contract. Data-dependent anchors/priors, temperature and cap conditioning
change the statistical target and must appear in the statement.

Carry ngpt §3.2's epsilon and architecture-domain hypotheses explicitly. Exact scale
invariance and tangent-gradient identities do not automatically apply to epsilon-
regularized tensors or stopped-gradient norm calculations. In
`BayesianTransformer/Probability/GradientNoise.lean`,
`sg_pcnl_noise_covariance_bound` is a deterministic norm ceiling for an assumed estimator;
`sg_pcnl_noise_trace_bound` gives a finite-distribution trace ceiling. Neither proves
unbiasedness of the actual loader, a sharp $1/B$ variance law or posterior invariance.
The architecture proof's operator-norm normalization/domain also needs a bridge to the
Rust Frobenius-normalized implementation.

For an annealed schedule use its **actual** floored/clamped steps. The ideal power law
with $1/4<\kappa\le1/2$ satisfies the stated sums on $\beta_t^2$ and $\beta_t^4$;
a positive floor eventually changes those sums. Even if each kernel shares a target,
product contraction needs a bound such as $\prod_t(1-\gamma_t)$ and its accumulated
gap. If invariant laws differ, add a proved bias/perturbation term instead. A cyclical
schedule requires another analysis, and scalar ESS/Rhat does not certify any of these.

For ngpt §9's chain readout, prove predictive precision separately from posterior
mixing and model quality. Finite-mixture Brier inflation is `tr Cov/m` for independent
draws; correlated stationary chains need the full autocovariance sum, and nonstationary
draws also have bias. Parameter wandering, a stable Gaussian shell, or finite gradient
noise does not by itself imply useful predictions or calibrated decisions.

**Acceptance:** a proposed `ImplementedKernelBridge.lean` hypothesis list mirrored by
crate R0–R3 tests and manifests. Formal sampling statements stay conditional until those
data/gradient/transition identities and the target-specific gap are supplied.

### Executable proof packets

All declarations in this subsection are **proposed targets**, not completed theorems.
They are specifications for the Lean specialist and the crate's R0–R3 work. Implement
them as small modules with explicit probability, integrability and domain assumptions;
do not introduce axioms to fill the missing identifications.

#### T0 — original specification, now implemented for the scalar Gaussian reference

The pinned Mathlib already supplies `ProbabilityTheory.Kernel`, `IsMarkovKernel`,
`Kernel.Invariant`, `Kernel.IsReversible` and `Kernel.IsReversible.invariant` in
`Mathlib/Probability/Kernel/Invariance.lean`. Reuse these definitions. Reversibility is
equality of the two setwise flows; invariance is `pi.bind K = pi`. A second bespoke
stationarity predicate would create an unnecessary translation obligation.

For a probability measure `pi`, first define the integral action on bounded measurable
test functions. Prove Jensen's estimate and integrate against the invariant measure:

$$|Pf(x)|^2\le P(|f|^2)(x),\qquad
\int|Pf|^2d\pi\le\int|f|^2d\pi.$$

Then descend to almost-everywhere equivalence classes and extend to `Lp complex 2 pi`.
This must prove that changing a representative does not change the resulting `L2` class;
writing the Bochner integral for an arbitrary representative is not sufficient. Establish
`P 1 = 1`, preservation of the mean, and the integral duality identifying density
evolution with the adjoint. Derive self-adjointness from detailed balance on a dense
test class and continuity. Complete the product-Gaussian kernel instance before any
posterior or outer-Fock lift.

**Current reuse.** `KernelContract.lean`, `GaussianKernelBridge.lean` and
`LpKernelOperator.lean` now supply the scalar reference construction.
Instantiate the chosen nonconstant-likelihood kernel and its density transport. Any finite-state tests should use the
same observable/density orientation. `ChapterAttentionMarkov`'s stochastic-matrix
contraction is a useful finite-state check, but an attention-position kernel is not the
parameter-space sampling kernel.

**Receiver audit:** `ConvergenceTheorem.pcnl_mcmc_geometric_convergence` accepts a
density-decay bound and only `gamma < 1`; the wrapper must additionally require
`0 < gamma`. Handle `gamma = 1` separately if needed. Its `tvDist` uses `toReal` on
measure values, so retain probability/finite-measure instances for every `nu_m` when
identifying that expression with standard total variation. Prove normalization and
nonnegativity from kernel pushforward; do not merely assume unrelated functions `d_m`
have the desired decay. These bridges make P2 an MCMC theorem rather than a theorem
about an arbitrary sequence of densities.

#### T1 — exact Gaussian targets that distinguish a gap from posterior accuracy

Use the scalar whitened prior `N(0,1)` and
$\Phi(x)=\kappa x^2/2-bx$ with $\kappa>-1$. The intended posterior is

$$\pi=\mathcal N\left(\frac{b}{1+\kappa},\frac1{1+\kappa}\right).$$

For the full-gradient unadjusted update in this crate's coefficient convention, fix
$0<\beta\le1$, set $\rho=\sqrt{1-\beta^2}$, $h=\beta^2/2$, and obtain

$$x_{t+1}=a x_t+h b+\beta\xi_t,\qquad
a=\rho-h\kappa,\quad\xi_t\sim\mathcal N(0,1).$$

When $|a|<1$, its invariant distribution is exactly

$$\pi_\beta=\mathcal N\left(m_\beta,s_\beta^2\right),\qquad
m_\beta=\frac{h b}{1-a},\quad s_\beta^2=\frac{\beta^2}{1-a^2}.$$

This is the first canary: the chain has a Hermite absolute gap `1-|a|` in
`L2(pi_beta)` while generally sampling a law different from `pi`. Even the linear
case $\kappa=0$ gives $m_\beta=b(1+\rho)/2$, not $b$, at finite step.
For fixed $\kappa,b$, the mean and variance errors vanish as $O(\beta^2)$ as
$\beta\to0$; prove constants/ranges instead of repeating a generic $O(\beta)$ claim.
Also include a parameter cell with $\kappa>-1$ but $|a|\ge1$: a normalizable
target does not imply stability of an unadjusted discretization.

For a simple hand-check, take `beta = 0.6`, hence `rho = 0.8`, `h = 0.18`, and `b = 1`.
At `kappa = 0` the invariant mean is `0.9` instead of `1`, although the invariant
variance is exactly `1`. At `kappa = 11` the intended posterior still exists but
`a = -1.18`, so the update is unstable. These cells detect target/bias conflation and
the erroneous inference that a prior-preserving noise term stabilizes every drift.

For an independent Gaussian gradient error $\zeta_t\sim N(0,v)$, replace the
innovation by $\beta\xi_t-h\zeta_t$. The invariant mean is unchanged and its
variance is $(\beta^2+h^2v)/(1-a^2)$. This isolates mini-batch-noise inflation from
drift discretization bias. For non-Gaussian independent errors only the corresponding
moment formulas follow; do not call the invariant law Gaussian. State independence
from the current state, which a real state-dependent minibatch oracle need not satisfy.

**Deliverable:** proposed `GaussianARBenchmark.lean` with stationary-law identities,
stability conditions, Hermite contraction for Gaussian innovations, and explicit bias
formulas; corresponding crate tests compare moments and projected gradients at matched
coefficients. Choose analytic tolerances before simulation. Do not tune the intended
posterior parameters to the measured stationary law after the fact.

#### T2 — a genuine dimension-robust informed-subspace benchmark

For `P >= r >= 1`, split standard Gaussian coordinates as `(z,q)` with `r` informed
coordinates and `P-r` uninformed coordinates. Set
$\Phi(z,q)=\tfrac12 z^T\Lambda z-b^Tz$, with diagonal
$\Lambda=\operatorname{diag}(\lambda_i)$ and $\lambda_i>-1$.
Then `pi = pi_z tensor N(0,I_(P-r))`, where
$\pi_z=N((I+\Lambda)^{-1}b,(I+\Lambda)^{-1})$.

Construct a **posterior-aware Gaussian reference kernel** by whitening with these known
posterior moments and applying independent Mehler steps with factors `rho_z` and
`rho_q`. This is an exact reference kernel, not a claim that prior-based MH-pCNL has
that form. For nonempty blocks and `0 <= rho_z,rho_q < 1`, tensorization gives the
absolute gap `1-max(rho_z,rho_q)`, independent of the number of uninformed coordinates.
For an empty complement use only `rho_z`. Verify the full law, not just its restriction
to the informed coordinates. Frozen-complement sampling of `pi_z` is a different model.

Hold `r`, `Lambda`, `b` and the two factors fixed while varying `P`. This creates the
controlled dimension family that the neural experiments currently lack. A dimension-free
operator gap still does not make the warm-start prefactor dimension free. For example,
in the scalar centred case the prior-to-posterior density ratio fails to lie in
`L2(pi)` when `kappa >= 1`; use an explicitly justified warm distribution instead.

**Deliverable:** proposed `GaussianSubspaceBenchmark.lean` with product measure, chaos
isometry, exact invariant law and tensor norm bound, followed by a test of the crate's
restricted and full-target arms. Only after this benchmark passes should the measured
cap budget select ranks for a nonquadratic transformer experiment.

#### T3 — turn P3's bounded-oscillation comparison into a short proof chain

Work first with a prior-reversible proposal `K0` and a density satisfying
$0<q_-\le q\le q_+<\infty$ almost everywhere. Let
$\mathcal E_K(f)=\tfrac12\int\pi(dx)K(x,dy)|f(y)-f(x)|^2$.
For the MH correction of **this** proposal, the detailed-balance measure identity in
P3 gives

$$\mathcal E_{MH,\pi}(f)\ge q_-\mathcal E_{K0,\mu_0}(f),\qquad
\operatorname{Var}_\pi f\le q_+\operatorname{Var}_{\mu_0}f.$$

Prove the variance inequality using its infimum over constant centres; a `pi`-centred
function need not be `mu0`-centred. Thus a prior Poincare gap `g0` transfers as
`g_pi >= (q_minus/q_plus) g0`. With `osc Phi <= B`, use
`q_plus/q_minus <= exp B`, then lazify for the absolute contraction. This proof needs
no assertion that the two measures share the same mean-zero subspace.

**Deliverable:** lemmas for density bounds, variance comparison, MH Dirichlet comparison
and lazy absolute contraction, ending in the warm-start TV theorem of T0/P2. The output
is an exact MH-pCN benchmark with a possibly conservative constant. Extending to a
drifted proposal requires a new comparison of its flow measure, not a change of name.

#### T4 — specify a full-space spectral certificate before finite truncation

On the true mean-zero space use `H = I-P_lazy`, with the equilibrium vector already
removed. Split that space orthogonally into a retained subspace and its complement.
For bounded `H`, write its blocks as `A, B*, B, D`; for an unbounded diffusion
generator state the corresponding common form-domain and cross-form bounds instead.
Require verified constants

$$A\ge\alpha I,\qquad D\ge\delta I,\qquad\|B\|\le c,\qquad
\alpha>0,\quad\delta>0,\quad c^2<\alpha\delta.$$

Then the block estimate supplies the explicit positive full-space bound

$$g_{cert}=\frac{\alpha+\delta-
\sqrt{(\alpha-\delta)^2+4c^2}}2>0.$$

Enclose the retained block, tail and coupling separately; use outward error bounds in
all three inputs. For pure Gaussian pCN, chaos degrees above `M` give the exact tail
bound `1-rho^(M+1)` for `I-P0`, with zero coupling. For an interacting MH kernel
neither finite band nor zero coupling follows from the polynomial diffusion expansion.
The retained basis must be centred/orthonormal for the **target** measure, or transported
with its verified Gram matrix and ground projection.

This supplies a concrete softmodes-style tail/coupling route. When these block bounds
are proved, no Temple argument is needed to manufacture a separation that is already
contained in them. Hashimoto approximation can help compute operator actions; it does
not replace the tail estimate. Reject a certificate with an unknown tail, omitted
coupling, or nonpositive `g_cert` rather than reporting a finite-matrix gap as full-space.

**Deliverable:** proposed `MarkovGapCertificate.lean` with the block inequality and a
certificate record containing the target/kernel revision, equilibrium projection,
cutoff, `alpha/delta/c` enclosures, all approximation errors and the resulting rate.
Use the exact Gaussian case to test the record end to end before a nonpolynomial model.

#### T5 — connect an operator gap to predictive precision and approximate updates

For a stationary chain with absolute contraction factor `r=1-gamma`, and a centred
square-integrable vector prediction `p-p_bar`, prove the covariance estimate
$|\operatorname{Tr}\Gamma_k|\le r^k\operatorname{Tr}\Gamma_0$. It yields

$$E\|\widehat p_m-\bar p\|^2
\le\frac{\operatorname{Tr}\Gamma_0}{m}\frac{1+r}{1-r}
=\frac{\operatorname{Tr}\Gamma_0}{m}\frac{2-\gamma}{\gamma}.$$

Use this in ngpt's correlated Brier calculation, stating stationarity and finite second
moments. Do not infer calibration of `p_bar` or superiority to an optimizer: the bound
only controls Monte Carlo error for the specified target. A useful posterior and a
precisely computed weak posterior remain distinct outcomes.

For approximate dynamics on the same density-ratio space, define the residual explicitly:
$e_t=g_t-1$, $e_{t+1}=P^*e_t+R_t$. If `||R_t||_2 <= epsilon_t` and `P*`
contracts mean-zero vectors by `r`, induction gives

$$\|e_m\|_2\le r^m\|e_0\|_2+
\sum_{j=0}^{m-1}r^{m-1-j}\varepsilon_j.$$

For constant residual ceiling `epsilon`, the second term is at most `epsilon/gamma`.
State how the actual approximate kernel supplies that residual and preserves probability;
a minibatch covariance ceiling alone does not bound it. This provides a precise location
for discretization, biased gradients and numerical errors, rather than claiming that
annealing or unconditional acceptance erases them. Extend to inhomogeneous reference
factors only with their product bound and explicit target-change terms.

**Deliverable:** proposed `PredictiveErrorFromGap.lean` and `ApproximateKernelError.lean`,
with scalar Gaussian checks from T1. Couple these to predictive MCSE/bias reports in
crate R2–R3, not to loss-only ESS or unvalidated radial-shell diagnostics.

### Lean reuse ledger and execution order

All paths in this ledger are under `BookProof/MCMC/` unless stated otherwise.

| Existing result | Status within its model | Missing bridge |
|---|---|---|
| `MehlerEigenfunction.mehlerOp_physHermite` | U: 1D Gaussian identity | Product `L2` operator |
| `GegenbauerEigenvalue.pcnZonalEigen_tendsto` | U: quotient limit | Sphere operator/tail |
| `UnadjustedPCNGap.pcn_gap_uniform` | U: defined coefficient-form bound | Product-kernel identification in the chosen dimension |
| `FockLangevinOperator.polyMul_mul` | U: polynomial ladder algebra | Posterior transform |
| `FockLangevinOperator.polyDrift_band` | U: polynomial core band | Nonpolynomial/error bound |
| `FockLangevinOperator.driftFormBound_holds` | U: constant drift bound | Actual symmetric form |
| `GeometricErgodicity.norm_iterate_sub_invariant_le` | U: decay from gap | Concrete gap |
| `ConvergenceTheorem.tvDist_le_half_l2` | U: density-ratio TV bound | Kernel density evolution |
| `BayesianTransformer/` | Geometry/noise source statements | Local compile/model audit |

Reuse the completed scalar T0 operator and T1 Gaussian AR benchmarks for T2 and T3.
The target-specific product and MH comparisons still require proofs. T4 implements P5 only after its
tail and coupling hypotheses are available. T5 connects the proof to P6 and the crate.
P4 remains a separate diffusion/Fock branch, with its ground-transform identity required
before reusing polynomial band estimates. Preserve the historical notes below, but use
this packet order rather than their old “Module 3 is the sole remaining blocker” claim.

| Review gate | Artifact | Failure interpretation |
|---|---|---|
| T0 | Actual reversible kernel and `L2` density action | Representation still unconnected |
| T1 | Exact stationary moments and finite-step bias | Kernel accuracy/stability failure |
| T2 | Controlled rank/complement tensor example | Dimension claim lacks a reference |
| T3 | Density/variance/Dirichlet comparison to TV | Target gap remains an assumption |
| T4 | Positive full-space block certificate | Tail/coupling exclusion missing |
| T5 | Predictive variance and residual budget | Precision/bias claim remains empirical |

For later Lean changes use the pinned local toolchain, build the affected MCMC modules
and audit binders/axioms. Audit the `BayesianTransformer` target separately rather than
inheriting prose compile claims. Tests should include the three analytic diffusion
benchmarks, Gaussian pCN moments, negative-spectrum/lazy examples and density-ratio
normalization. Documentation checks for this revision are relative links, whitespace and
doc-index freshness. No numerical or Lean result is newly claimed by editing this plan.

## Historical architecture and implementation notes

The revised work order above governs every “DONE”, convergence, symmetry and gap claim
below. In particular the spherical/Gaussian identification, KLMN inference, omitted
Gaussian potential, wavefunction evolution and general unadjusted-bias claims are
superseded by P0–P6. The new polynomial and constant-coefficient Lean lemmas remain
useful within their actual types; their existence does not discharge those bridges.

The original proposal sought a linear spectral formulation of the **pCNL MCMC convergence
theorem** using a **nested Fock-space representation**.

In this setting, the MCMC transition kernel is treated as a **self-adjoint/normal linear operator** acting on a Hilbert space of densities [1.1]. The finite-dimensional spherical harmonics (Gegenbauer polynomials) diagonalize the base diffusion, and their scaling limit yields the Fock-space number states (Hermite polynomials) as verified in *Timepiece* (`PhysHSGaussian`) [1.1].

---

### The Mathematical Architecture

```
 Finite Dimension d = α + 1 (S^{d-1})             Infinite Dimension (Fock Space S^∞)
 ────────────────────────────────────             ───────────────────────────────────
 Spherical Laplace–Beltrami Δ_{S^{d-1}}   ──────►   Ornstein–Uhlenbeck / Number Op N
                  │                                                  │
 Diagonalized by Gegenbauer C_n^{(λ)}     ──────►   Diagonalized by Hermite H_n / n!
 (PhysHSGaussian.gegenbauer)                      (PhysHSGaussian.physHermite)
                  │                                                  │
 Unadjusted pCN Spectrum: Λ_n^{(d)} → ρ^n ──────►   Fock Semigroup: e^{-t N}
                  │                                                  │
 Perturbation by Langevin Drift / Target ──────►   Linear Perturbation on Nested Fock
                  │                                                  │
 Certified Finite-d Spectral Gap γ_d      ──────►   Continuum Spectral Gap γ_∞ > 0
                  │                                                  │
                  └────────► MCMC Exponential Convergence ◄──────────┘
                              ‖P^m ν₀ - ν_∞‖ ≤ C (1 - γ)^m
```

---

### 1. The Diagonal Base: Gegenbauer at Finite $d$ and Hermite at $\infty$

#### A. Finite Dimension: The Hyperspherical Harmonic Decomposition
In any actual computer implementation, pCN operates on a large but finite number of coordinates $d = \alpha + 1$ (points on the hypersphere $S^{d-1}$) [1.1].
* The unadjusted pCN step $v = \rho u + \sqrt{1 - \rho^2}\, \xi$, with $\xi$ uniform on the unit sphere of $u^{\perp}$, is the isotropic rotation kernel on $S^{d-1}$ [1.1]: it commutes with $O(d)$ and preserves the uniform measure $d\sigma_{d-1}$.
* Because it commutes with the orthogonal group $O(d)$, **Schur’s lemma** forces the step to act on each space of hyperspherical harmonics by a single scalar.  The step is a *zonal* (convolution) kernel, so those scalars are fixed by the **zonal** harmonics alone — the ones that see a single coordinate projection $\langle y, e\rangle$.
* The zonal harmonic of degree $n$ is the **Gegenbauer polynomial** $C_n^{(\lambda)}$, with the degree parameter determined by the dimension,
  $$\lambda = \frac{d - 2}{2} = \frac{\alpha - 1}{2},$$
  orthogonal with respect to the weight $(1 - x^2)^{\lambda - 1/2} = (1 - x^2)^{(d-3)/2}$ (PDF Ch. 4.11, 24.5) [1.1].  This parameter is genuinely dimension-dependent: on $S^2$ ($d = 3$) it is the Legendre case $\lambda = 1/2$.  (Writing the exponent as $\alpha/2 = (d-1)/2$ is off by $1/2$ and would give $\lambda = 1$ instead of $\lambda = 1/2$ at $d = 3$; the eigenvalue below is not invariant under that relabelling.)
* **The eigenvalue is the zonal value at $\rho$.**  One step is the average over the sphere $\{y : \langle y, u\rangle = \rho\}$ — centre $\rho u$, radius $\sqrt{1 - \rho^2}$.  On the zonal harmonic $y \mapsto C_n^{(\lambda)}(\langle y, e\rangle)$ that average is the zonal addition theorem, and it carries the harmonic to itself with the factor the zonal function takes where the step's centre sits:
  $$P_0^{(d)} C_n^{(\lambda)}\big(\langle \cdot, e\rangle\big) = \Lambda_n^{(d)} \cdot C_n^{(\lambda)}\big(\langle \cdot, e\rangle\big), \qquad \Lambda_n^{(d)} = \frac{C_n^{(\lambda)}(\rho)}{C_n^{(\lambda)}(1)}$$
  (`BookProof.MCMC.pcnZonalEigen`, `BookProof/MCMC/GegenbauerEigenvalue.lean`).  **The finite-$d$ spectrum is $\Lambda_n^{(d)}$ — not $\rho^n$.**  The addition theorem is the one ingredient not in the corpus (§4 status); the eigenvalue `pcnZonalEigen`, its exact values below, and its limit are what is formalised.
* The spectrum, exactly (no `sorry`):
  - $\Lambda_0 = 1$ (`pcnZonalEigen_zero`): the uniform measure is invariant;
  - $\Lambda_1 = \rho$ **at every $d$** (`pcnZonalEigen_one`, for $\lambda \neq 0$ — the normalisation $C_n^{(\lambda)}(1)$ degenerates at $d = 2$): the first excited level is the Euclidean factor of the step, so the naive guess is exactly right here;
  - $\Lambda_2 = \dfrac{2\lambda(\lambda+1)\rho^2 - \lambda}{2\lambda(\lambda+1) - \lambda} = \dfrac{2(\lambda+1)\rho^2 - 1}{2\lambda + 1}$ (`pcnZonalEigen_two`), which is $\dfrac{3\rho^2 - 1}{2}$ on $S^2$ and equals $-\tfrac{1}{8}$ at $\rho = \tfrac{1}{2}$, while $\rho^2 = \tfrac{1}{4}$ (`pcnZonalEigen_two_ne_pow_two`).
* **$\rho^n$ is the $d \to \infty$ limit, not a finite-$d$ identity**: $\Lambda_n^{(d)} \to \rho^n$ (`pcnZonalEigen_tendsto`), through $\lambda^{-n} C_n^{(\lambda)}(x) \to (2x)^n / n!$ (`gegenbauer_div_pow_tendsto`).  That limit is §1.B, and at $d = \infty$ it is exact rather than asymptotic (`MehlerEigenfunction.mehlerOp_physHermite`).
* **The gap this leaves.**  The unadjusted gap is
  $$\operatorname{gap}\big(P_0^{(d)}\big) = 1 - \sup_{n \ge 1} \big|\Lambda_n^{(d)}\big|,$$
  whose degree-one contribution is $1 - \Lambda_1^{(d)} = 1 - \rho = 1 - \sqrt{1 - \beta^2} \approx \tfrac{1}{2}\beta^2$.  Two consequences of the formula above.  First, the higher levels are **not** smaller in modulus than the first — on $S^2$, $|\Lambda_2| = |3\rho^2 - 1|/2$ exceeds $\rho$ exactly when $\rho < 1/3$ — so the finite-$d$ gap is *strictly smaller* than $1 - \rho$.  Second, and unlike $\Lambda_1 = \rho$, the higher eigenvalues **do depend on $d$**.  So $1 - \rho$, and the gap used downstream, are statements about the limit spectrum $\rho^n$: they are what `BookProof.MCMC.UnadjustedPCNGap.pcn_gap_uniform` certifies for the Fock weight $\rho^{2N}$, and that constancy in $d$ is precisely what makes the $d \to \infty$ step of §1.B meaningful.

#### B. The Infinite-Dimensional Limit via `PhysHSGaussian`
As the number of modes $d \to \infty$ ($\alpha \to \infty$), *Timepiece* has already formalized the exact scaling limit in Lean 4 [1.1]:
1. **Weight Convergence:**
   $$\lim_{\alpha \to \infty} \left(1 - \frac{x^2}{\alpha}\right)^{(\alpha-1)/2} = e^{-x^2/2}$$
   (`BookProof.PhysHSGaussian.weight_tendsto_gaussian`) [1.1].
2. **Polynomial Convergence:**
   $$\lim_{\alpha \to \infty} \left(\frac{\alpha}{2}\right)^{-n/2} C_n^{(\alpha/2)}\left(\sqrt{\frac{2}{\alpha}} x\right) = \frac{H_n(x)}{n!}$$
   (`BookProof.PhysHSGaussian.gegenbauerScaled_tendsto_hermite`) [1.1].
3. **Operator Limit:**
   The spherical generator $\Delta_{S^{d-1}}$ converges strongly to the **Fock number operator** $N = \sum a_k^\dagger a_k$, and the base pCN operator converges to the free second-quantized contraction semigroup:
   $$P_0^{(\infty)} = \rho^N = e^{-t N}$$
   which is completely diagonalized by the multi-mode Hermite basis (`hermiteMvBasis`) [1.1].

---

### 2. Formulating pCNL as a Linear Perturbation in Nested Fock Space

The full pCNL algorithm modifies the base diffusion by adding the Langevin drift derived from the target potential $\Phi(u)$ and a Metropolis acceptance filter [1.1].

Instead of treating this as a non-linear trajectory, *Timepiece* allows us to express the **entire transition operator $P_{\text{pCNL}}$ as a linear matrix operator** on the Fock space:

1. **The State Space:**
   Represent probability densities as vectors in the Hilbert space $L^2(\mu_{\text{Mehler}})$ [1.1]. The Hermite states $|n\rangle$ (or finite-dimensional Gegenbauer states $|n\rangle_d$) form an orthonormal basis [1.1].
2. **The Linear Expansion:**
   The full pCNL operator splits into three linear components:
   $$P_{\text{pCNL}} = P_0 + K_{\text{drift}} + K_{\text{reject}}$$
   * $P_0$ is diagonal: $\langle m | P_0 | n \rangle = \rho^n \delta_{mn}$.
   * $K_{\text{drift}}$ represents the gradient drift $-\frac{\beta^2}{2} \nabla \Phi$. In the Hermite basis, $\nabla \Phi(x)$ is a polynomial operator; using the canonical creation/annihilation relations ($a, a^\dagger$), it acts as a **finite-band hopping matrix** (PDF Ch. 33.1, `ChapterCarlemanGeneralHop`) [1.1]:
     $$x_j = \frac{a_j + a_j^\dagger}{\sqrt{2}}, \quad \partial_j = \frac{a_j - a_j^\dagger}{\sqrt{2}}$$
   * $K_{\text{reject}}$ accounts for the Metropolis acceptance step $\alpha(u, v) = \min(1, \dots)$.
3. **The Symmetrized Generator:**
   Under the ground-state transformation $\psi = \sqrt{\pi_{\text{target}}} f$, the continuous-time limit of $P_{\text{pCNL}}$ becomes a **self-adjoint Schrödinger operator**:
   $$H_{\text{pCNL}} = N_{\text{Fock}} + V_{\text{eff}}(a, a^\dagger)$$
   where $V_{\text{eff}}$ is expressed directly in the ladder operators of the nested Fock space [1.1].

---

### 3. The MCMC Convergence Theorem via Spectral Decomposition

With $P_{\text{pCNL}}$ formulated as a self-adjoint contraction on $L^2(\pi)$, the MCMC convergence theorem becomes an exact corollary of spectral theory:

> **Scope of the word "self-adjoint".**  This requires a kernel reversible with respect to $\pi$:
> true for the Metropolis-filtered pCNL (detailed balance is enforced by the filter) and for the
> pure pCN step at *every* $\beta$ (the Gaussian prior is exactly invariant), but **not** for the
> unadjusted SG-pCNL chain, whose invariant measure is $\pi$ only up to $O(\beta)$.  Everything
> below is therefore a fixed-$\beta$ statement about the kernel's own invariant measure; the
> annealed version used in the experiments is a separate theorem, and is where the schedule
> correction of the review note at the end of this document applies.

#### A. Spectral Resolution
By the spectral theorem for self-adjoint operators (formalized in `BookProof.ChapterSpectralMultiplication`) [1.1]:
$$P_{\text{pCNL}} = |\Psi_0\rangle\langle \Psi_0| + \int_{-1}^{1 - \gamma} \lambda \, dE(\lambda)$$
* $\Psi_0 = \sqrt{\pi_{\text{target}}}$ is the unique invariant ground state with eigenvalue $\lambda_0 = 1$.
* The spectral gap is:
  $$\gamma = 1 - \sup \{ |\lambda| : \lambda \in \sigma(P_{\text{pCNL}}), \; \lambda \ne 1 \} > 0$$

#### B. The Complete Linear Convergence Proof
For any initial probability distribution $p_0$ whose wave-function is $\Psi_{\text{init}} = \sum_{k=0}^\infty c_k |k\rangle$:
$$P_{\text{pCNL}}^m \Psi_{\text{init}} = c_0 \Psi_0 + \sum_{k=1}^\infty \lambda_k^m c_k |k\rangle$$
Subtracting the target equilibrium distribution $\Psi_0$ (where $c_0 = 1$ by normalization):
$$\|P_{\text{pCNL}}^m \Psi_{\text{init}} - \Psi_0\|^2 = \sum_{k=1}^\infty |\lambda_k|^{2m} |c_k|^2 \le (1 - \gamma)^{2m} \sum_{k=1}^\infty |c_k|^2 \le (1 - \gamma)^{2m} \|\Psi_{\text{init}}\|^2$$
By the Born-to-variation bound, the total variation distance satisfies:
$$\|\mathcal{P}^m(u_0, \cdot) - \pi_{\text{target}}\|_{\text{TV}} \le C(u_0) (1 - \gamma)^m = C(u_0) e^{-m \log\left(\frac{1}{1-\gamma}\right)}$$
**Convergence is established as an expansion in the complete basis of Fock/Gegenbauer modes.**

---

### 4. Research & Formalization Plan for Lean 4

```
[Module 1: Gegenbauer Spectrum of Spherical pCN]
Prove: P₀^{(d)} C_n^{(λ)} = Λ_n^{(d)} C_n^{(λ)} on S^{d-1},  λ = (d-2)/2
                         │
                         ▼
[Module 2: Scaled Limit to Fock Space Semigroup]
Connect Gegenbauer eigenvalues to Fock number states using:
PhysHSGaussian.gegenbauerScaled_tendsto_hermite
                         │
                         ▼
[Module 3: Ladder-Operator Representation of pCNL Drift]
Expand Langevin drift as a polynomial in (a, a†) on the Hermite core
using BookProof.ChapterCarlemanGeneralHop
                         │
                         ▼
[Module 4: Coercivity and Spectral Gap Certification]
Apply BookProof.ChapterSirkDiffusiveDecay.isCoercive_compress
to certify that the gap γ_d ≥ γ_min > 0 uniformly in d
                         │
                         ▼
[Module 5: Spectral MCMC Convergence Theorem]
Deduce geometric ergodicity in total variation from the operator gap
```

#### Detailed Milestone Targets in `BookProof`

* **Milestone 1 (`BookProof/MCMC/GegenbauerEigenvalue.lean`):**
  Formalize the action of the spherical convolution operator on the Gegenbauer basis, with the
  degree parameter `λ = (d − 2)/2` fixed by the dimension.  The eigenvalue is the Gegenbauer
  quotient at `ρ`, i.e. `Λ_n^{(d)}` (§1.A) — not `ρ^n`:
  ```lean
  theorem pcn_gegenbauer_eigenvalue (d : ℕ) (n : ℕ) (ρ : ℝ) :
    sphericalMarkovStep d ρ (gegenbauer n ((d - 2) / 2)) =
      pcnZonalEigen n ((d - 2) / 2) ρ • (gegenbauer n ((d - 2) / 2))
  ```
  (`pcnZonalEigen n lam ρ` in `BookProof.MCMC.GegenbauerEigenvalue`; the `ρ^n` form is the
  `d → ∞` limit of this — `pcnZonalEigen_tendsto` — not a finite-`d` identity.)
* **Milestone 2 (`BookProof/MCMC/GegenbauerToHermiteLimit.lean`):**
  Prove that the finite-dimensional transition matrix elements converge to the Fock matrix elements:
  ```lean
  theorem pcn_matrix_elements_tendsto_fock (m n : ℕ) :
    Tendsto (fun d => pcnGegenbauerMatrix d m n) atTop (𝓝 (fockNumberMatrix m n))
  ```
* **Milestone 3 (`BookProof/MCMC/FockLangevinOperator.lean`):**
  Represent the Langevin drift operator on the Hermite core using the creation and annihilation operators `ccr_annA_creA` [1.1]:
  ```lean
  def pcnlHamiltonian (V : Polynomial ℝ) : Operator (ℓ²(ℕ)) :=
    numberOp + polynomialDrift (creOp + annOp)
  ```
* **Milestone 4 (`BookProof/MCMC/CertifiedMCMCGap.lean`):**
  Use `ChapterSirkDiffusiveDecay` [1.1] to prove that coercivity of the Hamiltonian ensures exponential decay:
  ```lean
  theorem pcnl_spectral_gap_positive (d : ℕ) (V : AdmissiblePotential) :
    ∃ (γ : ℝ), γ > 0 ∧ ∀ ψ ⊥ groundState, ⟪ψ, pcnlOperator ψ⟫ ≤ (1 - γ) * ‖ψ‖²
  ```
* **Milestone 5 (`BookProof/MCMC/ConvergenceTheorem.lean`):**
  Package the final convergence theorem:
  ```lean
  theorem pcnl_mcmc_geometric_convergence (p₀ : ProbabilityDensity) :
    ∃ (C : ℝ) (γ : ℝ), γ > 0 ∧
    ∀ (m : ℕ), totalVariation (iterateMCMC m p₀) targetDensity ≤ C * (1 - γ)^m
  ```

##### Module 3's missing theorem, stated: the `ε`-regularized relative form bound for `K_drift`

The status notes below record "the relative form bound that makes `K_drift` a bounded perturbation
of `P₀`" as the missing piece of Module 3.  It can be stated exactly, and stating it is worth doing
because the statement pins down both the hypothesis and — through its constant — why the gap cannot
come from it.  *(Stated 2026-11-03, and now also stated in Lean.*  `FockLangevinOperator.lean` §5
carries the target as `DriftFormBound : Prop` over the same `CoreCoeff d` and the same ladder words
as the rest of that module, together with the `ℓ²` pairing `corePair`, the number form `numberForm`
and the coefficient drift `driftOpCoeff` (`K_drift = −Σⱼ bⱼ ∂ⱼ`, `∂ⱼ = (aⱼ − aⱼ†)/√2`), with the
constant `B²d/(2δ) + Bd` and `d` the mode count `P`.  It **compiles and is a `def` returning a
`Prop`**, so the development stays `sorry`-free — but at that date it was a *target*, not a theorem:
what a proof still needed was the Hermite expansion of `∇Φ_ε` into those ladder coefficients, plus
the three core identities the chain uses (adjoint pairing, Cauchy–Schwarz in `ℓ²`, and
`Σⱼ(‖aⱼc‖² + ‖aⱼ†c‖²) = 2⟪c,Nc⟫ + d‖c‖²`).

*(Proved 2026-11-08: §10 of the chapter supplies the three identities and §11 the assembly, so
`DriftFormBound` is a theorem — `driftFormBound_holds`; §12 then supplies the coefficient family
`bⱼ = (β²σ²/2)·∂ⱼΦ` with the `ε` isolated in `B = (β²σ²/2)M_ε`, and §13 the semiboundedness
corollary, `−C‖c‖² ≤ ⟪c, (N + K_drift)c⟫`.  The hypothesis's `M_ε` is itself a theorem for the
additive normalization: `BayesianTransformer.epsProj_fderiv_le` proves `‖∇(g ∘ Ŵ)‖ ≤ 2K/ε` on
`‖W‖ ≥ ε`, and `driftScale_eps_arch` reads it as `B = β²σ²K/ε`.  The core-side counterpart is
§14: a non-constant potential is *not* a bounded multiplier on the core (`polyMul_X_unbounded`:
`xⱼ` raises the occupation, so `polyMul (X j) eₙ` grows like `√n`), but on the sector `{N ≤ N₀}`
it is one, with the explicit constant `gradSectorBound Φ N₀`, and §11–§13 then hold with no
hypothesis at all on each truncated sector (`pcnlDrift_semibounded_sector`).  The coefficient-level
comparison of that sector constant with `M_ε = 2K/ε` is §16 — see below.)*

*(§15–§16, 2026-11-09: the two inputs this section still listed are now theorems.*  §15 models
`K_reject` as `rejectOp ρ`, the multiplication of the occupation-`n` coefficient by an acceptance
probability: `rejectOp_apply`, `rejectOp_single`, `rejectOp_comp` say it is diagonal,
`rejectOp_band` gives it band `0`, `coreNorm_rejectOp_le` makes it a contraction for a Metropolis
probability `ρ = min 1 (exp(−ΔV))` (`metropolisReject_nonneg`, `metropolisReject_le_one`), and
**`re_corePair_rejectOp_nonneg`** shows `0 ≤ Re ⟪c, K_reject c⟫`.  The assembled step
**`pcnlFull` = `N + K_drift + K_reject`** therefore inherits §14's statements: `pcnlFull_band`
(band `K`, the drift's) and `pcnlFull_semibounded_sector`, with
`pcnlFull_metropolis_semibounded` discharging the positivity hypothesis by construction.  §16
makes the comparison a coefficient statement: `coeffMass` is the `ℓ¹` mass of a polynomial's
coefficients, `coeffMass_pderiv_le` proves `coeffMass (∂ⱼΦ) ≤ deg Φ · coeffMass Φ` (so
`GradCoeffBound` holds for *every* `Φ`, `gradCoeffBound_totalDegree_mul_coeffMass`), and
**`driftScale_gradSectorBound_le_eps`** turns `GradCoeffBound Φ_ε (2K/ε)` into
`B ≤ β²σ²K/ε · d·(2√(N+2+deg Φ))^{deg Φ}`: the architecture's `ε⁻¹` is the drift constant's
`ε⁻¹`, with the truncation level entering only polynomially
(`driftScale_gradSectorBound_le_coeffMass` is the hypothesis-free case).)*

*(§17–§19, 2026-11-09: the reading, the plan's `P₀`, and how far iteration goes.*  §17 lives in
`BookProof/MCMC/CoeffMap` because it needs the architecture's own gradient bound: `linCoeff F x j`
is the coefficient functional `D F(x)[eⱼ]`, `linPart F x` the linear polynomial with those
coefficients (`pderiv_linPart`, `coeffMass_pderiv_linPart`), and **`gradCoeffBound_epsProj`**
derives `GradCoeffBound (linPart (g ∘ Ŵ) W) (2K/ε)` from
`BayesianTransformer.epsProj_fderiv_le` — so §16's hypothesis is *derived* at the linear order,
which is the only order `‖∇Φ_ε‖ ≤ 2K/ε` controls.  `driftScale_linPart_le_eps_proj` carries it into
the drift constant, and `eval_pderiv_norm_le_coeffMass` shows a coefficient mass bounds the
derivative on the unit cube, i.e. the two sides are in the same units.  §18 adds the plan's diagonal
`P₀ = ρ^N` (`baseOp`, `baseOp_apply`, `baseOp_band`, `baseOp_comp`, `baseOp_vac`: `λ_0 = 1`), its
contraction `coreNorm_baseOp_le` and its strict form off the vacuum `coreNorm_baseOp_sector_le`
(`‖P₀c‖ ≤ ρ‖c‖` on `{N ≥ 1}`), the drift's norm on a sector (`coreNorm_polyDrift_sector_le`, with
the constant `driftStepBound`), and the assembled operator
**`pcnlKernel = P₀ + K_drift + K_reject`** with `pcnlKernel_band` and the contractions
`coreNorm_pcnlKernel_le` / `coreNorm_pcnlKernel_sector_le`.  §19 iterates it: the band widens by
`n·K` (`pcnlKernel_iter_band`), the norm obeys the product bound `coreNorm_pcnlKernel_iter_le`, and
**`P₀`'s iterates converge to the invariant state `e₀`** at rate `ρ` (`coreNorm_iter_baseOp_le`,
`tendsto_iter_baseOp`) — the plan's `λ_n = ρⁿ` on the core.  The full step does *not* converge by
this route: the product's factors grow with the level, and the drift can move mass into the vacuum
where `P₀` acts as the identity.  §20 then locates the Markov structure precisely: with the
Metropolis complement `rejectComplement ρ = 1 − ρ^N` the diagonal half is the identity —
**`baseOp_add_rejectOp_complement`**: `P₀ + K_reject = 1`, so `pcnlKernel = 1 + K_drift`
(`pcnlKernel_complement`) — the normalisation `P 1 = 1` holds exactly, and the diagonal half is
positive (`re_baseOp_nonneg`, `re_rejectOp_nonneg`) and `ℓ¹`-bounded (`coreL1_baseOp_le`,
`coreL1_rejectOp_le`, `coreL1_pcnlKernel_complement_le`: the step's mass is at most
`1 + driftWeight · driftL1Bound`).  §21 then computes the drift's **sign** against that measure and
finds it points the wrong way — the linear potential's drift *adds* mass on every basis vector
(`drift_X_single_eq`, `coreL1_single_lt_add_drift_X`), so the flat `ℓ¹` is not a dissipative pairing
for `K_drift` and no norm estimate of §14–§18 can turn it into one.  A *weighted* `ℓ¹` is what that
suggested, and §29 closes it: no strictly positive weight makes the step nonexpansive
(`no_weighted_nonexpansive`).  §22 (`PositivityCone`) supplies the model and proves the convergence
there.)*

**Hypothesis.**  Let `Φ_ε` be the potential of the `ε`-regularized architecture,
`Ŵ = W/(‖W‖_F + ε)` with `ε > 0`, so that the implementation's Theorem 1 applies to it with
constant
$$
M_\varepsilon = K/\varepsilon ,
$$
`K` depending only on the depth, the sequence length and the `ε`-scaled hyperparameters.  In Lean
this is `BayesianTransformer.epsProj_fderiv_le` for the additive form `Ŵ = W/(‖W‖ + ε)`, with the
constant `2K/ε` (`K` absorbing the factor 2 — the sphere projection `W/‖W‖` costs `1/ε` because it
is scale invariant, the additive map does not), and `normalized_fderiv_le_uniform` for the
scale-invariant form on `‖W‖ ≥ ε`.  The
*exact* normalization (`ε = 0`) is excluded: `d(W/‖W‖_F)` carries a factor `1/‖W‖`, unbounded at
`W = 0`, so there `M = ∞` (the implementation's M4+ test records the NaN at `θ = 0`).  Write
$$
B := \frac{\beta^2\sigma^2}{2} M_\varepsilon
$$
for the coefficient of the drift in the SG-pCNL step (`K_drift = −Σ_j b_j ∂_j` with
`|b_j| ≤ B`, `b_j = (β²σ²/2)·∂_jΦ_ε`, `∂_j = (a_j − a_j†)/√2`), and let `N = Σ_j a_j†a_j` be the
Fock number operator with form domain `Q(N^{1/2})`.

**Statement (zero relative bound).**  For every `δ > 0` and every `ψ ∈ Q(N^{1/2})`,
$$
\big|\langle\psi, K_{\mathrm{drift}}\,\psi\rangle\big|
  \;\le\; \delta\,\|N^{1/2}\psi\|^2 \;+\; C_\delta\,\|\psi\|^2 ,
\qquad
C_\delta = \frac{B^2P}{2\delta} + BP
  = \frac{(\beta^2\sigma^2 M_\varepsilon)^2 P}{8\delta} + \frac{(\beta^2\sigma^2M_\varepsilon)P}{2} .
$$
`δ` is arbitrary, i.e. the relative bound is zero — the perturbation is *infinitesimally* form-small
with respect to `N`.

**Proof.**  (i) `|b_j| ≤ B` by the hypothesis.  (ii) Cauchy–Schwarz over the `P` coordinates,
$$\Big|\sum_j \langle\psi, b_j\,\partial_j\psi\rangle\Big|
  \le B \sum_j \|\psi\|\,\|\partial_j\psi\|
  \le B\sqrt{P}\,\|\psi\|\,\|\nabla\psi\|,
\qquad \|\nabla\psi\|^2 = \sum_j \|\partial_j\psi\|^2 ,$$
and the oscillator identity `−Δ = 2N + P − |x|²` gives
`‖∇ψ‖² = ⟨ψ,(−Δ)ψ⟩ = 2‖N^{1/2}ψ‖² + P‖ψ‖² − ⟨ψ,|x|²ψ⟩ ≤ 2‖N^{1/2}ψ‖² + P‖ψ‖²` (`|x|² ≥ 0`).
(iii) `√(2‖N^{1/2}ψ‖² + P‖ψ‖²) ≤ √2‖N^{1/2}ψ‖ + √P‖ψ‖` and `2ab ≤ δa² + b²/δ` on the two
thereby produced terms.

**Status (2026-11-03): proved — in the corpus Fock model, which is where the analytic machinery
lives.**  `FockLangevinOperator.lean` §6 now proves the bound as a theorem, not a target:
`driftField f = creVec f − annVec f` is the plan's `−Σⱼ bⱼ ∂ⱼ` (with `f = b/√2`),
`abs_re_inner_driftField_le` is the `N^{1/2}` estimate `|Re⟪u, K u⟫| ≤ 2‖f‖·⟪u,Nu⟫^{1/2}·‖u‖`, and
**`driftField_relative_form_bound`** is
`|Re⟪u, K u⟫| ≤ t·⟪u,Nu⟫ + (‖f‖²/t)·‖u‖²` for every `t > 0` — relative bound zero, on
`FockAlg = Conf →₀ ℂ`, reusing `BookProof.FockFieldPerturbation`'s `numberQuad_eq_sum`,
`norm_annVec_le` and `two_mul_sqrt_le`.  With `|bⱼ| ≤ B` and `f = b/√2` one has `‖f‖² ≤ B²d/2`, so
this gives the displayed `C_δ` with **no linear `Bd` term** — the `N^{1/2}` estimate is exact, and
the plan's constant was the cruder ℓ¹-over-modes version.  So KLMN's hypothesis is met at the
operator level for the drift as the corpus models it.

What is *not* done, and is the reason the `CoreCoeff` statement above stays a `Prop`: no transport
of a form bound along the identification exists.  This is the same *kind* of gap `cftproof.md` item
3 records for the OS identity: mathematics done in one modelling of configuration space, a
transport missing between it and the model the surrounding development uses.

**The index half of that identification is now proved (2026-11-04)**, in `FockLangevinOperator` §7:
`idxEquiv d : (Fin d → ℕ) ≃ (Fin d →₀ ℕ)` is `Finsupp.equivFunOnFinite.symm` — on a *finite* mode
set an occupation vector and a finite multiset of modes are the same data, since every `Fin d → ℕ`
is finitely supported — and `natDeg_idxEquiv` shows the grading is read through it,
`(idxEquiv d n).sum (fun _ m => m) = natDeg n`.  So the sector structure of §4's band lemmas
(`hopWord_band`, `driftOp_band`, `pcnlHamiltonian_band`) is the sector structure of the Fock model,
not merely analogous to it.

The remaining half is the mode *set*: the toolbox's modes are all of `ℕ` (`Conf = ℕ →₀ ℕ`, and
`creVec`/`annVec` take `ℕ →₀ ℂ`), while the chapter's are `Fin d`.  A bound proved there must first
be restricted to the sector carried by the first `d` modes (i.e. `f` supported in `Fin d`), and the
`ℓ²` spaces reindexed along `idxEquiv`; neither is done, and both are transport rather than
analysis.

**Correction (2026-11-08):** the KLMN inference below is superseded by P3. The real
constant field `creVec - annVec` is skew-symmetric; its size bound does not prove that
its sum with `N` is self-adjoint. A transformed generator needs its own symmetric form.

**Historical claim.** `K_drift` is symmetric and `N^{1/2}`-form-bounded with relative bound zero, so
**KLMN** applies: the form `q(ψ) = ‖N^{1/2}ψ‖² + ⟪ψ, K_drift ψ⟫` is closed and bounded below on
`Q(N^{1/2})`, hence `pcnlHamiltonian = N + K_drift` is a self-adjoint operator bounded below.  That
is what makes §2's "linear perturbation" an operator at all, and it is independent of the
Metropolis filter.

**What it does not buy — and why Module 4 must not use it for the gap.**  `C_δ` scales like
`ε^{-2}`, the drift entering the energy quadratically.  At the implementation's numbers
(`P = 16 672`, `β = 0.3`, `σ = 0.35`, `M_ε = 10⁶`, `δ = 1/2`) it is `≈ 5.1×10¹¹`.  The gap is
`inf{⟪ψ,(N + K_drift)ψ⟫ : ψ ⊥ φ₀, ‖ψ‖ = 1}` minus the bottom of the spectrum, and a form bound
locates the numerator only to within `±C_δ`; no choice of `δ` makes that informative, because
enlarging `δ` shrinks `C_δ` only by moving the estimate into the `‖N^{1/2}ψ‖²` term that the gap
bound needs.  So a relative-form argument of this shape certifies self-adjointness and semiboundedness
and **nothing about `γ`**.

The gap has to come from the *sign structure* of the drift, not its size.  After
`ψ = √π_target · f` the form is a Dirichlet form with effective potential
$$
V_{\mathrm{eff}} = \tfrac14|\nabla\Phi_\varepsilon|^2 - \tfrac12\,\Delta\Phi_\varepsilon ,
$$
so the correct Module 4 hypothesis is Bakry–Émery (`Hess Φ_ε ≥ λ I` gives gap `λ`), or the
coercivity of `V_eff` that `ChapterSirkDiffusiveDecay.isCoercive_compress` consumes — **not** a
uniform gradient bound.  Revised target:

```lean
-- Module 4 target, revised: the gap comes from V_eff, not from ‖∇Φ‖ ≤ M
-- (the Hop/band structure of FockLangevinOperator is what makes V_eff a well-defined
--  multiplication operator on the core; it says nothing about its sign, which is why the
--  Hessian hypothesis below cannot be dropped)
theorem pcnl_spectral_gap_of_hessian (λ : ℝ) (hλ : 0 < λ)
    (hHess : ∀ θ, λ • (1 : H) ≤ Hessian Φ_ε θ) :
    ∃ γ, γ = λ ∧ ∀ ψ ⊥ groundState,
      ⟪ψ, pcnlHamiltonian ψ⟫ ≥ γ * ‖ψ‖ ^ 2
```

The ε-regularized bound above then remains what it is: the operator-theoretic _license_ for
`pcnlHamiltonian`, with the constant that shows the licence is not a gap certificate.

#### Status (2026-10-30)

Three of the five milestones are covered — **Module 1** (both its finite-`d` spectrum and, in the
`d → ∞` form, the eigenfunction identity itself), **its limit with Module 2**, and **Modules 4–5**
— and all are `sorry`-free, with `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`.

* **Module 1, its output** — `BookProof.MCMC.UnadjustedPCN`
  (`BookProof/MCMC/UnadjustedPCNGap.lean`).  On the core `CoreCoeff d = (Fin d → ℕ) →₀ ℂ` of
  `BookProof.ReferenceGap`, a multi-index `n` has **degree** `natDeg n = ∑ i, nᵢ` (the
  hyperspherical-harmonic order) and pCN eigenvalue `ρ ^ N`, so its `L²` weight is
  `pcnWeight ρ n = ρ ^ (2N)` and the unadjusted step's form is `pcnForm ρ c = ∑ n, ρ^(2N)‖c n‖²`.
  The certified statements: `pcnWeight_le_gap` (every excited mode carries at most `ρ²`, from
  `ρ^(2N) ≤ ρ²` for `0 ≤ ρ ≤ 1`), **`pcnForm_le`** (`‖P₀ c‖² ≤ ρ²‖c‖²` off the vacuum), and
  **`pcn_gap_uniform`**: `(1 − ρ²)‖c‖² ≤ ‖c‖² − ‖P₀ c‖²` with **no dependence on `d`** — §1.A's
  "the eigenvalues `λ_n^{(d)}` are completely independent of `d`", together with
  `pcn_norm_le` (`‖P₀ c‖ ≤ ρ‖c‖`, via `√(ρ²) = ρ`) and `pcnWeight_degree_one` (`λ₁ = ρ`, so the
  gap is `1 − ρ`).  This is the constancy in `d` that makes the `d → ∞` limit in §1.B meaningful.
* **Modules 4–5** — `BookProof.MCMC.GeometricErgodicity`
  (`BookProof/MCMC/GeometricErgodicity.lean`): `iterate_orthogonal_of_fixed`,
  `norm_iterate_le_of_orthogonal` (the gap propagates to every iterate),
  **`norm_iterate_sub_invariant_le`** (`‖P^m ψ − ⟪φ,ψ⟫φ‖ ≤ (1−γ)^m ‖ψ − ⟪φ,ψ⟫φ‖`) and
  `tendsto_iterate`.  The two halves are joined by `pcn_geometric_ergodicity`, which is that bound
  with the gap `γ = 1 − ρ` that `pcn_gap_uniform` supplies, i.e. §3.B's expansion
  `‖P^m Ψ − Ψ₀‖ ≤ ρ^m ‖Ψ − Ψ₀‖` in the basis of modes.

* **Module 3, its structural half** — `BookProof.MCMC.FockLangevin`
  (`BookProof/MCMC/FockLangevinOperator.lean`).  On the same core, `raiseIdx`/`lowerIdx`/`stepIdx`
  are `a_j†`/`a_j` as operations on occupations, with `natDeg_raiseIdx` (`N ↦ N + 1`) and
  `natDeg_lowerIdx_le` (`N ↦ ≤ N`); `stepAmp` is the Hermite/Fock matrix element `√(n_j+1)`,
  `√(n_j)`, and `stepAmp_norm_le` bounds every step amplitude by `√(N+1)` on the degree-`N`
  sector — the growth the plan's relative-bound argument needs.  `hopStep`, `hopWord` and
  `driftOp` are the one-step, word and drift-monomial operators, and the **finite-band property**
  is `hopStep_band`, **`hopWord_band`** (a word of length `k` maps `{N ≤ N₀}` into
  `{N ≤ N₀ + k}`) and **`driftOp_band`** (a monomial family of degree `≤ K` maps into
  `{N ≤ N₀ + K}`).  `numberOp` is the diagonal `N`, and `pcnlHamiltonian_band` states the §2.2
  operator shape `P₀`-diagonal-plus-finite-band-drift on the core.
  **§9 adds the Hermite multiplication law**, the letter-level dictionary Module 3's expansion
  consumes: `mulHermite` is the symmetrised one-mode word `(1/√2)(a_j† + a_j)` on the coefficient
  core, **`mulHermite_eq_ladderWords`** splits it into its two ladder words `(1/√2)a_j†` and
  `(1/√2)a_j`, and **`driftOpCoeff_eq_ladderWords`** separates `∇Φ`'s coefficient operator
  symmetrically into the lowering sum `−(b_j/√2)` and the raising sum `+(b_j/√2)`.  What is *not*
  The linear structure the expansion needs is proved too: `hopStep_add`/`hopStep_smul` make a
  ladder letter `ℂ`-linear on the core (`hopStep_sum` for finite families), `hopWord_append`
  composes words (`hopWord (w₁ ++ w₂) = hopWord w₂ ∘ hopWord w₁`, with `hopWord_two`/`hopWord_single`
  the spelled-out cases), and `mulHermite_add`/`mulHermite_smul` give the same for the
  multiplication law.  **`mulHermite_comp`** is the first multimode case: `x_k x_j` is `1/2` times
  the sum of the four length-two ladder words `hopWord [(j,ε),(k,δ)]`, i.e. the `2^2` word family
  with the amplitudes carried by the `hopStep`s.
  **§9.2 closes the general case (2026-11-04).**  `mulWords js` is the word family of a mode list
  (one ladder letter per mode, both raise and lower), **`sum_mulWords_cons`** splits its sum at a
  leading mode — the two words are distinct and the families over different tails are disjoint
  because `List.tail` recovers the tail, so the `Finset.biUnion` is a genuine direct sum and no
  reindexing is assumed — **`mulWords_card`** is the `2^k` count
  `(mulWords js).card = 2 ^ js.length`, `hopWord_add`/`hopWord_smul` are linearity of a word, and
  **`mulHermiteList_eq_ladderWords`** is the expansion itself: for every mode list `js`,
  `mulHermiteList js c = (2^{-length js/2}) • ∑_{w ∈ mulWords js} hopWord w c`.
  So a product of `k` multiplication laws — hence every monomial of the potential `Φ` — is the
  `2^k`-word family, with the Hermite amplitudes `√(nⱼ+1)`, `√(nⱼ)` carried by the letters
  (`mulHermiteList_pair` recovers the `k = 2` case of §9.1).  What remains of Module 3's expansion
  is the induction that *feeds* it: a general `Φ` is a sum of monomials `∏ⱼ xⱼ^{mⱼ}`, so
  interpolating a polynomial from its monomial expansions is an `MvPolynomial` induction the
  corpus does not yet carry — bookkeeping of the same kind, on a different object.
  **§9.3–9.4 carry it out (2026-11-08), so that sentence is now closed.**  §9.3 proves the
  *mathematical* input the bookkeeping needs — that distinct modes commute: `stepIdx_comm` (the
  two occupation updates touch disjoint coordinates), `stepAmp_stepIdx_of_ne` (a letter's
  amplitude is untouched by a letter at another mode), hence `hopStep_comm` and
  **`mulHermite_comm`**; then `mulHermiteList_perm` (a product of laws depends only on the
  *multiset* of its modes, by `List.Perm.recOnSwap'`), the mode list `monomialList` (mode `j`
  repeated `m j` times), `monomialList_append_perm` / `mulHermiteList_monomialList_add`
  (exponents add: `m + n` is `m` then `n`), `mulHermiteList_monomialList_comm`, and
  `monomialList_single` (`X j ↦ mulHermite j` at the generators).  §9.4 is the `MvPolynomial`
  induction itself: `polyMul Φ` is the weighted sum of the monomial word families over
  `Φ.support` — Module 3's `xⱼ = (aⱼ + aⱼ†)/√2` expansion for an arbitrary potential, with every
  monomial expanded into its `2^{deg}` ladder words by §9.2 — and `polyMul_add`, `polyMul_sum`,
  `polyMul_monomial`, `polyMul_X`, `polyMul_add_arg`, `polyMul_smul_arg` are its structural
  lemmas, culminating in **`polyMul_mul`**: `polyMul` is multiplicative, i.e. the algebra
  homomorphism `X j ↦ mulHermite j` on `MvPolynomial (Fin d) ℂ`.  §9.4 states as its boundary
  the same interpolation for the *derivative* polynomials `∂ⱼ Φ` that `K_drift = −Σⱼ bⱼ ∂ⱼ`
  needs, and `K_reject`, which is not finite-band at all.
  **§9.5 closes the derivative boundary (2026-11-08).**  Mathlib's algebraic `∂ⱼ` is
  `MvPolynomial.pderiv` (there is no `MvPolynomial.derivative` in this pin), and `polyMul`
  applies to it verbatim: `pderiv_monomial` sends `monomial m a` to `monomial (m − single j 1)
  (a · m j)`, so `polyMul_derivative_monomial` expands one monomial of the gradient with the
  exponent lowered (`lowerExp m j`, an `abbrev` — `Finsupp` subtraction on `ℕ`-valued families is
  truncated, which is right: an absent mode leaves the exponent and `m j = 0` kills the term),
  **`polyMul_derivative`** is the full `Φ.support` interpolation
  `polyMul (pderiv j Φ) c = ∑ m ∈ Φ.support, (coeff m Φ · m j) • mulHermiteList (monomialList
  (lowerExp m j)) c`, **`polyMul_derivative_eq_ladderWords`** spells the same sum out as §9.2's
  explicit `∑_{w ∈ mulWords js} hopWord w c` family, and `polyMul_derivative_X` checks
  `∂ⱼ xₖ = δⱼₖ` against `polyMul_X`'s `X j ↦ mulHermite j`.  So `∂ⱼ Φ` — like `Φ` itself — is a
  finite sum of ladder words, with `polyMul_C`/`polyMul_one`/`monomialList_zero` for the constant
  case.  The chapter remains `sorry`-free — `lake build BookProof.MCMC.FockLangevinOperator` is
  green and `#print axioms` on the new theorems gives only `propext, Classical.choice,
  Quot.sound` — and **Module 3's expansion is now complete in both directions**.  What was still
  missing after that turn: the *composition* `−Σⱼ (β²σ²/2)(∂ⱼ Φ)(x)·∂ⱼ` of §9.5's operator with the
  ladder letter `∂ⱼ = (aⱼ − aⱼ†)/√2` of §5, and `K_reject`.
  **§9.6–9.7 close the composition (2026-11-08, same day).**  §9.6 is the *band* half of the
  expansion — `mulHermite_band` (one law is two ladder letters), `mulHermiteList_band` (a product
  of `k` laws maps `{N ≤ N₀}` into `{N ≤ N₀ + k}`), `monomialList_length` (a monomial's mode list
  has one letter per unit of degree, via `Fin.sum_univ_def`), `natDeg_ofFinsupp`,
  `polyMul_monomial_band`, and **`polyMul_band`**: a potential of degree `≤ K` maps `{N ≤ N₀}`
  into `{N ≤ N₀ + K}` (`polyMul_band_sector` is the sector form), so truncating at degree `N₀`
  couples only to degrees `≤ N₀ + K` — §2.2's finite-band property for an *arbitrary* `Φ`, not only
  for the linear potentials of §5.  §9.7 is the operator itself: `diffHermite` is the letter
  `∂ⱼ = (aⱼ − aⱼ†)/√2` on the core, **`polyDrift Φ`** is the composition
  `−Σⱼ polyMul (∂ⱼ Φ) ∘ diffHermite j` (the derivative applied first, then multiplication by
  `∂ⱼ Φ`), and its ladder-word family is proved twice — `polyDrift_eq_ladderWords` (one sum per
  mode and monomial, the derivative's letters still inside `hopWord w (diffHermite j c)`) and
  **`polyDrift_eq_hopWords`** (genuine ladder words, via `hopWord_diffHermite`: the letter `∂ⱼ` at
  the head of the derivative's word `w`, the two halves subtracting with the `1/√2`
  normalizations explicit).  `driftOpCoeff_eq_neg_sum_diffHermite` shows the linear case collapses
  to §5's `driftOpCoeff`, so §9.7 generalizes that drift rather than replacing it.  **§9.8 is the
  band of the drift itself (2026-11-08, third landing that day).**  `diffHermite_band` (the letter
  moves `N` by at most one), `natDeg_lowerExp` (a *lowered* exponent loses exactly one degree —
  the equality form `natDeg_lowerIdx_of_pos` of §1's `natDeg_lowerIdx_le`), and
  **`polyDrift_band`**: a potential of degree `≤ K` maps `{N ≤ N₀}` into `{N ≤ N₀ + K}`, the
  derivative's loss and the letter's gain cancelling, so `K_drift` has band `K`
  (`polyDrift_band_sector` is the sector form).  That is §2.2's finite-band property for the drift
  the plan actually uses, with the sharp constant — a truncation at `N₀` couples only to
  `≤ N₀ + K`, not `≤ N₀ + K + 1`.
  **§9.9–9.10 add the estimate and the operator (2026-11-08, fourth landing that day).**  §9.9 is
  the *size* of the drift, in the `ℓ¹` mass `coreL1 c = ∑ₙ ‖c n‖`: `hopStep_l1_le` (one letter
  multiplies the mass by at most `√(N+1)` on `{N ≤ N}`, straight from `stepAmp_norm_le`),
  `hopWord_l1_sector` (a word of length `k` multiplies it by at most `(√(M+1))^k`, where
  `M ≥ N + k` bounds the degrees the word meets), and **`polyDrift_l1_le`**:
  `coreL1 (polyDrift Φ c) ≤ driftL1Bound Φ M * coreL1 c` with an *explicit* sector constant,
  built from §9.2's `2^k` word count and the degree bound `k ≤ deg Φ`.  §9.10 is the pCNL shape
  for a polynomial potential: **`pcnlPolyHamiltonian Φ = numberOp + polyDrift Φ`** with
  **`pcnlPolyHamiltonian_band`** (degree `≤ K` maps `{N ≤ N₀}` into `{N ≤ N₀ + K}` — the same
  finite-band property §4 proves for a word list, now for the drift operator itself) and
  `polyDrift_linear` (a linear `Φ` gives exactly §5's `driftOpCoeff b`, so the new Hamiltonian
  generalizes the `driftOpCoeff` one rather than replacing it).  What is still missing is the
  *`ℓ²`* step that would turn that size estimate into `DriftFormBound`.
  **§10 supplies the analytic half of that step (same day).**  The *coordinates* of one letter come
  first — `hopStep_coord_lower` (`(aⱼc)(m) = √(mⱼ+1)·c(m+eⱼ)`, with the saturation case `mⱼ = 0`
  folded in because the extra preimage carries amplitude `√0 = 0`) and `hopStep_coord_raise`
  (`√(mⱼ)·c(m−eⱼ)`, one preimage since raising is injective, `raiseIdx_injective`) — then the
  letter norms, by a support bijection in each direction: **`coreNormSq_hopStep_lower`**
  (`‖aⱼc‖² = ∑ₙ nⱼ‖c n‖²`) and **`coreNormSq_hopStep_raise`** (`∑ₙ (nⱼ+1)‖c n‖²`).  Their mode
  sums give `∑ⱼ ‖aⱼc‖² = ⟪c, Nc⟫` and `∑ⱼ ‖aⱼ†c‖² = ⟪c, Nc⟫ + d‖c‖²`, and hence the
  **oscillator identity** `Σⱼ (‖aⱼc‖² + ‖aⱼ†c‖²) = 2⟪c, Nc⟫ + d‖c‖²` — the input the plan's chain
  calls analytic rather than bookkeeping.  What remains of `DriftFormBound` is therefore only the
  assembly: Cauchy–Schwarz in the core pairing `corePair` and the `2ab ≤ δa² + b²/δ` step with the
  plan's constant.  `K_reject`, a multiplication operator and not finite-band at all, stays outside
  the model.
  **§11 supplies the assembly, so `DriftFormBound` is a theorem (2026-11-08, fifth landing that
  day).**  `coreNorm` is the core `ℓ²` norm, `corePair_eq_sum` makes the pairing's ambient finset
  bookkeeping, `corePair_smul`/`corePair_add`/`corePair_finset_sum` give conjugate-linearity in the
  second slot, and **`norm_corePair_le`** is Cauchy–Schwarz, `‖⟪c, c'⟫‖ ≤ ‖c‖·‖c'‖`.  Cauchy–Schwarz
  in the *mode* index (`sum_coreNorm_hopStep_le`) reads §10's oscillator identity as
  `∑ⱼ ‖aⱼc‖ ≤ √d·√⟪c, Nc⟫`, and `sqrt_add_le` with `two_mul_le_add_div`
  (`√(x+y) ≤ √x + √y`, `2uv ≤ δu² + v²/δ`) spend the free parameter on the number form.
  **`driftOpCoeff_form_bound`** is the estimate with the plan's constant,
  `‖⟪c, K_drift c⟫‖ ≤ δ·⟪c, Nc⟫ + (B²d/(2δ) + Bd)·‖c‖²` for every `δ > 0`, and
  **`driftFormBound_holds`** is §5's `DriftFormBound` itself: `K_drift` is infinitesimally
  form-small with respect to `N`, the KLMN hypothesis that makes `N + K_drift` self-adjoint and
  bounded below.  **§12 supplies the coefficient family and §13 the boundedness below (sixth landing
  that day).**  `driftWeight` is the SG-pCNL weight `β²σ²/2` and `driftScale β σ M = (β²σ²/2)M` the
  constant the form bound consumes; `driftOperator β σ Φ` is `polyDrift Φ` scaled by that weight,
  and **`driftOperator_linear`** says a linear `Φ` is exactly §5's `driftOpCoeff` with
  `bⱼ = (β²σ²/2)·∂ⱼΦ` — the identification `bⱼ = (β²σ²/2)·∂ⱼΦ_ε` closed on the operator side, where
  the assumed `|bⱼ| ≤ B` becomes the potential's gradient bound `M`.  **`driftOperator_form_bound`**
  carries that `M` into the constant, and **`driftOperator_form_bound_eps`** with `M_ε = K/ε` is the
  formula this document displays, `(β²σ²M_ε)²/(8δ) + β²σ²M_ε/2` times `d‖c‖²`: the `ε` enters
  through `M_ε` and nowhere else.  §13 then takes the KLMN step the bound exists for:
  `corePair_numberOp_re` identifies the pairing with the number form,
  **`semibounded_of_form_bound`** turns a form bound with `δ ≤ 1` into
  `−C‖c‖² ≤ ⟪c, (N + K)c⟫`, and **`pcnlDrift_semibounded_eps`** instantiates it, so `N + K_drift`
  is bounded below by a constant of order `ε⁻²`.  The `M_ε` that enters that constant is itself a
  theorem for the concrete potential: `BayesianTransformer.epsProj_fderiv_le` gives
  `‖∇(g ∘ Ŵ)‖ ≤ 2K/ε` on `‖W‖ ≥ ε` for `Ŵ = W/(‖W‖ + ε)`, and `driftScale_eps_arch` turns it into
  `B = β²σ²K/ε`.  **§14 settles the core side.**  `hgrad` cannot hold globally
  (`polyMul_X_unbounded` — `xⱼ` raises the occupation, so the image of `eₙ` grows like `√n`), it
  does hold on every sector with the explicit constant `gradSectorBound Φ N`
  (`polyMul_norm_sector_le`, `pderiv_norm_sector_le`), and `polyDrift_form_bound_sector`,
  `driftOperator_form_bound_sector` and `pcnlDrift_semibounded_sector` are §11–§13 with that
  constant in place of the hypothesis.  **§15 supplies `K_reject`** (`rejectOp`, a diagonal
  multiplication by the Metropolis acceptance probability: band `0` by `rejectOp_band`, a
  contraction by `coreNorm_rejectOp_le`, and nonnegative in the form by
  `re_corePair_rejectOp_nonneg`, so `pcnlFull` keeps §14's band and lower bound), and **§16 the
  comparison** of `gradSectorBound Φ_ε` with the weight-space `M_ε`: `coeffMass_pderiv_le` gives
  the coefficient bound for every potential, and `driftScale_gradSectorBound_le_eps` reads
  `GradCoeffBound Φ_ε (2K/ε)` as `B ≤ β²σ²K/ε` times the level factor `d·(2√(N+2+deg Φ))^{deg Φ}`.

* **Module 1 proper, in the `α → ∞` Gaussian form — DONE (2026-10-30)** — `BookProof.MCMC.MehlerEigenfunction`
  (`BookProof/MCMC/MehlerEigenfunction.lean`, no `sorry`).  This is the eigenfunction identity the
  status note above recorded as missing, in the form §1.B actually uses (the `d → ∞` limit whose
  eigenfunctions are the Fock number states rather than the hyperspherical harmonics):
  **`mehler_hermite`** — for `ρ² ≤ 1`,
  `∫ Hₙ(ρ x + √(1 − ρ²) y) e^{−y²} dy = √π · ρⁿ · Hₙ(x)`, with `Hₙ = PhysHSGaussian.physHermite`
  the physicists' Hermite polynomials of the Fock-number model.  The proof is a two-step
  induction on the Hermite recurrence: `stein_mehler` (the Stein/Mehler recursion
  `∫ y Hₙ(ρx+√(1−ρ²)y) e^{−y²} = √(1−ρ²) n ∫ Hₙ₋₁(ρx+√(1−ρ²)y) e^{−y²}`, from the line-derivative
  integration by parts `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`), then
  `physHermite_succ_succ` closes the recurrence with
  `mehlerCoupling_sq` (`ρ² + (√(1 − ρ²))² = 1`).  Supporting lemmas: `exists_physHermite_abs_bound`
  (`|Hₙ z| ≤ C (1 + |z|)ⁿ`), `integrable_pow_mehler` (every Gaussian moment of a shifted Hermite
  polynomial is finite), `integral_exp_neg_sq`.  The operator form is `mehlerOp` with
  **`mehlerOp_physHermite`** (`T_ρ Hₙ = ρⁿ Hₙ`, one pCN step at `d = ∞`), `mehlerOp_vacuum`
  (`T_ρ 1 = 1`) and **`mehler_gap`** (`1 − ρ ≤ 1 − ρⁿ` for `0 ≤ ρ ≤ 1`, `n ≠ 0`): §1.A's gap
  `1 − √(1 − β²)` survives the limit, so the two halves of §1 now meet — the Fock weight `ρ^{2N}`
  is `d`-independent (`pcn_gap_uniform`) and its spectrum is `ρⁿ`, which is the limit of the
  finite-`d` spectrum `Λₙ^{(d)}` (`pcnZonalEigen_tendsto`), and the eigenfunction converges to `Hₙ`
  (`gegenbauerScaled_tendsto_hermite`).  Consequently Module 2's matrix elements `⟨n|P₀^{(d)}|n⟩`
  are equal to the Fock value `ρⁿ` *in the limit*, which is the statement proved.

* **Module 1, the finite-`d` spectrum — DONE, superseding the plan's `ρⁿ` claim (2026-10-30)** —
  `BookProof.MCMC.GegenbauerEigenvalue` (`BookProof/MCMC/GegenbauerEigenvalue.lean`, no `sorry`).
  This is the finite-`d` half: the plan's `λₙ^{(d)} = ρⁿ` holds only at `n ≤ 1`, and fails for `n ≥ 2`:
  **`pcnZonalEigen`** is `Λₙ^{(d)} = Cₙ^{(λ)}(ρ)/Cₙ^{(λ)}(1)`, `λ = (d−2)/2`, the value the zonal
  harmonic takes at the point a rotation carries the pole to.  Proved exactly:
  `pcnZonalEigen_zero` (`Λ₀ = 1`), **`pcnZonalEigen_one`** (`Λ₁ = ρ` at every `d` — the plan's `λ₁`
  is right), `pcnZonalEigen_two` (`Λ₂ = (2λ(λ+1)ρ² − λ)/(2λ(λ+1) − λ)`), and
  **`pcnZonalEigen_two_ne_pow_two`** (`Λ₂ = −1/8 ≠ ρ² = 1/4` on `S²` at `ρ = 1/2`, the Legendre
  case `λ = 1/2`), which *refutes* the finite-`d` `ρⁿ` form the plan states.  The bridge to §1.B is
  **`gegenbauer_div_pow_tendsto`** (`λ⁻ⁿCₙ^{(λ)}(x) → (2x)ⁿ/n!`, by two-step induction on the
  Gegenbauer recurrence) and **`pcnZonalEigen_tendsto`** (`Λₙ^{(d)} → ρⁿ`), so the two forms are
  `Λₙ^{(d)}` at finite `d` and `ρⁿ` in the limit, and they agree exactly where `MehlerEigenfunction`
  says they do.  **Module 1 is therefore complete in both forms**: the finite-`d` spectrum is
  `Λₙ^{(d)}` (not `ρⁿ`), and its `d → ∞` limit is the Fock spectrum `ρⁿ`, with the plan's former
  `ρⁿ` claim replaced by `Λₙ^{(d)}` rather than annotated.  The one thing not formalised is the
  *operator* identity on the sphere — `P₀^{(d)} Cₙ^{(λ)} = Λₙ^{(d)} Cₙ^{(λ)}` as an identity of
  functions on `S^{d−1}` — which needs the spherical measure and the Gegenbauer product formula
  (the zonal addition theorem); `pcnZonalEigen` states its eigenvalue, and the eigenvalue's closed
  form, its limit, and the refutation are what the gap argument uses.

**Not proved, and how the files say so.**  The finite-`d` *operator* diagonalisation (the Gegenbauer
product formula on the sphere) is not formalised, and — as `pcnZonalEigen_two_ne_pow_two` shows —
its eigenvalue cannot be `ρⁿ`.  For Module 3, the Hermite expansion of a given potential's `∇Φ`
into a concrete ladder-word family (needing `x_j = (a_j + a_j†)/√2` and the Mehler measure) is no
longer missing: both expansions are proved (`polyMul_mul` for the multiplication laws, §9.4;
`polyMul_derivative` and `polyMul_derivative_eq_ladderWords` for the derivative polynomials, §9.5),
and their *composition* is `polyDrift` (§9.7), weighted to `driftOperator` (§12).  The relative
form bound that makes `K_drift` a bounded perturbation of `P₀` is stated for the `ε`-regularized
potential in the subsection above, with the constant `(β²σ²M_ε)²P/(8δ) + (β²σ²M_ε)P/2` and the
reason that constant cannot supply the gap; stated in Lean as `DriftFormBound`
(  `FockLangevinOperator` §5, a `Prop` on the coefficient core), **proved** in Lean on the core in
  `FockLangevinOperator` §11 (`driftFormBound_holds`, 2026-11-08) and independently in the Fock
  model as `driftField_relative_form_bound` (`FockLangevinOperator` §6), with the model
  identification now carried out as well (§7–§8, 2026-11-04: `idxEquiv` (occupation vectors on
  `d` modes *are* finite multisets), `natDeg_idxEquiv` (the grading is the particle number),
  `reindex` / `sum_sq_reindex` / `numberForm_reindex` (the core `ℓ²` and its number form read in
  the multiset indexing), `sectorVec` / `l2norm_sectorVec` (a `Fin d` coupling as a one-particle
  vector on the first `d` modes) and **`driftField_sector_relative_form_bound`** (the §6 bound with
  the `Fin d` constants), plus `InSector`, `numberQuad_eq_sum_fin`, `annA_eq_zero_of_sector` and
  `InSector.driftField` for the sector).  The gradient bound itself is in Lean:
`BayesianTransformer.epsProj_fderiv_le` proves `‖∇(g ∘ Ŵ)‖ ≤ 2K/ε` on `‖W‖ ≥ ε` for the additive
normalization `Ŵ = W/(‖W‖ + ε)`, and `driftScale_eps_arch` reads it as the drift's
`B = β²σ²K/ε`.  The core-side counterpart is §14: the multiplier is *not* bounded on the whole
core (`polyMul_X_unbounded`), but it is bounded on every sector with the explicit constant
`gradSectorBound Φ N`, which is the form §11–§13's estimates take there
(`pcnlDrift_semibounded_sector`).  The comparison of that sector constant with the weight-space
`M_ε` is §16: `coeffMass_pderiv_le` bounds the coefficient mass of `∂ⱼΦ_ε` by `deg Φ` times
`coeffMass Φ`, so `GradCoeffBound` is automatic, and `driftScale_gradSectorBound_le_eps` reads it as
`B ≤ β²σ²K/ε` times the level factor — the `ε⁻¹` matches the architecture's `2K/ε`.  The
Metropolis filter `K_reject` is §15: a multiplication operator, so band `0` (`rejectOp_band`), a
contraction (`coreNorm_rejectOp_le`), and nonnegative in the form
(`re_corePair_rejectOp_nonneg`), which is why `pcnlFull_band` and `pcnlFull_semibounded_sector`
are §14's statements unchanged.  The *reading* that §16 needed is the separate module
`BookProof/MCMC/CoeffMap` (§17): `linCoeff F x j = D F(x)[eⱼ]` is the coefficient functional,
`linPart` its polynomial, and `gradCoeffBound_epsProj` derives
`GradCoeffBound (linPart (g ∘ Ŵ) W) (2K/ε)` from `epsProj_fderiv_le` with no hypothesis — at the
**linear** order, which is the only order a bound on `∇Φ_ε` controls (a general nonlinear `Φ_ε`
would need its higher derivative bounds, which Theorem 1 does not supply).  `eval_pderiv_norm_le_coeffMass`
puts the two sides in the same units: on the unit cube the derivative is at most the coefficient
mass.  The plan's own operator is §18–§19: `P₀ = ρ^N` is `baseOp`, diagonal with band `0`, fixing
the vacuum (`baseOp_vac`, `λ_0 = 1`) and contracting the rest by `ρ`
(`coreNorm_baseOp_sector_le`); `pcnlKernel = P₀ + K_drift + K_reject` has the drift's band
(`pcnlKernel_band`) and the contraction bounds `coreNorm_pcnlKernel_le` /
`coreNorm_pcnlKernel_sector_le`; its iterates widen the band by `n·K` (`pcnlKernel_iter_band`) and
satisfy the product bound `coreNorm_pcnlKernel_iter_le`.  **What converges is `P₀`**: its iterates
decay like `ρⁿ` off the vacuum (`coreNorm_iter_baseOp_le`) and converge to the invariant state `e₀`
(`tendsto_iter_baseOp`) — Module 1's `λ_n = ρⁿ` read on the core.  What does *not* follow is
convergence of the full step: the product in `coreNorm_pcnlKernel_iter_le` is `≥ (1 + r)ⁿ` because
`driftStepBound` grows with the level, and the drift lowers the band too, so mass reaches the
vacuum where `P₀` is the identity.  A convergence theorem for `P_pCNL` therefore needs the Markov
structure rather than a further operator estimate.  §20 shows half of that structure is already in
the model — with the Metropolis complement `P₀ + K_reject = 1`, so `pcnlKernel = 1 + K_drift` and
`P 1 = 1` holds exactly — and §21 kills the shortcut: the flat `ℓ¹` pairing of `K_drift` is
positive on every basis vector (`coreL1_single_lt_add_drift_X`), and §21.5 shows no weighted `ℓ¹`
repairs it (`no_weighted_nonexpansive`).  §22 (`BookProof/MCMC/PositivityCone`) builds the model in which the question
is answered — a row- and column-stochastic pCNL kernel on the finite occupation space with a
Doeblin minorant `δ > 0`, `P 1 = 1` (`step_one`), cone preservation (`step_nonneg`), mass
preservation (`mass_step`) and the oscillation contraction
`osc (P f) ≤ (1 − (m+1)δ)·osc f` (`osc_step_le`), from which **`tendsto_iter_step`** gives
convergence of every starting density to the invariant state `mass f / (m+1)` at the geometric rate
`1 − (m+1)δ`, and `tendsto_iter_uniformStep` is the instance for the concrete kernel.  With §18,
the Module 4–5 *hypotheses* are no longer assumed either: `module45_hypotheses_cited` bundles the
sector contraction `coreNorm_baseOp_sector_le`, the fixed vacuum `baseOp_vac` and the gap
`1 − ρ > 0`, and `module45_iterate_bound` is the iterate bound they produce.  What remains open is
the pCNL operator's *own* gap — the cone model's Doeblin contraction is *not* a weighted `ℓ¹` the
core carries (§21.5: no weight works), so the gap is the Bakry–Émery/Hessian route §2 anticipates;
and no total-variation bound is derived —
§3.B's
Born-to-variation step `‖ν − π‖_TV ≤ ½‖dν/dπ − 1‖_{L²}` is stated as the boundary in
`GeometricErgodicity`'s docstring.

#### The drift's sign, computed — and the cone model (2026-11-09)

The previous status ended at "the gap has to come from the sign structure of the drift".  That is now
settled two ways.

**The flat sign is the wrong sign.**  `FockLangevinOperator` §21 reads the drift of the linear
potential `Φ = Xⱼ` in ladder letters (`polyDrift_X`, `driftOperator_X`) and evaluates it on a basis
vector: `drift_X_single_eq` gives the two-term image
`w√(nⱼ+1)·e_{n+eⱼ} − w√(nⱼ)·e_{n−eⱼ}`, and `coreL1_single_add_sub_single_of_ne` sums the three
pairwise-disjoint occupations, so **`coreL1_single_lt_add_drift_X`** computes
`ℓ¹(e_n + K_drift e_n) = 1 + (β²σ²/2)·2⁻¹ᐟ²·(√(nⱼ+1) + √(nⱼ)) > ℓ¹(e_n)`.  The drift never destroys
flat `ℓ¹` mass, at any occupation: `(K_drift, ℓ¹)` is not a dissipative pair, and the strict
contraction §20 asked for cannot be a statement about that pairing.

**The convergence is proved in the cone model** (`BookProof/MCMC/PositivityCone`, §22).  There the
pCNL step is a transition kernel `step Q f = Q·f` on `Fin (m+1)` with four hypotheses the pCNL
proposal satisfies — row stochastic (`P 1 = 1`, `step_one`), column stochastic (`mass_step`,
`mass_iter`), positive (`step_nonneg`) and uniformly positive (`UniformPos`, the Doeblin minorant
read off the Gaussian increment's positive density).  The Doeblin argument then goes through in
three lemmas: `sum_abs_row_diff_le` bounds the row difference by `2(1 − (m+1)δ)` using only the
minorant, `abs_step_sub_step_le` turns it into the oscillation bound, and **`osc_step_le`** gives
`osc (P f) ≤ (1 − (m+1)δ)·osc f` (`osc_iter_le` for the iterates).  Mass preservation turns the
oscillation decay into convergence: **`tendsto_iter_step`** proves that for every density and every
state the iterates converge to the single limit `mass f / (m+1)` — the uniform density, the
invariant state of a doubly stochastic kernel, independent of the start — at rate `1 − (m+1)δ`, and
`tendsto_iter_uniformStep` is the instance for the concrete kernel `uniformStep t`
(`uniformStep_one` states `P 1 = 1` for it).

**The target replaces the flat density (2026-11-09, §23).**  §22's limit is the *uniform* density
because its kernel is doubly stochastic, while the pCNL invariant measure is not flat.  §23
therefore drops column stochasticity and replaces it with a prescribed target: `Target π`
(`π ≥ 0`, `∑ π = 1`), the Doeblin condition `Minorant Q π ε` (`ε π b ≤ Q a b`, what a Metropolis
kernel with acceptance bounded below by `ε` supplies) and `Stationary Q π` (`∑ₐ π a Q a b = π b`).
The `ℓ¹` computation is unchanged in form: on a signed measure of zero total mass the constant part
of the minorant cancels (`apply_eq_sum_sub`), so `∑_b |Q a b − ε π b| = 1 − ε`
(`sum_abs_sub_minorant`) and one step contracts the `ℓ¹` mass by `1 − ε` (`l1_apply_le`,
`l1_apply_iter_le`).  Stationarity makes that a statement about the *iterates*:
**`tendsto_iter_target`** gives `‖f Qⁿ − π‖₁ ≤ (1 − ε)ⁿ‖f − π‖₁ → 0` for every starting probability
vector, and `tendsto_iter_target_pointwise` reads it coordinatewise.  `targetKernel ε π` — hold with
mass `1 − ε`, otherwise draw from `π` — is the concrete instance (`targetKernel_rowStoch`,
`targetKernel_minorant`, `targetKernel_stationary`, **`tendsto_iter_targetKernel`**,
`tendsto_iter_targetKernel_apply`), and `uniformStep_eq_targetKernel` shows §22's kernel is exactly
the flat-target case, so the two models are one family.

**The Doeblin condition is derived, not assumed (§24).**  §23 took `ε π b ≤ Q a b` as a hypothesis;
for the Metropolis kernel of a symmetric proposal it is a theorem.  The acceptance is
`mhAcc π a b = min 1 (π b/π a)` (with `mhAcc_nonneg`, `mhAcc_le_one` and the reduction
`mul_mhAcc`: `π a · mhAcc π a b = min (π a) (π b)`), and `mhKernel q π` is the proposal times the
acceptance off the diagonal and the remaining mass on it — hence row stochastic **by construction**
(`mhKernel_rowStoch`, no normalisation assumed).  **`mhKernel_minorant`** then gives the minorant
with `ε = δ/supv π` for any proposal whose entries are at least `δ`: off the diagonal the acceptance
is at least `π b/M` (`div_supv_mul_le`), on it the remaining mass is `≥ q a a ≥ δ ≥ (δ/M) π a`.
Reversibility (`mhKernel_detailed`) yields stationarity (`mhKernel_stationary` from detailed balance
plus row stochasticity), and **`tendsto_iter_mhKernel`** is the resulting `ℓ¹` convergence to `π` at
rate `1 − δ/supv π`.  What is left is not the condition but the constants: `δ` and `supv π` for the
architecture's proposal and target on the occupation space, i.e. the numbers in `1 − δ/supv π`.

**The constant drops out of the target (§25).**  §24's minorant is `δ/supv π`, and on a probability
target `supv π ≤ 1` (`target_le_one`), so the minorant is `δ` itself — **`mhKernel_minorant_one`** —
and the rate is `1 − δ` (`tendsto_iter_mhKernel_delta`, with the explicit bound
`‖f Qⁿ − π‖₁ ≤ (1 − δ)ⁿ‖f − π‖₁`) regardless of which target `π` is.  With the concrete symmetric
proposal `uniformStep t` (`uniformStep_symm`) the chain therefore mixes at rate `1 − t` to *any*
probability target: **`tendsto_iter_metropolis_uniformStep`** /
`l1_iter_metropolis_uniformStep_le`.  The only constant left is the proposal's floor `δ`, i.e. the
minimum of the pCN Gaussian increment over the occupation box — an estimate in the architecture's own
numbers, not a hypothesis about the chain.

**Module 5's distance (§26).**  The plan's Module 5 asks for convergence in *total variation*, and in
the finite model that is half the `ℓ¹` distance (`tv`, `tv_le_l1`), so no separate argument is
needed: `l1_iter_target_le` states `‖f Qⁿ − π‖₁ ≤ (1 − ε)ⁿ‖f − π‖₁` and
**`tendsto_iter_target_tv`** reads it as `tv (f Qⁿ) π → 0` at the Doeblin rate (`tv_iter_le` with the
explicit bound).  The Metropolis instances are `tendsto_iter_mhKernel_tv` (rate `1 − δ`) and
`tendsto_iter_metropolis_uniformStep_tv` (rate `1 − t`).  This is Module 5's statement in the finite
model; the Born-to-variation step `‖ν − π‖_TV ≤ ½‖dν/dπ − 1‖_{L²}` of `GeometricErgodicity` is the
infinite-dimensional counterpart and is untouched.

**Module 4–5 cites the operator facts.**  `module45_hypotheses_cited` packages the three hypotheses
`pcn_geometric_ergodicity` consumes — sector contraction `coreNorm_baseOp_sector_le`, invariant
state `baseOp_vac`, gap `1 − ρ > 0` — so the gap hypothesis in the Module 4–5 bound is discharged
from §18 rather than assumed, and `module45_iterate_bound` is the resulting `‖P₀ᵐ c‖ ≤ ρᵐ‖c‖`.

**The floor is a number (§27).**  §25 left `δ` unnamed.  For the occupation model it is the binomial
theorem: the pCN noise thins each of the `m` occupations with survival probability `ρ`, so the
refresh is `Binomial(m, ρ)` — the same `ρ ^ N` that `UnadjustedPCN.pcnWeight` weights the degree by.
`binomPmf` is that mass function, `binomPmf_sum` normalises it by `add_pow` (so `pcnRefresh` is row
stochastic, `pcnRefresh_rowStoch`), and **`binomPmf_floor`** shows every entry is at least
`c ^ m` for `c = min ρ (1 − ρ)` — writing `c ^ m = c ^ k · c ^ (m − k)` and bounding each factor by
`ρ ^ k` and `(1 − ρ) ^ (m − k)` — positive for `0 < ρ < 1` (`pcnFloor_pos`).  The refresh does not
depend on the current occupation, so it is *not* symmetric and §24's filter `min 1 (π b/π a)` is not
reversible for it; `indAcc` uses the importance ratio, whose balanced form `mul_indAcc`
(`π a q a b · acc = min (π a q a b) (π b q b a)`) gives reversibility (`indKernel_detailed`) and
stationarity (`indKernel_stationary`) of `indKernel`.  Its minorant is the floor alone —
`indKernel_minorant`, using neither symmetry nor `supv π` — so the chain mixes at rate
`1 − (min ρ (1 − ρ)) ^ m`: **`tendsto_iter_pcnRefresh`**, with `tendsto_iter_indKernel_tv` the
total-variation form.  The floor is exponential in `m`, the honest cost of Doeblin on `m`
occupations; it is also the reason §23–§26 keep the rate as a parameter.

**The weight-space floor is an inequality (§28).**  The other proposal in play is the pCN Gaussian
increment on the weights, `y = ρx + √(1 − ρ²)ξ`, and what the cone model needs from it is the minimum
of its density on the bounded region the chain visits.  `BookProof/MCMC/PCNGaussianFloor` computes it:
`pcnQuad ρ x y = ∑ᵢ (yᵢ − ρxᵢ)²` is the exponent, `pcnDensity c s ρ x y = c·exp(−pcnQuad/s)` the
density with `s = 2σ²(1 − ρ²)`, and `pcnDensity_le_of_quad_le` turns an upper bound `B` on the
increment into the floor `c·exp(−B/s)`.  On the box `|xᵢ| ≤ R`, `|yᵢ| ≤ R` the increment is at most
`d·(R(1+ρ))²` (`pcnQuad_box_le`: `|yᵢ − ρxᵢ| ≤ (1+ρ)R`), so **`pcnDensity_floor`** gives
`c·exp(−d(R(1+ρ))²/s)`; with the Gaussian normalising constant `pcnNorm = (2πs)^(−d/2)`
(`pcnNorm_pos`) and `s > 0` for `0 ≤ ρ < 1` (`pcnScale_pos`, `pcnScale`), the number itself is
**`pcnGaussian_floor`**, and `pcnGaussian_floor_pos` its positivity.  So the `δ` that §25 takes as a
parameter is now an inequality in the architecture's own `ρ`, `σ`, `R` on both proposals.  What the
chapter does *not* do is turn this density bound into a Doeblin theorem on the weight space: §22–§26's
machinery is stated on a finite state space, and `ℝ^d` is not one.

**The weighted `ℓ¹` route is closed (§29).**  §21 left one candidate for the core: a *weighted* `ℓ¹` in
which `K_drift` contracts.  §21.5 of `FockLangevinOperator` settles it in both directions.  The
weighted mass is `coreW1 w c = ∑ₙ w n·‖c n‖` (`coreW1_one`: the flat §9.9 mass is `w ≡ 1`), and the
diagonal acts on the weight as `w ↦ w·ρ^{natDeg n}` (`coreW1_baseOp`), so in
`wInv ρ n = (ρ^{natDeg n})⁻¹` it costs nothing: **`coreW1_baseOp_wInv`** gives
`coreW1 (wInv ρ) (P₀ c) = coreL1 c`, and the flat mass is the smaller one in that weight
(`coreL1_le_coreW1_wInv`).  That is the norm a Markov argument would choose, and the drift breaks
it: on a basis vector the two ladder images sit off `n` and enter the weighted sum with strictly
positive coefficients while the source term `w n` is untouched, so the weighted mass grows for
*every* strictly positive weight (`coreW1_single_lt_add_drift_X`) — in the cancelling weight by the
explicit factor `1 + q(√(nⱼ+1)/ρ + ρ√(nⱼ))`, `q = (β²σ²/2)/√2` (**`coreW1_wInv_add_drift_X`**).
Hence **`no_weighted_nonexpansive`**: no strictly positive weight makes the normalised step
`1 + K_drift` nonexpansive, and since a contraction in a weighted `ℓ¹` would be nonexpansive there,
reweighting cannot supply the decay §20 asked the drift's sign for.  What remains on this side is
therefore not a norm but the operator's own gap (the Bakry–Émery/Hessian route, with
`pcnl_spectral_gap_of_hessian` the target) and, on the weight space, the kernel-level passage of
§28's density floor.

**The Hessian is a constant, not the gap (§30).**  §21.5 closed the `ℓ¹` route and left the
operator's own gap, whose plan target (`pcnl_spectral_gap_of_hessian`, P3) reads "`Hess Φ ≥ λ I`
gives gap `γ = λ`".  §21.6 of `FockLangevinOperator` computes the case that hypothesis singles out —
the quadratic potential `Φ_λ = (λ/2)Σⱼ xⱼ²`, where `Hess Φ = λ·I` with equality — and the claim is
false for this operator.  The input is adjunction: **`corePair_hopStep_adjoint`** proves
`⟪a_j c, c'⟫ = ⟪c, a_j† c'⟫` (raising is a bijection onto the occupied part of the support, and the
amplitudes `√(nⱼ+1)` match), so `Re⟪c, a†a c⟫ = ‖a c‖²` (`corePair_raise_lower_re`) and
`Re⟪c, aa† c⟫ = ‖a† c‖²` (`corePair_lower_raise_re`); the double letters are complex conjugates of
each other (`corePair_double_raise_re_eq`), so `x_j∂_j = (a² − a†²)/2 − 1/2` contributes only its
`−1/2`: **`re_corePair_mulHermite_diffHermite`** gives `Re⟪c, x_j∂_j c⟫ = −½‖c‖²`, and summing over
the modes `−(d/2)‖c‖²` (`re_corePair_sum_mulHermite_diffHermite`).  The potential's gradient is `λx`
(`pderiv_quadPotential`, from `pderiv_sum_squares` and `polyMul_smul_poly`), so
`K_drift = −λ Σⱼ xⱼ∂ⱼ` (`polyDrift_quadPotential`, `driftOperator_quadPotential`), and the pCNL form
is exact — **`re_corePair_quadHamiltonian`**: `Re⟪c, (N + K_drift)c⟫ = numberForm c + E₀‖c‖²` with
`E₀ = (β²σ²/2)·λd/2`.  Hence `quadForm_gap`: off the vacuum the form is at least `(E₀ + 1)‖c‖²`,
with the bottom at `E₀` (`quadForm_vac`) and the bound sharp (`quadForm_degree_one`).  So the
Hessian bound buys coercivity with constant `E₀ ∝ λd` and leaves the gap at the number operator's
`1`; `γ = λ` is a statement about the generator on `L²(π_Φ)` after the ground-state transform
`V_eff = ¼|∇Φ|² − ½ΔΦ`, which is P3's own analysis and is not what this Fock model computes.

**The class a Hessian bound describes (§31).**  §30 computed the quadratic potential; §21.7 of
`FockLangevinOperator` takes the next step up, `∇Φ = λx + a` (`Φ = Φ_λ + Σⱼ aⱼxⱼ`), which is the
class a Hessian bound actually describes.  The drift is additive in the potential (`polyDrift_add`,
`driftOperator_add`), so the two halves keep their own sources: the quadratic one is §30's exact
form, contributing `E₀ = (β²σ²/2)·λd/2` to the constant, and the linear one is §12's
`driftOperator_linear_form_bound`, costing `δ·⟪c,Nc⟫` plus `C_δ‖c‖²`.  **`re_corePair_affineHamiltonian`**
is the sum, `(1 − δ)·⟪c,Nc⟫ + (E₀ − C_δ)‖c‖²`, and `affineForm_gap` reads it off the vacuum.  So
the Hessian's `λ` sits entirely in the constant and the number-form coefficient stays `1 − δ` for
every `δ ∈ (0,1]`: P3's diagnosis with the quadratic case isolated, and the reason the `ε`-dependence
of `driftScale ≈ 1/ε` degrades the constant rather than the gap.

**The form bound is not a gap (§32).**  §31 left `δ` free, so the natural question is whether some
`δ` certifies a gap.  §21.8 of `FockLangevinOperator` optimises and answers no.  The AM-GM step
`√(2A) ≤ δ + A/(2δ)` (`sqrt_two_mul_le_add_div`, from `(A − 2δ²)² ≥ 0`) turns §31's bound into
**`affineForm_coefficient_le`**: for *every* `δ > 0` the coefficient of `‖c‖²` is at most
`1 + E₀ − driftScale·d − driftScale·√(2d)`.  The free parameter is spent against itself, so
minimising over `δ` cancels it — there is no better choice than `δ = √(A/2)`.  Consequently, when
`1 + E₀ < driftScale·(d + √(2d))` the best constant is negative (`affineForm_best_coefficient_neg`),
and at the implementation's numbers (`β = 0.3`, `σ = 0.35`, `M = 2·10⁶`, `d = 16672`, `λ = 1`) it is
below `−10⁷` (`affineForm_architecture_coefficient`).  So the relative-form bound is what it was
always used for — a licence that `pcnlHamiltonian` is semibounded — and not a gap certificate:
coercivity everywhere and a positive spectral gap are different claims, and the `ε`-blowup of the
gradient is what separates them here.

**The `L²(π)` side, and `V_eff` (§33).**  §32 closed the core's form; the plan's remaining gap item
is on the other side of the ground-state transform.  §21.9 of `FockLangevinOperator` formalizes what
that side *is* for a general potential: with `V_eff = ¼|Φ'|² − ½Φ''` and `A = Δ − ∇Φ·∇`, the
identity **`genDiff_groundScale`** says `A(e^{Φ/2}g) = e^{Φ/2}(g'' − V_eff·g)` — the generator on
`L²(π)`, `π ∝ e^{−Φ}`, is similar, through multiplication by the ground state `e^{Φ/2}`, to the
Schrödinger operator `Δ − V_eff`.  So "the `L²(π)` gap" is the gap of `−Δ + V_eff`, and that is the
only place a `γ = λ` can be true.  For the quadratic potential `Veff_quadOne` gives
`V_eff = ¼λ²y² − ½λ` (the oscillator with its zero-point constant subtracted), and in the letters
the frequency-`ω` oscillator `(ω/2)∑ⱼ(aⱼ†aⱼ + aⱼaⱼ†) − (ωd/2)` has form exactly `ω·numberForm`
(**`re_corePair_oscFreqOp`**), hence is at least `ω‖c‖²` off the vacuum (**`oscFreqOp_gap`**): the
gap there is `ω`, which is `λ` at `λ = 2ω`.  What stays open is the passage from the similarity of
operators to a spectral statement (that it preserves the infimum of the Rayleigh quotient over the
mean-zero subspace), and the `d`-dimensional bookkeeping of the identity.

**The identity in `d` dimensions (§34).**  §21.10 of `FockLangevinOperator` writes §33's identity on
`ℝ^d`, which is where the pCNL potential lives: `coordDeriv`/`coordDerivTwo` are the coordinate
partials `∂ⱼ`, `∂ⱼ²` (the derivative at `0` of the slice `t ↦ f(x + t·eⱼ)`), `genDiffD Φ f =
∑ⱼ(∂ⱼ²f − ∂ⱼΦ·∂ⱼf)` is the generator `Δ − ∇Φ·∇`, `VeffD` its effective potential, and
**`genDiffD_groundScale`** is `A(e^{Φ/2}g) = e^{Φ/2}(Δg − V_eff·g)`.  The proof applies the
one-dimensional theorem to each slice (`coordSlice_contDiff`) and sums — the identity is the
coordinate sum because that is what the Laplacian is.

**The spectral step, in the finite model (§35).**  §34 says the two operators are conjugated; that a
conjugation preserves the *gap* is a spectral statement the corpus cannot state without `L²(π)`.  The
new chapter `GroundStateConjugation` proves its algebraic content on a finite index set: with a
weight `π = F²` and `A(F·g) = F·(S g)`,

* **`rayleigh_groundState`** — the Rayleigh quotient of `A` at `F·g` in the flat pairing equals the
  quotient of `S` at `g` in the `π` pairing;
* **`flatPair_groundState`** — the mean-zero constraint `⟪f, F⟫ = 0` maps to `⟪g, 1⟫_π = 0`, so the
  ground state becomes the constant;
* **`rayleigh_range_groundState`** — the two sets of quotients are equal (the substitution
  `g ↦ F·g` is a bijection because `F` never vanishes), and **`sInf_rayleigh_eq`** — so are their
  infima: the gap on the weighted side is the gap of the Schrödinger operator.

**The Doeblin condition with a named target (§36).**  §2 of `PCNGaussianFloor` bounded the
proposal's mass on the box; a contraction compares with the *target*.  §3 names it:
`pcnProposalMeasure` and `pcnTargetMeasure` (both densities against Lebesgue on the box), a ceiling
`τ ≤ B` giving `π ≤ B · volume.restrict box` (`pcnTargetMeasure_le_smul`), and **`pcnDoeblin`** —
`(F/B) • π ≤ P(x, ·)` for every starting point, with `F` the proposal's floor.  That is the minorant
`PositivityCone`'s `Minorant` states on a finite space, now on `ℝ^d` with both measures named; the
rate is still missing, because the iterate bound needs kernel composition on `ℝ^d`.

**The quadratic potential's `V_eff` in `d` dimensions (§37).**  §34's `VeffD` is a definition until it
is computed, and for the potential the plan's hypothesis singles out it is (§21.10 of
`FockLangevinOperator`): with `quadSum λ x = (λ/2)∑ᵢxᵢ²`, the slice `Φ_λ(x + t·eⱼ)` is exactly
`(λ/2)·(∑ᵢxᵢ² + 2t·xⱼ + t²)` (`slice_quadSum`), so `∂ⱼΦ = λxⱼ` and `∂ⱼ²Φ = λ`
(`coordDeriv_quadSum`, `coordDerivTwo_quadSum`), and **`VeffD_quadSum`**:
`V_eff = ¼λ²‖x‖² − ½λd` — the oscillator's potential with all `d` zero-point constants subtracted.
That is the exact potential whose gap `oscFreqOp_gap` computes.

**The Metropolis acceptance through the density (§38).**  §36 compared the target with the raw pCN
proposal, but the pCNL step is Metropolis-adjusted.  §4 of `PCNGaussianFloor` carries the acceptance
through: `pcnAccept π x y = min 1 (π y / π x)` and `pcnMetropolisDensity = pcnAccept · pcnDensity`;
the acceptance contracts (`pcnAccept_le_one`), so the adjusted density is dominated by the raw one
(`pcnMetropolisDensity_le`); and the useful direction is a floor — `m·π x ≤ π y` with `m ≤ 1` gives
acceptance `≥ m` (`pcnAccept_floor`), the two floors multiply (`pcnMetropolis_floor`), and the
adjusted step has its own measure minorant (`pcnMetropolis_minorant`), so §36's Doeblin condition
holds for the *adjusted* proposal too.  `pcnDoeblin_apply` states §36 set by set.

**The iterate, and the rate (§39).**  `pcnDoeblin` is one step.  §5 of `PCNGaussianFloor` supplies
the other side: `pcnIter K n x` is the `n`-step measure on `ℝ^d`
(`pcnIter K 0 x = δ_x`, `pcnIter K (n+1) x = (K x).bind (pcnIter K n)`), `measurable_pcnIter` keeps it
a measurable family, `pcnIter_univ` says iterates of probabilities are probabilities, and
`pcnStat_iter` says invariance is inherited by all of them.  **`pcnIter_rate`** is the classical
Doeblin bound: a step family splitting as `c·μ + (1−c)·ν_x`, `ν_x` a probability, satisfies
`(1 − (1−c)^n)·μ(A) ≤ (pcnIter K n x)(A)`.  The split is not extra input —
**`exists_split_of_minorant`** builds `ν` from a minorant via `Measure.sub` — so
**`pcnIter_rate_of_minorant`** turns the minorant alone into the rate, and `pcnMetropolisStep` names
the §4 adjusted step as the family the rate is about.  What the rate still needs is a *normalisation*:
the chapter's measures are densities on a box whose total mass it does not compute, so
`pcnMetropolisStep` is finite but not yet a probability, and the invariance hypothesis is stated
rather than proved.

**The Metropolis step as a probability, and the rate end to end (§40).**  §39's rate applies to
probability measures; §38's adjusted step is a density on a box and carries no rejection mass.  §6 of
`PCNGaussianFloor` supplies the rest: `pcnProbabilityStep` is the accepted density *plus the atom at the
starting point* holding the rejected mass, `pcnMetropolisStep_le_pcnProbabilityStep` says the atom only
adds mass (so a minorant of the accepted part is one of the step), and **`pcnProbabilityStep_univ`**
proves the total mass is `1` once the accepted mass is a real `A x ∈ [0,1]`.  **`pcnProbabilityStep_rate`**
is then the whole chain in one theorem: §38's minorant + §40's normalisation + §39's contraction give
`(1 − (1−c)^n)·π(S) ≤ (pcnIter step n x)(S)` for the Metropolis step itself.  What remains is one
number — the accepted mass, an integral of §38's density — and the invariance of `π`.

**The increment's mass — the first closed normalisation (§41).**  §40's probability step needed the
accepted mass only to be *at most* `1`, and that bound is an integral.  §7 of `PCNGaussianFloor`
computes the first one: **`lintegral_exp_neg_sq_div`**, `∫ exp (−(y − a)²/s) dy = √(π s)` — the
one-dimensional Gaussian in the pCN's own scaling `s = 2σ²(1 − ρ²)` (obtained from Mathlib's
`gaussianPDF` integral by `2·(s/2) = s`) — and **`pcnGaussMass_one`**, that the normalised increment
`(√(π s))⁻¹ exp (−(y − a)²/s)` is a probability density on `ℝ`.  So the track now has one exact mass;
what remains is the product over the `d` coordinates (`Measure.pi` + Fubini) and, after that, the
box-restricted acceptance-weighted integral that `A` really is.

**The increment in `d` dimensions (§42).**  §41 integrated the increment on the line; §8 of
`PCNGaussianFloor` takes the product: `pcnNorm1 s = (√(π s))⁻¹`, **`pcnGaussStep`** is the increment
as `Measure.pi` of its normalised coordinate factors, and **`pcnGaussStep_univ`** says its mass is `1`
in every dimension — `Measure.pi_univ` reduces the statement to §41 at each coordinate, so no
integration is needed.  **`pcnExp_factor`** supplies the matching factorisation of the density,
`exp (−pcnQuad/s) = ∏ᵢ exp (−(yᵢ − ρxᵢ)²/s)`, which is what identifies that product measure with the
pCN density's.  What is *not* written is the Fubini identity equating `Measure.pi` of the coordinate
densities with `withDensity` of their product over Lebesgue measure, so `pcnGaussStep` is stated as the
product measure rather than as `pcnProposalMeasure`.

**Fubini, and the step as a probability with no mass hypothesis (§43).**  §42 left the identification
of the product measure with `withDensity` open; §9 of `PCNGaussianFloor` closes it, using Mathlib's
`integral_fintype_prod_eq_prod` instead of a bespoke induction.  Each coordinate factor is Mathlib's
Gaussian density at variance `s/2` (`exp_eq_sqrt_mul_gaussianPDFReal`, `pcnFactor_eq_gaussianPDFReal`),
so each integrates to `1` (`integral_pcnFactor`) and their product over `Measure.pi` does too
(`integral_prod_pcnFactor`).  Hence **`pcnGaussMass_d`** — `withDensity` of the product density has mass
`1` — and **`pcnGaussMass_quad`**, the same in `pcnDensity`'s own form: with `c = (√(π s))^d` the pCN
increment *is* a probability density on `ℝ^d`.  On the box its mass is at most `1`
(`pcnBoxMass_le_one`), the Metropolis step is dominated by it (`pcnMetropolisStep_le_proposal`), so the
accepted mass is at most `1` **with no hypothesis on the target**
(`pcnMetropolisStep_mass_le_one`), and with its rejection atom the pCNL Metropolis step is a
probability measure **unconditionally** — `pcnAbsorbingStep_univ` — to which §39's contraction applies
(`pcnAbsorbingStep_rate`).

**The minorant for the step the chain takes (§44).**  §43 made the step unconditional; §43's minorant,
though, was still about the raw proposal and the accepted density.  §10 of `PCNGaussianFloor` joins
them: `pcnMetropolisStep_le_pcnAbsorbingStep`, and **`pcnAbsorbingStep_minorant`** — on the box, a
target-density ceiling `B`, a proposal floor `F` and an acceptance floor `m` give
`(mF/B) • π ≤ pcnAbsorbingStep`, the Doeblin condition for the Metropolis step itself.  A caveat that
matters for assembly: §39's contraction takes the minorant at *every* starting point, because its
bound is an infimum over the whole space, while the floor is a box statement; applying the rate
therefore needs the chain to stay in the box or a minorant outside it, and neither is proved.

**The return mass (§45).**  §44's minorant is a box statement while §39's contraction quantifies over
every starting point; the standard bridge is that the chain *returns* to the box with bounded-below
probability, so two steps dominate a constant times the target everywhere.  §11 of
`PCNGaussianFloor` supplies that factor: **`pcnBox_volume`** (`(2R)^d`), a general
**`withDensity_box_ge`** (a density floor `F` on the box gives at least `F · (2R)^d` of box mass),
its instances for the proposal and the Metropolis step, and **`pcnAbsorbingStep_box_ge`** — the step
the chain takes puts at least `F · (2R)^d` of mass back in the box — *for starts inside the box*.

**Why two steps do not close the gap (§46).**  The obvious composition — §44's box-local minorant
plus §45's return mass, hence a two-step Doeblin kernel — does **not** go through, and §12 of
`PCNGaussianFloor` says so explicitly.  The return floor `F` comes from `pcnDensity_floor`, which
requires `|xᵢ| ≤ R` of the *starting* point; a pCN proposal started far outside the box carries the
factor `exp(−∑ᵢ(yᵢ − ρxᵢ)²/s)`, so its mass inside the box decays exponentially in `∑xᵢ²`.  What §12
does prove is the reduction, so that only the missing estimate is missing:
**`bind_minorant_of_set`** — if `ρ` gives a set `S` mass at least `c0` and every step from `S`
dominates `c1 • π`, then `ρ.bind K ≥ c0·c1 • π` — and its pCN instance
**`pcnAbsorbingStep_twoStep_minorant`**, which concludes
`(c0 · mF/B) • π ≤ (pcnAbsorbingStep x).bind pcnAbsorbingStep` *from* a return estimate
`∀ y, ofReal c0 ≤ pcnAbsorbingStep y (box)` at every starting point.  Discharging it needs a bound on
the return mass from a start *outside* the box; §13 below supplies exactly that, with a constant that
decays like `exp (−2ρ²‖x‖²/s)`.  That settles the per-start case; what it does not do is make the
constant uniform, so the *global* Doeblin constant still needs the chain to be confined to a ball of
bounded radius — the genuinely missing statement.

**The confinement estimate (§47).**  §12's hypothesis is dischargeable after all, with the honest
dependence made explicit: what §45 could not do was bound the *return* mass from a start outside the
box, and that bound exists with a decaying constant.  §13 of `PCNGaussianFloor` proves it:
**`pcnQuad_le_of_mem_box`** — for every start `x` and every `y` in the box,
`pcnQuad ρ x y ≤ 2ρ²‖x‖² + 2dR²` (the per-coordinate `(yᵢ − ρxᵢ)² ≤ 2yᵢ² + 2ρ²xᵢ²` plus
`∑yᵢ² ≤ dR²`); `pcnDensity_start_floor` and **`pcnReturnConst`** — the resulting floor
`(√(π s))^d exp (−(2ρ²‖x‖² + 2dR²)/s)`; **`pcnProposalMeasure_box_ge_start`** — the proposal's box
mass from *any* start; and **`pcnAbsorbingStep_box_ge_start`** — the same for the step the chain
takes, needing only `τ x ≤ B` at the start and `τ ≥ mB` on the box.  So §12's `c0` is
`m · pcnReturnConst s ρ R x · (2R)^d`, positive at every `x`.

What that is and is not: the constant decays like `exp (−2ρ²‖x‖²/s)`, so this is *local* Doeblin data
— on any ball `‖x‖² ≤ M²` it is bounded below uniformly, but nothing here says the chain stays in
such a ball, and §32's contraction still wants one constant over the whole space.  The gain is that
the missing input is now a single numerical function of the start rather than an unproved
universal statement.

**Reversibility, and a correction to §44's target (§48).**  `pcnl.md` and §3–§45 compared the step
with `volume.withDensity τ`, the reference of a *symmetric* Metropolis proposal.  The pCN increment is
not symmetric: `y = ρx + √(1−ρ²)ξ` has density `exp (−(yᵢ − ρxᵢ)²/s)` forwards and
`exp (−(xᵢ − ρyᵢ)²/s)` backwards.  §14 of `PCNGaussianFloor` states the exact truth and the
correction:

* **`pcnPrior`** — the Gaussian the increment leaves alone, unnormalised density
  `exp (−(1 − ρ²)‖x‖²/s)`, i.e. `N(0, s/(2(1−ρ²)))`;
* **`pcnPrior_mul_density_comm`** — `pcnPrior x · q_x(y) = pcnPrior y · q_y(x)`: detailed balance for
  the unfiltered proposal against the prior (per coordinate
  `(1−ρ²)xᵢ² + (yᵢ − ρxᵢ)² = (1−ρ²)yᵢ² + (xᵢ − ρyᵢ)²`);
* **`pcnMetropolisDensity_detailed`** — with the prior factor carried, `τ · pcnPrior` *is* reversible
  under the chapter's acceptance `min 1 (τ y/τ x)`; the algebra is `pcnAccept_mul_self`,
  `π x · min 1 (π y/π x) = min (π x) (π y)`;
* **`pcnPrior_ne_one`** — and the factor is not constant (`1` at the origin, `exp(−3/4)` at `x = 1`
  for `ρ = 1/2`, `s = 1`), so the two measures differ.

So `τ` in §3–§45 plays the role of a *likelihood* against the prior, not of a Lebesgue density, and
`pcnTargetMeasure R τ` is the target a symmetric proposal would have.  The box floors are unaffected
(they bound `pcnDensity` and the acceptance, not the reference measure); the repair in the statements
is to replace `τ` by `x ↦ τ x · pcnPrior s ρ x`.  What is still not written is the integral passage —
detailed balance on pairs to stationarity of the kernel — so "invariance" is proved in the
pointwise sense and not yet as `π.bind K = π`.

**Confinement: where the chain actually goes (§49).**  §47 made the return constant depend on the
start; §15 of `PCNGaussianFloor` says the chain never wanders.  The accepted part is a density against
`volume.restrict box`, so it lives in the box, and the rejection atom lives at the start:
**`pcnAbsorbingStep_eq_zero_of_disjoint`** — a measurable set disjoint from the box and not containing
`x` gets no mass; **`pcnAbsorbingStep_confined`** — `K x (box ∪ {x})ᶜ = 0`; and with
**`bind_eq_zero_of_support`** (a measure supported in `S` whose steps from `S` stay in `S` has its
`bind` supported in `S`) the same holds for every iterate, **`pcnIter_confined`**.  In the radius
`∑zᵢ²` that reads **`pcnIter_confined_ball`** (via `pcnSumSq_le_of_mem_box`): every reachable `z`
satisfies `‖z‖² ≤ max (dR²) ‖x‖²`, i.e. the chain never drifts outwards, and a start with
`‖x‖² ≤ M²` keeps it in `‖z‖² ≤ max (dR²) M²`.

That is what turns §47's decaying constant into a uniform one: `pcnBallConst s ρ R M` and
**`pcnAbsorbingStep_box_ge_ball`** give `m · pcnBallConst s ρ R M · (2R)^d` of box mass for *every*
start with `‖x‖² ≤ M²`, and **`pcnAbsorbingStep_twoStep_minorant_ball`** is §12's two-step minorant
with that constant.  The honest limit is unchanged in kind: the constant is uniform on each ball of
starts, not on `ℝ^d`.  That is not a defect of the proof — §47's constant genuinely decays in `‖x‖²`,
so no single Doeblin constant can hold over all starts; what confinement buys is that within a ball
the contraction's hypothesis is discharged by one number.

**The corrected reference, restated (§50).**  §48 corrected the target; §16 of `PCNGaussianFloor`
restates what carries over.  **`pcnPriorTarget s ρ R τ`** is `volume.withDensity (τ · pcnPrior)` on
the box, and **`pcnAbsorbingStep_minorant_prior`** is the §10 minorant for it: the ceiling `B` and the
target are statements about `τ · pcnPrior`, while the acceptance floor `m · τ x ≤ τ y` stays a
statement about the *likelihood* `τ` — which is the point of the correction, since the acceptance
filters `τ`, not `τ · pcnPrior`.  **`pcnAbsorbingStep_rate_prior`** is §9's rate with that reference,
so the remaining hypotheses there are the minorant and invariance of `pcnPriorTarget` under the step,
not of `pcnTargetMeasure`.

**Detailed balance into stationarity (§51).**  §48 gave the pointwise identity; §17 of
`PCNGaussianFloor` integrates it.  The general statement is **`bind_doeblinStep_stationary`**: for a
joint density `k` against a base measure `ν` and a target density `g`, if

* `k x y · g x = k y x · g y` (detailed balance), and
* `∫ k x y ∂ν ≤ 1` (no forward mass exceeds one, so the rejection atom has nonnegative mass),

then `ν.withDensity g` is invariant under `doeblinStep ν k` — the accepted density
`ν.withDensity (k x)` plus the rejected mass as an atom at `x`.  The proof is Tonelli's theorem on
the symmetric joint density: the accepted mass into a measurable `A` is `∫_A g · I`, where `I y` is
the step's forward mass from `y` (the symmetry turns `g x · k x y` into `g y · k y x`), the rejection
atom contributes `g · (1 − I)` on `A`, and `I + (1 − I) = 1` there by the mass bound.  Measurability
of the two families is `measurable_setLIntegral` and `measurable_doeblinStep_apply`.

The pCN instance is **`pcnPriorTarget_stationary`**: with `c = (√(π s))^d` and the reference
`pcnPriorTarget s ρ R τ = volume.withDensity (τ · pcnPrior)` of §50, the pCN Metropolis step with its
rejection atom satisfies

`(pcnPriorTarget s ρ R τ).bind (pcnAbsorbingStep s ρ R τ) = pcnPriorTarget s ρ R τ`,

so §12's invariant measure exists rather than being hypothesised.
**`pcnAbsorbingStep_rate_prior_of_stationary`** then restates the rate with that hypothesis
discharged.  Two inputs were still open there and are closed below: the step family's measurability
(§52) and the reference's normalisation (§54 — where it turns out *not* to be mass one).  The
stationarity theorem keeps only `Measurable τ`.

**The step's measurability, and the hypotheses it removes (§52).**  Every theorem that *binds*
`pcnAbsorbingStep` — the rate of §43, the two confinement lemmas of §49, the prior-referenced rate of
§50, and stationarity itself in §51 — carried
`(hmeas : Measurable (pcnAbsorbingStep s ρ R τ))` as an assumption.  It is now a theorem, for
measurable `τ`: **`measurable_pcnAbsorbingStep`**, from **`measurable_pcnMetropolisStep`** (the
accepted part is a `withDensity` family with a jointly measurable density, via the new
`measurable_withDensity_uncurry`, itself `measurable_setLIntegral`) and `measurable_rejection` (the
atom `x ↦ (1 − mass x) • δ_x`, whose set masses are `(1 − mass x) · A.indicator 1 x`).  Every
statement that carried `hmeas` now carries `(hτ : Measurable τ)` and derives it; in
`pcnPriorTarget_stationary` the hypothesis is gone entirely.  This is a bookkeeping change to the
statements and a real one to the mathematics: measure-valued measurability is not automatic, and the
argument is `Measure.measurable_of_measurable_coe` reduced to the coefficient functions.

**The constants are numbers at a Gaussian likelihood (§53).**  §50's minorant takes the ceiling `B`
and the acceptance floor `m` as parameters.  For the natural family of targets they are computed:
with `τ y = exp (−β‖y‖²)`,

* the ceiling is `B = 1`, because `τ ≤ 1` for `β ≥ 0` and `pcnPrior ≤ 1` for `|ρ| ≤ 1`
  (`pcnGaussLike_mul_pcnPrior_le_one`);
* the acceptance floor is `m = exp (−β dR²)`, because on the box `∑ yᵢ² ≤ dR²` bounds `τ` below and
  `τ x ≤ 1` bounds it above (`pcnGaussLike_floor`, `pcnGaussLike_le_one`).

So **`pcnAbsorbingStep_minorant_prior_gaussLike`** is §50's minorant with `B = 1` and
`m = exp (−β dR²)` substituted.  The proposal floor `F` stays a parameter — it is §1's floor on the
box, and it *does* need the start inside the box, which is why §49's ball constant is what makes the
composition uniform.  The same box floors give the prior factor's own bounds
(`pcnPrior_le_one`, `pcnPrior_floor`).

**The reference's mass is not one (§54).**  §51 left `IsProbabilityMeasure (pcnPriorTarget s ρ R τ)`
as a hypothesis and called it "the reference's normalisation".  It cannot be proved for the reference
as written: `pcnPriorTarget = volume.withDensity (τ · pcnPrior)` on the box, so its total mass is

`pcnPriorMass s ρ R τ = ∫_{box} τ · pcnPrior`  (`pcnPriorMass_eq_lintegral`),

which is `1` only for the one `τ` that cancels the prior — not for a general target, and not for the
Gaussian likelihood of §53.  What *is* proved is that it is a finite, positive number:
**`pcnPriorMass_le`** (`≤ B · (2R)^d` from the ceiling, hence `pcnPriorMass_ne_top`) and
**`pcnPriorMass_pos`** (from a floor on the box and `R > 0`).  The repair is the standard one — name
the mass and divide it out: **`pcnPriorProb = M⁻¹ • pcnPriorTarget`** is a probability measure
(`pcnPriorProb_univ`, `isProbabilityMeasure_pcnPriorProb`), it inherits invariance
(**`pcnPriorProb_stationary`**, from `Measure.bind_smul` and §51), and §12's rate holds for it with
the hypothesis *proved* rather than assumed: **`pcnAbsorbingStep_rate_prob`**.  Either route is
available: the unnormalised reference with the mass in the contraction constant (`pcnPriorMass`) or
the normalised one with `IsProbabilityMeasure` discharged (`pcnPriorProb`), the bridge between the two
minorants being **`pcnPriorProb_minorant_of_target`** (a minorant `c0 • pcnPriorTarget ≤ K x` becomes
`(c0 · M) • pcnPriorProb ≤ K x`).  For §53's likelihood the mass is sandwiched,
`0 < M ≤ (2R)^d` (`pcnPriorMass_gaussLike_pos`, `pcnPriorMass_gaussLike_le`).

What this does not give: the *value* of `M`.  It is a box integral of `τ · pcnPrior`, and no
elementary closed form is used here — the rate's constant depends on it, and it is the one number the
chapter still leaves as data rather than computing.

#### The track's honest boundary — one summary

Everything below is about the **model**: the Gauss–polynomial core `CoreCoeff d` (finitely supported
coefficient families on occupations), the plan's `P_pCNL = P₀ + K_drift + K_reject` written on it,
and the finite cone/occupation chains of `PositivityCone`.  It is not a formalization of an
unbounded operator on a Hilbert space, and it makes no claim about the Rust implementation.

*Proved, `sorry`-free, in Lean.*

* **Structure.**  The drift is a finite-band ladder operator on the core (`polyDrift_band`,
  `pcnlHamiltonian_band`); `P₀ = ρ^N`, `K_reject` is diagonal multiplication by an acceptance
  probability, with band `0` (`rejectOp_band`) and `P₀ + K_reject = 1` (`pcnlKernel_complement`).
* **Semiboundedness.**  The `ε`-regularised relative form bound `‖⟪c, K c⟫‖ ≤ δ⟪c, N c⟫ +
  (B²d/(2δ) + Bd)‖c‖²` (`driftOpCoeff_form_bound`), its coefficient form
  (`driftOperator_linear_form_bound`), and `N + K_drift` bounded below by `O(ε⁻²)`
  (`pcnlDrift_semibounded_eps`), with hypothesis-free truncations on each degree sector.
* **Convergence that holds.**  On the finite cone model: Doeblin/oscillation contraction
  (`tendsto_iter_step`), arbitrary target (`tendsto_iter_target`), Metropolis with minorant
  (`tendsto_iter_mhKernel`, `tendsto_iter_metropolis_uniformStep`), total variation
  (`tendsto_iter_target_tv`), and the occupation pCN floor `(min ρ (1 − ρ))^m`
  (`binomPmf_floor`, `tendsto_iter_pcnRefresh`).  On the core, `P₀`'s own iterates converge at rate
  `ρ` (`tendsto_iter_baseOp`).
* **What the norms cannot do.**  No strictly positive weight makes `1 + K_drift` nonexpansive in a
  weighted `ℓ¹` (`no_weighted_nonexpansive`): the weighted-`ℓ¹` route is closed, not open.
* **What the Hessian does.**  On the core's form, `Hess Φ ≥ λI` shifts the constant, not the gap:
  quadratic (`re_corePair_quadHamiltonian`, gap `1` off the vacuum), affine
  (`re_corePair_affineHamiltonian`), and the `δ`-optimised constant is negative at the
  architecture's numbers (`affineForm_coefficient_le`, `affineForm_best_coefficient_neg`,
  `affineForm_architecture_coefficient`).
* **The `L²(π)` identity and the oscillator.**  `genDiff_groundScale` (general `Φ`), `Veff_quadOne`,
  `re_corePair_oscFreqOp`, `oscFreqOp_gap` — see §33 — their `d`-dimensional form
  `genDiffD_groundScale` (§34), and the quadratic potential's effective potential in `d` dimensions
  `VeffD_quadSum` (§37): `¼λ²‖x‖² − ½λd`.
* **The spectral step, in the finite model.**  `rayleigh_groundState`, `flatPair_groundState`,
  `rayleigh_range_groundState`, `sInf_rayleigh_eq` (§35): a ground-state conjugation preserves the
  Rayleigh quotient and its infimum over the subspace orthogonal to the ground state.
* **The weight-space floor.**  `pcnGaussian_floor` (a density bound on a box), its measure form
  `pcnMeasure_floor` (`volume.withDensity q ≥ F · volume.restrict box`, uniformly in the starting
  point), the Doeblin condition against a named target `pcnDoeblin` (`(F/B) • π ≤ P(x, ·)`) and its
  set-level form `pcnDoeblin_apply`, the Metropolis-adjusted version
  (`pcnAccept_floor`, `pcnMetropolis_floor`, `pcnMetropolis_minorant`), and the rate itself
  (`pcnIter_rate`, and `pcnIter_rate_of_minorant` from the minorant alone) — §39; and the Metropolis
  step itself as a probability measure with the rate attached (`pcnProbabilityStep_univ`,
  `pcnProbabilityStep_rate`) — §40; and the one-dimensional increment's mass
  (`lintegral_exp_neg_sq_div`, `pcnGaussMass_one`) — §41; and the increment in `d` dimensions
  (`pcnGaussStep`, `pcnGaussStep_univ`, `pcnExp_factor`) — §42; and the Fubini identification with the
  increment's true mass `1` and the unconditional probability step (`pcnGaussMass_d`,
  `pcnGaussMass_quad`, `pcnBoxMass_le_one`, `pcnMetropolisStep_mass_le_one`,
  `pcnAbsorbingStep_univ`, `pcnAbsorbingStep_rate`) — §43; and the minorant for that step
  (`pcnAbsorbingStep_minorant`) — §44; and the return mass (`pcnBox_volume`,
  `pcnAbsorbingStep_box_ge`) — §45; and the small-set Doeblin reduction
  (`bind_minorant_of_set`, `pcnAbsorbingStep_twoStep_minorant`) — §46, with the explicit finding that
  §45's return mass is box-local and cannot discharge it.; the confinement estimate that does discharge it
  (`pcnQuad_le_of_mem_box`, `pcnReturnConst`, `pcnProposalMeasure_box_ge_start`,
  `pcnAbsorbingStep_box_ge_start`) — §47; and reversibility (`pcnPrior`,
  `pcnPrior_mul_density_comm`, `pcnMetropolisDensity_detailed`, `pcnPrior_ne_one`) — §48, where the
  reference measure turns out to be `τ · pcnPrior` and not `τ`; the confinement that makes §47's
  constant uniform on balls (`pcnAbsorbingStep_confined`, `pcnIter_confined`,
  `pcnIter_confined_ball`, `pcnBallConst`, `pcnAbsorbingStep_box_ge_ball`,
  `pcnAbsorbingStep_twoStep_minorant_ball`) — §49; and the prior-referenced restatement
  (`pcnPriorTarget`, `pcnAbsorbingStep_minorant_prior`, `pcnAbsorbingStep_rate_prior`) — §50; and
  stationarity from detailed balance (`bind_doeblinStep_stationary`, `doeblinStep`), the pCN instance
  (`pcnPriorTarget_stationary`) and the rate with invariance proved rather than assumed
  (`pcnAbsorbingStep_rate_prior_of_stationary`) — §51; the step's measurability as a measure-valued
  map (`measurable_withDensity_uncurry`, `measurable_pcnMetropolisStep`, `measurable_rejection`,
  `measurable_pcnAbsorbingStep`), which turns the `hmeas` assumption of §43–§51 into `Measurable τ`
  — §52; the ceiling and acceptance floor computed at a Gaussian likelihood
  (`pcnGaussLike`, `pcnGaussLike_mul_pcnPrior_le_one`, `pcnGaussLike_floor`, `pcnPrior_floor`,
  `pcnAbsorbingStep_minorant_prior_gaussLike`) — §53; and the reference's mass, its normalisation
  and the rate with `IsProbabilityMeasure` proved (`pcnPriorMass`, `pcnPriorMass_le`,
  `pcnPriorMass_pos`, `pcnPriorProb`, `pcnPriorProb_stationary`, `pcnPriorProb_minorant_of_target`,
  `pcnAbsorbingStep_rate_prob`) — §54.

*Not proved, and not claimed.*

* **The pCNL operator's own gap.**  `pcnl_spectral_gap_of_hessian` as stated (`γ = λ` for the
  core's form) is false — §30–§32 are that computation.  The true location is `L²(π)` after the
  ground-state transform (§33–§34); the identity and the exactly solvable oscillator are formalized,
  and so is the algebraic content of the spectral step (§35), but on a finite index set — there is no
  `L²(π)` measure space, no self-adjointness, and no spectral theorem.
* **A Hilbert-space model.**  The core is not completed; there is no `L²(π)` operator domain, no
  self-adjointness, no compactness, and `P₀ + K_reject = 1` is a normalisation identity on
  coefficient families, not positivity of a Markov kernel.
* **The continuum chain.**  The target is named (§36), the minorant `(F/B) • π ≤ P(x, ·)` holds for
  the raw and the Metropolis-adjusted step alike (§38), and the rate `(1 − (1−c)^n)` is proved for
  any probability step family that dominates `c • μ` (§39), and §40 builds the probability step
  (accepted density + rejection atom) and proves its mass is `1`.  What is left is the *value* of the
  accepted mass — an integral of the density, of which the unnormalised increment is computed on the
  line (§41) and as a product measure in `d` dimensions (§42), while the Fubini identification with
  the `withDensity` form and the acceptance-weighted box restriction are not — and the invariance the
  rate assumes, which is stated rather than proved from reversibility.
* **The infinite-dimensional Fock space.**  The model is finite-support; nothing here is an
  invariant measure on the unbounded Fock space, and the plan's `pcn_gap_uniform` is not restated.
* **The implementation.**  The empirical review below is a review of `unfer/pcnl` and the write-up;
  no Lean statement in the corpus constrains the Rust code's behaviour at runtime.

Reading the two lists together: the model's own form carries the semiboundedness the relative form
bound gives it and no more; convergence is proved on the finite chains the module builds, not for the
core's kernel; and the gap, where it exists, is on `L²(π)` (§33), past a spectral step this corpus
has not formalized.  The remaining pCNL items are exactly those, and the Bakry–Émery route of §2
above stays a target rather than a claim.

#### Review of the implementation's empirical claims (2026-11-03)

An external review of the implementation write-up (`test/unfer/ngpt.md`; the review calls it
`test/unfer/pcnl.md`, which does not exist) was checked against that document and against the
engine (`unfer/pcnl/src/{sampler,model,normalize,task,experiment}.rs`).  Three of its five points
are confirmed (one with a sharper fix than the review gives), one is overstated, and one is partly
right but rests on a factual error that has to be corrected before it can be used; the checked
verdicts are below.  Nothing in the Lean status above changes; what changes is what the empirical
artifacts may be cited *for*, and two hypotheses this plan carries.

**(1) The step-size schedule is applied to the wrong quantity.**  The engine's update is
`θ' = √(1−β²)θ + βξ − (β²σ²/2)g` (`sampler.rs`: `drift_coeff = β·β·σ·σ/2`, noise `βξ`), so the
coefficient multiplying the gradient is `h_t = β_t²σ²/2`, not `β_t`.  With
`β_t = β₀(1+γt)^{−κ}` and `κ ∈ (0.5, 1]` one gets `Σ h_t < ∞`: the chain has finite total
mobility and freezes before reaching the target, so the write-up's "asymptotic convergence to the
true posterior" does **not** follow from its Robbins–Monro conditions — they are imposed on `β_t`
while the drift and the injected variance are both `O(β_t²)`.  The write-up's own schedule test is
the evidence: it reports `Σ β_t²` saturating at the analytic ceiling `β₀²/(γ(2κ−1)) = 900`, i.e.
confirming the sum is *finite*.  (Checked: with `β₀ = 0.3, γ = 10⁻³` the partial sum is `479` at
`t = 2×10⁶` and converges to `900` from below; at `κ = 1/2` it follows `(β₀²/γ)·ln(1+γt) = 684` at
the same horizon, i.e. it grows.)  (*Adaptation:* the review's fix "κ ≤ 0.5" is right for divergence
of the mobility, but the variance condition needs the other end too — the correct window is
`Σβ_t² = ∞` and `Σβ_t⁴ < ∞`, i.e. `κ ∈ (1/4, 1/2]`, e.g. `κ = 1/2`.  Only the bias of the drift
term needs `β_t → 0`; the pCN proposal itself is exactly invariant at every `β`, which is why the
condition lands on `h_t` and not on `β_t`.)  **Consequence for this plan:** the gap `γ` of §3 is a
*fixed-`β`* statement about the kernel; an annealed chain converging to `π` is a different theorem
with its own hypotheses, and the implementation's run is not evidence for it.

**(2) The uniform gradient bound is finite but empty in practice.**  Verified: `normalize.rs` uses
`W/(‖W‖+ε)` with `EPS = 1e-6`, and the crate's own M4+ test asserts that the exact normalization's
gradient grows like `1/‖W‖` while the `ε`-regularized one stays below `1/ε`.  So Theorem 1's
"universal finite `M`" is at best `K/ε ≈ 10⁶K` against a shell radius `σ√P ≈ 45`, and at `W = 0`
the exact normalization is undefined (the same M4+ test records the NaN), so "sup over all of
`ℝ^P`" is false without the `ε`.  Per step that permits a drift of `(β²σ²/2)M ≈ 5.5×10³` at
`β = 0.3, σ = 0.35`, two orders above the shell it is supposed to confine.  (*Adaptation:*
"vacuous" is too strong — the bound is finite; what fails is that it is not small where it
matters, and it is attained only in the compact region `‖W‖ ≲ ε`.)  **Consequence for this plan:** `K_drift` cannot be called a *small* bounded
perturbation of `P₀` on the strength of a gradient bound.  Module 3's relative form bound — now
proved in `BookProof.MCMC.FockLangevinOperator` §11 — is the load-bearing item, and it holds for the
`ε`-regularized potential with a constant `∝ 1/ε`; relative *to the number operator* it is the
sharper reading, useful in the low-number sector — but §32 (`affineForm_coefficient_le`) shows the
constant it yields, optimised over `δ`, is negative at the architecture's numbers, so what the bound
buys is semiboundedness of the Hamiltonian and not a gap.

**(3) The prior-width sweep measures nothing about the posterior.**  Verified: `σ` enters only
through the noise scale `βξ` and the drift coefficient `β²σ²/2`, and because the potential is
scale-invariant (up to the `ε`), `g(σu) = (1/σ)g(u)`; the update in `u = θ/σ` is then `σ`-free,
`u' = √(1−β²)u + βξ' − (β²/2)g(u)` with `ξ' ~ N(0, I)`.  The four
runs agreeing to "28.5 % / 1.3848" is therefore a consistency check of the implementation's scale
invariance (the crate's M2 test asserts the same for `θ → 0.5θ`), not a property of the target.
(*Measured 2026-11-03, four widths `σ ∈ {0.35, 2, 4, 8}` × three seeds at `κ = 1/2`: within a seed
the pCNL predictive is identical to four decimals at all four widths (`Δ`NLL `= 0.0000`, twelve of
twelve cells), and so are `R̂`(loss), ESS and the acceptance rate — the whole report differs only in
the radius (`∝ σ`) and the *reported* `θ`-gradient (`∝ 1/σ`: 4 460 → 390, ratio 11.43 = 4/0.35) —
while between seeds the same configuration moves by 0.018 nats and 5.5 points.  The standard
softmax stack, whose potential is not scale-invariant, does *not* enjoy the identity: it explodes
at step 3 at `σ = 0.35` and step 2 at `σ = 4`.  So the identity is a property of the architecture,
which is exactly the write-up's §6.5.1(a).*)
**Consequence for this plan:** `σ` is a units parameter and no `σ`-sweep can be cited for or
against the gap; consistently, `pcn_gap_uniform` is independent of both `σ` and `d`.

**(4) The `P/2` "entropy wall" is a category error, and the write-up's own table refutes it.**
Since the likelihood depends on `ŵ` alone and the prior induces Haar measure on directions (§3.3 of
the write-up), there is no directional prior pull: the posterior's *radial* marginal equals the
prior's `χ_P` because the likelihood is constant along each ray (exactly so for the scale-invariant
potential, up to the `ε` in `W/(‖W‖+ε)` for the implementation's), and the chain starts and stays on
the shell — so "`P/2` nats from mode to shell" is not a cost the sampler ever pays.  The rule is
also contradicted by its own shift cell (`2048·(ln 4 − 0.894) = 1008 > 276` predicts learnable;
measured 28.5 %, the uniform predictor).  The correct statement is two-part: whether the
*posterior* concentrates in direction is a volume question — the favourable directions occupy a
fraction `≈ exp(−N·KL)` of `S^{P−1}` — and whether the *chain* finds them is a reachability
question from the shell (which the write-up also identifies: burn-in erases `θ_A`'s direction).
**Consequence for this plan:** "does the posterior concentrate" is a property of the target and
"does the chain find it" a property of the kernel at fixed `β`; neither is a `P/2` threshold, and
the plan should not adopt the heuristic.  (*Adopted 2026-11-03:* the write-up's §6.4 now withdraws
the rule and states the two-part version — the radial marginal is the prior's `σχ_P` unchanged
because the likelihood is constant on rays, and concentration in direction is a log-volume
competition `NΔ ≳ N·D(Δ)` against Haar measure — with §6.4.2 read as the experiment that
discriminates target-side from reachability, in favour of reachability.)

**(5) The baseline comparison is weak, but for a different reason than the review gives.**  The
review's diagnosis — "no normalization" — is **wrong**: `model.rs`'s standard variant uses affine-
free pre-LN `(x−μ)/√(var+1e-5)`, residual addition, `1/√d` logit scaling and the same attention, i.e.
an ordinary pre-LN transformer in miniature.  What does weaken the comparison is the optimizer: the
deterministic pre-train is heavy-ball SGD at `lr = 0.6` with clip `5.0` for *both* variants
(`experiment.rs: pretrain_lr 0.6`; `task.rs: PRETRAIN_CLIP`), which diverges on the unnormalized
variant (loss 851) *before* the sampler starts — so "explodes at step 3" tests the sampler from a
broken `θ_A`, confounding architecture with pre-train stability, as the write-up says itself
("its deterministic pre-train had already blown up to loss 851").  A fair Phase-0 comparison needs
both variants pre-trained to a comparable loss (e.g. Adam at the `0.05` the Task-B baseline already
uses).  (*Run 2026-11-03, three seeds:* with Adam at `lr = 0.05` the standard variant's pre-train is fixed
in 3/3 (`2.1850 → 1.7453`, `2.2037 → 2.0435`, `2.2016 → 2.3151`; `acc_A` 17.2–28.9 % against
chance 12.9 %) and its unadjusted chain still explodes in 3/3, at steps 4–5, while the cosine
variant survives 3/3 with BMA 11.7–13.3 % and NLL 2.189–2.198.  So Phase 0 survives the confound
being removed, and the write-up's §6.5.1(b) records it.  The σ-sweep was likewise re-run at
`κ = 1/2` on the same three seeds (§6.5.1(a)): within a seed `σ` changes the predictive by 0.0000
nats in all three, while between seeds it moves by 0.018 nats — one order of magnitude more than
any `σ` effect, which is what makes the σ row a units check rather than a posterior measurement.)  The citation is misattributed as well: Kim, Papamakarios & Mnih (ICML 2021) bounds the
Lipschitz constant of self-attention *as a function of its input* `X`; it says nothing about
weight-space Hessians, and nothing about them diverging exponentially during sampling — the write-
up's §2.3 attributes that second claim to the paper.

**(5b) The step-size confound underneath (5), measured (2026-11-04).**  The review's "sensible learning
rate" phrasing pointed at a real second confound that (5) did not remove: the drift is `h_t·g_t`, so
the standard stack was run at a step size nobody chose, and "it explodes" could be a statement about
that number rather than about the geometry.  `unfer/pcnl/examples/step_scale_control.rs` measures the
normalized arm's own maximum scaled gradient `C` per seed and re-runs the standard stack with its
drift capped at `C` (`SgPcnlState::grad_norm_cap`, default `None`; a unit test pins that the cap is
exactly `h_t·cap` and bit-identical when non-binding).  Reference configuration, 1 000 steps, two
chains, three seeds: the uncapped standard gradient reaches `2.9×10¹²–1.5×10²¹ × C` and the chain
dies at step 5–6; capped, it survives 3/3 (reduced configuration too, 2 000 steps), so **the
numerical explosion is a step-size claim and "an unnormalized transformer cannot be sampled" is
withdrawn.**  Three things keep this from rescuing the baseline: a capped gradient is not a gradient
field, so the capped chain has no Gibbs target and no posterior reading; it still overshoots the
shell `3.6×` (radial max 110–164 against 45.19); and its kept-draw NLL is `4.11–5.72` nats against
`2.08` for the uniform predictor — overconfident-and-wrong, where the cosine arm is
calibrated-uniform.  **Consequence for this plan:** the architectural claim that survives is
step-scale invariance (the reason `β` needs no tuning, and the same property `pcn_gap_uniform` has
in `σ` and `d`), not unsamplability; the write-up's §6.5.2, §6.4/§6.5.1(b) and §2.3 now say so, and
its Theorem 1 is restated for `Π_ε` with `M(ε) = Θ(1/ε)` plus a proposition that the exact
normalization is unbounded — which is (2)'s adaptation applied to the theorem's hypothesis rather
than to its use.  The Lee-Yang/`K_drift` priority list is untouched: this is empirical scope, not
analysis.

**(6) The headline predictive is the chain's, not the posterior's (2026-11-06).**  The write-up's
§6.3–§6.4 read the 11.7 % BMA (chance 12.5 %) as the posterior having "retreated to the calibrated
near-uniform predictor".  Measured with no chain at all (`pcnl/examples/basin_posterior`:
self-normalized importance sampling, 128 isotropic tangent probes per width, weights
`exp(−N·ΔL)`), the cosine target's own predictive is **48.3–49.0 %** at anchor NLL 1.3136 — four
times chance and 6.1 points below the Adam fine-tune — with the weights flat to 2.3 mrad and the
ESS collapsing by the 5 mrad grid point (one-nat radius `8.6 × 10⁻⁴` rad).  The 11.7 % / 2.1863 is
instead indistinguishable from the 11.72 % / 2.1818 a Haar-typical direction predicts (the row in
(4)), i.e. kept draws at Haar-typical separations (`√(2/P) ≈ 11` mrad) where the target has no
mass — absence, not dilution.  A chain that *does* start in the mass still reports a diluted value:
49.02 % at 400 steps → 46.39 % at 10 000, per-draw NLL 14 nats above the target's (≈ 3 mrad out,
3.5× the one-nat radius), and a fixed-radius shell jump accepting 78 % reaches 36.40 % per draw
after diffusing `7.6 × 10⁻²` rad.  Four independent chains measure that creep as a random walk —
growth exponent 0.509 (0.504–0.513), pairwise angle 89.7°, split-`R̂` 1.50 — i.e. a budget inside
the relaxation time `P/(K r₁²) ≈ 8 × 10³` steps, not a biased kernel.  **Consequence for this
plan:** (4) is strengthened rather than weakened — the posterior *does* concentrate in direction, so
"does the posterior concentrate" is settled for this toy and "does the chain reach it" is the whole
question, now with a measured scale: the mass sits in a cap a few milliradians across, a fixed-`β`
ambient step of 0.3 rad never enters it, and an `R̂` on the loss is blind to the failure because the
region those chains mix over is flat.  Modules 1–5 are untouched: the fixed-`β` gap is a statement
about a kernel on a space the chains were not on.

**What this leaves standing.**  Modules 1–5 and the `sorry`-free status are untouched: the finite-`d`
spectrum `Λ_n^{(d)}`, its `ρ^n` limit, the Mehler eigenfunction identity and the quotient-norm bound
are theorems about the pCN kernel at fixed `β` (and, for the decomposition, about `Ω`), none of
which the review disputes.  The load-bearing open item is unchanged and is now sharper: `K_drift`'s
relative form bound, stated for the `ε`-regularized potential and with the `1/ε` made explicit,
because the implementation's numbers cannot supply a small `M`.  The plan should also say plainly
that its §3 spectral resolution needs a *reversible* kernel — true for the Metropolis-filtered
pCNL and for pure pCN at every `β`, not for the unadjusted SG-pCNL chain of the write-up's §4.1 —
so the fixed-`β` gap of the unadjusted chain is a statement about a measure that is `π` only up to
`O(β)` — which is exactly the gap the schedule correction is meant to close.

**One measurement sharpens the plan's own priority list (2026-11-03).**  The write-up's
§6.5.1(c) diagnoses the reduced configuration's mixing: `R̂`(loss) ≈ 1 there marks chains that found
the *same* mode, and that mode is usually poor (23–28.5 % against a best found 54.7 %); with 8
chains or 30 000 steps the ensembles split (`R̂` 1.7–6.7) and the BMA *rises* to 48.8–54.7 %.  In
seven seeds the family that splits changes (pCNL max 1.235, SGLD 4.385, MH 2.816), so it is the
noise stream, not the transition.  For this plan the consequence is that "chain mixing across
modes" is the binding open item — not a footnote to the gap: a fixed-`β` spectral gap of §3 says
nothing about an ensemble that has not left its mode, and the BMA numbers the plan quotes must be
read as "one mode" values.  Nothing in Modules 1–5 changes, and `DriftFormBound` (stated in
`FockLangevinOperator` §5, proved in §11) is unaffected: it is a statement about the operator, not
about where the chain sits.

---

### Summary of Advantages of this Approach

1. **No Non-Linear Trajectory Tracking:** MCMC convergence is proven strictly through **linear algebra and functional analysis** in the nested Fock space [1.1].
2. **Explicit Basis Functions:** The convergence rate is decomposed along the **Gegenbauer harmonics at finite $d$** and along the **Hermite/Fock number states as $d \to \infty$** [1.1].
3. **Conditional certification via SIRK:** a verified operator, tail estimate, ground
   projection and independent spectral exclusion can support a rate certificate. Ladder
   expansion alone does not establish those inputs or replace implementation diagnostics;
   use P5's acceptance criteria.
