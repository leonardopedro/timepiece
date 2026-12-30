# PLAN_LEAN_SPECIALIST_QYM_FLOW.md — Quantum Yang–Mills: the Friedrichs route

This is the plan item requested by `CONSOLIDATED_PLAN.md` §11.3 ("Suggested next
step"), in the style of `PLAN_LEAN_SPECIALIST_NS_FLOW.md`: Part A the Weyl-gauge
fiber, Part B the quadratic form and its closure, Part C the Friedrichs extension
as a **named theorem, never an axiom**, Part D the Hashimoto/SIRK limit.

**Status (2026-08-20f): the *abstract* Stone theorem is proved (2026-08-20e,
`ChapterStoneResolvent`–`ChapterStoneSeparable`), but the continuous flow is
**not yet instantiated for QYM**.**  `stoneGroup`/`stoneEquiv` apply to a bundled
`UnboundedSelfAdjoint` structure; the QYM thread only produces
`IsPositiveSelfAdjointExtension` operators (`A : Dom →ₗ[ℂ] Fock`).  The bridge —
repackaging the selected Friedrichs extension as `UnboundedSelfAdjoint`
(`IsSelfAdjointExtension` already holds, so a wrapper lemma suffices) and then
applying `stoneGroup` to obtain `e^{-itA}` — is not built, and no module imports
`ChapterStone*` except `Book/FreeField.lean` (prose).  This is the recorded
instantiation step for the next specialist.

**Status (2026-08-18, third pass): Part C is now discharged *without any
boundedness hypothesis*, and the two plan items of `CONSOLIDATED_PLAN.md` §11.4
are closed.**  `BookProof/Toolbox/ChapterFriedrichsExtension.lean` (namespace
`BookProof.FriedrichsExtension`, `sorry`-free / `axiom`-free) proves the
Friedrichs extension theorem itself — see the new rows C.8–C.12 and D.9–D.11 —
and settles the realization question in favour of the occupation-number (Hermite)
picture.

**Status (2026-08-17, second pass): Parts A–C executed; Part C is now also
*discharged by construction* in the bounded regime, and Part D.4 is proved there
rather than left as prose.  See the new rows C.5–C.7 and D.5–D.8 below, in
`BookProof/Qym/ChapterYangMillsFriedrichsLimit.lean`.**

**Status (2026-08-17): executed, with one item deliberately left unstated.**
Parts A–C and the proved half of Part D are in
`BookProof/Qym/ChapterYangMillsFriedrichs.lean`, `sorry`-free and `axiom`-free,
registered in `BookProof.lean`, certified in `BookProof/RoadmapAudit/ChapterRoadmapAudit.lean`
and cited from `Book/YangMillsQuantization.lean`.  The Part D *identification of
the SIRK limit with the Friedrichs extension* remains a research conjecture and is
recorded in prose only (see the note at the end of Part D).

## 2026-12-17 PHI4-style improvement work order (current reading guide)

This section applies the lessons of [PHI4_IMPROVEMENT_PLAN.md](PHI4_IMPROVEMENT_PLAN.md)
to QYM.  It supersedes the older status banners below as a reading guide, while keeping
Parts A–F as the proved baseline.  The main lesson is to separate four claims that must
never be mixed: (1) the exact `book.tex` field-space operator, (2) its Hilbert-space
realization, (3) conditional numerical bounds and certificate arithmetic, and (4) the
physical continuum existence/mass-gap question, which stays open.

### Exact `book.tex` object and anti-mixing guardrails

`book.tex` (§“Pure SU(3) Yang–Mills theory”, ~7002–7120; pure YM ~7280–7360) defines
the Weyl-gauge theory on the graded Fock space over
`L²(ℝ⁹⁹ × ℤ₂³¹)`: `99` bosonic coordinates are the `3` spatial coordinates, the
`3·8 = 24` components `A_{k a}`, and their `72` spatial derivatives; the `31` fermionic
degrees are the `8` ghosts `ψ_a`, their `24` spatial derivatives, minus one factor from
the symmetric/antisymmetric Fock tensor product.  The field strength is
`B_{i a} = ½ ε_{ijk}(∂_j A_{k a} − ∂_k A_{j a} − g f_{abc} A_{j b} A_{k c})`, with
`[A_{j a}, π^k_b] = i δ^k_j δ_{ab}`.  `book.tex` writes the Weyl-gauge Hamiltonian
with an overall minus sign (`−½ππ − ½BB`, ~7077); the Lean formalization fixes the
positive-sum-of-squares convention `H₁ = ½Σπ² + ½ΣB²` through `ymHamiltonian`, with
the `πA` cross terms Weyl-ordered by `weylProd`.  The ghost/BRST sector is governed by
the book's `Ω` (~7078–7082) and is not the same object as the one-particle gauge sector.

| Topic | **DO (exact `book.tex` QYM object)** | **DO NOT (forbidden mixing)** |
|---|---|---|
| Field-space arena | Keep the `L²(ℝ⁹⁹)` product-Hermite core, the full `99` coordinates, and the graded ghost/Fock tensor product; keep the `3D` Weyl-gauge slices of the book. | **NEVER** replace the formalization object by `unfer`'s lattice builder (`qym_lattice_validation`), a finite lattice, or the `siteModel`; keep lattice/plaquette and occupation-parity calculations strictly comparison-only. |
| Inner Hamiltonian | Include all kinetic, cubic cross, quartic magnetic, Weyl-ordering, and structure-constant terms in the inner `H₁` (`ymHamiltonian`, `magOps`, `weylProd`); use `polyGaussCore`/`coreBasis` on `L²(ℝ⁹⁹)`. | **NEVER** drop the nonabelian `f_{abc}` terms or the `πA` commutator; **NEVER** substitute the abelian `f=0` model for QYM; **NEVER** use the `book.tex` minus sign as a reason to call the positive inner operator a different theory — record the convention. |
| Outer lift | Assemble the full inner `H₁` first, then lift once as `H = dΓ(H₁)` with creation left and annihilation right (`ymFockCol`, `dGamma`); ghost sector `ymGhostHam 0 ω` is handled separately. | **NEVER** use `dΓ(B²) = dΓ(B)²`; **NEVER** add outer number-changing quartic terms; **NEVER** identify the ghost-vacuum fibre with the gauge sector; **NEVER** infer `[H,R]` or occupation parity from the lattice reference. |
| Gauge/BRST scope | State the Weyl-gauge remnant symmetry, the book's BRST `Ω`, and any gauge-invariant-algebra claim only with its proved domain and hypotheses. | **NEVER** equate essential self-adjointness of `H₁`/`dΓ(H₁)` with a proved physical gauge quotient, Gribov resolution, or spectrum of the continuum Millennium theory. |
| Mass-gap terms | Distinguish: outer vacuum annihilation `dΓ(H₁)Ω = 0`; one-particle form gap `⟪x,H₁x⟫ ≥ μ‖x‖²`; nested-Fock lift of `μ`; a finite-order Ritz/certified truncated gap; the open physical continuum gap. | **NEVER** call a truncated Ritz value or `exampleNdjson`'s `1.932` a proof of the physical mass gap; **NEVER** call `E₁−E₀` of a truncated matrix an outer mass gap. |
| Certificates & numerics | Parse exact decimals/rationals, check arithmetic with `decide`/`norm_num`, require outward-rounded intervals, keep all analytic enclosures as explicit hypotheses until proved, and record the live JSON source and SHA. | **NEVER** trust an `f64` value, a displayed Ritz number, or a transcribed decimal as a lower bound; **NEVER** present `exampleNdjson` as a live `qcd_mass_gap_certified` export. |
| Tooling & audit | Run explicit Lean targets (`BookProof.Qym.* Work.*`), strict `cadabra2-cli` replay through the Nix flake `.#symbolic` shell, targeted Cargo tests, and the QYM fixture/doc gates. | **NEVER** run bare `lake build`, concurrent `lake build`s, or a bare workspace `cargo test`; **NEVER** treat `[NOTE]` as a Cadabra PASS. |

### Book-derived proved tools and hard negative boundaries

Use the Verso chapters as the proof ledger; do not reprove their results or retry their
refuted routes.

- **Proved outer/Fock tools to reuse:** [Book/SecondQuantizationEsa.lean](Book/SecondQuantizationEsa.lean)
  and [Book/Lambda4Scalar.lean](Book/Lambda4Scalar.lean) record the unconditional Friedrichs
  conservation `dGamma_friedrichs_eq_closure`,
  `gammaFock_stoneU_eq_friedrichs_stoneU`, `hbosonic_dGamma_friedrichs_eq_closure`, and
  `gammaBosonic_stoneU_eq_friedrichs_stoneU`; for QYM the book already lists `ym_h_esa`,
  `ym_dGamma_esa`, `ym_bosonicFock_esa`, `gammaFockCLM`, `gammaFockCLM_flow`,
  `gammaFockOp_stoneFlow_hasDerivAt`, `yangMills_fock_gammaBridge`,
  `yangMills_bosonicFock_gammaBridge`, `dGammaSumCLM`, `closure_finGraph_eq_graph`, and
  `dense_closureDom`.  Reuse these instead of proving duplicate QYM copies.
- **Book's proved negative boundaries (do not retry as positive tasks):**
  - [Book/YangMillsQuantization.lean](Book/YangMillsQuantization.lean) proves the weighted
    gate dichotomy `wCommBound_symm_iff_abelian`: it holds with explicit bounds for symmetric
    `f_{abc}`, but is refuted for physical asymmetric constants by
    `not_wCommBound_ymHermCol` (quartic row).  Physical ESA uses `ym_h_esa` and
    `ym_dGamma_esa`/`ym_bosonicFock_esa`, not that weighted gate.
  - `not_monomialDomination` (`BookProof/Qym/ChapterYangMillsIdxDBound.lean`) refutes
    per-monomial control `‖v_i ∂_i x‖ ≤ C(‖Hx‖+‖x‖)` for non-abelian `f_{012} ≠ 0`; the
    Gauss graph-norm core-density route must use cancellation across the full Gauss sum.
  - `not_quartic_relativeBound` (`ChapterYangMillsFieldStrengthSplit.lean`) refutes every
    relative bound of the quartic magnetic weight by the derivative weight; do not base a
    form-gap proof on such a comparison.  The proved reductions
    `exists_antisymm_ritzInf_eq` and `ritzInf_eq_zero_of_symm` put the open input on the
    antisymmetric part of `f_{abc}` and show symmetric constants sit at the abelian threshold.
  - The aligned-chart certificate chapters bound and normalise the ambient chart but do not
    compute the off-line horizontal form; they do not discharge the form-gap boundary.
- **Finite-precision and certificate lessons from [Book/SirkReliability.lean](Book/SirkReliability.lean):**
  every certified width is the explicit sum `‖r‖ + c(n) u ‖Ĝ‖ + h_O`
  (`exists_eigenvalue_dist_le_residual`, `backward_error_weyl`, `CertInterval.mem_widen`);
  raw floats are never consumed, and interval certificates can fail to close but never lie.
  The exact decimal reader `SirkCertificateReader` (`parseDec_example`, `parseDec_reject`,
  `gap_ge_of_ndjson`, `gap_pos_of_ndjson`) and `CertInterval` are the existing template for
  a live QYM reader.  The emitted gap theorem is exported to `lean4export` NDJSON and checked
  by nanoda; Aeneas identity proofs remain open.
- **Historical number vs object of record:** [Book/SirkReliability.lean](Book/SirkReliability.lean)
  states that the recorded `1.932` certificate is the historical lattice-era truncated value.
  The object of record is the 3D gauge-fixed Yang–Mills operator on the nested Fock space,
  with exact reflection symmetry `R : (A_0,A_1) ↦ (−A_1,−A_0)` (not lattice occupation parity)
  and a truncated gap of order `0.09` at `g = 1`.  They are two uses of the abstract gap
  theorem, not two measurements of one number; neither proves a continuum gap.
- **Open Book frontiers (carry into the work order):** [Book/YangMillsQuantization.lean](Book/YangMillsQuantization.lean)
  and [Book/ProofPlans.lean](Book/ProofPlans.lean) list: (1) the one-particle form gap
  `0 < ritzInf ...`; (2) Gauss-charge graph-norm density `HamControlsChargeOnCore`
  for closure commutation; and (3) the continuum limit and Osterwalder–Schrader axioms.
  The countable occupation/Fock isometry `Fock ≃ₗᵢ hbosonicFock (L²(ℝ⁹⁹))` and the
  non-diagonal sum-form `dΓ(A)` lift are now proved in `ChapterYangMillsFockOccupation`
  and `ChapterYangMillsFockOccupationLift`.
  [Book/SirkReliability.lean](Book/SirkReliability.lean) adds gap-preserving convergence of
  the SIRK truncation family and the Aeneas identity proofs as open.

### Current baseline and open boundary

| Item | Current status | Anchor |
|---|---|---|
| Parts A–F: Weyl-gauge form, Friedrichs/Hashimoto, field-space Hermite realization, second quantization | **DONE** (historical baseline; `sorry`-free) | `PLAN_LEAN_SPECIALIST_QYM_FLOW.md` Parts A–F; [`BookProof/Qym/ChapterYangMillsHermite.lean`](BookProof/Qym/ChapterYangMillsHermite.lean) |
| Nonabelian one-particle/Fock ESA, closure uniqueness, Stone flow | **DONE** | [`BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean`](BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean), [`BookProof/Qym/ChapterYangMillsSecondQuantizationStone.lean`](BookProof/Qym/ChapterYangMillsSecondQuantizationStone.lean) |
| Abelian/QED comparison (`f_{abc}=0`) | **DONE as abelian specialization**, not a charged-matter QED construction; no abelian gap | [`BookProof/Qym/ChapterYangMillsAbelianNoGap.lean`](BookProof/Qym/ChapterYangMillsAbelianNoGap.lean), [`BookProof/Qed/ChapterQedAbelianConsolidation.lean`](BookProof/Qed/ChapterQedAbelianConsolidation.lean) |
| Gap chain conditional on a one-particle form gap `μ` | **DONE conditionally** (`ym_fock_mass_gap_of_one_particle_form_gap`, `ym_fock_vacuum_annihilated`) | [`BookProof/Qym/ChapterYangMillsFockGapChain.lean`](BookProof/Qym/ChapterYangMillsFockGapChain.lean) |
| Coercivity / Ritz bottom (`U4` unshifted ground-energy floor) | **DONE for unshifted $\lambda_0(h) \ge \mu > 0$ (`Y2`):** unconditional bilinear-slice operator coercivity gives `(α²/32)^{1/3}` (`ymHamiltonian_inner_gap`, `ym_ritzInf_pos`, `ym_ritzInf_pos_iff_not_symm`, `ym_fock_mass_gap_unconditional` for `99`-coord `ymHamiltonian`, and `ymMomCont_inner_gap`, `ymMomCont_closure_floor`, `ymMomCont_outer_gap`, `su2MomCont_outer_gap` with `μ = (g²/32)^{1/3}`, `su3MomCont_outer_gap` for `ymMomContModel`); this is the zero-Universe ($\Omega_{\mathrm{out}}$) $\to$ one-Universe ground-state floor, **NOT** the physical 1-Universe excitation mass gap $\lambda_1(h) - \lambda_0(h) > 0$ of $h_{\mathrm{phys}} = h - \lambda_0(h)I$ (**OPEN**, `SM7` / `Y12`); Clay/OS 4D continuum mass gap remains OPEN | [`BookProof/Qym/ChapterYangMillsMomContGap.lean`](BookProof/Qym/ChapterYangMillsMomContGap.lean), [`Work/YangMillsMomContGapAudit.lean`](Work/YangMillsMomContGapAudit.lean) |
| Certificate seam | **CONDITIONAL/EXAMPLE ONLY:** `MatrixBoundRecord` checks exact decimal arithmetic, but only `mu` is transcribed and the truncated/diagonal/tail enclosures are hypotheses; `exampleNdjson` is an illustration | [`BookProof/Qym/ChapterYangMillsCertificateSeam.lean`](BookProof/Qym/ChapterYangMillsCertificateSeam.lean), [`Work/PlanExecution20260904gAudit.lean`](Work/PlanExecution20260904gAudit.lean) |
| Ghost/BRST sector | **DONE** for the ghost Hamiltonian/symmetry/decoupling on its stated core; physical BRST cohomology is not claimed | [`BookProof/Qym/ChapterYangMillsGhostSector.lean`](BookProof/Qym/ChapterYangMillsGhostSector.lean), [`Book/YangMillsQuantization.lean`](Book/YangMillsQuantization.lean) |
| Infinite-dimensional occupation/Fock isometry and non-diagonal `dΓ(A)` | **DONE** (`fockEquivHbosonicFock`, `pushDom`/`pushOp` law, `ymFockCol_esa_of_hbosonic`; weighted gate on `Conf` remains unnecessary) | [`BookProof/Qym/ChapterYangMillsFockOccupation.lean`](BookProof/Qym/ChapterYangMillsFockOccupation.lean), [`BookProof/Qym/ChapterYangMillsFockOccupationLift.lean`](BookProof/Qym/ChapterYangMillsFockOccupationLift.lean), [`Book/YangMillsQuantization.lean`](Book/YangMillsQuantization.lean), [`Book/ProofPlans.lean`](Book/ProofPlans.lean) |
| Gauss graph-norm core density / closure commutation | **REFUTED on the `99`-coordinate jet core (`Y4`):** `not_hamControlsChargeOnCore` shows `HamControlsChargeOnCore` fails for every non-abelian algebra with `f 0 1 2 = 1`; the per-monomial route is also refuted by `not_monomialDomination`. Closure commutation needs a different regularity statement or arena | [`BookProof/Qym/ChapterYangMillsGaussDominationBoundary.lean`](BookProof/Qym/ChapterYangMillsGaussDominationBoundary.lean), [`BookProof/Qym/ChapterYangMillsIdxDBound.lean`](BookProof/Qym/ChapterYangMillsIdxDBound.lean), [`Book/ProofPlans.lean`](Book/ProofPlans.lean) |
| Arbitrary-$SU(N)$ symmetry, concrete $SU(3)$ closure, & local-vs-global boundary | **DONE** (`suNGen_closes`, `suNFabc_nonabelian`, `su3gen_closes`, `su3_ym_fock_mass_gap_unconditional` [`U4` unshifted ground floor $\lambda_0 \ge 1/2$], `ymMomContOmega_nilpotent`, `ymMomContOmega_comm_H`, `suNMomCont_gauge_invariant_mass_gap` [`U4` unshifted ground floor + global $SU(N)$], `gaussFlow_eq_blockAdFlow`, `ymColourRotationU_comm_ymInnerPvm`, `ymOuterColourRotationU_comm_ymOuterPvm`, `ymGaussStone_comm_ymInnerStone`, `ymMomCont_abelian_local_gauss_comm` vs `suNMomCont_local_shift_not_comm`); audited in `Work/YangMillsSUNSymmetryAudit.lean` (`[propext, Classical.choice, Quot.sound]` only). Physical 1-Universe excitation gap $\lambda_1(h) - \lambda_0(h) > 0$ stays **OPEN** (`SM7` / `Y12`) | [`BookProof/Qym/ChapterYangMillsSUNSymmetry.lean`](BookProof/Qym/ChapterYangMillsSUNSymmetry.lean), [`BookProof/Qym/ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean), [`Work/YangMillsSUNSymmetryAudit.lean`](Work/YangMillsSUNSymmetryAudit.lean) |
| Center-of-mass $\vec{P}_{\mathrm{tot}} = \vec{0}$ momentum-constraint analogue | **DONE (ensemble pattern via PHI4):** continuous-`k` translation-invariant state obstruction (`no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`) and finite-weight `DensityMix` / `translationMix` invariance; literal $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ on continuous $L^2$ stays non-trace-class | [`BookProof/Phi4/ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean), [`Work/ScalarMomentumConstraintAudit.lean`](Work/ScalarMomentumConstraintAudit.lean) |
| Lüscher-type `k = 0` `g^{2/3}` scaling (`YA7(a)`) | **DONE for the potential factor:** `evalR_commPotential_dilation` proves `commPotential(g)(g^{-1/3} A) = g^{2/3} commPotential(1)(A)` for arbitrary real structure constants, with `SU(2)` and `SU(3)` specializations | [`BookProof/Qym/ChapterYangMillsLuscherScaling.lean`](BookProof/Qym/ChapterYangMillsLuscherScaling.lean), [`Work/YangMillsLuscherScalingAudit.lean`](Work/YangMillsLuscherScalingAudit.lean) |
| Colour-singlet glueball seeds (`YA7(b)`) | **DONE:** `colorDer_seed0pp`, `colorDer_seed2pp`, `colorDer_seed2ppTraceless`, and `colorDer_seed0mp` prove global colour invariance (cubic case via Jacobi); parity and `seed0pp`/`seed2pp` linear independence are proved; `YA7(c)` ratio conventions are in the next row | [`BookProof/Qym/ChapterYangMillsGlueballSeeds.lean`](BookProof/Qym/ChapterYangMillsGlueballSeeds.lean), [`Work/YangMillsGlueballSeedsAudit.lean`](Work/YangMillsGlueballSeedsAudit.lean) |
| Glueball ratio conventions (`YA7(c)`) | **DONE (algebraic/scaling distinction):** `nestedFockRatio` (`E_J/E_{0++}` above `Ω_out`), `excitationRatio` (`(E_J−E_0)/(E_{0++}−E_0)`), and dimensionful `lambdaYM` are separated; both ratios are scale invariant, the excitation ratio is also shift invariant, and `lambdaYM` is homogeneous in `mu` (not a dimensionless ratio); no physical GeV value is equated to a single-fibre number | [`BookProof/Qym/ChapterYangMillsGlueballSeeds.lean`](BookProof/Qym/ChapterYangMillsGlueballSeeds.lean), [`Work/YangMillsGlueballSeedsAudit.lean`](Work/YangMillsGlueballSeedsAudit.lean) |
| Continuum limit and OS axioms | **OPEN / out of current formalization scope**; no continuum existence or mass-gap claim | [`Book/ProofPlans.lean`](Book/ProofPlans.lean), [`Book/YangMillsQuantization.lean`](Book/YangMillsQuantization.lean) |
| External CAS/Rust consistency | Existing `.cdb` files replay under strict Cadabra; QYM numeric suites are comparison/validation evidence, not a proof of the open `ritzInf` inequality | [`../unfer/docs/mass_gap_norm_residual.cdb`](../unfer/docs/mass_gap_norm_residual.cdb), [`../unfer/docs/qym_magnetic_packet.cdb`](../unfer/docs/qym_magnetic_packet.cdb), [`../unfer/docs/MASS_GAP_SPEC.md`](../unfer/docs/MASS_GAP_SPEC.md) |

### Gap-closure work order (`Y1`–`Y5`) and verification gates

| ID | Gap / task | Required deliverable | Done criterion |
|---|---|---|---|
| **Y1** | Live exact certificate seam replaces the transcribed example | Add a deterministic Rust exporter for a real QYM `qcd_mass_gap_certified`/`qym_mass_gap` cell (no synthesized decimal `mu`), emitting exact rational/dyadic data for `m`, matrix dimensions, and all four bounds; parse it through the existing `SirkCertificateReader`/`CertInterval` discipline (or a proved extension), check dimensions and `0 ≤ eps < mu ≤ dmin − rmax`, and feed the checked record to `ym_fock_gap_of_matrix_certificate`. Keep every analytic enclosure as a named hypothesis, document the historical `1.932` vs object-of-record distinction, export the instantiated theorem for nanoda checking, and add a `Work/` audit entry. | Targeted Lean build passes; only `[propext, Classical.choice, Quot.sound]`; Rust export test passes; no `f64` trusted; `lean4export`/nanoda check succeeds or its exact remaining gap is recorded; the example is explicitly marked non-live or replaced. |
| **Y2** | Close or reduce the nonabelian coercivity input | Prove `NarrowingInterface` for `fabc ≠ 0` (or a strictly stronger/equivalent named lower-bound interface), using the exact symbol/measure halves in `CoordinateReduction`; keep `0 < ritzInf ...` as the single open analytic input and never assume it under another name. Use the proved reduction `exists_antisymm_ritzInf_eq` to the antisymmetric part; do not retry the refuted quartic relative bound or per-monomial comparison. | Every new declaration is stated for `polyGaussCore`/`L²(ℝ⁹⁹)` or an explicitly equivalent core; no `sorry`/custom axiom; if blocked, record the exact counterexample or missing lemma, not a weakened theorem. |
| **Y3** | Infinite-dimensional occupation/Fock isometry and non-diagonal `dΓ(A)` lift | Extend `sectorIsometryGen` from finite labels to the countable basis of `L²(ℝ⁹⁹)` (or prove a common-core substitute), construct `ℓ²(Conf) ≃_li bosonicFock (L²(ℝ⁹⁹))`, and carry the `tensorFock` `γ`-bridge/`dΓ(A)` sum form to `bosonicFock`; do not use the refuted asymmetric weighted-gate route on `Conf`. | The new isometry/lift is `sorry`-free and audited; it is stated on the book's countable occupation space, not a finite toy; no duplicate reproof of `ym_bosonicFock_esa` unless needed for transfer; boundary text updated in `Book/YangMillsQuantization.lean` and `Book/ProofPlans.lean`. |
| **Y4** | Gauss graph-norm density, BRST/field-space identification, and remaining open boundary | Attempt graph-norm core density `HamControlsChargeOnCore` for the closed Gauss charge inside `dom H̄` (the full-sum cancellation hope). **Result (2026-12-20):** the input is false on the `99`-coordinate jet core; `not_hamControlsChargeOnCore` refutes it with the `idxD 0 0 1` power family. Record the refutation, keep the existing `99`-bosonic + `31`-fermionic/BRST description, and state that continuum/OS limits remain open. | Target module builds; every new theorem audited; `Book/YangMillsQuantization.lean` cites the exact scope; no claim of mass gap, continuum existence, or physical BRST quotient beyond proved statements. |
| **Y5** | Strict tooling, fixtures, timing and cross-repo gates | Run `nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict`; verify the QYM `.cdb` modules and any new QYM `.cdb`; lock SHA-256/fixture bytes in `../unfer/docs/`; run targeted Rust suites (`qym_mass_gap`, `qcd_mass_gap_certified`, `outer_vacuum_ground_validation`, `bands_program_gauge_fixed` as applicable), Aeneas identity check or its recorded gap, and the QYM doc gates. | `PASS`/`FAIL 0` strict replay; fixture and doc-count/timing checks pass; counts/timings in `../unfer/docs/MASS_GAP_SPEC.md`, `VERIFY_MASS_GAP_NORM_RESIDUAL.md`, and `NUMERICAL_VALIDATION_GUIDE.md` agree with the tests; interval certificates are outward-rounded and no `[NOTE]` is counted as pass. |

### Execution status (2026-12-17)

| ID | Status | Evidence and remaining boundary |
|---|---|---|
| **Y1** | **DONE** | `fock_sirk/src/qym_certificate.rs` deterministically computes the real non-abelian cell `g = 0.5`, two-mode basis `n₀ + n₁ ≤ 2`, `rows = cols = 6`, `m = 3`, with all four bounds derived from that matrix and rounded outward to a dyadic grid: `mu = 0.90837478637695312500`, `eps = 0.89016628265380859375`, `dmin = 2.02343654632568359375`, `rmax = 0.97227287292480468750`. Test `qym_live_certificate.rs` passes (3 tests) and pins `../unfer/docs/fixtures/qym_live_cert_g05n2.json` (SHA-256 `72966e15460375a8ba68cfa5e5a210b863db6fbf77479a1b13a410a60d0a78f5`). `BookProof/Qym/ChapterYangMillsLiveCert.lean` parses the exact line, proves the dimensions and `0 ≤ eps < mu ≤ dmin − rmax`, and instantiates `ym_fock_gap_of_matrix_certificate` as `live_ym_fock_gap`/`live_ym_fock_mass_gap`; `Work/QymLiveCertAudit.lean` reports only `[propext, Classical.choice, Quot.sound]`. `exampleNdjson` is marked historical/non-live, and the remaining nanoda gap (Mathlib-dependent closure of the instantiated theorem) is recorded in the module header. Analytic enclosures stay named hypotheses. |
| **Y2** | **DONE (`U4` unshifted ground floor only)** | [`BookProof/Qym/ChapterYangMillsMomContGap.lean`](BookProof/Qym/ChapterYangMillsMomContGap.lean) proves the unconditional bilinear-slice uncertainty floor `(α²/32)^{1/3}` (`bilinear_slice_lower_bound`) on the **unshifted** ground-state energy $\lambda_0(h) \ge \mu > 0$ for **both** continuous-momentum `ymMomContModel` (`commForm_bilinear_decomp`, `ymMomCont_inner_gap`, `ymMomCont_closure_floor`, `ymMomCont_outer_gap`, `ymMomCont_outer_gap_sub`; `su2MomCont_inner_gap`, `su2MomCont_closure_floor`, `su2MomCont_outer_gap` with `μ = (g²/32)^{1/3}`; `su3MomCont_inner_gap`, `su3MomCont_outer_gap`) and `99`-coord real-jet `ymHamiltonian` (`magPoly_bilinear_decomp`, `ymHamiltonian_inner_gap`, `ym_ritzInf_pos`, exact dichotomy `ym_ritzInf_pos_iff_not_symm`, and `ym_fock_mass_gap_unconditional`). [`Work/YangMillsMomContGapAudit.lean`](Work/YangMillsMomContGapAudit.lean) audits all 23 declarations (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`). **This is the zero-Universe ($\Omega_{\mathrm{out}}$) $\to$ one-Universe floor, NOT the physical 1-Universe excitation mass gap $\lambda_1(h) - \lambda_0(h) > 0$ of $h_{\mathrm{phys}} = h - \lambda_0(h)I$ (OPEN under `SM7` / `Y12`).** Clay/OS 4D continuum mass gap remains OPEN; `Y4`'s `HamControlsChargeOnCore` is REFUTED on the `99`-coordinate jet core by `not_hamControlsChargeOnCore` (`ChapterYangMillsGaussDominationBoundary`). |
| **Y3** | **DONE** | `BookProof/Qym/ChapterYangMillsFockOccupation.lean` constructs the countable occupation Hilbert basis `occFockBasis e : HilbertBasis Conf ℂ (hbosonicFock Hs99)` and the isometric equivalence `fockEquivHbosonicFock e : Fock ≃ₗᵢ[ℂ] hbosonicFock Hs99` (the honest completed symmetric Fock space; the literal algebraic `bosonicFock` target is incomplete and incompatible with `Fock`). `BookProof/Qym/ChapterYangMillsFockOccupationLift.lean` proves `pushDom_lpFiniteModes_eq_hbosonicFockDom`, `pushOp_dGammaOp_apply`, and `ymFockCol_esa_of_hbosonic : EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (ymFockCol e fabc))`; both parts are audited in `Work/YangMillsFockOccupationAudit.lean` and `Work/YangMillsFockOccupationLiftAudit.lean`. |
| **Y4** | **REFUTED for the `99`-coordinate jet core** | `BookProof/Qym/ChapterYangMillsGaussDominationBoundary.lean` proves `gaussEndo_X_pow_eq_monomial` and `not_hamControlsChargeOnCore`: on `x_N = X (idxD 0 0 1) ^ N` the Gauss charge equals one monomial block and grows like `N · √(2N − 1)`, while `ymHamiltonian` stays bounded by `hamConst G · ‖x_N‖`. Thus no positive `C` makes `‖𝒢_d x‖ ≤ C (‖H x‖ + ‖x‖)` hold on the jet core for non-abelian `f 0 1 2 = 1`; the `clDom_charge_of_ham_estimate` route is blocked. Audited by `Work/QymGaussDominationBoundaryAudit.lean` (`[propext, Classical.choice, Quot.sound]` only). The separate `99`-bosonic/`31`-fermionic bridge prose was already present; continuum/OS limits remain out of scope. |
| **Y5** | **DONE (gates run)** | Strict replay: `PASS 27  FAIL 0  UNAVAILABLE 0  NOTE 4` (engine `2.5.15 private`). Targeted Rust: `sm_defect` lib `2 passed`; `qym_mass_gap` `10 passed`; `qcd_mass_gap_certified` `5 passed`; `qym_live_certificate` `3 passed`. `bash scripts/check-mass-gap-claims` PASS (10 rows ↔ 10 tests); `python3 scripts/check-phi4-doc-counts.py` ok. No new QYM `.cdb` was added; the live fixture SHA and cell are recorded in `../unfer/docs/MASS_GAP_SPEC.md`. Aeneas identity remains the recorded open gap. |

**Hybrid Strategy (`2026-12-20`, Bilinear-Slice Coercivity + Center-of-Mass In-In FRG):**

- **Track A — Unconditional Unshifted Ground-Energy Floor (`Y2` / `U4` — DONE) & Arbitrary-$SU(N)$ / $SU(3)$ Symmetry (DONE):** For `book.tex`'s concrete operators (`ymMomContModel` on `L²(ℝ³_k × ℝ^{3 N_c}_A)` and `99`-coordinate `ymHamiltonian` on `L²(ℝ⁹⁹)`), slicing two distinct gauge-field coordinates `(A_{0,b}, A_{1,c})` in `B_{2,a}` (`bilinear_slice_lower_bound`) proves an unconditional positive **unshifted ground-state energy floor** $\lambda_0(h) \ge \mu > 0$ (zero-Universe $\Omega_{\mathrm{out}}$ $\to$ one-Universe floor — **NOT** the physical 1-Universe excitation mass gap $\lambda_1(h) - \lambda_0(h)$), joined by [`ChapterYangMillsSUNSymmetry.lean`](BookProof/Qym/ChapterYangMillsSUNSymmetry.lean) and [`ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean) (`suNGen_closes`, `su3gen_closes`, `su3_ym_fock_mass_gap_unconditional`, `ymMomContOmega_comm_H`, `suNMomCont_gauge_invariant_mass_gap`, `gaussFlow_eq_blockAdFlow`, `ymColourRotationU_comm_ymInnerPvm`, `ymOuterColourRotationU_comm_ymOuterPvm`, `ymGaussStone_comm_ymInnerStone`, plus the sharp local-vs-global boundary `ymMomCont_abelian_local_gauss_comm` vs `suNMomCont_local_shift_not_comm`). `Y3` is already DONE; **`Y4` (`HamControlsChargeOnCore`) is REFUTED on the `99`-coordinate jet core by `not_hamControlsChargeOnCore` (`ChapterYangMillsGaussDominationBoundary`).**
- **Track A2 (`Y12` / `SM7` — OPEN): Physical 1-Universe Excitation Mass Gap via SIRK Maximal Error (`U0`–`U3`, `U5`):** Because empty $\Omega_{\mathrm{out}}$ (`n = 0`) holds no physical Universe, shifting $h_{\mathrm{phys}} := h_g - \lambda_0(h_g) I \ge 0$ sets the 1-Universe ground state to $0$ and cancels Track A's floor. Proving the actual excitation mass gap $M_{\mathrm{phys}}(g) = \lambda_1(h_g) - \lambda_0(h_g) > 0$ via compact resolvent on $\vec{k} = 0$ / fixed-$\vec{k}$ fibres, whole-space SIRK maximal resolvent error $e_R = \|R_g - \widehat{R}_{g,C,m}\|$ (`uSirk_fullSpace_block_bound`), min–max / Temple strong-resolvent separation (`ChapterSirkCertifiedGap.lean`, `ChapterTempleContinuumGap.lean`, `ChapterMassErrorArithmetic.lean`), and a single-coupling certified witness at $g_\star$ (scaled via `ChapterYangMillsLuscherScaling.lean` / `ChapterYangMillsGlueballSeeds.lean`) is the active open target in [`softmodes.md`](softmodes.md) **`SM7`**. The physical Clay Millennium / Osterwalder–Schrader 4D continuum Yang–Mills mass gap also remains **OPEN**.
- **Track A3 (`Y13` / `SM8` — PARTIAL DONE / OPEN STEPS ISOLATED): `book.tex` 1-Universe ($\vec{P}_1 = \vec{k} = \vec{0}$) Gauge-Constraint Concentration & Arbitrary-$SU(N)$ Confining Bound:** [`ChapterYangMillsK0ExcitationGap.lean`](BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean) (audited in [`Work/YangMillsK0ExcitationGapAudit.lean`](Work/YangMillsK0ExcitationGapAudit.lean), `[propext, Classical.choice, Quot.sound]` only, zero `sorry`) proves: `ymK0_inner_esa` and `ymK0_outer_esa` for `ymK0Model` on `L²(ℝ^{3 N_c}_A)`; `ymMomCont_k0_concentration` (form-level 1-Universe `k = 0` concentration enclosure within `[0, ε]`); `suNFabc_ad_injective` and `suNFabc_ad_l1_lower_bound` (trivial center and compact-sphere `ℓ¹` adjoint coercivity for arbitrary $SU(N)$, $N \ge 2$); `suN_ymK0_confining_bound` (Simon's confining `‖A‖₂` operator lower bound `c₁ Σ‖π_m p‖² + c₂ ∫ ‖A‖ |p|² ≤ Q_k0(p)` for all $N \ge 2$, $g \ne 0$); the unconditional positive $k = 0$ inner form gap `ymK0_inner_gap` / `suN_ymK0_inner_gap` (from the concentration enclosure), its closed-domain form `ymK0_closure_floor` / `suN_ymK0_closure_floor`, and the outer nested-Fock gap `ymK0_outer_gap` / `ymK0_outer_gap_sub` / `suN_ymK0_outer_gap`; the closed-operator spectral consequences `ymK0_closure_norm_gap`, `ymK0_clExt_eq_zero_iff`, `ymK0_no_low_eigenvalues`, `suN_ymK0_closure_norm_gap`, `suN_ymK0_no_low_eigenvalues`; the bundled Friedrichs self-adjoint realization `ymK0PosSymOp` / `ymK0PosSymOp_dense` / `ymK0InnerFriedrichsUSA` inheriting the gap and coercivity (`ymK0_formSpace_norm_bound`, `ymK0_friedrichs_form_gap`, `ymK0_friedrichs_coercive`, `suN_ymK0_friedrichs_form_gap`, `suN_ymK0_friedrichs_coercive`, with direct `SU(2)` specializations `su2_ymK0_confining_bound`, `su2_ymK0_inner_gap`, `su2_ymK0_outer_gap`, `su2_ymK0_closure_floor`, `su2_ymK0_friedrichs_form_gap`, `su2_ymK0_friedrichs_coercive`, and the `SU(2)` compact-resolvent interfaces `su2_ymK0CompactFormEmbedding`, `su2_ymK0_compactFormEmbedding_of_tail_tendsto`, `su2_ymK0_compactFormEmbedding_iff_tail_tendsto`, `su2_ymK0_compact_resolvent_of_compact_formExt`, `su2_ymK0_compact_resolvent_of_tail_tendsto`), and the positivity-cone ingredient `L2Nonnegative`, `L2StrictlyPositive`, `ne_zero_of_l2StrictlyPositive`, `inner_re_pos_of_strict_positive_nonnegative`, `l2Nonnegative_of_l2StrictlyPositive`, `inner_re_pos_of_l2StrictlyPositive`, `inner_ne_zero_of_l2StrictlyPositive`, the semigroup positivity-improving interface `K0SemigroupPositivityImproving` with scaling lemmas `l2Nonnegative_smul_of_pos` / `l2StrictlyPositive_smul_of_pos` and conditional consequences `l2StrictlyPositive_of_positivityImproving_scale` / `l2StrictlyPositive_of_positivityImproving_ground_eigenvector` / `inner_re_pos_of_positivityImproving_ground_eigenvectors` / `inner_ne_zero_of_positivityImproving_ground_eigenvectors`, the real-eigenvector decomposition `L2Real` / `l2Real_eq_posReal_sub_negReal` (disjoint positive/negative parts), the real/imaginary parts `l2RealPart` / `l2ImagPart`, and the Perron–Frobenius eigenvector uniqueness theorem `l2_eigenvector_proportional_of_positivityImproving`, its semigroup forms `l2_eigenvector_proportional_of_positivityImproving_semigroup` / `l2_eigenvector_proportional_of_positivityImproving_nonnegative`, and the complex-eigenvector extension `l2_eigenvector_proportional_of_positivityImproving_conjInvariant`; the resolvent bridge `friedrichsResolvent_numericalRange_bound` / `friedrichsOp_eigen_to_resolvent_eigen` / `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving` (top-of-numerical-range bound, eigenvector transfer, and conditional `HasK0InnerSimpleGroundState` from positivity improving of the Friedrichs resolvent plus a nonnegative unit `μ`-eigenvector), the concrete conjugation law `conjL2_friedrichsResolvent_ymK0PosSymOp` (using the helper `friedrichsResolvent_friedrichsOp_add`) that discharges the conjugation-invariance hypothesis, and the resulting `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`; the real-eigenvector-to-nonnegative-eigenvector lemma `exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector` and the weakened bridge `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector` (needing only a real unit `μ`-eigenvector), the conjugation-invariance lemma `exists_l2Real_eigenvector_of_conjInvariant`, and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector` (needing only a unit `μ`-eigenvector, with realness and nonnegativity derived), and the converse resolvent-eigenvector bridges `friedrichsResolvent_eigen_to_friedrichsOp_eigen` / `friedrichsResolvent_real_eigen_to_friedrichsOp_eigen` / `ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen` (a resolvent eigenvector at real `lam ≠ 0` is an inner unit eigenvector at energy `lam⁻¹ - 1`), and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer` (a unit inner form-gap minimizer supplies the eigenvector), with direct `SU(2)` specializations `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector` and `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer`, and the `SU(2)` minimizer eigenvector `su2_ymK0Inner_ground_state_of_minimizer`, and the concrete conjugation-free `SU(2)` bridge `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`, with the resolvent-to-eigenvector bridge specialized as `su2_ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen` the converse eigen-to-resolvent bridge as `su2_ymK0Inner_eigen_to_resolvent_eigen`, the resolvent numerical-range bound as `su2_ymK0_friedrichsResolvent_numericalRange_bound`, and the nonnegative top eigenvector `su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector` from compactness and positivity improving, with positive resolvent norm `su2_ymK0_friedrichsResolvent_norm_ne_zero` giving a nonnegative unit inner eigenvector at energy `‖(P + 1)⁻¹‖⁻¹ - 1` via `su2_ymK0Inner_exists_nonnegative_unit_eigenvector_of_resolvent_compact_positivityImproving`; the compact-resolvent interface (`formRieszCLM`, `friedrichsResolvent_eq_formExt_comp_formRiesz`, `isCompactOperator_friedrichsResolvent_of_formExt`, `galerkinFormExt`, `galerkinFormExt_range_le`, `isCompactOperator_galerkinFormExt`, `isCompactOperator_formExt_of_tail_tendsto`, and `ymK0CompactFormEmbedding` with `ymK0_compactFormEmbedding_of_tail_tendsto`, `ymK0_compact_resolvent_of_compact_formExt`, `ymK0_compact_resolvent_of_tail_tendsto`, and the Galerkin-tail equivalence `isCompactOperator_tendsto_norm_sub_starProjection_comp` / `ymK0_compactFormEmbedding_iff_tail_tendsto`), and the `k = 0` inner spectral PVM `ymK0InnerCayleyCLM`, `ymK0InnerEnergy`, `ymK0InnerPvm`, `pvmMeasure_ymK0InnerPvm`, `HasK0InnerFriedrichsFormGap`, `ymK0Inner_coercive_of_formGap`, conditional gap projection `ymK0InnerPvm_Ioo_zero_gap_eq_zero`, and unconditional projections `ymK0InnerPvm_Ioo_zero_gap_eq_zero_of_gap` / `suN_ymK0InnerPvm_Ioo_zero_gap_eq_zero`, positivity/no-zero-mass results `ymK0InnerPvm_Iio_zero_eq_zero` / `ymK0InnerPvm_singleton_zero_eq_zero`, and the strengthened `Iio` projection `ymK0InnerPvm_Iio_gap_eq_zero` / `ymK0InnerPvm_Iio_zero_gap_eq_zero_of_gap` / `suN_ymK0InnerPvm_Iio_gap_eq_zero`, the variational minimizer-to-eigenvector theorem `ground_state_eigenvector_of_formGap` with `k = 0` specialization `ymK0Inner_ground_state_of_minimizer`, the bottom-energy spectral projection results `ymK0InnerPvm_singleton_ground_eq_self` / `ymK0InnerPvm_ground_minimizer_eq_self` / `ymK0InnerPvm_ground_minimizer_ne_zero`, the characterization `ymK0InnerPvm_singleton_eq_self_iff_eigen`, the range eigenvector result `ymK0InnerPvm_singleton_range_eigen`, and the conditional simplicity results `HasK0InnerSimpleGroundState` / `ymK0InnerPvm_eq_inner_smul_of_simple_ground` / `ymK0InnerPvm_rank_one_of_simple`, the simple-ground-state geometry results `ymK0InnerPvm_simple_ground_range_eq_span` / `ymK0InnerPvm_simple_ground_apply_eq_zero_iff` / `ymK0InnerPvm_simple_ground_excited_support` (range `ℂ • ψ`, kernel `ψ⊥`, and vectors orthogonal to `ψ` fixed by the projection onto `(μ, ∞)`), the strict-gap and uniqueness results `ymK0Inner_simple_ground_strict_gap_off_ground` / `ymK0Inner_minimizer_unique_up_to_phase` / `ymK0Inner_simple_ground_of_rank_one` (orthogonal nonzero domain vectors have strictly higher quadratic form, unit minimizers are unique up to phase, and the rank-one projection condition conversely gives a simple ground state), the excited-projection identity `ymK0InnerPvm_simple_ground_excited_projection_eq_sub` (the spectral projection onto `(μ, ∞)` equals `φ ↦ φ - ⟪ψ, φ⟫ ψ`), and the variational characterization `ymK0Inner_quadForm_inf_eq` (`μ` is the infimum of the quadratic form over unit Friedrichs-domain vectors), and `ymK0_abelian_no_gap` (QED $g = 0$ negative control with form infimum $0$). The compact-operator eigenvector theorem `exists_unit_eigenvector_of_isCompactOperator_pos`, with `friedrichsResolvent_exists_unit_eigenvector_of_compact` / `ymK0Inner_exists_unit_eigenvector_of_compact_resolvent` / `ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding`, gives a unit inner eigenvector at a real energy from compactness of the `k = 0` inner resolvent or form embedding, with direct `SU(2)` specializations `su2_ymK0Inner_exists_unit_eigenvector_of_compact_resolvent` / `su2_ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding`, and unconditional `SU(2)` compositions `su2_ymK0_friedrichsResolvent_isCompactOperator` / `su2_ymK0Inner_exists_unit_eigenvector` / `su2_ymK0Inner_exists_unit_eigenvector_pos` / `su2_ymK0Inner_exists_resolvent_unit_eigenvector` (`g ≠ 0`), plus the positivity-improving-compactness discharges `su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector_of_positivityImproving` / `su2_ymK0Inner_exists_nonnegative_unit_eigenvector_pos_of_positivityImproving` and their strict-positivity upgrades `su2_ymK0_friedrichsResolvent_top_eigenvector_strictlyPositive_of_positivityImproving` / `su2_ymK0Inner_exists_strictlyPositive_unit_eigenvector_pos_of_positivityImproving`, with top resolvent eigenvector simplicity `su2_ymK0_friedrichsResolvent_top_eigenvector_unique_of_positivityImproving`, the explicit top-energy `HasK0InnerSimpleGroundState` specialization `su2_hasK0InnerSimpleGroundState_top_of_positivityImproving`, the sharp top-energy form gap `su2_ymK0_friedrichs_form_gap_top`, the unconditional strict positivity of the top energy `su2_ymK0_friedrichs_form_gap_top_pos` (`g ≠ 0`), and the resulting excited-state orthogonal-complement form gap `su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving` (under positivity improving, `δ > 0`), with the operator corollaries `su2_ymK0Inner_no_excited_eigenvalue_below_gap_of_positivityImproving` (no orthogonal-complement real eigenvalue below `μ + δ`) and `su2_ymK0Inner_excited_coercive_of_positivityImproving` (excited-state coercivity off the top ground vector), which also gives the explicit excited-resolvent contraction bound `su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving` with constant `1 / (μ + δ + 1)` off the top ground vector, its zero-momentum fibre transfer `su2_ymK0FiberModel_zero_excited_resolvent_bound_of_positivityImproving` via the `q = 0` domain and resolvent equalities, the fibre excited-state form-gap, no-eigenvalue and coercivity transfers `su2_ymK0FiberModel_zero_exists_excited_form_gap_of_positivityImproving` / `su2_ymK0FiberModel_zero_no_excited_eigenvalue_below_gap_of_positivityImproving` / `su2_ymK0FiberModel_zero_excited_coercive_of_positivityImproving` (using the explicit operator comparison `su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe`), and the top-energy `SU(2)` inner PVM package `su2_ymK0InnerPvm_top_ground_projection_of_positivityImproving` (`p (Iio μ) = 0`, `p (Ioo 0 μ) = 0`, rank-one projection at `{μ}`, and the complementary `(μ, ∞)` projection); the geometric iterate decay `su2_ymK0Inner_excited_resolvent_iterate_bound_of_positivityImproving` / `su2_ymK0FiberModel_zero_excited_resolvent_iterate_bound_of_positivityImproving` gives `‖(P + 1)⁻¹ ^ n u‖ ≤ (1 / (μ + δ + 1))^n ‖u‖` on `ψ⊥` for every `n`; the abstract compact positive self-adjoint spectral-gap theorem `compact_pos_selfAdjoint_gap_of_simple` (using the CFC estimate `norm_sq_le_opNorm_mul_re_inner_of_pos`) and, with compact resolvent (or compact form embedding) plus simplicity, a uniform quadratic-form gap on the ground-state orthogonal complement via `friedrichsOp_form_gap_of_compact_resolvent_simple` / `ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple` / `ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple`, with direct `SU(2)` specializations `su2_ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple` / `su2_ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple`. Step 2b strong-resolvent continuity is proved at the abstract positive-form-perturbation level (`posSquarePerturb`, `posSquarePerturb_quadForm`, `form_expr_le_resolvent_inner`, `re_inner_posSquarePerturb_le`, `friedrichsResolvent_posSquarePerturb_isSelfAdjoint`, `friedrichsResolvent_posSquarePerturb_shift`, `tendsto_posSquarePerturb_on_shift_range`, `tendsto_inner_posSquarePerturb`, `tendsto_friedrichsResolvent_posSquarePerturb`) and concretely for the fixed-direction momentum cross potential on the $k = 0$ core (`kFiberCrossForm`, `kFiberCrossOp`, `kFiberCrossOp_sym`, `kFiberCrossOp_nonneg`, `ymK0_shiftRange_dense`, `ymK0_fiber_strong_resolvent_continuity` / `su2_ymK0_fiber_strong_resolvent_continuity`), and the fixed-momentum fibre model `ymK0FiberForm` / `ymK0FiberModel` is identified on the core by `kFiberCrossOp_quadForm`, `ymK0FiberModel_quadForm_eq`, `ymK0FiberModel_quadForm_eq_posSquarePerturb`, `kFiberCrossForm_smul`, `ymK0FiberPosSymOp`, `ymK0FiberModel_quadForm_eq_fiberPosSymOp`, the operator-level identification `ymK0FiberModelPosSymOp` / `ymK0FiberPosSymOp_op_eq` / `ymK0FiberPosSymOp_eq_fiberModelPosSymOp`, and the fibre model's own strong-resolvent continuity `ymK0_fiberModel_strong_resolvent_continuity` / `su2_ymK0_fiberModel_strong_resolvent_continuity` / `ymK0_fiberModel_op_strong_resolvent_continuity` / `su2_ymK0_fiberModel_op_strong_resolvent_continuity`, and each fixed-momentum fibre inherits the positive `k = 0` form gap (`ymK0FiberModel_inner_gap`, `ymK0FiberModelPosSymOp_inner_gap`, `ymK0FiberPosSymOp_inner_gap`) together with its bundled Friedrichs realization (`ymK0FiberModelPosSymOp_dense`, `ymK0FiberModelFriedrichsUSA`, `ymK0FiberModel_friedrichs_form_gap`, `ymK0FiberModel_friedrichs_coercive`), its form-completion norm bound and resolvent numerical-range bound (`ymK0FiberModel_formSpace_norm_bound`, `ymK0FiberModel_friedrichsResolvent_numericalRange_bound`), and their `SU(2)` specializations (`su2_ymK0FiberModel_friedrichs_form_gap`, `su2_ymK0FiberModel_friedrichs_coercive`, `su2_ymK0FiberModel_friedrichsResolvent_numericalRange_bound`), the fibre closure floor in norm form with no zero-energy or sub-gap closure eigenvalues (`ymK0FiberModel_closure_floor`, `ymK0FiberModel_closure_norm_gap`, `ymK0FiberModel_clExt_eq_zero_iff`, `ymK0FiberModel_no_low_eigenvalues`, `su2_ymK0FiberModel_closure_floor`, `su2_ymK0FiberModel_closure_norm_gap`, `su2_ymK0FiberModel_no_low_eigenvalues`), and the bundled fibre Friedrichs operator has no zero-energy state and no sub-gap eigenvalue (`ymK0FiberModel_friedrichs_op_eq_zero_iff`, `ymK0FiberModel_friedrichs_no_low_eigenvalues`, `su2_ymK0FiberModel_friedrichs_op_eq_zero_iff`, `su2_ymK0FiberModel_friedrichs_no_low_eigenvalues`), and the `q = 0` fibre endpoint is identified with the `k = 0` model at operator level (`ymK0FiberPosSymOp_zero`, `ymK0FiberModelPosSymOp_zero_eq`, `ymK0FiberModel_zero_innerHam_eq`, `ymK0FiberModel_zero_friedrichsResolvent_eq`, `ymK0FiberModel_zero_inner_esa`, `ymK0FiberModel_zero_outerHam_eq`, `ymK0FiberModel_zero_outer_esa`, `ymK0FiberModel_zero_friedrichs_domain_eq`, `su2_ymK0FiberModelPosSymOp_zero_eq`, `su2_ymK0FiberModel_zero_friedrichsResolvent_eq`, `su2_ymK0FiberModel_zero_inner_esa`, `su2_ymK0FiberModel_zero_outerHam_eq`, `su2_ymK0FiberModel_zero_outer_esa`, `su2_ymK0FiberModel_zero_friedrichs_domain_eq`), the full-momentum-vector continuity at `q = 0` (`re_inner_posSquarePerturb_mono`, `norm_sub_posSquarePerturb_sq_le`, `tendsto_friedrichsResolvent_of_dominated_posSquarePerturb`, `kFiberCoordOp` with `kFiberCoordOp_sym` / `kFiberCoordOp_nonneg` / `kFiberCoordOp_quadForm`, `kFiberCrossOp_quadForm_le_coord` / `kFiberCrossOp_quadForm_le_coord_core`, and `ymK0_fiberModel_strong_resolvent_continuity_momentum` / `su2_ymK0_fiberModel_strong_resolvent_continuity_momentum`). **Global $SU(N)$ colour-rotation symmetry (proved):** the spatial-colour orthogonal matrix `ymK0ColorMat` applies `adFlow G d t` on each spatial colour multiplet; the inner Hamiltonian is covariant (`rotPoly_ymK0Color_X`, `ymK0Model_innerHam_pgLp`, `ymK0ColorFlowOp_comm_innerHam`) and the induced unitary `ymK0ColorFlowOp` commutes with the inner Stone flow and inner PVM (`ymK0ColorFlowOp_comm_stoneFlows`, `ymK0ColorFlowOp_comm_innerStoneFlow`, `ymK0ColorFlowOp_comm_ymK0InnerPvm`), preserves real vectors (`ymK0ColorFlowOp_l2Real`), composes additively (`ymK0ColorFlowOp_comp`), and fixes a simple real ground eigenvector for every rotation (`ymK0_simpleGround_real_colorInvariant`), all audited `[propext, Classical.choice, Quot.sound]` only. Remaining open steps to the physical 1-Universe excitation mass gap $\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$: Step 2b only for the full `book.tex` momentum-constraint measure / observable-limit identification of $h(\vec{k}) \to h(\vec{0})$ beyond the positive cross-potential perturbation (full $q \to 0$ strong-resolvent continuity now proved), Step 3c (positivity improving of the concrete resolvent, i.e. Perron–Frobenius simplicity; existence of a unit eigenvector is supplied by the proved Step 3b compactness `ymK0_compactFormEmbedding_of_confining` / `suN_ymK0_compactFormEmbedding` / `su2_ymK0_compactFormEmbedding`, obtained via `htrunc_tail_bound_of_ann`, `approxFormExt`, and `isCompactOperator_formExt_of_confining`), `SM7` quantitative SIRK lower bounds, $n \ge 2$ relative momenta, and the Clay/OS 4D continuum Yang–Mills mass gap.
- **Track B — Center-of-Mass Real-Time In-In FRG Effective-Theory Track (SEPARATE):** Formulate a center-of-mass Schwinger–Keldysh (in-in) Wetterich flow with Mehler Gaussian regulator on `L²(ℝ³_k × ℝ^{3 N_c}_A)` using center-of-mass $\vec{P}_{\mathrm{tot}} = \vec{0}$ `DensityMix` translation-averaged ensembles (mirroring [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean) and avoiding the non-trace-class continuous-$L^2$ literal $\int \lvert x\rangle\langle x\rvert p(x)\,dx$) for complementary non-proof deliverables: 1-loop asymptotic freedom $\beta(g) = -\frac{11 N_c}{48\pi^2}g^3$, modified Slavnov–Taylor identity (mSTI) symmetry monitoring, gauge-invariant composite glueball correlators, and Shift-Invert SIRK benchmarking (mirroring [`PHI4_ININ_FRG_PLAN.md`](PHI4_ININ_FRG_PLAN.md)). Track B does NOT replace Track A and makes NO claim on the open Clay/OS continuum mass gap.

### 2026-12-25 Forensic Audit & Next Atomic Work Order (`Y14`–`Y18`)

#### Four-part completeness matrix (verified against live Lean & Rust, 2026-12-25)

| Track | Current proved baseline | Remaining gaps / forensic catches |
|---|---|---|
| **1. Existence & uniqueness (`book.tex` formalism)** | **COMPLETE (2026-12-25)** in [`ChapterYangMillsExistenceUniqueness.lean`](BookProof/Qym/ChapterYangMillsExistenceUniqueness.lean) (audited in [`Work/YangMillsExistenceUniquenessAudit.lean`](Work/YangMillsExistenceUniquenessAudit.lean): 31/31 declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, zero `sorry`) for `ymMomContModel` (`L²(ℝ³_k × ℝ^{3 N_c}_A)`), `ymK0Model` (`L²(ℝ^{3 N_c}_A)`), and `99`-coord `ymHamiltonian`: ESA + unique self-adjoint extensions & Stone groups (`ymMomCont_inner_unique_selfAdjointExtension`, `ymMomCont_outer_unique_selfAdjointExtension`, `ymMomCont_innerStoneFlow_unique`, `ymMomCont_outerStoneFlow_unique`), unconditional $\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}$ (`ymMomCont_outerStoneFlow_eq_gammaBosonic`) & $n$-Universe pure-power factorization (`ymMomCont_outer_purePow_return_amplitude`), spatial-translation group `U(a)`/`Γ(U(a))` commuting with inner/outer Stone flows & global $SU(N)$ colour rotations (`ymMomContTranslationU_comm_innerStoneFlow`, `ymMomContOuterTranslationU_comm_outerStoneFlow`, `ymMomContTranslationU_comm_colorFlow`, `ymMomContOuterTranslationU_comm_outerColorFlow`), Dirac momentum-constraint obstructions & `DensityMix` invariance (`ymMomCont_no_translation_invariant_nonzero_vector`, `ymMomCont_pure_projector_not_translation_invariant`, `ymMomCont_const_k_not_square_integrable`, `ymTranslationMix_return_amplitude_eq`, `ymOuterTranslationMix_return_amplitude_eq`), **general bounded continuous-in-$\vec{k}$ observable limit `Y15a`** (`ymMomCont_k0_bounded_continuous_observable_limit`, `ymMomCont_k0_translation_phase_limit`), closed global-$SU(N)$ colour-singlet invariant subspaces with restricted unitary flows (`ymMomContInnerSinglet`, `ymMomContOuterSinglet`, `ymMomContInnerSingletFlow`, `ymMomContOuterSingletFlow`), algebraic BRST cohomology descent on `ker Ω / im Ω` with unique descended Hamiltonian (`ymMomContBrstHam`, `ymMomContBrstHam_unique`) and ghost-vacuum singlet equivalence (`ymMomCont_brst_ghostVac_iff_gauss_zero`), and bundled `suN_ymMomCont_existence_and_uniqueness` / `su2_ymMomCont_existence_and_uniqueness` / `su3_ymMomCont_existence_and_uniqueness`. `Y4` (`HamControlsChargeOnCore`) remains **REFUTED** on the `99`-coord jet core by `not_hamControlsChargeOnCore`. | Formally distinct **Clay/OS 4D continuum Yang–Mills wording** remains **OPEN**; $n \ge 2$ relative-momentum scattering and spectral mass gap (`Y14`, `Y15b`) remain separate tracks. |
| **2. Spectral mass gap (`SM8` / `SM7`)** | **2026-12-25 breakthroughs — `Y14` & qualitative `k = 0` excitation gap PROVED UNCONDITIONALLY for all $SU(N)$ ($N \ge 2, g \ne 0$):** [`ChapterYangMillsK0FreeResolvent.lean`](BookProof/Qym/ChapterYangMillsK0FreeResolvent.lean) and [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) (audited in [`Work/YangMillsK0MassGapAudit.lean`](Work/YangMillsK0MassGapAudit.lean): 18/18 declarations strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`) discharge `Y14` positivity improving (`ymK0_friedrichsResolvent_positivityImproving`) with **no** Brownian motion, Feynman–Kac, or Trotter product formula (Gaussian heat kernel, truncated-potential Neumann series, support commutation, 1D `H¹`-slice connectedness), proving the unconditional physical 1-Universe rest-frame (`k = 0`) excitation mass gap $M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0$, global-$SU(N)$ colour-singlet sector inheritance, and PVM spectral gap for all $SU(N)$ (`N ≥ 2, g ≠ 0`), plus explicit `SU(2)` and `SU(3)` specializations (`suN`/`su2`/`su3_ymK0Inner_exists_excited_form_gap`, `suN`/`su2`/`su3_ymK0Inner_singlet_excited_mass_gap`, `suN`/`su3_ymK0InnerPvm_excited_spectral_gap`, `su2_ymK0InnerPvm_top_ground_projection`, `su2_ymK0FiberModel_zero_exists_excited_form_gap`), building on [`ChapterYangMillsK0ExcitationGap.lean`](BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean) (Step 3b Rellich compact resolvent, Step 2b `q → 0` strong-resolvent continuity, `ymK0_simpleGround_real_colorInvariant`). Finite-core dyadic witnesses (`YN13`) verified in [`ChapterYangMillsExcitationGapCert.lean`](BookProof/Qym/ChapterYangMillsExcitationGapCert.lean) (`SU(2)` `η_lower = 0.606258430`, `SU(3)` `η_lower = 22.208670909`). | **Qualitative `k = 0` excitation mass gap is CLOSED (`Y14` DONE).** Quantitative infinite-space `SM7` lower bound still needs **`YA8(a)`** Hermite tail coercivity `‖Q R_g Q‖` and **`YA8(b)`** $C$-decaying boundary leakage `‖Q R_g P‖` (`Y15b`). Empty $\Omega_{\mathrm{out}}$, unshifted `U4` floor $\lambda_0(h) \ge \mu > 0$, qualitative/quantitative rest-frame excitation gap $M_{\mathrm{phys}} > 0$, and formally distinct Clay/OS 4D continuum gap remain strictly separated. |
| **3. Bounded error of SIRK numerical predictions (`Y8` / `SM2`)** | Degree-`+4` Hermite boundary-band algebra, signed Duhamel `.T` overlap (`duhamel_signed_amplitude_bound_ym`), Schur-complement algebra (`ChapterYangMillsResolventBudget.lean`), and 6×6 `weyl_expression` dyadic check (`ChapterYangMillsDynamicLiveCert.lean`). | **Four forensic catches (`Y16a`–`Y16d`):** **`Y16a`** [`ChapterYangMillsDynamicOps.lean:1647`](BookProof/Qym/ChapterYangMillsDynamicOps.lean#L1647) defines `ym_flowSymbol t z := phi4_flowSymbol t 0 z = Complex.exp (t / z)`, inheriting PHI4's damped-Euclidean symbol bug (hardcoding `γ = 0` and wrong sign for unitary complex-shift `X = (H - iγ)⁻¹` whose true symbol is `exp(tγ - it/z)`), and `ym_sirk_apriori_complexShift_decay` (lines 1679–1709) passes the full `n ≥ 0` series with **no `(r/R)^m` Krylov-rank decay factor** and no wiring to `ymInnerStoneFlow` or `ymMomContModel`. **`Y16b`** `ym_window_sirk_coupling_norm_le`, `ym_window_flow_error_uniform_bound`, and `ym_window_return_prob_error_uniform_bound` (`ChapterYangMillsDynamicOps.lean:1166–1230`) carry the non-decaying `(C + 1)^{L/2}` factor; discharging a uniform-in-time weighted Hermite moment bound `∀ s ∈ [0, t], ‖(N+1)^k U(s)ψ‖ ≤ M` is required for true $O((C+1)^{-k} t)$ cutoff decay. **`Y16c`** `ymMomContModel` (`L²(ℝ³_k × ℝ^{3 N_c}_A)`) has **zero** dynamical SIRK error, Dyson perturbation, or live-certificate Lean modules (`DynamicOps`, `DynamicLiveCert`, `DysonPerturbation` target only `99`-coord `ymHamiltonian`). **`Y16d`** `ChapterYangMillsDynamicLiveCert.lean` still takes `hw_dom`, `hw_deriv`, `hr_eq`, `hrem` as abstract hypotheses on 6×6 `weyl_expression` and certifies only diagonal return probability; upgrade to PHI4 `W3` (`ChapterScalarLiveCharge.lean`) zero-hypothesis in-kernel `(V, HV, G, c)` verification on continuous 12-coord `YangMillsMomCont` plus two-seed off-diagonal transition certificates. |
| **4. Low-$g$ $SU(2)$ perturbation theory & commutator homomorphism (`Y9`–`Y10`)** | Exact polynomial split `ymPolyG = h₀ + g V₃ + g² V₄` on `99`-coord `ymHamiltonian`, bounded-CLM Duhamel remainder (`BoundedDysonRemainder`), Fock Lie-bracket homomorphism on `99`-coord core, and live Rust `qym_perturbation_sirk` benchmark. | [`ChapterYangMillsDysonPerturbation.lean`](BookProof/Qym/ChapterYangMillsDysonPerturbation.lean) covers only `99`-coord `ymPolyG` and bounded CLMs; it needs unbounded Stone-flow Duhamel $O(g^2)$ / $O(g^4)$ remainders for direct-Fourier `ymMomContModel` (`h₀ + g² V₄`, $V_3 = 0$) on `polyGaussCore`, plus multi-particle `[dΓ(h₀), dΓ(V₄)] = dΓ([h₀, V₄])` and 2-particle `Sym²` factorization on `hbosonicFock`. |

#### Next atomic work order (`Y14`–`Y18`)

| ID | Target & scope | Required deliverable | Done criterion |
|---|---|---|---|
| **`Y14`** | **DONE (2026-12-25)** — unconditional `k = 0` excitation gap + arbitrary-$SU(N)$ & colour-singlet lift | [`ChapterYangMillsK0FreeResolvent.lean`](BookProof/Qym/ChapterYangMillsK0FreeResolvent.lean) and [`ChapterYangMillsK0MassGap.lean`](BookProof/Qym/ChapterYangMillsK0MassGap.lean) prove: (a) unconditional positivity improving `ymK0_friedrichsResolvent_positivityImproving` of `friedrichsResolvent (ymK0PosSymOp Nc g fabc)` on $L^2(\mathbb{R}^{3 N_c}_A)$ via Gaussian heat kernel, truncated-potential Neumann series, support commutation, and 1D `H¹`-slice connectedness (no Brownian motion, Feynman–Kac, or Trotter formula); (b) unconditional `SU(N)` (`N ≥ 2, g ≠ 0`), `SU(2)`, and `SU(3)` top-eigenvector, excited-form-gap, excited-resolvent, and PVM spectral-gap theorems; (c) global-$SU(N)$ colour-singlet sector inheritance (`suN`/`su2`/`su3_ymK0Inner_singlet_excited_mass_gap`). | Audited in [`Work/YangMillsK0MassGapAudit.lean`](Work/YangMillsK0MassGapAudit.lean): 18/18 theorems strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`. Verified via `lake env lean` against cached oleans because `BookProof/Phi4/ChapterScalarSirkIntegration.lean` has an unrelated concurrent dirty-tree failure at line 4212. Quantitative `SM7`/`Y15b` and Clay/OS 4D continuum gap remain separate and OPEN. |
| **`Y15`** | Step 2b general bounded observable limit (**`Y15a` DONE 2026-12-25**) & `SM7` infinite-space tail/Schur floor (**`Y15b` OPEN**) | (a) **DONE:** [`ChapterYangMillsExistenceUniqueness.lean`](BookProof/Qym/ChapterYangMillsExistenceUniqueness.lean) proves `ymMomCont_k0_bounded_continuous_observable_limit` and `ymMomCont_k0_translation_phase_limit` (extending `ymMomCont_k0_quadratic_observable_limit` to all bounded strongly measurable `f : (Fin 3 → ℝ) → ℂ` continuous at `0`, plus QYM `DensityMix` translation ensembles, feeding [`cftproof.md`](cftproof.md) **`WR7`**); (b) **OPEN:** discharge `YA8(a)` Hermite tail coercivity `‖Q R_g Q‖` and `YA8(b)` $C$-decaying boundary leakage `‖Q R_g P‖` to upgrade `ChapterYangMillsExcitationGapCert.lean` from a finite-core witness to a quantitative infinite-space lower bound on $M_{\mathrm{phys}}(g)$. | `Y15a` audited (`[propext, Classical.choice, Quot.sound]` only); `Y15b` tail/leakage hypotheses remain open; Clay/OS 4D continuum wording stays explicitly separate. |
| **`Y16`** | **`Y16a` DONE; `Y16b` conditional interface DONE, Hermite Taylor-to-flow limit passage DONE (unconditional bound OPEN: summability of the ladder moment majorant); `Y16c` DONE (2026-12-26); `Y16d` diagonal + off-diagonal interfaces, live dynamic scalar certificate, live/final `(V, HV, G, c)` matrix-data kernel checks, transition interval terms, and scalar transition-amplitude bound DONE, infinite-dimensional matrix-to-model link OPEN (2026-12-29)** — Fix SIRK dynamical bugs & port zero-hypothesis live-matrix + off-diagonal certification to `ymMomContModel` | Fix **`Y16a`** (true unitary complex-shift symbol `exp(tγ + i t/z)` + degree-$m$ `(r/R)^m` Krylov remainder wired to Stone flows), **`Y16b`** (uniform-in-time Hermite moment bound for $O((C+1)^{-k} t)$ decay), **`Y16c`** (port `ChapterYangMillsDynamicOps` to continuous 12-/27-coord `ymMomContModel`), and **`Y16d`** (PHI4 `W3`-style zero-hypothesis `(V, HV, G, c)` dyadic matrix cert + two-seed off-diagonal transition certificates on `YangMillsMomCont`). | Zero damped-Euclidean sign bugs; `O((r/R)^m)` and `O((C+1)^{-k} t)` decay explicit; live `YangMillsMomCont` cert checks all matrix identities in-kernel with no abstract `hw_dom`/`hr_eq`/`hrem` hypotheses. |
| **`Y17`** | **Split, Fock commutator lift, 2-particle `Sym²` factorization, conditional unbounded Duhamel/Dyson remainder (2026-12-26), truncated free-flow residual estimate (2026-12-27), explicit ladder bounds for the window constants, finite-window `O(g⁴)` Dyson remainder, quartic ladder order evaluation `L₄ = 4` (2026-12-28), and explicit constructive quartic ladder constant `K₄` formula replacing the opaque `Classical.choose` constant, and exact `SU(2)` evaluation `K₄(0) = 7827577896960` (2026-12-29) DONE; promoted `YN14` test 4 passed** — Unbounded $SU(2)$ `ymMomContModel` Dyson perturbation remainder & multi-particle commutator lift | Formalize $h_{\mathrm{QYM}}^{\mathrm{cont}}(g) = h_0 + g^2 V_4$ ($V_3 = 0$) Stone-flow Duhamel $O(g^2)$ and $O(g^4)$ remainder bounds on `polyGaussCore` (eliminating `BoundedDysonRemainder`'s CLM restriction), plus `[dΓ(h₀), dΓ(V₄)] = dΓ([h₀, V₄])` and 2-particle `Sym²` Dyson factorization on `hbosonicFock`. | Audited in `Work/`; matches promoted `fock_sirk/tests/qym_perturbation_sirk.rs` (`YN14`). |
| **`Y18`** | Cross-repo gates, nanoda & Rust/Cadabra sync | Keep Lean `Work/*Audit.lean` (`[propext, Classical.choice, Quot.sound]` only), strict `cadabra2-cli` replay (`FAIL 0`), promoted `qym_perturbation_sirk` test (`YN14`), and `check-links` / `check-non-claims` / `check-mass-gap-claims` / `check-mass-gap-spec-parity` all green. | All gates exit `0`; external nanoda verification status recorded honestly. **Status (2026-12-28):** `check-links`, `doc_index --check`, `import_components --check`, `check-mass-gap-claims`, `check-non-claims`, `check-mass-gap-spec-parity`, `qym_perturbation_sirk` (`4 passed; 0 failed`), and `qym_live_certificate` (`7 passed; 0 failed`) pass. `check-gitbook-drift` now scans `../unfer/pcnl/*.md` and records reviewed sibling-engine citation `qg_starobinsky_vielbein_hamiltonian_full` in `scripts/gitbook-non-lean-citations.txt`; `health.sh` passes. |

**Status (2026-12-25): `Y16a` (QYM unitary symbol) DONE.**
`BookProof/Qym/ChapterYangMillsDynamicOps.lean` now separates the historical
damped-Euclidean symbol (`ym_euclideanFlowSymbol`) from the true unitary
complex-shift symbol `ym_flowSymbol t γ z = exp(t γ + i t / z)`.  It proves
`ym_flowSymbol_spectralPoint` (`= exp(-i t E)` at `ym_spectralPoint γ E`),
the lower-half-plane bound `ym_flowSymbol_lowerHalfPlane_bound`
(`‖·‖ ≤ exp(t γ)` on `z.im < 0`), measurability and the unit arc bound, the
explicit Taylor majorant `ym_flowSymbol_taylor_bound`, the degree-`N` remainder
`ym_flowSymbol_taylor_remainder` showing the `(r / R)^N` Krylov decay, the
Borel-calculus identification `ym_flowSymbol_innerStoneFlow` (`ymInnerEnergyCLM`
of the arc symbol equals `ymInnerStoneFlow`), and the true vector spectral tail
`ymInnerPvm_tail_tendsto_zero`.  `ym_sirk_apriori_complexShift_decay` now uses
the unitary symbol and the `exp(t γ + t / (‖c‖ - R))` majorant.
`Work/YangMillsDynamicLiveCertAudit.lean` reports only
`[propext, Classical.choice, Quot.sound]`.

**Status (2026-12-26): `Y16c` continuous-momentum DynamicOps port DONE.**
The port now covers the full `ChapterYangMillsDynamicOps` toolkit on
`ymMomContModel`: `ChapterYangMillsMomContDynamic.lean` (time reversal, Dyson,
resolvent/Stone convergence, degree-`+4` boundary band, SIRK reconstruction),
`ChapterYangMillsMomContSirk.lean` (Crouzeix domain, flow error, real-shift
decay, shift-invert numerical ball, restart accumulation, Euclidean contraction),
and `ChapterYangMillsMomContCutoff.lean` (ladder order, residual/truncation
estimates, SIRK coupling, Duhamel tail, `O((C+1)^{-k} t)` cutoff and return
probability error, observable leakage, and the continuous-window
`IsUniformYMWindowMomentBound` interface).  `ChapterYangMillsMomContDynamic.lean`
starts the port of `ChapterYangMillsDynamicOps` to `ymMomContModel`.  It proves inner time reversal
for any self-adjoint extension (`ymMomCont_inner_time_reversal`,
`ymMomCont_inner_time_reversal_seed`), the generic rectangular-model time reversal
and signed Duhamel amplitude bound (`model_inner_time_reversal`,
`model_duhamel_signed_amplitude_bound`), the conditional unbounded `O(g^k)` Dyson
remainder bound (`model_unbounded_dyson_remainder_bound`,
`ymMomCont_unbounded_dyson_remainder_bound`), finite Mehler-window resolvent/Stone
convergence (`ymMomContWindow`, `ymMomContWindowHam`,
`ymMomCont_window_solve_convergence`), the degree-`+4` polynomial forms
(`totalDegree_form_ymMomContModel_le_two`,
`totalDegree_innerHam_ymMomCont_poly_le`), and the degree-`+4` boundary-band
inclusion (`ymMomCont_window_boundary_band_bound`), the window embedding and SIRK
reconstruction/complement identities (`ymMomContWindowV` through
`ymMomCont_window_truncDefect_eq_sirk_block`), and the low-window vanishing
lemmas (`ymMomCont_window_polyWindow_truncDefect_eq_zero`,
`ymMomCont_window_truncGen_apply_of_low`,
`ymMomCont_window_sirk_coupling_apply_eq_zero`,
`ymMomCont_window_opProj_eq_truncGen_add_defect`).  All are audited in
`Work/YangMillsMomContAudit.lean` with closure only
`[propext, Classical.choice, Quot.sound]`.  `ChapterYangMillsMomContLiveCert.lean` adds the continuous-momentum
Taylor–Duhamel return interface
(`model_taylor_duhamel_return_bound`, `ymMomCont_taylor_duhamel_return_bound`)
and the two-seed off-diagonal transition interfaces
(`model_duhamel_transition_amplitude_bound`,
`model_transition_taylor_duhamel_return_bound`,
`ymMomCont_transition_taylor_duhamel_return_bound`)
for any self-adjoint extension of `ymMomContModel.innerHam`.  The continuous
dynamic live scalar data are now transcribed: `ymMomCont_live_dynamic_return_certificate`
in `ChapterYangMillsMomContLiveCert.lean` uses the exported amplitude
`(1134299253093731 / 2^51, -5325430666346073 / 2^53)` and Duhamel bound
`730855339299821 / 2^52` to enclose the return probability in `[3/10, 1]`.
`ChapterYangMillsMomContLiveMatrixData.lean` now transcribes the live
`(V, HV, G, c)` data of `../unfer/target/qym_dynamic_live_cert_yang_mills.json`
as exact `2 ^ 108`-scaled integer pairs and kernel-checks the finite matrix
bounds: `ymLiveV_frob_le`, `ymLiveHV_frob_le`, `ymLiveG_frob_le`,
`ymLiveC_frob_le`, `ymLiveV_gram_defect_le`, `ymLiveHV_sub_VG_frob_le`,
`ymLive_minusIHV_sub_VG_frob_le`, `ymLive_VstarHV_sub_iG_frob_le`, and the
degree-8 matrix Taylor amplitude match `ymLive_taylorAmp_export_bound`.  These
are finite-window matrix-data checks; they do not yet connect to the infinite-
dimensional `ymMomContModel` Stone flow.  `ChapterYangMillsMomContTransitionMatrixData.lean`
also transcribes the transition `final` block `(V, HV, G, c)` (rank `5`, `601`
rows) and kernel-checks the same eight finite matrix bounds
(`ymTransFinalV_frob_le` through `ymTransFinalVstarHV_sub_iG_frob_le`); the
transition `initial` block is exactly the verified live block.
`ChapterYangMillsMomContTransitionCert.lean` transcribes the exported
`initial_interval` terms and proves `ymMomCont_live_transition_amplitude_bound`,
which bounds the two-seed transition difference by `amplitude_bound.hi` for
any self-adjoint extension of `ymMomContModel 3 1 su2Fabc`.  The remaining
`Y16d` item is the link from finite matrix data to the infinite-dimensional
model path (the Rust exporter test `qym_live_certificate` passes
`7 passed; 0 failed` and writes the continuous `YangMillsMomCont` dynamic and
`0->k0^2` / `0->A00^2` transition payloads to `../unfer/target/`; their full
Lean path/model transcription is still OPEN); the unconditional `Y16b` moment
bound also remains OPEN.

**Status (2026-12-25): `Y16b` conditional interface DONE.**
`BookProof/Qym/ChapterYangMillsDynamicOps.lean` adds the windowed Yang–Mills
trajectory `ymWindowTrajectory`, its window membership
`ymWindowTrajectory_mem`, the `C`-uniform weighted Hermite moment condition
`IsUniformYMWindowMomentBound`, and the conditional decaying-rate theorems
`ym_window_cutoff_rate_uniform` and `ym_window_return_prob_error_uniform`
(`O((C + 1)^{-k} t)` with no hidden `C`-dependence in `M`).  The unconditional
proof of `IsUniformYMWindowMomentBound` from a fixed core seed remains OPEN, as
in the PHI4 `X2` partial status.  The same conditional interface is now also
available on `ymMomContModel` in `ChapterYangMillsMomContCutoff.lean`
(`ymMomContWindowTrajectory`, `ymMomCont_window_cutoff_rate_uniform`,
`ymMomCont_window_return_prob_error_uniform`).  New module
`BookProof/Qym/ChapterYangMillsMomContMoment.lean` proves the compressed-generator
ladder estimate `ymMomCont_truncGen_le_ladder`, its iterated power bound
`ymMomCont_truncGen_pow_le`, and the `C`-uniform finite Taylor-partial-sum
moment bound `ymMomCont_window_taylorPartial_hn_le` (audited in
`Work/YangMillsMomContAudit.lean`, closure only `[propext, Classical.choice,
Quot.sound]`).  The same module now proves the Taylor partial sums converge in
norm to the windowed flow (`ymMomCont_window_taylorPartial_tendsto`), the
lower-semicontinuity lemma `hn_le_of_tendsto`, the trajectory-window
membership and split lemmas (`ymMomContWindowTrajectory_mem_of_le`,
`flow_truncGen_eq_projOp_add`), and the limit-passage theorem
`ymMomCont_window_isUniformMomentBound_of_summable`: the uniform-weighted
Hermite moment bound follows from summability of the explicit Taylor moment
majorant for a polynomial seed.  Discharging `IsUniformYMWindowMomentBound`
unconditionally therefore reduces to summability of that majorant (the ladder
constants are still the opaque `Classical.choose` values, so no growth bound
is obtained; this remains OPEN).  The `Y16d` live dynamic scalar
certificate, finite live/final-block matrix data, transition interval terms,
and scalar transition-amplitude bound are DONE; the infinite-dimensional
matrix-to-model link remains OPEN.

**Status (2026-12-25): `Y17` first pieces DONE.**
`BookProof/Qym/ChapterYangMillsMomCont.lean` proves the perturbation split
`ymMomCont_innerHam_eq_free_add_g_sq_quartic`:
`(ymMomContModel Nc g fabc).innerHam = ymMomContFreeHam + g² • ymMomContQuarticHam`
on `polyGaussCore`, with `freeForm`, `unitCommForm`, `commForm_scale`, and the
core evaluation lemma `weylPoly_apply_pgLp`.  There is no `O(g)` or `O(g³)`
term.  The new module `BookProof/Qym/ChapterYangMillsMomContPerturbation.lean`
defines the core operators `ymMomContFreeCoreOp`, `ymMomContQuarticCoreOp`, their
Fock lifts `ymMomContFreeFock`, `ymMomContQuarticFock`, and proves the
Fock-space commutator lift `ymMomContFock_comm_free_quartic`:
`[dΓ(h₀), dΓ(V₄)] = dΓ([h₀, V₄])` on the completed bosonic Fock domain.
Both modules are audited in `Work/YangMillsMomContAudit.lean` with closure only
`[propext, Classical.choice, Quot.sound]`.  `ChapterYangMillsMomContPerturbation.lean`
also proves the operator-level core split
`ymMomCont_coreOp_add_g_sq_eq_innerHam` (`h₀ + g² V₄ = innerHam` on the core)
and the symmetry of the two core operators on `polyGaussCore`
(`ymMomContFreeCoreOp_symmetricOn`, `ymMomContQuarticCoreOp_symmetricOn`).
`BookProof/Qym/ChapterYangMillsTwoParticleFactorization.lean` lifts the
ordered two-particle first-order Dyson factorization to the full tensor power
(`twoParticleProductSum_eq_dGammaSum`), the symmetric two-particle sector
(`dGammaSector_twoParticle_factorization`), and the symmetric Fock two-particle
level (`dGammaBosonicFockOp_twoParticle_factorization`), audited in
`Work/YangMillsDysonPerturbationAudit.lean`.  The unbounded Duhamel/Dyson `O(g²)` and `O(g⁴)` remainder bounds: the unbounded Duhamel state-error identity
`ymMomCont_exists_unbounded_duhamel_state_error` and the conditional order-`g^k`
bound `ymMomCont_unbounded_dyson_remainder_bound` are proved in
`ChapterYangMillsMomContDynamic.lean`.  `ChapterYangMillsMomContPerturbation.lean`
also proves the quadratic free model and its flow (`ymMomContFreeModel`,
`ymMomContFreeHam_eq_freeModel`, `ymMomCont_free_flow`) and the concrete
interaction-picture `O(g²)` estimate
`ymMomCont_free_flow_interaction_picture_bound`: on the free Stone curve
`w(s) = e^{-i s h₀} ψ` lying in the Gauss core and the full extension domain,
with core quartic action bounded by `C`, the defect equals `i g² V₄ w(s)` and
`‖e^{-itT} ψ - e^{-it h₀} ψ‖ ≤ |g|² C t`.  `ChapterYangMillsMomContTruncatedPerturbation.lean` replaces the free Stone
curve by the compressed free flow on `polyWindow (3 + 3 Nc) C`, whose orbit
stays in the Gauss core and in `T.domain` by construction, and proves the
concrete residual estimate
`ymMomCont_truncated_free_flow_residual_bound`:
`‖T.stoneU t ψ - e^{-it P T₀ P} ψ‖ ≤ (|g|² L_C + D_C) ‖ψ‖ t`, where `L_C` is
the operator norm of the quartic form restricted to the window
(`ymMomContQuarticWindowOp`, `ymMomContQuarticWindowNorm`) and `D_C` is the
discarded-block norm `‖truncDefect T₀ (polyWindow C)‖`.  `ChapterYangMillsMomContTruncatedPerturbation.lean` also bounds both window
constants by the Hermite ladder constants:
`ymMomContQuarticWindowNorm_le` gives `L_C ≤ √(K₄ (C+1)^{L₄})` and
`ymMomCont_free_truncDefect_norm_le` gives `D_C ≤ √(K₀ (C+1)^{L₀})` for `C ≥ 4`,
using the quartic polynomial ladder order (`ymMomContQuarticPolyHam`,
`ymMomContQuarticLadderOrder`, `ymMomContQuarticLadderConst`) and the `g = 0`
full-model cutoff bound.  The explicit residual estimate
`ymMomCont_truncated_free_flow_residual_bound_explicit` replaces `L_C`/`D_C` in
`ymMomCont_truncated_free_flow_residual_bound` by these ladder expressions.  The
finite-window Dyson expansion proves the improved `O(g⁴)` remainder:
`ymMomCont_windowTrunc_sub_norm_le` bounds the compressed generator difference
`‖P T P - P T₀ P‖ ≤ |g|² L_C`,
`ymMomCont_unbounded_flow_window_dyson_error` gives the general `K`-th order
remainder `(|g|² L_C t)^{K+1}/(K+1)!`, and
`ymMomCont_unbounded_flow_window_dyson_error_first_order` specializes to the
first-order corrected curve with the explicit ladder bound and the `O(|g|⁴)`
remainder `((|g|² √(K₄ (C+1)^{L₄}) t)² / 2) ‖x‖`.  The quartic ladder
order is now evaluated explicitly: the quartic potential has total degree at most
`4` (`totalDegree_ymMomContQuarticPotential_le_four`), multiplication by a
degree-`4` polynomial has ladder order `4`
(`ymMomContQuarticPolyHam_ladderOrd_four`), and
`ymMomContQuarticLadderOrder_eval` records `L₄ = 4`.  The promoted Rust test
`fock_sirk/tests/qym_perturbation_sirk.rs` (`YN14`) passes `4 passed; 0 failed`.
The quartic ladder constant is now explicit: `ymMomContQuarticPoly` is the
polynomial `Q₄ = ½ ∑_q (unitCommForm q)²`, `ymMomContQuarticLadderConst` is the
finite real number `2^{|supp Q₄|} ∑_s ‖coeff_s Q₄‖² ∏_{j<deg s} (2 + 2^{m+j+1})`,
and `hn_ymMomContQuartic_le` follows from the constructive `mulL` ladder bound
`hn_mulL_le_explicit` (exponent `m + 4`, no `Classical.choose`).  For concrete
`SU(2)` at `m = 0`, `ymMomContQuarticLadderConst_su2` evaluates the constant
exactly: `K₄ = 2^27 * (27/2) * 4320 = 7827577896960` (support `27` degree-`4`
monomials; coefficient norm-square sum `27/2`; `cxProd 0 4 = 4320`).

**Verification commands (run from the repository named in each line; never concurrent):**

```bash
# Lean (timepiece)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"
lake build BookProof.Qym.<ChangedModule> Work.<AuditModule>
# Rust / fixtures / Cadabra (unfer)
cd ../unfer
cargo test -p fock_sirk --release --lib sm_defect
cargo test -p fock_sirk --release --test qym_mass_gap --test qcd_mass_gap_certified
nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict
bash scripts/check-mass-gap-claims
```

**PHI4 and Verso-book lessons carried into this work order:** protect the exact `book.tex`
arena with a DO/DO NOT table; keep realization (ESA/Stone/Friedrichs) separate from
coercivity and from the continuum limit; reuse the book's proved unconditional
second-quantization/Friedrichs and finite-precision/reader theorems; record the book's
refuted gates (`not_wCommBound_ymHermCol`, `not_monomialDomination`,
`not_quartic_relativeBound`, symmetric `ritzInf = 0`) as hard negative boundaries instead
of retrying them; replace hypothesis-only/example certificates by live exact Rust→Lean
data with outward intervals and an external nanoda check; use strict pinned-tool replay,
byte-identical fixtures, and focused Cargo/Lean checks; audit every new theorem; and keep
the physical mass gap as an explicit open boundary rather than a consequence of a
truncated number.

### 2026-12-18 Post-PHI4 (`V1`–`V4`/`W1`–`W5`) Lessons & Next Wave (`Y6`–`Y11`)

Companion cross-repo plans: [`QYM analytic & Cadabra2 plan`](../unfer/docs/QYM_ANALYTIC_PLAN.md) ·
[`QYM numerical Hashimoto–SIRK plan`](../unfer/docs/QYM_NUMERICAL_PLAN.md) ·
[`PLAN_MASS_GAP.md`](../unfer/PLAN_MASS_GAP.md).

**Three architectural corrections absorbed from PHI4 (`V1`–`V4` & `W1`–`W5`):**

1. **Why constant-`rmax` Gershgorin (`Y1`) is finite-window only:** In
   [`ChapterYangMillsLiveCert.lean`](BookProof/Qym/ChapterYangMillsLiveCert.lean), the
   hypothesis `hrow : ∀ i ≥ m, ∑ |entry i j| ≤ rmaxQ` with a global constant `rmaxQ` cannot
   hold on the unbounded degree-4 `ymHamiltonian` on `L²(ℝ⁹⁹)` (off-diagonal quartic rows
   grow as `O(deg²)`). `ChapterYangMillsLiveCert.lean` is therefore strictly a finite-window
   (`6×6`) Gershgorin check. By contrast, PHI4 `V1`–`V3` certify **dynamical** evolutions
   via degree-`+4` boundary-band truncation
   ([`ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean)), real-shift `C = 1`
   Euclidean decay, and degree-`d` Taylor–Duhamel `.T` bilinear bounds
   ([`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean) +
   `sm_defect::amplitude_interval_terms` + `crtSystem_47`), which do hold on unbounded cores.
2. **Three strictly separated QYM operators in `book.tex`'s nested-Fock formalism:** Keep distinct:
   (a) the **direct-Fourier continuous-momentum QYM Hamiltonian** `ymMomContModel` on
   `L²(ℝ³_k × ℝ^{3 N_c}_A)` (`12` coords for `SU(2)`, `27` for `SU(3)`): on `book.tex`'s
   decoupled inner space `L²(ℝ³_x × ℝ^{3 N_c}_A)`, `[∂_{x_j}, A_{k a}] = 0` and
   `∂_{x_j}† = -∂_{x_j}` make `U_{i a} = ε_{ijk} ∂_{x_j} A_{k a}` anti-Hermitian while
   `W_{i a} = -(g/2) ε_{ijk} f_{abc} A_{j b} A_{k c}` is Hermitian, so in
   `½ B_{i a}† B_{i a} = ½(-U_{i a} + W_{i a})(U_{i a} + W_{i a})` the cubic cross term
   `½[W_{i a}, U_{i a}] = 0` vanishes identically! Because spatial derivatives enter **only in
   quadratic order**, the 3D Fourier transform maps `∂_{x_j} ↦ i k_j` directly into
   momentum **without convolution** and without 72 derivative-jet coordinates, giving
   `h_QYM^cont(k, A) = ½|π|² + ½|k×A|² + (g²/8) Σ (f_{abc} A_{jb} A_{kc})² = h_0 + g² V_4`
   (the exact QYM counterpart of PHI4 `momContModel`, retaining continuous dispersion and
   the nonabelian Simon quartic valley wall);
   (b) the first-order `99`-coord real-jet realization `ymHamiltonian` on `L²(ℝ⁹⁹ × ℤ₂³¹)`
   where `∂_j A_{k,a}` are promoted to `72` independent real multiplication coordinates
   (also convolution-free), producing the local cubic polynomial `-g(∇×A)·(A×A)`; and
   (c) classical spatial-profile momentum-packet convolutions
   ([`qym_magnetic_packet.cdb`](../unfer/docs/qym_magnetic_packet.cdb)), where classical
   `A(x)` profiles introduce a Fourier-convolution cubic cross term as a comparison control.
3. **Lie-bracket homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])` and Van Loan Dyson checks:**
   While products do not factor through `dΓ` (`dΓ(A)dΓ(B) ≠ dΓ(AB)`), commutators lift
   identically on every multi-particle Fock sector — carrying `[G_a, G_b] = i f_{abc} G_c`
   and `[H, G_a] = 0` directly to all outer states. On direct-Fourier `h_QYM^cont(g) = h_0 + g² V_4`,
   perturbation is purely quadratic in `g²` with zero convolution; on the `99`-coord jet
   model `ymPolyG` (`ChapterYangMillsDysonPerturbation.lean`) and the classical-packet /
   2-mode comparison controls, `h_QYM(g) = h_0 + g V_3 + g² V_4` (where `h_0` is free QED)
   enables exact `O(g³)` Van Loan Dyson checks against Shift-Invert Hashimoto–SIRK.

**Next atomic work order (`Y6`–`Y11`, alongside the still-open `Y2` `NarrowingInterface` and `Y3` non-diagonal `dΓ` lift boundary, with `Y4` `HamControlsChargeOnCore` now REFUTED on the `99`-coordinate jet core):**

| ID | Gap / task | Required deliverable | Done criterion |
|---|---|---|---|
| **Y6** | Unconditional Friedrichs/Stone-flow `n`-particle factorization on `hbosonicFock` | Instantiate [`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean) directly onto `ymHamiltonian` on `hbosonicFock (L²(ℝ⁹⁹))`: prove `ym_outerStoneFlow_eq_gammaBosonic` (`Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}`), `ym_outer_purePow_return_amplitude`, and `|P_n - P_1^n| ≤ n ε_1` — without waiting on `Y3`'s `ℓ²(Conf)` reindexing. | Targeted module builds; `sorry`-free; `[propext, Classical.choice, Quot.sound]` only. |
| **Y7** | Pushforward Borel PVMs, symmetry commutation, and `Γ(conjL2)` | Following [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean), construct `ymInnerPvm` / `ymOuterPvm` via `Pvm.map`, Stone-flow/resolvent Borel IDs, conditional gap projection `ymOuterPvm.p (0, μ) = 0`, `R`-reflection and `SU(3)` color-rotation PVM commutation (`pvm_comm_of_comm_unitary`), and `outerConj = Γ(conjL2)`. | Targeted module builds; `0` axioms; no unproved `μ > 0` assumed unconditionally. |
| **Y8** | PHI4 4-layer SIRK telescope & dynamical CRT live certificate (`V1`–`V3`) | Transfer `ChapterScalarAmplitudeDefect` (signed Duhamel `.T` bound), degree-`+4` boundary-band cutoff decay `O((C+1)^{-k} t)` (`ChapterScalarWindows` pattern), real-shift `C = 1` Euclidean contraction `e^{-tH}`, and a live Shift-Invert dyadic certificate `ChapterYangMillsDynamicLiveCert.lean` (`crtSystem_47` + `phi4_taylor_duhamel_return_bound` on `weyl_expression` / `qym_magnetic_packet`), avoiding global `hrow`. | Targeted Lean + `qym_live_certificate` Rust exporter pass (`PASS / FAIL 0`). |
| **Y9** | Lie-bracket homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])` on `hbosonicFock` | Share core theorem `dGamma_comm_eq_comm_dGamma` with PHI4 `W4`; lift inner Gauss-law algebra `[G_a, G_b] = i f_{abc} G_c`, `[H, G_a] = 0`, and interaction-picture conjugation `e^{is dΓ(h₀)} dΓ(V_{3,4}) e^{-is dΓ(h₀)} = dΓ(V_{3,4,I}(s))` to all finite-particle sectors (contrasting `dΓ(A)dΓ(B) ≠ dΓ(AB)`). | Targeted module builds; audited in `Work/`; consistent with Rust `< 1e-12` checks. |
| **Y10** | Quadratic-in-`g` Dyson perturbation remainder (`h_0 + g V_3 + g² V_4`) | Prove `O(g^{K+1})` Duhamel remainder bounds on finite-moment core states where `h_0` is free QED, plus 2-particle `U₂^(1) = U₁^(0) ∨ U₁^(1) + U₁^(1) ∨ U₁^(0)` factorization, matching `../unfer/docs/QYM_NUMERICAL_PLAN.md` (`YN1`). | Targeted module builds; audited in `Work/`; matches Van Loan `PT2` vs SIRK crossover. |
| **Y11** | Direct-Fourier continuous-momentum QYM `ymMomContModel` | Formalize `ymMomContModel` on continuous `L²(ℝ³_k × ℝ^{3 N_c}_A)` (`SU(2)` 12-coord / `SU(3)` 27-coord) obtained by direct 3D Fourier transform without convolution (`[W_{ia}, U_{ia}] = 0` on decoupled `(x, A)`, so spatial derivatives appear only quadratically), proving continuous-momentum ESA, Friedrichs flow, and continuous Simon-valley dispersion contrast — kept strictly separate from the `99`-coord real-jet realization. | Targeted module builds; audited; no discrete momentum space or mixing with `99`-coord jet terms. |

**Status (2026-12-18): Y6 DONE.** `BookProof/Qym/ChapterYangMillsFriedrichsFlow.lean`
instantiates `BookProof.SecondQuantizationFriedrichs` on
`ymHamiltonian (coreRepPoly 99) fabc` over `L²(ℝ⁹⁹)`:
`ymPosSymOp`, `ymInnerFriedrichsUSA`, `ymOuterFriedrichsUSA`,
`ym_outerStoneFlow_eq_gammaBosonic`, `ymPurePowBosonicState`,
`ym_outer_purePow_return_amplitude`, `ym_outer_purePow_return_prob_eq`,
`ym_outer_return_prob_error`, and `ym_outer_return_prob_power_error`
(`|Pₙ - P₁ⁿ| ≤ n ε₁`). `Work/QymFriedrichsFlowAudit.lean` reports only
`[propext, Classical.choice, Quot.sound]`. No `Y2`/`Y3`/`Y4` input is used.

**Status (2026-12-18): Y7 DONE.** `BookProof/Qym/ChapterYangMillsSpectralPvm.lean`
imports the scalar spectral-PVM toolkit and constructs the Yang–Mills one-particle and
bosonic PVMs `ymInnerPvm` / `ymOuterPvm` via `Pvm.map`, proves the Stone-flow and
resolvent Borel identities (`ymInner_borelCalculus_exp_eq_stoneFlow`,
`ymOuter_borelCalculus_exp_eq_stoneFlow`, and the four `*_res_*_eq` identities),
proves the conditional inner gap projection `ymInnerPvm_Ioo_zero_gap_eq_zero` from
`HasOneParticleFormGapPoly fabc μ`, and the conditional outer gap projection
`ymOuterPvm_Ioo_zero_gap_eq_zero` from the explicit `HasOuterZeroVacuumFormGap fabc μ`
(the transfer from the one-particle gap to the outer gap is not proved here).  For
symmetries it gives the generic Stone-flow PVM criterion
`ym_pvm_comm_of_comm_stoneFlow`, concrete involutive field-parity
`ymReflectionU` and color-rotation `ymColourRotationU` (from `gaussFlowOp`), and
conditional commutation theorems for the inner PVM; unconditional extension-domain
commutation would need the open `Y4` graph-norm input.  For time reversal it defines
`ymPurePowBosonicState`, the antilinear lift `ymOuterConj = Γ(conjL2)` with
`ymOuterConj_apply`, `ymOuterConj_involutive`, `norm_ymOuterConj`,
`inner_ymOuterConj`, `ymOuterConj_purePowBosonicState`, and the conditional outer
intertwining `ymOuterConj_outerStoneFlow_of_oneParticle` (explicit one-particle
`conjL2` time-reversal hypothesis).  `Work/YangMillsSpectralPvmAudit.lean` reports
only `[propext, Classical.choice, Quot.sound]`; no `μ > 0` is assumed unconditionally.

**Status (2026-12-18): Y8 DONE.** `BookProof/Qym/ChapterYangMillsDynamicOps.lean`
proves the Yang–Mills transfer: `starP_ymPoly`, `ymHamiltonian_pgLp`, inner time reversal
`ymInner_time_reversal` / `ymInner_time_reversal_seed`, signed Duhamel bound
`duhamel_signed_amplitude_bound_ym`, degree-`+4` boundary-band cutoff decay
(`ym_window_boundary_band_bound` through `ym_window_cutoff_rate_of_hn_moment_bound`),
real-shift `C = 1` Euclidean contractions `ymInnerEuclideanFlow` / `ymOuterEuclideanFlow`,
and SIRK numerical-ball bounds `ym_shiftInvert_numBall`,
`ym_sirk_apriori_realShift_decay`, `ym_sirk_numericalBall_error_bound`, and
`ym_sirk_apriori_complexShift_decay`.  `BookProof/Qym/ChapterYangMillsDynamicLiveCert.lean`
proves `ym_taylor_duhamel_return_bound`, transcribes the Rust dynamic exporter
(`qym_certificate::qym_dynamic_certificate_json`, `g = 0.5, n_max = 2, t = 0.05`,
Taylor degree `4`) into `qymDynAmpRe`, `qymDynAmpIm`, and `qymDynDuh`, checks the
kernel arithmetic in `qymDyn_arithmetic` and `qymDyn_crt_range`, and proves
`qym_live_dynamic_return_certificate` on `crtSystem_47`.  The targeted Rust test
`qym_live_certificate` passes `3 passed; 0 failed` (`PASS / FAIL 0`), including the
deterministic dynamic exporter.  `Work/YangMillsDynamicLiveCertAudit.lean` audits the
declarations.  No mass-gap, continuum, or global `hrow` claim is made.

**Status (2026-12-18): Y10 DONE for the bounded remainder core and Rust `YN1`.**
`BookProof/Qym/ChapterYangMillsDysonPerturbation.lean` defines the free operator
`ymFreePoly`, cubic interaction `ymCubicPoly`, quartic interaction `ymQuarticPoly`,
and the coupling family `ymPolyG g fabc = ymFreePoly + g V₃ + g² V₄`.  It proves
the exact split `ymPoly_eq_free_add_cubic_add_quartic`, `ymPolyG_one`,
`ymPolyG_zero`, and the abelian vanishing `ymPolyG_abelian`.  On ordered
two-particle tensors it defines `twoParticleProductSum A B = A ∨ B + B ∨ A`
and proves `twoParticle_first_order_factorization`: `id ∨ A + A ∨ id = dΓ(A)`
on `purePow` states.  The bounded-generator section defines the interaction-picture
Picard iterates `dysonPhi`/`dysonPsi`, proves the derivative and factorial-convolution
bounds `dysonPhi_diff_bound` and `norm_flow_sub_of_residual`, and proves
`dyson_remainder_bound`: after `K + 1` Picard terms the bounded self-adjoint
generator `H₀ + V` has error at most
`(‖V‖ t)^(K+1) ‖x‖ / (K+1)!`.  The Rust `YN1` exporter
`../unfer/fock_sirk/examples/qym_perturbation_sirk.rs` passes with commutator
errors `≤1.2e-15`, Van Loan scaling `PT0=10×, PT1=100×, PT2=1000×`, and
`g = 2` SIRK error `1.545e-9` versus `PT2` error `1.775e-4`.  The unbounded
`h₀ + g V₃ + g² V₄` Duhamel remainder remains an explicit open boundary; no
global-domain unbounded Dyson statement is claimed.
`Work/YangMillsDysonPerturbationAudit.lean` audits the module.

**Status (2026-12-18): Y9 DONE (algebraic/bounded core).**
`BookProof/Qym/ChapterYangMillsFockAlgebra.lean` shares the scalar `W4`
commutator theorem as `dGamma_comm_eq_comm_dGamma`, proves linearity of
`hbosonicFockOp`, and lifts the Gauss-constraint algebra to the completed
bosonic Fock domain: `ymGaussCore_bracket`, `ymFockGauss_bracket`
(`[dΓ(𝒢_c), dΓ(𝒢_e)] = Σ_h f_{ceh} dΓ(𝒢_h)`), together with
`ymHamCore_comm_gaussCore` and `ymFockHam_comm_gauss` (`[dΓ(H), dΓ(𝒢_d)] = 0`).
It also proves the generic interaction-picture conjugation identity
`gammaPow_dGammaSum_conj` on every finite tensor power for bounded unitary
one-particle maps `U, Uinv` and bounded `V`: `Γ(U) dΓ(V) Γ(Uinv) =
dΓ(U V Uinv)`, specialized to every self-adjoint generator's Stone flow as
`gammaPow_dGammaSum_conj_stoneU`.  The unbounded `V_{3,4}` specialization
remains an explicit boundary; no global-domain unbounded
commutator or mass-gap claim is made.  `Work/YangMillsFockAlgebraAudit.lean`
audits all declarations.

**Status (2026-12-19): Y11 DONE.**
`BookProof/Qym/ChapterYangMillsMomCont.lean` defines the direct-Fourier continuous-momentum
Yang–Mills operator `ymMomContModel (Nc : ℕ) (g : ℝ) fabc` on
`Model (3 + 3 Nc) (3 Nc) (3 Nc + 3 Nc)` over `L²(ℝ³_k × ℝ^{3 Nc}_A)` (with the
`12`-coordinate `SU(2)` instance `su2MomContModel` and `27`-coordinate `SU(3)` instance
`su3MomContModel`). On `book.tex`'s decoupled `(x, A)` Hilbert space, spatial derivatives
enter only quadratically (`[W_{ia}, U_{ia}] = 0`), so the 3D Fourier transform maps
`∂_{x_j} ↦ i k_j` directly into momentum without convolution:
`½|π|² + ½|k × A|² + ½ Σ_{i,a} ((g/2) Σ_{j,l} ε_{ijl} f_{abc} A_{j,b} A_{l,c})²`;
it proves continuous-momentum essential self-adjointness
(`ymMomCont_inner_esa`, `su2MomCont_inner_esa`, `su3MomCont_inner_esa`), symmetry
and non-negativity, the Friedrichs positive extension
(`ymMomCont_positive_extension`), the Stone flow (`ymMomCont_inner_flow`), and the
second-quantized outer ESA (`ymMomCont_outer_esa`).  The continuous Simon-valley
dispersion contrast is proved pointwise: `ymMomCont_valley_potential_zero` shows
the parallel valley configuration `A_{0,a} = c` at momentum `k₀ e₀` has zero
potential, `ymMomCont_transverse_potential` computes the transverse branch
`A_{2,a} = c` potential as `½ Nc k₀² c²` (gapless continuous dispersion), and
`ymMomCont_su2_wall` shows the non-abelian constant `SU(2)` configuration
`A_{0,0} = A_{1,1} = 1` at `k = 0` costs `½ g²`.  The model is strictly separate
from the `99`-coordinate cubic-derivative model: it uses no discrete momentum
lattice and no `99`-coord term.  `Work/YangMillsMomContAudit.lean` reports only
`[propext, Classical.choice, Quot.sound]`.

**Status (2026-12-20): Track B seeding `YA7(a)` formalized (potential factor).**
`BookProof/Qym/ChapterYangMillsLuscherScaling.lean` defines the `k = 0` polynomial
potential `commPotential Nc g fabc = ½ Σ_{i,a} (commForm Nc g fabc i a)^2` and proves the
exact dilation law `evalR_commPotential_dilation`:
`commPotential(g)(g^{-1/3} A) = g^{2/3} commPotential(1)(A)` for arbitrary real structure
constants.  The `SU(2)` and `SU(3)` instances are
`su2_evalR_commPotential_dilation` and `su3_evalR_commPotential_dilation`.
`Work/YangMillsLuscherScalingAudit.lean` reports only
`[propext, Classical.choice, Quot.sound]`.  The `YA7(b)` colour-singlet seeds (`seed0pp`, `seed2pp`, `seed2ppTraceless`, `seed0mp`) are
formalized in `BookProof/Qym/ChapterYangMillsGlueballSeeds.lean` with derivative invariance
(`colorDer_seed0pp`, `colorDer_seed2pp`, `colorDer_seed2ppTraceless`, `colorDer_seed0mp`,
the cubic case proved via `colorDer_seedTriple` and Jacobi), parity eigenvalues, and
`seed0pp`/`seed2pp` linear independence.

**Status (2026-12-21): Track B `YA7(c)` ratio conventions formalized.**
The same module separates the three ratio objects.  `nestedFockRatio` is the
zero-vacuum `book.tex` nested-Fock ratio `E_J/E_{0++}`; `excitationRatio` is the
Lüscher/lattice ratio `(E_J−E_0)/(E_{0++}−E_0)`; `lambdaYM` is the dimensionful
one-loop transmutation scale `μ·exp(−1/(2β₀g²))`.  `nestedFockRatio_scale` and
`excitationRatio_scale` prove common-scale invariance, `excitationRatio_shift` proves
shift invariance, `nestedFockRatio_shift_counterexample` separates the zero-vacuum
ratio from a shifted one, and `lambdaYM_pos`, `lambdaYM_scale_mu`, and
`lambdaYM_scale_mu_ne` record its homogeneity in `μ` and non-dimensionless nature.
`YN12`'s numerical glueball-ratio benchmark is DONE; `YN11`'s hybrid in-in FRG / coercivity-floor / closure / general-`fabc` benchmark is also DONE; `YN13`'s finite-core dyadic excitation-gap witness is DONE (`qym_excitation_gap_cert.rs`, exact records in `../unfer/target/qym_excitation_gap_cert_su2.json` and `_su3.json`, Lean verification `BookProof/Qym/ChapterYangMillsExcitationGapCert.lean` + `Work/QymExcitationGapAudit.lean`). `YA8(c)`'s explicit Schur-complement correction identity is formalized in `BookProof/Qym/ChapterYangMillsResolventBudget.lean` (`compressed_resolvent_schur_correction`, `schurTailTerm_norm_le`, `compressed_resolvent_error_le_tail`, `compressed_resolvent_eq_of_invariant`, plus the combined whole-space block bound `full_resolvent_error_le_schur_tail` and the conditional coercivity-gap form `full_resolvent_error_le_schur_gap`, which isolates the open `YA8(a)` input as the Schur-coercivity hypothesis `μ > 0`). The exact 2x2 rational mutation controls (`schurMutation_compressed_resolvent_ne`, `schurMutation_tailTerm_ne_zero`) show that dropping the Schur tail correction fails; four finite-dimensional full-space mutation controls (`fullMutation_correctionTerm_needed`, `fullMutation_PRQ_leakage_term_needed`, `fullMutation_QRP_leakage_term_needed`, `fullMutation_tail_term_needed`) show that each additive budget term of `full_resolvent_error_le_schur_tail` is needed. SIRK-wrapper reuse check: the existing `BookProof.Sirk.ChapterSirkEndToEnd` wrappers `sirk_error_le_budget`/`sirk_fullSpace_error_le_shiftInvert` are not directly parameterized by an arbitrary whole-space bound, and their `sirkTransferBudget` is the `‖A Q‖·‖R P‖` allocation rather than the Schur product; under `IsSelfAdjoint R`, `sirk_offblock_norm_eq` identifies the two leakage norms, so our tail terms match `sirkTailBudget`, but a literal wrapper reuse needs a separate Schur-budget adapter. That adapter is now provided: `sirkSchurTransferBudget` and `sirk_error_le_schur_gap` express `full_resolvent_error_le_schur_gap` in `sirkApprox` form with the leakage collapsed to one factor `2` by `sirk_offblock_norm_eq`. The `YA8(b)` leakage interface is now also formalized: `full_resolvent_error_le_schur_coupling` applies `sirk_leakage_le_of_tail_coupling` to replace both off-block leakage terms by `2 μ⁻¹ ‖Q A P‖ ‖B‖` (with `‖Q A P‖ ≤ ‖Q A V‖`), so the whole-space error needs only the boundary-band coupling norm, the Schur gap `μ`, and `‖B‖`; `compressed_resolvent_error_le_schur_coupling` sandwiches the whole-space error between `V` and `V*` to give the same budget directly for the finite-window error `‖V* R V - B‖`. The concrete vector-level boundary-band control is already supplied by `ym_window_boundary_band_bound` and `ym_window_residual_le_of_hn_moment` in `ChapterYangMillsDynamicOps`, and `ym_window_residual_uniform_bound` makes a finite boundary-band constant unconditional on every `polyWindow 99 C` by `hn_polyWindow_le`; `ym_window_truncDefect_norm_le` lifts it to an operator-norm bound on the discarded boundary block `truncDefect`, and `ym_window_opProj_eq_truncGen_add_defect` decomposes the projected Hamiltonian into the compressed generator plus its discarded boundary block, and `ym_window_truncGen_apply_of_low` shows the compressed generator agrees with the exact Hamiltonian on `polyWindow 99 (C - 4)`, and `ym_window_flow_error_uniform_bound` gives the resulting unconditional finite-window compressed-flow error, which `ym_window_return_prob_error_uniform_bound` converts into the finite-window return-probability error; the time-dependent-moment form is carried by `ym_window_hn_moment_bound`, `ym_window_return_prob_error_of_hn_moment_integral`, and `ym_window_return_prob_error_of_hn_moment_bound`; `ym_window_truncation_leakage_le` bounds the leakage of a bounded observable commuting with the inner Stone flow, and `ym_sirk_restart_accumulation` carries the SIRK restart-error accumulation to `ymInnerStoneFlow`, and `ym_window_restart_accumulation` accumulates the finite-window flow error over `n` restarts from a retained-window state; the concrete window embedding `ymWindowV` has `ymWindowV_sirkReconstruction` / `ymWindowV_sirkComplement` matching `projOp` and `1 - projOp`, and `ym_window_truncDefect_eq_sirk_block` identifies the discarded boundary block as the SIRK off-block `(1 - V V*) (T P)` with `ym_window_sirk_coupling_norm_le` giving its `C`-dependent norm bound and `ym_window_sirk_coupling_apply_eq_zero` recording its vanishing on `polyWindow 99 (C - 4)` (honest caveat: the constant grows with `C`, so it does not supply the decaying operator-norm `YA8(b)` leakage estimate). Audit: `Work/YangMillsResolventBudgetAudit.lean`, only `propext`, `Classical.choice`, `Quot.sound`. `YA8(d)`'s fibrewise scalar-subtraction algebra is also formalized there (`fibreShiftSub`, `physFibreShift`, `spectrumOf_physFibreShift`, `spectrumOf_physFibreShift_mem_iff`, `hasCompactResolventAt_physFibreShift_iff`, `zero_mem_spectrumOf_physFibreShift_iff`, `eigenvalue_physFibreShift`, `eigenvalue_physFibreShift_iff`, `eigenvalue_physFibreShift_zero_iff`, `excitationGap_physFibreShift`; `hasCompactResolventAt_perturb`, `hasCompactResolventAt_fibreShiftSub_perturb` and `hasCompactResolventAt_physFibreShift_perturb` record its stability under bounded perturbations satisfying `‖B‖ * ‖R‖ < 1`, and `isCompactOperator_resolvent_of_hasCompactResolventAt` / `hasCompactResolventAt_of_resolventAt` / `isCompactOperator_resolvent_iff_of_resolventAt` spread compactness from one resolvent point to every resolvent point and make it equivalent across any two resolvent points, `hasCompactResolventAt_iff_exists_resolventAt` records that onward compactness reduces to resolvent existence, and `hasCompactResolventAt_physFibreShift_iff_exists` carries that reduction through the physical fibre shift, `physFibreShift_zero` / `physFibreShift_physFibreShift` / `resolventAt_physFibreShift_zero_iff` record the shift composition and zero-shift resolvent, `mem_spectrumOf_of_eigenvector` shows every nonzero eigenvector makes its eigenvalue a spectral point, `eigenvalue_physFibreShift_zero_mem_spectrumOf` puts both `0` in the shifted spectrum and the subtracted ground energy in the original spectrum, and `hasCompactResolventAt_not_mem_spectrumOf` removes any compact-resolvent point from the spectrum, `resolventAt_unique` gives uniqueness of the bounded inverse at a fixed spectral parameter, and `hasCompactResolventAt_physFibreShift_zero_iff` specializes the shifted compact-resolvent equivalence to the physical zero point `h_phys(0) = 0`; audit `Work/YangMillsResolventBudgetAudit.lean`, only `propext`, `Classical.choice`, `Quot.sound`).  The analytic Hermite tail/leakage bounds (`YA8(a)`/`(b)`), the actual `k = 0` compact-resolvent / discrete-spectrum input (`YA8(d)`), and the physical/continuum claims stay OPEN.  No continuum
dimensional-transmutation value, physical GeV number, or mass-gap claim is made.

**Companion Rust/Cadabra remediation (`2026-12-19`):** On the `unfer` side, [`QYM analytic & Cadabra2 plan`](../unfer/docs/QYM_ANALYTIC_PLAN.md) (`YA1`–`YA5`) pins the exact untruncated `67`-component `h_QYM^cont(g) |0⟩` Mehler column (`49` all-even + `18` odd-pair `deg = 4` states with norm² `9 + 9 g⁴`, mean `81/8 + 9 g²`, variance `3033/32 + 63 g² + 99 g⁴`, and degree-4 tail `27 + 27 g⁴`) alongside continuous quantum `[Q_a^color, h_QYM^cont] = 0` and `[G_a^(0), h_QYM^cont(0)] = 0`. [`QYM numerical plan`](../unfer/docs/QYM_NUMERICAL_PLAN.md) (`YN6`–`YN12`) now has `YN6` and `YN7` DONE: `YangMillsMomCont::window_labels` uses the exact even-total-`k`/even-total-`A` sector and retains the odd-pair states; the module adds `color_charge(a)`/`abelian_gauss(a)` with unit tests pinning the 67-term vacuum-column moments and the continuous commutators; and `qym_perturbation_sirk.rs` now makes continuous 12-coordinate `YangMillsMomCont` (`h_0 + g² V_4`) the primary Van Loan Dyson vs Shift-Invert SIRK benchmark, replaces the fake 2-mode Schwinger-boson toy with physical `[Q_a, h] = 0`, `[Q_a, Q_b] = i ε_{abc} Q_c`, and `[G_a^{(0)}, h_0] = 0` checks on 1-/2-particle states, labels `weyl_expression` as a 2-mode comparison cell, and keeps `qym_magnetic_packet` as the classical-pullback convolution contrast. `YN8` is also DONE: `qym_live_certificate.rs` now builds dense finite-window references and asserts `|p_sirk - p_exact| <= duhamel_bound` plus exact return inside the exported interval for the Weyl, packet, and new continuous `YangMillsMomCont` live certificates, and `qym_dynamic_certificate_json` is marked as a non-SIRK finite-cell comparison helper. `YN9` is DONE: `qym_magnetic_packet.rs` now binds every rational field and return interval in `qym_rank2_amplitude_bound.json` to the live 6-state Weyl cell calculation. `YN10` is DONE: `check-mass-gap-claims`, `check-mass-gap-spec-parity`, `check-non-claims`, the targeted release suites (`qym_mass_gap`, `qcd_mass_gap_certified`, `qym_magnetic_packet`, `qym_live_certificate`), and strict `.cdb` replay (`PASS 39 FAIL 0 UNAVAILABLE 0 NOTE 4`) are all green. `YN11` is now DONE: [`qym_inin_frg.rs`](../unfer/nested_fock_algebra/src/qym_inin_frg.rs) adds the one-loop running coupling, Callan–Symanzik/Gaussian regulators and finite-weight `QymDensityMix` translation ensemble; `YangMillsMomCont` adds `hamiltonian_with_fabc` for general asymmetric structure constants; and [`qym_hybrid_benchmark.rs`](../unfer/fock_sirk/tests/qym_hybrid_benchmark.rs) (`5 passed`) checks the unshifted ground-energy floor on SU(2)/SU(3) windows, SU(3) closure and local-vs-global boundary, the Shift-Invert sweep over `g ∈ [0.1, 2.0]`, the FRG running-coupling scaling match, and the CS-regulated real-time pole estimate against the SIRK seed Ritz value (`3` nested-lib tests pass). `YN12` is now DONE: `YangMillsMomCont` supports SU(3) Gell-Mann structure constants (`n_color = 8`, 27 coordinates) and a `k = 0` Lüscher core; [`qym_glueball_ratios.rs`](../unfer/fock_sirk/tests/qym_glueball_ratios.rs) runs `solve_joint_sirk` from the `seed0pp`, traceless `seed2pp`, and cubic `seed0mp` seeds and verifies SU(2)/SU(3) singlet invariance, orthogonality, exact `g^{2/3}` scaling over `g ∈ {0.25, 0.5, 1.0, 2.0}`, and continuous-`k` ratios, with lattice anchors pinned separately as comparison only (`6 passed`).

*(Honest boundary: self-adjoint realization and conditional/windowed/finite-time certificates are proved only within their stated hypotheses; full-spectrum `ritzInf > 0` (`Y2`) is closed for the concrete operators, while `Y4`'s `HamControlsChargeOnCore` is REFUTED on the `99`-coordinate jet core by `not_hamControlsChargeOnCore`; continuum Yang–Mills existence on `L²(ℝ⁹⁹ × ℤ₂³¹)`, Osterwalder–Schrader axioms, and the continuum Millennium mass gap remain OPEN.)*

## The setting

The 3D gauge-fixed Yang–Mills Hamiltonian (`book.tex` ~7037–7120) is, in the Weyl
gauge and the Hermite basis, a **sum of squares** of the self-adjoint electric- and
magnetic-field operators,

```
H = ½ Σ (πⁱ_a)² + ½ Σ (B_{i a})²,
```

hence symmetric and bounded below by `0`.  `BookProof/Toolbox/ChapterWeylHamiltonian.lean`
already proves this for *bounded* fields (`weylHamiltonian_isPositive`); the
Friedrichs route needs the densely defined version.

## Part A — the Weyl-gauge Hamiltonian on a domain

| Item | Lean name | Status |
| :-- | :-- | :--: |
| A.1 `H = ½Σπᵢ² + ½ΣBₐ²` as an operator on an invariant domain | `weylOpDom`, `weylOp`, `weylOp_apply` | PROVED |
| A.2 symmetry on the domain | `weylOpDom_symmetricOn` | PROVED |
| A.3 the quadratic form is the sum of squares `½Σ‖πᵢx‖² + ½Σ‖Bₐx‖²` | `weylOpDom_quadForm` | PROVED |
| A.4 semi-boundedness (`H ≥ 0`), the hypothesis of Friedrichs | `weylOpDom_quadForm_nonneg` | PROVED |
| A.5 (already in the repository) the bounded case | `BookProof.WeylHamiltonian.weylHamiltonian_isPositive` | PROVED |

## Part B — the quadratic form and its closure

For an arbitrary symmetric positive `H` on a domain `D`:

| Item | Lean name | Status |
| :-- | :-- | :--: |
| B.1 the form `⟪x,y⟫_H = ⟪x,y⟫ + ⟪x,Hy⟫` and the form norm | `formInner`, `formNormSq`, `formNormSq_eq` | PROVED |
| B.2 the form is Hermitian | `formInner_conj_symm`, `re_formInner_swap` | PROVED |
| B.3 it dominates the ambient norm (`‖x‖² ≤ ‖x‖_H²`), hence is an inner product | `formNormSq_ge_normSq`, `formNormSq_nonneg` | PROVED |
| B.4 the expansions `‖x+y‖_H²`, `‖x−y‖_H²`, `‖x+ty‖_H²` | `formNormSq_add`, `formNormSq_sub`, `formNormSq_add_smul` | PROVED |
| B.5 **Cauchy–Schwarz** for the form | `re_formInner_sq_le` | PROVED |
| B.6 **closability of the form** — the analytic heart of the Friedrichs construction | `form_closable` | PROVED |
| B.7 the Weyl-gauge form is closable | `weylForm_closable` | PROVED |

B.6 says: if `xₙ` is Cauchy in the form norm and `xₙ → 0` in the ambient space,
then `‖xₙ‖_H → 0`.  Symmetry and positivity of `H` are exactly what the proof
uses; without closability the "closed form" of the Friedrichs construction would
not be well defined.

## Part C — the Friedrichs extension as a named theorem

| Item | Lean name | Status |
| :-- | :-- | :--: |
| C.1 what a positive self-adjoint extension *is* (domain, agreement, symmetry, positivity, adjoint condition) | `IsPositiveSelfAdjointExtension` | DEFINED |
| C.2 the Friedrichs theorem as an explicit hypothesis, applied | `friedrichs_extension_of_semibounded` | PROVED (hypothesis named) |
| C.3 the hypothesis is satisfiable (everywhere-defined case) | `friedrichs_hypothesis_satisfiable` | PROVED |
| C.4 the conclusion for the Weyl-gauge Hamiltonian, conditional on C.2 | `weyl_friedrichs_extension` | PROVED |
| C.5 the Friedrichs hypothesis **discharged by construction** for bounded operators on a dense domain | `friedrichs_of_bounded` | PROVED |
| C.6 symmetry and positivity pass from a dense domain to the whole space | `symmetricOn_top_of_dense`, `quadForm_top_nonneg_of_dense` | PROVED |
| C.7 the construction applies to a genuinely **proper** dense domain (in `ℓ²(ℕ,ℂ)`) | `friedrichs_bounded_proper_domain_example`, `not_mem_span_of_repr_ne_zero` | PROVED |
| C.8 the domain with the form inner product is an inner product space, and the form norm dominates the ambient norm | `PosSymOp`, `FormDom`, `FormDom.instCore`, `FormDom.norm_toAmbient_le` | PROVED |
| C.9 the form completion embeds into the ambient space (closability, no ghost vectors) | `FormDom.formExt`, `FormDom.inner_coe_eq`, `FormDom.formExt_injective` | PROVED |
| C.10 the resolvent `(H+1)⁻¹` by Riesz representation: bounded, injective, positive, self-adjoint, and inverse to `x ↦ x + Hx` | `FormDom.friedrichsResolvent`, `_isSelfAdjoint`, `_pos`, `_injective`, `_shift` | PROVED |
| C.11 **the Friedrichs theorem, no boundedness hypothesis**; C.2's named hypothesis discharged | `friedrichs_extension_exists_of_complete_explicit`, `friedrichs_hypothesis_holds_of_complete_explicit` | PROVED |
| C.12 the Weyl-gauge conclusion, unconditional | `weyl_friedrichs_extension_of_complete_explicit` | PROVED |

C.5–C.7 live in `BookProof/Qym/ChapterYangMillsFriedrichsLimit.lean`: on the bounded
class the extension is built, not assumed, and the domain may be a proper dense
subspace.  C.8–C.12 (`BookProof/Toolbox/ChapterFriedrichsExtension.lean`) go further and
**remove the named hypothesis of C.2 outright**: the classical form-completion
construction is carried out in Lean (form inner product → completion → Riesz
representation → `A = S⁻¹ − 1`), so every densely defined symmetric positive
operator — bounded or not — has a positive self-adjoint extension.  C.2–C.4 are
kept as the historical conditional statements they were.

References for C.2: K. Friedrichs, *Spektraltheorie halbbeschränkter Operatoren*,
Math. Ann. **109** (1934) 465–487; M. Reed & B. Simon, *Methods of Modern
Mathematical Physics*, Thm X.23.  It is a hypothesis, never an `axiom`.

## Part D — the Hashimoto/SIRK limit

| Item | Lean name | Status |
| :-- | :-- | :--: |
| D.1 the order-`n` Krylov best-approximation error is antitone in the order | `weylKrylov_bestApprox_antitone` | PROVED |
| D.2 for a cyclic seed the error tends to `0` | `weylKrylov_bestApprox_tendsto_zero` | PROVED |
| D.3 the numerical ranges of the SIRK orders nest (already in the repository) | `BookProof.ChapterH9.sirk_numRange_nested_orders` | PROVED |
| D.4 *the infinite Hashimoto limit selects the Friedrichs extension* | — | **CONJECTURE in general; PROVED in the bounded regime, D.8** |
| D.5 the Krylov projections converge strongly to the identity for a cyclic seed | `krylov_starProjection_tendsto` | PROVED |
| D.6 the SIRK compressions `Pₙ A Pₙ` of a bounded operator converge strongly to `A` | `sirkCompression`, `sirk_compression_tendsto` | PROVED |
| D.7 the limit is unique: no other bounded operator agrees with it on the Krylov flag | `sirk_limit_unique` | PROVED |
| D.8 **D.4 in the bounded regime**: the Hashimoto limit *is* the positive self-adjoint extension | `sirk_limit_eq_positive_selfadjoint_extension`, `weyl_friedrichs_bounded` | PROVED |
| D.9 the shift-invert selection theorem with the extension **constructed**, not assumed (unbounded) | `friedrichs_hashimoto_selects` | PROVED |
| D.10 the same for the Weyl-gauge Hamiltonian in the occupation-number realization | `weyl_hashimoto_selects_friedrichs` | PROVED |
| D.11 non-vacuity: a genuinely unbounded operator (`A eₙ = n eₙ` on `ℓ²(ℕ,ℂ)`) | `unbounded_friedrichs_example` | PROVED |
| D.12 **the continuous flow `e^{-itA}` for the QYM Hamiltonian** — the abstract Stone theorem (2026-08-20e) applied to the extension of C.11 | `BookProof.StoneBridge`: `unboundedSelfAdjointOf`, `IsStoneFlow`, `exists_stone_flow_of_selfAdjointExtension`, `exists_stone_flow_of_positive`, `exists_stone_flow_of_esa` | PROVED and **instantiated for QYM** — `colouredHamiltonian_symmetricOn`, `colouredHamiltonian_esa`, `dense_colouredCore` and `exists_stone_flow_of_colouredHamiltonian` (`BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean`); the extension is **pinned to the closure** (`colouredHamiltonian_extension_eq_closure`), and `colourMix` is a unitary of `colourSpace N` for every `N` (`colourMixIsometryEquiv`); unitary colour conjugation carries one closure onto the other (`colourMix_clExt_colouredHamiltonian`, §2026-11-12n), and a colour eigenvector spreads to an eigenvector of the colour half (`colourMix_colourSpread_eigenvector`); **no** spectral containment for `T.op` is claimed — see the spectrum boundary note of the ESA module and §2026-11-12n; see `CONSOLIDATED_PLAN.md` §2026-11-12k, §2026-11-12l and §2026-11-12n |

D.5–D.8 (also in `BookProof/Qym/ChapterYangMillsFriedrichsLimit.lean`) construct the
missing limit operator under a boundedness hypothesis and identify it with the
extension of C.5, so D.4 is a theorem there.  D.9–D.11
(`BookProof/Toolbox/ChapterFriedrichsExtension.lean`) remove the last hypothesis on the
*unbounded* side: the shift-invert route of
`BookProof/Sirk/ChapterHashimotoShiftInvert.lean` already converged to whichever
positive self-adjoint extension it was handed, and C.11 now hands it one.  What
is still not formalized in the unbounded case is the *strong-limit* rendering of
D.4 along a Krylov flag (as opposed to the shift-invert/resolvent rendering).

On D.4: the identification of the limit operator requires the limit of the Krylov
flag as an operator, which is not constructed here (it *is* constructed in the
bounded regime, D.5–D.8).  Every naive Lean rendering of
the sentence is either trivially true (any two extensions agree on the original
domain by definition) or presupposes that missing construction, so the item is
recorded in prose in the module docstring rather than written as a theorem.

## Honest boundary (unchanged from `CONSOLIDATED_PLAN.md` §11.3)

* **Not claimed:** self-adjointness of the continuum Yang–Mills operator on
  `L²(ℝ⁹⁹ × ℤ₂³¹)`, the mass gap, or global existence.  The Yang–Mills existence
  and mass-gap Millennium problem is out of scope; the book's own statement is a
  conditional ("if the Hamiltonian is positive-definite then … with or without a
  mass gap").
* The Friedrichs theorem for the continuum operator is a *named* theorem, in the
  same honesty class as Strichartz (§10) and the continuum Faris–Lavine
  inequalities of the Navier–Stokes thread.
* D.4 is a research item, not a plan deliverable.
* D.12 is *done*: the bridge wraps `IsSelfAdjointExtension` as
  `UnboundedSelfAdjoint` and applies `stoneGroup`, and the QYM instance is now
  filled in (`exists_stone_flow_of_colouredHamiltonian`, §2026-11-12k).  The
  extension is not merely selected but *determined*: `colouredHamiltonian_extension_eq_closure`
  shows every self-adjoint extension is `clExt` on `clDom` (§2026-11-12l), so the flow
  is that of the closure.  What is still not claimed: no spectral statement about
  its generator (§2026-11-12n records why none is reachable here — no unbounded spectrum, no
  bundled `H ⊗ 1`, no resolvent estimate at real spectral distance, and `σ(A + B) ⊆ σ(A) + σ(B)`
  is false without commutativity), and no identification of `T.op` with a differential
  expression on a domain defined by an independently imposed boundary condition.

## Part E — the continuum realization (the definitional choice of §11.4.2)

`CONSOLIDATED_PLAN.md` §11.4 item 2 asked for a decision between

* **(a)** accepting the occupation-number/Hermite realization as *the* definition
  of the quantum theory — the fields act on the finite-mode domain of a complete
  orthonormal basis of the Fock space, i.e. `ℓ²(ℕ, ℂ)` *is* the continuum in the
  Fock sense; and
* **(b)** realizing `B_{i a} = ε_{ijk}(∂_j A_{k,a} + f_{abc}A_{j,b}A_{k,c})` as a
  field-space differential operator on `L²(ℝ⁹⁹ × ℤ₂³¹)`.

**Decision (2026-08-18): (a).**  Every theorem of Parts A–D is stated for an
abstract complex Hilbert space with a `HilbertBasis ℕ ℂ F` and the finite-mode
domain of that basis, which is exactly the occupation-number realization; the
concrete model `ℓ²(ℕ, ℂ)` instantiates it (`unbounded_friedrichs_example`).  With
(a) the theory is complete as stated: existence of the extension (C.11) and its
selection by the Hashimoto/SIRK limit (D.9, D.10), with no boundedness anywhere.

Option (b) is **not** taken, and remains the recorded boundary shared with the
Navier–Stokes and quantum-gravity threads: it needs Mathlib's Sobolev /
differential-operator machinery, and nothing in the book's claims depends on it.
The mass gap stays out of scope by the author's decision.

**Refinement (2026-08-18): (b) is a construction task, not a research boundary.**
The book's base `ℝ⁹⁹` is finite-dimensional (3 coordinates + 24 fields `A_{k,a}`
+ 72 derivatives `∂_j A_{k,a}`, book.tex:7045-7048), so `L²(ℝ⁹⁹)` carries the
product Hermite basis built from the 1D `hermiteBasis`
(`BookProof/Toolbox/ChapterHermiteFunctions.lean`, dense by `hermiteCore_dense`).  The
one-particle Hamiltonian `H₁ = ½Σπⁱ_aπⁱ_a + ½ΣB_{i a}B_{i a}` is a finite-degree
polynomial-coefficient differential operator: coordinate multiplication by
`A_{k,a}` and the derivative `∂_j` act on Hermite functions as ladder operators,
so `H₁` is well-defined and symmetric on the Hermite core, and the
second-quantized `H` on the finite-occupation states over it — the same pattern
already proved in 1D by `harmonicOscOp_apply_eq_differential`.  So (b) is a
well-scoped **construction task**: build the product Hermite core of `L²(ℝ⁹⁹)`,
define `A`, `π = −iδ/δA`, `B` on it, prove core-invariance/symmetry/positivity
of `H₁`, then feed the proved `friedrichs_extension_exists_of_complete_explicit` +
`friedrichs_hashimoto_selects`.  Two caveats to settle first:
  - **ordering:** the `πA` cross-terms inside `B²` do not commute
    (`[A_{j,a}, π^k_b] = iδ^k_j δ_{ab}`, book.tex:7060-7061) — the product needs
    Weyl ordering (`½(πA + Aπ)`), the *same* subtlety as the NS Hamiltonian
    `H_N = Σ(π_i A_i + A_i π_i)` and the E.5 BRST charge of
    `PLAN_LEAN_SPECIALIST_NS_FLOW.md`;
  - **sign:** book.tex:7077 writes `H(x) = −½ππ − ½BB`, while the plan uses the
    positive sum-of-squares `H = ½Σπ² + ½ΣB²` (bounded below by 0, the
    Friedrichs hypothesis) — reconcile the sign before feeding the operator to
    the machinery (same style of sign correction already recorded for `□` in
    `CONSOLIDATED_PLAN.md` §9.5).

## Part F — the field-space realization on the Hermite core (option (b))

**Status (2026-08-18): EXECUTED.**  The two modules
`BookProof/Toolbox/ChapterHermiteProductCore.lean` (namespace
`BookProof.HermiteProductCore`) and `BookProof/Qym/ChapterYangMillsHermite.lean`
(namespace `BookProof.YangMillsHermite`) are `sorry`-free and `axiom`-free, are
imported by `BookProof.lean`, certified by `#print axioms` in
`BookProof/RoadmapAudit/ChapterRoadmapAudit.lean`, and cited from
`Book/YangMillsQuantization.lean`.  Both caveats are settled *in the modules*:
the Weyl ordering is `weylProd` with `weylProd_polySym` (and the commutation
relation it answers to is `commutator_coord_mom`), and the sign is fixed to the
positive sum of squares in `ymHamiltonian`.  Original plan text follows.  Executes
option (b) as a construction task (the Part E refinement above): build the book's
one-particle operator `H₁` as a concretely defined operator on the product Hermite
already-proved Friedrichs + Hashimoto theorems with it.  The resulting module
(general position) is a new file `BookProof/Qym/ChapterYangMillsHermite.lean` with
namespace `BookProof.YangMillsHermite`, reusing the existing 1D Hermite
machinery (`BookProof/Toolbox/ChapterHermiteFunctions.lean`, `ChapterStrichartzHermiteQG.lean`)
and the abstract theorems (`ChapterYangMillsFriedrichs.lean`,
`ChapterYangMillsFriedrichsLimit.lean`, `ChapterFriedrichsExtension.lean`,
`ChapterHashimotoShiftInvert.lean`).  After the module builds, register it in
`BookProof.lean`, certify it with `#print axioms` in
`BookProof/RoadmapAudit/ChapterRoadmapAudit.lean`, and cite it from
`Book/YangMillsQuantization.lean`; then update this status row and
`CONSOLIDATED_PLAN.md` §11.3/§11.4.

### Part F scope (suggested item rows; adjust names to what actually builds)

| Item | Suggested Lean name | Status |
| :-- | :-- | :--: |
| F.1 the product Hermite basis of `L²(ℝ⁹⁹)` from the 1D `hermiteBasis` (tensor of the 1D ladder machinery) | `polyGaussCore`, `polyGaussCore_dense`, `hermiteMv`, `polyGaussCore_eq_hermiteSpan`, `coreBasis`, `span_range_coreBasis` | DONE |
| F.2 coordinate multiplication by `A_{k,a}` as an operator on the core, with the ladder action (maps each basis vector to a finite combination) | `mulOp`, `mulOp_polySym`, `CoreRep.op` | DONE |
| F.3 the functional derivative `π = −i δ/δA` as an operator on the core, symmetric | `derOp`, `momOp`, `momOp_polySym` | DONE |
| F.4 the magnetic field `B_{i a} = ε_{ijk}(∂_j A_{k,a} + f_{abc}A_{j,b}A_{k,c})` as an operator on the core, with the `ε`/`f_{abc}` tensor contraction | `levi`, `magPoly`, `realCoeff_magPoly`, `magOps` | DONE |
| F.5 the Weyl ordering of the `πA` cross-terms inside `B²` (`[A_{j,a}, π^k_b] = iδ^k_j δ_{ab}`, book.tex:7060-7061; the `½(πA + Aπ)` convention of `H_N`) | `weylProd`, `weylProd_polySym`, `commutator_coord_mom` | DONE |
| F.6 `H₁ = ½Σππ + ½ΣBB` (sign reconciled with book.tex:7077 to the positive sum-of-squares) well-defined on the core | `ymHamiltonian`, `ymHamiltonian_apply` | DONE |
| F.7 `H₁` symmetric on the core | `ymHamiltonian_symmetricOn` | DONE |
| F.8 `H₁` positive (bounded below by 0), the Friedrichs hypothesis | `ymHamiltonian_quadForm`, `ymHamiltonian_quadForm_nonneg` | DONE |
| F.9 **instantiation**: `H₁` satisfies the hypothesis of `friedrichs_extension_exists_of_complete_explicit` → the Weyl-gauge field-space Hamiltonian has a positive self-adjoint extension | `ym_hermite_friedrichs_extension` | DONE |
| F.10 **instantiation**: the shift-invert Hashimoto/SIRK limit selects it → `friedrichs_hashimoto_selects` / `weyl_hashimoto_selects_friedrichs` applied | `ym_hermite_hashimoto_selects` | DONE |
| F.11 the second-quantized `H` on finite-occupation states over the core | `Conf`, `annA`, `creA`, `ccr_annA_creA`, `inner_creA_left`, `dGamma`, `dGamma_one_particle`, `dGammaOp_symmetricOn`, `dGammaOp_quadForm_nonneg`, `dGamma_friedrichs_extension`, `secondQuantization_friedrichs`, `ym_fock_friedrichs_extension`, `finiteModeDomain_fockBasisN`, `dGamma_hashimoto_selects`, `secondQuantization_hashimoto_selects`, `ym_fock_hashimoto_selects` | DONE |

**Status (2026-08-19): F.11 EXECUTED.**  `BookProof/Toolbox/ChapterFockSecondQuantization.lean`
(namespace `BookProof.FockSecondQuantization`) is `sorry`-free and `axiom`-free,
imported by `BookProof.lean`, certified by `#print axioms` in
`BookProof/RoadmapAudit/ChapterRoadmapAudit.lean` and cited from
`Book/YangMillsQuantization.lean`.  It builds the occupation-number Fock space
`ℓ²(Conf)` over the one-particle core, `Conf = ℕ →₀ ℕ`, with its dense
finite-occupation domain `lpFiniteModes Conf`; the ladder operators `annA j`,
`creA j` with the canonical commutation relation `[a_j, a_j†] = 1`
(`ccr_annA_creA`) and the adjoint pairing `⟪a_j† u, v⟫ = ⟪u, a_j v⟫`
(`inner_creA_left`); the second quantization
`dΓ(A) = Σ_{j,k} ⟪e_j, A e_k⟫ a_j† a_k` of a one-particle operator given by its
column-finite matrix (`dGamma`, `dGamma_eq_sum`), which on the one-particle
sector *is* the one-particle operator (`dGamma_one_particle`); symmetry and
positivity of `dΓ(A)` from Hermiticity and positive semidefiniteness of that
matrix (`dGammaOp_symmetricOn`, `dGammaOp_quadForm_nonneg`), hence its
Friedrichs extension (`dGamma_friedrichs_extension`); the matrix of an arbitrary
symmetric positive one-particle operator on the finite-mode domain of a Hilbert
basis (`opCol`, `isHermCol_opCol`, `isPosCol_opCol`) and the resulting general
statement `secondQuantization_friedrichs`; and finally the instantiation by the
field-space Yang–Mills `H₁ = ½Σπ² + ½ΣB²` of Part F,
`ym_fock_friedrichs_extension`.  A closing section identifies the finite-mode
domain of the configuration Hilbert basis with the finite-occupation domain
(`fockConfBasis`, `fockBasisN`, `finiteModeDomain_fockBasisN`), so the F.10
Hashimoto/SIRK machinery applies verbatim to the second-quantized operator:
`dGamma_hashimoto_selects`, `secondQuantization_hashimoto_selects` and
`ym_fock_hashimoto_selects` state that for every shift `γ > 0` the shift-inverted
operator `R = (A + γ)⁻¹` is bounded by `γ⁻¹` and self-adjoint, its Galerkin
truncations converge strongly and in the resolvent sense, and `R` determines the
Friedrichs extension `A` uniquely.  As everywhere in this plan, no mass gap and
no global existence statement is claimed.

### Part F verification expectations

- The module is `sorry`-free and `axiom`-free; `#print axioms` on F.9–F.10 shows
  only `propext`, `Classical.choice`, `Quot.sound`.
- The `ε`/`f_{abc}` contraction is `Fin 3`-indexed finite sums (no Sobolev /
  distribution machinery needed — the base `ℝ⁹⁹` is finite-dimensional).
- The two caveats from Part E are **settled in the module, not assumed**:
  the Weyl ordering of the `πA` terms (F.5) and the sign reconciliation of
  book.tex:7077 (F.6).  If either blocks the build, stop and record it here
  rather than weakening the theorem.
- Do **not** claim the mass gap or global existence — out of scope by the
  author's decision.

## 2026-12-30 Update — Longitudinal Gauge-Fixing, Positive-Definite CAR-Ghost BRST, Two-Part Obstruction, and Mandatory `A_∥`-Diagonal Density Matrix (DONE)

**Completed & audited (`BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean`, registered in `BookProof.lean`, audited in `Work/YangMillsLongitudinalBrstDensityAudit.lean` — 78/78 theorems strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`):**

1. **Helmholtz split & transformation laws (`Part 1`):** Decomposes each colour potential on `L²(ℝ³_k × ℝ^{3 N_c}_A)` as `A^a = A_∥^a k̂ + A_⊥^a` (`ymGaugeVec_eq_long_add_trans`, `ymGaugeTrans_dot_k`, `ymGaugeLong_dot_trans`, `ymGaugeVec_norm_sq`, `vec3Cross_eq_cross_trans`). Proves global `adFlow` preserves `k`, commutes with `A_∥^a` and `A_⊥^a`, and preserves Lebesgue measure on both `ℝ^{N_c}` (`measurePreserving_adFlow`) and `ℂ^{N_c}` (`measurePreserving_adFlow_complex`), and proves exact local shift laws (`ymLocalGaugeShift_longScalar`, `ymLocalGaugeShift_transVec`, `ymLocalGaugeShift_cross`).
2. **Direct-Fourier Faddeev–Popov operator (`Part 2`):** Defines `M_YM(k, A_∥) = |k| I_{N_c} − g ad(A_∥)` (`ymFpMat`). Proves skew-symmetry of `ad(A_∥)` (`ymFpAdMat_skewSymm`), coercivity `‖M_YM v‖² ≥ |k|² ‖v‖²` (`ymFpMat_norm_sq_ge`), injectivity (`ymFpMat_injective`), and **zero single-mode Gribov horizon**: `det M_YM ≠ 0` (`ymFpMat_det_ne_zero`) for all `k ≠ 0` and all real `A_∥ ∈ ℝ^{N_c}`.
3. **Positive-definite CAR-ghost BRST gauge fixing (`Part 3`):** Builds `Ψ_∥ = ∑_a (k·A^a) β_a` on positive-definite CAR ghosts (zero Krein metric), proves `S_gf = {Ω, Ψ_∥}` is BRST-closed (`ymLongBrstGaugeFix_brst_closed`), exact formula (`ymLongBrstGaugeFix_exact_formula`), action on ghost vacuum (`ymLongBrstGaugeFix_on_ghostVac`, `ymLongBrstGaugeFix_kills_singlet_ghostVac`), and the exact Abelian `U(1)` local BRST nilpotency / Hamiltonian commutation / ghost-mass term (`ymU1LocalOmega_nilpotent`, `ymU1LocalOmega_comm_H0`, `ymU1LongBrstGaugeFix_eq`).
4. **Two-part longitudinal obstruction & complex FP negative diagnostic (`Part 4`):**
   - **Obstruction 1 (non-normality of `a_∥^a`):** With `[A, π_A] = i` and `π_A = −i ∂_A`, `i π_A = ∂_A`, so the **plus** sign `a_∥^a = (A_∥^a + i π_∥^a)/√2` (Mehler `e^{-‖x‖²/4}` convention: `½ A_∥^a + i π_∥^a = k̂·∇_{A^a}`) is the annihilation operator (`ymLongAnnihPoly_eq_plus_i_pi`, `ymLongAnnihPoly_one_eq_zero`), while the minus sign is creation (`ymLongCreatPoly_eq_minus_i_pi`, `ymLongCreatPoly_one_ne_zero`). Because `[a_∥^a, (a_∥^b)†] = δ_{ab} ≠ 0`, `a_∥^a` is **non-normal** (`ymLongAnnih_nonNormal`) and has no orthonormal eigenbasis.
   - **Obstruction 2 (impossibility of longitudinal coherent-state diagonalization):** For the normalized 1D longitudinal coherent state `ψ_α(A_∥) = π^{-1/4} e^{-(A_∥ - √2 Re α)²/2 + i√2 Im(α) A_∥}` (`cohWavefn1D`), distinct states are non-orthogonal (`|⟨ψ_α, ψ_β⟩|² = e^{-|α - β|²} > 0`, `cohWavefn1D_overlap_norm_sq`, `cohWavefn1D_real_overlap_pos`), every projector kernel `ψ_α(x) ψ_α(y)*` is nonzero off the `A_∥`-diagonal (`cohWavefn1D_kernel_offDiag_ne_zero`), every real-slice convex mixture has strictly positive off-diagonal real part (`cohWavefn1D_real_mix_offDiag_pos`), and every state or convex mixture has strictly positive longitudinal electric-momentum variance `⟨π_∥²⟩ = ½ + 2(Im α)² ≥ ½ > 0` (`cohWavefn1D_longMomSq_eq`, `cohWavefn1D_longMomSq_ge_half`, `cohMix_longMomSq_ge_half`, `cohMultiMode_longMomSq_ge`), violating the longitudinal Gauss momentum constraint `π_∥ = 0`.
   - **Complex FP negative diagnostic (`ymCohFpMat`):** On the real slice `α_∥ = A_∥/√2`, `M_coh(k, α_∥) = (|k|/√2) I_{N_c} − g ad(α_∥)` reduces to `(1/√2) M_YM(k, A_∥)` (`ymCohFpMat_real_slice_eq`) and stays invertible inside `∑_{a,b} (ad(Im α_∥)_{ab})² < |k|²/2` (`ymCohFpMat_det_ne_zero_of_small_imag`), **but** complexifying `A_∥ → α_∥` destroys global invertibility: `su2_ymCohFpMat_singular_imag` exhibits an explicit `det = 0` Gribov zero at `α₂ = i |k|/(g √2)` with null vector `![1, i, 0]`.
   - Also proves the `U(1)` annihilation-operator BRST gauge fixing (`ymU1AnnihBrstGaugeFix_eq`), transverse commutativity (`ymLongAnnih_comm_trans`), and global `adFlow` covariance (`ymLongAnnih_rot_covariant`).
5. **Mandatory `A_∥`-diagonal longitudinal densities & arbitrary perpendicular sector (`Part 5`):** Neither `a_∥^a`-diagonal nor longitudinal coherent-state `|α_∥⟩⟨α_∥|`-diagonal density matrices are valid for the longitudinal gauge components, so the density matrix **must be diagonal in `A_∥^a` itself** (`YmLongDiagDensity` and finite-rank transverse-mixed `YmLongDiagMixedDensity`), which kill all longitudinal off-diagonal kernels, preserve arbitrary transverse quantum coherence (`⟨σ_y⟩ = 1 ≠ 0`), are invariant under local shifts of transverse observables and global `adFlow` rotations, and explicitly admit **arbitrary quantum density matrices (pure states, superpositions, mixed states, and transverse coherent states)** on the perpendicular sector `H_perp` (`ymLongDiagMixedDensity_allows_transverse_cohState`). Packaged in `su3_ym_longitudinal_gauge_fixing_package` and `suN_ym_longitudinal_gauge_fixing_package` (`N ≥ 2`).
6. **Honest boundaries:** The zero-horizon theorem holds for the **single-mode direct-Fourier** real operator `M_YM(k, A_∥)` at `k ≠ 0` (and `M_coh(k, α_∥)` only on the small-imaginary ball above). Multi-mode continuum spatial-gradient Faddeev–Popov operators `M(x)` and interacting non-Abelian local-shift BRST invariance (`suNMomCont_local_shift_not_comm`) remain outside this single-mode momentum-space scope.
