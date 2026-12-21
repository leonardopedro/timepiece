# PLAN_LEAN_SPECIALIST_QED_FLOW.md — Quantum Electrodynamics: the abelian/free-field route

This plan is the QED counterpart of
[PLAN_LEAN_SPECIALIST_QYM_FLOW.md](PLAN_LEAN_SPECIALIST_QYM_FLOW.md) and applies the
lessons of [PHI4_IMPROVEMENT_PLAN.md](PHI4_IMPROVEMENT_PLAN.md) to the `book.tex`
formalism.

This plan uses the Verso chapters [Book/FreeField.lean](Book/FreeField.lean),
[Book/YangMillsQuantization.lean](Book/YangMillsQuantization.lean),
[Book/SecondQuantizationEsa.lean](Book/SecondQuantizationEsa.lean),
[Book/SirkReliability.lean](Book/SirkReliability.lean),
[Book/Lambda4Scalar.lean](Book/Lambda4Scalar.lean), and
[Book/ProofPlans.lean](Book/ProofPlans.lean) as the proof ledger and applies the lessons
of [PHI4_IMPROVEMENT_PLAN.md](PHI4_IMPROVEMENT_PLAN.md).

**Status (2026-12-20): the abelian/free-field thread is settled at the
realization, no-gap, and ghost-decoupling level, with the continuous-momentum
Dirac–Maxwell inner operator `D10`, the strict Cadabra2/Rust remediation
`D11`, and the linear abelian BRST cohomology quotient `D12` also complete.**  The QED core modules are
[`BookProof/Qed/ChapterQedAbelianConsolidation.lean`](BookProof/Qed/ChapterQedAbelianConsolidation.lean)
(the index of the abelian thread) and
[`BookProof/Qed/ChapterQedFockGapChain.lean`](BookProof/Qed/ChapterQedFockGapChain.lean)
(free-photon positivity and the no-gap obstruction).  No charged-matter interacting QED
Hamiltonian is constructed here.  There is no photon mass gap: the massless dispersion
`ω_k = |k|` and the infrared-accumulating obstruction
`photon_no_one_particle_gap` are proved.  The infrared-regulated (`irPhoton`) and
massive (`proca`) models are comparison/regulator statements only, not physical QED.
No physical continuum existence or Millennium-prize claim is made.

## Exact `book.tex` object and anti-mixing guardrails

`book.tex` (§“Quantization due to time-evolution: Yang-Mills and Classical Statistical
Field Theory”, especially ~6486–6530, ~7002–7120, ~7280–7360, and §“Free
electromagnetic field: an exact example”, ~7412–7430) obtains free electromagnetism as
the abelian specialization of the Weyl-gauge Yang–Mills formalism: keep the same
field-space/Fock construction, set the `SU(N)` index structure constants `f_{abc}` to
zero, and use `B_i = ½ ε_{ijk}(∂_j A_k − ∂_k A_j)` with no nonabelian cubic/quartic
term.  The book's Hilbert space is the graded Fock space over
`L²(ℝ⁹⁹ × ℤ₂³¹)` (the `99` bosonic and `31` fermionic coordinates inherited from the
`SU(3)` presentation), and the Weyl-gauge electric/magnetic energy is quadratic, so the
book calls the free-field evolution exactly solvable.  The book also keeps the BRST
charge `Ω` and the ghost fields; the Lean abelian thread uses `ymHamiltonian (coreRepPoly
99) 0` and `ymAbelianHermCol e`, with the positive-sum-of-squares convention and Weyl
ordering already fixed in `ChapterYangMillsHermite.lean`.

| Topic | **DO (exact `book.tex` QED/abelian object)** | **DO NOT (forbidden mixing)** |
|---|---|---|
| Field-space arena | Work on the same `L²(ℝ⁹⁹)` product-Hermite core and the same 3D graded Fock arena as the book's abelian specialization (`f_{abc}=0`), or prove an explicit common-core/time-slice equivalence to the book's 4D `164`/`39` free-field section and to any smaller coordinate model. | **NEVER** silently identify the 3D `99`/`31` Weyl-gauge model with the 4D `164`/`39` book section without a proof; **NEVER** silently reduce `99` coordinates to a hand-picked few-mode or lattice model; **NEVER** use `qym_lattice_validation` or a spatial lattice as the formalization object. |
| Abelian Hamiltonian | Use `f_{abc}=0` in `ymHamiltonian`/`magOps`, preserving the kinetic term, `B_i` curl square, Weyl ordering, and the exact sign convention; define any reduced QED operator only after a core equality. | **NEVER** retain a nonzero `f_{abc}` while calling it QED; **NEVER** drop the `πA` ordering subtlety; **NEVER** equate the abelian gauge sector with a charged-matter QED Hamiltonian. |
| Charged matter | If interacting QED is attempted, put every matter/gauge-coupling term inside its specified inner `h`, specify its domain and pairing, and prove the common-core/self-adjointness bridge before the outer lift `dΓ(h)`. | **NEVER** present `f_{abc}=0` pure gauge as full interacting QED; **NEVER** add unproved matter couplings outside the inner `h`; **NEVER** use `dΓ(B²)=dΓ(B)²`; **NEVER** lift a number-changing quartic exchange outside `h`, since `packetExchangeFam_two_unbounded_below` proves that route unbounded below. |
| Mass gap and photons | State positivity and the absence of a photon gap exactly: `photon_fock_positivity` gives nonnegativity, `photon_no_one_particle_gap` gives the infrared obstruction for every `m > 0`; `qed_no_one_particle_form_gap` gives the abelian pure-gauge obstruction. The shift law `dΓ(h+cI)=dΓ(h)+cN` changes the theory and cannot hide a photon gap. | **NEVER** claim a positive photon gap; **NEVER** sell `irPhoton_fock_mass_gap` or `proca_fock_mass_gap` as physical QED (they are regulated/massive comparison models); **NEVER** call a truncated Ritz value a continuum gap; **NEVER** add a constant to the inner operator and call the result the same massless theory. |
| Ghost/BRST sector | Keep the free Faddeev–Popov ghost Hamiltonian `ymGhostHam 0 ω`, its symmetry/ESA, and ghost-vacuum decoupling as separate proved statements; state the exact BRST/gauge-invariant-algebra bridge if claimed. | **NEVER** infer physical gauge-invariant spectrum or BRST cohomology merely from ghost decoupling; **NEVER** omit the ghost constraint when claiming a gauge-fixed theory. |
| Numerics/certificates | Use the book's finite-precision decomposition `‖r‖ + c(n)u‖Ĝ‖ + h_O` (`SirkFinitePrecision`), `CertInterval` outward rounding, the exact decimal reader `SirkCertificateReader`, and kernel-checked arithmetic; distinguish a certified free-quadratic return/energy interval from a physical mass-gap claim; record live source and SHA. | **NEVER** trust an `f64` value or a displayed decimal as a lower bound; **NEVER** call sampled floating-point output `"certified"`; **NEVER** consume a raw float; interval certificates may fail to close, but they never lie. |
| Tooling/audit | Run explicit Lean targets, strict `cadabra2-cli` replay through the Nix flake `.#symbolic` shell, targeted Cargo suites, and fixture/doc gates; keep every new theorem audited. | **NEVER** run bare `lake build`, concurrent `lake build`s, or bare workspace `cargo test`; **NEVER** treat `[NOTE]` as a Cadabra PASS. |

## Book-derived proved tools and hard negative boundaries

Use the Verso chapters as the proof ledger; do not reprove their results or retry their
refuted routes.

- **Outer/Fock tools already proved (reuse):** [Book/SecondQuantizationEsa.lean](Book/SecondQuantizationEsa.lean)
  records the unconditional conservation `dGamma_friedrichs_eq_closure`,
  `gammaFock_stoneU_eq_friedrichs_stoneU`, `hbosonic_dGamma_friedrichs_eq_closure`, and
  `gammaBosonic_stoneU_eq_friedrichs_stoneU`.  The QED row of that chapter says
  \"specified abelian operator with its interactions; photon results keep their infrared
  scope\"; it does not supply charged-matter QED.  Use these general theorems when the
  abelian inner `h` is fixed instead of duplicating them.
- **Masslessness and shift obstructions from [Book/FreeField.lean](Book/FreeField.lean):**
  `photon_fock_positivity`, `diagOnePart_no_form_gap`, and `photon_no_one_particle_gap`
  prove positivity without a gap and the infrared obstruction for every `m > 0`; no
  relabeling or Fock lift can manufacture a photon gap.  The gapped results
  `irPhoton_fock_mass_gap` and `proca_fock_mass_gap` are comparison models.  Shifting the
  inner operator obeys `dΓ(h + cI) = dΓ(h) + cN` (the PHI4 shift law
  `outerHam_add_const` is the scalar instance), so it changes the theory rather than hiding
  a gap.
- **Exact coordinate bookkeeping (`FockDegreesOfFreedom`):** `YangMills3D.jetCard = 99`
  and `ghostRawCard_yangMills3D`/`ghostSplit`/`card_ghost_eq_two_mul` certify the book's
  `99`/`31` 3D count; `YangMills4D.jetCard = 164`, `ghostRawCard_yangMills4D` certify the
  `164`/`39` 4D count used in the book's 4D free-field presentation.  The 3D QED Lean
  object and the 4D book free-field section must be connected by an explicit time-slice/BRST
  reduction or kept as separate statements.
- **Finite-precision and certificate lessons from [Book/SirkReliability.lean](Book/SirkReliability.lean):**
  every certified width is `‖r‖ + c(n)u‖Ĝ‖ + h_O` (`exists_eigenvalue_dist_le_residual`,
  `backward_error_weyl`, `CertInterval.mem_widen`); raw floats are never consumed, and
  interval certificates can fail to close but never lie.  `SirkCertificateReader`
  (`parseDec_example`, `parseDec_reject`, `gap_ge_of_ndjson`, `gap_pos_of_ndjson`) is the
  existing exact-decimal reader; the emitted certificate theorem is exported to
  `lean4export` NDJSON and checked by nanoda.  The Aeneas identity proofs remain open.
  The book also records `1.932` as the historical lattice-era truncated value, distinct
  from the 3D gauge-fixed object of record and from any physical QED gap.
- **Lessons from [Book/Lambda4Scalar.lean](Book/Lambda4Scalar.lean) and [Book/SecondQuantizationEsa.lean](Book/SecondQuantizationEsa.lean):**
  keep interactions inside `h` before `dΓ(h)`; `dΓ(B²) ≠ dΓ(B)²` and
  `packetExchangeFam_two_unbounded_below` show that lifting number-changing quartic exchange
  outside `h` is not a harmless reformulation.  The scalar chapter also models the
  PHI4-style pattern: proved realization/gap theorems, explicit SIRK/CRT and live exact
  `LiveCert` checks, and a clearly named open boundary instead of a weaker theorem.
- **Open Book frontiers to carry:** [Book/ProofPlans.lean](Book/ProofPlans.lean) lists the
  general operator-foundations gaps (non-eigenbasis common-core invariance and general
  unbounded `dΓ` closability) and the QYM gap/occupation/Gauss/continuum boundaries.  For
  QED the additional open frontiers are the 4D/3D free-field identification, the
  charged-matter inner `h` and its domain, and the BRST/gauge-invariant-algebra bridge.

## Current baseline (proved or proved-conditionally)

| Item | Status | Anchor |
|---|---|---|
| Abelian one-particle ESA and unitary Stone flow | **DONE** | `qed_one_particle_esa`, `qed_one_particle_stone_flow` in [`ChapterQedAbelianConsolidation.lean`](BookProof/Qed/ChapterQedAbelianConsolidation.lean) |
| Fock ESA, Friedrichs extension, single-time package | **DONE** | `qed_fock_esa`, `qed_fock_friedrichs_extension`, `qed_fock_exists_selfAdjoint_realization`, `qed_fock_time_translation` |
| No one-particle/abelian gap; no photon gap in the IR | **DONE** | `qed_no_one_particle_form_gap`, `qed_photon_no_one_particle_gap`, `photon_fock_positivity`, `photon_no_one_particle_gap` in [`ChapterQedFockGapChain.lean`](BookProof/Qed/ChapterQedFockGapChain.lean) |
| Regulated/massive comparison models | **DONE as comparison statements only** | `irPhoton_fock_mass_gap`, `proca_fock_mass_gap` |
| Ghost symmetry/ESA/decoupling | **DONE** | `qed_ghost_symmetric`, `qed_ghost_esa`, `qed_ghost_vacuum_decouples` |
| **Abelian limit (`f_{abc} = 0`) & local-vs-global contrast** | **DONE** (`ymMomCont_abelian_local_gauss_comm`: abelian local Gauss shift commutes unconditionally, sharply contrasted against interacting non-abelian `ymMomCont_local_shift_not_comm_of_nonabelian` / `suNMomCont_local_shift_not_comm`) | [`BookProof/Qym/ChapterYangMillsSUNFlow.lean`](BookProof/Qym/ChapterYangMillsSUNFlow.lean), [`Work/YangMillsSUNSymmetryAudit.lean`](Work/YangMillsSUNSymmetryAudit.lean) |
| **Center-of-mass momentum constraint (`P_tot = 0`) pattern** | **DONE (for scalar decoupled `(k,φ)` via `ChapterScalarMomentumConstraint.lean`; QED/FRG initial-state proxy):** proves `no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`, and finite-weight `DensityMix` / `translationMix` / `outerTranslationMix` return-amplitude invariance (literal $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ on continuous $L^2$ stays non-trace-class) | [`BookProof/Phi4/ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean), [`Work/ScalarMomentumConstraintAudit.lean`](Work/ScalarMomentumConstraintAudit.lean) |
| Exact free-field evolution / book's "quadratic exact example" on a common core | **OPEN as an explicit theorem** (the existing results give the Stone flow and realization, not the book's closed-form evolution) | Task `D1` below |
| Interacting charged-matter QED | **NOT CONSTRUCTED**; boundary recorded in `ChapterQedAbelianConsolidation.lean` and [`BookProof/HAMILTONIAN_SCOPE.md`](BookProof/HAMILTONIAN_SCOPE.md) | Task `D2` below |
| Live exact QED certificate | **OPEN**; no QED analogue of the PHI4 live Rust→Lean certificate exists yet | Task `D3` below |
| 3D `99`/`31` abelian model vs 4D `164`/`39` book free-field section | **OPEN as an explicit common-core/time-slice/BRST bridge** | Task `D1` below; `Book/FreeField.lean` |
| BRST/gauge-invariant-algebra bridge | **PARTIAL**: the linear quotient `ker Ω / im Ω` is constructed (D12); positivity/Kugo–Ojima inner product, physical gauge-invariant quotient, and Gribov-free algebra remain open | Task `D4`/`D12`; `BookProof/Qed/ChapterQedBrstQuotient.lean`, `BookProof/ChapterBookBrstYangMills.lean` |
| Strict tooling/fixture/doc synchronization | **OPEN as a QED-specific gate**; existing QYM `.cdb` and Cargo validation are shared evidence only | Task `D5` below |

## Gap-closure work order (`D1`–`D5`)

| ID | Gap / task | Required deliverable | Done criterion |
|---|---|---|---|
| **D1** | Identify the exact `book.tex` free-electromagnetic quadratic flow | In a QED module (or an extension of `ChapterQedAbelianConsolidation`), define the abelian `f_{abc}=0` one-particle Hamiltonian on `polyGaussCore (d := 99)`, prove it equals `ymHamiltonian (coreRepPoly 99) 0` (or a named common-core equivalent), and prove the corresponding quadratic/Weyl evolution identity or the exact core action that justifies the book's \"exactly solvable\" sentence. Separately prove the time-slice/BRST relation between the 3D `99`/`31` Lean object and the 4D `164`/`39` free-field section, or record the exact missing bridge. Keep the sign and Weyl-ordering convention explicit. | Targeted Lean module builds; every new theorem audited with `[propext, Classical.choice, Quot.sound]`; the theorem is about the book's exact coordinate core, not a reduced toy model; the 3D/4D boundary is explicit; no photon gap claimed. |
| **D2** | Charged-matter boundary and interface | State precisely what an interacting charged-matter QED inner operator would require (matter fields, minimal coupling, ordering, domain, common core). If a concrete model is proposed, implement it only as an inner `h` with a proved symmetric/positive common-core bridge before lifting to `dΓ(h)`; otherwise record a named missing interface and forbid its use as a hypothesis in the free-photon theorems. Do not lift number-changing quartic exchange outside `h` (`packetExchangeFam_two_unbounded_below`). | A named boundary/interface with no false implication; if implemented, `h` is explicit and audited; no free-photon theorem silently assumes charged matter; `BookProof/HAMILTONIAN_SCOPE.md`, `Book/FreeField.lean`, and the QED index agree. |
| **D3** | Live exact QED certificate | Add a deterministic Rust exporter for a concrete free-QED/quadratic observable (for example an exact free-photon return matrix element or energy interval) using rational/dyadic integer output, no trusted `f64`. Reuse the `SirkCertificateReader` exact-decimal format and `CertInterval` outward rounding (or a proved extension); kernel-check dimensions and record predicates; connect the checked record to the QED theorem; export the instantiated theorem for nanoda checking or record the exact gap. Add an audit entry. | Targeted Rust export test passes; Lean target builds; audit closure only `[propext, Classical.choice, Quot.sound]`; the recorded interval is not a physical mass-gap claim; docs name the live source and SHA; no raw float is consumed. |
| **D4** | BRST/gauge-invariant and ghost scope | Map the existing `qed_ghost_*` statements and the book's BRST `Ω`/gauge-invariant-algebra discussion to the abelian QED object. Prove the available decoupling/quotient statements on their exact core; state precisely what physical BRST cohomology, Gribov-free quotient, and charged-matter extensions remain open (`BookProof/ChapterBookBrstYangMills.lean`, `BookProof/Qym/ChapterYangMillsGhostSector.lean`). | Target module builds; every new bridge theorem audited; `Book/YangMillsQuantization.lean`/`Book/FreeField.lean` cite the exact scope; no physical quotient or photon mass is claimed beyond proved statements. |
| **D5** | Strict external replay, fixtures, timing and cross-repo docs | Run strict `cadabra2-cli` replay through `nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict`; add or check an abelian/QED `.cdb` module with exact Maxwell/abelian-limit, no-gap mutation control, and ghost-decoupling checks if a new symbolic identity is used; lock fixture SHA-256s; update `../unfer/docs/VERIFY_NESTED_FOCK_ENCLOSURE.md`, `NUMERICAL_VALIDATION_GUIDE.md`, and the relevant QED/QYM notes/counts/timings; check the Aeneas identity proofs or record the exact gap. | Strict replay reports `PASS` and `FAIL 0`; fixtures byte-identical; targeted `cargo test -p fock_sirk --release --test qed_extended_validation --test qed_abelian_reduction` and Lean/doc gates pass; no `[NOTE]` counted as pass. |

## Execution status (2026-12-17)

| ID | Status | Evidence |
|---|---|---|
| **D1** | **DONE for the 3D `99` quadratic flow; 3D/4D bridge recorded as open** | `BookProof/Qed/ChapterQedFreeFieldFlow.lean`: `qedOneParticleHamiltonian`, `qedOneParticlePoly_apply`, `qedOneParticlePoly_eq_fqPoly`, `qedOneParticleHamiltonian_eq_fqOp`, `qed_hermite_action` (exact product-Hermite action), `qed_3d_4d_counts`. The 4D `164`/`39` section has no time-slice/BRST intertwiner in the tree; the gap is explicit. |
| **D2** | **DONE as a named interface; upgraded with a concrete inhabitant by D10** | `BookProof/Qed/ChapterQedChargedMatterBoundary.lean`: `ChargedMatterQedInterface` specifies a bundled inner-product space, common core, explicit inner `h`, symmetry and positivity; `qed_free_photon_independent_of_charged_matter` re-exports the unconditional photon statement. The concrete continuous-momentum spinor inhabitant is in `ChapterQedDiracMatter.lean` (D10). Scope updated in `BookProof/HAMILTONIAN_SCOPE.md` and `Book/FreeField.lean`. |
| **D3** | **DONE for the live exact free-photon energy interval; nanoda Mathlib export gap recorded** | `../unfer/fock_sirk/src/qed_certificate.rs` and `tests/qed_live_certificate.rs` (3 tests): exact dyadic `ω₀=1/2, ω₁=1, ω₂=3/2`, interval `[1/2, 3/2]`, plus abelian `g=0` cell. Fixtures `../unfer/docs/fixtures/qed_photon_energy_v1.json` (SHA-256 `68bede68a4488379b5cdcf565503d090270a72f4fb63d7073a1bd0dfc046873f`) and `qed_live_cert_g0n2.json` (SHA-256 `7209c3c3e72fff77a4970076cba91900f1aaac4b548aa9396aaba8ed901f25cc`). Lean: `BookProof/Qed/ChapterQedLiveCert.lean`, audited by `Work/QedLiveCertAudit.lean`. |
| **D4** | **DONE for ghost core and abelian book BRST nilpotency; linear quotient completed by D12** | `BookProof/Qed/ChapterQedBrstScope.lean`: ghost-number conservation, re-exported ghost scope, `abelianGaugeAlgebra`, `qed_bookOmega_nilpotent` (`Ω² = 0`), `qed_book_gauss_bracket`. D12 constructs `ker Ω / im Ω` as a linear quotient; positivity and a Gribov-free algebra remain open. |
| **D5** | **DONE (gates run)** | Strict Cadabra replay `PASS 28 FAIL 0 UNAVAILABLE 0 NOTE 4` with `docs/qed_abelian_maxwell.cdb` added (7 zero checks); targeted Cargo QED suites pass (`qed_extended_validation` 4, `qed_abelian_reduction` 6, `qed_live_certificate` 3); `check-mass-gap-claims` and doc-count gates pass; docs `VERIFY_NESTED_FOCK_ENCLOSURE.md`, `NUMERICAL_VALIDATION_GUIDE.md`, `MASS_GAP_SPEC.md` updated; fixture SHAs locked. Aeneas identity proofs are unchanged and remain open as recorded in `Book/SirkReliability.lean`; no Aeneas regeneration is claimed. |
| **D6** | **DONE** | `BookProof/Qed/ChapterQedMomCont.lean` defines `qedMomContModel : Model 6 3 3` on `L²(ℝ³_k × ℝ³_A)` with `h_QED^cont = ½ |π_A|² + ½ |k × A|²`. It proves `qedMomCont_inner_esa`, `qedMomCont_inner_symmetric`, `qedMomCont_inner_nonneg`, `qedMomCont_positive_extension`, `qedMomCont_inner_flow`, `qedMomCont_outer_esa`, and unconditional `qedMomCont_outerStoneFlow_eq_gammaBosonic`; the flat valley `qedMomCont_valley_potential_zero`; transverse dispersion `qedMomCont_transverse_potential` / `qedMomCont_transverse_potential_eq_dispersion` (`ω(k) = |k|`); continuous IR obstruction `qedMomCont_ir_no_gap`; and the core Gauss commutation `qedGauss_comm_innerHam` (`[k · π_A, h_QED^cont] = 0`). Audited by `Work/QedMomContAudit.lean` (all closures in `[propext, Classical.choice, Quot.sound]`). No photon gap is claimed. |
| **D7** | **DONE**: PVM, symmetry criterion, longitudinal zero-mode, antilinear lift, unconditional parity/charge-conjugation/rotation flow and PVM commutation, and continuous IR support | `BookProof/Qed/ChapterQedSpectralPvm.lean` defines `qedInnerPvm` / `qedOuterPvm` via `Pvm.map`, proves the Borel-calculus Stone-flow and resolvent identities (`qedInner_borelCalculus_exp_eq_stoneFlow`, `qedOuter_borelCalculus_exp_eq_stoneFlow`, the four resolvent identities), the generic Stone-flow PVM commutation criterion, field-space parity `qedParityU` with unconditional inner and outer PVM commutation, the longitudinal zero-mode `qedLongitudinal_zero_mode`, and the antilinear lift `qedOuterConj` with involution/norm/inner-product laws, `qedOuterConj_purePowBosonicState`, and conditional time reversal `qedOuterConj_outerStoneFlow_of_oneParticle`. It also constructs concrete charge conjugation `A ↦ −A` (`qedChargeConjL2`) and spatial rotation `diag(-1,-1,1)` (`qedRotationL2`), builds their outer bosonic lifts (`qedOuterChargeConj`, `qedOuterRotation`), and proves unconditional inner and outer flow and PVM commutation (`qedChargeConjInnerFlow_comm`, `qedChargeConjEquiv_comm_qedInnerPvm`, `qedOuterChargeConjEquiv_comm_qedOuterPvm`, and the rotation analogues). The continuous IR support theorem `QedInnerPvmContinuousIRSupport` (`∀ ε > 0, qedInnerPvm.p (0, ε) ≠ 0`) is now **proved** via triviality of the Friedrichs operator kernel and coercivity of the inner form. Audited by `Work/QedSpectralPvmAudit.lean` (all closures in `[propext, Classical.choice, Quot.sound]`), including `QedInnerPvmContinuousIRSupport`. |
| **D8** | **DONE** | `BookProof/Qed/ChapterQedDynamicLiveCert.lean` transfers the signed Duhamel bound `qed_duhamel_signed_amplitude_bound` and the Taylor–Duhamel CRT bound `qed_taylor_duhamel_return_bound` (`crtSystem_47`) to `qedMomContInnerFriedrichsUSA`, proves the inner time reversal `qedInner_time_reversal` / `qedInner_time_reversal_seed` using `conjL2 6`, and proves the polynomial-window boundary band `qed_window_boundary_band_bound` plus the Hermite-moment cutoff rate `qed_window_cutoff_rate_of_hn_moment_bound` (total-degree jump `4`: `qedCrossForm` has degree `2` in `(k,A)`, i.e. quadratic `+2` in the field `A`). The dynamic scalar values are transcribed from `../unfer/target/qed_dynamic_live_cert_fibre.json` and `../unfer/target/qed_dynamic_live_cert_static_charge.json` (`qed_certificate::qed_dynamic_certificate`); `qed_live_dynamic_fibre_certificate` and `qed_live_dynamic_static_charge_certificate` enclose the exact return probability in `[0.955, 0.96]`. Rust `qed_live_certificate` passes 5/5 tests (including both dynamic payload tests); audited by `Work/QedDynamicLiveCertAudit.lean` (all closures in `[propext, Classical.choice, Quot.sound]`). |
| **D9** | **DONE for the algebraic/bounded core** | `BookProof/Qed/ChapterQedFockAlgebra.lean` proves the QED Fock commutator homomorphism `qedFockOp_comm` (`[dΓ(A), dΓ(B)] = dΓ([A, B])`), the specific static-charge instance `qedFock_h0_current_comm` (`[dΓ(h₀), dΓ(A₀ · J)] = dΓ([h₀, A₀ · J])` with `qedCurrentPoly = A₀ = X (qedACoord 0)`), outer `U(1)` Gauss invariance `qedFockHam_comm_gauss` (`[dΓ(h_QED^cont), dΓ(k · π_A)] = 0`), and the composition contrast `qed_dGamma_id_sq_ne_id_comp` (`dΓ(A)dΓ(B) ≠ dΓ(AB)` on a two-particle product state). It also transfers the general-`K` bounded-generator Dyson remainder bound to `qed_dyson_remainder_weak` (`e = 1/1000`) and `qed_dyson_remainder_physical` (`e = √(4π α)`, `α = 1/137`, proved in `(0.3028, 0.3029)` by `qedPhysicalCoupling_bounds`). Audited by `Work/QedFockAlgebraAudit.lean` (all closures in `[propext, Classical.choice, Quot.sound]`). The unbounded `h₀ + e A₀ · J` remainder remains an explicit open boundary. |
| **D10** | **DONE for the positive squared minimal-coupling core** | `BookProof/Qed/ChapterQedDiracMatter.lean` builds the continuous-momentum Dirac–Maxwell inner operator on `L²(ℝ³_k × ℝ³_A) ⊗ ℂ⁴ = PiLp 2 (Fin 4 → L2d 6)` with the spinor Gauss-polynomial core. It defines the book Majorana velocity matrices `α^j = Kin j` and mass matrix `β = i(iγ^0)` with Hermiticity/square/anticommutation lemmas, the minimal-coupling symbol `D = Σ_j α^j (k_j − e A_j) + β m`, and the positive operator `h = ½|π_A|² + ½|k × A|² + D²` (the square is used because first-order `D` is not semibounded on continuous `k`). `qedDiracMatterHamiltonian_symmetric` and `qedDiracMatterHamiltonian_positive` feed `qedDiracChargedMatterInterface`, an inhabitant of `ChargedMatterQedInterface`. Audited by `Work/QedDiracMatterAudit.lean` (all closures in `[propext, Classical.choice, Quot.sound]`). No outer `dΓ(h)` lift, renormalization bridge, or photon gap is claimed. |
| **D11** | **DONE (gates run)** | `../unfer/docs/qed_abelian_maxwell.cdb` contains the `DA6`–`DA10` continuous Mehler remediation (`Q = b† + b`, untruncated vacuum column, quantum Gauss commutator, continuous `static_charge`, Majorana/Dirac–Maxwell checks); strict replay through the aarch64 Cadabra shell passed `PASS 39 FAIL 0 UNAVAILABLE 0 NOTE 4` with `qed_abelian_maxwell` at `76` zero-intent checks, and all locked SHA-256 digests match. The regenerated `qed_rank2_amplitude_bound.json` is bound to live `QedMomCont` + `static_charge_hamiltonian` in `qed_abelian_reduction.rs` (`qed_rank2_amplitude_bound_fixture_binds_live_qed_momentum`). Targeted Cargo tests pass (`qed_extended_validation` 4, `qed_abelian_reduction` 10, `qed_live_certificate` 5); `check-non-claims`, `check-phi4-doc-counts.py`, and both repositories' link gates exit `0`. On this host the root flake is x86_64-only, so replay used `nix develop ./nix/aarch64`; non-claim and count gates remain unchanged. |
| **D12** | **DONE for the linear cohomology quotient; positivity open** | `BookProof/Qed/ChapterQedBrstQuotient.lean`: `IsQedBrst`, `qedBrstClosed`, `qedBrstExact`, `qedBrstExact_le_closed`, `qedBrstCohomology`, `qedBrstClass`, `qedBrstClass_eq_iff`, `qedBrstClass_exact`; the abelian book charge `qedBookOmega` gives `qedPhysicalCohomology = ker Ω / im Ω`, `qedBookOmega_eq_zero` records the degenerate `D = 0` abelian instance, and `abelianGaugeAlgebraDeriv` / `qedBookOmegaDeriv_ne_zero` give a genuinely nonzero nilpotent abelian charge. Audited by `Work/QedBrstQuotientAudit.lean` (all closures in `[propext, Classical.choice, Quot.sound]`). No inner product/Kugo–Ojima positivity or Gribov-free quotient is claimed. |
## Next Wave (`D6`–`D11`, 2026-12-18 — Applying PHI4 `V1`–`V4`/`W1`–`W5` Lessons)

Companion cross-repo plans: [`QED analytic & Cadabra2 plan`](../unfer/docs/QED_ANALYTIC_PLAN.md) ·
[`QED numerical Hashimoto–SIRK plan`](../unfer/docs/QED_NUMERICAL_PLAN.md).

Applying [`PHI4_IMPROVEMENT_PLAN.md`](PHI4_IMPROVEMENT_PLAN.md) (`V1`–`V4`/`W1`–`W5`) and
[`book.tex`](book.tex) decoupling upgrades the abelian/free-field thread from static 3-mode
checks (`ChapterQedLiveCert.lean` `{1/2, 1, 3/2}`) and discrete forward-SIRK validations to a
direct-Fourier continuous-momentum Maxwell + charged-matter nested-Fock formalization. Because
spatial derivatives in QED appear **strictly in quadratic order** in Maxwell
`½|∇_x × A|²` (and linearly/algebraically as `-i α·∇_x ↦ α·k` in Dirac–Maxwell) on
decoupled `L²(ℝ³_x × ℝ³_A)`, the 3D Fourier transform maps `∂_{x_j} ↦ i k_j` **directly into
momentum `k ∈ ℝ³` without any convolution** and without `72` static derivative-jet coordinates
— making `qedMomContModel` (`D6`) and minimal-coupling Dirac–Maxwell (`D10`) the exact QED
counterparts of PHI4 `momContModel` (strictly distinct from the `99`/`31` derivative-jet
realization `ymHamiltonian (coreRepPoly 99) 0`):

| ID | Gap / task | Required deliverable | Done criterion |
|---|---|---|---|
| **D6** | Direct-Fourier continuous-momentum Maxwell `qedMomContModel` (`L²(ℝ³_k × ℝ³_A)`) | Define the exact `6`-coordinate direct-Fourier Maxwell operator `h_QED^cont(k, A) = ½|π_A|² + ½|k × A|² = ½ Σ π_j² + ½(|k|²|A|² - (k·A)²)` (QED peer of PHI4 `momContModel`: zero convolution, zero static derivative-jet coords, and zero discrete momentum lattice, because spatial derivatives appear strictly in quadratic order!). Prove `qedMomCont_inner_esa`, `qedMomCont_outer_esa`, unconditional `qedMomCont_outerStoneFlow_eq_gammaBosonic` via [`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean), continuous Gauss commutation `[k·π_A, h_QED^cont] = 0`, transverse dispersion `ω(k) = |k|`, and continuous IR no-gap theorem (`photon_no_one_particle_gap` analogue). | Targeted Lean build passes; audited; continuous $\mathbb{R}^3_k$ throughout; no photon gap claimed. |
| **D7** | Pushforward Borel PVMs & continuous IR spectrum | Following [`ChapterScalarSpectralPvm.lean`](BookProof/Phi4/ChapterScalarSpectralPvm.lean), build `qedInnerPvm` / `qedOuterPvm` via `Pvm.map`, prove `qedInnerPvm.p (0, ε) ≠ 0` for all `ε > 0` (continuous spectrum reaching `0`), separate longitudinal Gauss zero-modes from transverse states, and prove parity/charge-conjugation/rotation PVM commutation + `outerConj = Γ(conjL2)`. | Targeted module builds; `sorry`-free; `[propext, Classical.choice, Quot.sound]` only. |
| **D8** | Dynamical Shift-Invert SIRK telescope & CRT–Taylor live certificate | Transfer [`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean), degree-`+2` boundary-band cutoff decay `O((C+1)^{-k} t)` (`ChapterScalarWindows` pattern — quadratic `h_QED^cont` has half of PHI4's `+4` degree jump), and `phi4_taylor_duhamel_return_bound` + `crtSystem_47` into `ChapterQedDynamicLiveCert.lean`, certifying genuine real-time `e^{-it h_QED^cont}` and displaced static-charge evolution (upgrading [`ChapterQedLiveCert.lean`](BookProof/Qed/ChapterQedLiveCert.lean)). | Targeted Lean build + Rust `qed_live_certificate` exporter pass (`PASS / FAIL 0`). |
| **D9** | Commutator homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])` & low-`e` Dyson remainder | Prove `[dΓ(h₀), dΓ(A·J)] = dΓ([h₀, A·J])` and outer $U(1)$ Gauss invariance `[dΓ(h_QED^cont), dΓ(k·π_A)] = 0` on `hbosonicFock` core vectors (contrasting `dΓ(A)dΓ(B) ≠ dΓ(AB)`), plus `O(e^{K+1})` Dyson remainder bounds (`h_0 + e A·J`) cross-checked at weak and physical coupling $e = \sqrt{4\pi\alpha} \approx 0.3028$. | Targeted module builds; audited; matches `../unfer/docs/QED_NUMERICAL_PLAN.md` `DN2`. |
| **D10** | Explicit minimal-coupling charged-matter inhabitant of `ChargedMatterQedInterface` | Upgrade `D2`'s uninhabited `ChargedMatterQedInterface` by constructing a direct-Fourier continuous-momentum Maxwell + Majorana/Dirac-spinor matter inner operator on `L²(ℝ³_k × ℝ³_A) ⊗ ℂ⁴` (using [`book.tex`](book.tex) lines 5274–5300 Majorana matrices and `α·(k - e A) + β m` — likewise convolution-free under the 3D Fourier transform — or graded `ℤ₂⁴` spinor Fock core) with every minimal-coupling term inside `h`, explicit domain, symmetry, and lower-boundedness before lifting to `dΓ(h)`. | Targeted module builds; audited; any optional perturbative renormalization bridge kept distinct from `book.tex` existence. |
| **D11** | Strict Cadabra2 remediation & Rust Shift-Invert sync (`DA6`–`DA10` / `DN1`–`DN5`) | Execute the remediation wave in [`QED analytic & Cadabra2 plan`](../unfer/docs/QED_ANALYTIC_PLAN.md) §4 (`DA6`–`DA10`: fix `qed_a3_coord = b† + b`, replace frozen-`k` / classical Poisson / discrete-mode toys with untruncated continuous `L²(ℝ³_k × ℝ³_A)` Mehler columns, quantum `[k·π_A, h_QED^cont] = 0`, continuous `static_charge`, and `book.tex` Majorana/Dirac–Maxwell checks), bind the regenerated `qed_rank2_amplitude_bound.json` in `qed_abelian_reduction.rs`, and keep doc-count/non-claim gates synchronized across `timepiece` and `unfer`. | `PASS / FAIL 0` strict replay, Rust fixture binding, targeted Cargo tests, and link/non-claim gates exit `0`. |

## Verification commands and honest boundary

```bash
# Lean (timepiece; explicit targets only, never bare lake build)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"
lake build BookProof.Qed.<ChangedModule> Work.<AuditModule>

# Rust / strict Cadabra (unfer)
cd ../unfer
cargo test -p fock_sirk --release --test qed_extended_validation --test qed_abelian_reduction --test qed_live_certificate
nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict
# On aarch64 the root flake is x86_64-only; use the ARM Cadabra shell:
# nix develop ./nix/aarch64 -c bash scripts/verify_cdb_modules.sh --strict
bash scripts/check-non-claims
nix-shell -p python3 --run "python3 scripts/check-phi4-doc-counts.py"
```

**Honest boundary.**  The free abelian realization (`D1`–`D5`), the absence of a photon
gap, infrared-regulated/Proca comparison gaps, and ghost decoupling on the ghost core are
the proved QED content.  `D6`'s continuous-momentum Maxwell fibre `qedMomContModel` is
proved in `BookProof/Qed/ChapterQedMomCont.lean`.  `D7` is complete: `qedInnerPvm` /
`qedOuterPvm`, the Borel-calculus and Stone-flow PVM identities, field parity, the
longitudinal zero-mode statement, the antilinear lift `qedOuterConj`, concrete
field-parity, charge-conjugation, and spatial-rotation maps with unconditional inner and
outer PVM commutation, and the continuous IR support statement
`qedInnerPvm.p (0, ε) ≠ 0` (`QedInnerPvmContinuousIRSupport`) are proved.  `D8` is complete:
the continuous-momentum QED time reversal, signed Duhamel/Taylor–CRT return bounds, and
polynomial-window cutoff rate are proved in `ChapterQedDynamicLiveCert.lean` with the
Rust `qed_live_certificate` exporter passing.  `D9` is complete: the QED Fock
commutator homomorphism, static-charge commutator, outer `U(1)` Gauss invariance,
composition contrast, and bounded-generator Dyson remainder bounds at weak and physical
coupling are proved in `ChapterQedFockAlgebra.lean`.  `D10` is complete: the
minimal-coupling Dirac–Maxwell spinor core `L²(ℝ³_k × ℝ³_A) ⊗ ℂ⁴` with positive squared
Hamiltonian `h = ½|π_A|² + ½|k × A|² + D²` gives the concrete inhabitant
`qedDiracChargedMatterInterface` of `ChargedMatterQedInterface` in
`ChapterQedDiracMatter.lean`.  `D11` is complete: the `DA6`–`DA10` remediation in
`qed_abelian_maxwell.cdb` passes strict replay with `PASS 39 FAIL 0 UNAVAILABLE 0 NOTE 4`,
the regenerated rank-2 fixture is bound to live `QedMomCont`, and the targeted Cargo,
link, non-claim, and doc-count gates pass.  Across QED vs QYM, `ChapterYangMillsSUNFlow.lean` (`ymMomCont_abelian_local_gauss_comm`) proves that the abelian `f_{abc} = 0` local Gauss shift commutes unconditionally on `L²(ℝ³_k × ℝ^{3 N_c}_A)` (whereas `suNMomCont_local_shift_not_comm` refutes local-$k$ commutation for interacting $SU(N)$), and `ChapterScalarMomentumConstraint.lean` models the center-of-mass $\vec{P}_{\mathrm{tot}} = \vec{0}$ momentum-constraint ensemble (`DensityMix` / `translationMix`, noting literal continuous-$L^2$ $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ is non-trace-class).  In [`book.tex`](book.tex) (lines
4003–4008), continuous QED is defined directly on `L²(ℝ³_k × ℝ³_A × ...)` via Quadratic
Ordering without lattice discretization or UV renormalization as a prerequisite; what remains
open in Lean is the 3D (`99`/`31`)
$\leftrightarrow$ 4D (`164`/`39`) time-slice/BRST intertwiner, positivity/Kugo–Ojima
inner product on the constructed linear cohomology quotient `ker Ω / im Ω`, a Gribov-free
gauge-invariant algebra, and any optional perturbative bridge to mainstream expansions
(while a physical photon mass gap is disproved in the IR).  This plan
applies the PHI4 and Verso-book lessons by protecting the exact book formulation with the
guardrail table, reusing proved second-quantization/Friedrichs/reader theorems, recording
the book's no-gap and number-changing negative results, separating realization from
spectrum, replacing trusted floats/static cells and discrete toys by continuous Mehler
checks and exact live Shift-Invert certificates, and enforcing strict replay and audit gates. 
