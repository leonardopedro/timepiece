# The Standard-Model honest boundaries: what is now a Lean theorem, and what is not

> **2026-12-27 Status Update (Read First — supersedes the 2026-11-09 P0–P8 banner below):**
> - **Verified Lean 4 corpus:** **78 `sorry`-free modules** in `BookProof/Sm/` (74 baseline E1 + 4 direct-Fourier `SM-DF1`–`SM-DF5` modules: `ChapterSmMomCont`, `ChapterSmMomContFullEsa`, `ChapterSmGradedFockEsa`, `ChapterSmExistenceUniqueness`; plus `ChapterSmHiggsVacuum` and `ChapterBookBrst*`), **21 `Work/Sm*Audit.lean`** files, strictly `[propext, Classical.choice, Quot.sound]`.
> - **Verified Rust / Cadabra2 / `nanoda`:** **119 SM Cargo tests** (**84 declared in `scripts/run-sm-full-validation`**), 4 SM `.cdb` modules (`sm_full_nested.cdb`, `sm_gauge_fixed_hamiltonian.cdb`, `faris_lavine_n_sm.cdb` 54 CHECKs, `sm_momentum_nested.cdb` 8 CHECKs), 1,241-row `sm_dictionary.rs` (`2.3e-13` max gap), and **6 pinned `nanoda` proof payloads** (none yet certifies a live SM SIRK evolution cell).
> - **Verified Staged All-States Weyl-Gauge CAR-Ghost BRST Ladder (2026-12-30, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`^axiom `):**
>   - **QYM (`SU(N)` / `SU(3)`):** [`ChapterYangMillsLongitudinalBrstDensity.lean`](BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean) — [`Work/YangMillsLongitudinalBrstDensityAudit.lean`](Work/YangMillsLongitudinalBrstDensityAudit.lean) (**78/78**).
>   - **QCD (`SU(3)_C` gluons + Dirac quarks):** [`ChapterQcdWeylBrstDensity.lean`](BookProof/Sm/ChapterQcdWeylBrstDensity.lean) — [`Work/QcdWeylBrstDensityAudit.lean`](Work/QcdWeylBrstDensityAudit.lean) (**22/22**). Exports reusable `end_descends_unique`, `coupledGen_bracket`, and generic `genBrstOmega`/`genLongBrstGaugeFix` machinery.
>   - **Electroweak (`SU(2)_L × U(1)_Y` + full 4-component Higgs sector + quartic potential + 1-gen chiral leptons + all 4 Hermitian Yukawas `yν, ye`):** [`ChapterEwWeylBrstDensity.lean`](BookProof/Sm/ChapterEwWeylBrstDensity.lean) — [`Work/EwWeylBrstDensityAudit.lean`](Work/EwWeylBrstDensityAudit.lean) (**31/31**). Includes `ewPhiCoord`, `ewCovPhi`, `ewPhiNormSq`, `(λ/4)(|φ|² - v²)²`, `ewBosGaussDer_covPhi`, `ewBosGaussDer_phiNormSq`, `ewDoubletYukawaSpec`, `ewLepYukawa1P`, and `ewDoubletSpecGen_comm_yukawa`.
>   - **1-Generation Full SM (`SU(3)_C × SU(2)_L × U(1)_Y` + 4 Higgs + 32 Weyl fermions `u, d, e, ν_e` + all 4 Yukawas `yu, yd, yν, ye`):** [`ChapterSm1GenWeylBrstDensity.lean`](BookProof/Sm/ChapterSm1GenWeylBrstDensity.lean) — [`Work/Sm1GenWeylBrstDensityAudit.lean`](Work/Sm1GenWeylBrstDensityAudit.lean) (**30/30**). Proves all **4 exact chiral anomaly cancellations** (`Tr(γ₅ Y) = 0`, `Tr(γ₅ Y³) = 0`, `Tr(γ₅ T_a² Y) = 0`, `Tr(γ₅ τ_m² Y) = 0`), `[K_a, H_SM] = 0`, `Ω_SM² = 0`, `[Ω_SM, H_SM] = 0`, unique cohomology descent, longitudinal gauge fixing `Ψ_∥ = ∑_a β_a (k·A^a)`, and the two-part longitudinal obstruction (non-normal `a_∥` and coherent-state floor `∑_a ⟨(π_∥^a)²⟩ ≥ 6` + spurious imaginary Gribov zeros), proving that **only** `A_∥`-diagonal densities are valid for longitudinal modes while transverse `G_⊥, W_⊥, B_⊥`, Higgs `φ`, and all 32 fermions remain arbitrary in `H_perp`.
>   - **Still open beyond 1-gen algebraic ladder:** 3-generation extension (block-diagonal `Fin 3` + CKM/PMNS flavor mixing), unbounded $L^2$ closure of $\Omega_{\mathrm{SM}}$ and Stone-flow descent onto the closed positive-definite Hilbert quotient $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$ plus outer nested-Fock lift (no indefinite Krein-metric problem remains on the positive-definite CAR-ghost Coulomb/longitudinal route), live Rust `ShiftInvert` dyadic certs resolving `N11`, Majorana/see-saw, dynamical EWSB, and Tier-4 Clay/OS 4D continuum SM.
> - **Dec 2026 Direct-Fourier Formalization (`SM-DF1`–`SM-DF6`):** **`ChapterSmMomCont.lean`**, **`ChapterSmMomContFullEsa.lean`**, **`ChapterSmGradedFockEsa.lean`**, and **`ChapterSmExistenceUniqueness.lean`** are all **compiled to `.olean`, registered in `BookProof.lean`, and audited strictly `[propext, Classical.choice, Quot.sound]`** (**82/82** direct-Fourier theorems: `Work/SmMomContAudit.lean` **33/33** + `Work/SmFullFormalizationAudit.lean` **49/49**), plus the Lean half of `SM-DF6` in **`ChapterUnifiedSirkPerturbation.lean`** (`Work/UnifiedSirkPerturbationAudit.lean` **13/13**). This proves `[W_r, U_r] = 0` for all 49 bosonic squares, bosonic Friedrichs conservation, concrete 96-mode 3-generation Dirac/gauge/Yukawa couplings (incl. $3\,\nu_R$), negative-Dirac unboundedness below, the single Koszul-signed mixed graded outer lift `Γˢ ⊗ Γᵃ`, `DensityMix` + $\vec{k} \to \vec{0}$ observable limit, global $SU(3)_C \times SU(2)_L \times U(1)_Y$ singlets, the local-vs-global gauge boundary, `sm163_not_hamControlsChargeOnCore`, and the Tier-3 rest-frame sectorwise mass-gap dichotomy (`sm_sector_mass_gap_dichotomy`). **Still open:** unbounded $L^2$ closure of $\Omega_{\mathrm{SM}}$ and Stone-flow descent onto the closed positive-definite Hilbert quotient $\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}$ plus outer nested-Fock lift (no indefinite Krein-metric problem remains on the positive-definite CAR-ghost Coulomb/longitudinal route), live Rust `ShiftInvert` dyadic certs resolving `N11`, Majorana/see-saw, dynamical EWSB, measured CKM/PMNS, and Tier-4 Clay/OS 4D continuum SM. See [`SM_ESA_COMPLETION_PLAN.md`](SM_ESA_COMPLETION_PLAN.md); note that `L12` below mixes historical NS `VolDom` audit entries (xv, xvii–xxii, xxiv, xxvi, xxxi) into the SM ledger.

> **Historical work order — 2026-11-09:**
> [SM_ESA_COMPLETION_PLAN.md](SM_ESA_COMPLETION_PLAN.md), P0–P8, supersedes
> “SM refinements” and any reading of the model assembly results below as a proof
> for the complete manuscript matter interaction. Bosonic ESA and its enclosure
> are proved. The existing coupled matter theorem uses only two real Higgs
> components, a finite CAR factor and fixed Dirac matrix; the constant-background
> gauge theorem is separate. Full four-component/chiral data, operator-valued
> gauge coupling, spatial Dirac derivative, physical reduction and their common
> outer lift remain to be assembled and proved. Continuum CAR alone does not
> supply the corresponding infinite-mode Hamiltonian.
>
> Physical numerical acceptance means Hashimoto-SIRK approximation of that same
> complete inner operator and its actual joint-state outer enclosure. Legacy
> independent-momentum, contraction-dropping, scalar and decoupled builders are
> comparisons, not full-SM validation. See `../unfer/docs/SM_HAMILTONIAN_AUDIT.md`.
> The source audit below is not a new compilation or renewed numerical run.

**Numerical execution — 2026-11-09c:** the complete E1 component assembly
and graded joint-state rational Hashimoto solver now run in `unfer`, with
37 targeted Cargo tests and actual Cadabra export/import verification. See
[the implementation account](../unfer/docs/SM_FULL_IMPLEMENTATION.md).
This closes numerical implementation deferrals; L12 remains the formal
common-core, full-matter ESA and physical/graded lift work. No Lean compilation
was performed for this update.

**Current state of record** (updated 2026-09-23 after the closure wave, the book-BRST wave,
and the accounting identity of §2026-09-23d in `CONSOLIDATED_PLAN.md`).  Every theorem
cited here is intended to compile inside `lake build BookProof` with no `sorry` and no
`axiom` beyond the usual `propext`, `Classical.choice`, `Quot.sound`; the axiom audits are
`Work/SmStandardModelAudit.lean`, `Work/SmHonestBoundariesAudit.lean`, and
`Work/BookBrstAudit.lean`, and (for L2, closed 2026-09-23g) `Work/SmComparisonEsaAudit.lean`.  Historical boundary quotes that the tree has since *closed*
are kept only as section titles of the form *“…was open”* — the live list is **§L** below.

> **Supersession.**  Earlier drafts of this file left §1’s “Still open” line
> (*continuum CAR*, *gauge connection inside `D`*, *ghost/BRST sector*) standing after
> §5 had already closed all three.  Those three items are **not open**.  §5.5’s
> “everything of §§1–4” was likewise wrong for them.  This rewrite reconciles the ledger
> with the modules.

---

## §L. Still open, and explicitly not claimed

This is the only live “not claimed” list for the SM wave.  Everything else in the file is
either a closed boundary (theorem now in tree) or a historical quote.

| # | Boundary | Why it stays open |
| :-- | :-- | :-- |
| L1 | **Majorana masses and the see-saw** | `book.tex` works *“in the absence of Majorana masses”*; only the Dirac-type Yukawa `M_ν φ ν_R` and its biunitary/PMNS algebra are in `h`. |
| L2 | **Unconditional bosonic ESA** `sm_h_esa` — **closed (2026-09-23g)** | Fermionic half: `sm_fermi_fl_i/ii/iii`, `sm_fermi_esa`.  Bosonic half: `BookProof/Sm/ChapterSmFarisLavine.lean` proves both Faris–Lavine inequalities against `N = 2h + Σ_m q_m² + c₀` (`sm_commForm_le`, `c = 1`; `sm_norm_le_shift`, `K = 1`; `smComparison` provably cannot serve, §2bis) and reduces `sm_h_esa` to essential self-adjointness of `N` on `polyGaussCore 163` (`sm_h_esa_of_comparison_esa`).  That former hypothesis — a Kato-type statement for a coupled quartic Schrödinger operator in 163 variables, which Faris–Lavine structurally cannot supply — is now a **theorem**: `SmComparisonEsa.smFlN_esa` (every `c₀ : ℝ`), via `smFlN_eq_hamCoreS` (`N = −Δ_S + W`, `W = Σ_r Φ_r² + Σ_m q_m² + c₀`), `HermiteGraphApprox.hamCoreS_esa` (polynomial-core transfer), and `DegKatoEsa.ccHamS_esa` (Kato's theorem for `−Δ_S + W`, `W ≥ 1` smooth, on `C_c^∞`).  Hence **`SmComparisonEsa.sm_h_esa`** is proved with no hypothesis beyond `P : SmParams`.  Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`Work/SmComparisonEsaAudit.lean`).  **Enclosure (2026-09-24b):** `BookProof/Sm/ChapterSmFockEsa.lean` lifts this to the bosonic Hamiltonian of record — `smSectorHam_esa` (every number sector of `⊕ₙ L²(ℝ^{163n})`), `smFockHam_esa` (`smFockHam` ESA on the finite-particle core `smFockCore`), and `sm_dGamma_esa` (`dΓ(h)` in the creation-left/annihilation-right spelling ESA on the finite-particle domain over `polyGaussCore 163`); axioms as above (`Work/EnclosureEsaAudit.lean`).  **Full assembly (2026-09-24c):** `BookProof/Sm/ChapterSmFullEnclosure.lean` — `smFullHam = h_B ⊗ 1 + 1 ⊗ (smDirac + smYukawa)` on `L²(ℝ¹⁶³) ⊗̂ FermiFock n` (Yukawa in a fixed Higgs background: a tensor sum, no boson–fermion coupling operator), `smFull_h_esa` (one-particle, on `polyGaussCore 163 ⊗ FermiFock n`) and `smFull_dGamma_esa` (`dΓ(h_full)` ESA on the finite-particle domain); audit `Work/FullEnclosureAudit.lean`.  **Operator-valued Yukawa (2026-09-24d):** `BookProof/Sm/ChapterSmYukawaCoupling.lean` — `smYukawaFullHam = h_B ⊗ 1 + 1 ⊗ smDirac + φ₀ ⊗ smYukawa M 1 + φ₁ ⊗ smYukawa M i` (a genuine boson–fermion coupling; `smYukawa_eq_re_im` recovers the fixed background), `smYukawa_h_esa` and `smYukawa_dGamma_esa` for `λ > 0`, via `higgsMul_relBound` (relative bound `0` from the Higgs wall) and `TensorKatoRellich.essentiallySelfAdjointOn_tensorSum_add_coupling` (Kato–Rellich for product couplings with a finite-dimensional factor); audit `Work/SmYukawaCouplingAudit.lean`. |
| L3 | **Continuum spectrum / mass gap** of the bosonic `dΓ(h)`; QCD confinement | Spectral claims are only the finite-mode fermionic spectrum/gap and the one-particle relativistic energies. |
| L4 | **EWSB as dynamics**; measured CKM/PMNS parameters | Statics only (vacuum manifold, Goldstone flatness, radial curvature, mass form of broken generators). No expansion of `H` around the vacuum, no `W/Z` mass value, no Wolfenstein/PMNS angles, phases, ordering or absolute masses — only unitarity identities and `yukawa_entry_bound`. |
| L5 | **Size of the BRST cohomology** `ker Ω / im Ω` | The quotient is defined and well defined (`exactStates_le_physicalStates`); its dimension is not claimed. |
| L6 | **Continuum local Gauss law** | The local gauge algebra is a finite-dimensional Lie algebra with derivations `∂_μ` (book’s totally antisymmetric `SU(N)` structure constants); Gauss law closes in that algebra, not at every point of continuum space. |
| L7 | **Faddeev–Popov determinant (SM/book formalism)** | The book’s BRST formalism uses none and none is constructed. (The separate QYM abelian FP sector is `ChapterYangMillsGhostSector.lean`, not part of the SM `h`/`N` record.) |
| L8 | **Continuum CAR beyond the Fock representation** | `ChapterSmCarContinuum` builds the Fock rep on the vacuum over `ℓ²(ℕ)` / arbitrary separable one-particle space; nothing about inequivalent representations, the C\*-completion, or a Hamiltonian on that space. |
| L9 | **Gauge-field dynamics / continuum limit of `D`** | Connection in `ChapterSmGaugeConnection` is a constant collective-coordinate background: `D_j = i(k_j + A_j)` carries `ik_j`, not an unbounded derivative, so that module’s `[D_j, D_l]` sees only the non-abelian part of `F` (`∂A = 0` by construction). The **full** `F_{μν} = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` (curl **and** `f^{abc}AA`) is in the tree as `smMagG`/`smMagW`/`smMagB` — but no gauge-field dynamics (time evolution of `A`) and no continuum limit of `D` on `L²(ℝ³)` is claimed. **Route correction (2026-11-09):** retain the stated SM jet coordinates. The NS/QG derivative-convolution elimination does not redefine this operator; its missing full matter bridge is P0–P4 in the current completion plan. |
| L10 | **Finite mode set for the SM BRST multiplet** | One plane-wave matter multiplet + twelve ghosts (and the book’s `N`-colour realization); not a full continuum field BRST. |
| L11 | **QG accounting identity in the SM form** | QG 3D reduction is **non-ADM** (`book.tex` ~8226–8244): `v^μ = δ^μ_0`, ghosts constant in the timepiece, charge with 4D functional form; frame fermion `{G, i b_j A_0^j}` is **not** covered by `bookGfTerm_eq_zero_of_Afield0`. |
| L12 | **ESA of the complete manuscript matter assembly and physical outer lift** | The model results in L2 remain valid within their scope. Full four-real-Higgs/chiral data, operator-valued gauge coupling, spatial Dirac derivative and the common-core physical reduction/lift require `SM_ESA_COMPLETION_PLAN.md` P0–P6. The infinite-mode operator requires P7 where intended. **P5's kinematic half is now closed (2026-11-12, plan §44):** `BookProof/Sm/ChapterSmPhysicalReductionEsa.lean` proves the closure-level parity reduction — `deficiencyTrivialAt_iff_sectors`, `smNormalForm_esd_iff_parity_sectors` under `ParityGradedCoeffs` alone, plus `topologicalClosure_evenCore`/`topologicalClosure_oddCore` — so the deficiency space of the full normal form is trivial iff both parity sectors are, and each sector restriction has a dense graph core. This does **not** prove ESA of either sector: that is P4's `PotSelfBound`/`FormDomainComparison`, unchanged and still a hypothesis, and the graded outer lift `Γ_s ⊗ Γ_a` consumes it. **Two follow-ups landed the same day.** (i) The parity split does *not* weaken P4 (plan §45): `BookProof/Sm/ChapterSmSectorFormDomain.lean` proves every elementary tensor is a parity eigenvector (`coupledParity_deltaFun`), so the whole inner test class sits inside each sector and a sector-only relative bound already gives the scalar one (`scalarBound_of_evenSectorBound`, `scalarBound_of_oddSectorBound`); `PotSelfBound`/`FormDomainComparison` is therefore one open problem, not two, and the parity sector is not an easier route. (ii) The BRST *algebra* is now built (plan §46, `BookProof/Sm/ChapterSmBrstQuotient.lean`): nilpotency ⇒ `im Q ⊆ ker Q`, ghost nullity for a charge symmetric for the charge form, well-definedness of that form on the cohomology (`kform_well_defined`), parity descent of `ker Q`/`im Q`, orthogonality of the sectors for the charge form, and sector-by-sector positivity. The Kugo–Ojima condition `PhysicalPositivity` remains a **named input, not a theorem** — the quartet structure of the model's charge is not built — so still no positive physical inner product is claimed. **Two more follow-ups (2026-11-12, plan §47–§48).** (iii) The quartet *mechanism* is now proved (plan §47, `BookProof/Sm/ChapterSmQuartet.lean`): from `Q P + P Q = 1 − V` with `V`'s range in `ker Q` one derives `V Q = 0`, the decomposition `x = Q (P x) + V x` of every closed `x`, the reduction `⟨x,x⟩_η = ⟨V x, V x⟩_η`, and hence `PhysicalPositivity` itself (`physicalPositivity_of_quartet`), sector by sector as well (`physicalPositivity_of_quartet_sectors`); `exQuartet` is a non-vacuous 2⊕1-dimensional instance whose cohomology is one-dimensional (`exE2_not_exact`), and `isBrst_smBrstCharge` links the SM charge. The SM's own `(P, V)` is still missing, so this is a mechanism, not an SM proof. (iv) P4's reverse estimate is now **derived from one algebraic hypothesis** (plan §48, `ChapterSmReverseEllipticQuartic.lean`): `GradDom` (`∑_j ‖(∂_j W) p‖² ≤ a ‖W p‖² + b ‖p‖²`) implies `∃ β, PotSelfBound P c₀ β` (`exists_potSelfBound_of_gradDom`), by the identity `‖B‖² = Re ⟪B,N⟫ − Re ⟪B,k⟫` plus §23's weighted integration by parts, Cauchy–Schwarz and Young — **no elliptic regularity is used**. `GradDom` holds for a coercive quartic (`gradDom_coercive_quartic`) and fails for the flat `X₀²X₁²` (`not_gradDom_flat_quartic`), and it is *not* established for `smPotPoly`, so `PotSelfBound` remains a hypothesis — P4 is now one algebraic question about the 49 field polynomials rather than an analytic statement about `−Δ_S + W`. **(v) The 49 flat directions do not refute `GradDom` (plan §49, `ChapterSmGradDomStructural.lean`):** the magnetic forms *are* of the `X₀²X₁²` type (their squares vanish on `G = 0`), yet `W` carries the coercive quadratic `∑_m q_m²` and every `∂_j Φ_r` is linear in the momentum coordinates, so `pointwise_dom_of_sq_sum` gives `∑_j (∂_j W)² ≤ a W² + b` with explicit `a, b`; the model `X₀²X₁² + X₀² + X₁²` obeys it with `a = 40, b = 24` (`gradDom_flat_plus_quadratic`) where the bare `X₀²X₁²` obeys nothing. Not formalized: the per-form support table for the 49 forms and the pointwise→`L²` transfer (the `l2_gradDom_of_pointwise` once cited in §48's docstring did not exist at that date; it was supplied later — plan §52, see (viii)). So `PotSelfBound` remains a hypothesis, with the algebraic question now answered affirmatively and only those two bookkeeping steps open. **(vi) The physical projector is constructed, not assumed (plan §50):** from a b-ghost satisfying `Q P Q = Q` and `P Q P = P`, `V = 1 − (Q P + P Q) + Q P² Q` is a projector with `Q V = V Q = 0` and `Q (P − Q P²) + (P − Q P²) Q = 1 − V` (`quartetOfHomotopy`), so `PhysicalPositivity` follows from **one** input (`physicalPositivity_of_homotopy`); a parity-even b-ghost gives a parity-even `V` (`physProjOf_commute_parity`, `physProjOf_mem_even`) and `physicalPositivity_of_homotopy_sectors` is the ghost-parity-even statement. The SM's own b-ghost is still missing, so `PhysicalPositivity` for `smBrstCharge` is still a named input — now a single one. **(vii) The per-form support table is the single remaining input for `PotSelfBound` (plan §51–§52):** `linForm`/`polyW_linForm`, the Cauchy–Schwarz bound `sq_polyW_linForm_le` and `gradBound_of_linear` show that a support table `∂_j Φ_r = ∑_{i∈L} b_i x_i` with `L ⊆ smS` *is* `GradBound`, coefficients included; `smPotPoly_eq_wsSum` identifies `smPotPoly` with `wsSum`; `ChapterSmGradDomTransfer` integrates the pointwise bound (`l2_gradDom_of_pointwise`) and `exists_potSelfBound_of_gradBound` composes the chain into `∃ β, PotSelfBound P c₀ β`. What then remained was the `pderiv` computation for the five families (none of which meets a derivative coordinate) — one finite algebraic input, discharged in (viii). **(viii) `PotSelfBound` is proved — P4's elliptic input is discharged (2026-11-13, plan §53, `BookProof/Sm/ChapterSmGradTable.lean`):** the per-form `pderiv` table is supplied not form by form but by a *normal form*: `Biform A T` carries the polynomial together with its coefficients (a constant, linear atoms in `T`, bilinear atoms in `A`), `pderiv_eq` reads the derivative at `j ∈ A` off that data (`∂ poly = ∑_v C (sqf j v + sqf v j) · X v`, the linear part vanishing because `A ∩ T = ∅`), and `sq_le` is Cauchy–Schwarz against the coercive quadratic on `A`. The five families are `Biform smS (univ \ smS)` by shape alone — no `levi`/`fabc`/`eabc`/`tgen`/`ygen` bookkeeping, and no numerical constant: `gradBound_smPhi`'s constant is the total squared coefficient. Hence **`exists_potSelfBound_sm : 0 ≤ c₀ → ∃ β, PotSelfBound P c₀ β`** for every parameter set, by §52's `exists_potSelfBound_of_gradBound`. The six prose blocks that recorded the self-bound as open (§22, §23, §26, §27, §35 of `BookProof.lean` and `ChapterSmKineticGarding`'s docstring) are corrected in the same commit, since the route they proposed — interpolating `∇` against the graph norm, or the Hessian sign identity — is not the route that works. What (viii) does **not** give: `PhysicalPositivity` still has no matter-model quartet data (L12 (iii)/(vi) stand), no physical inner product is claimed, `PotSelfBound` is an estimate about `W` rather than a spectral statement about the joint operator, and `β` is produced, not computed sharply. **(ix) The produced constant is *used*, and the normal form's reuse has a proved boundary (2026-11-13, plan §54):** `ChapterSmGradTable` §5 turns §53's `∃ β` into the downstream statements instead of leaving them conditional — `PotSelfBound_mono` (monotone in `β`), `exists_potSelfBound_sm_nonneg` (`∃ β, 0 ≤ β ∧ PotSelfBound P c₀ β`), then **§19's `hpoly`** (`exists_kineticSum_bound_sm`) and **§15's P2 relative bound** (`exists_smNormalForm_norm_le`), both by the §26/§15 lemmas at that `β`. The four hypotheses §15's lemma carries but does not consume (`_hpos`, `_hkin`, `_hcoord`, `_hmass`) are kept `_`-prefixed and documented, so the statements are drop-in replacements rather than silently strengthened. On the cross-model question — does the same normal form prove QYM's and NS's gradient domination "the same way"? — the answer is split, and the split is the result: `Biform`, `pderiv_eq` and `sq_le` are dimension- and model-generic, so the QYM and NS forms *are* normal forms with their derivative table and Cauchy–Schwarz bound, but **`GradDom` is false for the QYM potential**. `weylPotPoly Φ = ∑_j Φ_j² + 1` carries no coercive quadratic; at a single bilinear form it is `weylFlat`, identified with `YangMillsNonAbelianEsa.weylPotPoly (fun _ : Fin 1 => X₀X₁)` by `weylFlat_eq_weylPotPoly`, and `not_gradDom_weylFlat` refutes the domination on the curve `(t, 1/t)`, where the gradient terms give `4/t² + 4t²` while `W` stays `2` — §48's flat mechanism, now at the model that needs it. What this does **not** say: nothing about QYM's or NS's elliptic estimates beyond that obstruction, and no positive result for those models — their coercive input (a confining term, a mass term, an anisotropic weight) must come from their own structure, not from the SM's `∑_m q_m²`, and only the QYM instance was formalised at that date — the NS half stood as the proof template, which (xi) below now replaces with a proved NS statement. **(x) The obstruction is sharp, and the quartet attempt is withdrawn (2026-11-13, plan §55):** putting the coercive term back identifies the whole difference — `weylCoercive Φ M = weylPotPoly Φ + ∑_{m∈M} X_m²` is `wsSum Φ M 1` (`weylCoercive_eq_wsSum`), so §49's estimate applies unchanged (`gradDom_weylCoercive`) and at `X₀X₁` gives `a = 40`, `b = 24` (`gradDom_weylCoercive_flat`) against §54's `not_gradDom_weylFlat` for the same potential without the term. So what QYM/NS lack is a term, not a technique; choosing it is modelling, and no sharp constant is computed. On the quartet: the request to build the SM's own b-ghost was **not** carried through and nothing was upgraded. The abelian (`f3 = 0`) sector was attempted — `c† ⊗ T` over the matter space with `b ⊗ S` for a generalized inverse `S` — and withdrawn for two reasons: this Mathlib has no product inner-product space (so the two-slot model cannot feed `IsBrst`/`BrstQuartet` without an `EuclideanSpace` reformulation), and, decisively, the ghost-pairing metric `(u,v) ↦ (v,u)` satisfies `η (V x) = V (η x)` but **not** the `η (V y) = V y` that the no-ghost theorem needs — invariance of the physical subspace is not definiteness of it. `PhysicalPositivity` for `smBrstCharge` therefore remains a named input, now with two named missing objects (a contracting homotopy for the non-abelian complex, and a Krein metric fixing the physical subspace) rather than one. **(xii) The b-ghost is built, on an index-restricted space (2026-11-13, plan §57, `BookProof/Sm/ChapterSmIndexGhostQuartet.lean`):** the `EuclideanSpace` reformulation (x) named as missing exists, and the second obstruction was a property of the *pairing* metric rather than of the model.  On `Space n m = EuclideanSpace ℂ ((Fin n × Bool) ⊕ Fin m)` — ghost `(a, false)`, antighost `(a, true)`, physical `inr j` — the charge shifts ghost→antighost, the b-ghost shifts back, and the index-swap metric `Eta` is proved to fix the *computed* projector's range (`eta_physProj`), because that projector lands on the physical coordinates where `Eta` is the identity.  Every hypothesis of `physicalPositivity_of_homotopy` is discharged at every `n, m` (`Q_nil`, `QPQ`, `PQP`, `krein`, `symm` via `Eta_inner`/`Eta_involutive`, `eta_physProj`), so `physicalPositivity` carries **no hypotheses**, and `physVec_not_exact` keeps it from being vacuous (a physical mode is closed and not a gauge orbit).  This is **not** `smBrstCharge`: that charge is a `Module.End` on `FermiFock (m + 12)`, so what remains is an inner product on that Fock space and the identification of its twelve ghost modes with the index pattern — an identification, no longer quartet data.  Nothing is upgraded for the SM until that identification is written down. **(xiii) The Fock side: the product was never missing, the identification is partial (2026-11-13, plan §60, `BookProof/Sm/ChapterSmIndexGhostFock.lean`):** (xii) named "an inner product on that Fock space" as the remaining gap, and read literally that is wrong — `FermiFock n = EuclideanSpace ℂ (Finset (Fin n))` *is* an ℓ² space, `occ_inner` is its orthonormal occupation basis and `inner_creat_left` makes the CAR operators its adjoints.  What is proved there instead: the twelve ghost modes `ghostMode m a` inject into `Fin (m + 12)`, their occupation vectors `ghostVec` are orthonormal (`ghostVec_orthonormal`, so the one-particle ghost sector is an isometric copy of `EuclideanSpace ℂ (Fin 12)`), that copy is the orbit of the vacuum under `ghostCre` (`ghostCre_vac`), and the metric pairing the index model calls `η` is the Fock adjunction `b_a = (c^a)†` (`ghost_pairing`).  What is **not** identified: `smBrstCharge` is a degree-one derivation `∑ χ_a G^a − ½ ∑ f χ β`, so it does not preserve the one-particle ghost sector — a single ghost does not map to a single antighost — and the index quartet is therefore the free part of the ghost complex rather than a subcomplex of the SM charge.  The open object is the b-ghost of the derivation. **(xv) `VolDom` is refuted on the normal form, and the repair is a different model (2026-11-13, plan §61, `BookProof/Ns/ChapterNsVolDomShear.lean`):** the penalty across the shear family leads with `(εt)²/2`, and `shear_grad_sq` is the exact identity `∑(∂V)² = V²(4/t² + 4/ε²)`; `not_volDom_shear` then shows `¬ ∃ A B` bounding the gradient by the potential, by the single family `(1/d, d)` on which the potential is the constant `1/2` while the gradient grows like `1/d`.  **The bridge from the model's literal `volPot` to this normal form is not formalized** — it is the §58.1 second-order expansion plus a measurement — so the refutation is stated for the normal form, in the module and in the plan.  A deformation norm `V_κ + (μ/2)∑(1+|k|²)|ξ̂|²` does appear to repair the estimate (measured sup `≈ 21` at `μ = 0.01`, and the shear ratio *decreases* as the tilt shrinks, unlike `μ = 0`), but that is a measurement on a truncation of a *changed* Lagrangian, and the `μ = 0` column below `ε = 1e-4` is floating-point cancellation, not data. See also (xxiii) below: the SM's own quartet data **is** built (§8 of `ChapterSmQuartet`, `smQuartet`/`smBghost`/`smPhysProj`, choice-based), so the phrases "the SM's own `(P, V)` is still missing" in (iii)/(vi) and "two named missing objects" in (x) are superseded.
(xvi) The b-ghost of the derivation exists and contracts onto matter (2026-11-13, plan §62, `BookProof/Sm/ChapterSmIndexGhostDerivation.lean`):** the antighost sum `b = ∑_a β_a` satisfies `{∑_a χ_a G^a, ∑_b β_b} = ∑_a G^a` (`bGhost_anticomm`), so `bGhost_no_contraction` says a homotopy for the derivation would force the Gauss generators to sum to the identity, and `bGhost_anticomm_abelian` identifies §57's index quartet with the `∑ G^a = 0` fibre.  **The structure-constant half of `smBrstCharge` is now computed (2026-11-13b, plan §65, `BookProof/Sm/ChapterSmIndexGhostRemainder.lean`):** the antighost leaves *two* contraction channels past `χ_a χ_b` (`cubic_anticomm`), antisymmetry makes them equal, and so `{Q, b} = 2∑(∑_y f_{yxe})χ_x β_e` (`Q_anticomm_bGhost`) and `{Ω, b} = ∑_a G^a − ∑_{x,e}(∑_y f_{yxe})χ_x β_e` (`brstCharge_anticomm_bGhost`) — the remainder is the **first-slot trace** of `f`, which antisymmetry does not kill.  For `su(2)` that trace is `−1` (`su2Trace_nonzero`), so `b` is not a contracting homotopy for the full charge; when the trace vanishes `b` anticommutes with the whole charge (`brstCharge_anticomm_bGhost_of_trace_zero`, `…_abelian`).  The remainder's cohomological meaning is still open and `PhysicalPositivity` for `smBrstCharge` stays a named input.  **The SM-specialized corollary *is* asserted (corrected 2026-11-13c, module §6):** `smBrstCharge_anticomm_bGhost` states `{smBrstCharge, bGhost} = gaussSum − ∑(first-slot trace)·χβ` at `Module.End ℂ (FermiFock (m + 12))` with no hypothesis on `b`. Transporting the abstract theorem does not terminate — `whnf` past 8M heartbeats, an instance diamond between `LinearMap.instAdd` and the `End`-ring — so the computation is re-run in the concrete ring with `Q_anticomm_bGhost` and `bGhost_anticomm` as inputs; what is unproved is only the definitional transport, not the statement.
(xvii) The shear normal form's expansion is an identity, and the transfer is amplitude-independent (2026-11-13b, plan §63, `BookProof/Ns/ChapterNsVolDomExpansion.lean`):** for the indicator matrices `N = δ_{i0}δ_{j1}`, `B = δ_{i1}δ_{j0}` one has `N² = B² = 0`, hence `det(I + tN) = 1` at every amplitude (`det_one_add_shM`) and `det(I + tN + εB) = 1 − εt` **exactly** (`det_one_add_smul`) — the residual has no `t²`, `ε²` or `O(ε²)` term, only the mixed one (`volResid_eq`).  `normForm_grad_sq` proves the ratio law for *every* amplitude constant `c`, so `not_volDom_normForm` refutes domination for every nonzero multiple of the normal form, and `shearPot_eq_normForm` identifies §61's potential as the `c = 1/2` member.  **Partly formalized (2026-11-13c, plan §66, `BookProof/Ns/ChapterNsVolDomReconstruction.lean`):** the grid half of that passage now is a theorem — discrete orthogonality `dft_orthogonal` (`∑_{j<N} ω^{m·j} = 0` unless `N ∣ m`) — and so is the transfer of the constant: `volPot_of_single_mode` gives `volPot = (κ/2)Λ²` for a single-mode residual and `volPot_of_shear_constant` specialises `Λ = c·ε·t`, so the `c` of `normForm c` is the *measured* constant.  **Still not formalized:** the assembly `(1/N)Σ_j |R(a_j)|² = Σ_q |R̂_q|²` (unitarity of the discrete transform, i.e. Parseval plus the convolution `detCoef`); the spectrum stays the hypothesis `hspec`, and §58's measurement remains its numerical evidence.
(xviii) The deformation-norm repair closes, and its constant is forced (2026-11-13b, plan §64, `BookProof/Ns/ChapterNsVolDomMuRepair.lean`):** for `V_μ = ½(εt)² + (μ/2)(t² + ε²)` with `μ > 0`, the gradient sum is `ab(a+b) + 4μab + μ²(a+b)` on `a = t²`, `b = ε²`, and `muPot_quad_bound` gives `4μ∑(∂V_μ)² ≤ (5 + μ)(ab + μ(a+b))² + 4μ³`, i.e. `muPot_dom : ∑(∂V_μ)² ≤ (5/μ + 1)·V_μ² + μ²`.  The constant is not slack: `muPot_no_hom_dom` shows that for *every* `A` some state has `∑(∂V_μ)² > A·V_μ²` (on the diagonal `t = ε = δ → 0` the gradient decays like `δ²` and `V_μ²` like `δ⁴`), so the affine shape is forced.  `muPot_zero` records that the `μ = 0` member is exactly §61's potential, so this is a **family-level closure of a changed Lagrangian**: the model's own `volPot` stays un-dominated, and `lagGradDom_of_volDom`'s chain has been re-run for the augmentation, not for the original penalty.

(xix) The Fourier reconstruction of `det F − 1`, as far as it is algebraic (2026-11-13c, plan §66, `BookProof/Ns/ChapterNsVolDomReconstruction.lean`):** §63's boundary is now split in two.  The dual grid is orthogonal — `dft_orthogonal` (`∑_{j<N} ω^{m·j} = 0` unless `N ∣ m`) and `dft_zero` (`= N` at the zero mode), from the finite geometric series plus `ω^N = 1`, with no measure theory — and a **single-mode** residual is exactly its coefficient: `volPot_of_single_mode` proves `volPot kappa kv = (κ/2)Λ²` when the spectrum is supported at the zero mode, and `volPot_of_shear_constant` / `volPot_of_shear_constant_normForm` set `Λ = c·ε·t`, so the penalty is `(κ/2)` times the value of `normForm c` and the `c` §63 refutes domination for is the measured one.  **What stays open:** the spectral hypothesis `hspec` *is* the reconstruction — the identity `(1/N)Σ_j|R(a_j)|² = Σ_q|R̂_q|²` is not formalized — so the spectrum of `volPot` is assumed rather than derived, and the model's penalty is still not literally reconstructed from position-space data.
(xx) The augmented Lagrangian closes the NS chain with no hypothesis (2026-11-13c, plan §67, `BookProof/Ns/ChapterNsVolDomMuLagrangian.lean`):** §61 left `lagGradDom_of_volDom`'s `VolDom` hypothesis unsatisfiable for the model's own penalty.  Feeding §64's estimate back in closes it: on the two-coordinate Lagrangian `W = 1 + ½(t² + ε²) + V_μ`, `lagGradDom_mu` proves `∑_i (∂_i W)² ≤ (2A + 2)W² + (2B + 2)` at every real point with **no** hypothesis, `A = 5/μ + 1`, `B = μ²`.  The constants add because `(x + d)² ≤ 2x² + 2d²` (coefficient `2` on the shear quadratic, `ev2_pderiv_lagMu_zero`/`_one`), `muPot_dom_nonneg` supplies the non-negative `A, B` that the comparison `A V_μ² ≤ A W²` needs, and `V_μ ≤ W` together with `t² + ε² ≤ W² + 1` follows from `W ≥ 1` (`one_le_ev2_lagMu`).  **Not claimed:** the three-dimensional model's `volPot` (still un-dominated, §61), and ESA of `N_L`, which stays the explicit hypothesis of `lagKoopman_esa_of_comparison_esa`.

(xxi) The Plancherel assembly is done, and `hspec` is derived rather than assumed (2026-11-14, plan §68, `BookProof/Ns/ChapterNsVolDomReconstruction.lean`):** §66 could only say that `volPot`'s spectrum *is* supported at the zero mode (`hspec`).  The instrument is now in the tree: `coeff_eq_zero_of_grid_vanishing` inverts the discrete transform on a grid (multiply by `e^{−i q'·a}`, sum, use the unitarity of the transform) and `coeff_eq_zero_of_grid_const` handles a constant right-hand side.  Applied through `det_deformation_eq` — which already writes `det(I + ∇ξ(a))` as a Fourier series — a residual that is *spatially constant* on the grid has no nonzero frequency (`detCoef_eval_eq_zero_of_constant`), and `volCoef_eq_zero_of_constant` lifts that from evaluations to the polynomial (`mvpoly_eq_zero_of_eval_real_fintype`, `MvPolynomial.funext_set` on the real line).  Hence `volPot_of_single_mode_of_constant` and `volPot_of_shear_constant_of_const` — no `hspec`.  **What is still assumed:** the unitarity of the transform on the grid (`horth`) — a statement about the numerical grid, not about the physics.  Its commensurate case is what `dft_orthogonal` serves, but the reduction of the general `horth` to it (labelling the modes by their grid frequencies, injective mod `N`) is **not** formalized, so the gain is one layer, not zero.
(xxii) The gradient-domination constants do not depend on the dimension (2026-11-14, plan §69, `BookProof/Ns/ChapterNsVolDomMuLagrangian.lean` §3–§4):** §67 closed the NS chain in the two shear coordinates, which could be read as a two-dimensional accident.  `lagGradDom_family` proves the same estimate in `n` coordinates with the *same* `a = 2A + 2`, `b = 2B + 2` — the absorption `Σ_i x_i² = 2(W − 1 − V) ≤ W² + 1` happens once and no step multiplies by `n` — and `lagGradDom_mu_nine` assembles the augmented Lagrangian in the **nine components of the 3D deformation gradient**, the coordinates the volume penalty actually lives in, with the two shear entries carrying `V_μ` and the other seven flat (`V9`, `d9`, `d9_sum`).  **Not claimed:** the model's own `volPot` is still un-dominated (§61) — this removes the impression that the repair was two-dimensional, not the obstruction — and no ESA of the 3D Lagrangian generator.
(xxiii) The quartet data exists; what was missing is why the explicit antighost cannot be it (2026-11-14, plan §70, `BookProof/Sm/ChapterSmIndexGhostRemainder.lean` §7):** items (x) and (xii) above recorded the quartet as missing.  That is stale: `ChapterSmQuartet` §8 builds `smQuartet`, `smBghost`, `smPhysProj` by `exists_contractingHomotopy` — a *choice* of complement of the exact states in the closed space, on the finite-dimensional `FermiFock (m + 12)` — so `physicalPositivity_of_quartet` applies, and §9 reduces the remaining input to positivity of the charge form on `range smPhysProj`.  New here is the *reason* a chosen homotopy is needed rather than the model's antighost sum: `bGhost_quartet_iff` shows the quartet condition `Q P Q = Q` at `P = bGhost m` is equivalent to `(Σ_a G^a − traceEnd)·Q = Q`, where `traceEnd` is the first-slot trace of `smStruct`; the proof is `{Q, b} = S` (`smBrstCharge_anticomm_bGhost`), `Q² = 0` (`smBrstCharge_nilpotent`) and `Q b Q = (S − bQ)Q = SQ`.  So the explicit antighost is a contracting homotopy exactly when the trace-corrected Gauss generators act as the identity on the charge's range — the condition `bGhost_no_contraction` named.  **Still open:** `PhysicalPositivity (smBrstCharge m T f3) η` itself.  It remains a no-ghost estimate on `range smPhysProj`, and the choice-based construction does not identify that range with the transverse, ghost-parity-even subspace; nothing in §70 proves positivity.

(xxiv) The grid unitarity is derived, and what replaces it is a statement about the truncation (2026-11-14b, plan §71, `BookProof/Ns/ChapterNsVolDomReconstruction.lean` §4):** (xxi)'s Plancherel step assumed `horth`, the unitarity of the discrete transform on the grid.  On the `N`-point grid `j ↦ j•e` along `e ≠ 0` it is now derived: `phase_smul_eq_gridRoot` identifies the plane-wave pairing with `ζ^{m·j}` (`ζ = e^{2πi/N}`) once `⟨q − q', e⟩ = 2πm/N`; `geom_sum_gridRoot` computes the geometric sum for an integer mode number (`m : ℤ`, which is what a difference of real wave numbers gives — `dft_orthogonal`'s `ℕ` version does not suffice); `horth_of_commensurate` assembles the two under the labelling `N ∣ m ↔ q = q'`, and `volPot_of_single_mode_of_commensurate` / `volPot_of_shear_constant_of_commensurate` are §3's theorems with `horth` replaced by it.  **What is not derived:** the labelling.  That every pairwise difference of wave numbers is a lattice fraction `2πm/N` along `e`, with the residue separating the modes, is a property of the truncated mode set, not of `kv`; it is false for a generic choice, and no proof here reads it off the model.  The grid in (xxiv) is a line of `N` points; (xxvi) below extends it to a three-dimensional box and analyses the aliasing that appears across directions.  So the gain is that the Plancherel step has no *abstract* unitarity input left — not that the reconstruction is unconditional.
(xxv) Positivity is decided *not* to follow from the quartet schema (2026-11-14b, plan §72–§73, `BookProof/Sm/ChapterSmQuartet.lean` §10, `ChapterSmIndexGhostRemainder` §8):** (xxiii) reduced `PhysicalPositivity (smBrstCharge m T f3) η` to a no-ghost estimate on `range smPhysProj`, and that reduction could be read as "the remaining work is bookkeeping".  It is not, and the counterexample is explicit: on `EuclideanSpace ℂ (Fin 3)`, `Q` maps `e₀ ↦ e₁` and kills `e₁, e₂`, `b` maps `e₁ ↦ e₀`, and `V` projects onto `e₂`; then `Q b + b Q = 1 − V`, `V` is idempotent and `Q V = 0` (`exQuartet3`), so the quartet data exist with no choice and no hypothesis.  The metric `η x = x₁ e₀ + x₀ e₁ − x₂ e₂` is self-adjoint (`kform_exEtah_symm`) and the charge is symmetric for it (`kform_exEtah_Q`) — §3's `hSymm` and `hKrein`.  Yet at the physical state `(kform η e₂ e₂).re = −1` (`exNotPhysicalPositivity`).  So the *metric*, not the projection, is what decides positivity, and no strengthening on the projection side can recover it.  **Scope:** this is a statement about the quartet schema, not about the SM's own physical sector, which is neither proved positive nor proved negative anywhere in the corpus.  Alongside it, `quartet_iff_of_anticomm` puts (xxiii)'s equivalence in an arbitrary ring (`Q*Q = 0`, `Q*b + b*Q = S` ⇒ `Q*b*Q = Q ↔ S*Q = Q`), which is the honest answer to whether `(Σ G^a − traceEnd) Q = Q` can be decided: it says the remainder acts as the identity on `range Q` — a matter-sector statement, not a ghost-algebra identity — so `su2Trace 1 0 = −1` refutes it for `bGhost` and cannot settle it for another candidate.
(xxvi) **The three-dimensional box: aliasing is a residue condition in every direction (2026-11-14c, plan §74, `BookProof/Ns/ChapterNsVolDomReconstruction.lean` §5):** (xxiv) analysed a line of `N` points and left aliasing across directions open.  On the box `j ↦ Σ_x j x • e x` with `j x < N`, the three coordinate vectors assumed independent (`latPoint_injective`, `gridBox_card` for `N³` distinct points), the phase factorises (`phase_latPoint`: `ζ^{Σ_x m x · j x}`) and so does the geometric sum (`geom_sum_latBox`): it is `N³` exactly when `N ∣ m x` for **every** `x`, and one non-commensurate direction kills the whole sum — a mode cannot be repaired direction by direction.  `horth_of_lattice_commensurate` is (xxiv)'s unitarity hypothesis on the box, and `latBox_character_one_iff` identifies the alias classes: the character is trivial on the box exactly when each dual component differs by a multiple of `2π`, i.e. `q − q' ∈ N·Λ*`.  The *total* wave number plays no role — two modes collide whenever their residue vector does, and only then.  **What this does not do:** the labelling is still a property of the truncation rather than of `kv` (one model fact in each of three directions instead of one), the box is one truncation, and nothing is claimed about the penalty off the constant family.

(xxvii) **The no-ghost metrics are exactly those positive on the physical range (2026-11-14c, plan §75, `BookProof/Sm/ChapterSmQuartet.lean` §11):** (xxv) decided that the quartet schema does not supply the sign; this says what does, as an *equivalence*: `physicalPositivity_iff_physForm` proves `PhysicalPositivity Q η` holds iff `η` is positive definite on `range V` (non-negative there and vanishing only at `0`).  The reverse direction is §9's `physicalPositivity_of_quartet_on_range`; the forward direction uses idempotence, the radical condition and `V Q = 0` — a fixed point of `V` lying in the gauge orbit is `0`.  Two consequences: `physicalPositivity_congr` — metrics agreeing on `range V` are no-ghost together, so the ghost directions are irrelevant and no change away from the physical subspace can create the sign; and `range_physProj_eq_inf` — when the b-ghost kills the physical subspace, `range V = ker Q ⊓ ker b`, the harmonic representatives.  At the SM charge, `smPhysicalPositivity_iff_physForm` makes the check a sign computation on `range smPhysProj` — for the *canonical* projector `smPhysProjFormula` that range is `ker Ω ⊓ (range Ω)ᗮ`; for the chosen `smPhysProj` it is `ker Ω ⊓ ker P`, see the correction below.  **What is not done:** the equivalence does not *produce* the sign (xxv's model satisfies the same hypotheses with the opposite sign on `range V`), and the ghost-parity metric of (xxix) is a **candidate** rather than a verification — it is built and graded, but its sign on `range smPhysProj` is exactly the norm inequality left open there — so the SM statement is an equivalence in `η`, not a verification for a particular `η`.  Nothing here proves or refutes positivity for the SM's physical sector.

(xxviii) **The trace-corrected Gauss equation: what it asks of a candidate (2026-11-14c, plan §76, `BookProof/Sm/ChapterSmIndexGhostRemainder.lean` §9):** (xxv) left the equation undecided for a candidate.  Three things are now settled about its *form*.  First, it is one equation rather than two: from `Q² = 0` and `{Q, b} = S` one has `Q b Q = S Q` identically (`QbQ_eq_SQ`), and at the SM charge this is `(Σ − trace) Ω = Ω b Ω` (`smBrstCharge_mul_traceCorrected`) — so the equation constrains the charge algebra, and changing the b-ghost alone cannot make it true or false.  Second, the correction is invisible when it kills the range: if `T Q = 0` then `(S − T) Q = Q` and `S Q = Q` are the same equation (`trace_correction_iff`) — the explicit antighost fails at `su₂` precisely because its correction does *not* kill the range (`su2Trace 1 0 = −1`).  Third, a candidate satisfying it exists: `quartet_condition_of_contracting` shows that any `b` contracting `Q` on its range (`Q b Q = Q`, which `exists_contractingHomotopy` supplies in finite dimension) makes the equation hold for its own anticommutator, and `CandModel.cand_equation` exhibits a two-dimensional instance with a **nonzero** correction (`tr`: `x ↦ x₀ e₀`, `tr q = 0`) where `q b q = q` and `((q b + b q) − tr) q = q`.  **What this does not give:** a b-ghost for `smBrstCharge` is still not constructed — the section says what the equation requires of one and that the choice-based homotopy meets the requirement, not that the SM's Gauss sector is trace-free.  `PhysicalPositivity (smBrstCharge m T f3) η` remains a no-ghost estimate, now with its exact form (xxvii).

(xxix) **The ghost parity exists and the no-ghost sign is a norm difference (2026-11-15, plan §77, `BookProof/Sm/ChapterSmBrstGhost.lean` §6, `ChapterSmQuartet` §12):** (xxvii) left the SM statement as an equivalence in `η` because no metric for `smBrstCharge` was built.  It is now built: `smGhostParity` is the diagonal `(−1)^{N_ghost}` on the ghost occupations and `+1` on matter, proved to be an involution (`smGhostParity_involutive`, `smGhostParity_comp`), an isometry (`smGhostParity_isometry`) and self-adjoint (`smGhostParity_selfAdjoint`), with the SM charge **odd** for it (`smGhostParity_mul_smBrstCharge`).  §12 then computes the sign: for an involution that is an isometry, `kform_self_eq_parityNorms` gives `⟨x, x⟩_U = ‖even x‖² − ‖odd x‖²`, and the symmetry of the ghost-parity form is *derived* (`smGhostParity_kform_symm`) rather than assumed.  At the SM charge, `smPhysicalPositivity_iff_parityNorms` identifies the no-ghost condition on `range smPhysProj` with `‖odd (Vy)‖ ≤ ‖even (Vy)‖` plus its equality case, and `smPhysicalPositivity_of_evenRange` gives the sufficient condition (a ghost-parity-even physical subspace) as a corollary.  **What is still open:** the norm inequality itself.  It is a statement about `range smPhysProj` — which modes survive the Gauss constraint — and nothing here identifies that range with the transverse even sector; the Krein hypothesis `hKrein` (the charge symmetric for the ghost-parity form) also remains an input, since only the grading is derived.  So the metric question is settled in *form*, not in sign.

(xxx) **The SM first-slot trace does not vanish (2026-11-15, plan §78, `BookProof/Sm/ChapterSmIndexGhostRemainder.lean` §10):** (xxviii) left the explicit antighost one computation short.  The computation is done and it is negative: the labels `9` and `8` are the weak generators `T¹`, `T⁰` (`smIdxEquiv 9 = inr (inl 1)`, `smIdxEquiv 8 = inr (inl 0)`), so exactly the three weak labels contribute and the trace is the `su(2)` trace, `structTrace (smStruct f₃) 9 8 = ∑_{y : Fin 3} su2Struct y 1 0 = −1` for **every** `f₃` (`smStruct_trace_weak`), hence nonzero (`smStruct_trace_ne_zero`).  No choice of `su(3)` structure constants can make the antighost sum a contracting homotopy, and by (xxviii)'s `trace_correction_iff` what is needed instead is a correction `T` with `T Ω = 0`.  **Scope:** one pair of labels, not the whole trace functional — this shows *this* antighost fails, not that every b-ghost does (a splitting map exists in finite dimension), and nothing is claimed about the trace over the `su(3)` block, which does depend on `f₃`.

(xxxi) **A skew lattice basis: aliases are the dual lattice (2026-11-15, plan §79, `BookProof/Ns/ChapterNsVolDomReconstruction.lean` §6):** (xxvi) read the alias class in a three-dimensional box as `q − q' ∈ N·Λ*`, which presupposes that the coordinates are the orthogonal ones.  §6 removes that presupposition: orthogonality was never used — only bilinearity and the duality relation — so the residue criterion is unchanged (`latBox_character_one_iff`), while the *labelling* becomes `2π` times the **dual lattice**.  `dual_pairing` shows a dual basis contracts (`Σ_y (Σ_x k_x f_{x,y}) e_{x',y} = k_{x'}`), `dualComb_pairing`/`phase_dualComb` show a dual-lattice vector `2π Σ_x k_x f_x` has trivial phase on every box point, and `alias_class_dual` gives the converse: a residue in dual coordinates is an alias exactly when it is such a vector.  Independence of the basis is needed for counting the box points (`latPoint_injective`), not for the alias class.  **What this does not do:** the labelling of the model's wave numbers by a commensurate lattice is still (xxvi)'s open hypothesis, and the box is one truncation.

(xxxii) **The trace functional is block diagonal (2026-11-15, plan §80, `BookProof/Sm/ChapterSmIndexGhostRemainder.lean` §11):** (xxx) showed that no `su(3)` choice repairs the weak pair, and left open which part of the trace does depend on `f₃`.  `smStruct` is a `sumStruct`, so its first-slot trace never mixes summands: at a cross-summand pair it vanishes for every `f₃` (`smStruct_trace_mixed`); on the gluon block it is `f₃`'s own first-slot trace `Σ_{y : Fin 8} f₃ y a b` (`smStruct_trace_su3`), the only `f₃`-dependent piece; on the weak block it is the `su(2)` trace `Σ_{y : Fin 3} su2Struct y a b` (`smStruct_trace_weak_label`), which is (xxx)'s case `a = 1`, `b = 0` and carries no `f₃`; and on the hypercharge direction it vanishes (`smStruct_trace_hyper`).  So the ghost–antighost bilinear of §6 splits into a gluon part and a `f₃`-free weak part.  **Scope:** this locates the `f₃`-dependence of a coefficient — it does **not** evaluate `Σ_y f₃ y a b`, since the file's `f₃` is an arbitrary antisymmetric Jacobi family rather than the trace-orthonormal colour generators, so whether the gluon part vanishes is still open and is not implied by the weak block's `−1`.  The antighost's failure is thus located block by block, not decided for the whole trace.



(xiv) The sector refinement cannot be read globally (2026-11-13, plan §59, `BookProof/Sm/ChapterSmIndexGhostSectors.lean`):** `physicalPositivity_of_homotopy_sectors` asks for non-negativity *and* definiteness of the charge form on the whole of each parity sector, and `global_sectors_force_zero` shows those four hypotheses make the form positive definite on the whole space, whence `Q = 0` for any nilpotent self-adjoint charge — so they cannot hold for any nonzero BRST charge, and `parity_globals_fail` witnesses it on the index model.  Read on the closed space they *do* hold for the ghost parity (`Par` = `−1` on ghosts and antighosts, `+1` on physical modes): `kform_even_nonneg` on even closed vectors, `kform_odd_closed` on odd ones, assembled by `kform_nonneg_closed` and stated as `sector_hypotheses_closed`.  The radical half still needs `eta_physProj`; the sector route supplies only non-negativity. **(xi) The NS model's own potential is settled in the other direction (2026-11-13, plan §56, `BookProof/Ns/ChapterNsGradDomCoercive.lean`):** the Lagrangian energy `lagEnergy = 1 + ½|v|² + V_κ` carries its coercive quadratic natively, so `∂_{v_j}E = v_j` gives `∑_j (∂_{v_j}E)² = ∑_j v_j² ≤ 2E` (`lagEnergy_vel_gradDom`) with **no constant term**, and the Lyapunov displacement block contributes `2 · ½∑ξ²` exactly (`disp_grad_sum`) — no term has to be added, which is precisely the difference from §55's `weylCoercive`. What remains is the volume penalty's own estimate, named `VolDom A B` on `V_κ`, and `lagGradDom_of_volDom` reduces the whole potential to it with `a = 2A + 3`, `b = 2B + 3`. **The input is false, not merely hard (2026-11-13, plan §58):** `not_gradDom_flatSextic` shows that non-negativity plus degree six cannot supply it, and the model's own penalty fails it as well — the *shears* are flat for `V_κ` (`det(I + tN) = 1` for every amplitude `t` when `N = e_x ⊗ e_y`, `N² = 0`, so `V_κ = 0` along them) while `V_κ` still varies transversally like `ε t`: with a tilt `εB`, `B = e_y ⊗ e_x`, one has `det F − 1 = −ε t + O(ε²)`, hence `V_κ ≈ (κ/2)ε²t²` and `|∇V_κ|²/V_κ² → 4/ε²`, unbounded as `ε → 0`. So **no finite `A, B` make `VolDom` hold for `volPot`**, `lagGradDom_of_volDom`'s hypothesis is unsatisfiable, and the NS Lyapunov energy is *not* gradient-dominated: the §49 chain does not reach it. `scripts/eval-vol-dom.py` evaluates the two-mode truncation exactly (dual-number gradients) and reproduces the `4/ε²` saturation at `t` up to `1e5`, `ε` down to `1e-4`. The two coercive blocks above are unaffected. Not claimed: any numerical `A, B` (there are none), and no ESA of the Lagrangian generator `N_L`, which stays the explicit hypothesis of `lagKoopman_esa_of_comparison_esa`.

|

---

# 0. Faris–Lavine Corollary 1.1: where it already lived

The criterion itself is **proved**, not assumed, in

* `BookProof/Toolbox/ChapterFarisLavineCore.lean` — `BookProof.FarisLavine`:
  `essentiallySelfAdjointOn_of_farisLavine` (Theorem 1 of Faris–Lavine 1974) and
  **`essentiallySelfAdjointOn_core_of_farisLavine`** (Corollary 1.1), with
  `essentiallySelfAdjointOn_restrict_of_graph_core`;
* split copies `ChapterFarisLavineCore/Part1.lean`, `Part2.lean`;
* users elsewhere: `ChapterNavierStokesFlow.lean`, `ChapterNavierStokesAffineFiberEsa*.lean`,
  `ChapterNavierStokesDiffFarisLavine*.lean`, `ChapterNavierStokesHermiteFarisLavine*.lean`,
  `ChapterNavierStokesFockFarisLavine.lean`, `ChapterNavierStokesIkebeKato.lean`,
  `ChapterNavierStokesMomentumEsa.lean`, `ChapterNavierStokesFockManyMode.lean`.

What was missing for the SM was never the criterion; it was the **hypotheses** for the SM
operators and the algebra the fermionic operators live on — both now supplied for the
fermionic sector and (Cadabra-certified) for the bosonic algebraic content.

---

# 1. Closed: finite CAR, Dirac/Yukawa, spinor structure

**Was:** *“The Dirac and Yukawa operators are not formalized (they need the CAR/Grassmann
algebra) — only the mixing algebra they rest on is.”*  
**Now:** formalized for a finite mode set.

* `BookProof/Sm/ChapterSmCarAlgebra.lean` — `FermiFock n = ℓ²(Finset (Fin n))`, Jordan–Wigner
  ladders, the four CAR relations, adjointness, contractivity, occupation number,
  `fermiBilin`, `fermiEnergy_occ`, **`fermi_mass_gap`**.
* `BookProof/Sm/ChapterSmDiracYukawa.lean` — `smDirac`, `smYukawa`, `smFermiHam`;
  `isMixing_mul`, **`yukawa_entry_bound`**; Fermionic FL **`sm_fermi_fl_i/ii/iii`**,
  **`sm_fermi_esa`**.
* `BookProof/Sm/ChapterSmDiracSpinor.lean` — `diracOneParticle` Hermitian, mass-shell
  `H² = (k² + m₁² + m₂²)`, energies `±√(k² + m₁² + m₂²)`, `diracFieldHam`,
  **`dirac_field_esa`**.

*Module-header note in `ChapterSmCarAlgebra` still says continuum CAR / spinor / ghost are
“not built here” — true **of that file**; the boundary is closed by the modules of §5.*

---

# 2. Closed for the fermionic sector and (since 2026-09-23g) for the bosonic sector (L2)

**Was:** *“The three Faris–Lavine hypotheses of §D6b-SM.3 remain symbolic.”*

**Now Lean theorems for the fermionic sector** with
`N = Σ_i ω_i a†_i a_i + c₀` (`ω_i ≥ 0`, `c₀ ≥ 1`):

| hypothesis | theorem | constant |
| :-- | :-- | :-- |
| (i) `±h ≤ c₁N` | `sm_fermi_fl_i` | `c₁ = Σ_{i,j} ‖h_{ij}‖` |
| (ii) `|⟨ψ,[h,N]ψ⟩| ≤ c₂⟨ψ,Nψ⟩` | `sm_fermi_fl_ii` | `c₂ = 2c₁Ω` |
| (iii) `|⟨ψ,[N,[N,h]]ψ⟩| ≤ c₃⟨ψ,N²ψ⟩` | `sm_fermi_fl_iii` | `c₃ = 4c₁Ω²` |

side conditions: `smFermiN_symmetricOn`, `sm_fermi_N_ge_one`, `sm_fermi_N_add_one_surjective`;
conclusion **`sm_fermi_esa`**; spinor instance `dirac_field_esa`.

**Bosonic half (L2), current state.**  `BookProof/Sm/ChapterSmFarisLavine.lean` is in the tree
and `sorry`-free.  It proves the two inequalities the Lean Faris–Lavine theorems actually
consume — the form commutator bound `sm_commForm_le` (`c = 1`) and the relative bound
`sm_norm_le_shift` (`K = 1`) — and instantiates Theorem 1 / Corollary 1.1 through the new
abstract last mile `CoreData.esa_core`.  Two honest qualifications:

* the comparison operator is **not** the `smComparison` of §D6b-SM.2 but
  `N = 2h + Σ_m q_m² + c₀` (see §2bis for why the quartic uncoupled `N₀` cannot work);
* the conclusion is **conditional**: `sm_h_esa_of_graph_core` assumes
  `IsGraphCore (smFlComparison P hc₀) (polyGaussCore 163)`, and `isGraphCore_of_esa` turns
  that into the plainer `sm_h_esa_of_comparison_esa`, which assumes only
  `EssentiallySelfAdjointOn (polyGaussCore 163) (smFlN P c₀)`.  Both are named hypotheses,
  never axioms.  The unconditional `sm_h_esa` was therefore
  not claimed by that module alone.

**Update 2026-09-23g — the hypothesis is discharged.**  `BookProof/Sm/ChapterSmComparisonEsa.lean`
proves `smFlN_esa : EssentiallySelfAdjointOn (polyGaussCore 163) (smFlN P c₀)` for every
`c₀ : ℝ` and hence the unconditional **`sm_h_esa P`**.  The Kato-type input is supplied by

* `BookProof/Toolbox/ChapterDegKatoEsa.lean` — `ccHamS_esa`: `−Δ_S + W` (kinetic part on any
  coordinate subset `S`, `W` smooth, `W ≥ 1`) is essentially self-adjoint on `C_c^∞(ℝᵈ)`
  (mollifier + cut-off energy argument; no elliptic regularity);
* `BookProof/Toolbox/ChapterHermiteGraphApprox.lean` with `BookProof/Toolbox/ChapterHermiteLadderOrder.lean`
  — `hamCoreS_esa`: for a real polynomial `W ≥ 1`, every `C_c^∞` vector is a graph-norm limit
  of Gauss–polynomial vectors, so essential self-adjointness transfers to `polyGaussCore`;
* `smFlN_eq_hamCoreS` — on the core `N = −Δ_S + W` with `S` the 40 momentum coordinates and
  `W = Σ_r Φ_r² + Σ_m q_m² + c₀ ≥ 1` for `c₀ ≥ 1`; other `c₀` by a bounded shift.

No named hypothesis and no axiom remains on this route; `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound`.

Not needed for the Friedrichs route (`sm_friedrichs_extension`,
`sm_dGamma_friedrichs_extension`).  The Cadabra module
`../unfer/docs/faris_lavine_n_sm.cdb` certifies *algebraic shape* (CHECK 1–28 + PART F) at
exit 0; a shape check is not the inequality, and the Lean FL theorems consume symmetry +
positivity + surjectivity of `N+1` + the form commutator, not the double commutator (iii).

---

# 2bis. Why `smComparison` cannot be the Faris–Lavine comparison operator

Write `h = ½T + V_h` and `N = T + V_N + c₀` with `T = Σ_m π_m²`.  The commutator is first
order,

```
i[h, N] = Σ_m (π_m G_m + G_m π_m),   G = ∇(½V_N − V_h),
```

so `± i[h,N] ≤ c N` forces the pointwise bound `|G|² ≤ c²(V_N + c₀)`: test the form on a
wave packet `e^{iξ·x}φ` concentrated at a point and optimize in `ξ` (the optimum is at
`ξ = G/c`, not at `ξ = G`).  For `smComparison`, `V_N = Σ_m q_m⁴ + …` is quartic and `G` is
cubic.  Along a single gluon direction `G^1_1 = R` the totally antisymmetric structure
constants kill the non-abelian magnetic energy and `φ = 0` kills the covariant Higgs
derivative, so `∇V_h = 0` there and the requirement reads `4R⁶ ≤ c²R⁴` — false for large
`R`.  The obstruction is caused by the quartic confinement of `N` itself and is already
present for the free Hamiltonian; it is not an artefact of the interaction.

The cure — the one Faris and Lavine use in their own application — is to let the comparison
operator contain the Hamiltonian, so that `∇V_h` cancels: with `V_N = 2V_h + Σ_m q_m²` one
gets `G = ½∇(Σ_m q_m²)`, which is linear, and both inequalities hold with absolute
constants.  That is `smFlN`.  The price is that graph-core-ness of `N` is no longer free.

That price has now been paid (2026-09-23g): Faris–Lavine indeed cannot produce
essential self-adjointness of `N` — any admissible `N` contains `2V_h` and is a coupled
quartic Schrödinger operator in 163 variables — so it is supplied by an independent
Kato-type theorem, `DegKatoEsa.ccHamS_esa`, transferred to the Gauss–polynomial core by
`HermiteGraphApprox.hamCoreS_esa`.  The result is `SmComparisonEsa.smFlN_esa` and the
unconditional `SmComparisonEsa.sm_h_esa`.

---

# 3. Closed: derivative-coordinate summands of `N₀`

**Was:** *“The derivative-coordinate summands of `N₀` lie outside the ESA chain.”*

**Now closed** in `BookProof/Sm/ChapterSmComparisonFull.lean`:
`smoothPotential_essentiallySelfAdjoint` / **`deriv_coordinate_esa`** ⇒ each derivative
coordinate is an `EsaOp`; **`sm_N_full_esa`** (all 160 summands),
`sm_N_full_stone_flow`, **`smFullChain_length = 1+36+3+120 = 160`**.
Framework: `ChapterTensorSumChain.lean`.

---

# 4. Still open in part: spectrum, gap, dynamics, measured parameters (L3, L4)

**Addressed where the content is a theorem:**

* Fermionic spectrum/gap: `fermiEnergy_occ`, **`fermi_mass_gap`**;
  one-particle relativistic energies: `diracOneParticle_eigenvalue_sq`.
* EWSB **statics**: `ChapterSmHiggsVacuum.lean` — `higgsV_eq_min_iff`,
  `higgs_goldstone`, `higgs_radial`, `gaugeMassForm_eq_zero_iff`.

**Still open (L3, L4):** continuum spectrum/mass gap of bosonic `dΓ(h)`; QCD confinement;
EWSB as dynamics; any measured CKM/PMNS parameter beyond unitarity + entry bound.

---

# 5. The closure wave: the three §1 boundaries that are now theorems

The old §1 boundary line was: *“Still open: the continuum CAR algebra over an
infinite-dimensional one-particle space, the gauge connection inside `D`, the ghost/BRST
sector, and Majorana masses / the see-saw.”*  
The **first three are closed**; only **Majorana / see-saw (L1)** remains from that sentence.

## 5.1 Closed: continuum CAR — `BookProof/Sm/ChapterSmCarContinuum.lean`

Mode set `ℕ`, one-particle space `ℓ²(ℕ)` (any separable one-particle space via a Hilbert
basis), Fock space `CFock = ℓ²(Finset ℕ)`.

* `cAnn`/`cCre`, four CAR relations, adjointness;
* smeared `cCreS f`/`cAnnS f` for arbitrary `f ∈ ℓ²(ℕ)`;
  **`car_smeared`**: `{a(f), a†(g)} = ⟪f, g⟫`; `norm_cCreS_le`: `‖a†(f)‖ ≤ ‖f‖`;
* `oneParticleIsometry`, `norm_cCreS_eq`;
* **`car_hilbert`** over an arbitrary separable one-particle Hilbert space.

*Still open here (L8):* Fock representation on the vacuum only; no inequivalent
representations, no C\*-completion claim, no Hamiltonian on this space.

## 5.2 Closed: gauge connection inside `D` — `BookProof/Sm/ChapterSmGaugeConnection.lean`

Minimal coupling in the constant collective-coordinate background:
`D_j = i(k_j + A_j)`, `A_j = g Σ_a A^a_j T_a`.

* `conn_conjTranspose`, `covD_conjTranspose`, `covD_zero_coupling`;
* **`covD_commutator`** — non-abelian field strength (operator form of
  `W^j_{μν} = −(i/g) tr([D_μ,D_ν]τ^j)` / the `g_s f^{abc} G^b_j G^c_k` term);
* `covD_conj`, `conn_gauge_transform` — gauge covariance;
* `diracGaugeMat`, `diracGaugeField`, **`dirac_gauge_field_esa`** — second quantization
  and ESA through the Fermionic FL hypotheses.

*Still open here (L9):* constant background (`ik_j`, not ∂), so this module’s
`[D_j, D_l]` sees only the non-abelian part of `F` (`∂A = 0`); the full
`F = ∂A − ∂A + [A,A]` lives in `smMagG`/`smMagW`/`smMagB`; no gauge-field
dynamics, no continuum limit of `D`. **Route correction (2026-11-09):** the SM realization retains its independent jet coordinates. The current completion plan P0–P4 supplies the missing operator-valued connection and spatial Dirac assembly; no NS/QG jet elimination is used.

## 5.3 Closed: ghost / BRST sector — `ChapterSmBrstGhost.lean` + `ChapterSmGaugeRepresentation.lean`

* `smStruct f₃` with **`smStruct_antisymm`**, **`smStruct_jacobi`**;
* twelve ghosts on the CAR algebra, `smGhostCAR`, `ghostNumber`;
* **`fermiBilin_lie`** ⇒ Gauss generators close; **`brstCharge_nilpotent`**,
  **`smBrstCharge_nilpotent`**;
* `ChapterSmGaugeRepresentation`: `su2gen_closes`, `smGen_closes`,
  **`sm_brst_nilpotent_rep`** on the 18-mode Fock space (6 matter + 12 ghosts), with `su(3)`
  antisymmetry/Jacobi **derived** from the two defining relations
  (`BookProof.YangMillsSU3`).

*Still open here (L5, L7, L10):* cohomology size; no Faddeev–Popov determinant; finite
mode set.

## 5.3bis Closed: BRST **as `book.tex` defines it** — `ChapterBookBrstYangMills`,
`ChapterBookBrstGaugeFixing`, `ChapterBookBrstInstances`

Book density
`Ω = π^μ_a ∂_μψ†_a − π^μ_a f_{abc} A_{μb} ψ†_c − (i/2) f_{abc} ψ†_aψ†_bψ_c`
with `[A,π] = i δ`, `{ψ,ψ†} = δ`:

* **`bookCCR`**, **`bookGhostCar`**, **`bookOmega`**, **`gaussGen_bracket`** (Gauss law
  derived), **`bookOmega_nilpotent`**, `bookOmega_eq_brstCharge`;
* gauge-fixing fermion `Ψ = i ψ_a A_{0a}`: **`bookGfTerm_eq`**, **`bookGfTerm_brst_closed`**;
* **Accounting identity (h, N unchanged):** **`gfFermion_eq_zero`**,
  **`bookGfFermion_eq_zero_of_Afield0`**, **`bookGfTerm_eq_zero_of_Afield0`**, instances
  **`su2_bookGfTerm_eq_zero_of_Afield0`**, **`sm_bookGfTerm_eq_zero_of_Afield0`**
  (Cadabra CHECK 29, 30a–c, exit 0); QG form **not** asserted (L11);
* cohomology `brstCohomology` well defined; observables via `brstCharge_comm_of_comm`,
  `su2_casimir_bookOmega_comm`;
* `innerDeriv_leibniz`, `su2BookAlgebra`, `smBookAlgebra`,
  **`sm_bookOmega_nilpotent`**, `su2_gaussGenPoly_ne_zero`.

*Still open here (L5–L7):* continuum local Gauss law; no FP determinant; cohomology size.

## 5.4 From the original §1 sentence, only this remains open

**Majorana masses and the see-saw (L1)** — plus everything in **§L** (L3–L11; L2 was closed on 2026-09-23g and is kept in the table
with its closing theorems).

## 5.5 Accounting identity (2026-09-23d): no extra gauge-fixing/ghost summand in `h` or `N`

**Answered.**  On `A₀ = 0` the whole BRST-exact term `{Ω, Ψ}` vanishes; `h` and `N` are
structurally complete without an extra summand.

* Lean: `gfFermion_eq_zero`, `bookGfFermion_eq_zero_of_Afield0`,
  **`bookGfTerm_eq_zero_of_Afield0`** (`ChapterBookBrstGaugeFixing.lean` §2b);
  **`su2_bookGfTerm_eq_zero_of_Afield0`**, **`sm_bookGfTerm_eq_zero_of_Afield0`**
  (`ChapterBookBrstInstances.lean` §5); audit `Work/BookBrstAudit.lean` §4b.
* Cadabra: PART F CHECK 29, 30a–c of `../unfer/docs/faris_lavine_n_sm.cdb`, exit 0,
  trailing `ALL SM ACCOUNTING IDENTITY CHECKS DONE (QYM spatial-only; QG non-ADM)`
  (`VERIFY_SM_FARIS_LAVINE.md`).
* **QYM:** Weyl gauge may use only spatial components
  (`ChapterQymTimeIndependentFlow.lean`).
* **QG non-ADM (L11):** `book.tex` ~8226–8244 — `v^μ = δ^μ_0`, ghosts constant in the
  timepiece, charge with 4D functional form; frame fermion `{G, i b_j A_0^j}` is **not**
  covered by the `A₀ = 0` vanishing
  (`ChapterQuantumGravityBrstCharge.lean`, `ChapterQuantumGravity3DGauge.lean`,
  `Book/Starobinsky.lean`).

*Still open here:* does **not** close L1–L4, L5–L10.

---

## Module map (closed boundaries → files)

| Boundary | Modules |
| :-- | :-- |
| Finite CAR / Dirac / Yukawa / spinor | `ChapterSmCarAlgebra`, `ChapterSmDiracYukawa`, `ChapterSmDiracSpinor` |
| Continuum CAR | `ChapterSmCarContinuum` |
| Gauge connection in `D` | `ChapterSmGaugeConnection` |
| Ghost / BRST (abstract + rep) | `ChapterSmBrstGhost`, `ChapterSmGaugeRepresentation` |
| Book BRST + accounting identity | `ChapterBookBrstYangMills`, `ChapterBookBrstGaugeFixing`, `ChapterBookBrstInstances` |
| `N` all summands ESA | `ChapterSmComparison` (`sm_N_positive`, `sm_N_dyn_esa`), `ChapterSmComparisonFull` (`sm_N_full_esa`) |
| Fermionic FL | `ChapterSmDiracYukawa` (`sm_fermi_fl_*`, `sm_fermi_esa`) |
| Operator-valued Yukawa coupling | `ChapterTensorKatoRellich`, `ChapterSmYukawaCoupling` (`smYukawa_h_esa`, `smYukawa_dGamma_esa`) |
| Friedrichs (bosonic, independent) | `ChapterSmHamiltonian`, `ChapterSmOuterFock` |
| Cadabra certificate (h, N, FL algebra, PART F) | `../unfer/docs/faris_lavine_n_sm.cdb`, `VERIFY_SM_FARIS_LAVINE.md` |
| Bosonic FL / L2 **closed (2026-09-23g)** | **`ChapterSmFarisLavine`** (`sm_commForm_le`, `sm_norm_le_shift`, `sm_h_esa_of_comparison_esa`) + **`ChapterSmComparisonEsa`** (`smFlN_eq_hamCoreS`, `smFlN_esa`, `sm_h_esa`), on the instrument chapters `ChapterDegSchrodingerCore`, `ChapterMollifierL2`, `ChapterConvolutionCalc`, `ChapterDegEnergyEstimate`, `ChapterDegKatoEsa`, `ChapterHermiteLadderOrder`, `ChapterHermiteGraphApprox`; audits `Work/SmFarisLavineAudit.lean`, `Work/SmComparisonEsaAudit.lean` |
| Bosonic enclosure ESA **(2026-09-24b)** | **`ChapterSmFockEsa`** (`smSectorHam_esa`, `smFockHam_esa`, `sm_dGamma_esa`) on **`ChapterYangMillsNonAbelianEsa`** (`weylPoly_esa`); audit `Work/EnclosureEsaAudit.lean` |
| Full (bosonic ⊗ fermionic) enclosure ESA **(2026-09-24c)** | **`ChapterSmFullEnclosure`** (`smFullHam`, `smFull_h_esa`, `smFull_dGamma_esa`) on `ChapterTensorSumEsa` (`essentiallySelfAdjointOn_cpairDom_esa`); audit `Work/FullEnclosureAudit.lean` |

## Correction (2026-11-15b): a b-ghost of the ghost parity is **odd**, not even

The cell for L12 (vi) above says "a parity-even b-ghost gives a parity-even `V`
(`physProjOf_commute_parity`, `physProjOf_mem_even`) ... `physicalPositivity_of_homotopy_sectors` is
the ghost-parity-even statement".  Those lemmas are correct, but they are about a grading that
*commutes* with the charge; the ghost parity **anticommutes** with it (`smGhostParity_mul_smBrstCharge`),
and in that case no nonzero even b-ghost exists:

* `BrstQuartet.even_homotopy_eq_zero` — `U² = 1`, `U Q = −Q U`, `Q P Q = Q`, `P Q P = P` and
  `U P = P U` force `P = 0`; then `even_homotopy_imp_charge_eq_zero` forces `Q = 0`;
* `BrstQuartet.exists_odd_contractingHomotopy` (bundled as `OddHomotopy`) — a `U`-invariant
  (averaged) projection constructs a homotopy with `U P = −P U` instead, so the sign is a theorem
  about odd charges rather than a convention.

`ChapterSmQuartet` §13, plan §83 and plan §84 carry the corrected statement.  The consequence for
this file: the phrase "ghost-parity-even" in (vi) should read "odd", and the parity remark in
`ChapterSmQuartet` §5/§9's docstrings has been rewritten accordingly.  Nothing else in (vi) changes:
`quartetOfHomotopy` and `physicalPositivity_of_homotopy` are unaffected, and `PhysicalPositivity`
for `smBrstCharge` remains a named input.

## Correction (2026-11-15c): the instantiation wall is passed, and the b-ghost's parity is proved

The correction above (and plan §84) recorded a toolchain boundary: §5.1's odd homotopy could not be
*applied* to `smBrstCharge`, so `smQuartet` was chosen from a bare contracting homotopy and the
parity of its b-ghost was not claimed.  Both halves of that have changed.

* **The wall was unification, not mathematics.**  All inputs already existed as lemmas about the
  model's constants; what failed was elaboration, because the same constants occur in the statement
  and the unifier reduced their bodies while unifying against the concrete `FermiFock (m + 12)`
  instance (`set_option diagnostics true` showed 81 372 `DFunLike.coe` and 69 133 `Nat.rec`
  unfoldings).  Marking `smBrstCharge` and `smGhostParity` `irreducible` *locally* stops the
  reduction: the statement now elaborates under 400 000 heartbeats where it previously failed at
  800 000.
* **`smOddHomotopy`** is the bundle at the model's charge — `OddHomotopy (smGhostParity m)
  (smBrstCharge m T f3)` — and it needs neither nilpotence nor the gauge algebra.
* **`smQuartet` is now built from it** (`quartetOfOddHomotopy`), so the record keeps its homotopy.
* **`smBghost_odd`** proves `smGhostParity m (smBghost … x) = −(smBghost … (smGhostParity m x))`:
  the correction `P ↦ P − Ω P²` subtracts two odd maps (`bGhostOf_odd`, via `odd_comp_odd`), so the
  quartet identity does not disturb the parity.

Boundary that remains: this is a parity statement, not a no-ghost statement.  Positivity of the charge
form on `range smPhysProj` is still the named input, and no metric for `smBrstCharge` is derived.  The
last sentence of the paragraph above — that `range smPhysProj = physical subspace` is not derived — is
withdrawn by the correction below.  See plan §87 and §88.

## Correction (2026-11-15d): `range smPhysProj` is identified, and the grid argument works in a skew basis

The bundle of the previous correction was described as buying parity only.  It buys one more thing,
because it *exposes* the homotopy: `smQuartet`'s projector is §5's `physProjOf` at the bundle's `P`
(`smPhysProj_eq_physProjOf`, and `smBghost_eq_bGhostOf` for the b-ghost), so §5's general
characterisation now applies at the model.

* **`smPhysProj_range`**: `range smPhysProj = ker Ω ⊓ ker P`.  The physical subspace of the
  Standard-Model charge is exactly the closed states the model's homotopy kills — the harmonic
  representatives — not merely contained in the closed space.  **The withdrawn claim** is the previous
  section's "neither `range smPhysProj = physical subspace` … is derived".
* **`smPhysProj_mem_range_iff`**: `x` is physical iff `Ω x = 0` and `P x = 0`.
* **`smClosed_decompose`** and **`smPhysProj_comp_smBrstCharge`**: a closed state is exact plus
  physical, and the gauge orbit is annihilated.
* **`smPhysicalPositivity_imp_evenRange`**: since the bundle's `P` is odd, §83's forward implication
  holds at `smBrstCharge` with no remaining parameter — positivity for the ghost-parity form forces the
  physical range into the ghost-parity-even sector.

Boundary: the identification is with `ker Ω ⊓ ker P`, *not* with the transverse subspace
`ker Ω ⊓ (range Ω)ᗮ`; the two homotopies are different complements of the exact states, so the two
ranges differ, and only the canonical `smPhysProjFormula` is proved to have the transverse range
(`smPhysProjFormula_range`).  Positivity on the chosen range remains the input.

Separately, the NS reconstruction chapter's §86 boundary — that the `N`-torus grid discharge used the
coordinate axis basis and so did not exercise §5's skew-basis generality — is removed.  The argument
only used that the dual coordinates of a difference of two wave numbers are the integer differences
`j_x − j'_x`: with the wave numbers written in the basis `f` dual to the box's directions `e`
(`skewWave`), the pairing is again `2π(j_x − j'_x)/N` (`skewWave_pairing`) and the divisibility
argument goes through unchanged (`hdvd_skew`), giving the penalty theorems at a skew box
(`volPot_of_single_mode_of_skew_torus`).  `skewWave_axis` shows the axis grid is the member of this
family with `f = axis`.  The labelling hypothesis is still an input: the dual basis gives the pairing
formula, not the claim that the model's spectrum lies on the grid.  See plan §89.

The range is also *sized*: `range_physProjOf_disjoint` (`range Q ⊓ range V = ⊥`) and
`closed_eq_sup_range_physProjOf` (`closed Q = range Q ⊔ range V`) make `range V` a complement of the
exact states inside the closed space, so `finrank_range_physProjOf` gives
`dim range V + dim range Q = dim ker Q` and `smPhysProj_finrank` states it at the model.  Since the
canonical projector has the same dimension (`finrank_smPhysProjFormula_range`), the chosen/canonical
distinction is quantitative: `smPhysProj_finrank_eq_formula` says the two ranges are different
subspaces of *equal* size, which is the exact sense in which the chosen one is characterised rather
than canonical.  The statements that put `smBrstCharge` inside `Module.finrank` hit the same
elaboration wall as the instantiation, and are handled by the same `attribute [local irreducible]` in
`ChapterSmBghostFormula` — the workaround is a property of the statement shape, not of the
odd-homotopy construction.  See plan §91.

Finally, the shear family's constant residual is now a determinant: `(1 + shearGrad t ε).det = 1 − εt`
(`det_one_add_shearGrad`), which turns the `hconst` of the penalty theorems into
`hconst_of_dispGrad_shear` (`Λ = −εt`) and gives `(κ/2)(εt)²` on the grid
(`volPot_of_shearGrad_of_torus`).  What stays an input is that the model's `dispGrad` equals the shear
matrix — a statement about a configuration and a truncation, not about the grid.  See plan §90.

## Correction (2026-11-15e): the no-ghost input has an exact closed form, and the range version is strictly weaker

**What was wrong.** §83's caveat about the converse of the range implication — repeated in
`ChapterSmQuartet` §13 and in `smPhysicalPositivity_imp_evenRange`'s docstring — said that the converse
"would need the radical half of positivity as well", and that an odd closed vector outside the range
"still violates `PhysicalPositivity` through its second conjunct".  Both halves of that sentence are
false.  An odd closed vector violates **non-negativity** — its charge form is `−‖x‖²` — and the radical
half is *derived*, not assumed, once the closed space is even.  The caveat's conclusion (the range
cannot be identified with the even sector) stands; its stated reason did not.

**The exact form.** `ChapterSmQuartet` §17 proves, for an involution `U` that is odd for the charge:

* `nonneg_iff_noOddClosed`: non-negativity of the charge form on `ker Q` ⟺ there is **no** nonzero
  odd closed state.  The point is that nilpotency alone keeps `ker Q` stable under a charge-odd map
  (`closed_mem_of_closed_of_odd`), so the odd part of a closed state is closed;
* `physicalPositivity_iff_closed_le_even`: `PhysicalPositivity Q U ↔ ker Q ≤ evenSpace U`.  Given
  evenness, every closed state is even, the form there is the ambient norm squared, and its radical is
  `{0}` — so the *whole* no-ghost input is one statement, and only the first conjunct of the definition
  is ever used.  Nilpotency of `Q` enters nowhere;
* at the model, `smPhysicalPositivity_iff_closed_even`: every state killed by `Ω` is fixed by the
  ghost parity.  That is the one line a numerical smoke test has to check.

**The range version is strictly weaker, witnessed.** §10's three-dimensional block under the diagonal
metric `exPar = diag(1, −1, 1)` satisfies every hypothesis of §83's implication and of §12's
sufficient condition at the model — `exPar` is a unitary involution (`exPar_comp`, `exPar_isometry`),
charge and b-ghost are odd for it (`exPar_Q_odd`, `exPar_B_odd`), and the physical range `span e₂` is
even (`exVh_range_even`) — and positivity still fails (`exEvenRange_not_positivity`), because the
*exact* state `e₁` is closed and odd (`exE3_one_closed`, `exPar_e1`) and carries the value `−1`.  So
`smPhysicalPositivity_of_evenRange` cannot be reversed, and the obstruction lives on the closed space,
never on the range.  See plan §92.

## Correction (2026-11-15f): the input costs a condition on one vector, and the quartet does supply a metric

**The price of the closed-space form.**  §92's equivalence says positivity holds iff the closed space
is ghost-parity even.  §18 (`ChapterSmQuartet`) draws the consequence: for an even `x`, `Ω x` is
closed and odd (`image_even_mem_odd_closed`), so positivity *forces* `Ω x = 0` for every even `x`
(`physicalPositivity_imp_charge_kills_even`, at the model `smPhysicalPositivity_imp_even_killed`), and
one even state with `Ω x ≠ 0` refutes the input (`not_physicalPositivity_of_even_image`).  A charge
with a Gauss term `Σ_a c_a† G_a` will not satisfy this for general data, so the ghost-parity metric is
*not* a no-ghost metric in general.  Nothing in the corpus decides the case of `smBrstCharge` itself —
it is now a question about a single vector, not about a subspace.

**The quartet's own metric.**  §19 constructs `η = P_D`, the orthogonal projection onto the physical
range, and proves `PhysicalPositivity Q η` from §91's split `ker Q = range Q ⊔ D` plus orthogonality
(`physicalPositivity_starProjection`); at the model, `smPhysMetric` and
`smPhysicalPositivity_physMetric` do it for the canonical range `ker Ω ⊓ (range Ω)ᗮ`, and
`smPhysMetric_kform_eq_norm_sq_of_mem` shows the form is the ambient norm squared on that range.  The
honest reading: the no-ghost *definition* is satisfiable at the SM charge for an explicit operator, and
the operator is **semidefinite** — its radical is the gauge orbit — so it is not a Krein metric.  What
stays open is the identification of the physical range with the transverse even sector, and the
construction needs the canonical choice's orthogonality, which is a property of
`smPhysProjFormula` and not of the quartet alone.

**Numerical smoke test.**  `scripts/sm-physical-positivity-smoke.py` rebuilds the truncation's
Jordan–Wigner algebra from the chapter's conventions on the su(2) block (3 matter + 3 ghost modes, 64
states) and checks the three statements.  Measured 2026-11-15: `‖Ω²‖ = ‖UΩ+ΩU‖ = ‖U²−1‖ = 0`;
`dim ker Ω = 36`, `dim range Ω = 28`, `dim(odd ∩ ker Ω) = 24` with minimum eigenvalue `−1` of the
parity form on `ker Ω` and an explicit odd closed witness; `max ‖Ω x‖` over even states `= 1.2247 ≠ 0`
(§18's condition fails); the projector metric has form `B†B` exactly and radical of dimension
28 = `dim range Ω`, so `PhysicalPositivity` holds; and 40/40 random dimension-six instances agree with
§92's equivalence, 19 of them in the positivity-holding regime.  **Scope:** the truncation is the
su(2) block, so these numbers illustrate the theorems and do not decide the Standard Model's closed
space.  No metric in the Krein sense is constructed anywhere.  See plan §93.

## Correction 2026-11-15g — the ghost-free sector decides the parity metric

§93 closed with "whether `smBrstCharge` itself annihilates its even sector is not decided here".  Half of
that is now settled, and the direction matters for how the earlier claims should be read.

**What is now decided.**  On the states with no ghost occupied the charge is computable by hand: the cubic
term vanishes, and one ghost annihilation of `Ω (occ S)` returns one Gauss generator, so `Ω` kills a
ghost-free state iff every `G_a` does (`ChapterSmQuartet` §20, `matterGen_eq_zero_of_kills`).  Positivity
of the ghost-parity form therefore **requires** all twelve Gauss generators to annihilate every ghost-free
state (`smPhysicalPositivity_imp_matterGen_kills_ghostFree`), and one nonzero matrix entry of one `T a`
refutes it (`not_physicalPositivity_of_ghostFree_gauss`).  The numerical companion
`scripts/sm-ghost-free-witness.py` evaluates the six-mode coloured weak doublet: the even state with
matter mode 0 occupied and the ghost vacuum has `‖Ω ψ‖ = 1.7559 ≠ 0`, with cubic part `0` and
`‖Ω ψ − Σ_a c^a G_a ψ‖ = 0`, and in the full twelve-ghost sector (4096 states at `m = 0`, 8192 at `m = 1`)
the even sector is not contained in `ker Ω` (1028 of 2048 even states in the kernel at `m = 0`, 2052 of
4096 at `m = 1`).  So **the ghost parity is not a no-ghost metric for the Standard Model's charge**, and
the obstruction is a Gauss term rather than a truncation artefact.

**What is still open.**  The condition is necessary, not sufficient — §18's converse is still missing, and
§20 does not classify even states that the cubic term maps to zero or away from zero.  The blockwise rank
computation reaches the full ghost sector only with trivial or hypercharge-only matter; the eighteen-mode
doublet (`2^18` states) is out of reach, so for it only the one-state witness is measured.  In Lean the
refutation takes `G_a (occ S) ≠ 0` as a hypothesis; that the model's hyperplane generator satisfies it is
checked numerically.

**On the earlier wording.**  Nothing in §92/§93 was wrong, but "the charge must kill the even sector" is
not a condition one can hope to meet by choosing a clever representation: at any charge with a Gauss term
it fails on the ghost-free states, and the honest statement of the no-ghost requirement is the metric
statement of §93 (the projector onto the canonical physical range), whose radical is the gauge orbit.  §21
of `ChapterSmQuartet` now makes that radical statement exact —
`kform_starProjection_radical` (the form vanishes on the closed space iff the state is exact),
`kform_starProjection_descends` (invariance under exact shifts in both slots),
`kform_starProjection_definite` (positive definite on the canonical range, where it is the ambient norm),
together with `exists_gauge_add_mem` and `representative_unique` for the identification
`ker Ω / range Ω ≃ D`.  The identification is a decomposition with uniqueness, not an `Equiv` or an
`InnerProductSpace` instance, and it depends on the canonical choice of complement.  See plan §94.

## Correction 2026-11-15h — the doublet's own generator, and what the numbers do not say

**What changed.**  §94's Lean refutation took `G_a (occ S) ≠ 0` as a hypothesis and verified it only
numerically.  It is now a theorem at the model: `ChapterSmGaugeRepresentation` §5 evaluates the embedded
second quantization on the matter modes (`fermiBilin_embedMatter`, `…_diagonal`, `…_scalar_occ`), identifies
the hypercharge generator as `y` times the identity (`smGen_hyper`), and proves
`matterGen_smGen_hyper_occ_ne_zero`: `G₁₁ (occ {0}) = −i y · occ {0} ≠ 0`.  Hence
`smGhostParity_not_noGhost_doublet` — the ghost parity is not a no-ghost metric for
`smBrstCharge 6 (smGen S3 y) f3`, with only `TraceOrthonormal S3`, `ClosesWithStructureConstants S3 f3`
and `y ≠ 0` as inputs.  The projection metric of §93 is unaffected and still satisfies
`PhysicalPositivity` at the same charge; the two statements are about different `η`.

**What the per-degree numbers are.**  The tables in plan §95 are computed by sparse elimination and are
not Lean theorems.  Two consistency checks passed (the `m = 1` cubic-term dimensions are exactly twice the
`m = 0` ones, as they must be when the operator ignores the matter mode; and `ker + range = dim` degree by
degree), and two errors were caught by exactly these checks — structure constants read off the six- and
three-dimensional representations instead of the algebra, and a `λ₈` without its `1/√3`.  The observed
symmetry of the ranks under `g ↦ 11 − g` is recorded as an observation only.

**What is still open.**  The cubic term's kernel is classified dimensionally, not by an exhibited basis; the
blockwise ranks remain out of reach above one matter mode (the eighteen-mode doublet has `2^18` states); and
for the doublet only the hypercharge direction is evaluated in Lean, the other eleven generators entering
§94's general criterion as the hypothesis `G_a (occ S) ≠ 0`.

## Correction 2026-11-16a — the cubic term grades, three of twelve directions, one exact basis

**What changed.**  Three of §95's four boundaries are gone.

*The grading is in Lean.*  `ChapterSmBrstGhost` §2 now proves `ghostNumber_comm_smGhostCharge` —
`[N, Ω₃] = Ω₃` — and `ghostNumber_smGhostCharge_eigen`, so `Ω₃` shifts ghost number by one on any
eigenstate of `N`.  The monomial lemma `ghostNumber_mul_cubic_monomial` is the intermediate step; it uses
only the two one-factor relations and no anticommutation.

*The generator-to-state entry is a lemma, not a hypothesis.*  `ChapterSmGaugeRepresentation` §6 proves
`matterGen_occ_entry`: on the one-mode matter state `occ {j₀}`, the Gauss generator evaluated at `occ {i₀}`
is `−i · T_a i₀ j₀`.  Hence `matterGen_occ_ne_zero`, and at the model's own representation
`matterGen_smGen_weak_occ_ne_zero` (`smGen S3 y 8 1 0 = 1/2`) and `matterGen_smGen_gluon_occ_ne_zero`
(`smGen λ y 0 2 0 = 1`).  With §95's hypercharge theorem, **three** of the twelve directions are now
computed in Lean (`a = 11, 8, 0`); the other nine need the same lemma with a different entry.

*A basis, not only a dimension.*  `scripts/sm-cubic-kernel-basis.py` computes `ker Ω₃` at ghost number two
and `m = 0` exactly — rational arithmetic in `ℚ(√3)`, structure constants derived from the generators — and
prints eleven vectors, checking `B v = 0` entry by entry and their independence.  The basis is four
rational vectors in the gluon-pair states, four carrying the `λ₈` ghost with coefficient `±√3/3`, and the
three pure weak pairs `|8+9>`, `|8+10>`, `|9+10>`; the rank is 55, so 11 = 66 − 55 as in §95's table.

**What is still not a theorem.**  The basis and the rank are *computed*; no Lean statement asserts
`dim ker Ω₃ = 11` on any degree, and the script is a re-runnable certificate.  It covers `g = 2`, `m = 0`
only.  And the §94 refutation still takes "some generator fails to kill a ghost-free state" as an input:
nine of the twelve directions have a nonzero entry available but no Lean instantiation, so the honest
claim is "three directions at the model, all twelve via one general lemma", not "twelve directions at the
model".

## Correction 2026-11-16b — all twelve directions, and the matter-mode doubling seen structurally

**What changed.**  The two liabilities left by 2026-11-16a are gone.

*All twelve generators.*  `ChapterSmGaugeRepresentation` §6 now has `smGen_entry_gluon` and
`smGen_entry_weak` — on the mode `(c, s)` a gluon direction `T_a ⊗ 1` has entry `T_a c c' · δ_{s s'}` and a
weak direction `1 ⊗ τ_k/2` has entry `δ_{c c'} · (τ_k/2) s s'` — and the remaining eleven directions are
instantiated: `matterGen_smGen_gluon{1..7}_occ_ne_zero` and `matterGen_smGen_weak{9,10}_occ_ne_zero`.
Together with §5's hypercharge theorem, every one of the twelve Gauss generators has a computed
nonvanishing at the model's representation: eight on the ghost-free state `occ {0}` and `λ⁴, …, λ⁷` on the
one-mode state of colour two (`λ⁶, λ⁷` annihilate the colour-zero state, because their column there is
zero).  §94's refutation no longer takes `G_a (occ S) ≠ 0` as an input in any direction.

*The `m = 1` doubling is structural.*  `scripts/sm-cubic-kernel-basis.py` now switches the matter modes on
and compares the `m = 1` blocks with the `m = 0` operator entry by entry: the matter-free block agrees
exactly, the matter-occupied block is its **negative** — the matter mode is a fermion sitting below every
ghost mode, so each of the three Jordan–Wigner signs of a cubic monomial flips once — and the two lifted
copies of the eleven vectors are verified to be a basis of the `m = 1` kernel.  Dimensions: `m = 0` gives
66 / 55 / 11 (dim / rank / kernel) and `m = 1` gives 132 / 110 / 22.

**What is still not a theorem.**  The basis, the ranks and the doubling remain *computed*: no Lean
statement asserts `dim ker Ω₃ = 11`, and the check covers `g = 2`, `m ≤ 1` (the eighteen-mode doublet is
still out of reach of sparse elimination in pure Python).  The twelve direction theorems are one matrix
entry each at the model's `smGen`; they do not classify which ghost-free states a direction kills.

## Correction 2026-11-16c — the doubling past `m = 1`, and the pure-weak pairs in Lean

**What changed.**  Two of the liabilities of 2026-11-16b are gone.

*The doubling is checked past `m = 1`.*  `scripts/sm-cubic-kernel-basis.py` no longer stops at `m = 1`.
For `m = 0, 1` it recomputes the dimension from scratch by sparse elimination; for `m = 2, …, 6` it
checks the block identity entry by entry (every matter block of `B` equals the `m = 0` operator, up to
the sign `(−1)^{#occupied matter modes}`), which forces `dim ker B(m) = 2^m · 11`.  Measured
2026-11-16: `m = 0 → 66/55/11`, `1 → 132/110/22`, `2 → 264/220/44`, `3 → 528/440/88`,
`4 → 1056/880/176`, `5 → 2112/1760/352`, `6 → 4224/3520/704`.  The eleven `m = 0` vectors are also
lifted into every matter block and verified killed for `m = 1, 2, 3`.

*The three pure-weak pairs are a theorem.*  `ChapterSmBrstGhost` §2b proves
`smGhostCharge_occ_weakPair`: `Ω₃` kills `occ {ghostMode m (wGhost k), ghostMode m (wGhost l)}` for every
`m`, every `f3` and every pair of distinct weak labels.  This is exactly the part of the `g = 2` kernel
that cannot depend on the gluon structure constants, so it needed no input from the script.  Supporting
lemmas: block-diagonality of `smStruct` (`smStruct_eq_zero_of_not_weak_left`/`_right`), the Pauli facts
`creat_occ_of_mem`, `creat_creat_occ_of_mem`, `annih_occ_of_mem`, `annih_occ_of_notMem`, and the
pigeonhole count `su2Struct_zero_of_pair_left`/`_right` behind `epsZ_zero_of_pair_left`/`_right`
(both by `decide`).  The audit `Work/SmQuartetConstructedAudit.lean` grew to 108 declarations, all on
`propext, Classical.choice, Quot.sound` only.

**What is still not a theorem.**  No Lean statement asserts `dim ker Ω₃ = 11`: the vanishing is per
state, and only the lower bound `3 ≤ finrank (ker Ω₃)` is formalised (see 2026-11-16d).  The `m ≥ 2` rows of the table rest on
the entry-by-entry block identity, not on elimination; the script's own exact-arithmetic kernel check is
run at `m = 0, 1`.  The gluon-sector basis vectors (`v₀, …, v₇`) still have no Lean counterpart, since
they depend on the numerical `f3`.

## Correction 2026-11-16d — the dimension bound, `m = 2` elimination, and the odd degrees

**What changed.**  Three of the liabilities of 2026-11-16c are gone.

*`3 ≤ finrank (ker Ω₃)` is a theorem.*  `ChapterSmBrstGhost` §2b now proves
`finrank_ker_smGhostCharge_ge_three`: the three pure-weak pairs are orthonormal (`weakOcc_inner` gives
`⟪weakOcc k l, weakOcc k' l'⟫ = if the occupation sets agree then 1 else 0`, `weakOcc_norm` gives norm
one), hence linearly independent, so their span is a three-dimensional subspace of the kernel
(`finrank_ker_ge_three` packages the general statement "three independent kernel vectors force a
three-dimensional kernel").  The exact dimension 11 remains computed, not proved.

*`m = 2` is eliminated from scratch.*  The script no longer relies on the block identity at `m = 2`: the
row is recomputed by sparse Gauss–Jordan (264 sources) and the result is 264 / 220 / 44, matching
`4 × (66 / 55 / 11)`.  The block identity is still what the `m = 3, …, 6` rows rest on.

*The `2^m` law holds at odd ghost degree too.*  The cubic term raises the ghost number by one at every
degree, so the block identity is checked at degrees 1, 3 and 4 for `m = 1, 2, 3` as well.  Eliminating at
`m = 0` from scratch: degree 1 gives `dim Λ¹ = 12`, rank 11, kernel 1 — the survivor is the hypercharge
ghost `|11>`, killed because every structure constant with an abelian index vanishes — and degree 3 gives
`dim Λ³ = 220`, rank 163, kernel 57.  Both therefore obey `dim ker(m) = 2^m · dim ker(0)`.

**What is still not a theorem.**  The exact dimension (`dim ker Ω₃ = 11` at `g = 2`, `1` at `g = 1`, `57`
at `g = 3`) is computed, not proved; Lean gives the vanishing per state and the lower bound `3 ≤ finrank`
at `g = 2`.  Even degrees above two, and `m ≥ 3` by elimination, remain out of reach of sparse elimination
in pure Python.  The gluon-sector basis vectors (`v₀, …, v₇`) still have no Lean counterpart, since they
depend on the numerical `f3`.

## Correction 2026-11-16e — `m = 3` eliminated, the degree-4 kernel, and why `≤ 11` is false

**What changed.**  Two of the liabilities of 2026-11-16d are gone, and one new one turned out to be a
theorem about the wrong statement.

*`m = 3` is now eliminated from scratch.*  The script's sparse Gauss–Jordan runs at `m = 3` as well
(528 sources, ~33 s) and returns 528 / 440 / 88, which is `8 × (66 / 55 / 11)`.  The block identity is
therefore load-bearing only for `m = 4, 5, 6`.

*Ghost degree four is in the table.*  At `m = 0` the sources are `dim Λ⁴ = 495`, of which 754 of the 792
five-mode states are reached; rank 330, kernel 165 = `3 · 11`.  The block identity is checked at degree 4
for `m = 1, 2, 3` as before, so the `2^m` law now holds at degrees 1, 2, 3 and 4, i.e. at four of the
thirteen degrees rather than three.

*No upper bound of eleven exists on the whole Fock space.*  `ChapterSmBrstGhost` §2c proves
`finrank_ker_smGhostCharge_ge_two_pow`: `2^m ≤ finrank (ker (smGhostCharge m f3))` for every `f3` and
every `m`.  The reason is structural — a cubic monomial `c†_a c†_b b_e` carries no matter mode, so
`b_e` finds no occupied ghost mode in any state `occ T` built from matter modes alone
(`smGhostCharge_occ_matterOnly`); those `2^m` states are orthonormal (`matterOcc_orthonormal`) and
`finrank_ker_ge_card` converts an orthonormal family of kernel vectors into a dimension bound.  The
corollary `not_finrank_ker_le_eleven` refutes `∀ m f3, finrank (ker Ω₃) ≤ 11` at `m = 4` (16 vectors).
So the number 11 was always a statement about the ghost-number-two sector at `m = 0`; an unconditional
upper bound is not merely unproved, it is false, and the earlier framing of "the exact dimension at
`g = 2`" as an upper bound for the kernel was the ambiguity.  The audit is now 120 declarations, all on
`propext, Classical.choice, Quot.sound` only.

**What is still not a theorem.**  The `11` itself: `3 ≤ finrank` is the only lower bound Lean has on the
ghost-number-two sector, and `11` needs a rank-55 certificate for the 66 × 55 matrix of `Ω₃` on
`Λ²ℂ¹²` over `ℚ(√3)` — by rank–nullity one nonvanishing 55 × 55 minor is exactly what is missing, and
nothing in this development computes or checks such a minor.  At `g = 2` the `m ≥ 4` rows still
rest on the block identity, and the even degrees above four remain dimensional facts; the eighteen-mode
doublet is out of reach.  The gluon-sector basis vectors (`v₀, …, v₇`) still have no Lean counterpart.

## Correction 2026-11-16f — degree 4 at `m = 1, 2`, degree 5, and a rank certificate

**What changed.**  Three additions to the computation, none of which turns a computed row into a
theorem.

*Degree 4 is eliminated at `m = 1, 2` as well.*  The rows are no longer `blocks`: the script eliminates
the actual `2`- and `4`-sector operator matrices by Gauss–Jordan, giving `990 / 660 / 330` and
`1980 / 1320 / 660`.  The sector split is not the block identity — it uses only that the cubic term
preserves the matter occupation, which the script re-checks entry by entry on every image term; the
per-sector ranks then add up because the matrix is block diagonal in that occupation.  At `m = 2` the
whole-matrix elimination would be a `3016 × 1980` dense problem, so the sector split is also what makes
the row affordable.

*Ghost degree five is in the table.*  At `m = 0` the sources are `dim Λ⁵ = 792` of the 924 six-mode
targets, of which 907 are reached; rank 461, kernel 331.  The block identity is checked
at `m = 1, 2, 3`, so degree 5 obeys `dim ker(m) = 2^m · 331` on the same footing as degrees 1 and 3.

*The rank 55 now has a certificate rather than a pivot count.*  The script prints a 55 × 55 square minor
of the ghost-number-two operator at `m = 0` — 55 target states of `Λ³ℂ¹²` by 55 source states of
`Λ²ℂ¹²` — with determinant `−3¹²/2³⁵`, computed twice by two different exact algorithms (Gaussian
elimination and fraction-free Bareiss, asserted to agree) and pinned by a `sha256` of the printed labels.
A nonzero determinant of a full-size square minor is exactly `rank ≥ 55`; the elimination's `rank ≤ 55`
gives equality, so `dim ker = 66 − 55 = 11` follows from one explicit determinant.

**What is still not a theorem.**  All of it, in the Lean sense: the certificate, the degree table and the
`m = 3` elimination are re-runnable computations, not statements in `BookProof`.  What Lean has is the
refutation of an unconditional bound (2026-11-16e) and the degree-free lower bound `3`.  Turning the
55 × 55 determinant into a theorem would need the matrix entries as a Lean object (the `m = 0`,
ghost-degree-two operator as a `66 × 220` `Matrix`) plus an exact determinant computation — a different
project from this script.  Second, the sector-wise rows at `m = 1, 2` rest on matter conservation rather
than on the block *identity*: they are independent of the sign structure, but they are not independent
of the block-decomposition argument.  Third, the script's runtime is now ~2.5 min, up from ~33 s, which
is the price of the three degree-four eliminations and the degree-five one.

## Correction 2026-11-16g — degree six, and an eight-second script

**What changed.**  Two additions to the computation; the runtime claim of 2026-11-16f is superseded.

*Ghost degree six is in the table.*  At `m = 0` the sources are `dim Λ⁶ = 924` of the 792 seven-mode
targets, of which 784 are reached; rank 461, kernel 463.  The block identity is checked at `m = 1, 2, 3`,
so degree 6 obeys `dim ker(m) = 2^m · 463`.  Five of the thirteen degrees now have an eliminated `m = 0`
row (1, 3, 4, 5, 6) and the `2^m` law is checked at all five.

*The elimination is row-sparse, and the script takes ~8 s instead of ~2.5 min.*  The `m = 0` basis and
the 55 × 55 certificate are unchanged — both `sha256`s are identical — because the pivot order (first
column, first row at or below the current one) and the reduced form are unchanged; only the
representation of the rows changed, from dense `ncols`-long lists to `{column: value}` dictionaries.
That is what made degree 6 affordable in the same run.

**What is still not a theorem.**  Everything 2026-11-16f listed: the table and the certificate are
computations, not Lean statements.  The remaining degrees of §95 are not in the table and the
eighteen-mode doublet is out of reach.

## Correction 2026-11-16h — the Lean statement of the certificate, and why its proof is open

**What exists.**  `Work/SmGhostSectorMatrix.lean` puts the certificate's *statement* in Lean:

* `GhostDegreeTwo`/`GhostDegreeThree`, the two sectors as subtypes of `Finset (Fin 12)`, with
  `card_ghostDegreeTwo : Fintype.card GhostDegreeTwo = 66` and
  `card_ghostDegreeThree : Fintype.card GhostDegreeThree = 220` proved;
* `smGhostMatrix f3 : Matrix GhostDegreeTwo GhostDegreeThree ℂ`, entry `inner ℂ (occ T) (Ω₃ (occ S))` —
  the coefficient of the three-ghost state `occ T` in the cubic charge applied to a two-ghost state;
* `ghostMinorStatement f3 rows cols : Prop`, the nonsingularity of a `55 × 55` minor of that matrix.

**What does not exist: the proof.**  Three blockers, each checked rather than assumed:

1. *The physical structure constants are not Lean data.*  `smStruct` takes
   `f3 : Fin 8 → Fin 8 → Fin 8 → ℝ` as a parameter throughout `BookProof`, and the `λ_a/2` derivation
   that fixes it (with `f₄₅₈ = f₆₇₈ = √3/2`) exists only in `scripts/sm-cubic-kernel-basis.py`.  The
   rank-55 statement is false for a general `f3`: `f3 = 0` leaves the weak block alone and changes the
   rank.  So the theorem would have to name a concrete `f3` first, and that object does not exist yet.
2. *`ℚ(√3)` has no arithmetic layer here.*  The script's exact arithmetic is `a + b√3` with rational
   `a`, `b`; the Lean development has neither that field nor a matrix/determinant computation over it.
3. *`native_decide` is excluded.*  Its proof term does not reduce in `nanoda` (the S31 rule), and
   `Work/SmQuartetConstructedAudit.lean` would report `Lean.ofReduceBool`, breaking the axiom gate.

Closing it is therefore a project of its own: transcribe the 55 × 55 minor as `ℚ(√3)` data, prove the
transcription equals the matrix entries (3025 entry identities about `Ω₃` on two-ghost states, which the
§2b lemmas make mechanical but not free), and finish with a kernel-checkable determinant certificate.

**What this does not change.**  Nothing above upgrades a computation to a theorem.  The status of
`11` is still: computed exactly by the script (2026-11-16f), not proved in Lean; the Lean-side facts
remain the refutation of an unconditional bound (2026-11-16e) and the degree-free lower bound `3`.

## Update 2026-11-16i — the two missing layers now exist in Lean; the minor still does not

The 2026-11-16h entry listed three blockers.  Two of them are now closed by `Work/` files (outside the
build), and the third is a smaller gap than it looked.

**Blocker 1 — "the physical `f3` is not Lean data" — closed.**  `Work/SmSu3Constants.lean` derives the
su(3) structure constants from the Gell-Mann matrices instead of assuming them:

* the generators as `3 x 3` matrices over `Q(sqrt 3) + Q(sqrt 3) i` (`gm`), with `λ_8` carrying
  `1/√3 = (0, 1/3)` and `λ_2, λ_5, λ_7` carrying `i`;
* the trace formula `f3Q a b c = Im(tr([λ_a, λ_b] λ_c)) / 4` — no table is hard-coded;
* the standard table as a *computed consequence*: `f3Q_123 = 1`, the six `1/2` constants
  (`f3Q_147`, `f3Q_246`, `f3Q_257`, `f3Q_345`, `f3Q_516`, `f3Q_637`), and `f3Q_458 = f3Q_678 = √3/2`;
* `smF3 : Fin 8 → Fin 8 → Fin 8 → ℝ` read back through `toReal`, with
  `smF3_458 : smF3 3 4 7 = Real.sqrt 3 / 2` and `smF3_678` the same, and `smF3_123 = 1`, `smF3_147 = 1/2`.

`Work/SmGhostSectorMatrix.lean` then instantiates the sector matrix: `smGhostMatrixPhys := smGhostMatrix smF3`
is the physical `66 x 220` object, not a hypothetical.

**Blocker 2 — "no `Q(sqrt 3)` arithmetic layer" — closed.**  `Work/Qsqrt3.lean` provides the exact field
as pairs `a + b√3` over `ℚ` with a full `CommRing` instance (so Mathlib's `Matrix.det` applies),
`sqrt3_sq : sqrt3 * sqrt3 = 3`, `toReal` with `toReal_add`/`toReal_mul`/`toReal_form`, conjugation, the
norm-formula inverse with `mul_inv'_cancel` proved (not assumed), `detQ`, and a worked determinant: the
`2 x 2` multiplication matrix of `a + b√3` has determinant `a² − 3b²` (`det_mulMat`).  There is no `Field`
instance — inversion is available as data plus a proved right-inverse lemma under a nonzero-norm
hypothesis, which is what the determinant use needs.

**Blocker 3 — the determinant — remains, and it is now the only one.**  What is missing is the literal
`55 x 55` minor as `ℚ(√3)` data, the 3025 entry identities tying it to `smGhostMatrixPhys`, and a
kernel-checkable determinant certificate (an explicit triangular factor would do).  Two operational facts
learned while building the layers, both worth recording:

* `decide` cannot close these goals: kernel reduction gets stuck on `ℚ` equality (`Rat` normalisation is
  not reducible), so the Gell-Mann table is proved by `simp`/`norm_num` evaluation of the concrete matrix
  product, one entry at a time.  A 3025-entry transcription would need the same treatment, which is why
  the count matters rather than the principle.
* `native_decide` stays excluded (its proof term does not reduce in `nanoda`, and the audit would report
  `Lean.ofReduceBool`), so the `55 x 55` determinant must be certified, not brute-forced.

**Also this session:** the script's degree table gained ghost degree 7 — `dim Λ⁷ = 792` sources reaching
491 of the 495 eight-mode states, rank 330, kernel 462 — and the `2^m` law holds there as everywhere else
(462 → 924 → 1848 → 3696).  Nothing in this entry upgrades a computation to a theorem about the model:
the status of `11` is unchanged, and the Lean-side facts remain the refutation of an unconditional bound
(2026-11-16e), the degree-free lower bound `3`, and now the derived constants with their computed table.

## Update 2026-11-16j — antisymmetry proved, the minor emitted, degree eight added; Jacobi still open

**Antisymmetry, structurally.**  `f3Q_antisym : f3Q a b c = - f3Q b a c` holds for all `a b c`.  It is
not a 512-case enumeration: `[λ_b, λ_a] = -[λ_a, λ_b]` (`mcomm_antisym`, from one coordinate identity),
negation pulls out of the matrix product (`mmul_neg_left`) and the trace (`mtrace_neg`), and the imaginary
part with the factor `1/4` carries the sign (`neg_mul`).  The supporting `CQ` facts — `x - y = -(y - x)`,
`(-x) * y = -(x * y)`, `-(x + y) = -x + -y` — are each one `ext`/`ring` line over `ℚ`.

**The minor is now Lean data.**  `scripts/sm-cubic-kernel-basis.py --emit-minor` writes
`Work/SmGhostMinorLit.lean` (1595 lines): the 3025 entries as exact `(a, b)` pairs meaning `a + b√3` in
`ghostMinorData`, the matrix `ghostMinor : Matrix (Fin 55) (Fin 55) Qsqrt3`, and the shape checks
`ghostMinorData_length : ghostMinorData.length = 55` and `ghostMinorData_rows : ∀ r ∈ ghostMinorData,
r.length = 55`, both by `decide`.  `ghostMinorStatement := certificateStatement ghostMinor` is the open
`Prop`.  The file compiles in 12 s.  What this removes is the transcription step; what it does not
remove is the determinant proof, which is the same blocker as before (nothing here is checkable by
`decide` at 55 × 55, and `native_decide` is excluded).

**Degree eight.**  The script's table gained `dim Λ⁸ = 495` sources reaching 216 of the 220 nine-mode
states, rank 163, kernel 332, with the `2^m` law intact (332 → 664 → 1328 → 2656).  Seven degrees now
follow the law.

**Jacobi is not proved, and this entry does not claim it.**  Two things separate it from antisymmetry:
total antisymmetry (cyclicity of `tr([A,B]C)`) needs `mmul` associativity and `CQ` distributivity, which
the layer does not have yet; and the Jacobi identity for the structure constants needs the closure
`[λ_a, λ_b] ∈ span{λ_c}` — 64 commutation relations plus the argument that transfers them to the
`f`'s.  The nine table entries and antisymmetry do not imply it.  A future session should either prove
the closure (mechanical but 64 matrix identities) and then the transfer, or state Jacobi as a computed
certificate with the same honesty as the determinant.

## Update 2026-11-16k — total antisymmetry proved; Jacobi measured, stated, and still open

**What is proved.**  `Work/SmSu3Lie.lean` builds the trace algebra — `mtrace_mul_comm` (the trace does
not see the order of two factors), `mmul_assoc`, `mtrace_cycle` (`tr(ABC) = tr(BCA)`), the pointwise
additivity of `mmul` and `mtrace`, and `mtrace_comm_mul` (`tr([A,B]C) = tr(A[B,C])`) — and from it
`f3Q_cyclic : f_{abc} = f_{bca}`, `f3Q_swap23`, `f3Q_swap13`, and `f3Q_transposition` bundling the three
transpositions.  Together with `f3Q_antisym` this is *total* antisymmetry for every index triple, with
no case analysis: the file compiles in 10.8 s.

**What is not proved, and was measured before deciding.**  `jacobiStatement` is a `Prop`:

  `∀ a b c d, Σ_e f_{abe} f_{cde} + Σ_e f_{bce} f_{ade} + Σ_e f_{cae} f_{bde} = 0`.

Case evaluation is ruled out by measurement rather than by taste.  With `a` fixed and `b c d` free
(512 goals), `fin_cases` + `simp` + `ext` + `norm_num` exceeds `maxHeartbeats 8000000` after 6 minutes
of elaboration; all 4096 quadruples would be about an hour of kernel time, and the result would say
nothing about *why* the identity holds.  The algebraic route needs the expansion of a matrix in the `λ`
basis — equivalently the completeness relation
`Σ_e (λ_e)_{ij} (λ_e)_{kl} = 2 δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl}` — because the transfer
`Σ_e f_{abe} f_{cde} = -(1/8) tr([λ_a,λ_b][λ_c,λ_d])` is exactly a Parseval statement for that basis.
Antisymmetry never touches completeness, which is why it came free and Jacobi does not.  That expansion
is the natural next step: 81 coefficient identities, then `Σ_cyc tr([λ_a,λ_b][λ_c,λ_d]) = 0` from the
matrix Jacobi identity, which the trace algebra in this file already supports.

**The statement is true, and checked where Lean is not asked to.**  `scripts/sm-cubic-kernel-basis.py`
now verifies the Jacobi identity in exact `Q(sqrt 3)` arithmetic at all 4096 index quadruples and
cyclicity at all 512 triples, and exits nonzero if either fails; it also prints both verdicts.  That is
evidence, not a proof, and the difference is the whole point of the `Prop`.

## Update 2026-11-17a — the Jacobi identity of the derived constants, proved

**What is proved.**  `jacobi_holds : jacobiStatement` in `Work/SmSu3Jacobi.lean`, on the three
standard axioms only, with no `sorry` and no `native_decide`; the file compiles in 78 s.  This closes
the identity that 2026-11-16k stated and left open, and it is not a case evaluation: 4096 quadruples
are never touched.

**How.**  The enabler is `Work/SmSu3Ring.lean`, a `CommRing CQ` instance for `ℚ(√3) + ℚ(√3)i`, which
makes `∑` over the generator index and `ring`-normal `3 × 3` matrix algebra available.  Then:

* `parsevalInteger` — the completeness (Parseval) relation in the *integer* basis `gmZ`, where `λ_8` is
  rescaled to `diag(1,1,-2) = √3·λ_8` so no `1/√3` appears; `three_mul_seven` restores the factor `3`
  for the original `λ_8` (`tracePair_three`).
* `tracePair_traceless` — a commutator is traceless (`mtrace_mcomm`), so the `2 tr M tr N` term is
  gone and the pairing is `2 tr(MN)`.
* `purity` + `term_eq` + `fsum_sixteen` — `Tr([λ_a,λ_b]λ_e)` is purely imaginary (512 closed
  computations), so `16 Σ_e f_{abe}f_{cde}` is minus the real part of `Tr([λ_a,λ_b][λ_c,λ_d])`.
* `jacobi_mcomm` → `trace_bracket_sum` → `cyclic_tracePair_zero` — the matrix Jacobi identity makes
  the cyclic sum of the pairings vanish, and `16 ×` the Jacobi sum is minus that sum.

**What is not upgraded.**  (i) The last step cancels `16` (and, for the pairing, `3`) in *coordinates*:
`ext` to `ℚ`, `norm_num` on the scalar hypotheses, `nlinarith`.  That is a proof about this
hand-written field, not a general cancellation lemma.  (ii) `Work/*.lean` is compiled ad hoc with
`lake env lean`; it is outside `lake build`, so the guard gate pins declarations rather than a build
target.  (iii) Nothing here says anything about the Standard Model Hamiltonian itself: this is the
structure-constant identity that `smStruct` needs, not a statement about `Ω₃` or about the Fock-space
operator.  (iv) The 55 × 55 minor certificate is untouched and still has no Lean determinant proof.
