import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Appendix: Proof Plans" =>
%%%
tag := "proof-plans"
number := false
%%%

:::paragraph
This appendix serves as the architectural index and honesty ledger for the
formalized corpus. Every verified theorem cited in the chapters lives in
`BookProof` (*1,157 modules, 21,534 theorems*), together with the companion
`Singularity` and `BayesianTransformer` libraries — all completely `sorry`-free
and relying solely on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). Here we summarize the completed formalization milestones, map the
program's main dependency chains, record the exact mathematical frontiers that
remain open as of December 2026, and note the planned tooling upgrades for this
manual.
:::

# How to Read the Formal Corpus

:::paragraph
Each verified result in `BookProof` is meant to be read in four distinct layers:
:::

* *Claim.* The exact mathematical proposition accepted by the Lean kernel.
  Kernel verification certifies that proposition under its stated hypotheses —
  not every physical or metamathematical interpretation that motivates it.
* *Meaning.* Which mathematical or physical object the theorem models:
  probability measures, symmetric forms, self-adjoint extensions, unitary flows,
  spectral enclosures, or rational certificates.
* *Proof sketch.* The analytic or algebraic route — induction on finite sums,
  Fubini factorization, symmetry transport, quadratic-form closability,
  Faris–Lavine commutators, or resolvent / Cayley transforms.
* *Dependencies.* Imported libraries, preceding lemmas, and explicit axioms or
  modelling hypotheses. Every headline theorem is audited to depend only on
  `propext`, `Classical.choice`, and `Quot.sound`.

:::paragraph
Across all field-theoretic sectors (`QYM`, `QED`, `SM`, `λφ⁴`, `NS`, and
`QG(R²)`), spatial derivative variables and momentum multipliers are handled
directly within the complete inner one-particle operator $`h` (directly in
continuous momentum space without convolution for $`\lambda\phi^4`, QED,
direct-Fourier QYM `ymMomContModel`, and SM bosonic gauge/Higgs sectors `G`,
`W`, `B`, realified $`D_i\varphi` — where $`[W_r, U_r] = 0` eliminates every
bosonic cubic cross term — plus commuting spatial Dirac $`\sum_j k_j \otimes
\alpha^j` and frozen-$`e` linear QG torsion; via Fourier convolution inside
$`h` for Navier–Stokes and dynamical-$`e` quantum gravity) before lifting to
the nested Fock space $`H = d\Gamma(h) = \sum_{i,j} C^\dagger(e_i) h_{ij} A(e_j)`.
A theorem about a finite truncation or a decoupled sector is never silently
promoted to a theorem about the continuum interacting operator.
:::

# Completed Formalization Milestones

:::paragraph
The following table summarizes the major foundational, operator-theoretic, and
physical tracks that have already reached full `sorry`-free formalization in
`BookProof` and its companion libraries.
:::

| Track | Key Verified Results | Primary Modules |
| :--- | :--- | :--- |
| *Probability & Born rule* | Dutch-book coherence, Bayesian associativity, MaxEnt, total variance; finite/countable/complex/quaternionic Born parametrization and gauge fibers | `BookProof/ChapterDutchBook.lean`, `ChapterBorn.lean`, `ChapterJointUnitary.lean` |
| *Trajectory, ABL & weak values* | Three-instant collapsed Born process, ABL conditional reconstruction, linearity and projector sum rule for weak values, double-slit capstone | `BookProof/ChapterTrajectory.lean`, `BookProof/ChapterWeakValue.lean` |
| *ODE singularity & chart ESA* | Weyl symmetrization, Nelson certificate equivalence, almost-everywhere non-real singular time for $`\dot z = z^2`, spectral energy bound, reciprocal-chart unitary transfer $`W P W^{-1}` and Stone flow | `Singularity/`, `BookProof/ChapterOdeComplexification.lean`, `BookProof/ChapterSpectralEnergyBound.lean`, `BookProof/ChapterMomentumChartEsa.lean`, `BookProof/Ode/ChapterOdeChartTransfer.lean` |
| *PA-free, Solovay & U-SMK* | Riesz–Fischer completeness/separability, finite-support conservativity core, hypersphere-to-Hermite Mehler limits, Mehler uniqueness, cross-dimensional embedding, pure-tensor density; strictly finite $`\mathrm{U\text{-}SMK}_{2M}` $`2M` $`\pm 1`-commutator mirrored-tent algebra, Kopperman–CRT Quantum-Hamiltonian bridge (`ChapterKoppermanBridge`), `decideGram` over $`\mathbb{Q}`, Mehler feasibility, and rational U-SIRK (with legacy non-$`\pm 1` commutators and non-ultrafinitist studies quarantined in Appendices) | `BookProof/Definability/`, `BookProof/ChapterSolovay.lean`, `BookProof/ChapterSolovayCoordinates.lean`, `BookProof/Toolbox/ChapterTensorCompleteness.lean`, `BookProof/Ultrafinitism/`, `BookProof/Ultrafinitism/ChapterKoppermanBridge.lean` |
| *Dynamics-based unitary & Stone* | Finite and $`\ell^2(\mathbb{Z})` continuity unitaries, arbitrary-measure Born recovery, unbounded multiplication ESA, unitary transport, full Stone bijection `stoneEquiv`, bounded and shared-eigenbasis group commutation, unbounded resolvent-route spectral multiplication model, and unconditional Friedrichs conservation for $`d\Gamma(h)` and $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` on completed tensor and bosonic Fock spaces | `BookProof/ChapterContinuityUnitary.lean`, `BookProof/ChapterContinuityUnitaryInfinite.lean`, `BookProof/ChapterBornMeasure.lean`, `BookProof/ChapterUnboundedPosition.lean`, `BookProof/Toolbox/ChapterStoneResolvent.lean`, `BookProof/Toolbox/ChapterStoneEigenCore.lean`, `BookProof/ChapterUnboundedSpectralModel.lean`, `BookProof/ChapterSecondQuantizationFriedrichs.lean` |
| *Spectral-gap & SIRK toolbox* | Ritz/Temple band certificates, necessity of Temple separation, nested band enclosure to Friedrichs form gap, number-preserving $`d\Gamma` lift, field/pair/cubic+quartic stability, end-to-end Crouzeix SIRK error bounds | `BookProof/Sirk/ChapterRitzCertificate.lean`, `BookProof/Sirk/ChapterTempleSeparationNecessary.lean`, `BookProof/ChapterBandEnclosure.lean`, `BookProof/Toolbox/ChapterFriedrichsFormGap.lean`, `BookProof/Toolbox/ChapterFockNumberPreservingGap.lean`, `BookProof/Sirk/ChapterSirkEndToEnd.lean` |
| *Yang–Mills (QYM)* | Arbitrary-$`f_{abc}` one-particle ESA (`ym_h_esa`), symmetric-Fock second quantization (`ym_bosonicFock_esa`), arbitrary-$`SU(N)` ($`N \ge 2`) & concrete-$`SU(3)` closure (`suNGen_closes`, `su3gen_closes`), continuous-`(k, A)` `[Ω, H] = 0`, global colour-rotation Stone/PVM commutation, sharp local-shift boundary (`ymMomCont_abelian_local_gauss_comm` vs. `suNMomCont_local_shift_not_comm`), *longitudinal gauge fixing & mandatory $`A_\parallel`-diagonal densities* (`ChapterYangMillsLongitudinalBrstDensity.lean`, audited 78/78: Helmholtz split, zero single-mode Gribov horizon in real $`M_{\mathrm{YM}}(k, A_\parallel)` vs. spurious `SU(2)` zero `su2_ymCohFpMat_singular_imag` of complexified $`M_{\mathrm{coh}}`, positive-definite CAR-ghost BRST gauge fixing, two-part longitudinal obstruction ruling out both non-normal $`a_\parallel^a` and longitudinal coherent states $`|\alpha_\parallel\rangle\langle\alpha_\parallel|`, and `YmLongDiagDensity`/`YmLongDiagMixedDensity` keeping $`A_\parallel` diagonal while allowing arbitrary density matrices including coherent states on $`H_\perp`), *full `book.tex` existence & uniqueness* (`suN`/`su2`/`su3_ymMomCont_existence_and_uniqueness`, $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}`, `ymMomCont_k0_bounded_continuous_observable_limit`, `ymMomContBrstHam`), *Tier-2 unshifted ground-energy floor* (`ym_ritzInf_pos_iff_not_symm`, `su2MomCont_outer_gap`, `ym_fock_mass_gap_unconditional`), *Tier-3 unconditional qualitative rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`)* (`suN_ymK0_confining_bound`, `suN_ymK0_compactFormEmbedding`, `ymK0_friedrichsResolvent_positivityImproving`, `suN`/`su2`/`su3_ymK0Inner_exists_excited_form_gap`, global-$`SU(N)` colour-singlet inheritance, PVM spectral gap), Schur-complement budget, finite-core dyadic witnesses (`YN13`), Lüscher $`g^{2/3}` scaling & glueball seeds, weighted-commutator gate dichotomy, `idxD` & `HamControlsChargeOnCore` refutations | `BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean`, `ChapterYangMillsSecondQuantizationFock.lean`, `ChapterYangMillsSUNSymmetry.lean`, `ChapterYangMillsSUNFlow.lean`, `ChapterYangMillsLongitudinalBrstDensity.lean`, `ChapterYangMillsMomContGap.lean`, `ChapterYangMillsExistenceUniqueness.lean`, `ChapterYangMillsK0ExcitationGap.lean`, `ChapterYangMillsK0FreeResolvent.lean`, `ChapterYangMillsK0MassGap.lean`, `ChapterYangMillsResolventBudget.lean`, `ChapterYangMillsExcitationGapCert.lean`, `ChapterYangMillsLuscherScaling.lean`, `ChapterYangMillsGlueballSeeds.lean`, `ChapterYangMillsGaussDominationBoundary.lean`, `ChapterYangMillsQuarticGateRefutation.lean`, `ChapterYangMillsIdxDBound.lean` |
| *Quantum Gravity ($`R + \alpha R^2`)* | *56 `BookProof/Qg/` modules (+9 `GravityAlgebra`, 12+ wall/limit-circle):* `3+1` TEGR split, polymomenta & Legendre equivalence, half-density unitary, 84D frozen-density & BRST/graded Fock ESA, `qg3DCross_esa`, full-exponential `starobinskyWall_esa`, strict Tier-2 edge $`E_0 > 0` (`starobinskyEdge_form_gap`), coupled `qgFull_esa_farisLavine` & 9-component `starobinsky_qgElimFull_esa`, `vielbeinFock_esa`, differing-bases coupling ESA, flat continuum `qg_flat_transfer_esa` & `qg_assembled_flat_stone_flow`; *`QG-1`–`QG-6` (Lean, audited in `Work/QgFormalizationAudit.lean` 26/26 + `Work/UnifiedSirkPerturbationAudit.lean` 13/13):* unconditional Friedrichs/Stone/PVM lift on unmodified `starobinskyEdgeHam`, continuous-$`\mathbb{R}^3_k` triad/torsion `qgJoint_stone_flow` + honest `qg_dynamical_e_fourier_convolution`, sub-plateau bound state (`8 e α < 3 M⁶`, benchmark `M=1, α=1/12`), confining scalaron discrete excitation gap, `DensityMix` translation invariance + global spatial $`SO(3)`, and 4-layer Shift-Invert telescope + Dyson bound | `BookProof/GravityAlgebra/`, `BookProof/Qg/ChapterQuantumGravity{Densitized,HalfDensity,3DGauge,BrstCharge,Fock}.lean`, `ChapterQg{3DGaugeEsa,3DCrossTermEsa,3DDensityEsa,BrstCompleted,BrstDerivativeGauge,FourierElimination,FullEliminated,VielbeinScalaronGaugeFL,SymmetricSector,FlatContinuumEsa,AssembledFlatTransfer,CouplingDGammaSum,MomCont,ScalaronExcitationGap}.lean`, `ChapterStarobinskyPotential.lean`, `ChapterScalaron{WallEsa,Edge,FockGapChain}.lean`, `ChapterVielbeinFiberFock.lean`, `BookProof/Sirk/ChapterUnifiedSirkPerturbation.lean`, `BookProof/ChapterLimitCircleExample.lean` |
| *QED (abelian gauge)* | Continuous-momentum Maxwell `qedMomContModel` on $`L^2(\mathbb{R}^3_k \times \mathbb{R}^3_A)` (unconditional inner/outer ESA, Friedrichs flow conservation, flat longitudinal valley, transverse photon dispersion, exact Gauss commutation, IR gaplessness, Borel PVMs, and inner/outer $`C, P, SO(3), T` commutation), plus diagonal free-photon gaplessness and 99-coord jet scope | `BookProof/Qed/ChapterQed{MomCont,SpectralPvm,FockGapChain,FreeFieldFlow,BrstScope,BrstQuotient,DiracMatter,LiveCert}.lean` |
| *Standard Model (SM)* | *78 `sorry`-free `BookProof/Sm/` modules (21 `Work/Sm*Audit.lean`)*: 74 E1 163-coord baseline (`sm_h_esa`, `sm_dGamma_esa`, `smFullComparison_esa`, `smYukawa_h_esa`/`dGamma_esa`, `PotSelfBound`, parity reduction, continuum CAR, finite-dim BRST harmonic metric + obstructions) plus *4 direct-Fourier `SM-DF1`–`SM-DF5` modules (82 audited theorems)*: `[W_r, U_r] = 0`, bosonic Friedrichs conservation, concrete 96-mode 3-gen Dirac/gauge/Yukawa couplings (incl. $`3\,\nu_R`), negative-Dirac unboundedness below, single Koszul-signed graded lift $`\Gamma^s \otimes \Gamma^a`, `DensityMix` + $`\vec{k} \to \vec{0}` observable limit, local-vs-global gauge boundary, `sm163_not_hamControlsChargeOnCore`, and sectorwise rest-frame mass-gap dichotomy (gapped QCD/weak/Higgs vs. gapless photon) | `BookProof/Sm/ChapterSm{OneParticle,PhysicalData,Hamiltonian,FarisLavine,ComparisonEsa,FullComparisonEsa,FockEsa,YukawaCoupling,FullMatterHamiltonian,GradTable,GradDomTransfer,PhysicalReductionEsa,SectorFormDomain,CarContinuum,BrstQuotient,Quartet,BghostFormula,IndexGhostRemainder,MomCont,MomContFullEsa,GradedFockEsa,ExistenceUniqueness}.lean` |
| *Real scalar $`\lambda\phi^4`* | Continuous-momentum one-particle gap $`7/64`, general-$`(\lambda, v)` odd-parity closure floor (`contGapOdd`, unit $`39/64`), general-$`(\lambda, v)` inner/outer sector gaps & `clDom` combined dispersion-wall floor, orthogonal vacuum split, outer Borel spectral measure, unconditional resolvent integral, non-cyclic `outerPvm`/`innerPvm` with gap projections, `(outerPvm p).p {0} = vacuumProj`, Stone-flow/resolvent Borel IDs & unbounded Borel calculus, PVM parity & center-of-mass translation `momContTranslationU`/`outerTranslationU` Stone/PVM commutation, Dirac obstructions (`no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`) & finite-weight `DensityMix`/`translationMix` return-amplitude invariance (`ChapterScalarMomentumConstraint`), outer antilinear `outerConj = Γ(conjL2)`, general finite-rank Duhamel/signed-amplitude/restart bounds, $`C = 1`/leaky/numerical-range/restart SIRK & finite-window `truncDefect` bounds, `outerStoneFlow = Γ(innerStoneFlow)` with $`n`-particle return-amplitude factorization, exact rational LDLᵀ + U-SIRK (`MomRankTwo.phi4_rank2_uSirk_error_bound`), and Neumann inverse + IEEE-754 dyadic CRT/Horner–Duhamel return bounds | `BookProof/Phi4/ChapterScalarMomentumGap.lean`, `BookProof/Phi4/ChapterScalarOddGap.lean`, `BookProof/Phi4/ChapterScalarFourierIntegral.lean`, `BookProof/Phi4/ChapterScalarSpectral.lean`, `BookProof/Phi4/ChapterScalarSpectralMeasure.lean`, `BookProof/Phi4/ChapterScalarResolventIntegral.lean`, `BookProof/Phi4/ChapterScalarSpectralPvm.lean`, `BookProof/Phi4/ChapterScalarAmplitudeDefect.lean`, `BookProof/Phi4/ChapterScalarSirkIntegration.lean`, `BookProof/Phi4/ChapterScalarMomentumConstraint.lean`, `BookProof/Phi4/ChapterScalarMomRankTwo.lean`, `BookProof/Phi4/ChapterScalarCrtCertificate.lean`, `BookProof/InducedSystems/ChapterSpectralPvmGeneral.lean` |
| *Navier–Stokes (NS)* | *Unconstrained compressible barotropic Lagrangian NS* (`ChapterNsCompressibleLagrangian.lean`, audited 51/51 in `Work/NsCompressibleAudit.lean`: barotropic thermodynamics, Legendre duality, polytropic cavitation barrier, $`V_\kappa` special case, unconditional `CompLagNsData` Koopman ESA & $`d\Gamma` lifts, continuous-momentum gapless acoustic fiber with Friedrichs conservation, `DensityMix` translation invariance, Borel PVM, `nsSp_outerStoneFlow_eq_gammaBosonic`, Schwartz density-weighted pressure & gradient-product convolutions); Fourier-eliminated positive `H_sp` (`spHam_esa`, `nsSp_dGamma_esa`, `nsSp_bosonicFock_esa`, `redHam_esa`); canonical 1-parcel Lagrangian (`lagCan_esa`, `lagOne_dGamma_esa`, `lagCan_hashimoto_selects`); *unconditional* finite-$`\kappa` penalty Lagrangian Koopman closure (`lagComparison_esa`, `lagKoopman_esa`); derivative-field BRST (`nsDerivBrstCharge_comm_hamiltonian`); `VolDom` shear obstructions & reconstruction; Leray-energy surjectivity refutation (`not_nsEnergy_surjective`) | `BookProof/Ns/ChapterNs{CompressibleLagrangian,FourierElimination,OneBodyDGamma,ReducedCoreEsa,SymmetricSector,ComparisonEsa,FullLagrangianFockEsa,LagrangianOuterFockEsa,LagrangianDetConvolution,LagrangianDetFarisLavine,LagrangianComparisonEsa,BrstDerivativeGauge,GradDomCoercive,VolDomShear,VolDomExpansion,VolDomMuLagrangian,VolDomReconstruction,EnergySurjectivityObstruction}.lean`, `BookProof/Sirk/ChapterSirkLagrangianCanonical.lean` |
| *OS reconstruction* | Arbitrary-order time-reflection positivity, Strang/Duhamel slice weights, Ionescu–Tulcea Mehler trajectory measure, and positive infinite-banded covariance minors | `BookProof/OSReconstruction/EuclideanMomentHierarchy.lean`, `BookProof/OSReconstruction/ChapterMehlerTrajMeasure.lean`, `BookProof/OSReconstruction/HalfSpaceInfiniteBandedCovariance.lean` |
| *Bayesian adaptation / pCNL* | Hermite Mehler eigenvalues, polynomial drift and Metropolis filter `pcnlKernel` on Fock space, sectorwise semiboundedness, additive normalization gradient bound `epsProj`, PAC-Bayes basin and Doeblin bounds | `BookProof/MCMC/FockLangevinOperator.lean`, `BookProof/MCMC/CoeffMap.lean`, `BookProof/MCMC/PacBayesBasin.lean`, `BookProof/MCMC/PriorRefreshDoeblin.lean` |

# Structural Dependency Maps

:::paragraph
The major multi-chapter proof architectures in `BookProof` organize into four
main dependency graphs. Bracketed tags indicate whether each link is proved or
remains an open mathematical input.
:::

## The Spectral-Gap and Certificate Chain

```
Fock algebra (dΓ, vacuum annihilation)                        [proved]
   └─ Friedrichs form machinery (Riesz, form closability)     [proved]
        └─ dΓ lift (number-preserving one-particle gap μ)     [proved]
             ├─ linear field perturbation (gap − 2‖f‖)        [proved]
             ├─ quadratic pair perturbation (gap − 2√2‖f‖‖g‖) [proved]
             ├─ bare cubic: NO relative form bound            [proved, negative]
             └─ cubic + quartic: semibounded on all states    [proved]
                  ├─ Scalaron constant & wall instantiations  [proved]
                  ├─ Diagonal dispersion & λφ⁴ continuous gap [proved]
                  ├─ QYM Tier-2 unshifted floor (MomContGap)   [proved]
                  ├─ QYM Tier-3 k=0 excitation gap (K0MassGap) [proved]
                  └─ QYM quant. SIRK / Clay–OS 4D continuum    [OPEN]

SIRK / Hashimoto finite computation
   └─ RitzCertificate (Temple band from θ, residual, β)       [proved]
        └─ TempleSeparationNecessary (separation is real)     [proved]
             └─ BandEnclosure (nested bands → spectral edge)  [proved]
                  └─ friedrichs_form_gap_of_nested_ritz_bands [proved]
                       └─ feeds dΓ lift once certified data are supplied
```

## The Essential Self-Adjointness (ESA) Chain

```
Faris–Lavine commutator criterion                             [proved]
   ├─ NS Eulerian comp., V_κ & compressible barotropic N_L    [proved]
   ├─ NS Eulerian nonlinear N_NS proved; non-poly cavitation [OPEN]
   ├─ SM bosonic sm_h_esa/sm_dGamma_esa & PotSelfBound        [proved]
   ├─ SM direct-Fourier 43+96 (concrete C) & Γ_s ⊗ Γ_a lift   [proved]
   └─ SM continuum unbounded BRST metric & Clay–OS 4D         [OPEN]
Friedrichs extension (unbounded, canonical)                   [proved]
   ├─ dΓ(h) & Γ(e^{-it h_F}) Friedrichs conservation (tensor & bosonic) [proved]
   └─ Galerkin / Hashimoto resolvent selection                [proved]
Wall ESA (non-negative potential, arbitrary growth)           [proved]
   └─ Starobinsky scalaron wall & strict edge E₀ > 0          [proved]
        └─ Wall ESA on C_c^∞ + flat d'Alembertian (Gauss core)[proved]
             └─ subquadratic C_c^∞ transfer + Friedrichs lift [proved]
Reciprocal-chart unitary transfer (W P W⁻¹)                   [proved]
   └─ ODE x' = x² chart Hamiltonian ESA + Stone flow          [proved]
```

## The Osterwalder–Schrader (OS) Reconstruction Chain

```
Euclidean moment hierarchy & time-reflection form             [proved]
   └─ Half-space reflection positivity (Dyson–Lieb–Simon)     [proved]
        └─ Strang / Duhamel weighted slice positivity         [proved]
             └─ Ionescu–Tulcea Mehler trajectory measure      [proved]
                  └─ Wilson / Balaban multiscale bridges      [proved]
                       └─ Interacting N → ∞ continuum limit   [OPEN]
                       └─ Kato form-sum OS generator bridge   [OPEN]
```

## The Bayesian Adaptation and MCMC Chain

```
Gaussian Mehler eigenvalues & Hermite polynomial ladder       [proved]
   └─ FockLangevinOperator: polyDrift + rejectOp + baseOp     [proved]
        ├─ Sectorwise semiboundedness of pcnlFull             [proved]
        ├─ epsProj / CoeffMap additive-normalization bounds   [proved]
        └─ PAC-Bayes basin, Doeblin refresh, intra-basin SWA  [proved]
             └─ Full-network pCNL kernel identification       [OPEN]
             └─ Global finite-step posterior spectral gap     [OPEN]
```

# Program-Wide Honesty and Open-Frontiers Ledger

:::paragraph
Every theorem in `BookProof` carries explicit hypotheses; numerical suites test
finite-dimensional or truncated realizations, never continuum existence on their
own. The table below records the genuinely open mathematical frontiers across
the programme as of December 2026, separating verified structure from remaining
proof obligations.
:::

| Sector | Verified Scope | Open Mathematical Frontiers (Dec 2026) |
| :--- | :--- | :--- |
| *QYM (Yang–Mills)* | `ym_h_esa`, `ym_bosonicFock_esa`, `ymFockCol_esa_of_hbosonic` (arbitrary $`f_{abc}`); weighted-commutator dichotomy (`wCommBound_symm_iff_abelian`); arbitrary-$`SU(N)` ($`N \ge 2`) & concrete-$`SU(3)` closure, global colour-rotation Stone/PVM commutation, local-shift boundary (`ymMomCont_abelian_local_gauss_comm` vs. `suNMomCont_local_shift_not_comm`); *`book.tex` existence & uniqueness* (`ChapterYangMillsExistenceUniqueness.lean`: unique extensions/Stone flows, $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}`, `DensityMix`, `ymMomCont_k0_bounded_continuous_observable_limit`, closed singlets, BRST cohomology descent); *Tier-2 unshifted floor* (`ChapterYangMillsMomContGap.lean`: `ym_ritzInf_pos_iff_not_symm`, `su2MomCont_outer_gap`, `ym_fock_mass_gap_unconditional`); *Tier-3 unconditional qualitative rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`)* (`ChapterYangMillsK0ExcitationGap.lean`, `ChapterYangMillsK0FreeResolvent.lean`, `ChapterYangMillsK0MassGap.lean`, audited in `Work/YangMillsK0MassGapAudit.lean`: Simon confining bound, Rellich compact resolvent, positivity improving with no Brownian motion/Feynman–Kac/Trotter, global-$`SU(N)` colour-singlet inheritance, PVM spectral gap, explicit `SU(2)`/`SU(3)` specializations); `YA7` Lüscher $`g^{2/3}` scaling & glueball seeds; `YA8(c)-(d)` Schur budget & `YN13` finite-core dyadic witnesses | *(1) Quantitative infinite-space SIRK lower bounds (`SM7`/`Y15b`/`YA8(a)-(b)`):* qualitative positivity of $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0` is *CLOSED* (`Y14`), while discharging Hermite tail coercivity `‖Q R_g Q‖` and $`C`-decaying boundary leakage `‖Q R_g P‖` to upgrade `ChapterYangMillsExcitationGapCert.lean` remains *open*. *(2) Dynamical SIRK & Dyson ports:* porting `ChapterYangMillsDynamicOps`/`DynamicLiveCert` (fixing `Y16a`–`Y16d`) and unbounded Dyson remainders (`Y17`) to direct-Fourier `ymMomContModel`, plus carrying the tensor-Fock product-flow `CLM` bound to `hbosonicFock` and $`n \ge 2` relative momenta. *(3) Refuted jet-core gate & Tier-4 continuum:* `HamControlsChargeOnCore` is refuted on the `99`-coordinate jet core (`not_hamControlsChargeOnCore`, parallel to `not_monomialDomination`); the formally distinct Clay/OS 4D continuum Yang–Mills Millennium statement (local 4D $`O(4)` covariance & microcausality across all frames, distinct from `book.tex`'s rest-frame $`\vec{P}_{\mathrm{tot}} = \vec{0}` theory) remains *open* |
| *Real scalar $`\lambda\phi^4`* | Unconditional continuous-momentum one-particle gap ($`7/64`), odd-parity closure floor ($`39/64`), general-$`(\lambda, v)` sector gaps, orthogonal vacuum split, outer Borel spectral measure, unconditional resolvent integral, non-cyclic `outerPvm`/`innerPvm` + bounded $`L^\infty` Borel calculus + `(outerPvm p).p {0} = vacuumProj`, finite-rank Duhamel/restart bounds, $`C = 1` & leaky SIRK bounds, `outerStoneFlow = Γ(innerStoneFlow)` + $`n`-particle return, outer $`\Gamma(P)` parity, center-of-mass `momContTranslationU`/`outerTranslationU` Stone/PVM commutation, Dirac obstructions (`no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`) & finite-weight `DensityMix`/`translationMix` invariance, and Neumann inverse + dyadic CRT–Duhamel bounds | *(1) Unbounded Borel calculus & flow identity:* extend the bounded $`L^\infty(\mu)` Borel functional calculus to unbounded Borel symbols and identify `borelCalculus (e^{-it·energy})` directly with `outerStoneFlow`/`innerStoneFlow`. *(2) A-priori SIRK rates, live dyadic CRT export & continuous-$`L^2` mixed-state boundary:* upgrade qualitative `window_flow_tendsto` / `V1`–`V3` live certificate checking, noting that a literal continuous position-diagonal density operator $`\int |x\rangle\langle x| p(x)\,dx` is not trace-class on $`L^2(\mathbb{R}^3)` (`DensityMix`/`translationMix` is the trace-1 finite-weight proxy; existence and uniqueness of `d\Gamma(h_{\mathrm{cont}})` are already proved) |
| *Operator Foundations (Stone & Fock)* | Full Stone bijection `stoneEquiv`, unbounded spectral multiplication model, commuting Stone flows for bounded pairs and shared-eigenbasis unbounded cores, and unconditional conservation of the Friedrichs extension and unitary flow $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` under second quantization on `FockH` and `hbosonicFock` | *(1) Non-eigenbasis unbounded core invariance:* derive joint resolvent invariance of a common core without assuming a shared eigenbasis (the naive Clairaut mixed-partial route is vacuous even for $`A = B`). *(2) General unbounded `dΓ` closability:* establish closability and graph-norm completion of `dGammaFockOp` for general non-semibounded unbounded $`A` |
| *Standard Model (SM)* | *84 `sorry`-free `BookProof/Sm/` modules (25 `Work/Sm*Audit.lean`)*: 74 E1 163-coord baseline (`sm_h_esa`/`sm_dGamma_esa`, `smFullComparison_esa`, `smYukawa_h_esa`/`dGamma_esa`, `PotSelfBound`, parity reduction, continuum CAR, finite-dim BRST harmonic metric + obstructions); *direct-Fourier `SM-DF1`–`SM-DF5` (82 audited theorems, `SmMomContAudit` 33/33 + `SmFullFormalizationAudit` 49/49)*: `[W_r, U_r] = 0`, bosonic Friedrichs conservation, concrete 96-mode 3-gen Dirac/gauge/Yukawa couplings (incl. $`3\,\nu_R`), negative-Dirac unboundedness below, Koszul-signed graded lift $`\Gamma^s \otimes \Gamma^a`, `DensityMix` + $`\vec{k} \to \vec{0}` observable limit, global singlets & local-vs-global boundary, `sm163_not_hamControlsChargeOnCore`, and sectorwise rest-frame mass-gap dichotomy; *staged all-states Weyl-gauge CAR-ghost BRST ladder (strictly `[propext, Classical.choice, Quot.sound]`)*: QYM (`78/78`) $`\to` QCD (`22/22`) $`\to` EW + full 4-component Higgs + `yν/ye` Yukawas (`31/31`) $`\to` 1-gen Full SM + 4 exact chiral anomaly cancellations (`30/30`), two-part longitudinal obstruction forcing $`A_\parallel`-diagonal densities while $`G_\perp, W_\perp, B_\perp`, Higgs $`\varphi`, and fermions stay arbitrary; 119 SM Rust tests (84 in `run-sm-full-validation`), 4 `.cdb` modules, 1,241-row `sm_dictionary.rs`, 6 `nanoda` payloads | *(1) 3-gen BRST, $`L^2` BRST closure & live SIRK (`SM-DF6`):* 3-generation `Fin 3` + CKM/PMNS extension of the algebraic Weyl-gauge BRST ladder, unbounded $`L^2` closure of $`\Omega_{\mathrm{SM}}` and Stone-flow descent onto the closed positive-definite Hilbert quotient $`\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}` plus outer nested-Fock lift (no indefinite Krein-metric problem remains on the positive-definite CAR-ghost Coulomb/longitudinal route), live Rust `ShiftInvert` dyadic certs resolving `N11`, and weak-vs-strong perturbation-vs-SIRK (`SMN-DF1`–`SMN-DF4`). *(2) Modelling & Tier-4 continuum:* Majorana/see-saw, dynamical EWSB, measured CKM/PMNS, and the formally distinct Tier-4 Clay/OS 4D continuum SM |
| *OS Reconstruction* | Finite-slice reflection positivity, Strang/Duhamel weights, Ionescu–Tulcea Mehler path measures, and positive banded covariances | *(1) Interacting continuum limit:* construct the $`N \to \infty` interacting Euclidean path measure with reflection positivity. *(2) Generator identification:* construct the positive-time OS quotient and physical intertwiner matching the Kato form-sum Hamiltonian |
| *Navier–Stokes (NS)* | *Unconstrained compressible barotropic Lagrangian NS* (`ChapterNsCompressibleLagrangian.lean`, `NsCompressibleAudit` 51/51: barotropic EOS, Legendre duality, cavitation barrier, $`V_\kappa` special case, unconditional `CompLagNsData` Koopman ESA & $`d\Gamma` lifts, gapless acoustic fiber with Friedrichs conservation, `DensityMix`, Borel PVM, `nsSp_outerStoneFlow_eq_gammaBosonic`, Schwartz density-weighted pressure & gradient-product convolutions); Fourier-eliminated positive `H_sp` (`spHam_esa`, `nsSp_dGamma_esa`, `nsSp_bosonicFock_esa`); canonical 1-parcel Lagrangian (`lagCan_esa`, `lagCan_hashimoto_selects`); *unconditional* finite-$`\kappa` penalty Lagrangian Koopman closure (`lagComparison_esa`, `lagKoopman_esa`); derivative-field BRST (`nsDerivBrstCharge_comm_hamiltonian`); `VolDom` shear obstructions & reconstruction; `ns_compressible_lagrangian.cdb` (CHECK 1–28) & `unfer/docs/VERIFY_NS_COMPRESSIBLE.md` | *(1) Rust `ShiftInvert` migration (`NSN-1`–`NSN-4`, `NSA-2`–`NSA-4`):* migrate NS tests off legacy forward-Krylov (fixing $`\kappa \ge 4`), add dyadic live certs, and lock NS `.cdb` digests (`unfer/docs/NS_LAGRANGIAN_PLAN.md`). *(2) Open analytic & PDE boundaries (`NS-E1`):* non-polynomial $`e(\rho)` ESA near cavitation ($`J \to 0^+`), shocks, and classical Clay NS PDE regularity (`Contention D5`); the nonlinear Eulerian $`N_{\mathrm{NS}}` ESA is proved in `ChapterNsSquareComparisonEsa` |
| *Quantum Gravity ($`R + \alpha R^2`)* | *56 `BookProof/Qg/` modules (+`GravityAlgebra`/wall/limit-circle):* `3+1` TEGR split, polymomenta, half-density unitary, 84D frozen-density & BRST/graded Fock ESA, `qg3DCross_esa`, full-exponential `starobinskyWall_esa`, Tier-2 edge $`E_0 > 0`, coupled `qgFull_esa_farisLavine` & 9-component `starobinsky_qgElimFull_esa`, `vielbeinFock_esa`, flat continuum `qg_flat_transfer_esa` & `qg_assembled_flat_stone_flow`; *`QG-1`–`QG-6` (Lean, `QgFormalizationAudit` 26/26 + `UnifiedSirkPerturbationAudit` 13/13):* unconditional Friedrichs/Stone/PVM lift on unmodified `starobinskyEdgeHam`, continuous-$`\mathbb{R}^3_k` triad/torsion `qgJoint_stone_flow` + honest `qg_dynamical_e_fourier_convolution`, sub-plateau bound state (`8 e α < 3 M⁶`, benchmark `M=1, α=1/12`), confining scalaron discrete excitation gap, `DensityMix` translation invariance + global spatial $`SO(3)`, and 4-layer Shift-Invert telescope + Dyson bound | *(1) Cadabra2/Rust `ShiftInvert` migration (`QGA-1`–`QGA-2`, `QGN-1`–`QGN-4`):* coupled full-exponential $`R^2`-vielbein model, live Rust `ShiftInvert` dyadic certs, anharmonic perturbation-vs-SIRK sweep, and SHA-256 locking (`unfer/docs/QG_STAROBINSKY_PLAN.md`). *(2) Hard boundaries (`QG-7`):* dynamical non-frozen $`e = \det e_i^a`, exact Morse threshold $`\sqrt{K}/a > 1/2` vs. $`8 e \alpha < 3 M^6`, concrete intertwining unitary $`W` onto `qgFlatCore n`, and indefinite-signature continuum BRST spectrum |
| *Bayesian Adaptation / pCNL* | Fock-space `pcnlKernel` (`baseOp + polyDrift + rejectOp`), sectorwise semiboundedness, and `epsProj` / `CoeffMap` gradient bounds | *(1) Full-network kernel identification:* identify the nonlinear deep-network pCNL Markov transition kernel with the Fock-space operator model. *(2) Global spectral gap:* establish finite-step posterior ergodicity beyond Gaussian and fixed-sector bounds |
| *Solovay–Kopperman & Metamathematics* | Analytic Riesz–Fischer completion, pure-tensor density, Mehler uniqueness, cross-dimensional embedding, and the strictly finite rational `U-SMK` theory | *(1) Effective decidability coding:* encode recursive Hilbert-space syntax and verify termination and correctness of the Gram decision algorithm on finite codes. *(2) Weak convergence & prior bridge:* package hypersphere finite-marginal weak convergence and construct an explicit measure-preserving bridge if identifying the coordinate Mehler prior with `rcpPriorOnSubstrate` |

:::paragraph
Across all tracks, numerical experiments serve as consistency checks,
exploratory probes, or inputs to verified certificate readers (such as
`RitzCertificate` and `BandEnclosure`). In particular, a small Rayleigh–Ritz
residual never by itself certifies a spectral gap without an explicit Temple
separation bound (`ChapterTempleSeparationNecessary`).
:::

# Book Tooling Roadmap

:::paragraph
Two technical upgrades are planned for the Verso presentation of this manual;
neither affects the soundness of `BookProof`, which already builds and passes
its axiom audit independently.
:::

## Inline-Elaborated Lean Blocks

:::paragraph
At present, the `#check` blocks in the chapters are displayed as plain code
blocks whose identifiers are verified externally against `BookProof`. Enabling
Lean's `experimental.module` support on the `Book` manual target and switching
each chapter to `public import BookProof.<Module>` will allow Verso to elaborate
every `#check` block inline during the book build, providing live type hovers
and syntax highlighting directly inside the rendered HTML.
:::

## Migration to `verso-blueprint`

:::paragraph
Once the project toolchain advances beyond Lean v4.28.0 to a version supported
by `verso-blueprint`, the 1,157 modules (21,534 theorems) of `BookProof` and
these 47 chapters can be tagged with `@[blueprint "..."]` annotations and
`:::theorem` / `:::proof` blocks. That upgrade will generate interactive
dependency graphs and live per-theorem verification dashboards directly from the
same prose and proof sketches presented here.
:::
