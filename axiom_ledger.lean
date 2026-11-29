/-
Per-declaration axiom ledger: for every theorem in the imported module cone,
write `name <TAB> axiom,axiom,...` to a TSV file, so the axiom set of each
declaration is data that can be diffed across commits instead of a pass/fail
log line.

`axiom_gate.lean` already computes the same transitive closure and prints
`BAD` for anything outside {propext, Classical.choice, Quot.sound}.  Its output
is a run log: it answers "is the tree clean *now*", not "did the axiom set of
*this* declaration change".  This file is the second question.  The whitelist
check lives in `scripts/axiom-audit`, which runs this ledger and diffs it.

Coverage is the import cone below, exactly as for `axiom_gate.lean`: a module is
gated if it is imported here AND its name starts with one of the gated
prefixes.  Widening the audit means adding imports, not editing the walk.

Run:  lake env lean axiom_ledger.lean           (writes evidence/axiom-ledger.tsv)
      AXIOM_LEDGER_OUT=path lake env lean axiom_ledger.lean
-/
import Mathlib
import BookProof.ChapterBRSTNilpotent
import BookProof.ChapterNavierStokes
import BookProof.ChapterGaugeFixing
import BookProof.ChapterMassGap
import BookProof.ChapterGhostField
import BookProof.FieldStrength.ChapterYangMillsFieldStrength
import BookProof.Sirk.ChapterSirkFinitePrecision
-- The rest of the `BookProof.Sirk` sector (44 more modules; 46 in total).  SIRK
-- is the mass-gap row's solver track, so the whole chapter set is gated rather
-- than the two leaves the cone happened to reach.
import BookProof.Sirk.ChapterAbsoluteFormBound
import BookProof.Sirk.ChapterBudgetEnvelope
import BookProof.Sirk.ChapterCrouzeixSelfAdjoint
import BookProof.Sirk.ChapterFiniteModelWitness
import BookProof.Sirk.ChapterFiniteRankObstructions
import BookProof.Sirk.ChapterHashimotoComplexShifts
import BookProof.Sirk.ChapterHashimotoShiftInvert
import BookProof.Sirk.ChapterHeatSemigroupBoundedTransfer
import BookProof.Sirk.ChapterKrylovShiftSpan
import BookProof.Sirk.ChapterMassErrorArithmetic
import BookProof.Sirk.ChapterMinMaxCount
import BookProof.Sirk.ChapterResolventToHeatSemigroup
import BookProof.Sirk.ChapterResolventTransfer
import BookProof.Sirk.ChapterRitzCertificate
import BookProof.Sirk.ChapterShiftInvertBookkeeping
import BookProof.Sirk.ChapterSirkBandLedger
import BookProof.Sirk.ChapterSirkCertificateReader
import BookProof.Sirk.ChapterSirkCertifiedGap
import BookProof.Sirk.ChapterSirkCrouzeixNumericalRange
import BookProof.Sirk.ChapterSirkDiffusiveDecay
import BookProof.Sirk.ChapterSirkEndToEnd
import BookProof.Sirk.ChapterSirkGapTable
import BookProof.Sirk.ChapterSirkGramCutoff
import BookProof.Sirk.ChapterSirkGramWhitening
import BookProof.Sirk.ChapterSirkGroupTransfer
import BookProof.Sirk.ChapterSirkLagrangianCanonical
import BookProof.Sirk.ChapterSirkMultiShift
import BookProof.Sirk.ChapterSirkPerSystem
import BookProof.Sirk.ChapterSirkPerSystemFlowBound
import BookProof.Sirk.ChapterSirkRestart
import BookProof.Sirk.ChapterSirkRitzMinMax
import BookProof.Sirk.ChapterSirkRitzPerturbation
import BookProof.Sirk.ChapterSirkRitzSpectrum
import BookProof.Sirk.ChapterSirkSingleTimeShift
import BookProof.Sirk.ChapterSirkSpectralGeometry
import BookProof.Sirk.ChapterSirkTrotterKato
import BookProof.Sirk.ChapterSirkTrotterKatoGalerkin
import BookProof.Sirk.ChapterSirkTruncation
import BookProof.Sirk.ChapterSirkWhitening
import BookProof.Sirk.ChapterSpectralSplitting
import BookProof.Sirk.ChapterStrongCouplingWitness
import BookProof.Sirk.ChapterTempleContinuumGap
import BookProof.Sirk.ChapterTempleSeparationBound
import BookProof.Sirk.ChapterTempleSeparationNecessary
import BookProof.Sirk.ChapterWitnessCensus
-- The `BookProof.Attention` sector (51 modules): the transformer/softmax
-- chapters behind the BayesianTransformer and pCNL work-order rows.
import BookProof.Attention.ChapterAttentionCalibration
import BookProof.Attention.ChapterAttentionCapacity
import BookProof.Attention.ChapterAttentionCoarseGrain
import BookProof.Attention.ChapterAttentionCollision
import BookProof.Attention.ChapterAttentionConcentration
import BookProof.Attention.ChapterAttentionEntropy
import BookProof.Attention.ChapterAttentionEquivariance
import BookProof.Attention.ChapterAttentionFactorization
import BookProof.Attention.ChapterAttentionFreeEnergy
import BookProof.Attention.ChapterAttentionLocality
import BookProof.Attention.ChapterAttentionLowRank
import BookProof.Attention.ChapterAttentionMarkov
import BookProof.Attention.ChapterAttentionMasking
import BookProof.Attention.ChapterAttentionMixing
import BookProof.Attention.ChapterAttentionMixture
import BookProof.Attention.ChapterAttentionOutput
import BookProof.Attention.ChapterAttentionOutputVariance
import BookProof.Attention.ChapterAttentionOVCircuit
import BookProof.Attention.ChapterAttentionPrior
import BookProof.Attention.ChapterAttentionQKCircuit
import BookProof.Attention.ChapterAttentionResponse
import BookProof.Attention.ChapterAttentionRetrieval
import BookProof.Attention.ChapterAttentionSaturation
import BookProof.Attention.ChapterAttentionSink
import BookProof.Attention.ChapterAttentionSparse
import BookProof.Attention.ChapterAttentionStreaming
import BookProof.Attention.ChapterAttentionTemperature
import BookProof.Attention.ChapterAttentionTopK
import BookProof.Attention.ChapterCoherentDynamics
import BookProof.Attention.ChapterCoherentFidelity
import BookProof.Attention.ChapterCoherentGeometry
import BookProof.Attention.ChapterCoherentOccupation
import BookProof.Attention.ChapterCoherentOverlap
import BookProof.Attention.ChapterCoherentOverlapComplex
import BookProof.Attention.ChapterCoherentPositionSpace
import BookProof.Attention.ChapterCoherentTemperature
import BookProof.Attention.ChapterCoherentThermalFidelity
import BookProof.Attention.ChapterDeepLearningEnsemble
import BookProof.Attention.ChapterDeepLearningMAP
import BookProof.Attention.ChapterDeepLearningSampling
import BookProof.Attention.ChapterLayerNorm
import BookProof.Attention.ChapterSoftmaxBorn
import BookProof.Attention.ChapterSoftmaxDivergence
import BookProof.Attention.ChapterSoftmaxFluctuation
import BookProof.Attention.ChapterSoftmaxJacobian
import BookProof.Attention.ChapterSoftmaxMaxEntropy
import BookProof.Attention.ChapterSoftmaxOrder
import BookProof.Attention.ChapterSoftmaxSharpness
import BookProof.Attention.ChapterSoftmaxStability
import BookProof.Attention.ChapterSoftmaxTemperatureMonotone
import BookProof.Attention.ChapterThermalMaxEntropy
-- The `BookProof.Textbook` sector (51 modules): the pedagogical chapter set.
import BookProof.Textbook.ChapterA3
import BookProof.Textbook.ChapterA3b
import BookProof.Textbook.ChapterA3c
import BookProof.Textbook.ChapterA3d
import BookProof.Textbook.ChapterA3e
import BookProof.Textbook.ChapterA3f
import BookProof.Textbook.ChapterA3g
import BookProof.Textbook.ChapterA3h
import BookProof.Textbook.ChapterA3i
import BookProof.Textbook.ChapterA3j
import BookProof.Textbook.ChapterA3k
import BookProof.Textbook.ChapterA3l
import BookProof.Textbook.ChapterA3m
import BookProof.Textbook.ChapterA3n
import BookProof.Textbook.ChapterA3o
import BookProof.Textbook.ChapterA3p
import BookProof.Textbook.ChapterA3q
import BookProof.Textbook.ChapterA3r
import BookProof.Textbook.ChapterA3s
import BookProof.Textbook.ChapterA3t
import BookProof.Textbook.ChapterA3u
import BookProof.Textbook.ChapterA3v
import BookProof.Textbook.ChapterA3w
import BookProof.Textbook.ChapterA3x
import BookProof.Textbook.ChapterA4c
import BookProof.Textbook.ChapterA4d
import BookProof.Textbook.ChapterA4e
import BookProof.Textbook.ChapterA4f
import BookProof.Textbook.ChapterA4g
import BookProof.Textbook.ChapterA4h
import BookProof.Textbook.ChapterA5
import BookProof.Textbook.ChapterB
import BookProof.Textbook.ChapterB4
import BookProof.Textbook.ChapterB7
import BookProof.Textbook.ChapterF1
import BookProof.Textbook.ChapterF2
import BookProof.Textbook.ChapterF3
import BookProof.Textbook.ChapterF4
import BookProof.Textbook.ChapterF8
import BookProof.Textbook.ChapterG
import BookProof.Textbook.ChapterG2
import BookProof.Textbook.ChapterG3
import BookProof.Textbook.ChapterH1
import BookProof.Textbook.ChapterH2
import BookProof.Textbook.ChapterH3
import BookProof.Textbook.ChapterH4
import BookProof.Textbook.ChapterH5
import BookProof.Textbook.ChapterH6
import BookProof.Textbook.ChapterH7
import BookProof.Textbook.ChapterH8
import BookProof.Textbook.ChapterH9
-- The `BookProof.MCMC` sector (all 36 modules): the pCNL/Bayesian
-- sampler track; 9 were already imported above.
import BookProof.MCMC.CoeffMap
import BookProof.MCMC.ConvergenceTheorem
import BookProof.MCMC.FockLangevinOperator
import BookProof.MCMC.GaussianARBenchmark
import BookProof.MCMC.GaussianARIterated
import BookProof.MCMC.GaussianKernelBridge
import BookProof.MCMC.GaussianPCNCompleteness
import BookProof.MCMC.GaussianPCNGap
import BookProof.MCMC.GaussianPCNL2
import BookProof.MCMC.GaussianPCNSpectrum
import BookProof.MCMC.GaussianReversibility
import BookProof.MCMC.GaussianStein
import BookProof.MCMC.GaussianSteinLemma
import BookProof.MCMC.GegenbauerEigenvalue
import BookProof.MCMC.GeometricErgodicity
import BookProof.MCMC.GroundStateConjugation
import BookProof.MCMC.KernelContract
import BookProof.MCMC.LpDescent
import BookProof.MCMC.LpKernelOperator
import BookProof.MCMC.LpMarkovOperator
import BookProof.MCMC.MarkovOperatorCondExp
import BookProof.MCMC.MehlerEigenfunction
import BookProof.MCMC.MehlerEigenvalueAffine
import BookProof.MCMC.MehlerEigenvalueReal
import BookProof.MCMC.PCNGaussianFloor
import BookProof.MCMC.PositivityCone
import BookProof.MCMC.UnadjustedPCNGap
-- The QG-adjacent sectors (22, 20 and 18 modules): harmonic analysis,
-- induced systems and reflection positivity.
import BookProof.Realification.ChapterA
import BookProof.Realification.ChapterA1
import BookProof.Realification.ChapterA1b
import BookProof.Realification.ChapterA1c
import BookProof.Realification.ChapterA1d
import BookProof.Realification.ChapterA1e
import BookProof.Realification.ChapterA1f
import BookProof.Realification.ChapterA1g
import BookProof.Realification.ChapterA1h
import BookProof.Realification.ChapterA1Prop5
import BookProof.Realification.ChapterA2
import BookProof.Realification.ChapterA2b
import BookProof.Realification.ChapterA2c
import BookProof.Realification.ChapterA2d
import BookProof.Realification.ChapterA2e
import BookProof.Realification.ChapterSchurFiniteDim
import BookProof.Realification.ChapterSchurFiniteDimensional
import BookProof.Realification.ChapterSchurFullFiniteDim
import BookProof.Realification.ChapterSchurIrreducible
import BookProof.Realification.ChapterSchurRepresentation
import BookProof.Realification.ChapterSchurTrichotomy
import BookProof.Realification.Complexification
import BookProof.InducedSystems.ChapterHilbertSumIntertwine
import BookProof.InducedSystems.ChapterL2FibreSum
import BookProof.InducedSystems.ChapterMackeyCocycle
import BookProof.InducedSystems.ChapterMackeyConverse
import BookProof.InducedSystems.ChapterMackeyGeneralBase
import BookProof.InducedSystems.ChapterMackeyImprimitivity
import BookProof.InducedSystems.ChapterMackeyInducedSystem
import BookProof.InducedSystems.ChapterMackeyQuasiInvariant
import BookProof.InducedSystems.ChapterMackeyQuasiInvariantSigma
import BookProof.InducedSystems.ChapterMackeyTranslation
import BookProof.InducedSystems.ChapterOrthogonalSums
import BookProof.InducedSystems.ChapterPvmCyclicDecomposition
import BookProof.InducedSystems.ChapterPvmCyclicUnitary
import BookProof.InducedSystems.ChapterPvmFibreInducedSystem
import BookProof.InducedSystems.ChapterPvmInducedSystem
import BookProof.InducedSystems.ChapterPvmMeasure
import BookProof.InducedSystems.ChapterPvmScalarMeasure
import BookProof.InducedSystems.ChapterWignerSymmetry
import BookProof.InducedSystems.ChapterWignerSymmetryInfinite
import BookProof.InducedSystems.ChapterWignerSymmetryUniqueness
import BookProof.ReflectionPositivity.BlockCommute
import BookProof.ReflectionPositivity.ChainPartition
import BookProof.ReflectionPositivity.ChapterMehlerKernelSemigroup
import BookProof.ReflectionPositivity.ChapterMehlerSliceReflectionPositivity
import BookProof.ReflectionPositivity.ChapterMehlerTransitionDensity
import BookProof.ReflectionPositivity.FeynmanKac
import BookProof.ReflectionPositivity.GFFNormalization
import BookProof.ReflectionPositivity.HaarReference
import BookProof.ReflectionPositivity.HalfSpaceAlgebra
import BookProof.ReflectionPositivity.HalfSpaceSplit
import BookProof.ReflectionPositivity.Involution
import BookProof.ReflectionPositivity.LatticeFreeField
import BookProof.ReflectionPositivity.Proof
import BookProof.ReflectionPositivity.QuadraticWick
import BookProof.ReflectionPositivity.WilsonLattice
import BookProof.ReflectionPositivity.WilsonLinkLattice
import BookProof.ReflectionPositivity.WilsonPartition
import BookProof.ReflectionPositivity.WilsonPastClass
-- The Navier-Stokes, quantum-gravity and Standard-Model sectors (all 76, 54
-- and 74 tracked top-level modules).  Gated as sectors because the work order
-- treats them as tracks: "the NS row is green" should mean these were measured.
import BookProof.Ns.ChapterNavierStokesAffineBlockEsa
import BookProof.Ns.ChapterNavierStokesAffineFiberEsa
import BookProof.Ns.ChapterNavierStokesBilinearEsa
import BookProof.Ns.ChapterNavierStokesCanonicalVector
import BookProof.Ns.ChapterNavierStokesCarleman
import BookProof.Ns.ChapterNavierStokesCauchy
import BookProof.Ns.ChapterNavierStokesDeficiency
import BookProof.Ns.ChapterNavierStokesDifferentialL2
import BookProof.Ns.ChapterNavierStokesDiffFarisLavine
import BookProof.Ns.ChapterNavierStokesDiffHashimoto
import BookProof.Ns.ChapterNavierStokesEsa
import BookProof.Ns.ChapterNavierStokesEsaConsolidation
import BookProof.Ns.ChapterNavierStokesEulerian
import BookProof.Ns.ChapterNavierStokesFarisLavineLift
import BookProof.Ns.ChapterNavierStokesFiberGap
import BookProof.Ns.ChapterNavierStokesFlow
import BookProof.Ns.ChapterNavierStokesFockCanonical
import BookProof.Ns.ChapterNavierStokesFockContinuum
import BookProof.Ns.ChapterNavierStokesFockEsa
import BookProof.Ns.ChapterNavierStokesFockFarisLavine
import BookProof.Ns.ChapterNavierStokesFockLagrangian
import BookProof.Ns.ChapterNavierStokesFockManyMode
import BookProof.Ns.ChapterNavierStokesFockParcels
import BookProof.Ns.ChapterNavierStokesFockSpace
import BookProof.Ns.ChapterNavierStokesFullEsa
import BookProof.Ns.ChapterNavierStokesFullEulerianFock
import BookProof.Ns.ChapterNavierStokesFullLagrangianFock
import BookProof.Ns.ChapterNavierStokesGaugeY
import BookProof.Ns.ChapterNavierStokesGaugeY2
import BookProof.Ns.ChapterNavierStokesHashimoto
import BookProof.Ns.ChapterNavierStokesHermiteCanonical
import BookProof.Ns.ChapterNavierStokesHermiteFarisLavine
import BookProof.Ns.ChapterNavierStokesIkebeKato
import BookProof.Ns.ChapterNavierStokesLagrangianCanonical
import BookProof.Ns.ChapterNavierStokesLagrangianEsa
import BookProof.Ns.ChapterNavierStokesLagrangianKatoRellich
import BookProof.Ns.ChapterNavierStokesMomentumEsa
import BookProof.Ns.ChapterNavierStokesMomentumPerturbation
import BookProof.Ns.ChapterNavierStokesSecondQuant
import BookProof.Ns.ChapterNavierStokesShiftHamiltonian
import BookProof.Ns.ChapterNavierStokesSignedShift
import BookProof.Ns.ChapterNavierStokesSignFlip
import BookProof.Ns.ChapterNavierStokesThreeComponent
import BookProof.Ns.ChapterNsBrstDerivativeGauge
import BookProof.Ns.ChapterNsComparisonEsa
import BookProof.Ns.ChapterNsCutoffUniformity
import BookProof.Ns.ChapterNsEnergySurjectivityObstruction
import BookProof.Ns.ChapterNsFieldMomentumInverse
import BookProof.Ns.ChapterNsFourierElimination
import BookProof.Ns.ChapterNsFullLagrangianFockEsa
import BookProof.Ns.ChapterNsGradDomCoercive
import BookProof.Ns.ChapterNsKoopman
import BookProof.Ns.ChapterNsKoopman.Part1
import BookProof.Ns.ChapterNsKoopman.Part2
import BookProof.Ns.ChapterNsLagrangianComparisonEsa
import BookProof.Ns.ChapterNsLagrangianDetConvolution
import BookProof.Ns.ChapterNsLagrangianDetFarisLavine
import BookProof.Ns.ChapterNsLagrangianFourierElimination
import BookProof.Ns.ChapterNsLagrangianOuterFockEsa
import BookProof.Ns.ChapterNsLinearKoopmanEsa
import BookProof.Ns.ChapterNsNonlinearFarisLavine
import BookProof.Ns.ChapterNsOneBodyDGamma
import BookProof.Ns.ChapterNsOuterFockFarisLavine
import BookProof.Ns.ChapterNsOuterFockSingleTime
import BookProof.Ns.ChapterNsPartialFourier
import BookProof.Ns.ChapterNsReducedCoreEsa
import BookProof.Ns.ChapterNsScalarFourier
import BookProof.Ns.ChapterNsScalarVectorCurry
import BookProof.Ns.ChapterNsSpatialMomentumMultiplier
import BookProof.Ns.ChapterNsSymmetricSector
import BookProof.Ns.ChapterNsTimeIndependentFlow
import BookProof.Ns.ChapterNsVolDomExpansion
import BookProof.Ns.ChapterNsVolDomMuLagrangian
import BookProof.Ns.ChapterNsVolDomMuRepair
import BookProof.Ns.ChapterNsVolDomReconstruction
import BookProof.Ns.ChapterNsVolDomShear
import BookProof.Qg.ChapterQg3DCrossTermEsa
import BookProof.Qg.ChapterQg3DDensityEsa
import BookProof.Qg.ChapterQg3DGaugeEsa
import BookProof.Qg.ChapterQg3DGaugeFarisLavine
import BookProof.Qg.ChapterQgAssembledFlatTransfer
import BookProof.Qg.ChapterQgAssembledTransfer
import BookProof.Qg.ChapterQgBrstCompleted
import BookProof.Qg.ChapterQgBrstDerivativeGauge
import BookProof.Qg.ChapterQgContinuumModeInstance
import BookProof.Qg.ChapterQgCouplingDGammaSum
import BookProof.Qg.ChapterQgDerivativeRealization
import BookProof.Qg.ChapterQgFlatContinuumEsa
import BookProof.Qg.ChapterQgFourierElimination
import BookProof.Qg.ChapterQgFullEliminated
import BookProof.Qg.ChapterQgHermiteCore
import BookProof.Qg.ChapterQgHermiteFriedrichs
import BookProof.Qg.ChapterQgHermiteOscillatorEsa
import BookProof.Qg.ChapterQgManifoldModeInstance
import BookProof.Qg.ChapterQgMultiHalfDensity
import BookProof.Qg.ChapterQgOneParticleCcEsa
import BookProof.Qg.ChapterQgOuterFockCoreFL
import BookProof.Qg.ChapterQgOuterFockEllipticFL
import BookProof.Qg.ChapterQgOuterFockEsa
import BookProof.Qg.ChapterQgOuterFockFarisLavine
import BookProof.Qg.ChapterQgOuterFockFlow
import BookProof.Qg.ChapterQgOuterFockFullFL
import BookProof.Qg.ChapterQgOuterFockInteractionFL
import BookProof.Qg.ChapterQgOuterFockOneParticle
import BookProof.Qg.ChapterQgPhysicalSectorIdentity
import BookProof.Qg.ChapterQgSymmetricSector
import BookProof.Qg.ChapterQgTimeIndependentFlow
import BookProof.Qg.ChapterQgTimeStepping
import BookProof.Qg.ChapterQgTruncationResolvent
import BookProof.Qg.ChapterQgVielbeinModeInstance
import BookProof.Qg.ChapterQgVielbeinScalaronGaugeFL
import BookProof.Qg.ChapterQgVielbeinScalaronGaugeFL.Part1
import BookProof.Qg.ChapterQgVielbeinScalaronGaugeFL.Part2
import BookProof.Qg.ChapterQuantumGravity3DGauge
import BookProof.Qg.ChapterQuantumGravityBrstCharge
import BookProof.Qg.ChapterQuantumGravityDensitized
import BookProof.Qg.ChapterQuantumGravityFock
import BookProof.Qg.ChapterQuantumGravityHalfDensity
import BookProof.Qg.ChapterScalaronCoreEsa
import BookProof.Qg.ChapterScalaronDensitizedTransfer
import BookProof.Qg.ChapterScalaronEdge
import BookProof.Qg.ChapterScalaronFiberFL
import BookProof.Qg.ChapterScalaronFockEsa
import BookProof.Qg.ChapterScalaronFockGapChain
import BookProof.Qg.ChapterScalaronHermiteEsa
import BookProof.Qg.ChapterScalaronNotQuadratic
import BookProof.Qg.ChapterScalaronOuterFockFL
import BookProof.Qg.ChapterScalaronWallEsa
import BookProof.Qg.ChapterStarobinskyPotential
import BookProof.Qg.ChapterVielbeinFiberFock
import BookProof.Sm.ChapterElectroweakFieldStrength
import BookProof.Sm.ChapterParity
import BookProof.Sm.ChapterParityChirality
import BookProof.Sm.ChapterParityCustodial
import BookProof.Sm.ChapterParityHiggs
import BookProof.Sm.ChapterParityHypercharge
import BookProof.Sm.ChapterParityQL
import BookProof.Sm.ChapterParitySU2
import BookProof.Sm.ChapterParitySU3
import BookProof.Sm.ChapterParityZ4
import BookProof.Sm.ChapterSmBghostFormula
import BookProof.Sm.ChapterSmBrstGhost
import BookProof.Sm.ChapterSmBrstQuotient
import BookProof.Sm.ChapterSmCarAlgebra
import BookProof.Sm.ChapterSmCarContinuum
import BookProof.Sm.ChapterSmComparison
import BookProof.Sm.ChapterSmComparisonEsa
import BookProof.Sm.ChapterSmComparisonFull
import BookProof.Sm.ChapterSmCrossTermHessian
import BookProof.Sm.ChapterSmDegenerateDoubletConstant
import BookProof.Sm.ChapterSmDegenerateDoubletSharp
import BookProof.Sm.ChapterSmDiracSpinor
import BookProof.Sm.ChapterSmDiracYukawa
import BookProof.Sm.ChapterSmFarisLavine
import BookProof.Sm.ChapterSmFieldStrengthSplit
import BookProof.Sm.ChapterSmFockBasisNormalised
import BookProof.Sm.ChapterSmFockEsa
import BookProof.Sm.ChapterSmFormDomainComparison
import BookProof.Sm.ChapterSmFreeModeExclusion
import BookProof.Sm.ChapterSmFullCommFormBlock
import BookProof.Sm.ChapterSmFullCommFormBlockGeneral
import BookProof.Sm.ChapterSmFullCommFormBlockHermitian
import BookProof.Sm.ChapterSmFullCommFormBlockP1
import BookProof.Sm.ChapterSmFullCommFormBlockP1OpNorm
import BookProof.Sm.ChapterSmFullCommFormBlockP1Schur
import BookProof.Sm.ChapterSmFullCommFormBlockYukawaMixing
import BookProof.Sm.ChapterSmFullCommFormDiagonal
import BookProof.Sm.ChapterSmFullComparisonEsa
import BookProof.Sm.ChapterSmFullCoupledCore
import BookProof.Sm.ChapterSmFullEnclosure
import BookProof.Sm.ChapterSmFullFamilyBounds
import BookProof.Sm.ChapterSmFullMatterHamiltonian
import BookProof.Sm.ChapterSmFullNormalFormBounds
import BookProof.Sm.ChapterSmFullYukawaCoeffs
import BookProof.Sm.ChapterSmFullYukawaData
import BookProof.Sm.ChapterSmGaugeConnection
import BookProof.Sm.ChapterSmGaugeRepresentation
import BookProof.Sm.ChapterSmGaussWeightedIbp
import BookProof.Sm.ChapterSmGradDomStructural
import BookProof.Sm.ChapterSmGradDomTransfer
import BookProof.Sm.ChapterSmGradInterpolation
import BookProof.Sm.ChapterSmGradTable
import BookProof.Sm.ChapterSmHamiltonian
import BookProof.Sm.ChapterSmHarmonicReverseEstimate
import BookProof.Sm.ChapterSmIndexGhostDerivation
import BookProof.Sm.ChapterSmIndexGhostFock
import BookProof.Sm.ChapterSmIndexGhostQuartet
import BookProof.Sm.ChapterSmIndexGhostRemainder
import BookProof.Sm.ChapterSmIndexGhostSectors
import BookProof.Sm.ChapterSmKineticElliptic
import BookProof.Sm.ChapterSmKineticGarding
import BookProof.Sm.ChapterSmMatterRepresentation
import BookProof.Sm.ChapterSmOneParticle
import BookProof.Sm.ChapterSmOuterFock
import BookProof.Sm.ChapterSmP1BlockStructure
import BookProof.Sm.ChapterSmPhysicalData
import BookProof.Sm.ChapterSmPhysicalReductionEsa
import BookProof.Sm.ChapterSmQuadraticWeightLemmas
import BookProof.Sm.ChapterSmQuartet
import BookProof.Sm.ChapterSmQuarticUncertainty
import BookProof.Sm.ChapterSmReverseEllipticQuartic
import BookProof.Sm.ChapterSmReverseEllipticResidual
import BookProof.Sm.ChapterSmSectorFormDomain
import BookProof.Sm.ChapterSmYukawaCoupling
-- Waves S0–S6 of `pcnl.md` (target, prior refresh, SWA, PAC-Bayes, distillation,
-- return stability, correlated-MC error):
import BookProof.MCMC.SatisficingTarget
import BookProof.MCMC.PriorRefreshDoeblin
import BookProof.MCMC.GaussianProductGap
import BookProof.MCMC.IntraBasinSWA
import BookProof.MCMC.PacBayesBasin
import BookProof.MCMC.PosteriorDistillation
import BookProof.MCMC.PolicyDistillationReturn
import BookProof.MCMC.PredictiveErrorFromGap
import BookProof.MCMC.ApproximateKernelError
-- The `BookProof.Phi4` scalar-field chapters (all 17 tracked top-level
-- modules).  Gated as a sector: the packet-family certificate is the last of
-- them and it imports the packet form, so leaving the rest out would have
-- measured the top of the Phi4 chain while the chain itself stayed unmeasured.
import BookProof.Phi4.ChapterScalarEnergy
import BookProof.Phi4.ChapterScalarFourierIntegral
import BookProof.Phi4.ChapterScalarJet
import BookProof.Phi4.ChapterScalarMehler
import BookProof.Phi4.ChapterScalarMomentum
import BookProof.Phi4.ChapterScalarMomentumGap
import BookProof.Phi4.ChapterScalarMomOrbit
import BookProof.Phi4.ChapterScalarMomRankTwo
import BookProof.Phi4.ChapterScalarOuter
import BookProof.Phi4.ChapterScalarPacketFamily
import BookProof.Phi4.ChapterScalarPacketForm
import BookProof.Phi4.ChapterScalarRankTwo
import BookProof.Phi4.ChapterScalarRankTwoOrbit
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Phi4.ChapterScalarSirk
import BookProof.Phi4.ChapterScalarTwoSite
import BookProof.Phi4.ChapterScalarWindows
-- The `BookProof.Qym` Yang-Mills chapters (all 54 tracked top-level modules;
-- `ChapterYangMillsOuterFockFL` imports its `Part1`/`Part2` itself).  These
-- were previously outside the cone: only the magnetic packet was gated, so a
-- `sorry` or a foreign axiom in any other Qym chapter reached `BookProof`
-- without this gate noticing.
import BookProof.Qym.ChapterShiftedVacuumEquivalence
import BookProof.Qym.ChapterYangMillsAbelianEsa
import BookProof.Qym.ChapterYangMillsAbelianFockEsa
import BookProof.Qym.ChapterYangMillsAbelianNoGap
import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsCertificateSeam
import BookProof.Qym.ChapterYangMillsCoreBasisGates
import BookProof.Qym.ChapterYangMillsFieldStrengthSplit
import BookProof.Qym.ChapterYangMillsFockFriedrichs
import BookProof.Qym.ChapterYangMillsFockGapChain
import BookProof.Qym.ChapterYangMillsFriedrichs
import BookProof.Qym.ChapterYangMillsFriedrichsLimit
import BookProof.Qym.ChapterYangMillsGaussBosonic
import BookProof.Qym.ChapterYangMillsGaussCasimir
import BookProof.Qym.ChapterYangMillsGaussClosure
import BookProof.Qym.ChapterYangMillsGaussFlow
import BookProof.Qym.ChapterYangMillsGaussForm
import BookProof.Qym.ChapterYangMillsGaussFormComplex
import BookProof.Qym.ChapterYangMillsGaussFormReal
import BookProof.Qym.ChapterYangMillsGaussGenerator
import BookProof.Qym.ChapterYangMillsGaussHamiltonianClosure
import BookProof.Qym.ChapterYangMillsGaussHamiltonianDomain
import BookProof.Qym.ChapterYangMillsGaussParity
import BookProof.Qym.ChapterYangMillsGaussRotationFlow
import BookProof.Qym.ChapterYangMillsGaussSkew
import BookProof.Qym.ChapterYangMillsGaussSkewAdjoint
import BookProof.Qym.ChapterYangMillsGaussSkewAdjointDomain
import BookProof.Qym.ChapterYangMillsGhostSector
import BookProof.Qym.ChapterYangMillsHermite
import BookProof.Qym.ChapterYangMillsHermiteAnalytic
import BookProof.Qym.ChapterYangMillsHermiteSpectrum
import BookProof.Qym.ChapterYangMillsIdxDBound
import BookProof.Qym.ChapterYangMillsMagneticPacket
import BookProof.Qym.ChapterYangMillsMehlerBridge
import BookProof.Qym.ChapterYangMillsMehlerLp
import BookProof.Qym.ChapterYangMillsMehlerProduct
import BookProof.Qym.ChapterYangMillsNonAbelianEsa
import BookProof.Qym.ChapterYangMillsOuterFockFL
import BookProof.Qym.ChapterYangMillsPacketCharge
import BookProof.Qym.ChapterYangMillsPacketFloor
import BookProof.Qym.ChapterYangMillsPolyAnnulus
import BookProof.Qym.ChapterYangMillsPolyBasis
import BookProof.Qym.ChapterYangMillsPolyCore
import BookProof.Qym.ChapterYangMillsPolyCutoff
import BookProof.Qym.ChapterYangMillsPolyGraphNorm
import BookProof.Qym.ChapterYangMillsPolyLpNorm
import BookProof.Qym.ChapterYangMillsPolySelfAdjoint
import BookProof.Qym.ChapterYangMillsPolyTail
import BookProof.Qym.ChapterYangMillsQuarticCoeff
import BookProof.Qym.ChapterYangMillsQuarticEntry
import BookProof.Qym.ChapterYangMillsQuarticGateRefutation
import BookProof.Qym.ChapterYangMillsResolventBudget
import BookProof.Qym.ChapterYangMillsSingleSlotRow
import BookProof.Qym.ChapterYangMillsSoftDirections
import BookProof.Qym.ChapterYangMillsSU3
import BookProof.Qym.ChapterYangMillsWeightedGates
import BookProof.HarmonicAnalysis.ChapterBesselHarmonic
import BookProof.HarmonicAnalysis.ChapterLaplacianProduct
import BookProof.HarmonicAnalysis.ChapterLegendrePolynomial
import BookProof.HarmonicAnalysis.ChapterNote68AllModes
import BookProof.HarmonicAnalysis.ChapterRadialLaplacian
import BookProof.HarmonicAnalysis.ChapterSolidHarmonic
import BookProof.HarmonicAnalysis.ChapterSolidHarmonicTools
import BookProof.HarmonicAnalysis.ChapterSphericalBessel
import BookProof.HarmonicAnalysis.ChapterSphericalBesselODE
import BookProof.HarmonicAnalysis.ChapterSphericalPlancherel
import BookProof.GravityAlgebra.ChapterGravityGenInverse
import BookProof.GravityAlgebra.ChapterGravityInvMetric
import BookProof.GravityAlgebra.ChapterGravityMetric
import BookProof.GravityAlgebra.ChapterGravityPolymomentum
import BookProof.GravityAlgebra.ChapterGravityProjDirectSum
import BookProof.GravityAlgebra.ChapterGravityProjector
import BookProof.GravityAlgebra.ChapterGravityRankSplit
import BookProof.GravityAlgebra.ChapterGravitySplit
import BookProof.GravityAlgebra.ChapterGravityTimeProj
import BookProof.OSReconstruction.ChapterBridgeGapInvariance
import BookProof.OSReconstruction.ChapterContinuousTimeWeight
import BookProof.OSReconstruction.ChapterDisplacedMehlerMean
import BookProof.OSReconstruction.ChapterDuhamelEstimate
import BookProof.OSReconstruction.ChapterEquivalenceNoGap
import BookProof.OSReconstruction.ChapterFinitePathMeasure
import BookProof.OSReconstruction.ChapterGaussianSourceExpectation
import BookProof.OSReconstruction.ChapterGeneratorTransport
import BookProof.OSReconstruction.ChapterMehlerTrajMeasure
import BookProof.OSReconstruction.ChapterOuterSemigroupFactorization
import BookProof.OSReconstruction.ChapterOverlapCollapse
import BookProof.OSReconstruction.ChapterPairingCount
import BookProof.OSReconstruction.ChapterPathMeasureInduction
import BookProof.OSReconstruction.ChapterPathMeasureMarginal
import BookProof.OSReconstruction.ChapterStrangOperator
import BookProof.OSReconstruction.ChapterStrangPotentialWeight
import BookProof.OSReconstruction.ChapterStrangWeightedSliceRP
import BookProof.OSReconstruction.ChapterSymmetrizedGaussianMean
import BookProof.OSReconstruction.ChapterThreeSlicePathMeasure
import BookProof.OSReconstruction.ChapterTrotterProduct
import BookProof.OSReconstruction.ChapterTrotterStrong
import BookProof.OSReconstruction.ChapterTwoSlicePathMeasure
import BookProof.OSReconstruction.ChapterWeightedPathMeasure
import BookProof.OSReconstruction.Clustering
import BookProof.OSReconstruction.ContinuumManifest
import BookProof.OSReconstruction.ContinuumPrior
import BookProof.OSReconstruction.EuclideanMehlerCalibration
import BookProof.OSReconstruction.EuclideanMomentHierarchy
import BookProof.OSReconstruction.FiniteVolumeGibbsBridge
import BookProof.OSReconstruction.FockIntertwining
import BookProof.OSReconstruction.GaussianBlockCoarseDensity
import BookProof.OSReconstruction.GaussianChainScales
import BookProof.OSReconstruction.GaussianMehlerControl
import BookProof.OSReconstruction.GaussianMehlerCylinderRP
import BookProof.OSReconstruction.GaussianMoments
import BookProof.OSReconstruction.Generator
import BookProof.OSReconstruction.GeneratorClosed
import BookProof.OSReconstruction.HalfSpaceChainBandCovariance
import BookProof.OSReconstruction.HalfSpaceChainBandHSNorm
import BookProof.OSReconstruction.HalfSpaceChainBandReflectionPositivity
import BookProof.OSReconstruction.HalfSpaceChainCovariance
import BookProof.OSReconstruction.HalfSpaceComplex
import BookProof.OSReconstruction.HalfSpaceCovariancePushforward
import BookProof.OSReconstruction.HalfSpaceCovariantReflectionPositivity
import BookProof.OSReconstruction.HalfSpaceCovStateCovariance
import BookProof.OSReconstruction.HalfSpaceDiscreteSemigroup
import BookProof.OSReconstruction.HalfSpaceExpIdentification
import BookProof.OSReconstruction.HalfSpaceExponential
import BookProof.OSReconstruction.HalfSpaceFlowMatrixElement
import BookProof.OSReconstruction.HalfSpaceFreeState
import BookProof.OSReconstruction.HalfSpaceGenerator
import BookProof.OSReconstruction.HalfSpaceHilbert
import BookProof.OSReconstruction.HalfSpaceInfiniteBandedCovariance
import BookProof.OSReconstruction.HalfSpaceInfiniteVolumeGaussian
import BookProof.OSReconstruction.HalfSpaceInfiniteVolumePositivity
import BookProof.OSReconstruction.HalfSpaceInteractingReflectionPositivity
import BookProof.OSReconstruction.HalfSpaceLatticeShiftSemigroup
import BookProof.OSReconstruction.HalfSpaceLatticeTranslation
import BookProof.OSReconstruction.HalfSpaceMultiplierAdjoint
import BookProof.OSReconstruction.HalfSpaceState
import BookProof.OSReconstruction.HalfSpaceUnboundedExp
import BookProof.OSReconstruction.Hamiltonian
import BookProof.OSReconstruction.HilbertSpace
import BookProof.OSReconstruction.KallenLehmannModel
import BookProof.OSReconstruction.L2Multiplier
import BookProof.OSReconstruction.MomentumBasis
import BookProof.OSReconstruction.MultiplierGenerator
import BookProof.OSReconstruction.MultiplierSelfAdjoint
import BookProof.OSReconstruction.ObservablePrior
import BookProof.OSReconstruction.OneParticleBridge
import BookProof.OSReconstruction.PhysicalSpace
import BookProof.OSReconstruction.PriorRefinement
import BookProof.OSReconstruction.ReflectionKernel
import BookProof.OSReconstruction.SemigroupContinuity
import BookProof.OSReconstruction.SemigroupGenerator
import BookProof.OSReconstruction.TransferSelfAdjoint
import BookProof.OSReconstruction.TransferSemigroupRight
import BookProof.OSReconstruction.YangMillsBridge

open Lean

/-- The folders the ledger covers.  `Book.` is deliberately excluded (prose
chapters, user rule: never publish from `Book/`). -/
def gateModule (m : Name) : Bool :=
  let s := m.toString
  s.startsWith "BookProof." || s.startsWith "PnpProof." || s.startsWith "UsedRoute."
    || s.startsWith "UnusedRoute." || s.startsWith "RandomMap."

/-- The axioms a declaration may depend on.  `sorryAx` is not in the list, so a
`sorry` shows up in the ledger as a foreign axiom rather than as a separate
finding. -/
def allowedAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

run_meta do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let getMod : Name → Option Name := fun n =>
    match env.getModuleIdxFor? n with
    | some idx => modNames[idx.toNat]?
    | none => none
  -- Post-order DFS that memoizes the axiom set of *every* constant it visits,
  -- not only of the gated theorems.  The pre-2026-11-28 walk recomputed a
  -- declaration's whole cone per declaration, which was linear only because
  -- the cone was narrow: with the 51 `BookProof.Qym` chapters gated, adjacent
  -- theorems share almost their entire cone and the run went past 90 minutes
  -- (killed, no ledger written).  Each constant is expanded once here, so the
  -- total work is proportional to the size of the import cone.
  --
  -- A `let rec` inside `Id.run` trips Lean v4.28's evaluator sorry-guard
  -- (`axiom_gate.lean` carries the same note), so the stack is explicit:
  -- `(node, deps, expanded)`, where the `expanded = true` entry is pushed
  -- under its dependencies and popped only after each of them is memoized.
  let closeAll (memo0 : Std.HashMap Name (List Name)) (seeds : List Name) :
      Std.HashMap Name (List Name) := Id.run do
    let mut memo := memo0
    let mut stack : List (Name × List Name × Bool) := seeds.map fun s => (s, [], false)
    while !stack.isEmpty do
      let (u, deps, expanded) := stack.head!
      stack := stack.tail!
      if (memo.get? u).isSome then continue
      if expanded then
        let ax := deps.foldl (fun acc d => acc ++ (memo.get? d).getD []) []
        memo := memo.insert u (ax.eraseDups.mergeSort (fun a b => a.toString < b.toString))
      else
        match env.find? u with
        | some (.axiomInfo _) => memo := memo.insert u [u]
        | none => memo := memo.insert u []
        | some (.thmInfo t) =>
            let ds := t.type.getUsedConstants.toList ++ t.value.getUsedConstants.toList
            stack := ds.map (fun d => (d, [], false)) ++ (u, ds, true) :: stack
        | some (.defnInfo d) =>
            let ds := d.type.getUsedConstants.toList ++ d.value.getUsedConstants.toList
            stack := ds.map (fun d => (d, [], false)) ++ (u, ds, true) :: stack
        | some (.opaqueInfo o) =>
            let ds := o.type.getUsedConstants.toList ++ o.value.getUsedConstants.toList
            stack := ds.map (fun d => (d, [], false)) ++ (u, ds, true) :: stack
        | _ => memo := memo.insert u []
    memo
  let gated :=
    (env.constants.toList.filter fun (n, _) =>
        match getMod n with | some m => gateModule m | none => false).filter fun (_, ci) =>
      match ci with | .thmInfo _ => true | _ => false
  let acc0 : Std.HashMap Name (List Name) × List (Name × List Name) := ({}, [])
  let (_, pairs) := gated.foldl
    (fun acc nci =>
      let out := acc.2
      let n := nci.1
      let memo := closeAll acc.1 [n]
      (memo, out ++ [(n, (memo.get? n).getD [])]))
    acc0
  -- One row per declaration, name first, axioms after a tab.  A clean
  -- declaration gets an empty second field, so the file has one line per
  -- theorem regardless of its footprint and a diff is a line-for-line change.
  --
  -- Rendering is not injective: distinct internal names can print the same
  -- user name — the equation lemmas of a `match` (`pow.match_1.eq_1`) are
  -- generated per wrapper module, and a `_private` name renders as its public
  -- one.  Collisions are merged, not dropped: the row keeps the position of
  -- its first occurrence and the *union* of the closures, so deduplication
  -- can never hide an axiom that one of the colliding names depends on.
  let userOf (n : Name) : String := ((privateToUserName? n).getD n).toString
  let merged : Std.HashMap String (List Name) := pairs.foldl
    (fun m (n, ax) =>
      let un := userOf n
      m.insert un ((((m.get? un).getD []) ++ ax).eraseDups.mergeSort
        (fun a b => a.toString < b.toString)))
    {}
  let names := (pairs.map fun (n, _) => userOf n).eraseDups
  let rows := names.map fun un =>
    s!"{un}\t{",".intercalate (((merged.get? un).getD []).map (·.toString))}"
  let nDecl := names.length
  let nForeign := pairs.foldl (fun k (_, ax) => k + if ax.all allowedAxiom then 0 else 1) 0
  let body := String.intercalate "\n" rows ++ "\n"
  let target ← match ← IO.getEnv "AXIOM_LEDGER_OUT" with
    | some p => pure p
    | none => pure "evidence/axiom-ledger.tsv"
  let path : System.FilePath := target
  if let some dir := path.parent then
    IO.FS.createDirAll dir
  IO.FS.writeFile path body
  logInfo s!"LEDGER: wrote {nDecl} declarations to {path}"
  logInfo s!"LEDGER: {nForeign} with axioms outside the allowed three"
