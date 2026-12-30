-- The cheap Mathlib import for new chapters (see `BUILD_LAYOUT.md`): tactics, inner
-- product spaces, positive operators and the continuous functional calculus, in an
-- import cone about 2.5x smaller than `import Mathlib`.
import BookProof.Toolbox.Prelude
-- The abstract cores of the unbounded-operator development, extracted so that the
-- operator-theory chapters no longer drag in the Navier-Stokes / Yang-Mills /
-- Hashimoto chapters: the Faris-Lavine notions, the non-real shift, and the closure.
import BookProof.Toolbox.ChapterFarisLavineCore
import BookProof.ChapterComplexShiftCore
import BookProof.Toolbox.ChapterEsaClosureCore
import BookProof.Realification.ChapterA
import BookProof.Realification.ChapterA1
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
import BookProof.ChapterA4
import BookProof.ChapterA4b
import BookProof.Textbook.ChapterA4c
import BookProof.Textbook.ChapterA4d
import BookProof.Textbook.ChapterA5
import BookProof.Textbook.ChapterA4e
import BookProof.Textbook.ChapterA4f
import BookProof.Textbook.ChapterA4g
import BookProof.Textbook.ChapterB
import BookProof.ChapterB3
import BookProof.ChapterB3b
import BookProof.Realification.Complexification
import BookProof.Realification.ChapterA1b
import BookProof.Realification.ChapterA1Prop5
import BookProof.Realification.ChapterA1c
import BookProof.Realification.ChapterA1d
import BookProof.Realification.ChapterA1e
import BookProof.Realification.ChapterA1f
import BookProof.Realification.ChapterA1g
import BookProof.Realification.ChapterA1h
import BookProof.Realification.ChapterA2
import BookProof.Realification.ChapterA2b
import BookProof.Realification.ChapterA2c
import BookProof.Realification.ChapterA2d
import BookProof.Realification.ChapterA2e
import BookProof.ChapterC
import BookProof.ChapterD
import BookProof.ChapterE
import BookProof.Textbook.ChapterG
import BookProof.Textbook.ChapterG2
import BookProof.Textbook.ChapterB7
import BookProof.ChapterU
import BookProof.Textbook.ChapterF1
import BookProof.Textbook.ChapterF2
import BookProof.Textbook.ChapterA4h
import BookProof.Textbook.ChapterA3w
import BookProof.Textbook.ChapterA3x
import BookProof.ChapterBoseEinstein
import BookProof.Attention.ChapterThermalMaxEntropy
import BookProof.ChapterLinftyMultiplication
import BookProof.Textbook.ChapterH1
import BookProof.Textbook.ChapterH2
import BookProof.Textbook.ChapterF3
import BookProof.Textbook.ChapterF4
import BookProof.Textbook.ChapterH3
import BookProof.ChapterF5
import BookProof.ChapterF6
import BookProof.Textbook.ChapterH4
import BookProof.ChapterF7
import BookProof.Textbook.ChapterB4
import BookProof.ChapterEntropy
import BookProof.ChapterE2
import BookProof.ChapterE3
import BookProof.ChapterE4
import BookProof.Reconstruction.ChapterReconstruct
import BookProof.ChapterClassicalLimit
import BookProof.ChapterJointUnitary
import BookProof.ChapterHolomorphic
-- The distributional (Weyl-lemma) form of the "Holomorphic fields" remark: a radial
-- mollifier on `ℂ` with the disc mean value property, and the theorem that a locally
-- integrable function satisfying the Cauchy–Riemann equations weakly agrees a.e. with
-- an analytic function.
import BookProof.ChapterRadialMollifier
import BookProof.Toolbox.ChapterWeylCauchyRiemann
import BookProof.ChapterNavierStokes
import BookProof.Ns.ChapterNavierStokesFlow
import BookProof.Ns.ChapterNavierStokesCauchy
import BookProof.Ns.ChapterNavierStokesEsa
import BookProof.Ns.ChapterNavierStokesDeficiency
import BookProof.Toolbox.ChapterFarisLavine
import BookProof.Toolbox.ChapterKatoRellichDeficiency
import BookProof.Toolbox.ChapterKatoRellichRelative
import BookProof.ChapterStrichartzWave
import BookProof.ChapterWaveBoundedPotential
import BookProof.ChapterWaveUnboundedPotential
import BookProof.ChapterHarmonicOscillatorEsa
import BookProof.Ns.ChapterNavierStokesFullEsa
import BookProof.Ns.ChapterNavierStokesLagrangianEsa
import BookProof.Ns.ChapterNavierStokesLagrangianKatoRellich
import BookProof.Ns.ChapterNavierStokesFockSpace
import BookProof.Ns.ChapterNavierStokesFockEsa
import BookProof.Ns.ChapterNavierStokesFockContinuum
import BookProof.Ns.ChapterNavierStokesFockLagrangian
import BookProof.Ns.ChapterNavierStokesFockParcels
import BookProof.Ns.ChapterNavierStokesSecondQuant
import BookProof.Ns.ChapterNavierStokesFarisLavineLift
import BookProof.Ns.ChapterNavierStokesFockFarisLavine
import BookProof.Ns.ChapterNavierStokesIkebeKato
import BookProof.Ns.ChapterNavierStokesMomentumEsa
import BookProof.Ns.ChapterNavierStokesMomentumPerturbation
import BookProof.Ns.ChapterNavierStokesHermiteFarisLavine
import BookProof.Ns.ChapterNavierStokesBilinearEsa
import BookProof.Ns.ChapterNavierStokesAffineFiberEsa
import BookProof.Ns.ChapterNavierStokesAffineBlockEsa
-- The sign-flip unitary `x_n ↦ (−1)ⁿ x_n`: essential self-adjointness is a
-- unitary invariant, so the affine fiber and block Hamiltonians are essentially
-- self-adjoint for a fiber constant of *arbitrary* sign, not only `c ≥ 0`.
import BookProof.Ns.ChapterNavierStokesSignFlip
-- Hopping Hamiltonians with signed, non-monotone amplitudes, and the finite
-- family instrument built from them.
import BookProof.Ns.ChapterNavierStokesSignedShift
-- The three coupled velocity components at one fiber: `H = ∑ᵢ ½(πᵢ Vᵢ + Vᵢ πᵢ)`
-- with `Vᵢ(u) = ∑ₖ A_{ik} uₖ + cᵢ` for an arbitrary real matrix `A` and vector `c`.
import BookProof.Ns.ChapterNavierStokesThreeComponent
-- The same fiber Hamiltonian written canonically: ladder operators on the three-mode
-- Hermite core, the canonical pairs `uᵢ = (aᵢ + aᵢ†)/√2`, `πᵢ = i(aᵢ† - aᵢ)/√2` with the
-- full CCR, and the identification `∑ᵢ ½(πᵢ Vᵢ + Vᵢ πᵢ) = velH A c`.
import BookProof.Ns.ChapterNavierStokesCanonicalVector
-- The product Hermite orthonormal basis of `L²(ℝᵈ)`: the normalized Gauss-polynomial
-- functions `ψ_α`, their orthonormality and completeness, and the ladder relations
-- `a†ψ_α = √(α_i+1)ψ_{α+e}`, `aψ_α = √α_i ψ_{α−e}` at the level of polynomials.
import BookProof.Toolbox.ChapterHermiteProductBasis
-- The differential realization of the same fiber Hamiltonian on `L²(du₁du₂du₃)`:
-- `πᵢ = −i ∂/∂uᵢ` as a genuine derivative, `uᵢ` as a genuine multiplication operator,
-- the unitary transport from the three-mode sequence space, and essential
-- self-adjointness of `∑ᵢ ½(πᵢ Vᵢ + Vᵢ πᵢ)` on the Hermite core of `L²(ℝ³)`.
import BookProof.Ns.ChapterNavierStokesDifferentialL2
-- Essential self-adjointness selects a unique self-adjoint operator: the closure
-- of the graph, its uniqueness, and the positivity-free Hashimoto/SIRK selection.
import BookProof.Toolbox.ChapterEsaClosure
-- A self-adjoint operator has no proper symmetric extension, in `LinearPMap` form: if `A ≤ B`,
-- `A` self-adjoint and `B` symmetric then `A = B`.  Consequence used by S0: identifying the
-- polynomial core with the closure of `gaussOp` needs only `polyOp ≤ gaussOp.closure`, i.e. one
-- graph-norm approximation, because the polynomial core is already self-adjoint.
import BookProof.Toolbox.ChapterSelfAdjointMaximal
-- The reusable diagonal criterion behind S0: an operator acting on an orthonormal Hilbert basis
-- by real eigenvalues is symmetric on the span (`inner_comm_of_diag`), and if it is closable its
-- adjoint is contained in the closure (`adjoint_le_closure_of_diag`), so the closure is
-- self-adjoint (`isSelfAdjoint_closure_of_diag` / `isSelfAdjoint_closure_diagOp`). No `±i` test
-- and no hypotheses beyond symmetry and a dense diagonal basis (`…_symm`, where closability is
-- derived): `Qym/ChapterYangMillsPolySelfAdjoint` is the instance.
import BookProof.Toolbox.ChapterDiagonalSelfAdjoint
-- Uniqueness of the closure of a symmetric operator, core-independence of the
-- closure and of the adjoint, and uniqueness of the `A* A-bar` factorization
-- (up to a partial isometry; strictly, for a positive self-adjoint factor).
import BookProof.ChapterClosureUniqueness
-- The identity `(A^2)_F = A* A-bar`: for a densely defined symmetric operator
-- with invariant domain, the composite of the adjoint with the closure is the
-- unique self-adjoint extension of `A^2` supported in the form domain, i.e. the
-- Friedrichs extension of the square.
import BookProof.Toolbox.ChapterFriedrichsSquareFactorization
-- von Neumann's core theorem for that factorization: `1 + A* A-bar` has a
-- contractive everywhere-defined inverse, its domain is dense, and that domain
-- is a core of the closure `A-bar`.
import BookProof.ChapterVonNeumannCore
-- The unbounded polar decomposition: the positive square root `|A-bar| = (A* A-bar)^(1/2)`
-- built from the bounded functional calculus of the resolvent, and `A-bar = U |A-bar|`.
import BookProof.ChapterUnboundedPolar
-- The polar decomposition as a genuine partial isometry `U : F -> F`, with `U* U` the
-- projection onto the closure of the range of `|A-bar|`, and its uniqueness.
import BookProof.ChapterPolarPartialIsometry
-- Uniqueness of the non-negative self-adjoint square root: `|A-bar|` is *the* square root
-- of `A* A-bar`, proved with the bounded functional calculus of the resolvent alone.
import BookProof.ChapterPositiveSquareRootUnique
-- Every non-negative self-adjoint linear relation has a unique non-negative self-adjoint
-- square root; `|A-bar|` is the instance belonging to `A* A-bar`.
import BookProof.ChapterNonnegSquareRoot
-- The resolvent family `(T + a)^(-1)` of a non-negative self-adjoint linear relation:
-- the first resolvent identity, positivity, `a (T + a)^(-1) -> 1` strongly, and the
-- Yosida approximation `T_a = a (1 - a (T + a)^(-1))` converging to `T` on its domain.
import BookProof.ChapterNonnegResolvent
-- The resolvent correspondence: `T |-> (1 + T)^(-1)` is a bijection from the
-- non-negative self-adjoint linear relations onto the positive contractions.
import BookProof.Toolbox.ChapterResolventCorrespondence
-- The unitary group `e^(-itT)` generated by a non-negative self-adjoint linear relation:
-- built from the Yosida approximation, with the group law, unitarity, strong continuity
-- and the Schrodinger equation on the domain.
import BookProof.ChapterNonnegUnitaryGroup
-- The contraction semigroup `e^(-tT)` generated by the same non-negative self-adjoint
-- linear relation: the bounded exponential `e^(-tA)` with its contraction bound and
-- Cauchy estimate, then the Yosida limit, with the semigroup law, self-adjointness,
-- the rate of convergence on the domain and strong continuity at `0`.
import BookProof.ChapterNonnegSemigroup
-- The generator of that semigroup: positivity `0 <= e^(-tT)`, strong continuity in `t`
-- along the whole orbit, commutation with the resolvent (hence invariance of the domain
-- of `T`), and the differential equation `d/dt e^(-tT)h = -e^(-tT)k` in difference
-- quotient form for `(h, k)` in `T`.
import BookProof.ChapterNonnegSemigroupGenerator
-- The bridge to the Hashimoto/SIRK layer: the resolvent `(T + g)^(-1)` of a non-negative
-- self-adjoint relation *is* the Hashimoto shift-invert of its operator part, and the
-- shift-invert determines the unitary group.
import BookProof.ChapterRelationShiftInvert
-- The Hashimoto/SIRK shift-invert limit selects the Navier-Stokes generator.
import BookProof.Ns.ChapterNavierStokesHashimoto
import BookProof.Ns.ChapterNavierStokesHermiteCanonical
import BookProof.Ns.ChapterNavierStokesShiftHamiltonian
import BookProof.Ns.ChapterNavierStokesFockManyMode
import BookProof.Ns.ChapterNavierStokesFockCanonical
import BookProof.Ns.ChapterNavierStokesEulerian
import BookProof.Ns.ChapterNavierStokesGaugeY
import BookProof.Ns.ChapterNavierStokesGaugeY2
import BookProof.ChapterGaugeFixing
import BookProof.Qg.ChapterQuantumGravityDensitized
import BookProof.Qg.ChapterQuantumGravityHalfDensity
import BookProof.Qym.ChapterYangMillsFriedrichs
import BookProof.Qym.ChapterYangMillsFriedrichsLimit
import BookProof.Toolbox.ChapterHermiteGalerkinFriedrichs
import BookProof.Toolbox.ChapterHermiteFunctions
import BookProof.ChapterStrichartzHermiteQG
import BookProof.ChapterSpinStatistics
import BookProof.ChapterMajoranaFourier
import BookProof.ChapterMajoranaProp61
import BookProof.ChapterMajoranaProp74
import BookProof.ChapterMajoranaProp76
import BookProof.Sm.ChapterParity
import BookProof.ChapterCPTHamiltonian
import BookProof.HarmonicAnalysis.ChapterSphericalBessel
-- Note 68: the spherical Bessel equation for every `l`, the three-term recurrence,
-- and `jₗ(p r)` as an eigenfunction of the radial Laplacian with eigenvalue `p²`.
import BookProof.HarmonicAnalysis.ChapterSphericalBesselODE
-- The Laplacian of a radial function and the `s`-wave form of Note 68.
import BookProof.HarmonicAnalysis.ChapterRadialLaplacian
-- Note 68, angular half: the generator of rotations has eigenvalue `μ` on `e^{iμφ}`.
import BookProof.ChapterAngularMomentum
-- The Laplacian product rule, and Note 68 in the sector of angular momentum `l`.
import BookProof.HarmonicAnalysis.ChapterLaplacianProduct
import BookProof.HarmonicAnalysis.ChapterBesselHarmonic
import BookProof.ChapterNoLebesgue
import BookProof.ChapterNoUniformCountable
import BookProof.ChapterCountablePartition
import BookProof.ChapterBijectionProbability
import BookProof.ChapterMeasurementLLN
import BookProof.GravityAlgebra.ChapterGravityProjector
import BookProof.GravityAlgebra.ChapterGravityMetric
import BookProof.GravityAlgebra.ChapterGravityTimeProj
import BookProof.GravityAlgebra.ChapterGravityInvMetric
import BookProof.GravityAlgebra.ChapterGravitySplit
import BookProof.GravityAlgebra.ChapterGravityGenInverse
import BookProof.ChapterGravityIrrep
import BookProof.ChapterLorentzTranslation
import BookProof.ChapterSuperBracket
import BookProof.Lorentz.ChapterLorentzGroup
import BookProof.Lorentz.ChapterLorentzOrthochronous
import BookProof.Lorentz.ChapterLorentzDecomp
import BookProof.ChapterDoubleSlit
import BookProof.Pauli.ChapterPauliLorentz
import BookProof.Pauli.ChapterPauliSU2
import BookProof.ChapterPinOmega
import BookProof.ChapterPinDoubleCover
import BookProof.ChapterLorentzRealRep
import BookProof.ChapterLorentzRealRepSum
import BookProof.ChapterLorentzRealRepFull
import BookProof.ChapterLorentzRealRepDirect
import BookProof.ChapterLittleGroup
-- Wigner's little-group classification in the `SL(2,ℂ)` model: the massive little group
-- is `SU(2)`, the lightlike one is the `SE(2)` double cover, and the mass shells are
-- single orbits (Definition 78 / Proposition 79 made concrete).
-- Weyl's complete reducibility theorem for the Lie algebra `sl(2,ℂ)`, proved by the
-- Casimir argument (Note 23).
import BookProof.WeylSL2.ChapterWeylSL2Algebra
-- Weyl's complete reducibility theorem for the group `SL(2,ℂ)`: every finite-dimensional
-- representation exponentiating an `sl₂`-triple is completely reducible; the defining
-- representation on `ℂ²` is exhibited as an instance of the hypothesis.
import BookProof.WeylSL2.ChapterWeylSL2Group
-- The sl₂-triple itself is derived from the group law: only unipotence of the two
-- one-parameter subgroups is assumed.
import BookProof.WeylSL2.ChapterWeylSL2Unipotent
import BookProof.WignerOrbit.ChapterWignerLittleGroup
-- The orbit side of Wigner's classification: positive semidefiniteness of the matrix of a
-- future momentum, invariance of the sign of the energy, the completeness of the pair
-- (Minkowski square, sign of the energy) as orbit invariants of the future cone, and the
-- little groups of the zero momentum and of the spacelike reference momentum.
import BookProof.WignerOrbit.ChapterWignerLittleGroupOrbits
import BookProof.InducedSystems.ChapterOrthogonalSums
import BookProof.WignerOrbit.ChapterWignerOrbitClassification
-- Mackey's imprimitivity theorem (Note 33 / Note 84) proved in the transitive discrete
-- case: a system of imprimitivity over a finite transitive base is unitarily equivalent
-- to the system induced from the stabilizer representation on the fibre.
import BookProof.InducedSystems.ChapterMackeyImprimitivity
-- The converse half of Mackey's theorem, completing the one-to-one correspondence of
-- Note 84: every unitary representation of the stabilizer induces a genuine system of
-- imprimitivity on the space of fibre-valued fields, whose own fibre representation is
-- the one it was induced from.
import BookProof.InducedSystems.ChapterMackeyInducedSystem
import BookProof.InducedSystems.ChapterMackeyGeneralBase
-- Wigner's symmetry theorem: a map of a complex Hilbert space with a finite orthonormal
-- basis preserving all transition probabilities is, up to a vector-dependent phase, a
-- single unitary or a single antiunitary operator.
import BookProof.InducedSystems.ChapterWignerSymmetry
import BookProof.InducedSystems.ChapterWignerSymmetryInfinite
-- The uniqueness clause of Wigner's theorem ("defined up to a complex phase"): the
-- implementing unitary, resp. antiunitary, is unique up to one global phase, and the two
-- alternatives exclude each other as soon as the space has two orthonormal vectors.
import BookProof.InducedSystems.ChapterWignerSymmetryUniqueness
import BookProof.ChapterIPin
import BookProof.ChapterSE2
import BookProof.ChapterLocalization
import BookProof.ChapterCPTParity
import BookProof.ChapterCPTPT
import BookProof.Sm.ChapterParityQL
import BookProof.Sm.ChapterParityHiggs
import BookProof.Sm.ChapterParitySU2
import BookProof.Sm.ChapterParityCustodial
import BookProof.Sm.ChapterParityChirality
import BookProof.ChapterParityMajoranaQuant
import BookProof.Sm.ChapterParityHypercharge
import BookProof.Sm.ChapterParityZ4
import BookProof.Bell.ChapterBell
import BookProof.Bell.ChapterTsirelson
import BookProof.Causality.ChapterInverseTransform
import BookProof.Reconstruction.ChapterDeterministic
import BookProof.Reconstruction.ChapterTimeTranslation
import BookProof.ChapterIrreversible
import BookProof.ChapterIrreversibleDynamics
import BookProof.ChapterTrajectory
import BookProof.ChapterWeakValue
import BookProof.ChapterContinuityUnitary
import BookProof.ChapterContinuityUnitaryInfinite
import BookProof.ChapterBornMeasure
import BookProof.ChapterUnboundedPosition
import BookProof.ChapterUnitaryTransport
import BookProof.Causality.ChapterCausality
import BookProof.ChapterMassGap
import BookProof.ChapterLocalOperators
import BookProof.ChapterQuadraticOrdering
import BookProof.ChapterGhostField
import BookProof.Qym.ChapterYangMillsSU3
import BookProof.ChapterYangMillsBianchi
import BookProof.FieldStrength.ChapterYangMillsFieldStrength
import BookProof.ChapterMajoranaClifford
import BookProof.ChapterBRSTNilpotent
import BookProof.Toolbox.ChapterWeylHamiltonian
import BookProof.FieldStrength.ChapterFreeEMField
import BookProof.ChapterBosonicCCR
import BookProof.Sm.ChapterElectroweakFieldStrength
import BookProof.ChapterGleason2D
import BookProof.ChapterQuantizationWeyl
import BookProof.ChapterKernelBound
import BookProof.Reconstruction.ChapterMarkovEntropy
import BookProof.PauliGrover.ChapterConditional
import BookProof.PauliGrover.ChapterPauliGrover
import BookProof.ChapterBayesInference
import BookProof.Conservative.ChapterConservative
import BookProof.Conservative.ChapterSymmetryRep
import BookProof.ChapterGleasonPureMixed
import BookProof.ChapterCollapseDiagonal
import BookProof.Density.ChapterDensitySpectral
import BookProof.ChapterEulerStochastic
import BookProof.ChapterEulerNState
import BookProof.ChapterEulerComplexQuat
import BookProof.ChapterEulerDensityMatrix
import BookProof.ChapterEulerGenericDensity
import BookProof.ChapterEulerCountableChain
import BookProof.ChapterSternGerlach
import BookProof.ChapterFreeFieldGaussian
import BookProof.ChapterFreeFieldSphere
import BookProof.ChapterFreeFieldSphereSupport
import BookProof.ChapterFreeFieldSphereFixpoint
import BookProof.ChapterBornPhaseFiber
import BookProof.ChapterFreeFieldBorn
import BookProof.ChapterFreeFieldBornSurj
import BookProof.ChapterFreeFieldBornCont
import BookProof.ChapterFreeFieldBornGauge
import BookProof.ChapterFreeFieldBornQuotient
import BookProof.ChapterFreeFieldBornSectionBij
import BookProof.ChapterFreeFieldBornHomeo
import BookProof.ChapterFreeFieldBornSignGauge
import BookProof.ChapterFreeFieldBornSignFiber
import BookProof.ChapterFreeFieldBornSignAction
import BookProof.ChapterFreeFieldBornSignHom
import BookProof.ChapterFreeFieldBornSignMatrix
import BookProof.ChapterFreeFieldBornSignOrientation
import BookProof.ChapterFreeFieldBornSignOrientationCard
import BookProof.ChapterFreeFieldBornSignOrientationKernel
import BookProof.ChapterFreeFieldBornSignOrientationSubgroup
import BookProof.ChapterFreeFieldBornSignOrientationQuotient
import BookProof.ChapterFreeFieldBornSignRepresentation
import BookProof.ChapterFreeFieldBornFiberCard
import BookProof.ChapterFreeFieldBornFiberCardGeneral
import BookProof.ChapterFreeFieldBornFiberTwo
import BookProof.ChapterFreeFieldBornFiberBounds
import BookProof.ChapterFreeFieldBornFiberDeterministic
import BookProof.ChapterFreeFieldBornFiberInterior
import BookProof.ChapterFreeFieldBornFiberSpectrum
import BookProof.ChapterFreeFieldBornFiberStabilizer
import BookProof.ChapterPriorDependence
import BookProof.ChapterPriorOdds
import BookProof.ChapterNoBestPrior
import BookProof.ChapterUniformPrior
import BookProof.ChapterUniformPriorPosterior
import BookProof.ChapterMAPNull
import BookProof.ChapterConsciousnessNullMeasure
import BookProof.ChapterMaxEntropy
import BookProof.Attention.ChapterDeepLearningSampling
import BookProof.Attention.ChapterDeepLearningEnsemble
import BookProof.ChapterDutchBook
import BookProof.ChapterSequentialBayes
import BookProof.Attention.ChapterDeepLearningMAP
import BookProof.ChapterProbabilityClockStochastic
import BookProof.ChapterTotalVariance
import BookProof.RoadmapAudit.ChapterRoadmapAudit
import BookProof.RandomMap2Audit
import BookProof.ChapterSelectingEvents
import BookProof.ChapterBaryonAsymmetry
import BookProof.Sm.ChapterParitySU3
import BookProof.ChapterFreeFieldConstraint
import BookProof.ChapterConservativeDiagonal
import BookProof.ChapterGellMann
import BookProof.ChapterHierarchicalBayesComposition
import BookProof.ChapterHierarchicalBayes
import BookProof.ChapterFiniteBayesHierarchy
import BookProof.ChapterOdeComplexification
-- The unitary time-evolution of `ẋ = x²` (book.tex Equations 1–4): the Möbius flow,
-- its one-parameter group of probability-preserving operators, and its generator `-iH`.
import BookProof.Ode.ChapterOdeUnitaryFlow
-- The Whittaker–Shannon sampling theorem, quoted by the ODE chapter: the interpolation
-- formula for a band-limited signal and the uniqueness of a signal with given samples.
import BookProof.ChapterShannonSampling
-- The same chapter's conclusion: a wave-function with a band-limited chart transform is
-- determined by its values at the discrete points `xₙ = -T/n`.
import BookProof.Ode.ChapterOdeSampling
-- The sampling theorem for genuinely band-limited functions of the line: a continuous
-- integrable function whose Fourier transform vanishes outside the band is the sinc series
-- built from its samples at `n/T` (the Paley–Wiener side of the sampling theorem).
import BookProof.ChapterPaleyWienerSampling
-- Weyl's unitarian trick for a compact group: every invariant subspace of a
-- finite-dimensional continuous representation has an invariant complement (Haar averaging).
import BookProof.ChapterCompactCompleteReducibility
-- An energy bound on the initial condition makes the trajectory Lipschitz in time, so the
-- time-derivative of the wave-function cannot diverge (book.tex, ODE chapter).
import BookProof.EnergyBand.ChapterEnergyBoundedEvolution
-- The local velocity constraint is a null set for the joint Gaussian law of position and
-- velocity (book.tex, "Balancing discretization and locality").
import BookProof.ChapterLocalityConstraintNull
-- Symmetries as irreversible processes: a non-deterministic symmetry acting on a
-- deterministic ensemble strictly raises the entropy after the collapse (book.tex).
import BookProof.Reconstruction.ChapterSymmetryEntropy
-- The canonical commutation relations admit no bounded (or finite-dimensional)
-- realization, and a constrained null momentum contradicts them (book.tex, Timepiece).
import BookProof.ChapterCcrNoBounded
-- A time-dependent evolution becomes a one-parameter group in a larger space: the
-- autonomization of a non-autonomous vector field and the Howland evolution group.
import BookProof.ChapterHowlandAutonomization
import BookProof.Definability.ChapterRieszFischer
import BookProof.Definability.ChapterPaFreeCompletion
import BookProof.Definability.ChapterDefinabilityFragment
import BookProof.Qg.ChapterScalaronEdge
import BookProof.Qg.ChapterVielbeinFiberFock
import BookProof.Qed.ChapterQedFockGapChain
import BookProof.Ns.ChapterNavierStokesFiberGap

import BookProof.ChapterFiniteArithmeticPrior
import BookProof.Definability.ChapterCountableDefinability
import BookProof.ChapterProbabilityInterface

-- Wave (August 2026): coordinate Solovay–Kopperman substrate and cross-dimensional
-- embedding, kernel transport, and the average/maximal error norms.
import BookProof.Toolbox.Substrate
import BookProof.ChapterSolovay
import BookProof.ChapterSolovayCoordinates
import BookProof.ChapterMehlerOrthogonalInvariance
import BookProof.ChapterMehlerUniqueness
import BookProof.ChapterAtomicDecomposition
import BookProof.ChapterAbelianVonNeumannFinite
import BookProof.ChapterMixedPrior
import BookProof.ChapterSolovayCrossDim
import BookProof.ChapterKopperman
import BookProof.Textbook.ChapterG3
import BookProof.ChapterKernelTransport
import BookProof.ChapterErrorNorms
import BookProof.GravityAlgebra.ChapterGravityProjDirectSum
import BookProof.Realification.ChapterSchurFiniteDim
import BookProof.ChapterGammaCommutant

-- Wave (August 2026): the new chapter `Book/CoherentState.lean` — the coherent-state
-- overlap, Softmax as the Born rule, the attention output as an expectation value,
-- and the provable statistical core of the temperature identity.
import BookProof.Attention.ChapterCoherentOverlap
import BookProof.Attention.ChapterCoherentOverlapComplex
import BookProof.Attention.ChapterSoftmaxBorn
import BookProof.ChapterObservableExpectation
import BookProof.ChapterObservableOperator
import BookProof.Attention.ChapterCoherentTemperature
import BookProof.Attention.ChapterCoherentOccupation
import BookProof.Attention.ChapterSoftmaxSharpness
import BookProof.Attention.ChapterCoherentGeometry
import BookProof.Attention.ChapterSoftmaxOrder
import BookProof.Attention.ChapterAttentionEntropy

-- Wave (August 2026): Priority 4 of `PLAN_LEAN_SPECIALIST_UNPROVED.md` — the
-- concrete-model discharge of the Pauli fundamental theorem's `EXTERNAL` flag:
-- the commutant of the fixed 4×4 Majorana/Dirac γ-matrices is exactly the scalars.
import BookProof.ChapterPauliCommutant

-- Wave (August 2026): Priority 5.1 of `PLAN_LEAN_SPECIALIST_UNPROVED.md` — the
-- probabilistic reading of the density-matrix spectral decomposition (diagonal =
-- marginal, unitary = doubly stochastic conditional).
import BookProof.Density.ChapterDensityMarginalConditional

-- Wave (August 2026): the finite (type I_n) case of the abelian von Neumann
-- classification, replacing the `True` placeholder in `ChapterSelectingEvents`.
import BookProof.ChapterAbelianDiagonal
import BookProof.ChapterAbelianDiagonalCountable
import BookProof.GravityAlgebra.ChapterGravityRankSplit
import BookProof.Definability.ChapterEll2Separable

-- Wave (August 2026, third pass of `PLAN_LEAN_SPECIALIST_UNPROVED.md`):
-- Schur's lemma in its full commutant form in finite dimensions, and Weyl's
-- unitarian trick (complete reducibility of unitary representations).
import BookProof.Realification.ChapterSchurFullFiniteDim
import BookProof.ChapterUnitaryCompleteReducibility

-- Wave (September 2026): Schur's lemma for an irreducible *normal* system on an
-- arbitrary complex Hilbert space, through the continuous functional calculus —
-- this removes the finite-dimensionality restriction and turns the `EXTERNAL`
-- hypotheses `IsSchurFull` / `IsSchurUnitary` of Chapter A.2 into theorems.
import BookProof.Realification.ChapterSchurIrreducible

-- Wave (September 2026): the two named corollaries of that theorem — Lemma 28
-- (Schur for unitary representations) and Lemma 34 (Schur for systems of
-- imprimitivity, without Mackey's theorem).
import BookProof.Realification.ChapterSchurRepresentation

-- Wave (September 2026): Note 36, **Pauli's fundamental theorem of the γ-matrices**,
-- proved from the Clifford relations and the concrete Majorana model; this discharges
-- the last `EXTERNAL` hypothesis of §A.3 (`PauliFundamental`).
import BookProof.ChapterPauliFundamental

-- Wave (September 2026): the two families of consequences of the results above —
-- Prop 46 (the Pin(3,1) → O(1,3) covering) and the §A.2 ℝ/ℂ/ℍ trichotomy —
-- restated with no external hypothesis.
import BookProof.ChapterPauliConsequences
import BookProof.Realification.ChapterSchurTrichotomy

-- Wave (August 2026): goal A.4 of the book's Proof-Plans appendix — the spectral
-- energy bound and the resulting absence of a finite-time singularity.
import BookProof.ChapterSpectralEnergyBound
import BookProof.ChapterMaschkeFiniteGroup

-- Wave (2026-08-09, `PLAN_LEAN_SPECIALIST_COHERENT.md` Part F): the finite
-- algebraic core of the coherent-state temperature identity (F.4) and the mixed
-- (atomic ⊕ diffuse) class of the abelian von Neumann list (F.5).
import BookProof.ChapterThermalTemperatureCore
import BookProof.ChapterAbelianMixture

-- Wave (2026-08-09, Part F.1-F.3): the QFM dimensional-reduction thread — the
-- inversion-free Krylov shortcut, the Krylov projection as a spectral low-pass
-- filter, and the offline compilation of Tomographic Subspace Recovery.
import BookProof.Textbook.ChapterH5
import BookProof.Textbook.ChapterH6
import BookProof.Textbook.ChapterF8

-- Wave (2026-08-09, Part G): the shared analytic core, promoted out of
-- `PnpProof/` so that it depends only on Mathlib.  These modules are already
-- pulled in transitively; the explicit imports record them as part of the
-- library's public surface.
import BookProof.Toolbox.PhysMeasureBasis
import BookProof.Toolbox.PhysFunctionalAnalysis
import BookProof.Toolbox.PhysHSGaussian
import BookProof.EuclideanFock4D.CoreBasis
import BookProof.EuclideanFock4D.MehlerMeasure
import BookProof.BalabanRG.MultiscaleSpace
import BookProof.BalabanRG.BlockOperator
import BookProof.BalabanRG.Convergence
import BookProof.ReflectionPositivity.Involution
import BookProof.ReflectionPositivity.HalfSpaceAlgebra
import BookProof.ReflectionPositivity.Proof
import BookProof.ReflectionPositivity.BlockCommute
import BookProof.ReflectionPositivity.QuadraticWick
import BookProof.ReflectionPositivity.FeynmanKac
import BookProof.ReflectionPositivity.LatticeFreeField
import BookProof.OSReconstruction.PhysicalSpace
import BookProof.OSReconstruction.Hamiltonian

-- Interpretation contract (2026-11-08): physical QYM/QED/QG/NS all use H = dΓ(h),
-- creation left and outer annihilation right. Inner interactions are retained inside h.
-- QG means R² vielbein/TEGR with exact exponential and interactions; scalaron fibers
-- and densitized/metric charts require separate transfer proofs. NS encloses positive H_sp;
-- its signed KvN generator is a comparison/dynamics track. Spatial-derivative convolution
-- belongs to NS/QG only. HΩ = 0 is structural; ground status needs h ≥ 0, and an outer-vacuum
-- gap needs an absolute positive inner bound. h + cI lifts to H + c N_out, changing the model.
-- Statistical Hermite ladders and physical outer ladders need an explicit intertwiner.

-- Wave (`cftproof.md` Phase 5): conditional Euclidean clustering at mass `m` is transfer
-- operator at rate `m` off the vacuum, and `O(4)` invariance turns temporal decay into spatial.
import BookProof.OSReconstruction.Clustering
import BookProof.OSReconstruction.HilbertSpace
import BookProof.OSReconstruction.Generator
import BookProof.OSReconstruction.KallenLehmannModel
import BookProof.OSReconstruction.GeneratorClosed
import BookProof.OSReconstruction.TransferSelfAdjoint
import BookProof.OSReconstruction.SemigroupContinuity
import BookProof.OSReconstruction.TransferSemigroupRight
import BookProof.OSReconstruction.SemigroupGenerator
import BookProof.OSReconstruction.L2Multiplier
import BookProof.OSReconstruction.MultiplierGenerator
import BookProof.OSReconstruction.MultiplierSelfAdjoint
import BookProof.OSReconstruction.ReflectionKernel
import BookProof.OSReconstruction.MomentumBasis
import BookProof.OSReconstruction.GaussianMoments
-- C3j: counting recursion for pairings, from the constant-weight Wick recursion.
import BookProof.OSReconstruction.ChapterPairingCount
-- H2: the bounded Euclidean Lie–Trotter product formula, with its telescoping rate.
import BookProof.OSReconstruction.ChapterTrotterProduct
-- H2/H3: the strong (Chernoff) product formula for contraction semigroups, and the
-- Strang-weighted N-slice reflection-positivity lift.
import BookProof.OSReconstruction.ChapterTrotterStrong
-- H2 of `cftproof.md`: the symmetric Strang step `e^{-εa/2} e^{-εb} e^{-εa/2}`, its
-- `O(ε²)` operator error, and the Chernoff instantiation of the sliced product.
import BookProof.OSReconstruction.ChapterStrangOperator
import BookProof.OSReconstruction.ChapterStrangWeightedSliceRP
import BookProof.OSReconstruction.YangMillsBridge
import BookProof.OSReconstruction.FockIntertwining
-- B2 on the one-particle sector: a concrete `OsFockBridge` whose `U` is constructed, not assumed
-- (the point-evaluation state, whose OS Hilbert space is the one-particle line) — `cftproof.md` E4.
import BookProof.OSReconstruction.OneParticleBridge
-- The same bridge for a state that is *not* a character: a two-state finite-volume Gibbs state,
-- whose OS Hilbert space is constructed to be `ℝ²` and whose transfer semigroup is intertwined.
import BookProof.OSReconstruction.FiniteVolumeGibbsBridge
-- Half-space OS reconstruction (`cftproof.md` E3): the quotient of `𝔄₊` by the null space of
-- the half-space OS form, its vacuum, and the forward transfer semigroup on its completion.
import BookProof.OSReconstruction.HalfSpaceState
import BookProof.OSReconstruction.HalfSpaceHilbert
import BookProof.OSReconstruction.HalfSpaceGenerator
import BookProof.OSReconstruction.HalfSpaceFreeState
import BookProof.OSReconstruction.HalfSpaceComplex
-- B0 (observable/prior dictionary) and B1 at a finite regulator, with the explicit unproved
-- continuum estimate (`cftproof.md`, "Next local deliverable").
import BookProof.OSReconstruction.ObservablePrior
-- B0's remaining clauses: conditional probability at a spatial point, refinement consistency
-- and the infinite-information representation (`cftproof.md`, same deliverable).
import BookProof.OSReconstruction.PriorRefinement
-- The continuum half of B0: a genuine probability measure on the information space, the dictionary
-- in integral form, refinement invariance (pushforward) and exhaustion convergence.
import BookProof.OSReconstruction.ContinuumPrior
-- C0 of `cftproof.md`: the physical-object manifest, the `h + cI -> H + c N_out` identity, and
-- the negative controls (shifted constant, dropped interaction, solver budget vs. cutoff, and an
-- archive adapter on a foreign family or mismatched bases) — `ContinuumManifest`.
import BookProof.OSReconstruction.ContinuumManifest
-- C1 of `cftproof.md`: the finite-cutoff massive 4D Gaussian control in Mehler coordinates —
-- the normalized product Gaussian cylinder law, its one-mode characteristic functional and smeared
-- second moments, reflection-invariant Euclidean covariance, reflected-covariance positivity on
-- half-space tests, the positive-covariance-but-negative-reflected-form control, and cutoff
-- consistency of the cylinder laws (`GaussianMehlerControl`).
import BookProof.OSReconstruction.GaussianMehlerControl
-- C1, all-degree lift: the boundary-conditioned kernel form of the two-slice C1 covariance, a
-- normalized shared-shift state, reflection positivity for every bounded cylinder observable
-- (and, under OS integrability, every polynomial cylinder), the slice coordinates with the
-- reflection swapping them, and the variance identity matching the C1 covariance
-- (`GaussianMehlerCylinderRP`).
import BookProof.OSReconstruction.GaussianMehlerCylinderRP
-- C2, first slice: the regulator-level Euclidean moment hierarchy — `e^{-tK}` and its semigroup,
-- ordered words and their extension convention, normalization of the reference vector, two-point
-- positivity at coincident times, and a free one-mode correlation that is nonzero with
-- nontrivial time dependence (`EuclideanMomentHierarchy`).
import BookProof.OSReconstruction.EuclideanMomentHierarchy
-- C2 ↔ C1: the free one-mode regulator, calibrated against the Mehler slice covariance.
import BookProof.OSReconstruction.EuclideanMehlerCalibration
-- C3a, first slice: the exact coarse-graining step of a reference Gaussian — the coarse density is
-- `E[|Psi|² | G]`, not `|E[Psi | G]|²`, and the two differ by exactly the conditional variance
-- (`GaussianBlockCoarseDensity`).
import BookProof.OSReconstruction.GaussianBlockCoarseDensity
-- C3d, first slice: the same step iterated `n` times — the running mean `c^n d y`, the
-- accumulated covariance `K_{n+1} = 1 + c² K_n` in closed form, and the `n`-uniform bound
-- `K_n ≤ 1/(1 − c²)` that keeps the small-field domain (`GaussianChainScales`).
import BookProof.OSReconstruction.GaussianChainScales
-- C7, form level: the interacting generator as the Friedrichs extension of the free core plus a
-- polymer-bounded perturbation `‖V_N‖ ≤ C r^N` — the core form, the extension at every scale with
-- form bound `−(C r^N)`, the vanishing form defect, and the C7 resolvent shape
-- (`PolymerFriedrichs`).
import BookProof.OSReconstruction.PolymerFriedrichs
-- C8, concrete witnesses: the acceptance diagram as a predicate and its two instantiations — the
-- multiplier model, with the C7 resolvent and the generator `A = −H` on the resolvent range, and
-- the unconditional one-particle sector of the point-evaluation state (`MultiplierC8`).
import BookProof.OSReconstruction.MultiplierC8
-- C9: the separation of the flow gap from existence and uniqueness, on the corpus's own
-- `FlowGap`/`C8Diagram` objects — gap ⇒ convergence to a unique limit, and identity-flow
-- counterexamples for both converses (`C9Separation`).
import BookProof.OSReconstruction.C9Separation
-- C7's operator leg: the second resolvent identity for shift-inverts on a common domain, the
-- Neumann resolvent `S (1 + B_N S)⁻¹` of the polymer perturbation, its norm-resolvent convergence
-- `‖S'_N − S‖ → 0` at the polymer rate, and its identification with the polymer Friedrichs
-- resolvent on the common core (`PolymerResolvent`).
import BookProof.OSReconstruction.PolymerResolvent
-- Kato–Rellich form-domain stability beyond the bounded case: a form-relative perturbation with
-- relative bound `a < 1` keeps the free form domain, with the two-sided constant
-- `√(1 − a) ≤ ‖x‖_Q/‖x‖_P ≤ √(1 + a + b + c)` (`RelativeBoundFormDomain`).
import BookProof.OSReconstruction.RelativeBoundFormDomain
-- C9, model side: the multiplier Hamiltonian has a gap `δ` whenever its density is bounded below
-- by `δ` — resolvent norm `(λ + δ)⁻¹`, flow rate `e^{−δτ}`, and the same rate on the OS transfer
-- (`MultiplierGap`).
import BookProof.OSReconstruction.MultiplierGap
-- C9, regulator side: cofinal subsequences of a convergent family see the same limit, the
-- multiplier flow's limit is time-regulator independent, and the tent data are
-- schedule-independent on physical grades with a directed family of schedules
-- (`OSRegulatorIndependence`).
import BookProof.OSReconstruction.OSRegulatorIndependence
-- C9, uniqueness side: clustering pins the invariant vacuum — a centred observable fixed by the
-- Euclidean flow has zero OS norm, two invariant observables differ by a radical element, and a
-- second invariant vector of positive norm excludes clustering at every positive rate
-- (`PhaseUniqueness`).
import BookProof.OSReconstruction.PhaseUniqueness
-- U0's interchange guard: an inner excitation mass is not the absolute outer-vacuum gap, and a
-- shift of the inner Hamiltonian moves the vacuum by `0` and a one-particle energy by `c` — it is
-- `c N_out`, not `c I` (`UVIRGuard`).
import BookProof.OSReconstruction.UVIRGuard
import BookProof.MCMC.GeometricErgodicity

-- Wave (`pcnl.md` packet T0, the first review gate): the contract on Mathlib's actual `Kernel`
-- API — the integral action `P f x = ∫ f d(κ x)`, `P 1 = 1` from `IsMarkovKernel`, the
-- pointwise Jensen estimate `‖P f x‖² ≤ P (‖f‖²) x` for every Markov kernel, and the
-- prior-refresh benchmark `Kernel.const α π` with its invariant law, reversibility,
-- `L²(π)` contraction, mean preservation and bilinear adjoint pairing.
import BookProof.MCMC.KernelContract

-- Wave (`pcnl.md` packet T0, deliverable `GaussianKernelBridge.lean`): the concrete Gaussian pCN
-- proposal kernel `x' = ρ x + s ξ` on `ℝ`, its state measure, the joint representation, prior
-- invariance for `ρ² + s² = 1`, and the joint-symmetry reduction of reversibility.
import BookProof.MCMC.GaussianKernelBridge

-- Wave (`pcnl.md` packet T1, deliverable `GaussianARBenchmark.lean`): the affine Gaussian AR
-- chain's exact stationary law `N(c/(1-a), σ/(1-a²))`, the degree-1 and degree-2 Hermite
-- eigenvalue identities `a`, `a²`, the linear-cell bias `b(1+ρ)/2` with its `β²` rate, the
-- unstable cell, and mini-batch noise inflation.
import BookProof.MCMC.GaussianARBenchmark

-- Wave (`pcnl.md` packets T0/P1): detailed balance of the Gaussian proposal.  The joint law of
-- one Mehler step has Lebesgue density `(2π s)⁻¹ exp(-(x² - 2ρxy + y²)/(2s²))`, symmetric in
-- `x ↔ y`; hence the joint is swap-invariant and the kernel is reversible for `ρ² + s² = 1`.
import BookProof.MCMC.GaussianReversibility

-- Wave (`pcnl.md` packet T1, `aⁿ` layer): the affine Gaussian chain's semigroup law, its
-- `n`-step iterate with multiplier `aⁿ`, the `n`-step mean, and the exact transient bias
-- `E[xₙ] - m = aⁿ (x - m)`.  Also records why the general Mehler eigenvalue `aⁿ` reduces to
-- Stein's lemma for polynomials.
import BookProof.MCMC.GaussianARIterated

-- Wave (`pcnl.md` packet T1, Stein prerequisites): polynomial-times-Gaussian integrability
-- (natural powers, absent from the pinned Mathlib) and the Hermite derivative recurrence
-- `Heₙ₊₁' = (n+1) Heₙ` over `ℤ[X]`.  These are the two analytic inputs the general Mehler
-- eigenvalue `aⁿ` still needs, beyond the IBP step itself.
import BookProof.MCMC.GaussianStein

-- Wave (`pcnl.md` packet T1, Stein's lemma): the IBP core against `exp(-b z²)`, shifted
-- polynomial-times-Gaussian integrability, and Stein's lemma
-- `∫ y, (y - m) p y ∂N(m,v) = v ∫ y, p' y ∂N(m,v)` against `gaussianReal`.
import BookProof.MCMC.GaussianSteinLemma

-- Wave (`pcnl.md` packet T1, the `aⁿ` Mehler eigenvalue): polynomial integrability against a
-- Gaussian measure, the probabilists' Hermite polynomials over `ℝ`, the Stein/Mehler recursion
-- and `∫ y, Heₙ(y) ∂N(a u, 1 - a²) = aⁿ Heₙ(u)` — closing `GaussianARBenchmark`'s degree-`n`
-- boundary.
import BookProof.MCMC.MehlerEigenvalueReal

-- Wave (`pcnl.md` packet T1, affine kernel): standardising change of variables for
-- `gaussianReal` and the `aⁿ` Mehler eigenvalue of `gaussianARKernel a c σ` at arbitrary
-- innovation variance: `∫ Heₙ((y-m)/s) ∂κ x = aⁿ Heₙ((x-m)/s)`.
import BookProof.MCMC.MehlerEigenvalueAffine

-- Wave (`pcnl.md` packet T0, `Lp` descent): the kernel action on almost-everywhere classes —
-- representative independence `f =ᵐ[π] g → Pf = Pg` under `κ x ≪ π`, plus additivity and
-- homogeneity of the action.
import BookProof.MCMC.LpDescent

-- Wave (`pcnl.md` packet T0, `Lp` operator through the joint measure): the first/second
-- marginals of `π ⊗ₘ κ`, the a.e. existence of the pointwise action `x ↦ ∫ f ∂(κ x)` (the gap
-- `KernelContract` and `LpDescent` both record), and the `L²` contraction with a.e. hypotheses.
import BookProof.MCMC.LpMarkovOperator

-- Wave (`pcnl.md` packet T0, pCN instantiation): the state measures as `gaussianReal (ρ x) s²`,
-- their absolute continuity in `π`, and `MemLp`/`eLpNorm` contraction for the pCN proposal with
-- no integrability hypothesis at the state measures left open.
import BookProof.MCMC.GaussianPCNL2

-- Wave (`pcnl.md` packet T0, `Lp` packaging): the Markov action as a `ContinuousLinearMap` on
-- `Lp ℂ 2 π` with norm at most one (`markovOpLp`), and its pCN instantiation (`gaussianPCNOp`).
import BookProof.MCMC.LpKernelOperator

-- Wave (`pcnl.md` packets T0/T1, spectrum and degenerate proposal): the pCN Hermite eigenrelation
-- `P Hen = ρⁿ Hen` (kernel level and `Lp` level), and the `s = 0` Dirac proposal as an isometry.
import BookProof.MCMC.GaussianPCNSpectrum

-- Wave (`pcnl.md` packet T1, eigenbasis): the Hermite classes are dense in `L²(π)` — completeness
-- via the corpus Hermite-function basis, the Gaussian moment lemma and the degree induction.
import BookProof.MCMC.GaussianPCNCompleteness

-- Wave (`pcnl.md` packet T1, spectral gap): the normalised Hermite classes as a `HilbertBasis` of
-- `L²(π)`, the diagonalisation `P f = ∑' n, (⟨eₙ,f⟩ ρⁿ) eₙ`, `‖Pᵏ f‖ ≤ |ρ|ᵏ‖f‖` on the whole
-- mean-zero subspace, Parseval, self-adjointness of `P`, the `L²` convergence rate of the chain
-- (`Pᵏ f → ⟨e₀,f⟩ e₀`), the converse spectral statement (every nonzero eigenvalue is a `ρⁿ`),
-- positivity of `P` for `ρ ≥ 0` via the diagonalised quadratic form, and the total-variation rate
-- obtained by composing with `ConvergenceTheorem.tvDist_le_half_l2`; then the a.e. transport
-- `Pᵐ f =ᵐ` the `m`-fold kernel action (so the densities of the iterates are constructed rather
-- than assumed), `0` in the spectrum as a limit point of the eigenvalues `ρⁿ` (and not an
-- eigenvalue when `ρ ≠ 0`), the Hermite coefficients packaged as an explicit spectral measure
-- with the spectral theorem `∫ t dμ_f = Re ⟨P f, f⟩`, the bounded functional calculus
-- `φ ↦ φ(P)` with `∫ φ dμ_f = Re ⟨φ(P) f, f⟩` (hence all moments `∫ tᵐ dμ_f = Re ⟨Pᵐ f, f⟩`),
-- the density positivity that turns the TV estimate into an unconditional statement for
-- sup-norm-bounded data, and the identification of the spectrum as the closure of the eigenvalue
-- set (with the uniformly bounded Hermite-diagonal operators used to exhibit the inverse of
-- `λ • 1 − P`), the resolvent bounded by `(infDist λ {ρⁿ})⁻¹`, compactness of `P` as a norm limit
-- of its finite-rank eigenvalue truncations, and the resulting compact-operator shape of the
-- spectrum for `|ρ| < 1` (exactly `{0} ∪ {ρⁿ}`, countable, spectral radius `1`, every nonzero
-- spectral point isolated, `0` the only accumulation point), the resolvent norm identity
-- `‖(λ - P)⁻¹‖ = (infDist λ {ρⁿ})⁻¹` with the resolvent self-adjoint at real parameters, the
-- resolvent equation `R(λ) - R(μ) = (μ - λ) R(λ) R(μ)`, and the Neumann series at infinity
-- `R(λ) = ∑ₙ (λ ^ (n + 1))⁻¹ Pⁿ` for `1 < ‖λ‖`.
import BookProof.MCMC.GaussianPCNGap

-- Wave (`pcnl.md` packet T0, joint-measure conditional expectation): the identification
-- `(π ⊗ₘ κ)[f ∘ snd | comap Prod.fst] =ᵐ fun z => ∫ y, f y ∂(κ z.1)`, with the integrability
-- and `comap`-measurability layer it needs.
import BookProof.MCMC.MarkovOperatorCondExp

-- Wave (`pcnl.md` Milestone 5): the Born-to-variation step that `GeometricErgodicity` records as
-- its boundary — `‖ν − π‖_TV ≤ ½‖dν/dπ − 1‖_{L²}` — plus the resulting geometric convergence
-- in total variation (`pcnl_mcmc_geometric_convergence`).
import BookProof.MCMC.ConvergenceTheorem

-- Wave (`pcnl.md` Module 1 output → Modules 4–5): the unadjusted pCN step's spectrum `λ_n = ρ^n`
-- is dimension-free, so its gap is too, and that gap feeds the geometric-ergodicity bound.
import BookProof.MCMC.UnadjustedPCNGap

-- Wave (`pcnl.md` Module 3): ladder operators on the core, and the drift as a finite-band
-- hopping matrix with step amplitudes bounded by `√(N+1)` on the degree-`N` sector.
import BookProof.MCMC.FockLangevinOperator

-- Wave (`pcnl.md` §2.2, `FockLangevinOperator` §16–§17): the coefficient map that reads the
-- architecture's weight-space bound `M_ε = 2K/ε` off the ε-normalized potential
-- (`linCoeff`, `linPart`, `gradCoeffBound_epsProj`), closing §16's last reading gap.
import BookProof.MCMC.CoeffMap

-- Wave (`pcnl.md` Modules 4–5): the pCNL step on the positivity cone — `P 1 = 1`, the Doeblin
-- contraction `osc (P f) ≤ (1 − (m+1)δ)·osc f`, and convergence of the iterates to the invariant
-- state (`tendsto_iter_step`, `tendsto_iter_uniformStep`), plus the Module 4–5 gap hypotheses cited
-- from `FockLangevinOperator` §18 (`module45_hypotheses_cited`).
import BookProof.MCMC.PositivityCone

-- Wave (`pcnl.md` Modules 4–5, the constants): the pCN Gaussian increment's density floor on a box,
-- `(2πs)^(−d/2)·exp(−d(R(1+ρ))²/s)` with `s = 2σ²(1−ρ²)` — the `δ` the cone model's Doeblin
-- minorant consumes (`pcnGaussian_floor`).
import BookProof.MCMC.PCNGaussianFloor

-- Wave (`pcnl.md` §35): the finite model of the spectral step behind `genDiffD_groundScale` —
-- `A(F·g) = F·(S g)` preserves the Rayleigh quotient (`rayleigh_groundState`) and hence the
-- infimum over the subspace orthogonal to the ground state (`sInf_rayleigh_eq`).
import BookProof.MCMC.GroundStateConjugation

-- Wave (`pcnl.md` Module 1 proper, and Module 2 through it): the pCN step *is* diagonalised by
-- Hermite states already in finite Gaussian dimension:
-- `∫ Hₙ(ρx + √(1−ρ²)y) e^{−y²} dy = √π ρⁿ Hₙ(x)`.
import BookProof.MCMC.MehlerEigenfunction
-- Wave: algebraic candidate zonal ratios for a spherical averaging kernel (kernel not built):
-- `Cₙ^{(λ)}(ρ)/Cₙ^{(λ)}(1)` (`pcnZonalEigen`), not `ρⁿ` (`pcnZonalEigen_two_ne_pow_two`,
-- `d = 3`), and it tends to `ρⁿ` as `d → ∞` (`pcnZonalEigen_tendsto`).
import BookProof.MCMC.GegenbauerEigenvalue

-- Wave (`pcnl.md` S0): the satisficing potential `Φ_{τ,κ,α} = κ ψ(L−τ) + αL` for a nonnegative
-- loss, its proper target (`0 < Z ≤ 1`, `satZ_pos_of_lower_bound`, `isProbabilityMeasure_satTarget`),
-- the plateau-vs-spike odds bound (`plateau_odds_bound`) with the exact Huberised `α = 0`
-- prior-ratio specialisation (`huber_odds_eq_prior_ratio`), and the chain rule with the vanishing
-- gradient on the knee (`hasFDerivAt_satPot`, `huberPh_fderiv_eq_zero_of_le`).
import BookProof.MCMC.SatisficingTarget

-- Wave (`pcnl.md` S1, Q1): the prior-refresh independence sampler's Doeblin certificate —
-- `indKernel_ge_density` and `indKernel_minorant` with constant `Z/M`, through the rejection
-- atom (`indStep_minorant`), with the mixture coefficient `ω Z/M` (`mixture_minorant`) and the
-- set-level TV contraction `indStep_tv_bound`.
import BookProof.MCMC.PriorRefreshDoeblin

-- Wave (`pcnl.md` S1, Q2/T3): the product gap `1 − min(γ_r, 1−|ρ|)` independent of the
-- complement dimension (`prod_eigen_le`, `product_eigenvalue_bound`), and T3's bounded-oscillation
-- comparison chain (`gibbs_ratio_le_exp`, `gap_comparison_exp`, the lazy `½e^{−B}(1−ρ)` constant).
import BookProof.MCMC.GaussianProductGap

-- Wave (`pcnl.md` S2): intra-basin SWA centering — the equal-weight checkpoint average stays on a
-- convex floor and does not raise a convex potential (`convex_swa_le`, `satPot_swa_le`), the
-- quadratic-basin variance bound `((2−γ)/(Kγ))·Tr Σ` (`swa_quadratic_variance_bound`), and the
-- two obstructions: anisotropic `1:9` SGD covariance matches no scalar Gibbs law
-- (`no_scalar_temperature`) and the sign-swapped ReLU midpoint collapses to zero
-- (`relu_swap_midpoint_collapse`, `relu_swap_midpoint_error`).
import BookProof.MCMC.IntraBasinSWA

-- Wave (`pcnl.md` S3): density-level information bookkeeping — the Gibbs variational identity
-- (`klDens_gibbs`, `gibbs_variational_ineq`), the exact basin conditioning cost
-- (`klDens_conditioning`), mixture convexity (`klFin_mixture_le`), the diagonal-Gaussian
-- divergence `gaussKL` (`gaussKL_nonneg`, `gaussKL_eq_zero_iff`, `gaussKLDiag_nonneg`), and the
-- PAC-Bayes chain `dv_inequality` / `pacBayes_bound` / `pacBayes_sqrt_bound`.
import BookProof.MCMC.PacBayesBasin

-- Wave (`pcnl.md` S4): ensemble distillation on a finite alphabet — `KL = H(p,q) − H(p)`
-- (`klFin_eq_crossEntropy_sub_entropy`), Gibbs and the unique minimiser (`klFin_nonneg`,
-- `klFin_eq_zero_iff`), the dark-knowledge identity `jsd_identity` and `jsd_nonneg`, the
-- total-variation bound `tvFin_sq_le_kl` (from the Padé bound `log_ge_pade`), and the vector
-- ambiguity identity `sq_ambiguity_identity` with `student_triangle_transfer` / `mean_only_collapse`.
import BookProof.MCMC.PosteriorDistillation

-- Wave (`pcnl.md` S5): distilled-policy return stability — the finite-horizon MDP layer
-- (`expect`, `qFun`, `val`), the one-step coupling estimate `abs_expect_diff_le`, the value
-- bound `value_abs_le` and the coupling bound `value_diff_bound`
-- (`|V^{π₁}_H − V^{π₂}_H| ≤ ½ R H (H+1) δ`), composed with S4's `tvFin_le_sqrt_kl` as
-- `distilled_return_bound`, plus the off-policy layer: reachability weights `pushW`
-- (`pushW_sum`, `pushW_iterate_sum`), `value_diff_bound_reach` (only visit weights enter),
-- `avg_tv_le_sqrt_avg_kl` (weighted TV ≤ √weighted half-KL) and `distilled_return_bound_offpolicy`.
import BookProof.MCMC.PolicyDistillationReturn

-- Wave (`pcnl.md` S6): correlated Monte-Carlo error and the additive budget — the stationary
-- bound `correlated_mc_variance_bound` (`E‖F̂_N − πF‖² ≤ ((2−γ)/(Nγ)) Tr Γ₀`, inherited from
-- S2's `swa_quadratic_variance_bound`) with `mc_error_decay`, and the perturbation recurrences
-- `tv_recursion_bound` / `tv_error_bound` / `unadjusted_price` / `total_error_budget`.
import BookProof.MCMC.PredictiveErrorFromGap
import BookProof.MCMC.ApproximateKernelError
import BookProof.Toolbox.PhysMehler

-- Wave (2026-08-09, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): the
-- Gaussian derivation of the attention temperature `τ = n̄ + ½` from the overlap
-- of displaced thermal states, and the Hermiticity / unitarity layer of the QFM
-- Krylov reduction.
import BookProof.ChapterDisplacedThermalOverlap
import BookProof.ChapterDisplacedThermalMulti
import BookProof.Textbook.ChapterH7

-- Wave (2026-08-14, `PLAN_LEAN_SPECIALIST_SIRK_NESTED.md`): the SIRK
-- approximation orders nest — subspace tower, the block compatibility of the
-- reduced generators, the projection refinement of the approximants, and the
-- nested error bands.
import BookProof.Textbook.ChapterH8
import BookProof.ChapterH8Bases

-- Wave (2026-08-15, continuation of `PLAN_LEAN_SPECIALIST_SIRK_NESTED.md`): the
-- spectral side of the nesting — the numerical ranges, operator norms and Ritz
-- values of the reduced generators nest, `W(Bₘ) ⊆ W(Bₙ) ⊆ W(X)`.
import BookProof.Textbook.ChapterH9

-- Wave (2026-08-09, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): the
-- quantum fidelity of coherent states (attention as normalized fidelity) and the
-- fluctuation–response law of the attention temperature.
import BookProof.Attention.ChapterCoherentFidelity
import BookProof.Attention.ChapterSoftmaxFluctuation
import BookProof.Attention.ChapterSoftmaxMaxEntropy
import BookProof.ChapterEntropyTemperature

-- Wave (2026-08-09, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): the
-- relative entropy between two attention temperatures, the convexity of the
-- attention free energy, and the position-space realization of the coherent
-- overlap as an honest `L²(ℝ)` inner product of Gaussian wave packets.
import BookProof.Attention.ChapterSoftmaxDivergence
import BookProof.ChapterLogPartitionConvex
import BookProof.Attention.ChapterCoherentPositionSpace
import BookProof.Attention.ChapterSoftmaxStability

-- Wave (2026-08-09, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): the
-- score Jacobian of attention, the value aggregation of the head, attention
-- masking as Bayesian conditioning, and the symmetry group of the coherent-state
-- Born weights.
import BookProof.Attention.ChapterSoftmaxJacobian
import BookProof.Attention.ChapterAttentionOutput
import BookProof.Attention.ChapterAttentionMasking
import BookProof.Attention.ChapterCoherentDynamics
import BookProof.Attention.ChapterAttentionFactorization
import BookProof.ChapterRotaryPosition

-- Wave (2026-08-10, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): the
-- quantitative retrieval bounds of an attention head, its permutation
-- equivariance, multi-head attention as a mixture, and the cross-entropy
-- learning signal of a Softmax layer.
import BookProof.Attention.ChapterAttentionRetrieval
import BookProof.Attention.ChapterAttentionEquivariance
import BookProof.Attention.ChapterAttentionMixture
import BookProof.ChapterCrossEntropyGradient

-- Wave (2026-08-10, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): how many
-- keys a head effectively reads (collision entropy / participation ratio), how
-- concentrated the Born measurement can be, attention as a Markov kernel with a
-- Doeblin contraction, and the `1/√d` scaling of the dot-product scores.
import BookProof.Attention.ChapterAttentionCollision
import BookProof.Attention.ChapterAttentionConcentration
import BookProof.Attention.ChapterAttentionMarkov
import BookProof.ChapterScaledDotProduct
import BookProof.Attention.ChapterAttentionOutputVariance

-- Wave (2026-08-10, information-theoretic pass, part 2): the low-rank bottleneck
-- of a single head, layer normalization as gauge fixing, the sinusoidal
-- positional encoding, and the mixing of a deep stack of one attention layer.
import BookProof.Attention.ChapterAttentionLowRank
import BookProof.Attention.ChapterLayerNorm
import BookProof.ChapterSinusoidalPosition
import BookProof.Attention.ChapterAttentionMixing

-- Wave (2026-08-10, continuation of `PLAN_LEAN_SPECIALIST_COHERENT.md`): turning
-- the temperature knob (monotonicity of the winner's weight, the entropy floor of
-- a bounded head), the attention sink as a common rescaling, coarse-graining the
-- keys (the data-processing inequality for attention), the QK circuit with its
-- `GL(d)` gauge freedom, and the residual stream (a contractive block never
-- overwrites it).
import BookProof.Attention.ChapterAttentionTemperature
import BookProof.Attention.ChapterAttentionSink
import BookProof.Attention.ChapterAttentionCoarseGrain
import BookProof.Attention.ChapterAttentionQKCircuit
import BookProof.ChapterResidualStream

-- Wave: the free energy as a soft maximum (`log Z/β` is the largest score up to
-- `log m/β`), the exact `ℓ¹` price of sparse/top-k attention, the OV circuit (the
-- writing-side counterpart of the QK circuit), the vanishing learning signal of a
-- saturated head, and the identification of a logit bias with a Bayesian prior.
import BookProof.Attention.ChapterAttentionFreeEnergy
import BookProof.Attention.ChapterAttentionSparse
import BookProof.Attention.ChapterAttentionOVCircuit
import BookProof.Attention.ChapterAttentionSaturation
import BookProof.Attention.ChapterAttentionPrior

-- Wave: incremental decoding (the KV cache is an exact convex update), the
-- locality of a distance-penalized head, the calibration of the temperature by the
-- attention entropy, and the optimality of the top-`k` shortlist.
import BookProof.Attention.ChapterAttentionStreaming
import BookProof.Attention.ChapterAttentionLocality
import BookProof.Attention.ChapterAttentionCalibration
import BookProof.Attention.ChapterAttentionTopK

-- Wave (2026-08-10, `CONSOLIDATED_PLAN.md` GAP-1): the Fock-space derivation of the
-- zero-point half in `τ = n̄ + ½` from the fidelity of a displaced thermal state
-- with a coherent state.
import BookProof.Attention.ChapterCoherentThermalFidelity

-- Wave (2026-08-10, `CONSOLIDATED_PLAN.md` §4.1/§4.4/§4.5/§4.6): the infinite
-- dimensionality of the Kopperman tail, the wave-function of a finite joint law,
-- the separable probability space with an arbitrary finite law, and the explicit
-- product disintegration.
import BookProof.ChapterSolovayTailDimension
import BookProof.ChapterSolovaySeparableExistence

-- Wave (2026-08-10, `CONSOLIDATED_PLAN.md` §4.2): the Hilbert-space form of the
-- Solovay–Kopperman tensor product.
import BookProof.ChapterSolovayHilbertTensor

-- Wave (2026-08-10, `CONSOLIDATED_PLAN.md` GAP-2): the purely atomic condensation
-- of the abelian von Neumann classification.
import BookProof.ChapterAbelianAtomicCondensation

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, diffuse half): the `L∞(μ)`
-- multiplication algebra is its own commutant, hence maximal abelian.
import BookProof.ChapterLinftyMaximalAbelian

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` §4.2, completeness half): the pure
-- tensors are total in `L²(μ ⊗ ν)`.
import BookProof.Toolbox.ChapterTensorCompleteness

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the Gelfand step): a state of a
-- commutative unital C*-algebra is the vector state of a multiplication
-- representation on the `L²` space of a Borel probability measure.
import BookProof.ChapterAbelianGelfandModel

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the operator model): the spectral
-- theorem in multiplication form — a normal operator with a cyclic unit vector is
-- multiplication by `z` on `L²` of a probability measure on its spectrum.
import BookProof.ChapterSpectralMultiplication

-- Wave (2026-12-01i, `CONSOLIDATED_PLAN.md`): the projection-valued measure built from the
-- scalar spectral measures — the multiplication measure on `L²(μ)` with strong countable
-- additivity, its polarization identity, and its transport along the spectral unitary.
import BookProof.ChapterSpectralPvm

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the von Neumann level): the
-- commutant and bicommutant of the algebra generated by a normal operator with a
-- cyclic vector are the unitary copy of `L∞(μ)` acting by multiplication.
import BookProof.ChapterSpectralCommutant

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the reduction to the cyclic
-- case): every complex Hilbert space is the orthogonal direct sum of subspaces
-- cyclic for a given normal operator.
import BookProof.ChapterCyclicDecomposition

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the direct-sum form): the cyclic
-- decomposition as a Hilbert sum, and the projections onto its summands as elements
-- of the commutant of the algebra generated by the operator.
import BookProof.ChapterCyclicDirectSum

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the assembly): every normal
-- operator is a direct sum of multiplication operators — the spectral multiplication
-- model with no cyclic vector assumed.
import BookProof.ChapterSpectralDirectSum

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, dropping the single generator):
-- an *arbitrary* unital `*`-representation of `C(X, ℂ)` with a cyclic unit vector is
-- unitarily multiplication on `L²(μ)` — the measure model of an abstract abelian
-- algebra, with no generator produced.
import BookProof.ChapterAbelianCyclicModel

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the von Neumann level without a
-- generator): the commutant and bicommutant of such a represented abelian algebra
-- are the unitary copy of `L∞(μ)`, so the algebra is maximal abelian.
import BookProof.ChapterAbelianCyclicCommutant

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the general structure theorem):
-- every unital `*`-representation of `C(X, ℂ)` — i.e. every abelian algebra of
-- operators — is a direct sum of multiplication representations, with no cyclic
-- vector, no generator and no separability assumed.
import BookProof.ChapterAbelianDirectSum

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the classification bookkeeping):
-- every finite measure splits into a purely atomic part (a countable sum of point
-- masses) and a diffuse part, so each summand of the abelian multiplication model
-- falls into the manuscript's atomic / diffuse / mixed classes.
import BookProof.ChapterMeasureAtomicDiffuse

-- Wave (2026-08-11, `CONSOLIDATED_PLAN.md` GAP-2, the diffuse standard type): the
-- distribution function of an atomless Borel probability measure on the line pushes
-- it forward to Lebesgue measure on `[0, 1]`, so every diffuse summand measure is a
-- copy of the uniform measure — the `L∞[0,1]` entry of the classification list.
import BookProof.ChapterDiffuseCdfModel

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the diffuse standard type at the
-- operator level): composition with the distribution function is a *unitary* from
-- `L²[0,1]` onto `L²(μ)` carrying multiplication by `g` to multiplication by `g ∘ F`,
-- so the multiplication algebra of a diffuse measure *is* the `L∞[0,1]` model.
import BookProof.ChapterDiffuseUnitaryModel

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the atomic standard type): for a
-- purely atomic measure the normalised point masses are a Hilbert basis of `L²(μ)`
-- and every multiplication operator is diagonal in it — the `I_n` / `ℓ∞(ℕ)` entries
-- of the classification list.
import BookProof.ChapterAtomicDiagonalModel

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the reassembly): `L²(μ)` splits
-- along a measurable set as the Hilbert sum of the two restricted `L²` spaces, with
-- the multiplication operators split accordingly.
import BookProof.ChapterLpRestrictSplit

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the reassembly): rescaling a
-- measure by a nonzero finite constant gives a unitary of the `L²` spaces which
-- carries multiplication by a symbol to multiplication by the same symbol, so the
-- models of the list may be stated for probability measures without loss.
import BookProof.ChapterLpScaleMeasure

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the reassembly): the atomic and
-- the diffuse model are glued into the classification list itself — every Borel
-- probability measure on the line falls into exactly one of the five standard types
-- `I_n`, `ℓ∞(ℕ)`, `L∞[0,1]`, `L∞[0,1] ⊕ I_n`, `L∞[0,1] ⊕ ℓ∞(ℕ)`.
import BookProof.ChapterAbelianClassificationList

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, exhaustiveness): the Borel
-- isomorphism theorem transports a summand on any standard Borel space to the line,
-- so every summand of the general abelian model realises one of the five standard
-- types of the classification list.
import BookProof.ChapterStandardBorelClassification

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the metrizability residue): for a
-- compact Hausdorff spectrum, metrizability of the spectrum is *equivalent* to
-- separability of the algebra of continuous functions, so the standing hypothesis of
-- the exhaustiveness theorem is discharged for every separable commutative unital
-- C*-algebra (Gelfand duality).
import BookProof.ChapterSeparableSpectrum

-- Wave (2026-08-12, `CONSOLIDATED_PLAN.md` GAP-2, the metrizability residue closed for a
-- separably acting algebra): a separable `L²` is carried by a countable family of
-- continuous functions to a standard Borel space, so every summand of an abelian algebra
-- acting on a separable Hilbert space realises one of the five standard types.
import BookProof.ChapterSeparableL2Model

-- Wave (2026-08-17, the shift-invert extension of the Hermite/Galerkin
-- Friedrichs-selection theorem): in the Hashimoto algorithm the operator that is
-- actually iterated is the shift-inverted resolvent `R = (H + γ)⁻¹`, which is
-- bounded (`‖R‖ ≤ 1/γ`) for every positive symmetric `H`, however unbounded.  The
-- bounded Galerkin convergence theory therefore reaches unbounded Hamiltonians,
-- and `R` determines the self-adjoint extension uniquely.
import BookProof.Sirk.ChapterHashimotoShiftInvert

-- The same theory with the shifts the Shift-invert Rational Krylov method really
-- uses: `γ` complex with non-zero imaginary part (which makes `γ I − A` invertible
-- for every self-adjoint `A`, with no positivity), and a different shift at every
-- step, with the rational Krylov structure that follows.
import BookProof.Sirk.ChapterHashimotoComplexShifts

-- Wave (2026-08-18, `CONSOLIDATED_PLAN.md` §11.4 items 1 and 2): the Friedrichs
-- extension theorem itself, **with no boundedness hypothesis** — the form inner
-- product on the domain, its completion, the Riesz representation of the
-- resolvent `(H + 1)⁻¹` and the extension `S⁻¹ − 1`.  This discharges the named
-- Friedrichs hypothesis of `ChapterYangMillsFriedrichs` outright, gives the
-- Weyl-gauge Hamiltonian a Friedrichs extension in the unbounded case, and
-- combines with the shift-invert theory so that the Hashimoto/SIRK limit selects
-- the *constructed* extension in the occupation-number (Hermite) realization.
import BookProof.Toolbox.ChapterFriedrichsExtension

-- Wave (2026-08-18, `PLAN_LEAN_SPECIALIST_QYM_FLOW.md` Part F): the *field-space*
-- realization of the gauge-fixed Yang–Mills Hamiltonian.  The Gauss–polynomial
-- (product Hermite) core `p(x) e^{-‖x‖²/4}` of `L²(ℝᵈ)` is built and shown dense,
-- an orthonormal basis adapted to it is produced, and the fields act on it as
-- genuine multiplication and differentiation operators: coordinates `A_{j,a}`,
-- momenta `π = −i ∂/∂A` (symmetric by Gaussian integration by parts), the
-- magnetic field `B_{ia} = ε_{ijk}(∂_j A_{k,a} + f_{abc} A_{j,b} A_{k,c})`, and the
-- Weyl ordering `½(PQ + QP)` demanded by `[A, π] = i`.  The resulting
-- `H₁ = ½Σπ² + ½ΣB²` is symmetric and positive on the core, so the Friedrichs
-- extension theorem and the Hashimoto/SIRK selection theorem apply to it.
import BookProof.Toolbox.ChapterHermiteProductCore
import BookProof.Qym.ChapterYangMillsGaussCasimir
-- `ChapterYangMillsGaussSkew` (2026-11-26): the Gauss constraint `𝒢_d` is *skew* on the
-- completed Gauss–polynomial core of `L²(ℝ⁹⁹)` — it generates the residual colour
-- rotation, so `⟪𝒢_d x, y⟫ = −⟪x, 𝒢_d y⟫` and `i·𝒢_d` is symmetric.  A general
-- first-order skew criterion (`Σ_m x_m v_m = 0` and `Σ_m ∂_m v_m = 0`) is instantiated
-- by the antisymmetry of the structure constants, transported to the core through
-- `CoreRep`, and paired with the transported `[H, 𝒢_d] = 0`.  This is the operator-level
-- half of the completion `ChapterYangMillsGaussCasimir` names as its boundary.
import BookProof.Qym.ChapterYangMillsGaussSkew
-- `ChapterYangMillsGaussClosure` (2026-11-26): `𝒢_d` packaged as a partially defined
-- operator on `L²(ℝ⁹⁹)`, proved closable (dense skew ⇒ below the closed adjoint of its
-- negative), and its closure proved to exist, to be closed with dense domain, and to be
-- **skew**: the alternating form vanishes on the graph by skewness and, being separately
-- continuous, on the graph closure.  Skew-adjointness of the closure and the unitary group
-- it would generate are *not* claimed (the domain identity `dom A† = dom A` is open).
import BookProof.Qym.ChapterYangMillsGaussClosure
-- `ChapterYangMillsGaussSkewAdjoint` (2026-11-26d): skew-adjointness of the Gauss closure
-- reduced to the one domain inclusion that is missing.  `SkewAdjoint A` is `A† = −A`; given
-- `A ≤ −A†` (the closure module) it is *equivalent* to `dom A† ⊆ dom A`, so nothing else is
-- open.  The graph-norm identity `‖A x + x‖² = ‖A x‖² + ‖x‖²` is proved as the
-- deficiency-index input (`A + 1` is injective and bounded below by `1`).  The inclusion
-- itself is not proved: it is essential skew-adjointness of the derivation and needs the
-- unitary flow or elliptic regularity, neither of which is in the corpus.
import BookProof.Qym.ChapterYangMillsGaussSkewAdjoint
-- `ChapterYangMillsGaussSkewAdjointDomain` (2026-11-26h): the reverse domain inclusion the
-- skew-adjointness module left open.  On a skew operator the graph norm splits
-- (`‖z - A z‖² = ‖z‖² + ‖A z‖²`), so `1 - A` is bounded below and injective; the deficiency
-- at `+1` makes its range dense and closedness of `A` makes it closed, hence surjective.
-- von Neumann's trick then places every `y ∈ dom A†` in `dom A`, so `ker(A† ∓ 1) = 0` gives
-- `A† = -A` — the Gauss closure is skew-adjoint (`gaussPMap_closure_skewAdjoint_of_flow`).
import BookProof.Qym.ChapterYangMillsGaussSkewAdjointDomain
-- `ChapterYangMillsGaussRotationFlow` (2026-11-26i): the concrete residual colour rotation
-- behind the flow bundle.  `gaussMat` is the matrix of the linear Gauss vector field
-- (`ymGaussVec_eq_sum_gaussMat`); `Σ_m x_m v_m = 0` proves it antisymmetric
-- (`gaussMat_antisymm`), so `gaussFlow t = exp (t • gaussMat)` is a one-parameter group of
-- orthogonal matrices (`gaussFlow_add`, `gaussFlow_transpose_mul`) with derivative the
-- generator (`gaussFlow_mulVec_hasDerivAt`).  Composition with it is a linear isometry of
-- `L²(ℝ⁹⁹)` (`gaussFlowOp`), the identity at `0`, of norm `≤ 1`, and it acts on the
-- Gauss–polynomial core as the substitution `rotPoly` (`gaussFlowOp_pgLp`), hence preserves
-- the core (`gaussFlowOp_mem_domain`).  `gaussPMap_closure_skewAdjoint_of_rotation` therefore
-- derives the whole flow bundle from the single generator identity `hgen`.
import BookProof.Qym.ChapterYangMillsGaussRotationFlow
-- `ChapterYangMillsGaussGenerator` (2026-11-27a): the generator identity the rotation-flow
-- chapter assumes, and its consequences.  The scalar function `s ↦ p(E(s)ᵀx)` is
-- differentiable with derivative `𝒢_d p` (`hasDerivAt_eval_along`, the chain rule for
-- `MvPolynomial.eval`, then `eval_sum_pderiv_gaussFlow`); the generator grows like
-- `(1 + ‖x‖)^{deg+1}` (`exists_bound_genSum`), so the mean value theorem bounds the
-- difference quotients (`norm_slope_eval_le`) and dominated convergence gives
-- differentiability in `L²` (`hasDerivAt_gaussFlowOp_pgLp`).  Transported to the core this is
-- `hasDerivAt_gaussFlowOp`, so the Gauss closure is skew-adjoint **unconditionally**
-- (`gaussPMap_closure_skewAdjoint`).  `i 𝒢_d` is then a bundled `UnboundedSelfAdjoint`
-- (`gaussChargeSelfAdjoint`) and Stone's theorem supplies its unitary group
-- (`gaussCharge_stoneFlow`).
import BookProof.Qym.ChapterYangMillsGaussGenerator
-- `ChapterYangMillsGaussParity` (2026-11-26d): a *concrete* bounded symmetry of the Gauss
-- charge, supplying the two hypotheses `DomPreserve` / `StrongCommute` of
-- `ChapterBrstReducedTransferUnbounded` with no hypothesis left.  The field-space parity
-- `(parityU f) x = f (−x)` is a linear isometry on `L²(ℝ⁹⁹)`; it preserves the
-- Gauss–polynomial core, and it commutes with `𝒢_d` there because the Gauss vector field is
-- linear (hence odd), the two sign flips cancelling; the commutation passes to the domain of
-- the closure by the graph argument.  The physical and exact states of `closure 𝒢_d` are
-- therefore parity invariant.
import BookProof.Qym.ChapterYangMillsGaussParity
-- `ChapterYangMillsGaussBosonic` (2026-11-26d): the Gauss chain for the *bosonic part* of the
-- BRST charge, `Ω_bos z = Σ_a z_a 𝒢_a` with real ghost coefficients.  Skewness, formal
-- adjointness of the negative, closability, closed closure with dense domain and skewness of
-- that closure (`A ≤ −A†`) are all proved for the smeared charge, and the closure's
-- alternating-form argument is stated once for an arbitrary closable operator
-- (`closure_skew_of_graph_form`).  Complex coefficients are *not* claimed: `(z A)† = conj z A†`,
-- so only real `z` keeps the object skew.  The ghost operators and `Ω² = 0` are out of scope.
import BookProof.Qym.ChapterYangMillsGaussBosonic
-- `ChapterYangMillsGaussHamiltonianClosure` (2026-11-26e): the bridge from the transported
-- polynomial Hamiltonian to the analytic `ymHamiltonian` (`coreOp_ymHamPoly_eq_ymHamiltonian`),
-- so the core commutation `[H, 𝒢_d] = 0` is stated for the operator `ym_h_esa` makes
-- essentially self-adjoint (`ymHamiltonian_comm_gauss_core`); the graph closure of that
-- Hamiltonian (`hamClosure`), proved to be *the* unique self-adjoint extension of the core
-- operator; and the identity `Ā (H̄ x) = H̄ (Ā x)` on the shared Gauss core for the two closed
-- operators (`hamClosure_comm_gaussClosure_core`).  The invariance of `dom Ā` under `H̄` — all
-- of `dom H̄`, not just the core — is still open, as is skew-adjointness of `Ā`.
import BookProof.Qym.ChapterYangMillsGaussHamiltonianClosure
-- `ChapterYangMillsGaussFlow` (2026-11-26f): the flow input the skew-adjointness reduction
-- names, and the deficiency computation it discharges.  `deficiency_eq_zero_of_flow` is the
-- classical argument: a contraction family `U(t)` preserving a dense core and generated there
-- by `A` forces `ker(A† ∓ 1) = 0` — the function `t ↦ ⟪U t v, w⟫` obeys `f' = c f`, hence
-- `f t = f 0 · e^{ct}`, which the uniform bound kills.  Instantiated for `𝒢_d` on the
-- Gauss–polynomial core (`gaussPMap_deficiency_eq_zero_of_flow`).  The L² construction of
-- `U(t)` from the antisymmetric matrix exponential is *not* built here; the passage from the
-- two deficiency spaces to `dom A† ⊆ dom A` is the separate range argument for `A ∓ 1`.
import BookProof.Qym.ChapterYangMillsGaussFlow
-- `ChapterYangMillsGaussHamiltonianDomain` (2026-11-26g): the commutation of the closed
-- Hamiltonian `H̄` with the closed charge `Ā` *on domains*, not just on the core.
-- `bounded_preserves_closure_domain` is the unconditional graph argument for a bounded
-- intertwiner (a core sequence converging in the graph norm maps to one converging to the
-- image, and the graph of the closure is closed); `hamClosure_comm_gaussClosure_of_core_seq`
-- is the same argument for the unbounded `H̄`, with the two Hamiltonian graph-norm limits
-- taken as the explicit regularity input the unbounded case cannot do without.
import BookProof.Qym.ChapterYangMillsGaussHamiltonianDomain
-- `ChapterYangMillsIdxDBound` (2026-11-28e): the polynomial and analytic inputs of the
-- `idxD` counterexample to `MonomialDomination` recorded in plan §2026-11-28c: the
-- `pderiv`-coefficient computation and its consequence that a `pderiv i`-null polynomial has
-- exponent `0` at `i`, the Fubini factorization `gaussInt (Xᵢᵏ · s) · gaussInt 1 =
-- gaussInt (Xᵢᵏ) · gaussInt s` with its `L²` form, and `N / √(2N − 1) → ∞`.
import BookProof.Qym.ChapterYangMillsIdxDBound
-- `ChapterYangMillsGaussDominationBoundary`: refutes `HamControlsChargeOnCore` on the
-- `99`-coordinate jet core with the `idxD 0 0 1` power family, closing `Y4` negatively.
import BookProof.Qym.ChapterYangMillsGaussDominationBoundary
import BookProof.Qym.ChapterYangMillsHermite
import BookProof.Qym.ChapterYangMillsCoordinateReduction
import BookProof.Qym.ChapterYangMillsPacketCharge
import BookProof.Qym.ChapterYangMillsPacketFloor
import BookProof.Qym.ChapterYangMillsFieldStrengthSplit
import BookProof.Qym.ChapterYangMillsMagneticPacket
import BookProof.Qym.ChapterYangMillsPacketBracket
import BookProof.Qym.ChapterYangMillsGaussDilation
import BookProof.Qym.ChapterYangMillsGaussianSpectator
import BookProof.Qym.ChapterYangMillsWeightedSpectator
import BookProof.Qym.ChapterYangMillsFourthPacket
import BookProof.Qym.ChapterYangMillsAlignedBound
import BookProof.Qym.ChapterYangMillsAlignedDensity
import BookProof.Qym.ChapterYangMillsAlignedVolume
import BookProof.Qym.ChapterYangMillsAlignedHorizontal
import BookProof.Qym.ChapterYangMillsResolventBudget
import BookProof.Qym.ChapterYangMillsTransverseChart
-- Part F.11: the *second quantization* of that one-particle Hamiltonian on the
-- finite-occupation states over the core: the Fock space `ℓ²(ℕ →₀ ℕ)`, the
-- ladder operators with `[a_j, a_j†] = 1`, `dΓ(A) = Σ ⟪e_j, A e_k⟫ a_j† a_k`, its
-- symmetry and positivity, and its Friedrichs extension.
import BookProof.Toolbox.ChapterFockSecondQuantization

-- The general Stone theorem on a separable Hilbert space (`ChapterStoneResolvent`
-- through `ChapterStoneSeparable`): an unbounded self-adjoint operator `A` generates a
-- weakly measurable one-parameter unitary group `e^{-itA}`, every weakly measurable
-- one-parameter unitary group on a separable Hilbert space arises this way from its
-- self-adjoint infinitesimal generator, and the two constructions are mutually inverse.
import BookProof.Toolbox.ChapterStoneTheorem
import BookProof.Toolbox.ChapterStoneSeparable

-- The two-parameter development for a *pair* of generators (`ChapterStoneTwoParameter`): the
-- two-parameter matrix element `(t, s) ↦ ⟪e^{-itA} x, e^{-isB} y⟫` with the generator pair and
-- the common core as explicit data (`GeneratorPairCore`), its two partial derivatives, both
-- iterated mixed partials and their equality (Clairaut), and the sharp negative result that the
-- mixed partial is `‖A x‖²` — nonzero — even for one generator, so the Clairaut/constancy step
-- cannot yield the commutation of the two groups.
import BookProof.Toolbox.ChapterStoneTwoParameter

-- The resolvent route to the commutation of two Stone groups (`ChapterStoneResolventCommute`):
-- commuting resolvents `R_A(l) R_B(m) = R_B(m) R_A(l)` propagate along the Yosida chain
-- (`yosida_commute_of_resolvents`, `approxU_commute_of_resolvents`) and pass to the strong
-- limits, giving `e^{-itA} e^{-isB} = e^{-isB} e^{-itA}` (`stoneU_mul_comm_of_resolvents`).
import BookProof.Toolbox.ChapterStoneResolventCommute

-- The eigenvector case of the common-core hypothesis (`ChapterStoneEigenCore`): on a core
-- spanned by shared eigenvectors of an unbounded pair the two resolvents return the core to
-- itself, so the invariance side conditions of `resolventsCommute_of_commutesOnCore` are
-- discharged (`EigenPairData.resolventsCommute`, `EigenPairData.stoneU_mul_comm`).
import BookProof.Toolbox.ChapterStoneEigenCore

-- The concrete instance of that schema (`ChapterStoneEigenInstance`): two anisotropic oscillator
-- Hamiltonians `quadOp c`, `quadOp c'` share the product-Hermite eigenbasis, so
-- `exists_stone_group_comm_quadOp` gives commuting Stone groups with no hypothesis.
import BookProof.Toolbox.ChapterStoneEigenInstance

-- The joint two-parameter flow (`ChapterStoneTwoParamFlow`): `twoParamFlow A B t s` composes the
-- two groups, and `twoParamFlow_add` turns the commutation identity into the group law; the two
-- Schrödinger equations are `hasDerivAt_twoParamFlow_t` / `_s`.
import BookProof.Toolbox.ChapterStoneTwoParamFlow

-- The Stone bridge and the concrete flows: `ChapterStoneBridge` packages a
-- selected self-adjoint extension (`IsSelfAdjointExtension` /
-- `IsPositiveSelfAdjointExtension`) into the bundled `UnboundedSelfAdjoint`
-- structure that Stone's theorem consumes, and `ChapterStoneFlows` instantiates
-- the complete unitary flow for the Eulerian NS (`ns_stone_flow`), Lagrangian NS
-- (`lagrangian_stone_flow`, `diagKR_stone_flow`) and QYM (`ym_fock_stone_flow`)
-- Hamiltonians.
import BookProof.Toolbox.ChapterStoneBridge
import BookProof.Toolbox.ChapterStoneFlows

-- The canonical (ladder) realization of the Lagrangian Navier-Stokes Hamiltonian:
-- the parcel momenta and viscous gradients as the non-commuting canonical pairs of
-- the trajectory-space Hermite basis, the identity `½∑Pᵢ² + ν∑Qᵢ² = ω(N + 3/2)`,
-- essential self-adjointness of the full transformed Hamiltonian on that core, and
-- the complete unitary flow it generates.
import BookProof.Ns.ChapterNavierStokesLagrangianCanonical

-- Wave 2026-08-21 (backlog item A1, the hyperbolic mixed case): the non-commuting
-- mixture `□ + V` with an *indefinite quadratic* potential.  For an arbitrary real
-- weight vector `c` (no sign condition, so the signature may be hyperbolic) the
-- operator `H_c = ∑ᵢ cᵢ(−∂ᵢ² + xᵢ²/4)` is symmetric and essentially self-adjoint on
-- the Gauss–polynomial (product Hermite) core of `L²(ℝᵈ)`, with the pointwise
-- identification of the differential expression; the Minkowski weights
-- `(1, −1, …, −1)` give `□ + V`, `V(t,x) = (t² − ‖x‖²)/4`, in the convention
-- `□ = −∂_t² + Δ_x` of `ChapterStrichartzWave`.
import BookProof.ChapterHyperbolicQuadraticEsa
-- Relatively bounded (unbounded) perturbations of the diagonal quadratic
-- Hamiltonian: for strictly positive weights `cᵢ ≥ c₀ > 0` the position and
-- momentum operators are `H_c`-bounded with arbitrarily small relative bound, so
-- `H_c` plus any first-order term `∑ᵢ (bᵢ xᵢ + b'ᵢ πᵢ)` — in particular the
-- Stark-shifted oscillator `−Δ + ‖x‖²/4 + ⟨b, x⟩` — is essentially self-adjoint
-- on the same Hermite core.
import BookProof.Toolbox.ChapterHermiteRelativeBound
-- General (non-diagonal) quadratic Hamiltonians of arbitrary signature: for every
-- real symmetric matrix `A`, the operator `H_A = ∑_{k,l} A_{kl}(π_k π_l + x_k x_l/4)`
-- with `π_k = −i∂/∂x_k` is symmetric and essentially self-adjoint on the
-- Gauss–polynomial (product Hermite) core of `L²(ℝᵈ)`.  The route is the orthogonal
-- change of coordinates that diagonalizes `A`, which acts on the core as a unitary
-- substitution and carries the diagonal Hamiltonian onto `H_A`.
import BookProof.ChapterQuadraticRotationEsa
-- The general *inhomogeneous* elliptic quadratic Hamiltonian: for a positive definite
-- real symmetric matrix `A` and arbitrary real vectors `b, b'`, the operator
-- `H_A + ∑ᵢ (bᵢ xᵢ + b'ᵢ πᵢ)` — a general elliptic quadratic form with cross terms
-- plus a general unbounded first-order term — is symmetric and essentially
-- self-adjoint on the same Gauss–polynomial core.  The rotated Hermite functions are
-- upgraded to a Hilbert basis, which turns the orthogonal substitution into an honest
-- unitary `rotU` of `L²(ℝᵈ)`; essential self-adjointness is a unitary invariant, so the
-- Kato–Rellich theorem of `ChapterHermiteRelativeBound` transfers.
import BookProof.ChapterQuadraticRotationPerturbed
-- The translated, modulated Gauss–polynomial core of `L²(ℝᵈ)`: the functions
-- `p(x − a) e^{−‖x − a‖²/4} e^{i⟨k, x⟩}` for `p` a complex polynomial.  Translating by
-- `a` and modulating by `k` is a unitary substitution of `L²`, so this core is dense and
-- carries an orthonormal Hermite family; it is the frame adapted to a classical
-- equilibrium at position `a` with momentum `k`.
import BookProof.ChapterShiftedHermiteCore
-- The *indefinite* inhomogeneous quadratic Hamiltonian: for weights `cᵢ ≠ 0` of
-- arbitrary sign and arbitrary real `b, b'`, the operator
-- `H = ∑ᵢ (cᵢ(πᵢ² + xᵢ²/4) + bᵢ xᵢ + b'ᵢ πᵢ)` is symmetric and essentially self-adjoint
-- on the translated, modulated core with `aᵢ = −2bᵢ/cᵢ`, `kᵢ = −b'ᵢ/(2cᵢ)`.  Completing
-- the square replaces the Kato–Rellich argument of `ChapterHermiteRelativeBound`, which
-- needs a definite `c`; the Minkowski weights give `□ + V + ⟨b, x⟩ + ⟨b', π⟩`.
import BookProof.ChapterShiftedQuadraticEsa
-- The *indefinite* inhomogeneous quadratic Hamiltonian **with cross terms**: for every
-- real symmetric *invertible* matrix `A` of arbitrary signature and arbitrary real
-- `b, b'`, the operator `H_A + ∑ᵢ (bᵢ xᵢ + b'ᵢ πᵢ)` is symmetric and essentially
-- self-adjoint on the translated, modulated core with `a = −2A⁻¹b`, `k = −A⁻¹b'/2`.
-- Completing the square in matrix form combines the orthogonal diagonalization of
-- `ChapterQuadraticRotationEsa` with the phase-space translation of
-- `ChapterShiftedQuadraticEsa`, and removes the positive definiteness that the
-- Kato–Rellich route of `ChapterQuadraticRotationPerturbed` needs.
import BookProof.ChapterShiftedQuadraticMatrixEsa
-- The Stone flow acts on eigenvectors by a phase: `U t ψ = e^{−iλt} ψ` whenever
-- `T ψ = λψ`, so the abstract existence of the unitary group of a Hamiltonian with an
-- eigenbasis becomes an explicit solution of the Schrödinger equation.
import BookProof.Toolbox.ChapterStoneEigenflow
-- The inhomogeneous quadratic Hamiltonian with a *singular* quadratic form: for every
-- real symmetric `A` (invertible or not) whose classical equilibrium equations
-- `A a = −2b`, `A k = −b'/2` are solvable — equivalently, `b, b' ⊥ ker A` — the operator
-- `H_A + ∑ᵢ (bᵢ xᵢ + b'ᵢ πᵢ)` is symmetric and essentially self-adjoint on the
-- translated, modulated core, and its flow acts on the Hermite eigenbasis by a phase.
import BookProof.ChapterShiftedQuadraticDegenerate
-- Fourier multipliers with a real symbol: the Plancherel argument of
-- `ChapterStrichartzWave` extracted as a reusable instrument, and applied to the
-- *first-order* operators it did not cover — the momentum family `∑ᵢ cᵢ(−i∂_{wᵢ})` and
-- the full `∑ᵢ cᵢ∂_{wᵢ}² + ∑ᵢ aᵢ(−i∂_{wᵢ}) + κ` — on the Schwartz core of `L²(V)`.
import BookProof.ChapterFourierMultiplierEsa
-- The mixed first-order operator `⟪x, b⟫ − i ∂_m`: a linear potential *and* a momentum
-- term in the same direction, the one residual case of the quadratic family that neither
-- the Hermite eigenbasis (no `L²` eigenvector) nor the Fourier multiplier route (not
-- constant-coefficient) can reach.  The quadratic gauge `e^{iθ}` with `∂_m θ = −⟪x, b⟫`
-- intertwines it with the pure momentum operator, giving symmetry and essential
-- self-adjointness on the Schwartz core of `L²(V)` for arbitrary `b, m`.
import BookProof.ChapterMixedLinearEsa
-- The same quadrature `∑ᵢ (bᵢxᵢ + b'ᵢπᵢ)` on the **Gauss–polynomial (product Hermite)
-- core** — the core the whole quadratic family lives on.  A moment lemma without an `L²`
-- hypothesis settles the purely positional case, and the metaplectic rotation, which on
-- that core is the diagonal phase `ψ_α ↦ ζ^α ψ_α`, rotates it onto the general one, for
-- arbitrary real `b, b'`.
import BookProof.ChapterQuadratureEsa
-- A Carleman criterion on the product Hermite basis: a square-summable family satisfying
-- the nearest-neighbour recursion with a real diagonal and constant ladder amplitudes at a
-- non-real point vanishes (the flux through the boundary faces of a multi-index cube grows
-- like `√N`, and `∑ 1/√N = ∞`).  Consequence: for *arbitrary* real weights `c` and
-- *arbitrary* real `b, b'`, `∑ᵢ cᵢ(πᵢ² + xᵢ²/4) + ∑ᵢ (bᵢxᵢ + b'ᵢπᵢ)` is essentially
-- self-adjoint on the plain Gauss–polynomial core — no ellipticity, no sign condition, no
-- classical equilibrium, no change of core.
import BookProof.Toolbox.ChapterHermiteCarlemanEsa
-- The same flux argument for a **two-step** recursion: hops `α ↦ α ± eᵢ` and
-- `α ↦ α ± 2eᵢ`, with amplitudes `O(N)` on a boundary face of thickness two.  Disjointness
-- of the faces is replaced by a multiplicity bound, and the Carleman divergence used is
-- `∑ 1/(N+1) = ∞`.
import BookProof.Toolbox.ChapterCarlemanTwoStep
-- Consequence of the two-step criterion: for *arbitrary* real `p, q, s, b, b'`, the general
-- **mode-diagonal** quadratic Hamiltonian
-- `∑ᵢ (pᵢπᵢ² + qᵢxᵢ² + sᵢ·½(xᵢπᵢ + πᵢxᵢ)) + ∑ᵢ (bᵢxᵢ + b'ᵢπᵢ)` is essentially self-adjoint
-- on the plain Gauss–polynomial core.  Elliptic, hyperbolic or parabolic in each mode, any
-- signs, degenerate modes allowed; in particular the generator of dilations
-- `½∑ᵢ(xᵢπᵢ + πᵢxᵢ)`.
import BookProof.ChapterModeQuadraticEsa
-- The Carleman flux argument rerun on the **simplex** shells `{α : |α| ≤ N}`, the grading
-- by total degree adapted to a general quadratic ladder.  Degree-preserving mode-exchange
-- hops `α ↦ α − eⱼ + eᵢ` carry zero flux when their amplitude matrix is Hermitian;
-- degree-changing pair hops `α ↦ α ± (eᵢ + eⱼ)` leak only through a boundary shell of
-- thickness two.  The Carleman divergence used is again `∑ 1/(N+2) = ∞`.
import BookProof.Toolbox.ChapterCarlemanSimplex
-- Consequence of the simplex criterion: the **general** real quadratic-plus-linear
-- Hamiltonian `∑_{i,j} (Pᵢⱼπᵢπⱼ + Qᵢⱼxᵢxⱼ + Sᵢⱼ·½(xᵢπⱼ + πⱼxᵢ)) + ∑ᵢ (bᵢxᵢ + b'ᵢπᵢ)`, for
-- arbitrary real matrices `P, Q, S` and vectors `b, b'`, is essentially self-adjoint on the
-- plain Gauss–polynomial core.  Distinct modes may now be coupled arbitrarily — no
-- ellipticity, no definiteness, no non-degeneracy, no classical equilibrium.
import BookProof.ChapterFullQuadraticEsa
-- The spectral theorem in multiplication form for an **unbounded** self-adjoint operator:
-- the missing existence step behind `ChapterUnitaryTransport`.  The resolvent
-- `R = (A − i)⁻¹` is bounded, injective, normal, with range exactly the domain of `A`, so
-- the bounded multiplication model applies to it; the measure is carried by the Cayley
-- circle `|z|² = Im z` and gives no mass to `z = 0`, so `A` is multiplication by the real
-- function `Re z/|z|²` on a Hilbert sum of `L²(μ)` spaces.
import BookProof.ChapterUnboundedSpectralModel
import BookProof.Toolbox.ChapterUnboundedSpectrum
-- The Faris–Lavine bounds for an **infinite sum** of operators: a summable family of
-- symmetric operators on the maximal domain of a comparison symbol, each relatively
-- bounded by the comparison operator and each with commutator form dominated by it, sums
-- to an operator essentially self-adjoint on the finite-mode core.
import BookProof.ChapterOperatorSeriesEsa
-- The general quadratic Hamiltonian of a boson field with **infinitely many modes**:
-- `H = ∑ᵢ ωᵢ aᵢ†aᵢ + ∑ₖ (gₖ a^{†Pₖ}a^{Qₖ} + conj(gₖ) a^{†Qₖ}a^{Pₖ})` on the Fock space
-- `ℓ²(ι →₀ ℕ)`, with an arbitrary mode set, an arbitrary non-negative (possibly unbounded)
-- dispersion `ω`, and an arbitrary family of quadratic interaction terms subject only to
-- `∑ₖ ‖gₖ‖(ω(Pₖ) + ω(Qₖ) + 2) < ∞`, is essentially self-adjoint on the finite-particle
-- core.  Bogoliubov pair creation is the special case `Pₖ = eₘ + eₙ`, `Qₖ = 0`.
import BookProof.Toolbox.ChapterFockQuadraticEsa
-- Sums of one-particle Hamiltonians in **differing bases** (plan QG-3.2-exec): a coupling
-- built from one-particle Hermitian operators conserves the particle number, so its
-- commutator form against the *diagonal* comparison operator `N = dΓ(ω) + 𝒩 + 1` vanishes
-- identically.  Faris–Lavine then applies with commutator constant `0`, and the weighted
-- gate of `ChapterFockQuadraticEsa` degrades to the unweighted `∑ₖ ‖gₖ‖ < ∞`: a family of
-- one-particle operators, each diagonal in **its own** basis and none in the working
-- alphabet, is essentially self-adjoint on the finite-particle core.  Includes the nested
-- Fock-space instantiation and the non-commutativity witness.
import BookProof.Toolbox.ChapterFockDifferingBasesEsa
-- Faris–Lavine bounds checked on the **finite-mode core alone**: an operator given only on
-- the algebraic span of the basis states, with a relative bound against the diagonal
-- comparison operator, extends by continuity along the truncations to the maximal domain,
-- and the extension inherits symmetry, the relative bound and the commutator bound.  This
-- removes the domain mismatch between the second-quantized operators, which are natural on
-- the core, and the Faris–Lavine instrument, which asks for the maximal domain.
import BookProof.ChapterCoreBoundsEsa
-- The **Schur gate** for second quantization: for a Hermitian, column-finite one-particle
-- matrix with `∑_j |A_{jk}| ≤ K`, the second quantization `dΓ(A)` obeys the number bound
-- `‖dΓ(A)u‖ ≤ K‖𝒩u‖` on the finite-occupation core, conserves the particle number exactly,
-- and is therefore essentially self-adjoint there — no diagonalizing basis, and the entries
-- need not be summable (the nearest-neighbour hopping matrix is the witness).
import BookProof.Toolbox.ChapterFockSchurEsa
-- The Schur gate **weighted by the one-particle symbol**, which removes the boundedness of
-- the one-particle operator: for a Hermitian, column-finite matrix obeying the row gate
-- `∑_j |A_{kj}| ≤ K w_k`, the column gate `∑_k |A_{jk}|/w_k ≤ K` and the commutator gate
-- `∑_j |A_{kj}||w_j² − w_k²|/(w_k w_j) ≤ B` against a symbol `w ≥ 1`, the second
-- quantization `dΓ(A)` obeys `‖dΓ(A)u‖ ≤ K‖(dΓ(w²)+1)u‖` and the Faris–Lavine commutator
-- estimate on the finite-occupation core, hence is essentially self-adjoint there.  The
-- witness is the *unbounded* oscillator matrix `A_{k,k+1} = A_{k+1,k} = √(k+1)`.
-- **Diagonal phases are invisible to the weighted Schur gates.**  A basis change `A ↦ D A D*` with
-- `‖u_k‖ = 1` scales the entries by `u_k conj(u_j)`, and all three gates (row, column, commutator)
-- read only entry moduli, so they are invariant with the same constants (`gates_phase_iff`).
import BookProof.Toolbox.ChapterFockGatePhaseInvariance
-- **The product-Hermite vanishing lemma** `⟨x^α, ψ_β⟩ = 0` whenever some `β_i > α_i`: the
-- 1-D Gaussian integration-by-parts recurrence, summed over the remaining coordinates.
import BookProof.Toolbox.ChapterHermiteVanishing
-- **Gram–Schmidt versus projection**: the Gram–Schmidt vector is the base vector minus its
-- projection onto the earlier span, and any unit vector spanning the orthogonal complement
-- reproduces it up to a scalar (`gramSchmidt_eq_smul_of_decomp`); applied to `coreBasis`.
import BookProof.Toolbox.ChapterFockGramSchmidtProjection
-- **The bridge is closed**: the monomial–Hermite triangularity `x^α − He_α` in the span of the
-- lower-degree monomials, the decomposition `x^{e k} e^{-‖x‖²/4} = w + ‖ψ_{e k}‖ • ψ_{e k}`, and
-- `coreBasis e k = hermBasisN e k` for degree-compatible `e` (`DegreeCompatible`).
import BookProof.Toolbox.ChapterHermiteBridgePhases
-- **The enumeration is constructed**: degree blocks, their cardinalities and offsets, and a rank
-- function that is a bijection, giving a degree-compatible enumeration for every `0 < d`.
import BookProof.Toolbox.ChapterDegreeEnumeration
-- **The quartic Hermite entry** `⟨ψ_{n+4}, x⁴ ψ_n⟩ = √((n+1)(n+2)(n+3)(n+4))`, with its
-- quadratic companion, by monic cancellation plus the monomial–Hermite vanishing lemma.
import BookProof.Toolbox.ChapterHermiteQuarticEntry
-- The **`d`-dimensional Hermite entries by Fubini**: the product Hermite function and the product
-- Gaussian weight split `⟨ψ_α · x^m · ψ_β⟩` into one-dimensional factors, so the quartic
-- `⟨ψ_{β+4eᵢ}, xᵢ⁴ ψ_β⟩` and the mixed `⟨ψ_{β+2e_p+2e_q}, x_p²x_q² ψ_β⟩` are products of the
-- one-dimensional entries (`entry_four_pow`, `entry_two_two`).
import BookProof.Toolbox.ChapterHermiteMvEntries
-- **The matrix element of a polynomial** in the product Hermite basis: multiplication by `P` has
-- entry `∑_{m ∈ supp P} coeff m P · ∏_j ⟨He, x^{m_j} He⟩ / norms`, the monomial entries of
-- `ChapterHermiteMvEntries` summed against the coefficients (`inner_mulOp_hermiteMv_eq_sum`).
import BookProof.Toolbox.ChapterHermiteMvMatrixElement
import BookProof.Toolbox.ChapterFockWeightedGateSharpness
-- **The quartic coefficient of the magnetic square**: the coefficient of `x_{A(0,b)}² x_{A(2,c)}²`
-- in the square of the magnetic component `B_{1a}` is `(f_{abc} − f_{acb})²`, hence nonzero
-- whenever the structure constants are not symmetric in their last two colour slots
-- (`exists_quartic_coeff`); the symmetric case gives `0`.
import BookProof.Qym.ChapterYangMillsQuarticCoeff
-- **The quartic coefficient as a matrix element**: the entry of `(B_{ia})²` at the row
-- `β + 2e_p + 2e_q` is the quartic coefficient times the explicit Hermite weight
-- `√((β_p+1)(β_p+2))·√((β_q+1)(β_q+2))` plus the sum over the other monomials; on a
-- degree-compatible enumeration the row index is `> k` with degree gap `≤ 4`
-- (`ymEnum_quartic_row`), and a column entry of `ymHermCol` is `½`(momentum + magnetic) sums
-- (`ymHermCol_entry_decomposition`), so the term is a summand of a genuine column entry.
import BookProof.Qym.ChapterYangMillsQuarticEntry
-- **The exact quartic entry fails the weighted commutator gate**: at the probe column the entry is
-- exactly `½ (Σ_a (f_ab₀c₀ − f_ac₀b₀)²)(m+1)(m+2)`, while the gate's weight factor is `≥ 1/(2m)`,
-- so the product is unbounded and `¬ WCommBound (ymW e) (ymHermCol e fabc) B` for every `B` when
-- the structure constants are not symmetric in their last two colour slots
-- (`not_wCommBound_ymHermCol`).
import BookProof.Qym.ChapterYangMillsQuarticGateRefutation
import BookProof.Qym.ChapterYangMillsSingleSlotRow
import BookProof.Qym.ChapterYangMillsAbelianGate
-- **The magnetic half at a single-coordinate row**: at the derivative-slot row `2e_{idxD j k a}`
-- the entry of `(B_ia')²` is the square of the Levy-Civita entry (zero for `a' ≠ a`) times the
-- weight `√((β_d+1)(β_d+2))`; the three spatial components of one colour sum to `1` (`0` for
-- `j = k`) times that weight (`sum_magPoly_sq_entry_single`).
import BookProof.Toolbox.ChapterFockWeightedSchurEsa
-- The **graded band calculus** of the product Hermite basis: the ladder operators are
-- first-order band operators, a product of two of them is second order, and therefore the
-- general real quadratic Hamiltonian `fqPoly P Q S b b'` has a matrix that is band-limited
-- in the degree, has boundedly many entries per column, and grows like `deg + 1`.
import BookProof.Toolbox.ChapterHermiteBandCalculus
-- A **graded band matrix passes the weighted Schur gates**: from `M` entries per column, a
-- degree band `D` and the growth `C (deg k + 1)`, the row, column and commutator gates hold
-- with `K = C·M` and `B = C·M·D·(D+2)` for the symbol `w = deg + 1`, so `dΓ(A)` is
-- essentially self-adjoint on the finite-occupation core.
import BookProof.ChapterGradedBandSchurEsa
-- The seam: the matrix of an operator in the `ℕ`-indexed product Hermite basis *is* its
-- band coefficient family, so the second quantization `dΓ(H₁)` of a general real quadratic
-- Hamiltonian on `L²(ℝᵈ)` — an unbounded one-particle operator — is essentially
-- self-adjoint on the finite-occupation core of the Fock space.
import BookProof.ChapterQuadraticFockEsa
-- The Yang–Mills instance: `dΓ(H₁)` of the **abelian** gauge-fixed Yang–Mills Hamiltonian is
-- essentially self-adjoint on the finite-occupation core with no diagonalizing-basis
-- hypothesis, so the single-time package of `ChapterQymTimeIndependentFlow` holds
-- unconditionally there.
import BookProof.Qym.ChapterYangMillsAbelianFockEsa
-- The gravity/Navier–Stokes instance of the same gate: the second quantization of the
-- sum-of-squares one-particle Hamiltonian `½Σκ_jπ_j² + ½Σ_rL_r²` — signed kinetic
-- coefficients included, so the hyperbolic signature is covered — is essentially
-- self-adjoint on the finite-occupation core and generates a unitary group.
import BookProof.ChapterSqSumFockEsa
-- Fibrewise essential self-adjointness **glues**: a deficiency space of an orthogonal
-- direct sum is the direct sum of the fibre deficiency spaces, so if every fibre operator
-- is essentially self-adjoint on its core then `⊕ᵢ Hᵢ` is essentially self-adjoint on the
-- algebraic direct sum of the cores — no relative bound, no comparison operator, no
-- commutator estimate.  Applied to the *whole* continuum Fock space `⊕ₙ L²(ℝⁿ)` of the
-- parcel picture, this upgrades the one-sector statement of
-- `ChapterNavierStokesFockContinuum` to the second-quantized Hamiltonian
-- `ĥ = ∫ w(ξ)a†(ξ)a(ξ)dξ` itself, for an arbitrary measurable field `w`.
import BookProof.ChapterDirectSumEsa
-- A Carleman (flux) criterion for **general lattice hops** `α ↦ α + p − m`, including the
-- non-monotone mode-exchange hop `α ↦ α ± (eᵢ − eⱼ)` produced by a quadratic Hamiltonian
-- coupling two distinct modes.  The flux through the boundary of a multi-index cube now has
-- two layers — outgoing (`obd`) and incoming (`ibd`) — and both are controlled by Bessel
-- multiplicity bounds, so a square-summable solution of a general-hop recursion with a real
-- diagonal and amplitudes `O(N)` at a non-real point vanishes (`ladderH_eq_zero`).
import BookProof.Toolbox.ChapterCarlemanGeneralHop
-- The Hashimoto/SIRK shift-invert selection for the **differential** Navier–Stokes fiber
-- generator: the operator written with `πᵢ = −i ∂/∂uᵢ` and `uᵢ` a genuine multiplication
-- operator on the Hermite core of `L²(du₁du₂du₃)` is symmetric there (Gauss symmetry of the
-- Weyl-ordered polynomial operator), so its closure is the unique self-adjoint extension and
-- the rational-Krylov shift-invert data of the algorithm determine it completely.  This
-- brings the differential realization to parity with the abstract sequence-space layer.
import BookProof.Ns.ChapterNavierStokesDiffHashimoto
-- The `f(R) = (M²/2)R + αR²` (Starobinsky) potentials: the ghost-free scalar–tensor form of
-- the action, the Einstein-frame scalaron potential with its non-negativity, plateau and
-- exponential wall, and the completed square that makes the conformal-mode potential bounded
-- below — together with the resulting `R + αR²` mode Hamiltonian, its essential
-- self-adjointness on a dense maximal domain and the unitary flow Stone's theorem gives it.
import BookProof.Qg.ChapterStarobinskyPotential
-- The scalaron sector with its exponential wall: multiplication by an *arbitrary smooth*
-- real potential — no temperate growth, no boundedness, no semiboundedness — is essentially
-- self-adjoint on the dense compactly supported smooth core of L², the Starobinsky potential
-- being a case in point (it is proved not to be of temperate growth); every localization of
-- `□ + V` is essentially self-adjoint on the Schwartz core; and the `R + αR²` mode
-- Hamiltonian including the scalaron potential is essentially self-adjoint, bounded below by
-- `−M⁴/(16α)`, with a complete unitary flow.
import BookProof.Qg.ChapterScalaronCoreEsa
-- From one particle to the nested Fock space: the sector-wise scalaron Hamiltonian
-- `⊕ₙ ∑ⱼ (V₃(R_c ⱼ) + V(φ ⱼ))` on `⊕ₙ L²(ℝ^(n×2))` is densely defined, symmetric,
-- essentially self-adjoint and generates the unitary group — the one-particle theorem of
-- `ChapterScalaronCoreEsa` glued over the finite-particle sectors by the direct-sum
-- instrument of `ChapterDirectSumEsa`; likewise in the mode (Hermite) realisation.
import BookProof.Qg.ChapterScalaronFockEsa
-- Part F.11: the *second quantization* of that one-particle Hamiltonian on the
-- finite-occupation states over the core: the Fock space `ℓ²(ℕ →₀ ℕ)`, the
-- ladder operators with `[a_j, a_j†] = 1`, `dΓ(A) = Σ ⟪e_j, A e_k⟫ a_j† a_k`, its
-- symmetry and positivity, and its Friedrichs extension.
import BookProof.Toolbox.ChapterFockSecondQuantization
import BookProof.Toolbox.ChapterFermionFock
import BookProof.ChapterGradedFock
import BookProof.ChapterGradedFriedrichs
import BookProof.ChapterGradedHashimoto
import BookProof.Sirk.ChapterKrylovShiftSpan
-- The two Faris–Lavine inequalities for the Navier–Stokes quadratic symbol written as an
-- actual *differential* operator on `L²(du₁du₂du₃)`: the comparison operator is the
-- differential harmonic oscillator `2μ ∑ᵢ (πᵢ² + uᵢ²/4) + 1`, identified with the transported
-- number operator by the polynomial identity `πᵢ² + uᵢ²/4 = aᵢ†aᵢ + ½`; the relative bound
-- `‖Hf‖² ≤ a‖Nf‖² + b‖f‖²` and the form-commutator bound `|⟪f, i[H,N]f⟫| ≤ c⟪f, Nf⟫` hold on
-- the Gauss–polynomial core and on the maximal domain, yielding essential self-adjointness of
-- the differential symbol by the Faris–Lavine criterion applied in `L²(ℝ³)` itself.
import BookProof.Ns.ChapterNavierStokesDiffFarisLavine
-- Step 2 of the scalaron strand: the conformal-mode potential after the *densitized* change
-- of variables `e = y²`.  The transformed potential `V₃(y²)` is still bounded below by
-- `−M⁴/(16α)` (and at `α = 0` still unbounded, so the bound comes from `αR²`, not from the
-- densitization); the half-density unitary of `ChapterQuantumGravityHalfDensity` carries the
-- bounded-energy core of `L²((0,∞), de)` onto that of `L²((0,∞), 2y dy)` and intertwines the
-- two multiplication Hamiltonians, so essential self-adjointness transfers along it; and a
-- pointwise lower bound on a multiplier is semiboundedness of the multiplication operator.
import BookProof.Qg.ChapterScalaronDensitizedTransfer
-- The end-to-end SIRK/Hashimoto reliability assembly (plan §12, Gap 1): the pointwise
-- Crouzeix core `sirk_error_bound_at` weakens the compression-transfer hypothesis to the
-- single Krylov seed, which is where the rational transfer of `ChapterH8` is available; with
-- that, `sirk_end_to_end` carries **no** transfer hypothesis and produces the eq.-(12) bound
-- `‖flow v − V ψ(B) V∗ v‖ ≤ 2C e^{−hm} Dmin ‖v‖` from the isometry, the Krylov invariance of
-- the range and the invertibility of the rational denominator.  One convex Crouzeix domain
-- serves both bounds (`crouzeix_domain_transfer`), the reduced flows converge to the exact
-- one and — for time-independent constants — uniformly in time; the reconstruction step
-- `V ∘ V∗` is the orthogonal projection onto the retained subspace.
import BookProof.Sirk.ChapterSirkEndToEnd
-- The conditional U3/U6 mass arithmetic (softmodes.md): inverse-resolvent intervals,
-- the two-level error |M − Mhat| ≤ E_gap, the margin test Mhat > E_gap, and the
-- dimension-independent envelope.  Pure ℝ arithmetic; the ordered spectral-count and
-- whole-space error inputs stay hypotheses.
import BookProof.Sirk.ChapterMassErrorArithmetic
-- The three bounded mass-gap steps (U3/U4/U5): finite-model count-certified witness,
-- the Courant–Fischer k=1 count, and the absolute one-particle floor in the diagonal model.
import BookProof.Sirk.ChapterFiniteModelWitness
import BookProof.Sirk.ChapterMinMaxCount
import BookProof.Sirk.ChapterAbsoluteFormBound
-- The U5 search census (softmodes.md U5): the recorded gauge-fixed campaign rows from
-- ../unfer transcribed into Lean, with the proof that none supplies a positive margin;
-- the one positive window is the lattice-era diagnostic, emitted physical:false.
import BookProof.Sirk.ChapterWitnessCensus
-- The U2 budget arithmetic (softmodes.md U6 step 3): nondecreasing rational order gives
-- an explicit non-growth guarantee, the real shift schedule is admissible below N/s, and
-- a lower bound on Dmin has the wrong direction for a product in which Dmin multiplies.
import BookProof.Sirk.ChapterBudgetEnvelope
-- The U1 counterchecks as formal examples (softmodes.md U6 step 2): a finite-rank
-- reconstruction of an infinite-dimensional isometry has whole-space error ≥ 1, and a
-- norm limit of finite-rank operators is compact, so `e_R → 0` is a compact-resolvent
-- claim that must not be smuggled into the mass-gap route.
import BookProof.Sirk.ChapterFiniteRankObstructions
-- The U5 strong-coupling witness contract (softmodes.md): an inhabited witness bundles
-- the coupling/cutoff/Krylov/rational/shift data and the full-space, spectral-count and
-- margin obligations; soundness turns it into a strictly positive excitation mass.  No
-- numerical row is instantiated here.
import BookProof.Sirk.ChapterStrongCouplingWitness
-- The multi-shift forward-sequence span identity (plan §12, Gap 4b): the forward sequence
-- `w₀ = v₀`, `wₖ₊₁ = (H − zₖ I) wₖ` of an arbitrary shift schedule spans exactly the standard
-- Krylov subspace, so the choice of shifts changes the basis but never the compressed space.
-- The general principle is the triangular criterion `triangularSpan_eq_krylovSpan`.
import BookProof.Sirk.ChapterSirkMultiShift
-- The restart cycle of the SIRK numerics and its accumulated error (plan §12, Gap 4a): two
-- contractive propagators differing by `ε` in the strong sense differ by at most `n·ε` after
-- `n` restart cycles, so restarting multiplies the `e^{−hm}` per-cycle guarantee by the cycle
-- count and nothing worse.
import BookProof.Sirk.ChapterSirkRestart
-- Whitening independence of the reduced operator (plan §12, Gap 4c): two isometric embeddings
-- with the same range induce the same orthogonal projection, are related by a unitary change
-- of whitening, give unitarily conjugate compressions, and produce literally the same
-- reconstructed SIRK operator `P X P` on the ambient space.
import BookProof.Sirk.ChapterSirkWhitening
-- The Gram whitening the numerics actually performs: the synthesis map of the raw Krylov
-- vectors, its Gram operator/matrix, and the fact that a whitening `T∗GT = 1` is an
-- isometric embedding of the retained subspace — so the whitening-independence theorems
-- above apply to it, and such a whitening exists (plan §12, Gap 4c, existence half).
import BookProof.Sirk.ChapterSirkGramWhitening
-- The numerical Gram cutoff: with an eigendecomposition of the Gram operator and every
-- discarded eigenvalue at most `tol`, every raw Krylov vector lies within `√tol` of the
-- retained subspace, so the geometric truncation parameter `δ` of the module above is
-- bounded by the quantity the code thresholds; and the inverse-square-root embedding
-- `V = W U_R Λ_R^{-1/2}` the solver builds is an isometric embedding of that subspace
-- (plan §12, Gap 4c, the recorded residue).
import BookProof.Sirk.ChapterSirkGramCutoff
-- The Crouzeix domain of the shift-invert (plan §12, Gap 2, the abstract half): the operator
-- the algorithm iterates is the resolvent, so its numerical range — and that of every Krylov
-- compression of it — is fixed by the shift alone.  Positive generator at a real shift `γ > 0`:
-- the real segment `[0, γ⁻¹]`.  Indefinite generator at a non-real shift: the disc of radius
-- `|Im γ|⁻¹`.  Hence the SIRK constants `C`, `Dmin` may be measured uniformly in the reduction
-- order `m`.
import BookProof.Sirk.ChapterSirkSpectralGeometry
-- The same, per physical system (plan §12, Gap 2, the concrete half): the Crouzeix domain of
-- QYM (Friedrichs route, a segment), of NS Eulerian in both the sequence-space and the
-- differential realization, of NS Lagrangian (abstract and the concrete Kato–Rellich model)
-- and of the gauge-fixed `R + αR²` quantum-gravity mode Hamiltonian, whose shift-invert
-- (`qgR2_shiftInvert_selects`) is constructed here for the first time from the ESA-selected
-- extension.
import BookProof.Sirk.ChapterSirkPerSystem
-- The rank-truncated Gram case (plan §12, Gap 4c, the remaining half): truncating the whitened
-- basis is a further compression of the reduced operator, and the transfer identity it breaks is
-- restored up to the discarded part of the seed, so the end-to-end bound survives with one
-- additive term `‖r(X)‖ · ‖v − P v‖`.
import BookProof.Sirk.ChapterSirkTruncation
-- The unitary-group transfer for bounded generators (plan §12, Gap 3, the bounded half): the
-- exponential is Lipschitz on balls of a Banach algebra, `‖exp a − exp b‖ ≤ ‖a − b‖ e^{M}`, so
-- the propagators of two bounded generators differ by at most `|t| ‖a − b‖ e^{|t| M}` — uniformly
-- on every compact time interval.
import BookProof.Sirk.ChapterSirkGroupTransfer

-- `ChapterSirkTrotterKato`: the **unbounded** half of plan §12 Gap 3 — the Trotter–Kato
-- theorem for the unbounded self-adjoint operators of `ChapterStoneResolvent`: strong
-- convergence of the resolvents `(Aₙ − i)⁻¹ → (A − i)⁻¹` implies strong convergence of the
-- unitary flows `e^{−itAₙ} → e^{−itA}`, uniformly for `t` in a bounded interval.
import BookProof.Sirk.ChapterSirkTrotterKato

-- `ChapterSirkTrotterKatoGalerkin`: the Galerkin instance of the transfer — the unitary
-- flows of the Rayleigh–Ritz compressions converge to the flow of the selected generator,
-- uniformly on bounded time intervals (in the regime where the operator is bounded on its
-- domain, as in `ChapterHermiteGalerkinFriedrichs`).
import BookProof.Sirk.ChapterSirkTrotterKatoGalerkin

-- `ChapterSirkLagrangianCanonical`: the two Lagrangian realizations of plan §12 Gap 2 that
-- had essential self-adjointness but no Hashimoto/SIRK companion — the canonical
-- (non-commuting ladder) realization and the Fock/momentum (continuum symbols)
-- realization — get their shift-invert selection, Crouzeix domain and Stone flow.
import BookProof.Sirk.ChapterSirkLagrangianCanonical

-- `ChapterSirkRitzSpectrum`: the spectral reading of the Rayleigh–Ritz limit (plan §12
-- Gap 2, QYM).  The bottom of the spectrum of a bounded self-adjoint operator is the
-- bottom of its numerical range (`sInf_spectrum_eq_rayleighInf`), so the Ritz values of
-- the Hermite/Galerkin truncations converge to the bottom of the spectrum of the operator
-- the algorithm selects.
import BookProof.Sirk.ChapterSirkRitzSpectrum

-- `ChapterSirkRitzMinMax`: the higher Rayleigh–Ritz levels and the Ritz gap (plan §12
-- Gap 2, QYM).  The Courant–Fischer min–max levels of a bounded operator, the levels
-- computed inside a Galerkin truncation, and the convergence of the latter to the former
-- — hence convergence of the computed gap to the min–max gap.
import BookProof.Sirk.ChapterSirkRitzMinMax

-- `ChapterMinMaxSpectrum`: what the computed levels converge *to* (plan §12 Gap 2, QYM).
-- Every Courant–Fischer level of a bounded self-adjoint operator is a point of its
-- spectrum (`minmaxLevel_mem_spectrum`, proved through the continuous functional calculus
-- at a spectral gap), so the limit of the Galerkin min–max levels is a spectral value and
-- the computed gap converges to the difference of two spectral values.
import BookProof.ChapterMinMaxSpectrum

-- `ChapterSirkRitzPerturbation`: the stability half of the same story (plan §12 Gap 2,
-- §13).  Every Courant–Fischer level is 1-Lipschitz in the operator norm, so the min–max
-- gap is 2-Lipschitz: a gap larger than twice the modelling error is a genuine gap of the
-- exact operator, and a Ritz level computed for the model operator inside a truncation
-- bounds the exact level up to that error.  A real shift moves every level by the shift
-- and leaves the gap alone.
import BookProof.Sirk.ChapterSirkRitzPerturbation

-- `ChapterSirkDiffusiveDecay`: the laminar decay rate (plan §12 Gap 2, NS Lagrangian).
-- A coercive generator has `‖e^{−tA} v‖ ≤ e^{−μt} ‖v‖`, and the SIRK compression of a
-- coercive generator is coercive with the same constant, so the reduced model reproduces
-- the decay rate exactly.
import BookProof.Sirk.ChapterSirkDiffusiveDecay

-- `ChapterQgHermiteCore`: the QG one-particle Hamiltonian is well defined on the
-- Gauss–polynomial (Hermite) core (plan §10.6.1, target 1).  The Gaussian tail dominates
-- every exponential, so multiplication by the exponentially growing scalaron potential —
-- and by the full potential of the reduced `(R_c, φ)` sector — maps the core into `L²`,
-- and the core is invariant under the kinetic term.
import BookProof.Qg.ChapterQgHermiteCore

-- `ChapterQgHermiteFriedrichs`: the QG one-particle Hamiltonian `−Δ + W` on the
-- Gauss–polynomial (Hermite) core is symmetric, bounded below by the lower bound of its
-- potential, and therefore has a canonical semibounded self-adjoint (Friedrichs)
-- realization (plan §10.6.1, towards target 4 — existence and canonical choice of the
-- realization, *not* essential self-adjointness).
import BookProof.Qg.ChapterQgHermiteFriedrichs

-- `ChapterQgHermiteOscillatorEsa`: **essential** self-adjointness on the Gauss–polynomial
-- (Hermite) core for the harmonic (conformal-mode) potential, in every dimension, via a
-- general eigenbasis criterion; plus its Stone flow and its stability under bounded
-- perturbations (plan §10.6.1, target 4 for the parabolic potential).
import BookProof.Qg.ChapterQgHermiteOscillatorEsa

-- `ChapterScalaronHermiteEsa`: **essential** self-adjointness on the Gauss–polynomial
-- (Hermite) core for an *exponentially growing* potential — the Starobinsky scalaron
-- potential and the full `V₃(R_c) + V(φ)` sector potential.  The moment/Fourier uniqueness
-- argument is generalized from square-integrable data to data of Gaussian exponential
-- decay, which is what `(W − z)w` satisfies when `W` is unbounded (plan §10.6.1, target 4
-- for the scalaron potential term).
import BookProof.Qg.ChapterScalaronHermiteEsa

-- `ChapterHermiteExpWall`: the negative half of plan §10.6.1, target 2 (which the plan
-- itself flags as "needs restating").  The Kato–Rellich route to essential self-adjointness
-- of `−Δ + V` on the Hermite core is *not available*: along the monomial core family
-- `ψ_N = x^N e^{−x²/4}` the exponential wall grows like `N⁴` while the kinetic term and the
-- conformal-mode oscillator grow only cubically, so the scalaron potential is not
-- relatively bounded with respect to either — not with a small relative bound, and not
-- with any pair of constants.
import BookProof.Toolbox.ChapterHermiteExpWall

-- `ChapterHermiteQuadraticEsa`: the *positive* counterpart of `ChapterHermiteExpWall`, and
-- the unbounded-perturbation half of plan §10.6.1, target 4.  The harmonic potential
-- `‖x‖²/4` is relatively bounded with respect to `−Δ + ‖x‖²/4` with relative constant `1`
-- (`norm_sq_harmPoly_mul_le`, proved from the Gaussian anticommutator identity), hence every
-- continuous potential dominated by `a‖x‖²/4 + b` with `a < 1` — unbounded perturbations
-- included — leaves the Gauss–polynomial (Hermite) core a core
-- (`harmonic_add_subquadratic_essentiallySelfAdjoint`), with growth-form and scaled-oscillator
-- corollaries and the conformal-mode instance `confV_essentiallySelfAdjoint` for `0 < α < 1/2`.
import BookProof.Toolbox.ChapterHermiteQuadraticEsa

-- `ChapterFriedrichsCanonical`: the Friedrichs extension is *canonical* — packaged as a
-- named operator (`friedrichsOp` on `friedrichsDomain`), it is a positive self-adjoint
-- extension, it dominates every symmetric extension whose domain lies in the form domain
-- (`friedrichs_canonical`), and it is therefore the unique self-adjoint extension with that
-- property (`friedrichs_unique_selfAdjoint`); with the QG scalaron instance.
import BookProof.Toolbox.ChapterFriedrichsCanonical

-- Wave (2026-08-24, gate re-run): four modules that existed in the tree but were in no
-- build target — registered here so `lake build` verifies them.
--
-- `ChapterNavierStokesCarleman`: Carleman's criterion for a tridiagonal (Jacobi) operator
-- on `ℓ²(ℕ)` (`∑ 1/|c_n| = ∞ ⇒ essential self-adjointness`, by the telescoping Wronskian),
-- and its Navier–Stokes instance: the half-line realization of the **full** Hamiltonian —
-- symmetric-difference momentum, multiplication modes, hence genuinely non-commuting —
-- is essentially self-adjoint whenever the Navier–Stokes symbol satisfies Carleman's
-- growth condition, with a concrete unbounded (linearly growing) instance.
import BookProof.Ns.ChapterNavierStokesCarleman

-- `ChapterSoftmaxTemperatureMonotone`, `ChapterAttentionResponse`,
-- `ChapterAttentionCapacity`: the attention-layer monotone sharpening law, the
-- vector-valued fluctuation–response law of the head output, and the memory capacity of a
-- head storing `m` separated key–value pairs.
import BookProof.Attention.ChapterSoftmaxTemperatureMonotone
import BookProof.Attention.ChapterAttentionResponse
import BookProof.Attention.ChapterAttentionCapacity

-- Wave (2026-08-24g, plan §9 backlog item 3, the reduction of the unbounded layer to a
-- bounded one).
--
-- `ChapterCayleyTransform`: the **Cayley transform** `V = (A − i)(A + i)⁻¹` of a densely
-- defined self-adjoint operator, built from the resolvents of `ChapterStoneResolvent`: it
-- is unitary, satisfies `V(A + i)ψ = (A − i)ψ`, `1` is not an eigenvalue of `V`,
-- `ran(1 − V) = D(A)` is dense, and `A = i(1 + V)(1 − V)⁻¹`.
import BookProof.ChapterCayleyTransform

-- `ChapterCayleyInverse`: the converse — the basic criterion "symmetric with `A ± i` onto
-- ⇒ self-adjoint", and the inverse Cayley transform of a unitary `V` with `1 − V`
-- injective, which is self-adjoint on `ran(1 − V)`; the two constructions are mutually
-- inverse, so the unbounded layer is faithfully encoded by a bounded (unitary) object.
import BookProof.ChapterCayleyInverse

-- `ChapterCayleySpectralModel`: composing the two previous modules with the bounded
-- spectral theorem of `ChapterSpectralMultiplication` — the resolvent `(A + i)⁻¹` is the
-- *continuous* function `(1 − z)/(2i)` of the Cayley transform, so an unbounded
-- self-adjoint operator whose Cayley transform has a cyclic vector is multiplication by
-- `i(1 + z)/(1 − z)` on `L²(μ)`, stated through the bounded symbol pair `(g, h)`.
import BookProof.ChapterCayleySpectralModel

-- Wave (2026-08-25d, plan §12.2 Gap 5 — the physical-subspace (BRST) leakage of the
-- truncated dynamics, quantified at the level of the generators).
--
-- `ChapterBrstTruncationLeakage`: for bounded self-adjoint generators the unitary flow
-- `e^{-itH}` carries a commuting BRST charge along, so the exact dynamics leaks nothing; a
-- Duhamel estimate then bounds the leakage of the *truncated* flow `e^{-itPHP}` by
-- `‖Ω‖ ‖(1 − P)HP‖ ‖x‖ t` — the rate is the block of the Hamiltonian the truncation
-- discards — with a restart version accumulating linearly in the number of cycles and a
-- bridge that discharges the `ε` hypothesis of `ChapterSirkRestart.brst_leakage_bound`.
import BookProof.ChapterBrstTruncationLeakage

-- Wave (2026-08-25e, plan §10.6.1 target 3 — the Carleman flux extension to
-- **unbounded-hop** (infinite-range) Hermitian kernels).
--
-- `ChapterCarlemanUnboundedHop`: the earlier flux modules (`ChapterHermiteCarlemanEsa`,
-- `ChapterCarlemanTwoStep`, `ChapterCarlemanGeneralHop`) all assume a *finite* hop range.
-- Here the cut flux of a Hermitian kernel `a n k` on `ℕ` is bounded by an amplitude
-- envelope `A N` times a "cut mass" weighted by the tails `Θ` of a hop profile `θ`, so a
-- square-summable solution of `∑ₖ a n k u k = z u n` at a non-real `z` vanishes whenever
-- `θ` has finite first moment and `∑ 1/A = ∞` (Carleman's condition) — the diagonal is
-- unconstrained.  Transported to `ℓ²(ℕ)` this gives triviality of both deficiency spaces,
-- essential self-adjointness on the finite-mode core and a Stone flow, and the module ends
-- with a genuinely infinite-range instance: arbitrary real diagonal with off-diagonal
-- entries `(1 + min n k) ρ^{|n−k|}`, `0 ≤ ρ < 1`, every row of which has infinitely many
-- non-zero entries.
import BookProof.Toolbox.ChapterCarlemanUnboundedHop

-- Wave (2026-08-25f, plan §12.2 Gap 5 — the BRST leakage for an **unbounded** Hamiltonian).
--
-- `ChapterBrstUnboundedLeakage`: the previous leakage module assumes a bounded generator.
-- Here the exact generator is an arbitrary unbounded self-adjoint operator `T` with its
-- Stone group `e^{-itT}`, and the truncated generator is the compression `P T P` to a
-- finite-dimensional retained subspace of the domain — the finite-`m` object the solver
-- integrates.  A Duhamel estimate against the strongly continuous group gives the flow
-- error `‖e^{-itPTP}x − e^{-itT}x‖ ≤ ‖(1 − P)TP‖ ‖x‖ t` and the leakage bound
-- `‖Ω(e^{-itPTP}x)‖ ≤ ‖Ωx‖ + ‖Ω‖ ‖(1 − P)TP‖ ‖x‖ t` for an observable commuting with the
-- exact group: both are controlled by the discarded off-diagonal block alone.
import BookProof.ChapterBrstUnboundedLeakage

-- Wave (2026-08-25g, plan §10.6.2 item 4 — the BRST-*reduced transfer*).
--
-- `ChapterBrstReducedTransfer`: the evolution must map the physical subspace to itself and
-- descend to BRST cohomology `ker Ω / closure (range Ω)` (the §10.3 caveat).  For a bounded
-- nilpotent BRST charge `Ω` and any family commuting with it, the closed and the exact
-- states are invariant (the latter by a continuity argument), so the family induces a map
-- on cohomology; for a one-parameter isometric group this reduced transfer is a group of
-- linear automorphisms preserving the quotient (BRST) norm.  Instantiated at the Stone
-- group `e^{-itT}` of an unbounded self-adjoint Hamiltonian commuting with `Ω`.
import BookProof.ChapterBrstReducedTransfer

-- Wave (2026-10-31, `softmodes.md` Phase 1, missing input 2 — the quotient norm).
--
-- `ChapterBrstHarmonicDecomposition`: the status note of Phase 1 requires the BRST quotient
-- norm to come from the *harmonic* representative rather than from `infDist`.  For a bounded
-- nilpotent charge on a complex Hilbert space the Hodge decomposition is proved, not assumed:
-- `(closure (range Ω))ᗮ = ker Ω†` and `(closure (range Ω†))ᗮ = ker Ω`, so the harmonic states
-- `ker Ω ⊓ ker Ω†` are a direct complement of the exact ones inside the physical subspace
-- (`exactStates ⊔ harmonicStates = physicalStates`) and the three summands span the space
-- (`harmonic ⊔ exact ⊔ coexact = ⊤`, pairwise orthogonal).  The harmonic representative
-- `x − P_exact x` is computed, is harmonic for closed `x`, depends only on the class, and
-- `infDist x (exactStates Ω) = ‖x − P_exact x‖` — the quotient norm *is* the harmonic norm.
-- The identification `closure (range Ω) = span{∂ᵢφ}` and the stability of `θ∞` under the
-- elimination are not claimed.
import BookProof.ChapterBrstHarmonicDecomposition

-- Wave (2026-10-31, `softmodes.md` Phase 1 — the unbounded charge).
--
-- `ChapterBrstUnbounded`: the Hodge decomposition of the preceding module reproved for a
-- **closed densely defined** nilpotent charge `Om : H →ₗ.[ℂ] H`, which is what a
-- field-theoretic (cubic differential) charge is.  Closedness of the graph closes the physical
-- subspace (`isClosed_physicalStates`), nilpotency keeps the exact states inside it
-- (`exactStates_le_physicalStates`), and density of the domain makes the Hilbert adjoint a
-- function and yields `(closure (range Ω))ᗮ = ker Ω†` (`exactStates_orthogonal`).  From there the
-- bounded results carry over verbatim: `exactStates ⊔ harmonicStates = physicalStates`,
-- `harmonic ⊔ exact ⊔ coexact = ⊤` with pairwise orthogonal summands, the harmonic
-- representative depending only on the class, and `infDist x (exactStates Ω) = ‖harmonicPart x‖`.
-- What is *not* claimed is von Neumann's identification `closure (range Ω†) = (ker Ω)ᗮ`; only the
-- inclusion `closure (range Ω†) ≤ (ker Ω)ᗮ` is proved, so the coexact sector is defined as
-- `(ker Ω)ᗮ`.
import BookProof.ChapterBrstUnbounded

-- Wave (2026-11-01, `softmodes.md` Phase 1 item 1 — the descent, now for the unbounded charge).
--
-- `ChapterBrstReducedTransferUnbounded`: closes the gap the status note of that phase records
-- ("What remains bounded-only is the **descent**, not the decomposition").  The unbounded form
-- of `[H, Ω] = 0` splits in two, and neither half can be dropped: `DomPreserve Om U` (the
-- evolution maps the domain into itself — without it `Ω (U y)` is not even a term) and
-- `StrongCommute Om U hdom` (`U (Ω y) = Ω (U y)` on the domain).  From them:
-- `physicalStates_invariant` / `exactStates_invariant` (continuity of `U`, not boundedness of
-- `Ω`, carries the range into its closure), `reducedMap`, the group `transfer` with
-- `transfer_zero` / `transfer_comp` / `transfer_apply_transfer` / `transfer_bijective`, the
-- quotient-norm preservation `infDist_exactStates_eq_of_comm_explicit`, and the Stone instance
-- `stoneTransfer` with `stoneTransfer_zero` / `stoneTransfer_comp` /
-- `stoneTransfer_bijective` / `stoneU_mem_physicalStates_of_comm_explicit` and
-- `infDist_exactStates_stoneU_eq_of_comm_explicit`.  The evolution stays bounded throughout —
-- only `Ω` is unbounded — which is why the closure and isometry arguments survive verbatim.
import BookProof.ChapterBrstReducedTransferUnbounded

-- `ChapterBrstYmCommute` (2026-11-03): the **constraint half** of `[H, Ω] = 0` for the
-- concrete Yang–Mills model — the input `ChapterBrstReducedTransfer`/
-- `ChapterBrstReducedTransferUnbounded` list as their remaining hypothesis.  On the
-- `99 = 3 + 24 + 72` coordinates of `book.tex:7045` it realizes the Gauss generators `𝒢_d` as
-- derivations of `ℂ[X_0…X_98]` **extended to the jet coordinates** `∂_j A_{ka}` (without the
-- extension the magnetic part of `H` leaves `X_D · (f A A)` cross terms in `[Σ B², 𝒢_d]`
-- uncancelled), proves `[𝒢_c, 𝒢_e] = Σ_h f_{ceh} 𝒢_h` block-by-block through the contracted
-- field identity `field_identity_C`, builds the `ConstraintAlgebra` instance, and concludes
-- `Ω² = 0` for `Ω = i • brstCharge G.f 𝒢 χ β` on `ℂ[X_0…X_98] ⊗ Λ(ℂ⁸)`.  The two Casimir
-- lemmas of the Hamiltonian half (`[Σ π², 𝒢_d] = 0`, `[Σ B², 𝒢_d] = 0`) are stated as the
-- remaining step in the module header, with the route.
import BookProof.ChapterBrstYmCommute

-- Wave (2026-11-02, `softmodes.md` Phase 1 item 3 — "longitudinal = exact").
--
-- `ChapterBrstLongitudinal`: the identification item 3 asks for, as far as the algebraic
-- realization of `book.tex` carries it.  The gauge orbit splits into the longitudinal gradient
-- (`longitudinalGaugeVec`, the field-independent `−∂_μ α_a`) and the non-abelian remainder
-- (`gaussVec_eq_longitudinal_add_comm`, `commGaugeVec_eq_zero_of_abelian`), so for `f = 0` the
-- orbit *is* the longitudinal span.  The charge collapses to its derivative term in that case
-- (`bookOmega_abelian`), and the canonical relation `bookCCR` then fixes its commutator with the
-- field: `comm_bookOmega_Afield` is `[Ω, A_{μa}] = −i · dChi G μ a`, with no commutator piece —
-- the BRST variation of the field *is* the ghost-dressed longitudinal direction.  Hence
-- `longitudinal_mem_exactStates_of_physical`: applied to a BRST-closed state the longitudinal
-- direction is BRST-exact, i.e. its class in `brstCohomology` is zero — the plan's "no
-- longitudinal soft zero-mode" at the level the algebraic realization supports.  The converse
-- inclusion (`closure (range Ω) = span{∂ᵢφ}` as subspaces of a completed `H_phys`) and the
-- non-abelian commutator are not claimed; the observation half is
-- `ChapterBrstHarmonicDecomposition.no_longitudinal_zero_mode`.
import BookProof.ChapterBrstLongitudinal

-- 2026-11-06: the *equality* `closure (range Ω) = span{∂ᵢφ}` in a model that has both a
-- derivative and a Hilbert space (`BookProof.BrstLongitudinalExact`): fields on the periodic
-- lattice `Fin (n+1) → ℂ`, the cyclic difference `∂f(j) = f(j+1) − f(j)`, and the nilpotent
-- charge `Ω(x, y) = (0, ∂x)` (ghost-raised derivative; the abelian derivative-gauge charge with
-- the ghost dressing kept).  `range_derivLin` proves `range ∂ = {f | ∑ⱼ f(j) = 0}` — the Hodge
-- content, with the converse given explicitly by the cumulative sum (`derivLin_cumFun`) — and
-- `exactStates_eq_longitudinal` is the identification: `exactStates Ω = ⊥ × {f | ∑ f = 0}`.
-- The surviving gauge-field mode is the constant one (`physicalStates_eq`), so no longitudinal
-- mode is left in the cohomology.  The 3+1 continuum statement still needs the unbounded charge
-- and the field Hilbert space; that boundary is in the module docstring.
import BookProof.BrstLongitudinalExact

-- Wave (2026-08-25h, plan §10.6.2 item 4 / QG Part F — the concrete 3D gauge-fixed
-- *gravity* Hamiltonian and its BRST charge).
--
-- `ChapterQuantumGravity3DGauge`: the gauge-fixed 3D gravity Hamiltonian written on the
-- Gauss–polynomial core of `L²(ℝ⁸⁴)` (`84 = 4 + 16 + 64` densitized-tetrad coordinates),
-- with the Weyl-ordered coordinate/momentum products, the canonical commutation relations
-- `[x_j, π_k] = i δ_{jk}`, symmetry of the Hamiltonian on the core and the Friedrichs
-- extension of its elliptic (positive-signature) truncation.  The physical signature is
-- indefinite, so no Friedrichs claim is made for the full operator.
import BookProof.Qg.ChapterQuantumGravity3DGauge
-- `ChapterQg3DGaugeEsa` (plan §10.2b, the one-particle step of the QG ESA programme):
-- the gravity Hamiltonian of the previous module is *quadratic* in the canonical pair —
-- the torsion potential is a sum of squares of linear forms — so it is an instance of the
-- general real quadratic Hamiltonian of `ChapterFullQuadraticEsa`.  Hence it is essentially
-- self-adjoint on the Gauss–polynomial core of `L²(ℝ⁸⁴)` for *every* real signature, in
-- particular for the physical hyperbolic one, and generates a complete unitary flow.
import BookProof.Qg.ChapterQg3DGaugeEsa
-- `ChapterYangMillsAbelianEsa` (plan 2026-09-04f next step 1): the **abelian**
-- (`f_abc = 0`) gauge-fixed Yang–Mills Hamiltonian `½Σπ² + ½ΣB²` of
-- `ChapterYangMillsHermite` is quadratic in the canonical pair — the abelian magnetic
-- field is a linear form in the coordinates — hence an instance of the general real
-- quadratic Hamiltonian of `ChapterFullQuadraticEsa`.  It is therefore essentially
-- self-adjoint on the Gauss–polynomial core of `L²(ℝ⁹⁹)`: the Friedrichs extension is the
-- unique self-adjoint realization, and it generates a complete unitary flow.
import BookProof.Qym.ChapterYangMillsAbelianEsa
-- `ChapterYangMillsCertificateSeam` (plan 2026-09-04f next step 2): the certificate→theorem
-- seam.  One emitted line of exact decimals (truncation order, certified level gap, Schur
-- coupling bound, two uniform Gershgorin tail numbers) is parsed exactly, its arithmetic
-- side conditions are discharged by kernel-checkable rational arithmetic, and — given the
-- enclosure hypotheses the certificate asserts for the matrix elements — the nested-Fock
-- Yang–Mills conclusion of `ChapterSchurGershgorinGap` follows with the explicit constant
-- `μ − ε`.  No displayed Ritz value is read as a lower bound.
import BookProof.Qym.ChapterYangMillsCertificateSeam
import BookProof.Qym.ChapterYangMillsLiveCert
import BookProof.Qg.ChapterQgPhysicalSectorIdentity
-- `ChapterQgCouplingDGammaSum` (plan QG-3.2-exec (i)): the coupling sum in differing
-- bases — second quantization is additive in the one-particle datum, so the lifted
-- coupling is a single `dΓ`, with an unconditional Friedrichs extension and essential
-- self-adjointness on the finite-occupation core whenever the *total* one-particle
-- operator is diagonal in the working basis.
import BookProof.Qg.ChapterQgCouplingDGammaSum
-- `ChapterConformalSignFlip` (plan QG-2 / 29f Case B): the sign bookkeeping of the
-- densitized conformal direction — `H ↦ −H` reflects the spectral parameter, essential
-- self-adjointness is invariant under it, and a real shift only translates the parameter.
-- So the wrong-sign-kinetic fiber `−K + V` is ESA iff the positive-kinetic `K − V` is.
import BookProof.ChapterConformalSignFlip
-- `ChapterDirectSumEdge` (plan QG-3.4, derived case): the edge of an orthogonal direct
-- sum.  On the algebraic direct sum of the fibre cores both the squared norm and the
-- energy are finite sums over the support, so fibre form bounds `⟪u, Hᵢu⟫ ≥ νᵢ‖u‖²` glue:
-- any common lower bound `ν ≤ νᵢ` is an edge of `⊕ᵢHᵢ`, strict when `ν > 0`.
import BookProof.ChapterDirectSumEdge
-- `ChapterQgMultiHalfDensity` (plan QG-1): the multi-dimensional half-density unitary.
-- The densitized change of variables `(y, ξ) ↦ (y², ξ)` — the conformal coordinate
-- squared, all other field directions untouched — is measure preserving from `(2y dy) ⊗ μ`
-- to `de ⊗ μ`, hence a Hilbert-space unitary of the corresponding `L²` spaces; it carries
-- the bounded-energy cores onto each other, intertwines the physical and densitized
-- multiplication operators, and so runs the Part D.4 transfer on the field space.
import BookProof.Qg.ChapterQgMultiHalfDensity

-- `ChapterQuantumGravityBrstCharge`: the BRST charge of that field space.  The abstract
-- theorem `brst_full_nilpotent` gives `Ω² = 0` for `Ω = Σ_a G_a χ_a − ½ Σ f_{abe} χ_a χ_b β_e`
-- whenever the constraints close into a Lie algebra with real structure constants obeying
-- the Jacobi identity.  It is instantiated on `ℂ[x₀,…,x₈₃] ⊗ Λ(ℂ¹⁹)` — the polynomial core
-- tensored with the `ℤ₂¹⁹` ghost occupation space — with the `gl(84)` constraint generators
-- `x_j ∂_k`, and specialized to a concrete non-abelian family (`aff(1)`), so the
-- construction is not vacuous.
import BookProof.Qg.ChapterQuantumGravityBrstCharge

-- Wave (2026-08-26, plan §10.6.1 / §10.6.2 item 2 — the `R + αR²` Hamiltonian on the
-- *compactly supported smooth* core).
--
-- `ChapterQgOneParticleCcEsa`: essential self-adjointness of `−Δ + ‖x‖²/4 + V` on the core
-- `C_c^∞(ℝᵈ)` of `L²(ℝᵈ)`, for every smooth `V` dominated by `a‖x‖²/4 + b` with `a < 1`.
-- The Gauss–polynomial (Hermite) core statement of `ChapterHermiteQuadraticEsa` is
-- transported down to the smaller compactly supported core by a graph-norm cut-off
-- argument (`deficiencyTrivialAt_of_graphApprox`, `exists_cc_graph_approx`), which is what
-- the applications and the second quantisation use: the conformal mode (`confVCc_esa`), the
-- reduced `(R_c, φ)` sector (`sectorQuadCc_esa`), the `n`-particle sector
-- (`qgNParticleCc_esa`) and the finite-particle Fock space (`qgFockCc_esa`), each with its
-- Stone flow.  The exponentially growing scalaron wall is not covered — only the quadratic
-- potential class that the Hermite core provides.
import BookProof.Qg.ChapterQgOneParticleCcEsa

-- Wave (2026-08-26b, plan §10.6.2 item 3 / QG Part E — the graded Fock space).
--
-- `ChapterQuantumGravityFock`: the book's graded quantum-gravity Fock space
-- `Γˢ(L²(ℝ⁸⁴×ℤ₂¹⁹)) ⊗ Γᵃ(L²(ℝ⁸⁴×ℤ₂¹⁹))`.  The bosonic half is reused from
-- `ChapterFockSecondQuantization`; the new content is the fermionic (ghost) half and the
-- `ℤ₂` grading: the Jordan–Wigner sign, the ladder operators `fermAnn`/`fermCre` with the
-- canonical anticommutation relations (`car_fermAnn_fermCre`, `car_fermAnn_fermCre_of_ne`,
-- `car_fermAnn_fermAnn`, `car_fermCre_fermCre`) and the adjoint pairing
-- (`inner_fermCre_left`), the parity operator `fermGrade` with the oddness of the ladder
-- operators, the graded bracket `superBracket`, the graded state space `QGGraded` with
-- `qgCCR` / `qgGhostCar`, and the graded Fock Hamiltonian `qgGradedHam` — essentially
-- self-adjoint (`qgGradedFock_esa`) with its unitary group (`qgGradedFock_stone_flow`) and
-- no positivity or boundedness assumption on the boson or ghost energies.
import BookProof.Qg.ChapterQuantumGravityFock

-- Wave (2026-08-26c, plan §10.6.2 item 4 — the last join): a **bounded** nilpotent BRST
-- charge on the *completed* graded Hilbert space `ℓ²(GradedIdx)`, so that the reduced
-- transfer of `ChapterBrstReducedTransfer` (which needs a bounded charge on a complete
-- space) applies to a concrete gravity object.
--
-- `ChapterQgBrstCompleted`: a bounded weighted-shift calculus on `ℓ²` (`wshift`), the
-- dressed ghost creation operators `brstTerm` with `brstTerm_comp_self` /
-- `brstTerm_anticomm`, the charge `qgBrstCharge` with `qgBrstCharge_nilpotent` and
-- `qgBrstCharge_ne_zero`, the commuting unitary group `qgPhase` (`qgPhase_zero`,
-- `qgPhase_group`, `qgPhase_isometry`, `qgPhase_comm_brst`, `qgPhase_single`) and the
-- reduced transfer `qgBrstTransfer` with `qgPhase_mem_physicalStates`,
-- `qgBrstTransfer_comp`, `qgBrstTransfer_bijective` and `qgBrstTransfer_infDist`.
import BookProof.Qg.ChapterQgBrstCompleted

-- Wave (2026-08-26d, plan §10.6.1 / §10.6.2 item 2 — the exponential scalaron wall).
--
-- `ChapterWeakSecondDerivative`: a self-contained one-dimensional distributional regularity
-- toolkit — the du Bois-Reymond lemmas (`ae_eq_const_of_integral_deriv_smul_eq_zero`,
-- `ae_eq_affine_of_integral_deriv2_smul_eq_zero`), integration by parts against the
-- primitive of a merely locally integrable function
-- (`integral_deriv_mul_indefiniteIntegral`) and the regularity theorems
-- `exists_ae_eq_doubleAntideriv_add_affine` / `exists_deriv2_of_weak_eq`: an `L¹_loc` weak
-- solution of `u'' = c·u` with continuous `c` agrees a.e. with a genuine `C²` solution.
--
-- `ChapterScalaronWallEsa`: with that regularity in hand, the *non-perturbative* route to
-- the Starobinsky wall.  `−d²/dx² + V` is essentially self-adjoint on the compactly
-- supported smooth core of `L²(ℝ)` for **every** smooth `V ≥ 0`
-- (`wallHam_essentiallySelfAdjoint`), with no growth hypothesis: a deficiency vector solves
-- `W'' = (V ∓ i)W`, so `|W|²` is convex, non-negative and integrable, hence zero
-- (`eq_zero_of_convexOn_nonneg_integrable`, `ode_solution_eq_zero`).  This covers the
-- exponentially growing scalaron potential (`starobinskyWall_esa`,
-- `starobinskyWall_stone_flow`), which no perturbative comparison with the harmonic core
-- can reach (`ChapterHermiteExpWall`).
import BookProof.ChapterWeakSecondDerivative
import BookProof.Qg.ChapterScalaronWallEsa

-- Wave (2026-08-26g, plan §13 — the certified numerical bounds and the mass gap).
--
-- `ChapterSirkFinitePrecision`: the finite-precision certificate layer (T1–T5).  The
-- Rayleigh–Ritz residual bound `exists_eigenvalue_dist_le_residual` (Parlett: the
-- *computed* vector against the *exact* operator), the eigendecomposition backward
-- error with Weyl in enclosure form (`backward_error_weyl`,
-- `backward_error_weyl_symm`), the unconditional Ritz upper bound
-- `ground_le_rayleigh` and its honest lower-bound counterpart `temple_lower_bound`
-- (Temple's inequality — the informal `λ₀ ≥ θ − ‖r‖` is not valid on its own), the
-- Cauchy–Schwarz observable propagation `observable_propagation(_band)` and the
-- interval-enclosure core `CertInterval` with its arithmetic soundness theorems.
--
-- `ChapterSirkCertifiedGap`: the certified mass gap of the *truncated* Hamiltonian
-- (T6, T7).  The parity split as an exact symmetry (`paritySector`,
-- `paritySector_invariant`, `sectorRestrict_isSymmetric`), the sector ground energy
-- `sectorGround` with its spectral identification `sectorGround_eq_inf_eigenvalues`,
-- Temple inside a sector (`sectorGround_ge_temple`), the certified-gap theorem
-- `certified_parity_gap` with `certified_parity_gap_pos`, the nested-selection block
-- lemma `resolvent_commutes_parity` / `resolvent_mapsTo_paritySector`, the stopping
-- rule `certifiedGap_tendsto` / `certifiedGap_eventually_pos` / `certifiedGap_sound`,
-- and the instantiation from an emitted certificate (`GapCertificate`,
-- `qcdG2M4_certified_gap`).  The continuum (gap-preserving norm-resolvent) leg stays
-- the recorded boundary: every statement is about the finite-dimensional truncation.
import BookProof.Sirk.ChapterSirkFinitePrecision
import BookProof.Sirk.ChapterSirkCertifiedGap

-- Wave (2026-08-27, plan §12.4 — the per-system end-to-end SIRK bound).
--
-- `ChapterSirkPerSystemFlowBound`: the composition of `ChapterSirkEndToEnd` (the assembly,
-- Gap 1) with `ChapterSirkPerSystem` (the Crouzeix domain of each physical shift-invert,
-- Gap 2) into one named flow-error theorem per system — `ym_sirk_flow_error_bound` (QYM,
-- the Friedrichs route, `Σ = [0, γ⁻¹]`), `ns_sirk_flow_error_bound` and
-- `nsDiff_sirk_flow_error_bound` (NS Eulerian, sequence space and differential),
-- `lagrangian_sirk_flow_error_bound` / `diagKR_sirk_flow_error_bound` (NS Lagrangian) and
-- `qgR2_sirk_flow_error_bound` (QG) — plus the `m → ∞` convergence corollaries
-- `ym_sirk_flow_error_tendsto_zero` / `qgR2_sirk_flow_error_tendsto_zero`.  The order-`m`
-- data is bundled as `RationalScheme` / `IsSirkScheme` (non-vacuous:
-- `isSirkScheme_trivial`), and the two adjoint side conditions the earlier statements
-- carried are now derived from isometry alone (`adjoint_comp_self_of_isometry`,
-- `norm_adjoint_apply_le_of_isometry`).  Crouzeix's inequality and the `e^{−hm}`
-- deformation remain named hypotheses (fields `cxX`, `cxB`), never axioms.
import BookProof.Sirk.ChapterSirkPerSystemFlowBound

-- Wave (2026-08-27, attached plan: essential self-adjointness of `-Δ + V` for a fast-growing,
-- non-polynomial potential by the Simader–Faris–Lavine cutoff/commutator energy method).
--
-- `ChapterSchrodingerCutoffEsa`: the one-dimensional cutoff argument, carried out with no
-- unproved input.  It supplies the plan's Milestone 2 (the operator `-f'' + V f` on the
-- compactly supported twice-differentiable core, and its symmetry `schrodingerOp_symmetric`),
-- Milestone 3 (the rescaled smooth cutoff with `|χ_R'| ≤ C/R`, `exists_scaled_cutoff`),
-- Milestone 4 (`cutoff_energy_estimate`: `∫_{[-R,R]} |u|² ≤ (2C²/R²)‖u‖²_{L²}` for a
-- square-integrable classical solution of `-u'' + V u = z u` with `Re z + 1 ≤ V`) and
-- Milestone 5 (`l2_classical_solution_eq_zero`: the limit `R → ∞`).  Milestone 1, the abstract
-- Hilbert-space criterion, is already in the project as `EssentiallySelfAdjointOn` /
-- `DeficiencyTrivialAt` of `BookProof.ChapterFarisLavine`, so it is not duplicated here.
-- The application is `schrodinger_exp_deficiency_trivial` for `V(x) = eˣ + e⁻ˣ`.
import BookProof.ChapterSchrodingerCutoffEsa

-- Also from that wave: the plan's headline object as an actual essential-self-adjointness
-- statement.  `ChapterExpPotentialEsa` verifies that `V(x) = eˣ + e⁻ˣ` is smooth and bounded
-- below and reads off `expPotential_esa` — `-d²/dx² + (eˣ + e⁻ˣ)` is essentially self-adjoint
-- on the compactly supported smooth core of `L²(ℝ)` — together with its unitary flow
-- `expPotential_stone_flow` and the `cosh` restatement `coshPotential_esa`, from the
-- no-growth-restriction theorem `wallHam_essentiallySelfAdjoint_of_bddBelow` already in the
-- project.
import BookProof.ChapterExpPotentialEsa

-- And the packaging lemma §9 item 1 of `CONSOLIDATED_PLAN.md` asked for.
-- `ChapterWallEsaSemibounded` supplies the Green identity on the compactly supported smooth
-- core (`⟪(-d²/dx² + V) f, f⟫ = ∫ |f'|² + ∫ V |f|²`, one integration by parts) and reads off
-- `wallHamBddBelow_semibounded`: if `V ≥ -c` then the quadratic form of `wallHam V hV` is
-- bounded below by `-c`.  This is the semiboundedness the Hashimoto/SIRK shift-invert schemes
-- work with, promised by the `ChapterWallEsaBddBelow` docstring and previously absent.
import BookProof.ChapterWallEsaSemibounded

-- Wave (2026-08-27d, plan §13.7 — the instantiation seam and the table around T6).
--
-- `ChapterSirkCertificateReader` (T8): the reader that was missing between the kernel's
-- certificate emitter and the Lean T6 theorem.  Decimal literals are parsed *exactly*
-- (`Decimal`, `parseDec`: a mantissa and a power of ten, so `-0.4231` is `-4231/10^4`) —
-- no `Float` appears anywhere — and `parseCertificate` turns emitted NDJSON into the two
-- sector records, from which `ndjsonLower` reads the certified lower bound
-- `θᵒ − θᵉ − (δᵒ + δᵉ)`.  `gap_ge_of_ndjson` / `gap_pos_of_ndjson` are T6 consumed through
-- the reader: conditional on the enclosures the certificate asserts, and about the
-- truncated operator only.  `formatExample_parse` / `formatExample_lower` /
-- `formatExample_certified_gap` work the wire format through end to end on the recorded
-- `g = 2`, `m = 4` aggregates (measured gap 1.9875, width 0.0555, lower bound 1.932).
import BookProof.Sirk.ChapterSirkCertificateReader

-- `ChapterSirkGapTable` (T11, T12): the table around T6 and the finite-size extrapolation.
-- `gap_le_of_certificate` adds the upper half of T6, so with the reverse enclosures a
-- certificate *encloses* the gap (`certified_gap_mem_interval`); `certified_gap_table` and
-- `certified_gap_table_interval` state that per coupling constant, and
-- `qcdG2M4_strongCoupling_consistent` checks the one recorded row against the analytic
-- strong-coupling value (`g²/2 = 2` does lie in the certified window `[1.932, 2.043]`).
-- `richardson`, `richardson_exact` and `richardson_error` are the conditional
-- Richardson-extrapolation theorem the plan asks for (with the plan's ratio corrected to
-- `(l₂/l₁)^p − 1`); the evaluation `richardson_qym_g4` on the recorded finite-size data is
-- a numerical record, not a claim about the thermodynamic limit.
import BookProof.Sirk.ChapterSirkGapTable

-- `ChapterSpectralGapStability` (plan §13.7, the continuum leg — its abstract core).  The
-- quantitative gap `GapAt A lam d` (`d‖x‖ ≤ ‖Ax − λx‖`) degrades by at most the
-- perturbation (`gapAt_perturb`) and survives an operator-norm limit with no loss at all
-- (`gapAt_of_tendsto`); for a bounded self-adjoint operator a positive quantitative gap at a
-- real `λ` keeps `λ` out of the spectrum (`notMem_spectrum_of_gapAt`, proved from
-- injectivity, closed range and symmetry).  Together:
-- `notMem_spectrum_of_uniform_gap` and `spectrum_disjoint_of_uniform_window` — a uniform gap
-- of the approximants is inherited by the limit.  This is the implication the continuum leg
-- needs; whether the truncation family converges in the required sense is the open analytic
-- question and is asserted nowhere.
import BookProof.ChapterSpectralGapStability

-- `ChapterFockOneParticleGap` (CONSOLIDATED_PLAN.md, top work package — "Hashimoto
-- observable to the real-Hamiltonian gap").  The **one-particle** observable and its free
-- nested-Fock lift, in the algebraic Fock space of `ChapterFockSecondQuantization`.  For a
-- one-particle Hamiltonian diagonal in the chosen basis (`diagCol e`, the free
-- outer-particle hypothesis) the second quantization is diagonal on configurations with
-- eigenvalue `Σ_k β_k e_k` (`dGamma_diagCol_single`, `dGamma_diagCol_apply`); the vacuum has
-- energy zero (`dGamma_diagCol_vac`, `numberOp_vac`); a one-particle creation has energy
-- exactly `e k` (`dGamma_diagCol_one_particle`, `fock_energy_one_particle`); the further
-- shift `h₊ ↦ h₊ + μ` is exactly the number-operator shift `dΓ(h₊) + μN`
-- (`dGamma_diagCol_shift`).  Hence the **free `dΓ` lift**: with `h₊ ≥ μI ≥ 0` every
-- vacuum-orthogonal finite-particle state has Fock energy at least `μ‖·‖²`
-- (`fock_gap_quadForm`, `fock_gap_of_one_particle_gap`).  Nested certified bands with
-- vanishing widths that all enclose the lowest positive one-particle energy of one *fixed*
-- operator determine it (`band_endpoints_tendsto`, `le_of_band`), and the composition is
-- `fock_mass_gap_of_certified_bands`, instantiated at the recorded `g = 2, m = 4`
-- certificate number in `qcdG2M4_fock_gap_of_one_particle_enclosure`.
-- `sInf_nonvacuumEnergies` identifies the free Fock gap with the one-particle edge;
-- `fock_gap_of_operator_spectral_edge` and `fock_mass_gap_of_certified_bands_operator` run
-- the same argument from a bounded self-adjoint one-particle operator with an eigenbasis,
-- with the bands enclosing `sInf (spectrum ℝ A)`; and
-- `one_particle_edge_ge_of_parity_certificate` makes the parity-to-one-particle
-- representation translation an explicit hypothesis rather than an appeal to a generic
-- parity gap.  The enclosure of the *infinite* operator's one-particle edge by the finite
-- certificate is a hypothesis of these theorems, never a conclusion: `1.932` remains a
-- certified truncated number and no mass gap of the physical Hamiltonian is claimed.
import BookProof.Toolbox.ChapterFockOneParticleGap

-- `ChapterFriedrichsFormGap` (CONSOLIDATED_PLAN.md, top work package).  The **infinite**
-- selected operator inherits the lower bound of its core: if the densely defined positive
-- symmetric Hamiltonian satisfies `⟪x, H x⟫ ≥ μ‖x‖²` on its domain, the Friedrichs
-- extension constructed in `ChapterFriedrichsExtension` — the operator whose Hashimoto
-- shift-invert at `γ = 1` is the resolvent `S`, i.e. the operator the algorithm selects —
-- satisfies `⟪y, A y⟫ ≥ μ‖y‖²` on its whole domain (`friedrichs_extension_form_gap`).  The
-- proof is carried out in the form completion (`formSpace_norm_bound`); no boundedness and
-- no spectral theorem for unbounded operators are used.
import BookProof.Toolbox.ChapterFriedrichsFormGap

-- `ChapterBandEnclosure` (CONSOLIDATED_PLAN.md, top work package).  **The band-enclosure
-- hypothesis of `ChapterFockOneParticleGap`, derived.**  `NestedBands` abstracts the
-- already-proved band containment (`ChapterH8.sirk_band_contained`); the key theorem
-- `band_enclosure_of_nested` shows that if the order-`m` approximant lies in the order-`m`
-- band and the approximants converge, then the limit lies in *every* band, since for
-- `n ≥ m` the order-`n` band is inside the order-`m` one, which is closed.  With vanishing
-- widths the enclosed point is unique and the endpoints converge to it
-- (`band_limit_unique`, `band_enclosure_endpoints_tendsto`); the exponentially shrinking
-- SIRK bands are the recorded instance (`sirk_nestedBands`,
-- `sirk_band_widths_tendsto_zero`, `sirk_band_enclosure`).  Feeding in the
-- Hashimoto/Galerkin Ritz values and their convergence theorems gives the enclosure for the
-- *selected* operator: `ritz_band_enclosure_of_nested` (bounded regime, edge
-- `sInf (spectrum ℝ A)`) and `fock_mass_gap_of_nested_ritz_bands`, which composes it with
-- the free `dΓ` lift so that no enclosure hypothesis remains; and, with no boundedness at
-- all, `friedrichs_form_gap_of_nested_ritz_bands`, where the certified bands enclose the
-- form bottom of the core and the Friedrichs extension inherits the bound.
-- `shiftInvert_band_enclosure` transports a band enclosure through `lam = nu⁻¹ − γ`.
import BookProof.ChapterBandEnclosure

-- `ChapterRitzCertificate` (CONSOLIDATED_PLAN.md, top work package).  **The per-order
-- finite certificate, derived.**  The 2026-08-28 wave left the emitter's two claims as
-- inputs: that the order-`m` Ritz value lies in the order-`m` band, and that the bands
-- nest.  Both are proved here.  *The band*: for a bounded self-adjoint `A`, a unit Ritz
-- vector `x` with Rayleigh quotient `θ` and residual `ε` brackets the spectral edge by
-- itself — `sInf (spectrum ℝ A) ≤ θ` (Rayleigh–Ritz, `sInf_spectrum_le_rayleigh`) and, by
-- **Temple's inequality** `temple_lower_bound`, `sInf (spectrum ℝ A) ≥ θ − ε²/(β − θ)`
-- whenever the spectrum below `β` is the edge alone (`SpectralSeparation`); the positivity
-- of the Temple factor `(A − λ₁)(A − β)` comes from the continuous functional calculus
-- (`factor_nonneg`).  Both endpoints are finite-computation outputs, so `temple_band_mem`
-- is an *emitted* band that encloses the edge of the infinite operator by theorem.  *The
-- nesting*: `runLo`/`runHi`, the running intersection of any family of bands, is nested by
-- construction (`runBands_nested`), still encloses (`mem_runBand`) and is no wider
-- (`runBand_width_le`, `runBand_widths_tendsto_zero`).  Composed:
-- `temple_nested_certificate` and `fock_mass_gap_of_temple_certificates`, a Fock mass gap
-- for the free second quantization from finite Rayleigh/residual data with no band
-- hypothesis at all.
import BookProof.Sirk.ChapterResolventTransfer
import BookProof.Sirk.ChapterRitzCertificate

-- `ChapterFockNumberPreservingGap` (CONSOLIDATED_PLAN.md, top work package).  **The `dΓ`
-- lift beyond the diagonal case.**  The free lift of `ChapterFockOneParticleGap` assumed a
-- one-particle Hamiltonian diagonal in the occupation-number basis; only *number
-- preservation* is really needed.  `shiftCol` is the shifted one-particle matrix `h − μ`,
-- `dGamma_shiftCol` proves `dΓ(h − μ) = dΓ(h) − μN` for an arbitrary matrix (via
-- `creVec_sub`, `creVec_smul`), `dGamma_vac` annihilates the vacuum for every matrix, and
-- `number_quadForm_ge` gives `⟪u, N u⟫ ≥ ‖u‖²` on vacuum-orthogonal states.  Hence
-- `fock_gap_of_number_preserving`: a one-particle gap in the numerically checked form
-- `h − μ ≥ 0` yields Fock energy `≥ μ‖u‖²` on every vacuum-orthogonal finite-particle
-- state, with no diagonalization and no eigenbasis; `fock_gap_of_number_preserving_op` is
-- the Fock-space form, `isPosCol_shiftCol_diagCol` shows the diagonal case is an instance,
-- and `fock_gap_of_one_particle_form_gap` consumes exactly the form bound
-- `⟪x, h x⟫ ≥ μ‖x‖²` that the certificate chain produces.  Pair creation and other
-- particle-number-changing terms remain excluded.
import BookProof.Toolbox.ChapterFockNumberPreservingGap

-- `ChapterFockInteractionStability` (CONSOLIDATED_PLAN.md, top work package).  **How far a
-- gap survives a number-changing interaction.**  The `dΓ` route still assumes the Fock
-- Hamiltonian preserves particle number; this chapter replaces that qualitative hypothesis
-- by a quantitative one.  `gap_persists_of_relative_form_bound` is the abstract statement:
-- if the unperturbed form has gap `μ` on a set `S` and the perturbing form satisfies
-- `|v x| ≤ a q x + b‖x‖²` with `a ≤ 1`, the perturbed form has gap `(1 − a)μ − b` on `S`,
-- with `gap_persists_of_bounded_form` the `a = 0` case and `gap_persists_pos` the condition
-- for the surviving gap to be strictly positive.  `interaction_form_bound` bounds a bounded
-- operator's form by its norm, and `fock_gap_of_bounded_interaction` /
-- `fock_gap_of_one_particle_form_gap_interaction` apply this to `dΓ(h) + V` with `V` an
-- **arbitrary** bounded operator on Fock space — nothing forces `V` to commute with the
-- number operator, so pair creation is permitted, and the gap `μ − ‖V‖` survives.  This is
-- a perturbative statement only: the physical interaction terms are unbounded, and no mass
-- gap of the physical Hamiltonian is claimed.
import BookProof.Toolbox.ChapterFockInteractionStability

-- `ChapterTempleSeparationNecessary` (CONSOLIDATED_PLAN.md, top work package).  **The
-- spectral-separation input of Temple's inequality cannot be removed.**  `separation_necessary`
-- exhibits, for every `M`, a bounded self-adjoint operator on a two-dimensional Hilbert space
-- and a unit trial vector whose Rayleigh quotient and residual both vanish — an exact
-- eigenvector, the best finite data possible — while `sInf (spectrum ℝ A) ≤ -M`.  So no lower
-- bound on the spectral edge in terms of `rayleigh` and `resid` alone can be valid, and the
-- a priori hypothesis `RitzCertificate.SpectralSeparation` is a genuine side condition rather
-- than an artifact of the proof.
import BookProof.Sirk.ChapterTempleSeparationNecessary
import BookProof.Sirk.ChapterTempleSeparationBound

-- Wave (`softmodes.md` Phase 5.2): the analytic separation becomes a quantitative gap at the
-- window centre, and that gap survives an operator-norm limit with no loss.
import BookProof.Sirk.ChapterTempleContinuumGap

-- `ChapterFockFieldPerturbation` (CONSOLIDATED_PLAN.md, top work package).  **A genuinely
-- unbounded, genuinely number-changing perturbation.**  `ChapterFockInteractionStability`
-- leaves the relatively-form-bounded statement without a supplied domination; this chapter
-- supplies one for the field operator `Φ(f) = a†(f) + a(f)`.  `norm_annVec_le` is the
-- `N^{1/2}` estimate `‖a(f) u‖ ≤ ‖f‖⟪u, N u⟫^{1/2}`, `abs_re_inner_fieldVec_le` the form
-- estimate, `fieldVec_relative_form_bound` the domination
-- `|Re⟪u, Φ(f) u⟫| ≤ (t/μ)Re⟪u, dΓ(h) u⟫ + (‖f‖²/t)‖u‖²`, and
-- `fock_gap_of_field_perturbation` the resulting gap `(μ − 2‖f‖)‖u‖²` on vacuum-orthogonal
-- states.  `fieldVec_vac` and `fieldVec_unbounded` record that `Φ(f)` neither preserves the
-- particle number nor is bounded, so this is not a corollary of the bounded theory.  The
-- perturbation is linear in the field; cubic and quartic Yang–Mills terms are not covered,
-- and no mass gap of the physical Hamiltonian is claimed.
import BookProof.Toolbox.ChapterFockFieldPerturbation

-- `ChapterYangMillsFockGapChain` (CONSOLIDATED_PLAN.md, "Next specialist package —
-- instantiate the abstract gap chain").  **The abstract chain, instantiated for the concrete
-- gauge-fixed Yang–Mills one-particle Hamiltonian.**  `isPosCol_shiftCol_opCol_of_form_gap`
-- turns a one-particle *form* gap on the finite-mode core into the matrix condition
-- `h − μ ≥ 0`; `ym_fock_vacuum_annihilated` records unconditionally that the outer vacuum is
-- an exact zero-energy eigenstate of `dΓ(H₁)`; `ym_fock_gap_of_one_particle_form_gap` and
-- `ym_fock_mass_gap_of_one_particle_form_gap` lift a one-particle form gap for
-- `ymHamiltonian (coreRepBasis e) fabc` to the final nested-Fock Hamiltonian, the latter
-- together with the positive self-adjoint (Friedrichs) extension of
-- `ChapterFockSecondQuantization.ym_fock_friedrichs_extension`; and
-- `ym_fock_gap_of_field_perturbation` adds the unbounded number-changing field coupling of
-- `ChapterFockFieldPerturbation`.  `ym_fock_gap_of_nested_ritz_bands` feeds the certified
-- band data in through `BandEnclosure.friedrichs_form_gap_of_nested_ritz_bands`, so that no
-- displayed Ritz value is read as a lower bound.  Everything is **conditional on the
-- one-particle form gap**, which is not proved: the SIRK/Hashimoto certificate remains a
-- finite-truncation statement and no mass gap of the physical Yang–Mills Hamiltonian is
-- claimed.
import BookProof.Qym.ChapterYangMillsFockGapChain

-- `ChapterFockPairPerturbation` (CONSOLIDATED_PLAN.md, top work package).  **The next degree:
-- a quadratic, pair-creating unbounded perturbation.**  `ChapterFockFieldPerturbation` covers
-- the linear coupling `Φ(f)`, which changes the particle number by one; this chapter covers
-- `P(f,g) = a†(f)a†(g) + a(g)a(f)`, which changes it by two.  `annVec_creVec` is the vector
-- canonical commutation relation `a(g)a†(g) = a†(g)a(g) + ‖g‖²`, `norm_creVec_sq` the exact
-- identity `‖a†(g)u‖² = ‖a(g)u‖² + ‖g‖²‖u‖²` and `norm_creVec_le` the `(N+1)^{1/2}` estimate
-- that a quadratic term needs.  `pairVec_relative_form_bound` dominates the pair form by the
-- free form with no additive remainder on vacuum-orthogonal states, and
-- `fock_gap_of_pair_perturbation` leaves the gap `(μ − 2√2‖f‖‖g‖)‖u‖²`;
-- `fock_gap_of_one_particle_form_gap_pair` and `ym_fock_gap_of_pair_perturbation` feed it from
-- the certificate chain and from the concrete gauge-fixed Yang–Mills datum.  `pairVec_vac` and
-- `pairVec_unbounded` record that the term is genuinely number-changing and genuinely
-- unbounded.  Cubic and quartic Yang–Mills interaction terms are still not covered, and no
-- mass gap of the physical Hamiltonian is claimed.
import BookProof.Toolbox.ChapterFockPairPerturbation

-- `ChapterFockCubicUnbounded` (CONSOLIDATED_PLAN.md, top work package).  **Where the
-- form-domination route stops.**  `ChapterFockFieldPerturbation` and
-- `ChapterFockPairPerturbation` keep a gap through a linear and a quadratic unbounded
-- coupling by dominating the perturbing form by the free form.  This chapter shows that the
-- boundary at degree two is real and not an artefact of the write-up: for the single-mode
-- cubic term `cubeA k = (a_k†)³ + (a_k)³`, `cubic_no_relative_form_bound` produces, for
-- *every* pair of constants `a, b`, a vacuum-orthogonal finite-particle state violating
-- `a·⟪u,Nu⟫ + b‖u‖² ≥ Re⟪u, C_k u⟫`, so the relative-form-bound hypothesis of
-- `ChapterFockInteractionStability.gap_persists_of_relative_form_bound` is unattainable at
-- degree three; and `fock_gap_fails_for_cubic` shows the consequence, that `dΓ(N) + lam·C_k`
-- is unbounded below on the vacuum-orthogonal sector for every `lam > 0`.  The witnesses are
-- the explicit two-term states `|n⟩ + c|n+3⟩`, whose number form, norm and cubic form are
-- computed exactly (`trial_numberQuad`, `trial_norm_sq`, `trial_cubic_form`).  `cubeA` is a
-- single-mode term, not the full Yang–Mills cubic vertex, and a physical cubic term comes
-- with a quartic term bounded below: `trial_cubic_quartic_bounded_below` makes that precise
-- along the same family, showing that adding `quartA k = (a_k†)²(a_k)²` restores the lower
-- bound `-(lam⁴/4 + 2lam²)‖u‖²`.  What is proved is that *this route* cannot reach degree
-- three, not that no gap exists.  No mass gap of the physical Hamiltonian is claimed.
import BookProof.Toolbox.ChapterFockCubicUnbounded

-- `ChapterFockCubicQuarticStability` (CONSOLIDATED_PLAN.md, top work package, next step 2).
-- The positive companion of `ChapterFockCubicUnbounded`, freed from its trial family: the
-- cubic term `C_k = (a_k†)³ + (a_k)³` and its normal-ordered quartic partner
-- `Q_k = (a_k†)²(a_k)²` are controlled together on *every* finite state.  The forms are
-- rewritten as norms — `quart_form_eq` (`Re⟪u, Q_k u⟫ = ‖a_k²u‖²`), `cubic_form_eq`
-- (`Re⟪u, C_k u⟫ = 2Re⟪a_k²u, a_k†u⟫`), `norm_creA_sq` (the single-mode CCR
-- `‖a_k†v‖² = ‖a_k v‖² + ‖v‖²`) and `sq_norm_annA_le_mul` (Cauchy–Schwarz
-- `‖a_k u‖² ≤ ‖u‖‖a_k†a_k u‖`) — and combined into
-- `mode_cubic_quartic_bounded_below` and `numberForm_cubic_quartic_bounded_below`:
-- `mu⟪u,Nu⟫ + lam·Re⟪u,C_k u⟫ + Re⟪u,Q_k u⟫ ≥ -(2lam² + (2lam² + ½ − mu)²/2)‖u‖²` for every
-- `mu ≥ 0`, every coupling `lam` and every finite `u`, with the `mu = 1` corollary
-- `trial_cubic_quartic_bounded_below_general`, the multi-mode sums
-- `multiMode_cubic_quartic_bounded_below` and
-- `dGamma_multiMode_cubic_quartic_bounded_below` — one copy of the free form pays for the
-- interaction of every mode in a finite set, the constant growing linearly in its
-- cardinality — and the one-particle-gap version `dGamma_cubic_quartic_bounded_below`.
-- Semiboundedness is not a gap: the constant is negative, and `C_k`, `Q_k` are single-mode
-- terms, not the physical Yang–Mills vertices.
import BookProof.Toolbox.ChapterFockCubicQuarticStability

-- `ChapterScalaronFockGapChain` (CONSOLIDATED_PLAN.md, top work package, next step 3):
-- the abstract gap chain instantiated for a sector whose one-particle energy is a positive
-- constant `m`, and then for the Starobinsky scalaron mass `m = 1/√(12α)` on the Hermite
-- basis of `L²(ℝ)`.  For the constant one-particle operator `constOnePart b m = m·1` the
-- one-particle form gap is an *identity* (`constOnePart_quadForm`), so every hypothesis the
-- Yang–Mills instantiation had to carry is discharged: `const_fock_gap` and
-- `const_fock_mass_gap` give `dΓ(m·1)Ω = 0`, the bound `Re⟪u, dΓ(m·1)u⟫ ≥ m‖u‖²` on
-- vacuum-orthogonal finite states and a positive self-adjoint (Friedrichs) extension;
-- `const_fock_gap_of_field_perturbation` keeps the gap `(m − 2‖f‖)` under the unbounded,
-- number-changing coupling `Φ(f)` when `2‖f‖ < m`; and
-- `const_fock_cubic_quartic_bounded_below` keeps the energy bounded below when the
-- single-mode cubic couplings and their normal-ordered quartic partners are added.
-- `scalaron_fock_mass_gap`, `scalaron_fock_gap_of_field_perturbation` and
-- `scalaron_fock_cubic_quartic_bounded_below` are the instantiations at
-- `scalaronMass α = 1/√(12α)`.  What is unconditional is the *lift*: that the `R²` sector's
-- one-particle operator is that constant is a modelling statement of the enclosure
-- doctrine, not a theorem here, and no claim about Yang–Mills is made.
import BookProof.Qg.ChapterScalaronFockGapChain

-- `ChapterFockDiagonalGapChain` (CONSOLIDATED_PLAN.md, top work package, next step 3): the
-- same chain for a *diagonal* one-particle energy, the shape the free sectors of the
-- enclosure doctrine have.  `modeBasis b` exhibits the finite-mode core as a free module on
-- the orthonormal family `b`, `diagOnePart b w` is the operator `e_k ↦ ω_k e_k`, and
-- `diagOnePart_inner` computes its sesquilinear form in coordinates; from that,
-- `diagOnePart_symmetricOn` and — the point — `diagOnePart_quadForm_ge`, the one-particle
-- form gap `⟪x, D x⟫ ≥ m‖x‖²` whenever every mode energy satisfies `ω_k ≥ m`.  Hence
-- `diag_fock_gap`, `diag_fock_mass_gap`, `diag_fock_gap_of_field_perturbation` and
-- `diag_fock_cubic_quartic_bounded_below` without any certificate hypothesis, and the free
-- massive instance `freeField_fock_mass_gap` at the relativistic dispersion
-- `freeDispersion m p k = √(p_k² + m²)`.  Massless dispersion gives `m = 0`, i.e. positivity
-- and no gap; that a physical sector is diagonal in the mode basis is a modelling input, not
-- a theorem here.
import BookProof.Toolbox.ChapterFockDiagonalGapChain

-- `ChapterGaussCoordCombo` (plan §state 28j next steps, item 1): the one-coordinate Hermite
-- calculus on the Gauss–polynomial core.  `gaussInt_hermiteFactor_mul` is the relative
-- orthogonality statement — the Gaussian integral of `He_m(x_i)He_n(x_i)R` vanishes when
-- `m ≠ n` and `R` does not involve `x_i` — and `coordCombo i c p K` is the finite Hermite
-- combination `Σ_{k≤K} c_k He_{2k+p}(x_i)` whose Gaussian square norm `gaussInt_coordCombo_sq`
-- computes.  `gaussInt_prod_coordFactor` multiplies such one-coordinate factors across a
-- finite set of coordinates.
import BookProof.ChapterGaussCoordCombo

-- `ChapterSqueezedGaussStates` (plan §state 28j next steps, item 1): truncated squeezed
-- states.  `squeezeState i v M` is the truncated Hermite expansion `Σ_{m≤M} (vᵐ/m!) He_{2m}(x_i)`
-- of a rescaled Gaussian, `op_squeezeState` computes `(αx_i + γ∂_i)` on it in closed form, and
-- `coordComboSum_opCoef_le` bounds the resulting Gaussian square norm by
-- `κ²/(1−4v²) + α²(2M+1)(4v²)^M` with `κ = α(1+2v) + 2γv`.  Hence `exists_position_small` and
-- `exists_momentum_small`: the position quotient `‖x_i Q‖²/‖Q‖²` and the momentum quotient
-- `‖(−x_i/2 + ∂_i)Q‖²/‖Q‖²` can both be made arbitrarily small on the core.
import BookProof.ChapterSqueezedGaussStates

-- `ChapterYangMillsAbelianNoGap` (plan §state 28j next steps, item 1): **the one-particle form
-- gap hypothesis of `ChapterYangMillsFockGapChain` is false in the abelian case.**  For
-- vanishing structure constants the gauge-fixed Yang–Mills quadratic form is
-- `½Σ‖π_m x‖² + ½Σ‖B_m x‖²` with momenta acting only on the 24 field coordinates and the
-- magnetic term linear in the momentum-free derivative coordinates; widening in the former and
-- narrowing in the latter drives the Rayleigh quotient to zero.  `exists_core_state_small_energy`
-- produces, for every `ε > 0`, a nonzero core state of energy at most `ε‖x‖²`, and
-- `ym_abelian_no_one_particle_form_gap` concludes that no `μ > 0` works.  This is a negative
-- result about `fabc = 0` only; it says nothing about the non-abelian case beyond the fact that
-- no proof of the hypothesis can be uniform in the structure constants.
import BookProof.Qym.ChapterYangMillsAbelianNoGap

-- `ChapterYangMillsMehlerBridge` (work package S0 of `softmodes.md`): the half of the Mehler
-- representation bridge that the plan's corrections gate on.  With `γ^{1/2}(x) = exp(−x²/4)` and
-- `U f = γ^{1/2} · f`, the derivative transports as `U ∂ U⁻¹ = ∂ + x/2` (`conj_deriv`), so the
-- annihilation convention `a = ∂ + x/2` kills the weight (`gaussRoot_vacuum`) — the convention
-- the corpus's `momOp` uses — and the Gaussian Dirichlet operator is unitarily the oscillator
-- (`gaussRoot_oscillator_ground`, and `conj_dirichlet` for the second-order identity
-- `U(−∂² + x∂)U⁻¹ = −∂² + x²/4 − 1/2` on the smooth core), so the reference gap `½` is the
-- oscillator's, never `q_h`'s.  `conj_mult` is the matching multiplication identity: the transform
-- cannot move a potential, which is the plan's "no confinement from a Gaussian".
-- `lintegral_norm_sq_conj` is the squared norm identity `∫|γ^{1/2}f|² = ∫|f|² d(γdx)`.
-- The module also fixes the S2 signature `HasOneParticleFormGap`, proves it false for `fabc = 0`,
-- and records that a nonzero kernel vector defeats every absolute constant (target 2 does not
-- imply target 1).
import BookProof.Qym.ChapterYangMillsMehlerBridge

-- `ChapterYangMillsSoftDirections` (work package S1 of `softmodes.md`): the coupling split
-- `B = B_deriv + g B_comm` and its cross term.  `norm_add_sq_ge_split` proves the plan's valid
-- starting estimate `‖X + Y‖² ≥ (1 − ε)‖X‖² − (ε⁻¹ − 1)‖Y‖²` (Cauchy–Schwarz plus AM–GM), and
-- `no_norm_add_smul_lower_bound` is the one-dimensional counterexample that the naive
-- `‖B_deriv + g B_comm‖² ≥ g²‖B_comm‖²` is false, so the plan's warning is a theorem here rather
-- than a caveat.  The loss term is still unpaid: it must be dominated by the reference form, which
-- is the `a < 1` relative-bound input S2 owes.
import BookProof.Qym.ChapterYangMillsSoftDirections

-- `ChapterYangMillsMehlerProduct` (work package S0, product form): the `d`-coordinate Mehler
-- identity summed over all coordinates.  Rather than invoking the Laplacian Leibniz rule (which
-- mathlib's `Laplacian` does not provide together with a gradient), it conjugates a *coordinate*
-- derivative twice: `U ∂ᵢ U⁻¹ = ∂ᵢ + xᵢ/2` (`conj_partial`), hence `U ∂ᵢ² U⁻¹`
-- (`pd2_invGaussVec_mul`), hence `U (−∂ᵢ² + xᵢ∂ᵢ) U⁻¹ = −∂ᵢ² + xᵢ²/4 − ½` in each coordinate
-- (`conj_dirichletVec_coord`) and, summed, `U (Σᵢ Dᵢ) U⁻¹ = −Δ + |x|²/4 − d/2`
-- (`conj_dirichletVec`).  `conj_dirichletVec99` is the `d = 99` instance with its `−99/2`, which
-- supersedes the bridge chapter's earlier statement that the coordinate-count factor was not
-- proved.  The weight factorization along a coordinate line is `gaussRootVec_update` /
-- `invGaussVec_update`.
import BookProof.Qym.ChapterYangMillsMehlerProduct

-- `ChapterYangMillsMehlerLp` (work package S0, `Lp` level): the squared integral identity lifted
-- to `Lp`.  `eLpNorm_gaussRoot_mul` is `‖γ^{1/2}f‖_{L²(dx)} = ‖f‖_{L²(γ dx)}` for the density
-- measure `gaussMeasure`, `memLp_gaussRoot_mul` is the matching membership equivalence, and
-- `norm_toLp_mehler` is the norm equality on `Lp` elements.  `mehlerLpEquiv` bundles it as a
-- `LinearIsometryEquiv (Lp ℝ 2 gaussMeasure) (Lp ℝ 2 volume)` with forward map multiplication by
-- `γ^{1/2}` and inverse multiplication by `γ^{-1/2}`; because mathlib's `Lp` isometry API is the
-- `compMeasurePreserving` family (a measure-preserving *map*, not a density), every field of the
-- equivalence is paid for by hand, including the reverse identity `eLpNorm_invGauss_mul` and the
-- two absolute-continuity lemmas that carry a.e. equality between `volume` and `gaussMeasure`.
import BookProof.Qym.ChapterYangMillsMehlerLp

-- `ChapterYangMillsGaussForm` (work package S0, closability start): the Gaussian-weighted Dirichlet
-- form.  `gaussWeight` is the density `γ^{1/2}² = exp(−x²/2)`, `hasDerivAt_gaussWeight` is
-- `(γ^{1/2}²)' = −x γ^{1/2}²` (the origin of the drift in `−Δ + x·∇`, and the identity the eventual
-- integration by parts consumes), and `gaussForm f g = ∫ γ^{1/2}² f' g'` is the one-coordinate form
-- with `gaussForm_comm` (symmetry) and `gaussForm_self_nonneg` (nonnegative diagonal) proved for
-- *all* functions — the Bochner integral is total, so neither fact needs a domain.  `MemGaussForm`
-- is the integrability domain predicate.  `gaussForm_eq_integral_gaussDirichlet` is the operator
-- identity `gaussForm f g = ∫ γ^{1/2}² (−f'' + x f') g` for `f` of class `C²` with compact support
-- and `g` of class `C¹` (one `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`), stated at
-- `C²`/`C¹` on purpose: the corpus's `ContDiff ℝ ⊤` is mathlib's *analytic* order, and analytic
-- plus compact support on `ℝ` is zero.  What is *not* here is closability proper, which needs weak
-- derivatives and `H¹(γ)` as a `LinearPMap` domain, neither of which mathlib provides.
import BookProof.Qym.ChapterYangMillsGaussForm

-- `ChapterYangMillsGaussFormComplex` (work package S0, the `ℂ` lift): mathlib has no
-- complexification of real Hilbert spaces and no bundled `Lp.re`/`Lp.im`, so the complex
-- operator is defined by the same formula on `ℂ`-valued representatives
-- (`gaussDirichletC f = −f'' + x f'`,
-- real `deriv`, hence `ℂ`-linear) and related to the real one componentwise: `gaussDirichletC_re`
-- and `_im` give `(T f).re = T f.re` and `(T f).im = T f.im`, and `memLp_gaussDirichletC` assembles
-- the `L²(γ dx)` membership from the real chapter through `memLp_re_im_iff`.
-- `integral_gaussWeight_innerC_comm` is the weighted symmetry `∫ γ ⟪T F, G⟫ = ∫ γ ⟪F, T G⟫`,
-- obtained by splitting both sides into real and imaginary parts (`Complex.reCLM`/`imCLM` commute
-- with the Bochner integral) so that each of the four real pairings is the real
-- `integral_gaussDirichlet_mul_comm`.  On classes this becomes
-- `gaussOpC_inner_comm` for the `ℂ`-linear partial operator `gaussOpC` on the `C²` core, and
-- `gaussOpC_inner_self_eq_re` identifies the real part of the diagonal with
-- `gaussForm F.re F.re + gaussForm F.im F.im`, whence `gaussOpC_quadForm_nonneg`.  With
-- `gaussOpC_symmetric` those are exactly the hypotheses of `ChapterYangMillsFriedrichs`,
-- and `gaussOpC_form_closable` is its `form_closable` applied to this operator.
import BookProof.Qym.ChapterYangMillsGaussFormComplex

-- `ChapterYangMillsGaussFormReal` (work package S0, the real instantiation):
-- `ChapterYangMillsFriedrichs` states Part B for a complex Hilbert space, so its `form_closable`
-- cannot consume the real operator `gaussOp` directly. `BookProof.YangMillsFriedrichsReal` (at
-- the end of that chapter) restates the form, `formNormSq`, the expansions, Cauchy–Schwarz and
-- `form_closable` for `[InnerProductSpace ℝ F]` — over `ℝ` there is no conjugation to carry and
-- no `.re` to take — and this module joins it to the Gaussian chapter:
-- `gaussOp_symmetricOn_real` (from `gaussOp_inner_comm`), `gaussOp_quadForm_nonneg_real` (from
-- `gaussOp_quadForm_nonneg`) and `gaussOp_form_closable_real` (the instantiated
-- `form_closable`). The placement is forced by the import graph: `ChapterYangMillsGaussForm`
-- already imports `ChapterYangMillsFriedrichs` (through Mehler, Abelian, Hermite and the
-- Friedrichs extension chapters), so the join has to be a separate leaf module and not an import
-- in either direction.
import BookProof.Qym.ChapterYangMillsGaussFormReal

-- `ChapterYangMillsHermiteSpectrum` (work package S0, Route C of the self-adjointness gap): the
-- two analytic inputs of the Nelson route that do not need missing theory.
-- `gaussDirichlet_hermiteR` is the eigen-relation `−H_n'' + x H_n' = n H_n` as an identity of
-- functions — note the eigenvalue is `n` and the eigenfunction is `hermiteR n` itself, not
-- `H_n(x/√2)` with eigenvalue `2n`, because the corpus uses the probabilists'
-- `Polynomial.hermite`; `deriv_eval_hermiteR` and `deriv_deriv_eval_hermiteR` are the
-- polynomial-derivative steps that connect `deriv` to `eval`. `dense_span_polyLp` is the density
-- of the polynomial classes in `L²(γ dx)`, proved with the same moment argument as
-- `HermiteCore.hermiteLp_span_dense` after `integral_moment_eq` moves `∫ xᵏ w d(γ dx)` to the
-- Lebesgue integral of `(xᵏ γ^{1/2}) · (γ^{1/2} w)`; the measure is moved by
-- `integral_withDensity_eq_integral_toReal_smul` rather than by rewriting `gaussMeasure`, since
-- `rw` cannot unfold the measure in a goal mentioning an `Lp ℝ 2 gaussMeasure` element.
-- `ae_eq_zero_of_moments_gaussMeasure` is the moment problem in closed form.
import BookProof.Qym.ChapterYangMillsHermiteSpectrum

-- `ChapterNelsonAnalyticVectors` (S0 Route C, input (iii)): the analytic-vector machinery —
-- `InvariantOn` and the iterates `orbitD`/`orbit`, the geometric bound `IsGeometric`, the
-- analytic condition `IsAnalytic` with `isAnalytic_of_isGeometric`, the orbit identity
-- `inner_orbit` and its consequence `inner_eq_zero_of_isGeometric` — and, on top of the
-- Faris–Lavine deficiency propagation (`dense_range_of_deficiencyTrivialAt`,
-- `deficiencyTrivialAt_of_dense_range`), `essentiallySelfAdjointOn_of_dense_geometric`: Nelson's
-- criterion for a dense set of vectors with a *common* geometric ratio. It is not Nelson's
-- theorem: the classical statement allows a radius per vector, and bridging the two needs the
-- constancy of the deficiency index on each half plane, which the corpus does not have. For an
-- operator with an explicit eigenbasis the file's
-- `essentiallySelfAdjointOn_of_dense_eigenvectors` is both cheaper and stronger — no
-- summability, no completeness, no symmetry hypothesis. The criterion that actually closes Route
-- C for a simple spectrum is the last one in the file,
-- `essentiallySelfAdjointOn_of_dense_span_eigenvectors`: it asks for the *span* of the
-- eigenvectors to be dense, because a dense *set* of eigenvectors is a very special situation —
-- the union of the eigenlines of a simple spectrum is nowhere near dense — while `⟪x, w⟫ = 0`
-- propagates from eigenvectors to their span by conjugate-linearity, which is all the deficiency
-- argument needs. The file also carries Nussbaum's reduction, which is how Nelson's theorem is
-- reached when each vector has its own radius: `IsVectorOfUniqueness T z x` says `x` lies in the
-- closure of the range of `T - z`, which annihilates the deficiency space at `z̄`
-- (`inner_eq_zero_of_isVectorOfUniqueness`), so a dense set of such vectors kills it
-- (`deficiencyTrivialAt_of_dense_vectorsOfUniqueness`) and both at `±i` gives essential
-- self-adjointness (`essentiallySelfAdjointOn_of_dense_vectorsOfUniqueness`) with no radius and
-- no summability in the hypothesis. The geometric theorem above cannot be weakened to per-vector
-- radii by the same estimate — a factorial bound does not decay against a fixed `|z|` — and
-- Carleman's criterion, the step that supplies the membership from analyticity, is not in the
-- corpus.
import BookProof.Toolbox.ChapterNelsonAnalyticVectors

-- `ChapterYangMillsHermiteAnalytic` (S0 Route C, the quantitative input): the polynomial form core
-- of `gaussDirichlet`.  `dirichletPoly p = −p'' + X p'` is the operator on polynomials and
-- `dirichletPoly_eval` identifies it with `gaussDirichlet` on representatives, so the polynomial
-- classes form a core it maps into itself; `dirichletPoly_hermiteR` makes it diagonal there with
-- eigenvalue `n`.  Because it is diagonal, nothing grows but the eigenvalue:
-- `dirichletPoly_iterate_hermiteR` is `Tᵐ(H_n) = nᵐ H_n`, `norm_polyLp_iterate_hermiteR` computes
-- `‖Tᵐ(H_n)‖ = nᵐ ‖H_n‖` in `L²(γ dx)` — the bound on `‖Tⁿp‖` the analytic-vector argument consumes
-- — `hermiteR_geometric` restates it as a geometric bound, and `hermiteR_summable` is the
-- convergence of `Σ rᵐ/m! ‖Tᵐ(H_n)‖` for every `r > 0`.  The radius is `n`, so the core has no
-- *common* radius: it meets Nelson's hypothesis but not the common-radius hypothesis of the theorem
-- above, which is why the class-level closure is by the eigenbasis criterion
-- (`ChapterYangMillsPolyCore`) rather than by Nelson's theorem.
import BookProof.Qym.ChapterYangMillsHermiteAnalytic

-- `ChapterYangMillsPolyCore` (S0 Route C, the closure): the polynomial core as an operator on
-- classes. `polyLp_injective` injects the polynomial classes into `L²(γ dx)` (a.e. zero plus
-- continuity plus `IsOpenPosMeasure gaussMeasure` forces zero everywhere), so `polyRange` is a
-- submodule and `polyEquiv` an isomorphism onto it; `polyOpRange` is `p ↦ −p'' + X p'` carried
-- across that isomorphism — well defined *because* the class map is injective — with
-- `polyOpRange_hermiteR : T(H_n) = n • H_n`. `mem_span_hermiteR` (the Hermite polynomials span
-- `Polynomial ℝ`; triangularity from `hermiteR n` monic of degree `n`) makes the Hermite classes
-- complete, `dense_hermiteSpan`. `polyOpH` is the operator on the Hermite span, with
-- `polyOpH_hermiteR : T(H_n) = n • H_n`, and `coreExt` extends it to a global real-linear map so
-- that inner products can be expanded by bilinearity (`coreExt_apply_mem` restricts it back).
-- The earlier plan of transporting the core to the complexification `Cx` is retired: the
-- diagonal argument over `ℝ` needs no `±i`, and the identification with `gaussOp.closure` is
-- proved in `ChapterYangMillsPolySelfAdjoint` without it.
import BookProof.Qym.ChapterYangMillsPolyCore

-- `ChapterYangMillsPolyTail` (S0 Route C, the estimate): the vanishing Gaussian tail of a squared
-- polynomial.  `exists_lintegral_tail_lt` is `∫⁻_{R ≤ |x|} p² dγ → 0` — the missing half of the
-- cutoff-and-tail argument, proved by antitone indicator integrals and `lintegral_iInf`, with
-- `memLp_eval` making the total integral finite.
import BookProof.Qym.ChapterYangMillsPolyTail

-- `ChapterYangMillsPolyGraphNorm` (S0 Route C, the identification): the one approximation the
-- two cores are separated by, stated for the actual operators. `polyOp` is the Hermite-span
-- operator as a `LinearPMap`, `PolyGraphApprox` is the graph-norm approximation, and
-- `polyOp_le_gaussOp_closure` / `polyOp_eq_gaussOp_closure` are `le_closure_of_forall_approx`
-- and `closure_eq_of_le` instantiated at `polyOp` and `gaussOp`. The annulus estimate that
-- supplies `PolyGraphApprox` is proved in `ChapterYangMillsPolyAnnulus`.
import BookProof.Qym.ChapterYangMillsPolyGraphNorm

-- `ChapterYangMillsPolyCutoff` (S0 Route C, the cutoff): the smooth `χ_R(x) = smoothTransition
-- (2 - x²/R²)` used by the annulus estimate. `cutFn_eq_one` / `cutFn_eq_zero` place the collar,
-- and `cutFn_deriv_bound` / `cutFn_deriv2_bound` give `|χ_R'| ≤ C|x|/R²` and `|χ_R''| ≤ C|x|²/R⁴
-- + C/R²`, which is the `O(1/R)` and `O(1/R²)` scaling the tail estimate needs. The constants
-- come from compactness (`sDerivBound`, `sDerivBound2`), since `smoothTransition` has no `deriv`
-- formula.
import BookProof.Qym.ChapterYangMillsPolyCutoff

-- `ChapterYangMillsPolyLpNorm` (S0 Route C): the two facts the annulus estimate consumes.
-- `polyOpH_coe` and `polyOpH_coeFn` put `T` on polynomial *classes*: on a Hermite-span class it
-- returns the class of `dirichletPoly p`, whose representative is `gaussDirichlet (p.eval)`
-- (`dirichletPoly_eval`). The norm bridge
-- `enorm_toLp_sub`/`norm_toLp_sub_eq`/`ofReal_norm_toLp_sub_sq` states that the norm of a
-- difference of classes sees only the difference of representatives, in the
-- `lintegral`-of-`ofReal` form that `exists_lintegral_tail_lt` bounds directly.
import BookProof.Qym.ChapterYangMillsPolyLpNorm

-- `ChapterYangMillsPolyAnnulus` (S0 Route C, the annulus estimate): the graph-norm approximation,
-- proved.  `T p = −p'' + x p'` is dominated by `|p''| + |x p'|` with every term Gaussian-finite
-- (`abs_dirichletPoly_eval_le`, `annulus_terms_finite`), the cutoff's derivatives are bounded
-- uniformly in `x` (`abs_deriv_cutFn_le`, `abs_mul_deriv_cutFn_le`, `abs_deriv2_cutFn_le`), and the
-- product rule twice gives `T(χ_R p) − T p = −χ_R'' p − 2χ_R' p' + xχ_R' p + (χ_R − 1) T p`
-- (`gaussDirichlet_cutFn_mul_sub`).  The pointwise bound against the three tail indicators
-- (`sq_gaussDirichlet_cutFn_mul_sub_le`) integrates to `lintegral_sq_sub_le`, and with
-- `exists_cutFn_tail` choosing one radius for all three tails, `approximable_polyLp` and
-- `polyGraphApprox_holds` deliver `PolyGraphApprox`: the inclusion `polyOp ≤ gaussOp.closure` no
-- longer has an unproved analytic input.
import BookProof.Qym.ChapterYangMillsPolyAnnulus

-- `ChapterYangMillsPolyBasis` (S0 Route C, the basis): the Hermite classes in `L²(γ dx)`, taken
-- orthonormal and completed to a Hilbert basis.  `inner_polyLp_hermiteR` reads the inner product of
-- two classes as `hermiteInner m n`, so `hermiteInner_eq` gives orthogonality with norms
-- `n!·√(2π)` (`inner_polyLp_hermiteR_eq`); normalizing gives `orthonormal_hermiteLpR`, rescaling
-- leaves the span unchanged (`span_hermiteLpR`), and `HilbertBasis.mk` turns `dense_hermiteSpanSet`
-- into `hermiteBasisR`.
import BookProof.Qym.ChapterYangMillsPolyBasis

-- `ChapterYangMillsPolySelfAdjoint` (S0 Route C, the closure is self-adjoint): the diagonal-basis
-- argument, over `ℝ` and so without any deficiency-space test.  `polyOp` is symmetric because
-- `polyOp b_n = n b_n` in an orthonormal family (`coreExt_inner_comm_span`), and
-- `closure_isFormalAdjoint` carries that to the closure with a two-sequence limit.  For `y` in the
-- adjoint's domain the adjoint relation forces `⟪b_n, T† y⟫ = n ⟪b_n, y⟫`
-- (`inner_adjoint_hermiteLpR`), so the partial sums of the expansion of `y` lie in the domain and
-- map to the partial sums of the expansion of `T† y`; closedness then gives `T† ≤ T`
-- (`closure_adjoint_le`).  Hence `isSelfAdjoint_polyOp_closure`, and with
-- `gaussOp_closure_isSymmetric` maximality yields `polyOp_closure_eq_gaussOp_closure'` with no
-- hypotheses at all, and `isSelfAdjoint_gaussOp_closure`.  Both halves are instances of the
-- general criterion `BookProof.DiagonalSelfAdjoint.isSelfAdjoint_closure_diagOp_symm`
-- (`Toolbox/ChapterDiagonalSelfAdjoint`), whose only inputs are that the operator is symmetric and
-- diagonal in a Hilbert basis.
import BookProof.Qym.ChapterYangMillsPolySelfAdjoint

-- `ChapterShiftInvertBookkeeping` (work package S3 of `softmodes.md`): the solve-error
-- bookkeeping that the shift-invert estimates in `ChapterHashimotoShiftInvert` presuppose.
-- `norm_solve_error_le` bounds the error of an inexact solve, and `compressedSolve_defect` /
-- `compression_ne_resolvent` is the two-dimensional counterexample distinguishing the
-- *compressed* operator from the *compressed resolvent*: the compressed solve and the exact
-- solve of the compressed problem differ by `(A+1)⁻¹` applied to the defect, so the `1/6` gap is
-- the defect's image, not a numerical artifact (`compressed_solve_error_eq_defect_image`).
import BookProof.Sirk.ChapterShiftInvertBookkeeping

-- `ChapterQgDerivativeRealization` (plan QG-3.2-exec (ii)): the concrete 84-dimensional
-- derivative-variable fixing `E = ∂e` on the coordinate algebra of
-- `ChapterQuantumGravity3DGauge`.  A tetrad field polynomial in the spacetime coordinates
-- together with the 64 promoted derivative fields determines a point `configPoint` of the
-- coordinate space (`configPoint_idxX/idxE/idxDE`, and `idx_cases`: the three index families
-- exhaust `Fin 84`).  `gaugeFieldPoly = E − ∂e` is the concrete `v − dφ`; its zero locus
-- `Fixed` is realized (`jetDeriv_fixed`), is not automatic (`exists_not_fixed`), and on it the
-- coordinate point is the 1-jet of the tetrad field (`configPoint_eq_jetPoint_of_fixed`).
-- Hence the torsion coordinate polynomial evaluates to the actual antisymmetrized derivative
-- (`eval_torsionPoly_jetPoint`), the tetrad–torsion cross coupling reduces to field values
-- (`eval_crossCouplingPoly_jetPoint`, non-vacuously by `couplingValue_ne_zero`), and *every*
-- coupling polynomial is determined by the tetrad field alone (`eval_eq_of_fixed_of_comp_eq` —
-- no new independent modes).  Section 4 builds the gauge-fixing system with the honest
-- exterior derivative `∂_μ`, in which `gaugeField = 0 ↔ E = ∂e`
-- (`qgFixing_gaugeField_eq_zero_iff`), and runs the abstract theorems of
-- `ChapterQgPhysicalSectorIdentity` with that hypothesis discharged.
import BookProof.Qg.ChapterQgDerivativeRealization

-- `ChapterSirkBandLedger` (plan QYM-1 task 1): the emitted certified bands are *nested
-- compatible* enclosures in the sense `ChapterBandEnclosure` requires.  A `BandRecord` carries
-- an operator tag, a mesh order and two exact decimal endpoints (no `Float` anywhere);
-- `parseLedger` reads the NDJSON band stream with the exact-decimal parser of
-- `ChapterSirkCertificateReader`; `ledgerLo`/`ledgerHi` adapt a finite ledger to the band
-- functions `ℕ → ℝ` the chain consumes.  `LedgerWf` is the decidable compatibility check —
-- same operator tag throughout, orders `0, 1, 2, …`, lower ends nondecreasing and upper ends
-- nonincreasing, every band an enclosure — and `nestedBands_of_wf` is the theorem.  Composing:
-- `ritz_band_enclosure_of_ledger` (every ledger band encloses the spectral edge of the selected
-- bounded operator) and `friedrichs_form_gap_of_ledger` (a certified form gap of the Friedrichs
-- extension, with no vanishing-width hypothesis, which is why a *finite* ledger suffices).
-- `ledger_width_tendsto_zero_iff` records what a finite ledger cannot certify: band collapse.
import BookProof.Sirk.ChapterSirkBandLedger

-- `ChapterTruncationGapLift` (plan QYM-1 task 2): the bridge from a *certified truncated* gap
-- to the *infinite* one-particle operator, and on to the outer-enclosed final Hamiltonian.
-- `tailSpan b m` is the span of the basis vectors the order-`m` truncation never sees; it is
-- orthogonal to `galerkinSpan b m` (`inner_eq_zero_of_mem_galerkin_tail`) and together they
-- exhaust the finite-mode core (`galerkinSpan_sup_tailSpan`), so every core vector splits
-- as `v = x + w` with `‖v‖² = ‖x‖² + ‖w‖²`.  Two statements result.  The cheap one,
-- `gap_of_uniform_truncated_gap`: a gap holding at *every* order with the same `μ` gives the
-- core form gap with no analytic input.  The real one, `gap_of_level_gap_and_tail`: a gap
-- certified at a *single* order `m`, plus tail coercivity `⟪w, H w⟫ ≥ μ‖w‖²` on `tailSpan b m`
-- and a coupling bound `|Re⟪x, H w⟫| ≤ ε‖x‖‖w‖` across the split, gives the core form gap
-- `μ − ε` (`quadForm_add_of_symmetricOn` is the exact block identity behind it, so the
-- coupling term is not an error one may drop).  `quadForm_ge_of_le_ritzInf_on` converts a Ritz
-- bound on a truncation subspace into a form bound there, and
-- `ym_fock_gap_of_truncated_gap_and_tail`, `ym_fock_mass_gap_of_truncated_gap_and_tail` and
-- `ym_fock_gap_of_band_and_tail` compose the lift with the gauge-fixed Yang–Mills `dΓ` chain.
-- Honest boundary: tail coercivity and the coupling bound are *hypotheses* — the named
-- analytic input of QYM-1 task 3 — and are not proved for the Yang–Mills operator here.
import BookProof.ChapterTruncationGapLift

-- `ChapterSchurGershgorinGap` (plan QYM-1 task 3): the two analytic inputs of the lift, proved
-- from *matrix-element data*.  `entry b H i j = ⟪bᵢ, H bⱼ⟫` is the number a certificate records.
-- Gershgorin: if on an index set the diagonal entries are at least `dᵢ` and the off-diagonal
-- absolute row sums at most `rᵢ`, then the energy form is at least `inf (dᵢ − rᵢ)` times the norm
-- squared on the span of those modes (`quadForm_sum_ge`, `quadForm_ge_of_gershgorin_on`,
-- `quadForm_ge_of_gershgorin`); with the index set `{i | m ≤ i}` this is exactly the tail
-- coercivity the lift assumes (`tail_coercive_of_gershgorin`).  Schur: if every row sum and
-- every column sum of the off-diagonal block `{i < m} × {m ≤ j}` is at most `ε`, then
-- `|⟪x, H w⟫| ≤ ε‖x‖‖w‖` across the split (`abs_inner_block_le`, `coupling_bound_of_schur`) —
-- the coupling bound the lift assumes.  Composing with `gap_of_level_gap_and_tail` gives
-- `gap_of_level_gap_and_matrix_bounds` and the strict positivity `strict_pos_of_matrix_bounds`
-- (`λ₁(H₁|core) ≥ μ − ε > 0`), and `ym_fock_gap_of_truncated_gap_and_matrix_bounds` /
-- `ym_fock_mass_gap_of_truncated_gap_and_matrix_bounds` run them through the gauge-fixed
-- Yang–Mills `dΓ` chain.  Honest boundary: what is proved is the *implication*; whether the
-- Yang–Mills entries satisfy the inequalities is a computation on the entries, not settled here.
import BookProof.ChapterSchurGershgorinGap

-- `ChapterWallDeficiencyObstruction` (plan QG-2, "Case B"): the converse of the ODE step of
-- `ChapterScalaronWallEsa`.  Double integration by parts against a compactly supported weight
-- (`integral_conj_deriv2_mul`) shows that a square-integrable classical solution of
-- `W'' = (V − z)W` (`IsL2Ode`) satisfies the deficiency identity `⟪Hv, W⟫ = z⟪v, W⟫` for every
-- `v` in the compactly supported smooth core (`inner_eq_of_ode`); hence a nonzero solution
-- obstructs triviality of the deficiency space (`not_deficiencyTrivialAt_of_l2_solution`) and,
-- with the regularity direction already proved, one gets the two-way Weyl characterisation
-- `deficiencyTrivialAt_iff_no_l2_solution` — the deficiency space *is* the space of `L²`
-- classical solutions, for every smooth real `V` and every `z`.  Consequences:
-- `isL2Ode_conj` (conjugation exchanges the two indices for real `V`),
-- `not_essentiallySelfAdjointOn_of_l2_solution` (one nonzero solution at `i` refutes ESA), and
-- `no_l2_solution_of_nonneg` (consistency with the `V ≥ 0` theorem).  The criterion is shown
-- non-vacuous by a worked instance: the Gaussian ground state of `V(x) = x² − 1`
-- (`gaussianState_isL2Ode`, `not_deficiencyTrivialAt_harmonicShifted_zero`).
import BookProof.ChapterWallDeficiencyObstruction

-- `ChapterLimitCircleExample` (plan QG-2 sign warning, Case B): the previous module's criterion
-- applied to an *explicit* potential.  Starting from the solution rather than the potential,
-- `W = e^{p+iq}` with `q'(x) = -(1+x²)/2` and `p(x) = arctan x - ½ log(1+x²)` makes the imaginary
-- part of `W''/W` identically `-1`, so `W` solves `W'' = (V - i)W` for the smooth real potential
-- `lcV x = (2x²-4x)/(1+x²)² - (1+x²)²/4` (asymptotically `-x⁴/4`, the classical limit-circle
-- profile), and `‖W x‖² = e^{2 arctan x}/(1+x²) ≤ e^π/(1+x²)` is integrable.  Hence
-- `lcSol_isL2Ode`, `lcV_not_deficiencyTrivialAt_I`, **`lcV_not_essentiallySelfAdjoint`** and
-- `exists_smooth_potential_not_essentiallySelfAdjoint`: essential self-adjointness on the
-- compactly supported smooth core genuinely fails for a smooth real potential, so the
-- non-negativity hypothesis of `wallHam_essentiallySelfAdjoint` is not removable.
import BookProof.ChapterLimitCircleExample

-- `ChapterConformalFiberDeficiency` (plan QG-2, Case B — the conformal fiber): the same
-- criterion applied to a potential of the *conformal-fiber profile*.  The wrong-sign
-- densitized conformal direction carries the non-negative Starobinsky exponential wall; after
-- the rescaling `-24·((1/24)d²/dy² + U + 1/32) = -d²/dy² + V` the potential
-- `V = -24(U + 1/32)` is unbounded below exponentially at `-∞` and constant at `+∞`.  Running
-- the ODE backwards with the exponential phase `q'(y) = 1 + e^{-y}` forces
-- `p(y) = -log cosh(y/2)`, so `W = e^{p+iq}` solves `W'' = (cfV - i)W` with
-- `‖W y‖² = 1/cosh²(y/2) ≤ 4/(1+y²)` integrable, where
-- `cfV y = 1/4 - 1/(2 cosh²(y/2)) - (1+e^{-y})²`.  Hence `cfSol_isL2Ode`,
-- `cfV_not_deficiencyTrivialAt_I`/`_negI`, **`cfV_not_essentiallySelfAdjoint`**, and the wall
-- form `cfWall_nonneg`, `cfWall_tendsto_atBot`, `cfWall_tendsto_atTop`, `cfV_eq_wall`,
-- packaged as `exists_wall_potential_wrongSign_not_essentiallySelfAdjoint`: a non-negative
-- exponential wall does *not* restore essential self-adjointness once the kinetic term carries
-- the conformal (wrong) sign.
import BookProof.ChapterConformalFiberDeficiency

-- `ChapterBddBelowWallEsa` (plan QG-2, Case A — the one-dimensional input): the sharp
-- companion of the two counterexamples above.  `ode_solution_eq_zero_of_bddBelow` replaces the
-- convexity argument of `ChapterScalaronWallEsa` (which needs `V ≥ 0`) by a cutoff energy
-- estimate: with `ζ_r(x) = g(x/r)` a rescaled bump, the compactly supported function
-- `ζ_r²·conj(W)·W'` integrates its derivative to zero, whose real part bounds the cutoff
-- kinetic energy `∫ζ_r²|W'|² ≤ 4M²‖W‖² + 2K‖W‖²` uniformly in `r` (this is the only place the
-- lower bound `V ≥ -K` is used), and whose imaginary part then gives
-- `|Im z|·∫ζ_r²|W|² ≤ (C + M²‖W‖²)/r → 0`, forcing `W = 0`.  Hence
-- `wallHam_deficiencyTrivialAt_of_bddBelow` and
-- **`wallHam_essentiallySelfAdjoint_of_bddBelow`**: `-d²/dx² + V` is essentially self-adjoint
-- on the compactly supported smooth core of `L²(ℝ)` for every smooth `V` bounded below, with
-- no growth and no sign hypothesis.  Together with `ChapterLimitCircleExample` and
-- `ChapterConformalFiberDeficiency` this makes the dichotomy sharp in the direction that
-- matters for the plan: a wall bounded below always closes the deficiency spaces, and once the
-- kinetic sign is wrong the wall is unbounded below and the conclusion genuinely fails.
import BookProof.ChapterBddBelowWallEsa

-- `ChapterBddBelowFiberSumEsa` (plan QG-2, Case A — the composed operator): the companion
-- of `ChapterBddBelowWallEsa`.  Each fibre `−d²/dx_i² + V_i` (with `V_i` smooth and bounded
-- below, each with its own constant) is glued into one operator on the orthogonal direct sum
-- `ℓ²(i : ι, L²(ℝ))`, `H = ⊕ᵢ (−d²/dxᵢ² + Vᵢ)`.  The gluing instrument is
-- `DirectSumEsa.dsOp_essentiallySelfAdjointOn` (a deficiency space of an orthogonal direct sum
-- is the direct sum of the fibre deficiency spaces), so no relative bound, comparison operator
-- or commutator estimate is needed: **`fiberSumHam_essentiallySelfAdjoint_of_bddBelow`**, the
-- unitary flow `fiberSumHam_stone_flow`, and under a *uniform* fibre lower bound the form bound
-- `fiberSumHam_semibounded`.  The physical instance of QG-3.3's derived fibre list is
-- `qgFiberSum_esa` (d shear directions with harmonic walls plus one scalaron direction with the
-- Starobinsky wall) and `qgFiberSum_nonneg_form`.  Honest boundary: the decomposition is an
-- orthogonal direct sum of one-dimensional fibres, not a tensor product — nothing here claims
-- `−Δ + V` on `L²(ℝᵈ)` — and the wrong-sign conformal direction is Case B, where the
-- conclusion is false (`ChapterConformalFiberDeficiency`).
import BookProof.ChapterBddBelowFiberSumEsa

-- `ChapterHalfLineLimitCircle` (plan QG-2 / 29f Case B — the endpoint): the *free* half-line
-- kinetic operator `−d²/dy²` on the compactly supported smooth core of `L²((0,∞))` is **not**
-- essentially self-adjoint.  The densitized conformal direction lives on the half line
-- `y = √e ∈ (0,∞)` (the degenerate-tetrad endpoint `e = 0`), and this module exhibits its
-- purest failure mechanism: `deficiencyFun y = exp(−λy)` with `λ² = −i` is square integrable
-- on `(0,∞)` and satisfies the adjoint deficiency identity `⟪−v'', w⟫ = i⟪v, w⟫` for every test
-- `v`, so **`hlKin_not_deficiencyTrivialAt_I`** and **`hlKin_not_essentiallySelfAdjointOn`**;
-- by the sign-flip theorem of `ChapterConformalSignFlip` also
-- `hlKin_neg_not_essentiallySelfAdjointOn` (the wrong-sign `+d²/dy²` the densitized direction
-- carries).  `hlCore_ne_bot` shows the core is not vacuous.  Honest boundary: what is proved is
-- the endpoint (limit-circle) mechanism for the *free* kinetic, not a potential `V(y)`, and not
-- a statement about the multi-dimensional densitized operator.
import BookProof.ChapterHalfLineLimitCircle

-- `ChapterQgOuterFockEsa` (plan QG outer Fock): the gauge-fixed gravity Hamiltonian on the
-- **outer Fock space** `𝔉 = ⊕ₙ L²(ℝ^{84n})` of the one-particle field space `L²(ℝ⁸⁴)`.  The
-- `n`-particle sector Hamiltonian is the sum over the `n` particles of the one-particle
-- operator `½ Σ_j κ_j π_j² + ½ Σ_m T_m²` acting in that particle's `84` field-space
-- coordinates (`qgSectorPoly_eq_sum_particles`), and each sector is essentially self-adjoint on
-- its Gauss–polynomial core by the general quadratic (Carleman) theorem; the direct-sum gluing
-- instrument `DirectSumEsa.dsOp_essentiallySelfAdjointOn` then gives **`qgOuterFock_esa`**: the
-- full Hamiltonian is essentially self-adjoint on the finite-particle core of `𝔉`, with the
-- unitary flow `qgOuterHam_stone_flow`.  The lifted number-type operator `qgOuterN = dΓ(N₁)` is
-- positive (`qgOuterN_quadForm_nonneg`) and also essentially self-adjoint (`qgOuterN_esa`).
import BookProof.Qg.ChapterQgOuterFockEsa

-- `ChapterQgOuterFockFarisLavine` (plan QG outer Fock, Faris–Lavine route): the Faris–Lavine
-- apparatus on the outer Fock space.  A `Comparison` operator is a positive symmetric operator
-- whose shift `N + 1` is onto — exactly the three properties Theorem 1 of Faris–Lavine uses,
-- and by `Comparison.selfAdjoint` exactly self-adjointness.  Both constructions the strategy
-- chains together preserve them: the Friedrichs extension (`friedrichsComparison`, built as
-- `S⁻¹ − 1` for the resolvent `S = (P+1)⁻¹`, so `N + 1` is onto by construction) and the lift to
-- an `ℓ²`-direct sum (`dsComparison`, where surjectivity lifts because `‖xᵢ‖ ≤ ‖(Nᵢ+1)xᵢ‖`).
-- `qgOuterFriedN_isPositiveSelfAdjointExtension` is the lifted Friedrichs extension of the
-- positive one-particle operator `N₁ = −Δ + ‖x‖²/4`, and `dsFibOp_essentiallySelfAdjointOn` is
-- Faris–Lavine on a direct sum: uniform fibre data — a relative bound `‖Hᵢu‖ ≤ K‖(Nᵢ+1)u‖` and
-- the commutator bound `±i[H,N] ≤ cN` — give essential self-adjointness on the lifted domain,
-- with the *same* `c` (the commutator form of the lift is the sum of the fibre commutator
-- forms).  Honest boundary: `qgOuterFock_esa_farisLavine` carries those sector data as
-- hypotheses; the unconditional outer-Fock statement is `qgOuterFock_esa` above.
import BookProof.Qg.ChapterQgOuterFockFarisLavine

-- `ChapterQgOuterFockEllipticFL` (plan QG outer Fock, Faris–Lavine route, unconditional case):
-- the sector data of the previous module are discharged when the Hamiltonian is taken as its
-- own comparison operator, which needs the sector Hamiltonian to be *positive*.
-- `sqSumOp_quadForm_nonneg` supplies that: for a nonnegative signature the quadratic form of
-- `½ Σ_j κ_j π_j² + ½ Σ_r L_r²` is `½ Σ_j κ_j‖π_j u‖² + ½ Σ_r ‖L_r u‖² ≥ 0`.  The general lift
-- `dsFriedComparison` turns a family of densely defined positive symmetric fibre operators into
-- a comparison operator on the `ℓ²`-direct sum which is a positive self-adjoint extension of
-- `⊕ᵢ Sᵢ` (`dsFriedComparison_isPositiveSelfAdjointExtension`) and is essentially self-adjoint
-- on its domain (`dsFriedComparison_esa`).  The physical instance is
-- **`qgOuterEllipticFock_esa_farisLavine`**: the elliptic-signature gravity Hamiltonian on the
-- outer Fock space is essentially self-adjoint on the lifted Friedrichs domain, by Faris–Lavine
-- with `c = 0`, and the lift extends `⊕ₙ Σ_p h^{(p)}` on the finite-particle core.  Honest
-- boundary: the signature must be nonnegative — the physical hyperbolic `qgKappa` is not.
import BookProof.Qg.ChapterQgOuterFockEllipticFL

-- `ChapterHermiteLadderShift` (plan QG outer Fock, Faris–Lavine route — abstract instrument):
-- weighted shifts of an orthonormal family.  `norm_sum_shift_sq` is Pythagoras for a weighted
-- shift whose index map is injective on the summation set, and `norm_shift_le_of_diagonal` is
-- **the abstract relative bound**: a weighted shift whose weight is `≤ K(w+1)`, with `w` the
-- symbol of a diagonal operator `N`, obeys `‖Tu‖ ≤ K‖(N+1)u‖` — with no reference to the
-- dimension.
import BookProof.Toolbox.ChapterHermiteLadderShift

-- `ChapterGaussCoreQuadBounds` (plan QG outer Fock, Faris–Lavine route): the Gaussian-integral
-- toolbox on the Gauss–polynomial core of `L²(ℝᴰ)`.  The twisted derivative `coreD j` and its
-- calculus (`coreD_comm`, `coreD_mul`, `coreD_X_comm`), the quadratic form of the harmonic
-- comparison operator (`quadForm_harm_eq`, `quadForm_harm_nonneg`, `norm_sq_le_quadForm_harm`),
-- and the family of graph-norm bounds `norm_pgLp_le_shiftNorm`, `norm_kinPoly_le_shiftNorm`,
-- `norm_harmPoly_mul_le_shiftNorm`.  The two operator estimates are `norm_weighted_kin_le` (a
-- weighted second-order operator is `≤ sup|c|` times the graph norm of `N + 1`) and
-- `norm_mul_le_of_pointwise` (multiplication by a polynomial dominated by `λ‖x‖²`); **every
-- constant is independent of the dimension `D`**, which is what makes them usable uniformly in
-- the particle number.
import BookProof.ChapterGaussCoreQuadBounds

-- `ChapterSqSumFarisLavine` (plan QG outer Fock, Faris–Lavine route): the two Faris–Lavine
-- inequalities for the kinetic-plus-squares Hamiltonian `½ Σ_j κ_j π_j² + ½ Σ_r L_r²` against
-- the harmonic comparison operator, for an arbitrary *real* signature `κ` and an arbitrary
-- finite family of linear forms.  `schur_bound` (the Schur test) turns row/column `ℓ¹` bounds on
-- the coefficient matrix into the pointwise bounds `potFun_le_of_schur` and
-- `sum_gradFun_sq_le_of_schur`; `commPoly_eq` computes `[H, N]` in polynomial coordinates (it is
-- first order, with the gradient of the potential as coefficient), and the headlines are
-- **`norm_sqSumOp_le`** (`‖Hu‖ ≤ (3km/2 + 8B)‖(N+1)u‖`) and **`commForm_sqSumOp_le`**
-- (`|⟪u, i[H,N]u⟫| ≤ (km/2 + 2M)⟪u, Nu⟫`).  Neither constant depends on the dimension.
import BookProof.ChapterSqSumFarisLavine

-- `ChapterQgOuterFockCoreFL` (plan QG outer Fock, Faris–Lavine route): from a graph core to the
-- whole comparison domain.  Faris–Lavine wants the Hamiltonian on all of `𝒟(N)`, but concrete
-- Hamiltonians come on a small core.  `CoreData` packages a comparison operator, a graph core
-- (`IsGraphCore`: dense in the graph norm of `N`), a symmetric operator on it and a relative
-- bound `‖H₀u‖ ≤ K‖(N+1)u‖`; since `(N+1)` has dense range on the core, `H₀∘(N+1)⁻¹` is bounded
-- and extends continuously, giving `CoreData.ext` with `ext_core`, `ext_norm_le`,
-- `ext_symmetricOn` and `ext_commForm_le` — the same constants, now on all of `𝒟(N)` — and
-- `CoreData.ext_essentiallySelfAdjointOn`.
import BookProof.Qg.ChapterQgOuterFockCoreFL

-- `ChapterQgOuterFockFullFL` (plan QG outer Fock, Faris–Lavine route — **unconditional, physical
-- signature**): the sector hypotheses of `qgOuterFock_esa_farisLavine` are discharged for the
-- actual gravity Hamiltonian.  `isGraphCore_of_eigenbasis` / `harmFried_isGraphCore` make the
-- Gauss–polynomial core a graph core for the Friedrichs oscillator in every dimension (product
-- Hermite eigenbasis); `qgTorsionVecN_row_le` and `qgTorsionVecN_col_le` give the Schur data of
-- the `n`-particle torsion family with bounds `2` and `64` **independent of `n`** (a torsion
-- form of a given particle involves only that particle's coordinates), and `qgKappaN_abs_le`
-- bounds the signature by `1/16`; the two Faris–Lavine inequalities then hold with the constants
-- `qgFLK`, `qgFLc` uniform in the particle number.  The headline is
-- **`qgOuterFock_esa_farisLavine_full`**: the full gauge-fixed 3D quantum-gravity Hamiltonian,
-- with its physical *hyperbolic* signature, is essentially self-adjoint on the domain of the
-- lifted Friedrichs extension of the positive one-particle operator `N₁ = −Δ + ‖x‖²/4`, and the
-- operator so realized extends `qgOuterHam` on the finite-particle core.
import BookProof.Qg.ChapterQgOuterFockFullFL

-- `ChapterQgOuterFockInteractionFL` (plan QG outer Fock, Faris–Lavine route — **interacting**):
-- the previous chapter's Hamiltonian is a sum of one-particle operators; this one removes that
-- restriction.  A `QgFamily` is a family of sector Hamiltonians `½ Σ_I κ_I π_I² + ½ Σ_r L_r²` in
-- which the linear forms `L_r` may freely mix the coordinates of *different* particles, subject
-- only to three bounds uniform in the particle number: `|κ_I| ≤ km`, an `ℓ¹` row bound `a` per
-- form and an `ℓ¹` column bound `b` per coordinate.  Then `QgFamily.esa_farisLavine` gives
-- essential self-adjointness on the domain of the lifted Friedrichs extension of
-- `N₁ = −Δ + ‖x‖²/4`, with the constants `flK = 3km/2 + 4ab` and `flc = km/2 + 2ab`, which
-- depend on the family only through `km`, `a`, `b` — exactly the uniformity the `ℓ²`-direct-sum
-- Faris–Lavine theorem needs.  The physical instance `qgIntFamily lam` carries, besides each
-- particle's `64` torsion forms, the nearest-neighbour torsion couplings
-- `lam·(T_m^{(p)} − T_m^{(p+1)})`; each such form spans two different particles
-- (`qgCoupling_spans_two_particles`), yet the row bound `2 + 4|lam|` and the column bound
-- `64 + 128|lam|` stay independent of `n` because each particle lies in exactly two coupling
-- blocks.  The headline is **`qgInteracting_esa_farisLavine`**: the gauge-fixed 3D
-- quantum-gravity Hamiltonian *including all interaction/coupling terms* is essentially
-- self-adjoint on the outer Fock space by Faris–Lavine.
import BookProof.Qg.ChapterQgOuterFockInteractionFL

-- `ChapterSqSumOuterFamily` (the same instrument at an arbitrary fibre dimension): the
-- development of `ChapterQgOuterFockInteractionFL` with the sequence of sector dimensions
-- `dim : ℕ → ℕ` as a parameter.  `outerFock`, `outerCore`, `outerComparison`,
-- `outerCore_le_friedDom` build the outer Fock space `⊕ₙ L²(ℝ^{dim n})` and the lifted
-- Friedrichs extension of `N₁ = −Δ + ‖x‖²/4` on it, and `SqFamily.esa_farisLavine` is the
-- Faris–Lavine headline for a family of sector Hamiltonians `½ Σ_I κ_I π_I² + ½ Σ_r L_r²`
-- with the three bounds `km`, `a`, `b` uniform in the particle number.  It is what the
-- Navier–Stokes thread needs (fibre dimension `18` per parcel).
import BookProof.ChapterSqSumOuterFamily

-- `ChapterNsOuterFockFarisLavine` (plan Navier–Stokes outer Fock, Faris–Lavine route): the
-- Navier–Stokes analogue of the two chapters above, with the *same* comparison operator
-- `dΓ(N₁)`.  A parcel carries the `18` gauge-fixed field variables of
-- `ChapterNavierStokesGaugeY` — the velocity modes `u_i`, the derivative modes `u_{i,j}`,
-- the Laplacian modes `u_{i,jj}` and the auxiliary expansion coordinates `y_j` — so the
-- `n`-parcel sector is `L²(ℝ^{18n})`.  The Hamiltonian is `½ Σ_I π_I² + ½ Σ_r L_r²` with the
-- squared Navier–Stokes constraint `Σ_j bv_j u_{i,j} − nu·u_{i,jj}`, the derivative
-- gauge-fixing `lam·(u_{i,j} + u_i − u_i^{next})` and its Laplacian analogue — the forms that
-- fix the variables representing *spatial derivatives of the field* and that couple
-- neighbouring parcels (`nsVec_coupling`, `ns_interaction_nontrivial`) — and the `y`-gauge
-- fixing `gg·y_j`; `linForm_nsConstraint`, `linForm_nsTie`, `linForm_nsLap` and
-- `linForm_nsGaugeY` write the four families out as polynomials in the field variables.
-- `nsVec_row_le` and `nsVec_col_le` give Schur bounds `7B` and `6B`
-- independent of the parcel number, so the headline **`nsOuterFock_esa_farisLavine`** holds:
-- the full gauge-fixed Navier–Stokes Hamiltonian, interaction and gauge-fixing terms
-- included, is essentially self-adjoint on the domain of the lifted Friedrichs extension of
-- `N₁` on the outer Fock space.  The advection is taken with a background velocity field —
-- the Hamiltonian is quadratic, as in the gravity sector — and no claim is made about global
-- regularity of the classical Navier–Stokes equations.
import BookProof.Ns.ChapterNsOuterFockFarisLavine
-- `ChapterSqSumOuterSingleTime` (plan 2026-09-04f, the general half of NS next step 1): for
-- *every* uniform kinetic-plus-squares family on the sectors of an outer Fock space, the
-- particle-number truncations converge to the exact Hamiltonian on the finite-particle core,
-- hence in the strong resolvent sense; the generator carries no time dependence and the
-- truncated propagators converge at every single finite time.
import BookProof.ChapterSqSumOuterSingleTime
-- `ChapterNsOuterFockSingleTime` (plan 2026-09-04f, NS next step 1): the Navier–Stokes
-- instance of that package — unconditional, since the outer-Fock Navier–Stokes Hamiltonian
-- is already essentially self-adjoint on the finite-particle core.
import BookProof.Ns.ChapterNsOuterFockSingleTime

-- `ChapterScalaronFiberFL` (scalaron fibre of the outer-Fock quantum-gravity Hamiltonian):
-- the one-dimensional scalaron operator `−∂²_φ + φ²/4 + V(φ) + s` with a smooth non-negative
-- wall `V` — the Einstein-frame Starobinsky potential with the **full exponential**, no Taylor
-- truncation — on the compactly supported smooth core: symmetry, essential self-adjointness,
-- the quadratic form and the relative bounds of `φ`, `d/dφ` and the operator itself against the
-- shift `h_s + 1`, all with constants independent of `s`, and the Friedrichs extension packaged
-- as a Faris–Lavine comparison operator with the core as a graph core.
import BookProof.Qg.ChapterScalaronFiberFL

-- `ChapterScalaronOuterFockFL` (the full quantum-gravity Hamiltonian on the outer Fock space):
-- the `ℓ²`-direct sum `⊕_a L²(ℝ)` of scalaron fibres over the gauge-fixed vielbein modes, the
-- lift of the fibrewise Friedrichs extensions to a comparison operator `N`, the finite-particle
-- core as a graph core for it, and the full Hamiltonian `secHam` — fibrewise scalaron with the
-- exponential wall, vielbein self-interaction `A` and scalaron–vielbein coupling `B`.  Symmetry,
-- the relative bound `‖H x‖ ≤ (1 + 3K)‖(N + 1)x‖` (Schur test on the bands) and the Faris–Lavine
-- commutator bound `|⟪x, i[H, N]x⟫| ≤ 6K·⟪x, Nx⟫` give the headline
-- **`secHam_essentiallySelfAdjointOn`**: essential self-adjointness on the domain of `N`.
import BookProof.Qg.ChapterScalaronOuterFockFL

-- `ChapterQgVielbeinModeInstance` (the concrete mode data): the mode data of the outer-Fock
-- quantum-gravity Hamiltonian assembled from elementary entrywise bounds (`ofBounds`), the
-- observation that on a finite mode set every Hermitian pair of mode matrices is admissible
-- (`ofFintype`), and the three-dimensional gauge-fixed vielbein lattice model — the nine
-- components `e_μ^a` per site, the Gram matrix of all discrete torsion terms and the
-- scalaron–vielbein coupling — with **`starobinsky_qgLattice_esa`**.
import BookProof.Qg.ChapterQgVielbeinModeInstance

-- `ChapterQgContinuumModeInstance` (the same Hamiltonian **without the lattice
-- approximation**): the modes are the exact Fourier modes of the vielbein on the periodic
-- spatial box, infinitely many of them, and the spatial derivative is the exact multiplier
-- `∂_μ ↦ i k_μ` rather than a finite difference.  Momentum conservation makes the mode
-- matrices banded with band size nine, and the Faris–Lavine bounds hold uniformly in the
-- momentum, giving **`starobinsky_qgContinuum_esa`**.
import BookProof.Qg.ChapterQgContinuumModeInstance

-- `ChapterQgBrstDerivativeGauge` (BRST gauge fixing of a variable to a spatial derivative,
-- as in the Navier–Stokes gauge-`y` construction): the extended variables carry auxiliary
-- derivative modes in which the torsion is derivative-free and linear, the gauge condition
-- fixes each auxiliary variable to the corresponding spatial derivative of the vielbein, and
-- `gaugeReduce_extTorsionCoef` / `gaugeReduce_gram` show that the gauge-fixed forms and Gram
-- matrix are exactly those of the continuum model.  `restrictModes` records that admissible
-- mode data restricted to any subset of the modes is again admissible.
import BookProof.Qg.ChapterQgBrstDerivativeGauge

-- `ChapterQgOuterFockFlow` (the dynamics): the domain of a Faris–Lavine comparison operator
-- is dense, so essential self-adjointness of the quantum-gravity Hamiltonian on the outer
-- Fock space yields a unique self-adjoint realization and, by Stone, the unitary group it
-- generates (`qgOuterFock_stone_flow`); together with the project's Trotter–Kato layer, any
-- strongly resolvent-convergent family of self-adjoint approximations — the interface of the
-- shift-invert Hashimoto/SIRK schemes — has flows converging to it locally uniformly in time.
import BookProof.Qg.ChapterQgOuterFockFlow

-- `ChapterQgOuterFockOneParticle` (the Fock-of-a-Fock structure made explicit): the outer
-- Hamiltonian conserves the outer particle number and is the second quantization of a single
-- one-particle kernel `h_{ab}` — the fibre scalaron Hamiltonian with the full exponential
-- wall on the diagonal, the torsion Gram matrix and the scalaron–vielbein coupling off it.
-- `secHam_matrix_element` is exactly the sandwich `⟪a†_a v, H a†_b u⟫ = ⟪v, h_{ab} u⟫`, the
-- kernel is Hermitian, and `secHam_eq_sum_oneParticle` reassembles `H` from it.
import BookProof.Qg.ChapterQgOuterFockOneParticle

-- `ChapterQgTruncationResolvent` (the numerical layer, unconditionally): essential
-- self-adjointness of the quantum-gravity Hamiltonian descends from the comparison domain to
-- the finite-particle core, which gives the general criterion that self-adjoint realizations
-- of operators converging pointwise on a common core converge in the strong resolvent sense.
-- Applied to the mode truncation — the exact fibre operator with the full exponential wall,
-- the interactions dropped outside a window of modes — it removes the resolvent-convergence
-- hypothesis of `ChapterQgOuterFockFlow`: the momentum-cutoff flows converge to the exact
-- quantum-gravity flow, uniformly on compact time intervals.
import BookProof.Qg.ChapterQgTruncationResolvent

-- `ChapterQgTimeStepping` (a time-stepping scheme, which the SIRK/Hashimoto algorithm does
-- *not* require — see `ChapterSirkSingleTimeShift`): the Crank–Nicolson (Cayley) step
-- `C(τ) = (1 − iτH/2)(1 + iτH/2)⁻¹`, one shift-invert solve per step.  It is exactly
-- unitary at every step size, second-order consistent on the domain of `H²`, and its
-- iterates converge to `e^{−itH}v` for every vector.
import BookProof.Qg.ChapterQgTimeStepping

-- `ChapterSirkSingleTimeShift` (one shift, one finite time): the SIRK/Hashimoto algorithm
-- needs no time discretization — it evaluates the propagator at a single finite time by a
-- rational function of the bounded shift-invert resolvent.  The first resolvent identity and
-- normality of the resolvent show that strong convergence of the shift-invert operators at
-- *one* nonzero shift implies it at *every* nonzero shift, hence, by Trotter–Kato,
-- convergence of the propagators at every single finite time — with no boundedness of the
-- Hamiltonian.  Instantiated for the outer-Fock quantum-gravity Hamiltonian.
import BookProof.Sirk.ChapterSirkSingleTimeShift

-- `ChapterQgManifoldModeInstance` (a general spatial manifold, not a periodic box): in the
-- vielbein variables the mode data of a closed Riemannian three-manifold is the spectrum of
-- the Laplace-type operator together with the Hodge-diagonal torsion eigenvalues, so an
-- arbitrary spectrum is admissible.  Essential self-adjointness, the spectral cutoff and the
-- fully discrete Crank–Nicolson evolution hold verbatim there.
import BookProof.Qg.ChapterQgManifoldModeInstance

-- `ChapterQgTimeIndependentFlow` (the 3D BRST gauge fixing gives a Hamiltonian with no time
-- dependence): the gauge condition fixes the auxiliary variables to *spatial* derivatives of
-- the vielbein, so the generator is autonomous.  The two-parameter propagator therefore
-- depends on the two times only through their difference, obeys Chapman–Kolmogorov, and is
-- the unique solution operator of the Schrödinger equation — no time ordering, no Dyson
-- series and, with the shift-invert layer, no time discretization: the algorithm is run at a
-- single finite time.
import BookProof.Qg.ChapterQgTimeIndependentFlow

-- `ChapterFiniteSectionSingleTime` (the finite-section/Galerkin approximation scheme on an
-- `ℓ²` mode space): the matrix of an essentially self-adjoint mode Hamiltonian in the mode
-- basis, restricted to a finite window, is a bounded self-adjoint operator; along an
-- exhausting family of windows these finite sections converge to the Hamiltonian on the
-- core, hence in the strong resolvent sense, hence — at every nonzero shift and every single
-- finite time — in the propagator sense.  This is the Navier–Stokes/Yang–Mills counterpart
-- of the quantum-gravity mode truncation.
import BookProof.ChapterFiniteSectionSingleTime

-- `ChapterNsTimeIndependentFlow` (the `y`-gauge-fixed Navier–Stokes Hamiltonian carries no
-- time dependence): the gauge generator is the *spatial* `∂/∂y_j`, so the quantized
-- generator is autonomous; its propagator is time-translation invariant and uniquely solves
-- the Schrödinger equation, and the finite sections converge at every nonzero shift and
-- every single finite time — for the Eulerian fiber Hamiltonian and for the canonical
-- Lagrangian (parcel) Hamiltonian.
import BookProof.Ns.ChapterNsTimeIndependentFlow
-- `ChapterNavierStokesEsaConsolidation` (plan 2026-09-04f, NS next step 2): the index of the
-- Navier–Stokes self-adjointness statements of record — the six realizations (Eulerian with
-- its sharp negative, Lagrangian Kato–Rellich, Fock-of-Fock, momentum, differential, outer
-- Fock), the change-of-variables transfers between them and the single-time packages, under
-- uniform names in one namespace, so downstream modules import once.
import BookProof.Ns.ChapterNavierStokesEsaConsolidation

-- `ChapterQymTimeIndependentFlow` (the Weyl-gauge quantum Yang–Mills Hamiltonian carries no
-- time dependence): in the Weyl gauge `A₀ = 0` the Hamiltonian is the sum of squares of the
-- spatial electric and magnetic fields, so the second-quantized generator is autonomous;
-- its Friedrichs realization has a time-translation-invariant propagator, and — given
-- essential self-adjointness on the finite-occupation core, unconditional when the working
-- basis diagonalizes the one-particle operator — the finite sections converge at every
-- nonzero shift and every single finite time.
import BookProof.ChapterQymTimeIndependentFlow

-- `ChapterResolventMinMaxLadder` (plan: the QG next step, "the min–max ladder through the
-- resolvent"): the Courant–Fischer ladder of an **unbounded** non-negative self-adjoint
-- linear relation `T`, compared with the ladder of its bounded resolvent `R = (T + 1)⁻¹`
-- read from the top.  Cauchy–Schwarz for the non-negative form of `R` gives the pointwise
-- inequality `‖y‖⁴ ≤ (‖y‖² + Re⟪y, Ty⟫)·Re⟪y, Ry⟫`, hence `1/ν_k − 1 ≤ μ_k(T)` for every
-- rung; at the bottom rung this is an equality, so the lowest min–max level of `T` is
-- `1/sSup (spectrum R) − 1`, and a gap of the resolvent's ladder is a gap of `T`'s.
import BookProof.Toolbox.ChapterResolventMinMaxLadder

-- `ChapterResolventMinMaxEquality` (the same plan item, completed): the reverse ladder
-- inequality.  With the functional-calculus toolkit of `ChapterMinMaxSpectrum` — the
-- spectral estimates `(c − δ)R ≤ R²` on the range of a step symbol `q(R)` and `R ≤ c` on
-- its kernel, plus the dimension dichotomy — the comparison of the two ladders becomes an
-- **equality at every rung**: `μ_k(T) = 1/ν_k − 1`, and the gap of `T`'s ladder is exactly
-- `1/ν₁ − 1/ν₀`.
import BookProof.Toolbox.ChapterResolventMinMaxEquality

-- `ChapterHermiteBandCalculusHigher` (2026-09-07 wave): the graded band calculus of
-- **arbitrary order**.  The growth family `gpow m n = √(n+1)^m`, the general composition law
-- (radii and orders add, with the explicit constant `M₁C₁C₂√(r₁+1)^{m₂}`), the predicates
-- `IsBandR r m` / `IsBandDeg m` and their closure properties, and the fact that
-- multiplication by an arbitrary polynomial is a band operator of its total degree.
import BookProof.Toolbox.ChapterHermiteBandCalculusHigher

-- `ChapterYangMillsBandBounds` (2026-09-07 wave): the Hermite matrix of the **full
-- non-abelian** gauge-fixed Yang–Mills Hamiltonian.  `ymPoly fabc` is a band operator of
-- radius `4` and order `4`, so every column of its matrix has boundedly many entries, an
-- entry vanishes unless the total degrees differ by at most `4`, and every entry is bounded
-- by `C(deg+1)²` — the certificate data the Gershgorin/Schur criteria consume.  No
-- self-adjointness and no gap is claimed for `f_abc ≠ 0`.
import BookProof.Qym.ChapterYangMillsBandBounds

-- `ChapterYangMillsWeightedGates` (2026-11-13): the band bounds of the chapter above re-read as
-- the weighted Schur gates of `BookProof.FockWeightedSchur` with the symbol `w_k = (deg+1)²`.
-- `ymHermCol_row_col_gates` proves the row and column gates with one explicit constant (the band
-- makes `(deg+1)²` slowly varying across four degrees), so
-- `ymHermCol_essentiallySelfAdjointOn_core_of_commBound` leaves exactly one hypothesis — the
-- commutator gate — and the module records why the band calculus cannot supply it at order `4`.
import BookProof.Qym.ChapterYangMillsWeightedGates
-- **The Yang–Mills gates in `coreBasis` coordinates.**  The bridge hypothesis
-- `coreBasis e k = u_k • ψ_{e k}` with `‖u_k‖ = 1` is stated explicitly; from it the
-- `coreBasis` matrix of `ymPoly fabc` is the Hermite matrix under the diagonal phases, so all
-- three gates and the essential self-adjointness conclusion transfer unchanged.
import BookProof.Qym.ChapterYangMillsCoreBasisGates

-- **The one-particle core comparison behind the Yang–Mills Fock Hamiltonian.**  The Weyl
-- operator is the `coreRep` transport of `ymPoly`, so `ymOnePart` is the `coreRepBasis`
-- transport, hence the gate matrix `ymCoreCol` and the `F.11` Fock matrix `ymFockCol` are the
-- same matrix; the module header records that the asymmetric finite-occupation statement needs
-- a symmetric-Fock unitary, not a core inclusion.
import BookProof.Qym.ChapterYangMillsCoreComparison

-- `ChapterYangMillsGhostSector` (2026-09-07 wave): the Faddeev–Popov ghost sector of the 3D
-- gauge-fixed Yang–Mills Hamiltonian, as the orthogonal direct sum over ghost configurations
-- of copies of `L²(ℝ⁹⁹)`.  Symmetry, ghost-number conservation and the decoupling of the
-- ghost vacuum hold for every `f_abc`; in the abelian (QED) case the total gauge+ghost
-- Hamiltonian is essentially self-adjoint, generates a unitary group, and stays so under any
-- bounded symmetric gauge–ghost coupling.
import BookProof.Qym.ChapterYangMillsGhostSector

-- `ChapterQedAbelianConsolidation` (2026-09-07 wave): the abelian/QED thread in one place —
-- one-particle and Fock essential self-adjointness, the Friedrichs selection being empty,
-- the single-time package, the absence of a one-particle form gap, the photon no-gap
-- obstruction, and the ghost sector.  Re-exports only.
import BookProof.Qed.ChapterQedAbelianConsolidation
import BookProof.Qed.ChapterQedFreeFieldFlow
import BookProof.Qed.ChapterQedChargedMatterBoundary
import BookProof.Qed.ChapterQedBrstScope
-- `ChapterQedBrstQuotient` (D12): the abelian book BRST cohomology quotient
-- `ker Ω / im Ω` as a linear quotient, plus a nonzero-derivative abelian charge.
import BookProof.Qed.ChapterQedBrstQuotient
import BookProof.Qed.ChapterQedLiveCert
-- `ChapterQedMomCont` (D6): the continuous-momentum Maxwell fibre `qedMomContModel`
-- on `L²(ℝ³_k × ℝ³_A)`, with continuous-momentum ESA, Friedrichs/Stone flow,
-- transverse dispersion `ω(k) = |k|`, continuous IR obstruction, and Gauss commutation.
import BookProof.Qed.ChapterQedMomCont
-- `ChapterQedSpectralPvm` (D7): Borel PVMs, symmetries, and `Γ(conjL2)` for `qedMomContModel`
import BookProof.Qed.ChapterQedSpectralPvm
-- `ChapterQedDynamicLiveCert` (D8): continuous-momentum QED time reversal,
-- signed Duhamel/Taylor–CRT return bounds, and polynomial-window cutoff rate.
import BookProof.Qed.ChapterQedDynamicLiveCert
-- `ChapterQedFockAlgebra` (D9): QED Fock commutator homomorphism, outer U(1) Gauss
-- invariance, composition contrast, and weak/physical coupling Dyson remainder bounds.
import BookProof.Qed.ChapterQedFockAlgebra
-- `ChapterQedDiracMatter` (D10): minimal-coupling Dirac–Maxwell spinor core and
-- concrete inhabitant of `ChargedMatterQedInterface`.
import BookProof.Qed.ChapterQedDiracMatter

-- `ChapterFarisLavineOnly` (2026-09-11 wave): essential self-adjointness **only through
-- Faris–Lavine**.  `CoreData.esa_on_core` brings the Faris–Lavine conclusion back from the
-- domain of the comparison operator to the graph core itself, and
-- `sqSumOp_esa_farisLavine` replaces the Carleman proof of essential self-adjointness of
-- `½ Σ κ_j π_j² + ½ Σ_r L_r²` by the commutator criterion, with the Friedrichs extension of
-- `N₁ = −Δ + ‖x‖²/4` as comparison operator — the only certificate that lifts to the outer
-- Fock space.
import BookProof.Toolbox.ChapterFarisLavineOnly

-- `ChapterYangMillsOuterFockFL` (2026-09-11 wave): the 3D gauge-fixed Yang–Mills Hamiltonian
-- on the outer Fock space `⊕ₙ L²(ℝ^{99n})`, by Faris–Lavine.  The one-particle abelian
-- Hamiltonian is identified as a kinetic-plus-squares operator and re-proved essentially
-- self-adjoint through Faris–Lavine; the parcel model adds the Gauss gauge-fixing forms and
-- the nearest-neighbour ties of the independent derivative coordinates, and the lifted
-- Hamiltonian is essentially self-adjoint on the domain of the lifted Friedrichs extension.
import BookProof.Qym.ChapterYangMillsOuterFockFL

-- `ChapterEsaFarisLavineIndex` (2026-09-11 wave): the index of the Faris–Lavine-only
-- essential-self-adjointness statements of the three threads (QYM, NS, QG including the full
-- exponential scalaron potential), on the sector core, on the finite-particle core of the
-- outer Fock space, and on the domain of the lifted Friedrichs comparison operator.
import BookProof.ChapterEsaFarisLavineIndex

-- `ChapterQg3DGaugeFarisLavine` (2026-09-11 wave, second pass): the 84-coordinate 3D
-- gauge-fixed gravity Hamiltonian — tetrad plus the independent coordinates representing the
-- spatial derivatives of the tetrad — re-proved essentially self-adjoint **through
-- Faris–Lavine only**, with the 3D gauge condition and the gauge fixing of the derivative
-- coordinates added as quadratic gauge-fixing terms, on the one-particle space and on the
-- nested Fock space `⊕ₙ L²(ℝ^{84n})`, whose Hamiltonian is shown to conserve the particle
-- number.
import BookProof.Qg.ChapterQg3DGaugeFarisLavine

-- `ChapterQgVielbeinScalaronGaugeFL` (2026-09-11 wave, second pass): the complete gravity
-- Hamiltonian — vielbein in exact Fourier modes (no lattice), independent derivative
-- variables with their gauge fixing, the 3D transverse gauge fixing, and the scalaron with
-- the full exponential Einstein-frame potential and its coupling to the trace of the
-- vielbein — essentially self-adjoint on the outer Fock space by Faris–Lavine, on the
-- lifted Friedrichs domain and on the finite-particle core, with particle-number
-- conservation.
import BookProof.Qg.ChapterQgVielbeinScalaronGaugeFL

-- `ChapterScalaronNotQuadratic` (2026-09-12 wave): the full exponential Einstein-frame
-- scalaron potential is not a polynomial of degree `≤ 2`, hence not a half-sum of squares of
-- linear forms.  This is the precise obstruction that keeps the gravity Hamiltonian *with*
-- the scalaron out of the kinetic-plus-squares class to which the 84-coordinate jet model
-- (tetrad and its derivative coordinates, no scalaron) belongs, and is why that Hamiltonian
-- is proved essentially self-adjoint by the Faris–Lavine mode machinery with a genuine wall.
import BookProof.Qg.ChapterScalaronNotQuadratic

-- `ChapterYangMillsFockFriedrichs` (2026-09-12 wave): quantum Yang–Mills on the nested Fock
-- space `⊕ₙ L²(ℝ^{99n})` by the **direct Friedrichs extension**.  The Hamiltonian — kinetic
-- term, full magnetic energy at arbitrary real structure constants (the quartic non-abelian
-- case included) and the 3D gauge-fixing forms in the independent derivative coordinates —
-- is a positive sum of squares, hence bounded below, so no Faris–Lavine commutator
-- certificate is needed: symmetry and positivity are fibrewise and lift to the outer Fock
-- space, where the Friedrichs extension and its unitary flow are constructed, and the outer
-- Hamiltonian conserves the particle number.
import BookProof.Qym.ChapterYangMillsFockFriedrichs

-- **The symmetric-Fock second quantization of the one-particle Yang–Mills Hamiltonian.**  For
-- arbitrary `fabc`, including asymmetric structure constants, `dΓ(H₁)` is essentially
-- self-adjoint on the symmetric Fock space (`ym_bosonicFock_esa`), and
-- `ymFockCol_esa_of_bridge` is the transfer from an intertwining occupation/Fock isometry —
-- the piece the module header names as missing — to the finite-occupation statement.
import BookProof.Qym.ChapterYangMillsFockSymmetric

-- **The occupation description of the symmetric sector, in the two-dimensional toy case.**
-- `ChapterYangMillsOccupationToy` proves the Hilbert-space identification that
-- `ChapterYangMillsFockSymmetric` leaves open in general: for a two-dimensional one-particle
-- space with an explicit basis, the binary strings of length `n` (label families
-- `Fin n → Fin 2`) are counted by `card_fiber` (`#fiber = n.choose k`), any two with the same
-- occupation are permutation-related (`exists_perm_comp`), the orbit sums are orthogonal with
-- squared norms `n.choose k` (`inner_orbitSum`) and span the symmetric sector
-- (`mem_span_orbitSum`), so the normalised orbit sums `occVec` are an orthonormal basis of the
-- sector (`sectorOnb`) and `sectorIsometry` is the resulting identification
-- `EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ sector (bosonicProj Hs n)`.  The `99`-mode QYM space has
-- no orthonormal basis, so this does not instantiate there; it is the toy case the general
-- statement must reduce to.
import BookProof.Qym.ChapterYangMillsOccupationToy

-- **The occupation counting over an abstract Hilbert basis.**
-- `ChapterYangMillsOccupationGeneral` redoes the occupation bookkeeping of the toy for an
-- arbitrary finite index type `ι`: the occupation function `occFun` of a label family, the
-- fact that its values sum to the particle number (`sum_occFun`), the transitivity of the
-- permutation action on families of equal occupation (`exists_perm_comp`, built from
-- `Equiv.ofFiberEquiv` label by label), the orthogonality of the orbit sums with the fibre
-- cardinality as the squared norm (`inner_orbitSum`), and the spanning of the symmetric
-- sector by the orbit sums (`mem_span_orbitSum`).  The normalisation is *not* repeated there:
-- it needs the multinomial count `#fibre = Nat.multinomial univ k`, proved in the next module.
import BookProof.Qym.ChapterYangMillsOccupationGeneral

-- **The multinomial count of an occupation fibre, and the normalised occupation basis.**
-- `ChapterYangMillsOccupationBasis` closes the count the previous module left open, by
-- counting the orbit `{f₀ ∘ τ}` of a representative as the coset space `Perm (Fin n) / Stab f₀`:
-- the stabiliser is the product of the permutation groups of the label classes
-- (`card_stabilizer`), so `#fibre * ∏ i, (k i)! = n!` (`card_fib_mul_prod_factorial`) and
-- `#fibre = Nat.multinomial univ k` (`card_fib`).  Dividing the orbit sums by `√(multinomial)`
-- then gives an orthonormal family (`orthonormal_occVecGen`) spanning the `n`-particle sector
-- (`span_occVecGen`), hence an occupation basis `occOnbGen` and an isometry
-- `sectorIsometryGen : ℓ²(occIndex n) ≃ₗᵢ sector (bosonicProj Hs n)` for an *arbitrary* finite
-- one-particle Hilbert basis `b : OrthonormalBasis ι ℂ Hs.carrier` — this is the Hilbert-space
-- identification `bosonicFock` leaves open, obtained without any basis of the 99-mode space.
import BookProof.Qym.ChapterYangMillsOccupationBasis

-- **Second quantization and the occupation-number operator in the toy.**
-- `ChapterYangMillsSecondQuantizationToy` shows that `sectorIsometry` is not merely an
-- isometry: the product-type second quantization `dGammaDiag` of a diagonal one-particle
-- operator is diagonal on the occupation states with eigenvalue `lam 0 ^ k * lam 1 ^ (n-k)`
-- (`dGammaDiag_occVec`), and the isometry `sectorIsometry_dGamma` conjugates that operator
-- into the occupation-diagonal operator `occDiag` of the model `ℓ²(Fin (n+1))`; the
-- occupation-number weight `k + (n - k) = n` (`occNumber_eq`) makes the number operator on
-- the model correspond to the degree operator `n • id` on the sector
-- (`sectorIsometry_numberOp`).
import BookProof.Qym.ChapterYangMillsSecondQuantizationToy

-- **The sum form `dΓ(A)` on the nested tensor presentation.**  `ChapterYangMillsSecond
-- QuantizationSum` defines `dΓ(A)` by the Leibniz recursion `A ⊗ 1 + 1 ⊗ dΓ(A)` on the whole
-- tensor power — the form the number and free Hamiltonians are written in — and proves its
-- meaning: the sum over slots on a pure tensor (`dGammaSum_purePow`), the matrix action of a
-- non-diagonal one-particle operator (`dGammaSum_powVec_matrix`), the *sum* of eigenvalues in
-- the diagonal case (`dGammaSum_powVec_diag`, against the toy's *product*), invariance under the
-- permutation action hence preservation of the symmetric sector with no hypothesis on `A`
-- (`dGammaSum_mem_sector`, `dGammaSector`), `dΓ(1) = n • id` (`dGammaSum_id_apply`), and
-- agreement with `derPow` on the core tensor power (`dGammaSum_inclPow`).
import BookProof.Qym.ChapterYangMillsSecondQuantizationSum

-- **The basis-free finite-support occupation sector.**  `ChapterYangMillsOccupationBasisFree`
-- defines `symPure` (the symmetrised pure tensor of a finite family of one-particle vectors)
-- and shows the span of these is *exactly* the symmetric sector (`span_symPure_eq_sector`), so
-- `finiteSupport Hs n` describes the `n`-particle occupation sector with no one-particle Hilbert
-- basis at all; the sum form preserves it (`dGammaSum_finiteSupport_mapsTo`), and when a basis
-- happens to exist the normalised occupation states lie in it (`occVecGen_mem_finiteSupport`).
import BookProof.Qym.ChapterYangMillsOccupationBasisFree

-- **Symmetry, self-adjointness and boundedness of the sum form.**
-- `ChapterYangMillsSecondQuantizationBounded` proves that `dΓ(A)⁽ⁿ⁾` is symmetric on the whole
-- `n`-particle space whenever `A` is (`dGammaSum_isSymmetric`, no finite-dimensionality), hence
-- self-adjoint in the algebraic sense in finite dimension
-- (`dGammaSum_isSelfAdjoint_of_finiteDimensional`), and continuous with an explicit norm bound
-- there (`dGammaSum_continuous`, `dGammaSum_bounded`).
import BookProof.Qym.ChapterYangMillsSecondQuantizationBounded

-- **The sum/product bridge `dΓ(A) = d/dt Γ(e^{tA})|_{t=0}`.**
-- `ChapterYangMillsSecondQuantizationBridge` defines the product form `Γ(B)` on the nested
-- presentation (`GammaProd`), proves the product rule for the tensor pairing
-- (`hasDerivAt_tmul`), differentiates `Γ(B t)` to `dΓ(B')` for any family with `B 0 = 1`
-- (`GammaProd_hasDerivAt`), and instantiates at `B t = e^{tA}` for a bounded `A`, giving
-- `HasDerivAt (fun t => Γ(e^{tA})⁽ⁿ⁾ x) (dΓ(A)⁽ⁿ⁾ x) 0` (`hasDerivAt_gammaExp`).  The same
-- module records the honest boundary: the unbounded case needs Stone's theorem.
import BookProof.Qym.ChapterYangMillsSecondQuantizationBridge

-- **The sum form and the occupation sector at the 99-mode Yang–Mills space.**
-- `ChapterYangMillsSecondQuantization99` instantiates the two constructions at `Hs99 = L²(ℝ⁹⁹)`:
-- on the core tensor power the sum form of *any* extension of `A99 fabc` is the core derivation
-- (`dGammaSum99_eq_derPow`), hence on the sector domain it *is* the operator `sectorOp`
-- (`dGammaSum99_eq_sectorOp`) whose essential self-adjointness is `ym_bosonicFock_esa`; the
-- sector statement is the basis-free one (`finiteSupport99_eq_sector`).  The occupation-basis
-- results cannot be instantiated there: `L²(ℝ⁹⁹)` has no constructed orthonormal basis.
import BookProof.Qym.ChapterYangMillsSecondQuantization99

-- **Boundedness in infinite dimension, and the unbounded Stone bridge.**
-- `ChapterYangMillsSecondQuantizationTensorCLM` supplies the continuous linear map version of
-- `TensorProduct.map` (`TensorProduct.mapCLM`, with `‖S ⊗ T‖ ≤ ‖S‖ ‖T‖` from
-- `ChapterTensorOperatorBound`), and uses it to define the sum form of a *bounded* one-particle
-- operator inside `→L[ℂ]` (`dGammaSumCLM`, agreeing with the algebraic `dGammaSum` by
-- `dGammaSumCLM_coe`).  That gives continuity and boundedness on the whole `n`-particle space with
-- no finite-dimensionality hypothesis (`dGammaSum_bounded_univ`, `dGammaSum_continuous_univ`) and
-- the classical bound `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` (`dGammaSumCLM_opNorm_le`).
import BookProof.Qym.ChapterYangMillsSecondQuantizationTensorCLM

-- `ChapterYangMillsSecondQuantizationStone` replaces `NormedSpace.exp` by Stone's strongly
-- continuous unitary group.  `GammaProd_hasDerivAt_dom` weakens the differentiability hypothesis
-- of `GammaProd_hasDerivAt` from all vectors to a core; `GammaProd_stoneFlow_hasDerivAt` reads the
-- bridge off an `IsStoneFlow`; and `yangMills_stone_gammaBridge` instantiates at `A99` through
-- `ym_h_esa`, so `t ↦ Γ(e^{-itA99})⁽ⁿ⁾ x` has derivative `dΓ(-i A99)⁽ⁿ⁾ x` at `0` on the domain
-- sector.  The latter is the honest replacement of the bounded `hasDerivAt_gammaExp`.
import BookProof.Qym.ChapterYangMillsSecondQuantizationStone

-- `ChapterYangMillsSecondQuantizationSharpness` shows where the boundedness constant
-- `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` is *attained*: on the pure tensor `a ⊗ ⋯ ⊗ a` built from an eigenvector of
-- `‖A‖` the sum form is multiplication by `n ‖A‖` (`dGammaSum_purePow_const`,
-- `norm_dGammaSum_purePow_const`), so `‖dΓ(A)⁽ⁿ⁾‖ = n ‖A‖` exactly
-- (`dGammaSumCLM_opNorm_eq_of_eigen`).  Without an eigenvector the constant is only a supremum; the
-- module's header records that boundary.
import BookProof.Qym.ChapterYangMillsSecondQuantizationSharpness

-- `ChapterYangMillsSecondQuantizationFock` assembles the levels into one object on the `ℓ²` direct
-- sum of the tensor powers (the tensor Fock space): `gammaFockOp` is the product form on the
-- finite-particle subspace (`gammaFockOp_coe`), every level of an isometric one-particle map is an
-- isometry (`GammaProd_norm_eq`); `gammaFockCLM` is the assembly as a linear isometry of the
-- whole `ℓ²` space (`memℓp_fiberwise` is the tail estimate, `gammaFockCLM_norm_eq` the bound, and
-- `gammaFockCLM_tendsto_zero` its strong continuity, packaged as a one-parameter group of
-- isometries in `gammaFockCLM_flow`); and `gammaFockOp_stoneFlow_hasDerivAt` /
-- `yangMills_fock_gammaBridge` carry the bridge to the Fock space, coordinate by coordinate.  The
-- module header records the remaining boundary: the derivative is coordinatewise, not restated in
-- the Fock norm.
import BookProof.Qym.ChapterYangMillsSecondQuantizationFock

-- `ChapterYangMillsSecondQuantizationSymmetricFock` moves the assembly to the *symmetric* Fock
-- space: the product form commutes with the permutation action for an arbitrary one-particle
-- operator (`GammaProd_permOp`, one line on pure tensors), so it preserves every symmetric sector
-- (`GammaProd_mem_sector`) and descends to it (`GammaProdSector`); `gammaBosonicFockOp` is the
-- assembly on the finite-particle subspace of `bosonicFock`, and
-- `yangMills_bosonicFock_gammaBridge` carries the Stone-flow bridge there.  The `ℓ²` estimate is
-- carried over to the sectors (`gammaBosonicFockCLM`, an isometry), the assembled sum form is
-- bounded by the number operator (`dGammaBosonicFockOp_norm_le_number`), and the product form is
-- unitary for a unitary one-particle pair: `gammaBosonicFockCLM_inner_adjoint` is the adjoint
-- identity on *all* vectors and `gammaBosonicFockCLM_comp_unitary` the two-sided inverse.
import BookProof.Qym.ChapterYangMillsSecondQuantizationSymmetricFock

-- `ChapterYangMillsSecondQuantizationGraphNorm` turns the assembled number-operator bound into an
-- operator off the algebraic direct sum: `graphDom` is the graph-norm domain of the number
-- operator, `norm_dGamma_le_number` the `ℓ²` bound `‖dΓ(A) x‖ ≤ ‖A‖ ‖dΓ(1) x‖` on it,
-- `dGammaGraph` the sum form there (agreeing with `dGammaBosonicFockOp` on finite-particle
-- vectors, `dGammaGraph_graphOfFin`), and `dGammaGraphCompletion` its extension to the graph-norm
-- completion with the same bound `‖A‖` (`opNorm_dGammaGraphCompletion_le`).  The target of that
-- extension is the completion of the Fock space, since the algebraic tensor powers are only
-- pre-Hilbert; the module header records the boundary.
import BookProof.Qym.ChapterYangMillsSecondQuantizationGraphNorm

-- `ChapterYangMillsSecondQuantizationFockGraphNorm` is the same domain-and-completion layer on the
-- *tensor* Fock space: `graphDom` is the graph-norm domain of the tensor number operator
-- `numberFun` (`dGammaSum` of the identity), the sum form `dGammaGraph` is bounded there by `‖A‖`
-- (`norm_dGammaGraph_le`), and `dGammaGraphCompletion` extends it to the completion of the tensor
-- graph domain, agreeing with `dGammaFockOp` on finite-particle vectors.
import BookProof.Qym.ChapterYangMillsSecondQuantizationFockGraphNorm

-- Gauge symmetry (book.tex chapter "Gauge symmetry and dissipative dynamics in
-- probability spaces", line 2128, and the gauge sections of the Yang–Mills /
-- Gribov chapters, lines 6650–7400).  These five modules complete the formal
-- coverage of the manuscript's gauge material: the vanishing of the expectation
-- values of gauge-variant operators (no spontaneous breaking of a gauge
-- symmetry), the gauge algebra with the Gauss law and the gauge invariance and
-- positivity of the Weyl-gauge Hamiltonian, the identification of the remnant of
-- the Weyl gauge fixing with the time-independent subgroup (hence its
-- incompleteness), the gauge-mechanics charge operator with its BRST charge and
-- gauge-invariant algebra, and the two presentations of the ghost algebra.
import BookProof.ChapterGaugeVariantVanishing
import BookProof.ChapterGaugeAdjointAlgebra
import BookProof.ChapterGaugeWeylResidual
import BookProof.ChapterGaugeMechanicsCharge
import BookProof.ChapterGhostMajoranaRep
import BookProof.ChapterGaugeIncompleteFixing
import BookProof.ChapterGaugeComprehensiveFixing
import BookProof.ChapterGaugeParametrization
import BookProof.ChapterGaugeCasimirAverage
import BookProof.ChapterDampedOscillatorEnergy
import BookProof.ChapterGaugeShiftExample
import BookProof.ChapterGaugeUnconstrainedSpectrum
import BookProof.ChapterFockDegreesOfFreedom
import BookProof.GravityAlgebra.ChapterGravityPolymomentum
import BookProof.ChapterComputableScarcity
import BookProof.EnergyBand.ChapterEnergyBandDecomposition

-- `ChapterNsBrstDerivativeGauge`: the BRST charge of the Navier–Stokes gauge fixing of the
-- variables that represent the spatial derivatives of the velocity field (the generators
-- `genY`, `genY2` of `ChapterNavierStokesGaugeY`/`ChapterNavierStokesGaugeY2`), with the
-- ghosts on `Λ(ℂ³)`, the nilpotency of the charge and — the headline — its vanishing
-- commutator with the Navier–Stokes Hamiltonian, hence the descent of the dynamics to the
-- BRST cohomology of that gauge.
import BookProof.Ns.ChapterNsBrstDerivativeGauge

-- `ChapterMackeyQuasiInvariant`: Mackey's induced system of imprimitivity over a
-- *continuous* base.  For a `G`-space `X` with a quasi-invariant measure `μ` and a
-- measurable unitary cocycle `L`, the induced representation
-- `(V g f)(x) = √(d(g_*μ)/dμ (x)) · L g x (f (g⁻¹ x))` is a unitary representation of `G`
-- on `L²(X, μ; K)`, multiplication by indicators is a projection-valued measure, and the
-- two satisfy Mackey's covariance relation `V g P(E) V(g)⁻¹ = P(g · E)`.
import BookProof.InducedSystems.ChapterMackeyQuasiInvariant

-- `ChapterCrouzeixSelfAdjoint`: Crouzeix's inequality, proved with constant `1` for
-- self-adjoint (indeed normal) operators through the continuous functional calculus, and
-- the SIRK error bound of `ChapterH4` with its two Crouzeix hypotheses discharged in the
-- self-adjoint (positive shift-invert) regime.
import BookProof.Sirk.ChapterCrouzeixSelfAdjoint

-- `ChapterMackeyQuasiInvariantSigma`: countable additivity of the projection-valued measure
-- of the induced system over a continuous base — for a countable family of pairwise
-- disjoint measurable sets, the projections sum unconditionally to the projection onto the
-- union.
import BookProof.InducedSystems.ChapterMackeyQuasiInvariantSigma

-- `ChapterMackeyTranslation`: the concrete continuous-base instance — the translation group
-- of an additive group with a left-invariant measure, and in particular the localization
-- structure of a particle in three-dimensional space: the translation representation on
-- `L²(ℝ³)` together with the localization projections is a system of imprimitivity based
-- on `ℝ³`.
import BookProof.InducedSystems.ChapterMackeyTranslation

-- `ChapterPvmMeasure`: the scalar measure `E ↦ ‖P(E)ψ‖²` of a vector for a projection-valued
-- measure on a measurable space — a finite measure, vanishing exactly where the projection
-- does, and the notion of a cyclic vector for a projection-valued measure.
import BookProof.InducedSystems.ChapterPvmMeasure

-- `ChapterPvmCyclicUnitary`: the spectral theorem for a *cyclic* projection-valued measure —
-- the Hilbert space is unitarily `L²(X, μ)` with `μ = ‖P(·)ψ‖²`, by a unitary sending the
-- indicator of `E` to `P(E)ψ` and intertwining multiplication by indicators with `P`.
import BookProof.InducedSystems.ChapterPvmCyclicUnitary

-- `ChapterMackeyCocycle`: the converse construction at the level of `L²` — a unitary
-- representation of `G` on `L²(X, μ)` covariant for the multiplication projections forces the
-- measure to be quasi-invariant and is *induced*: `(V g f)(x) = u g x · √(dens μ g x) · f(g⁻¹x)`
-- for a measurable cocycle `u` of modulus one.
import BookProof.InducedSystems.ChapterMackeyCocycle

-- `ChapterMackeyConverse`: the converse of Mackey's imprimitivity theorem over a *continuous*
-- base (cyclic case) — every system of imprimitivity over a measurable `G`-space with a cyclic
-- vector is unitarily equivalent to the induced system of the (automatically quasi-invariant)
-- measure `‖P(·)ψ‖²` and a modulus-one measurable cocycle.  This removes the honest boundary
-- that the converse direction had been formalized only over a discrete base.
import BookProof.InducedSystems.ChapterMackeyConverse

-- `ChapterNumericalRangeCrouzeix`: Crouzeix-type inequalities from the numerical range for
-- general *non-normal* operators — the Berger power inequality `w(Aⁿ) ≤ w(A)ⁿ` by Pearcy's
-- argument, `‖A‖ ≤ 2w(A)`, and the headline `‖f(A)‖ ≤ (1 + 2r/(R−r))·M` for the analytic
-- functional calculus of a series obeying Cauchy's estimate on a strictly larger disc.
import BookProof.ChapterNumericalRangeCrouzeix

-- `ChapterSirkCrouzeixNumericalRange`: the SIRK error bound of `ChapterH4` for a general
-- non-normal operator with **no** Crouzeix hypothesis — the two operator-norm bounds are
-- proved from the numerical range by `ChapterNumericalRangeCrouzeix`, and the Crouzeix disc
-- is inherited by the Krylov compression.
import BookProof.Sirk.ChapterSirkCrouzeixNumericalRange

-- `ChapterPvmCyclicDecomposition`: the cyclic decomposition of a projection-valued measure —
-- by Zorn's lemma every projection-valued measure on a complete space has a family of unit
-- vectors with mutually orthogonal cyclic subspaces spanning a dense subspace, and the
-- restriction to the cyclic subspace of a member is a projection-valued measure for which that
-- member is cyclic.  This is the step that reduces the general case of the converse of Mackey's
-- imprimitivity theorem (`ChapterMackeyConverse`, stated in the cyclic case) to the cyclic one.
import BookProof.InducedSystems.ChapterPvmCyclicDecomposition

-- `ChapterPvmInducedSystem`: the assembly of the cyclic pieces into **one** system — the
-- isometries `L²(X, μ_ψ) → H` of the pieces exhibit `H` as their Hilbert sum, so there is a
-- single unitary from `H` onto the `ℓ²`-sum of the fibres `L²(X, μ_ψ)`, indexed by the
-- multiplicity set `S`, under which `P(E)` becomes multiplication by the indicator of `E` in
-- every fibre at once.  This removes the boundary recorded in `ChapterPvmCyclicDecomposition`.
import BookProof.InducedSystems.ChapterPvmInducedSystem

-- `ChapterHilbertSumIntertwine`: the abstract fibrewise principle — an operator carried by the
-- isometries of a Hilbert sum to a family of contractions of the fibres acts, under the
-- canonical unitary onto the `ℓ²`-sum, as that fibrewise family.
import BookProof.InducedSystems.ChapterHilbertSumIntertwine

-- `ChapterL2FibreSum`: for a countable index `ι`, the vector-valued space `L²(X, μ; ℓ²(ι))` of
-- Mackey's induced system *is* the `ℓ²`-sum of `ι` copies of `L²(X, μ)`, compatibly with
-- multiplication by indicators.
import BookProof.InducedSystems.ChapterL2FibreSum

-- `ChapterPvmFibreInducedSystem`: the two together — a projection-valued measure whose cyclic
-- decomposition is countable and *homogeneous* (all the fibre measures equal one measure `μ`) is
-- unitarily the induced multiplication system on `L²(X, μ; K)` with the multiplicity (fibre)
-- Hilbert space `K = ℓ²(S)`.
import BookProof.InducedSystems.ChapterPvmFibreInducedSystem

-- `ChapterPvmScalarMeasure`: the scalar spectral measure of a projection-valued measure — on a
-- separable space the weighted sum of the measures of a total orthogonal cyclic family is a
-- finite measure whose null sets are exactly the sets carrying the zero projection, and for a
-- system of imprimitivity it is quasi-invariant, with no cyclic vector assumed.
import BookProof.InducedSystems.ChapterPvmScalarMeasure

-- `ChapterSpectralPvmGeneral`: the spectral PVM of a general normal operator, assembled —
-- on each cyclic summand of `ChapterCyclicDecomposition`, `f ↦ f(T)ψ` has dense range in
-- its own cyclic subspace, so it completes to a unitary `L²(μ) ≃ Vψ` and the multiplication
-- measure transports to `cyclicPvm`; the direct sum over the pieces is `directSumPvm`, and
-- `cyclicHilbertEquiv` transports it to `spectralPvmGeneral`.  The scalar measure is the sum
-- of the piece measures (`pvmMeasure_spectralPvmGeneral`).
import BookProof.InducedSystems.ChapterSpectralPvmGeneral

-- `ChapterBorelFunctionalCalculus`: the bounded Borel (L∞) functional calculus of a general
-- normal operator, on top of `spectralPvmGeneral` — multiplication by a bounded measurable
-- symbol on each cyclic summand, transported to `H`, with the `L∞` operator-norm bound,
-- unitality, multiplicativity, and agreement with `cfcHom` on continuous symbols (so the
-- coordinate function gives back `T`).
import BookProof.InducedSystems.ChapterBorelFunctionalCalculus

-- `ChapterNumericalRangeSemigroup`: Crouzeix's inequality on a *half-plane*, with the optimal
-- constant 1, for the exponentials: if the numerical range of a bounded operator lies in
-- `{Re z ≤ ω}` then `‖e^{tA}‖ ≤ e^{ωt}` for `t ≥ 0` (a contraction semigroup when `ω = 0`),
-- proved from the differential inequality for `‖e^{tA}x‖²`, together with the matching
-- Hille–Yosida resolvent estimate `‖(z − A)⁻¹‖ ≤ 1/(Re z − ω)` for `Re z > ω`.
import BookProof.ChapterNumericalRangeSemigroup

-- `ChapterSchurFiniteDimensional`: Lemma 20 of the real-representations chapter — Schur's
-- lemma for an irreducible *finite-dimensional* complex system, with no normality hypothesis
-- (the eigenvalue argument), so that Props 17–19 apply unconditionally there; and the core of
-- Lemma 21 — a commuting anti-unitary squares to `+1` or `−1` (real / pseudoreal dichotomy).
import BookProof.Realification.ChapterSchurFiniteDimensional

-- `ChapterSolidHarmonicTools`: the analytic toolkit behind the solid harmonics — the Laplacian
-- of a power of a (complex or real) linear form, of a power of the squared norm, and of a
-- product of an angular factor with a "cylindrical" monomial `⟪e,x⟫^j (‖x‖²)^m`.
import BookProof.HarmonicAnalysis.ChapterSolidHarmonicTools

-- `ChapterLegendrePolynomial`: Legendre polynomials from Rodrigues' formula (Mathlib has none),
-- the Legendre ODE, the Gegenbauer equation satisfied by the `μ`-th derivative, and the
-- coefficient recursion `(j+2)(j+1)g_{j+2} = −(n−j)(n+j+2μ+1)g_j` with the degree, parity and
-- leading-coefficient facts it needs.
import BookProof.HarmonicAnalysis.ChapterLegendrePolynomial

-- `ChapterSolidHarmonic`: the solid harmonics `rˡ Y_{lμ}` for **all** `l` and `μ ≤ l`, built as
-- `Re((⟪u,x⟫+i⟪v,x⟫)^μ) · Σ_m P_l^{(μ)}[n−2m] ⟪e,x⟫^{n−2m} (‖x‖²)^m`; they are harmonic
-- (`solidHarmonic_harmonic`), homogeneous of degree `l` (`solidHarmonic_euler`), and in spherical
-- coordinates equal `rˡ P_l^μ(cos θ) cos(μφ)` (`solidHarmonic_spherical_frames_explicit`).
import BookProof.HarmonicAnalysis.ChapterSolidHarmonic

-- `ChapterNote68AllModes`: Note 68 of §A.5 in every angular-momentum mode `(l, μ)` — combining
-- the Bessel reduction with the solid harmonics above — and its concrete instance on `ℝ³`.
import BookProof.HarmonicAnalysis.ChapterNote68AllModes

-- `ChapterSphericalPlancherel`: **unitarity of the spherical transform** in the `s`-wave sector.
-- Plancherel for the Fourier sine transform, obtained from Mathlib's Fourier–Plancherel theorem
-- by odd extension, and hence `∫₀^∞ |(𝓢f)(p)|² p² dp = ∫₀^∞ |f(r)|² r² dr` for the transform
-- `(𝓢f)(p) = √(2/π) ∫₀^∞ f(r) j₀(pr) r² dr`, for every radial profile whose moment `r f(r)` is
-- an odd Schwartz function; with an explicit nonzero profile witnessing non-vacuity.
import BookProof.HarmonicAnalysis.ChapterSphericalPlancherel

-- `ChapterProve2meReuse` (2026-09-17 wave): proved theorems of the prove2me catalogue that the
-- momentum-space (Fourier-elimination) route of Navier–Stokes and quantum gravity consumes,
-- carried as **named hypotheses** because the Lean `v4.28.0` / `v4.33.1` split rules out an
-- `import`.  One `Prop` per theorem (convolution symmetry and compactness, the positive-definite
-- form lower bound, the `2 × 2` determinant of a sum, the compact-symmetric spectral edge and its
-- Ritz truncation, and the Gribov negative direction), the bundle `RouteHypotheses`, and the
-- route-facing projections `ns_*` / `lagrangian_*` / `qg_*`.  The frozen search, with the platform
-- ids and the verbatim statements, is `PROVE2ME_REUSABLE_THEOREMS.md`.
import BookProof.ChapterProve2meReuse

-- `ChapterNsFourierElimination` (2026-09-17 wave): the *Fourier elimination* of the variables
-- representing spatial derivatives of the Navier–Stokes field, as the plan of record for
-- defining the Hamiltonian (instead of the BRST gauge fixing of the jet coordinates).  The
-- substitution `u_{i,j} ⇒ i k_j u_i`, `w_i ⇒ −|k|² u_i`, `y_j ⇒ 0` is a ring map (`nsElimHom`);
-- the residual and the incompressibility are pushed through it (`nsElimSubst_resPoly`,
-- `nsElimSubst_divPoly`), the eliminated residual being quadratic and the eliminated
-- incompressibility linear; the reduced sector Hamiltonian on the six surviving coordinates per
-- parcel (`redHam`, a Weyl-ordered sum of squares) is symmetric and bounded below with an
-- unconditional Friedrichs extension; and the nested-Fock lift (`nsRedFullFockHam`,
-- `nsRedOuterComparison`) gives the Faris–Lavine statement for the eliminated generator
-- (`nsRedFullOuterN_esa`) and the extension of the Hamiltonian by its comparison operator
-- (`nsRedFullOuterN_isPositiveSelfAdjointExtension`).  **Plan of record 2026‑09‑17b:** the square
-- of a reduced form is its *modulus* square, so the advection enters squared
-- (`½ ((k·u)u_i)²`, via `fourierAdvect`, whose multiplication operator is symmetric) and the
-- Hamiltonian keeps the Navier–Stokes nonlinearity in full; `N` is free, and
-- `N = ι(Friedrichs(H_n^red))` gives the commutator `c = 0`.  `redFieldN` carries the honest
-- family `redFormPoly` — the real and imaginary parts of every surviving substituted form (three
-- real residual parts, three advection parts, the eliminated incompressibility) — so the
-- Hamiltonian is the full modulus-square one (`redFieldN_advect`).
-- The book chapter is `Book/FourierElimination.lean`; the design note is
-- `DESIGN_COMPARISON_N_20260915.md` §5.
import BookProof.Ns.ChapterNsFourierElimination

-- `ChapterNsLagrangianFourierElimination` (2026-09-17, landed): the same
-- Fourier elimination in *material* (Lagrangian) variables, where it turns out to be degenerate:
-- `σ(F_{ij}) = i ℓ_j ξ_i` makes the deformation gradient the rank-one matrix `F = ℓ ⊗ ξ`, so the
-- eliminated cofactor vanishes and with it the whole Piola pressure coupling of the material
-- momentum equation, while `det F = 0` collapses the volume constraint `det F = 1` to the
-- constant `−1` (a constraint with no field content).  The surviving sector is the velocity
-- gradient `V_{ij} → i ℓ_j v_i` plus the viscous coordinate `S_i → −|ℓ|² v_i`, giving
-- `σ(R_i) = a_i + |ℓ|² v_i` — see `CONSOLIDATED_PLAN.md` item 6.  The two `Fin`-index lemmas
-- `lagElimCoord_fIdx` / `lagElimCoord_vgIdx` that used to exceed the heartbeat budget are proved,
-- so §1–5 of the chapter elaborate; the module is `sorry`-free and `axiom`-free.
import BookProof.Ns.ChapterNsLagrangianFourierElimination

-- `ChapterQgFourierElimination` (2026-09-17c): item 7 of the quantum-gravity plan items — the
-- derivative modes of the vielbein sector are *eliminated*, not gauge-fixed.  `elimD` is the
-- substitution `D_{μν}^i(k) = i k_μ e_ν^i(k)` read as a definition-time elimination, so every
-- torsion form is a linear form on the physical modes alone and the extended mode space `EMode`
-- never enters: `elimTorsion_eq_torsionCoef` (the eliminated torsion is exactly the physical
-- Fourier torsion `k_μ e_ν^i − k_ν e_μ^i`), `elimTorsion_eq_gaugeReduce` (it restates the BRST
-- gauge reduction of `ChapterQgBrstDerivativeGauge`), the structural facts
-- (`elimTorsion_antisymm`, `_diag`, `_conj`), `elimGram_eq_contTorsionGram` (the Gram matrix of
-- all eliminated torsion forms is the continuum vielbein self-interaction, with no hypothesis on
-- the momenta) and hence `qgElim_esa` / `starobinsky_qgElim_esa`: the Hamiltonian so defined is
-- essentially self-adjoint on the outer Fock space, with no ghost sector and no restriction
-- argument.
import BookProof.Qg.ChapterQgFourierElimination

-- `ChapterQgFullEliminated` (2026-09-17d): the second half of item 8 of the quantum-gravity plan
-- items — the *full* vielbein–scalaron Hamiltonian of `ChapterQgVielbeinScalaronGaugeFL`, whose
-- modes carry the nine vielbein components together with the twenty-seven derivative components,
-- is rebuilt on the nine eliminated components alone.  `elimCoef` is the coefficient vector of
-- each of the 57 linear forms after the elimination `D_{μν}^i ↦ i k_μ e_ν^i`
-- (`eFormValue_eq_formValue_elimConfig`: the eliminated form is the full form on the eliminated
-- configuration; `elimCoef_dGauge`: the 27 derivative-gauge forms become identically zero),
-- `eGram` the rebuilt vielbein self-interaction (`eGram_eq_torsion_add_gauge3d`) and
-- `quadForm_eq_of_gauge_fixed` proves that the rebuilt quadratic form is the full one restricted
-- to the gauge surface.  `qgElimFullModes` is the mode data (κ = 513 + |g|, band size 9 instead
-- of 36) and `qgElimFull_esa_farisLavine` / `qgElimFull_esa_core_fl` /
-- `starobinsky_qgElimFull_esa` / `qgElimFull_stone_flow` are the Faris–Lavine essential
-- self-adjointness and the Stone flow of the rebuilt Hamiltonian, on the outer Fock space over
-- the nine components only.
import BookProof.Qg.ChapterQgFullEliminated

-- `ChapterNsSpatialMomentumMultiplier` (2026-09-17d): part of item 1 of the Navier–Stokes plan
-- items — the Plancherel identification and the diagonal spatial derivative.  `l2Fourier` names
-- the Fourier transform of `L²(V)` as a linear isometry equivalence (`l2Fourier_norm`,
-- `l2Fourier_inner`), `fourier_opL2_eq_mulSymbol` lifts the Schwartz-space multiplier identity of
-- `ChapterFourierMultiplierEsa` to the Hilbert space (a real-symbol operator is carried, on the
-- Schwartz core, to multiplication by its symbol), and `fourier_opL2_firstOrderOp` /
-- `fourier_opL2_momentumOp` specialize it to `∑_j c_j (−i ∂_{w_j})` and `−i ∂_m`, whose symbols
-- are `∑_j 2π c_j ⟪ξ, w_j⟫` and `2π ⟪ξ, m⟫`.  `foSymbolFn_add_fibre` (and its Euclidean instance)
-- is the statement that a spatial derivative is blind to the fibre momentum.  Honest boundary:
-- the *partial* spatial-only transform is not constructed; see the module docstring.
import BookProof.Ns.ChapterNsSpatialMomentumMultiplier

-- `ChapterNsPartialFourier` (2026-09-17e): the remaining part of item 1 of the Navier–Stokes plan
-- items — the *partial* (spatial-only) Fourier transform, on the fibred one-particle space
-- `L²(V; F)`.  `partialFourier` is the Plancherel identification in the spatial variable
-- (`partialFourier_norm`, `partialFourier_inner`) and `partialFourier_fibreOp` proves that it
-- leaves the fibre alone: it commutes with the pointwise action of every bounded operator of the
-- fibre.  `fourier_vecMomentumOp_apply` is the diagonal spatial derivative in the fibred space
-- (symbol `2π ⟪ξ, m⟫`, no fibre dependence) and `postcompCLM_vecMomentumOp` that the spatial
-- derivative commutes with the fibre operators.  §4 instantiates the fibre as `L²(W)`:
-- `nsPartialFourier`, `nsPartialFourier_fibreOp`, `nsPartialFourier_fibreFourier`.  Auxiliary and
-- of independent use: `postcompCLM`, the postcomposition of a Schwartz function with an operator
-- of the target, with its Fourier, `L²` and derivative compatibilities.
import BookProof.Ns.ChapterNsPartialFourier

-- `ChapterNsScalarVectorCurry` (2026-09-21): the residual of item 1 of the Navier–Stokes plan
-- items — the measure-theoretic identification of the *fibred* one-particle space with the
-- *scalar* one.  `curryLI : L²(V; L²(W)) ≃ₗᵢ[ℂ] L²(μ.prod ν)` is built from the two generator
-- families (`fibMk a c : x ↦ a x • c` and `prodMk a c : (x, y) ↦ a x * c y`), whose inner
-- products agree by Fubini (`inner_fibMk`, `inner_prodMk`) and whose spans are dense on both
-- sides (`denseRange_fibTensor`; `denseRange_prodTensor`, through the rectangle totality
-- theorem `ae_eq_zero_of_forall_setIntegral_rect_eq_zero`).  `curryLI_fibMk` and
-- `curryLI_indicator_prod` pin the unitary down on the generators: `1_s ⊗ 1_t ↦ 1_{s ×ˢ t}`.
import BookProof.Ns.ChapterNsScalarVectorCurry

-- `ChapterNsScalarFourier` (2026-09-21): what the identification unblocks — the spatial-only
-- Fourier transform on the *scalar* one-particle space `L²(V × W)`, obtained by conjugating the
-- fibred `nsPartialFourier` with `curryLI` (`nsScalarFourier`, `nsScalarFourier_norm`).  The
-- fibre-blindness is now a statement about the scalar operators `1 ⊗ T`: `scalarFibreOp_prodMk`
-- identifies the transported fibre operator on the product generators, and
-- `nsScalarFourier_scalarFibreOp` / `nsScalarFourier_fibreFourier` are the commutation.
import BookProof.Ns.ChapterNsScalarFourier

-- `ChapterNsFieldMomentumInverse` (2026-09-17e): item 2 of the Navier–Stokes plan items — the
-- inverse field momentum `π^{-1}`.  In the momentum representation of the fibre variable the field
-- momentum `−i ∂_m` is multiplication by `momSymbol m ξ = 2π ⟪ξ, m⟫` (`isMomInverse_momentumOp`),
-- whose zero set is a hyperplane and therefore null (`volume_momSymbol_zero`): the kernel is
-- trivial (`momentum_kernel_trivial`), so `π^{-1}` is single valued (`isMomInverse_unique`), its
-- domain `momDomain` is the states with square-integrable divided symbol
-- (`isMomInverse_of_memLp`), and it is dense (`momDomain_dense`).  The identity of the physical
-- sector `u^{(1)}_j = p_j π^{-1}` is `isMomInverse_smul`, with the symbol form
-- `eq_div_of_mul_eq_ae`.
import BookProof.Ns.ChapterNsFieldMomentumInverse

-- `ChapterNsAdvectionConvolution` (2026-09-17e): item 3 of the Navier–Stokes plan items — the
-- convolution algebra.  `fourier_mul_eq_convolution` is the product-to-convolution theorem
-- `𝓕(f · g)(Q) = ∫ 𝓕f(q) 𝓕g(Q − q) dq` (the dual of Mathlib's convolution theorem, obtained by
-- Fourier inversion), `fourier_lineDeriv_apply` the derivative symbol `2π i ⟪q, m⟫`, and
-- `fourier_advection_convolution` / `fourier_advection_sum` the momentum-space form of the
-- Navier–Stokes nonlinearity `u_j ∂_j u_i` as a convolution — the momentum-space replacement of
-- the derivative-gauge generator.
import BookProof.ChapterNsAdvectionConvolution

-- `ChapterNsCutoffUniformity` (2026-09-17e): the coefficient half of the uniformity obligation of
-- item 4 of the Navier–Stokes plan items (§5.4(1) of `DESIGN_COMPARISON_N_20260915.md`).  Under
-- the energy cutoff `|k_j| ≤ Λ` every coefficient of every reduced form is bounded by
-- `cutoffBound nu Λ = 1 + 3Λ + 3|ν|Λ²` (`norm_coeff_redFormPoly_le`), uniformly in the parcel
-- number, the parcel and the form; the forms have degree at most two
-- (`totalDegree_redFormPoly_le`) and involve only the coordinates of their own parcel
-- (`vars_redFormPoly_subset`).  `norm_coeff_redFormPoly_unbounded_of_no_cutoff` shows the cutoff
-- is load-bearing: without it the coefficients are unbounded.
import BookProof.Ns.ChapterNsCutoffUniformity

-- `ChapterNsOneBodyDGamma` (2026-09-18): the operator half of item 4 and item 5 of the
-- Navier–Stokes plan items.  `spHam` is the one-body generator of the Fourier-eliminated Eulerian
-- sector on a core representation of the Gauss–polynomial core of `L²(ℝ⁶)`;
-- `spHam_eq_visc_add_advect` splits it as `H_sp = H_visc + H_advect` with the advection squares
-- (the momentum convolution `(k·u) u_i`) separated out, and both halves are symmetric and positive
-- (`spVisc_quadForm_nonneg`, `spAdvect_quadForm_nonneg`) — the two Faris–Lavine inequalities, with
-- the comparison `N_E = spFried` giving `spHam_esa_farisLavine` (`H = N`, `c = 0`).  The lift
-- `dΓ(H_sp)` is built in the product Hermite basis (`nsOnePart`, `nsSpCol`) and is symmetric,
-- positive, particle-number conserving (`nsSpDGamma_number_conserving`) and essentially
-- self-adjoint on the domain of its Friedrichs realization (`nsSpDGamma_esa_farisLavine`).
-- `redHam_eq_sum_parcel` adds the parcel decomposition: the reduced `n`-parcel Hamiltonian is the
-- sum of `n` copies of the one-body generator, one per parcel (`weylOpDom_block_sum`), and
-- `spHam_stone_flow` / `nsSpDGamma_stone_flow` give the unitary time evolution by Stone's theorem.
import BookProof.Ns.ChapterNsOneBodyDGamma

-- `ChapterNsKoopman` (2026-09-18): the **mainstream** Navier–Stokes Hamiltonian, i.e. the
-- Koopman–von Neumann (Liouville) generator `H_NS = ½ Σ_m (π_m F_m + F_m π_m)` of the exact
-- Leray–Galerkin system `u̇ = −νAu + B(u,u)` with the two structural identities of
-- incompressibility (Leray energy `Σ_i u_i B_i = 0`, Liouville `Σ_i ∂_i B_i = 0`) as hypotheses.
-- `nsKoopmanOp_symmetricOn` shows it is symmetric, while `nsKoopmanOp_not_bounded_below`
-- (`quadP_starP` + an exact Hermite matrix element) shows its quadratic form takes arbitrarily
-- negative values: the mainstream NS Hamiltonian is **not** bounded below, so it cannot serve as
-- the positive comparison operator `N` of Faris–Lavine (the `H = N`, `c = 0` shortcut of
-- `ChapterNsOneBodyDGamma` applies only to the auxiliary positive sum-of-squares surrogate).
-- The replacement comparison operator is multiplication by the Leray energy `E = 1 + ‖u‖²`
-- (`nsEnergyOp`), with the exact commutator identity `i[H_NS, N_E] = F·∇E = −2ν Σ λ_i u_i²`
-- (`kvn_comm_energy`, advection cancelling by Leray) and the Faris–Lavine commutator bound
-- `commForm_kvn_energy_bound`; `nsKoopman_esa_of_energy_comparison` then gives essential
-- self-adjointness, carrying the surjectivity of `N_E + 1` as an explicit hypothesis.
-- `nsTriad` is a non-vacuity witness: the resonant Navier–Stokes Fourier triad.
import BookProof.Ns.ChapterNsKoopman

-- `ChapterGraphCoreTransfer` (2026-09-20): the **core transfer principle** for essential
-- self-adjointness.  `IsGraphCore D₁ T` says that `D₁` is dense in the domain of `T` for the
-- graph norm `‖x‖ + ‖T x‖`; `deficiencyTrivialAt_of_graphCore` transfers each deficiency space
-- and `essentiallySelfAdjointOn_of_graphCore` the whole property from the domain to any core.
-- This is the instrument that lets the hypothesis "`A` is self-adjoint on `D`" be weakened to
-- "`A` is essentially self-adjoint on `D`": one works with the closure's domain and comes back
-- to `D` by graph-norm density, with no invariant domain and no resolvent on `D`.
-- `pushOp` / `isGraphCore_pushOp` transport the notion along a linear isometry, e.g. into a
-- completion.
import BookProof.ChapterGraphCoreTransfer

-- `ChapterTensorGraphCore` (2026-09-20): the **multilinear core estimate**.  `IPSpace.pow` is
-- the `n`-fold algebraic tensor power of an inner product space, `derPow` the sector derivation
-- `dΓ(A)⁽ⁿ⁾ = Σⱼ 1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1` (Leibniz recursion), `corePow` the tensor power `D^{⊗n}` of
-- a one-particle core.  `graphPow_tmul_mem_closure` is the telescoping estimate on elementary
-- tensors and `exists_core_approx` / `isGraphCore_sectorCore` its conclusion: if `D` is a core
-- for `A`, then `D^{⊗n}` is a core for `dΓ(A)⁽ⁿ⁾`.  `derPow_symm` proves the sector derivation
-- symmetric whenever `A` is.
import BookProof.Toolbox.ChapterTensorGraphCore
import BookProof.Toolbox.ChapterTensorLowerBound

-- `ChapterSecondQuantizationCoreEsa` (2026-09-20): the assembly.  The Fock space is the
-- ℓ²-direct sum of the completed sectors, `dGammaCoreOp` is `dΓ(A)` on the finite-particle
-- domain built from the core `D` alone, and `dGamma_essentiallySelfAdjointOn_fockCore` proves
-- it essentially self-adjoint, given sectorwise essential self-adjointness on the tensor powers
-- of the domain of the closure (the self-adjoint-one-particle-operator input, not proved here).
-- The gluing is `ChapterDirectSumEsa`, the descent to the core is `ChapterGraphCoreTransfer`
-- plus `ChapterTensorGraphCore`.
import BookProof.ChapterSecondQuantizationCoreEsa

-- `ChapterScalarDGammaEsa` (2026-09-20): an unconditional instance of the assembly.  For the
-- scalar one-particle operator `A = c • id` (`c : ℝ`) the sector derivation is the bounded
-- scalar `n · c` on a dense domain, so the sector hypothesis of the main theorem is proved
-- outright (`essentiallySelfAdjointOn_fockSectorDom_scalar`); the conclusion
-- `dGamma_scalar_essentiallySelfAdjointOn_fockCore` is then unconditional: `dΓ(c • id)` is
-- essentially self-adjoint on the finite-particle domain over *any* dense core `D`.
import BookProof.ChapterScalarDGammaEsa

-- `ChapterTensorOperatorBound` (2026-09-20): the missing operator bound for
-- `TensorProduct.map` on inner product spaces.  `exists_orthonormal_repr` writes any tensor as
-- `∑ xᵢ ⊗ eᵢ` with orthonormal right legs, `norm_sum_tmul_orthonormal` is Pythagoras for such
-- sums, and `norm_map_left_le` / `norm_map_right_le` / `norm_map_le` give
-- `‖(S ⊗ T) u‖ ≤ ‖S‖ ‖T‖ ‖u‖` for arbitrary bounded — in particular indefinite — factors.
import BookProof.Toolbox.ChapterTensorOperatorBound

-- `ChapterBoundedDGammaEsa` (2026-09-20): the sector hypothesis of the main theorem, proved for
-- *every* bounded symmetric one-particle operator, with no positivity.  `norm_derPow_le` runs
-- the tensor operator bound through the Leibniz recursion to get `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖`, and
-- `dGamma_bounded_essentiallySelfAdjointOn_fockCore` concludes: for any bounded symmetric `B`
-- and any dense subspace `D`, `dΓ(B)` is essentially self-adjoint on `𝓕_fin(D)`.  The instance
-- `dGamma_neg_id_essentiallySelfAdjointOn_fockCore` (minus the number operator) is unbounded
-- below, which is the point of dropping positivity.
import BookProof.ChapterBoundedDGammaEsa

-- `ChapterEsaPairDGamma` (2026-09-20): the packaged form.  `ESAPair` bundles a symmetric
-- one-particle operator on the domain of its closure with a graph-norm core `D` and the
-- sectorwise input; `ESAPair.dGamma_essentiallySelfAdjoint` is the main theorem over the
-- package, `ESAPair.norm_sub_smul_sq` records the only quantitative input (Pythagoras at `± i`,
-- valid with no spectral lower bound) and `ESAPair.ofBounded` produces packages — with the
-- sectorwise input proved — for all bounded symmetric one-particle operators.
import BookProof.ChapterEsaPairDGamma

-- `ChapterDiagonalDGammaEsa` (2026-09-20): the sectorwise input, discharged for **unbounded**
-- hermitian one-particle operators.  `essentiallySelfAdjointOn_of_dense_eigenvectors` is the
-- eigenvector criterion (a total family of eigenvectors with real eigenvalues kills both
-- deficiency spaces), `derPow_eigTensor` and `dense_eigSpan` lift it to the tensor sectors, and
-- `essentiallySelfAdjointOn_fockSectorDom_diagonal` is the sector hypothesis with no bound on
-- the one-particle operator; `dGamma_diagonal_essentiallySelfAdjointOn_fockCore` is the main
-- theorem over any graph-norm core.  `diagOp` builds such operators (multiplication by an
-- arbitrary real family along an orthonormal family) and `not_bounded_diagOp` shows they are
-- genuinely unbounded.
import BookProof.ChapterDiagonalDGammaEsa

-- `ChapterFlowDGammaEsa` (2026-09-20): the sectorwise input, discharged for **every
-- self-adjoint** one-particle operator, unbounded and with arbitrary spectrum.
-- `deficiencyTrivialAt_of_orbits` is Nelson's invariant-domain criterion in orbit form,
-- `OneParticleFlow` bundles the unitary group with invariant domain supplied by Stone's
-- theorem (`ofSelfAdjoint`), `hasDerivAt_tpow` is the Leibniz rule for the tensor flow, and
-- `dGamma_selfAdjoint_essentiallySelfAdjointOn_fockCore` is the main theorem: for any
-- self-adjoint `A` and any graph-norm core `D`, `dΓ(A)` is essentially self-adjoint on
-- `𝓕_fin(D)`.  `dGamma_position_essentiallySelfAdjointOn_fockCore` is the unbounded instance
-- (multiplication by `k` on `ℓ²(ℤ)`).
import BookProof.ChapterFlowDGammaEsa
-- H4's bounded Euclidean semigroup transfer: operator-norm convergence of bounded generators
-- implies convergence of the heat semigroups exp(-tau A_n) at fixed Euclidean time.
import BookProof.Sirk.ChapterHeatSemigroupBoundedTransfer
-- H4's bounded resolvent-to-semigroup bridge: norm convergence of resolvents at one point
-- implies norm convergence of generators and hence of the heat semigroups.
import BookProof.Sirk.ChapterResolventToHeatSemigroup
-- H7/C8: the exponential flow-gap estimate is invariant under the cyclic unitary OS bridge.
import BookProof.OSReconstruction.ChapterBridgeGapInvariance
-- H7/C7: the OS generator is transported to the physical generator by the bridge.
import BookProof.OSReconstruction.ChapterGeneratorTransport
-- H7/C9 negative control: equivalence of Hamiltonian and Euclidean data does not supply the
-- density floor, so it cannot by itself certify a mass gap.
import BookProof.OSReconstruction.ChapterEquivalenceNoGap
-- H6 Route B (strict limit order): the finite-volume source response has non-commuting
-- limits -- removing the source after the volume limit leaves a nonzero VEV.
import BookProof.ChapterExternalSourceLimitOrder
-- H6 Route B at the measure level: the Gaussian expectation inherits the benchmark's
-- non-commuting volume/source limit order.
import BookProof.OSReconstruction.ChapterGaussianSourceExpectation
-- H5's symmetric-boundary ⟨phi⟩ = 0 at the Gaussian density level.
import BookProof.OSReconstruction.ChapterSymmetrizedGaussianMean
-- H6 Route A (finite-volume shift): at a Higgs vacuum the radial curvature is strictly
-- positive and the Goldstone direction has no quadratic term.
import BookProof.Qym.ChapterShiftedVacuumEquivalence
-- H6 Route A (Gaussian reference): the displaced Gaussian is the translated centered one,
-- its mean is the vacuum v, and the fluctuation h = phi - v has mean zero and variance sigma.
import BookProof.OSReconstruction.ChapterDisplacedMehlerMean
-- H5's overlap collapse: the coherent overlap of the zero state with a constant shift v
-- across N modes is exp(-N v^2/2), tending to zero for v != 0 (Kakutani orthogonality).
import BookProof.OSReconstruction.ChapterOverlapCollapse
-- H3's continuous-time weight: at epsilon = T/N the Strang factor is exactly exp(-T c),
-- independent of the slice count.
import BookProof.OSReconstruction.ChapterContinuousTimeWeight
-- H3's weighted path measure: the Strang potential floor bound and its measure-integrated form.
import BookProof.OSReconstruction.ChapterWeightedPathMeasure
-- H3's general finite-slice path measure: the Tonelli induction proving total mass one for
-- every admitted finite schedule of Mehler kernels.
import BookProof.OSReconstruction.ChapterPathMeasureInduction
-- H3's projective consistency: marginalizing the final Mehler slice recovers the smaller
-- finite path measure, the consistency input for the Ionescu–Tulcea limit.
import BookProof.OSReconstruction.ChapterPathMeasureMarginal
-- H3's infinite discrete-time path measure: Ionescu–Tulcea iteration of the Mehler kernel.
import BookProof.OSReconstruction.ChapterMehlerTrajMeasure
-- H3's general finite-slice path measure (research): Fin-based base measure, its splitting
-- at the last coordinate, and the kernel-product density factorization.
import BookProof.OSReconstruction.ChapterFinitePathMeasure
-- H3's finite-slice path measure: the three-slice nested product measure and its probability
-- by two Tonelli steps, extending the two-slice construction.
import BookProof.OSReconstruction.ChapterThreeSlicePathMeasure
-- H3's finite-slice path measure: the two-slice kernel density measure and its probability
-- normalization via Tonelli, the first measure-valued step of the N-slice construction.
import BookProof.OSReconstruction.ChapterTwoSlicePathMeasure
-- H3's finite-slice potential weight: the Strang-symmetric endpoint/interior form and its
-- factorization, consumed by the N-slice path measure.
import BookProof.OSReconstruction.ChapterStrangPotentialWeight
-- H3's N-slice algebra: the Gaussian convolution law for the closed Mehler kernel,
-- mehlerKernel rho . mehlerKernel sigma = mehlerKernel (rho*sigma), the composition
-- identity behind the finite-slice Markov measure and the continuous-time limit.
import BookProof.ReflectionPositivity.ChapterMehlerKernelSemigroup
-- H3 of `cftproof.md` (one slice): the Mehler kernel measure across the reflection slice,
-- its OS form as a square of a conditional expectation, and the fkMeasure specialization.
import BookProof.ReflectionPositivity.ChapterMehlerSliceReflectionPositivity
-- H2 of `cftproof.md` (midpoint ordering): the symmetric Strang step equals the Weyl
-- exponential in the Heisenberg/BCH model, while the endpoint Lie step carries the half-
-- commutator defect — the negative control for time-slicing with cross terms.
import BookProof.ChapterSymmetricTimeStepOrdering
-- H1 of `cftproof.md`: the closed-form Mehler transition density, its normalization, its
-- identification with a normalized free transfer kernel, and the bridge from mehlerOp.
import BookProof.ReflectionPositivity.ChapterMehlerTransitionDensity
-- H0 of `cftproof.md`: the outer N-particle sector flow is the N-fold tensor power of the
-- one-particle Stone flow; its group law and the N=0 vacuum fixed point are proved here.
import BookProof.OSReconstruction.ChapterOuterSemigroupFactorization

-- `ChapterEsaOneParticleDGamma` (2026-09-20): the one-particle operator is only
-- **essentially self-adjoint** on its domain `D` — symmetric with trivial deficiency, not
-- self-adjoint.  `closureSelfAdjoint` packages the graph closure of such an operator as a
-- self-adjoint operator and `isGraphCore_clDom` shows `D` is a core of it, `esa_graph_le`
-- and the tensor lemmas transfer the sectorwise statement back to `D` itself, and
-- `dGamma_essentiallySelfAdjointOn_of_esa` is the main theorem: `dΓ(A)` is essentially
-- self-adjoint on `𝓕_fin(D)`.  `positionCore` — multiplication by `k` on `ℓ²(ℤ)` restricted
-- to the finitely supported vectors — is an instance which is essentially self-adjoint but
-- not self-adjoint (`positionCore_not_isSelfAdjointOn`).
import BookProof.ChapterEsaOneParticleDGamma

-- `ChapterReducingSubspaceEsa` (2026-09-21c): the **reduction principle** — essential
-- self-adjointness descends to an invariant sector.  `IsReducingProjection` is an idempotent
-- symmetric projection; if it maps the domain of `T` into itself and commutes with `T` there,
-- `redOp` is the part of `T` inside the range and `deficiencyTrivialAt_red` /
-- `essentiallySelfAdjointOn_red` carry each deficiency space, hence essential self-adjointness,
-- from `T` to that part.  `symProj` / `asymProj` are the projections `(1 ± U)/2` of a
-- self-inverse isometry `U`, giving the two sectors `U x = ± x` (`mem_sector_symProj_iff`).
import BookProof.ChapterReducingSubspaceEsa

-- `ChapterTwoParticleSectorEsa` (2026-09-21c): **symmetrization of the two-particle sector**.
-- `swapTwo` is the swap `x ⊗ y ↦ y ⊗ x` of the nested tensor square used by
-- `ChapterTensorGraphCore`; it is a self-inverse isometry which preserves the domain
-- (`swapH_mem_sectorDom`) and the core (`swapH_mem_sectorCore`) and commutes with the
-- derivation (`derPow_swapDom`) — the Leibniz rule is symmetric in the two factors.  Reducing
-- by `(1 ± swap)/2` then gives `essentiallySelfAdjointOn_bosonic` /
-- `essentiallySelfAdjointOn_fermionic` on the domain and
-- `essentiallySelfAdjointOn_bosonic_core` / `…_fermionic_core` on the symmetrized and
-- antisymmetrized one-particle core, with `exists_ne_zero_bosonic` /
-- `exists_ne_zero_fermionic` as non-vacuity witnesses.
import BookProof.ChapterTwoParticleSectorEsa

-- `ChapterGroupAverageEsa` (2026-09-21c): **averaging over a finite group of symmetries**.
-- `UnitaryRep` is an action of a finite group by inner-product-preserving linear maps;
-- `avgProj` is the average `|G|⁻¹ Σ_g ρ(g)`, `mem_range_avgProj_iff` identifies its range with
-- the joint fixed space, `isReducingProjection_avgProj` shows it is a reducing projection in the
-- sense of `ChapterReducingSubspaceEsa`, and `essentiallySelfAdjointOn_invariantSector` is the
-- conclusion: an operator commuting with the action is essentially self-adjoint on the invariant
-- sector as soon as it is on its domain.  `repOfInvolution` / `avgProj_repOfInvolution` check the
-- two-element case against the symmetrizing projection `(1 + U)/2`.
import BookProof.ChapterGroupAverageEsa

-- `ChapterTensorPermutation` (2026-09-21d): **the symmetric group acting on a tensor power**.
-- The action of `Equiv.Perm (Fin n)` on the nested tensor power `E^{⊗n}` of
-- `ChapterTensorGraphCore`, built by recursion out of two elementary isometries only — the
-- exchange `swapFirst` of the first two factors and the lift `liftTail` of an operator to the
-- last `n` factors — so every permutation operator is a linear isometry equivalence by
-- construction.  `purePow` is the pure tensor of a family, `span_purePow_eq_top` /
-- `linearMap_ext_purePow` say that pure tensors determine a linear map, `permOp_purePow` is the
-- formula `U_σ (x₀ ⊗ ⋯) = x_{σ 0} ⊗ ⋯`, and `permOp_one` / `permOp_mul` are the group law.
-- `permRep` and `signRep` package the action and its sign twist as unitary representations in
-- the sense of `ChapterGroupAverageEsa`.
import BookProof.Toolbox.ChapterTensorPermutation

-- `ChapterTensorPowerOnb` (2026-11-30g): **orthonormal bases of the nested tensor powers**.
-- If `b` is an orthonormal basis of the one-particle space indexed by `ι`, then the pure
-- tensors `purePow (fun i => b (f i))`, indexed by the label families `f : Fin n → ι`, are
-- an orthonormal basis of `E^{⊗n}`, built directly from `inner_purePow` and multilinearity
-- (`orthonormal_powVec`, `span_powVec`) rather than by transporting bases along the
-- recursion of `IPSpace.pow`.  `powOnb` is the resulting basis, `powOnb_apply` identifies
-- its vectors with the pure tensors, and `repr_powOnb` reads off the coordinates.  This is
-- the missing input for every occupation-number statement about the sectors.
import BookProof.Toolbox.ChapterTensorPowerOnb

-- `ChapterPermutationSectorEsa` (2026-09-21d): **the bosonic and the fermionic `n`-particle
-- sector**, for every particle number.  `Good` bundles the three compatibilities of a pair of
-- operators — with the inclusion of the domain, with the sector derivation and with the core —
-- and `good_permOp` proves them for every permutation operator by structural induction along
-- the recursion of `ChapterTensorPermutation`.  Averaging over the symmetric group
-- (`bosonicProj`) and over its sign twist (`fermionicProj`) then gives
-- `essentiallySelfAdjointOn_bosonic` / `essentiallySelfAdjointOn_fermionic` on the domain
-- `D₂^{⊗n}` and `essentiallySelfAdjointOn_bosonic_core` / `…_fermionic_core` on the
-- symmetrized and antisymmetrized one-particle core `D^{⊗n}`, with `mem_bosonicSector_iff` /
-- `mem_fermionicSector_iff` identifying the two sectors, `exists_ne_zero_bosonic` /
-- `exists_ne_zero_fermionic` (the Slater determinant) as non-vacuity witnesses and
-- `permOp_two_eq_swapH` as the consistency check against `ChapterTwoParticleSectorEsa`.
import BookProof.ChapterPermutationSectorEsa

-- `ChapterFockStatisticsEsa` (2026-09-21e): **the sectorwise hypothesis discharged, and the
-- direct sum over the particle number**.  `essentiallySelfAdjointOn_of_pushOp` descends
-- essential self-adjointness along an isometry, so the completed-sector theorem
-- `EsaOneParticle.essentiallySelfAdjointOn_fockSectorDom_esa` gives
-- `essentiallySelfAdjointOn_sectorDom_of_esa`: `dΓ(A)⁽ⁿ⁾` *is* essentially self-adjoint on
-- `D^{⊗n}` whenever the one-particle operator is symmetric and essentially self-adjoint on a
-- dense domain of a Hilbert space.  The four statements of `ChapterPermutationSectorEsa`
-- therefore become unconditional (`essentiallySelfAdjointOn_bosonic_of_esa` and its three
-- companions), and `bosonicFock` / `fermionicFock` sum them over `n`: `bosonicFock_esa` and
-- `fermionicFock_esa` are essential self-adjointness of `dΓ(A)` on the `ℓ²` direct sum of the
-- symmetric, respectively antisymmetric, parts of the tensor powers, with
-- `bosonicFockCore_esa` / `fermionicFockCore_esa` over a one-particle core.
import BookProof.Toolbox.ChapterFockStatisticsEsa

-- `ChapterFockStatisticsCompletion` (2026-09-21e): **the two Fock spaces as Hilbert spaces**.
-- `UnitaryRep.completionRep` extends a unitary representation of a finite group to the
-- completion and `isClosed_sector_completionRep` makes its invariant sector closed, hence
-- complete.  Applied to `permRep` and `signRep` this puts the symmetrizer `cbosonicProj` and
-- the antisymmetrizer `cfermionicProj` on the *complete* `n`-particle sector,
-- `essentiallySelfAdjointOn_cbosonic` / `…_cfermionic` reduce `dΓ(A)⁽ⁿ⁾` to them, and
-- `hbosonicFock_esa` / `hfermionicFock_esa` are the headline: `dΓ(A)` is essentially
-- self-adjoint on the bosonic and on the fermionic Fock space — the Hilbert direct sum over
-- all particle numbers — for any symmetric, essentially self-adjoint one-particle operator.
-- `exists_ne_zero_hbosonicFockDom` / `exists_ne_zero_hfermionicFockDom` are the non-vacuity
-- witnesses.
import BookProof.Toolbox.ChapterFockStatisticsCompletion

-- `ChapterStatisticalModelTheory` (2026-09-22): **the Upward Löwenheim–Skolem boundary** of
-- `book.tex`'s *Statistical Model Theory* chapter.  `upward_lowenheim_skolem` is the theorem
-- itself — a first-order theory with an infinite model has a model of every cardinality that
-- is infinite and at least the size of the language — and `exists_uncountable_model`,
-- `monster_model_continuum`, `exists_uncountable_model_of_countable_language`,
-- `countability_not_first_order_axiomatizable` and `exists_nonisomorphic_models` are the
-- book's readings of it: the "monster" uncountable model always exists, no set of
-- first-order axioms filters the uncountable models out, `exists_nonstandard_model` gives a
-- model not in bijection with a given countable one (the book's remark that Presburger
-- arithmetic has non-standard models), and the theory never pins its model down up to
-- isomorphism.  `exists_countable_model` /
-- `exists_model_not_bijective_of_uncountable` and `secondOrder_categoricity_real` formalize
-- the chapter's contrast between the two logics: first-order axioms over a countable
-- language always admit a countable model beside any uncountable one, while the
-- second-order completeness axiom is categorical for `ℝ`.  The Bayesian-prior /
-- Riemann-hypothesis material of the same chapter is deliberately out of scope.
import BookProof.ChapterStatisticalModelTheory

-- `ChapterStatementOperator` (2026-09-22): **statements as operators on the Hilbert space of
-- models** (same chapter of `book.tex`).  A `ModelStatement` is an orthogonal projection and
-- its `truthValue` is the expectation `Re ⟪ψ, Pψ⟫`, a number in `[0, ‖ψ‖²]`
-- (`truthValue_nonneg`, `truthValue_le_norm_sq`, `truthValue_mem_unitInterval`) — "statements
-- become more than true/false/undecidable".  `not` and the commuting `and` give the
-- propositional calculus (`truthValue_not`, `truthValue_and_le_left`/`_right`),
-- `truthValue_eq_zero_iff` / `truthValue_eq_norm_sq_iff` identify the models of extreme truth
-- value, and `undecidable_iff` characterizes an undecidable statement as a projection with a
-- proper nonzero range.  `UncertainStatement` is the book's weakening — operators that are
-- not projections — with `halfUncertain_not_idempotent` as a witness, and
-- `approximate_proof_error` is the "approximated proof" bound.
import BookProof.ChapterStatementOperator

-- `ChapterSelfAdjointCoreEsa` (2026-09-22): **a self-adjoint operator is essentially
-- self-adjoint on every graph core**.  `deficiencyTrivialAt_dom_of_isSelfAdjointExtension` and
-- `essentiallySelfAdjointOn_dom_of_isSelfAdjointExtension` show that a self-adjoint extension
-- has trivial deficiency at every non-real point on its own domain (the deficiency equation
-- puts `w` in the domain with `A w = z • w`, and symmetry then forces `(z - conj z)⟪w, w⟫ = 0`),
-- and `essentiallySelfAdjointOn_of_graphCore_selfAdjoint` combines this with the core-transfer
-- principle of `ChapterGraphCoreTransfer`.
import BookProof.ChapterSelfAdjointCoreEsa

-- `ChapterComparisonCoreEsa` (2026-09-22): **obligation (i) of §D6b, discharged in general**.
-- In the vocabulary of the route chapters — `Comparison` and the graph core `IsGraphCore` —
-- `comparison_essentiallySelfAdjointOn_dom` is essential self-adjointness of the comparison
-- operator on its own domain and `esa_of_isGraphCore` is obligation (i): whatever the
-- comparison operator restricts to on a graph core is essentially self-adjoint there.  With
-- `ScalaronFiberFL.isGraphCore_of_esa` this gives the equivalence `isGraphCore_iff_esa`, so for
-- every comparison operator of the development that already has an exhibited graph core
-- (`harmFried_isGraphCore`, `secN_isGraphCore`) obligation (i) needs no further work.
import BookProof.Toolbox.ChapterComparisonCoreEsa

-- `ChapterTensorSumEsa` (2026-09-22): **the tensor sum of two different operators**.
-- `dΓ(A)` puts the *same* operator on every factor; this chapter treats `A ⊗ 1 + 1 ⊗ B` with
-- two different Hilbert spaces and two different operators, on the algebraic tensor product
-- `D_A ⊗ D_B` inside the completed tensor product `H ⊗̂ K`.  The product flow `U t ⊗ V t`
-- satisfies the Leibniz rule (`hasDerivAt_pflow`), so Nelson's invariant-domain criterion
-- gives `essentiallySelfAdjointOn_cpairDom_flow` and, with Stone's theorem,
-- `essentiallySelfAdjointOn_cpairDom_selfAdjoint`; the two-factor core estimate
-- (`isGraphCore_pairCore`) descends this to a product of cores, and
-- `essentiallySelfAdjointOn_cpairDom_esa` weakens both hypotheses to essential
-- self-adjointness.  `tensorSum_stone_flow` is the resulting unitary group.  This is the
-- separated-variables gluing step: for `V(u,v) = V₁(u) + V₂(v)` the Hamiltonian of a product
-- of two continua is exactly such a tensor sum.
import BookProof.Toolbox.ChapterTensorSumEsa

-- `ChapterTensorSumChain` (2026-09-22): **finitely many factors**.  The two-factor theorem
-- produces exactly the data it consumes (a Hilbert space, a dense domain, a symmetric and
-- essentially self-adjoint operator), so it iterates: `EsaOp` bundles that data, `pair` is the
-- two-factor step and `chain` folds it along a list, giving `chain_esa` — the total tensor sum
-- `A₁ ⊗ 1 ⊗ ⋯ + ⋯ + 1 ⊗ ⋯ ⊗ Aₙ` of an arbitrary finite family of different operators on
-- different Hilbert spaces is essentially self-adjoint — and `chain_stone_flow`, its unitary
-- group.  `positionChain_esa` is the concrete instance with `n` copies of the unbounded
-- position operator of `ℓ²(ℤ)`.
import BookProof.Toolbox.ChapterTensorSumChain

-- `ChapterSmOneParticle` / `ChapterSmHamiltonian` / `ChapterSmComparison` /
-- `ChapterSmOuterFock` (2026-09-22d wave, the Standard-Model work order §D6b-SM of
-- `CONSOLIDATED_PLAN.md`).  `ChapterSmOneParticle` pins the bosonic collective coordinate
-- count `D_B = 163` as a theorem (`card_smCoord`) and proves the CKM / PMNS matrix algebra
-- the Yukawa sector rests on: row unitarity, the entry bound `|V_ij| ≤ 1`, the Cabibbo
-- identity `V Vᵀ = I` for real mixings, the biunitary mass identity `M†M = U_R D†D U_R†`
-- and the mixing-bounded Yukawa domination.  `ChapterSmHamiltonian` defines the bosonic
-- one-particle operator of record in temporal gauge — the three magnetic energies at
-- arbitrary real structure constants (the non-abelian, quartic case included), the
-- covariant Higgs kinetic energy and the Higgs wall in its square (Mexican-hat) form — on
-- the Gauss–polynomial core of `L²(ℝ¹⁶³)`, and proves it symmetric, bounded below and
-- possessed of a positive self-adjoint (Friedrichs) extension.  `ChapterSmComparison`
-- defines the Faris–Lavine comparison operator `N = N₀ + c₀` of §D6b-SM.2 with its quartic /
-- quadratic confinement mix, proves `N ≥ 1`, and proves the essential self-adjointness of
-- the uncoupled confining chain of the `40` momentum-carrying coordinates.
-- `ChapterSmOuterFock` is the enclosure: the Hamiltonian of record is `dΓ(h)` on the nested
-- Fock space `⊕ₙ L²(ℝ^{163n})`, where it is symmetric, bounded below, has a positive
-- self-adjoint extension with its Stone flow, and conserves the particle number.
import BookProof.Sm.ChapterSmOneParticle
import BookProof.Sm.ChapterSmHamiltonian
import BookProof.Sm.ChapterSmPhysicalData
-- `ChapterSmMatterRepresentation` / `ChapterSmFullYukawaData` (2026-11-09e,
-- `SM_ESA_COMPLETION_PLAN` §4 P1): the explicit chiral matter content (16 Weyl fields per
-- generation, 96 complex CAR
-- coordinates, 192 real Majorana components — matching `smE1`), its finite-CAR identification with
-- the charge-conjugation structure `ε = iσ₂` (`C² = -1`), and the four-real-component Higgs
-- dictionary: the generators `1, σ₁, σ₂, σ₃` realify the Hermitian `2 × 2` matrices, and the
-- hermitianized Yukawa insertion `A Y + (A Y)ᴴ` is the sum over the four real components, with
-- gauge covariance and charge conservation.  The 96-mode assembly of the full Hamiltonian, the
-- spinor action of `γ·∂` and any Majorana mass term are not covered.
import BookProof.Sm.ChapterSmMatterRepresentation
import BookProof.Sm.ChapterSmFullYukawaData
-- `ChapterSmFullMatterHamiltonian` (2026-11-09f, `SM_ESA_COMPLETION_PLAN` §4 P2): the exact
-- coupled inner operator on a common Mehler core.  The coupled space is the finite direct sum
-- `PiLp 2 (fun _ : Finset (Fin 96) => L2d 163)` over the occupation basis with the common core
-- `SmCoupledCore` (dense, `coupledCore_dense`); every ledger term is an elementary tensor
-- `smTensorCore T M` with a core-to-core bosonic factor, and the normal form
-- `h_SM = Σⱼ πⱼ ⊗ Aⱼ + Σⱼ πⱼ² ⊗ Bⱼ + Σⱼ uⱼ ⊗ Jⱼ + 1 ⊗ M₀` has the term-by-term action
-- `smNormalForm_apply`, core symmetry `smNormalForm_symmetricOn` (Hermitian coefficients) and
-- preserves fermion parity (`smNormalForm_parity`).  The derivatives are the genuine
-- Gaussian-polynomial `CoreRep.op momOp`, not a plane wave, and the 96-mode embedding of the P1
-- doublet dictionary, the gauge sector and any graph/self-adjointness statement are not covered.
import BookProof.Sm.ChapterSmFullMatterHamiltonian
-- `ChapterSmFullComparisonEsa` (2026-11-09g, `SM_ESA_COMPLETION_PLAN` §4 P3): the comparison
-- `N_SM = 2h_B + Σ_active qᵣ² + Σⱼ(p_xⱼ² + xⱼ²) + c` as the degenerate Schrödinger operator
-- `−Δ_S + W` on the 43-coordinate kinetic subset (40 momentum coordinates + 3 spatial), with the
-- 120 jets potential-only (`smFullS_disjoint_jet`); the identification with the source operators
-- (`smFullComparisonPhys_eq`), symmetry, quadratic-form positivity, dense core and essential
-- self-adjointness for every shift (`smFullComparison_esa`).  The internal tensor and the
-- Faris–Lavine graph-core package are not covered.
import BookProof.Sm.ChapterSmFullComparisonEsa
-- `ChapterSmFullCoupledCore` (2026-11-09h, `SM_ESA_COMPLETION_PLAN` §4 P3 remainder + P4): the
-- coupled tensor `T ⊗ M` for `L²`-valued bosonic factors, the coupled comparison `N_SM ⊗ I` as a
-- Friedrichs `Comparison` on the common core, the transfer of both Faris–Lavine inequalities to
-- the coupled space (`coupledOp_norm_le`, `coupledOp_one_commForm_le`), the coupled `CoreData`
-- package with essential self-adjointness of `h ⊗ I` (`smCoupledHamiltonian_esa`), and the
-- relative bound of the full normal form from the per-family scalar bounds
-- (`smNormalForm_norm_le`).  The commutator bound of the full normal form (non-scalar coefficient
-- matrices) and the per-family scalar bounds themselves are not covered.
import BookProof.Sm.ChapterSmFullCoupledCore
-- `ChapterSmFullYukawaCoeffs` (2026-11-09h, `SM_ESA_COMPLETION_PLAN` §4 P1 → P2): the P1 Yukawa
-- dictionary read in the occupation basis of the matter Fock space — `fockBasis`, `fockMatrix`,
-- `fockMatrix_star` (Hermitian coefficients from a symmetric internal operator) and
-- `fockMatrix_parity` (parity-graded coefficients from one commuting with parity) — and, with
-- `SmInternalData.toNormalForm`, the resulting `SmNormalFormData` together with P2's
-- `HermitianCoeffs` and `ParityGradedCoeffs` (`toNormalForm_hermitian`, `toNormalForm_parity`).
import BookProof.Sm.ChapterSmFullYukawaCoeffs
-- `ChapterSmFullFamilyBounds` (2026-11-10a, `SM_ESA_COMPLETION_PLAN` §15): the per-family scalar
-- relative bounds that `smNormalForm_norm_le` leaves open — `smPi_norm_le_shift`,
-- `smMomField_norm_le_shift`/`smPos_smCoord_norm_le_shift` and `smField_norm_le_shift`, all with
-- constant 1 against `N = 2h + Σ q² + c₀`, from `quadForm_le_half_norm_add_sq` — plus the
-- support-restricted normal-form bound `smNormalForm_norm_le_support` and its instantiation for
-- the P1 data, `SmInternalData.toNormalForm_norm_le`.
import BookProof.Sm.ChapterSmFullFamilyBounds
-- `ChapterSmFullNormalFormBounds` (2026-11-10b, `SM_ESA_COMPLETION_PLAN` §16): the commutator
-- form of the *full* normal form with general coefficient matrices
-- (`smNormalForm_commForm_le`, at the level of the shifted graph norm squared), the canonical
-- Higgs placement `SmInternalData.canonical` (discharging `hpos` by `rfl` via
-- `smCanonicalPos_harmonic`), and the second-order momentum family: `pderiv_pderiv_comm`,
-- `derOp_comp_comm`, `momOp_comp_comm`, `smPi_comp_comm`, the generic
-- `sq_norm_comp_le_sum`, and `smPi_sq_norm_le_kineticSum` / `smKinetic_norm_le_shift`, which
-- reduce the kinetic `hkin` of `smNormalForm_norm_le` to one bound on the kinetic sum.
import BookProof.Sm.ChapterSmFullNormalFormBounds
-- `ChapterSmFullCommFormDiagonal` (2026-11-10c, `SM_ESA_COMPLETION_PLAN` §17): the commutator
-- bound with support-restricted family hypotheses (`smNormalForm_commForm_le_support`, from the
-- separated engine `abs_commForm_le_of_norm_le`), its P1 instantiation
-- `SmInternalData.toNormalForm_commForm_le` and the canonical one
-- `SmInternalData.canonical_toNormalForm_commForm_le` (no family and no placement hypothesis
-- left), and the diagonal-coefficient specialization `coupledOp_diagonal_commForm_eq` /
-- `coupledOp_diagonal_commForm_le` / `smHamiltonian_diagonal_commForm_le`, which gives the
-- commutator bound at the quadratic-form level.  The module docstring records why the elliptic
-- (Gårding) estimate for the kinetic sum is still a named input of `hkin`.
import BookProof.Sm.ChapterSmFullCommFormDiagonal
-- `ChapterSmFullCommFormBlock` (2026-11-10d, `SM_ESA_COMPLETION_PLAN` §18): the commutator form
-- of a **block-diagonal** coefficient matrix whose blocks carry *different* operators —
-- `blockMat` / `blockOp` (the four blocks reassemble into `diag d` by `sum_blockMat`, and
-- `blockOp_apply` shows component `A` sees `d A • T_{blk A}`), the identity
-- `blockOp_commForm_eq` and the quadratic-form-level bound `blockOp_commForm_le`, the norm-level
-- sibling `blockOp_norm_le`, and the four-Higgs-component instantiation `smPos_block_norm_le` /
-- `smPos_block_commForm_le` / `smCanonical_smPos_block_commForm_le` (no placement hypothesis
-- left at `smCanonicalPos`).
import BookProof.Sm.ChapterSmFullCommFormBlock
-- `ChapterSmFullCommFormBlockHermitian` (2026-11-10f, `SM_ESA_COMPLETION_PLAN` §20): the block
-- operator with **non-diagonal Hermitian block interiors**, `blockOpMat T M = Σ_a T_a ⊗ M_a` —
-- §18's `blockOp` is the diagonal case (`blockOp_eq_blockOpMat`) — the support condition that makes
-- it act blockwise (`blockOpMat_apply_of_supp`), the weighted Cauchy–Schwarz step
-- (`sq_sum_mul_le_sum_mul_sq`), and Schur's test `‖blockOpMat T M f‖ ≤ c √(ρ κ) ‖N⊗1 f + f‖`
-- (`blockOpMat_norm_sq_le`, `blockOpMat_norm_le`) with the two Schur sums as `ρ`, `κ`, which for a
-- diagonal interior reduce to §18's `K` (`rowSum_blockMat`, `colSum_blockMat`) — plus the Higgs
-- family with full matrix interiors (`smPos_blockMat_norm_le`, `smPos_blockMat_commForm_le`,
-- `smCanonical_smPos_blockMat_commForm_le`).
import BookProof.Sm.ChapterSmFullCommFormBlockHermitian
-- `ChapterSmFullCommFormBlockP1` (2026-11-10g, `SM_ESA_COMPLETION_PLAN` §21): §20 instantiated at
-- the P1 Yukawa dictionary's four Higgs coefficient matrices `p1HiggsMat D a` — that these are
-- exactly the normal form's coordinate matrices (`SmInternalData.toNormalForm_coord_eq`,
-- `toNormalForm_coord_eq_p1HiggsMat`), that they are Hermitian (`p1HiggsMat_hermitian`), the `ℓ¹`
-- entry bound `fockMatrix_entry_norm_le` that makes the Schur sums finite, and the commutator bound
-- `smPos_p1Higgs_commForm_le` / `smCanonical_smPos_p1Higgs_commForm_le`.
import BookProof.Sm.ChapterSmFullCommFormBlockP1
-- `ChapterSmFullCommFormBlockP1Schur` (2026-11-10i, `SM_ESA_COMPLETION_PLAN` §24): the two Schur
-- sums of the four P1 matrices as **explicit numbers** rather than hypotheses — the `ℓ¹` masses
-- `p1HiggsMass`/`p1HiggsMassTotal`, the basis mass `fockMass`, and the radii `p1HiggsRowRadius`,
-- `p1HiggsColRadius`, with `rowSum_p1Higgs_le`/`colSum_p1Higgs_le` proving the Schur bounds and
-- `smCanonical_smPos_p1Higgs_commForm_le_radius` the commutator bound at those radii.
import BookProof.Sm.ChapterSmFullCommFormBlockP1Schur
-- `ChapterSmFullCommFormBlockGeneral` (2026-11-10j, plan §25): the Schur test with
-- **no block-diagonal support condition** — the weight `weightSum M A B = Σ_a ‖M_a A B‖`
-- and the Schur sums `rowSumGen`/`colSumGen` (`weightSum_eq_of_supp` shows §20's bound is the
-- special case), the component formula `blockOpMat_apply_general`, `blockOpMat_norm_sq_le_general`,
-- `blockOpMat_norm_le_general`, and the payoff `smCanonical_p1Higgs_commForm_le_unconditional`: the
-- P1 Higgs commutator bound with no hypothesis beyond `0 ≤ c₀`.
import BookProof.Sm.ChapterSmFullCommFormBlockGeneral
import BookProof.Sm.ChapterSmComparison
import BookProof.Sm.ChapterSmOuterFock

-- `ChapterSmCarAlgebra` / `ChapterSmDiracYukawa` / `ChapterSmComparisonFull` /
-- `ChapterSmHiggsVacuum` (the honest-boundary wave of the Standard-Model work order
-- §D6b-SM of `CONSOLIDATED_PLAN.md`).  `ChapterSmCarAlgebra` builds the missing algebra:
-- the occupation-number Fock space over `n` fermionic modes with Jordan–Wigner creation
-- and annihilation operators, the four canonical **anticommutation** relations, mutual
-- adjointness, contractivity, the second quantization `Σ h_ij a†_i a_j` of a one-particle
-- matrix, the exact spectrum of its diagonal case and a gap theorem above the Fock vacuum.
-- `ChapterSmDiracYukawa` puts the Dirac and Yukawa operators on that algebra — with the
-- CKM/PMNS entry bound of `ChapterSmOneParticle` bounding the biunitary mass matrix — and
-- proves the **three Faris–Lavine hypotheses** of §D6b-SM.3 for the fermionic sector with
-- explicit constants, concluding essential self-adjointness through the project's proof of
-- Faris–Lavine Corollary 1.1.  `ChapterSmComparisonFull` closes the derivative-coordinate
-- gap of `ChapterSmComparison`: multiplication by `q²` is essentially self-adjoint on the
-- compactly supported smooth core, so all `160` summands of `N₀` — not only the `40`
-- dynamical ones — sit in one tensor-sum chain (`sm_N_full_esa`).  `ChapterSmHiggsVacuum`
-- adds the statics of electroweak symmetry breaking: the vacuum manifold `‖φ‖² = μ²/λ` as
-- the exact minimum set, the quartic-only (Goldstone) behaviour transverse to it, the
-- radial curvature `m² = 2μ²`, and the gauge mass form that vanishes exactly on the
-- unbroken generators.
import BookProof.Sm.ChapterSmCarAlgebra
import BookProof.Sm.ChapterSmDiracYukawa
import BookProof.Sm.ChapterSmComparisonFull
import BookProof.ChapterSmHiggsVacuum

-- `ChapterSmFarisLavine` is the bosonic half of §D6b-SM.3.  It proves the two
-- Faris–Lavine inequalities of the Standard-Model one-particle Hamiltonian with the
-- absolute constants `c = 1` and `K = 1`, against the comparison operator
-- `N = 2h + Σ_m q_m² + c₀`, and supplies the abstract last mile `CoreData.esa_core` that
-- descends the criterion from the comparison domain back to the Gauss–polynomial core.
-- It also records, with the computation that shows it, why the quartic uncoupled
-- `smComparison` of §D6b-SM.2 cannot serve as the Faris–Lavine comparison operator.  The
-- conclusion `sm_h_esa_of_graph_core` is conditional on one hypothesis — that the core is
-- a graph core of the comparison operator — which is the remaining analytic input.  That
-- input is discharged by `ChapterSmComparisonEsa` below: `smFlN_esa` (Kato-type theorem
-- plus Hermite graph approximation) yields the unconditional `sm_h_esa`.
import BookProof.Sm.ChapterSmFarisLavine

-- `ChapterSmDiracSpinor` joins the two halves: the concrete `4 × 4` Dirac one-particle
-- matrix of the Majorana model of `ChapterCPTHamiltonian` (Hermitian, with the mass-shell
-- identity `H² = (k² + m₁² + m₂²)·1` and hence the relativistic energies
-- `±√(k² + m₁² + m₂²)`) is second quantized on the CAR algebra, and its essential
-- self-adjointness follows through the Faris–Lavine hypotheses of `ChapterSmDiracYukawa`.
import BookProof.Sm.ChapterSmDiracSpinor

-- `ChapterSmCarContinuum` / `ChapterSmGaugeConnection` / `ChapterSmBrstGhost` (the
-- honest-boundary closure wave of §D6b-SM).  `ChapterSmCarContinuum` removes the finite-mode
-- restriction of `ChapterSmCarAlgebra`: the antisymmetric Fock space over `ℓ²(ℕ)` in its
-- occupation-number presentation carries bounded smeared operators `a(f), a†(g)` for
-- arbitrary one-particle vectors, with `{a(f), a†(g)} = ⟪f, g⟫ · 1` (`car_smeared`),
-- `‖a†(f)‖ = ‖f‖`, the isometric one-particle embedding, and the same relations over an
-- arbitrary separable one-particle Hilbert space presented by a Hilbert basis
-- (`car_hilbert`).  `ChapterSmGaugeConnection` puts the gauge connection inside the
-- covariant derivative: `D_j = i(k_j + A_j)` is anti-Hermitian, `[D_j, D_l]` is the
-- non-abelian field strength, `D` transforms covariantly under gauge conjugation, and the
-- gauged Dirac matrix is Hermitian and essentially self-adjoint after second quantization.
-- `ChapterSmBrstGhost` builds the ghost/BRST sector: the structure constants of
-- `su(3) ⊕ su(2) ⊕ u(1)` (antisymmetric, Jacobi), twelve ghost modes on the CAR algebra with
-- their ghost-number operator, the Lie homomorphism `[dΓ(A), dΓ(B)] = dΓ([A,B])` giving the
-- Gauss-law generators, and nilpotency `Ω² = 0` of the full BRST charge.
import BookProof.Sm.ChapterSmCarContinuum
import BookProof.Sm.ChapterSmGaugeConnection
import BookProof.Sm.ChapterSmBrstGhost

-- `ChapterSmGaugeRepresentation` removes the last representation-level hypothesis of the
-- ghost/BRST sector: a concrete twelve-generator family on the internal space of one
-- coloured weak doublet (`T_a ⊗ 1`, `1 ⊗ τ_k/2`, `y·1`) closes with `smStruct f₃`, so the
-- Standard-Model BRST charge of that multiplet on the eighteen-mode Fock space squares to
-- zero on the strength of the two defining relations of the `su(3)` generators alone.
import BookProof.Sm.ChapterSmGaugeRepresentation

-- `ChapterBookBrstYangMills` implements the BRST charge **exactly as `book.tex` defines it**
-- (§"Pure SU(3) Yang-Mills theory"): the three terms
-- `Ω = π^μ_a ∂_μψ†_a − π^μ_a f_{abc} A_{μb} ψ†_c − (i/2) f_{abc} ψ†_aψ†_bψ_c` realized on a
-- graded state space, with the book's canonical relations `[A_{μa}, π^ν_b] = i δ^ν_μ δ_{ab}`
-- and `{ψ_a, ψ†_b} = δ_{ab}` proved in the realization, the Gauss-law constraint algebra
-- *derived* from them, and `Ω² = 0`.  `ChapterBookBrstGaugeFixing` adds the book's
-- gauge-fixing fermion `Ψ = i ψ_a A_{0a}`, computes `{Ω, Ψ}` and shows that the generated
-- gauge-fixing term is BRST invariant; `ChapterBookBrstInstances` supplies the gauge algebras
-- (`su(2)`, the Standard Model `su(3) ⊕ su(2) ⊕ u(1)`, and the inner derivations `ad_{X_μ}`
-- as admissible spacetime derivatives) and the non-vacuity of the constraints.
import BookProof.ChapterBookBrstYangMills
import BookProof.ChapterBookBrstGaugeFixing
import BookProof.ChapterBookBrstInstances

-- The Kato-type essential self-adjointness input for the Standard-Model Faris–Lavine
-- comparison operator: degenerate Schrödinger operators `−Δ_S + W` on the two cores,
-- the cut-off/mollifier proof on the compactly supported core, the Hermite graph
-- approximation, and the resulting unconditional `sm_h_esa`.
import BookProof.Toolbox.ChapterDegSchrodingerCore
import BookProof.ChapterDegKatoEsa
import BookProof.Toolbox.ChapterHermiteGraphApprox
import BookProof.Sm.ChapterSmComparisonEsa
-- `ChapterSmKineticElliptic` (2026-11-10e, `SM_ESA_COMPLETION_PLAN` §19): the kinetic sum of the
-- SM identified with the **plain** partial Laplacian in the function picture
-- (`kineticSum_apply_pgLp`, `kineticSum_norm_pgLp`) — correcting §17's §4, which read `coreD` as a
-- derivative mismatch — the comparison in polynomial coordinates (`smFlN_apply_pgLp`), the
-- reduction of §16's `hkin` to one polynomial inequality (`kineticSum_norm_le_of_poly`), and the
-- interpolation half of the elliptic step: `sq_norm_le_norm_comp_mul_norm`, its ε-form
-- `sq_norm_le_of_comp_self_eps`, `smMom_norm_le_shift_of_kineticSum`, and
-- `smNormalForm_norm_le_of_kineticSum`, which drops the momentum hypothesis `hmom` of §15.
import BookProof.Sm.ChapterSmKineticElliptic
-- `ChapterSmKineticGarding` (2026-11-10h, `SM_ESA_COMPLETION_PLAN` §22): the Gårding factorization
-- of the quartic step — `kinetic_le_shift_add_pot` (the kinetic term is the comparison plus the
-- potential), so §19's `hpoly` reduces to the **self-bound** `PotSelfBound P c₀ β`;
-- `kineticSum_norm_le_of_pot_self_bound` gives the elliptic estimate with `c = 1 + β`, and
-- `smNormalForm_norm_le_of_pot_self_bound` composes it with §19's interpolation so the whole P2
-- relative bound rests on that one inequality.  *Correction (§53, 2026-11-13):* the quartic
-- self-bound is **proved**, by `ChapterSmGradTable`'s `exists_potSelfBound_sm`, so this section's
-- hypothesis is discharged on the SM's own potential.  It is not discharged by interpolating `∇`
-- against the graph norm — the route this block and the module docstring proposed — but by the
-- gradient domination of §49–§52, which is a different (and sufficient) inequality.  §26 adds the
-- formal equivalence of `PotSelfBound` with §19's `hpoly` (`potSelfBound_of_kinetic_bound`) and the
-- interpolation §23 does afford.
import BookProof.Sm.ChapterSmKineticGarding
-- `ChapterSmGaussWeightedIbp` (2026-11-10k, `SM_ESA_COMPLETION_PLAN` §23): the weighted
-- integration-by-parts identity on the Gauss–polynomial core, `⟪Q u, −Δ_S u⟫` = weighted Dirichlet
-- energy + commutator term (`gaussInt_weighted_kinPolyS`, `inner_weighted_kinPolyS`), the pointwise
-- form `eval_weighted_self_re`, the non-negativity `gaussInt_weighted_self_nonneg` /
-- `inner_weighted_kinPolyS_dirichlet_nonneg`, the sign `inner_weighted_kinPolyS_ge`, and the SM
-- instance at the quartic potential (`sm_weighted_kinetic_ibp`, `_ge`).  It supplies the
-- first ingredient of §22's `PotSelfBound`.  The second ingredient is *not* an interpolation of `∇`
-- against the graph norm — that is what this block used to record as missing — but the gradient
-- domination of §49–§52; with it `PotSelfBound` is proved (`exists_potSelfBound_sm`, §53).
import BookProof.Sm.ChapterSmGaussWeightedIbp
-- `ChapterSmGradInterpolation` (2026-11-10l, `SM_ESA_COMPLETION_PLAN` §26): what §23's weighted
-- identity affords quantitatively — `‖∇_j p‖² ≤ ‖√W ∇_j p‖²` one coordinate at a time, the
-- Cauchy–Schwarz bound `abs_cross_le_op` on the commutator term, and the interpolation
-- `dirichlet_le_weighted_form`: `∑_{j∈S} ‖∇_j p‖² ≤ 2 Re ⟪W p, −Δ_S p⟫ + ∑_{j∈S} ‖(∂_j W)p‖²`,
-- with `sm_dirichlet_le_weighted_form` at the quartic potential.  It also proves the direction §22
-- only asserted: `potSelfBound_of_kinetic_bound`, i.e. §19's `hpoly` implies `PotSelfBound`, so the
-- two are equivalent spellings of one statement rather than separate hypotheses.  Both sides are now
-- proved: `exists_potSelfBound_sm` (§53) gives the self-bound, hence `hpoly` at the SM potential.
import BookProof.Sm.ChapterSmGradInterpolation
-- `ChapterSmFullCommFormBlockP1OpNorm` (2026-11-10l, `SM_ESA_COMPLETION_PLAN` §27): the P1 Schur
-- radii as **operator norms** instead of `ℓ¹` masses — `p1HiggsOpMass D a = ‖p1HiggsMat D a‖` under
-- the `L^∞` matrix norm (`row_le_opNorm`, `row_norm_le_opNorm`, `entry_le_opNorm`), the radii
-- `p1HiggsOpRowRadius`/`p1HiggsOpColRadius`, the Schur bounds `rowSum_p1Higgs_le_opRadius` /
-- `colSum_p1Higgs_le_opRadius`, the sharpening `p1HiggsOpMass_le_mass` /
-- `p1HiggsOpRowRadius_le_rowRadius` against §24, and the hypothesis-free
-- `smCanonical_p1Higgs_commForm_le_opRadius_unconditional`.
import BookProof.Sm.ChapterSmFullCommFormBlockP1OpNorm
-- `ChapterSmFullCommFormBlockYukawaMixing` (2026-11-10l, `SM_ESA_COMPLETION_PLAN` §28): a Yukawa
-- coefficient family that **provably mixes blocks** — `mixYuk` (two degenerate occupation-diagonal
-- components) with `mixYuk_unsupported` showing no `blk` satisfies §20's support condition, the
-- Schur sums `rowSumGen_mixYuk`/`colSumGen_mixYuk` both `2`, `mixYuk_commForm_le` at the constant
-- `4√(2·2)`, and the same mixing added to the real dictionary (`p1HiggsMix`) with
-- `rowSumGen_p1HiggsMix_le`, `colSumGen_p1HiggsMix_le` and `p1HiggsMix_commForm_le`.
import BookProof.Sm.ChapterSmFullCommFormBlockYukawaMixing
-- `ChapterSmFockBasisNormalised` (2026-11-10m, `SM_ESA_COMPLETION_PLAN` §29): the occupation basis
-- is orthonormal — `fockBasis_norm` (`‖fockBasis S‖ = 1`), `fockMass_eq_card` and
-- `fockMass_eq_two_pow` (`2 ^ 96`) — so §24's radii lose their only unknown factor:
-- `p1HiggsRowRadius_eq`,
-- `p1HiggsColRadius_eq` and the evaluated Schur bounds `rowSum_p1Higgs_le_mass_card` /
-- `colSum_p1Higgs_le_mass_card_sq`.
import BookProof.Sm.ChapterSmFockBasisNormalised
-- `ChapterSmP1BlockStructure` (2026-11-10m, `SM_ESA_COMPLETION_PLAN` §30): the block structure the
-- P1 dictionary actually has — every `a†_i a_j` conserves occupation number, so
-- `p1HiggsMat_of_card_ne` / `p1HiggsMat_card_eq` — and a dictionary for which no per-component
-- `blk` exists at all: `degHiggsData` (four equal identity components), `p1HiggsMat_degHiggs_apply`
-- (`(S.card : ℂ)` on the occupation diagonal), `degHiggs_no_support` and the general criterion
-- `no_support_of_shared_entry`.  So §25's support-free test is necessary, not convenient.
import BookProof.Sm.ChapterSmP1BlockStructure
-- `ChapterSmReverseEllipticResidual` (2026-11-10m, `SM_ESA_COMPLETION_PLAN` §31): the reverse
-- elliptic estimate's exact residual — `ℜ⟪−Δ_S p, p⟫ = ∑_j ‖∇_j p‖²` (`re_inner_kinPolyS_self`),
-- the decomposition `norm_shift_sq_decomp`, `inner_KT_eq`, and
-- `potSelfBound_one_iff_remainder`: `PotSelfBound P c₀ 1` **is** the non-negativity of
-- `‖Δ_S p‖² + 2 ℜ⟪−Δ_S p, W p + p⟫`.  The sharpest condition the sign route reaches is
-- `potSelfBound_one_of_grad_residual` (`∑_j ‖(∂_j W)p‖² ≤ ‖Δ_S p‖² + 3 ∑_j ‖∇_j p‖²`), which this
-- module leaves unproved; the module states that a proof must compare form domains.  `PotSelfBound`
-- no longer waits on either: §53 proves it through the gradient domination (`exists_potSelfBound_sm`).
import BookProof.Sm.ChapterSmReverseEllipticResidual
-- `ChapterSmFormDomainComparison` (2026-11-10n, `SM_ESA_COMPLETION_PLAN` §32): the form-domain
-- comparison as a **named input** — `FormDomainComparison P c₀ c`, i.e. the graph norm of
-- `−Δ_S + W + 1` dominates the `H²` norm — with its reductions both ways:
-- `formDomainComparison_of_potSelfBound`, `potSelfBound_of_formDomainComparison` and
-- `exists_potSelfBound_iff_exists_formDomainComparison` (so the name is not a weaker hypothesis).
-- The half the form does give is `form_coercive` / `norm_le_shiftNorm_of_coercive`.
import BookProof.Sm.ChapterSmFormDomainComparison
-- `ChapterSmHarmonicReverseEstimate` (2026-11-10n, `SM_ESA_COMPLETION_PLAN` §33): the **quadratic**
-- weight, where the corpus already proves the whole package — `reverseEstimate_harm` (the
-- `H²` estimate, `c = 3`), `potentialBound_harm`, `identityBound_harm`, `selfBound_harm` (the
-- `PotSelfBound` shape, `β = 3`) and `coercive_harm`.  It does not transfer to the quartic `W`:
-- `W` is not dominated by `harmPoly` and the corpus has no quartic uncertainty bound.
import BookProof.Sm.ChapterSmHarmonicReverseEstimate
-- `ChapterSmDegenerateDoubletConstant` (2026-11-10n, `SM_ESA_COMPLETION_PLAN` §34): the degenerate
-- doublet's Schur sums evaluated — `weightSum_degHiggs`, `rowSumGen_degHiggs` and
-- `colSumGen_degHiggs` (all `4 * card`), both sums `≤ 384`, `degHiggs_constant`
-- (`4√(384·384) = 1536`) and `degHiggs_commForm_le`, §25's commutator bound at `ρ = κ = 384` for
-- the dictionary §30 showed admits no block function.
import BookProof.Sm.ChapterSmDegenerateDoubletConstant
-- `ChapterSmQuarticUncertainty` (2026-11-10o, `SM_ESA_COMPLETION_PLAN` §35): the quartic
-- analogue of the harmonic uncertainty bound, `QuarticUncertainty P c₀ C` (`‖W p‖² ≤ ‖(−Δ_S +
-- W)p‖² + C ∑‖∇_j p‖²`), and the one direction the sign identity gives:
-- `quarticUncertainty_of_gradResidual` (§31's residual condition at `C = 2`). The converse needs
-- an upper bound on `ℜ⟪W p, −Δ_S p⟫` that §23 does not supply, so the quartic analogue is weaker
-- than §31's condition and the transfer is not obtained.
import BookProof.Sm.ChapterSmQuarticUncertainty
-- `ChapterSmDegenerateDoubletSharp` (2026-11-10o, `SM_ESA_COMPLETION_PLAN` §36): `384` is the
-- **exact** uniform Schur radius of the degenerate doublet — `rowSumGen_degHiggs_univ` /
-- `colSumGen_degHiggs_univ` attain it, so `degHiggs_rowRadius_sharp` /
-- `degHiggs_colRadius_sharp` show no smaller radius works. A smaller commutator constant must
-- come from cancellation, not from a sharper Schur radius.
import BookProof.Sm.ChapterSmDegenerateDoubletSharp
-- `ChapterSmQuadraticWeightLemmas` (2026-11-10o, `SM_ESA_COMPLETION_PLAN` §37): which
-- quadratic-weight lemmas survive for a weight dominated by `harmPoly` — `selfBound_of_potBound`
-- composes a potential bound with §33's identity bound; the module records that the potential
-- bound, the identity bound, the self-bound and coercivity survive, while the reverse `H²`
-- estimate does not follow from domination of a coefficient.
import BookProof.Sm.ChapterSmQuadraticWeightLemmas
-- `ChapterSmCrossTermHessian` (2026-11-10p, `SM_ESA_COMPLETION_PLAN` §38): the upper bound §35
-- named as missing. Two integration by parts turn the commutator half of the cross term into a
-- **Hessian weight** — `commutator_cross_eq` per coordinate, `crossTerm_eq` summed: `2 ℜ⟪Q p,
-- −Δ_S p⟫ = 2 · weightedDirichlet − hessForm`, exactly. Hence `crossTerm_upper` (the sign
-- identity's missing direction, from a non-negative Hessian weight, `sm_crossTerm_upper` at the
-- SM weight) and `residual_eq_hessForm` / `potSelfBound_one_iff_hessForm`: `PotSelfBound P c₀ 1`
-- **is** the Hessian gap, a comparison of two quadratic forms with no degree-six density left.
-- That sign of the Hessian trace is not computed here — the section removes the cubic obstruction
-- and names it.  It is no longer needed for `PotSelfBound`: §53's gradient domination proves the
-- self-bound without it (`exists_potSelfBound_sm`), so the gap closed by a different route than the
-- sign identity this block proposed.
import BookProof.Sm.ChapterSmCrossTermHessian

-- 2026-09-24a work order, steps 1–2: the instruments of the Kato-type wave applied to the
-- enclosures.  `ChapterYangMillsNonAbelianEsa` proves that every Weyl-type operator
-- `½ Σ π_{idx m}² + ½ Σ Φ_j²` with distinct momentum coordinates and real polynomial fields is
-- essentially self-adjoint on the Gauss–polynomial core (`weylPoly_esa`), and instantiates it
-- for the **non-abelian** Yang–Mills Hamiltonian (`ym_h_esa`, one-particle) and its second
-- quantization (`ym_dGamma_esa`).  `ChapterSmFockEsa` does the same for the bosonic
-- Standard-Model Hamiltonian of record: every number sector (`smSectorHam_esa`), the outer
-- Fock operator `smFockHam` (`smFockHam_esa`), and `dΓ(h)` in the creation-left /
-- annihilation-right spelling (`sm_dGamma_esa`).  The fermionic Dirac/Yukawa sector is not
-- part of the enclosed operator.  `ChapterNsReducedCoreEsa` applies the same instrument to the
-- reduced Navier–Stokes sector: every `redHam n` (`redHam_esa`) and the outer operator
-- `nsRedFullFockHam` on its finite-parcel core (`nsRedFullFockHam_esa`).
import BookProof.Qym.ChapterYangMillsNonAbelianEsa
-- `ChapterYangMillsFriedrichsFlow` (Y6): unconditional Friedrichs/Stone-flow
-- `n`-particle factorization on `hbosonicFock (L²(ℝ⁹⁹))` for the non-abelian
-- Yang–Mills Hamiltonian: `ym_outerStoneFlow_eq_gammaBosonic`,
-- `ym_outer_purePow_return_amplitude`, and the return-probability error bounds.
import BookProof.Qym.ChapterYangMillsFriedrichsFlow
-- `ChapterYangMillsSpectralPvm` (Y7): inner/outer energy PVMs from the Cayley spectral
-- theorem, Borel Stone-flow and resolvent identities, conditional `(0, μ)` gap projections,
-- Stone-flow symmetry commutation, and the antilinear lift `ymOuterConj = Γ(conjL2)`.
import BookProof.Qym.ChapterYangMillsSpectralPvm
import BookProof.Qym.ChapterYangMillsDynamicOps
import BookProof.Qym.ChapterYangMillsDynamicLiveCert
import BookProof.Qym.ChapterYangMillsFockAlgebra
import BookProof.Qym.ChapterYangMillsDysonPerturbation
-- `ChapterYangMillsMomCont` (Y11): the continuous-momentum parity-even Yang–Mills fibre
-- `ymMomContModel` on `L²(ℝ³_k × ℝ^{3 Nc}_A)` (`SU(2)` 12-coord / `SU(3)` 27-coord), with
-- continuous-momentum ESA, Friedrichs flow, and the continuous Simon-valley dispersion contrast.
import BookProof.Qym.ChapterYangMillsMomCont
-- `ChapterYangMillsLuscherScaling`: exact `g^{2/3}` dilation law of the `k = 0`
-- coupled-oscillator potential (`YA7(a)`) for arbitrary real structure constants.
import BookProof.Qym.ChapterYangMillsLuscherScaling
-- `ChapterYangMillsGlueballSeeds`: `YA7(b)` colour-singlet quadratic glueball seeds with
-- global colour invariance, parity, and linear independence.
import BookProof.Qym.ChapterYangMillsGlueballSeeds
-- `ChapterYangMillsMomContGap`: unconditional bilinear-slice one-particle form gap and
-- nested-Fock mass gap above `Ω_out` for `ymMomContModel` and `ymHamiltonian` (`Y2`).
import BookProof.Qym.ChapterYangMillsMomContGap
-- `ChapterYangMillsSUNSymmetry` & `ChapterYangMillsSUNFlow`: arbitrary `SU(N)` (`N ≥ 2`)
-- structure constants (`suNGen`, `suNFabc`, Gell-Mann `SU(3)` closure), adjoint `adFlow`,
-- BRST/Hamiltonian commutation on `ymMomContModel`, unconditional `SU(N)` & `99`-coord `SU(3)`
-- Stone/PVM commutation, and the local-vs-global boundary on decoupled `(k, A)`.
import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.Qym.ChapterYangMillsSUNFlow
-- `ChapterYangMillsLongitudinalBrstDensity`: post-Weyl-gauge spatial-Lorenz/Coulomb longitudinal
-- gauge fixing for pure Yang–Mills (`u1GaugeAlgebra`, `suNGaugeAlgebra`, `su3GaugeAlgebra`),
-- Helmholtz split, real direct-Fourier Faddeev–Popov operator (globally invertible for `k ≠ 0`),
-- positive-definite CAR longitudinal BRST gauge fixing, canonical `+` sign & non-normality of
-- `a_∥^a(k)`, complex coherent-state FP ball, and `YmLongDiagDensity` / `YmLongCohDiagDensity`
-- (`|α_∥⟩⟨α_∥|` Glauber–Sudarshan `P`-representation) preserving full transverse coherence.
import BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity
import BookProof.Qym.ChapterYangMillsK0ExcitationGap
-- `ChapterYangMillsExistenceUniqueness`: existence and uniqueness of continuous-momentum
-- Yang–Mills (`ymMomContModel`) including spatial translations, Dirac momentum-constraint
-- obstructions, bounded continuous-in-`k` observable limits (`Y15a`), Stone uniqueness,
-- multi-Universe factorization, closed colour-singlet subspaces, and BRST cohomology descent.
import BookProof.Qym.ChapterYangMillsExistenceUniqueness
-- `ChapterYangMillsK0FreeResolvent` & `ChapterYangMillsK0MassGap`: unconditional `Y14`
-- positivity improving of `friedrichsResolvent (ymK0PosSymOp Nc g fabc)` (Gaussian heat
-- kernel, truncated-potential Neumann series, support commutation, 1D `H¹`-slice
-- connectedness) and unconditional physical 1-Universe rest-frame (`k = 0`) excitation mass
-- gap `M_phys(g) = λ₁(h(0)) - λ₀(h(0)) > 0` for all `SU(N)` (`N ≥ 2`, `g ≠ 0`), including
-- explicit `SU(2)`/`SU(3)` specializations, global-`SU(N)` colour-singlet inheritance, and
-- PVM spectral gap.
import BookProof.Qym.ChapterYangMillsK0FreeResolvent
import BookProof.Qym.ChapterYangMillsK0MassGap
-- `ChapterYangMillsExcitationGapCert`: `YN13` exact dyadic stopping-rule witness arithmetic.
import BookProof.Qym.ChapterYangMillsExcitationGapCert
-- `ChapterYangMillsFockOccupation` (Y3, isometry part): the countable occupation
-- Hilbert basis and the completed bosonic Fock isometry `Fock ≃ₗᵢ hbosonicFock Hs99`.
import BookProof.Qym.ChapterYangMillsFockOccupation
-- `ChapterYangMillsFockOccupationLift` (Y3, lift part): identification of the
-- completed symmetric Fock core with `lpFiniteModes Conf`, the `dΓ`-intertwining law and
-- essential self-adjointness of `dGammaOp (ymFockCol e fabc)`.
import BookProof.Qym.ChapterYangMillsFockOccupationLift
import BookProof.Sm.ChapterSmFockEsa
import BookProof.Phi4.ChapterScalarJet
import BookProof.Phi4.ChapterScalarSirk
import BookProof.Phi4.ChapterScalarMehler
import BookProof.Phi4.ChapterScalarMomentum
import BookProof.Phi4.ChapterScalarMomentumGap
import BookProof.Phi4.ChapterScalarParityL2
import BookProof.Phi4.ChapterScalarZeroVacuum
import BookProof.Phi4.ChapterScalarSpectral
import BookProof.Phi4.ChapterScalarInnerSpectral
import BookProof.Phi4.ChapterScalarSpectralMeasure
import BookProof.Phi4.ChapterScalarResolventIntegral
import BookProof.Phi4.ChapterScalarSpectralPvm
import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Phi4.ChapterScalarMomentumRegularity
import BookProof.Phi4.ChapterScalarUnitaryTaylor
import BookProof.Phi4.ChapterScalarMomentumConstraint
import BookProof.Phi4.ChapterScalarOddGap
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Phi4.ChapterScalarInInFrg
import BookProof.Phi4.ChapterScalarInInFrgReg
import BookProof.Phi4.ChapterScalarInInFrgObservables
import BookProof.Phi4.ChapterScalarInInFrgLiveCert
import BookProof.Phi4.ChapterScalarInInFrgLiveMatrix
import BookProof.Phi4.ChapterScalarInInFrgLiveWindow
import BookProof.Phi4.ChapterScalarCrtCertificate
import BookProof.Phi4.ChapterScalarLiveCert
import BookProof.Phi4.ChapterScalarLiveMatrix
import BookProof.Phi4.ChapterScalarFourierIntegral
import BookProof.Phi4.ChapterScalarMomRankTwo
import BookProof.Phi4.ChapterScalarMomOrbit
import BookProof.Phi4.ChapterScalarPacketForm
import BookProof.Phi4.ChapterScalarPacketFamily
-- The exchange term of the packet family is symmetric but **not positive**: on the explicit state
-- `ψ = |2, 0⟩ − |0, 2⟩` the form of `T` is `−4` while `‖ψ‖² = 2`, so `T ψ = −2 ψ` and
-- `dΓ(B) + (λ/4) T` cannot inherit the Friedrichs extension of `dΓ(B)`.
import BookProof.Phi4.ChapterScalarExchangeNegativity
-- The fixed-total-number chain: the exchange form is unbounded below, not just non-positive.
-- On `ψ_m = |2m, 2m⟩ − |2m − 2, 2m + 2⟩` (total occupation `4m`) it equals `−2 chainCoef m`
-- with `chainCoef m ≥ m²`.
import BookProof.Phi4.ChapterScalarExchangeChain
import BookProof.Phi4.ChapterScalarOuter
import BookProof.Phi4.ChapterScalarEnergy
import BookProof.Phi4.ChapterScalarTwoSite
import BookProof.Phi4.ChapterScalarRankTwo
import BookProof.Phi4.ChapterScalarRankTwoOrbit
import BookProof.Phi4.ChapterScalarWindows
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Phi4.ChapterScalarPerturbation
import BookProof.Ns.ChapterNsReducedCoreEsa
-- `ChapterSmFullEnclosure` (2026-09-24c): the full Standard-Model one-particle Hamiltonian
-- `h_full = h_B ⊗ 1 + 1 ⊗ (smDirac + smYukawa)` on `L²(ℝ¹⁶³) ⊗̂ FermiFock n` (fixed Higgs
-- background in the Yukawa term), ESA on `polyGaussCore 163 ⊗ FermiFock n` (`smFull_h_esa`,
-- one-particle) and its enclosure `dΓ(h_full)` ESA on the finite-particle domain
-- (`smFull_dGamma_esa`).  `ChapterNsSymmetricSector`: the NS one-body generator `H_sp` ESA on
-- `polyGaussCore 6` (`spHam_esa`) and `dΓ(H_sp)` ESA on every symmetrized sector core and on the
-- bosonic Fock space (`nsSp_bosonic_core_esa`, `nsSp_bosonicFock_esa`, `nsSp_hbosonicFock_esa`).
import BookProof.Sm.ChapterSmFullEnclosure
import BookProof.Ns.ChapterNsSymmetricSector
-- `ChapterQgSymmetricSector` (2026-09-24c): the complete gauge-fixed QG Hamiltonian
-- `secHam W (qgFullModes g)` (full exponential wall, no Taylor, interaction terms), ESA on
-- `secCore` (`qgFull_esa_core_fl`), carried to the symmetrized sector cores and the bosonic Fock
-- space (`qgFull_bosonic_core_esa`, `qgFull_bosonicFock_esa`, `qgFull_hbosonicFock_esa`) and to
-- the enclosure `dΓ(h)` (`qgFull_dGamma_esa`).
import BookProof.Qg.ChapterQgSymmetricSector
-- `ChapterNsEnergySurjectivityObstruction` (2026-09-24c): the named hypothesis `hsurj` of
-- `NsKoopman.nsKoopman_esa_of_energy_comparison` (surjectivity of `N_E + 1` from the Gauss core)
-- is false for `d ≥ 1` (`not_nsEnergy_surjective`, via Baire: `countable_span_ne_top`,
-- `polyGaussCore_ne_top`); that theorem is vacuous as stated.
import BookProof.Ns.ChapterNsEnergySurjectivityObstruction
-- `ChapterQg3DCrossTermEsa` (2026-09-24d): the 84-coordinate gravity Hamiltonian **with** the
-- Weyl-ordered cross terms `½ 𝒮·E + ⅓ 𝒫·E` of the book's 3D density and an arbitrary real
-- quadratic bracket, at flat density `e = 1`: ESA on the Gauss–polynomial core
-- (`qg3DCross_esa`, general form `qgWithCoupling_esa`), with the trace cancellation
-- `bookCrossMat_eq_sym`.  The genuine `e`-dependence is not covered.
import BookProof.Qg.ChapterQg3DCrossTermEsa
-- `ChapterTensorKatoRellich` (2026-09-24d): Kato–Rellich for a product coupling `Σᵢ Vᵢ ⊗ Yᵢ` on a
-- tensor sum `A ⊗ 1 + 1 ⊗ B` with a finite-dimensional second factor and `A`-bounded `Vᵢ` of
-- relative bound `0` (`essentiallySelfAdjointOn_tensorSum_add_coupling`).
-- `ChapterSmYukawaCoupling` (2026-09-24d): the SM one-particle Hamiltonian with the
-- **operator-valued** Yukawa coupling `φ₀ ⊗ smYukawa M 1 + φ₁ ⊗ smYukawa M i` (a genuine
-- boson–fermion interaction), ESA for `λ > 0` (`smYukawa_h_esa`) and its enclosure
-- (`smYukawa_dGamma_esa`).
import BookProof.Toolbox.ChapterTensorKatoRellich
import BookProof.Sm.ChapterSmYukawaCoupling
-- `ChapterQg3DDensityEsa` (2026-09-24e): the 3D gravity Hamiltonian with its density
-- dependence restored — the `1/e` kinetic coefficient, the inverse tetrad `χ` in `𝒮` and `𝒫`,
-- and the `e` in front of the bracket — ESA for every real `e`, `χ`, bracket
-- (`qg3DDensity_esa`); the densitized form `y = √e`, `𝒮 = y𝒮̃` (`kinOf_absorption`,
-- `qg3DDensity_eq_densitized`, `qg3DDensitized_esa`, including `y = 0`); and the
-- background-fibred operator with density `det (bg i)` (`qgFibredDensity_esa`).  The operator
-- with `e` a function of the canonical tetrad coordinates is not covered.
import BookProof.Qg.ChapterQg3DDensityEsa
-- `ChapterNsLinearKoopmanEsa` (2026-09-24e): NS mainstream leg, redesigned — the Koopman
-- generator of every affine drift is a real quadratic Hamiltonian (`linKvnPoly_eq_fqPoly`), so it
-- is ESA with no comparison operator (`linKoopman_esa`); the mainstream `nsKoopmanOp S` of a
-- Stokes system (`nsKoopman_stokes_esa`) and the Oseen linearization at any point
-- (`oseenKoopman_esa`, `oseenDrift_eq`).  The nonlinear generator is not covered.
import BookProof.Ns.ChapterNsLinearKoopmanEsa
-- `ChapterL2TensorPowerUnitary` (2026-09-24e): the sector identification — for any σ-finite
-- measure, the completed tensor power `L²(μ)^{⊗̂n}` is unitarily `L²(μ^{⊗n})`
-- (`tensorPowUnitary`, pure-tensor formula `embPow_succ_tmul_ae`); with the relabelling
-- `(ℝ^d)ⁿ ≅ ℝ^{n·d}`, `L²(ℝ⁶)^{⊗̂n} ≅ L2d (n * 6)` (`nsParcelSectorUnitary`) and the Fock space
-- over `L²(ℝ⁶)` is `nsRedFockSpace` (`nsFockUnitary`).  Operator-level transport is proved in
-- `ChapterNsParcelTransport` on pure products of Gauss polynomials: the sector unitary maps
-- `sectorOp spHam` to `redHam` (`nsParcelSectorUnitary_sectorOp_purePow_pgLp`).
import BookProof.ChapterL2TensorPowerUnitary
import BookProof.Ns.ChapterNsParcelTransport
-- 2026-09-24f: Faris–Lavine on a core (`N + 1` with dense range; ESA of a positive `N` suffices)
-- and the nonlinear Navier–Stokes Koopman generator with the comparison `N = H_NS² + 1 + ‖u‖²`
-- (exact commutation relation `i[H_NS, N] = i[H_NS, E] = −2ν Σ λ u²`).  The Leray energy is a
-- polynomial Lyapunov function, so `N_NS` is unconditionally ESA in `ChapterNsSquareComparisonEsa`.
import BookProof.Toolbox.ChapterFarisLavineDenseCore
import BookProof.Ns.ChapterNsNonlinearFarisLavine
import BookProof.Ns.ChapterNsSquareComparisonEsa
-- Lagrangian Navier–Stokes: the incompressibility determinant `det(I + ∇ξ)` as a triple momentum
-- convolution (spatial derivatives as momenta), the volume penalty, the generic Koopman/Lyapunov
-- Faris–Lavine theorem, and its Lagrangian instance (ESA of `N_L = H_L² + E` is the explicit
-- remaining hypothesis).
import BookProof.Ns.ChapterNsLagrangianDetConvolution
import BookProof.ChapterKoopmanLyapunovFarisLavine
import BookProof.Ns.ChapterNsLagrangianDetFarisLavine
-- 2026-09-24h: the Lagrangian one-parcel Hamiltonian (`lagCan_esa`, unconditional) and the
-- Lagrangian Koopman generator (conditional on ESA of `N_L`) carried to the outer Fock space
-- via the second-quantization theorems `dGamma_essentiallySelfAdjointOn_of_esa` /
-- `bosonicFock_esa` / `fermionicFock_esa`.
import BookProof.Ns.ChapterNsLagrangianOuterFockEsa
-- 2026-09-25: ESA of the full (interacting) Lagrangian and Eulerian Navier–Stokes Hamiltonians
-- on the finite-parcel core, from `weylPoly_esa` (each parcel-number sector) and
-- `dsOp_essentiallySelfAdjointOn` (fibrewise gluing), plus uniqueness of the self-adjoint
-- realization.
import BookProof.Ns.ChapterNsFullLagrangianFockEsa
-- 2026-10-15b (CONSOLIDATED_PLAN.md, "closing the two open halves of the transformed-ESA
-- entry"): the real-shift lemma `essentiallySelfAdjointOn_add_const`; ODE-C.1 (momentum
-- `−i d/dw` ESA on the Schwartz core of the reciprocal chart); ODE-C.2/3 (the chart unitary
-- `W`, ESA of `W P W⁻¹ = x²p − ix` on `W(𝓢)`, Stone flow); NS-L-C.1/2 (constraint term,
-- completed-square comparison `N = h + ½|f|²`); NS-L-C.3 (`dΓ(N) + 1` ESA on `𝓕_fin(D)`);
-- QG-D-C.2/3 (assembled transfer at the half-density unitary; QG-D-C.1 stays a hypothesis).
import BookProof.ChapterEsaRealShift
import BookProof.ChapterMomentumChartEsa
import BookProof.Ode.ChapterOdeChartTransfer
import BookProof.Ns.ChapterNsComparisonEsa
import BookProof.ChapterLiftedComparisonEsa
import BookProof.Qg.ChapterQgAssembledTransfer
import BookProof.Qg.ChapterQgFlatContinuumEsa
import BookProof.Qg.ChapterQgAssembledFlatTransfer
import BookProof.Ns.ChapterNsLagrangianComparisonEsa
-- `ChapterNsGradDomCoercive` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §56): the Navier–Stokes half of
-- §54/§55's question, and it answers *positively* where QYM's did not.  §54 (ix) called the NS
-- half "the proof template rather than a proved counterexample"; that was wrong — the Lagrangian
-- energy `lagEnergy = 1 + ½|v|² + V_κ` already carries the coercive quadratic, so
-- `∂_{v_j} E = v_j` (`pderiv_vel_lagEnergy`) gives `∑ (∂_{v_j}E)² = ∑ v_j² ≤ 2E`
-- (`lagEnergy_vel_gradDom`) with `b = 0`, and the Lyapunov displacement block contributes
-- `2 · ½|ξ|²` exactly (`disp_grad_sum`).  The one remaining input is the volume penalty's own
-- estimate `VolDom A B` on `V_κ`, and `lagGradDom_of_volDom` reduces the whole potential to it with
-- `a = 2A + 3`, `b = 2B + 3`.  That input is not automatic: `not_gradDom_flatSextic` refutes `(xyz)²`
-- — non-negative of degree six — on the same `(t, 1/t, 1)` curve as §48's flat quartic, so
-- sixth-order flatness buys nothing over fourth-order flatness.  Nothing here certifies ESA of the
-- Lagrangian generator `N_L`, still the explicit hypothesis of
-- `lagKoopman_esa_of_comparison_esa`.
import BookProof.Ns.ChapterNsGradDomCoercive
-- `ChapterNsVolDomShear` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §61): `VolDom` refuted on the shear
-- family's normal form.  With `t` the shear amplitude and `ε` the transversal tilt, the penalty's
-- leading behaviour is `(ε t)²/2`, and `shear_grad_sq` is the exact law
-- `∑(∂V)² = V² · (4/t² + 4/ε²)` — the `4/ε²` the measurement saturates at, plus the `4/t²`
-- correction.  `not_volDom_shear` then shows no `A`, `B` dominate: on the family `(1/d, d)` the
-- potential is the constant `1/2` while the gradient grows like `1/d`.  The bridge from the model's
-- literal `volPot` to this normal form is the second-order expansion of §58.1 and is not formalized.
import BookProof.Ns.ChapterNsVolDomShear
-- `ChapterNsVolDomExpansion` (2026-11-13b, `SM_ESA_COMPLETION_PLAN` §63): the algebraic half of
-- that bridge.  For the indicator matrices `N = δ_{i0}δ_{j1}`, `B = δ_{i1}δ_{j0}` both squares
-- vanish, so `det(I + tN) = 1` at every amplitude and `det(I + tN + εB) = 1 − εt` exactly: the
-- residual has no `t²`, `ε²` or `O(ε²)` term, only the mixed one.  `normForm_grad_sq` proves the
-- ratio law for *every* amplitude constant `c`, so `not_volDom_normForm` refutes domination for
-- every nonzero multiple of the normal form (and `shearPot_eq_normForm` identifies §61's potential
-- as the `c = 1/2` one).  The passage from the model's `volPot` to `c(εt)²` — the Fourier
-- reconstruction of `det F − 1` — is still measurement, not proof.
import BookProof.Ns.ChapterNsVolDomExpansion
-- `ChapterNsVolDomMuRepair` (2026-11-13b, `SM_ESA_COMPLETION_PLAN` §64): gradient domination
-- *does* close for the deformation-norm repair `V_μ = ½(εt)² + (μ/2)(t² + ε²)`, with explicit
-- constants `muPot_dom : ∑(∂V_μ)² ≤ (5/μ + 1)·V_μ² + μ²`.  `muPot_no_hom_dom` shows the constant
-- `B = μ²` is necessary (no homogeneous bound holds), and `muPot_zero` records that the repair's
-- `μ = 0` member is exactly §61's potential — so this is a family-level closure of a **changed**
-- Lagrangian, not of the model's own penalty.
import BookProof.Ns.ChapterNsVolDomMuRepair
-- `ChapterNsVolDomReconstruction` (2026-11-13c, `SM_ESA_COMPLETION_PLAN` §66): the Fourier half of
-- that bridge, as far as it is algebraic.  `dft_orthogonal` is discrete orthogonality on an
-- `N`-point grid (`∑_{j<N} ω^{mj} = 0` unless `N ∣ m`, `dft_zero` for the zero mode) — no measure
-- theory, the grid is finite.  `volPot_of_single_mode` then carries a single-mode residual to the
-- constant: if `det F − 1` has no nonzero coefficient and zero coefficient `Λ`, the penalty is
-- `(κ/2)Λ²`; `volPot_of_shear_constant` specialises `Λ = c·ε·t`, so the `c` that
-- `not_volDom_normForm` refutes is the *measured* constant.  What is still not proved is the
-- assembly `(1/N)Σ_j |R(a_j)|² = Σ_q |R̂_q|²` — the spectrum is a hypothesis (`hspec`), not derived.
import BookProof.Ns.ChapterNsVolDomReconstruction
-- `ChapterNsVolDomMuLagrangian` (2026-11-13c, plan §67): §64's estimate fed back
-- into the Lagrangian, so `VolDom` is discharged rather than assumed.  In the shear coordinates
-- `W = 1 + ½(t² + ε²) + V_μ` (`lagMu`), and `lagGradDom_mu` proves `∑(∂_i W)² ≤ (2A+2)W² + (2B+2)`
-- with no hypothesis: the shear quadratic enters with coefficient `2` (`(x+d)² ≤ 2x² + 2d²`),
-- `Σ(∂V_μ)² ≤ A V_μ² + B` is §64's estimate, and `V_μ ≤ W`, `t²+ε² ≤ W²+1` come from `W ≥ 1`.
-- `muPot_dom_nonneg` supplies the non-negative constants that comparison needs.
import BookProof.Ns.ChapterNsVolDomMuLagrangian
-- 2026-10-30 (`softmodes.md` Phase 3, milestone 3): the solvable gapped reference operator.
-- `refEnergy` ports physlib's `eigenEnergy` (`∑ i, ωᵢ (nᵢ + ½)`, `ℏ = 1`, general `ω`) with
-- its strict monotonicity; `refGap = min_k ω_k`; `href_spectral_gap` is the form inequality
-- `ψ ⊥ Ω → ⟨ψ, H_ref ψ⟩ ≥ (μ₀ + Δ_ref)‖ψ‖²` on the Gauss–polynomial core, with the parity
-- variant `href_spectral_gap_of_parity`.  The Phase-4 comparison is not claimed.
import BookProof.ChapterReferenceGap
-- 2026-10-30 (`softmodes.md` Phase 4): the form-domination certificate and the gap it implies.
-- `FormDomination` packages `q ≥ c₁ q_ref − c₂‖·‖²` on the Gauss–polynomial core; `ground_bound`
-- and `excited_bound` give the two level bounds, whose difference is exactly `c₁ Δ_ref`
-- (`certified_separation`, `certified_gap_pos`).  The domination inequality itself for the
-- Yang–Mills form stays the open analytic input and is stated as such.
import BookProof.YangMillsFormDomination
-- 2026-10-31 (`softmodes.md` Phase 4, closure step): the `L²` closure of the Gauss–polynomial core.
-- `L2 d = ℓ²(Idx d, ℂ)` receives the core (`coreEmbed`) with `‖coreEmbed c‖² = coreNormSq c` and
-- dense range (`dense_range_coreEmbed`).  Every form of the chapter is diagonal, `diagonalForm f`,
-- and `closedForm f` is its closure: it extends the core form, is lower semicontinuous, and is the
-- supremum of the core forms of the truncations.  `formDomination_closed` carries a certificate on
-- the core to all of `L²` with the same constants, so the Phase-3/Phase-4 gaps hold on the closed
-- form without a core hypothesis (`closed_refGap`, `closed_degreeGap`, `closed_interactingGap`),
-- and the Yang–Mills form of record is covered too (`yangMillsForm_eq_diagonalForm`,
-- `yangMillsForm_closed`, `closed_yangMillsGap`).
import BookProof.YangMillsFormClosure
-- 2026-11-04 (`softmodes.md` Phases 1 and 4, the non-diagonal open items): Faris–Lavine for an
-- interaction that mixes multi-indices. `kernelForm K` is the kernel form on the core,
-- `abs_kernelForm_le_of_hs` bounds it by the Hilbert–Schmidt constant times the core norm
-- (two-index Cauchy–Schwarz, `kernelForm_sq_le`), and `farisLavine_domination` shows the sum
-- form `q' + qK` still dominates the reference form with ratio `(1 − a)c₁ > 0` when the
-- interaction is form bounded with relative bound `a < 1`. `hopping_farisLavine` instantiates it
-- with the matrix unit at `(m₀, n₀)` and keeps the ratio `c₁` unchanged, so the certified
-- separation survives the coupling; §4 gives the same constant as a bottom:
-- `sector_bottom_ge_interacting` shows that no sector of the core sees a bottom below `θ − σ`,
-- i.e. that eliminating directions cannot remove the weight the bottoms of Phases 2–5 bound
-- (`hopping_sector_bottom`: `σ = 1`). §5 lifts the interaction to `L²`: `closedKernelForm` is
-- the absolutely convergent weighted double series, `abs_closedKernelForm_le` bounds it by
-- `σ‖x‖²` on the whole space (Hölder with exponents 2, 2), `closedKernelForm_coreEmbed`
-- identifies it with `kernelForm` on the core, and `closed_diagonal_add_kernelForm_ge` /
-- `closed_sector_bottom_ge_interacting` are the bottom bounds on the form domain — so the
-- interaction is a bounded, hence continuous, perturbation of the closed diagonal form. §6
-- carries the ratio over as well: `closed_farisLavine_domination` is the `L²` comparison with
-- relative bound `a < 1` (ratio `(1 − a)c₁`), its finiteness hypothesis derived in
-- `closed_dom_of_scaled_symbol` from a symbolwise inequality. §7 measures the price of the
-- cut-off: `magCutoffKernel_hs_mass` bounds the magnetic ladder's Hilbert–Schmidt mass by `d² C
-- Λ^(d+1)`, i.e. a constant of order `Λ^{(d+1)/2}` — a power, not a uniform bound. §8 separates
-- the two halves: the relative bound `a` is uniform (`ladder_relative_bound_uniform`), the
-- additive constant is what grows. §9 instantiates §6's finiteness hypothesis with the concrete
-- magnetic symbol of `YangMillsMagneticQuartic` (`magSymbol`, `magnetic_closed_dom_of_scaled`);
-- `closed_dom_of_scaled_symbol_auto` shows that for a positive ratio it follows from the symbol
-- comparison. The continuum itself is formalized elsewhere (outer-Fock `dGamma`, and the
-- coincident-point product as the momentum convolution `samePointProduct_form_eq_momentum`);
-- what the coefficient model has is a diagonal magnetic slot, so the ladder is a model of the
-- coupling. §10 proves the sharp uniform bound at the cut-off, `‖q_K‖ ≤ ½Q + ½(ΣAᵢ²)‖x‖²` with
-- `Q(x) = Σₙ (Σᵢ(nᵢ+1))‖x n‖²` and **no `Λ` in the constants**: the ladder is a sum of
-- √(nᵢ+1)-weighted raises, each a partial isometry, so unit-weight AM–GM puts the occupation
-- piece on the form with ratio 1/2 and the shift piece is bounded by `Aᵢ²‖x‖²` because raising
-- is injective. On the momentum side `momentumCol_hs_mass` shows the transfer matrix preserves
-- the symbol's ℓ² mass (`∑_k∑_i ‖momentumCol V k i‖² = ∑_x ‖V x‖²`), so a position-space `σ`
-- reads on the momentum form (`momentumCol_samePointProduct_hs_mass`,
-- `samePointProduct_form_hs_bound`). On the BRST side the identification is not available and
-- the reason is proved: `gaugeReduce_extTorsionCoef` makes the reduced one-particle matrix
-- momentum-diagonal, so its off-diagonal block vanishes
-- (`gaugeReduce_extTorsionCoef_offDiag_eq_zero`) while the ladder moves one quantum between
-- modes.
import BookProof.YangMillsFormClosureNonDiagonal
import BookProof.YangMillsLadderTransport
import BookProof.YangMillsLadderOperator
import BookProof.YangMillsLadderL2
-- 2026-11-05: Kato–Rellich at relative bound `a < 1` **at form level**
-- (`BookProof.YangMillsFormKLMN`). §23 proves the KLMN theorem for diagonal forms: the form norm
-- is finite exactly on `formDom` (`formENN_ne_top_iff`), it is lower semicontinuous
-- (`formENN_le_of_tendsto`, `formTsum_lsc`), the sum form has the *unperturbed* form domain
-- whenever `|b n| ≤ a c n + β` with `a < 1` (`formDom_add_of_relativeBound`,
-- `formDom_of_relativeBound_add`), it is bounded below by `(1 − a)θ − β` on that domain
-- (`formSum_ge_formDom`), and it is the quadratic form of the self-adjoint `diagUnb (c + b)`
-- (`klmn`). §24 identifies the **reduced (transverse) sector's magnetic slot** with §22's
-- diagonal one: the sector is invariant under the diagonal operator
-- (`diagUnb_mem_reducedSector`), the barrier is the constant vacuum value there
-- (`yangMillsSymbol_on_sector`), and the gap `2` survives the restriction (`sector_gap`,
-- `sector_gap_pos`).
import BookProof.YangMillsFormKLMN
-- 2026-10-30 (`softmodes.md` Phase 2): Simon's transverse zero-point energy on the Cartan flat
-- directions.  `parallelDegree`/`perpDegree`/`rootCount` split the degree form into Cartan and
-- root parts; `zeroPoint g N = ½ g √(N + ½)` is the per-mode barrier, nonnegative, strictly
-- increasing and coercive (`zeroPoint_coercive`), so the valley is lifted
-- (`simon_valley_lifted`, and `simonEffective_coercive` for the `g²x²y²` model whose valley
-- `simonPotential_flat` is exactly flat).  `IsBarrierBound` is the §2.3 milestone inequality (the
-- remaining input); `formDomination_of_barrier` and `barrier_gap` turn it into the Phase-4
-- certificate and its `c₁ Δ_ref` separation.
import BookProof.YangMillsEffectiveBarrier

-- The identification of the magnetic energy form with the quartic `:N²:` form (`magComp`,
-- `magneticEnergyForm`, and the two-sided comparison with `quarticDegreeForm` up to the explicit
-- factor `card`), which carries `barrierBound_quartic` to `q_W` itself:
-- `barrierBound_yangMillsForm`, `yangMillsForm_certifiedGap`.
import BookProof.YangMillsMagneticQuartic
import BookProof.YangMillsFieldStrength

-- `F = ∂A + g[A,A]` for the Standard Model field strengths of record: the gluon
-- `smMagG` and the weak `smMagW` split into derivative and commutator parts
-- (`smMagG_eq_deriv_add`, `smMagW_eq_deriv_add`), each half is a symmetric multiplication
-- operator on the Gauss–polynomial core (`smDerivG_symmetricOn`, `smCommG_symmetricOn`, …),
-- the commutator part is `¼ ε_{ijk} g [A_j, A_k]` (`smCommG_eq_quarter_bracket`) and vanishes
-- on the commuting sector (`smCommG_eq_zero_of_symmetric`).
-- The S3 short-distance exclusion in finite-kernel form (`ChapterSmFreeModeExclusion`):
-- `shortNorm r = r^8 log²(1/r)` is the normalisation of a grade-8 label, `modeKernel` the external
-- `(1/2E) E^timeOrder num(p) exp(−rE)` at fixed momentum, and `not_eventuallyEq_wickSum` the
-- exclusion itself — a nonzero normalised limit of `F` is not eventually equal to any finite sum of
-- such modes.  Stated by a short-distance asymptotic, so it needs no OS Hamiltonian, and
-- finite-list only: it is not "excludes every generalized free field".
import BookProof.Sm.ChapterSmFreeModeExclusion

import BookProof.Sm.ChapterSmFieldStrengthSplit
-- `ChapterSmPhysicalReductionEsa` (2026-11-12, `SM_ESA_COMPLETION_PLAN` §44 / P5): the closure-
-- level parity reduction that `smNormalForm_parity` alone cannot give.  For a unitary involution of
-- a complex inner-product space, `evenSpace = ker (U − 1)` and `oddSpace = ker (U + 1)` are
-- orthogonal (`inner_eq_zero_of_mem_even_of_mem_odd`) and split every vector
-- (`evenPart_add_oddPart`); when the core `D` is `U`-invariant and the core operator commutes with
-- `U`, the deficiency space at `z` is trivial iff both sector deficiency problems are trivial
-- (`deficiencyTrivialAt_iff_sectors`), which is a statement about the closure, not the core.
-- Instantiated at the full matter normal form (`smNormalForm_esd_iff_parity_sectors`, no hypothesis
-- beyond `ParityGradedCoeffs`), with dense sector graph cores (`topologicalClosure_evenCore`,
-- `topologicalClosure_oddCore`).  Essential self-adjointness of the sector operators themselves is
-- *not* proved: it is P4's elliptic input (`PotSelfBound` / `FormDomainComparison`).
import BookProof.Sm.ChapterSmPhysicalReductionEsa
-- `ChapterSmBrstQuotient` (2026-11-12, `SM_ESA_COMPLETION_PLAN` §46): the algebra P5's physical
-- half needs, on top of §44's parity split.  Nilpotency puts the gauge orbit inside the closed
-- space (`gauge_le_ker`); with the charge symmetric for the charge form `kform η x y = ⟪x, ηy⟫`,
-- every exact vector is null against every closed vector (`kform_ghost_null`), so the charge form
-- is **well defined on the cohomology** (`kform_well_defined`); a unitary involution commuting with
-- the charge preserves both spaces (`U_mem_closed`, `U_mem_gauge`), the sectors are orthogonal for
-- the charge form too (`kform_eq_zero_of_mem_even_of_mem_odd`), the quadratic form splits
-- (`kform_quadForm_split`), and non-negativity is therefore sector-by-sector
-- (`kform_quadForm_nonneg`, `physicalPositivity_nonneg_of_sectors`).  The Kugo–Ojima condition
-- `PhysicalPositivity` (non-negative on the closed space, radical exactly the gauge orbit) is a
-- **named input here**; §47 derives it from quartet data, but the matter model's own quartet data
-- is not built, so no physical inner product is claimed.
-- `ChapterSmQuartet` (2026-11-12, `SM_ESA_COMPLETION_PLAN` §47): the Kugo–Ojima mechanism behind
-- §46's named input.  A `BrstQuartet Q` is the b-ghost `P` plus the physical projector `V` with
-- `Q P + P Q = 1 - V` and `V`'s range in `ker Q`; from it `V Q = 0` follows
-- (`quartet_physProj_comp_Q`), every closed vector splits as `x = Q (P x) + V x`
-- (`quartet_decompose`), the charge form sees only the physical part (`kform_quartet_reduce`), and
-- **`PhysicalPositivity` becomes a theorem** (`physicalPositivity_of_quartet`: the form is `‖V x‖²`
-- on the closed space, and its radical is the gauge orbit).  The parity split composes with it
-- (`kform_quartet_reduce_sectors`, `physicalPositivity_of_quartet_sectors`), which is the shape a
-- sector-by-sector attack takes.  `exQuartet`/`exPhysicalPositivity` is a non-vacuous
-- 2⊕1-dimensional instance (indefinite metric `σ₁` on the block, identity on the physical line;
-- the cohomology is non-trivial by `exE2_not_exact`), and `isBrst_smBrstCharge` links `IsBrst` to
-- `smBrstCharge_nilpotent`.  **The projector no longer has to be assumed** (§47.5):
-- `physProjOf Q P = 1 − (QP + PQ) + Q P²Q` is computed from the b-ghost alone, `bGhostOf Q P`
-- restores the anticommutator `1 − V`, and `quartetOfHomotopy` assembles the quartet from the
-- contraction identities `Q P Q = Q`, `P Q P = P` — so the physical input is one object (the
-- gauge-fixed b-ghost) rather than two.  `physicalPositivity_of_homotopy` is the no-ghost theorem
-- from it, `physProjOf_commute_parity`/`physProjOf_mem_even` give the ghost-parity-even sector (a
-- parity-even b-ghost gives a parity-even `V`), and `physicalPositivity_of_homotopy_sectors` is
-- positivity sector by sector.  `exP_exQ_exP_gives_V` shows the construction reproduces the model
-- projector `exV`.  §8 and `SM_ESA_COMPLETION_PLAN` §55 then build the SM's own quartet: every
-- endomorphism of a finite-dimensional space has a contracting homotopy
-- (`exists_contractingHomotopy`), so `smQuartet : BrstQuartet (smBrstCharge m T f3)` exists, with
-- `smBghost`/`smPhysProj` as its fields, and `smPhysicalPositivity_of_etaPhys` derives
-- `PhysicalPositivity` from the single metric hypothesis `hEtaPhys`.  §56 then characterises that
-- projector's range exactly — `range V = ker Q ⊓ ker P` (`range_physProjOf`), the closed states
-- killed by the b-ghost — and withdraws `hEtaPhys` in favour of positivity of the charge form on
-- that range (`physicalPositivity_of_quartet_on_range`, `smPhysicalPositivity_of_physForm`).  That
-- is still **not** a proof of SM positivity: the construction is choice-based (no b-ghost
-- formula, no mode pairing is exhibited), so nothing identifies the range with the transverse,
-- ghost-parity-even subspace, and the no-ghost estimate on it is the open input.
import BookProof.Sm.ChapterSmQuartet
-- `ChapterSmBghostFormula` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §57): the b-ghost of §8 with a
-- **formula** instead of a choice.  On `FermiFock (m + 12)` (finite-dimensional) set `P = (Ω ↾
-- (ker Ω)ᗮ)⁻¹ ∘ π_{range Ω}`: pair the exact states with their orthogonal preimages (`spineMap`,
-- `kerEquivOfBrst`, `canonicalHomotopy`).  Then `Q P = π_{range Q}` and `P Q = π_{(ker Q)ᗮ}`,
-- giving both contraction identities (`canonicalHomotopy_QSQ`/`_SQS`) and `ker P = (range Q)ᗮ`
-- (`ker_canonicalHomotopy`).  The projector built from it has the *proved* range `range V = ker Q
-- ⊓ (range Q)ᗮ` (`range_physProjOf_canonical`), and at the charge `range smPhysProjFormula =
-- closed (smBrstCharge m T f3) ⊓ (range (smBrstCharge m T f3))ᗮ` (`smPhysProjFormula_range`) — the
-- closed states orthogonal to the exact ones, i.e. the transverse half of the no-ghost theorem,
-- now identified rather than merely described.  Ghost parity is still not available (no ghost-
-- parity operator for `smBrstCharge`), and positivity of the charge form on that range is still
-- §56's input, so this is not yet **a proof of SM positivity**.
import BookProof.Sm.ChapterSmBghostFormula
-- `ChapterSmIndexGhostQuartet` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §57): the b-ghost built on
-- an **index-restricted** Euclidean space, which is the `EuclideanSpace` reformulation §47's
-- withdrawal said was needed.  The index set is `(Fin n × Bool) ⊕ Fin m` — ghost `(a, false)`,
-- antighost `(a, true)`, physical `inr j` — and the three maps are defined *by index* for every
-- `n, m`: `Q` shifts ghost → antighost, `P` shifts back, `η` swaps the pair and fixes the
-- physical modes.  All six hypotheses of `physicalPositivity_of_homotopy` are discharged —
-- nilpotency (`Q_nil`), the contractions (`QPQ`, `PQP`), Krein self-adjointness (`krein`), symmetry
-- (`symm`, from `Eta_inner`/`Eta_involutive`: the metric is an involutive isometry) and
-- `η (V y) = V y` (`eta_physProj`, which is exactly what the index restriction buys, since the
-- computed projector lands on the physical coordinates where `η` is the identity).  Hence
-- **`physicalPositivity` at every size**, with non-trivial cohomology (`physVec_not_exact`).  This
-- is not `smBrstCharge`: that charge lives on `FermiFock (m + 12)` and is known only as a
-- `Module.End`, so instantiating the model there still needs an inner product on the Fock space and
-- the identification of its twelve ghost modes with the index pattern.  The named input is now that
-- identification, not the quartet data.
import BookProof.Sm.ChapterSmIndexGhostQuartet
-- `ChapterSmIndexGhostSectors` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §59): the parity sectors, and
-- why the *global* sector hypotheses cannot hold.  `global_sectors_force_zero` proves that four
-- estimates — non-negativity and definiteness of the charge form on each parity sector of a unitary
-- involution — make the form positive definite on the whole space, whence a nilpotent self-adjoint
-- charge vanishes; `parity_globals_fail` witnesses it on the index model.  Read on the closed space
-- the hypotheses do hold for the ghost parity (`sector_hypotheses_closed`, assembled into
-- `kform_nonneg_closed`), which is the form `kform_quadForm_nonneg` consumes; the radical half still
-- needs `eta_physProj`, since an odd antighost has zero form.
import BookProof.Sm.ChapterSmIndexGhostSectors
-- `ChapterSmIndexGhostFock` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §60): the Fock side of that
-- identification.  `FermiFock n` *is* an `EuclideanSpace`, so §57's missing "inner product on the Fock
-- space" was not missing: `ghostVec_orthonormal` shows the twelve ghost occupation vectors are an
-- isometric copy of `EuclideanSpace ℂ (Fin 12)`, `ghostCre_vac` that the copy is the vacuum orbit of
-- `ghostCre`, and `ghost_pairing` that the model's `η` pairing is the Fock adjunction `b_a = (c^a)†`.
-- What is false is that `smBrstCharge` is that complex: it is a derivation.
import BookProof.Sm.ChapterSmIndexGhostFock
-- `ChapterSmIndexGhostDerivation` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §62): the b-ghost of the
-- *derivation* — the antighost sum `b = ∑_a β_a` — and what it contracts onto.  `bGhost_anticomm`
-- proves `{∑_a χ_a G^a, ∑_b β_b} = ∑_a G^a`: the anticommutator is the Gauss-law generator, not the
-- identity, so `bGhost_no_contraction` says a homotopy for the derivation exists only if the gauge
-- generators sum to `1`.  The index quartet of §57 is the `∑ G^a = 0` fibre
-- (`bGhost_anticomm_abelian`), which is why it is a comparison model rather than a subcomplex.  The
-- structure-constant half of the charge is not covered.
import BookProof.Sm.ChapterSmIndexGhostDerivation
-- `ChapterSmIndexGhostRemainder` (2026-11-13b, `SM_ESA_COMPLETION_PLAN` §65): that remainder,
-- computed.  Pushing one antighost through `χ_a χ_b` leaves *two* contraction channels
-- (`cubic_anticomm`), and antisymmetry makes them equal, so `{Q, b} = 2·∑(∑_y f_{yxe})χ_x β_e`
-- (`Q_anticomm_bGhost`) and `{Ω, b} = ∑_a G^a − ∑ (first-slot trace of f)·χ_x β_e`
-- (`brstCharge_anticomm_bGhost`).  The trace is *not* killed by antisymmetry
-- (`su2Trace_nonzero`: `su2Trace 1 0 = −1`), so `b` is not a homotopy for the full charge; when
-- the trace does vanish `b` anticommutes with the whole charge (`…_of_trace_zero`, `…_abelian`).
-- `smBrstCharge_def` is the definitional identification with `brstCharge`, and §6 of the module
-- *does* assert the SM-specialized corollary `smBrstCharge_anticomm_bGhost`: instantiating the
-- general theorem at `Module.End ℂ (FermiFock (m+12))`, `n = 12` does not terminate (an instance
-- diamond between `LinearMap.instAdd` and the `End`-ring, `whnf` timeout past 8M heartbeats), so
-- the computation is re-run in the concrete ring with `Q_anticomm_bGhost` and `bGhost_anticomm`
-- as inputs — same statement, no `sorry` and no `rfl`-through-unification.
import BookProof.Sm.ChapterSmIndexGhostRemainder
-- `ChapterSmReverseEllipticQuartic` (2026-11-12, `SM_ESA_COMPLETION_PLAN` §48): the reverse
-- estimate P4 asks for, proved **from one algebraic hypothesis** rather than from elliptic
-- regularity.  With `u = pgLp p`, `w = pgLp (W p)`, `k = pgLp (Δ_S p)`, `B = w + u`, `N = k + B`
-- one has `B = N − k`, so `‖B‖² = Re ⟪B,N⟫ − Re ⟪B,k⟫`; §23's weighted integration by parts
-- (`sm_weighted_kinetic_ibp`) evaluates `Re ⟪w,k⟫`, its weighted-Dirichlet half is non-negative
-- (`gaussInt_weighted_self_nonneg` against `smPotPoly_nonneg`), and what survives is the single
-- commutator term `∑_j Re ⟪(∂_j W) p, D_j p⟫`.  Cauchy–Schwarz plus Young turn that into
-- `(1 − 2|a|/(4η)) ‖B‖² ≤ ‖B‖ ‖N‖ + C_η ‖N‖²`, using only `∑_j ‖(∂_j W) p‖² ≤ a ‖W p‖² + b ‖p‖²`
-- (`GradDom`) together with `‖p‖ ≤ ‖N‖` and `∑_j ‖D_j p‖² ≤ ‖N‖²`.
-- `exists_potSelfBound_of_gradDom` is that argument, with an explicit `β`;
-- `sum_coreD_sq_le_shiftNorm_sq` is the Dirichlet half.
-- **`GradDom` is the residual input, and it is a condition on the polynomial alone**: it holds for
-- a coercive quartic (`gradDom_coercive_quartic`: `|∂₀W|² + |∂₁W|² = 16(x₀⁶ + x₁⁶)` for `X₀⁴ + X₁⁴`
-- is `≤ 16W² + 32`) and **fails for the flat one** (`not_gradDom_flat_quartic`: for `X₀²X₁²` no
-- `a, b` work, since on `(t, 1/t)` the gradient grows without bound while `W ≡ 1`).  P4 is now a
-- single algebraic question about `smPotPoly` — whose mixed terms can be flat in a coordinate
-- direction, the `X₀²X₁²` pattern — and `PotSelfBound` remains a hypothesis for the SM's own `W`.
import BookProof.Sm.ChapterSmReverseEllipticQuartic
-- `ChapterSmGradDomStructural` (2026-11-12, `SM_ESA_COMPLETION_PLAN` §49): §48 left `GradDom` open
-- for the SM with the flat `X₀²X₁²` pattern as the stated worry.  The worry is real — the gluon
-- quartic term `f^{abd}G^b_j G^d_k` is flat on `G = 0` — but it is not the obstruction, because `W`
-- also carries the coercive quadratic `∑_m q_m²` and every `∂_j Φ_r` is linear in the momentum
-- coordinates.  `wsSum`, `polyW_wsSum` and `polyW_pderiv_wsSum` record that shape, `GradBound` is
-- the per-form gradient hypothesis, and **`pointwise_dom_of_sq_sum`** turns it into
-- `∑_j (∂_j W)² ≤ (16|M| |ι| C + 8) W² + (8|M| |ι| C + 8)` — the structural reason the answer is
-- affirmative.  `gradDom_flat_plus_quadratic` is the model instance: `X₀²X₁² + X₀² + X₁²` obeys the
-- domination with `a = 40`, `b = 24`, whereas §48's `not_gradDom_flat_quartic` shows the bare
-- `X₀²X₁²` obeys it for no `a, b` at all.  One input remains and is named, not assumed: the
-- per-form `pderiv` table (that `pderiv j Φ_r` is linear for `j ∈ smS` and avoids the derivative
-- coordinates `smDG`/`smDW`/`smDB`/`smDPhi`, which no term of `W` controls).  Everything between
-- that table and `PotSelfBound` is now proved — `SmGradDomStructural` turns the table into the
-- pointwise bound and `SmGradDomTransfer` integrates it against the non-negative weight
-- `cpoly p * p` (`exists_potSelfBound_of_gradBound`).  §51 carries out the algebra of the table:
-- `linForm`, `polyW_linForm`, `sq_polyW_linForm_le` (Cauchy–Schwarz on a support `L ⊆ M`) and
-- `gradBound_of_linear` show that a support table `∂_j Φ_r = ∑_{i∈L} b_i x_i` with `L ⊆ smS`,
-- coefficients included, *is* the hypothesis.  §53 then supplies the table, and with it
-- `PotSelfBound` **is no longer a hypothesis**: see the `ChapterSmGradTable` block below.
-- The question whether the 49 flat directions refute the domination is answered **no**, with a
-- proved mechanism and a proved counterexample to the naive reading.
import BookProof.Sm.ChapterSmGradDomStructural
import BookProof.Sm.ChapterSmGradDomTransfer
-- `ChapterSmGradTable` (2026-11-13, `SM_ESA_COMPLETION_PLAN` §53): the per-form `pderiv` table, and
-- with it the discharge of P4's elliptic input.  Rather than compute 49 derivatives, every form is
-- recognised as a **normal form** — `Biform A T`, carrying its own coefficients: a constant, linear
-- atoms in `T`, bilinear atoms in `A` — with `Biform.pderiv_eq` reading the derivative off the data
-- (`∂_j Φ_r = ∑_v C (sqf j v + sqf v j) · X v` for `j ∈ A`, the linear part contributing nothing
-- because `A` and `T` are disjoint) and `sq_le` turning that into Cauchy–Schwarz.  The five families
-- (`biform_smMagG`/`_smMagW`/`_smMagB`/`_smCovD`/`_smWall`) are normal forms *by shape alone*: no
-- `levi`, `fabc`, `eabc`, `tgen` or `ygen` bookkeeping appears, and the constant in
-- `gradBound_smPhi` is the total squared coefficient, not a quoted number.  Consequently
-- **`exists_potSelfBound_sm`** gives `∃ β, PotSelfBound P c₀ β` for `0 ≤ c₀` with no hypothesis on
-- the forms.  What that does *not* give is P5's remaining physical input — §46/§47's quartet data
-- now exists for `smBrstCharge` (plan §55), but nothing identifies its projector's range with the
-- physical subspace, so `PhysicalPositivity` still rests on the metric hypothesis — nor any claim
-- about the joint model's dynamics.
-- `SM_ESA_COMPLETION_PLAN` §54 then uses that constant twice more.  Downstream it is made
-- non-negative (`exists_potSelfBound_sm_nonneg`, `PotSelfBound_mono`), which instantiates §19's `hpoly`
-- (`exists_kineticSum_bound_sm`) and §15's P2 relative bound (`exists_smNormalForm_norm_le`) at a `β`
-- that is no longer a hypothesis — the four inert `_`-prefixed §15 hypotheses that remain are carried,
-- not consumed, and are documented as such.  Across models, the machinery is dimension-generic and
-- applies to the QYM/NS forms, but the *conclusion is not*: `not_gradDom_weylFlat` proves that no
-- constants dominate the gradient of the QYM potential `weylPotPoly Φ = Σ_j Φ_j² + 1`
-- (`weylFlat_eq_weylPotPoly` identifies the instance with `YangMillsNonAbelianEsa`), because it lacks
-- the coercive quadratic `Σ_m q_m²` that makes `sq_le` pay off — §48's flat mechanism, at the model that
-- needs it.  So gradient domination is a theorem for the SM and false as stated for QYM/NS: the
-- reusable asset is the normal form, not the inequality.  §55 proves the converse that makes the
-- obstruction sharp — `weylCoercive Φ M = weylPotPoly Φ + Σ_{m∈M} X_m²` *is* `wsSum Φ M 1`
-- (`weylCoercive_eq_wsSum`), so the interference is entirely the missing term: the abelian chain
-- `gradDom_weylCoercive` reuses §49 verbatim, and at `X₀X₁` the constants are `40`, `24`
-- (`gradDom_weylCoercive_flat`, from `gradBound_weylFlat`).  §55 also records a *withdrawal*: the
-- attempt to build the SM's own b-ghost for the abelian ghost sector was not carried through — the
-- ghost-pairing metric commutes with the computed projector but does not *fix* its range, which is
-- what the no-ghost theorem needs — so P5's quartet data is still a named input, and nothing above
-- was upgraded on the strength of the attempt.
-- `ChapterSmSectorFormDomain` (2026-11-12,
-- `SM_ESA_COMPLETION_PLAN` §45): P4 asked for one parity sector, and the answer is that the sector
-- does not exist as a weakening.  `coupledParity` is diagonal on the outer occupation index
-- (`(coupledParity f).ofLp A = fockSign A • f.ofLp A`) and leaves the inner 163-coordinate factor
-- alone, so **every elementary tensor is a parity eigenvector** (`coupledParity_deltaFun`), the
-- inner test class sits inside each sector whole (`deltaFun_mem_evenSpace_iff`), and the coupled
-- tensor acts on it componentwise (`coupledOp_one_deltaFun`, `coupledOp_one_add_deltaFun`).  Hence
-- a relative bound on the even sector alone already yields the scalar bound
-- (`scalarBound_of_evenSectorBound`), and likewise on the odd sector
-- (`scalarBound_of_oddSectorBound`), while `sectorComparison_iff_formDomainComparison` shows §32's
-- named input read on any sector is literally the whole statement.  P4 therefore does not decompose
-- over the parity split: the elliptic input is one analytic problem, not two, and the split
-- localises the closure (§44), not the estimate.  Since §53 that input is *proved* at the
-- potential's own level (`exists_potSelfBound_sm`), so the sector argument no longer marks a gap —
-- it marks why no sector-local *derivation* could have closed it.

-- The Wilson plaquette interaction does not spoil the slice split of the lattice gauge
-- measure: the interaction is a nonnegative local potential, so the Gibbs density is a
-- positive multiple of the free kernel density and reflection positivity survives
-- (`wilson_reflectionPositive`).
import BookProof.ReflectionPositivity.WilsonLattice

-- The normalising constant of the lattice free field: the reference Gaussian integrals with
-- their explicit constants (`integral_exp_neg_mul_sqSum`, `…_layerSq`, `…_latticeSq`), the
-- sandwich `(m/2)‖φ‖² ≤ S ≤ (8n + m/2)‖φ‖²` (`latticeAction_ge_mass`, `latticeAction_le`),
-- `0 < Z < ∞` (`latticeGFFMass_pos`, `latticeGFFMass_lt_top`), the exact single-slice value
-- (`latticeGFFMass_zero`) and the probability measure `latticeGFFProbability` with
-- `isProbabilityMeasure_latticeGFFProbability`; normalising preserves reflection positivity.
import BookProof.ReflectionPositivity.GFFNormalization

-- The plaquette partition function and the normalised interacting measure: the density bounds
-- (`plaqDensity_le_two`, `wilsonAction_nonneg`, `wilsonAction_le`) squeeze the Boltzmann weight,
-- `exp(−(4β#P + M)) ≤ exp(−S) ≤ 1`, so `Z` is a multiple of the reference volume
-- (`wilsonMass_le`, `wilsonMass_ge`); against Lebesgue the mass diverges (`wilsonMass_eq_top`),
-- while for a normalised reference measure (Haar on the compact gauge group) `0 < Z ≤ 1` and
-- `wilsonProbability` is a probability measure, still reflection positive
-- (`isProbabilityMeasure_wilsonProbability`, `wilsonProbability_reflectionPositive`).
import BookProof.ReflectionPositivity.WilsonPartition

-- The effective-mass recursion along a chain of slices, and the closed form it produces for the
-- chain partition function: `chainZ_succ` (`Z_{N+1}(c) = (√(π/(1+c)))^{|S|} · Z_N(m/2 + δ(c))`),
-- `chainZ_closed`, and `chainZ_closed_half` (the `μ₀ = m/2`, `μ_{j+1} = m/2 + μ_j/(1 + μ_j)`
-- recursion).  The chain re-indexing is in place at the level of the action: `halfAction_split`,
-- `chainForm_chain` (a half-space is a chain with the reflection slice outermost) and
-- `latticeAction_chain` (the lattice action is the sum of the two chain forms) — and at the level
-- of the measures: `lintegral_fkKernel_eq_chainZ` identifies `∫⁻ z ∫⁻ y ρ(z) ν_z(y)` with
-- `chainZ m (m/2) n`.  The tridiagonal operator is built (`chainMatrix`); the block elimination
-- at its `1 × 1` corner (`det_corner_schur`) gives the peeling step `chainMatrix_succ_det`
-- (elimination *is* the effective-mass step), and iterating it gives the general determinant
-- identity `det K_N = ∏ j<N (1 + c_j) c_N` (`chainMatrix_det`), with `c_j = effMass m j` in
-- `chainMatrix_det_half`; combining it with `chainZ_closed_half` gives the textbook closed form
-- `Z_N = π^{(N+1)|S|/2}/(det K_N)^{|S|/2}` (`chainZ_closed_det`).  The whole `2n+1`-slice lattice
-- is put in that chain form: `foldChainEquiv` (measure preserving,
-- `volume_preserving_foldChainEquiv`) with the mass sum `sum_foldChain_sqSum` and the link sum
-- `sum_foldChain_diffSq`, hence `latticeAction_eq_chainForm` and
-- `latticeGFFMass m n = chainZ m (m/2) (2n)` (`latticeGFFMass_eq_chainZ`) — the free-field
-- partition function in closed form.
import BookProof.ReflectionPositivity.ChainPartition

-- The plaquette past/invariant/future classification, derived from an explicit lattice of links
-- (`WilsonLinkLattice`): sites, oriented links (`Link.ofStep`), plaquettes with their four corners
-- and their four links attached (`link0`-`link3`, `link_targets`, `link_endpoints_mem`, the square
-- closing at `stepSite_c01`), the time support `{t, t+1}` of a plaquette (`timeSet_subset`), the
-- covering and partition theorems (`plaq_cover`, `plaq_classification`), the reflection swapping
-- past and future (`theta_involutive`, `time_theta`, `pastSide_image_iff`), the holonomy built from
-- the four links (`Plaquette.holonomy`, unitary for unitary links, its weight independent of the
-- orientation of the square) and the split of the resulting action into past + future − invariant
-- (`wilsonLatticeAction_split`).  The holonomy *is* transported across the reflection in the
-- spatial case: `Plaquette.reflectS` with the four link identities
-- `reflectS_link0`-`reflectS_link3`, hence `holonomy_reflectS` (`U_θ h_θp = U_p⁻¹`) and
-- `trace_holonomy_reflectS`.  Recorded gap: the
-- two temporal cases, where the time step reverses and the reflected holonomy is only a cyclic
-- rotation of the inverse.
import BookProof.ReflectionPositivity.WilsonLinkLattice

-- The past-class Wilson weight as a concrete, measurable half-space observable
-- (`WilsonPastClass`): the reflected plaquette's time support is the reflected one
-- (`timeSet_reflectPlaq`), so for the middle reflection plane `L = 2M+1` the reflection carries
-- the past side onto the future side (`IsPastSide_reflectPlaq`) and preserves the invariant
-- slice (`IsInvariant_reflectPlaq`). With the trace identity this gives the **reflection
-- identity for the concrete past-class weight** `pastSideWeight β N (reflectConfig U) M =
-- futureSideWeight β N U M`, its future and invariant companions, and — assembled through
-- `wilsonLatticeAction_split` — the invariance of the action as an identity between the three
-- class sums (`wilsonLatticeAction_reflectConfig_of_split`). On the measurable side: the entries
-- of `A ↦ A⁻¹` from determinant and adjugate (`measurable_of_inv_apply`), the past-class
-- holonomy entrywise (`measurable_pastHolonomy_apply`, avoiding any measurable structure on
-- `Matrix`), and the past-class sum as a measurable function of the past half-space and boundary
-- data alone (`pastSideObservable`, `measurable_pastSideObservable`,
-- `pastSideWeight_eq_observable_of_eq`) — the `hmeas` input of `wilson_reflectionPositive`.
import BookProof.ReflectionPositivity.WilsonPastClass

-- The reference measure on the half-space configuration space, instantiated as Haar measure
-- (`HaarReference`): the normalised Haar probability measure of a compact gauge group
-- (`haarProb`, `haarProb_univ`), its pushforward to one link variable under a measurable matrix
-- representation (`haarLinkMeasure`, with `haarLinkMeasure_ae` for properties that hold on the
-- image), and the product measures on the past half-space and on the reflection slice
-- (`pastHaarMeasure`, `boundHaarMeasure`) — probability measures, so the `SFinite`/finiteness
-- hypotheses of the Feynman–Kac theory are instances, not obligations.  The kernel Feynman–Kac
-- measure is re-derived against *explicit* reference measures (`fkRefMeasure`,
-- `fkRef_integral_eq`, `fkRef_reflectionPositive`), since `fkKernelMeasure` is tied to `volume`.
-- On the concrete theory: the Wilson density factorises into boundary and half-space weights
-- (`fkKernelDensity_haar`, `density_haar`), the Haar-referenced lattice gauge measure is
-- `ρ ⊗ ν_z ⊗ ν_z` (`haarGibbsMeasure`, `haarGibbsMeasure_eq`), and it is reflection positive
-- (`haarWilson_reflectionPositive`).
import BookProof.ReflectionPositivity.HaarReference

-- The reflected-gap certificate takes its spectral-separation input as a hypothesis.  The
-- layer that shrinks that input to a form bound on the complement of the certified
-- eigenvector: `SpectralSplitting.mapsTo_orthogonal`, `complementProjection_commutes`,
-- `eq_smul_eigenProjection_add_deflated`, `deflated_re_inner_ge`.
import BookProof.Sirk.ChapterSpectralSplitting

-- The `OSReconstruction` half-space chain (`cftproof.md`, E3 and C2/C3): the banded chain
-- covariance and its row norms (`HalfSpaceChainBandCovariance`, `HalfSpaceChainBandHSNorm`,
-- `HalfSpaceChainBandReflectionPositivity`), the covariance of the shared-shift state
-- (`HalfSpaceCovStateCovariance`), the infinite-volume banded covariance and the free-field
-- state on it (`HalfSpaceInfiniteBandedCovariance`, `HalfSpaceInfiniteVolumeGaussian`,
-- `HalfSpaceInfiniteVolumePositivity`), the transfer step as a one-sided discrete semigroup with
-- its two-point flow form (`HalfSpaceDiscreteSemigroup`, `HalfSpaceFlowMatrixElement`), the
-- exponential `e^{-τH}` on the half-space carrier and the multipliers it is read through
-- (`HalfSpaceExponential`, `HalfSpaceExpIdentification`, `HalfSpaceMultiplierAdjoint`,
-- `HalfSpaceUnboundedExp`), the concrete lattice translation and the shift semigroup built on it
-- (`HalfSpaceLatticeTranslation`, `HalfSpaceLatticeShiftSemigroup`), the split of the half-space
-- lattice into its two halves (`ReflectionPositivity.HalfSpaceSplit`), and the interacting
-- half-space inequality itself (`HalfSpaceInteractingReflectionPositivity`, C2/E3).
import BookProof.OSReconstruction.HalfSpaceChainBandCovariance
import BookProof.OSReconstruction.HalfSpaceChainBandHSNorm
import BookProof.OSReconstruction.HalfSpaceChainBandReflectionPositivity
import BookProof.OSReconstruction.HalfSpaceCovStateCovariance
import BookProof.OSReconstruction.HalfSpaceDiscreteSemigroup
import BookProof.OSReconstruction.HalfSpaceExpIdentification
import BookProof.OSReconstruction.HalfSpaceExponential
import BookProof.OSReconstruction.HalfSpaceFlowMatrixElement
import BookProof.OSReconstruction.HalfSpaceInfiniteBandedCovariance
import BookProof.OSReconstruction.HalfSpaceInfiniteVolumeGaussian
import BookProof.OSReconstruction.HalfSpaceInfiniteVolumePositivity
import BookProof.OSReconstruction.HalfSpaceInteractingReflectionPositivity
import BookProof.OSReconstruction.HalfSpaceLatticeShiftSemigroup
import BookProof.OSReconstruction.HalfSpaceLatticeTranslation
import BookProof.OSReconstruction.HalfSpaceMultiplierAdjoint
import BookProof.OSReconstruction.HalfSpaceUnboundedExp
import BookProof.ReflectionPositivity.HalfSpaceSplit

-- The Standard-Model chapters no earlier chapter imported: the graded multiplication table of the
-- algebra (`ChapterSmGradTable`) and the sector form domain (`ChapterSmSectorFormDomain`).
import BookProof.Sm.ChapterSmGradTable
import BookProof.Sm.ChapterSmSectorFormDomain

-- The Ultrafinitist Solovay–Mehler–Kopperman (`U-SMK`) theory: strictly finite dyadic
-- Krawtchouk–Mehler tail, bounded deformed CCR resolving Wintner–Wielandt, resource-accounting
-- tensor product (no Hilbert's Hotel), polynomial-time rational Gram decidability,
-- Mehler-damped effect logic resolving the Sorites and Parikh bounds, and ultrafinitist SIRK.
import BookProof.Ultrafinitism.ChapterKrawtchoukTail
import BookProof.Ultrafinitism.ChapterDeformedCCR
import BookProof.Ultrafinitism.ChapterGegenbauerCCR
import BookProof.Ultrafinitism.ChapterUltrafinitistTensor
import BookProof.Ultrafinitism.ChapterMehlerFeasibility
import BookProof.Ultrafinitism.ChapterGramPolyDecision
import BookProof.Ultrafinitism.ChapterUltrafinitistSirk
import BookProof.Sirk.ChapterSirkCrtPrecision
import BookProof.Ultrafinitism.ChapterKoppermanBridge
import BookProof.Ultrafinitism.ChapterHorizonPhaseDiagram
import BookProof.Ultrafinitism.ChapterUltraQuerySeparation
import BookProof.Ultrafinitism.ChapterUltraL2VsLinf
import BookProof.Ultrafinitism.ChapterUltraGeometricTruth
import BookProof.Ultrafinitism.ChapterUltraExplicitLowerBounds
import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.Sm.ChapterSmMomCont
import BookProof.Sm.ChapterSmMomContFullEsa
import BookProof.Sm.ChapterSmGradedFockEsa
import BookProof.Sm.ChapterSmExistenceUniqueness
import BookProof.Sm.ChapterSmWeylGaugeSinglet
import BookProof.Sm.ChapterQcdWeylBrstDensity
import BookProof.Sm.ChapterEwWeylBrstDensity
import BookProof.Sm.ChapterSm1GenWeylBrstDensity
import BookProof.Ns.ChapterNsCompressibleLagrangian
import BookProof.Qg.ChapterQgMomCont
import BookProof.Qg.ChapterQgScalaronExcitationGap
import BookProof.Sirk.ChapterUnifiedSirkPerturbation
import BookProof.Ns.ChapterNsLiveCert
