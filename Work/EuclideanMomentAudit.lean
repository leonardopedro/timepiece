/-
Axiom audit for `BookProof.OSReconstruction.EuclideanMomentHierarchy` (C2, first slice).

The module builds the regulated Euclidean moment hierarchy for a bounded generator on a
complete complex Hilbert space: `e^{-tK}` and its semigroup law, ordered words and their
extension convention, the empty-word normalization, two-point positivity at coincident times,
and a free one-mode regulator whose moment is a strictly positive, genuinely time-dependent
scalar.  It also covers the C3a coarse-graining step of a reference Gaussian, where the coarse
density is `E[|Psi|² | G]` rather than `|E[Psi | G]|²`, and the chain that applies that step
twice, together with the C3b covariance and activity estimates proved for it, and finally the
`n`-step chain of `GaussianChainScales`, whose accumulated covariance is bounded uniformly in
the number of scales.  Every declaration below must rest on `propext`, `Classical.choice`,
`Quot.sound` only.

Run with the project toolchain: `lake build Work.EuclideanMomentAudit`.
-/
import BookProof.OSReconstruction.EuclideanMomentHierarchy
import BookProof.OSReconstruction.ChapterRestFrameMassGapOS
import BookProof.OSReconstruction.EuclideanMehlerCalibration
import BookProof.OSReconstruction.GaussianBlockCoarseDensity
import BookProof.OSReconstruction.GaussianChainScales
import BookProof.OSReconstruction.ChapterTrotterProduct
import BookProof.OSReconstruction.ChapterTrotterStrong
import BookProof.OSReconstruction.ChapterStrangWeightedSliceRP
import BookProof.OSReconstruction.HalfSpaceInteractingReflectionPositivity
import BookProof.OSReconstruction.ChapterPathMeasureMarginal
import BookProof.OSReconstruction.ChapterPathMeasureTupleLimit
import BookProof.OSReconstruction.ChapterPathMeasureContinuum
import BookProof.OSReconstruction.ChapterPathMeasureDyadic
import BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure
import BookProof.OSReconstruction.ChapterStrangTransfer
import BookProof.OSReconstruction.ChapterFiniteNOS
import BookProof.RoadmapAudit.AxiomAudit

open BookProof.OSReconstruction BookProof.TrotterProduct
open BookProof.TrotterStrong BookProof.StrangWeightedSliceRP
open BookProof.PathMeasureMarginal
open BookProof.PathMeasureTupleLimit
open BookProof.PathMeasureContinuum
open BookProof.PathMeasureDyadic
open BookProof.WeightedPositivePathMeasure
open BookProof.StrangTransfer
open BookProof.FiniteNOS

#audit_axioms euclidEvol_zero
#audit_axioms commute_euclidEvol
#audit_axioms euclidEvol_add
#audit_axioms euclidWord_append
#audit_axioms euclidMoment_nil
#audit_axioms euclidMoment_one_nil
#audit_axioms euclidMoment_zero_adjoint
#audit_axioms euclidMoment_zero_adjoint_re_nonneg
#audit_axioms euclidEvol_scalarK
#audit_axioms euclidMoment_scalarK
#audit_axioms euclidMoment_scalarK_re_pos
#audit_axioms scalarMoment_ne_one
#audit_axioms twoPoint_eq
#audit_axioms twoPoint_zero
#audit_axioms twoPoint_adjoint_zero
#audit_axioms euclidMoment_adjoint_pair
#audit_axioms inner_euclidEvol_selfAdjoint
#audit_axioms euclidEvol_isSelfAdjoint
#audit_axioms euclidMoment_adjoint_eq_inner
#audit_axioms reflectedForm_eq_inner
#audit_axioms reflectedForm_re_nonneg
#audit_axioms twoPoint_reflected_eq_normSq
#audit_axioms twoPoint_reflected_re_nonneg
#audit_axioms scalarK_isSelfAdjoint
#audit_axioms reflectedForm_scalarK_re_nonneg

/-! ## Complex-time analyticity (EF4 OS0 input) -/

#audit_axioms euclidEvolC
#audit_axioms euclidEvolC_ofReal
#audit_axioms analyticAt_euclidEvolC
#audit_axioms continuous_euclidEvolC
#audit_axioms continuous_euclidEvol
#audit_axioms euclidWordC
#audit_axioms euclidMomentC
#audit_axioms toComplexWord
#audit_axioms euclidWordC_toComplexWord
#audit_axioms euclidMomentC_toComplexWord
#audit_axioms analyticAt_euclidWordC_const
#audit_axioms analyticAt_euclidWordC_cons
#audit_axioms analyticAt_euclidMomentC_cons
#audit_axioms continuous_euclidWordC_cons
#audit_axioms continuous_euclidMomentC_cons
#audit_axioms continuous_euclidMoment_cons
#audit_axioms analyticAt_euclidMomentC_append_cons
#audit_axioms continuous_euclidMomentC_append_cons
#audit_axioms continuous_euclidMoment_append_cons
#audit_axioms analyticAt_euclidWordC_append_cons
#audit_axioms continuous_euclidWordC_append_cons
#audit_axioms continuous_euclidWord_cons
#audit_axioms continuous_euclidWord_append_cons
#audit_axioms weightedReflectedVector
#audit_axioms reflectedGram
#audit_axioms reflectedGram_eq_inner
#audit_axioms reflectedGram_re_eq_normSq
#audit_axioms reflectedGram_re_nonneg
#audit_axioms reflectedGramPair
#audit_axioms reflectedGramPair_eq_inner
#audit_axioms reflectedGramPair_conj_swap
#audit_axioms reflectedGramPair_cauchy_schwarz
#audit_axioms euclidWordC_append
#audit_axioms exp_apply_eq_self_of_map_zero
#audit_axioms euclidEvol_apply_eq_self_of_map_zero
#audit_axioms euclidEvolC_apply_eq_self_of_map_zero
#audit_axioms euclidMoment_append_zero_eigenvector_eq
#audit_axioms euclidMomentC_append_zero_eigenvector_eq
#audit_axioms conj_euclidMoment_eq_adjoint_reverse
#audit_axioms conj_euclidMoment_selfAdjoint_eq_swap
#audit_axioms conj_euclidMoment_selfAdjoint_pair
#audit_axioms adjointReverseParts
#audit_axioms euclidWord_eq_mul_one
#audit_axioms euclidWord_cons_eq
#audit_axioms adjoint_euclidWord
#audit_axioms conj_euclidMoment_eq_adjoint_reverse_word
#audit_axioms HasSemigroupGap
#audit_axioms inner_orthogonal_projection_eq_zero
#audit_axioms twoPoint_decompose_product
#audit_axioms twoPoint_cluster_bound
#audit_axioms twoPoint_tendsto_product
#audit_axioms euclidWord_mul_left
#audit_axioms euclidMoment_split_gap
#audit_axioms euclidMoment_split_gap_bound
#audit_axioms euclidMoment_tendsto_split_gap
#audit_axioms IsUnitaryOp
#audit_axioms inner_fixed_left_of_unitary
#audit_axioms wordPhase
#audit_axioms euclidWord_intertwine
#audit_axioms euclidMoment_intertwine
#audit_axioms euclidMoment_eq_zero_of_phase_ne_one

/-! ## Concrete two-site bounded-generator translation model -/

#audit_axioms finiteTransSwapL
#audit_axioms finiteTransSwap
#audit_axioms finiteTransSwap_apply
#audit_axioms finiteTransSwap_invol
#audit_axioms finiteTransSwap_unitary
#audit_axioms finiteTransOmega
#audit_axioms finiteTransOmega_apply
#audit_axioms finiteTransSwap_omega
#audit_axioms finiteTransDiagL
#audit_axioms finiteTransDiag
#audit_axioms finiteTransDiag_apply
#audit_axioms finiteTransSwap_diag_phase
#audit_axioms finiteTransK
#audit_axioms finiteTransK_omega
#audit_axioms finiteTransK_comm_swap
#audit_axioms euclidEvol_comm_of_commute
#audit_axioms exp_apply_eq_smul_of_apply_eq_smul
#audit_axioms finiteTransK_apply_of_inner_zero
#audit_axioms finiteTransEvol_apply_of_inner_zero
#audit_axioms finiteTransK_gap
#audit_axioms finiteTransNegPhase
#audit_axioms finiteTransInner_self
#audit_axioms finiteTransMoment_phase_not_one
#audit_axioms finiteTransMoment_invariant_eq

/-! ## The moment hierarchy's definitions

The definitions the theorems are about, audited for the same reason: a definition that pulled in an
axiom would poison every statement below without appearing in any of their reports.
-/

#audit_axioms euclidEvol
#audit_axioms euclidWord
#audit_axioms euclidMoment
#audit_axioms scalarK
#audit_axioms twoPoint
#audit_axioms twoPoint_eq_euclidMoment
#audit_axioms ofReal_sq_re
#audit_axioms ofReal_sq_re_nonneg
#audit_axioms reflectedVector
#audit_axioms reflectedPair
#audit_axioms reflectedForm
#audit_axioms familyVector
#audit_axioms familyVectorLM
#audit_axioms familyPair
#audit_axioms familyForm
#audit_axioms toInsertions

/-! ## The reflected form as a positive semidefinite form -/

#audit_axioms reflectedPair_self
#audit_axioms reflectedPair_eq_inner
#audit_axioms reflectedPair_conj_swap
#audit_axioms reflectedForm_re_eq_normSq
#audit_axioms reflectedForm_eq_zero_iff
#audit_axioms reflectedPair_eq_zero_of_null
#audit_axioms reflectedPair_cauchy_schwarz
#audit_axioms twoPoint_cauchy_schwarz

/-! ## The pre-Hilbert space of the reconstruction -/

#audit_axioms familyVector_add
#audit_axioms familyVector_smul
#audit_axioms familyPair_eq_reflectedPair
#audit_axioms familyPair_add_left
#audit_axioms familyPair_add_right
#audit_axioms familyForm_eq_normSq
#audit_axioms familyForm_re_nonneg
#audit_axioms familyForm_eq_zero_iff
#audit_axioms familyPair_eq_zero_of_null
#audit_axioms familyPair_congr_left
#audit_axioms familyForm_sub_re_eq_dist_sq
#audit_axioms familyPair_cauchy_schwarz
#audit_axioms reflected_reconstruction

/-! ## The C1 calibration -/

#audit_axioms euclidMoment_scalarK_sqrt
#audit_axioms euclidMoment_scalarK_sqrt_zero
#audit_axioms sliceCross_eq_shiftVariance
#audit_axioms sliceDiagonal_eq_shiftVariance_add_noiseVariance
#audit_axioms sliceDiagonal_pos
#audit_axioms sliceCross_pos
#audit_axioms sliceCross_lt_sliceDiagonal
#audit_axioms free_regulator_reproduces_slice_covariance
#audit_axioms free_regulator_twoPoint_reflected_re_nonneg

/-! ## The reference flow's definitions -/

#audit_axioms shellLaw
#audit_axioms shellDensity
#audit_axioms streamField
#audit_axioms streamCovariance

/-! ## The block coarse-graining definitions

The objects the C3a/C3b theorems are about: the block step, the unit law it averages against, the
block law and its densities.  Audited with the rest so that a definition importing an axiom cannot
hide behind the theorems' reports.
-/

#audit_axioms blockUnit
#audit_axioms blockStep
#audit_axioms blockIntegral
#audit_axioms blockField
#audit_axioms blockLaw
#audit_axioms naiveDensity
#audit_axioms coarseDensity
#audit_axioms blockNaiveChainDensity
#audit_axioms blockChainDensity
#audit_axioms blockChainField
#audit_axioms blockChainLaw
#audit_axioms blockChainCovariance
#audit_axioms blockActivityNorm
#audit_axioms blockChainActivityNorm

/-! ## C3a: the exact coarse-graining step -/

#audit_axioms integral_blockIntegral
#audit_axioms blockIntegral_const
#audit_axioms blockIntegral_add
#audit_axioms blockIntegral_nonneg
#audit_axioms blockIntegral_exterior
#audit_axioms blockIntegral_mul_exterior
#audit_axioms integral_id_blockUnit
#audit_axioms integral_sq_blockUnit
#audit_axioms integral_fst_blockLaw
#audit_axioms integral_fst_sq_blockLaw
#audit_axioms integral_fst_mul_snd_blockLaw
#audit_axioms integral_snd_sq_blockLaw
#audit_axioms blockIntegral_blockField
#audit_axioms blockIntegral_blockField_sq
#audit_axioms coarseDensity_eq_naiveDensity_add
#audit_axioms coarseDensity_ne_naiveDensity
#audit_axioms integral_blockField_sq
#audit_axioms integral_naiveDensity
#audit_axioms integral_naiveDensity_add_one
#audit_axioms integral_coarseDensity_eq_integral_blockField_sq
#audit_axioms variance_decomposition

/-! ## C3a/C3b: the two-step chain, its covariance bound and the activity norm -/

#audit_axioms integral_blockChainDensity
#audit_axioms blockChainDensity_const
#audit_axioms blockChainDensity_nonneg
#audit_axioms blockChainDensity_add
#audit_axioms blockChainDensity_exterior
#audit_axioms blockStep_blockChainField
#audit_axioms blockChainDensity_blockChainField
#audit_axioms blockChainDensity_blockChainField_independent
#audit_axioms integral_sq_add_blockUnit
#audit_axioms blockIntegral_sq_add
#audit_axioms blockStep_blockChainField_sq
#audit_axioms integral_sq_affine_blockUnit
#audit_axioms blockChainDensity_blockChainField_sq
#audit_axioms blockChainDensity_eq_naive_add
#audit_axioms blockChainCovariance_eq
#audit_axioms blockChainCovariance_independent_of_background
#audit_axioms blockChainCovariance_small_field
#audit_axioms integral_abs_partialIntegral_le
#audit_axioms integral_abs_blockIntegral_le
#audit_axioms integral_abs_blockChainDensity_le
#audit_axioms blockChainDensity_eq_iterated

/-! ## The interacting half-space inequality (C2 / E3) -/

#audit_axioms intWeight
#audit_axioms measurable_intWeight
#audit_axioms intState
#audit_axioms intState_univ
#audit_axioms intState_reflectionPositive
#audit_axioms intState_expectation_re_nonneg

/-! ## The interaction as a convergent expansion (C2 / E3) -/

#audit_axioms intStateSum
#audit_axioms intStateSum_univ
#audit_axioms intStateSum_reflectionPositive
#audit_axioms covState_reflectionPositive_of_integrable
#audit_axioms measurePreserving_covMarginal_left
#audit_axioms measurePreserving_covMarginal_right
#audit_axioms covState_reflectionPositive_of_memLp
#audit_axioms intState_reflectionPositive_of_integrable
#audit_axioms intState_reflectionPositive_of_memLp
#audit_axioms memLp_shift_mul_of_bound
#audit_axioms intState_reflectionPositive_of_memLp_of_bounded
#audit_axioms memLp_shift_mul_of_memLp
#audit_axioms intState_reflectionPositive_of_memLp_unbounded
#audit_axioms generalWeight_pos
#audit_axioms generalWeight_swap
#audit_axioms generalWeight_osForm
#audit_axioms not_reflectionPositive_of_generalWeight
#audit_axioms productState_reflectionPositive

/-! ## C3c at reference scale: the totals and the large-field complement -/

#audit_axioms integral_blockNaiveChainDensity
#audit_axioms integral_blockChainDensity_sq
#audit_axioms integral_blockChainDensity_eq_integral_naive_add
#audit_axioms blockNaiveChainDensity_zero_background
#audit_axioms blockChainDensity_sq_zero_background
#audit_axioms blockChainCovariance_le_coupling_sq
#audit_axioms blockChainCovariance_le_mul_density

/-! ## C3d, first slice: the step iterated through arbitrarily many scales -/

#audit_axioms shellDensity_succ
#audit_axioms streamField_succ
#audit_axioms streamField_cons
#audit_axioms streamCovariance_succ
#audit_axioms integral_quadratic_blockUnit
#audit_axioms shellDensity_quadratic
#audit_axioms shellDensity_streamField
#audit_axioms shellDensity_streamField_sq
#audit_axioms shellDensity_streamField_covariance
#audit_axioms streamCovariance_nonneg
#audit_axioms sum_range_pow_succ
#audit_axioms streamCovariance_closed_form
#audit_axioms streamCovariance_le_card
#audit_axioms streamCovariance_le_inv
#audit_axioms integral_shellDensity_streamField_sq
#audit_axioms integral_shellLaw_cons

/-! ## C3d, second slice: the fixed point of the reference flow -/

#audit_axioms streamCovariance_inv_sub
#audit_axioms streamCovariance_lt_inv
#audit_axioms tendsto_streamCovariance
#audit_axioms tendsto_integral_shellDensity_streamField_sq

/-! ## C3c at arbitrary scale: the large-field tail -/

#audit_axioms shellDensity_congr
#audit_axioms shellDensity_nonneg
#audit_axioms integrable_poly_blockUnit
#audit_axioms shellDensity_affine_field_le
#audit_axioms shellTail
#audit_axioms shellTail_le

/-! ## C3d, third slice: the tower identity at every scale -/

#audit_axioms fin_cons_snoc
#audit_axioms fin_snoc_castSucc_last
#audit_axioms measurable_fin_cons
#audit_axioms measurable_fin_snoc
#audit_axioms measurable_fin_snoc_prod
#audit_axioms measurable_comp_fin_cons
#audit_axioms measurable_comp_fin_snoc
#audit_axioms integral_shellLaw_cons_succ
#audit_axioms abs_shellDensity_le
#audit_axioms shellDensity_eq_integral_snoc
#audit_axioms integral_shellDensity_eq
#audit_axioms measurable_streamField
#audit_axioms shellTail_eq_integral_snoc

/-! ## The completion of the pre-Hilbert space, and products of families -/

#audit_axioms reconstructionVectors
#audit_axioms familyProduct
#audit_axioms familyVector_sum
#audit_axioms familyForm_familyProduct
#audit_axioms familyForm_familyProduct_re_nonneg
#audit_axioms norm_familyVector_le_add
#audit_axioms zero_mem_reconstructionVectors
#audit_axioms add_mem_reconstructionVectors
#audit_axioms smul_mem_reconstructionVectors
#audit_axioms reconPreHilbert
#audit_axioms span_reconstructionVectors
#audit_axioms reconSpace
#audit_axioms reconSpace_isClosed
#audit_axioms closure_reconPreHilbert
#audit_axioms reconSpace_complete
#audit_axioms familyVector_mem_reconSpace
#audit_axioms reconSpace_minimal
#audit_axioms reconSpace_inner_familyPair
#audit_axioms memLp_mul_of_memLp_top

/-! ## C3e, first slice: the law-level tail and tightness -/

#audit_axioms shellDensity_subst_last
#audit_axioms renormField
#audit_axioms shellLargeSet
#audit_axioms shellTailLaw
#audit_axioms measurable_renormField
#audit_axioms measurableSet_shellLargeSet
#audit_axioms indicator_shellLargeSet
#audit_axioms shellTail_eq_density_renorm
#audit_axioms integral_shellTail_eq
#audit_axioms shellTailLaw_eq_integral
#audit_axioms shellTail_nonneg
#audit_axioms shellTailLaw_nonneg
#audit_axioms shellTailLaw_le_one
#audit_axioms shellTailLaw_le
#audit_axioms shellTailLaw_le_inv
#audit_axioms exists_shellTailLaw_le

/-! ## C3e, second slice: affine images of the renormalised observable -/

#audit_axioms shellAffineLargeSet
#audit_axioms shellAffineTail
#audit_axioms shellAffineTailLaw
#audit_axioms measurable_affine_renormField
#audit_axioms measurableSet_shellAffineLargeSet
#audit_axioms indicator_shellAffineLargeSet
#audit_axioms shellAffineTail_eq
#audit_axioms shellAffineTail_nonneg
#audit_axioms shellAffineTail_le
#audit_axioms integral_shellAffineTail_eq
#audit_axioms shellAffineTailLaw_eq_integral
#audit_axioms shellAffineTailLaw_nonneg
#audit_axioms shellAffineTailLaw_le_one
#audit_axioms shellAffineTailLaw_le
#audit_axioms shellAffineTailLaw_le_inv
#audit_axioms exists_shellAffineTailLaw_le
#audit_axioms shellAffineTailLaw_one_zero

/-! ## C3e, third packet: the `L¹` moment identity at the law level -/

#audit_axioms integral_sq_affine_const_blockUnit
#audit_axioms measurable_fin_cons_prod
#audit_axioms measurable_shellDensity_param
#audit_axioms shellDensity_sq_min_le
#audit_axioms tendsto_shellDensity_sq_min
#audit_axioms measurable_shellDensity
#audit_axioms ofReal_iSup_of_tendsto
#audit_axioms iSup_ofReal_min
#audit_axioms truncated_moment_eq
#audit_axioms lintegral_shellLaw_sq
#audit_axioms integrable_sq_affine
#audit_axioms integral_shellLaw_sq
#audit_axioms integrable_streamField
#audit_axioms integral_shellLaw_streamField
#audit_axioms integral_shellLaw_centered_sq
#audit_axioms variance_shellLaw_le

/-! ## C3f: the two-point functions of the reference law -/

#audit_axioms integral_shellLaw_coord
#audit_axioms integrable_shellLaw_coord
#audit_axioms integrable_shellLaw_coord_sq
#audit_axioms integral_shellLaw_coord_sq
#audit_axioms integrable_streamField_mul_last
#audit_axioms integral_shellLaw_streamField_mul_last
#audit_axioms integral_shellLaw_renormField
#audit_axioms integral_shellLaw_renormField_mul_last
#audit_axioms integral_shellLaw_renormField_sq
#audit_axioms integral_shellLaw_renormField_centered_sq
#audit_axioms variance_renormField_le
#audit_axioms covariance_pair_shellLaw

/-! ## C3g: the interior cross moments and the two-point kernel of linear statistics -/

#audit_axioms integrable_shellLaw_coord_mul
#audit_axioms integral_shellLaw_coord_mul_coord
#audit_axioms streamField_eq_sum_coeff
#audit_axioms integral_shellLaw_linear_mul_coord
#audit_axioms integral_shellLaw_linear_mul_linear
#audit_axioms integral_shellLaw_streamField_mul_linear

/-! ## C3h: the cross-scale covariance and the coordinate-moment factorization -/

#audit_axioms truncCoeff_castLE
#audit_axioms sum_truncCoeff_mul
#audit_axioms sum_streamCoeff_mul_pow
#audit_axioms integral_shellLaw_streamField_mul_coord
#audit_axioms integral_shellLaw_streamField_mul_smaller
#audit_axioms integral_shellLaw_prod_coord_pow

/-! ## C3i: the three- and four-point functions of the reference law -/

#audit_axioms shellLaw_eq_productGauss
#audit_axioms integral_shellLaw_prod_coord
#audit_axioms pairingSet_four
#audit_axioms pairingProd01
#audit_axioms pairingProd02
#audit_axioms pairingProd03
#audit_axioms wickSum_four
#audit_axioms integral_pow_odd_blockUnit
#audit_axioms exists_odd_card_fiber_three
#audit_axioms integral_shellLaw_coord_three
#audit_axioms integral_shellLaw_coord_four

/-! ## C3j: the five- and six-point functions, uniformly in the number of fields -/

#audit_axioms integral_shellLaw_prod_coord_eq_wickSum
#audit_axioms integral_shellLaw_prod_coord_odd
#audit_axioms integral_shellLaw_prod_coord_even
#audit_axioms integral_shellLaw_coord_five
#audit_axioms pairingSet_six
#audit_axioms pairingSet_six_card
#audit_axioms pairingProdSix01
#audit_axioms pairingProdSix02
#audit_axioms pairingProdSix03
#audit_axioms pairingProdSix04
#audit_axioms pairingProdSix05
#audit_axioms pairingProdSix06
#audit_axioms pairingProdSix07
#audit_axioms pairingProdSix08
#audit_axioms pairingProdSix09
#audit_axioms pairingProdSix10
#audit_axioms pairingProdSix11
#audit_axioms pairingProdSix12
#audit_axioms pairingProdSix13
#audit_axioms pairingProdSix14
#audit_axioms pairingProdSix15
#audit_axioms wickSum_six
#audit_axioms integral_shellLaw_coord_six

/-! ## C3k: the connected four-point function of the reference law -/

#audit_axioms connectedFour
#audit_axioms shellFace
#audit_axioms shellFace_empty
#audit_axioms shellFace_singleton
#audit_axioms connectedFourShell
#audit_axioms connectedFourShell_eq
#audit_axioms shellFace_univ
#audit_axioms shellFace_pair
#audit_axioms connectedFourShell_eq_pair
#audit_axioms connectedFourShell_eq_zero
#audit_axioms connectedFour_coord_eq
#audit_axioms connectedFour_coord_eq_zero

/-! ## C3l: the connected five-point function of the reference law -/

#audit_axioms connectedFive
#audit_axioms connectedFive_one
#audit_axioms shellFace5
#audit_axioms shellFace5_singleton
#audit_axioms shellFace5_card_one
#audit_axioms shellFace5_card_three
#audit_axioms shellFace5_univ
#audit_axioms shellFace5_univ_eq_zero
#audit_axioms connectedFiveShell
#audit_axioms connectedFive_eq_zero
#audit_axioms connectedFiveShell_eq_zero
#audit_axioms connectedFive_coord_eq_zero

/-! ## C3m: the connected six-point function of the reference law -/

#audit_axioms connectedSix
#audit_axioms connectedSix_one
#audit_axioms shellFace6
#audit_axioms shellFace6_singleton
#audit_axioms shellFace6_card_one
#audit_axioms shellFace6_card_three
#audit_axioms shellFace6_univ
#audit_axioms shellFace6_pair
#audit_axioms shellFace6_four
#audit_axioms connectedSix_eq_reduced
#audit_axioms connectedSixShell
#audit_axioms connectedSixShell_eq_zero
#audit_axioms connectedSix_coord_eq_zero

/-! ## C3n: joint cumulants of arbitrary order, and the vanishing of all higher ones -/

#audit_axioms cumulant
#audit_axioms cumulant_unfold
#audit_axioms cumulant_empty
#audit_axioms cumulant_singleton
#audit_axioms cumulant_pair_of_lt
#audit_axioms moment_eq_sum_cumulant
#audit_axioms sum_two_block
#audit_axioms cumulant_eq_zero_of_wick
#audit_axioms pairingSet_eq_empty_of_odd
#audit_axioms wickSum_eq_zero_of_odd
#audit_axioms cumulant_wickSum_eq_zero
#audit_axioms cumulant_wickSum_six_eq_zero
#audit_axioms shellMoment
#audit_axioms shellMoment_eq_wickSum
#audit_axioms shellMoment_empty
#audit_axioms shellMoment_odd
#audit_axioms shellMoment_wick
#audit_axioms cumulant_shellMoment_eq_zero
#audit_axioms cumulant_seven_eq_zero

/-! ## H2: the bounded Euclidean Lie–Trotter product formula -/

#audit_axioms norm_exp_le
#audit_axioms hasSum_exp_norm
#audit_axioms norm_exp_sub_one_sub_id_le
#audit_axioms norm_pow_sub_pow_le
#audit_axioms trotter_product_tendsto
#audit_axioms trotter_product_of_commute
#audit_axioms trotter_heat_tendsto
#audit_axioms trotterStepCoefficient
#audit_axioms trotterErrorConstant
#audit_axioms trotter_product_norm_le
#audit_axioms trotter_heat_norm_le
#audit_axioms norm_pow_sub_pow_le_of_contraction
#audit_axioms trotter_strong_of_contraction

/-! ## H3: the Strang-weighted `N`-slice measure is reflection positive -/

#audit_axioms fkWeightedMeasure
#audit_axioms measurable_fkWeight
#audit_axioms fkWeighted_reflectionPositive
#audit_axioms strangWeight_reverse
#audit_axioms strangWeight_even_split
#audit_axioms strangWeight_reflection_factor

/-! ## H3: measure-level continuum limit of a uniform-schedule coordinate -/

#audit_axioms measurable_mehlerKernel_y
#audit_axioms integral_withDensity_mehlerKernel
#audit_axioms mehlerKernel_le_of_exp_bound
#audit_axioms tendsto_uniform_eval_succ_integral

/-! ## H3: joint law and measure-level limit of two uniform-schedule coordinates -/

#audit_axioms joint_endpoint_step
#audit_axioms joint_tracked_endpoint_step
#audit_axioms pathMeasure_last_two_schedule
#audit_axioms pair_density_step
#audit_axioms exp_neg_div_pow
#audit_axioms sq_pow_lt_one
#audit_axioms pathMeasure_pair_const
#audit_axioms pathMeasure_uniform_pair
#audit_axioms integral_withDensity_mehlerKernel_pair
#audit_axioms tendsto_uniform_pair_integral

/-! ## H3: finite-time continuum bridge laws and last-coordinate consistency -/

#audit_axioms contBridgeDensity
#audit_axioms contBridgeLaw
#audit_axioms continuous_mehlerHeatKernel_pair
#audit_axioms contBridgeDensity_nonneg
#audit_axioms measurable_contBridgeDensity
#audit_axioms contBridgeDensity_split_last
#audit_axioms piFinSuccAbove_symm_last_eq_snoc
#audit_axioms contBridgeLaw_marginal

/-! ## H3: normalization and iterated last-coordinate consistency for the bridge laws -/

#audit_axioms contBridgeLaw_univ
#audit_axioms contBridgeLaw_marginal_iter

/-! ## H3: interior- and first-coordinate consistency for the bridge laws -/

#audit_axioms dropCoord
#audit_axioms measurable_dropCoord
#audit_axioms dropCoord_eq_snd
#audit_axioms piFinSuccAbove_symm_apply_succAbove
#audit_axioms piFinSuccAbove_symm_apply_self
#audit_axioms strictMono_succAbove
#audit_axioms lintegral_mehlerHeatKernel_mul
#audit_axioms contBridgeDensity_piFinSuccAbove_interior
#audit_axioms contBridgeLaw_marginal_interior
#audit_axioms contBridgeDensity_piFinSuccAbove_zero
#audit_axioms contBridgeLaw_marginal_zero

/-! ## H3: arbitrary-subset consistency for the bridge laws -/

#audit_axioms strictMono_fin_val_ge
#audit_axioms strictMono_fin_eq_id
#audit_axioms contBridgeLaw_marginal_embed

/-! ## H3: finite tuple laws for the uniform schedule -/

#audit_axioms map_withDensity_comp
#audit_axioms map_withDensity_leftInverse
#audit_axioms map_withDensity_measurableEquiv
#audit_axioms map_swap_withDensity_prod
#audit_axioms mehlerTupleDensity
#audit_axioms mehlerTupleLaw
#audit_axioms continuous_mehlerKernel_param
#audit_axioms mehlerTupleDensity_pos
#audit_axioms mehlerTupleDensity_nonneg
#audit_axioms measurable_mehlerTupleDensity
#audit_axioms integral_withDensity_mehlerTuple
#audit_axioms mehlerTupleDensity_last
#audit_axioms mehlerTupleDensity_piFinSuccAbove_last
#audit_axioms finSnocEquiv
#audit_axioms finSnocEquiv_apply
#audit_axioms finSnocEquiv_symm_fst
#audit_axioms finSnocEquiv_symm_snd
#audit_axioms mehlerTupleLaw_append
#audit_axioms contBridgeParams
#audit_axioms contBridgeDensity_eq_mehlerTupleDensity
#audit_axioms contBridgeLaw_eq_mehlerTupleLaw
#audit_axioms contBridgeParams_sq_lt_one
#audit_axioms contBridgeParams_snoc
#audit_axioms contBridgeLaw_append
#audit_axioms contBridgeLaw_one_eq
#audit_axioms exp_neg_pow_eq
#audit_axioms pathMeasure_uniform_tuple_marginal

/-! ## H3: fixed-time limits of finite bridge laws -/

#audit_axioms continuousOn_mehlerKernel_joint
#audit_axioms continuous_contBridgeParams
#audit_axioms continuousOn_mehlerTupleDensity
#audit_axioms mehlerTupleDensity_le_of_bound
#audit_axioms bridgeGap
#audit_axioms contBridgeParams_eq_exp_neg_gap
#audit_axioms bridgeGap_pos
#audit_axioms tendsto_contBridgeLaw_integral
#audit_axioms tendsto_uniform_tuple_integral

/-! ## H3: countable-time free continuum bridge path measure -/

#audit_axioms contBridgeLaw_isProbability
#audit_axioms contBridgeStartLaw
#audit_axioms contBridgeStartLaw_isProbability
#audit_axioms contBridgeRho
#audit_axioms contBridgeRho_sq_lt_one
#audit_axioms contBridgeStep
#audit_axioms contBridgeStep_isMarkov
#audit_axioms contBridgeSeqMeasure
#audit_axioms contBridgeSeqMeasure_isProbability
#audit_axioms contBridgeSeqMeasure_step
#audit_axioms contBridgeLaw_split_last
#audit_axioms contBridgeSeqMeasure_firstFin
#audit_axioms contBridgeSeqMeasure_coord

/-! ## H3: midpoint conditional kernels for dyadic bridge refinement -/

#audit_axioms mehlerBridgeMidpointDensity
#audit_axioms mehlerBridgeMidpointDensity_pos
#audit_axioms continuous_mehlerBridgeMidpointDensity
#audit_axioms measurable_mehlerBridgeMidpointDensity
#audit_axioms integrable_mehlerBridgeMidpointDensity
#audit_axioms integral_mehlerBridgeMidpointDensity
#audit_axioms mehlerBridgeMidpointMeasure
#audit_axioms mehlerBridgeMidpointMeasure_isProbability
#audit_axioms pairTimes
#audit_axioms tripleTimes
#audit_axioms pairValues
#audit_axioms tripleValues
#audit_axioms contBridgeDensity_midpoint_split

/-! ## H3: midpoint refinement identity and conditional kernel -/

#audit_axioms pairValues_zero
#audit_axioms pairValues_one
#audit_axioms tripleValues_zero
#audit_axioms tripleValues_one
#audit_axioms tripleValues_two
#audit_axioms pairTimes_zero
#audit_axioms pairTimes_one
#audit_axioms tripleTimes_zero
#audit_axioms tripleTimes_one
#audit_axioms tripleTimes_two
#audit_axioms continuous_mehlerBridgeMidpointDensity_uncurry
#audit_axioms mehlerBridgeMidpointKernel
#audit_axioms mehlerBridgeMidpointKernel_isMarkov
#audit_axioms fin3OptionEquiv
#audit_axioms triplePairEquiv
#audit_axioms triplePairEquiv_apply
#audit_axioms triplePairEquiv_symm_apply
#audit_axioms map_triplePairEquiv_pi_volume
#audit_axioms contBridgeLaw_refine_midpoint
#audit_axioms contBridgeLaw_refine_midpoint_kernel

/-! ## H3: dyadic grid measures and refinement consistency -/

#audit_axioms dyadicTimes
#audit_axioms dyadicTimes_zero
#audit_axioms dyadicTimes_last
#audit_axioms dyadicTimes_strictMono
#audit_axioms dyadicEvenEmbedding
#audit_axioms dyadicEvenEmbedding_strictMono
#audit_axioms dyadicTimes_even
#audit_axioms dyadicMidIndex
#audit_axioms dyadicTimes_midpoint
#audit_axioms dyadicBridgeMeasure
#audit_axioms dyadicBridgeMeasure_isProbability
#audit_axioms dyadicBridgeMeasure_refine

/-! ## H3: dyadic subinterval and level-shift consistency -/

#audit_axioms dyadicGridEmbedding
#audit_axioms dyadicGridEmbedding_strictMono
#audit_axioms dyadicTimes_shift
#audit_axioms dyadicBridgeMeasure_refine_le
#audit_axioms dyadicSubEmbedding
#audit_axioms dyadicSubEmbedding_strictMono
#audit_axioms dyadicTimes_sub
#audit_axioms dyadicBridgeMeasure_subinterval

/-! ## H3: level-independent dyadic cylinder laws -/

#audit_axioms dyadicGridEmbeddingLe
#audit_axioms dyadicGridEmbeddingLe_strictMono
#audit_axioms dyadicTimes_shift_le
#audit_axioms dyadicTimeSet
#audit_axioms dyadicTimeSet_mem
#audit_axioms dyadicTimeSet_countable
#audit_axioms dyadicTimes_injective
#audit_axioms dyadicIndex_eq_of_times_eq
#audit_axioms dyadicIndex_eq_at_commonLevel
#audit_axioms dyadicCylinderLaw
#audit_axioms dyadicCylinderLaw_eq_of_embed
#audit_axioms dyadicCylinderLaw_eq

/-! ## H3: bridge laws on finite sets of dyadic times -/

#audit_axioms dyadicTimes_mem_Icc
#audit_axioms dyadicTimeSet_subset_Icc
#audit_axioms dyadicFinsetLaw
#audit_axioms dyadicFinsetLaw_isProbability
#audit_axioms dyadicFinsetLaw_eq_dyadicCylinderLaw

/-! ## H3: finite-set marginal consistency -/

#audit_axioms dyadicSubsetEmbedding
#audit_axioms dyadicSubsetEmbedding_strictMono
#audit_axioms orderEmbOfFin_dyadicSubsetEmbedding
#audit_axioms dyadicFinsetLaw_marginal

/-! ## H3: measures on finite subsets of dyadic times -/

#audit_axioms DyadicTimeIndex
#audit_axioms dyadicProjMeasure
#audit_axioms dyadicProjMeasure_isProbability

/-! ## H3: projective consistency of the finite-subset dyadic measures -/

#audit_axioms orderEmbOfFin_orderIsoOfFin_symm
#audit_axioms measure_eq_dirac_of_subsingleton
#audit_axioms dyadicProjMeasure_projective

/-! ## H3: finite-subset dyadic measures as finite-level grid marginals -/

#audit_axioms dyadicProjMeasure_eq_grid_marginal_of
#audit_axioms dyadicProjMeasure_exists_grid_marginal

/-! ## H3: cylinder content of the dyadic projective family -/

#audit_axioms dyadicProjContent
#audit_axioms dyadicProjContent_cylinder
#audit_axioms dyadicProjContent_empty
#audit_axioms dyadicProjContent_univ
#audit_axioms dyadicProjContent_congr
#audit_axioms dyadicProjContent_union
#audit_axioms dyadicProjContent_mono
#audit_axioms dyadicProjContent_iUnion_le
#audit_axioms dyadicProjContent_cylinder_grid
#audit_axioms dyadicProjContent_cylinder_exists_grid

/-! ## H3: countable additivity on cylinders over a fixed finite dyadic set -/

#audit_axioms dyadicCylinder_iUnion
#audit_axioms dyadicProjContent_cylinder_iUnion_disjoint
#audit_axioms dyadicProjContent_cylinder_iUnion_of_monotone
#audit_axioms dyadicProjContent_cylinder_iInter_of_antitone
#audit_axioms dyadicProjContent_cylinder_iUnion_le

/-! ## H3: basic content properties and common finite support -/

#audit_axioms dyadicProjContent_ne_top
#audit_axioms dyadicProjContent_le_one
#audit_axioms dyadicProjContent_compl
#audit_axioms dyadicProjContent_diff_add
#audit_axioms cylinder_subset_support
#audit_axioms dyadicProjContent_cylinder_subset_support
#audit_axioms disjoint_sets_of_disjoint_cylinder_I
#audit_axioms dyadicProjContent_iUnion_eq_tsum_of_subset_support

/-! ## H3: common-support continuity and projective-limit uniqueness -/

#audit_axioms dyadicCylinder_iInter
#audit_axioms subset_of_cylinder_subset_I
#audit_axioms dyadicProjContent_iUnion_of_monotone_of_subset_support
#audit_axioms dyadicProjContent_iInter_of_antitone_of_subset_support
#audit_axioms IsDyadicPathMeasure
#audit_axioms IsDyadicPathMeasure.measure_cylinder
#audit_axioms IsDyadicPathMeasure.measure_eq_content
#audit_axioms IsDyadicPathMeasure.isProbabilityMeasure
#audit_axioms dyadicPathMeasure_unique

/-! ## H3: compact cylinders and existence of the dyadic path measure -/

#audit_axioms nonempty_iInter_of_compact_cylinder
#audit_axioms exists_compact_cylinder_iInter_finset
#audit_axioms dyadicProjContent_tendsto_zero
#audit_axioms dyadicProjContent_isSigmaSubadditive
#audit_axioms dyadicPathMeasure
#audit_axioms dyadicPathMeasure_isDyadicPathMeasure
#audit_axioms dyadicPathMeasure_exists


/-! ## H3: free continuum bridge measure on all positive times -/

#audit_axioms projectiveFamilyContent_tendsto_zero
#audit_axioms projectiveFamilyContent_isSigmaSubadditive
#audit_axioms projectiveFamilyMeasure
#audit_axioms projectiveFamilyMeasure_isProjectiveLimit
#audit_axioms PositiveTime
#audit_axioms positiveProjMeasure
#audit_axioms positiveProjMeasure_isProbability
#audit_axioms positiveProjMeasure_projective
#audit_axioms positiveProjContent
#audit_axioms positivePathMeasure
#audit_axioms positivePathMeasure_isProjectiveLimit
#audit_axioms positivePathMeasure_isProbability
#audit_axioms positivePathMeasure_cylinder
#audit_axioms positivePathMeasure_unique
#audit_axioms positivePathMeasure_exists


/-! ## H3: Strang-weighted positive-time path measures -/

#audit_axioms gridTime
#audit_axioms gridPath
#audit_axioms measurable_gridPath_apply
#audit_axioms sampledGridWeight
#audit_axioms measurable_sampledGridWeight
#audit_axioms weightedPositivePathMeasure
#audit_axioms weightedPositivePathMeasure_univ_le
#audit_axioms weightedPositivePathMeasure_univ_ge
#audit_axioms weightedPositivePathMeasure_isFiniteMeasure
#audit_axioms weightedPositivePathMeasure_univ_pos
#audit_axioms sampledGridWeight_zero
#audit_axioms weightedPositivePathMeasure_zero
#audit_axioms gridTuple
#audit_axioms gridTuple_zero
#audit_axioms gridTuple_succ
#audit_axioms measurable_gridTuple
#audit_axioms gridPath_eq_pathToSeq_gridTuple
#audit_axioms gridWeight
#audit_axioms sampledGridWeight_eq_gridWeight_comp
#audit_axioms measurable_gridWeight
#audit_axioms weightedPositivePathMeasure_map_gridTuple
#audit_axioms weightedPositivePathMeasure_integral_gridTuple
#audit_axioms strangWeight_antitone
#audit_axioms weightedPositivePathMeasure_antitone
#audit_axioms sampledGridWeight_const
#audit_axioms weightedPositivePathMeasure_const
#audit_axioms weightedPositivePathMeasure_const_univ
#audit_axioms gridSet
#audit_axioms gridTime_val
#audit_axioms gridTime_strictMono
#audit_axioms gridSet_card
#audit_axioms gridTime_mem_gridSet
#audit_axioms gridOrderEmbOfFin
#audit_axioms map_gridTimes_positivePathMeasure
#audit_axioms splitZeroEquiv
#audit_axioms measure_eq_of_zero_eq_and_tail_eq
#audit_axioms map_gridTuple_positivePathMeasure
#audit_axioms weightedPositivePathMeasure_map_gridTuple_pathMeasure
#audit_axioms weightedPositivePathMeasure_integral_gridTuple_pathMeasure
#audit_axioms weightedPositivePathMeasure_univ_eq_pathMeasure
#audit_axioms weightedPositivePathMeasure_real_univ_eq_pathMeasure
#audit_axioms weightedPositivePathMeasure_normalized_gridTuple_pathMeasure
#audit_axioms gridWeight_partition_pos
#audit_axioms weightedPositivePathMeasure_integral_eq
#audit_axioms sampledGridWeight_nonneg
#audit_axioms sampledGridWeight_le_exp_floor
#audit_axioms weightedPositivePathMeasure_integral_tendsto
#audit_axioms weightedPositivePathMeasure_real_univ_tendsto
#audit_axioms weightedPositivePathMeasure_normalized_integral_tendsto
#audit_axioms pathValue
#audit_axioms pathValue_of_pos
#audit_axioms pathValue_nonpos
#audit_axioms gridPath_eq_pathValue
#audit_axioms sampledGridWeight_eq_strangWeight_pathValue
#audit_axioms abs_trapezoidal_error_one_le
#audit_axioms tendsto_trapezoidal_integral_of_continuousOn
#audit_axioms tendsto_sampledGridWeight_of_continuousOn
#audit_axioms continuumGridAction
#audit_axioms continuumGridWeight
#audit_axioms ae_tendsto_sampledGridWeight_of_continuousOn
#audit_axioms weightedPositivePathMeasure_integral_tendsto_of_continuousOn
#audit_axioms weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn
#audit_axioms weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn
#audit_axioms cylinderObservable
#audit_axioms measurable_cylinderObservable
#audit_axioms cylinderObservable_bounded
#audit_axioms integral_cylinderObservable_positivePathMeasure
#audit_axioms weightedPositivePathMeasure_cylinder_integral_tendsto_of_continuousOn
#audit_axioms weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn
#audit_axioms weightedPositivePathMeasure_real_univ_le
#audit_axioms weightedPositivePathMeasure_real_univ_ge
#audit_axioms sampledGridWeight_ge_exp_ceil
#audit_axioms continuumGridWeight_bounds_of_continuousOn
#audit_axioms integral_continuumGridWeight_bounds_of_continuousOn
#audit_axioms integral_continuumGridWeight_pos_of_continuousOn
#audit_axioms weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn_bounded
#audit_axioms weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded
#audit_axioms continuumGridWeight_const
#audit_axioms tendsto_sampledGridWeight_const
#audit_axioms weightedPositivePathMeasure_const_real_univ_tendsto
#audit_axioms weightedPositivePathMeasure_const_integral_tendsto
#audit_axioms weightedPositivePathMeasure_const_normalized_tendsto

/-! ## H3: Strang transfer identity for endpoint observables -/

#audit_axioms integrable_mehlerKernel
#audit_axioms strangWeight_succ
#audit_axioms strangWeight_congr
#audit_axioms strangTransferStep
#audit_axioms strangTransferStep_apply
#audit_axioms measurable_strangTransferStep
#audit_axioms strangTransferStep_bounded
#audit_axioms pathToSeq_piFinSuccAbove_symm_le
#audit_axioms pathToSeq_piFinSuccAbove_symm_last
#audit_axioms piFinSuccAbove_symm_apply_last
#audit_axioms pathMeasure_integral_last_split
#audit_axioms integrable_mehlerKernel_prod
#audit_axioms integrable_strangWeight_mehler_prod
#audit_axioms strangWeight_pathToSeq_piFinSuccAbove_symm
#audit_axioms pathMeasure_integral_strangWeight_endpoint
#audit_axioms gridTuple_last
#audit_axioms weightedPositivePathMeasure_integral_strangWeight_endpoint

/-! ## H3: finite-`N` weighted reflection positivity -/

#audit_axioms halfSeq
#audit_axioms slabSeq
#audit_axioms slabSeq_of_lt
#audit_axioms slabSeq_mid
#audit_axioms slabSeq_of_right
#audit_axioms halfDensity_cons
#audit_axioms halfDensity_integral_and_integrable
#audit_axioms halfDensity_integral
#audit_axioms integrable_halfDensity
#audit_axioms halfDensity
#audit_axioms halfStrangWeight
#audit_axioms halfWeightDensity
#audit_axioms halfDensity_pos
#audit_axioms halfStrangWeight_pos
#audit_axioms halfWeightDensity_pos
#audit_axioms strangWeight_slabSeq
#audit_axioms measurable_halfSeq_apply
#audit_axioms measurable_halfDensity
#audit_axioms measurable_halfStrangWeight
#audit_axioms measurable_halfWeightDensity
#audit_axioms halfWeightNN
#audit_axioms measurable_halfWeightNN
#audit_axioms weightedSlabMeasure
#audit_axioms weightedSlabMeasure_eq_withDensity_strangWeight
#audit_axioms halfStrangWeight_le_floor
#audit_axioms halfWeightDensity_le_floor
#audit_axioms integrable_halfDensity_prod
#audit_axioms integrable_halfWeightDensity_prod
#audit_axioms integrable_halfDensity_pair
#audit_axioms integrable_halfWeightDensity_pair
#audit_axioms finiteN_weighted_OS
#audit_axioms finiteN_weighted_OS_of_bounded
#audit_axioms finiteN_weighted_OS_bounded_combination
#audit_axioms uniformSlabRho
#audit_axioms uniformSlabRho_sq_lt_one

/-! ## M2 / WR7: rest-frame mass-gap OS consequences -/

#audit_axioms resolventGen
#audit_axioms norm_exp_smul_apply_le_of_pow_bound
#audit_axioms euclidEvol_resolventGen_eq
#audit_axioms euclidEvol_resolventGen_apply
#audit_axioms hasSemigroupGap_resolventGen
#audit_axioms euclidMoment_resolventGen_tendsto_split_gap
#audit_axioms euclidMoment_resolventGen_split_gap_bound
#audit_axioms su2_resolventGen_gap
#audit_axioms su2_resolventGen_tendsto_split_gap
