/-
Axiom audit for the real scalar `λφ⁴` formalization (`BookProof.Phi4.*`).

Each module below contributes its public theorems.  The chain claims: the Mehler-core
one-particle Hamiltonian is essentially self-adjoint with a Stone flow; the continuous
momentum-space rank-one bounds and the two-sided return interval at `t = 1/100` hold with
kernel-checked rational constants; the unit inner fibre has a positive lower bound on its closure;
the symmetric outer Fock Hamiltonian has a vacuum ground state; and second quantization obeys the shift law `dΓ(h + c·1) = dΓ(h) + c·N_out`
together with the one-particle sector identification.  Every declaration must rest on
`propext`, `Classical.choice`, `Quot.sound` only.

Run with the project toolchain: `lake build Work.Phi4Audit` (or
`lake env lean Work/Phi4Audit.lean`).
-/

import BookProof.Phi4.ChapterScalarMehler
import BookProof.Phi4.ChapterScalarMomentum
import BookProof.Phi4.ChapterScalarMomentumGap
import BookProof.Phi4.ChapterScalarFourierIntegral
import BookProof.Phi4.ChapterScalarMomRankTwo
import BookProof.Phi4.ChapterScalarMomOrbit
import BookProof.Phi4.ChapterScalarPacketForm
import BookProof.Phi4.ChapterScalarPacketFamily
import BookProof.Phi4.ChapterScalarExchangeNegativity
import BookProof.Phi4.ChapterScalarOuter
import BookProof.Phi4.ChapterScalarEnergy
import BookProof.Phi4.ChapterScalarWindows
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Phi4.ChapterScalarPerturbation
import BookProof.Phi4.ChapterScalarParityL2
import BookProof.Phi4.ChapterScalarZeroVacuum
import BookProof.Phi4.ChapterScalarSpectral
import BookProof.Phi4.ChapterScalarInnerSpectral
import BookProof.Phi4.ChapterScalarSpectralMeasure
import BookProof.Phi4.ChapterScalarResolventIntegral
import BookProof.Phi4.ChapterScalarSpectralPvm
import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Phi4.ChapterScalarOddGap
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Phi4.ChapterScalarCrtCertificate
import BookProof.Phi4.ChapterScalarLiveCert
import BookProof.Phi4.ChapterScalarLiveMatrix
import BookProof.Phi4.ChapterScalarExchangeChain
import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.Toolbox.ChapterTensorLowerBound
import BookProof.RoadmapAudit.AxiomAudit

/-! ## `ChapterScalarMehler` -/

#audit_axioms BookProof.Phi4.real_wall
#audit_axioms BookProof.Phi4.site_wall_energy
#audit_axioms BookProof.Phi4.Model.innerHam_pgLp
#audit_axioms BookProof.Phi4.Model.symmetric
#audit_axioms BookProof.Phi4.Model.nonneg
#audit_axioms BookProof.Phi4.Model.inner_esa
#audit_axioms BookProof.Phi4.Model.positive_extension
#audit_axioms BookProof.Phi4.Model.closure_nonneg
#audit_axioms BookProof.Phi4.Model.inner_flow
#audit_axioms BookProof.Phi4.Model.mehler_sirk
#audit_axioms BookProof.Phi4.Model.outer_esa
#audit_axioms BookProof.Phi4.coordinate_ladders
#audit_axioms BookProof.Phi4.momentum_ladders
#audit_axioms BookProof.Phi4.coordinate_momentum_commutator
#audit_axioms BookProof.Phi4.unitCell_vacuum_column
#audit_axioms BookProof.Phi4.vacuum_residual_squared
#audit_axioms BookProof.Phi4.vacuum_window_generator
#audit_axioms BookProof.Phi4.two_site_vertex

/-! ## `ChapterScalarMomentum` -/

#audit_axioms BookProof.Phi4.unitMomCont_forms
#audit_axioms BookProof.Phi4.unitMomCont_vacuum_column
#audit_axioms BookProof.Phi4.unitMomCont_defect_norm_sq
#audit_axioms BookProof.Phi4.unitMomCont_rankOne_error
#audit_axioms BookProof.Phi4.unitMomCont_return_probability

/-! ## `ChapterScalarMomentumGap` -/

#audit_axioms BookProof.Phi4.coreP_symmetric
#audit_axioms BookProof.Phi4.coreX_symmetric
#audit_axioms BookProof.Phi4.momOp_mulOp_comm
#audit_axioms BookProof.Phi4.coreP_coreX_comm
#audit_axioms BookProof.Phi4.inner_coreP_coreX
#audit_axioms BookProof.Phi4.harmonic_lower_bound
#audit_axioms BookProof.Phi4.contGap_pos
#audit_axioms BookProof.Phi4.fieldReflMatrix_orth
#audit_axioms BookProof.Phi4.spatialReflMatrix_orth
#audit_axioms BookProof.Phi4.coreRot_pgLp
#audit_axioms BookProof.Phi4.coreRot_inner
#audit_axioms BookProof.Phi4.fieldParity_inner
#audit_axioms BookProof.Phi4.spatialParity_inner
#audit_axioms BookProof.Phi4.unit_wall_completion
#audit_axioms BookProof.Phi4.unitMomCont_inner_gap
#audit_axioms BookProof.Phi4.unitMomCont_closure_floor
#audit_axioms BookProof.Phi4.shifted_well_comparison_false

-- `Q1` / `Q2` (see `PHI4_IMPROVEMENT_PLAN.md`): the general-parameter wall completion, the
-- general inner gap and its closure floor, the parity commutation, and the outer lift.
#audit_axioms BookProof.Phi4.contGap_mono_coupling
#audit_axioms BookProof.Phi4.contGap_antitone_vev_sq
#audit_axioms BookProof.Phi4.contAlpha_pos
#audit_axioms BookProof.Phi4.wall_completion
#audit_axioms BookProof.Phi4.momCont_inner_gap
#audit_axioms BookProof.Phi4.momCont_closure_floor
#audit_axioms BookProof.Phi4.coreRot_involutive
#audit_axioms BookProof.Phi4.fieldParity_involutive
#audit_axioms BookProof.Phi4.spatialParity_involutive
#audit_axioms BookProof.Phi4.fieldParity_spatialParity_comm
#audit_axioms BookProof.Phi4.momCont_innerHam_fieldParity_poly
#audit_axioms BookProof.Phi4.momCont_innerHam_spatialParity_poly
#audit_axioms BookProof.Phi4.momCont_innerHam_bothParity_poly
#audit_axioms BookProof.Phi4.fieldParity_comm_innerHam
#audit_axioms BookProof.Phi4.spatialParity_comm_innerHam
#audit_axioms BookProof.Phi4.momCont_outer_gap
#audit_axioms BookProof.Phi4.momCont_outer_gap_sub
#audit_axioms BookProof.Phi4.momCont_dispersion_floor

/-! ## `ChapterTensorLowerBound` (`Q2` item 2 input) -/

#audit_axioms BookProof.TensorBound.tensor_lower_bound_orthonormal
#audit_axioms BookProof.TensorBound.tensor_lower_bound
#audit_axioms BookProof.TensorBound.tensor_norm_lower_bound
#audit_axioms BookProof.TensorBound.sum_tensor_norm_lower_bound
#audit_axioms BookProof.TensorBound.sum_tensor_norm_lower_bound_right

/-! ## `ChapterScalarFourierIntegral` -/

#audit_axioms BookProof.Phi4.fourier_grad_sq_identity
#audit_axioms BookProof.Phi4.fourier_grad_energy_eq
#audit_axioms BookProof.Phi4.integrable_norm_sq_schwartz
#audit_axioms BookProof.Phi4.localizedWall_nonneg
#audit_axioms BookProof.Phi4.psiField_eq_fourier_mul
#audit_axioms BookProof.Phi4.fourier_phi4_composite_integral
#audit_axioms BookProof.Phi4.localizedWall_fourier
#audit_axioms BookProof.Phi4.localizedWall_energy
#audit_axioms BookProof.Phi4.dispersion_floor
#audit_axioms BookProof.Phi4.dispersion_floor_of_frequency
#audit_axioms BookProof.Phi4.dispersion_floor_composed
#audit_axioms BookProof.Phi4.momentum_floor_of_support_core
#audit_axioms BookProof.Phi4.momentum_floor_of_support
#audit_axioms BookProof.Phi4.multiplier_floor_weighted
#audit_axioms BookProof.Phi4.multiplier_floor_weighted_field
#audit_axioms BookProof.Phi4.multiplier_floor_weighted_of_le
#audit_axioms BookProof.Phi4.pgFun_mul_eval
#audit_axioms BookProof.Phi4.gradPoly_eval
#audit_axioms BookProof.Phi4.kSqPoly_eval
#audit_axioms BookProof.Phi4.conj_pgFun_mul_ofReal
#audit_axioms BookProof.Phi4.norm_pgFun_mul_ofReal
#audit_axioms BookProof.Phi4.pgLp_inner_eq_integral
#audit_axioms BookProof.Phi4.pgLp_norm_sq_eq_integral
#audit_axioms BookProof.Phi4.coreGrad_inner_eq_integral
#audit_axioms BookProof.Phi4.coreX_zero_norm_sq_eq_integral
#audit_axioms BookProof.Phi4.re_inner_self_eq_norm_sq
#audit_axioms BookProof.Phi4.integrable_mul_weight
#audit_axioms BookProof.Phi4.integrable_field_weight
#audit_axioms BookProof.Phi4.integrable_grad_weight
#audit_axioms BookProof.Phi4.dispersion_floor_composed_of_support
#audit_axioms BookProof.Phi4.localizedWall_energy_nonneg
#audit_axioms BookProof.Phi4.localizedWall_mixed_coefficient_nonneg
#audit_axioms BookProof.Phi4.localizedWall_polarization

/-! ## `ChapterScalarMomRankTwo` -/

#audit_axioms BookProof.Phi4.MomRankTwo.gram_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.window_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.gram_inverse
#audit_axioms BookProof.Phi4.MomRankTwo.physical_dual
#audit_axioms BookProof.Phi4.MomRankTwo.dual_basis
#audit_axioms BookProof.Phi4.MomRankTwo.res5_inverse
#audit_axioms BookProof.Phi4.MomRankTwo.compressed_inverse
#audit_axioms BookProof.Phi4.MomRankTwo.hashimoto_generator
#audit_axioms BookProof.Phi4.MomRankTwo.dissipation
#audit_axioms BookProof.Phi4.MomRankTwo.differs_from_projected_h
#audit_axioms BookProof.Phi4.MomRankTwo.full_defect_gram
#audit_axioms BookProof.Phi4.MomRankTwo.full_defect_hs_squared
#audit_axioms BookProof.Phi4.MomRankTwo.seed_variance
#audit_axioms BookProof.Phi4.MomRankTwo.cont_fullColumns_action
#audit_axioms BookProof.Phi4.MomRankTwo.contMode_inner
#audit_axioms BookProof.Phi4.MomRankTwo.contMode_inner_normalized
#audit_axioms BookProof.Phi4.MomRankTwo.synthesis_inner

/-! ## `ChapterScalarMomOrbit` -/

#audit_axioms BookProof.Phi4.MomRankTwo.toComplex_star
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_mul
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_one
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_conjTranspose
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_trace
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_add
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_neg
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_smul
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_nsmul
#audit_axioms BookProof.Phi4.MomRankTwo.dot_mulVec_conjTranspose
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_mulVec
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_smul
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_neg
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_nsmul
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_diagonal_nonneg
#audit_axioms BookProof.Phi4.MomRankTwo.dot_conj_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.dot_add
#audit_axioms BookProof.Phi4.MomRankTwo.dot_hasDerivAt
#audit_axioms BookProof.Phi4.MomRankTwo.HasDerivAt.mulVec
#audit_axioms BookProof.Phi4.MomRankTwo.HasDerivAt.const_mulVec
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_normSqC
#audit_axioms BookProof.Phi4.MomRankTwo.two_re_dot_eq_normSqC
#audit_axioms BookProof.Phi4.MomRankTwo.W2C_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.c_zero
#audit_axioms BookProof.Phi4.MomRankTwo.expGC_mul
#audit_axioms BookProof.Phi4.MomRankTwo.c_deriv_eq
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_c
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_c1
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_c2
#audit_axioms BookProof.Phi4.MomRankTwo.dissipation_C
#audit_axioms BookProof.Phi4.MomRankTwo.dissipation_form
#audit_axioms BookProof.Phi4.MomRankTwo.metricC_diagonal
#audit_axioms BookProof.Phi4.MomRankTwo.leak_form_nonneg
#audit_axioms BookProof.Phi4.MomRankTwo.dissipation_nonpos
#audit_axioms BookProof.Phi4.MomRankTwo.orbit_contractive
#audit_axioms BookProof.Phi4.MomRankTwo.cont_orbit_contractive
#audit_axioms BookProof.Phi4.MomRankTwo.cont_orbit_contractive1
#audit_axioms BookProof.Phi4.MomRankTwo.cont_orbit_contractive2
#audit_axioms BookProof.Phi4.MomRankTwo.fullMetric_im_zero
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_fullMetric_apply
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_fullMetric_apply
#audit_axioms BookProof.Phi4.MomRankTwo.norm_synthesize_sq
#audit_axioms BookProof.Phi4.MomRankTwo.norm_pgLp_one_sq
#audit_axioms BookProof.Phi4.MomRankTwo.Vmat_gram
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_Vmat
#audit_axioms BookProof.Phi4.MomRankTwo.synthesize_mem
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_synthesize
#audit_axioms BookProof.Phi4.MomRankTwo.y_zero
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_y
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_v
#audit_axioms BookProof.Phi4.MomRankTwo.y_norm_sq
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_W2C_e0
#audit_axioms BookProof.Phi4.MomRankTwo.defectC_gram
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_defectC
#audit_axioms BookProof.Phi4.MomRankTwo.defect_rate_e0
#audit_axioms BookProof.Phi4.MomRankTwo.y_norm_contractive
#audit_axioms BookProof.Phi4.MomRankTwo.Vmat_retained
#audit_axioms BookProof.Phi4.MomRankTwo.VmatC_mulVec_retained
#audit_axioms BookProof.Phi4.MomRankTwo.VmatC_mulVec_of_three_le
#audit_axioms BookProof.Phi4.MomRankTwo.synthesizeC_eq_sum
#audit_axioms BookProof.Phi4.MomRankTwo.sum_fin_eleven_eq_sum_three
#audit_axioms BookProof.Phi4.MomRankTwo.toComplex_of_im_zero
#audit_axioms BookProof.Phi4.MomRankTwo.fullColumns_im_zero
#audit_axioms BookProof.Phi4.MomRankTwo.fullColumnsC_apply
#audit_axioms BookProof.Phi4.MomRankTwo.pgLp_sum_smul
#audit_axioms BookProof.Phi4.MomRankTwo.innerHam_synthesizeC
#audit_axioms BookProof.Phi4.MomRankTwo.innerHam_y
#audit_axioms BookProof.Phi4.MomRankTwo.synthesize_add
#audit_axioms BookProof.Phi4.MomRankTwo.synthesize_sub
#audit_axioms BookProof.Phi4.MomRankTwo.synthesize_smul
#audit_axioms BookProof.Phi4.MomRankTwo.defect_split
#audit_axioms BookProof.Phi4.MomRankTwo.defectC_split
#audit_axioms BookProof.Phi4.MomRankTwo.innerHam_residual
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_sub
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_fin_two
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_fin_two_nonneg
#audit_axioms BookProof.Phi4.MomRankTwo.toComplex_mk
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_apply_re
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_apply_im
#audit_axioms BookProof.Phi4.MomRankTwo.toComplex_defectBound
#audit_axioms BookProof.Phi4.MomRankTwo.defectGram_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.defectPSD_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.defectPSD_00
#audit_axioms BookProof.Phi4.MomRankTwo.defectPSD_11
#audit_axioms BookProof.Phi4.MomRankTwo.defectPSD_det
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_defectPSD
#audit_axioms BookProof.Phi4.MomRankTwo.normSq_toCMat_apply
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_defectPSD_real
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_defectGram_le
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_speedMat
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_accMat
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_speedMat
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_accMat
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_e0_eq
#audit_axioms BookProof.Phi4.MomRankTwo.c1_zero
#audit_axioms BookProof.Phi4.MomRankTwo.c2_zero
#audit_axioms BookProof.Phi4.MomRankTwo.speedMat_rate
#audit_axioms BookProof.Phi4.MomRankTwo.accMat_rate
#audit_axioms BookProof.Phi4.MomRankTwo.speed_rate
#audit_axioms BookProof.Phi4.MomRankTwo.accel_rate
#audit_axioms BookProof.Phi4.MomRankTwo.norm_synthesize_defectC_e0
#audit_axioms BookProof.Phi4.MomRankTwo.norm_synthesize_defectC_le
#audit_axioms BookProof.Phi4.MomRankTwo.residual_bound
#audit_axioms BookProof.Phi4.MomRankTwo.state_error_bound
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_transvMat
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_transvMat
#audit_axioms BookProof.Phi4.MomRankTwo.transvMat_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.transvPSD_hermitian
#audit_axioms BookProof.Phi4.MomRankTwo.transvPSD_00
#audit_axioms BookProof.Phi4.MomRankTwo.transvPSD_11
#audit_axioms BookProof.Phi4.MomRankTwo.transvPSD_det
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_transvPSD
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_transvMat_le
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_transvSpeedMat
#audit_axioms BookProof.Phi4.MomRankTwo.normSqC_transvSpeed_le
#audit_axioms BookProof.Phi4.MomRankTwo.transvSpeedMat_rate
#audit_axioms BookProof.Phi4.MomRankTwo.zvec_norm_sq
#audit_axioms BookProof.Phi4.MomRankTwo.z_norm_sq
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_z
#audit_axioms BookProof.Phi4.MomRankTwo.hasDerivAt_zvec_c1
#audit_axioms BookProof.Phi4.MomRankTwo.seedProj_Vmat_zero
#audit_axioms BookProof.Phi4.MomRankTwo.toCMat_seedProjVmat_e0
#audit_axioms BookProof.Phi4.MomRankTwo.z_zero
#audit_axioms BookProof.Phi4.MomRankTwo.transv_speed_rate
#audit_axioms BookProof.Phi4.MomRankTwo.z_deriv_lower
#audit_axioms BookProof.Phi4.MomRankTwo.z_deriv2_bound
#audit_axioms BookProof.Phi4.MomRankTwo.z_velocity_lipschitz
#audit_axioms BookProof.Phi4.MomRankTwo.z_transverse_lower
#audit_axioms BookProof.Phi4.MomRankTwo.norm_pgLp_one_pos
#audit_axioms BookProof.Phi4.MomRankTwo.inner_pgLp_self
#audit_axioms BookProof.Phi4.MomRankTwo.norm_pgLp_one_sq_coe
#audit_axioms BookProof.Phi4.MomRankTwo.inner_pgLp_projE
#audit_axioms BookProof.Phi4.MomRankTwo.inner_pgLp_orthE
#audit_axioms BookProof.Phi4.MomRankTwo.inner_projE_orthE
#audit_axioms BookProof.Phi4.MomRankTwo.pyth
#audit_axioms BookProof.Phi4.MomRankTwo.projE_norm_sq
#audit_axioms BookProof.Phi4.MomRankTwo.inner_pgLp_norm_sq
#audit_axioms BookProof.Phi4.MomRankTwo.orthE_add
#audit_axioms BookProof.Phi4.MomRankTwo.orthE_norm_le
#audit_axioms BookProof.Phi4.MomRankTwo.synthesize_seedVec
#audit_axioms BookProof.Phi4.MomRankTwo.inner_pgLp_synthesize
#audit_axioms BookProof.Phi4.MomRankTwo.seedProj_Vmat_row_zero
#audit_axioms BookProof.Phi4.MomRankTwo.seedProj_Vmat_of_ne
#audit_axioms BookProof.Phi4.MomRankTwo.seedProj_Vmat_mulVec
#audit_axioms BookProof.Phi4.MomRankTwo.orthE_y
#audit_axioms BookProof.Phi4.MomRankTwo.orthE_flow_lower
#audit_axioms BookProof.Phi4.MomRankTwo.unitMomCont_return_interval

/-! ## `ChapterScalarOuter` -/

#audit_axioms BookProof.Phi4.Model.outerCore_dense
#audit_axioms BookProof.Phi4.Model.outer_symmetric
#audit_axioms BookProof.Phi4.Model.outer_flow
#audit_axioms BookProof.Phi4.Model.outer_zero_sector
#audit_axioms BookProof.Phi4.Model.outer_number_conserving
#audit_axioms BookProof.Phi4.Model.outer_vacuum_action
#audit_axioms BookProof.Phi4.Model.vacuum_norm
#audit_axioms BookProof.Phi4.Model.vacuum_energy_zero

/-! ## `ChapterScalarEnergy` -/

#audit_axioms BookProof.Phi4.Model.outer_nonneg
#audit_axioms BookProof.Phi4.Model.outer_positive_extension
#audit_axioms BookProof.Phi4.Model.outer_closure_nonneg
#audit_axioms BookProof.Phi4.Model.vacuum_ground

-- `Q2` items 1–2: the sectorwise lift and its outer gluing.
#audit_axioms BookProof.Phi4.Model.sector_gap
#audit_axioms BookProof.Phi4.Model.outer_gap_of_sector_gap
#audit_axioms BookProof.Phi4.Model.outer_gap_of_sector_gap_sub

/-! ## `ChapterScalarParityL2` (`Q1` item 4, closed form) -/

#audit_axioms BookProof.Phi4.parityL2_pgLp
#audit_axioms BookProof.Phi4.parityL2_coreRot
#audit_axioms BookProof.Phi4.fieldParityL2_extends
#audit_axioms BookProof.Phi4.spatialParityL2_extends
#audit_axioms BookProof.Phi4.fieldParityL2_comm_innerHam
#audit_axioms BookProof.Phi4.spatialParityL2_comm_innerHam
#audit_axioms BookProof.Phi4.fieldParityL2_mem_clDom
#audit_axioms BookProof.Phi4.fieldParityL2_clExt
#audit_axioms BookProof.Phi4.spatialParityL2_mem_clDom
#audit_axioms BookProof.Phi4.spatialParityL2_clExt
#audit_axioms BookProof.Phi4.fieldParity_vacuumCore
#audit_axioms BookProof.Phi4.spatialParity_vacuumCore
#audit_axioms BookProof.Phi4.fieldParityL2_vacuumCore
#audit_axioms BookProof.Phi4.spatialParityL2_vacuumCore
#audit_axioms BookProof.Phi4.fieldParityL2_vacuumCore_clDom
#audit_axioms BookProof.Phi4.fieldParityL2_clExt_vacuumCore
#audit_axioms BookProof.Phi4.spatialParityL2_clExt_vacuumCore

/-! ## `ChapterScalarZeroVacuum` (`Q2` item 3: the closed gap and vacuum uniqueness) -/

#audit_axioms BookProof.Phi4.mem_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.isClosed_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.momCont_outer_gap_zeroVacuum
#audit_axioms BookProof.Phi4.momCont_zeroVacuum_closure_gap
#audit_axioms BookProof.Phi4.zeroVacuumSubspace_clExt_mem
#audit_axioms BookProof.Phi4.clExt_vacuumClm
#audit_axioms BookProof.Phi4.sectorZero_smul_vacuum
#audit_axioms BookProof.Phi4.momCont_vacuum_unique_ground
#audit_axioms BookProof.Phi4.momCont_zeroVacuum_norm_gap
#audit_axioms BookProof.Phi4.fockEval_zero_vacuum_ne_zero
#audit_axioms BookProof.Phi4.sup_vacuumLine_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.disjoint_vacuumLine_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.vacuumLine_isCompl_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.vacuumLine_clExt_mem
#audit_axioms BookProof.Phi4.momCont_clExt_eq_zero_iff
#audit_axioms BookProof.Phi4.momCont_gap_modulo_vacuumLine

/-! ## `ChapterScalarSpectral` (`Q2` item 3, spectral side: the orthogonal vacuum split) -/

#audit_axioms BookProof.Phi4.vacuum_single
#audit_axioms BookProof.Phi4.inner_vacuum_eq
#audit_axioms BookProof.Phi4.norm_vacuum_component
#audit_axioms BookProof.Phi4.inner_vacuum_vacuum
#audit_axioms BookProof.Phi4.vacuumLine_orthogonal_zeroVacuum
#audit_axioms BookProof.Phi4.orthogonal_le_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.orthogonal_vacuumLine_eq_zeroVacuumSubspace
#audit_axioms BookProof.Phi4.orthogonal_isCompl_vacuumLine
#audit_axioms BookProof.Phi4.vacuumProj_apply
#audit_axioms BookProof.Phi4.vacuumProj_idem
#audit_axioms BookProof.Phi4.vacuumProj_comp_self
#audit_axioms BookProof.Phi4.vacuumProj_mem
#audit_axioms BookProof.Phi4.vacuumProj_eq_self_of_mem
#audit_axioms BookProof.Phi4.inner_vacuumProj_left
#audit_axioms BookProof.Phi4.norm_vacuumProj
#audit_axioms BookProof.Phi4.range_vacuumProj
#audit_axioms BookProof.Phi4.mem_ker_vacuumProj
#audit_axioms BookProof.Phi4.vacuumProj_add_compl
#audit_axioms BookProof.Phi4.mem_clDom_of_mem_vacuumLine
#audit_axioms BookProof.Phi4.clExt_vacuumProjClm
#audit_axioms BookProof.Phi4.vacuumProj_clExt_eq_zero
#audit_axioms BookProof.Phi4.orthogonal_clExt_mem
#audit_axioms BookProof.Phi4.momCont_orthogonal_norm_gap
#audit_axioms BookProof.Phi4.vacuumProj_eq_self_of_clExt_eq_zero
#audit_axioms BookProof.Phi4.momCont_orthogonal_spectral_split
#audit_axioms BookProof.Phi4.momCont_orthogonal_spectral_decomposition

/-! ## `ChapterScalarWindows` -/

#audit_axioms BookProof.Phi4.Model.window_le_domain
#audit_axioms BookProof.Phi4.Model.window_solve_convergence

/-! ## `ChapterScalarSectorOps` -/

#audit_axioms BookProof.Phi4.Model.derPow_succ
#audit_axioms BookProof.Phi4.Model.derPow_add
#audit_axioms BookProof.Phi4.Model.derPow_smul
#audit_axioms BookProof.Phi4.Model.derPow_subtype
#audit_axioms BookProof.Phi4.Model.pushOp_add
#audit_axioms BookProof.Phi4.Model.pushOp_smul
#audit_axioms BookProof.Phi4.Model.sectorOp_add
#audit_axioms BookProof.Phi4.Model.sectorOp_smul
#audit_axioms BookProof.Phi4.Model.fockSectorOp_add
#audit_axioms BookProof.Phi4.Model.fockSectorOp_smul
#audit_axioms BookProof.Phi4.Model.cbosonicSectorOp_add
#audit_axioms BookProof.Phi4.Model.cbosonicSectorOp_smul
#audit_axioms BookProof.Phi4.Model.cbosonicSectorOp_subtype
#audit_axioms BookProof.Phi4.Model.hbosonicFockOp_add_scalar
#audit_axioms BookProof.Phi4.Model.derPow_one
#audit_axioms BookProof.Phi4.Model.inclPow_one
#audit_axioms BookProof.Phi4.Model.sectorOp_one
#audit_axioms BookProof.Phi4.Model.cbosonicSectorOp_oneParticle
#audit_axioms BookProof.Phi4.Model.outerHam_add_const
#audit_axioms BookProof.Phi4.Model.outerHam_oneParticle_eq
#audit_axioms BookProof.Phi4.Model.coreDer_tmul
#audit_axioms BookProof.Phi4.Model.derPow_coreDer
#audit_axioms BookProof.Phi4.Model.tensor_map_head_tail
#audit_axioms BookProof.Phi4.Model.coreDer_comm
#audit_axioms BookProof.Phi4.Model.mem_fockSectorDom_of_core
#audit_axioms BookProof.Phi4.Model.fockSectorOp_apply_of_coreRep
#audit_axioms BookProof.Phi4.Model.exists_coreRep_of_mem_fockSectorDom
#audit_axioms BookProof.Phi4.Model.fockSectorOp_mem_fockSectorDom
#audit_axioms BookProof.Phi4.Model.fockSectorOp_comm
#audit_axioms BookProof.Phi4.Model.cbosonicSectorOp_mem_fockSectorDom
#audit_axioms BookProof.Phi4.Model.cbosonicSectorOp_comm
#audit_axioms BookProof.Phi4.Model.hbosonicFockOp_apply
#audit_axioms BookProof.Phi4.Model.hbosonicFockOp_mem_dom
#audit_axioms BookProof.Phi4.Model.hbosonicFockOp_comm
#audit_axioms BookProof.Phi4.Model.innerHamPoly
#audit_axioms BookProof.Phi4.Model.innerHamCore
#audit_axioms BookProof.Phi4.Model.innerHamCore_coe
#audit_axioms BookProof.Phi4.Model.subtype_innerHamCore
#audit_axioms BookProof.Phi4.Model.outerHam_eq_hbosonicFockOp_core

/-! ## `ChapterScalarPerturbation` -/

#audit_axioms BookProof.Phi4.Perturbation.interactionConj
#audit_axioms BookProof.Phi4.Perturbation.coreDer_interaction_lift
#audit_axioms BookProof.Phi4.Perturbation.fockSectorOp_interaction_lift
#audit_axioms BookProof.Phi4.Perturbation.flow_add_sub_flow_eq_integral
#audit_axioms BookProof.Phi4.Perturbation.flow_perturbation_second_order
#audit_axioms BookProof.Phi4.Perturbation.firstOrderDysonTerm
#audit_axioms BookProof.Phi4.Perturbation.flow_perturbation_hasDerivAt
#audit_axioms BookProof.Phi4.Perturbation.twoParticle_first_order_tensor_identity
#audit_axioms BookProof.Phi4.Perturbation.dysonTerm
#audit_axioms BookProof.Phi4.Perturbation.flow_perturbation_dyson_remainder

/-! ## `ChapterScalarPacketForm` -/

#audit_axioms BookProof.Phi4.packetGram_isSymm
#audit_axioms BookProof.Phi4.packetKinetic_comm
#audit_axioms BookProof.Phi4.packetKineticMat_isSymm
#audit_axioms BookProof.Phi4.packetGram_mul_packetDualKinetic
#audit_axioms BookProof.Phi4.packetWall_isSymm
#audit_axioms BookProof.Phi4.packetMixed_comm
#audit_axioms BookProof.Phi4.packetMixed_eq_ordered_product
#audit_axioms BookProof.Phi4.packetMixed_smul
#audit_axioms BookProof.Phi4.packetNormalizedMixed_smul
#audit_axioms BookProof.Phi4.isHermCol_packetModeCol
#audit_axioms BookProof.Phi4.isPosCol_of_block
#audit_axioms BookProof.Phi4.isPosCol_packetModeCol
#audit_axioms BookProof.Phi4.packetQuantumOp_vac
#audit_axioms BookProof.Phi4.packetQuantumOp_symmetricOn
#audit_axioms BookProof.Phi4.packetQuantumOp_quadForm_nonneg
#audit_axioms BookProof.Phi4.packetQuantumOp_domain_dense
#audit_axioms BookProof.Phi4.packetQuantumOp_isPositiveSelfAdjointExtension
#audit_axioms BookProof.Phi4.inner_packetExchangeOp_left
#audit_axioms BookProof.Phi4.inner_packetExchange_symm
#audit_axioms BookProof.Phi4.isPosCol_packetModeCol_of_psd
#audit_axioms BookProof.Phi4.packetQuantumOpOfPackets_quadForm_nonneg
#audit_axioms BookProof.Phi4.packetQuantumOpOfPackets_isPositiveSelfAdjointExtension
#audit_axioms BookProof.Phi4.packetBlockPSD_of_inputs
#audit_axioms BookProof.Phi4.packetQuantumOpOfPackets_quadForm_nonneg_of_inputs
#audit_axioms BookProof.Phi4.packetQuantumOpOfPackets_isPositiveSelfAdjointExtension_of_inputs
#audit_axioms BookProof.Phi4.re_integral_nonneg_of_pointwise
#audit_axioms BookProof.Phi4.packetWallDiagonalNonneg
#audit_axioms BookProof.Phi4.packetKinetic_diagonal_re_nonneg
#audit_axioms BookProof.Phi4.packetBlockPSD_of_kineticGramPSD
#audit_axioms BookProof.Phi4.packetQuantumOpOfPackets_isPositiveSelfAdjointExtension_of_kinetic
#audit_axioms BookProof.Phi4.IsRealValued.lineDeriv
#audit_axioms BookProof.Phi4.memLp_re_schwartz
#audit_axioms BookProof.Phi4.integral_mul_eq_ofReal_integral_re
#audit_axioms BookProof.Phi4.inner_toLp
#audit_axioms BookProof.Phi4.kineticGramPSD_of_real

/-! ## `ChapterScalarPacketFamily` (`Q1` item 5: the packet family and its exchange term) -/

#audit_axioms BookProof.Phi4.packetBlockFam_eq_kinetic_add_diagonal
#audit_axioms BookProof.Phi4.packetModeColFam_eq_zero
#audit_axioms BookProof.Phi4.isHermCol_packetModeColFam
#audit_axioms BookProof.Phi4.isSymm_of_posSemidef
#audit_axioms BookProof.Phi4.sesqui_re_eq
#audit_axioms BookProof.Phi4.posSemidef_sum_re_nonneg
#audit_axioms BookProof.Phi4.posSemidef_sesqui_re_nonneg
#audit_axioms BookProof.Phi4.sum_fin_ite_eq_sum_finset
#audit_axioms BookProof.Phi4.isPosCol_packetModeColFam
#audit_axioms BookProof.Phi4.kineticFam_posSemidef_of_real
#audit_axioms BookProof.Phi4.wallFam_diagonal_nonneg
#audit_axioms BookProof.Phi4.packetFamilyPSD_of_real
#audit_axioms BookProof.Phi4.isHermCol_packetFamily
#audit_axioms BookProof.Phi4.isPosCol_packetFamily
#audit_axioms BookProof.Phi4.packetFamilyOp_symmetricOn
#audit_axioms BookProof.Phi4.packetFamily_quadForm_nonneg
#audit_axioms BookProof.Phi4.packetFamily_friedrichs_extension
#audit_axioms BookProof.Phi4.packetFamily_friedrichs_extension_of_real
#audit_axioms BookProof.Phi4.toLp_add_eq
#audit_axioms BookProof.Phi4.toLp_smul_eq
#audit_axioms BookProof.Phi4.packetExchangeIdx_swap
#audit_axioms BookProof.Phi4.inner_packetExchangeTerm_left
#audit_axioms BookProof.Phi4.inner_packetExchangeFam_symm
#audit_axioms BookProof.Phi4.coe_packetExchangeOpFam
#audit_axioms BookProof.Phi4.packetExchangeOpFam_symmetricOn
#audit_axioms BookProof.Phi4.inner_packetFamilyOpWithExchange_symm
#audit_axioms BookProof.Phi4.packetExchangeFam_two
#audit_axioms BookProof.Phi4.packetGramFam_two
#audit_axioms BookProof.Phi4.packetKineticFam_two
#audit_axioms BookProof.Phi4.packetWallFam_two
#audit_axioms BookProof.Phi4.packetBlockFam_two_zero_zero
#audit_axioms BookProof.Phi4.packetBlockFam_two_one_one
#audit_axioms BookProof.Phi4.packetBlockFam_two_zero_one

/-! ## `ChapterScalarExchangeNegativity` (`Q1` item 5: the exchange term is not positive) -/

#audit_axioms BookProof.Phi4.toLp_sub_eq
#audit_axioms BookProof.Phi4.twoModeConf_apply_of_ne
#audit_axioms BookProof.Phi4.twoModeConf_inj
#audit_axioms BookProof.Phi4.twoModeState_ne_zero
#audit_axioms BookProof.Phi4.dn_zero_twoModeConf
#audit_axioms BookProof.Phi4.dn_one_twoModeConf
#audit_axioms BookProof.Phi4.up_zero_twoModeConf
#audit_axioms BookProof.Phi4.up_one_twoModeConf
#audit_axioms BookProof.Phi4.annA_zero_twoModeState
#audit_axioms BookProof.Phi4.annA_one_twoModeState
#audit_axioms BookProof.Phi4.creA_zero_twoModeState
#audit_axioms BookProof.Phi4.creA_one_twoModeState
#audit_axioms BookProof.Phi4.support_twoModeState
#audit_axioms BookProof.Phi4.inner_twoModeState
#audit_axioms BookProof.Phi4.sqrt_two_sq
#audit_axioms BookProof.Phi4.packetExchangeTerm_apply_two_zero
#audit_axioms BookProof.Phi4.packetExchangeTerm_apply_zero_two
#audit_axioms BookProof.Phi4.packetExchangeTerm_apply_zero_two_zero
#audit_axioms BookProof.Phi4.packetExchangeTerm_apply_two_zero_zero
#audit_axioms BookProof.Phi4.packetExchangeFam_two_trial_eigen
#audit_axioms BookProof.Phi4.inner_exchangeTrial_neg
#audit_axioms BookProof.Phi4.packetExchangeFam_two_not_nonneg

/-! ## `ChapterScalarInnerSpectral` (`Q2`: the vacuum picture is degenerate for the inner Hamiltonian) -/

#audit_axioms BookProof.Phi4.momCont_inner_norm_gap
#audit_axioms BookProof.Phi4.momCont_inner_clExt_eq_zero_iff
#audit_axioms BookProof.Phi4.momCont_inner_zero_line_eq_bot
#audit_axioms BookProof.Phi4.momCont_inner_spectral_resolution
#audit_axioms BookProof.Phi4.momCont_inner_no_low_eigenvalues

/-! ## `ChapterScalarSpectralMeasure` (`Q2`: the Borel spectral measure of the outer Hamiltonian) -/

#audit_axioms BookProof.Phi4.outerStoneFlow_isSelfAdjointExtension
#audit_axioms BookProof.Phi4.outerStoneFlow_isStoneFlow
#audit_axioms BookProof.Phi4.outerStoneFlow_eq_stoneU
#audit_axioms BookProof.Phi4.outerCayley_isStarNormal
#audit_axioms BookProof.Phi4.star_outerCayleyCLM
#audit_axioms BookProof.Phi4.outerCayley_mem_unitary
#audit_axioms BookProof.Phi4.outerCayley_spectrum_norm
#audit_axioms BookProof.Phi4.cayleyInv_im_eq_zero
#audit_axioms BookProof.Phi4.outerEnergy_coe
#audit_axioms BookProof.Phi4.measurable_outerEnergy
#audit_axioms BookProof.Phi4.cayleySpectralMeasure_univ
#audit_axioms BookProof.Phi4.outerSpectralMeasure_univ
#audit_axioms BookProof.Phi4.outerSpectralMeasure_eq_zero_iff
#audit_axioms BookProof.Phi4.outerSpectralMeasure_integral
#audit_axioms BookProof.Phi4.outerSpectralMeasure_integral_cfc
#audit_axioms BookProof.Phi4.outerSpectralMeasure_resolvent_symbol
#audit_axioms BookProof.Phi4.spectrumBump_apply
#audit_axioms BookProof.Phi4.norm_spectrumBump
#audit_axioms BookProof.Phi4.spectrumBumpR_le_one
#audit_axioms BookProof.Phi4.spectrumBump_antitone
#audit_axioms BookProof.Phi4.spectrumBump_support
#audit_axioms BookProof.Phi4.spectralMeasure_singleton_eq_zero_of_injective
#audit_axioms BookProof.Phi4.outerCayley_sub_one_injective
#audit_axioms BookProof.Phi4.outerCayley_spectralMeasure_singleton_one_eq_zero
#audit_axioms BookProof.Phi4.outerSpectralMeasure_integral_resolvent
#audit_axioms BookProof.Phi4.outerSpectralMeasure_integral_resolvent_res

-- `R2` (see `PHI4_IMPROVEMENT_PLAN.md`): the outer and inner spectral PVMs.
#audit_axioms BookProof.ChapterPvmMeasure.Pvm.map
#audit_axioms BookProof.ChapterPvmMeasure.Pvm.pvmMeasure_map
#audit_axioms BookProof.Phi4.outerPvm
#audit_axioms BookProof.Phi4.outerPvm_p_apply
#audit_axioms BookProof.Phi4.pvmMeasure_outerPvm
#audit_axioms BookProof.Phi4.outerBorelCalculus_indep_at_one
#audit_axioms BookProof.Phi4.innerSelfAdjoint
#audit_axioms BookProof.Phi4.innerStoneFlow
#audit_axioms BookProof.Phi4.innerCayleyCLM
#audit_axioms BookProof.Phi4.innerPvm
#audit_axioms BookProof.Phi4.pvmMeasure_innerPvm

-- `R3` (see `PHI4_IMPROVEMENT_PLAN.md`): window flow convergence at a single time
-- and the shift-invert Crouzeix domains of the scalar model.
#audit_axioms BookProof.Phi4.window_flow_tendsto
#audit_axioms BookProof.Phi4.window_flow_tendsto_of_strongResAt
#audit_axioms BookProof.Phi4.phi4_sirk_crouzeix_domain
#audit_axioms BookProof.Phi4.phi4_sirk_flow_error_bound
#audit_axioms BookProof.Phi4.phi4_sirk_flow_error_tendsto_zero
#audit_axioms BookProof.Phi4.phi4_sirk_crouzeix_domain_complex

-- `R4` (see `PHI4_IMPROVEMENT_PLAN.md`): the combined momentum and wall floor
-- and the sharp unit odd-parity floor `39/64`.
#audit_axioms BookProof.Phi4.dispersion_wall_combined_floor
#audit_axioms BookProof.Phi4.combined_floor_mono
#audit_axioms BookProof.Phi4.dispersion_wall_single_well
#audit_axioms BookProof.Phi4.harmonic_lower_bound_odd_half
#audit_axioms BookProof.Phi4.unitMomCont_inner_gap_odd
#audit_axioms BookProof.Phi4.unitMomCont_oddSeed_column
#audit_axioms BookProof.Phi4.unitMomCont_oddSeed_expectation
#audit_axioms BookProof.Phi4.unitMomCont_vacuum_expectation
#audit_axioms BookProof.Phi4.phi4_seeded_ritz_error
#audit_axioms BookProof.Phi4.phi4_seeded_ritz_error_odd
#audit_axioms BookProof.Phi4.phi4_seeded_ritz_error_vacuum
#audit_axioms BookProof.Phi4.unitMomCont_closure_floor_odd

-- `S1` (`ChapterScalarAmplitudeDefect`): general finite-rank Duhamel state/amplitude/restart
-- and orthogonality-defect bounds.
#audit_axioms BookProof.Phi4.duhamel_inner_eq
#audit_axioms BookProof.Phi4.duhamel_inner_eq_all
#audit_axioms BookProof.Phi4.duhamel_state_error_bound
#audit_axioms BookProof.Phi4.duhamel_signed_amplitude_bound
#audit_axioms BookProof.Phi4.duhamel_signed_amplitude_bound_near
#audit_axioms BookProof.Phi4.return_prob_error_of_amplitude_error
#audit_axioms BookProof.Phi4.norm_sq_sub_of_orthogonality_defect
#audit_axioms BookProof.Phi4.restarted_duhamel_state_error_bound

-- `S2` (`ChapterScalarSpectralPvm`): inner Cayley independence, gap PVM vanishing,
-- and zero-energy eigenprojection identity.
#audit_axioms BookProof.Phi4.innerCayley_sub_one_injective
#audit_axioms BookProof.Phi4.innerCayley_spectralMeasure_singleton_one_eq_zero
#audit_axioms BookProof.Phi4.innerBorelCalculus_indep_at_one
#audit_axioms BookProof.Phi4.not_mem_spectrum_cayley_of_coercive
#audit_axioms BookProof.Phi4.innerPvm_Iio_contGap_eq_zero
#audit_axioms BookProof.Phi4.outerPvm_Iio_zero_eq_zero
#audit_axioms BookProof.Phi4.outerPvm_Ioo_zero_contGap_eq_zero
#audit_axioms BookProof.Phi4.outerPvm_singleton_zero_eq_vacuumProj

-- `S3` / `S4` (`ChapterScalarSirkIntegration`, `ChapterSecondQuantizationFriedrichs`):
-- `C = 1` / leaky SIRK bounds, `outerStoneFlow = Γ(innerStoneFlow)`, `n`-particle tensor-power
-- return probability error, and outer `Γ(P)` parity commutation.
#audit_axioms BookProof.Phi4.phi4_sirk_error_bound_selfAdjoint
#audit_axioms BookProof.Phi4.phi4_sirk_error_bound_leaky
#audit_axioms BookProof.Phi4.momCont_innerStoneFlow_eq_friedrichs
#audit_axioms BookProof.Phi4.momCont_outerStoneFlow_eq_gammaBosonic
#audit_axioms BookProof.Phi4.momCont_outer_purePow_return_amplitude
#audit_axioms BookProof.Phi4.momCont_outer_return_prob_error
#audit_axioms BookProof.Phi4.fieldParityL2_comm_innerStoneFlow
#audit_axioms BookProof.Phi4.spatialParityL2_comm_innerStoneFlow
#audit_axioms BookProof.Phi4.outerFieldParity_comm_outerStoneFlow
#audit_axioms BookProof.Phi4.outerSpatialParity_comm_outerStoneFlow
#audit_axioms BookProof.SecondQuantizationFriedrichs.dGamma_friedrichs_eq_closure
#audit_axioms BookProof.SecondQuantizationFriedrichs.gammaFock_stoneU_eq_friedrichs_stoneU
#audit_axioms BookProof.SecondQuantizationFriedrichs.hbosonic_dGamma_friedrichs_eq_closure
#audit_axioms BookProof.SecondQuantizationFriedrichs.gammaBosonic_stoneU_eq_friedrichs_stoneU

-- `S7` (`ChapterScalarCrtCertificate`) and `ChapterScalarExchangeChain`:
#audit_axioms BookProof.Phi4.neumann_inv_perturbation
#audit_axioms BookProof.Phi4.dyadic_crt_exact_recovery
#audit_axioms BookProof.Phi4.dyadic_crt_matrix_exact_recovery
#audit_axioms BookProof.Phi4.phi4_crt_duhamel_return_bound
#audit_axioms BookProof.Phi4.phi4_dyadic_crt_duhamel_return_bound
#audit_axioms BookProof.Phi4.packetExchangeFam_two_unbounded_below

-- `U1` (`ChapterScalarSpectralPvm`): bounded and unbounded Borel functional calculus,
-- Stone flow = `exp (-i t E)`, resolvent recovery, and unitary PVM commutation.
#audit_axioms BookProof.Phi4.borelCalculus_add
#audit_axioms BookProof.Phi4.borelCalculus_smul
#audit_axioms BookProof.Phi4.borelCalculus_sub
#audit_axioms BookProof.Phi4.star_cayleyCLM
#audit_axioms BookProof.Phi4.cayley_mem_unitary
#audit_axioms BookProof.Phi4.cayley_spectrum_norm
#audit_axioms BookProof.Phi4.cayley_sub_one_injective
#audit_axioms BookProof.Phi4.cayley_spectralMeasure_singleton_one_eq_zero
#audit_axioms BookProof.Phi4.cayley_borelCalculus_indep_at_one
#audit_axioms BookProof.Phi4.energyOfCayley
#audit_axioms BookProof.Phi4.measurable_energyOfCayley
#audit_axioms BookProof.Phi4.energyOfCayley_coe
#audit_axioms BookProof.Phi4.energyOfCayley_add_I_inv
#audit_axioms BookProof.Phi4.energyOfCayley_sub_I_inv
#audit_axioms BookProof.Phi4.norm_energyOfCayley_add_I_inv_le
#audit_axioms BookProof.Phi4.norm_energyOfCayley_sub_I_inv_le
#audit_axioms BookProof.Phi4.borelCalculus_inv_energy_add_I
#audit_axioms BookProof.Phi4.borelCalculus_inv_energy_sub_I
#audit_axioms BookProof.Phi4.innerBorelCalculus_res_neg_one_eq
#audit_axioms BookProof.Phi4.outerBorelCalculus_res_neg_one_eq
#audit_axioms BookProof.Phi4.borelCalculus_exp_eq_stoneU
#audit_axioms BookProof.Phi4.innerBorelCalculus_exp_eq_innerStoneFlow
#audit_axioms BookProof.Phi4.outerBorelCalculus_exp_eq_outerStoneFlow
#audit_axioms BookProof.Phi4.unboundedBorelDom
#audit_axioms BookProof.Phi4.unboundedBorelApply
#audit_axioms BookProof.Phi4.tendsto_unboundedBorelApply
#audit_axioms BookProof.Phi4.norm_sq_unboundedBorelApply
#audit_axioms BookProof.Phi4.unboundedBorelApply_of_bounded
#audit_axioms BookProof.Phi4.unboundedBorelApply_id
#audit_axioms BookProof.Phi4.innerUnboundedBorel
#audit_axioms BookProof.Phi4.outerUnboundedBorel
#audit_axioms BookProof.Phi4.cfcHom_comm_of_comm_unitary
#audit_axioms BookProof.Phi4.spectralMeasure_unitary_eq
#audit_axioms BookProof.Phi4.borelCalculus_comm_of_comm_unitary
#audit_axioms BookProof.Phi4.pvm_comm_of_comm_unitary

-- `U2a` (`ChapterScalarOddGap`): general `(λ, v)` odd-parity quartic floor `contGapOdd p`.
#audit_axioms BookProof.Phi4.harmonic_lower_bound_odd_poly
#audit_axioms BookProof.Phi4.harmonic_lower_bound_odd
#audit_axioms BookProof.Phi4.contGapOdd
#audit_axioms BookProof.Phi4.contGapOdd_pos
#audit_axioms BookProof.Phi4.contGapOdd_unit
#audit_axioms BookProof.Phi4.momCont_inner_gap_odd
#audit_axioms BookProof.Phi4.momCont_closure_floor_odd

-- `U2b` (`ChapterScalarMomentumGap`, `ChapterScalarFourierIntegral`):
-- general `(λ, v)` closure dispersion-wall floor & ball-mass transfer.
#audit_axioms BookProof.Phi4.momCont_closure_dispersion_wall_floor
#audit_axioms BookProof.Phi4.momCont_closure_dispersion_wall_single_well
#audit_axioms BookProof.Phi4.coreGrad_inner_eq_sum_momContGrad_norm_sq
#audit_axioms BookProof.Phi4.dispersion_wall_floor_of_ball_mass
#audit_axioms BookProof.Phi4.dispersion_wall_single_well_of_ball_mass

-- `U2c` (`ChapterScalarSirkIntegration`): unitary PVM parity commutation & outer `Γ(conjL2)`.
#audit_axioms BookProof.Phi4.unitary_comm_cayley_of_comm_stoneU
#audit_axioms BookProof.Phi4.fieldParityL2_comm_innerPvm
#audit_axioms BookProof.Phi4.spatialParityL2_comm_innerPvm
#audit_axioms BookProof.Phi4.outerFieldParity_comm_outerPvm
#audit_axioms BookProof.Phi4.outerSpatialParity_comm_outerPvm
#audit_axioms BookProof.Phi4.outerConj
#audit_axioms BookProof.Phi4.outerConj_apply
#audit_axioms BookProof.Phi4.outerConj_involutive
#audit_axioms BookProof.Phi4.norm_outerConj
#audit_axioms BookProof.Phi4.inner_outerConj
#audit_axioms BookProof.Phi4.outerConj_purePowBosonicState
#audit_axioms BookProof.Phi4.outerConj_outerStoneFlow

-- `U3` (`ChapterScalarSirkIntegration`, `ChapterScalarMomRankTwo`):
-- corpus SIRK Crouzeix / budget / restart / window-cutoff bounds & rational `uSirk` witness.
#audit_axioms BookProof.Phi4.phi4_sirk_numericalBall_error_bound
#audit_axioms BookProof.Phi4.phi4_sirk_numericalRange_decay_bound
#audit_axioms BookProof.Phi4.phi4_sirk_budget_nonGrowth
#audit_axioms BookProof.Phi4.phi4_sirk_shifts_positive
#audit_axioms BookProof.Phi4.phi4_sirk_restart_accumulation
#audit_axioms BookProof.Phi4.phi4_window_singleTime_shiftInvert_tendsto
#audit_axioms BookProof.Phi4.phi4_window_flow_error_bound
#audit_axioms BookProof.Phi4.phi4_window_return_prob_error_bound
#audit_axioms BookProof.Phi4.phi4_window_zero_leakage_of_mem_window
#audit_axioms BookProof.Phi4.MomRankTwo.hWinSymQ
#audit_axioms BookProof.Phi4.MomRankTwo.hWinSymQ_eq_metric_mul_hWin
#audit_axioms BookProof.Phi4.MomRankTwo.hWinSymQ_symm
#audit_axioms BookProof.Phi4.MomRankTwo.res5RealQ
#audit_axioms BookProof.Phi4.MomRankTwo.res5RealQ_isRatShiftInvert
#audit_axioms BookProof.Phi4.MomRankTwo.hWinSymQ_lowerBounded
#audit_axioms BookProof.Phi4.MomRankTwo.res5RealQ_opBound
#audit_axioms BookProof.Phi4.MomRankTwo.phi4_rank2_uSirk_error_bound

-- `U4b` (`ChapterScalarCrtCertificate`): dyadic CRT & Horner interval return certificates.
#audit_axioms BookProof.Phi4.dyadic_den_dvd_pow_two
#audit_axioms BookProof.Phi4.crtSystem_3_5_7_11
#audit_axioms BookProof.Phi4.crtSystem_3_5_7_11_modulus
#audit_axioms BookProof.Phi4.phi4_ieee_dyadic_crt_duhamel_return_bound
#audit_axioms BookProof.Phi4.phi4_rank2_dyadic_crt_return_certificate
#audit_axioms BookProof.Phi4.phi4_horner_certInterval_duhamel_return_bound

-- `V1` (`ChapterScalarSirkIntegration`): a-priori SIRK rank-decay bounds.
#audit_axioms BookProof.Phi4.numBallLE_shiftInvertC
#audit_axioms BookProof.Phi4.numRange_subset_realSegment_shiftInvert_edge
#audit_axioms BookProof.Phi4.innerSelfAdjoint_floor
#audit_axioms BookProof.Phi4.phi4_shiftInvert_numBall
#audit_axioms BookProof.Phi4.phi4_sirk_apriori_realShift_decay
#audit_axioms BookProof.Phi4.cauchy_coeff_bound
#audit_axioms BookProof.Phi4.phi4_flowSymbol
#audit_axioms BookProof.Phi4.phi4_flowSymbol_taylor_bound
#audit_axioms BookProof.Phi4.phi4_sirk_apriori_complexShift_decay
#audit_axioms BookProof.Phi4.phi4_flowSymbol_leftHalfPlane_taylor_bound
#audit_axioms BookProof.Phi4.phi4_sirk_apriori_leftHalfPlane_decay

-- `V2`/`V3a` (`ChapterScalarSirkIntegration`, `ChapterScalarCrtCertificate`): vector tail and
-- operator-exponential Taylor remainder.
#audit_axioms BookProof.Phi4.phi4_window_duhamel_vector_tail
#audit_axioms BookProof.Phi4.norm_apply_exp_sub_taylor_le
#audit_axioms BookProof.Phi4.phi4_taylor_duhamel_return_bound
#audit_axioms BookProof.Phi4.phi4_taylor_duhamel_return_bound_near

-- `V2` (`ChapterScalarWindows`, `ChapterScalarSirkIntegration`): polynomial-degree window,
-- boundary-band degree shift, and vector-specific cutoff rate.
#audit_axioms BookProof.Phi4.totalDegree_pderiv_le
#audit_axioms BookProof.Phi4.totalDegree_derOp_le
#audit_axioms BookProof.Phi4.totalDegree_momOp_le
#audit_axioms BookProof.Phi4.totalDegree_momOp_sq_le
#audit_axioms BookProof.Phi4.totalDegree_form_momContModel_le_two
#audit_axioms BookProof.Phi4.totalDegree_innerHam_poly_le
#audit_axioms BookProof.Phi4.polyWindow
#audit_axioms BookProof.Phi4.polyWindow_finiteDimensional
#audit_axioms BookProof.Phi4.pgLp_mem_polyWindow
#audit_axioms BookProof.Phi4.polyWindow_le_core
#audit_axioms BookProof.Phi4.polyWindow_le_domain
#audit_axioms BookProof.Phi4.polyWindow_mono
#audit_axioms BookProof.Phi4.phi4_window_boundary_band_bound
#audit_axioms BookProof.Phi4.phi4_window_polyWindow_truncDefect_eq_zero
#audit_axioms BookProof.Phi4.phi4_window_cutoff_rate_of_moment_bound

-- `V2` (`ChapterScalarWindows`, `ChapterScalarSirkIntegration`): Hermite number-moment
-- Chebyshev passage and the unconditional moment-based cutoff rate.
#audit_axioms BookProof.Phi4.totalDeg_eq_degree
#audit_axioms BookProof.Phi4.polyWindow_eq_monomialSpanLp
#audit_axioms BookProof.Phi4.gsSpan_coreFamily_eq_galerkinSpan
#audit_axioms BookProof.Phi4.polyWindow_eq_galerkinSpan
#audit_axioms BookProof.Phi4.hermiteMvLp_mem_polyWindow_of_totalDeg_le
#audit_axioms BookProof.Phi4.hermiteMvLp_mem_orthogonal_polyWindow_of_totalDeg_gt
#audit_axioms BookProof.Phi4.coef_sub_projOp_polyWindow
#audit_axioms BookProof.Phi4.hn_sub_projOp_polyWindow_le
#audit_axioms BookProof.Phi4.polyWindow_term_le
#audit_axioms BookProof.Phi4.norm_sq_sub_projOp_polyWindow_le
#audit_axioms BookProof.Phi4.phi4PolyHam
#audit_axioms BookProof.Phi4.phi4PolyHam_apply
#audit_axioms BookProof.Phi4.phi4PolyHam_ladderOrd
#audit_axioms BookProof.Phi4.phi4LadderOrder
#audit_axioms BookProof.Phi4.phi4LadderOrder_spec
#audit_axioms BookProof.Phi4.phi4LadderConst
#audit_axioms BookProof.Phi4.phi4LadderConst_nonneg
#audit_axioms BookProof.Phi4.hn_phi4PolyHam_le
#audit_axioms BookProof.Phi4.phi4PolyHam_agree
#audit_axioms BookProof.Phi4.phi4_window_residual_le_of_hn_moment
#audit_axioms BookProof.Phi4.phi4_window_cutoff_rate_of_hn_moment_integral
#audit_axioms BookProof.Phi4.phi4_window_cutoff_rate_of_hn_moment_bound
#audit_axioms BookProof.Phi4.phi4_window_return_prob_error_of_hn_moment_integral
#audit_axioms BookProof.Phi4.phi4_window_return_prob_error_of_hn_moment_bound
#audit_axioms BookProof.Phi4.hn_polyWindow_le
#audit_axioms BookProof.Phi4.phi4_window_hn_moment_bound
#audit_axioms BookProof.Phi4.phi4_window_return_prob_error_unconditional

-- `V3b` (`ChapterScalarLiveCert`): live Rust-exported dyadic CRT certificate constants and
-- return-probability enclosures for the `C = 2, m = 2` and `C = 8, m = 4` cells.
#audit_axioms BookProof.Phi4.LiveCert.c2Schema
#audit_axioms BookProof.Phi4.LiveCert.c2Vrows
#audit_axioms BookProof.Phi4.LiveCert.c2Vcols
#audit_axioms BookProof.Phi4.LiveCert.c2K
#audit_axioms BookProof.Phi4.LiveCert.c2Re
#audit_axioms BookProof.Phi4.LiveCert.c2Im
#audit_axioms BookProof.Phi4.LiveCert.c2Duh
#audit_axioms BookProof.Phi4.LiveCert.c2Margin
#audit_axioms BookProof.Phi4.LiveCert.c2Lo
#audit_axioms BookProof.Phi4.LiveCert.c2Hi
#audit_axioms BookProof.Phi4.LiveCert.c2LoWide
#audit_axioms BookProof.Phi4.LiveCert.c2HiWide
#audit_axioms BookProof.Phi4.LiveCert.c2AmpNormLo
#audit_axioms BookProof.Phi4.LiveCert.c2AmpNormHi
#audit_axioms BookProof.Phi4.LiveCert.c8Schema
#audit_axioms BookProof.Phi4.LiveCert.c8Vrows
#audit_axioms BookProof.Phi4.LiveCert.c8Vcols
#audit_axioms BookProof.Phi4.LiveCert.c8K
#audit_axioms BookProof.Phi4.LiveCert.c8Re
#audit_axioms BookProof.Phi4.LiveCert.c8Im
#audit_axioms BookProof.Phi4.LiveCert.c8Duh
#audit_axioms BookProof.Phi4.LiveCert.c8Margin
#audit_axioms BookProof.Phi4.LiveCert.c8Lo
#audit_axioms BookProof.Phi4.LiveCert.c8Hi
#audit_axioms BookProof.Phi4.LiveCert.c8LoWide
#audit_axioms BookProof.Phi4.LiveCert.c8HiWide
#audit_axioms BookProof.Phi4.LiveCert.c8AmpNormLo
#audit_axioms BookProof.Phi4.LiveCert.c8AmpNormHi
#audit_axioms BookProof.Phi4.LiveCert.crtSystem_live
#audit_axioms BookProof.Phi4.LiveCert.crtSystem_live_modulus
#audit_axioms BookProof.Phi4.LiveCert.c2_margin_lt_one
#audit_axioms BookProof.Phi4.LiveCert.c8_margin_lt_one
#audit_axioms BookProof.Phi4.LiveCert.c2_crt_range_re
#audit_axioms BookProof.Phi4.LiveCert.c2_crt_range_im
#audit_axioms BookProof.Phi4.LiveCert.c8_crt_range_re
#audit_axioms BookProof.Phi4.LiveCert.c8_crt_range_im
#audit_axioms BookProof.Phi4.LiveCert.c2_live_crt_duhamel_certificate
#audit_axioms BookProof.Phi4.LiveCert.c8_live_crt_duhamel_certificate
#audit_axioms BookProof.Phi4.LiveCert.c8_live_return_enclosure
#audit_axioms BookProof.Phi4.LiveCert.c2_live_return_enclosure

-- `V3b` (`ChapterScalarLiveCert`): scalar definitions and concrete certificates in the
-- top-level `BookProof.Phi4` namespace.
#audit_axioms BookProof.Phi4.crtSystem_47
#audit_axioms BookProof.Phi4.crtSystem_47_modulus
#audit_axioms BookProof.Phi4.c2_amp_re
#audit_axioms BookProof.Phi4.c2_amp_im
#audit_axioms BookProof.Phi4.c2_duh
#audit_axioms BookProof.Phi4.c2_margin
#audit_axioms BookProof.Phi4.c2_amp_lo
#audit_axioms BookProof.Phi4.c2_amp_hi
#audit_axioms BookProof.Phi4.c2_prob_lo
#audit_axioms BookProof.Phi4.c2_prob_hi
#audit_axioms BookProof.Phi4.c8_amp_re
#audit_axioms BookProof.Phi4.c8_amp_im
#audit_axioms BookProof.Phi4.c8_duh
#audit_axioms BookProof.Phi4.c8_margin
#audit_axioms BookProof.Phi4.c8_amp_lo
#audit_axioms BookProof.Phi4.c8_amp_hi
#audit_axioms BookProof.Phi4.c8_prob_lo
#audit_axioms BookProof.Phi4.c8_prob_hi
#audit_axioms BookProof.Phi4.c2_arithmetic
#audit_axioms BookProof.Phi4.c8_arithmetic
#audit_axioms BookProof.Phi4.c2_crt_range
#audit_axioms BookProof.Phi4.c8_crt_range
#audit_axioms BookProof.Phi4.live_cell_return_interval
#audit_axioms BookProof.Phi4.live_cell_return_interval_near_approx
#audit_axioms BookProof.Phi4.live_cell_return_interval_of_innerStoneFlow
#audit_axioms BookProof.Phi4.live_c2m2_return_certificate
#audit_axioms BookProof.Phi4.live_c8m4_return_certificate
#audit_axioms BookProof.Phi4.live_c2m2_return_certificate_of_innerStoneFlow
#audit_axioms BookProof.Phi4.live_c8m4_return_certificate_of_innerStoneFlow

-- `W3` (`ChapterScalarLiveMatrix`): exact `ℚ[i]` matrix-level Taylor data for the
-- two exported live certificate cells.
#audit_axioms BookProof.Phi4.LiveMatrix.QI
#audit_axioms BookProof.Phi4.LiveMatrix.Mat
#audit_axioms BookProof.Phi4.LiveMatrix.q
#audit_axioms BookProof.Phi4.LiveMatrix.qi
#audit_axioms BookProof.Phi4.LiveMatrix.qq
#audit_axioms BookProof.Phi4.LiveMatrix.taylorPoly
#audit_axioms BookProof.Phi4.LiveMatrix.qdot
#audit_axioms BookProof.Phi4.LiveMatrix.taylorAmp
#audit_axioms BookProof.Phi4.LiveMatrix.c2G
#audit_axioms BookProof.Phi4.LiveMatrix.c2c
#audit_axioms BookProof.Phi4.LiveMatrix.c8G
#audit_axioms BookProof.Phi4.LiveMatrix.c8c
#audit_axioms BookProof.Phi4.LiveMatrix.c2_taylor_amp_export_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8_taylor_amp_export_bound
#audit_axioms BookProof.Phi4.LiveMatrix.normSqQI
#audit_axioms BookProof.Phi4.LiveMatrix.frobSqVec
#audit_axioms BookProof.Phi4.LiveMatrix.frobSq
#audit_axioms BookProof.Phi4.LiveMatrix.c2V
#audit_axioms BookProof.Phi4.LiveMatrix.c2HV
#audit_axioms BookProof.Phi4.LiveMatrix.c8V
#audit_axioms BookProof.Phi4.LiveMatrix.c8HV
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrix_data_bounds
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrix_data_bounds

-- `W3` matrix operator-norm and Taylor-remainder bridge (`ChapterScalarLiveMatrix`).
#audit_axioms BookProof.Phi4.LiveMatrix.toCVec
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.toCLin
#audit_axioms BookProof.Phi4.LiveMatrix.rowSq
#audit_axioms BookProof.Phi4.LiveMatrix.norm_toCMat_entry_sq
#audit_axioms BookProof.Phi4.LiveMatrix.linfty_norm_toCMat_le_of_rowSq
#audit_axioms BookProof.Phi4.LiveMatrix.c2G_row_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8G_row_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c2G_linfty_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8G_linfty_le
#audit_axioms BookProof.Phi4.LiveMatrix.rowSq_le_frobSq
#audit_axioms BookProof.Phi4.LiveMatrix.linfty_norm_toCMat_le_of_frobSq
#audit_axioms BookProof.Phi4.LiveMatrix.c2_leakage_frob_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8_leakage_frob_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c2_leakage_linfty_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8_leakage_linfty_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2IntertwineDefect
#audit_axioms BookProof.Phi4.LiveMatrix.c8IntertwineDefect
#audit_axioms BookProof.Phi4.LiveMatrix.c2IntertwineDefect_frob_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8IntertwineDefect_frob_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c2IntertwineDefect_linfty_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8IntertwineDefect_linfty_le
#audit_axioms BookProof.Phi4.LiveMatrix.norm_toCVec_le
#audit_axioms BookProof.Phi4.LiveMatrix.toComplex_q
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_sum
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_one
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_mul
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_pow
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_smul
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_taylorPoly
#audit_axioms BookProof.Phi4.LiveMatrix.toCLin_norm_eq
#audit_axioms BookProof.Phi4.LiveMatrix.toCLin_apply
#audit_axioms BookProof.Phi4.LiveMatrix.toCLin_pow_apply
#audit_axioms BookProof.Phi4.LiveMatrix.dotProduct_sub_right
#audit_axioms BookProof.Phi4.LiveMatrix.matrixExpVec
#audit_axioms BookProof.Phi4.LiveMatrix.matrixTaylorVecC
#audit_axioms BookProof.Phi4.LiveMatrix.matrixTaylorVec
#audit_axioms BookProof.Phi4.LiveMatrix.matrixExpAmp
#audit_axioms BookProof.Phi4.LiveMatrix.matrixTaylorVecC_eq_mulVec
#audit_axioms BookProof.Phi4.LiveMatrix.toComplex_qdot
#audit_axioms BookProof.Phi4.LiveMatrix.toCMat_mulVec_toCVec
#audit_axioms BookProof.Phi4.LiveMatrix.taylorAmpC_eq
#audit_axioms BookProof.Phi4.LiveMatrix.dot_norm_le_sum
#audit_axioms BookProof.Phi4.LiveMatrix.sum_norm_toCVec_le
#audit_axioms BookProof.Phi4.LiveMatrix.norm_dot_toCVec_le
#audit_axioms BookProof.Phi4.LiveMatrix.matrix_taylor_amp_remainder_bound
#audit_axioms BookProof.Phi4.LiveMatrix.exp_one_fifth_le_three
#audit_axioms BookProof.Phi4.LiveMatrix.exp_three_halves_le_five
#audit_axioms BookProof.Phi4.LiveMatrix.c2_amp_factor_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2c_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8_amp_factor_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8c_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrix_taylor_amp_remainder_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrix_taylor_amp_remainder_bound
#audit_axioms BookProof.Phi4.LiveMatrix.exportAmpC
#audit_axioms BookProof.Phi4.LiveMatrix.toComplex_sub_exportAmpC
#audit_axioms BookProof.Phi4.LiveMatrix.norm_toComplex_sub_exportAmpC_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrix_exp_amp_export_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrix_exp_amp_export_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrix_exp_amp_export_lt_duh
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrix_exp_amp_export_lt_duh
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrix_taylor_vec_remainder_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrix_taylor_vec_remainder_bound
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrix_taylor_vec_remainder_lt_duh
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrix_taylor_vec_remainder_lt_duh
#audit_axioms BookProof.Phi4.LiveMatrix.matrixExpVec_zero
#audit_axioms BookProof.Phi4.LiveMatrix.matrixExpVec_hasDerivAt
#audit_axioms BookProof.Phi4.LiveMatrix.matrixExpVec_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.FiniteSubspaceEmbedding
#audit_axioms BookProof.Phi4.LiveMatrix.ApproxFiniteSubspaceEmbedding
#audit_axioms BookProof.Phi4.LiveMatrix.FiniteSubspaceEmbedding.toApprox
#audit_axioms BookProof.Phi4.LiveMatrix.approxFiniteSubspaceEmbedding_residual_le
#audit_axioms BookProof.Phi4.LiveMatrix.innerStoneFlow_eq_of_orbit
#audit_axioms BookProof.Phi4.LiveMatrix.innerStoneFlow_embedding
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_embedding
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_embedding
#audit_axioms BookProof.Phi4.LiveMatrix.innerStoneFlow_eq_innerSelfAdjoint_stoneU
#audit_axioms BookProof.Phi4.LiveMatrix.approxEmbedding_op_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.approxEmbedding_op_sub_le
#audit_axioms BookProof.Phi4.LiveMatrix.approxEmbedding_op_continuous
#audit_axioms BookProof.Phi4.LiveMatrix.approxFiniteSubspaceEmbedding_flow_error_le
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_approxEmbedding
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_approxEmbedding

-- `W3` concrete approximate embedding from the exact `MomRankTwo` rank-two orbit.
#audit_axioms BookProof.Phi4.LiveMatrix.unitParams
#audit_axioms BookProof.Phi4.LiveMatrix.momContModel_unitParams
#audit_axioms BookProof.Phi4.LiveMatrix.normSqC_le_of_entry_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.defectGram_entry_le
#audit_axioms BookProof.Phi4.LiveMatrix.gram_entry_le
#audit_axioms BookProof.Phi4.LiveMatrix.defectGram_normSq_le
#audit_axioms BookProof.Phi4.LiveMatrix.gram_normSq_le
#audit_axioms BookProof.Phi4.LiveMatrix.sqrt_two_pi_four_le
#audit_axioms BookProof.Phi4.LiveMatrix.norm_synthesize_VmatC_sq_le
#audit_axioms BookProof.Phi4.LiveMatrix.norm_synthesize_defectC_sq_le
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoLin
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoCLM
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoCLM_apply
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoCLM_mem_core
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoCLM_mem_domain
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoCLM_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoCLM_op_eq
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwo_defect_eq
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwo_intertwines_le
#audit_axioms BookProof.Phi4.LiveMatrix.momRankTwoEmbedding

-- `W3` concrete embeddings for the exported `c2G` / `c8G` label supports.
#audit_axioms BookProof.Phi4.LiveMatrix.occ4
#audit_axioms BookProof.Phi4.LiveMatrix.c2SupportRow
#audit_axioms BookProof.Phi4.LiveMatrix.c2SupportOcc
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportRow
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportOcc
#audit_axioms BookProof.Phi4.LiveMatrix.c2V_entry_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8V_entry_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2Jlin
#audit_axioms BookProof.Phi4.LiveMatrix.c8Jlin
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM
#audit_axioms BookProof.Phi4.LiveMatrix.c2Jlin_apply
#audit_axioms BookProof.Phi4.LiveMatrix.c8Jlin_apply
#audit_axioms BookProof.Phi4.LiveMatrix.c2Jlin_mem_core
#audit_axioms BookProof.Phi4.LiveMatrix.c8Jlin_mem_core
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_mem_domain
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_mem_domain
#audit_axioms BookProof.Phi4.LiveMatrix.row_mulVec_le_two
#audit_axioms BookProof.Phi4.LiveMatrix.c2Jlin_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8Jlin_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2JdomLin
#audit_axioms BookProof.Phi4.LiveMatrix.c8JdomLin
#audit_axioms BookProof.Phi4.LiveMatrix.c2HopLin
#audit_axioms BookProof.Phi4.LiveMatrix.c8HopLin
#audit_axioms BookProof.Phi4.LiveMatrix.c2HopCLM
#audit_axioms BookProof.Phi4.LiveMatrix.c8HopCLM
#audit_axioms BookProof.Phi4.LiveMatrix.c2Defect
#audit_axioms BookProof.Phi4.LiveMatrix.c8Defect
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_intertwines_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_intertwines_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2ApproxEmbedding
#audit_axioms BookProof.Phi4.LiveMatrix.c8ApproxEmbedding

-- `W3` c2 support Gram defect and approximate inner-product certificate bridge.
#audit_axioms BookProof.Phi4.LiveMatrix.c2GramEntry
#audit_axioms BookProof.Phi4.LiveMatrix.c2GramEntry_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2SupportOcc_injective
#audit_axioms BookProof.Phi4.LiveMatrix.inner_hermite_sum
#audit_axioms BookProof.Phi4.LiveMatrix.c2SuppGram
#audit_axioms BookProof.Phi4.LiveMatrix.c2SuppGram_sub_one_apply
#audit_axioms BookProof.Phi4.LiveMatrix.c2Vmat
#audit_axioms BookProof.Phi4.LiveMatrix.c2SuppGram_eq_mul
#audit_axioms BookProof.Phi4.LiveMatrix.inner_c2Jlin
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_inner_close
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_norm_le_two
#audit_axioms BookProof.Phi4.LiveMatrix.c2_matrixTaylorVec_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_matrixTaylor_inner_export_bound
#audit_axioms BookProof.Phi4.LiveMatrix.live_cell_return_interval_of_innerStoneFlow_approx
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_matrixTaylor
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixPath
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixResidual
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixPath_zero
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixPath_hasDerivAt
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixResidual_continuous
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixCharge
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_matrixTaylor_near

-- `W3` c8 support Gram defect, tight norm, and approximate inner-product bridge.
#audit_axioms BookProof.Phi4.LiveMatrix.c8GramEntry
#audit_axioms BookProof.Phi4.LiveMatrix.c8GramEntry_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.occ4Key
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportKey
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportKey_injective
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportOcc_injective
#audit_axioms BookProof.Phi4.LiveMatrix.c8SuppGram
#audit_axioms BookProof.Phi4.LiveMatrix.c8SuppGram_sub_one_apply
#audit_axioms BookProof.Phi4.LiveMatrix.c8Vmat
#audit_axioms BookProof.Phi4.LiveMatrix.c8SuppGram_eq_mul
#audit_axioms BookProof.Phi4.LiveMatrix.inner_c8Jlin
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_inner_close
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_norm_le_three
#audit_axioms BookProof.Phi4.LiveMatrix.c8_matrixTaylorVec_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_matrixTaylor_inner_export_bound
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_matrixTaylor
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixPath
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixResidual
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixPath_zero
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixPath_hasDerivAt
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixResidual_continuous
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixCharge
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_matrixTaylor_near

-- `W3` generic approximate-orbit charge bound and explicit defect budgets.
#audit_axioms BookProof.Phi4.LiveMatrix.matrixExpVec_norm_le_of_mem_Icc
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitPath
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitResidual
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitPath_zero
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitPath_continuous
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitResidual_continuous
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitResidual_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitResidual_bound_on_Icc
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitCharge
#audit_axioms BookProof.Phi4.LiveMatrix.approxOrbitCharge_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2OrbitNormBound
#audit_axioms BookProof.Phi4.LiveMatrix.c2OrbitNormBound_nonneg
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixCharge_eq_approxOrbitCharge
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixCharge_le_explicit
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixCharge_le_defect
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_matrixTaylor_defect
#audit_axioms BookProof.Phi4.LiveMatrix.c8OrbitNormBound
#audit_axioms BookProof.Phi4.LiveMatrix.c8OrbitNormBound_nonneg
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixCharge_eq_approxOrbitCharge
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixCharge_le_explicit
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixCharge_le_defect
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_matrixTaylor_defect

-- `W3` full-image Hermite embeddings and exported-defect reduction.
#audit_axioms BookProof.Phi4.LiveMatrix.occ4Key16
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullOcc
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullOcc
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullKey
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullKey
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullKey_injective
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullKey_injective
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullOcc_injective
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullOcc_injective
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteSpanCLM
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteSpanCLM_apply
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteSpanCLM_norm_sq
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteSpanCLM_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteSpanCLM_mulVec_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullCLM
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullCLM
#audit_axioms BookProof.Phi4.LiveMatrix.toComplex_eq_zero_of_normSqQI_eq_zero
#audit_axioms BookProof.Phi4.LiveMatrix.c2V_normSq_zero_of_not_support
#audit_axioms BookProof.Phi4.LiveMatrix.c8V_normSq_zero_of_not_support
#audit_axioms BookProof.Phi4.LiveMatrix.c2V_row_zero_of_not_support
#audit_axioms BookProof.Phi4.LiveMatrix.c8V_row_zero_of_not_support
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteSpanCLM_eq_of_support
#audit_axioms BookProof.Phi4.LiveMatrix.c2Support_eq_full
#audit_axioms BookProof.Phi4.LiveMatrix.c8Support_eq_full
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_eq_full
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_eq_full
#audit_axioms BookProof.Phi4.LiveMatrix.c2IntertwineDefect_toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.c8IntertwineDefect_toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.c2Defect_le_of_image
#audit_axioms BookProof.Phi4.LiveMatrix.c8Defect_le_of_image
-- `W3` image-mismatch defect-budget corollaries.
#audit_axioms BookProof.Phi4.LiveMatrix.c2MatrixCharge_le_image_defect
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_matrixTaylor_image
#audit_axioms BookProof.Phi4.LiveMatrix.c8MatrixCharge_le_image_defect
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_matrixTaylor_image
-- `W3` corrected matrix-Taylor endpoint equalities.
#audit_axioms BookProof.Phi4.LiveMatrix.c2c_first_normSq_ge
#audit_axioms BookProof.Phi4.LiveMatrix.c8c_first_normSq_ge
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_seed_norm_sq_ge
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_seed_norm_sq_ge
#audit_axioms BookProof.Phi4.LiveMatrix.c2JCLM_seed_norm_ge
#audit_axioms BookProof.Phi4.LiveMatrix.c8JCLM_seed_norm_ge
#audit_axioms BookProof.Phi4.LiveMatrix.c2TaylorCorrection
#audit_axioms BookProof.Phi4.LiveMatrix.c2TaylorEndpoint
#audit_axioms BookProof.Phi4.LiveMatrix.c8TaylorCorrection
#audit_axioms BookProof.Phi4.LiveMatrix.c8TaylorEndpoint
#audit_axioms BookProof.Phi4.LiveMatrix.c2_seed_inner_self_ne_zero
#audit_axioms BookProof.Phi4.LiveMatrix.c8_seed_inner_self_ne_zero
#audit_axioms BookProof.Phi4.LiveMatrix.inner_c2TaylorEndpoint
#audit_axioms BookProof.Phi4.LiveMatrix.inner_c8TaylorEndpoint
#audit_axioms BookProof.Phi4.LiveMatrix.norm_c2TaylorCorrection_smul_le
#audit_axioms BookProof.Phi4.LiveMatrix.norm_c8TaylorCorrection_smul_le
#audit_axioms BookProof.Phi4.LiveMatrix.live_c2m2_return_certificate_of_matrixTaylor_exactEndpoint
#audit_axioms BookProof.Phi4.LiveMatrix.live_c8m4_return_certificate_of_matrixTaylor_exactEndpoint

-- `W3` exact Hermite-ladder image-mismatch certificate for the `c2`/`c8` cells.
#audit_axioms BookProof.Phi4.LiveMatrix.Occ
#audit_axioms BookProof.Phi4.LiveMatrix.occF
#audit_axioms BookProof.Phi4.LiveMatrix.toF
#audit_axioms BookProof.Phi4.LiveMatrix.toF_occF
#audit_axioms BookProof.Phi4.LiveMatrix.incN
#audit_axioms BookProof.Phi4.LiveMatrix.decN
#audit_axioms BookProof.Phi4.LiveMatrix.add2
#audit_axioms BookProof.Phi4.LiveMatrix.sub2
#audit_axioms BookProof.Phi4.LiveMatrix.lop2Terms
#audit_axioms BookProof.Phi4.LiveMatrix.toF_incN
#audit_axioms BookProof.Phi4.LiveMatrix.toF_decN
#audit_axioms BookProof.Phi4.LiveMatrix.toF_add2
#audit_axioms BookProof.Phi4.LiveMatrix.toF_sub2
#audit_axioms BookProof.Phi4.LiveMatrix.sumTerms
#audit_axioms BookProof.Phi4.LiveMatrix.lop2_hermiteMv
#audit_axioms BookProof.Phi4.LiveMatrix.sumTerms_cons
#audit_axioms BookProof.Phi4.LiveMatrix.x2m1Terms
#audit_axioms BookProof.Phi4.LiveMatrix.scaleTerms
#audit_axioms BookProof.Phi4.LiveMatrix.applyTerms
#audit_axioms BookProof.Phi4.LiveMatrix.applyTerms_cons
#audit_axioms BookProof.Phi4.LiveMatrix.wallTerms
#audit_axioms BookProof.Phi4.LiveMatrix.crossTerms
#audit_axioms BookProof.Phi4.LiveMatrix.hamTerms
#audit_axioms BookProof.Phi4.LiveMatrix.sumTerms_nil
#audit_axioms BookProof.Phi4.LiveMatrix.sumTerms_append
#audit_axioms BookProof.Phi4.LiveMatrix.sumTerms_scaleTerms
#audit_axioms BookProof.Phi4.LiveMatrix.applyTerms_eval
#audit_axioms BookProof.Phi4.LiveMatrix.x2Op
#audit_axioms BookProof.Phi4.LiveMatrix.x2m1Op
#audit_axioms BookProof.Phi4.LiveMatrix.x2Op_hermiteMv
#audit_axioms BookProof.Phi4.LiveMatrix.x2m1Op_hermiteMv
#audit_axioms BookProof.Phi4.LiveMatrix.wall_eval
#audit_axioms BookProof.Phi4.LiveMatrix.cross_eval
#audit_axioms BookProof.Phi4.LiveMatrix.mulOp_X_eq_lop
#audit_axioms BookProof.Phi4.LiveMatrix.momOp_eq_lop
#audit_axioms BookProof.Phi4.LiveMatrix.momOp_sq_hermiteMv
#audit_axioms BookProof.Phi4.LiveMatrix.x2Op_apply
#audit_axioms BookProof.Phi4.LiveMatrix.x2m1Op_apply
#audit_axioms BookProof.Phi4.LiveMatrix.cross_poly_eq
#audit_axioms BookProof.Phi4.LiveMatrix.phi4PolyHam_hermiteMv
#audit_axioms BookProof.Phi4.LiveMatrix.factProd
#audit_axioms BookProof.Phi4.LiveMatrix.factProd_pos
#audit_axioms BookProof.Phi4.LiveMatrix.toF_apply
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteMvNorm_toF
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteMvNorm_ratio
#audit_axioms BookProof.Phi4.LiveMatrix.actCoeff
#audit_axioms BookProof.Phi4.LiveMatrix.normSumTerms
#audit_axioms BookProof.Phi4.LiveMatrix.actCoeff_eq
#audit_axioms BookProof.Phi4.LiveMatrix.normSumTerms_cons
#audit_axioms BookProof.Phi4.LiveMatrix.pgLp_sumTerms
#audit_axioms BookProof.Phi4.LiveMatrix.scale_pgLp_sumTerms
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteMvLp_mem_domain
#audit_axioms BookProof.Phi4.LiveMatrix.innerSelfAdjoint_hermiteMvLp
#audit_axioms BookProof.Phi4.LiveMatrix.occKey
#audit_axioms BookProof.Phi4.LiveMatrix.c2SupportFun
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullFun
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportFun
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullFun
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullKeys
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullKeys
#audit_axioms BookProof.Phi4.LiveMatrix.occKey_inj
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullKeys_eq_map
#audit_axioms BookProof.Phi4.LiveMatrix.c2Terms_mem_key
#audit_axioms BookProof.Phi4.LiveMatrix.c2_terms_mem
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtEntryOK
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtTable
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtTableOK
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtLookup
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtEntry_sound
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtLookup_sound
#audit_axioms BookProof.Phi4.LiveMatrix.termRad
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtMid
#audit_axioms BookProof.Phi4.LiveMatrix.sqrtErr
#audit_axioms BookProof.Phi4.LiveMatrix.hamTermLookupOK
#audit_axioms BookProof.Phi4.LiveMatrix.approxCoeff
#audit_axioms BookProof.Phi4.LiveMatrix.normApproxTerms
#audit_axioms BookProof.Phi4.LiveMatrix.normApproxTerms_cons
#audit_axioms BookProof.Phi4.LiveMatrix.hermiteMvLp_norm_one
#audit_axioms BookProof.Phi4.LiveMatrix.term_approx_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.norm_normSumTerms_sub_normApproxTerms_le
#audit_axioms BookProof.Phi4.LiveMatrix.sum_ite_eq_mem
#audit_axioms BookProof.Phi4.LiveMatrix.list_sum_eq_sum_rows
#audit_axioms BookProof.Phi4.LiveMatrix.approxVec
#audit_axioms BookProof.Phi4.LiveMatrix.list_sum_approx_filter
#audit_axioms BookProof.Phi4.LiveMatrix.normApproxTerms_eq_span
#audit_axioms BookProof.Phi4.LiveMatrix.c2BmidQ
#audit_axioms BookProof.Phi4.LiveMatrix.c2BmidQI
#audit_axioms BookProof.Phi4.LiveMatrix.c2Vs
#audit_axioms BookProof.Phi4.LiveMatrix.c2Mmid
#audit_axioms BookProof.Phi4.LiveMatrix.c2NegI
#audit_axioms BookProof.Phi4.LiveMatrix.c2Ddiff
#audit_axioms BookProof.Phi4.LiveMatrix.c2Ddiff_frob_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2SupportOcc_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullOcc_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c2FullFun_injective
#audit_axioms BookProof.Phi4.LiveMatrix.list_sum_approxCoeff_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c2ApproxVec_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c2Bmid_eq_toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.c2_approx_action_col
#audit_axioms BookProof.Phi4.LiveMatrix.termErrQ
#audit_axioms BookProof.Phi4.LiveMatrix.c2TermErrQ
#audit_axioms BookProof.Phi4.LiveMatrix.list_sum_termErr_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c2_hamTermLookupOK
#audit_axioms BookProof.Phi4.LiveMatrix.c2TermErrQ_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2_action_base_err_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2_action_col_err_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2Ddiff_toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.c2_H_J_eq_sum
#audit_axioms BookProof.Phi4.LiveMatrix.c2_mid_eq_sum
#audit_axioms BookProof.Phi4.LiveMatrix.c2_H_minus_mid_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2Ddiff_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c2_image_mismatch_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullKeys_eq_map
#audit_axioms BookProof.Phi4.LiveMatrix.c8SupportOcc_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullOcc_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c8FullFun_injective
#audit_axioms BookProof.Phi4.LiveMatrix.c8Terms_mem_key_all
#audit_axioms BookProof.Phi4.LiveMatrix.c8Terms_mem_key
#audit_axioms BookProof.Phi4.LiveMatrix.c8_terms_mem
#audit_axioms BookProof.Phi4.LiveMatrix.c8BmidQ
#audit_axioms BookProof.Phi4.LiveMatrix.c8BmidQI
#audit_axioms BookProof.Phi4.LiveMatrix.c8Vs
#audit_axioms BookProof.Phi4.LiveMatrix.c8Mmid
#audit_axioms BookProof.Phi4.LiveMatrix.c8NegI
#audit_axioms BookProof.Phi4.LiveMatrix.c8Ddiff
#audit_axioms BookProof.Phi4.LiveMatrix.list_sum_approxCoeff_eq8
#audit_axioms BookProof.Phi4.LiveMatrix.c8ApproxVec_eq
#audit_axioms BookProof.Phi4.LiveMatrix.c8Bmid_eq_toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.c8_approx_action_col
#audit_axioms BookProof.Phi4.LiveMatrix.c8TermErrQ
#audit_axioms BookProof.Phi4.LiveMatrix.c8_hamTermLookupOK_all
#audit_axioms BookProof.Phi4.LiveMatrix.c8_hamTermLookupOK
#audit_axioms BookProof.Phi4.LiveMatrix.c8TermErrQ_all
#audit_axioms BookProof.Phi4.LiveMatrix.c8TermErrQ_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8Ddiff_frob_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8_action_base_err_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8_action_col_err_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8_H_J_eq_sum
#audit_axioms BookProof.Phi4.LiveMatrix.c8_mid_eq_sum
#audit_axioms BookProof.Phi4.LiveMatrix.c8Ddiff_toCMat
#audit_axioms BookProof.Phi4.LiveMatrix.c8_H_minus_mid_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8Ddiff_norm_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8_image_mismatch_le
#audit_axioms BookProof.Phi4.LiveMatrix.c8KeyList
#audit_axioms BookProof.Phi4.LiveMatrix.c8SparseKeys
#audit_axioms BookProof.Phi4.LiveMatrix.c8KeyList_eq_all
#audit_axioms BookProof.Phi4.LiveMatrix.c8KeyList_eq_sparse
#audit_axioms BookProof.Phi4.LiveMatrix.approxVec_eq_sparse_key
