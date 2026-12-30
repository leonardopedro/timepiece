import BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity

/-!
# Axiom audit for `BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity`

Every declaration must depend only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Work.YangMillsLongitudinalBrstDensityAudit

open BookProof.YangMillsLongitudinalBrstDensity

-- Part 1: Helmholtz split, global adFlow covariance, and local longitudinal shifts
#print axioms vec3NormSq_nonneg
#print axioms vec3NormSq_eq_zero_iff
#print axioms vec3NormSq_pos_of_ne_zero
#print axioms vec3Unit_normSq
#print axioms vec3_eq_long_add_trans
#print axioms vec3Trans_dot_k
#print axioms vec3Long_dot_trans
#print axioms vec3_norm_sq_split
#print axioms vec3Cross_eq_cross_trans
#print axioms ymGaugeVec_eq_long_add_trans
#print axioms ymGaugeTrans_dot_k
#print axioms ymGaugeLong_dot_trans
#print axioms ymGaugeVec_norm_sq
#print axioms ymMomContColorMat_preserves_k
#print axioms ymMomContColorMat_action_a
#print axioms ymMomContColorMat_comm_longScalar
#print axioms ymMomContColorMat_comm_longVec
#print axioms ymMomContColorMat_comm_transVec
#print axioms adFlow_det_sq
#print axioms measurePreserving_adFlow
#print axioms measurePreserving_adFlow_complex
#print axioms ymLocalGaugeShift_k
#print axioms ymLocalGaugeShift_a
#print axioms ymLocalGaugeShift_momVec
#print axioms ymLocalGaugeShift_longScalar
#print axioms ymLocalGaugeShift_transVec
#print axioms ymLocalGaugeShift_cross

-- Part 2: Real direct-Fourier Faddeev-Popov operator
#print axioms ymFpAdMat_skewSymm
#print axioms ymFpMat_quadForm
#print axioms ymFpMat_norm_sq_ge
#print axioms ymFpMat_injective
#print axioms ymFpMat_det_ne_zero
#print axioms ymFpMat_isUnit

-- Part 3: Positive-definite CAR longitudinal BRST gauge-fixing fermion & Abelian U(1)
#print axioms ymLongBrstGaugeFix_brst_closed
#print axioms ymLongBrstGaugeFix_exact_formula
#print axioms ymLongGaugeFixFermion_ghostVac
#print axioms ymLongBrstGaugeFix_on_ghostVac
#print axioms ymLongBrstGaugeFix_kills_singlet_ghostVac
#print axioms ymU1LocalOmega_nilpotent
#print axioms ymU1LocalOmega_comm_H0
#print axioms ymU1LongBrstGaugeFix_eq

-- Part 4: Two-part longitudinal obstruction (non-normality & coherent states) & complex FP diagnostic
#print axioms ymLongAnnihPoly_eq_plus_i_pi
#print axioms ymLongCreatPoly_eq_minus_i_pi
#print axioms ymLongAnnihPoly_one_eq_zero
#print axioms ymLongCreatPoly_one_ne_zero
#print axioms ymLongAnnih_creat_comm
#print axioms ymLongAnnih_nonNormal
#print axioms ymLongAnnih_comm_trans
#print axioms ymLongAnnih_rot_covariant
#print axioms ymU1AnnihBrstGaugeFix_eq
#print axioms ymCohFpMat_real_slice_eq
#print axioms ymCohFpMat_det_ne_zero_of_small_imag
#print axioms su2_ymCohFpMat_singular_imag
#print axioms cohNorm1D_pos
#print axioms cohNorm1D_sq
#print axioms cohWavefn1D_hasDerivAt
#print axioms cohWavefn1D_norm_sq_eq
#print axioms cohWavefn1D_norm_sq_integral
#print axioms cohWavefn1D_overlap_norm_sq
#print axioms cohWavefn1D_overlap_pos
#print axioms cohWavefn1D_real_overlap_pos
#print axioms cohWavefn1D_kernel_offDiag_ne_zero
#print axioms cohWavefn1D_real_mix_offDiag_pos
#print axioms cohWavefn1D_longMomSq_eq
#print axioms cohWavefn1D_longMomSq_ge_half
#print axioms cohMix_longMomSq_ge_half
#print axioms cohMultiMode_longMomSq_ge

-- Part 5: Mandatory A_∥-diagonal longitudinal densities, arbitrary H_perp, & master packages
#print axioms ymLongDiagDensity_exp_one
#print axioms ymLongDiagDensity_kills_longOffDiag
#print axioms ymLongDiagDensity_transverse_coherence_preserved
#print axioms ymLongDiagDensity_shift_invariant_transverse_obs
#print axioms ymLongDiagDensity_rot_gauge_invariant
#print axioms ymLongDiagDensity_parity_kills_long_field
#print axioms ymLongDiagMixedDensity_exp_one
#print axioms ymLongDiagMixedDensity_kills_longOffDiag
#print axioms ymLongDiagMixedDensity_allows_transverse_cohState
#print axioms su3_ym_longitudinal_gauge_fixing_package
#print axioms suN_ym_longitudinal_gauge_fixing_package

end Work.YangMillsLongitudinalBrstDensityAudit
