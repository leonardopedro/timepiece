/-
Axiom audit for the in-in FRG Keldysh/Wetterich chapter (`IF1`/`IF2`).

Every public declaration of `BookProof.Phi4` added in
`BookProof/Phi4/ChapterScalarInInFrg.lean` must depend only on
`[propext, Classical.choice, Quot.sound]`.

Run with the project toolchain: `lake build Work.ScalarInInFrgAudit`.
-/
import BookProof.Phi4.ChapterScalarInInFrg
import BookProof.Phi4.ChapterScalarInInFrgReg
import BookProof.Phi4.ChapterScalarInInFrgObservables
import BookProof.Phi4.ChapterScalarInInFrgLiveCert
import BookProof.RoadmapAudit.AxiomAudit

#audit_axioms BookProof.Phi4.keldyshC
#audit_axioms BookProof.Phi4.keldyshQ
#audit_axioms BookProof.Phi4.keldyshInv
#audit_axioms BookProof.Phi4.keldysh_rotate_involutive
#audit_axioms BookProof.Phi4.keldysh_rotate_surjective
#audit_axioms BookProof.Phi4.ininHerm
#audit_axioms BookProof.Phi4.keldysh_Z_diagonal_eq_one
#audit_axioms BookProof.Phi4.ininW
#audit_axioms BookProof.Phi4.ininW_one
#audit_axioms BookProof.Phi4.ininPair
#audit_axioms BookProof.Phi4.modifiedLegendre
#audit_axioms BookProof.Phi4.modifiedLegendre_phiq_zero
#audit_axioms BookProof.Phi4.KeldyshMat
#audit_axioms BookProof.Phi4.KeldyshMat.mul
#audit_axioms BookProof.Phi4.KeldyshMat.one
#audit_axioms BookProof.Phi4.KeldyshMat.tr
#audit_axioms BookProof.Phi4.keldysh_block_inverse
#audit_axioms BookProof.Phi4.keldysh_eom_contraction
#audit_axioms BookProof.Phi4.HasDerivAtMatrix
#audit_axioms BookProof.Phi4.hasDerivAtMatrix_mul
#audit_axioms BookProof.Phi4.hasDerivAtMatrix_const
#audit_axioms BookProof.Phi4.hasDerivAtMatrix_sub_const
#audit_axioms BookProof.Phi4.hasDerivAt_inverse_formula
#audit_axioms BookProof.Phi4.ininDot
#audit_axioms BookProof.Phi4.ininQuad
#audit_axioms BookProof.Phi4.ininSource
#audit_axioms BookProof.Phi4.ininWquad
#audit_axioms BookProof.Phi4.ininSourceTerm
#audit_axioms BookProof.Phi4.ininQuad_eq_dot
#audit_axioms BookProof.Phi4.ininSourceTerm_eq
#audit_axioms BookProof.Phi4.ininWquad_eq
#audit_axioms BookProof.Phi4.ininDeltaS
#audit_axioms BookProof.Phi4.ininGamma
#audit_axioms BookProof.Phi4.ininGamma_eq_tree
#audit_axioms BookProof.Phi4.inin_wetterich_eq
#audit_axioms BookProof.Phi4.inin_eom_trace_variation
#audit_axioms BookProof.Phi4.gaussian_one_mode_connected_second_moment

#audit_axioms BookProof.Phi4.sqNorm3
#audit_axioms BookProof.Phi4.sqNorm3_nonneg
#audit_axioms BookProof.Phi4.sqNorm3_eq_dot
#audit_axioms BookProof.Phi4.sqNorm3_mulVec
#audit_axioms BookProof.Phi4.momContRegulatorCS
#audit_axioms BookProof.Phi4.momContRegulatorG
#audit_axioms BookProof.Phi4.momContRegulatorCS_nonneg
#audit_axioms BookProof.Phi4.momContRegulatorG_nonneg
#audit_axioms BookProof.Phi4.momContRegulatorCS_zero
#audit_axioms BookProof.Phi4.momContRegulatorG_zero
#audit_axioms BookProof.Phi4.momContRegulatorG_le_CS
#audit_axioms BookProof.Phi4.momContRegulatorCS_rotation_invariance
#audit_axioms BookProof.Phi4.momContRegulatorG_rotation_invariance
#audit_axioms BookProof.Phi4.momContRegCSModel
#audit_axioms BookProof.Phi4.momContRegCSModel_form_eq_momContModel
#audit_axioms BookProof.Phi4.momContRegCSModel_form_four
#audit_axioms BookProof.Phi4.momContRegCSPosSymOp
#audit_axioms BookProof.Phi4.momContRegCSInnerFriedrichs
#audit_axioms BookProof.Phi4.momContRegCSOuterFriedrichs
#audit_axioms BookProof.Phi4.momContRegCSInnerFlow
#audit_axioms BookProof.Phi4.momContRegCSOuterFlow
#audit_axioms BookProof.Phi4.momContRegCS_innerFlow_isSelfAdjointExtension
#audit_axioms BookProof.Phi4.momContRegCS_outerFlow_isSelfAdjointExtension
#audit_axioms BookProof.Phi4.momContRegCS_innerFlow_isStoneFlow
#audit_axioms BookProof.Phi4.momContRegCS_outerFlow_isStoneFlow
#audit_axioms BookProof.Phi4.momContRegCS_outerFlow_eq_gammaBosonic
#audit_axioms BookProof.Phi4.momContRegCS_outer_purePow_return_amplitude
#audit_axioms BookProof.Phi4.ininZPure
#audit_axioms BookProof.Phi4.ininZPure_factorization
#audit_axioms BookProof.Phi4.ininWPure
#audit_axioms BookProof.Phi4.ininWPure_factorization
#audit_axioms BookProof.Phi4.ininLinearLegendre
#audit_axioms BookProof.Phi4.ininLinearLegendre_factorization
#audit_axioms BookProof.Phi4.ininGammaPure
#audit_axioms BookProof.Phi4.ininGammaPure_factorization

#audit_axioms BookProof.Phi4.boundedExpectation
#audit_axioms BookProof.Phi4.boundedTwoPoint
#audit_axioms BookProof.Phi4.boundedExpectation_sub_le
#audit_axioms BookProof.Phi4.boundedExpectation_error_le_of_norm_le
#audit_axioms BookProof.Phi4.boundedTwoPoint_sub_le
#audit_axioms BookProof.Phi4.momContRegCSOnePoint
#audit_axioms BookProof.Phi4.momContRegCSOnePointApprox
#audit_axioms BookProof.Phi4.momContRegCS_onePoint_sirk_error_le
#audit_axioms BookProof.Phi4.momContRegCS_onePoint_sirk_error_le_two
#audit_axioms BookProof.Phi4.momContRegCS_onePoint_duhamel_error_le
#audit_axioms BookProof.Phi4.momContRegCSWightmanAB
#audit_axioms BookProof.Phi4.momContRegCSWightmanBA
#audit_axioms BookProof.Phi4.momContRegCSSirkWightmanAB
#audit_axioms BookProof.Phi4.momContRegCSSirkWightmanBA
#audit_axioms BookProof.Phi4.momContRegCS_wightmanAB_sirk_error_le
#audit_axioms BookProof.Phi4.momContRegCS_wightmanBA_sirk_error_le
#audit_axioms BookProof.Phi4.momContRegCSRetarded
#audit_axioms BookProof.Phi4.momContRegCSKeldysh
#audit_axioms BookProof.Phi4.momContRegCSSirkRetarded
#audit_axioms BookProof.Phi4.momContRegCSSirkKeldysh
#audit_axioms BookProof.Phi4.momContRegCS_retarded_error_le
#audit_axioms BookProof.Phi4.momContRegCS_keldysh_error_le
#audit_axioms BookProof.Phi4.momContRegCS_propagators_sirk_error_le

#audit_axioms BookProof.Phi4.phi4InInKappa1Re
#audit_axioms BookProof.Phi4.phi4InInKappa1Im
#audit_axioms BookProof.Phi4.phi4InInKappa0Re
#audit_axioms BookProof.Phi4.phi4InInKappa0Im
#audit_axioms BookProof.Phi4.phi4InInShiftRe
#audit_axioms BookProof.Phi4.phi4InInShiftIm
#audit_axioms BookProof.Phi4.phi4InInShift_decomposition
#audit_axioms BookProof.Phi4.phi4InInShiftRe_ne_zero
#audit_axioms BookProof.Phi4.phi4InInShift_crt_range
#audit_axioms BookProof.Phi4.phi4InInShift_den_dvd
#audit_axioms BookProof.Phi4.phi4InInShift_crt_exact
#audit_axioms BookProof.Phi4.momContRegCS_onePoint_shift_sirk_error_le
