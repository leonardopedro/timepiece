/-
Axiom audit for the in-in FRG Keldysh/Wetterich chapter (`IF1`/`IF2`).

Every public declaration of `BookProof.Phi4` added in
`BookProof/Phi4/ChapterScalarInInFrg.lean` must depend only on
`[propext, Classical.choice, Quot.sound]`.

Run with the project toolchain: `lake build Work.ScalarInInFrgAudit`.
-/
import BookProof.Phi4.ChapterScalarInInFrg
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
