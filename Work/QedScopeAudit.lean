import BookProof.Qed.ChapterQedFreeFieldFlow
import BookProof.Qed.ChapterQedChargedMatterBoundary
import BookProof.Qed.ChapterQedBrstScope
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the QED flow scope modules (`D1`, `D2`, `D4`).
Every declaration must rest on `propext`, `Classical.choice`, `Quot.sound` only.
-/

#audit_axioms BookProof.QedFreeFieldFlow.qedOneParticleHamiltonian_eq_ymHamiltonian
#audit_axioms BookProof.QedFreeFieldFlow.qedOneParticlePoly_apply
#audit_axioms BookProof.QedFreeFieldFlow.qedOneParticlePoly_eq_fqPoly
#audit_axioms BookProof.QedFreeFieldFlow.qedOneParticleHamiltonian_eq_fqOp
#audit_axioms BookProof.QedFreeFieldFlow.qed_hermite_action
#audit_axioms BookProof.QedFreeFieldFlow.qed_3d_4d_counts
#audit_axioms BookProof.QedChargedMatter.qed_free_photon_independent_of_charged_matter
#audit_axioms BookProof.QedBrstScope.qed_ghost_preserves_ghost_number
#audit_axioms BookProof.QedBrstScope.qed_bookOmega_nilpotent
#audit_axioms BookProof.QedBrstScope.qed_book_gauss_bracket
