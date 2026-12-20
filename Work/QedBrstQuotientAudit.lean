import BookProof.Qed.ChapterQedBrstQuotient
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the QED BRST cohomology quotient module.
Every declaration must rest on `propext`, `Classical.choice`, `Quot.sound` only.
-/

#audit_axioms BookProof.QedBrstQuotient.qedBrstExact_le_closed
#audit_axioms BookProof.QedBrstQuotient.qedBrstClass_eq_iff
#audit_axioms BookProof.QedBrstQuotient.qedBrstClass_exact
#audit_axioms BookProof.QedBrstQuotient.qedBookOmega_isBrst
#audit_axioms BookProof.QedBrstQuotient.qedBookOmega_eq_zero
#audit_axioms BookProof.QedBrstQuotient.qedBookOmegaDeriv_isBrst
#audit_axioms BookProof.QedBrstQuotient.ghostCreN_one_ne_zero
#audit_axioms BookProof.QedBrstQuotient.qedBookOmegaDeriv_ne_zero
