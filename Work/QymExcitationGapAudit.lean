import BookProof.Qym.ChapterYangMillsExcitationGapCert
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the `YN13` excitation-gap witness arithmetic.
The exported finite-core witness JSON files live at
`../unfer/target/qym_excitation_gap_cert_su2.json` and
`../unfer/target/qym_excitation_gap_cert_su3.json`.
-/

#audit_axioms BookProof.YangMillsExcitationGapCert.su2_stopping_rule
#audit_axioms BookProof.YangMillsExcitationGapCert.su2_two_e_upper
#audit_axioms BookProof.YangMillsExcitationGapCert.su2_separation_lower
#audit_axioms BookProof.YangMillsExcitationGapCert.su2_eta_lower_pos
#audit_axioms BookProof.YangMillsExcitationGapCert.su2_certified_positive_margin
#audit_axioms BookProof.YangMillsExcitationGapCert.su3_stopping_rule
#audit_axioms BookProof.YangMillsExcitationGapCert.su3_two_e_upper
#audit_axioms BookProof.YangMillsExcitationGapCert.su3_separation_lower
#audit_axioms BookProof.YangMillsExcitationGapCert.su3_eta_lower_pos
#audit_axioms BookProof.YangMillsExcitationGapCert.su3_certified_positive_margin
