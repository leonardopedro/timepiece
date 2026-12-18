import BookProof.Qed.ChapterQedLiveCert
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the live exact free-photon QED energy-interval certificate
(`D3`).  Every declaration must rest on `propext`, `Classical.choice`,
`Quot.sound` only.
-/

#audit_axioms BookProof.QedLiveCert.qedPhoton_parse
#audit_axioms BookProof.QedLiveCert.qedPhoton_modes
#audit_axioms BookProof.QedLiveCert.qedPhoton_omega0
#audit_axioms BookProof.QedLiveCert.qedPhoton_omega1
#audit_axioms BookProof.QedLiveCert.qedPhoton_omega2
#audit_axioms BookProof.QedLiveCert.qedPhoton_interval
#audit_axioms BookProof.QedLiveCert.qed_live_photon_mode_energy
#audit_axioms BookProof.QedLiveCert.qed_live_photon_three_modes
#audit_axioms BookProof.QedLiveCert.qed_live_record_not_a_gap_claim
