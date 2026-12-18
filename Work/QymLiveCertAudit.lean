import BookProof.Qym.ChapterYangMillsLiveCert
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the live exact Yang–Mills matrix-bound certificate (`Y1`).
Every declaration must rest on `propext`, `Classical.choice`, `Quot.sound` only.
-/

#audit_axioms BookProof.YangMillsLiveCert.liveCell_parse
#audit_axioms BookProof.YangMillsLiveCert.liveCell_rows
#audit_axioms BookProof.YangMillsLiveCert.liveCell_cols
#audit_axioms BookProof.YangMillsLiveCert.liveCell_m
#audit_axioms BookProof.YangMillsLiveCert.liveCell_checkBounds
#audit_axioms BookProof.YangMillsLiveCert.liveCell_lower_pos
#audit_axioms BookProof.YangMillsLiveCert.liveCell_lower
#audit_axioms BookProof.YangMillsLiveCert.live_ym_fock_gap
#audit_axioms BookProof.YangMillsLiveCert.live_ym_fock_mass_gap
