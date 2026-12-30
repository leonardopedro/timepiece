import BookProof.Ns.ChapterNsLiveCert
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the live Lagrangian Navier–Stokes Shift-Invert dyadic
certificate (`NS-S1`).  Every declaration must rest on `propext`,
`Classical.choice`, `Quot.sound` only.
-/

#audit_axioms BookProof.NsLiveCert.nsLive_parse
#audit_axioms BookProof.NsLiveCert.nsLive_rank
#audit_axioms BookProof.NsLiveCert.nsLive_rows
#audit_axioms BookProof.NsLiveCert.nsLive_arithmetic
#audit_axioms BookProof.NsLiveCert.nsLive_duh_nonneg
#audit_axioms BookProof.NsLiveCert.nsLive_margin_bounds
#audit_axioms BookProof.NsLiveCert.ns_live_four_layer_telescope
#audit_axioms BookProof.NsLiveCert.ns_live_acoustic_telescope
