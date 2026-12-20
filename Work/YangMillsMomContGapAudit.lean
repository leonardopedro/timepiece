import BookProof.Qym.ChapterYangMillsMomContGap
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the unconditional bilinear-slice Yang–Mills mass gap
(`BookProof.Qym.ChapterYangMillsMomContGap`), covering both continuous-momentum
`ymMomContModel` and the `99`-coordinate jet realization `ymHamiltonian` (`Y2`).
Every declaration must rest on `propext`, `Classical.choice`, `Quot.sound` only.
-/

#audit_axioms BookProof.YangMillsMomContGap.oneD_shifted_osc_of_integrable
#audit_axioms BookProof.YangMillsMomContGap.oneD_linear_well_of_integrable
#audit_axioms BookProof.YangMillsMomContGap.oneD_shifted_osc_complex
#audit_axioms BookProof.YangMillsMomContGap.oneD_linear_well_complex
#audit_axioms BookProof.YangMillsMomContGap.bilinear_slice_lower_bound

#audit_axioms BookProof.YangMillsMomContGap.aCoord_zero_ne_one
#audit_axioms BookProof.YangMillsMomContGap.commForm_bilinear_decomp
#audit_axioms BookProof.YangMillsMomContGap.ymMomContGap
#audit_axioms BookProof.YangMillsMomContGap.ymMomContGap_pos
#audit_axioms BookProof.YangMillsMomContGap.ymMomCont_inner_gap
#audit_axioms BookProof.YangMillsMomContGap.ymMomCont_closure_floor
#audit_axioms BookProof.YangMillsMomContGap.ymMomCont_outer_gap
#audit_axioms BookProof.YangMillsMomContGap.ymMomCont_outer_gap_sub
#audit_axioms BookProof.YangMillsMomContGap.su2MomCont_inner_gap
#audit_axioms BookProof.YangMillsMomContGap.su2MomCont_closure_floor
#audit_axioms BookProof.YangMillsMomContGap.su2MomCont_outer_gap
#audit_axioms BookProof.YangMillsMomContGap.su3MomCont_inner_gap
#audit_axioms BookProof.YangMillsMomContGap.su3MomCont_outer_gap

#audit_axioms BookProof.YangMillsMomContGap.magPoly_bilinear_decomp
#audit_axioms BookProof.YangMillsMomContGap.ymHamiltonian_inner_gap
#audit_axioms BookProof.YangMillsMomContGap.ym_ritzInf_pos
#audit_axioms BookProof.YangMillsMomContGap.ym_ritzInf_pos_iff_not_symm
#audit_axioms BookProof.YangMillsMomContGap.ym_fock_mass_gap_unconditional
