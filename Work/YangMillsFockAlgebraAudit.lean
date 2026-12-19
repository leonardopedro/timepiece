import BookProof.Qym.ChapterYangMillsFockAlgebra
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the `Y9` Yang–Mills Fock-algebra module
(`BookProof.Qym.ChapterYangMillsFockAlgebra`).  Every declaration must rest on
`propext`, `Classical.choice`, `Quot.sound` only.
-/

#audit_axioms BookProof.YangMillsFockAlgebra.dGamma_comm_eq_comm_dGamma
#audit_axioms BookProof.YangMillsFockAlgebra.cbosonicSectorOp_zero
#audit_axioms BookProof.YangMillsFockAlgebra.cbosonicSectorOp_add'
#audit_axioms BookProof.YangMillsFockAlgebra.cbosonicSectorOp_smul'
#audit_axioms BookProof.YangMillsFockAlgebra.hbosonicFockOp_zero
#audit_axioms BookProof.YangMillsFockAlgebra.hbosonicFockOp_add
#audit_axioms BookProof.YangMillsFockAlgebra.hbosonicFockOp_smul
#audit_axioms BookProof.YangMillsFockAlgebra.hbosonicFockOp_sum
#audit_axioms BookProof.YangMillsFockAlgebra.gammaPowIsometry_purePow'
#audit_axioms BookProof.YangMillsFockAlgebra.gammaPow_dGammaSum_conj
#audit_axioms BookProof.YangMillsFockAlgebra.gammaPow_dGammaSum_conj_stoneU
#audit_axioms BookProof.YangMillsFockAlgebra.ymGaussCore
#audit_axioms BookProof.YangMillsFockAlgebra.ymHamCore
#audit_axioms BookProof.YangMillsFockAlgebra.ymGaussCore_bracket
#audit_axioms BookProof.YangMillsFockAlgebra.ymHamCore_comm_gaussCore
#audit_axioms BookProof.YangMillsFockAlgebra.ymFockGauss
#audit_axioms BookProof.YangMillsFockAlgebra.ymFockHam
#audit_axioms BookProof.YangMillsFockAlgebra.ymFockGauss_mem_dom
#audit_axioms BookProof.YangMillsFockAlgebra.ymFockHam_mem_dom
#audit_axioms BookProof.YangMillsFockAlgebra.ymFockGauss_bracket
#audit_axioms BookProof.YangMillsFockAlgebra.ymFockHam_comm_gauss
