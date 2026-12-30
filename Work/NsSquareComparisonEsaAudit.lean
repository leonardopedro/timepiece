import BookProof.Ns.ChapterNsSquareComparisonEsa
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the unconditional nonlinear Navier–Stokes comparison operator
`N_NS = H_NS² + 1 + ‖u‖²` and the nonlinear Eulerian Koopman generator.
-/

#audit_axioms BookProof.NsSquareComparisonEsa.nsSquareComparison_eq_lyapunovComparison
#audit_axioms BookProof.NsSquareComparisonEsa.nsSquareComparison_esa
#audit_axioms BookProof.NsSquareComparisonEsa.nsKoopman_esa
