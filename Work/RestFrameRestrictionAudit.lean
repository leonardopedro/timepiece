/-
Axiom audit for `BookProof.OSReconstruction.ChapterRestFrameRestriction` (EF3).

The module proves that the restriction of a translation-invariant,
positive, reflection-positive state to the translation-invariant observable
algebra keeps positivity, time-reflection invariance, reflection positivity,
and OS-form symmetry.  Every declaration must rest on `propext`,
`Classical.choice`, `Quot.sound` only.

Run with the project toolchain: `lake build Work.RestFrameRestrictionAudit`.
-/
import BookProof.OSReconstruction.ChapterRestFrameRestriction
import BookProof.RoadmapAudit.AxiomAudit

open BookProof.OSReconstruction

#audit_axioms SpatialTranslation
#audit_axioms IsSpatialInvariant
#audit_axioms isSpatialInvariant_add
#audit_axioms isSpatialInvariant_zero
#audit_axioms isSpatialInvariant_mul
#audit_axioms isSpatialInvariant_one
#audit_axioms isSpatialInvariant_algebraMap
#audit_axioms restFrameAlgebra
#audit_axioms isSpatialInvariant_thetaObs
#audit_axioms restFrameFunctional
#audit_axioms restFrameFunctional_theta
#audit_axioms restFrameFunctional_positive
#audit_axioms restFrameFunctional_reflectionPositive
#audit_axioms restFrameFunctional_osForm_symm
