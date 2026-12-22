import BookProof.Phi4.ChapterScalarChargeData

namespace BookProof.Phi4.LiveMatrix
open Finset BigOperators

lemma c2_diffH_bernstein_nonneg :
    ∀ k : Fin 25, 0 ≤ bernsteinCoeffQ 24 c2DiffH k := by
  decide +kernel

lemma c8_diffH_bernstein_nonneg :
    ∀ k : Fin 41, 0 ≤ bernsteinCoeffQ 40 c8DiffH k := by
  decide +kernel

end BookProof.Phi4.LiveMatrix
