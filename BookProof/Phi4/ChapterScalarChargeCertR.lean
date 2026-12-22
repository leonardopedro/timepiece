import BookProof.Phi4.ChapterScalarChargeData

namespace BookProof.Phi4.LiveMatrix
open Finset BigOperators

lemma c2_Mr_bernstein_nonneg :
    ∀ k : Fin 4, 0 ≤ bernsteinCoeffQ 3 c2Mr k := by
  decide +kernel

lemma c8_Mr_bernstein_nonneg :
    ∀ k : Fin 4, 0 ≤ bernsteinCoeffQ 3 c8Mr k := by
  decide +kernel

lemma c2_Mh_bernstein_nonneg :
    ∀ k : Fin 4, 0 ≤ bernsteinCoeffQ 3 c2Mh k := by
  decide +kernel

lemma c8_Mh_bernstein_nonneg :
    ∀ k : Fin 4, 0 ≤ bernsteinCoeffQ 3 c8Mh k := by
  decide +kernel

lemma c2_diffR_bernstein_nonneg :
    ∀ k : Fin 13, 0 ≤ bernsteinCoeffQ 12 c2DiffR k := by
  decide +kernel

lemma c8_diffR_bernstein_nonneg :
    ∀ k : Fin 21, 0 ≤ bernsteinCoeffQ 20 c8DiffR k := by
  decide +kernel

lemma c2_U_frob_bound (k : Fin 7) :
    frobSqVec (c2Ut (k : ℕ)) ≤ (c2UcoeffBound (k : ℕ)) ^ 2 := by
  revert k
  decide +kernel

lemma c8_U_frob_bound (k : Fin 11) :
    frobSqVec (c8Ut (k : ℕ)) ≤ (c8UcoeffBound (k : ℕ)) ^ 2 := by
  revert k
  decide +kernel

end BookProof.Phi4.LiveMatrix
