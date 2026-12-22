import BookProof.Phi4.ChapterScalarLiveMatrixPrelude

namespace BookProof.Phi4.LiveMatrix
open Matrix
open BookProof.Phi4

def c8At : Mat 4 4 := (q (1 / 20 : ℚ)) • c8G

def c8Ut : ℕ → Fin 4 → QI
  | 0 => c8c
  | k + 1 => (q (1 / ((k + 1 : ℕ) : ℚ))) • (c8At *ᵥ c8Ut k)

#eval normSqQI (c8Ut 3 0)
example : frobSqVec (c8Ut 3) ≤ 1 := by decide +kernel

end BookProof.Phi4.LiveMatrix
