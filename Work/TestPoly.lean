import BookProof.Phi4.ChapterScalarLiveMatrixPrelude

namespace BookProof.Phi4.LiveMatrix
open Matrix
open BookProof.Phi4

noncomputable def c8A : Mat 4 4 := q (1 / 20 : ℚ) • c8G

noncomputable def c8U : ℕ → Fin 4 → QI
  | 0 => c8c
  | k + 1 => q (1 / ((k + 1 : ℕ) : ℚ)) • (c8A *ᵥ c8U k)

example : normSqQI (c8U 1 0) ≤ 1 := by decide +kernel

end BookProof.Phi4.LiveMatrix
