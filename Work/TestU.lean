import BookProof.Phi4.ChapterScalarChargeData
namespace BookProof.Phi4.LiveMatrix
open Finset BigOperators
def c2NormSq (v : Fin 2 → QI) : ℚ := normSqQI (v 0) + normSqQI (v 1)
example : normSqQI (c2c 0) ≤ 1 := by decide +kernel
example : normSqQI (c2c 1) ≤ 1 := by decide +kernel
example : c2NormSq c2c ≤ 1 := by decide +kernel
#reduce c2NormSq c2c
end BookProof.Phi4.LiveMatrix
