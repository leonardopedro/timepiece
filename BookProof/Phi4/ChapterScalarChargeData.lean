import BookProof.Phi4.ChapterScalarChargePoly

namespace BookProof.Phi4.LiveMatrix
open Finset BigOperators Matrix
open BookProof.Phi4

/-- Degree of the `C = 2` finite-charge Taylor certificate. -/
abbrev c2ChargeDeg : ℕ := 6
/-- Degree of the `C = 8` finite-charge Taylor certificate. -/
abbrev c8ChargeDeg : ℕ := 10

/-- Coefficients of the square of a degree-`≤ 3` rational polynomial. -/
def sqCoeff4 (m : Fin 4 → ℚ) (j : ℕ) : ℚ :=
  ∑ i : Fin 4, ∑ l : Fin 4,
    if (i : ℕ) + (l : ℕ) = j then m i * m l else 0

/-! ## `C = 2, m = 2` finite Taylor data -/

def c2At : Mat 2 2 := q (1 / 100 : ℚ) • c2G

def c2Ut : ℕ → Fin 2 → QI
  | 0 => c2c
  | k + 1 => q (1 / ((k + 1 : ℕ) : ℚ)) • (c2At *ᵥ c2Ut k)

def c2DstarD : Mat 2 2 :=
  c2IntertwineDefect.conjTranspose * c2IntertwineDefect

def c2Kt : Mat 2 2 := c2V.transpose * (-c2IntertwineDefect)

def c2qCoeff (r : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (c2ChargeDeg + 1),
    ∑ j ∈ Finset.range (c2ChargeDeg + 1),
      if i + j = r then
        (∑ a : Fin 2, ∑ b : Fin 2,
          star (c2Ut i a) * c2DstarD a b * c2Ut j b).re
      else 0

def c2W (j : ℕ) (a : Fin 2) : QI :=
  ∑ k ∈ Finset.range (c2ChargeDeg + 1),
    if j ≤ k then q ((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j) • c2Ut k a else 0

def c2hQ (r : ℕ) : QI :=
  ∑ i ∈ Finset.range (c2ChargeDeg + 1),
    ∑ j ∈ Finset.range (c2ChargeDeg + 1),
      if i + j = r then
        ∑ a : Fin 2, ∑ b : Fin 2,
          c2W i a * c2Kt a b * c2Ut j b
      else 0

def c2h2Coeff (r : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (2 * c2ChargeDeg + 1),
    ∑ j ∈ Finset.range (2 * c2ChargeDeg + 1),
      if i + j = r then (star (c2hQ i) * c2hQ j).re else 0

def c2Mr : Fin 4 → ℚ :=
  ![ (2291 : ℚ) / 1000, (-9 : ℚ) / 100, (51 : ℚ) / 1000, 0 ]

def c2Mh : Fin 4 → ℚ :=
  ![ (7703 : ℚ) / 100000 + 1 / 10000, (-65 : ℚ) / 10000,
     (3 : ℚ) / 10000, 0 ]

def c2DiffR (j : Fin 13) : ℚ :=
  sqCoeff4 c2Mr (j : ℕ) - c2qCoeff (j : ℕ)

def c2DiffH (j : Fin 25) : ℚ :=
  sqCoeff4 c2Mh (j : ℕ) - c2h2Coeff (j : ℕ)

/-! ## `C = 8, m = 4` finite Taylor data -/

def c8At : Mat 4 4 := q (1 / 20 : ℚ) • c8G

def c8Ut : ℕ → Fin 4 → QI
  | 0 => c8c
  | k + 1 => q (1 / ((k + 1 : ℕ) : ℚ)) • (c8At *ᵥ c8Ut k)

def c8DstarD : Mat 4 4 :=
  c8IntertwineDefect.conjTranspose * c8IntertwineDefect

def c8Kt : Mat 4 4 := c8V.transpose * (-c8IntertwineDefect)

def c8qCoeff (r : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (c8ChargeDeg + 1),
    ∑ j ∈ Finset.range (c8ChargeDeg + 1),
      if i + j = r then
        (∑ a : Fin 4, ∑ b : Fin 4,
          star (c8Ut i a) * c8DstarD a b * c8Ut j b).re
      else 0

def c8W (j : ℕ) (a : Fin 4) : QI :=
  ∑ k ∈ Finset.range (c8ChargeDeg + 1),
    if j ≤ k then q ((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j) • c8Ut k a else 0

def c8hQ (r : ℕ) : QI :=
  ∑ i ∈ Finset.range (c8ChargeDeg + 1),
    ∑ j ∈ Finset.range (c8ChargeDeg + 1),
      if i + j = r then
        ∑ a : Fin 4, ∑ b : Fin 4,
          c8W i a * c8Kt a b * c8Ut j b
      else 0

def c8h2Coeff (r : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (2 * c8ChargeDeg + 1),
    ∑ j ∈ Finset.range (2 * c8ChargeDeg + 1),
      if i + j = r then (star (c8hQ i) * c8hQ j).re else 0

def c8Mr : Fin 4 → ℚ :=
  ![ (155573 * 101 : ℚ) / 10 ^ 7, (-271419 * 101 : ℚ) / 10 ^ 7,
     (412594 * 101 : ℚ) / 10 ^ 7, (-122819 * 101 : ℚ) / 10 ^ 7 ]

def c8Mh : Fin 4 → ℚ :=
  ![ (59955 * 101 : ℚ) / 10 ^ 8 + 1 / 1000,
     (-120757 * 101 : ℚ) / 10 ^ 8,
     (103195 * 101 : ℚ) / 10 ^ 8,
     (-14651 * 101 : ℚ) / 10 ^ 8 ]

def c8DiffR (j : Fin 21) : ℚ :=
  sqCoeff4 c8Mr (j : ℕ) - c8qCoeff (j : ℕ)

def c8DiffH (j : Fin 41) : ℚ :=
  sqCoeff4 c8Mh (j : ℕ) - c8h2Coeff (j : ℕ)

/-! ## Coefficient-norm bounds for the truncated orbits -/

def c2UcoeffBound : ℕ → ℚ
  | 0 => 10001 / 10000
  | 1 => 401 / 10000
  | 2 => 7 / 2500
  | 3 => 1 / 5000
  | _ => 1 / 10000

def c8UcoeffBound : ℕ → ℚ
  | 0 => 10001 / 10000
  | 1 => 1043 / 5000
  | 2 => 909 / 10000
  | 3 => 37 / 1250
  | 4 => 73 / 10000
  | 5 => 3 / 2000
  | 6 => 3 / 10000
  | _ => 1 / 10000

end BookProof.Phi4.LiveMatrix
