import Work.PolyTool

namespace BookProof.Phi4.LiveMatrix
open Finset BigOperators Matrix
open BookProof.Phi4

abbrev Npoly := 12

def c8At : Mat 4 4 := q (1 / 20 : ℚ) • c8G

def c8Ut : ℕ → Fin 4 → QI
  | 0 => c8c
  | k + 1 => q (1 / ((k + 1 : ℕ) : ℚ)) • (c8At *ᵥ c8Ut k)

def c8DstarD : Mat 4 4 := c8IntertwineDefect.conjTranspose * c8IntertwineDefect

def c8Kt : Mat 4 4 := c8V.transpose * (-c8IntertwineDefect)

def c8qCoeff (r : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (Npoly + 1), ∑ j ∈ Finset.range (Npoly + 1),
    if i + j = r then
      (∑ a : Fin 4, ∑ b : Fin 4,
        star (c8Ut i a) * c8DstarD a b * c8Ut j b).re
    else 0

def c8W (j : ℕ) (a : Fin 4) : QI :=
  ∑ k ∈ Finset.range (Npoly + 1),
    if j ≤ k then q (((Nat.choose k j : ℚ) * ((-1 : ℚ) ^ j))) • c8Ut k a else 0

def c8hQ (r : ℕ) : QI :=
  ∑ i ∈ Finset.range (Npoly + 1), ∑ j ∈ Finset.range (Npoly + 1),
    if i + j = r then
      ∑ a : Fin 4, ∑ b : Fin 4, c8W i a * c8Kt a b * c8Ut j b
    else 0

def c8h2Coeff (r : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (2 * Npoly + 1), ∑ j ∈ Finset.range (2 * Npoly + 1),
    if i + j = r then (star (c8hQ i) * c8hQ j).re else 0

def c8Mr : Fin 4 → ℚ :=
  ![ (155573 * 101 : ℚ) / 10 ^ 7, (-271419 * 101 : ℚ) / 10 ^ 7,
     (412594 * 101 : ℚ) / 10 ^ 7, (-122819 * 101 : ℚ) / 10 ^ 7 ]

def c8Mh : Fin 4 → ℚ :=
  ![ (59955 * 101 : ℚ) / 10 ^ 8 + 1 / 1000,
     (-120757 * 101 : ℚ) / 10 ^ 8,
     (103195 * 101 : ℚ) / 10 ^ 8,
     (-14651 * 101 : ℚ) / 10 ^ 8 ]

def sqCoeff4 (m : Fin 4 → ℚ) (j : ℕ) : ℚ :=
  ∑ i : Fin 4, ∑ l : Fin 4,
    if (i : ℕ) + (l : ℕ) = j then m i * m l else 0

def c8DiffR (j : Fin 25) : ℚ :=
  sqCoeff4 c8Mr (j : ℕ) - c8qCoeff (j : ℕ)

def c8DiffH (j : Fin 49) : ℚ :=
  sqCoeff4 c8Mh (j : ℕ) - c8h2Coeff (j : ℕ)

example : ∀ k : Fin 25, 0 ≤ bernsteinCoeffQ 24 c8DiffR k := by
  decide +kernel

example : ∀ k : Fin 49, 0 ≤ bernsteinCoeffQ 48 c8DiffH k := by
  decide +kernel

end BookProof.Phi4.LiveMatrix
