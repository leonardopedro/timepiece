import BookProof.Phi4.ChapterScalarLiveMatrix
open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
abbrev Occ := Fin 4 → ℕ
abbrev CoeffPoly := List (Occ × ℚ)
def occ4 (a b c d : ℕ) : Occ := ![a, b, c, d]
def cpAdd (P Q : CoeffPoly) : CoeffPoly := P ++ Q
def cpScale (r : ℚ) (P : CoeffPoly) : CoeffPoly :=
  if r = 0 then [] else P.map fun x => (x.1, r * x.2)
def cpX (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  P.flatMap fun x => [(Function.update x.1 i (x.1 i + 1), x.2),
    (Function.update x.1 i (x.1 i - 1), x.2 * (x.1 i : ℚ))]
#eval (cpX 0 [(occ4 0 0 0 0, 1)]).length
