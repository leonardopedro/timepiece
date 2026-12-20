import BookProof.Phi4.ChapterScalarLiveMatrix

namespace BookProof.Phi4.LiveMatrix

abbrev Occ := Fin 4 → ℕ

def occF (a b c d : ℕ) : Occ := ![a, b, c, d]

def incN (a : Occ) (i : Fin 4) (n : ℕ) : Occ :=
  Function.update a i (a i + n)

def decN (a : Occ) (i : Fin 4) (n : ℕ) : Occ :=
  Function.update a i (a i - n)

def add2 (a : Occ) (i : Fin 4) : Occ := incN a i 2
def sub2 (a : Occ) (i : Fin 4) : Occ := decN a i 2

def lop2Terms (t : ℚ) (i : Fin 4) (a : Occ) : List (Occ × ℚ) :=
  [ (add2 a i, 1),
    (a, t * ((a i : ℚ) + 1) + t * (a i : ℚ)),
    (sub2 a i, t * t * (a i : ℚ) * ((a i - 1 : ℕ) : ℚ)) ]

def x2m1Terms (i : Fin 4) (a : Occ) : List (Occ × ℚ) :=
  lop2Terms 1 i a ++ [(a, -1)]

def scaleTerms (c : ℚ) (terms : List (Occ × ℚ)) : List (Occ × ℚ) :=
  terms.map (fun x => (x.1, c * x.2))

def applyTerms (op : Occ → List (Occ × ℚ)) (terms : List (Occ × ℚ)) :
    List (Occ × ℚ) :=
  terms.flatMap (fun x => (op x.1).map (fun y => (y.1, x.2 * y.2)))

def wallTerms (a : Occ) : List (Occ × ℚ) :=
  applyTerms (x2m1Terms 0) (x2m1Terms 0 a)

def crossTerms (i : Fin 4) (a : Occ) : List (Occ × ℚ) :=
  applyTerms (lop2Terms 1 i) (lop2Terms 1 0 a)

def hamTerms (a : Occ) : List (Occ × ℚ) :=
  scaleTerms (-(1 / 8)) (lop2Terms (-1) 0 a) ++
  scaleTerms (1 / 4) (wallTerms a) ++
  scaleTerms (1 / 2) (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a)

#eval hamTerms (occF 0 0 0 0)

end BookProof.Phi4.LiveMatrix
