import BookProof.Phi4.ChapterScalarLiveMatrix


abbrev Occ := Fin 4 → ℕ

def occ4 (a b c d : ℕ) : Occ := ![a, b, c, d]

def c2SupportOccFun : Fin 5 → Occ := ![
    occ4 0 0 0 0, occ4 2 0 0 0, occ4 0 2 0 0, occ4 0 0 2 0,
    occ4 0 0 0 2
]

def c2FullOccFun : Fin 25 → Occ := ![
    occ4 0 0 0 0, occ4 2 0 0 0, occ4 2 2 0 0, occ4 2 2 2 0,
    occ4 2 2 0 2, occ4 2 4 0 0, occ4 2 0 2 0, occ4 2 0 2 2,
    occ4 2 0 4 0, occ4 2 0 0 2, occ4 2 0 0 4, occ4 4 0 0 0,
    occ4 4 2 0 0, occ4 4 0 2 0, occ4 4 0 0 2, occ4 6 0 0 0,
    occ4 0 2 0 0, occ4 0 2 2 0, occ4 0 2 0 2, occ4 0 4 0 0,
    occ4 0 0 2 0, occ4 0 0 2 2, occ4 0 0 4 0, occ4 0 0 0 2,
    occ4 0 0 0 4
]

def c8SupportOccFun : Fin 70 → Occ := ![
    occ4 0 0 0 0, occ4 2 0 0 0, occ4 2 2 0 0, occ4 2 2 2 0,
    occ4 2 2 2 2, occ4 2 2 4 0, occ4 2 2 0 2, occ4 2 2 0 4,
    occ4 2 4 0 0, occ4 2 4 2 0, occ4 2 4 0 2, occ4 2 6 0 0,
    occ4 2 0 2 0, occ4 2 0 2 2, occ4 2 0 2 4, occ4 2 0 4 0,
    occ4 2 0 4 2, occ4 2 0 6 0, occ4 2 0 0 2, occ4 2 0 0 4,
    occ4 2 0 0 6, occ4 4 0 0 0, occ4 4 2 0 0, occ4 4 2 2 0,
    occ4 4 2 0 2, occ4 4 4 0 0, occ4 4 0 2 0, occ4 4 0 2 2,
    occ4 4 0 4 0, occ4 4 0 0 2, occ4 4 0 0 4, occ4 6 0 0 0,
    occ4 6 2 0 0, occ4 6 0 2 0, occ4 6 0 0 2, occ4 8 0 0 0,
    occ4 0 2 0 0, occ4 0 2 2 0, occ4 0 2 2 2, occ4 0 2 2 4,
    occ4 0 2 4 0, occ4 0 2 4 2, occ4 0 2 6 0, occ4 0 2 0 2,
    occ4 0 2 0 4, occ4 0 2 0 6, occ4 0 4 0 0, occ4 0 4 2 0,
    occ4 0 4 2 2, occ4 0 4 4 0, occ4 0 4 0 2, occ4 0 4 0 4,
    occ4 0 6 0 0, occ4 0 6 2 0, occ4 0 6 0 2, occ4 0 8 0 0,
    occ4 0 0 2 0, occ4 0 0 2 2, occ4 0 0 2 4, occ4 0 0 2 6,
    occ4 0 0 4 0, occ4 0 0 4 2, occ4 0 0 4 4, occ4 0 0 6 0,
    occ4 0 0 6 2, occ4 0 0 8 0, occ4 0 0 0 2, occ4 0 0 0 4,
    occ4 0 0 0 6, occ4 0 0 0 8
]

def c8FullOccFun : Fin 182 → Occ := ![
    occ4 0 0 0 0, occ4 2 0 0 0, occ4 2 2 0 0, occ4 2 2 2 0,
    occ4 2 2 2 2, occ4 2 2 2 4, occ4 2 2 2 6, occ4 2 2 4 0,
    occ4 2 2 4 2, occ4 2 2 4 4, occ4 2 2 6 0, occ4 2 2 6 2,
    occ4 2 2 8 0, occ4 2 2 0 2, occ4 2 2 0 4, occ4 2 2 0 6,
    occ4 2 2 0 8, occ4 2 4 0 0, occ4 2 4 2 0, occ4 2 4 2 2,
    occ4 2 4 2 4, occ4 2 4 4 0, occ4 2 4 4 2, occ4 2 4 6 0,
    occ4 2 4 0 2, occ4 2 4 0 4, occ4 2 4 0 6, occ4 2 6 0 0,
    occ4 2 6 2 0, occ4 2 6 2 2, occ4 2 6 4 0, occ4 2 6 0 2,
    occ4 2 6 0 4, occ4 2 8 0 0, occ4 2 8 2 0, occ4 2 8 0 2,
    occ4 2 10 0 0, occ4 2 0 2 0, occ4 2 0 2 2, occ4 2 0 2 4,
    occ4 2 0 2 6, occ4 2 0 2 8, occ4 2 0 4 0, occ4 2 0 4 2,
    occ4 2 0 4 4, occ4 2 0 4 6, occ4 2 0 6 0, occ4 2 0 6 2,
    occ4 2 0 6 4, occ4 2 0 8 0, occ4 2 0 8 2, occ4 2 0 10 0,
    occ4 2 0 0 2, occ4 2 0 0 4, occ4 2 0 0 6, occ4 2 0 0 8,
    occ4 2 0 0 10, occ4 4 0 0 0, occ4 4 2 0 0, occ4 4 2 2 0,
    occ4 4 2 2 2, occ4 4 2 2 4, occ4 4 2 4 0, occ4 4 2 4 2,
    occ4 4 2 6 0, occ4 4 2 0 2, occ4 4 2 0 4, occ4 4 2 0 6,
    occ4 4 4 0 0, occ4 4 4 2 0, occ4 4 4 2 2, occ4 4 4 4 0,
    occ4 4 4 0 2, occ4 4 4 0 4, occ4 4 6 0 0, occ4 4 6 2 0,
    occ4 4 6 0 2, occ4 4 8 0 0, occ4 4 0 2 0, occ4 4 0 2 2,
    occ4 4 0 2 4, occ4 4 0 2 6, occ4 4 0 4 0, occ4 4 0 4 2,
    occ4 4 0 4 4, occ4 4 0 6 0, occ4 4 0 6 2, occ4 4 0 8 0,
    occ4 4 0 0 2, occ4 4 0 0 4, occ4 4 0 0 6, occ4 4 0 0 8,
    occ4 6 0 0 0, occ4 6 2 0 0, occ4 6 2 2 0, occ4 6 2 2 2,
    occ4 6 2 4 0, occ4 6 2 0 2, occ4 6 2 0 4, occ4 6 4 0 0,
    occ4 6 4 2 0, occ4 6 4 0 2, occ4 6 6 0 0, occ4 6 0 2 0,
    occ4 6 0 2 2, occ4 6 0 2 4, occ4 6 0 4 0, occ4 6 0 4 2,
    occ4 6 0 6 0, occ4 6 0 0 2, occ4 6 0 0 4, occ4 6 0 0 6,
    occ4 8 0 0 0, occ4 8 2 0 0, occ4 8 2 2 0, occ4 8 2 0 2,
    occ4 8 4 0 0, occ4 8 0 2 0, occ4 8 0 2 2, occ4 8 0 4 0,
    occ4 8 0 0 2, occ4 8 0 0 4, occ4 10 0 0 0, occ4 10 2 0 0,
    occ4 10 0 2 0, occ4 10 0 0 2, occ4 12 0 0 0, occ4 0 2 0 0,
    occ4 0 2 2 0, occ4 0 2 2 2, occ4 0 2 2 4, occ4 0 2 2 6,
    occ4 0 2 4 0, occ4 0 2 4 2, occ4 0 2 4 4, occ4 0 2 6 0,
    occ4 0 2 6 2, occ4 0 2 8 0, occ4 0 2 0 2, occ4 0 2 0 4,
    occ4 0 2 0 6, occ4 0 2 0 8, occ4 0 4 0 0, occ4 0 4 2 0,
    occ4 0 4 2 2, occ4 0 4 2 4, occ4 0 4 4 0, occ4 0 4 4 2,
    occ4 0 4 6 0, occ4 0 4 0 2, occ4 0 4 0 4, occ4 0 4 0 6,
    occ4 0 6 0 0, occ4 0 6 2 0, occ4 0 6 2 2, occ4 0 6 4 0,
    occ4 0 6 0 2, occ4 0 6 0 4, occ4 0 8 0 0, occ4 0 8 2 0,
    occ4 0 8 0 2, occ4 0 10 0 0, occ4 0 0 2 0, occ4 0 0 2 2,
    occ4 0 0 2 4, occ4 0 0 2 6, occ4 0 0 2 8, occ4 0 0 4 0,
    occ4 0 0 4 2, occ4 0 0 4 4, occ4 0 0 4 6, occ4 0 0 6 0,
    occ4 0 0 6 2, occ4 0 0 6 4, occ4 0 0 8 0, occ4 0 0 8 2,
    occ4 0 0 10 0, occ4 0 0 0 2, occ4 0 0 0 4, occ4 0 0 0 6,
    occ4 0 0 0 8, occ4 0 0 0 10
]


open BookProof.Phi4
open BookProof.Phi4.LiveMatrix

set_option maxRecDepth 10000

namespace ScratchImage

abbrev Occ := Fin 4 → ℕ
abbrev CoeffPoly := List (Occ × ℚ)

def occFun (a : Fin 4 →₀ ℕ) : Occ := fun i => a i

def occ4 (a b c d : ℕ) : Occ := ![a, b, c, d]

def incOcc (a : Occ) (i : Fin 4) : Occ := Function.update a i (a i + 1)
def decOcc (a : Occ) (i : Fin 4) : Occ := Function.update a i (a i - 1)

def cpAdd (P Q : CoeffPoly) : CoeffPoly := P ++ Q
def cpScale (r : ℚ) (P : CoeffPoly) : CoeffPoly :=
  if r = 0 then [] else P.map fun x => (x.1, r * x.2)

def cpX (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  P.flatMap fun x => [(incOcc x.1 i, x.2), (decOcc x.1 i, x.2 * (x.1 i : ℚ))]

def cpAnn (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  P.map fun x => (decOcc x.1 i, x.2 * (x.1 i : ℚ))

def cpCre (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  P.map fun x => (incOcc x.1 i, x.2)

def cpSub (P Q : CoeffPoly) : CoeffPoly := cpAdd P (cpScale (-1) Q)

def cpCoreD (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  cpSub (cpScale (1 / 2 : ℚ) (cpAnn i P)) (cpScale (1 / 2 : ℚ) (cpCre i P))

def cpMom2 (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  cpScale (-1) (cpCoreD i (cpCoreD i P))

def cpWallOp (P : CoeffPoly) : CoeffPoly :=
  let Q := cpSub (cpX 0 (cpX 0 P)) P
  cpSub (cpX 0 (cpX 0 Q)) Q

def cpCrossOp (i : Fin 4) (P : CoeffPoly) : CoeffPoly :=
  cpX i (cpX i (cpX 0 (cpX 0 P)))

def cpHam (P : CoeffPoly) : CoeffPoly :=
  cpScale (1 / 2 : ℚ)
    (cpAdd (cpAdd (cpAdd (cpAdd (cpMom2 0 P)
      (cpScale (1 / 2 : ℚ) (cpWallOp P))) (cpCrossOp 1 P)) (cpCrossOp 2 P))
      (cpCrossOp 3 P))

def coeff (P : CoeffPoly) (b : Occ) : ℚ :=
  P.foldl (fun acc x => if x.1 = b then acc + x.2 else acc) 0

def factProd (a : Occ) : ℕ :=
  (Nat.factorial (a 0)) * (Nat.factorial (a 1)) *
    (Nat.factorial (a 2)) * (Nat.factorial (a 3))

open ScratchOcc

#eval (cpHam [(occ4 0 0 0 0, 1)]).length
#eval coeff (cpHam [(occ4 0 0 0 0, 1)]) (occ4 4 0 0 0)
#eval (cpHam [(occ4 2 2 2 2, 1)]).length
#eval (cpHam [(occ4 2 2 2 2, 1)]).all
  (fun x => x.2 = 0 || decide (x.1 ∈ ((List.finRange 182).map c8FullOccFun)))

example : coeff (cpHam [(occ4 0 0 0 0, 1)]) (occ4 4 0 0 0) = 1 / 4 := by
  decide +kernel

example : (cpHam [(occ4 2 2 2 2, 1)]).all
    (fun x => x.2 = 0 || decide (x.1 ∈ ((List.finRange 182).map c8FullOccFun))) = true := by
  decide +kernel

-- all support states stay inside full list
example : (List.finRange 70).all (fun r =>
    (cpHam [(c8SupportOccFun r, 1)]).all
      (fun x => x.2 = 0 || decide (x.1 ∈ ((List.finRange 182).map c8FullOccFun)))) = true := by
  decide +kernel

end ScratchImage
