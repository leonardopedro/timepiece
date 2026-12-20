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


def occKey (a : Occ) : ℕ := a 0 + 16 * a 1 + 256 * a 2 + 4096 * a 3

def c8FullKeys : List ℕ := [
    0, 2, 34, 546, 8738, 16930, 25122, 1058, 9250, 17442,
    1570, 9762, 2082, 8226, 16418, 24610, 32802, 66, 578, 8770,
    16962, 1090, 9282, 1602, 8258, 16450, 24642, 98, 610, 8802,
    1122, 8290, 16482, 130, 642, 8322, 162, 514, 8706, 16898,
    25090, 33282, 1026, 9218, 17410, 25602, 1538, 9730, 17922, 2050,
    10242, 2562, 8194, 16386, 24578, 32770, 40962, 4, 36, 548,
    8740, 16932, 1060, 9252, 1572, 8228, 16420, 24612, 68, 580,
    8772, 1092, 8260, 16452, 100, 612, 8292, 132, 516, 8708,
    16900, 25092, 1028, 9220, 17412, 1540, 9732, 2052, 8196, 16388,
    24580, 32772, 6, 38, 550, 8742, 1062, 8230, 16422, 70,
    582, 8262, 102, 518, 8710, 16902, 1030, 9222, 1542, 8198,
    16390, 24582, 8, 40, 552, 8232, 72, 520, 8712, 1032,
    8200, 16392, 10, 42, 522, 8202, 12, 32, 544, 8736,
    16928, 25120, 1056, 9248, 17440, 1568, 9760, 2080, 8224, 16416,
    24608, 32800, 64, 576, 8768, 16960, 1088, 9280, 1600, 8256,
    16448, 24640, 96, 608, 8800, 1120, 8288, 16480, 128, 640,
    8320, 160, 512, 8704, 16896, 25088, 33280, 1024, 9216, 17408,
    25600, 1536, 9728, 17920, 2048, 10240, 2560, 8192, 16384, 24576,
    32768, 40960

]


def c8FullKeys : List ℕ := [
    0, 2, 34, 546, 8738, 16930, 25122, 1058, 9250, 17442,
    1570, 9762, 2082, 8226, 16418, 24610, 32802, 66, 578, 8770,
    16962, 1090, 9282, 1602, 8258, 16450, 24642, 98, 610, 8802,
    1122, 8290, 16482, 130, 642, 8322, 162, 514, 8706, 16898,
    25090, 33282, 1026, 9218, 17410, 25602, 1538, 9730, 17922, 2050,
    10242, 2562, 8194, 16386, 24578, 32770, 40962, 4, 36, 548,
    8740, 16932, 1060, 9252, 1572, 8228, 16420, 24612, 68, 580,
    8772, 1092, 8260, 16452, 100, 612, 8292, 132, 516, 8708,
    16900, 25092, 1028, 9220, 17412, 1540, 9732, 2052, 8196, 16388,
    24580, 32772, 6, 38, 550, 8742, 1062, 8230, 16422, 70,
    582, 8262, 102, 518, 8710, 16902, 1030, 9222, 1542, 8198,
    16390, 24582, 8, 40, 552, 8232, 72, 520, 8712, 1032,
    8200, 16392, 10, 42, 522, 8202, 12, 32, 544, 8736,
    16928, 25120, 1056, 9248, 17440, 1568, 9760, 2080, 8224, 16416,
    24608, 32800, 64, 576, 8768, 16960, 1088, 9280, 1600, 8256,
    16448, 24640, 96, 608, 8800, 1120, 8288, 16480, 128, 640,
    8320, 160, 512, 8704, 16896, 25088, 33280, 1024, 9216, 17408,
    25600, 1536, 9728, 17920, 2048, 10240, 2560, 8192, 16384, 24576,
    32768, 40960
]

example : (cpHam [(c8SupportOccFun 5, 1)]).all
    (fun x => x.2 = 0 || decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel
end ScratchImage
