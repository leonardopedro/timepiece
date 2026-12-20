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

