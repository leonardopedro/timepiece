import BookProof.Phi4.ChapterScalarLiveMatrix
abbrev Occ := Fin 4 → ℕ
def occ4 (a b c d : ℕ) : Occ := ![a, b, c, d]
def t : Fin 5 → Occ := ![occ4 0 0 0 0, occ4 2 0 0 0, occ4 0 2 0 0, occ4 0 0 2 0, occ4 0 0 0 2]
