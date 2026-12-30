import BookProof.Phi4.ChapterScalarPairedKeyMatrix
def A (i : Fin 450) : ℚ := ((i.val * 12345678901234567890 : ℚ) / (2 ^ (60 : ℕ)))
def B (i : Fin 450) : ℚ := ((i.val * 98765432109876543210 : ℚ) / (2 ^ (61 : ℕ)))
set_option maxHeartbeats 0 in
example : Finset.univ.sum (fun i : Fin 450 => A i * B i) ≤ (10 ^ 12 : ℚ) := by
  decide +kernel
