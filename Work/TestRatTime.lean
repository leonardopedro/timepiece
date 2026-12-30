import BookProof.Phi4.ChapterScalarPairedKeyMatrix
set_option maxHeartbeats 0 in
example : ((List.finRange 1000 : List ℕ)).foldl (fun (acc : ℚ) (r : ℕ) =>
    acc + ((r : ℚ) / (2 ^ (20 : ℕ))) * ((r : ℚ) / (2 ^ (30 : ℕ)))) 0 ≤
      (1000000000000000000000 : ℚ) := by
  decide +kernel
