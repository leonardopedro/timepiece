import BookProof.Phi4.ChapterScalarPairedKeyMatrix
namespace BookProof.Phi4.PairedAction
open BookProof.Phi4.PairedResponseSupport
set_option maxHeartbeats 0 in
example : pairedBmidQ 1 1 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ = 17 / 8 := by
  decide +kernel
end BookProof.Phi4.PairedAction
