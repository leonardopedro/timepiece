import BookProof.Phi4.ChapterScalarPairedKeyMatrix
namespace BookProof.Phi4.PairedAction
open BookProof.Phi4.PairedResponseSupport
set_option maxHeartbeats 0 in
example : ∀ r : Fin 210, pairedHamTermLookupOK 1 1 (pairedSupportFun r) = true := by
  decide +kernel
end BookProof.Phi4.PairedAction
