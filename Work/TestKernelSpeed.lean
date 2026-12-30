import BookProof.Phi4.ChapterScalarPairedCheckCoeffBase
namespace BookProof.Phi4.PairedAction
open BookProof.Phi4.PairedResponseSupport
example : (List.finRange 210).all (fun r =>
    decide ((pairedHamTerms 1 1 (pairedSupportFun r)).length ≤ 50)) = true := by
  decide +kernel
end BookProof.Phi4.PairedAction
