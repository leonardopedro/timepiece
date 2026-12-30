import BookProof.Phi4.ChapterScalarPairedResponsePath
namespace BookProof.Phi4.PairedResponsePath
open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponse
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponsePath
open BookProof.Phi4.PairedAction
set_option maxHeartbeats 4000000 in
lemma test_leak_frobSq :
    frobSqVec (pairedSeedCoord - pairedVmul pairedBaseBasis pairedBasec) ≤
      (1 / 10 ^ 6 : ℚ) ^ 2 := by
  decide +kernel
end BookProof.Phi4.PairedResponsePath
