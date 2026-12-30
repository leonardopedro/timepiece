import BookProof.Phi4.ChapterScalarPairedRmatLit
namespace BookProof.Phi4.PairedAction
open BookProof.Phi4.LiveMatrix
set_option maxHeartbeats 0 in
theorem test_r00 :
    pairedBaseRLit 0 0 = qi ((-33202305754149591096064058579986107580999 : ℚ) / 5846006549323611672814739330865132078623730171904) ((5383884910555697605267782721127559067633 : ℚ) / 1461501637330902918203684832716283019655932542976) := by
  decide +kernel
end BookProof.Phi4.PairedAction
