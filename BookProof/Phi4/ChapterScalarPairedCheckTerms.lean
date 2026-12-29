import BookProof.Phi4.ChapterScalarPairedBase
namespace BookProof.Phi4.PairedAction
open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix
open scoped InnerProductSpace
set_option maxHeartbeats 0 in
lemma pairedTermsInWindowKey_support (r : Fin 210) :
    pairedTermsInWindowKey (pairedSupportFun r) = true := by
  revert r
  decide +kernel

end BookProof.Phi4.PairedAction
