import BookProof.Phi4.ChapterScalarPairedKeyMatrix

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

def pairIdx (key : ℕ) : Fin 450 :=
  let n := pairedFullKeys.findIdx (fun k => k == key)
  if h : n < 450 then ⟨n, h⟩ else ⟨0, by norm_num⟩

def sparseTerms (lam wq : ℚ) (r : Fin 210) :
    List (Fin 450 × ℚ) :=
  (pairedHamTerms lam wq (pairedSupportFun r)).map (fun x =>
    (pairIdx (occKey x.1),
      x.2 * pairedSqrtMid (pairedSupportFun r) x.1))

#eval! (List.finRange 3).map (fun r => (sparseTerms 1 1 ⟨r, by decide⟩).length)

#eval (sparseTerms 1 1 0).length

end BookProof.Phi4.PairedAction
