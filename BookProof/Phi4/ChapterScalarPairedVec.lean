import BookProof.Phi4.ChapterScalarPairedDyadic

/-!
# List-backed vectors for the dyadic bridge

This module maps a finite list to a function on `Fin l.length` and records
the map commutation needed to compare literal tables without case splitting
over hundreds of indices.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4.LiveMatrix

def vecOfList (α : Type) : (l : List α) → Fin l.length → α
  | [], i => Fin.elim0 i
  | d :: l, i => Fin.cases (motive := fun _ => α)
      d (fun j => vecOfList α l j) i

lemma vecOfList_map {α β : Type} (f : α → β) (l : List α) :
    (fun i : Fin l.length => f (vecOfList α l i)) =
      (vecOfList β (l.map f)) ∘
        (Fin.cast (by simp : l.length = (l.map f).length)) := by
  induction l with
  | nil => funext i; exact Fin.elim0 i
  | cons d l ih =>
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [vecOfList]
      · intro j
        simpa [vecOfList] using congrFun ih j

end BookProof.Phi4.PairedAction
