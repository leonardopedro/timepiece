import BookProof.Phi4.ChapterScalarPairedKeyMatrix

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

def insertSortedPair : List (ℕ × ℚ) → ℕ × ℚ → List (ℕ × ℚ)
  | [], p => [p]
  | (k, v) :: rest, p =>
      if p.1 < k then p :: (k, v) :: rest
      else if k < p.1 then (k, v) :: insertSortedPair rest p
      else (k, v + p.2) :: rest

def groupPairs (l : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  l.foldl insertSortedPair []

def baseRow0Terms : List (ℕ × ℚ) :=
  (pairedHamTerms 1 1 (pairedSupportFun 0)).map (fun x =>
    (occKey x.1, x.2 * pairedSqrtMid (pairedSupportFun 0) x.1))

def baseRow0Lit : List (ℕ × ℚ) :=
[(0, ((17 : ℚ) / 8)),
 (6, ((4257730594083746633823627305271 : ℚ) / 1267650600228229401496703205376)),
 (20, ((776274285672996741013591073169 : ℚ) / 633825300114114700748351602688)),
 (36, ((224091083899144559674927752909 : ℚ) / 316912650057057350374175801344)),
 (38, (1 : ℚ)),
 (256, ((224091083899144559674927752909 : ℚ) / 316912650057057350374175801344)),
 (258, (1 : ℚ)),
 (1296, ((224091083899144559674927752909 : ℚ) / 316912650057057350374175801344)),
 (1298, (1 : ℚ))]

set_option maxHeartbeats 0 in
example : groupPairs baseRow0Terms = baseRow0Lit := by
  decide +kernel

end BookProof.Phi4.PairedAction
