import BookProof.Phi4.ChapterScalarPairedCompData
import BookProof.Phi4.ChapterScalarPairedCheckLookup

/-!
# Literal component sums for the three paired-response action matrices

The sparse component rows in `pairedCompRows` are now identified with the
actual rational entries `pairedBmidQ` for the `base`, `coupled`, and `spread`
cells.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

lemma pairedBmidQ_base_eq_rows (i : Fin 450) (r : Fin 210) :
    pairedBmidQ 1 1 i r =
      sumKey i (pairedCompRows r).1 +
        sumKey i (pairedCompRows r).2.1 +
        sumKey i (pairedCompRows r).2.2 := by
  rw [← pairedBmidKey_eq 1 1 i r, pairedBmidKey_eq_compSums]
  have h := compSum_eq_literal pairedTermLookupTreeOK_support i r
  rw [h.1, h.2.1, h.2.2]
  ring

lemma pairedBmidQ_coupled_eq_rows (i : Fin 450) (r : Fin 210) :
    pairedBmidQ (11 / 10) 1 i r =
      sumKey i (pairedCompRows r).1 +
        (11 / 10) * sumKey i (pairedCompRows r).2.1 +
        sumKey i (pairedCompRows r).2.2 := by
  rw [← pairedBmidKey_eq (11 / 10) 1 i r, pairedBmidKey_eq_compSums]
  have h := compSum_eq_literal pairedTermLookupTreeOK_support i r
  rw [h.1, h.2.1, h.2.2]
  norm_num

lemma pairedBmidQ_spread_eq_rows (i : Fin 450) (r : Fin 210) :
    pairedBmidQ 1 (3 / 2) i r =
      sumKey i (pairedCompRows r).1 +
        sumKey i (pairedCompRows r).2.1 +
        (9 / 4) * sumKey i (pairedCompRows r).2.2 := by
  rw [← pairedBmidKey_eq 1 (3 / 2) i r, pairedBmidKey_eq_compSums]
  have h := compSum_eq_literal pairedTermLookupTreeOK_support i r
  rw [h.1, h.2.1, h.2.2]
  norm_num

end BookProof.Phi4.PairedAction
