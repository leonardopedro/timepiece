import BookProof.Phi4.ChapterScalarPairedBmidData

/-!
# Literal `450 × 210` action matrices for the paired-response cells
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport

noncomputable def pairedBmidLitBase : Mat 450 210 :=
  fun i r => qi (sumKey i (pairedCompRows r).1 +
    sumKey i (pairedCompRows r).2.1 +
    sumKey i (pairedCompRows r).2.2) 0

noncomputable def pairedBmidLitCoupled : Mat 450 210 :=
  fun i r => qi (sumKey i (pairedCompRows r).1 +
    (11 / 10) * sumKey i (pairedCompRows r).2.1 +
    sumKey i (pairedCompRows r).2.2) 0

noncomputable def pairedBmidLitSpread : Mat 450 210 :=
  fun i r => qi (sumKey i (pairedCompRows r).1 +
    sumKey i (pairedCompRows r).2.1 +
    (9 / 4) * sumKey i (pairedCompRows r).2.2) 0

lemma pairedBmidQI_base_eq_lit : pairedBmidQI 1 1 = pairedBmidLitBase := by
  funext i r
  unfold pairedBmidQI pairedBmidLitBase
  rw [pairedBmidQ_base_eq_rows]

lemma pairedBmidQI_coupled_eq_lit :
    pairedBmidQI (11 / 10) 1 = pairedBmidLitCoupled := by
  funext i r
  unfold pairedBmidQI pairedBmidLitCoupled
  rw [pairedBmidQ_coupled_eq_rows]

lemma pairedBmidQI_spread_eq_lit :
    pairedBmidQI 1 (3 / 2) = pairedBmidLitSpread := by
  funext i r
  unfold pairedBmidQI pairedBmidLitSpread
  rw [pairedBmidQ_spread_eq_rows]

end BookProof.Phi4.PairedAction
