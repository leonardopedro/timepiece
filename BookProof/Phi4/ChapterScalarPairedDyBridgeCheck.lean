import BookProof.Phi4.ChapterScalarPairedVec
import BookProof.Phi4.ChapterScalarPairedDyDataBase
import BookProof.Phi4.ChapterScalarPairedDyDataCoupled
import BookProof.Phi4.ChapterScalarPairedDyDataSpread
import BookProof.Phi4.ChapterScalarPairedResponseWindow
import BookProof.Phi4.ChapterScalarPairedResponse

/-!
# Literal bridge checks for the dyadic paired-response tables

The vector tables are compared with the literal source tables through
list-backed vectors, avoiding repeated index case splits over `Fin 450`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowMapDyRat (row : List (Fin 210 × Dy)) : List (Fin 210 × ℚ) :=
  row.map fun p => (p.1, p.2.toRat)

lemma basisBaseCol0_toQI :
    (fun i : Fin 450 => (pairedBasisBaseDyCol0 i).toQI) = pairedBaseCol0 := by
  have h := vecOfList_map DyC.toQI pairedBasisBaseDyList0
  have hcast : (fun i : Fin 450 => (pairedBasisBaseDyCol0 i).toQI) =
      (fun i : Fin pairedBasisBaseDyList0.length =>
        (vecOfList DyC pairedBasisBaseDyList0 i).toQI) := by
    funext i
    simp [pairedBasisBaseDyCol0, Fin.cast]
  rw [hcast]
  have hsrc : pairedBaseCol0 =
      (vecOfList QI (pairedBasisBaseDyList0.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisBaseDyList0.length =
          (pairedBasisBaseDyList0.map DyC.toQI).length)) := by
    simp only [pairedBaseCol0, pairedBasisBaseDyList0,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisBaseCol1_toQI :
    (fun i : Fin 450 => (pairedBasisBaseDyCol1 i).toQI) = pairedBaseCol1 := by
  have h := vecOfList_map DyC.toQI pairedBasisBaseDyList1
  have hcast : (fun i : Fin 450 => (pairedBasisBaseDyCol1 i).toQI) =
      (fun i : Fin pairedBasisBaseDyList1.length =>
        (vecOfList DyC pairedBasisBaseDyList1 i).toQI) := by
    funext i
    simp [pairedBasisBaseDyCol1, Fin.cast]
  rw [hcast]
  have hsrc : pairedBaseCol1 =
      (vecOfList QI (pairedBasisBaseDyList1.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisBaseDyList1.length =
          (pairedBasisBaseDyList1.map DyC.toQI).length)) := by
    simp only [pairedBaseCol1, pairedBasisBaseDyList1,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisBaseCol2_toQI :
    (fun i : Fin 450 => (pairedBasisBaseDyCol2 i).toQI) = pairedBaseCol2 := by
  have h := vecOfList_map DyC.toQI pairedBasisBaseDyList2
  have hcast : (fun i : Fin 450 => (pairedBasisBaseDyCol2 i).toQI) =
      (fun i : Fin pairedBasisBaseDyList2.length =>
        (vecOfList DyC pairedBasisBaseDyList2 i).toQI) := by
    funext i
    simp [pairedBasisBaseDyCol2, Fin.cast]
  rw [hcast]
  have hsrc : pairedBaseCol2 =
      (vecOfList QI (pairedBasisBaseDyList2.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisBaseDyList2.length =
          (pairedBasisBaseDyList2.map DyC.toQI).length)) := by
    simp only [pairedBaseCol2, pairedBasisBaseDyList2,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisBaseCol3_toQI :
    (fun i : Fin 450 => (pairedBasisBaseDyCol3 i).toQI) = pairedBaseCol3 := by
  have h := vecOfList_map DyC.toQI pairedBasisBaseDyList3
  have hcast : (fun i : Fin 450 => (pairedBasisBaseDyCol3 i).toQI) =
      (fun i : Fin pairedBasisBaseDyList3.length =>
        (vecOfList DyC pairedBasisBaseDyList3 i).toQI) := by
    funext i
    simp [pairedBasisBaseDyCol3, Fin.cast]
  rw [hcast]
  have hsrc : pairedBaseCol3 =
      (vecOfList QI (pairedBasisBaseDyList3.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisBaseDyList3.length =
          (pairedBasisBaseDyList3.map DyC.toQI).length)) := by
    simp only [pairedBaseCol3, pairedBasisBaseDyList3,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisBaseCol4_toQI :
    (fun i : Fin 450 => (pairedBasisBaseDyCol4 i).toQI) = pairedBaseCol4 := by
  have h := vecOfList_map DyC.toQI pairedBasisBaseDyList4
  have hcast : (fun i : Fin 450 => (pairedBasisBaseDyCol4 i).toQI) =
      (fun i : Fin pairedBasisBaseDyList4.length =>
        (vecOfList DyC pairedBasisBaseDyList4 i).toQI) := by
    funext i
    simp [pairedBasisBaseDyCol4, Fin.cast]
  rw [hcast]
  have hsrc : pairedBaseCol4 =
      (vecOfList QI (pairedBasisBaseDyList4.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisBaseDyList4.length =
          (pairedBasisBaseDyList4.map DyC.toQI).length)) := by
    simp only [pairedBaseCol4, pairedBasisBaseDyList4,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisBase_toQI :
    ∀ j : Fin 5, ∀ i : Fin 450,
      pairedBaseBasis j i = (pairedBasisBaseDy j i).toQI := by
  intro j i
  fin_cases j
  · exact congrFun basisBaseCol0_toQI.symm i
  · exact congrFun basisBaseCol1_toQI.symm i
  · exact congrFun basisBaseCol2_toQI.symm i
  · exact congrFun basisBaseCol3_toQI.symm i
  · exact congrFun basisBaseCol4_toQI.symm i

lemma GBase_toQI :
    ∀ k : Fin 5, ∀ j : Fin 5,
      pairedBaseG k j = (pairedBaseGDy k j).toQI := by
  intro k j
  fin_cases k <;> fin_cases j <;> with_unfolding_all rfl

lemma pairedBasec_eq_dy :
    ∀ j : Fin 5, pairedBasec j = (pairedBasecDy j).toQI := by
  intro j
  fin_cases j <;> with_unfolding_all rfl

lemma targetBase_eq_dy_vec :
    pairedTargetBase =
      fun i => rowMapDyRat (pairedTargetBaseDy i) := by
  have hmap := vecOfList_map rowMapDyRat pairedTargetBaseDyList
  have hcast : (fun i : Fin 450 =>
        rowMapDyRat (pairedTargetBaseDy i)) =
      (fun i : Fin pairedTargetBaseDyList.length =>
        rowMapDyRat (vecOfList (List (Fin 210 × Dy))
          pairedTargetBaseDyList i)) := by
    funext i
    simp [pairedTargetBaseDy, Fin.cast]
  have hsrc : pairedTargetBase =
      (vecOfList (List (Fin 210 × ℚ))
        (pairedTargetBaseDyList.map rowMapDyRat)) ∘
        (Fin.cast (by simp : pairedTargetBaseDyList.length =
          (pairedTargetBaseDyList.map rowMapDyRat).length)) := by
    simp only [pairedTargetBase, pairedTargetBaseDyList,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hcast, hsrc]
  exact hmap.symm

lemma basisCoupledCol0_toQI :
    (fun i : Fin 450 => (pairedBasisCoupledDyCol0 i).toQI) = pairedCoupledCol0 := by
  have h := vecOfList_map DyC.toQI pairedBasisCoupledDyList0
  have hcast : (fun i : Fin 450 => (pairedBasisCoupledDyCol0 i).toQI) =
      (fun i : Fin pairedBasisCoupledDyList0.length =>
        (vecOfList DyC pairedBasisCoupledDyList0 i).toQI) := by
    funext i
    simp [pairedBasisCoupledDyCol0, Fin.cast]
  rw [hcast]
  have hsrc : pairedCoupledCol0 =
      (vecOfList QI (pairedBasisCoupledDyList0.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisCoupledDyList0.length =
          (pairedBasisCoupledDyList0.map DyC.toQI).length)) := by
    simp only [pairedCoupledCol0, pairedBasisCoupledDyList0,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisCoupledCol1_toQI :
    (fun i : Fin 450 => (pairedBasisCoupledDyCol1 i).toQI) = pairedCoupledCol1 := by
  have h := vecOfList_map DyC.toQI pairedBasisCoupledDyList1
  have hcast : (fun i : Fin 450 => (pairedBasisCoupledDyCol1 i).toQI) =
      (fun i : Fin pairedBasisCoupledDyList1.length =>
        (vecOfList DyC pairedBasisCoupledDyList1 i).toQI) := by
    funext i
    simp [pairedBasisCoupledDyCol1, Fin.cast]
  rw [hcast]
  have hsrc : pairedCoupledCol1 =
      (vecOfList QI (pairedBasisCoupledDyList1.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisCoupledDyList1.length =
          (pairedBasisCoupledDyList1.map DyC.toQI).length)) := by
    simp only [pairedCoupledCol1, pairedBasisCoupledDyList1,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisCoupledCol2_toQI :
    (fun i : Fin 450 => (pairedBasisCoupledDyCol2 i).toQI) = pairedCoupledCol2 := by
  have h := vecOfList_map DyC.toQI pairedBasisCoupledDyList2
  have hcast : (fun i : Fin 450 => (pairedBasisCoupledDyCol2 i).toQI) =
      (fun i : Fin pairedBasisCoupledDyList2.length =>
        (vecOfList DyC pairedBasisCoupledDyList2 i).toQI) := by
    funext i
    simp [pairedBasisCoupledDyCol2, Fin.cast]
  rw [hcast]
  have hsrc : pairedCoupledCol2 =
      (vecOfList QI (pairedBasisCoupledDyList2.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisCoupledDyList2.length =
          (pairedBasisCoupledDyList2.map DyC.toQI).length)) := by
    simp only [pairedCoupledCol2, pairedBasisCoupledDyList2,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisCoupledCol3_toQI :
    (fun i : Fin 450 => (pairedBasisCoupledDyCol3 i).toQI) = pairedCoupledCol3 := by
  have h := vecOfList_map DyC.toQI pairedBasisCoupledDyList3
  have hcast : (fun i : Fin 450 => (pairedBasisCoupledDyCol3 i).toQI) =
      (fun i : Fin pairedBasisCoupledDyList3.length =>
        (vecOfList DyC pairedBasisCoupledDyList3 i).toQI) := by
    funext i
    simp [pairedBasisCoupledDyCol3, Fin.cast]
  rw [hcast]
  have hsrc : pairedCoupledCol3 =
      (vecOfList QI (pairedBasisCoupledDyList3.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisCoupledDyList3.length =
          (pairedBasisCoupledDyList3.map DyC.toQI).length)) := by
    simp only [pairedCoupledCol3, pairedBasisCoupledDyList3,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisCoupledCol4_toQI :
    (fun i : Fin 450 => (pairedBasisCoupledDyCol4 i).toQI) = pairedCoupledCol4 := by
  have h := vecOfList_map DyC.toQI pairedBasisCoupledDyList4
  have hcast : (fun i : Fin 450 => (pairedBasisCoupledDyCol4 i).toQI) =
      (fun i : Fin pairedBasisCoupledDyList4.length =>
        (vecOfList DyC pairedBasisCoupledDyList4 i).toQI) := by
    funext i
    simp [pairedBasisCoupledDyCol4, Fin.cast]
  rw [hcast]
  have hsrc : pairedCoupledCol4 =
      (vecOfList QI (pairedBasisCoupledDyList4.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisCoupledDyList4.length =
          (pairedBasisCoupledDyList4.map DyC.toQI).length)) := by
    simp only [pairedCoupledCol4, pairedBasisCoupledDyList4,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisCoupled_toQI :
    ∀ j : Fin 5, ∀ i : Fin 450,
      pairedCoupledBasis j i = (pairedBasisCoupledDy j i).toQI := by
  intro j i
  fin_cases j
  · exact congrFun basisCoupledCol0_toQI.symm i
  · exact congrFun basisCoupledCol1_toQI.symm i
  · exact congrFun basisCoupledCol2_toQI.symm i
  · exact congrFun basisCoupledCol3_toQI.symm i
  · exact congrFun basisCoupledCol4_toQI.symm i

lemma GCoupled_toQI :
    ∀ k : Fin 5, ∀ j : Fin 5,
      pairedCoupledG k j = (pairedCoupledGDy k j).toQI := by
  intro k j
  fin_cases k <;> fin_cases j <;> with_unfolding_all rfl

lemma pairedCoupledc_eq_dy :
    ∀ j : Fin 5, pairedCoupledc j = (pairedCoupledcDy j).toQI := by
  intro j
  fin_cases j <;> with_unfolding_all rfl

lemma targetCoupled_eq_dy_vec :
    pairedTargetCoupledScaled =
      fun i => rowMapDyRat (pairedTargetCoupledDy i) := by
  have hmap := vecOfList_map rowMapDyRat pairedTargetCoupledDyList
  have hcast : (fun i : Fin 450 =>
        rowMapDyRat (pairedTargetCoupledDy i)) =
      (fun i : Fin pairedTargetCoupledDyList.length =>
        rowMapDyRat (vecOfList (List (Fin 210 × Dy))
          pairedTargetCoupledDyList i)) := by
    funext i
    simp [pairedTargetCoupledDy, Fin.cast]
  have hsrc : pairedTargetCoupledScaled =
      (vecOfList (List (Fin 210 × ℚ))
        (pairedTargetCoupledDyList.map rowMapDyRat)) ∘
        (Fin.cast (by simp : pairedTargetCoupledDyList.length =
          (pairedTargetCoupledDyList.map rowMapDyRat).length)) := by
    simp only [pairedTargetCoupledScaled, pairedTargetCoupledDyList,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hcast, hsrc]
  exact hmap.symm

lemma basisSpreadCol0_toQI :
    (fun i : Fin 450 => (pairedBasisSpreadDyCol0 i).toQI) = pairedSpreadCol0 := by
  have h := vecOfList_map DyC.toQI pairedBasisSpreadDyList0
  have hcast : (fun i : Fin 450 => (pairedBasisSpreadDyCol0 i).toQI) =
      (fun i : Fin pairedBasisSpreadDyList0.length =>
        (vecOfList DyC pairedBasisSpreadDyList0 i).toQI) := by
    funext i
    simp [pairedBasisSpreadDyCol0, Fin.cast]
  rw [hcast]
  have hsrc : pairedSpreadCol0 =
      (vecOfList QI (pairedBasisSpreadDyList0.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisSpreadDyList0.length =
          (pairedBasisSpreadDyList0.map DyC.toQI).length)) := by
    simp only [pairedSpreadCol0, pairedBasisSpreadDyList0,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisSpreadCol1_toQI :
    (fun i : Fin 450 => (pairedBasisSpreadDyCol1 i).toQI) = pairedSpreadCol1 := by
  have h := vecOfList_map DyC.toQI pairedBasisSpreadDyList1
  have hcast : (fun i : Fin 450 => (pairedBasisSpreadDyCol1 i).toQI) =
      (fun i : Fin pairedBasisSpreadDyList1.length =>
        (vecOfList DyC pairedBasisSpreadDyList1 i).toQI) := by
    funext i
    simp [pairedBasisSpreadDyCol1, Fin.cast]
  rw [hcast]
  have hsrc : pairedSpreadCol1 =
      (vecOfList QI (pairedBasisSpreadDyList1.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisSpreadDyList1.length =
          (pairedBasisSpreadDyList1.map DyC.toQI).length)) := by
    simp only [pairedSpreadCol1, pairedBasisSpreadDyList1,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisSpreadCol2_toQI :
    (fun i : Fin 450 => (pairedBasisSpreadDyCol2 i).toQI) = pairedSpreadCol2 := by
  have h := vecOfList_map DyC.toQI pairedBasisSpreadDyList2
  have hcast : (fun i : Fin 450 => (pairedBasisSpreadDyCol2 i).toQI) =
      (fun i : Fin pairedBasisSpreadDyList2.length =>
        (vecOfList DyC pairedBasisSpreadDyList2 i).toQI) := by
    funext i
    simp [pairedBasisSpreadDyCol2, Fin.cast]
  rw [hcast]
  have hsrc : pairedSpreadCol2 =
      (vecOfList QI (pairedBasisSpreadDyList2.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisSpreadDyList2.length =
          (pairedBasisSpreadDyList2.map DyC.toQI).length)) := by
    simp only [pairedSpreadCol2, pairedBasisSpreadDyList2,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisSpreadCol3_toQI :
    (fun i : Fin 450 => (pairedBasisSpreadDyCol3 i).toQI) = pairedSpreadCol3 := by
  have h := vecOfList_map DyC.toQI pairedBasisSpreadDyList3
  have hcast : (fun i : Fin 450 => (pairedBasisSpreadDyCol3 i).toQI) =
      (fun i : Fin pairedBasisSpreadDyList3.length =>
        (vecOfList DyC pairedBasisSpreadDyList3 i).toQI) := by
    funext i
    simp [pairedBasisSpreadDyCol3, Fin.cast]
  rw [hcast]
  have hsrc : pairedSpreadCol3 =
      (vecOfList QI (pairedBasisSpreadDyList3.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisSpreadDyList3.length =
          (pairedBasisSpreadDyList3.map DyC.toQI).length)) := by
    simp only [pairedSpreadCol3, pairedBasisSpreadDyList3,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisSpreadCol4_toQI :
    (fun i : Fin 450 => (pairedBasisSpreadDyCol4 i).toQI) = pairedSpreadCol4 := by
  have h := vecOfList_map DyC.toQI pairedBasisSpreadDyList4
  have hcast : (fun i : Fin 450 => (pairedBasisSpreadDyCol4 i).toQI) =
      (fun i : Fin pairedBasisSpreadDyList4.length =>
        (vecOfList DyC pairedBasisSpreadDyList4 i).toQI) := by
    funext i
    simp [pairedBasisSpreadDyCol4, Fin.cast]
  rw [hcast]
  have hsrc : pairedSpreadCol4 =
      (vecOfList QI (pairedBasisSpreadDyList4.map DyC.toQI)) ∘
        (Fin.cast (by simp : pairedBasisSpreadDyList4.length =
          (pairedBasisSpreadDyList4.map DyC.toQI).length)) := by
    simp only [pairedSpreadCol4, pairedBasisSpreadDyList4,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hsrc]
  exact h

lemma basisSpread_toQI :
    ∀ j : Fin 5, ∀ i : Fin 450,
      pairedSpreadBasis j i = (pairedBasisSpreadDy j i).toQI := by
  intro j i
  fin_cases j
  · exact congrFun basisSpreadCol0_toQI.symm i
  · exact congrFun basisSpreadCol1_toQI.symm i
  · exact congrFun basisSpreadCol2_toQI.symm i
  · exact congrFun basisSpreadCol3_toQI.symm i
  · exact congrFun basisSpreadCol4_toQI.symm i

lemma GSpread_toQI :
    ∀ k : Fin 5, ∀ j : Fin 5,
      pairedSpreadG k j = (pairedSpreadGDy k j).toQI := by
  intro k j
  fin_cases k <;> fin_cases j <;> with_unfolding_all rfl

lemma pairedSpreadc_eq_dy :
    ∀ j : Fin 5, pairedSpreadc j = (pairedSpreadcDy j).toQI := by
  intro j
  fin_cases j <;> with_unfolding_all rfl

lemma targetSpread_eq_dy_vec :
    pairedTargetSpread =
      fun i => rowMapDyRat (pairedTargetSpreadDy i) := by
  have hmap := vecOfList_map rowMapDyRat pairedTargetSpreadDyList
  have hcast : (fun i : Fin 450 =>
        rowMapDyRat (pairedTargetSpreadDy i)) =
      (fun i : Fin pairedTargetSpreadDyList.length =>
        rowMapDyRat (vecOfList (List (Fin 210 × Dy))
          pairedTargetSpreadDyList i)) := by
    funext i
    simp [pairedTargetSpreadDy, Fin.cast]
  have hsrc : pairedTargetSpread =
      (vecOfList (List (Fin 210 × ℚ))
        (pairedTargetSpreadDyList.map rowMapDyRat)) ∘
        (Fin.cast (by simp : pairedTargetSpreadDyList.length =
          (pairedTargetSpreadDyList.map rowMapDyRat).length)) := by
    simp only [pairedTargetSpread, pairedTargetSpreadDyList,
      List.map_cons, List.map_nil]
    with_unfolding_all rfl
  rw [hcast, hsrc]
  exact hmap.symm

end BookProof.Phi4.PairedAction
