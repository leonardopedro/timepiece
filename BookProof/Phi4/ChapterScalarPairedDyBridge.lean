import BookProof.Phi4.ChapterScalarPairedDyDataBase
import BookProof.Phi4.ChapterScalarPairedDyDataCoupled
import BookProof.Phi4.ChapterScalarPairedDyDataSpread
import BookProof.Phi4.ChapterScalarPairedSparseAction

/-!
# Dyadic bridge for the paired-response matrices

This module identifies the literal dyadic tables with the rational action,
basis and generator data, and transports the closed residual matrices into
unnormalized dyadic form.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponse

def dyFoldRow (row : List (Fin 210 × Dy)) (f : Fin 210 → DyC) : DyC :=
  match row with
  | [] => DyC.zero
  | p :: rest => ((DyC.ofDy p.2).mul (f p.1)).add (dyFoldRow rest f)

lemma toQI_dyFoldRow_direct (row : List (Fin 210 × Dy))
    (f : Fin 210 → QI) (fD : Fin 210 → DyC)
    (hf : ∀ r, f r = (fD r).toQI) :
    (dyFoldRow row fD).toQI =
      (row.map fun p => qi p.2.toRat 0 * f p.1).sum := by
  induction row with
  | nil => simp [dyFoldRow, DyC.toQI_zero]
  | cons p rest ih =>
      cases p with
      | mk r d =>
          simp only [List.map_cons, List.sum_cons, dyFoldRow,
            DyC.toQI_add, DyC.toQI_mul, DyC.toQI_ofDy]
          rw [hf r, ih]

lemma closedMVTarget_toDy_direct
    (target : Fin 450 → List (Fin 210 × ℚ))
    (targetDy : Fin 450 → List (Fin 210 × Dy))
    (V : Fin 5 → Fin 450 → QI) (VDy : Fin 5 → Fin 450 → DyC)
    (hT : ∀ i, target i =
      (targetDy i).map fun p => (p.1, p.2.toRat))
    (hV : ∀ j i, V j i = (VDy j i).toQI) :
    closedMVTarget target V =
      fun i j => (dyFoldRow (targetDy i)
        (fun r => VDy j (pairedSupportRows r))).toQI := by
  funext i j
  unfold closedMVTarget
  rw [hT i]
  exact (toQI_dyFoldRow_direct (targetDy i)
    (fun r => V j (pairedSupportRows r))
    (fun r => VDy j (pairedSupportRows r))
    (fun r => hV j (pairedSupportRows r))).symm

def dyVG (VDy : Fin 5 → Fin 450 → DyC) (GDy : Fin 5 → Fin 5 → DyC)
    (i : Fin 450) (j : Fin 5) : DyC :=
  ((((VDy 0 i).mul (GDy 0 j)).add
     ((VDy 1 i).mul (GDy 1 j))).add
     ((VDy 2 i).mul (GDy 2 j))).add
     ((VDy 3 i).mul (GDy 3 j)) |>.add
     ((VDy 4 i).mul (GDy 4 j))

lemma toQI_dyVG_direct
    (V : Fin 5 → Fin 450 → QI) (VDy : Fin 5 → Fin 450 → DyC)
    (G : Mat 5 5) (GDy : Fin 5 → Fin 5 → DyC)
    (hV : ∀ k i, V k i = (VDy k i).toQI)
    (hG : ∀ k j, G k j = (GDy k j).toQI)
    (i : Fin 450) (j : Fin 5) :
    (dyVG VDy GDy i j).toQI = pairedVG V G i j := by
  unfold dyVG pairedVG
  rw [Fin.sum_univ_five]
  simp only [DyC.toQI_add, DyC.toQI_mul]
  rw [← hV 0 i, ← hV 1 i, ← hV 2 i, ← hV 3 i, ← hV 4 i,
    ← hG 0 j, ← hG 1 j, ← hG 2 j, ← hG 3 j, ← hG 4 j]

/-- The `qi 0 1` factor in unnormalized dyadic form. -/
def DyC.I : DyC := ⟨Dy.zero, Dy.one⟩

@[simp] lemma DyC.toQI_I : DyC.I.toQI = qi 0 1 := by
  apply QuadraticAlgebra.ext <;> simp [DyC.I, DyC.toQI, qi]

/-- The rational scalar ten in dyadic form. -/
def DyC.ten : DyC := DyC.ofDy ⟨(10 : Int), 0⟩

@[simp] lemma DyC.toQI_ten : DyC.ten.toQI = qi (10 : ℚ) 0 := by
  apply QuadraticAlgebra.ext <;> simp [DyC.ten, DyC.toQI, DyC.ofDy, Dy.toRat, qi]

def dyResidual (targetDy : Fin 450 → List (Fin 210 × Dy))
    (VDy : Fin 5 → Fin 450 → DyC) (GDy : Fin 5 → Fin 5 → DyC)
    (i : Fin 450) (j : Fin 5) : DyC :=
  (dyVG VDy GDy i j).add
    (DyC.I.mul (dyFoldRow (targetDy i)
      (fun r => VDy j (pairedSupportRows r))))

def dyResidualScaled (targetScaledDy : Fin 450 → List (Fin 210 × Dy))
    (VDy : Fin 5 → Fin 450 → DyC) (GDy : Fin 5 → Fin 5 → DyC)
    (i : Fin 450) (j : Fin 5) : DyC :=
  (DyC.ten.mul (dyVG VDy GDy i j)).add
    (DyC.I.mul (dyFoldRow (targetScaledDy i)
      (fun r => VDy j (pairedSupportRows r))))

lemma targetBase_eq_dy :
    ∀ i : Fin 450, pairedTargetBase i =
      (pairedTargetBaseDy i).map fun p => (p.1, p.2.toRat)  := by
  intro i
  fin_cases i <;> rfl
lemma basisBase_toQI :
    ∀ j : Fin 5, ∀ i : Fin 450,
      pairedBaseBasis j i = (pairedBasisBaseDy j i).toQI  := by
  intro j i
  fin_cases j <;> fin_cases i <;> rfl
lemma GBase_toQI :
    ∀ k : Fin 5, ∀ j : Fin 5,
      pairedBaseG k j = (pairedBaseGDy k j).toQI  := by
  intro k j
  fin_cases k <;> fin_cases j <;> rfl
lemma pairedBaseRClosed_eq_dy :
    pairedBaseRClosed =
      fun i j => (dyResidual pairedTargetBaseDy pairedBasisBaseDy
        pairedBaseGDy i j).toQI := by
  unfold pairedBaseRClosed
  rw [closedMVTarget_toDy_direct pairedTargetBase pairedTargetBaseDy
    pairedBaseBasis pairedBasisBaseDy targetBase_eq_dy basisBase_toQI]
  funext i j
  rw [← toQI_dyVG_direct pairedBaseBasis pairedBasisBaseDy
    pairedBaseG pairedBaseGDy basisBase_toQI GBase_toQI i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dyResidual,
    DyC.toQI_add, DyC.toQI_mul, DyC.toQI_I]

lemma targetSpread_eq_dy :
    ∀ i : Fin 450, pairedTargetSpread i =
      (pairedTargetSpreadDy i).map fun p => (p.1, p.2.toRat)  := by
  intro i
  fin_cases i <;> rfl
lemma basisSpread_toQI :
    ∀ j : Fin 5, ∀ i : Fin 450,
      pairedSpreadBasis j i = (pairedBasisSpreadDy j i).toQI  := by
  intro j i
  fin_cases j <;> fin_cases i <;> rfl
lemma GSpread_toQI :
    ∀ k : Fin 5, ∀ j : Fin 5,
      pairedSpreadG k j = (pairedSpreadGDy k j).toQI  := by
  intro k j
  fin_cases k <;> fin_cases j <;> rfl
lemma pairedSpreadRClosed_eq_dy :
    pairedSpreadRClosed =
      fun i j => (dyResidual pairedTargetSpreadDy pairedBasisSpreadDy
        pairedSpreadGDy i j).toQI := by
  unfold pairedSpreadRClosed
  rw [closedMVTarget_toDy_direct pairedTargetSpread pairedTargetSpreadDy
    pairedSpreadBasis pairedBasisSpreadDy targetSpread_eq_dy basisSpread_toQI]
  funext i j
  rw [← toQI_dyVG_direct pairedSpreadBasis pairedBasisSpreadDy
    pairedSpreadG pairedSpreadGDy basisSpread_toQI GSpread_toQI i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dyResidual,
    DyC.toQI_add, DyC.toQI_mul, DyC.toQI_I]

lemma targetCoupledScaled_eq_dy :
    ∀ i : Fin 450, pairedTargetCoupledScaled i =
      (pairedTargetCoupledDy i).map fun p => (p.1, p.2.toRat)  := by
  intro i
  fin_cases i <;> rfl
lemma basisCoupled_toQI :
    ∀ j : Fin 5, ∀ i : Fin 450,
      pairedCoupledBasis j i = (pairedBasisCoupledDy j i).toQI  := by
  intro j i
  fin_cases j <;> fin_cases i <;> rfl
lemma GCoupled_toQI :
    ∀ k : Fin 5, ∀ j : Fin 5,
      pairedCoupledG k j = (pairedCoupledGDy k j).toQI  := by
  intro k j
  fin_cases k <;> fin_cases j <;> rfl
lemma closedMVTarget_coupledScaled_eq (V : Fin 5 → Fin 450 → QI) :
    closedMVTarget pairedTargetCoupledScaled V =
      qi (10 : ℚ) 0 • closedMVTarget pairedTargetCoupled V := by
  rw [← pairedBmidLitCoupled_mul_pairedVs_eq_closed_scaled V,
    ← pairedBmidLitCoupled_mul_pairedVs_eq_closed V]

lemma pairedCoupledRClosed_eq_dy_scaled
    (i : Fin 450) (j : Fin 5) :
    (dyResidualScaled pairedTargetCoupledDy pairedBasisCoupledDy
      pairedCoupledGDy i j).toQI =
      qi (10 : ℚ) 0 * pairedCoupledRClosed i j := by
  have hfold : (dyFoldRow (pairedTargetCoupledDy i)
      (fun r => pairedBasisCoupledDy j (pairedSupportRows r))).toQI =
      closedMVTarget pairedTargetCoupledScaled pairedCoupledBasis i j := by
    have h := congrFun (congrFun (closedMVTarget_toDy_direct
      pairedTargetCoupledScaled pairedTargetCoupledDy
      pairedCoupledBasis pairedBasisCoupledDy
      targetCoupledScaled_eq_dy basisCoupled_toQI) i) j
    exact h.symm
  calc
    (dyResidualScaled pairedTargetCoupledDy pairedBasisCoupledDy
        pairedCoupledGDy i j).toQI =
      qi (10 : ℚ) 0 * pairedVG pairedCoupledBasis pairedCoupledG i j +
        qi 0 1 * (dyFoldRow (pairedTargetCoupledDy i)
          (fun r => pairedBasisCoupledDy j (pairedSupportRows r))).toQI := by
      simp [dyResidualScaled, DyC.toQI_add, DyC.toQI_mul, DyC.toQI_ten,
        DyC.toQI_I, toQI_dyVG_direct pairedCoupledBasis pairedBasisCoupledDy
          pairedCoupledG pairedCoupledGDy basisCoupled_toQI GCoupled_toQI i j]
    _ = qi (10 : ℚ) 0 * pairedVG pairedCoupledBasis pairedCoupledG i j +
        qi 0 1 * (qi (10 : ℚ) 0 *
          closedMVTarget pairedTargetCoupled pairedCoupledBasis i j) := by
      rw [hfold, closedMVTarget_coupledScaled_eq]
      rw [Matrix.smul_apply, smul_eq_mul]
    _ = qi (10 : ℚ) 0 * (pairedVG pairedCoupledBasis pairedCoupledG i j +
        qi 0 1 * closedMVTarget pairedTargetCoupled pairedCoupledBasis i j) := by
      ring
    _ = qi (10 : ℚ) 0 * pairedCoupledRClosed i j := by
      simp [pairedCoupledRClosed, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]

end BookProof.Phi4.PairedAction
