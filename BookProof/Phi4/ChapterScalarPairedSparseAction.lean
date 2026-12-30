import BookProof.Phi4.ChapterScalarPairedSparse
import BookProof.Phi4.ChapterScalarPairedRmatLit

/-!
# Sparse action matrices for the paired-response cells

This module identifies the literal action matrices with target-row grouped
sparse matrices and defines the corresponding sparse residual matrices.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponse

lemma qi_zero_zero : qi 0 0 = 0 := by
  apply QuadraticAlgebra.ext <;> simp [qi]

@[simp] lemma qi_zero_zero_simp : qi 0 0 = 0 := qi_zero_zero

lemma qi_add_apply (a b : ℚ) : qi (a + b) 0 = qi a 0 + qi b 0 := by
  apply QuadraticAlgebra.ext <;> simp [qi]

lemma sum_qi_indicator_mul {n : ℕ} (k : Fin n) (v : ℚ) (f : Fin n → QI) :
    (∑ r : Fin n, qi (if k = r then v else 0) 0 * f r) =
      qi v 0 * f k := by
  classical
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hr
    have hkr : k ≠ r := fun h => hr h.symm
    simp [hkr]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma sum_sumKeyN_qi_mul {n : ℕ} (l : List (Fin n × ℚ)) (f : Fin n → QI) :
    (∑ r : Fin n, qi (sumKeyN r l) 0 * f r) =
      (l.map fun p => qi p.2 0 * f p.1).sum := by
  induction l with
  | nil => simp [sumKeyN]
  | cons x xs ih =>
      cases x with
      | mk k v =>
          simp only [sumKeyN, List.map_cons, List.sum_cons]
          have hstep : ∀ r : Fin n,
              qi ((if k = r then v else 0) + sumKeyN r xs) 0 * f r =
                qi (if k = r then v else 0) 0 * f r +
                  qi (sumKeyN r xs) 0 * f r := by
            intro r
            rw [qi_add_apply, add_mul]
          simp_rw [hstep]
          rw [Finset.sum_add_distrib, sum_qi_indicator_mul k v f, ih]

lemma pairedBmidLitBase_apply_eq_target (i : Fin 450) (r : Fin 210) :
    pairedBmidLitBase i r =
      qi (sumKeyN r (pairedTargetBase i)) 0 := by
  unfold pairedBmidLitBase
  have hw : sumKey i (weightedRowBase r) =
      sumKey i (pairedCompRows r).1 +
        sumKey i (pairedCompRows r).2.1 +
        sumKey i (pairedCompRows r).2.2 := by
    simp only [weightedRowBase]
    rw [sumKey_append, sumKey_append]
  rw [← hw, sumKeyN_weightedRowBase_eq_target]

lemma pairedBmidLitCoupled_apply_eq_target (i : Fin 450) (r : Fin 210) :
    pairedBmidLitCoupled i r =
      qi (sumKeyN r (pairedTargetCoupled i)) 0 := by
  unfold pairedBmidLitCoupled
  have hw : sumKey i (weightedRowCoupled r) =
      sumKey i (pairedCompRows r).1 +
        (11 / 10 : ℚ) * sumKey i (pairedCompRows r).2.1 +
        sumKey i (pairedCompRows r).2.2 := by
    simp only [weightedRowCoupled]
    rw [sumKey_append, sumKey_append, sumKey_scaleTerms]
  rw [← hw, sumKeyN_weightedRowCoupled_eq_target]

lemma pairedBmidLitSpread_apply_eq_target (i : Fin 450) (r : Fin 210) :
    pairedBmidLitSpread i r =
      qi (sumKeyN r (pairedTargetSpread i)) 0 := by
  unfold pairedBmidLitSpread
  have hw : sumKey i (weightedRowSpread r) =
      sumKey i (pairedCompRows r).1 +
        sumKey i (pairedCompRows r).2.1 +
        (9 / 4 : ℚ) * sumKey i (pairedCompRows r).2.2 := by
    simp only [weightedRowSpread]
    rw [sumKey_append, sumKey_append, sumKey_scaleTerms]
  rw [← hw, sumKeyN_weightedRowSpread_eq_target]

/-- The target-row grouped sparse action by the support matrix `pairedVs`. -/
def closedMVTarget (target : Fin 450 → List (Fin 210 × ℚ))
    (V : Fin 5 → Fin 450 → QI) : Mat 450 5 :=
  fun i j => ((target i).map fun p =>
    qi p.2 0 * V j (pairedSupportRows p.1)).sum

lemma pairedBmidLitBase_mul_pairedVs_eq_closed
    (V : Fin 5 → Fin 450 → QI) :
    pairedBmidLitBase * pairedVs V = closedMVTarget pairedTargetBase V := by
  funext i j
  rw [Matrix.mul_apply]
  simp only [pairedVs, closedMVTarget]
  have hrewrite : ∀ r : Fin 210,
      pairedBmidLitBase i r = qi (sumKeyN r (pairedTargetBase i)) 0 :=
    fun r => pairedBmidLitBase_apply_eq_target i r
  simp_rw [hrewrite]
  exact sum_sumKeyN_qi_mul (pairedTargetBase i)
    (fun r => V j (pairedSupportRows r))

lemma pairedBmidLitCoupled_mul_pairedVs_eq_closed
    (V : Fin 5 → Fin 450 → QI) :
    pairedBmidLitCoupled * pairedVs V =
      closedMVTarget pairedTargetCoupled V := by
  funext i j
  rw [Matrix.mul_apply]
  simp only [pairedVs, closedMVTarget]
  have hrewrite : ∀ r : Fin 210,
      pairedBmidLitCoupled i r = qi (sumKeyN r (pairedTargetCoupled i)) 0 :=
    fun r => pairedBmidLitCoupled_apply_eq_target i r
  simp_rw [hrewrite]
  exact sum_sumKeyN_qi_mul (pairedTargetCoupled i)
    (fun r => V j (pairedSupportRows r))

lemma pairedBmidLitCoupled_mul_pairedVs_eq_closed_scaled
    (V : Fin 5 → Fin 450 → QI) :
    qi (10 : ℚ) 0 • (pairedBmidLitCoupled * pairedVs V) =
      closedMVTarget pairedTargetCoupledScaled V := by
  funext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [pairedVs, closedMVTarget]
  have hrewrite : ∀ r : Fin 210,
      qi (10 : ℚ) 0 * pairedBmidLitCoupled i r =
        qi (sumKeyN r (pairedTargetCoupledScaled i)) 0 := by
    intro r
    have hrow : sumKeyN r (pairedTargetCoupledScaled i) =
        (10 : ℚ) * sumKeyN r (pairedTargetCoupled i) := by
      rw [← sumKeyN_weightedRowCoupledScaled_eq_target i r]
      have hw : sumKey i (weightedRowCoupledScaled r) =
          (10 : ℚ) * sumKey i (weightedRowCoupled r) := by
        simp only [weightedRowCoupledScaled, weightedRowCoupled,
          sumKey_append, sumKey_scaleTerms]
        ring
      rw [hw, sumKeyN_weightedRowCoupled_eq_target i r]
    rw [pairedBmidLitCoupled_apply_eq_target, hrow]
    apply QuadraticAlgebra.ext <;> simp [qi]
  have hsum : ∑ r : Fin 210, qi (10 : ℚ) 0 * pairedBmidLitCoupled i r *
      V j (pairedSupportRows r) =
      ∑ r : Fin 210, qi (sumKeyN r (pairedTargetCoupledScaled i)) 0 *
        V j (pairedSupportRows r) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hrewrite r]
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (sum_sumKeyN_qi_mul (pairedTargetCoupledScaled i)
    (fun r => V j (pairedSupportRows r)))
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_assoc, hrewrite r]

lemma pairedBmidLitSpread_mul_pairedVs_eq_closed
    (V : Fin 5 → Fin 450 → QI) :
    pairedBmidLitSpread * pairedVs V =
      closedMVTarget pairedTargetSpread V := by
  funext i j
  rw [Matrix.mul_apply]
  simp only [pairedVs, closedMVTarget]
  have hrewrite : ∀ r : Fin 210,
      pairedBmidLitSpread i r = qi (sumKeyN r (pairedTargetSpread i)) 0 :=
    fun r => pairedBmidLitSpread_apply_eq_target i r
  simp_rw [hrewrite]
  exact sum_sumKeyN_qi_mul (pairedTargetSpread i)
    (fun r => V j (pairedSupportRows r))

/-- Sparse closed residual matrices, using the target-row grouped action. -/
def pairedBaseRClosed : Mat 450 5 :=
  pairedVG pairedBaseBasis pairedBaseG +
    qi 0 1 • closedMVTarget pairedTargetBase pairedBaseBasis

def pairedCoupledRClosed : Mat 450 5 :=
  pairedVG pairedCoupledBasis pairedCoupledG +
    qi 0 1 • closedMVTarget pairedTargetCoupled pairedCoupledBasis

def pairedSpreadRClosed : Mat 450 5 :=
  pairedVG pairedSpreadBasis pairedSpreadG +
    qi 0 1 • closedMVTarget pairedTargetSpread pairedSpreadBasis

lemma pairedBaseRLit_eq_closed : pairedBaseRLit = pairedBaseRClosed := by
  unfold pairedBaseRLit pairedBaseRClosed
  rw [pairedBmidLitBase_mul_pairedVs_eq_closed]

lemma pairedCoupledRLit_eq_closed :
    pairedCoupledRLit = pairedCoupledRClosed := by
  unfold pairedCoupledRLit pairedCoupledRClosed
  rw [pairedBmidLitCoupled_mul_pairedVs_eq_closed]

lemma pairedSpreadRLit_eq_closed :
    pairedSpreadRLit = pairedSpreadRClosed := by
  unfold pairedSpreadRLit pairedSpreadRClosed
  rw [pairedBmidLitSpread_mul_pairedVs_eq_closed]

end BookProof.Phi4.PairedAction
