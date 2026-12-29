import BookProof.Phi4.ChapterScalarPairedSqrtTree

/-!
# Rational action matrix of the paired-response cells (`X3c`)

The `210`-row support of `ChapterScalarPairedSupport.lean` carries the exact
Hermite action `pairedHamTerms`.  This file identifies the rational matrix
`pairedBmidQI` as the window action on each support row, bounds the column
error by `10⁻¹²`, and lifts the bound to the `5` Krylov basis columns.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseWide
open BookProof.Phi4.PairedResponseSupport
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.Phi4.PairedAction
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix
open scoped InnerProductSpace

/-! ## Relation of the action columns to the `450`-label window -/

def pairedTermsInWindowKey (a : Occ) : Bool :=
  (pairedHamOccs a).all (fun b => pairedFullKeyTree.mem (occKey b))

lemma paired_list_sum_eq_sum_rows {α : Type*} [AddCommMonoid α]
    (terms : List (Occ × ℚ))
    (hterm : ∀ x ∈ terms, ∃ i : Fin 450, x.1 = pairedFullFun i)
    (f : Occ × ℚ → α) :
    List.sum (terms.map f) =
      ∑ i : Fin 450,
        List.sum ((terms.filter (fun x => decide (x.1 = pairedFullFun i))).map f) := by
  revert hterm
  induction terms with
  | nil => intro _; simp
  | cons x xs ih =>
      intro hterm
      have hx0 := hterm x (by simp)
      obtain ⟨i0, hi0⟩ := hx0
      have hxs : ∀ y ∈ xs, ∃ i : Fin 450, y.1 = pairedFullFun i :=
        fun y hy => hterm y (by simp [hy])
      rw [List.map_cons, List.sum_cons, ih hxs]
      have hsplit : (Finset.univ : Finset (Fin 450)).sum
          (fun i => List.sum (((x :: xs).filter
            (fun x => decide (x.1 = pairedFullFun i))).map f)) =
          (Finset.univ : Finset (Fin 450)).sum (fun i =>
            List.sum ((xs.filter (fun x => decide (x.1 = pairedFullFun i))).map f) +
              if x.1 = pairedFullFun i then f x else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hxi : x.1 = pairedFullFun i
        · simp [hxi, List.map_cons, List.sum_cons, add_comm]
        · simp [hxi]
      rw [hsplit, Finset.sum_add_distrib]
      have hsumeq :
          (Finset.univ : Finset (Fin 450)).sum
            (fun i => if x.1 = pairedFullFun i then f x else 0) = f x := by
        rw [Finset.sum_eq_single i0]
        · simp [hi0]
        · intro i _ hne
          have hbi : x.1 ≠ pairedFullFun i := by
            intro h
            apply hne
            rw [hi0] at h
            exact (pairedFullFun_injective h).symm
          simp [hbi]
        · intro hi
          exact (hi (Finset.mem_univ i0)).elim
      rw [hsumeq]
      abel

noncomputable def pairedApproxVec (a : Occ) (terms : List (Occ × ℚ)) :
    Fin 450 → ℂ :=
  fun i => List.sum ((terms.filter (fun x => decide (x.1 = pairedFullFun i))).map
    (fun x => pairedApproxCoeff a x.1 x.2))

lemma paired_list_sum_approx_filter (a : Occ) (b0 : Occ) (l : List (Occ × ℚ))
    (hl : ∀ x ∈ l, x.1 = b0) :
    List.sum (l.map (fun x => pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1))) =
      (List.sum (l.map (fun x => pairedApproxCoeff a x.1 x.2))) •
        hermiteMvLp (toF b0) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : x.1 = b0 := hl x (by simp)
      have hxs : ∀ y ∈ xs, y.1 = b0 := fun y hy => hl y (by simp [hy])
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hxs]
      rw [hx, add_smul]

lemma pairedNormApproxTerms_eq_span (a : Occ) (terms : List (Occ × ℚ))
    (hterm : ∀ x ∈ terms, ∃ i : Fin 450, x.1 = pairedFullFun i) :
    pairedNormApproxTerms a terms = pairedWindowSpan (pairedApproxVec a terms) := by
  unfold pairedNormApproxTerms
  rw [paired_list_sum_eq_sum_rows terms hterm
    (fun x => pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1))]
  unfold pairedWindowSpan
  rw [hermiteSpanCLM_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter : ∀ x ∈ terms.filter (fun x => decide (x.1 = pairedFullFun i)),
      x.1 = pairedFullFun i := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  rw [paired_list_sum_approx_filter a (pairedFullFun i)
    (terms.filter (fun x => decide (x.1 = pairedFullFun i))) hfilter]
  rw [toF_pairedFullFun]
  rfl

lemma paired_list_sum_approxCoeff_eq (a : Occ) (l : List (Occ × ℚ)) :
    List.sum (l.map (fun x => pairedApproxCoeff a x.1 x.2)) =
      (((List.sum (l.map (fun x => x.2 * pairedSqrtMid a x.1))) : ℚ) : ℂ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [pairedApproxCoeff]
      rw [← Rat.cast_add]

lemma pairedApproxVec_eq (lam wq : ℚ) (r : Fin 210) (i : Fin 450) :
    pairedApproxVec (pairedSupportFun r)
        (pairedHamTerms lam wq (pairedSupportFun r)) i =
      ((pairedBmidQ lam wq i r : ℚ) : ℂ) := by
  unfold pairedApproxVec pairedBmidQ
  rw [paired_list_sum_approxCoeff_eq]

lemma pairedBmid_eq_toCMat (lam wq : ℚ) (i : Fin 450) (r : Fin 210) :
    ((pairedBmidQ lam wq i r : ℚ) : ℂ) =
      BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r) := by
  simp [pairedBmidQI, qi, BookProof.Phi4.MomRankTwo.toComplex]

/-! ## Column error bounds for the three cells -/

def pairedTermLookupTreeOK (a : Occ) : Bool :=
  let fa := factProd a
  (pairedHamOccs a).all
    (fun b => pairedSqrtKeyTree.mem (Nat.pair (factProd b) fa))

lemma pairedHamTermLookupOK_of_tree {lam wq : ℚ} {a : Occ}
    (h : pairedTermLookupTreeOK a = true) :
    pairedHamTermLookupOK lam wq a = true := by
  unfold pairedHamTermLookupOK pairedTermLookupTreeOK at *
  exact List.all_eq_true.mpr fun b hb =>
    pairedSqrtLookup_isSome_of_tree (List.all_eq_true.mp h b hb)

def pairedCellCheckOK (lam wq : ℚ) : Bool :=
  (List.finRange 210).all (fun i =>
    pairedTermLookupTreeOK (pairedSupportFun i) &&
      pairedTermCoeffOK lam wq (pairedSupportFun i))

lemma pairedCellCheckOK_apply {lam wq : ℚ}
    (h : pairedCellCheckOK lam wq = true) (r : Fin 210) :
    pairedTermLookupTreeOK (pairedSupportFun r) = true ∧
      pairedTermCoeffOK lam wq (pairedSupportFun r) = true := by
  have hi := List.all_eq_true.mp h r (List.mem_finRange r)
  simpa [Bool.and_eq_true] using hi


end BookProof.Phi4.PairedAction
