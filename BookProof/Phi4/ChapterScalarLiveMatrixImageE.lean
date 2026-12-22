import BookProof.Phi4.ChapterScalarLiveMatrixImageD

/-! ## W3 image-mismatch certificate for the `c2` and `c8` cells -/

namespace BookProof.Phi4.LiveMatrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

def c8BmidQI : Mat 182 70 := fun i r => qi (c8BmidQ i r) 0

def c8Vs : Mat 70 4 := fun r j => c8V (c8SupportRow r) j

lemma qi_add (a b c d : ℚ) :
    qi (a + c) (b + d) = qi a b + qi c d := rfl

lemma sparse_row_foldr_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (l : List (ι × R)) (V : ι → R) :
    l.foldr (fun p acc => p.2 * V p.1 + acc) 0 =
      ∑ r : ι, (l.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0) * V r := by
  induction l with
  | nil =>
      simp
  | cons y ys ih =>
      rw [List.foldr_cons]
      rw [ih]
      simp only [List.foldr_cons]
      have hsplit : ∀ r : ι,
          (if y.1 = r then y.2 + ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0
            else ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0) =
          ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0 +
            (if y.1 = r then y.2 else 0) := by
        intro r; by_cases h : y.1 = r <;> simp [h, add_comm]
      simp only [hsplit]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have hs : (∑ r : ι, (if y.1 = r then y.2 else 0) * V r) = y.2 * V y.1 := by
        simp [Finset.sum_ite_eq]
      rw [hs, add_comm]

lemma qi_foldr_rowSum (l : List (Fin 70 × ℚ)) (r : Fin 70) :
    (l.map (fun p => (p.1, qi p.2 0))).foldr
        (fun p acc => if p.1 = r then p.2 + acc else acc) 0 =
      qi (rowSumList l r) 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      rw [List.map_cons, List.foldr_cons, rowSumList_cons, ih]
      by_cases h : y.1 = r
      · rw [if_pos h, if_pos h]
        simpa using (qi_add y.2 0 (rowSumList ys r) 0).symm
      · rw [if_neg h, if_neg h]

def c8Mmid : Mat 182 4 := fun i j =>
  ((c8BmidRows i).map (fun p => (p.1, qi p.2 0))).foldr
    (fun p acc => p.2 * c8Vs p.1 j + acc) 0

lemma c8Mmid_eq_mul (i : Fin 182) (j : Fin 4) :
    c8Mmid i j = (c8BmidQI * c8Vs) i j := by
  rw [c8Mmid]
  rw [sparse_row_foldr_eq_sum
    ((c8BmidRows i).map (fun p => (p.1, qi p.2 0))) (fun r => c8Vs r j)]
  simp only [qi_foldr_rowSum]
  rfl

def c8NegI : QI := qi 0 (-1)

def c8Ddiff : Mat 182 4 := fun i j => c8NegI * ((c8Mmid - c8HV) i j)

lemma list_sum_approxCoeff_eq8 (a : Occ) (l : List (Occ × ℚ)) :
    List.sum (l.map (fun x => approxCoeff a x.1 x.2)) =
      (((List.sum (l.map (fun x => x.2 * sqrtMid (termRad a x.1)))) : ℚ) : ℂ) :=
  list_sum_approxCoeff_eq a l

lemma approxVec_eq_sparse_key {N : ℕ} (a : Occ) (terms : List (Occ × ℚ))
    (occ : Fin N → Occ) (i : Fin N) :
    approxVec a terms occ i =
      (((List.sum (((terms.map (fun x =>
          (occKey x.1, x.2 * sqrtMid (termRad a x.1)))).filter
        (fun y => decide (y.1 = occKey (occ i)))).map (fun y => y.2))) : ℚ) : ℂ) := by
  unfold approxVec
  induction terms with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : x.1 = occ i
      · have hk : occKey x.1 = occKey (occ i) := by rw [hx]
        have hkx : decide (x.1 = occ i) = true := decide_eq_true hx
        have hkk : decide (occKey x.1 = occKey (occ i)) = true := decide_eq_true hk
        simp only [List.filter_cons, hkx, hkk, if_true, List.map_cons, List.sum_cons]
        rw [ih]
        have hc : approxCoeff a x.1 x.2 =
            ((x.2 * sqrtMid (termRad a x.1) : ℚ) : ℂ) := rfl
        rw [hc, ← Rat.cast_add]
      · have hk : occKey x.1 ≠ occKey (occ i) := fun h => hx (occKey_inj h)
        have hkx : decide (x.1 = occ i) = false := decide_eq_false hx
        have hkk : decide (occKey x.1 = occKey (occ i)) = false := decide_eq_false hk
        simp only [List.filter_cons, hkx, hkk, Bool.false_eq_true, if_false, List.map_cons]
        rw [ih]

lemma sumByKey_map_occ_eq_idx (terms : List (Occ × ℚ)) (f : Occ → ℚ) (i : Fin 182) :
    (∀ x ∈ terms, occKey x.1 ∈ c8FullKeys) →
    sumByKey (terms.map (fun x => (occKey x.1, x.2 * f x.1)))
      (occKey (c8FullFun i)) =
    sumByKey (terms.map (fun x => ((c8KeyIndex (occKey x.1)).1, x.2 * f x.1)))
      i.1 := by
  induction terms with
  | nil => intro _; simp [sumByKey]
  | cons x xs ih =>
      intro hterms
      have hkeymem : occKey x.1 ∈ c8FullKeys := hterms x (by simp)
      have hxs : ∀ y ∈ xs, occKey y.1 ∈ c8FullKeys :=
        fun y hy => hterms y (by simp [hy])
      have hok := c8KeyIndex_ok (occKey x.1) hkeymem
      have hiff : occKey x.1 = occKey (c8FullFun i) ↔
          (c8KeyIndex (occKey x.1)).1 = i.1 := by
        constructor
        · intro h
          have hidx : c8KeyIndex (occKey x.1) = i := by
            apply c8FullFun_injective
            apply occKey_inj
            rw [hok, h]
          exact congrArg Fin.val hidx
        · intro he
          have hfin : c8KeyIndex (occKey x.1) = i := Fin.ext he
          rw [← hok, hfin]
      simp only [List.map_cons, sumByKey_cons, hiff, ih hxs]

lemma c8ApproxVec_eq (r : Fin 70) (i : Fin 182) :
    approxVec (c8SupportFun r) (hamTerms (c8SupportFun r)) c8FullFun i =
      ((c8BmidQ i r : ℚ) : ℂ) := by
  rw [approxVec_eq_sparse_key (c8SupportFun r) (hamTerms (c8SupportFun r)) c8FullFun i]
  change (((List.sum (((c8KeyList r).filter
    (fun y => decide (y.1 = occKey (c8FullFun i)))).map (fun y => y.2))) : ℚ) : ℂ) =
      ((c8BmidQ i r : ℚ) : ℂ)
  rw [← sumByKey_eq_filter (c8KeyList r) (occKey (c8FullFun i))]
  have hbridge := sumByKey_map_occ_eq_idx (hamTerms (c8SupportFun r))
    (fun a => sqrtMid (termRad (c8SupportFun r) a)) i (by
      intro x hx
      obtain ⟨j, hj⟩ := c8_terms_mem r x hx
      rw [hj, c8FullKeys_eq_map, List.mem_map]
      exact ⟨j, List.mem_finRange j, rfl⟩)
  change sumByKey (c8KeyList r) (occKey (c8FullFun i)) =
    sumByKey (c8KeyListIdx r) i.1 at hbridge
  have hq : sumByKey (c8KeyListIdx r) i.1 = c8BmidQ i r := by
    rw [c8BmidQ_sparse i r, ← c8KeyList_eq_sparse r,
      ← sumByKey_aggregateSparse (c8KeyListIdx r) i.1]
  rw [hbridge, hq]

lemma c8Bmid_eq_toCMat (r : Fin 70) (i : Fin 182) :
    ((c8BmidQ i r : ℚ) : ℂ) = toCMat c8BmidQI i r := by
  change ((c8BmidQ i r : ℚ) : ℂ) =
    BookProof.Phi4.MomRankTwo.toComplex (c8BmidQI i r)
  simp [c8BmidQI, qi, BookProof.Phi4.MomRankTwo.toComplex]

set_option maxRecDepth 10000 in
lemma c8_approx_action_col (r : Fin 70) :
    normApproxTerms (c8SupportFun r) (hamTerms (c8SupportFun r)) =
      c8FullCLM (fun i => toCMat c8BmidQI i r) := by
  rw [normApproxTerms_eq_span c8FullFun c8FullFun_injective (c8SupportFun r)
    (hamTerms (c8SupportFun r)) (c8_terms_mem r)]
  rw [c8FullOcc_eq]
  change c8FullCLM (approxVec (c8SupportFun r) (hamTerms (c8SupportFun r)) c8FullFun) =
    c8FullCLM (fun i => toCMat c8BmidQI i r)
  congr 1
  funext i
  rw [c8ApproxVec_eq, c8Bmid_eq_toCMat]

def c8TermErrQ (r : Fin 70) : ℚ :=
  List.sum ((hamTerms (c8SupportFun r)).map (termErrQ (c8SupportFun r)))

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_0 :
    hamTermLookupOK (c8SupportFun (0 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_1 :
    hamTermLookupOK (c8SupportFun (1 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_2 :
    hamTermLookupOK (c8SupportFun (2 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_3 :
    hamTermLookupOK (c8SupportFun (3 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_4 :
    hamTermLookupOK (c8SupportFun (4 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_5 :
    hamTermLookupOK (c8SupportFun (5 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_6 :
    hamTermLookupOK (c8SupportFun (6 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_7 :
    hamTermLookupOK (c8SupportFun (7 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_8 :
    hamTermLookupOK (c8SupportFun (8 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_9 :
    hamTermLookupOK (c8SupportFun (9 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_10 :
    hamTermLookupOK (c8SupportFun (10 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_11 :
    hamTermLookupOK (c8SupportFun (11 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_12 :
    hamTermLookupOK (c8SupportFun (12 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_13 :
    hamTermLookupOK (c8SupportFun (13 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_14 :
    hamTermLookupOK (c8SupportFun (14 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_15 :
    hamTermLookupOK (c8SupportFun (15 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_16 :
    hamTermLookupOK (c8SupportFun (16 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_17 :
    hamTermLookupOK (c8SupportFun (17 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_18 :
    hamTermLookupOK (c8SupportFun (18 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_19 :
    hamTermLookupOK (c8SupportFun (19 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_20 :
    hamTermLookupOK (c8SupportFun (20 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_21 :
    hamTermLookupOK (c8SupportFun (21 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_22 :
    hamTermLookupOK (c8SupportFun (22 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_23 :
    hamTermLookupOK (c8SupportFun (23 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_24 :
    hamTermLookupOK (c8SupportFun (24 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_25 :
    hamTermLookupOK (c8SupportFun (25 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_26 :
    hamTermLookupOK (c8SupportFun (26 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_27 :
    hamTermLookupOK (c8SupportFun (27 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_28 :
    hamTermLookupOK (c8SupportFun (28 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_29 :
    hamTermLookupOK (c8SupportFun (29 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_30 :
    hamTermLookupOK (c8SupportFun (30 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_31 :
    hamTermLookupOK (c8SupportFun (31 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_32 :
    hamTermLookupOK (c8SupportFun (32 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_33 :
    hamTermLookupOK (c8SupportFun (33 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_34 :
    hamTermLookupOK (c8SupportFun (34 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_35 :
    hamTermLookupOK (c8SupportFun (35 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_36 :
    hamTermLookupOK (c8SupportFun (36 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_37 :
    hamTermLookupOK (c8SupportFun (37 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_38 :
    hamTermLookupOK (c8SupportFun (38 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_39 :
    hamTermLookupOK (c8SupportFun (39 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_40 :
    hamTermLookupOK (c8SupportFun (40 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_41 :
    hamTermLookupOK (c8SupportFun (41 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_42 :
    hamTermLookupOK (c8SupportFun (42 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_43 :
    hamTermLookupOK (c8SupportFun (43 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_44 :
    hamTermLookupOK (c8SupportFun (44 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_45 :
    hamTermLookupOK (c8SupportFun (45 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_46 :
    hamTermLookupOK (c8SupportFun (46 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_47 :
    hamTermLookupOK (c8SupportFun (47 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_48 :
    hamTermLookupOK (c8SupportFun (48 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_49 :
    hamTermLookupOK (c8SupportFun (49 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_50 :
    hamTermLookupOK (c8SupportFun (50 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_51 :
    hamTermLookupOK (c8SupportFun (51 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_52 :
    hamTermLookupOK (c8SupportFun (52 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_53 :
    hamTermLookupOK (c8SupportFun (53 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_54 :
    hamTermLookupOK (c8SupportFun (54 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_55 :
    hamTermLookupOK (c8SupportFun (55 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_56 :
    hamTermLookupOK (c8SupportFun (56 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_57 :
    hamTermLookupOK (c8SupportFun (57 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_58 :
    hamTermLookupOK (c8SupportFun (58 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_59 :
    hamTermLookupOK (c8SupportFun (59 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_60 :
    hamTermLookupOK (c8SupportFun (60 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_61 :
    hamTermLookupOK (c8SupportFun (61 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_62 :
    hamTermLookupOK (c8SupportFun (62 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_63 :
    hamTermLookupOK (c8SupportFun (63 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_64 :
    hamTermLookupOK (c8SupportFun (64 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_65 :
    hamTermLookupOK (c8SupportFun (65 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_66 :
    hamTermLookupOK (c8SupportFun (66 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_67 :
    hamTermLookupOK (c8SupportFun (67 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_68 :
    hamTermLookupOK (c8SupportFun (68 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_69 :
    hamTermLookupOK (c8SupportFun (69 : Fin 70)) = true := by
  decide +kernel
lemma c8_hamTermLookupOK_all :
    (List.finRange 70).all (fun r => hamTermLookupOK (c8SupportFun r)) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8_hamTermLookupOK_row_0
  · exact c8_hamTermLookupOK_row_1
  · exact c8_hamTermLookupOK_row_2
  · exact c8_hamTermLookupOK_row_3
  · exact c8_hamTermLookupOK_row_4
  · exact c8_hamTermLookupOK_row_5
  · exact c8_hamTermLookupOK_row_6
  · exact c8_hamTermLookupOK_row_7
  · exact c8_hamTermLookupOK_row_8
  · exact c8_hamTermLookupOK_row_9
  · exact c8_hamTermLookupOK_row_10
  · exact c8_hamTermLookupOK_row_11
  · exact c8_hamTermLookupOK_row_12
  · exact c8_hamTermLookupOK_row_13
  · exact c8_hamTermLookupOK_row_14
  · exact c8_hamTermLookupOK_row_15
  · exact c8_hamTermLookupOK_row_16
  · exact c8_hamTermLookupOK_row_17
  · exact c8_hamTermLookupOK_row_18
  · exact c8_hamTermLookupOK_row_19
  · exact c8_hamTermLookupOK_row_20
  · exact c8_hamTermLookupOK_row_21
  · exact c8_hamTermLookupOK_row_22
  · exact c8_hamTermLookupOK_row_23
  · exact c8_hamTermLookupOK_row_24
  · exact c8_hamTermLookupOK_row_25
  · exact c8_hamTermLookupOK_row_26
  · exact c8_hamTermLookupOK_row_27
  · exact c8_hamTermLookupOK_row_28
  · exact c8_hamTermLookupOK_row_29
  · exact c8_hamTermLookupOK_row_30
  · exact c8_hamTermLookupOK_row_31
  · exact c8_hamTermLookupOK_row_32
  · exact c8_hamTermLookupOK_row_33
  · exact c8_hamTermLookupOK_row_34
  · exact c8_hamTermLookupOK_row_35
  · exact c8_hamTermLookupOK_row_36
  · exact c8_hamTermLookupOK_row_37
  · exact c8_hamTermLookupOK_row_38
  · exact c8_hamTermLookupOK_row_39
  · exact c8_hamTermLookupOK_row_40
  · exact c8_hamTermLookupOK_row_41
  · exact c8_hamTermLookupOK_row_42
  · exact c8_hamTermLookupOK_row_43
  · exact c8_hamTermLookupOK_row_44
  · exact c8_hamTermLookupOK_row_45
  · exact c8_hamTermLookupOK_row_46
  · exact c8_hamTermLookupOK_row_47
  · exact c8_hamTermLookupOK_row_48
  · exact c8_hamTermLookupOK_row_49
  · exact c8_hamTermLookupOK_row_50
  · exact c8_hamTermLookupOK_row_51
  · exact c8_hamTermLookupOK_row_52
  · exact c8_hamTermLookupOK_row_53
  · exact c8_hamTermLookupOK_row_54
  · exact c8_hamTermLookupOK_row_55
  · exact c8_hamTermLookupOK_row_56
  · exact c8_hamTermLookupOK_row_57
  · exact c8_hamTermLookupOK_row_58
  · exact c8_hamTermLookupOK_row_59
  · exact c8_hamTermLookupOK_row_60
  · exact c8_hamTermLookupOK_row_61
  · exact c8_hamTermLookupOK_row_62
  · exact c8_hamTermLookupOK_row_63
  · exact c8_hamTermLookupOK_row_64
  · exact c8_hamTermLookupOK_row_65
  · exact c8_hamTermLookupOK_row_66
  · exact c8_hamTermLookupOK_row_67
  · exact c8_hamTermLookupOK_row_68
  · exact c8_hamTermLookupOK_row_69

lemma c8_hamTermLookupOK (r : Fin 70) : hamTermLookupOK (c8SupportFun r) = true :=
  (List.all_eq_true.mp c8_hamTermLookupOK_all) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_0 :
    decide (c8TermErrQ (0 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_1 :
    decide (c8TermErrQ (1 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_2 :
    decide (c8TermErrQ (2 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_3 :
    decide (c8TermErrQ (3 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_4 :
    decide (c8TermErrQ (4 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_5 :
    decide (c8TermErrQ (5 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_6 :
    decide (c8TermErrQ (6 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_7 :
    decide (c8TermErrQ (7 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_8 :
    decide (c8TermErrQ (8 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_9 :
    decide (c8TermErrQ (9 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_10 :
    decide (c8TermErrQ (10 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_11 :
    decide (c8TermErrQ (11 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_12 :
    decide (c8TermErrQ (12 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_13 :
    decide (c8TermErrQ (13 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_14 :
    decide (c8TermErrQ (14 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_15 :
    decide (c8TermErrQ (15 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_16 :
    decide (c8TermErrQ (16 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_17 :
    decide (c8TermErrQ (17 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_18 :
    decide (c8TermErrQ (18 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_19 :
    decide (c8TermErrQ (19 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_20 :
    decide (c8TermErrQ (20 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_21 :
    decide (c8TermErrQ (21 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_22 :
    decide (c8TermErrQ (22 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_23 :
    decide (c8TermErrQ (23 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_24 :
    decide (c8TermErrQ (24 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_25 :
    decide (c8TermErrQ (25 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_26 :
    decide (c8TermErrQ (26 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_27 :
    decide (c8TermErrQ (27 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_28 :
    decide (c8TermErrQ (28 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_29 :
    decide (c8TermErrQ (29 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_30 :
    decide (c8TermErrQ (30 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_31 :
    decide (c8TermErrQ (31 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_32 :
    decide (c8TermErrQ (32 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_33 :
    decide (c8TermErrQ (33 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_34 :
    decide (c8TermErrQ (34 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_35 :
    decide (c8TermErrQ (35 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_36 :
    decide (c8TermErrQ (36 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_37 :
    decide (c8TermErrQ (37 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_38 :
    decide (c8TermErrQ (38 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_39 :
    decide (c8TermErrQ (39 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_40 :
    decide (c8TermErrQ (40 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_41 :
    decide (c8TermErrQ (41 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_42 :
    decide (c8TermErrQ (42 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_43 :
    decide (c8TermErrQ (43 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_44 :
    decide (c8TermErrQ (44 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_45 :
    decide (c8TermErrQ (45 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_46 :
    decide (c8TermErrQ (46 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_47 :
    decide (c8TermErrQ (47 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_48 :
    decide (c8TermErrQ (48 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_49 :
    decide (c8TermErrQ (49 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_50 :
    decide (c8TermErrQ (50 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_51 :
    decide (c8TermErrQ (51 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_52 :
    decide (c8TermErrQ (52 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_53 :
    decide (c8TermErrQ (53 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_54 :
    decide (c8TermErrQ (54 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_55 :
    decide (c8TermErrQ (55 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_56 :
    decide (c8TermErrQ (56 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_57 :
    decide (c8TermErrQ (57 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_58 :
    decide (c8TermErrQ (58 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_59 :
    decide (c8TermErrQ (59 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_60 :
    decide (c8TermErrQ (60 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_61 :
    decide (c8TermErrQ (61 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_62 :
    decide (c8TermErrQ (62 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_63 :
    decide (c8TermErrQ (63 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_64 :
    decide (c8TermErrQ (64 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_65 :
    decide (c8TermErrQ (65 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_66 :
    decide (c8TermErrQ (66 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_67 :
    decide (c8TermErrQ (67 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_68 :
    decide (c8TermErrQ (68 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_69 :
    decide (c8TermErrQ (69 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel
lemma c8TermErrQ_all :
    (List.finRange 70).all (fun r => decide (c8TermErrQ r ≤ 1 / 1000000)) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8TermErrQ_row_0
  · exact c8TermErrQ_row_1
  · exact c8TermErrQ_row_2
  · exact c8TermErrQ_row_3
  · exact c8TermErrQ_row_4
  · exact c8TermErrQ_row_5
  · exact c8TermErrQ_row_6
  · exact c8TermErrQ_row_7
  · exact c8TermErrQ_row_8
  · exact c8TermErrQ_row_9
  · exact c8TermErrQ_row_10
  · exact c8TermErrQ_row_11
  · exact c8TermErrQ_row_12
  · exact c8TermErrQ_row_13
  · exact c8TermErrQ_row_14
  · exact c8TermErrQ_row_15
  · exact c8TermErrQ_row_16
  · exact c8TermErrQ_row_17
  · exact c8TermErrQ_row_18
  · exact c8TermErrQ_row_19
  · exact c8TermErrQ_row_20
  · exact c8TermErrQ_row_21
  · exact c8TermErrQ_row_22
  · exact c8TermErrQ_row_23
  · exact c8TermErrQ_row_24
  · exact c8TermErrQ_row_25
  · exact c8TermErrQ_row_26
  · exact c8TermErrQ_row_27
  · exact c8TermErrQ_row_28
  · exact c8TermErrQ_row_29
  · exact c8TermErrQ_row_30
  · exact c8TermErrQ_row_31
  · exact c8TermErrQ_row_32
  · exact c8TermErrQ_row_33
  · exact c8TermErrQ_row_34
  · exact c8TermErrQ_row_35
  · exact c8TermErrQ_row_36
  · exact c8TermErrQ_row_37
  · exact c8TermErrQ_row_38
  · exact c8TermErrQ_row_39
  · exact c8TermErrQ_row_40
  · exact c8TermErrQ_row_41
  · exact c8TermErrQ_row_42
  · exact c8TermErrQ_row_43
  · exact c8TermErrQ_row_44
  · exact c8TermErrQ_row_45
  · exact c8TermErrQ_row_46
  · exact c8TermErrQ_row_47
  · exact c8TermErrQ_row_48
  · exact c8TermErrQ_row_49
  · exact c8TermErrQ_row_50
  · exact c8TermErrQ_row_51
  · exact c8TermErrQ_row_52
  · exact c8TermErrQ_row_53
  · exact c8TermErrQ_row_54
  · exact c8TermErrQ_row_55
  · exact c8TermErrQ_row_56
  · exact c8TermErrQ_row_57
  · exact c8TermErrQ_row_58
  · exact c8TermErrQ_row_59
  · exact c8TermErrQ_row_60
  · exact c8TermErrQ_row_61
  · exact c8TermErrQ_row_62
  · exact c8TermErrQ_row_63
  · exact c8TermErrQ_row_64
  · exact c8TermErrQ_row_65
  · exact c8TermErrQ_row_66
  · exact c8TermErrQ_row_67
  · exact c8TermErrQ_row_68
  · exact c8TermErrQ_row_69

lemma c8TermErrQ_le (r : Fin 70) : c8TermErrQ r ≤ 1 / 1000000 :=
  of_decide_eq_true ((List.all_eq_true.mp c8TermErrQ_all) r (List.mem_finRange r))

end BookProof.Phi4.LiveMatrix
