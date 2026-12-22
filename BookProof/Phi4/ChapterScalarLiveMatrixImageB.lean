import BookProof.Phi4.ChapterScalarLiveMatrixImageA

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

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_0 :
    (hamTerms (c8SupportFun (0 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_1 :
    (hamTerms (c8SupportFun (1 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_2 :
    (hamTerms (c8SupportFun (2 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_3 :
    (hamTerms (c8SupportFun (3 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_4 :
    (hamTerms (c8SupportFun (4 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_5 :
    (hamTerms (c8SupportFun (5 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_6 :
    (hamTerms (c8SupportFun (6 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_7 :
    (hamTerms (c8SupportFun (7 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_8 :
    (hamTerms (c8SupportFun (8 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_9 :
    (hamTerms (c8SupportFun (9 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_10 :
    (hamTerms (c8SupportFun (10 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_11 :
    (hamTerms (c8SupportFun (11 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_12 :
    (hamTerms (c8SupportFun (12 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_13 :
    (hamTerms (c8SupportFun (13 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_14 :
    (hamTerms (c8SupportFun (14 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_15 :
    (hamTerms (c8SupportFun (15 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_16 :
    (hamTerms (c8SupportFun (16 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_17 :
    (hamTerms (c8SupportFun (17 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_18 :
    (hamTerms (c8SupportFun (18 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_19 :
    (hamTerms (c8SupportFun (19 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_20 :
    (hamTerms (c8SupportFun (20 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_21 :
    (hamTerms (c8SupportFun (21 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_22 :
    (hamTerms (c8SupportFun (22 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_23 :
    (hamTerms (c8SupportFun (23 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_24 :
    (hamTerms (c8SupportFun (24 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_25 :
    (hamTerms (c8SupportFun (25 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_26 :
    (hamTerms (c8SupportFun (26 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_27 :
    (hamTerms (c8SupportFun (27 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_28 :
    (hamTerms (c8SupportFun (28 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_29 :
    (hamTerms (c8SupportFun (29 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_30 :
    (hamTerms (c8SupportFun (30 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_31 :
    (hamTerms (c8SupportFun (31 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_32 :
    (hamTerms (c8SupportFun (32 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_33 :
    (hamTerms (c8SupportFun (33 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_34 :
    (hamTerms (c8SupportFun (34 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_35 :
    (hamTerms (c8SupportFun (35 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_36 :
    (hamTerms (c8SupportFun (36 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_37 :
    (hamTerms (c8SupportFun (37 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_38 :
    (hamTerms (c8SupportFun (38 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_39 :
    (hamTerms (c8SupportFun (39 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_40 :
    (hamTerms (c8SupportFun (40 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_41 :
    (hamTerms (c8SupportFun (41 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_42 :
    (hamTerms (c8SupportFun (42 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_43 :
    (hamTerms (c8SupportFun (43 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_44 :
    (hamTerms (c8SupportFun (44 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_45 :
    (hamTerms (c8SupportFun (45 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_46 :
    (hamTerms (c8SupportFun (46 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_47 :
    (hamTerms (c8SupportFun (47 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_48 :
    (hamTerms (c8SupportFun (48 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_49 :
    (hamTerms (c8SupportFun (49 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_50 :
    (hamTerms (c8SupportFun (50 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_51 :
    (hamTerms (c8SupportFun (51 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_52 :
    (hamTerms (c8SupportFun (52 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_53 :
    (hamTerms (c8SupportFun (53 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_54 :
    (hamTerms (c8SupportFun (54 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_55 :
    (hamTerms (c8SupportFun (55 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_56 :
    (hamTerms (c8SupportFun (56 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_57 :
    (hamTerms (c8SupportFun (57 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_58 :
    (hamTerms (c8SupportFun (58 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_59 :
    (hamTerms (c8SupportFun (59 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_60 :
    (hamTerms (c8SupportFun (60 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_61 :
    (hamTerms (c8SupportFun (61 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_62 :
    (hamTerms (c8SupportFun (62 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_63 :
    (hamTerms (c8SupportFun (63 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_64 :
    (hamTerms (c8SupportFun (64 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_65 :
    (hamTerms (c8SupportFun (65 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_66 :
    (hamTerms (c8SupportFun (66 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_67 :
    (hamTerms (c8SupportFun (67 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_68 :
    (hamTerms (c8SupportFun (68 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_69 :
    (hamTerms (c8SupportFun (69 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel
lemma c8Terms_mem_key_all :
    (List.finRange 70).all (fun r =>
      (hamTerms (c8SupportFun r)).all
        (fun x => decide (occKey x.1 ∈ c8FullKeys))) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8Terms_mem_key_row_0
  · exact c8Terms_mem_key_row_1
  · exact c8Terms_mem_key_row_2
  · exact c8Terms_mem_key_row_3
  · exact c8Terms_mem_key_row_4
  · exact c8Terms_mem_key_row_5
  · exact c8Terms_mem_key_row_6
  · exact c8Terms_mem_key_row_7
  · exact c8Terms_mem_key_row_8
  · exact c8Terms_mem_key_row_9
  · exact c8Terms_mem_key_row_10
  · exact c8Terms_mem_key_row_11
  · exact c8Terms_mem_key_row_12
  · exact c8Terms_mem_key_row_13
  · exact c8Terms_mem_key_row_14
  · exact c8Terms_mem_key_row_15
  · exact c8Terms_mem_key_row_16
  · exact c8Terms_mem_key_row_17
  · exact c8Terms_mem_key_row_18
  · exact c8Terms_mem_key_row_19
  · exact c8Terms_mem_key_row_20
  · exact c8Terms_mem_key_row_21
  · exact c8Terms_mem_key_row_22
  · exact c8Terms_mem_key_row_23
  · exact c8Terms_mem_key_row_24
  · exact c8Terms_mem_key_row_25
  · exact c8Terms_mem_key_row_26
  · exact c8Terms_mem_key_row_27
  · exact c8Terms_mem_key_row_28
  · exact c8Terms_mem_key_row_29
  · exact c8Terms_mem_key_row_30
  · exact c8Terms_mem_key_row_31
  · exact c8Terms_mem_key_row_32
  · exact c8Terms_mem_key_row_33
  · exact c8Terms_mem_key_row_34
  · exact c8Terms_mem_key_row_35
  · exact c8Terms_mem_key_row_36
  · exact c8Terms_mem_key_row_37
  · exact c8Terms_mem_key_row_38
  · exact c8Terms_mem_key_row_39
  · exact c8Terms_mem_key_row_40
  · exact c8Terms_mem_key_row_41
  · exact c8Terms_mem_key_row_42
  · exact c8Terms_mem_key_row_43
  · exact c8Terms_mem_key_row_44
  · exact c8Terms_mem_key_row_45
  · exact c8Terms_mem_key_row_46
  · exact c8Terms_mem_key_row_47
  · exact c8Terms_mem_key_row_48
  · exact c8Terms_mem_key_row_49
  · exact c8Terms_mem_key_row_50
  · exact c8Terms_mem_key_row_51
  · exact c8Terms_mem_key_row_52
  · exact c8Terms_mem_key_row_53
  · exact c8Terms_mem_key_row_54
  · exact c8Terms_mem_key_row_55
  · exact c8Terms_mem_key_row_56
  · exact c8Terms_mem_key_row_57
  · exact c8Terms_mem_key_row_58
  · exact c8Terms_mem_key_row_59
  · exact c8Terms_mem_key_row_60
  · exact c8Terms_mem_key_row_61
  · exact c8Terms_mem_key_row_62
  · exact c8Terms_mem_key_row_63
  · exact c8Terms_mem_key_row_64
  · exact c8Terms_mem_key_row_65
  · exact c8Terms_mem_key_row_66
  · exact c8Terms_mem_key_row_67
  · exact c8Terms_mem_key_row_68
  · exact c8Terms_mem_key_row_69

lemma c8Terms_mem_key (r : Fin 70) :
    (hamTerms (c8SupportFun r)).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true :=
  (List.all_eq_true.mp c8Terms_mem_key_all) r (List.mem_finRange r)

lemma c8_terms_mem (r : Fin 70) :
    ∀ x ∈ hamTerms (c8SupportFun r), ∃ i : Fin 182, x.1 = c8FullFun i := by
  intro x hx
  have hkey : occKey x.1 ∈ c8FullKeys :=
    of_decide_eq_true ((List.all_eq_true.mp (c8Terms_mem_key r)) x hx)
  rw [c8FullKeys_eq_map, List.mem_map] at hkey
  obtain ⟨i, _, hi⟩ := hkey
  exact ⟨i, occKey_inj hi.symm⟩

def c8KeyList (r : Fin 70) : List (ℕ × ℚ) :=
  (hamTerms (c8SupportFun r)).map
    (fun x => (occKey x.1, x.2 * sqrtMid (termRad (c8SupportFun r) x.1)))

def c8KeyIndex (k : ℕ) : Fin 182 :=
  (if k = 67602 then (25 : Fin 182)
      else if k < 67602 then
        (if k = 1602 then (18 : Fin 182)
            else if k < 1602 then
              (if k = 330 then (97 : Fin 182)
                  else if k < 330 then
                    (if k = 116 then (123 : Fin 182)
                        else if k < 116 then
                          (if k = 40 then (58 : Fin 182)
                              else if k < 40 then
                                (if k = 20 then (57 : Fin 182)
                                    else if k < 20 then
                                      (if k = 6 then (1 : Fin 182)
                                          else if k < 6 then
                                            (if k = 0 then (0 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 38 then (2 : Fin 182)
                                          else if k < 38 then
                                            (if k = 36 then (127 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 72 then (112 : Fin 182)
                                    else if k < 72 then
                                      (if k = 48 then (93 : Fin 182)
                                          else if k < 48 then
                                            (if k = 42 then (92 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 110 then (122 : Fin 182)
                                          else if k < 110 then
                                            (if k = 78 then (113 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 264 then (120 : Fin 182)
                              else if k < 264 then
                                (if k = 258 then (52 : Fin 182)
                                    else if k < 258 then
                                      (if k = 256 then (177 : Fin 182)
                                          else if k < 256 then
                                            (if k = 156 then (126 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 262 then (109 : Fin 182)
                                          else if k < 262 then
                                            (if k = 260 then (88 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 326 then (13 : Fin 182)
                                    else if k < 326 then
                                      (if k = 324 then (138 : Fin 182)
                                          else if k < 324 then
                                            (if k = 266 then (125 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 328 then (65 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 1298 then (37 : Fin 182)
                        else if k < 1298 then
                          (if k = 408 then (116 : Fin 182)
                              else if k < 408 then
                                (if k = 402 then (17 : Fin 182)
                                    else if k < 402 then
                                      (if k = 400 then (142 : Fin 182)
                                          else if k < 400 then
                                            (if k = 332 then (115 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 406 then (99 : Fin 182)
                                          else if k < 406 then
                                            (if k = 404 then (68 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 580 then (72 : Fin 182)
                                    else if k < 580 then
                                      (if k = 578 then (24 : Fin 182)
                                          else if k < 578 then
                                            (if k = 576 then (149 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1296 then (162 : Fin 182)
                                          else if k < 1296 then
                                            (if k = 582 then (101 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 1446 then (3 : Fin 182)
                              else if k < 1446 then
                                (if k = 1304 then (117 : Fin 182)
                                    else if k < 1304 then
                                      (if k = 1302 then (103 : Fin 182)
                                          else if k < 1302 then
                                            (if k = 1300 then (78 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1444 then (128 : Fin 182)
                                          else if k < 1444 then
                                            (if k = 1306 then (124 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 1452 then (114 : Fin 182)
                                    else if k < 1452 then
                                      (if k = 1450 then (94 : Fin 182)
                                          else if k < 1450 then
                                            (if k = 1448 then (59 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1600 then (143 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
            else
              (if k = 4626 then (19 : Fin 182)
                  else if k < 4626 then
                    (if k = 2308 then (75 : Fin 182)
                        else if k < 2308 then
                          (if k = 1770 then (102 : Fin 182)
                              else if k < 1770 then
                                (if k = 1764 then (152 : Fin 182)
                                    else if k < 1764 then
                                      (if k = 1606 then (100 : Fin 182)
                                          else if k < 1606 then
                                            (if k = 1604 then (69 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1768 then (74 : Fin 182)
                                          else if k < 1768 then
                                            (if k = 1766 then (27 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 2120 then (76 : Fin 182)
                                    else if k < 2120 then
                                      (if k = 2118 then (31 : Fin 182)
                                          else if k < 2118 then
                                            (if k = 2116 then (156 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 2306 then (28 : Fin 182)
                                          else if k < 2306 then
                                            (if k = 2304 then (153 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 4356 then (129 : Fin 182)
                              else if k < 4356 then
                                (if k = 4100 then (79 : Fin 182)
                                    else if k < 4100 then
                                      (if k = 4098 then (38 : Fin 182)
                                          else if k < 4098 then
                                            (if k = 4096 then (163 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 4104 then (118 : Fin 182)
                                          else if k < 4104 then
                                            (if k = 4102 then (104 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 4362 then (95 : Fin 182)
                                    else if k < 4362 then
                                      (if k = 4360 then (60 : Fin 182)
                                          else if k < 4360 then
                                            (if k = 4358 then (4 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 4624 then (144 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 12102 then (36 : Fin 182)
                        else if k < 12102 then
                          (if k = 5188 then (77 : Fin 182)
                              else if k < 5188 then
                                (if k = 4902 then (29 : Fin 182)
                                    else if k < 4902 then
                                      (if k = 4900 then (154 : Fin 182)
                                          else if k < 4900 then
                                            (if k = 4628 then (70 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 5186 then (33 : Fin 182)
                                          else if k < 5186 then
                                            (if k = 5184 then (158 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 6084 then (159 : Fin 182)
                                    else if k < 6084 then
                                      (if k = 5778 then (35 : Fin 182)
                                          else if k < 5778 then
                                            (if k = 5776 then (160 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 12100 then (161 : Fin 182)
                                          else if k < 12100 then
                                            (if k = 6086 then (34 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 66564 then (139 : Fin 182)
                              else if k < 66564 then
                                (if k = 65540 then (89 : Fin 182)
                                    else if k < 65540 then
                                      (if k = 65538 then (53 : Fin 182)
                                          else if k < 65538 then
                                            (if k = 65536 then (178 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 65544 then (121 : Fin 182)
                                          else if k < 65544 then
                                            (if k = 65542 then (110 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 66570 then (98 : Fin 182)
                                    else if k < 66570 then
                                      (if k = 66568 then (66 : Fin 182)
                                          else if k < 66568 then
                                            (if k = 66566 then (14 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 67600 then (150 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
          )
      else
        (if k = 1684806 then (15 : Fin 182)
            else if k < 1684806 then
              (if k = 163218 then (21 : Fin 182)
                  else if k < 163218 then
                    (if k = 107586 then (20 : Fin 182)
                        else if k < 107586 then
                          (if k = 104980 then (80 : Fin 182)
                              else if k < 104980 then
                                (if k = 68646 then (32 : Fin 182)
                                    else if k < 68646 then
                                      (if k = 68644 then (157 : Fin 182)
                                          else if k < 68644 then
                                            (if k = 67604 then (73 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 104978 then (39 : Fin 182)
                                          else if k < 104978 then
                                            (if k = 104976 then (164 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 106278 then (5 : Fin 182)
                                    else if k < 106278 then
                                      (if k = 106276 then (130 : Fin 182)
                                          else if k < 106276 then
                                            (if k = 104982 then (105 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 107584 then (145 : Fin 182)
                                          else if k < 107584 then
                                            (if k = 106280 then (61 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 161604 then (132 : Fin 182)
                              else if k < 161604 then
                                (if k = 160004 then (82 : Fin 182)
                                    else if k < 160004 then
                                      (if k = 160002 then (42 : Fin 182)
                                          else if k < 160002 then
                                            (if k = 160000 then (167 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 160008 then (119 : Fin 182)
                                          else if k < 160008 then
                                            (if k = 160006 then (106 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 161610 then (96 : Fin 182)
                                    else if k < 161610 then
                                      (if k = 161608 then (62 : Fin 182)
                                          else if k < 161608 then
                                            (if k = 161606 then (7 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 163216 then (146 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 238146 then (22 : Fin 182)
                        else if k < 238146 then
                          (if k = 234260 then (83 : Fin 182)
                              else if k < 234260 then
                                (if k = 164838 then (30 : Fin 182)
                                    else if k < 164838 then
                                      (if k = 164836 then (155 : Fin 182)
                                          else if k < 164836 then
                                            (if k = 163220 then (71 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 234258 then (43 : Fin 182)
                                          else if k < 234258 then
                                            (if k = 234256 then (168 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 236198 then (8 : Fin 182)
                                    else if k < 236198 then
                                      (if k = 236196 then (133 : Fin 182)
                                          else if k < 236196 then
                                            (if k = 234262 then (107 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 238144 then (147 : Fin 182)
                                          else if k < 238144 then
                                            (if k = 236200 then (63 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 1679616 then (179 : Fin 182)
                              else if k < 1679616 then
                                (if k = 331780 then (84 : Fin 182)
                                    else if k < 331780 then
                                      (if k = 331778 then (44 : Fin 182)
                                          else if k < 331778 then
                                            (if k = 331776 then (169 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 334086 then (9 : Fin 182)
                                          else if k < 334086 then
                                            (if k = 334084 then (134 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 1679622 then (111 : Fin 182)
                                    else if k < 1679622 then
                                      (if k = 1679620 then (90 : Fin 182)
                                          else if k < 1679620 then
                                            (if k = 1679618 then (54 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1684804 then (140 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
            else
              (if k = 3755844 then (136 : Fin 182)
                  else if k < 3755844 then
                    (if k = 3111698 then (46 : Fin 182)
                        else if k < 3111698 then
                          (if k = 2085140 then (81 : Fin 182)
                              else if k < 2085140 then
                                (if k = 1690002 then (26 : Fin 182)
                                    else if k < 1690002 then
                                      (if k = 1690000 then (151 : Fin 182)
                                          else if k < 1690000 then
                                            (if k = 1684808 then (67 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 2085138 then (40 : Fin 182)
                                          else if k < 2085138 then
                                            (if k = 2085136 then (165 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 2560000 then (170 : Fin 182)
                                    else if k < 2560000 then
                                      (if k = 2090918 then (6 : Fin 182)
                                          else if k < 2090918 then
                                            (if k = 2090916 then (131 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 3111696 then (171 : Fin 182)
                                          else if k < 3111696 then
                                            (if k = 2560002 then (45 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 3125824 then (148 : Fin 182)
                              else if k < 3125824 then
                                (if k = 3118756 then (135 : Fin 182)
                                    else if k < 3118756 then
                                      (if k = 3111702 then (108 : Fin 182)
                                          else if k < 3111702 then
                                            (if k = 3111700 then (85 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 3118760 then (64 : Fin 182)
                                          else if k < 3118760 then
                                            (if k = 3118758 then (10 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 3748098 then (47 : Fin 182)
                                    else if k < 3748098 then
                                      (if k = 3748096 then (172 : Fin 182)
                                          else if k < 3748096 then
                                            (if k = 3125826 then (23 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 3748100 then (86 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 26873856 then (174 : Fin 182)
                        else if k < 26873856 then
                          (if k = 16777220 then (91 : Fin 182)
                              else if k < 16777220 then
                                (if k = 4477458 then (48 : Fin 182)
                                    else if k < 4477458 then
                                      (if k = 4477456 then (173 : Fin 182)
                                          else if k < 4477456 then
                                            (if k = 3755846 then (11 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 16777218 then (55 : Fin 182)
                                          else if k < 16777218 then
                                            (if k = 16777216 then (180 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 18974736 then (166 : Fin 182)
                                    else if k < 18974736 then
                                      (if k = 16793606 then (16 : Fin 182)
                                          else if k < 16793606 then
                                            (if k = 16793604 then (141 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 18974738 then (41 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                        else
                          (if k = 29986578 then (50 : Fin 182)
                              else if k < 29986578 then
                                (if k = 26894596 then (137 : Fin 182)
                                    else if k < 26894596 then
                                      (if k = 26873860 then (87 : Fin 182)
                                          else if k < 26873860 then
                                            (if k = 26873858 then (49 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 29986576 then (175 : Fin 182)
                                          else if k < 29986576 then
                                            (if k = 26894598 then (12 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 146410000 then (176 : Fin 182)
                                    else if k < 146410000 then
                                      (if k = 100000002 then (56 : Fin 182)
                                          else if k < 100000002 then
                                            (if k = 100000000 then (181 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 146410002 then (51 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
          )
    )


def c8KeyListIdx (r : Fin 70) : List (ℕ × ℚ) :=
  (hamTerms (c8SupportFun r)).map
    (fun x => ((c8KeyIndex (occKey x.1)).1,
      x.2 * sqrtMid (termRad (c8SupportFun r) x.1)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def addToSparse (l : List (ℕ × ℚ)) (y : ℕ × ℚ) : List (ℕ × ℚ) :=
  match l with
  | [] => [y]
  | z :: zs =>
      if z.1 = y.1 then (z.1, z.2 + y.2) :: zs
      else z :: addToSparse zs y

def aggregateSparse : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => []
  | y :: ys => addToSparse (aggregateSparse ys) y

def sumByKey (l : List (ℕ × ℚ)) (k : ℕ) : ℚ :=
  l.foldr (fun y acc => if y.1 = k then y.2 + acc else acc) 0

@[simp] lemma sumByKey_nil (k : ℕ) : sumByKey [] k = 0 := rfl

@[simp] lemma sumByKey_cons (y : ℕ × ℚ) (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey (y :: l) k =
      if y.1 = k then y.2 + sumByKey l k else sumByKey l k := rfl

lemma sumByKey_eq_filter (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey l k =
      List.sum ((l.filter (fun y => decide (y.1 = k))).map (fun y => y.2)) := by
  induction l with
  | nil => simp [sumByKey]
  | cons y ys ih =>
      by_cases h : y.1 = k
      · have hd : decide (y.1 = k) = true := decide_eq_true h
        simp only [sumByKey_cons, if_pos h, List.filter_cons, hd,
          if_true, List.map_cons, List.sum_cons]
        rw [ih, add_comm]
      · have hd : decide (y.1 = k) = false := decide_eq_false h
        simp only [sumByKey_cons, if_neg h, List.filter_cons, hd,
          Bool.false_eq_true, if_false]
        exact ih

lemma sumByKey_addToSparse (l : List (ℕ × ℚ)) (y : ℕ × ℚ) (k : ℕ) :
    sumByKey (addToSparse l y) k =
      sumByKey l k + (if y.1 = k then y.2 else 0) := by
  induction l with
  | nil =>
      by_cases hy : y.1 = k <;> simp [addToSparse, sumByKey, hy]
  | cons z zs ih =>
      by_cases h : z.1 = y.1
      · simp only [addToSparse, if_pos h]
        simp [sumByKey_cons]
        split_ifs <;> simp_all [add_assoc, add_comm, add_left_comm]
      · simp only [addToSparse, if_neg h]
        rw [sumByKey_cons]
        simp only [sumByKey_cons]
        rw [ih]
        split_ifs <;> simp_all [add_assoc, add_comm, add_left_comm]

lemma sumByKey_aggregateSparse (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey (aggregateSparse l) k = sumByKey l k := by
  induction l with
  | nil => simp [aggregateSparse]
  | cons y ys ih =>
      simp only [aggregateSparse, sumByKey_addToSparse, ih, sumByKey_cons]
      by_cases h : y.1 = k
      · simp [h, add_comm]
      · simp [h]


set_option maxHeartbeats 1000000 in
def c8SparseKeys : Fin 70 → List (ℕ × ℚ) :=
  ![
    [(0, ((17 : ℚ) / 8)), (177, ((12148001999 : ℚ) / 17179869184)),
      (1, ((230812037981 : ℚ) / 68719476736)), (52, (1 : ℚ)),
      (162, ((12148001999 : ℚ) / 17179869184)), (37, (1 : ℚ)),
      (127, ((12148001999 : ℚ) / 17179869184)), (2, (1 : ℚ)),
      (57, ((42081913349 : ℚ) / 34359738368))],
    [(0, ((115406018981 : ℚ) / 34359738368)), (177, (1 : ℚ)), (1, ((125 : ℚ) / 8)),
      (52, ((60740009995 : ℚ) / 17179869184)), (57, ((1041474220325 : ℚ) / 68719476736)),
      (88, ((42081913349 : ℚ) / 17179869184)), (162, (1 : ℚ)),
      (37, ((60740009995 : ℚ) / 17179869184)), (78, ((42081913349 : ℚ) / 17179869184)),
      (127, (1 : ℚ)), (2, ((60740009995 : ℚ) / 17179869184)),
      (58, ((42081913349 : ℚ) / 17179869184)), (92, ((162982549575 : ℚ) / 34359738368))],
    [(127, ((212590034965 : ℚ) / 34359738368)), (138, (1 : ℚ)), (2, ((205 : ℚ) / 8)),
      (13, ((60740009995 : ℚ) / 17179869184)), (58, ((1517576721045 : ℚ) / 68719476736)),
      (65, ((42081913349 : ℚ) / 17179869184)), (128, (1 : ℚ)),
      (3, ((60740009995 : ℚ) / 17179869184)), (59, ((42081913349 : ℚ) / 17179869184)),
      (0, (1 : ℚ)), (142, ((21040956675 : ℚ) / 8589934592)),
      (1, ((30370004995 : ℚ) / 8589934592)), (17, ((148782031475 : ℚ) / 17179869184)),
      (57, ((21040956675 : ℚ) / 8589934592)), (68, (6 : ℚ)),
      (93, ((162982549575 : ℚ) / 34359738368))],
    [(128, ((309774050949 : ℚ) / 34359738368)), (129, (1 : ℚ)), (3, ((285 : ℚ) / 8)),
      (4, ((60740009995 : ℚ) / 17179869184)), (59, ((1993679221765 : ℚ) / 68719476736)),
      (60, ((42081913349 : ℚ) / 17179869184)), (127, (1 : ℚ)),
      (132, ((21040956675 : ℚ) / 8589934592)), (2, ((30370004995 : ℚ) / 8589934592)),
      (7, ((148782031475 : ℚ) / 17179869184)), (58, ((21040956675 : ℚ) / 8589934592)),
      (62, (6 : ℚ)), (162, (1 : ℚ)), (143, ((21040956675 : ℚ) / 8589934592)),
      (37, ((30370004995 : ℚ) / 8589934592)), (18, ((148782031475 : ℚ) / 17179869184)),
      (78, ((21040956675 : ℚ) / 8589934592)), (69, (6 : ℚ)),
      (94, ((162982549575 : ℚ) / 34359738368))],
    [(128, (1 : ℚ)), (129, ((406958066933 : ℚ) / 34359738368)),
      (130, ((21040956675 : ℚ) / 8589934592)), (3, ((30370004995 : ℚ) / 8589934592)),
      (4, ((365 : ℚ) / 8)), (5, ((148782031475 : ℚ) / 17179869184)),
      (59, ((21040956675 : ℚ) / 8589934592)), (60, ((2469781722485 : ℚ) / 68719476736)),
      (61, (6 : ℚ)), (138, (1 : ℚ)), (133, ((21040956675 : ℚ) / 8589934592)),
      (13, ((30370004995 : ℚ) / 8589934592)), (8, ((148782031475 : ℚ) / 17179869184)),
      (65, ((21040956675 : ℚ) / 8589934592)), (63, (6 : ℚ)), (163, (1 : ℚ)),
      (144, ((21040956675 : ℚ) / 8589934592)), (38, ((30370004995 : ℚ) / 8589934592)),
      (19, ((148782031475 : ℚ) / 17179869184)), (79, ((21040956675 : ℚ) / 8589934592)),
      (70, (6 : ℚ)), (95, ((162982549575 : ℚ) / 34359738368))],
    [(132, ((406958066933 : ℚ) / 34359738368)), (133, (1 : ℚ)), (7, ((365 : ℚ) / 8)),
      (8, ((60740009995 : ℚ) / 17179869184)), (62, ((2469781722485 : ℚ) / 68719476736)),
      (63, ((42081913349 : ℚ) / 17179869184)), (128, ((5260239171 : ℚ) / 2147483648)),
      (135, ((33268673619 : ℚ) / 8589934592)), (3, ((37195507875 : ℚ) / 4294967296)),
      (10, ((235245047175 : ℚ) / 17179869184)), (59, (6 : ℚ)),
      (64, ((162982549575 : ℚ) / 17179869184)), (167, (1 : ℚ)),
      (146, ((21040956675 : ℚ) / 8589934592)), (42, ((30370004995 : ℚ) / 8589934592)),
      (21, ((148782031475 : ℚ) / 17179869184)), (82, ((21040956675 : ℚ) / 8589934592)),
      (71, (6 : ℚ)), (96, ((162982549575 : ℚ) / 34359738368))],
    [(127, (1 : ℚ)), (138, ((309774050949 : ℚ) / 34359738368)),
      (139, ((21040956675 : ℚ) / 8589934592)), (2, ((30370004995 : ℚ) / 8589934592)),
      (13, ((285 : ℚ) / 8)), (14, ((148782031475 : ℚ) / 17179869184)),
      (58, ((21040956675 : ℚ) / 8589934592)), (65, ((1993679221765 : ℚ) / 68719476736)),
      (66, (6 : ℚ)), (129, (1 : ℚ)), (4, ((60740009995 : ℚ) / 17179869184)),
      (60, ((42081913349 : ℚ) / 17179869184)), (177, (1 : ℚ)),
      (149, ((21040956675 : ℚ) / 8589934592)), (52, ((30370004995 : ℚ) / 8589934592)),
      (24, ((148782031475 : ℚ) / 17179869184)), (88, ((21040956675 : ℚ) / 8589934592)),
      (72, (6 : ℚ)), (97, ((162982549575 : ℚ) / 34359738368))],
    [(138, ((5260239171 : ℚ) / 2147483648)), (139, ((406958066933 : ℚ) / 34359738368)),
      (140, ((33268673619 : ℚ) / 8589934592)), (13, ((37195507875 : ℚ) / 4294967296)),
      (14, ((365 : ℚ) / 8)), (15, ((235245047175 : ℚ) / 17179869184)), (65, (6 : ℚ)),
      (66, ((2469781722485 : ℚ) / 68719476736)), (67, ((162982549575 : ℚ) / 17179869184)),
      (130, (1 : ℚ)), (5, ((60740009995 : ℚ) / 17179869184)),
      (61, ((42081913349 : ℚ) / 17179869184)), (178, (1 : ℚ)),
      (150, ((21040956675 : ℚ) / 8589934592)), (53, ((30370004995 : ℚ) / 8589934592)),
      (25, ((148782031475 : ℚ) / 17179869184)), (89, ((21040956675 : ℚ) / 8589934592)),
      (73, (6 : ℚ)), (98, ((162982549575 : ℚ) / 34359738368))],
    [(142, ((309774050949 : ℚ) / 34359738368)), (149, (1 : ℚ)), (17, ((285 : ℚ) / 8)),
      (24, ((60740009995 : ℚ) / 17179869184)), (68, ((1993679221765 : ℚ) / 68719476736)),
      (72, ((42081913349 : ℚ) / 17179869184)), (143, (1 : ℚ)),
      (18, ((60740009995 : ℚ) / 17179869184)), (69, ((42081913349 : ℚ) / 17179869184)),
      (127, ((5260239171 : ℚ) / 2147483648)), (152, ((33268673619 : ℚ) / 8589934592)),
      (2, ((37195507875 : ℚ) / 4294967296)), (27, ((235245047175 : ℚ) / 17179869184)),
      (58, (6 : ℚ)), (74, ((162982549575 : ℚ) / 17179869184)),
      (99, ((162982549575 : ℚ) / 34359738368))],
    [(143, ((406958066933 : ℚ) / 34359738368)), (144, (1 : ℚ)), (18, ((365 : ℚ) / 8)),
      (19, ((60740009995 : ℚ) / 17179869184)), (69, ((2469781722485 : ℚ) / 68719476736)),
      (70, ((42081913349 : ℚ) / 17179869184)), (142, (1 : ℚ)),
      (146, ((21040956675 : ℚ) / 8589934592)), (17, ((30370004995 : ℚ) / 8589934592)),
      (21, ((148782031475 : ℚ) / 17179869184)), (68, ((21040956675 : ℚ) / 8589934592)),
      (71, (6 : ℚ)), (128, ((5260239171 : ℚ) / 2147483648)),
      (153, ((33268673619 : ℚ) / 8589934592)), (3, ((37195507875 : ℚ) / 4294967296)),
      (28, ((235245047175 : ℚ) / 17179869184)), (59, (6 : ℚ)),
      (75, ((162982549575 : ℚ) / 17179869184)), (100, ((162982549575 : ℚ) / 34359738368))],
    [(142, (1 : ℚ)), (149, ((406958066933 : ℚ) / 34359738368)),
      (150, ((21040956675 : ℚ) / 8589934592)), (17, ((30370004995 : ℚ) / 8589934592)),
      (24, ((365 : ℚ) / 8)), (25, ((148782031475 : ℚ) / 17179869184)),
      (68, ((21040956675 : ℚ) / 8589934592)), (72, ((2469781722485 : ℚ) / 68719476736)),
      (73, (6 : ℚ)), (144, (1 : ℚ)), (19, ((60740009995 : ℚ) / 17179869184)),
      (70, ((42081913349 : ℚ) / 17179869184)), (138, ((5260239171 : ℚ) / 2147483648)),
      (156, ((33268673619 : ℚ) / 8589934592)), (13, ((37195507875 : ℚ) / 4294967296)),
      (31, ((235245047175 : ℚ) / 17179869184)), (65, (6 : ℚ)),
      (76, ((162982549575 : ℚ) / 17179869184)), (101, ((162982549575 : ℚ) / 34359738368))],
    [(152, ((406958066933 : ℚ) / 34359738368)), (156, (1 : ℚ)), (27, ((365 : ℚ) / 8)),
      (31, ((60740009995 : ℚ) / 17179869184)), (74, ((2469781722485 : ℚ) / 68719476736)),
      (76, ((42081913349 : ℚ) / 17179869184)), (153, (1 : ℚ)),
      (28, ((60740009995 : ℚ) / 17179869184)), (75, ((42081913349 : ℚ) / 17179869184)),
      (142, ((16634336805 : ℚ) / 4294967296)), (158, ((45453661417 : ℚ) / 8589934592)),
      (17, ((117622523625 : ℚ) / 8589934592)), (33, ((321405922185 : ℚ) / 17179869184)),
      (68, ((81491274795 : ℚ) / 8589934592)), (77, ((222676554829 : ℚ) / 17179869184)),
      (102, ((162982549575 : ℚ) / 34359738368))],
    [(162, ((212590034965 : ℚ) / 34359738368)), (163, (1 : ℚ)), (37, ((205 : ℚ) / 8)),
      (38, ((60740009995 : ℚ) / 17179869184)), (78, ((1517576721045 : ℚ) / 68719476736)),
      (79, ((42081913349 : ℚ) / 17179869184)), (0, (1 : ℚ)),
      (167, ((21040956675 : ℚ) / 8589934592)), (1, ((30370004995 : ℚ) / 8589934592)),
      (42, ((148782031475 : ℚ) / 17179869184)), (57, ((21040956675 : ℚ) / 8589934592)),
      (82, (6 : ℚ)), (128, (1 : ℚ)), (3, ((60740009995 : ℚ) / 17179869184)),
      (59, ((42081913349 : ℚ) / 17179869184)), (103, ((162982549575 : ℚ) / 34359738368))],
    [(162, (1 : ℚ)), (163, ((309774050949 : ℚ) / 34359738368)),
      (164, ((21040956675 : ℚ) / 8589934592)), (37, ((30370004995 : ℚ) / 8589934592)),
      (38, ((285 : ℚ) / 8)), (39, ((148782031475 : ℚ) / 17179869184)),
      (78, ((21040956675 : ℚ) / 8589934592)), (79, ((1993679221765 : ℚ) / 68719476736)),
      (80, (6 : ℚ)), (177, (1 : ℚ)), (168, ((21040956675 : ℚ) / 8589934592)),
      (52, ((30370004995 : ℚ) / 8589934592)), (43, ((148782031475 : ℚ) / 17179869184)),
      (88, ((21040956675 : ℚ) / 8589934592)), (83, (6 : ℚ)), (129, (1 : ℚ)),
      (4, ((60740009995 : ℚ) / 17179869184)), (60, ((42081913349 : ℚ) / 17179869184)),
      (104, ((162982549575 : ℚ) / 34359738368))],
    [(163, ((5260239171 : ℚ) / 2147483648)), (164, ((406958066933 : ℚ) / 34359738368)),
      (165, ((33268673619 : ℚ) / 8589934592)), (38, ((37195507875 : ℚ) / 4294967296)),
      (39, ((365 : ℚ) / 8)), (40, ((235245047175 : ℚ) / 17179869184)), (79, (6 : ℚ)),
      (80, ((2469781722485 : ℚ) / 68719476736)), (81, ((162982549575 : ℚ) / 17179869184)),
      (178, (1 : ℚ)), (169, ((21040956675 : ℚ) / 8589934592)),
      (53, ((30370004995 : ℚ) / 8589934592)), (44, ((148782031475 : ℚ) / 17179869184)),
      (89, ((21040956675 : ℚ) / 8589934592)), (84, (6 : ℚ)), (130, (1 : ℚ)),
      (5, ((60740009995 : ℚ) / 17179869184)), (61, ((42081913349 : ℚ) / 17179869184)),
      (105, ((162982549575 : ℚ) / 34359738368))],
    [(167, ((309774050949 : ℚ) / 34359738368)), (168, (1 : ℚ)), (42, ((285 : ℚ) / 8)),
      (43, ((60740009995 : ℚ) / 17179869184)), (82, ((1993679221765 : ℚ) / 68719476736)),
      (83, ((42081913349 : ℚ) / 17179869184)), (162, ((5260239171 : ℚ) / 2147483648)),
      (171, ((33268673619 : ℚ) / 8589934592)), (37, ((37195507875 : ℚ) / 4294967296)),
      (46, ((235245047175 : ℚ) / 17179869184)), (78, (6 : ℚ)),
      (85, ((162982549575 : ℚ) / 17179869184)), (132, (1 : ℚ)),
      (7, ((60740009995 : ℚ) / 17179869184)), (62, ((42081913349 : ℚ) / 17179869184)),
      (106, ((162982549575 : ℚ) / 34359738368))],
    [(167, (1 : ℚ)), (168, ((406958066933 : ℚ) / 34359738368)),
      (169, ((21040956675 : ℚ) / 8589934592)), (42, ((30370004995 : ℚ) / 8589934592)),
      (43, ((365 : ℚ) / 8)), (44, ((148782031475 : ℚ) / 17179869184)),
      (82, ((21040956675 : ℚ) / 8589934592)), (83, ((2469781722485 : ℚ) / 68719476736)),
      (84, (6 : ℚ)), (163, ((5260239171 : ℚ) / 2147483648)),
      (172, ((33268673619 : ℚ) / 8589934592)), (38, ((37195507875 : ℚ) / 4294967296)),
      (47, ((235245047175 : ℚ) / 17179869184)), (79, (6 : ℚ)),
      (86, ((162982549575 : ℚ) / 17179869184)), (133, (1 : ℚ)),
      (8, ((60740009995 : ℚ) / 17179869184)), (63, ((42081913349 : ℚ) / 17179869184)),
      (107, ((162982549575 : ℚ) / 34359738368))],
    [(171, ((406958066933 : ℚ) / 34359738368)), (172, (1 : ℚ)), (46, ((365 : ℚ) / 8)),
      (47, ((60740009995 : ℚ) / 17179869184)), (85, ((2469781722485 : ℚ) / 68719476736)),
      (86, ((42081913349 : ℚ) / 17179869184)), (167, ((16634336805 : ℚ) / 4294967296)),
      (174, ((45453661417 : ℚ) / 8589934592)), (42, ((117622523625 : ℚ) / 8589934592)),
      (49, ((321405922185 : ℚ) / 17179869184)), (82, ((81491274795 : ℚ) / 8589934592)),
      (87, ((222676554829 : ℚ) / 17179869184)), (135, (1 : ℚ)),
      (10, ((60740009995 : ℚ) / 17179869184)), (64, ((42081913349 : ℚ) / 17179869184)),
      (108, ((162982549575 : ℚ) / 34359738368))],
    [(0, (1 : ℚ)), (177, ((212590034965 : ℚ) / 34359738368)),
      (178, ((21040956675 : ℚ) / 8589934592)), (1, ((30370004995 : ℚ) / 8589934592)),
      (52, ((205 : ℚ) / 8)), (53, ((148782031475 : ℚ) / 17179869184)),
      (57, ((21040956675 : ℚ) / 8589934592)), (88, ((1517576721045 : ℚ) / 68719476736)),
      (89, (6 : ℚ)), (163, (1 : ℚ)), (38, ((60740009995 : ℚ) / 17179869184)),
      (79, ((42081913349 : ℚ) / 17179869184)), (138, (1 : ℚ)),
      (13, ((60740009995 : ℚ) / 17179869184)), (65, ((42081913349 : ℚ) / 17179869184)),
      (109, ((162982549575 : ℚ) / 34359738368))],
    [(177, ((5260239171 : ℚ) / 2147483648)), (178, ((309774050949 : ℚ) / 34359738368)),
      (179, ((33268673619 : ℚ) / 8589934592)), (52, ((37195507875 : ℚ) / 4294967296)),
      (53, ((285 : ℚ) / 8)), (54, ((235245047175 : ℚ) / 17179869184)), (88, (6 : ℚ)),
      (89, ((1993679221765 : ℚ) / 68719476736)), (90, ((162982549575 : ℚ) / 17179869184)),
      (164, (1 : ℚ)), (39, ((60740009995 : ℚ) / 17179869184)),
      (80, ((42081913349 : ℚ) / 17179869184)), (139, (1 : ℚ)),
      (14, ((60740009995 : ℚ) / 17179869184)), (66, ((42081913349 : ℚ) / 17179869184)),
      (110, ((162982549575 : ℚ) / 34359738368))],
    [(178, ((16634336805 : ℚ) / 4294967296)), (179, ((406958066933 : ℚ) / 34359738368)),
      (180, ((45453661417 : ℚ) / 8589934592)), (53, ((117622523625 : ℚ) / 8589934592)),
      (54, ((365 : ℚ) / 8)), (55, ((321405922185 : ℚ) / 17179869184)),
      (89, ((81491274795 : ℚ) / 8589934592)), (90, ((2469781722485 : ℚ) / 68719476736)),
      (91, ((222676554829 : ℚ) / 17179869184)), (165, (1 : ℚ)),
      (40, ((60740009995 : ℚ) / 17179869184)), (81, ((42081913349 : ℚ) / 17179869184)),
      (140, (1 : ℚ)), (15, ((60740009995 : ℚ) / 17179869184)),
      (67, ((42081913349 : ℚ) / 17179869184)), (111, ((162982549575 : ℚ) / 34359738368))],
    [(1, ((260368555125 : ℚ) / 17179869184)), (52, ((10520478339 : ℚ) / 4294967296)),
      (57, ((329 : ℚ) / 8)), (88, ((109332017991 : ℚ) / 17179869184)),
      (92, ((2399499481185 : ℚ) / 68719476736)), (109, ((66537347239 : ℚ) / 17179869184)),
      (37, ((10520478339 : ℚ) / 4294967296)), (78, ((109332017991 : ℚ) / 17179869184)),
      (103, ((66537347239 : ℚ) / 17179869184)), (2, ((10520478339 : ℚ) / 4294967296)),
      (58, ((109332017991 : ℚ) / 17179869184)), (93, ((66537347239 : ℚ) / 17179869184)),
      (0, ((5260239171 : ℚ) / 4294967296)), (112, ((352082547389 : ℚ) / 34359738368))],
    [(2, ((379394180325 : ℚ) / 17179869184)), (13, ((10520478339 : ℚ) / 4294967296)),
      (58, ((473 : ℚ) / 8)), (65, ((109332017991 : ℚ) / 17179869184)),
      (93, ((3152283632145 : ℚ) / 68719476736)), (97, ((66537347239 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (59, ((109332017991 : ℚ) / 17179869184)),
      (94, ((66537347239 : ℚ) / 17179869184)), (1, ((5260239171 : ℚ) / 2147483648)),
      (17, (6 : ℚ)), (57, ((54666008991 : ℚ) / 8589934592)),
      (68, ((267807656655 : ℚ) / 17179869184)), (92, ((33268673619 : ℚ) / 8589934592)),
      (99, ((162982549575 : ℚ) / 17179869184)), (127, ((5260239171 : ℚ) / 4294967296)),
      (113, ((352082547389 : ℚ) / 34359738368))],
    [(3, ((498419805525 : ℚ) / 17179869184)), (4, ((10520478339 : ℚ) / 4294967296)),
      (59, ((617 : ℚ) / 8)), (60, ((109332017991 : ℚ) / 17179869184)),
      (94, ((3905067783105 : ℚ) / 68719476736)), (95, ((66537347239 : ℚ) / 17179869184)),
      (2, ((5260239171 : ℚ) / 2147483648)), (7, (6 : ℚ)),
      (58, ((54666008991 : ℚ) / 8589934592)), (62, ((267807656655 : ℚ) / 17179869184)),
      (93, ((33268673619 : ℚ) / 8589934592)), (96, ((162982549575 : ℚ) / 17179869184)),
      (37, ((5260239171 : ℚ) / 2147483648)), (18, (6 : ℚ)),
      (78, ((54666008991 : ℚ) / 8589934592)), (69, ((267807656655 : ℚ) / 17179869184)),
      (103, ((33268673619 : ℚ) / 8589934592)), (100, ((162982549575 : ℚ) / 17179869184)),
      (128, ((5260239171 : ℚ) / 4294967296)), (114, ((352082547389 : ℚ) / 34359738368))],
    [(2, ((5260239171 : ℚ) / 2147483648)), (13, ((498419805525 : ℚ) / 17179869184)),
      (14, (6 : ℚ)), (58, ((54666008991 : ℚ) / 8589934592)), (65, ((617 : ℚ) / 8)),
      (66, ((267807656655 : ℚ) / 17179869184)), (93, ((33268673619 : ℚ) / 8589934592)),
      (97, ((3905067783105 : ℚ) / 68719476736)), (98, ((162982549575 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (60, ((109332017991 : ℚ) / 17179869184)),
      (95, ((66537347239 : ℚ) / 17179869184)), (52, ((5260239171 : ℚ) / 2147483648)),
      (24, (6 : ℚ)), (88, ((54666008991 : ℚ) / 8589934592)),
      (72, ((267807656655 : ℚ) / 17179869184)), (109, ((33268673619 : ℚ) / 8589934592)),
      (101, ((162982549575 : ℚ) / 17179869184)), (138, ((5260239171 : ℚ) / 4294967296)),
      (115, ((352082547389 : ℚ) / 34359738368))],
    [(17, ((498419805525 : ℚ) / 17179869184)), (24, ((10520478339 : ℚ) / 4294967296)),
      (68, ((617 : ℚ) / 8)), (72, ((109332017991 : ℚ) / 17179869184)),
      (99, ((3905067783105 : ℚ) / 68719476736)), (101, ((66537347239 : ℚ) / 17179869184)),
      (18, ((10520478339 : ℚ) / 4294967296)), (69, ((109332017991 : ℚ) / 17179869184)),
      (100, ((66537347239 : ℚ) / 17179869184)), (2, ((6442450947 : ℚ) / 1073741824)),
      (27, ((40745637393 : ℚ) / 4294967296)), (58, ((66951914175 : ℚ) / 4294967296)),
      (74, ((423441084915 : ℚ) / 17179869184)), (93, ((40745637393 : ℚ) / 4294967296)),
      (102, (15 : ℚ)), (142, ((5260239171 : ℚ) / 4294967296)),
      (116, ((352082547389 : ℚ) / 34359738368))],
    [(37, ((379394180325 : ℚ) / 17179869184)), (38, ((10520478339 : ℚ) / 4294967296)),
      (78, ((473 : ℚ) / 8)), (79, ((109332017991 : ℚ) / 17179869184)),
      (103, ((3152283632145 : ℚ) / 68719476736)), (104, ((66537347239 : ℚ) / 17179869184)),
      (1, ((5260239171 : ℚ) / 2147483648)), (42, (6 : ℚ)),
      (57, ((54666008991 : ℚ) / 8589934592)), (82, ((267807656655 : ℚ) / 17179869184)),
      (92, ((33268673619 : ℚ) / 8589934592)), (106, ((162982549575 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (59, ((109332017991 : ℚ) / 17179869184)),
      (94, ((66537347239 : ℚ) / 17179869184)), (162, ((5260239171 : ℚ) / 4294967296)),
      (117, ((352082547389 : ℚ) / 34359738368))],
    [(37, ((5260239171 : ℚ) / 2147483648)), (38, ((498419805525 : ℚ) / 17179869184)),
      (39, (6 : ℚ)), (78, ((54666008991 : ℚ) / 8589934592)), (79, ((617 : ℚ) / 8)),
      (80, ((267807656655 : ℚ) / 17179869184)), (103, ((33268673619 : ℚ) / 8589934592)),
      (104, ((3905067783105 : ℚ) / 68719476736)), (105, ((162982549575 : ℚ) / 17179869184)),
      (52, ((5260239171 : ℚ) / 2147483648)), (43, (6 : ℚ)),
      (88, ((54666008991 : ℚ) / 8589934592)), (83, ((267807656655 : ℚ) / 17179869184)),
      (109, ((33268673619 : ℚ) / 8589934592)), (107, ((162982549575 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (60, ((109332017991 : ℚ) / 17179869184)),
      (95, ((66537347239 : ℚ) / 17179869184)), (163, ((5260239171 : ℚ) / 4294967296)),
      (118, ((352082547389 : ℚ) / 34359738368))],
    [(42, ((498419805525 : ℚ) / 17179869184)), (43, ((10520478339 : ℚ) / 4294967296)),
      (82, ((617 : ℚ) / 8)), (83, ((109332017991 : ℚ) / 17179869184)),
      (106, ((3905067783105 : ℚ) / 68719476736)), (107, ((66537347239 : ℚ) / 17179869184)),
      (37, ((6442450947 : ℚ) / 1073741824)), (46, ((40745637393 : ℚ) / 4294967296)),
      (78, ((66951914175 : ℚ) / 4294967296)), (85, ((423441084915 : ℚ) / 17179869184)),
      (103, ((40745637393 : ℚ) / 4294967296)), (108, (15 : ℚ)),
      (7, ((10520478339 : ℚ) / 4294967296)), (62, ((109332017991 : ℚ) / 17179869184)),
      (96, ((66537347239 : ℚ) / 17179869184)), (167, ((5260239171 : ℚ) / 4294967296)),
      (119, ((352082547389 : ℚ) / 34359738368))],
    [(1, ((5260239171 : ℚ) / 2147483648)), (52, ((379394180325 : ℚ) / 17179869184)),
      (53, (6 : ℚ)), (57, ((54666008991 : ℚ) / 8589934592)), (88, ((473 : ℚ) / 8)),
      (89, ((267807656655 : ℚ) / 17179869184)), (92, ((33268673619 : ℚ) / 8589934592)),
      (109, ((3152283632145 : ℚ) / 68719476736)), (110, ((162982549575 : ℚ) / 17179869184)),
      (38, ((10520478339 : ℚ) / 4294967296)), (79, ((109332017991 : ℚ) / 17179869184)),
      (104, ((66537347239 : ℚ) / 17179869184)), (13, ((10520478339 : ℚ) / 4294967296)),
      (65, ((109332017991 : ℚ) / 17179869184)), (97, ((66537347239 : ℚ) / 17179869184)),
      (177, ((5260239171 : ℚ) / 4294967296)), (120, ((352082547389 : ℚ) / 34359738368))],
    [(52, ((6442450947 : ℚ) / 1073741824)), (53, ((498419805525 : ℚ) / 17179869184)),
      (54, ((40745637393 : ℚ) / 4294967296)), (88, ((66951914175 : ℚ) / 4294967296)),
      (89, ((617 : ℚ) / 8)), (90, ((423441084915 : ℚ) / 17179869184)),
      (109, ((40745637393 : ℚ) / 4294967296)), (110, ((3905067783105 : ℚ) / 68719476736)),
      (111, (15 : ℚ)), (39, ((10520478339 : ℚ) / 4294967296)),
      (80, ((109332017991 : ℚ) / 17179869184)), (105, ((66537347239 : ℚ) / 17179869184)),
      (14, ((10520478339 : ℚ) / 4294967296)), (66, ((109332017991 : ℚ) / 17179869184)),
      (98, ((66537347239 : ℚ) / 17179869184)), (178, ((5260239171 : ℚ) / 4294967296)),
      (121, ((352082547389 : ℚ) / 34359738368))],
    [(57, ((1199749740975 : ℚ) / 34359738368)), (88, ((33268673625 : ℚ) / 8589934592)),
      (92, ((629 : ℚ) / 8)), (109, ((157924025987 : ℚ) / 17179869184)),
      (112, ((4306839357279 : ℚ) / 68719476736)), (120, ((90907322835 : ℚ) / 17179869184)),
      (78, ((33268673625 : ℚ) / 8589934592)), (103, ((157924025987 : ℚ) / 17179869184)),
      (117, ((90907322835 : ℚ) / 17179869184)), (58, ((33268673625 : ℚ) / 8589934592)),
      (93, ((157924025987 : ℚ) / 17179869184)), (113, ((90907322835 : ℚ) / 17179869184)),
      (1, ((20372818725 : ℚ) / 4294967296)), (122, ((609824860535 : ℚ) / 34359738368))],
    [(58, ((1576141816575 : ℚ) / 34359738368)), (65, ((33268673625 : ℚ) / 8589934592)),
      (93, ((837 : ℚ) / 8)), (97, ((157924025987 : ℚ) / 17179869184)),
      (113, ((5335338308271 : ℚ) / 68719476736)), (115, ((90907322835 : ℚ) / 17179869184)),
      (59, ((33268673625 : ℚ) / 8589934592)), (94, ((157924025987 : ℚ) / 17179869184)),
      (114, ((90907322835 : ℚ) / 17179869184)), (57, ((16634336805 : ℚ) / 4294967296)),
      (68, ((81491274795 : ℚ) / 8589934592)), (92, ((78962012987 : ℚ) / 8589934592)),
      (99, ((386833281835 : ℚ) / 17179869184)), (112, ((45453661417 : ℚ) / 8589934592)),
      (116, ((222676554829 : ℚ) / 17179869184)), (2, ((20372818725 : ℚ) / 4294967296)),
      (123, ((609824860535 : ℚ) / 34359738368))],
    [(78, ((1576141816575 : ℚ) / 34359738368)), (79, ((33268673625 : ℚ) / 8589934592)),
      (103, ((837 : ℚ) / 8)), (104, ((157924025987 : ℚ) / 17179869184)),
      (117, ((5335338308271 : ℚ) / 68719476736)), (118, ((90907322835 : ℚ) / 17179869184)),
      (57, ((16634336805 : ℚ) / 4294967296)), (82, ((81491274795 : ℚ) / 8589934592)),
      (92, ((78962012987 : ℚ) / 8589934592)), (106, ((386833281835 : ℚ) / 17179869184)),
      (112, ((45453661417 : ℚ) / 8589934592)), (119, ((222676554829 : ℚ) / 17179869184)),
      (59, ((33268673625 : ℚ) / 8589934592)), (94, ((157924025987 : ℚ) / 17179869184)),
      (114, ((90907322835 : ℚ) / 17179869184)), (37, ((20372818725 : ℚ) / 4294967296)),
      (124, ((609824860535 : ℚ) / 34359738368))],
    [(57, ((16634336805 : ℚ) / 4294967296)), (88, ((1576141816575 : ℚ) / 34359738368)),
      (89, ((81491274795 : ℚ) / 8589934592)), (92, ((78962012987 : ℚ) / 8589934592)),
      (109, ((837 : ℚ) / 8)), (110, ((386833281835 : ℚ) / 17179869184)),
      (112, ((45453661417 : ℚ) / 8589934592)), (120, ((5335338308271 : ℚ) / 68719476736)),
      (121, ((222676554829 : ℚ) / 17179869184)), (79, ((33268673625 : ℚ) / 8589934592)),
      (104, ((157924025987 : ℚ) / 17179869184)), (118, ((90907322835 : ℚ) / 17179869184)),
      (65, ((33268673625 : ℚ) / 8589934592)), (97, ((157924025987 : ℚ) / 17179869184)),
      (115, ((90907322835 : ℚ) / 17179869184)), (52, ((20372818725 : ℚ) / 4294967296)),
      (125, ((609824860535 : ℚ) / 34359738368))],
    [(92, ((538354919417 : ℚ) / 8589934592)), (109, ((11363415357 : ℚ) / 2147483648)),
      (112, ((1025 : ℚ) / 8)), (120, ((206516033983 : ℚ) / 17179869184)),
      (122, ((6763775807321 : ℚ) / 68719476736)), (125, ((115246066019 : ℚ) / 17179869184)),
      (103, ((11363415357 : ℚ) / 2147483648)), (117, ((206516033983 : ℚ) / 17179869184)),
      (124, ((115246066019 : ℚ) / 17179869184)), (93, ((11363415357 : ℚ) / 2147483648)),
      (113, ((206516033983 : ℚ) / 17179869184)), (123, ((115246066019 : ℚ) / 17179869184)),
      (57, ((22005159225 : ℚ) / 2147483648)), (126, ((936263466329 : ℚ) / 34359738368))],
    [(127, ((33 : ℚ) / 8)), (138, ((12148001999 : ℚ) / 17179869184)),
      (2, ((425180069965 : ℚ) / 68719476736)), (13, (1 : ℚ)),
      (128, ((12148001999 : ℚ) / 17179869184)), (3, (1 : ℚ)),
      (0, ((6074000999 : ℚ) / 8589934592)), (142, ((29756406295 : ℚ) / 17179869184)),
      (1, (1 : ℚ)), (17, ((42081913349 : ℚ) / 17179869184)),
      (58, ((42081913349 : ℚ) / 34359738368))],
    [(128, ((49 : ℚ) / 8)), (129, ((12148001999 : ℚ) / 17179869184)),
      (3, ((619548101949 : ℚ) / 68719476736)), (4, (1 : ℚ)),
      (127, ((6074000999 : ℚ) / 8589934592)), (132, ((29756406295 : ℚ) / 17179869184)),
      (2, (1 : ℚ)), (7, ((42081913349 : ℚ) / 17179869184)),
      (162, ((6074000999 : ℚ) / 8589934592)), (143, ((29756406295 : ℚ) / 17179869184)),
      (37, (1 : ℚ)), (18, ((42081913349 : ℚ) / 17179869184)),
      (59, ((42081913349 : ℚ) / 34359738368))],
    [(128, ((6074000999 : ℚ) / 8589934592)), (129, ((65 : ℚ) / 8)),
      (130, ((29756406295 : ℚ) / 17179869184)), (3, (1 : ℚ)),
      (4, ((813916133933 : ℚ) / 68719476736)), (5, ((42081913349 : ℚ) / 17179869184)),
      (138, ((6074000999 : ℚ) / 8589934592)), (133, ((29756406295 : ℚ) / 17179869184)),
      (13, (1 : ℚ)), (8, ((42081913349 : ℚ) / 17179869184)),
      (163, ((6074000999 : ℚ) / 8589934592)), (144, ((29756406295 : ℚ) / 17179869184)),
      (38, (1 : ℚ)), (19, ((42081913349 : ℚ) / 17179869184)),
      (60, ((42081913349 : ℚ) / 34359738368))],
    [(129, ((7439101575 : ℚ) / 4294967296)), (130, ((81 : ℚ) / 8)),
      (131, ((47049009435 : ℚ) / 17179869184)), (4, ((10520478339 : ℚ) / 4294967296)),
      (5, ((1008284165917 : ℚ) / 68719476736)), (6, ((66537347239 : ℚ) / 17179869184)),
      (139, ((6074000999 : ℚ) / 8589934592)), (134, ((29756406295 : ℚ) / 17179869184)),
      (14, (1 : ℚ)), (9, ((42081913349 : ℚ) / 17179869184)),
      (164, ((6074000999 : ℚ) / 8589934592)), (145, ((29756406295 : ℚ) / 17179869184)),
      (39, (1 : ℚ)), (20, ((42081913349 : ℚ) / 17179869184)),
      (61, ((42081913349 : ℚ) / 34359738368))],
    [(132, ((65 : ℚ) / 8)), (133, ((12148001999 : ℚ) / 17179869184)),
      (7, ((813916133933 : ℚ) / 68719476736)), (8, (1 : ℚ)),
      (128, ((7439101575 : ℚ) / 4294967296)), (135, ((47049009435 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (10, ((66537347239 : ℚ) / 17179869184)),
      (167, ((6074000999 : ℚ) / 8589934592)), (146, ((29756406295 : ℚ) / 17179869184)),
      (42, (1 : ℚ)), (21, ((42081913349 : ℚ) / 17179869184)),
      (62, ((42081913349 : ℚ) / 34359738368))],
    [(132, ((6074000999 : ℚ) / 8589934592)), (133, ((81 : ℚ) / 8)),
      (134, ((29756406295 : ℚ) / 17179869184)), (7, (1 : ℚ)),
      (8, ((1008284165917 : ℚ) / 68719476736)), (9, ((42081913349 : ℚ) / 17179869184)),
      (129, ((7439101575 : ℚ) / 4294967296)), (136, ((47049009435 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (11, ((66537347239 : ℚ) / 17179869184)),
      (168, ((6074000999 : ℚ) / 8589934592)), (147, ((29756406295 : ℚ) / 17179869184)),
      (43, (1 : ℚ)), (22, ((42081913349 : ℚ) / 17179869184)),
      (63, ((42081913349 : ℚ) / 34359738368))],
    [(135, ((81 : ℚ) / 8)), (136, ((12148001999 : ℚ) / 17179869184)),
      (10, ((1008284165917 : ℚ) / 68719476736)), (11, (1 : ℚ)),
      (132, ((23524504725 : ℚ) / 8589934592)), (137, ((64281184437 : ℚ) / 17179869184)),
      (7, ((33268673625 : ℚ) / 8589934592)), (12, ((90907322835 : ℚ) / 17179869184)),
      (171, ((6074000999 : ℚ) / 8589934592)), (148, ((29756406295 : ℚ) / 17179869184)),
      (46, (1 : ℚ)), (23, ((42081913349 : ℚ) / 17179869184)),
      (64, ((42081913349 : ℚ) / 34359738368))],
    [(127, ((6074000999 : ℚ) / 8589934592)), (138, ((49 : ℚ) / 8)),
      (139, ((29756406295 : ℚ) / 17179869184)), (2, (1 : ℚ)),
      (13, ((619548101949 : ℚ) / 68719476736)), (14, ((42081913349 : ℚ) / 17179869184)),
      (129, ((12148001999 : ℚ) / 17179869184)), (4, (1 : ℚ)),
      (177, ((6074000999 : ℚ) / 8589934592)), (149, ((29756406295 : ℚ) / 17179869184)),
      (52, (1 : ℚ)), (24, ((42081913349 : ℚ) / 17179869184)),
      (65, ((42081913349 : ℚ) / 34359738368))],
    [(138, ((7439101575 : ℚ) / 4294967296)), (139, ((65 : ℚ) / 8)),
      (140, ((47049009435 : ℚ) / 17179869184)), (13, ((10520478339 : ℚ) / 4294967296)),
      (14, ((813916133933 : ℚ) / 68719476736)), (15, ((66537347239 : ℚ) / 17179869184)),
      (130, ((12148001999 : ℚ) / 17179869184)), (5, (1 : ℚ)),
      (178, ((6074000999 : ℚ) / 8589934592)), (150, ((29756406295 : ℚ) / 17179869184)),
      (53, (1 : ℚ)), (25, ((42081913349 : ℚ) / 17179869184)),
      (66, ((42081913349 : ℚ) / 34359738368))],
    [(139, ((23524504725 : ℚ) / 8589934592)), (140, ((81 : ℚ) / 8)),
      (141, ((64281184437 : ℚ) / 17179869184)), (14, ((33268673625 : ℚ) / 8589934592)),
      (15, ((1008284165917 : ℚ) / 68719476736)), (16, ((90907322835 : ℚ) / 17179869184)),
      (131, ((12148001999 : ℚ) / 17179869184)), (6, (1 : ℚ)),
      (179, ((6074000999 : ℚ) / 8589934592)), (151, ((29756406295 : ℚ) / 17179869184)),
      (54, (1 : ℚ)), (26, ((42081913349 : ℚ) / 17179869184)),
      (67, ((42081913349 : ℚ) / 34359738368))],
    [(142, ((49 : ℚ) / 8)), (149, ((12148001999 : ℚ) / 17179869184)),
      (17, ((619548101949 : ℚ) / 68719476736)), (24, (1 : ℚ)),
      (143, ((12148001999 : ℚ) / 17179869184)), (18, (1 : ℚ)),
      (127, ((7439101575 : ℚ) / 4294967296)), (152, ((47049009435 : ℚ) / 17179869184)),
      (2, ((10520478339 : ℚ) / 4294967296)), (27, ((66537347239 : ℚ) / 17179869184)),
      (68, ((42081913349 : ℚ) / 34359738368))],
    [(143, ((65 : ℚ) / 8)), (144, ((12148001999 : ℚ) / 17179869184)),
      (18, ((813916133933 : ℚ) / 68719476736)), (19, (1 : ℚ)),
      (142, ((6074000999 : ℚ) / 8589934592)), (146, ((29756406295 : ℚ) / 17179869184)),
      (17, (1 : ℚ)), (21, ((42081913349 : ℚ) / 17179869184)),
      (128, ((7439101575 : ℚ) / 4294967296)), (153, ((47049009435 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (28, ((66537347239 : ℚ) / 17179869184)),
      (69, ((42081913349 : ℚ) / 34359738368))],
    [(143, ((6074000999 : ℚ) / 8589934592)), (144, ((81 : ℚ) / 8)),
      (145, ((29756406295 : ℚ) / 17179869184)), (18, (1 : ℚ)),
      (19, ((1008284165917 : ℚ) / 68719476736)), (20, ((42081913349 : ℚ) / 17179869184)),
      (149, ((6074000999 : ℚ) / 8589934592)), (147, ((29756406295 : ℚ) / 17179869184)),
      (24, (1 : ℚ)), (22, ((42081913349 : ℚ) / 17179869184)),
      (129, ((7439101575 : ℚ) / 4294967296)), (154, ((47049009435 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (29, ((66537347239 : ℚ) / 17179869184)),
      (70, ((42081913349 : ℚ) / 34359738368))],
    [(146, ((81 : ℚ) / 8)), (147, ((12148001999 : ℚ) / 17179869184)),
      (21, ((1008284165917 : ℚ) / 68719476736)), (22, (1 : ℚ)),
      (143, ((7439101575 : ℚ) / 4294967296)), (148, ((47049009435 : ℚ) / 17179869184)),
      (18, ((10520478339 : ℚ) / 4294967296)), (23, ((66537347239 : ℚ) / 17179869184)),
      (132, ((7439101575 : ℚ) / 4294967296)), (155, ((47049009435 : ℚ) / 17179869184)),
      (7, ((10520478339 : ℚ) / 4294967296)), (30, ((66537347239 : ℚ) / 17179869184)),
      (71, ((42081913349 : ℚ) / 34359738368))],
    [(142, ((6074000999 : ℚ) / 8589934592)), (149, ((65 : ℚ) / 8)),
      (150, ((29756406295 : ℚ) / 17179869184)), (17, (1 : ℚ)),
      (24, ((813916133933 : ℚ) / 68719476736)), (25, ((42081913349 : ℚ) / 17179869184)),
      (144, ((12148001999 : ℚ) / 17179869184)), (19, (1 : ℚ)),
      (138, ((7439101575 : ℚ) / 4294967296)), (156, ((47049009435 : ℚ) / 17179869184)),
      (13, ((10520478339 : ℚ) / 4294967296)), (31, ((66537347239 : ℚ) / 17179869184)),
      (72, ((42081913349 : ℚ) / 34359738368))],
    [(149, ((7439101575 : ℚ) / 4294967296)), (150, ((81 : ℚ) / 8)),
      (151, ((47049009435 : ℚ) / 17179869184)), (24, ((10520478339 : ℚ) / 4294967296)),
      (25, ((1008284165917 : ℚ) / 68719476736)), (26, ((66537347239 : ℚ) / 17179869184)),
      (145, ((12148001999 : ℚ) / 17179869184)), (20, (1 : ℚ)),
      (139, ((7439101575 : ℚ) / 4294967296)), (157, ((47049009435 : ℚ) / 17179869184)),
      (14, ((10520478339 : ℚ) / 4294967296)), (32, ((66537347239 : ℚ) / 17179869184)),
      (73, ((42081913349 : ℚ) / 34359738368))],
    [(152, ((65 : ℚ) / 8)), (156, ((12148001999 : ℚ) / 17179869184)),
      (27, ((813916133933 : ℚ) / 68719476736)), (31, (1 : ℚ)),
      (153, ((12148001999 : ℚ) / 17179869184)), (28, (1 : ℚ)),
      (142, ((23524504725 : ℚ) / 8589934592)), (158, ((64281184437 : ℚ) / 17179869184)),
      (17, ((33268673625 : ℚ) / 8589934592)), (33, ((90907322835 : ℚ) / 17179869184)),
      (74, ((42081913349 : ℚ) / 34359738368))],
    [(153, ((81 : ℚ) / 8)), (154, ((12148001999 : ℚ) / 17179869184)),
      (28, ((1008284165917 : ℚ) / 68719476736)), (29, (1 : ℚ)),
      (152, ((6074000999 : ℚ) / 8589934592)), (155, ((29756406295 : ℚ) / 17179869184)),
      (27, (1 : ℚ)), (30, ((42081913349 : ℚ) / 17179869184)),
      (143, ((23524504725 : ℚ) / 8589934592)), (159, ((64281184437 : ℚ) / 17179869184)),
      (18, ((33268673625 : ℚ) / 8589934592)), (34, ((90907322835 : ℚ) / 17179869184)),
      (75, ((42081913349 : ℚ) / 34359738368))],
    [(152, ((6074000999 : ℚ) / 8589934592)), (156, ((81 : ℚ) / 8)),
      (157, ((29756406295 : ℚ) / 17179869184)), (27, (1 : ℚ)),
      (31, ((1008284165917 : ℚ) / 68719476736)), (32, ((42081913349 : ℚ) / 17179869184)),
      (154, ((12148001999 : ℚ) / 17179869184)), (29, (1 : ℚ)),
      (149, ((23524504725 : ℚ) / 8589934592)), (160, ((64281184437 : ℚ) / 17179869184)),
      (24, ((33268673625 : ℚ) / 8589934592)), (35, ((90907322835 : ℚ) / 17179869184)),
      (76, ((42081913349 : ℚ) / 34359738368))],
    [(158, ((81 : ℚ) / 8)), (160, ((12148001999 : ℚ) / 17179869184)),
      (33, ((1008284165917 : ℚ) / 68719476736)), (35, (1 : ℚ)),
      (159, ((12148001999 : ℚ) / 17179869184)), (34, (1 : ℚ)),
      (152, ((8035148051 : ℚ) / 2147483648)), (161, ((81491274787 : ℚ) / 17179869184)),
      (27, ((11363415357 : ℚ) / 2147483648)), (36, ((115246066019 : ℚ) / 17179869184)),
      (77, ((42081913349 : ℚ) / 34359738368))],
    [(162, ((33 : ℚ) / 8)), (163, ((12148001999 : ℚ) / 17179869184)),
      (37, ((425180069965 : ℚ) / 68719476736)), (38, (1 : ℚ)),
      (0, ((6074000999 : ℚ) / 8589934592)), (167, ((29756406295 : ℚ) / 17179869184)),
      (1, (1 : ℚ)), (42, ((42081913349 : ℚ) / 17179869184)),
      (128, ((12148001999 : ℚ) / 17179869184)), (3, (1 : ℚ)),
      (78, ((42081913349 : ℚ) / 34359738368))],
    [(162, ((6074000999 : ℚ) / 8589934592)), (163, ((49 : ℚ) / 8)),
      (164, ((29756406295 : ℚ) / 17179869184)), (37, (1 : ℚ)),
      (38, ((619548101949 : ℚ) / 68719476736)), (39, ((42081913349 : ℚ) / 17179869184)),
      (177, ((6074000999 : ℚ) / 8589934592)), (168, ((29756406295 : ℚ) / 17179869184)),
      (52, (1 : ℚ)), (43, ((42081913349 : ℚ) / 17179869184)),
      (129, ((12148001999 : ℚ) / 17179869184)), (4, (1 : ℚ)),
      (79, ((42081913349 : ℚ) / 34359738368))],
    [(163, ((7439101575 : ℚ) / 4294967296)), (164, ((65 : ℚ) / 8)),
      (165, ((47049009435 : ℚ) / 17179869184)), (38, ((10520478339 : ℚ) / 4294967296)),
      (39, ((813916133933 : ℚ) / 68719476736)), (40, ((66537347239 : ℚ) / 17179869184)),
      (178, ((6074000999 : ℚ) / 8589934592)), (169, ((29756406295 : ℚ) / 17179869184)),
      (53, (1 : ℚ)), (44, ((42081913349 : ℚ) / 17179869184)),
      (130, ((12148001999 : ℚ) / 17179869184)), (5, (1 : ℚ)),
      (80, ((42081913349 : ℚ) / 34359738368))],
    [(164, ((23524504725 : ℚ) / 8589934592)), (165, ((81 : ℚ) / 8)),
      (166, ((64281184437 : ℚ) / 17179869184)), (39, ((33268673625 : ℚ) / 8589934592)),
      (40, ((1008284165917 : ℚ) / 68719476736)), (41, ((90907322835 : ℚ) / 17179869184)),
      (179, ((6074000999 : ℚ) / 8589934592)), (170, ((29756406295 : ℚ) / 17179869184)),
      (54, (1 : ℚ)), (45, ((42081913349 : ℚ) / 17179869184)),
      (131, ((12148001999 : ℚ) / 17179869184)), (6, (1 : ℚ)),
      (81, ((42081913349 : ℚ) / 34359738368))],
    [(167, ((49 : ℚ) / 8)), (168, ((12148001999 : ℚ) / 17179869184)),
      (42, ((619548101949 : ℚ) / 68719476736)), (43, (1 : ℚ)),
      (162, ((7439101575 : ℚ) / 4294967296)), (171, ((47049009435 : ℚ) / 17179869184)),
      (37, ((10520478339 : ℚ) / 4294967296)), (46, ((66537347239 : ℚ) / 17179869184)),
      (132, ((12148001999 : ℚ) / 17179869184)), (7, (1 : ℚ)),
      (82, ((42081913349 : ℚ) / 34359738368))],
    [(167, ((6074000999 : ℚ) / 8589934592)), (168, ((65 : ℚ) / 8)),
      (169, ((29756406295 : ℚ) / 17179869184)), (42, (1 : ℚ)),
      (43, ((813916133933 : ℚ) / 68719476736)), (44, ((42081913349 : ℚ) / 17179869184)),
      (163, ((7439101575 : ℚ) / 4294967296)), (172, ((47049009435 : ℚ) / 17179869184)),
      (38, ((10520478339 : ℚ) / 4294967296)), (47, ((66537347239 : ℚ) / 17179869184)),
      (133, ((12148001999 : ℚ) / 17179869184)), (8, (1 : ℚ)),
      (83, ((42081913349 : ℚ) / 34359738368))],
    [(168, ((7439101575 : ℚ) / 4294967296)), (169, ((81 : ℚ) / 8)),
      (170, ((47049009435 : ℚ) / 17179869184)), (43, ((10520478339 : ℚ) / 4294967296)),
      (44, ((1008284165917 : ℚ) / 68719476736)), (45, ((66537347239 : ℚ) / 17179869184)),
      (164, ((7439101575 : ℚ) / 4294967296)), (173, ((47049009435 : ℚ) / 17179869184)),
      (39, ((10520478339 : ℚ) / 4294967296)), (48, ((66537347239 : ℚ) / 17179869184)),
      (134, ((12148001999 : ℚ) / 17179869184)), (9, (1 : ℚ)),
      (84, ((42081913349 : ℚ) / 34359738368))],
    [(171, ((65 : ℚ) / 8)), (172, ((12148001999 : ℚ) / 17179869184)),
      (46, ((813916133933 : ℚ) / 68719476736)), (47, (1 : ℚ)),
      (167, ((23524504725 : ℚ) / 8589934592)), (174, ((64281184437 : ℚ) / 17179869184)),
      (42, ((33268673625 : ℚ) / 8589934592)), (49, ((90907322835 : ℚ) / 17179869184)),
      (135, ((12148001999 : ℚ) / 17179869184)), (10, (1 : ℚ)),
      (85, ((42081913349 : ℚ) / 34359738368))],
    [(171, ((6074000999 : ℚ) / 8589934592)), (172, ((81 : ℚ) / 8)),
      (173, ((29756406295 : ℚ) / 17179869184)), (46, (1 : ℚ)),
      (47, ((1008284165917 : ℚ) / 68719476736)), (48, ((42081913349 : ℚ) / 17179869184)),
      (168, ((23524504725 : ℚ) / 8589934592)), (175, ((64281184437 : ℚ) / 17179869184)),
      (43, ((33268673625 : ℚ) / 8589934592)), (50, ((90907322835 : ℚ) / 17179869184)),
      (136, ((12148001999 : ℚ) / 17179869184)), (11, (1 : ℚ)),
      (86, ((42081913349 : ℚ) / 34359738368))],
    [(174, ((81 : ℚ) / 8)), (175, ((12148001999 : ℚ) / 17179869184)),
      (49, ((1008284165917 : ℚ) / 68719476736)), (50, (1 : ℚ)),
      (171, ((8035148051 : ℚ) / 2147483648)), (176, ((81491274787 : ℚ) / 17179869184)),
      (46, ((11363415357 : ℚ) / 2147483648)), (51, ((115246066019 : ℚ) / 17179869184)),
      (137, ((12148001999 : ℚ) / 17179869184)), (12, (1 : ℚ)),
      (87, ((42081913349 : ℚ) / 34359738368))],
    [(0, ((6074000999 : ℚ) / 8589934592)), (177, ((33 : ℚ) / 8)),
      (178, ((29756406295 : ℚ) / 17179869184)), (1, (1 : ℚ)),
      (52, ((425180069965 : ℚ) / 68719476736)), (53, ((42081913349 : ℚ) / 17179869184)),
      (163, ((12148001999 : ℚ) / 17179869184)), (38, (1 : ℚ)),
      (138, ((12148001999 : ℚ) / 17179869184)), (13, (1 : ℚ)),
      (88, ((42081913349 : ℚ) / 34359738368))],
    [(177, ((7439101575 : ℚ) / 4294967296)), (178, ((49 : ℚ) / 8)),
      (179, ((47049009435 : ℚ) / 17179869184)), (52, ((10520478339 : ℚ) / 4294967296)),
      (53, ((619548101949 : ℚ) / 68719476736)), (54, ((66537347239 : ℚ) / 17179869184)),
      (164, ((12148001999 : ℚ) / 17179869184)), (39, (1 : ℚ)),
      (139, ((12148001999 : ℚ) / 17179869184)), (14, (1 : ℚ)),
      (89, ((42081913349 : ℚ) / 34359738368))],
    [(178, ((23524504725 : ℚ) / 8589934592)), (179, ((65 : ℚ) / 8)),
      (180, ((64281184437 : ℚ) / 17179869184)), (53, ((33268673625 : ℚ) / 8589934592)),
      (54, ((813916133933 : ℚ) / 68719476736)), (55, ((90907322835 : ℚ) / 17179869184)),
      (165, ((12148001999 : ℚ) / 17179869184)), (40, (1 : ℚ)),
      (140, ((12148001999 : ℚ) / 17179869184)), (15, (1 : ℚ)),
      (90, ((42081913349 : ℚ) / 34359738368))],
    [(179, ((8035148051 : ℚ) / 2147483648)), (180, ((81 : ℚ) / 8)),
      (181, ((81491274787 : ℚ) / 17179869184)), (54, ((11363415357 : ℚ) / 2147483648)),
      (55, ((1008284165917 : ℚ) / 68719476736)), (56, ((115246066019 : ℚ) / 17179869184)),
      (166, ((12148001999 : ℚ) / 17179869184)), (41, (1 : ℚ)),
      (141, ((12148001999 : ℚ) / 17179869184)), (16, (1 : ℚ)),
      (91, ((42081913349 : ℚ) / 34359738368))]
  ]

def colsForKey {ι : Type*} (L : List ι) (g : ι → ℚ) : List (ι × ℚ) :=
  L.filterMap (fun s => if g s = 0 then none else some (s, g s))

def rowSumList {ι : Type*} [DecidableEq ι] (l : List (ι × ℚ)) (r : ι) : ℚ :=
  l.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0

@[simp] lemma rowSumList_cons {ι : Type*} [DecidableEq ι]
    (y : ι × ℚ) (l : List (ι × ℚ)) (r : ι) :
    rowSumList (y :: l) r =
      if y.1 = r then y.2 + rowSumList l r else rowSumList l r := rfl


lemma rowSumList_zero_of_forall_ne {ι : Type*} [DecidableEq ι]
    (l : List (ι × ℚ)) (r : ι) (h : ∀ p ∈ l, p.1 ≠ r) :
    rowSumList l r = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      have hy : y.1 ≠ r := h y (by simp)
      have hys : ∀ p ∈ ys, p.1 ≠ r := fun p hp => h p (by simp [hp])
      rw [rowSumList, List.foldr_cons, if_neg hy]
      exact ih hys

lemma rowSumList_colsForKey_of_mem {ι : Type*} [DecidableEq ι]
    (L : List ι) (g : ι → ℚ) (hnd : L.Nodup) (r : ι) (hr : r ∈ L) :
    rowSumList (colsForKey L g) r = g r := by
  induction L with
  | nil => cases hr
  | cons a as ih =>
      have hnd' := hnd
      rw [List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hr with h | hmem
      · subst r
        have hnotmem : a ∉ as := hnd'.1
        have hfor : ∀ p ∈ colsForKey as g, p.1 ≠ a := by
          intro p hp
          rw [colsForKey] at hp
          rcases List.mem_filterMap.mp hp with ⟨s, hs, hfs⟩
          by_cases hv : g s = 0
          · simp [hv] at hfs
          · simp [hv] at hfs
            have hsp : s = p.1 := by
              have hsome : some (s, g s) = some p := by simpa [hv] using hfs
              exact congrArg Prod.fst (Option.some.inj hsome)
            intro hpa
            apply hnotmem
            have hsa : s = a := by rw [hsp, hpa]
            rwa [hsa] at hs
        have hzero : rowSumList (colsForKey as g) a = 0 :=
          rowSumList_zero_of_forall_ne _ _ hfor
        simp only [colsForKey, List.filterMap_cons] at hzero ⊢
        by_cases hg : g a = 0
        · simp only [if_pos hg]
          rw [hg]
          exact hzero
        · simp only [if_neg hg]
          have h0 : List.foldr
              (fun p acc => if p.1 = a then p.2 + acc else acc) 0
              (List.filterMap
                (fun s => if g s = 0 then none else some (s, g s)) as) = 0 := by
            simpa [rowSumList] using hzero
          rw [rowSumList, List.foldr_cons, if_pos rfl, h0, add_zero]
      · have ha : a ≠ r := by
          intro h
          apply hnd'.1
          rw [h]
          exact hmem
        have ih' := ih hnd'.2 hmem
        simp only [colsForKey, List.filterMap_cons] at ih' ⊢
        by_cases hg : g a = 0
        · simp only [if_pos hg]
          exact ih'
        · simp only [if_neg hg]
          have ha' : ¬ a = r := ha
          have ih0 : List.foldr
              (fun p acc => if p.1 = r then p.2 + acc else acc) 0
              (List.filterMap
                (fun s => if g s = 0 then none else some (s, g s)) as) = g r := by
            simpa [rowSumList] using ih'
          rw [rowSumList, List.foldr_cons, if_neg ha']
          exact ih0

lemma sumByKey_ne_zero_exists (l : List (ℕ × ℚ)) (k : ℕ)
    (h : sumByKey l k ≠ 0) :
    ∃ y ∈ l, y.1 = k ∧ y.2 ≠ 0 := by
  induction l with
  | nil => simp [sumByKey] at h
  | cons y ys ih =>
      rw [sumByKey_cons] at h
      by_cases hy : y.1 = k
      · simp only [if_pos hy] at h
        by_cases hv : y.2 = 0
        · have hys : sumByKey ys k ≠ 0 := by
            intro hz; apply h; rw [hv, hz, add_zero]
          obtain ⟨z, hzmem, hzk, hzv⟩ := ih hys
          exact ⟨z, by simp [hzmem], hzk, hzv⟩
        · exact ⟨y, by simp, hy, hv⟩
      · simp only [if_neg hy] at h
        obtain ⟨z, hzmem, hzk, hzv⟩ := ih h
        exact ⟨z, by simp [hzmem], hzk, hzv⟩

lemma rowSumList_eq_zero_or_single {ι : Type*} [DecidableEq ι]
    (l : List (ι × ℚ)) (r : ι) (hnd : (l.map Prod.fst).Nodup) :
    rowSumList l r = 0 ∨ ∃ p ∈ l, p.1 = r ∧ rowSumList l r = p.2 := by
  induction l with
  | nil => left; rfl
  | cons y ys ih =>
      have hnd' := hnd
      rw [List.map_cons, List.nodup_cons] at hnd'
      rw [rowSumList_cons]
      by_cases hy : y.1 = r
      · rw [if_pos hy]
        have hnone : ∀ p ∈ ys, p.1 ≠ r := by
          intro p hp hpr
          apply hnd'.1
          apply List.mem_map.mpr
          exact ⟨p, hp, hpr.trans hy.symm⟩
        have hz : rowSumList ys r = 0 :=
          rowSumList_zero_of_forall_ne _ _ hnone
        rw [hz, add_zero]
        right
        exact ⟨y, by simp, hy, rfl⟩
      · rw [if_neg hy]
        rcases ih hnd'.2 with hz | ⟨p, hp, hp1, hsum⟩
        · left; exact hz
        · right
          exact ⟨p, by simp [hp], hp1, by simpa [rowSumList_cons, if_neg hy] using hsum⟩

end BookProof.Phi4.LiveMatrix
