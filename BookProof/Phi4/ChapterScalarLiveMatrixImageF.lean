import BookProof.Phi4.ChapterScalarLiveMatrixImageE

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

def c8DdiffRowSq (i : Fin 182) : ℚ :=
  ∑ j : Fin 4, normSqQI (c8Ddiff i j)


set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_0 :
    c8DdiffRowSq (0 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_1 :
    c8DdiffRowSq (1 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_2 :
    c8DdiffRowSq (2 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_3 :
    c8DdiffRowSq (3 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_4 :
    c8DdiffRowSq (4 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_5 :
    c8DdiffRowSq (5 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_6 :
    c8DdiffRowSq (6 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_7 :
    c8DdiffRowSq (7 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_8 :
    c8DdiffRowSq (8 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_9 :
    c8DdiffRowSq (9 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_10 :
    c8DdiffRowSq (10 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_11 :
    c8DdiffRowSq (11 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_12 :
    c8DdiffRowSq (12 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_13 :
    c8DdiffRowSq (13 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_14 :
    c8DdiffRowSq (14 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_15 :
    c8DdiffRowSq (15 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_16 :
    c8DdiffRowSq (16 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_17 :
    c8DdiffRowSq (17 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_18 :
    c8DdiffRowSq (18 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_19 :
    c8DdiffRowSq (19 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_20 :
    c8DdiffRowSq (20 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_21 :
    c8DdiffRowSq (21 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_22 :
    c8DdiffRowSq (22 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_23 :
    c8DdiffRowSq (23 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_24 :
    c8DdiffRowSq (24 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_25 :
    c8DdiffRowSq (25 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_26 :
    c8DdiffRowSq (26 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_27 :
    c8DdiffRowSq (27 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_28 :
    c8DdiffRowSq (28 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_29 :
    c8DdiffRowSq (29 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_30 :
    c8DdiffRowSq (30 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_31 :
    c8DdiffRowSq (31 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_32 :
    c8DdiffRowSq (32 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_33 :
    c8DdiffRowSq (33 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_34 :
    c8DdiffRowSq (34 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_35 :
    c8DdiffRowSq (35 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_36 :
    c8DdiffRowSq (36 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_37 :
    c8DdiffRowSq (37 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_38 :
    c8DdiffRowSq (38 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_39 :
    c8DdiffRowSq (39 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_40 :
    c8DdiffRowSq (40 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_41 :
    c8DdiffRowSq (41 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_42 :
    c8DdiffRowSq (42 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_43 :
    c8DdiffRowSq (43 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_44 :
    c8DdiffRowSq (44 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_45 :
    c8DdiffRowSq (45 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_46 :
    c8DdiffRowSq (46 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_47 :
    c8DdiffRowSq (47 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_48 :
    c8DdiffRowSq (48 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_49 :
    c8DdiffRowSq (49 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_50 :
    c8DdiffRowSq (50 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_51 :
    c8DdiffRowSq (51 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_52 :
    c8DdiffRowSq (52 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_53 :
    c8DdiffRowSq (53 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_54 :
    c8DdiffRowSq (54 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_55 :
    c8DdiffRowSq (55 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_56 :
    c8DdiffRowSq (56 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_57 :
    c8DdiffRowSq (57 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_58 :
    c8DdiffRowSq (58 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_59 :
    c8DdiffRowSq (59 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_60 :
    c8DdiffRowSq (60 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_61 :
    c8DdiffRowSq (61 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_62 :
    c8DdiffRowSq (62 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_63 :
    c8DdiffRowSq (63 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_64 :
    c8DdiffRowSq (64 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_65 :
    c8DdiffRowSq (65 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_66 :
    c8DdiffRowSq (66 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_67 :
    c8DdiffRowSq (67 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_68 :
    c8DdiffRowSq (68 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_69 :
    c8DdiffRowSq (69 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_70 :
    c8DdiffRowSq (70 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_71 :
    c8DdiffRowSq (71 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_72 :
    c8DdiffRowSq (72 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_73 :
    c8DdiffRowSq (73 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_74 :
    c8DdiffRowSq (74 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_75 :
    c8DdiffRowSq (75 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_76 :
    c8DdiffRowSq (76 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_77 :
    c8DdiffRowSq (77 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_78 :
    c8DdiffRowSq (78 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_79 :
    c8DdiffRowSq (79 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_80 :
    c8DdiffRowSq (80 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_81 :
    c8DdiffRowSq (81 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_82 :
    c8DdiffRowSq (82 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_83 :
    c8DdiffRowSq (83 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_84 :
    c8DdiffRowSq (84 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_85 :
    c8DdiffRowSq (85 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_86 :
    c8DdiffRowSq (86 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_87 :
    c8DdiffRowSq (87 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_88 :
    c8DdiffRowSq (88 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_89 :
    c8DdiffRowSq (89 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_90 :
    c8DdiffRowSq (90 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_91 :
    c8DdiffRowSq (91 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_92 :
    c8DdiffRowSq (92 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_93 :
    c8DdiffRowSq (93 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_94 :
    c8DdiffRowSq (94 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_95 :
    c8DdiffRowSq (95 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_96 :
    c8DdiffRowSq (96 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_97 :
    c8DdiffRowSq (97 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_98 :
    c8DdiffRowSq (98 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_99 :
    c8DdiffRowSq (99 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_100 :
    c8DdiffRowSq (100 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_101 :
    c8DdiffRowSq (101 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_102 :
    c8DdiffRowSq (102 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_103 :
    c8DdiffRowSq (103 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_104 :
    c8DdiffRowSq (104 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_105 :
    c8DdiffRowSq (105 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_106 :
    c8DdiffRowSq (106 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_107 :
    c8DdiffRowSq (107 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_108 :
    c8DdiffRowSq (108 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_109 :
    c8DdiffRowSq (109 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_110 :
    c8DdiffRowSq (110 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_111 :
    c8DdiffRowSq (111 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_112 :
    c8DdiffRowSq (112 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_113 :
    c8DdiffRowSq (113 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_114 :
    c8DdiffRowSq (114 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_115 :
    c8DdiffRowSq (115 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_116 :
    c8DdiffRowSq (116 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_117 :
    c8DdiffRowSq (117 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_118 :
    c8DdiffRowSq (118 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_119 :
    c8DdiffRowSq (119 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_120 :
    c8DdiffRowSq (120 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_121 :
    c8DdiffRowSq (121 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_122 :
    c8DdiffRowSq (122 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_123 :
    c8DdiffRowSq (123 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_124 :
    c8DdiffRowSq (124 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_125 :
    c8DdiffRowSq (125 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_126 :
    c8DdiffRowSq (126 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_127 :
    c8DdiffRowSq (127 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_128 :
    c8DdiffRowSq (128 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_129 :
    c8DdiffRowSq (129 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_130 :
    c8DdiffRowSq (130 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_131 :
    c8DdiffRowSq (131 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_132 :
    c8DdiffRowSq (132 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_133 :
    c8DdiffRowSq (133 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_134 :
    c8DdiffRowSq (134 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_135 :
    c8DdiffRowSq (135 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_136 :
    c8DdiffRowSq (136 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_137 :
    c8DdiffRowSq (137 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_138 :
    c8DdiffRowSq (138 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_139 :
    c8DdiffRowSq (139 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_140 :
    c8DdiffRowSq (140 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_141 :
    c8DdiffRowSq (141 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_142 :
    c8DdiffRowSq (142 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_143 :
    c8DdiffRowSq (143 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_144 :
    c8DdiffRowSq (144 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_145 :
    c8DdiffRowSq (145 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_146 :
    c8DdiffRowSq (146 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_147 :
    c8DdiffRowSq (147 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_148 :
    c8DdiffRowSq (148 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_149 :
    c8DdiffRowSq (149 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_150 :
    c8DdiffRowSq (150 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_151 :
    c8DdiffRowSq (151 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_152 :
    c8DdiffRowSq (152 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_153 :
    c8DdiffRowSq (153 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_154 :
    c8DdiffRowSq (154 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_155 :
    c8DdiffRowSq (155 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_156 :
    c8DdiffRowSq (156 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_157 :
    c8DdiffRowSq (157 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_158 :
    c8DdiffRowSq (158 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_159 :
    c8DdiffRowSq (159 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_160 :
    c8DdiffRowSq (160 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_161 :
    c8DdiffRowSq (161 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_162 :
    c8DdiffRowSq (162 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_163 :
    c8DdiffRowSq (163 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_164 :
    c8DdiffRowSq (164 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_165 :
    c8DdiffRowSq (165 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_166 :
    c8DdiffRowSq (166 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_167 :
    c8DdiffRowSq (167 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_168 :
    c8DdiffRowSq (168 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_169 :
    c8DdiffRowSq (169 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_170 :
    c8DdiffRowSq (170 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_171 :
    c8DdiffRowSq (171 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_172 :
    c8DdiffRowSq (172 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_173 :
    c8DdiffRowSq (173 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_174 :
    c8DdiffRowSq (174 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_175 :
    c8DdiffRowSq (175 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_176 :
    c8DdiffRowSq (176 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_177 :
    c8DdiffRowSq (177 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_178 :
    c8DdiffRowSq (178 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_179 :
    c8DdiffRowSq (179 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_180 :
    c8DdiffRowSq (180 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_181 :
    c8DdiffRowSq (181 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

lemma c8DdiffRowSq_le (i : Fin 182) :
    c8DdiffRowSq i ≤ 1 / 18200000000000000 := by
  fin_cases i
  · exact c8DdiffRowSq_le_0
  · exact c8DdiffRowSq_le_1
  · exact c8DdiffRowSq_le_2
  · exact c8DdiffRowSq_le_3
  · exact c8DdiffRowSq_le_4
  · exact c8DdiffRowSq_le_5
  · exact c8DdiffRowSq_le_6
  · exact c8DdiffRowSq_le_7
  · exact c8DdiffRowSq_le_8
  · exact c8DdiffRowSq_le_9
  · exact c8DdiffRowSq_le_10
  · exact c8DdiffRowSq_le_11
  · exact c8DdiffRowSq_le_12
  · exact c8DdiffRowSq_le_13
  · exact c8DdiffRowSq_le_14
  · exact c8DdiffRowSq_le_15
  · exact c8DdiffRowSq_le_16
  · exact c8DdiffRowSq_le_17
  · exact c8DdiffRowSq_le_18
  · exact c8DdiffRowSq_le_19
  · exact c8DdiffRowSq_le_20
  · exact c8DdiffRowSq_le_21
  · exact c8DdiffRowSq_le_22
  · exact c8DdiffRowSq_le_23
  · exact c8DdiffRowSq_le_24
  · exact c8DdiffRowSq_le_25
  · exact c8DdiffRowSq_le_26
  · exact c8DdiffRowSq_le_27
  · exact c8DdiffRowSq_le_28
  · exact c8DdiffRowSq_le_29
  · exact c8DdiffRowSq_le_30
  · exact c8DdiffRowSq_le_31
  · exact c8DdiffRowSq_le_32
  · exact c8DdiffRowSq_le_33
  · exact c8DdiffRowSq_le_34
  · exact c8DdiffRowSq_le_35
  · exact c8DdiffRowSq_le_36
  · exact c8DdiffRowSq_le_37
  · exact c8DdiffRowSq_le_38
  · exact c8DdiffRowSq_le_39
  · exact c8DdiffRowSq_le_40
  · exact c8DdiffRowSq_le_41
  · exact c8DdiffRowSq_le_42
  · exact c8DdiffRowSq_le_43
  · exact c8DdiffRowSq_le_44
  · exact c8DdiffRowSq_le_45
  · exact c8DdiffRowSq_le_46
  · exact c8DdiffRowSq_le_47
  · exact c8DdiffRowSq_le_48
  · exact c8DdiffRowSq_le_49
  · exact c8DdiffRowSq_le_50
  · exact c8DdiffRowSq_le_51
  · exact c8DdiffRowSq_le_52
  · exact c8DdiffRowSq_le_53
  · exact c8DdiffRowSq_le_54
  · exact c8DdiffRowSq_le_55
  · exact c8DdiffRowSq_le_56
  · exact c8DdiffRowSq_le_57
  · exact c8DdiffRowSq_le_58
  · exact c8DdiffRowSq_le_59
  · exact c8DdiffRowSq_le_60
  · exact c8DdiffRowSq_le_61
  · exact c8DdiffRowSq_le_62
  · exact c8DdiffRowSq_le_63
  · exact c8DdiffRowSq_le_64
  · exact c8DdiffRowSq_le_65
  · exact c8DdiffRowSq_le_66
  · exact c8DdiffRowSq_le_67
  · exact c8DdiffRowSq_le_68
  · exact c8DdiffRowSq_le_69
  · exact c8DdiffRowSq_le_70
  · exact c8DdiffRowSq_le_71
  · exact c8DdiffRowSq_le_72
  · exact c8DdiffRowSq_le_73
  · exact c8DdiffRowSq_le_74
  · exact c8DdiffRowSq_le_75
  · exact c8DdiffRowSq_le_76
  · exact c8DdiffRowSq_le_77
  · exact c8DdiffRowSq_le_78
  · exact c8DdiffRowSq_le_79
  · exact c8DdiffRowSq_le_80
  · exact c8DdiffRowSq_le_81
  · exact c8DdiffRowSq_le_82
  · exact c8DdiffRowSq_le_83
  · exact c8DdiffRowSq_le_84
  · exact c8DdiffRowSq_le_85
  · exact c8DdiffRowSq_le_86
  · exact c8DdiffRowSq_le_87
  · exact c8DdiffRowSq_le_88
  · exact c8DdiffRowSq_le_89
  · exact c8DdiffRowSq_le_90
  · exact c8DdiffRowSq_le_91
  · exact c8DdiffRowSq_le_92
  · exact c8DdiffRowSq_le_93
  · exact c8DdiffRowSq_le_94
  · exact c8DdiffRowSq_le_95
  · exact c8DdiffRowSq_le_96
  · exact c8DdiffRowSq_le_97
  · exact c8DdiffRowSq_le_98
  · exact c8DdiffRowSq_le_99
  · exact c8DdiffRowSq_le_100
  · exact c8DdiffRowSq_le_101
  · exact c8DdiffRowSq_le_102
  · exact c8DdiffRowSq_le_103
  · exact c8DdiffRowSq_le_104
  · exact c8DdiffRowSq_le_105
  · exact c8DdiffRowSq_le_106
  · exact c8DdiffRowSq_le_107
  · exact c8DdiffRowSq_le_108
  · exact c8DdiffRowSq_le_109
  · exact c8DdiffRowSq_le_110
  · exact c8DdiffRowSq_le_111
  · exact c8DdiffRowSq_le_112
  · exact c8DdiffRowSq_le_113
  · exact c8DdiffRowSq_le_114
  · exact c8DdiffRowSq_le_115
  · exact c8DdiffRowSq_le_116
  · exact c8DdiffRowSq_le_117
  · exact c8DdiffRowSq_le_118
  · exact c8DdiffRowSq_le_119
  · exact c8DdiffRowSq_le_120
  · exact c8DdiffRowSq_le_121
  · exact c8DdiffRowSq_le_122
  · exact c8DdiffRowSq_le_123
  · exact c8DdiffRowSq_le_124
  · exact c8DdiffRowSq_le_125
  · exact c8DdiffRowSq_le_126
  · exact c8DdiffRowSq_le_127
  · exact c8DdiffRowSq_le_128
  · exact c8DdiffRowSq_le_129
  · exact c8DdiffRowSq_le_130
  · exact c8DdiffRowSq_le_131
  · exact c8DdiffRowSq_le_132
  · exact c8DdiffRowSq_le_133
  · exact c8DdiffRowSq_le_134
  · exact c8DdiffRowSq_le_135
  · exact c8DdiffRowSq_le_136
  · exact c8DdiffRowSq_le_137
  · exact c8DdiffRowSq_le_138
  · exact c8DdiffRowSq_le_139
  · exact c8DdiffRowSq_le_140
  · exact c8DdiffRowSq_le_141
  · exact c8DdiffRowSq_le_142
  · exact c8DdiffRowSq_le_143
  · exact c8DdiffRowSq_le_144
  · exact c8DdiffRowSq_le_145
  · exact c8DdiffRowSq_le_146
  · exact c8DdiffRowSq_le_147
  · exact c8DdiffRowSq_le_148
  · exact c8DdiffRowSq_le_149
  · exact c8DdiffRowSq_le_150
  · exact c8DdiffRowSq_le_151
  · exact c8DdiffRowSq_le_152
  · exact c8DdiffRowSq_le_153
  · exact c8DdiffRowSq_le_154
  · exact c8DdiffRowSq_le_155
  · exact c8DdiffRowSq_le_156
  · exact c8DdiffRowSq_le_157
  · exact c8DdiffRowSq_le_158
  · exact c8DdiffRowSq_le_159
  · exact c8DdiffRowSq_le_160
  · exact c8DdiffRowSq_le_161
  · exact c8DdiffRowSq_le_162
  · exact c8DdiffRowSq_le_163
  · exact c8DdiffRowSq_le_164
  · exact c8DdiffRowSq_le_165
  · exact c8DdiffRowSq_le_166
  · exact c8DdiffRowSq_le_167
  · exact c8DdiffRowSq_le_168
  · exact c8DdiffRowSq_le_169
  · exact c8DdiffRowSq_le_170
  · exact c8DdiffRowSq_le_171
  · exact c8DdiffRowSq_le_172
  · exact c8DdiffRowSq_le_173
  · exact c8DdiffRowSq_le_174
  · exact c8DdiffRowSq_le_175
  · exact c8DdiffRowSq_le_176
  · exact c8DdiffRowSq_le_177
  · exact c8DdiffRowSq_le_178
  · exact c8DdiffRowSq_le_179
  · exact c8DdiffRowSq_le_180
  · exact c8DdiffRowSq_le_181

end BookProof.Phi4.LiveMatrix
