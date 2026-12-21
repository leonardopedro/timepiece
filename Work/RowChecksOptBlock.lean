def c8BmidQ (i : Fin 182) (r : Fin 70) : ℚ :=
  rowSumList (c8BmidRows i) r

def c8KeyIndex (k : ℕ) : Fin 182 :=
  match k with
  | 0 => (0 : Fin 182)
  | 6 => (1 : Fin 182)
  | 38 => (2 : Fin 182)
  | 1446 => (3 : Fin 182)
  | 4358 => (4 : Fin 182)
  | 106278 => (5 : Fin 182)
  | 2090918 => (6 : Fin 182)
  | 161606 => (7 : Fin 182)
  | 236198 => (8 : Fin 182)
  | 334086 => (9 : Fin 182)
  | 3118758 => (10 : Fin 182)
  | 3755846 => (11 : Fin 182)
  | 26894598 => (12 : Fin 182)
  | 326 => (13 : Fin 182)
  | 66566 => (14 : Fin 182)
  | 1684806 => (15 : Fin 182)
  | 16793606 => (16 : Fin 182)
  | 402 => (17 : Fin 182)
  | 1602 => (18 : Fin 182)
  | 4626 => (19 : Fin 182)
  | 107586 => (20 : Fin 182)
  | 163218 => (21 : Fin 182)
  | 238146 => (22 : Fin 182)
  | 3125826 => (23 : Fin 182)
  | 578 => (24 : Fin 182)
  | 67602 => (25 : Fin 182)
  | 1690002 => (26 : Fin 182)
  | 1766 => (27 : Fin 182)
  | 2306 => (28 : Fin 182)
  | 4902 => (29 : Fin 182)
  | 164838 => (30 : Fin 182)
  | 2118 => (31 : Fin 182)
  | 68646 => (32 : Fin 182)
  | 5186 => (33 : Fin 182)
  | 6086 => (34 : Fin 182)
  | 5778 => (35 : Fin 182)
  | 12102 => (36 : Fin 182)
  | 1298 => (37 : Fin 182)
  | 4098 => (38 : Fin 182)
  | 104978 => (39 : Fin 182)
  | 2085138 => (40 : Fin 182)
  | 18974738 => (41 : Fin 182)
  | 160002 => (42 : Fin 182)
  | 234258 => (43 : Fin 182)
  | 331778 => (44 : Fin 182)
  | 2560002 => (45 : Fin 182)
  | 3111698 => (46 : Fin 182)
  | 3748098 => (47 : Fin 182)
  | 4477458 => (48 : Fin 182)
  | 26873858 => (49 : Fin 182)
  | 29986578 => (50 : Fin 182)
  | 146410002 => (51 : Fin 182)
  | 258 => (52 : Fin 182)
  | 65538 => (53 : Fin 182)
  | 1679618 => (54 : Fin 182)
  | 16777218 => (55 : Fin 182)
  | 100000002 => (56 : Fin 182)
  | 20 => (57 : Fin 182)
  | 40 => (58 : Fin 182)
  | 1448 => (59 : Fin 182)
  | 4360 => (60 : Fin 182)
  | 106280 => (61 : Fin 182)
  | 161608 => (62 : Fin 182)
  | 236200 => (63 : Fin 182)
  | 3118760 => (64 : Fin 182)
  | 328 => (65 : Fin 182)
  | 66568 => (66 : Fin 182)
  | 1684808 => (67 : Fin 182)
  | 404 => (68 : Fin 182)
  | 1604 => (69 : Fin 182)
  | 4628 => (70 : Fin 182)
  | 163220 => (71 : Fin 182)
  | 580 => (72 : Fin 182)
  | 67604 => (73 : Fin 182)
  | 1768 => (74 : Fin 182)
  | 2308 => (75 : Fin 182)
  | 2120 => (76 : Fin 182)
  | 5188 => (77 : Fin 182)
  | 1300 => (78 : Fin 182)
  | 4100 => (79 : Fin 182)
  | 104980 => (80 : Fin 182)
  | 2085140 => (81 : Fin 182)
  | 160004 => (82 : Fin 182)
  | 234260 => (83 : Fin 182)
  | 331780 => (84 : Fin 182)
  | 3111700 => (85 : Fin 182)
  | 3748100 => (86 : Fin 182)
  | 26873860 => (87 : Fin 182)
  | 260 => (88 : Fin 182)
  | 65540 => (89 : Fin 182)
  | 1679620 => (90 : Fin 182)
  | 16777220 => (91 : Fin 182)
  | 42 => (92 : Fin 182)
  | 48 => (93 : Fin 182)
  | 1450 => (94 : Fin 182)
  | 4362 => (95 : Fin 182)
  | 161610 => (96 : Fin 182)
  | 330 => (97 : Fin 182)
  | 66570 => (98 : Fin 182)
  | 406 => (99 : Fin 182)
  | 1606 => (100 : Fin 182)
  | 582 => (101 : Fin 182)
  | 1770 => (102 : Fin 182)
  | 1302 => (103 : Fin 182)
  | 4102 => (104 : Fin 182)
  | 104982 => (105 : Fin 182)
  | 160006 => (106 : Fin 182)
  | 234262 => (107 : Fin 182)
  | 3111702 => (108 : Fin 182)
  | 262 => (109 : Fin 182)
  | 65542 => (110 : Fin 182)
  | 1679622 => (111 : Fin 182)
  | 72 => (112 : Fin 182)
  | 78 => (113 : Fin 182)
  | 1452 => (114 : Fin 182)
  | 332 => (115 : Fin 182)
  | 408 => (116 : Fin 182)
  | 1304 => (117 : Fin 182)
  | 4104 => (118 : Fin 182)
  | 160008 => (119 : Fin 182)
  | 264 => (120 : Fin 182)
  | 65544 => (121 : Fin 182)
  | 110 => (122 : Fin 182)
  | 116 => (123 : Fin 182)
  | 1306 => (124 : Fin 182)
  | 266 => (125 : Fin 182)
  | 156 => (126 : Fin 182)
  | 36 => (127 : Fin 182)
  | 1444 => (128 : Fin 182)
  | 4356 => (129 : Fin 182)
  | 106276 => (130 : Fin 182)
  | 2090916 => (131 : Fin 182)
  | 161604 => (132 : Fin 182)
  | 236196 => (133 : Fin 182)
  | 334084 => (134 : Fin 182)
  | 3118756 => (135 : Fin 182)
  | 3755844 => (136 : Fin 182)
  | 26894596 => (137 : Fin 182)
  | 324 => (138 : Fin 182)
  | 66564 => (139 : Fin 182)
  | 1684804 => (140 : Fin 182)
  | 16793604 => (141 : Fin 182)
  | 400 => (142 : Fin 182)
  | 1600 => (143 : Fin 182)
  | 4624 => (144 : Fin 182)
  | 107584 => (145 : Fin 182)
  | 163216 => (146 : Fin 182)
  | 238144 => (147 : Fin 182)
  | 3125824 => (148 : Fin 182)
  | 576 => (149 : Fin 182)
  | 67600 => (150 : Fin 182)
  | 1690000 => (151 : Fin 182)
  | 1764 => (152 : Fin 182)
  | 2304 => (153 : Fin 182)
  | 4900 => (154 : Fin 182)
  | 164836 => (155 : Fin 182)
  | 2116 => (156 : Fin 182)
  | 68644 => (157 : Fin 182)
  | 5184 => (158 : Fin 182)
  | 6084 => (159 : Fin 182)
  | 5776 => (160 : Fin 182)
  | 12100 => (161 : Fin 182)
  | 1296 => (162 : Fin 182)
  | 4096 => (163 : Fin 182)
  | 104976 => (164 : Fin 182)
  | 2085136 => (165 : Fin 182)
  | 18974736 => (166 : Fin 182)
  | 160000 => (167 : Fin 182)
  | 234256 => (168 : Fin 182)
  | 331776 => (169 : Fin 182)
  | 2560000 => (170 : Fin 182)
  | 3111696 => (171 : Fin 182)
  | 3748096 => (172 : Fin 182)
  | 4477456 => (173 : Fin 182)
  | 26873856 => (174 : Fin 182)
  | 29986576 => (175 : Fin 182)
  | 146410000 => (176 : Fin 182)
  | 256 => (177 : Fin 182)
  | 65536 => (178 : Fin 182)
  | 1679616 => (179 : Fin 182)
  | 16777216 => (180 : Fin 182)
  | 100000000 => (181 : Fin 182)
  | _ => (0 : Fin 182)

set_option maxHeartbeats 1000000 in
lemma c8RowsNodup_all :
    (List.finRange 182).all (fun i =>
      decide ((c8BmidRows i).map Prod.fst).Nodup) = true := by
  decide +kernel

lemma c8RowsNodup (i : Fin 182) :
    ((c8BmidRows i).map Prod.fst).Nodup :=
  of_decide_eq_true ((List.all_eq_true.mp c8RowsNodup_all) i
    (List.mem_finRange i))

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_0 :
    (c8BmidRows (0 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (0 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_1 :
    (c8BmidRows (1 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (1 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_2 :
    (c8BmidRows (2 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (2 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_3 :
    (c8BmidRows (3 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (3 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_4 :
    (c8BmidRows (4 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (4 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_5 :
    (c8BmidRows (5 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (5 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_6 :
    (c8BmidRows (6 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (6 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_7 :
    (c8BmidRows (7 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (7 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_8 :
    (c8BmidRows (8 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (8 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_9 :
    (c8BmidRows (9 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (9 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_10 :
    (c8BmidRows (10 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (10 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_11 :
    (c8BmidRows (11 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (11 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_12 :
    (c8BmidRows (12 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (12 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_13 :
    (c8BmidRows (13 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (13 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_14 :
    (c8BmidRows (14 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (14 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_15 :
    (c8BmidRows (15 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (15 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_16 :
    (c8BmidRows (16 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (16 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_17 :
    (c8BmidRows (17 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (17 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_18 :
    (c8BmidRows (18 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (18 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_19 :
    (c8BmidRows (19 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (19 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_20 :
    (c8BmidRows (20 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (20 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_21 :
    (c8BmidRows (21 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (21 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_22 :
    (c8BmidRows (22 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (22 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_23 :
    (c8BmidRows (23 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (23 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_24 :
    (c8BmidRows (24 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (24 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_25 :
    (c8BmidRows (25 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (25 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_26 :
    (c8BmidRows (26 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (26 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_27 :
    (c8BmidRows (27 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (27 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_28 :
    (c8BmidRows (28 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (28 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_29 :
    (c8BmidRows (29 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (29 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_30 :
    (c8BmidRows (30 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (30 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_31 :
    (c8BmidRows (31 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (31 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_32 :
    (c8BmidRows (32 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (32 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_33 :
    (c8BmidRows (33 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (33 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_34 :
    (c8BmidRows (34 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (34 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_35 :
    (c8BmidRows (35 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (35 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_36 :
    (c8BmidRows (36 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (36 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_37 :
    (c8BmidRows (37 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (37 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_38 :
    (c8BmidRows (38 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (38 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_39 :
    (c8BmidRows (39 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (39 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_40 :
    (c8BmidRows (40 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (40 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_41 :
    (c8BmidRows (41 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (41 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_42 :
    (c8BmidRows (42 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (42 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_43 :
    (c8BmidRows (43 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (43 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_44 :
    (c8BmidRows (44 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (44 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_45 :
    (c8BmidRows (45 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (45 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_46 :
    (c8BmidRows (46 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (46 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_47 :
    (c8BmidRows (47 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (47 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_48 :
    (c8BmidRows (48 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (48 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_49 :
    (c8BmidRows (49 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (49 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_50 :
    (c8BmidRows (50 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (50 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_51 :
    (c8BmidRows (51 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (51 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_52 :
    (c8BmidRows (52 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (52 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_53 :
    (c8BmidRows (53 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (53 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_54 :
    (c8BmidRows (54 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (54 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_55 :
    (c8BmidRows (55 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (55 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_56 :
    (c8BmidRows (56 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (56 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_57 :
    (c8BmidRows (57 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (57 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_58 :
    (c8BmidRows (58 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (58 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_59 :
    (c8BmidRows (59 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (59 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_60 :
    (c8BmidRows (60 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (60 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_61 :
    (c8BmidRows (61 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (61 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_62 :
    (c8BmidRows (62 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (62 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_63 :
    (c8BmidRows (63 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (63 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_64 :
    (c8BmidRows (64 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (64 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_65 :
    (c8BmidRows (65 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (65 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_66 :
    (c8BmidRows (66 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (66 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_67 :
    (c8BmidRows (67 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (67 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_68 :
    (c8BmidRows (68 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (68 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_69 :
    (c8BmidRows (69 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (69 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_70 :
    (c8BmidRows (70 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (70 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_71 :
    (c8BmidRows (71 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (71 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_72 :
    (c8BmidRows (72 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (72 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_73 :
    (c8BmidRows (73 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (73 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_74 :
    (c8BmidRows (74 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (74 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_75 :
    (c8BmidRows (75 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (75 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_76 :
    (c8BmidRows (76 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (76 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_77 :
    (c8BmidRows (77 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (77 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_78 :
    (c8BmidRows (78 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (78 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_79 :
    (c8BmidRows (79 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (79 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_80 :
    (c8BmidRows (80 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (80 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_81 :
    (c8BmidRows (81 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (81 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_82 :
    (c8BmidRows (82 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (82 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_83 :
    (c8BmidRows (83 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (83 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_84 :
    (c8BmidRows (84 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (84 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_85 :
    (c8BmidRows (85 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (85 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_86 :
    (c8BmidRows (86 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (86 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_87 :
    (c8BmidRows (87 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (87 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_88 :
    (c8BmidRows (88 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (88 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_89 :
    (c8BmidRows (89 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (89 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_90 :
    (c8BmidRows (90 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (90 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_91 :
    (c8BmidRows (91 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (91 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_92 :
    (c8BmidRows (92 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (92 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_93 :
    (c8BmidRows (93 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (93 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_94 :
    (c8BmidRows (94 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (94 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_95 :
    (c8BmidRows (95 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (95 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_96 :
    (c8BmidRows (96 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (96 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_97 :
    (c8BmidRows (97 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (97 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_98 :
    (c8BmidRows (98 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (98 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_99 :
    (c8BmidRows (99 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (99 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_100 :
    (c8BmidRows (100 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (100 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_101 :
    (c8BmidRows (101 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (101 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_102 :
    (c8BmidRows (102 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (102 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_103 :
    (c8BmidRows (103 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (103 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_104 :
    (c8BmidRows (104 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (104 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_105 :
    (c8BmidRows (105 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (105 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_106 :
    (c8BmidRows (106 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (106 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_107 :
    (c8BmidRows (107 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (107 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_108 :
    (c8BmidRows (108 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (108 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_109 :
    (c8BmidRows (109 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (109 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_110 :
    (c8BmidRows (110 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (110 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_111 :
    (c8BmidRows (111 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (111 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_112 :
    (c8BmidRows (112 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (112 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_113 :
    (c8BmidRows (113 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (113 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_114 :
    (c8BmidRows (114 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (114 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_115 :
    (c8BmidRows (115 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (115 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_116 :
    (c8BmidRows (116 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (116 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_117 :
    (c8BmidRows (117 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (117 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_118 :
    (c8BmidRows (118 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (118 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_119 :
    (c8BmidRows (119 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (119 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_120 :
    (c8BmidRows (120 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (120 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_121 :
    (c8BmidRows (121 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (121 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_122 :
    (c8BmidRows (122 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (122 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_123 :
    (c8BmidRows (123 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (123 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_124 :
    (c8BmidRows (124 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (124 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_125 :
    (c8BmidRows (125 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (125 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_126 :
    (c8BmidRows (126 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (126 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_127 :
    (c8BmidRows (127 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (127 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_128 :
    (c8BmidRows (128 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (128 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_129 :
    (c8BmidRows (129 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (129 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_130 :
    (c8BmidRows (130 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (130 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_131 :
    (c8BmidRows (131 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (131 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_132 :
    (c8BmidRows (132 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (132 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_133 :
    (c8BmidRows (133 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (133 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_134 :
    (c8BmidRows (134 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (134 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_135 :
    (c8BmidRows (135 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (135 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_136 :
    (c8BmidRows (136 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (136 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_137 :
    (c8BmidRows (137 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (137 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_138 :
    (c8BmidRows (138 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (138 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_139 :
    (c8BmidRows (139 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (139 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_140 :
    (c8BmidRows (140 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (140 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_141 :
    (c8BmidRows (141 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (141 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_142 :
    (c8BmidRows (142 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (142 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_143 :
    (c8BmidRows (143 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (143 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_144 :
    (c8BmidRows (144 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (144 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_145 :
    (c8BmidRows (145 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (145 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_146 :
    (c8BmidRows (146 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (146 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_147 :
    (c8BmidRows (147 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (147 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_148 :
    (c8BmidRows (148 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (148 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_149 :
    (c8BmidRows (149 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (149 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_150 :
    (c8BmidRows (150 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (150 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_151 :
    (c8BmidRows (151 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (151 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_152 :
    (c8BmidRows (152 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (152 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_153 :
    (c8BmidRows (153 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (153 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_154 :
    (c8BmidRows (154 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (154 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_155 :
    (c8BmidRows (155 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (155 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_156 :
    (c8BmidRows (156 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (156 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_157 :
    (c8BmidRows (157 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (157 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_158 :
    (c8BmidRows (158 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (158 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_159 :
    (c8BmidRows (159 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (159 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_160 :
    (c8BmidRows (160 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (160 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_161 :
    (c8BmidRows (161 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (161 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_162 :
    (c8BmidRows (162 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (162 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_163 :
    (c8BmidRows (163 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (163 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_164 :
    (c8BmidRows (164 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (164 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_165 :
    (c8BmidRows (165 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (165 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_166 :
    (c8BmidRows (166 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (166 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_167 :
    (c8BmidRows (167 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (167 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_168 :
    (c8BmidRows (168 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (168 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_169 :
    (c8BmidRows (169 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (169 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_170 :
    (c8BmidRows (170 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (170 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_171 :
    (c8BmidRows (171 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (171 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_172 :
    (c8BmidRows (172 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (172 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_173 :
    (c8BmidRows (173 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (173 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_174 :
    (c8BmidRows (174 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (174 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_175 :
    (c8BmidRows (175 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (175 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_176 :
    (c8BmidRows (176 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (176 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_177 :
    (c8BmidRows (177 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (177 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_178 :
    (c8BmidRows (178 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (178 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_179 :
    (c8BmidRows (179 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (179 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_180 :
    (c8BmidRows (180 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (180 : Fin 182))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_181 :
    (c8BmidRows (181 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1)
          (occKey (c8FullFun (181 : Fin 182))))) = true := by
  decide +kernel

lemma c8RowCheckAll (i : Fin 182) :
    (c8BmidRows i).all (fun p =>
      decide (p.2 ≠ 0 ∧ p.2 =
        sumByKey (c8SparseKeys p.1) (occKey (c8FullFun i)))) = true := by
  fin_cases i
  · exact c8RowCheckAll_0
  · exact c8RowCheckAll_1
  · exact c8RowCheckAll_2
  · exact c8RowCheckAll_3
  · exact c8RowCheckAll_4
  · exact c8RowCheckAll_5
  · exact c8RowCheckAll_6
  · exact c8RowCheckAll_7
  · exact c8RowCheckAll_8
  · exact c8RowCheckAll_9
  · exact c8RowCheckAll_10
  · exact c8RowCheckAll_11
  · exact c8RowCheckAll_12
  · exact c8RowCheckAll_13
  · exact c8RowCheckAll_14
  · exact c8RowCheckAll_15
  · exact c8RowCheckAll_16
  · exact c8RowCheckAll_17
  · exact c8RowCheckAll_18
  · exact c8RowCheckAll_19
  · exact c8RowCheckAll_20
  · exact c8RowCheckAll_21
  · exact c8RowCheckAll_22
  · exact c8RowCheckAll_23
  · exact c8RowCheckAll_24
  · exact c8RowCheckAll_25
  · exact c8RowCheckAll_26
  · exact c8RowCheckAll_27
  · exact c8RowCheckAll_28
  · exact c8RowCheckAll_29
  · exact c8RowCheckAll_30
  · exact c8RowCheckAll_31
  · exact c8RowCheckAll_32
  · exact c8RowCheckAll_33
  · exact c8RowCheckAll_34
  · exact c8RowCheckAll_35
  · exact c8RowCheckAll_36
  · exact c8RowCheckAll_37
  · exact c8RowCheckAll_38
  · exact c8RowCheckAll_39
  · exact c8RowCheckAll_40
  · exact c8RowCheckAll_41
  · exact c8RowCheckAll_42
  · exact c8RowCheckAll_43
  · exact c8RowCheckAll_44
  · exact c8RowCheckAll_45
  · exact c8RowCheckAll_46
  · exact c8RowCheckAll_47
  · exact c8RowCheckAll_48
  · exact c8RowCheckAll_49
  · exact c8RowCheckAll_50
  · exact c8RowCheckAll_51
  · exact c8RowCheckAll_52
  · exact c8RowCheckAll_53
  · exact c8RowCheckAll_54
  · exact c8RowCheckAll_55
  · exact c8RowCheckAll_56
  · exact c8RowCheckAll_57
  · exact c8RowCheckAll_58
  · exact c8RowCheckAll_59
  · exact c8RowCheckAll_60
  · exact c8RowCheckAll_61
  · exact c8RowCheckAll_62
  · exact c8RowCheckAll_63
  · exact c8RowCheckAll_64
  · exact c8RowCheckAll_65
  · exact c8RowCheckAll_66
  · exact c8RowCheckAll_67
  · exact c8RowCheckAll_68
  · exact c8RowCheckAll_69
  · exact c8RowCheckAll_70
  · exact c8RowCheckAll_71
  · exact c8RowCheckAll_72
  · exact c8RowCheckAll_73
  · exact c8RowCheckAll_74
  · exact c8RowCheckAll_75
  · exact c8RowCheckAll_76
  · exact c8RowCheckAll_77
  · exact c8RowCheckAll_78
  · exact c8RowCheckAll_79
  · exact c8RowCheckAll_80
  · exact c8RowCheckAll_81
  · exact c8RowCheckAll_82
  · exact c8RowCheckAll_83
  · exact c8RowCheckAll_84
  · exact c8RowCheckAll_85
  · exact c8RowCheckAll_86
  · exact c8RowCheckAll_87
  · exact c8RowCheckAll_88
  · exact c8RowCheckAll_89
  · exact c8RowCheckAll_90
  · exact c8RowCheckAll_91
  · exact c8RowCheckAll_92
  · exact c8RowCheckAll_93
  · exact c8RowCheckAll_94
  · exact c8RowCheckAll_95
  · exact c8RowCheckAll_96
  · exact c8RowCheckAll_97
  · exact c8RowCheckAll_98
  · exact c8RowCheckAll_99
  · exact c8RowCheckAll_100
  · exact c8RowCheckAll_101
  · exact c8RowCheckAll_102
  · exact c8RowCheckAll_103
  · exact c8RowCheckAll_104
  · exact c8RowCheckAll_105
  · exact c8RowCheckAll_106
  · exact c8RowCheckAll_107
  · exact c8RowCheckAll_108
  · exact c8RowCheckAll_109
  · exact c8RowCheckAll_110
  · exact c8RowCheckAll_111
  · exact c8RowCheckAll_112
  · exact c8RowCheckAll_113
  · exact c8RowCheckAll_114
  · exact c8RowCheckAll_115
  · exact c8RowCheckAll_116
  · exact c8RowCheckAll_117
  · exact c8RowCheckAll_118
  · exact c8RowCheckAll_119
  · exact c8RowCheckAll_120
  · exact c8RowCheckAll_121
  · exact c8RowCheckAll_122
  · exact c8RowCheckAll_123
  · exact c8RowCheckAll_124
  · exact c8RowCheckAll_125
  · exact c8RowCheckAll_126
  · exact c8RowCheckAll_127
  · exact c8RowCheckAll_128
  · exact c8RowCheckAll_129
  · exact c8RowCheckAll_130
  · exact c8RowCheckAll_131
  · exact c8RowCheckAll_132
  · exact c8RowCheckAll_133
  · exact c8RowCheckAll_134
  · exact c8RowCheckAll_135
  · exact c8RowCheckAll_136
  · exact c8RowCheckAll_137
  · exact c8RowCheckAll_138
  · exact c8RowCheckAll_139
  · exact c8RowCheckAll_140
  · exact c8RowCheckAll_141
  · exact c8RowCheckAll_142
  · exact c8RowCheckAll_143
  · exact c8RowCheckAll_144
  · exact c8RowCheckAll_145
  · exact c8RowCheckAll_146
  · exact c8RowCheckAll_147
  · exact c8RowCheckAll_148
  · exact c8RowCheckAll_149
  · exact c8RowCheckAll_150
  · exact c8RowCheckAll_151
  · exact c8RowCheckAll_152
  · exact c8RowCheckAll_153
  · exact c8RowCheckAll_154
  · exact c8RowCheckAll_155
  · exact c8RowCheckAll_156
  · exact c8RowCheckAll_157
  · exact c8RowCheckAll_158
  · exact c8RowCheckAll_159
  · exact c8RowCheckAll_160
  · exact c8RowCheckAll_161
  · exact c8RowCheckAll_162
  · exact c8RowCheckAll_163
  · exact c8RowCheckAll_164
  · exact c8RowCheckAll_165
  · exact c8RowCheckAll_166
  · exact c8RowCheckAll_167
  · exact c8RowCheckAll_168
  · exact c8RowCheckAll_169
  · exact c8RowCheckAll_170
  · exact c8RowCheckAll_171
  · exact c8RowCheckAll_172
  · exact c8RowCheckAll_173
  · exact c8RowCheckAll_174
  · exact c8RowCheckAll_175
  · exact c8RowCheckAll_176
  · exact c8RowCheckAll_177
  · exact c8RowCheckAll_178
  · exact c8RowCheckAll_179
  · exact c8RowCheckAll_180
  · exact c8RowCheckAll_181

lemma c8RowEntryOK (i : Fin 182) (p : Fin 70 × ℚ)
    (hp : p ∈ c8BmidRows i) :
    p.2 ≠ 0 ∧ p.2 = sumByKey (c8SparseKeys p.1) (occKey (c8FullFun i)) :=
  of_decide_eq_true ((List.all_eq_true.mp (c8RowCheckAll i)) p hp)

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_0 :
    (c8SparseKeys (0 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (0 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_1 :
    (c8SparseKeys (1 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (1 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_2 :
    (c8SparseKeys (2 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (2 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_3 :
    (c8SparseKeys (3 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (3 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_4 :
    (c8SparseKeys (4 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (4 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_5 :
    (c8SparseKeys (5 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (5 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_6 :
    (c8SparseKeys (6 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (6 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_7 :
    (c8SparseKeys (7 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (7 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_8 :
    (c8SparseKeys (8 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (8 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_9 :
    (c8SparseKeys (9 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (9 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_10 :
    (c8SparseKeys (10 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (10 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_11 :
    (c8SparseKeys (11 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (11 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_12 :
    (c8SparseKeys (12 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (12 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_13 :
    (c8SparseKeys (13 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (13 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_14 :
    (c8SparseKeys (14 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (14 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_15 :
    (c8SparseKeys (15 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (15 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_16 :
    (c8SparseKeys (16 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (16 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_17 :
    (c8SparseKeys (17 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (17 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_18 :
    (c8SparseKeys (18 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (18 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_19 :
    (c8SparseKeys (19 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (19 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_20 :
    (c8SparseKeys (20 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (20 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_21 :
    (c8SparseKeys (21 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (21 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_22 :
    (c8SparseKeys (22 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (22 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_23 :
    (c8SparseKeys (23 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (23 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_24 :
    (c8SparseKeys (24 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (24 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_25 :
    (c8SparseKeys (25 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (25 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_26 :
    (c8SparseKeys (26 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (26 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_27 :
    (c8SparseKeys (27 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (27 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_28 :
    (c8SparseKeys (28 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (28 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_29 :
    (c8SparseKeys (29 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (29 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_30 :
    (c8SparseKeys (30 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (30 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_31 :
    (c8SparseKeys (31 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (31 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_32 :
    (c8SparseKeys (32 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (32 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_33 :
    (c8SparseKeys (33 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (33 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_34 :
    (c8SparseKeys (34 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (34 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_35 :
    (c8SparseKeys (35 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (35 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_36 :
    (c8SparseKeys (36 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (36 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_37 :
    (c8SparseKeys (37 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (37 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_38 :
    (c8SparseKeys (38 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (38 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_39 :
    (c8SparseKeys (39 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (39 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_40 :
    (c8SparseKeys (40 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (40 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_41 :
    (c8SparseKeys (41 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (41 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_42 :
    (c8SparseKeys (42 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (42 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_43 :
    (c8SparseKeys (43 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (43 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_44 :
    (c8SparseKeys (44 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (44 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_45 :
    (c8SparseKeys (45 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (45 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_46 :
    (c8SparseKeys (46 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (46 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_47 :
    (c8SparseKeys (47 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (47 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_48 :
    (c8SparseKeys (48 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (48 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_49 :
    (c8SparseKeys (49 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (49 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_50 :
    (c8SparseKeys (50 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (50 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_51 :
    (c8SparseKeys (51 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (51 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_52 :
    (c8SparseKeys (52 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (52 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_53 :
    (c8SparseKeys (53 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (53 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_54 :
    (c8SparseKeys (54 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (54 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_55 :
    (c8SparseKeys (55 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (55 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_56 :
    (c8SparseKeys (56 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (56 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_57 :
    (c8SparseKeys (57 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (57 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_58 :
    (c8SparseKeys (58 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (58 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_59 :
    (c8SparseKeys (59 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (59 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_60 :
    (c8SparseKeys (60 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (60 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_61 :
    (c8SparseKeys (61 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (61 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_62 :
    (c8SparseKeys (62 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (62 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_63 :
    (c8SparseKeys (63 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (63 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_64 :
    (c8SparseKeys (64 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (64 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_65 :
    (c8SparseKeys (65 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (65 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_66 :
    (c8SparseKeys (66 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (66 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_67 :
    (c8SparseKeys (67 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (67 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_68 :
    (c8SparseKeys (68 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (68 : Fin 70) = item.2)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_69 :
    (c8SparseKeys (69 : Fin 70)).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) (69 : Fin 70) = item.2)) = true := by
  decide +kernel

lemma c8ColCheckAll (r : Fin 70) :
    (c8SparseKeys r).all (fun item =>
      decide (occKey (c8FullFun (c8KeyIndex item.1)) = item.1) &&
      decide (item.2 = 0 ∨ rowSumList
        (c8BmidRows (c8KeyIndex item.1)) r = item.2)) = true := by
  fin_cases r
  · exact c8ColCheckAll_0
  · exact c8ColCheckAll_1
  · exact c8ColCheckAll_2
  · exact c8ColCheckAll_3
  · exact c8ColCheckAll_4
  · exact c8ColCheckAll_5
  · exact c8ColCheckAll_6
  · exact c8ColCheckAll_7
  · exact c8ColCheckAll_8
  · exact c8ColCheckAll_9
  · exact c8ColCheckAll_10
  · exact c8ColCheckAll_11
  · exact c8ColCheckAll_12
  · exact c8ColCheckAll_13
  · exact c8ColCheckAll_14
  · exact c8ColCheckAll_15
  · exact c8ColCheckAll_16
  · exact c8ColCheckAll_17
  · exact c8ColCheckAll_18
  · exact c8ColCheckAll_19
  · exact c8ColCheckAll_20
  · exact c8ColCheckAll_21
  · exact c8ColCheckAll_22
  · exact c8ColCheckAll_23
  · exact c8ColCheckAll_24
  · exact c8ColCheckAll_25
  · exact c8ColCheckAll_26
  · exact c8ColCheckAll_27
  · exact c8ColCheckAll_28
  · exact c8ColCheckAll_29
  · exact c8ColCheckAll_30
  · exact c8ColCheckAll_31
  · exact c8ColCheckAll_32
  · exact c8ColCheckAll_33
  · exact c8ColCheckAll_34
  · exact c8ColCheckAll_35
  · exact c8ColCheckAll_36
  · exact c8ColCheckAll_37
  · exact c8ColCheckAll_38
  · exact c8ColCheckAll_39
  · exact c8ColCheckAll_40
  · exact c8ColCheckAll_41
  · exact c8ColCheckAll_42
  · exact c8ColCheckAll_43
  · exact c8ColCheckAll_44
  · exact c8ColCheckAll_45
  · exact c8ColCheckAll_46
  · exact c8ColCheckAll_47
  · exact c8ColCheckAll_48
  · exact c8ColCheckAll_49
  · exact c8ColCheckAll_50
  · exact c8ColCheckAll_51
  · exact c8ColCheckAll_52
  · exact c8ColCheckAll_53
  · exact c8ColCheckAll_54
  · exact c8ColCheckAll_55
  · exact c8ColCheckAll_56
  · exact c8ColCheckAll_57
  · exact c8ColCheckAll_58
  · exact c8ColCheckAll_59
  · exact c8ColCheckAll_60
  · exact c8ColCheckAll_61
  · exact c8ColCheckAll_62
  · exact c8ColCheckAll_63
  · exact c8ColCheckAll_64
  · exact c8ColCheckAll_65
  · exact c8ColCheckAll_66
  · exact c8ColCheckAll_67
  · exact c8ColCheckAll_68
  · exact c8ColCheckAll_69

lemma c8ColEntryOK (r : Fin 70) (item : ℕ × ℚ)
    (hmem : item ∈ c8SparseKeys r) :
    occKey (c8FullFun (c8KeyIndex item.1)) = item.1 ∧
      (item.2 = 0 ∨ rowSumList (c8BmidRows (c8KeyIndex item.1)) r = item.2) := by
  have hall := (List.all_eq_true.mp (c8ColCheckAll r)) item hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall
lemma c8BmidQ_sparse (i : Fin 182) (r : Fin 70) :
    c8BmidQ i r = sumByKey (c8SparseKeys r) (occKey (c8FullFun i)) := by
  unfold c8BmidQ
  have hnd := c8RowsNodup i
  rcases rowSumList_eq_zero_or_single (c8BmidRows i) r hnd with
    hzero | ⟨p, hp, hp1, hsum⟩
  · symm
    by_contra hcol
    obtain ⟨item, hmem, hkey, hval⟩ :=
      sumByKey_ne_zero_exists (c8SparseKeys r)
        (occKey (c8FullFun i)) hcol
    have hcolok := c8ColEntryOK r item hmem
    have hidx : c8KeyIndex item.1 = i := by
      apply c8FullFun_injective
      apply occKey_inj
      rw [hcolok.1, hkey]
    rcases hcolok.2 with hz | hrow
    · exact hval hz
    · rw [hidx] at hrow
      rw [hzero] at hrow
      exact hval hrow.symm
  · rw [hsum]
    have hrowok := c8RowEntryOK i p hp
    rw [hp1] at hrowok
    exact hrowok.2
