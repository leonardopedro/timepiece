def c8BmidQ (i : Fin 182) (r : Fin 70) : ℚ :=
  rowSumList (c8BmidRows i) r

def c8ColsForKey (key : ℕ) : List (Fin 70 × ℚ) :=
  (List.finRange 70).filterMap (fun r =>
    let v := sumByKey (c8SparseKeys r) key
    if v = 0 then none else some (r, v))

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_0 :
    c8BmidRows (0 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (0 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_0 (r : Fin 70) :
    c8BmidQ (0 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (0 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_0]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (0 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_1 :
    c8BmidRows (1 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (1 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_1 (r : Fin 70) :
    c8BmidQ (1 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (1 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_1]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (1 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_2 :
    c8BmidRows (2 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (2 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_2 (r : Fin 70) :
    c8BmidQ (2 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (2 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_2]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (2 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_3 :
    c8BmidRows (3 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (3 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_3 (r : Fin 70) :
    c8BmidQ (3 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (3 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_3]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (3 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_4 :
    c8BmidRows (4 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (4 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_4 (r : Fin 70) :
    c8BmidQ (4 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (4 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_4]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (4 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_5 :
    c8BmidRows (5 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (5 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_5 (r : Fin 70) :
    c8BmidQ (5 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (5 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_5]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (5 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_6 :
    c8BmidRows (6 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (6 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_6 (r : Fin 70) :
    c8BmidQ (6 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (6 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_6]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (6 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_7 :
    c8BmidRows (7 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (7 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_7 (r : Fin 70) :
    c8BmidQ (7 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (7 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_7]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (7 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_8 :
    c8BmidRows (8 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (8 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_8 (r : Fin 70) :
    c8BmidQ (8 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (8 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_8]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (8 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_9 :
    c8BmidRows (9 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (9 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_9 (r : Fin 70) :
    c8BmidQ (9 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (9 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_9]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (9 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_10 :
    c8BmidRows (10 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (10 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_10 (r : Fin 70) :
    c8BmidQ (10 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (10 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_10]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (10 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_11 :
    c8BmidRows (11 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (11 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_11 (r : Fin 70) :
    c8BmidQ (11 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (11 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_11]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (11 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_12 :
    c8BmidRows (12 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (12 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_12 (r : Fin 70) :
    c8BmidQ (12 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (12 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_12]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (12 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_13 :
    c8BmidRows (13 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (13 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_13 (r : Fin 70) :
    c8BmidQ (13 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (13 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_13]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (13 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_14 :
    c8BmidRows (14 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (14 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_14 (r : Fin 70) :
    c8BmidQ (14 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (14 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_14]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (14 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_15 :
    c8BmidRows (15 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (15 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_15 (r : Fin 70) :
    c8BmidQ (15 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (15 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_15]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (15 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_16 :
    c8BmidRows (16 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (16 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_16 (r : Fin 70) :
    c8BmidQ (16 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (16 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_16]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (16 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_17 :
    c8BmidRows (17 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (17 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_17 (r : Fin 70) :
    c8BmidQ (17 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (17 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_17]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (17 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_18 :
    c8BmidRows (18 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (18 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_18 (r : Fin 70) :
    c8BmidQ (18 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (18 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_18]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (18 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_19 :
    c8BmidRows (19 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (19 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_19 (r : Fin 70) :
    c8BmidQ (19 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (19 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_19]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (19 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_20 :
    c8BmidRows (20 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (20 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_20 (r : Fin 70) :
    c8BmidQ (20 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (20 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_20]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (20 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_21 :
    c8BmidRows (21 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (21 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_21 (r : Fin 70) :
    c8BmidQ (21 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (21 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_21]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (21 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_22 :
    c8BmidRows (22 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (22 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_22 (r : Fin 70) :
    c8BmidQ (22 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (22 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_22]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (22 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_23 :
    c8BmidRows (23 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (23 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_23 (r : Fin 70) :
    c8BmidQ (23 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (23 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_23]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (23 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_24 :
    c8BmidRows (24 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (24 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_24 (r : Fin 70) :
    c8BmidQ (24 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (24 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_24]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (24 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_25 :
    c8BmidRows (25 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (25 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_25 (r : Fin 70) :
    c8BmidQ (25 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (25 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_25]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (25 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_26 :
    c8BmidRows (26 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (26 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_26 (r : Fin 70) :
    c8BmidQ (26 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (26 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_26]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (26 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_27 :
    c8BmidRows (27 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (27 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_27 (r : Fin 70) :
    c8BmidQ (27 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (27 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_27]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (27 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_28 :
    c8BmidRows (28 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (28 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_28 (r : Fin 70) :
    c8BmidQ (28 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (28 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_28]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (28 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_29 :
    c8BmidRows (29 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (29 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_29 (r : Fin 70) :
    c8BmidQ (29 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (29 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_29]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (29 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_30 :
    c8BmidRows (30 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (30 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_30 (r : Fin 70) :
    c8BmidQ (30 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (30 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_30]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (30 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_31 :
    c8BmidRows (31 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (31 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_31 (r : Fin 70) :
    c8BmidQ (31 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (31 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_31]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (31 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_32 :
    c8BmidRows (32 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (32 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_32 (r : Fin 70) :
    c8BmidQ (32 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (32 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_32]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (32 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_33 :
    c8BmidRows (33 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (33 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_33 (r : Fin 70) :
    c8BmidQ (33 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (33 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_33]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (33 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_34 :
    c8BmidRows (34 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (34 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_34 (r : Fin 70) :
    c8BmidQ (34 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (34 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_34]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (34 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_35 :
    c8BmidRows (35 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (35 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_35 (r : Fin 70) :
    c8BmidQ (35 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (35 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_35]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (35 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_36 :
    c8BmidRows (36 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (36 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_36 (r : Fin 70) :
    c8BmidQ (36 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (36 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_36]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (36 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_37 :
    c8BmidRows (37 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (37 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_37 (r : Fin 70) :
    c8BmidQ (37 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (37 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_37]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (37 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_38 :
    c8BmidRows (38 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (38 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_38 (r : Fin 70) :
    c8BmidQ (38 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (38 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_38]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (38 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_39 :
    c8BmidRows (39 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (39 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_39 (r : Fin 70) :
    c8BmidQ (39 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (39 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_39]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (39 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_40 :
    c8BmidRows (40 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (40 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_40 (r : Fin 70) :
    c8BmidQ (40 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (40 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_40]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (40 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_41 :
    c8BmidRows (41 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (41 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_41 (r : Fin 70) :
    c8BmidQ (41 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (41 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_41]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (41 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_42 :
    c8BmidRows (42 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (42 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_42 (r : Fin 70) :
    c8BmidQ (42 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (42 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_42]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (42 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_43 :
    c8BmidRows (43 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (43 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_43 (r : Fin 70) :
    c8BmidQ (43 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (43 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_43]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (43 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_44 :
    c8BmidRows (44 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (44 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_44 (r : Fin 70) :
    c8BmidQ (44 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (44 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_44]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (44 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_45 :
    c8BmidRows (45 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (45 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_45 (r : Fin 70) :
    c8BmidQ (45 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (45 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_45]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (45 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_46 :
    c8BmidRows (46 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (46 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_46 (r : Fin 70) :
    c8BmidQ (46 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (46 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_46]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (46 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_47 :
    c8BmidRows (47 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (47 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_47 (r : Fin 70) :
    c8BmidQ (47 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (47 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_47]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (47 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_48 :
    c8BmidRows (48 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (48 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_48 (r : Fin 70) :
    c8BmidQ (48 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (48 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_48]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (48 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_49 :
    c8BmidRows (49 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (49 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_49 (r : Fin 70) :
    c8BmidQ (49 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (49 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_49]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (49 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_50 :
    c8BmidRows (50 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (50 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_50 (r : Fin 70) :
    c8BmidQ (50 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (50 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_50]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (50 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_51 :
    c8BmidRows (51 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (51 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_51 (r : Fin 70) :
    c8BmidQ (51 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (51 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_51]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (51 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_52 :
    c8BmidRows (52 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (52 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_52 (r : Fin 70) :
    c8BmidQ (52 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (52 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_52]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (52 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_53 :
    c8BmidRows (53 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (53 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_53 (r : Fin 70) :
    c8BmidQ (53 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (53 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_53]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (53 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_54 :
    c8BmidRows (54 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (54 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_54 (r : Fin 70) :
    c8BmidQ (54 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (54 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_54]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (54 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_55 :
    c8BmidRows (55 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (55 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_55 (r : Fin 70) :
    c8BmidQ (55 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (55 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_55]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (55 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_56 :
    c8BmidRows (56 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (56 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_56 (r : Fin 70) :
    c8BmidQ (56 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (56 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_56]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (56 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_57 :
    c8BmidRows (57 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (57 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_57 (r : Fin 70) :
    c8BmidQ (57 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (57 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_57]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (57 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_58 :
    c8BmidRows (58 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (58 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_58 (r : Fin 70) :
    c8BmidQ (58 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (58 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_58]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (58 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_59 :
    c8BmidRows (59 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (59 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_59 (r : Fin 70) :
    c8BmidQ (59 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (59 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_59]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (59 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_60 :
    c8BmidRows (60 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (60 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_60 (r : Fin 70) :
    c8BmidQ (60 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (60 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_60]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (60 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_61 :
    c8BmidRows (61 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (61 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_61 (r : Fin 70) :
    c8BmidQ (61 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (61 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_61]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (61 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_62 :
    c8BmidRows (62 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (62 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_62 (r : Fin 70) :
    c8BmidQ (62 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (62 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_62]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (62 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_63 :
    c8BmidRows (63 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (63 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_63 (r : Fin 70) :
    c8BmidQ (63 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (63 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_63]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (63 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_64 :
    c8BmidRows (64 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (64 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_64 (r : Fin 70) :
    c8BmidQ (64 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (64 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_64]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (64 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_65 :
    c8BmidRows (65 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (65 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_65 (r : Fin 70) :
    c8BmidQ (65 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (65 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_65]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (65 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_66 :
    c8BmidRows (66 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (66 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_66 (r : Fin 70) :
    c8BmidQ (66 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (66 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_66]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (66 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_67 :
    c8BmidRows (67 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (67 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_67 (r : Fin 70) :
    c8BmidQ (67 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (67 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_67]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (67 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_68 :
    c8BmidRows (68 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (68 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_68 (r : Fin 70) :
    c8BmidQ (68 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (68 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_68]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (68 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_69 :
    c8BmidRows (69 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (69 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_69 (r : Fin 70) :
    c8BmidQ (69 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (69 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_69]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (69 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_70 :
    c8BmidRows (70 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (70 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_70 (r : Fin 70) :
    c8BmidQ (70 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (70 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_70]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (70 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_71 :
    c8BmidRows (71 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (71 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_71 (r : Fin 70) :
    c8BmidQ (71 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (71 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_71]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (71 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_72 :
    c8BmidRows (72 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (72 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_72 (r : Fin 70) :
    c8BmidQ (72 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (72 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_72]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (72 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_73 :
    c8BmidRows (73 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (73 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_73 (r : Fin 70) :
    c8BmidQ (73 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (73 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_73]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (73 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_74 :
    c8BmidRows (74 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (74 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_74 (r : Fin 70) :
    c8BmidQ (74 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (74 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_74]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (74 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_75 :
    c8BmidRows (75 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (75 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_75 (r : Fin 70) :
    c8BmidQ (75 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (75 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_75]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (75 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_76 :
    c8BmidRows (76 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (76 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_76 (r : Fin 70) :
    c8BmidQ (76 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (76 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_76]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (76 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_77 :
    c8BmidRows (77 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (77 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_77 (r : Fin 70) :
    c8BmidQ (77 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (77 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_77]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (77 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_78 :
    c8BmidRows (78 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (78 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_78 (r : Fin 70) :
    c8BmidQ (78 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (78 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_78]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (78 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_79 :
    c8BmidRows (79 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (79 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_79 (r : Fin 70) :
    c8BmidQ (79 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (79 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_79]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (79 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_80 :
    c8BmidRows (80 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (80 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_80 (r : Fin 70) :
    c8BmidQ (80 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (80 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_80]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (80 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_81 :
    c8BmidRows (81 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (81 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_81 (r : Fin 70) :
    c8BmidQ (81 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (81 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_81]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (81 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_82 :
    c8BmidRows (82 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (82 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_82 (r : Fin 70) :
    c8BmidQ (82 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (82 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_82]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (82 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_83 :
    c8BmidRows (83 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (83 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_83 (r : Fin 70) :
    c8BmidQ (83 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (83 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_83]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (83 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_84 :
    c8BmidRows (84 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (84 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_84 (r : Fin 70) :
    c8BmidQ (84 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (84 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_84]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (84 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_85 :
    c8BmidRows (85 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (85 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_85 (r : Fin 70) :
    c8BmidQ (85 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (85 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_85]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (85 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_86 :
    c8BmidRows (86 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (86 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_86 (r : Fin 70) :
    c8BmidQ (86 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (86 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_86]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (86 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_87 :
    c8BmidRows (87 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (87 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_87 (r : Fin 70) :
    c8BmidQ (87 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (87 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_87]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (87 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_88 :
    c8BmidRows (88 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (88 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_88 (r : Fin 70) :
    c8BmidQ (88 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (88 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_88]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (88 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_89 :
    c8BmidRows (89 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (89 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_89 (r : Fin 70) :
    c8BmidQ (89 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (89 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_89]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (89 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_90 :
    c8BmidRows (90 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (90 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_90 (r : Fin 70) :
    c8BmidQ (90 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (90 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_90]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (90 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_91 :
    c8BmidRows (91 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (91 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_91 (r : Fin 70) :
    c8BmidQ (91 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (91 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_91]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (91 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_92 :
    c8BmidRows (92 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (92 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_92 (r : Fin 70) :
    c8BmidQ (92 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (92 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_92]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (92 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_93 :
    c8BmidRows (93 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (93 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_93 (r : Fin 70) :
    c8BmidQ (93 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (93 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_93]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (93 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_94 :
    c8BmidRows (94 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (94 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_94 (r : Fin 70) :
    c8BmidQ (94 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (94 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_94]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (94 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_95 :
    c8BmidRows (95 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (95 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_95 (r : Fin 70) :
    c8BmidQ (95 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (95 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_95]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (95 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_96 :
    c8BmidRows (96 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (96 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_96 (r : Fin 70) :
    c8BmidQ (96 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (96 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_96]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (96 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_97 :
    c8BmidRows (97 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (97 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_97 (r : Fin 70) :
    c8BmidQ (97 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (97 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_97]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (97 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_98 :
    c8BmidRows (98 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (98 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_98 (r : Fin 70) :
    c8BmidQ (98 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (98 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_98]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (98 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_99 :
    c8BmidRows (99 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (99 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_99 (r : Fin 70) :
    c8BmidQ (99 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (99 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_99]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (99 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_100 :
    c8BmidRows (100 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (100 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_100 (r : Fin 70) :
    c8BmidQ (100 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (100 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_100]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (100 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_101 :
    c8BmidRows (101 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (101 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_101 (r : Fin 70) :
    c8BmidQ (101 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (101 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_101]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (101 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_102 :
    c8BmidRows (102 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (102 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_102 (r : Fin 70) :
    c8BmidQ (102 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (102 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_102]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (102 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_103 :
    c8BmidRows (103 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (103 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_103 (r : Fin 70) :
    c8BmidQ (103 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (103 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_103]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (103 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_104 :
    c8BmidRows (104 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (104 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_104 (r : Fin 70) :
    c8BmidQ (104 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (104 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_104]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (104 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_105 :
    c8BmidRows (105 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (105 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_105 (r : Fin 70) :
    c8BmidQ (105 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (105 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_105]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (105 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_106 :
    c8BmidRows (106 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (106 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_106 (r : Fin 70) :
    c8BmidQ (106 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (106 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_106]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (106 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_107 :
    c8BmidRows (107 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (107 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_107 (r : Fin 70) :
    c8BmidQ (107 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (107 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_107]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (107 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_108 :
    c8BmidRows (108 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (108 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_108 (r : Fin 70) :
    c8BmidQ (108 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (108 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_108]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (108 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_109 :
    c8BmidRows (109 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (109 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_109 (r : Fin 70) :
    c8BmidQ (109 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (109 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_109]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (109 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_110 :
    c8BmidRows (110 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (110 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_110 (r : Fin 70) :
    c8BmidQ (110 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (110 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_110]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (110 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_111 :
    c8BmidRows (111 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (111 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_111 (r : Fin 70) :
    c8BmidQ (111 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (111 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_111]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (111 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_112 :
    c8BmidRows (112 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (112 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_112 (r : Fin 70) :
    c8BmidQ (112 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (112 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_112]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (112 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_113 :
    c8BmidRows (113 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (113 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_113 (r : Fin 70) :
    c8BmidQ (113 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (113 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_113]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (113 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_114 :
    c8BmidRows (114 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (114 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_114 (r : Fin 70) :
    c8BmidQ (114 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (114 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_114]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (114 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_115 :
    c8BmidRows (115 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (115 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_115 (r : Fin 70) :
    c8BmidQ (115 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (115 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_115]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (115 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_116 :
    c8BmidRows (116 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (116 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_116 (r : Fin 70) :
    c8BmidQ (116 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (116 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_116]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (116 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_117 :
    c8BmidRows (117 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (117 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_117 (r : Fin 70) :
    c8BmidQ (117 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (117 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_117]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (117 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_118 :
    c8BmidRows (118 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (118 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_118 (r : Fin 70) :
    c8BmidQ (118 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (118 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_118]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (118 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_119 :
    c8BmidRows (119 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (119 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_119 (r : Fin 70) :
    c8BmidQ (119 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (119 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_119]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (119 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_120 :
    c8BmidRows (120 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (120 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_120 (r : Fin 70) :
    c8BmidQ (120 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (120 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_120]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (120 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_121 :
    c8BmidRows (121 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (121 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_121 (r : Fin 70) :
    c8BmidQ (121 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (121 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_121]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (121 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_122 :
    c8BmidRows (122 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (122 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_122 (r : Fin 70) :
    c8BmidQ (122 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (122 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_122]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (122 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_123 :
    c8BmidRows (123 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (123 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_123 (r : Fin 70) :
    c8BmidQ (123 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (123 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_123]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (123 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_124 :
    c8BmidRows (124 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (124 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_124 (r : Fin 70) :
    c8BmidQ (124 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (124 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_124]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (124 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_125 :
    c8BmidRows (125 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (125 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_125 (r : Fin 70) :
    c8BmidQ (125 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (125 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_125]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (125 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_126 :
    c8BmidRows (126 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (126 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_126 (r : Fin 70) :
    c8BmidQ (126 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (126 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_126]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (126 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_127 :
    c8BmidRows (127 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (127 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_127 (r : Fin 70) :
    c8BmidQ (127 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (127 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_127]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (127 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_128 :
    c8BmidRows (128 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (128 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_128 (r : Fin 70) :
    c8BmidQ (128 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (128 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_128]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (128 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_129 :
    c8BmidRows (129 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (129 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_129 (r : Fin 70) :
    c8BmidQ (129 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (129 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_129]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (129 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_130 :
    c8BmidRows (130 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (130 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_130 (r : Fin 70) :
    c8BmidQ (130 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (130 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_130]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (130 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_131 :
    c8BmidRows (131 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (131 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_131 (r : Fin 70) :
    c8BmidQ (131 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (131 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_131]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (131 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_132 :
    c8BmidRows (132 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (132 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_132 (r : Fin 70) :
    c8BmidQ (132 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (132 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_132]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (132 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_133 :
    c8BmidRows (133 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (133 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_133 (r : Fin 70) :
    c8BmidQ (133 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (133 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_133]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (133 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_134 :
    c8BmidRows (134 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (134 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_134 (r : Fin 70) :
    c8BmidQ (134 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (134 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_134]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (134 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_135 :
    c8BmidRows (135 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (135 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_135 (r : Fin 70) :
    c8BmidQ (135 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (135 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_135]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (135 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_136 :
    c8BmidRows (136 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (136 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_136 (r : Fin 70) :
    c8BmidQ (136 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (136 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_136]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (136 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_137 :
    c8BmidRows (137 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (137 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_137 (r : Fin 70) :
    c8BmidQ (137 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (137 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_137]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (137 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_138 :
    c8BmidRows (138 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (138 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_138 (r : Fin 70) :
    c8BmidQ (138 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (138 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_138]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (138 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_139 :
    c8BmidRows (139 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (139 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_139 (r : Fin 70) :
    c8BmidQ (139 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (139 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_139]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (139 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_140 :
    c8BmidRows (140 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (140 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_140 (r : Fin 70) :
    c8BmidQ (140 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (140 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_140]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (140 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_141 :
    c8BmidRows (141 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (141 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_141 (r : Fin 70) :
    c8BmidQ (141 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (141 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_141]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (141 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_142 :
    c8BmidRows (142 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (142 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_142 (r : Fin 70) :
    c8BmidQ (142 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (142 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_142]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (142 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_143 :
    c8BmidRows (143 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (143 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_143 (r : Fin 70) :
    c8BmidQ (143 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (143 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_143]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (143 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_144 :
    c8BmidRows (144 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (144 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_144 (r : Fin 70) :
    c8BmidQ (144 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (144 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_144]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (144 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_145 :
    c8BmidRows (145 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (145 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_145 (r : Fin 70) :
    c8BmidQ (145 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (145 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_145]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (145 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_146 :
    c8BmidRows (146 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (146 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_146 (r : Fin 70) :
    c8BmidQ (146 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (146 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_146]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (146 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_147 :
    c8BmidRows (147 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (147 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_147 (r : Fin 70) :
    c8BmidQ (147 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (147 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_147]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (147 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_148 :
    c8BmidRows (148 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (148 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_148 (r : Fin 70) :
    c8BmidQ (148 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (148 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_148]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (148 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_149 :
    c8BmidRows (149 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (149 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_149 (r : Fin 70) :
    c8BmidQ (149 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (149 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_149]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (149 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_150 :
    c8BmidRows (150 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (150 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_150 (r : Fin 70) :
    c8BmidQ (150 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (150 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_150]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (150 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_151 :
    c8BmidRows (151 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (151 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_151 (r : Fin 70) :
    c8BmidQ (151 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (151 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_151]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (151 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_152 :
    c8BmidRows (152 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (152 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_152 (r : Fin 70) :
    c8BmidQ (152 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (152 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_152]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (152 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_153 :
    c8BmidRows (153 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (153 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_153 (r : Fin 70) :
    c8BmidQ (153 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (153 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_153]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (153 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_154 :
    c8BmidRows (154 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (154 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_154 (r : Fin 70) :
    c8BmidQ (154 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (154 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_154]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (154 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_155 :
    c8BmidRows (155 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (155 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_155 (r : Fin 70) :
    c8BmidQ (155 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (155 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_155]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (155 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_156 :
    c8BmidRows (156 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (156 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_156 (r : Fin 70) :
    c8BmidQ (156 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (156 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_156]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (156 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_157 :
    c8BmidRows (157 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (157 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_157 (r : Fin 70) :
    c8BmidQ (157 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (157 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_157]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (157 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_158 :
    c8BmidRows (158 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (158 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_158 (r : Fin 70) :
    c8BmidQ (158 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (158 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_158]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (158 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_159 :
    c8BmidRows (159 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (159 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_159 (r : Fin 70) :
    c8BmidQ (159 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (159 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_159]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (159 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_160 :
    c8BmidRows (160 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (160 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_160 (r : Fin 70) :
    c8BmidQ (160 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (160 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_160]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (160 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_161 :
    c8BmidRows (161 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (161 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_161 (r : Fin 70) :
    c8BmidQ (161 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (161 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_161]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (161 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_162 :
    c8BmidRows (162 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (162 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_162 (r : Fin 70) :
    c8BmidQ (162 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (162 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_162]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (162 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_163 :
    c8BmidRows (163 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (163 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_163 (r : Fin 70) :
    c8BmidQ (163 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (163 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_163]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (163 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_164 :
    c8BmidRows (164 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (164 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_164 (r : Fin 70) :
    c8BmidQ (164 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (164 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_164]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (164 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_165 :
    c8BmidRows (165 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (165 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_165 (r : Fin 70) :
    c8BmidQ (165 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (165 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_165]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (165 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_166 :
    c8BmidRows (166 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (166 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_166 (r : Fin 70) :
    c8BmidQ (166 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (166 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_166]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (166 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_167 :
    c8BmidRows (167 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (167 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_167 (r : Fin 70) :
    c8BmidQ (167 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (167 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_167]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (167 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_168 :
    c8BmidRows (168 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (168 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_168 (r : Fin 70) :
    c8BmidQ (168 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (168 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_168]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (168 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_169 :
    c8BmidRows (169 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (169 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_169 (r : Fin 70) :
    c8BmidQ (169 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (169 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_169]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (169 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_170 :
    c8BmidRows (170 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (170 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_170 (r : Fin 70) :
    c8BmidQ (170 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (170 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_170]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (170 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_171 :
    c8BmidRows (171 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (171 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_171 (r : Fin 70) :
    c8BmidQ (171 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (171 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_171]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (171 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_172 :
    c8BmidRows (172 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (172 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_172 (r : Fin 70) :
    c8BmidQ (172 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (172 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_172]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (172 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_173 :
    c8BmidRows (173 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (173 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_173 (r : Fin 70) :
    c8BmidQ (173 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (173 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_173]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (173 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_174 :
    c8BmidRows (174 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (174 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_174 (r : Fin 70) :
    c8BmidQ (174 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (174 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_174]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (174 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_175 :
    c8BmidRows (175 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (175 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_175 (r : Fin 70) :
    c8BmidQ (175 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (175 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_175]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (175 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_176 :
    c8BmidRows (176 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (176 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_176 (r : Fin 70) :
    c8BmidQ (176 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (176 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_176]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (176 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_177 :
    c8BmidRows (177 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (177 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_177 (r : Fin 70) :
    c8BmidQ (177 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (177 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_177]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (177 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_178 :
    c8BmidRows (178 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (178 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_178 (r : Fin 70) :
    c8BmidQ (178 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (178 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_178]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (178 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_179 :
    c8BmidRows (179 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (179 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_179 (r : Fin 70) :
    c8BmidQ (179 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (179 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_179]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (179 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_180 :
    c8BmidRows (180 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (180 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_180 (r : Fin 70) :
    c8BmidQ (180 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (180 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_180]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (180 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8BmidRowEq_181 :
    c8BmidRows (181 : Fin 182) =
      c8ColsForKey (occKey (c8FullFun (181 : Fin 182))) := by
  decide +kernel

lemma c8BmidQ_sparse_181 (r : Fin 70) :
    c8BmidQ (181 : Fin 182) r =
      sumByKey (c8SparseKeys r) (occKey (c8FullFun (181 : Fin 182))) := by
  rw [c8BmidQ, c8BmidRowEq_181]
  exact rowSumList_colsForKey_of_mem (List.finRange 70)
    (fun r => sumByKey (c8SparseKeys r) (occKey (c8FullFun (181 : Fin 182))))
    (List.nodup_finRange 70) r (List.mem_finRange r)

lemma c8BmidQ_sparse (i : Fin 182) (r : Fin 70) :
    c8BmidQ i r = sumByKey (c8SparseKeys r) (occKey (c8FullFun i)) := by
  fin_cases i
  · exact c8BmidQ_sparse_0 r
  · exact c8BmidQ_sparse_1 r
  · exact c8BmidQ_sparse_2 r
  · exact c8BmidQ_sparse_3 r
  · exact c8BmidQ_sparse_4 r
  · exact c8BmidQ_sparse_5 r
  · exact c8BmidQ_sparse_6 r
  · exact c8BmidQ_sparse_7 r
  · exact c8BmidQ_sparse_8 r
  · exact c8BmidQ_sparse_9 r
  · exact c8BmidQ_sparse_10 r
  · exact c8BmidQ_sparse_11 r
  · exact c8BmidQ_sparse_12 r
  · exact c8BmidQ_sparse_13 r
  · exact c8BmidQ_sparse_14 r
  · exact c8BmidQ_sparse_15 r
  · exact c8BmidQ_sparse_16 r
  · exact c8BmidQ_sparse_17 r
  · exact c8BmidQ_sparse_18 r
  · exact c8BmidQ_sparse_19 r
  · exact c8BmidQ_sparse_20 r
  · exact c8BmidQ_sparse_21 r
  · exact c8BmidQ_sparse_22 r
  · exact c8BmidQ_sparse_23 r
  · exact c8BmidQ_sparse_24 r
  · exact c8BmidQ_sparse_25 r
  · exact c8BmidQ_sparse_26 r
  · exact c8BmidQ_sparse_27 r
  · exact c8BmidQ_sparse_28 r
  · exact c8BmidQ_sparse_29 r
  · exact c8BmidQ_sparse_30 r
  · exact c8BmidQ_sparse_31 r
  · exact c8BmidQ_sparse_32 r
  · exact c8BmidQ_sparse_33 r
  · exact c8BmidQ_sparse_34 r
  · exact c8BmidQ_sparse_35 r
  · exact c8BmidQ_sparse_36 r
  · exact c8BmidQ_sparse_37 r
  · exact c8BmidQ_sparse_38 r
  · exact c8BmidQ_sparse_39 r
  · exact c8BmidQ_sparse_40 r
  · exact c8BmidQ_sparse_41 r
  · exact c8BmidQ_sparse_42 r
  · exact c8BmidQ_sparse_43 r
  · exact c8BmidQ_sparse_44 r
  · exact c8BmidQ_sparse_45 r
  · exact c8BmidQ_sparse_46 r
  · exact c8BmidQ_sparse_47 r
  · exact c8BmidQ_sparse_48 r
  · exact c8BmidQ_sparse_49 r
  · exact c8BmidQ_sparse_50 r
  · exact c8BmidQ_sparse_51 r
  · exact c8BmidQ_sparse_52 r
  · exact c8BmidQ_sparse_53 r
  · exact c8BmidQ_sparse_54 r
  · exact c8BmidQ_sparse_55 r
  · exact c8BmidQ_sparse_56 r
  · exact c8BmidQ_sparse_57 r
  · exact c8BmidQ_sparse_58 r
  · exact c8BmidQ_sparse_59 r
  · exact c8BmidQ_sparse_60 r
  · exact c8BmidQ_sparse_61 r
  · exact c8BmidQ_sparse_62 r
  · exact c8BmidQ_sparse_63 r
  · exact c8BmidQ_sparse_64 r
  · exact c8BmidQ_sparse_65 r
  · exact c8BmidQ_sparse_66 r
  · exact c8BmidQ_sparse_67 r
  · exact c8BmidQ_sparse_68 r
  · exact c8BmidQ_sparse_69 r
  · exact c8BmidQ_sparse_70 r
  · exact c8BmidQ_sparse_71 r
  · exact c8BmidQ_sparse_72 r
  · exact c8BmidQ_sparse_73 r
  · exact c8BmidQ_sparse_74 r
  · exact c8BmidQ_sparse_75 r
  · exact c8BmidQ_sparse_76 r
  · exact c8BmidQ_sparse_77 r
  · exact c8BmidQ_sparse_78 r
  · exact c8BmidQ_sparse_79 r
  · exact c8BmidQ_sparse_80 r
  · exact c8BmidQ_sparse_81 r
  · exact c8BmidQ_sparse_82 r
  · exact c8BmidQ_sparse_83 r
  · exact c8BmidQ_sparse_84 r
  · exact c8BmidQ_sparse_85 r
  · exact c8BmidQ_sparse_86 r
  · exact c8BmidQ_sparse_87 r
  · exact c8BmidQ_sparse_88 r
  · exact c8BmidQ_sparse_89 r
  · exact c8BmidQ_sparse_90 r
  · exact c8BmidQ_sparse_91 r
  · exact c8BmidQ_sparse_92 r
  · exact c8BmidQ_sparse_93 r
  · exact c8BmidQ_sparse_94 r
  · exact c8BmidQ_sparse_95 r
  · exact c8BmidQ_sparse_96 r
  · exact c8BmidQ_sparse_97 r
  · exact c8BmidQ_sparse_98 r
  · exact c8BmidQ_sparse_99 r
  · exact c8BmidQ_sparse_100 r
  · exact c8BmidQ_sparse_101 r
  · exact c8BmidQ_sparse_102 r
  · exact c8BmidQ_sparse_103 r
  · exact c8BmidQ_sparse_104 r
  · exact c8BmidQ_sparse_105 r
  · exact c8BmidQ_sparse_106 r
  · exact c8BmidQ_sparse_107 r
  · exact c8BmidQ_sparse_108 r
  · exact c8BmidQ_sparse_109 r
  · exact c8BmidQ_sparse_110 r
  · exact c8BmidQ_sparse_111 r
  · exact c8BmidQ_sparse_112 r
  · exact c8BmidQ_sparse_113 r
  · exact c8BmidQ_sparse_114 r
  · exact c8BmidQ_sparse_115 r
  · exact c8BmidQ_sparse_116 r
  · exact c8BmidQ_sparse_117 r
  · exact c8BmidQ_sparse_118 r
  · exact c8BmidQ_sparse_119 r
  · exact c8BmidQ_sparse_120 r
  · exact c8BmidQ_sparse_121 r
  · exact c8BmidQ_sparse_122 r
  · exact c8BmidQ_sparse_123 r
  · exact c8BmidQ_sparse_124 r
  · exact c8BmidQ_sparse_125 r
  · exact c8BmidQ_sparse_126 r
  · exact c8BmidQ_sparse_127 r
  · exact c8BmidQ_sparse_128 r
  · exact c8BmidQ_sparse_129 r
  · exact c8BmidQ_sparse_130 r
  · exact c8BmidQ_sparse_131 r
  · exact c8BmidQ_sparse_132 r
  · exact c8BmidQ_sparse_133 r
  · exact c8BmidQ_sparse_134 r
  · exact c8BmidQ_sparse_135 r
  · exact c8BmidQ_sparse_136 r
  · exact c8BmidQ_sparse_137 r
  · exact c8BmidQ_sparse_138 r
  · exact c8BmidQ_sparse_139 r
  · exact c8BmidQ_sparse_140 r
  · exact c8BmidQ_sparse_141 r
  · exact c8BmidQ_sparse_142 r
  · exact c8BmidQ_sparse_143 r
  · exact c8BmidQ_sparse_144 r
  · exact c8BmidQ_sparse_145 r
  · exact c8BmidQ_sparse_146 r
  · exact c8BmidQ_sparse_147 r
  · exact c8BmidQ_sparse_148 r
  · exact c8BmidQ_sparse_149 r
  · exact c8BmidQ_sparse_150 r
  · exact c8BmidQ_sparse_151 r
  · exact c8BmidQ_sparse_152 r
  · exact c8BmidQ_sparse_153 r
  · exact c8BmidQ_sparse_154 r
  · exact c8BmidQ_sparse_155 r
  · exact c8BmidQ_sparse_156 r
  · exact c8BmidQ_sparse_157 r
  · exact c8BmidQ_sparse_158 r
  · exact c8BmidQ_sparse_159 r
  · exact c8BmidQ_sparse_160 r
  · exact c8BmidQ_sparse_161 r
  · exact c8BmidQ_sparse_162 r
  · exact c8BmidQ_sparse_163 r
  · exact c8BmidQ_sparse_164 r
  · exact c8BmidQ_sparse_165 r
  · exact c8BmidQ_sparse_166 r
  · exact c8BmidQ_sparse_167 r
  · exact c8BmidQ_sparse_168 r
  · exact c8BmidQ_sparse_169 r
  · exact c8BmidQ_sparse_170 r
  · exact c8BmidQ_sparse_171 r
  · exact c8BmidQ_sparse_172 r
  · exact c8BmidQ_sparse_173 r
  · exact c8BmidQ_sparse_174 r
  · exact c8BmidQ_sparse_175 r
  · exact c8BmidQ_sparse_176 r
  · exact c8BmidQ_sparse_177 r
  · exact c8BmidQ_sparse_178 r
  · exact c8BmidQ_sparse_179 r
  · exact c8BmidQ_sparse_180 r
  · exact c8BmidQ_sparse_181 r
