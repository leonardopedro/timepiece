import BookProof.Phi4.ChapterScalarPairedSqrtTree

/-! Balanced search tree for the 210 support row indices. -/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4

def pairedSupportIndexList : List ℕ :=
  (List.finRange 210).map
    (fun r => (BookProof.Phi4.PairedResponseSupport.pairedSupportRows r : ℕ))

def pairedSupportTree : NatKeyTree :=
  (NatKeyTree.node 243 (NatKeyTree.node 114 (NatKeyTree.node 48 (NatKeyTree.node 24
    (NatKeyTree.node 6 (NatKeyTree.node 3 (NatKeyTree.node 1 (NatKeyTree.node 0 NatKeyTree.leaf
    NatKeyTree.leaf) (NatKeyTree.node 2 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 5
    (NatKeyTree.node 4 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 14
    (NatKeyTree.node 10 (NatKeyTree.node 9 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 11
    NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 18 (NatKeyTree.node 15 NatKeyTree.leaf
    NatKeyTree.leaf) NatKeyTree.leaf))) (NatKeyTree.node 33 (NatKeyTree.node 30 (NatKeyTree.node
    26 (NatKeyTree.node 25 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 27 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 32 (NatKeyTree.node 31 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf)) (NatKeyTree.node 40 (NatKeyTree.node 37 (NatKeyTree.node 36
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 47 (NatKeyTree.node 46
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))) (NatKeyTree.node 88 (NatKeyTree.node 66
    (NatKeyTree.node 56 (NatKeyTree.node 52 (NatKeyTree.node 51 NatKeyTree.leaf NatKeyTree.leaf)
    (NatKeyTree.node 53 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 63 (NatKeyTree.node
    62 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 76 (NatKeyTree.node
    73 (NatKeyTree.node 67 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 87
    (NatKeyTree.node 86 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf))) (NatKeyTree.node 99
    (NatKeyTree.node 94 (NatKeyTree.node 90 (NatKeyTree.node 89 NatKeyTree.leaf NatKeyTree.leaf)
    (NatKeyTree.node 93 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 96 (NatKeyTree.node
    95 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 104 (NatKeyTree.node
    101 (NatKeyTree.node 100 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node
    108 (NatKeyTree.node 105 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))))
    (NatKeyTree.node 179 (NatKeyTree.node 139 (NatKeyTree.node 123 (NatKeyTree.node 118
    (NatKeyTree.node 116 (NatKeyTree.node 115 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node
    117 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 122 (NatKeyTree.node 121
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 129 (NatKeyTree.node 125
    (NatKeyTree.node 124 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 128 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 138 (NatKeyTree.node 132 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf))) (NatKeyTree.node 155 (NatKeyTree.node 145 (NatKeyTree.node 143
    (NatKeyTree.node 140 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 144 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 154 (NatKeyTree.node 148 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf)) (NatKeyTree.node 165 (NatKeyTree.node 159 (NatKeyTree.node 158
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 178 (NatKeyTree.node 168
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))) (NatKeyTree.node 205 (NatKeyTree.node
    190 (NatKeyTree.node 185 (NatKeyTree.node 181 (NatKeyTree.node 180 NatKeyTree.leaf
    NatKeyTree.leaf) (NatKeyTree.node 184 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 189
    (NatKeyTree.node 186 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 200
    (NatKeyTree.node 199 (NatKeyTree.node 193 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)
    (NatKeyTree.node 202 (NatKeyTree.node 201 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf))) (NatKeyTree.node 221 (NatKeyTree.node 211 (NatKeyTree.node 207
    (NatKeyTree.node 206 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 208 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 218 (NatKeyTree.node 217 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf)) (NatKeyTree.node 231 (NatKeyTree.node 228 (NatKeyTree.node 222
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 242 (NatKeyTree.node 241
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))))) (NatKeyTree.node 372 (NatKeyTree.node
    336 (NatKeyTree.node 286 (NatKeyTree.node 261 (NatKeyTree.node 256 (NatKeyTree.node 247
    (NatKeyTree.node 246 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 250 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 258 (NatKeyTree.node 257 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf)) (NatKeyTree.node 272 (NatKeyTree.node 263 (NatKeyTree.node 262
    NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 269 NatKeyTree.leaf NatKeyTree.leaf))
    (NatKeyTree.node 283 (NatKeyTree.node 282 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf))) (NatKeyTree.node 316 (NatKeyTree.node 297 (NatKeyTree.node 293
    (NatKeyTree.node 292 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 296 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 313 (NatKeyTree.node 307 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf)) (NatKeyTree.node 333 (NatKeyTree.node 332 (NatKeyTree.node 331
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 335 (NatKeyTree.node 334
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))) (NatKeyTree.node 355 (NatKeyTree.node
    345 (NatKeyTree.node 341 (NatKeyTree.node 339 (NatKeyTree.node 338 NatKeyTree.leaf
    NatKeyTree.leaf) (NatKeyTree.node 340 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 344
    (NatKeyTree.node 343 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 350
    (NatKeyTree.node 348 (NatKeyTree.node 347 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)
    (NatKeyTree.node 354 (NatKeyTree.node 353 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf))) (NatKeyTree.node 363 (NatKeyTree.node 360 (NatKeyTree.node 357
    (NatKeyTree.node 356 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 359 NatKeyTree.leaf
    NatKeyTree.leaf)) (NatKeyTree.node 362 (NatKeyTree.node 361 NatKeyTree.leaf NatKeyTree.leaf)
    NatKeyTree.leaf)) (NatKeyTree.node 367 (NatKeyTree.node 366 (NatKeyTree.node 365
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 370 (NatKeyTree.node 369
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf))))) (NatKeyTree.node 416 (NatKeyTree.node
    392 (NatKeyTree.node 382 (NatKeyTree.node 378 (NatKeyTree.node 376 (NatKeyTree.node 375
    NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 377 NatKeyTree.leaf NatKeyTree.leaf))
    (NatKeyTree.node 381 (NatKeyTree.node 380 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf))
    (NatKeyTree.node 386 (NatKeyTree.node 385 (NatKeyTree.node 383 NatKeyTree.leaf
    NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 391 (NatKeyTree.node 388 NatKeyTree.leaf
    NatKeyTree.leaf) NatKeyTree.leaf))) (NatKeyTree.node 403 (NatKeyTree.node 397
    (NatKeyTree.node 395 (NatKeyTree.node 393 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node
    396 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 402 (NatKeyTree.node 399
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 409 (NatKeyTree.node 406
    (NatKeyTree.node 405 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 415
    (NatKeyTree.node 411 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))) (NatKeyTree.node
    431 (NatKeyTree.node 424 (NatKeyTree.node 420 (NatKeyTree.node 418 (NatKeyTree.node 417
    NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node 419 NatKeyTree.leaf NatKeyTree.leaf))
    (NatKeyTree.node 423 (NatKeyTree.node 422 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf))
    (NatKeyTree.node 428 (NatKeyTree.node 426 (NatKeyTree.node 425 NatKeyTree.leaf
    NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 430 (NatKeyTree.node 429 NatKeyTree.leaf
    NatKeyTree.leaf) NatKeyTree.leaf))) (NatKeyTree.node 443 (NatKeyTree.node 437
    (NatKeyTree.node 434 (NatKeyTree.node 433 NatKeyTree.leaf NatKeyTree.leaf) (NatKeyTree.node
    435 NatKeyTree.leaf NatKeyTree.leaf)) (NatKeyTree.node 440 (NatKeyTree.node 438
    NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)) (NatKeyTree.node 446 (NatKeyTree.node 445
    (NatKeyTree.node 444 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf) (NatKeyTree.node 448
    (NatKeyTree.node 447 NatKeyTree.leaf NatKeyTree.leaf) NatKeyTree.leaf)))))))

lemma pairedSupportTree_subset :
    pairedSupportTree.toList.all (fun k => pairedSupportIndexList.elem k) = true := by
  decide +kernel

lemma pairedSupportTree_mem_exists {i : ℕ} (h : pairedSupportTree.mem i = true) :
    ∃ r : Fin 210, (BookProof.Phi4.PairedResponseSupport.pairedSupportRows r : ℕ) = i := by
  have hmem := NatKeyTree.mem_sound h
  have hlist : i ∈ pairedSupportIndexList :=
    List.mem_of_elem_eq_true
      (List.all_eq_true.mp pairedSupportTree_subset i hmem)
  rw [pairedSupportIndexList, List.mem_map] at hlist
  obtain ⟨r, _, hr⟩ := hlist
  exact ⟨r, hr⟩

lemma pairedSupportTree_mem_support (r : Fin 210) :
    pairedSupportTree.mem
      (BookProof.Phi4.PairedResponseSupport.pairedSupportRows r : ℕ) = true := by
  revert r
  decide +kernel

end BookProof.Phi4.PairedAction
