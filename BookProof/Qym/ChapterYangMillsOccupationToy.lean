import BookProof.Toolbox.ChapterTensorPowerOnb
import BookProof.ChapterPermutationSectorEsa

/-!
# The occupation description of the symmetric sector, in the two-dimensional toy case

The QYM chain builds the `n`-particle sector as the symmetric part of the nested tensor power
`Hs^{⊗n}` (`BookProof.PermSector.bosonicProj`), while the occupancy description of Fock space
uses `ℓ²` of the occupation numbers.  Passing between them needs two things: an orthonormal
basis of `Hs^{⊗n}` indexed by label families (`BookProof.TensorOnb.powOnb`), and the statement
that the symmetric sector is spanned by the *orbit sums* of that basis over each occupation.

This module proves that in the toy case of a **two-dimensional one-particle space**, where the
combinatorics is that of binary strings:

* `occ f` — the number of positions carrying the label `0`;
* `fiber n k` — the binary strings of length `n` with `occ = k`;
* `card_fiber` — `#fiber n k = Nat.choose n k`, via the bijection with `k`-element subsets;
* `orbitSum n k` — the sum of the `k`-th fibre of basis tensors;
* `inner_orbitSum` — the orbit sums are orthogonal with squared norms `Nat.choose n k`;
* `mem_sector_orbitSum` — every orbit sum is a symmetric tensor;
* admissible permutations move a string to any other string with the same `occ`
  (`exists_perm_comp`), which is what makes the orbit sums span the whole sector
  (`mem_span_orbitSum`, with `coeff_comp` showing the coefficients are orbit-invariant);
* `occVec`, `inner_occVec`, `orthonormal_occVec`, `span_occVec` — the normalised orbit sums
  `(1/√(n.choose k)) • orbitSum n k` are orthonormal and span the sector;
* **`sectorOnb`** — those normalised orbit sums as an orthonormal basis of the sector;
* **`sectorIsometry`** — the resulting identification
  `EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ sector`, i.e. `ℓ²` of the `n + 1` occupation numbers
  `(k, n - k)`.

## Honest boundary

This is the toy model only: the one-particle space is two-dimensional and the basis is
explicit.  The `99`-mode QYM space has no orthonormal basis, so the same route cannot be
instantiated there; the general statement needed by the QYM chain is recorded as open in the
header of `BookProof.Qym.ChapterYangMillsFockSymmetric`.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.OccupationToy

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.PermSector BookProof.TensorOnb
open BookProof.ReducedEsa

noncomputable section

universe u

/-- The number of positions of a binary string that carry the label `0`. -/
def occ {n : ℕ} (f : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => f i = 0).card

/-- The binary strings of length `n` with exactly `k` zeroes. -/
def fiber (n k : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter fun f => occ f = k

/-- The zero set of a binary string. -/
def zeroSet {n : ℕ} (f : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i = 0

/-- The binary string that is `0` on a subset and `1` off it. -/
def ofFinset {n : ℕ} (s : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i => if i ∈ s then 0 else 1

theorem occ_comp {n : ℕ} (f : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    occ (f ∘ σ) = occ f := by
  unfold occ
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    exact σ.injective hij
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

theorem mem_fiber_comp {n k : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin 2) :
    f ∘ σ ∈ fiber n k ↔ f ∈ fiber n k := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, occ_comp]

theorem zeroSet_ofFinset {n : ℕ} (s : Finset (Fin n)) : zeroSet (ofFinset s) = s := by
  classical
  ext i
  simp only [zeroSet, ofFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ s <;> simp [hi]

theorem occ_ofFinset {n : ℕ} (s : Finset (Fin n)) : occ (ofFinset s) = s.card := by
  simpa [occ] using congrArg Finset.card (zeroSet_ofFinset s)

theorem ofFinset_zeroSet {n : ℕ} (f : Fin n → Fin 2) : ofFinset (zeroSet f) = f := by
  classical
  funext i
  simp only [ofFinset, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : f i = 0
  · simp [hi]
  · have h1 : f i = 1 := by
      have : (f i).val < 2 := (f i).isLt
      have : f i = 0 ∨ f i = 1 := by
        rcases f i with ⟨v, hv⟩
        interval_cases v
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact this.resolve_left hi
    simp only [hi, if_false]
    exact h1.symm

/-- The bijection between binary strings with `k` zeroes and `k`-element subsets. -/
def fiberEquiv (n k : ℕ) :
    {f : Fin n → Fin 2 // occ f = k} ≃ {s : Finset (Fin n) // s.card = k} where
  toFun f := ⟨zeroSet f.1, by rw [← occ_ofFinset, ofFinset_zeroSet]; exact f.2⟩
  invFun s := ⟨ofFinset s.1, by rw [occ_ofFinset]; exact s.2⟩
  left_inv f := by
    apply Subtype.ext
    exact ofFinset_zeroSet f.1
  right_inv s := by
    apply Subtype.ext
    exact zeroSet_ofFinset s.1

/-- **The number of binary strings with `k` zeroes is `Nat.choose n k`.** -/
theorem card_fiber (n k : ℕ) : (fiber n k).card = Nat.choose n k := by
  classical
  have h1 : Fintype.card {f : Fin n → Fin 2 // occ f = k} = (fiber n k).card :=
    Fintype.card_ofFinset (p := {f : Fin n → Fin 2 | occ f = k}) (fiber n k)
      (fun x => by simp [fiber])
  have h2 : Fintype.card {f : Fin n → Fin 2 // occ f = k}
      = Fintype.card {s : Finset (Fin n) // s.card = k} :=
    Fintype.card_congr (fiberEquiv n k)
  have h3 : Fintype.card {s : Finset (Fin n) // s.card = k} = Nat.choose n k := by
    rw [Fintype.card_finset_len]
    simp
  rw [← h1, h2, h3]

section Permuting

/-- In `Fin 2` the only element besides `0` is `1`. -/
theorem fin2_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  have h0 : x.val ≠ 0 := fun hc => h (Fin.ext (by simpa using hc))
  have h1 : x.val = 1 := by omega
  exact Fin.ext (by simpa using h1)

/-- Membership in the zero set is vanishing of the entry. -/
theorem mem_zeroSet_iff {n : ℕ} (f : Fin n → Fin 2) (i : Fin n) :
    i ∈ zeroSet f ↔ f i = 0 := by
  simp [zeroSet]

/-- The set of positions of a binary string that carry the label `1`. -/
def oneSet {n : ℕ} (f : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i = 1

theorem mem_oneSet_iff {n : ℕ} (f : Fin n → Fin 2) (i : Fin n) :
    i ∈ oneSet f ↔ f i = 1 := by
  simp [oneSet]

theorem oneSet_eq_filter_not_zero {n : ℕ} (f : Fin n → Fin 2) :
    oneSet f = Finset.univ.filter (fun i => ¬ f i = 0) := by
  classical
  refine Finset.filter_congr ?_
  intro i _
  constructor
  · intro h
    rw [h]
    decide
  · intro h
    exact fin2_eq_one_of_ne_zero h

theorem card_oneSet_add_occ {n : ℕ} (f : Fin n → Fin 2) : (oneSet f).card + occ f = n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => f i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [oneSet_eq_filter_not_zero, occ]
  omega

/-- **Binary strings with the same occupation are related by a permutation of the
positions.**  The permutation matches the zero sets and, separately, the one sets. -/
theorem exists_perm_comp {n : ℕ} {f g : Fin n → Fin 2} (h : occ f = occ g) :
    ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  classical
  have hne : ∀ i : Fin n, i ∉ zeroSet g → g i ≠ 0 :=
    fun i hi hc => hi ((mem_zeroSet_iff g i).mpr hc)
  have hcard : (zeroSet g).card = (zeroSet f).card := h.symm
  have hcardG : Fintype.card ↥(zeroSet g) = (zeroSet g).card :=
    Fintype.card_ofFinset (p := (zeroSet g : Set (Fin n))) (zeroSet g) (fun _ => Iff.rfl)
  have hcardF : Fintype.card ↥(zeroSet f) = (zeroSet f).card :=
    Fintype.card_ofFinset (p := (zeroSet f : Set (Fin n))) (zeroSet f) (fun _ => Iff.rfl)
  have honeG : Fintype.card ↥(oneSet g) = (oneSet g).card :=
    Fintype.card_ofFinset (p := (oneSet g : Set (Fin n))) (oneSet g) (fun _ => Iff.rfl)
  have honeF : Fintype.card ↥(oneSet f) = (oneSet f).card :=
    Fintype.card_ofFinset (p := (oneSet f : Set (Fin n))) (oneSet f) (fun _ => Iff.rfl)
  have honecard : (oneSet g).card = (oneSet f).card := by
    have h1 := card_oneSet_add_occ g
    have h2 := card_oneSet_add_occ f
    omega
  let e0 : ↥(zeroSet g) ≃ ↥(zeroSet f) :=
    Fintype.equivOfCardEq (by rw [hcardG, hcardF]; exact hcard)
  let e1 : ↥(oneSet g) ≃ ↥(oneSet f) :=
    Fintype.equivOfCardEq (by rw [honeG, honeF]; exact honecard)
  let σfun : Fin n → Fin n := fun i =>
    if hi : i ∈ zeroSet g then (e0 ⟨i, hi⟩ : Fin n)
    else (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩ : Fin n)
  have hσfun_mem : ∀ i : Fin n, σfun i ∈ zeroSet f ↔ i ∈ zeroSet g := by
    intro i
    by_cases hi : i ∈ zeroSet g
    · have hmem : (e0 ⟨i, hi⟩ : Fin n) ∈ zeroSet f := (e0 ⟨i, hi⟩).2
      simp only [σfun, dif_pos hi]
      exact ⟨fun _ => hi, fun _ => hmem⟩
    · have hone : (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩ : Fin n)
          ∈ oneSet f :=
        (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩).2
      have hnot : f (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩ : Fin n)
          ≠ 0 := by
        have h1 := (mem_oneSet_iff f _).mp hone
        rw [h1]
        decide
      simp only [σfun, dif_neg hi]
      exact ⟨fun hc => (hnot ((mem_zeroSet_iff f _).mp hc)).elim,
        fun hc => (hi hc).elim⟩
  have hinj : Function.Injective σfun := by
    intro i j hij
    by_cases hi : i ∈ zeroSet g
    · by_cases hj : j ∈ zeroSet g
      · simp only [σfun, dif_pos hi, dif_pos hj] at hij
        have hEq : e0 ⟨i, hi⟩ = e0 ⟨j, hj⟩ := Subtype.ext hij
        exact congrArg Subtype.val (e0.injective hEq)
      · simp only [σfun, dif_pos hi, dif_neg hj] at hij
        have hmem : (e1 ⟨j, (mem_oneSet_iff g j).mpr (fin2_eq_one_of_ne_zero (hne j hj))⟩ : Fin n)
            ∈ zeroSet f := hij ▸ (e0 ⟨i, hi⟩).2
        have hone : (e1 ⟨j, (mem_oneSet_iff g j).mpr (fin2_eq_one_of_ne_zero (hne j hj))⟩ : Fin n)
            ∈ oneSet f :=
          (e1 ⟨j, (mem_oneSet_iff g j).mpr (fin2_eq_one_of_ne_zero (hne j hj))⟩).2
        have h1 := (mem_oneSet_iff f _).mp hone
        have h0 := (mem_zeroSet_iff f _).mp hmem
        rw [h1] at h0
        exact absurd h0 (by decide)
    · by_cases hj : j ∈ zeroSet g
      · simp only [σfun, dif_neg hi, dif_pos hj] at hij
        have hmem : (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩ : Fin n)
            ∈ zeroSet f := hij.symm ▸ (e0 ⟨j, hj⟩).2
        have hone : (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩ : Fin n)
            ∈ oneSet f :=
          (e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩).2
        have h1 := (mem_oneSet_iff f _).mp hone
        have h0 := (mem_zeroSet_iff f _).mp hmem
        rw [h1] at h0
        exact absurd h0 (by decide)
      · simp only [σfun, dif_neg hi, dif_neg hj] at hij
        have hEq : e1 ⟨i, (mem_oneSet_iff g i).mpr (fin2_eq_one_of_ne_zero (hne i hi))⟩
            = e1 ⟨j, (mem_oneSet_iff g j).mpr (fin2_eq_one_of_ne_zero (hne j hj))⟩ :=
          Subtype.ext hij
        exact congrArg Subtype.val (e1.injective hEq)
  have hsurj : Function.Surjective σfun := by
    intro k
    by_cases hk : k ∈ zeroSet f
    · obtain ⟨⟨i, hi⟩, hik⟩ := e0.surjective ⟨k, hk⟩
      exact ⟨i, by simp only [σfun, dif_pos hi]; exact congrArg Subtype.val hik⟩
    · have hk1 : f k = 1 := by
        have : f k ≠ 0 := fun hc => hk ((mem_zeroSet_iff f k).mpr hc)
        exact fin2_eq_one_of_ne_zero this
      obtain ⟨⟨i, hi⟩, hik⟩ := e1.surjective ⟨k, (mem_oneSet_iff f k).mpr hk1⟩
      have hiz : i ∉ zeroSet g := by
        intro hc
        have : g i = 1 := (mem_oneSet_iff g i).mp hi
        exact absurd ((mem_zeroSet_iff g i).mp hc) (by rw [this]; decide)
      refine ⟨i, ?_⟩
      simp only [σfun, dif_neg hiz]
      exact congrArg Subtype.val hik
  set σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun ⟨hinj, hsurj⟩ with hσ
  refine ⟨σ, funext fun i => ?_⟩
  have hmem := hσfun_mem i
  by_cases h0 : g i = 0
  · have hi : i ∈ zeroSet g := (mem_zeroSet_iff g i).mpr h0
    have hf0 : f (σfun i) = 0 := (mem_zeroSet_iff f (σfun i)).mp (hmem.mpr hi)
    change g i = f (σfun i)
    rw [h0, hf0]
  · have h1 : g i = 1 := fin2_eq_one_of_ne_zero h0
    have hi : i ∉ zeroSet g := fun hc => h0 ((mem_zeroSet_iff g i).mp hc)
    have hone : σfun i ∈ oneSet f := by
      simp only [σfun, dif_neg hi]
      exact (e1 ⟨i, (mem_oneSet_iff g i).mpr h1⟩).2
    have hf1 : f (σfun i) = 1 := (mem_oneSet_iff f (σfun i)).mp hone
    change g i = f (σfun i)
    rw [h1, hf1]

end Permuting

section Orbit

variable (Hs : BookProof.TensorCore.IPSpace) (b : OrthonormalBasis (Fin 2) ℂ Hs.carrier)

/-- The symmetric tensor obtained by summing the basis tensors of all binary strings with
`k` zeroes.  Its normalisation is the occupation state with `k` particles in the label `0`. -/
def orbitSum (n k : ℕ) : (Hs.pow n).carrier :=
  ∑ f ∈ fiber n k, powVec Hs b n f

/-- **The orbit sums are orthogonal, with squared norms `Nat.choose n k`.**  On the tensor
power the basis tensors of distinct strings are orthogonal, so the double sum over two
fibres collapses to the cardinality of their intersection. -/
theorem inner_orbitSum (n k k' : ℕ) :
    (inner ℂ (orbitSum Hs b n k) (orbitSum Hs b n k') : ℂ)
      = if k = k' then (Nat.choose n k : ℂ) else 0 := by
  classical
  have hsingle : ∀ f g : Fin n → Fin 2,
      (inner ℂ (powVec Hs b n f) (powVec Hs b n g) : ℂ) = if f = g then 1 else 0 := by
    intro f g
    by_cases h : f = g
    · subst h
      simpa [powVec] using inner_powOnb_self Hs b n f
    · simpa [powVec, h] using inner_powOnb_ne Hs b n h
  have hstep : ∀ f : Fin n → Fin 2,
      (inner ℂ (powVec Hs b n f) (∑ g ∈ fiber n k', powVec Hs b n g) : ℂ)
        = if f ∈ fiber n k' then 1 else 0 := by
    intro f
    rw [inner_sum]
    simp only [hsingle]
    rw [Finset.sum_ite_eq]
  rw [orbitSum, orbitSum, sum_inner]
  simp only [hstep]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl, Finset.inter_self, card_fiber]
  · rw [if_neg hkk]
    have hempty : fiber n k ∩ fiber n k' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      simp only [Finset.mem_inter, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hkk (hf.1.symm.trans hf.2)
    rw [hempty, Finset.card_empty]
    norm_num

/-- **Each orbit sum is a symmetric tensor.**  A permutation of the positions relabels the
strings of a fibre, so the sum is invariant. -/
theorem mem_sector_orbitSum (n k : ℕ) :
    orbitSum Hs b n k ∈ sector (bosonicProj Hs n) := by
  classical
  refine (mem_bosonicSector_iff Hs n).mpr (fun σ => ?_)
  have hcomp : ∀ f : Fin n → Fin 2, f ∘ σ ∈ fiber n k ↔ f ∈ fiber n k := mem_fiber_comp σ
  have hsingle : ∀ f : Fin n → Fin 2,
      permOp Hs n σ (powVec Hs b n f) = powVec Hs b n (f ∘ σ) := by
    intro f
    simpa [powVec] using permOp_purePow Hs n σ (fun i => b (f i))
  rw [orbitSum]
  simp only [map_sum, hsingle]
  refine Finset.sum_bij (fun f _ => f ∘ σ) ?_ ?_ ?_ ?_
  · intro f hf
    exact (hcomp f).mpr hf
  · intro f₁ _ f₂ _ h
    funext i
    have := congrFun h (σ.symm i)
    simpa using this
  · intro g hg
    refine ⟨g ∘ ⇑σ.symm, (hcomp _).mp ?_, ?_⟩
    · simpa [Function.comp_assoc] using hg
    · funext i
      simp
  · intro f _
    rfl

section Spanning

variable (Hs : BookProof.TensorCore.IPSpace) (b : OrthonormalBasis (Fin 2) ℂ Hs.carrier)

/-- The occupation never exceeds the particle number. -/
theorem occ_le {n : ℕ} (f : Fin n → Fin 2) : occ f ≤ n := by
  have h := Finset.card_le_univ (Finset.univ.filter fun i => f i = 0)
  simpa [occ] using h

/-- The `f`-coordinate of a vector of the tensor power, read in the basis of label
families. -/
def coeff (n : ℕ) (x : (Hs.pow n).carrier) (f : Fin n → Fin 2) : ℂ :=
  inner ℂ (powVec Hs b n f) x

theorem sum_coeff (n : ℕ) (x : (Hs.pow n).carrier) :
    x = ∑ f : Fin n → Fin 2, coeff Hs b n x f • powVec Hs b n f := by
  classical
  conv_lhs => rw [sum_repr_powOnb Hs b n x]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [coeff, repr_powOnb Hs b n x f]
  rfl

/-- **The coefficients of a symmetric tensor are constant on the orbits of the permutation
action.** -/
theorem coeff_comp {n : ℕ} {x : (Hs.pow n).carrier} (hx : x ∈ sector (bosonicProj Hs n))
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin 2) :
    coeff Hs b n x (f ∘ σ) = coeff Hs b n x f := by
  classical
  have hfix : permOp Hs n σ x = x := (mem_bosonicSector_iff Hs n).mp hx σ
  have hpow : powVec Hs b n (f ∘ σ) = permOp Hs n σ (powVec Hs b n f) := by
    have h := permOp_purePow Hs n σ (fun i => b (f i))
    change purePow Hs n (fun i => b ((f ∘ σ) i))
      = permOp Hs n σ (purePow Hs n (fun i => b (f i)))
    rw [h]
    rfl
  -- the permuted basis vector pairs against `x` exactly as the original one does
  have hadj : (inner ℂ (permOp Hs n σ (powVec Hs b n f)) x : ℂ)
      = inner ℂ (powVec Hs b n f) x := by
    obtain ⟨y, hy⟩ := (permOp Hs n σ).surjective x
    have hyx : y = x := by
      apply (permOp Hs n σ).injective
      rw [hy, hfix]
    rw [← hy, permOp_inner Hs n σ (powVec Hs b n f) y, hyx, hfix]
  rw [coeff, coeff, hpow, hadj]

/-- **The symmetric sector is spanned by the orbit sums.**  Expanding a symmetric vector in
the basis of label families and regrouping by the occupation gives a linear combination of
the orbit sums, because the coefficients are constant on each fibre. -/
theorem mem_span_orbitSum (n : ℕ) {x : (Hs.pow n).carrier}
    (hx : x ∈ sector (bosonicProj Hs n)) :
    x ∈ Submodule.span ℂ (Set.range fun k : Fin (n + 1) => orbitSum Hs b n k) := by
  classical
  rw [sum_coeff Hs b n x]
  set g : (Fin n → Fin 2) → Fin (n + 1) :=
    fun f => ⟨occ f, by have := occ_le f; omega⟩ with hg
  have hregroup : (∑ f : Fin n → Fin 2, coeff Hs b n x f • powVec Hs b n f)
      = ∑ k : Fin (n + 1),
          ∑ f ∈ Finset.univ.filter (fun f => g f = k),
            coeff Hs b n x f • powVec Hs b n f :=
    (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (g i)) _).symm
  rw [hregroup]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hfilter : Finset.univ.filter (fun f : Fin n → Fin 2 => g f = k) = fiber n k.val := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, hg]
    exact Fin.ext_iff
  rw [hfilter]
  by_cases hne : (fiber n k.val).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hsum : (∑ f ∈ fiber n k.val, coeff Hs b n x f • powVec Hs b n f)
        = coeff Hs b n x r • orbitSum Hs b n k.val := by
      rw [orbitSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hocc : occ f = occ r := by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf hr
        rw [hf, hr]
      obtain ⟨σ, hσ⟩ := exists_perm_comp hocc.symm
      rw [hσ, coeff_comp Hs b hx]
    rw [hsum]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have hempty : fiber n k.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    simp only [Finset.sum_empty]
    exact Submodule.zero_mem _

section Normalised

variable (Hs : BookProof.TensorCore.IPSpace) (b : OrthonormalBasis (Fin 2) ℂ Hs.carrier)

/-- The normalising scalar `1/√(n choose k)` of the `k`-th orbit sum. -/
def occWeight (n : ℕ) (k : Fin (n + 1)) : ℂ :=
  ((Real.sqrt (Nat.choose n k.val) : ℝ) : ℂ)⁻¹

theorem occWeight_ne_zero (n : ℕ) (k : Fin (n + 1)) : occWeight n k ≠ 0 := by
  have hpos : 0 < Nat.choose n k.val := Nat.choose_pos (by have := k.isLt; omega)
  have hsqrt : Real.sqrt (Nat.choose n k.val) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (Nat.choose n k.val) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    positivity
  simp [occWeight, hsqrt]

theorem occWeight_conj (n : ℕ) (k : Fin (n + 1)) :
    (starRingEnd ℂ) (occWeight n k) = occWeight n k := by
  simp [occWeight]

theorem occWeight_sq_mul (n : ℕ) (k : Fin (n + 1)) :
    (starRingEnd ℂ) (occWeight n k) * (occWeight n k * (Nat.choose n k.val : ℂ)) = 1 := by
  have hnn : (0 : ℝ) ≤ (Nat.choose n k.val : ℝ) := by positivity
  have hpos : 0 < Nat.choose n k.val := Nat.choose_pos (by have := k.isLt; omega)
  have hsqrtpos : (0 : ℝ) < Real.sqrt (Nat.choose n k.val) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hsqrt : ((Real.sqrt (Nat.choose n k.val) : ℝ) : ℂ)
      * ((Real.sqrt (Nat.choose n k.val) : ℝ) : ℂ) = (Nat.choose n k.val : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_natCast]
  have hc : ((Real.sqrt (Nat.choose n k.val) : ℝ) : ℂ) ≠ 0 := by
    simpa using hsqrtpos.ne'
  rw [occWeight_conj]
  simp only [occWeight]
  rw [← hsqrt]
  field_simp

/-- The normalised orbit sum: the occupation state with `k` particles in the label `0`. -/
def occVec (n : ℕ) (k : Fin (n + 1)) : sector (bosonicProj Hs n) :=
  ⟨occWeight n k • orbitSum Hs b n k.val,
    Submodule.smul_mem _ _ (mem_sector_orbitSum Hs b n k.val)⟩

/-- **The occupation states are orthonormal.** -/
theorem inner_occVec (n : ℕ) (k k' : Fin (n + 1)) :
    (inner ℂ (occVec Hs b n k) (occVec Hs b n k') : ℂ) = if k = k' then 1 else 0 := by
  classical
  have hval : ((occVec Hs b n k : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = occWeight n k • orbitSum Hs b n k.val := rfl
  have hval' : ((occVec Hs b n k' : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = occWeight n k' • orbitSum Hs b n k'.val := rfl
  rw [Submodule.coe_inner, hval, hval', inner_smul_left, inner_smul_right,
    inner_orbitSum Hs b n k.val k'.val]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl, if_pos rfl]
    exact occWeight_sq_mul n k
  · have hne : k.val ≠ k'.val := fun h => hkk (Fin.ext h)
    rw [if_neg hne, if_neg hkk, mul_zero, mul_zero]

theorem orthonormal_occVec (n : ℕ) : Orthonormal ℂ (occVec Hs b n) := by
  classical
  rw [orthonormal_iff_ite]
  exact inner_occVec Hs b n

/-- **The occupation states span the sector.** -/
theorem span_occVec (n : ℕ) :
    (⊤ : Submodule ℂ (sector (bosonicProj Hs n))) ≤
      Submodule.span ℂ (Set.range (occVec Hs b n)) := by
  classical
  intro x _
  have hx := mem_span_orbitSum Hs b n x.2
  have hle : Submodule.span ℂ (Set.range fun k : Fin (n + 1) => orbitSum Hs b n k.val)
      ≤ Submodule.map (sector (bosonicProj Hs n)).subtype
          (Submodule.span ℂ (Set.range (occVec Hs b n))) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨k, rfl⟩
    refine Submodule.mem_map.mpr ⟨(occWeight n k)⁻¹ • occVec Hs b n k, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · have hcoe : ((occVec Hs b n k : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
          = occWeight n k • orbitSum Hs b n k.val := rfl
      change (((occWeight n k)⁻¹ • occVec Hs b n k : sector (bosonicProj Hs n)) :
        (Hs.pow n).carrier) = orbitSum Hs b n k.val
      rw [Submodule.coe_smul, hcoe, smul_smul, inv_mul_cancel₀ (occWeight_ne_zero n k),
        one_smul]
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hle hx)
  have hyx' : y = x := Subtype.ext hyx
  rw [hyx'] at hy
  exact hy

/-- **The occupation basis of the `n`-particle symmetric sector**, for a two-dimensional
one-particle space: the index `k` is the number of particles carrying the first basis
vector. -/
def sectorOnb (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℂ (sector (bosonicProj Hs n)) :=
  OrthonormalBasis.mk (orthonormal_occVec Hs b n) (span_occVec Hs b n)

/-- **The occupation/Fock identification in the toy case.**  For a two-dimensional
one-particle space the `n`-particle symmetric sector is isometric to `ℓ²` of the `n + 1`
occupation numbers `(k, n - k)`, with `k` the occupation of the first basis vector. -/
noncomputable def sectorIsometry (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] sector (bosonicProj Hs n) :=
  (sectorOnb Hs b n).repr.symm

end Normalised

end Spanning

end Orbit

end

end BookProof.OccupationToy
