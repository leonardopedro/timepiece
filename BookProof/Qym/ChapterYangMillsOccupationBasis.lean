import BookProof.Qym.ChapterYangMillsOccupationGeneral

/-!
# The multinomial count, and the occupation orthonormal basis

`BookProof.OccupationGeneral` spans the `n`-particle symmetric sector by the orbit sums of an
arbitrary Hilbert basis, but it cannot normalise them: that needs the cardinality of an
occupation fibre,

> `#{f : Fin n → ι | occFun f = k} = Nat.multinomial Finset.univ k`, for `∑ i, k i = n`,

which that module records as its open step.  This module proves it, and then repeats the toy's
normalisation for an arbitrary finite label type, so the abstract sector gets an orthonormal
basis and an isometry to `ℓ²` of the occupation vectors.

## How the count is obtained

Counting functions directly is awkward; counting *permutations* is not.  Fix a family `f₀`
with occupation `k` and send a permutation `τ` of the positions to `f₀ ∘ τ`.  That map is onto
the fibre `fib k` (this is `exists_perm_comp`, the transitivity of the permutation action), and
every fibre of it has the same cardinality, namely the number of permutations that fix `f₀` —
a coset of that stabiliser.  So

> `n! = #(fib k) * #(stabiliser of f₀)`,

and the stabiliser consists exactly of the permutations that permute each label class
separately (`fiberPermEquiv`), so its cardinality is `∏ i, Nat.factorial (k i)`.  Comparing
with `Nat.multinomial_spec`, which gives `∏ i, Nat.factorial (k i) * multinomial k = n!`,
and cancelling the positive product yields the count.

## Contents

* `exists_occFun_eq` — a family of `n` labels realises `k` whenever `∑ k = n`.  Built from
  `Σ i, Fin (k i)`, whose first projection has fibres of size exactly `k i`, transported along
  an equivalence of cardinalities.
* `fiberPermEquiv` — the stabiliser of `f₀` is the product of the permutation groups of its
  label classes.
* `card_stabilizer` — hence `∏ i, Nat.factorial (k i)` permutations fix `f₀`.
* `card_fib_mul_prod_factorial` — `#(fib k) * ∏ i, Nat.factorial (k i) = n!`.
* **`card_fib`** — `#(fib k) = Nat.multinomial univ k`, after `Nat.multinomial_spec`.
* `occIndex n` — the occupation vectors of degree `n` (`∑ i, k i = n`), as a finite type.
* `occWeightGen`, `occVecGen` — the normalised orbit sums, and **`orthonormal_occVecGen`**,
  **`span_occVecGen`**, **`sectorOnbGen`** and **`sectorIsometryGen`**.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.OccupationBasis

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.TensorOnb BookProof.PermSector
open BookProof.ReducedEsa BookProof.OccupationGeneral

noncomputable section

universe u

section Counting

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **A family of `n` labels with a prescribed occupation**, whenever the occupations sum to
`n`.  The type `Σ i, Fin (k i)` has a first projection whose fibre over `i` has exactly `k i`
elements, and its cardinality is `∑ i, k i = n`; transporting it to `Fin n` gives the family. -/
theorem exists_occFun_eq {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ∃ f : Fin n → ι, BookProof.OccupationGeneral.occFun f = k := by
  classical
  have hfib : ∀ i : ι, Fintype.card
      {x : (Σ i' : ι, Fin (k i')) // x.1 = i} = k i := by
    intro i
    let eb : {x : (Σ i' : ι, Fin (k i')) // x.1 = i} ≃ Fin (k i) :=
      { toFun := fun x => x.2 ▸ x.1.2
        invFun := fun v => ⟨⟨i, v⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨i', v⟩, h⟩
          cases h
          rfl
        right_inv := fun v => rfl }
    rw [Fintype.card_congr eb, Fintype.card_fin]
  have hcard : Fintype.card (Σ i : ι, Fin (k i)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hk
  let e : Fin n ≃ (Σ i : ι, Fin (k i)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, hcard])
  refine ⟨fun j => (e j).1, ?_⟩
  funext i
  rw [← BookProof.OccupationGeneral.card_fiber_eq_occFun]
  exact (Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))).trans (hfib i)

end Counting

section Stabilizer

variable {ι : Type u} {n : ℕ}

/-- The inverse of `sigmaFiberEquiv` on a point: the pair of the point and its own class. -/
theorem sigmaFiberEquiv_symm_apply (f : Fin n → ι) (y : Fin n) :
    (Equiv.sigmaFiberEquiv f).symm y = ⟨f y, ⟨y, rfl⟩⟩ := by
  rw [Equiv.symm_apply_eq]
  simp

/-- **The permutation of the positions induced by a per-class choice of permutation.** -/
def glue (f : Fin n → ι) (σ : (i : ι) → Equiv.Perm {j : Fin n // f j = i}) :
    Equiv.Perm (Fin n) :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight σ).trans (Equiv.sigmaFiberEquiv f))

theorem glue_apply (f : Fin n → ι) (σ : (i : ι) → Equiv.Perm {j : Fin n // f j = i})
    (j : Fin n) : glue f σ j = (σ (f j) ⟨j, rfl⟩).1 := by
  simp [glue, sigmaFiberEquiv_symm_apply]

theorem f_glue (f : Fin n → ι) (σ : (i : ι) → Equiv.Perm {j : Fin n // f j = i})
    (j : Fin n) : f (glue f σ j) = f j := by
  rw [glue_apply]
  exact (σ (f j) ⟨j, rfl⟩).2

/-- **The stabiliser of a label family is the product of the permutation groups of its label
classes.** -/
def fiberPermEquiv (f : Fin n → ι) :
    ((i : ι) → Equiv.Perm {j : Fin n // f j = i}) ≃ {τ : Equiv.Perm (Fin n) // f ∘ τ = f} where
  toFun σ := ⟨glue f σ, funext fun j => f_glue f σ j⟩
  invFun τ := fun i => τ.1.subtypePerm (p := fun j => f j = i) fun x => by
    beta_reduce
    have h := congrFun τ.2 x
    simp only [Function.comp_apply] at h
    rw [h]
  left_inv σ := by
    funext i
    refine Equiv.ext fun j => ?_
    obtain ⟨x, hx⟩ := j
    cases hx
    simp only [Equiv.Perm.subtypePerm_apply, glue_apply]
  right_inv τ := by
    refine Subtype.ext ?_
    refine Equiv.ext fun j => ?_
    simp only [glue_apply, Equiv.Perm.subtypePerm_apply]

end Stabilizer

section Multinomial

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The number of permutations fixing a label family is the product of the factorials of
its occupation numbers.** -/
theorem card_stabilizer (f : Fin n → ι) :
    Fintype.card {τ : Equiv.Perm (Fin n) // f ∘ τ = f}
      = ∏ i, Nat.factorial (BookProof.OccupationGeneral.occFun f i) := by
  classical
  rw [← Fintype.card_congr (fiberPermEquiv f), Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_perm, BookProof.OccupationGeneral.card_fiber_eq_occFun]

/-- **The fibre-cardinality identity**: the number of label families with occupation `k`,
times the product of the factorials of the occupations, is `n!`.  Count the permutations of
the positions by which family they carry `f₀` to: the map is onto the fibre by transitivity,
and every one of its fibres is a coset of the stabiliser. -/
theorem card_fib_mul_prod_factorial (k : ι → ℕ) {f₀ : Fin n → ι}
    (hf₀ : BookProof.OccupationGeneral.occFun f₀ = k) :
    (BookProof.OccupationGeneral.fib n k).card * ∏ i, Nat.factorial (k i)
      = Nat.factorial n := by
  classical
  set φ : Equiv.Perm (Fin n) → (Fin n → ι) := fun τ => f₀ ∘ τ with hφ
  have hmem : ∀ τ : Equiv.Perm (Fin n), φ τ ∈ BookProof.OccupationGeneral.fib n k := by
    intro τ
    rw [BookProof.OccupationGeneral.mem_fib_iff]
    simp only [hφ]
    rw [BookProof.OccupationGeneral.occFun_comp, hf₀]
  have hsurj : ∀ g ∈ BookProof.OccupationGeneral.fib n k,
      ∃ τ : Equiv.Perm (Fin n), φ τ = g := by
    intro g hg
    rw [BookProof.OccupationGeneral.mem_fib_iff] at hg
    obtain ⟨τ, hτ⟩ := BookProof.OccupationGeneral.exists_perm_comp (hf₀.trans hg.symm)
    exact ⟨τ, hτ.symm⟩
  have hfiber : ∀ g ∈ BookProof.OccupationGeneral.fib n k,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => φ τ = g).card
        = ∏ i, Nat.factorial (k i) := by
    intro g hg
    obtain ⟨σ, hσ⟩ := hsurj g hg
    -- the fibre over `g` is the coset `stabiliser * σ`
    have hcoset : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => φ τ = g).card
        = (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => φ τ = f₀).card := by
      refine Finset.card_bij (fun τ _ => τ * σ.symm) ?_ ?_ ?_
      · intro τ hτ
        have hτ' : φ τ = g := by simpa using hτ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        funext j
        simp only [hφ, Function.comp_apply, Equiv.Perm.mul_apply]
        have h1 : f₀ (τ (σ.symm j)) = g (σ.symm j) := congrFun hτ' (σ.symm j)
        have h2 : g (σ.symm j) = f₀ j := by
          have h3 := congrFun hσ (σ.symm j)
          simp only [hφ, Function.comp_apply] at h3
          rw [← h3, Equiv.apply_symm_apply]
        rw [h1, h2]
      · intro τ₁ _ τ₂ _ h
        have h' := congrArg (fun x : Equiv.Perm (Fin n) => x * σ) h
        simpa [mul_assoc] using h'
      · intro s hs
        have hs' : φ s = f₀ := by simpa using hs
        refine ⟨s * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext j
          simp only [hφ, Function.comp_apply, Equiv.Perm.mul_apply]
          have h4 := congrFun hs' (σ j)
          have h5 := congrFun hσ j
          simp only [hφ, Function.comp_apply] at h4 h5
          rw [h4, h5]
        · ext j
          simp [Equiv.Perm.mul_apply]
    rw [hcoset, ← Fintype.card_subtype
      (fun τ : Equiv.Perm (Fin n) => f₀ ∘ τ = f₀), card_stabilizer f₀, hf₀]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard,
    Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (f := φ) (t := BookProof.OccupationGeneral.fib n k) (fun τ _ => hmem τ),
    Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The multinomial count of an occupation fibre.** -/
theorem card_fib (k : ι → ℕ) (hk : ∑ i, k i = n) :
    (BookProof.OccupationGeneral.fib n k).card = Nat.multinomial Finset.univ k := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_occFun_eq (ι := ι) hk
  have h1 := card_fib_mul_prod_factorial (n := n) k hf₀
  have h2 : (∏ i, Nat.factorial (k i)) * Nat.multinomial Finset.univ k
      = Nat.factorial n := by
    have h := Nat.multinomial_spec (Finset.univ : Finset ι) k
    simpa [hk] using h
  have hpos : 0 < ∏ i, Nat.factorial (k i) := Finset.prod_pos fun i _ => Nat.factorial_pos _
  rw [mul_comm] at h1
  exact Nat.mul_left_cancel hpos (h1.trans h2.symm)

end Multinomial

section Normalised

variable {ι : Type u} [Fintype ι]

/-- **The occupation vectors of degree `n`**: the functions `ι → ℕ` whose values sum to `n`.
These are the indices of the occupation basis of the `n`-particle symmetric sector. -/
abbrev occIndex (n : ℕ) : Type u := {k : ι → ℕ // ∑ i, k i = n}

/-- The occupation index of degree `n` is finite: it injects into `ι → Fin (n+1)`, because no
single occupation can exceed the total.  (`DecidableEq ι` is needed only to make the function
space `ι → Fin (n+1)` finite.) -/
noncomputable instance instFintypeOccIndex [DecidableEq ι] (n : ℕ) :
    Fintype (occIndex (ι := ι) n) :=
  Fintype.ofInjective
    (fun k : occIndex (ι := ι) n =>
      fun i : ι => (⟨k.1 i, by
        have hle : k.1 i ≤ ∑ x, k.1 x :=
          Finset.single_le_sum (f := k.1) (fun x _ => Nat.zero_le _) (Finset.mem_univ i)
        have := k.2
        omega⟩ : Fin (n + 1)))
    (by
      intro a b h
      refine Subtype.ext (funext fun i => ?_)
      have hi := congrFun h i
      simpa using hi)

variable (Hs : BookProof.TensorCore.IPSpace) (b : OrthonormalBasis ι ℂ Hs.carrier)

/-- The multinomial coefficient of an occupation vector, as a natural number. -/
def multinom (n : ℕ) (k : occIndex (ι := ι) n) : ℕ :=
  Nat.multinomial Finset.univ k.1

/-- **The normalising scalar** `1/√(multinomial)` of an orbit sum. -/
def occWeightGen (n : ℕ) (k : occIndex (ι := ι) n) : ℂ :=
  ((Real.sqrt (multinom (ι := ι) n k : ℝ) : ℝ) : ℂ)⁻¹

/-- The normalization weight of an orbit sum has positive real part. -/
theorem occWeightGen_pos (n : ℕ) (k : occIndex (ι := ι) n) :
    0 < (occWeightGen n k).re := by
  dsimp [occWeightGen]
  have hpos : 0 < multinom (ι := ι) n k := Nat.multinomial_pos _ _
  simp
  positivity

theorem occWeightGen_ne_zero (n : ℕ) (k : occIndex (ι := ι) n) :
    occWeightGen n k ≠ 0 := by
  have hpos : 0 < multinom (ι := ι) n k := Nat.multinomial_pos _ _
  have hsqrt : Real.sqrt (multinom (ι := ι) n k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (multinom (ι := ι) n k : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    positivity
  simp [occWeightGen, hsqrt]

theorem occWeightGen_conj (n : ℕ) (k : occIndex (ι := ι) n) :
    (starRingEnd ℂ) (occWeightGen n k) = occWeightGen n k := by
  simp [occWeightGen]

theorem occWeightGen_sq_mul (n : ℕ) (k : occIndex (ι := ι) n) :
    (starRingEnd ℂ) (occWeightGen n k)
        * (occWeightGen n k * (multinom (ι := ι) n k : ℂ)) = 1 := by
  have hnn : (0 : ℝ) ≤ (multinom (ι := ι) n k : ℝ) := by positivity
  have hpos : 0 < multinom (ι := ι) n k := Nat.multinomial_pos _ _
  have hsqrtpos : (0 : ℝ) < Real.sqrt (multinom (ι := ι) n k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hsqrt : ((Real.sqrt (multinom (ι := ι) n k : ℝ) : ℝ) : ℂ)
      * ((Real.sqrt (multinom (ι := ι) n k : ℝ) : ℝ) : ℂ)
      = (multinom (ι := ι) n k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_natCast]
  have hc : ((Real.sqrt (multinom (ι := ι) n k : ℝ) : ℝ) : ℂ) ≠ 0 := by
    simpa using hsqrtpos.ne'
  rw [occWeightGen_conj]
  simp only [occWeightGen]
  rw [← hsqrt]
  field_simp

variable [DecidableEq ι]

/-- **The normalised orbit sum** of an occupation vector: the corresponding occupation
state of the `n`-particle sector. -/
def occVecGen (n : ℕ) (k : occIndex (ι := ι) n) : sector (bosonicProj Hs n) :=
  ⟨occWeightGen n k • orbitSum Hs b n k.1,
    Submodule.smul_mem _ _ (mem_sector_orbitSum Hs b n k.1)⟩

/-- **The occupation states are orthonormal.**  The inner product of two orbit sums is the
cardinality of the fibre, which `card_fib` identifies with the multinomial coefficient; the
normaliser then cancels it. -/
theorem inner_occVecGen (n : ℕ) (k k' : occIndex (ι := ι) n) :
    inner ℂ (occVecGen Hs b n k) (occVecGen Hs b n k') = if k = k' then 1 else 0 := by
  classical
  have hcoe : ∀ j : occIndex (ι := ι) n,
      ((occVecGen Hs b n j : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
        = occWeightGen n j • orbitSum Hs b n j.1 := fun j => rfl
  rw [Submodule.coe_inner, hcoe, hcoe, inner_smul_left, inner_smul_right,
    inner_orbitSum Hs b n k.1 k'.1, card_fib (n := n) k.1 k.2]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl, if_pos rfl]
    exact occWeightGen_sq_mul n k
  · have hne : k.1 ≠ k'.1 := fun h => hkk (Subtype.ext h)
    rw [if_neg hne, if_neg hkk, mul_zero, mul_zero]

theorem orthonormal_occVecGen (n : ℕ) :
    Orthonormal ℂ (occVecGen Hs b n) :=
  orthonormal_iff_ite.mpr (inner_occVecGen Hs b n)

/-- **The orbit sums indexed by occupation vectors span the same space as all orbit sums**:
an orbit sum whose occupations do not sum to `n` has an empty fibre, hence is zero. -/
theorem span_orbitSum_occIndex (n : ℕ) :
    Submodule.span ℂ (Set.range fun k : occIndex (ι := ι) n => orbitSum Hs b n k.1)
      = Submodule.span ℂ (Set.range fun k : ι → ℕ => orbitSum Hs b n k) := by
  classical
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k.1, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : ∑ i, k i = n
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · have hempty : fib n k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        have hsum := sum_occFun f
        rw [mem_fib_iff] at hf
        exact hk (hf ▸ hsum)
      simp only [orbitSum, hempty, Finset.sum_empty]
      exact Submodule.zero_mem _

/-- **The occupation states span the sector.** -/
theorem span_occVecGen (n : ℕ) :
    (⊤ : Submodule ℂ (sector (bosonicProj Hs n))) ≤
      Submodule.span ℂ (Set.range (occVecGen Hs b n)) := by
  classical
  intro x _
  have hx := mem_span_orbitSum Hs b n x.2
  rw [← span_orbitSum_occIndex Hs b n] at hx
  have hle : Submodule.span ℂ (Set.range fun k : occIndex (ι := ι) n => orbitSum Hs b n k.1)
      ≤ Submodule.map (sector (bosonicProj Hs n)).subtype
          (Submodule.span ℂ (Set.range (occVecGen Hs b n))) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨k, rfl⟩
    refine Submodule.mem_map.mpr ⟨(occWeightGen n k)⁻¹ • occVecGen Hs b n k, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · have hcoe : ((occVecGen Hs b n k : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
          = occWeightGen n k • orbitSum Hs b n k.1 := rfl
      change (((occWeightGen n k)⁻¹ • occVecGen Hs b n k : sector (bosonicProj Hs n)) :
        (Hs.pow n).carrier) = orbitSum Hs b n k.1
      rw [Submodule.coe_smul, hcoe, smul_smul,
        inv_mul_cancel₀ (occWeightGen_ne_zero n k), one_smul]
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hle hx)
  have hyx' : y = x := Subtype.ext hyx
  rw [hyx'] at hy
  exact hy

/-- **The occupation basis of the `n`-particle symmetric sector**, for an arbitrary finite
one-particle Hilbert basis. -/
def occOnbGen (n : ℕ) :
    OrthonormalBasis (occIndex (ι := ι) n) ℂ (sector (bosonicProj Hs n)) :=
  OrthonormalBasis.mk (orthonormal_occVecGen Hs b n) (span_occVecGen Hs b n)

/-- **The occupation/Fock identification over an arbitrary Hilbert basis**: the `n`-particle
symmetric sector is isometric to `ℓ²` of the occupation vectors of degree `n`. -/
noncomputable def sectorIsometryGen (n : ℕ) :
    EuclideanSpace ℂ (occIndex (ι := ι) n) ≃ₗᵢ[ℂ] sector (bosonicProj Hs n) :=
  (occOnbGen Hs b n).repr.symm

end Normalised

end

end BookProof.OccupationBasis
