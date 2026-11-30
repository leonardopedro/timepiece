import BookProof.Qym.ChapterYangMillsOccupationToy

/-!
# Occupation sectors over an abstract Hilbert basis

`BookProof.OccupationToy` proves, for a two-dimensional one-particle space and its two
explicit basis vectors, that the `n`-particle symmetric sector is spanned by the orbit sums
of the tensor-power basis.  The spanning argument itself never uses that the one-particle
space is two-dimensional: it uses only that the one-particle basis is indexed by a finite
type, so that the label families `Fin n → ι` are finite and the occupation of a position
can be counted.

This module carries that argument to an arbitrary finite index type `ι`, which is the shape
the QYM chain needs: a one-particle space presented together with a Hilbert basis (for the
`99`-mode space such a basis is exactly what is missing, and that is why the identification
is proved here in the abstract rather than instantiated).

## Contents

* `occFun f` — the occupation function `i ↦ #{j | f j = i}` of a label family.
* `sum_occFun` — the occupations of a family of `n` labels sum to `n`.
* `occFun_comp`, `mem_fib_comp` — the occupation is invariant under permuting the positions.
* **`exists_perm_comp`** — families with the same occupation function are related by a
  permutation of the positions.  This is the only input the spanning argument needs beyond
  linear algebra, and it is where the abstract index type costs the work: the toy proof
  matches two subsets of `Fin n`, while here the fibres of the label map `Fin n → ι` must be
  matched one index at a time.
* `orbitSum k` — the sum of the basis tensors of all label families with occupation `k`.
* `inner_orbitSum` — distinct orbit sums are orthogonal, and `⟪orbitSum k, orbitSum k⟫` is
  the cardinality of the fibre of `k`.  (The numeric value of that cardinality is the
  multinomial coefficient `Nat.multinomial univ k`; see the honest boundary below.)
* `mem_sector_orbitSum` — each orbit sum is a symmetric tensor.
* **`mem_span_orbitSum`** — the symmetric sector is spanned by the orbit sums, for any finite
  one-particle index type and any Hilbert basis.

## Honest boundary

The normalisation of the orbit sums is *not* repeated here.  Turning them into an
orthonormal basis needs the cardinality of the fibre, i.e.

> `#{f : Fin n → ι | occFun f = k} = Nat.multinomial Finset.univ k`, for `∑ i, k i = n`,

and that count is not proved in this module: it is proved for `ι = Fin 2`
(`BookProof.OccupationToy.card_fiber`, where the fibre is the `k`-element subsets of the
positions), and in general it is an orbit-stabiliser computation
(`n! = #fibre · ∏ i, (k i)!`).  Until it lands, the abstract sector has a spanning family of
orthogonal vectors with known norms only up to that cardinality, not an orthonormal basis,
and no general occupation/Fock isometry is claimed.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.OccupationGeneral

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.PermSector BookProof.TensorOnb
open BookProof.ReducedEsa

noncomputable section

universe u

section Occupation

variable {ι : Type u} [DecidableEq ι]

/-- **The occupation function** of a label family: the number of positions carrying each
label. -/
def occFun {n : ℕ} (f : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => f j = i).card

/-- **The occupation is invariant under permuting the positions.** -/
theorem occFun_comp {n : ℕ} (f : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    occFun (f ∘ σ) = occFun f := by
  funext i
  rw [occFun, occFun]
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro j _ k _ hjk
    exact σ.injective hjk
  · intro k hk
    exact ⟨σ.symm k, by simpa using hk, by simp⟩

/-- The cardinality of a fibre of the label map is its occupation count. -/
theorem card_fiber_eq_occFun {n : ℕ} (f : Fin n → ι) (i : ι) :
    Fintype.card {j : Fin n // f j = i} = occFun f i := by
  classical
  rw [occFun, Fintype.card_subtype, Finset.card_filter]

/-- **Label families with the same occupation function are related by a permutation of the
positions.**

Since equal occupations mean equal fibre cardinalities, the fibres of `g` can be matched to
the fibres of `f` one index at a time; assembling those matches over all labels and reading
the total space as `Fin n` (`Equiv.sigmaFiberEquiv`, via `Equiv.ofFiberEquiv`) gives the
permutation.  In the two-dimensional toy the same statement is proved by matching two
subsets; the abstract form has to do it label by label because a permutation must be
produced, not merely a bijection of zero sets. -/
theorem exists_perm_comp {n : ℕ} {f g : Fin n → ι} (h : occFun f = occFun g) :
    ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  classical
  have hcard : ∀ i : ι, Fintype.card {a : Fin n // f a = i}
      = Fintype.card {b : Fin n // g b = i} := by
    intro i
    rw [card_fiber_eq_occFun, card_fiber_eq_occFun, congrFun h i]
  let σ : Fin n ≃ Fin n :=
    Equiv.ofFiberEquiv (fun i => Fintype.equivOfCardEq (hcard i))
  refine ⟨σ.symm, ?_⟩
  funext j
  have hmap := Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hcard i)) (σ.symm j)
  rw [Equiv.apply_symm_apply] at hmap
  simpa using hmap

variable [Fintype ι]

/-- **The occupations of a family of `n` positions sum to `n`.**  Double counting: every
position contributes one to exactly one label. -/
theorem sum_occFun {n : ℕ} (f : Fin n → ι) : ∑ i : ι, occFun f i = n := by
  classical
  have hone : ∀ i : ι, occFun f i = ∑ j : Fin n, if f j = i then (1 : ℕ) else 0 := by
    intro i
    rw [occFun, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hone]
  rw [Finset.sum_comm]
  have hsingle : ∀ j : Fin n, (∑ i : ι, if f j = i then (1 : ℕ) else 0) = 1 := by
    intro j
    simp
  rw [Finset.sum_congr rfl (fun j _ => hsingle j)]
  simp [Finset.card_univ]

/-- **The set of label families with a given occupation function.** -/
def fib (n : ℕ) (k : ι → ℕ) : Finset (Fin n → ι) :=
  Finset.univ.filter fun f => occFun f = k

theorem mem_fib_iff {n : ℕ} (k : ι → ℕ) (f : Fin n → ι) : f ∈ fib n k ↔ occFun f = k := by
  classical
  simp [fib]

theorem mem_fib_comp {n : ℕ} (k : ι → ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → ι) :
    f ∘ σ ∈ fib n k ↔ f ∈ fib n k := by
  rw [mem_fib_iff, mem_fib_iff, occFun_comp]

end Occupation

section Orbit

variable {ι : Type u} [Fintype ι]

variable (Hs : BookProof.TensorCore.IPSpace) (b : OrthonormalBasis ι ℂ Hs.carrier)

/-- The `f`-coordinate of a tensor in the basis of label families. -/
def coeff (n : ℕ) (x : (Hs.pow n).carrier) (f : Fin n → ι) : ℂ :=
  inner ℂ (powVec Hs b n f) x

theorem sum_coeff (n : ℕ) (x : (Hs.pow n).carrier) :
    x = ∑ f : Fin n → ι, coeff Hs b n x f • powVec Hs b n f := by
  classical
  conv_lhs => rw [sum_repr_powOnb Hs b n x]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [coeff, repr_powOnb Hs b n x f]
  rfl

/-- **The coefficients of a symmetric tensor are constant on the orbits of the permutation
action**, for an arbitrary label type. -/
theorem coeff_comp {n : ℕ} {x : (Hs.pow n).carrier} (hx : x ∈ sector (bosonicProj Hs n))
    (σ : Equiv.Perm (Fin n)) (f : Fin n → ι) :
    coeff Hs b n x (f ∘ σ) = coeff Hs b n x f := by
  classical
  have hfix : permOp Hs n σ x = x := (mem_bosonicSector_iff Hs n).mp hx σ
  have hpow : powVec Hs b n (f ∘ σ) = permOp Hs n σ (powVec Hs b n f) := by
    have h := permOp_purePow Hs n σ (fun i => b (f i))
    change purePow Hs n (fun i => b ((f ∘ σ) i))
      = permOp Hs n σ (purePow Hs n (fun i => b (f i)))
    rw [h]
    rfl
  have hadj : (inner ℂ (permOp Hs n σ (powVec Hs b n f)) x : ℂ)
      = inner ℂ (powVec Hs b n f) x := by
    obtain ⟨y, hy⟩ := (permOp Hs n σ).surjective x
    have hyx : y = x := by
      apply (permOp Hs n σ).injective
      rw [hy, hfix]
    rw [← hy, permOp_inner Hs n σ (powVec Hs b n f) y, hyx, hfix]
  rw [coeff, coeff, hpow, hadj]

variable [DecidableEq ι]

/-- **The orbit sum** with occupation `k`: the sum of the tensor-power basis vectors of all
label families that carry the label `i` exactly `k i` times. -/
def orbitSum (n : ℕ) (k : ι → ℕ) : (Hs.pow n).carrier :=
  ∑ f ∈ fib n k, powVec Hs b n f

/-- **Distinct orbit sums are orthogonal, and the squared norm of `orbitSum k` is the
cardinality of the fibre of `k`.**  On the tensor power the basis tensors of distinct label
families are orthogonal, so the double sum collapses to the intersection of the two fibres. -/
theorem inner_orbitSum (n : ℕ) (k k' : ι → ℕ) :
    (inner ℂ (orbitSum Hs b n k) (orbitSum Hs b n k') : ℂ)
      = if k = k' then ((fib n k).card : ℂ) else 0 := by
  classical
  have hsingle : ∀ f g : Fin n → ι,
      (inner ℂ (powVec Hs b n f) (powVec Hs b n g) : ℂ) = if f = g then 1 else 0 := by
    intro f g
    by_cases h : f = g
    · subst h
      simpa [powVec] using inner_powOnb_self Hs b n f
    · simpa [powVec, h] using inner_powOnb_ne Hs b n h
  have hstep : ∀ f : Fin n → ι,
      (inner ℂ (powVec Hs b n f) (∑ g ∈ fib n k', powVec Hs b n g) : ℂ)
        = if f ∈ fib n k' then 1 else 0 := by
    intro f
    rw [inner_sum]
    simp only [hsingle]
    rw [Finset.sum_ite_eq]
  rw [orbitSum, orbitSum, sum_inner]
  simp only [hstep]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl, Finset.inter_self]
  · rw [if_neg hkk]
    have hempty : fib n k ∩ fib n k' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      simp only [Finset.mem_inter, mem_fib_iff] at hf
      exact hkk (hf.1.symm.trans hf.2)
    rw [hempty, Finset.card_empty]
    norm_num

/-- **Each orbit sum is a symmetric tensor.**  A permutation of the positions relabels the
label families of a fibre, so the sum is invariant. -/
theorem mem_sector_orbitSum (n : ℕ) (k : ι → ℕ) :
    orbitSum Hs b n k ∈ sector (bosonicProj Hs n) := by
  classical
  refine (mem_bosonicSector_iff Hs n).mpr (fun σ => ?_)
  have hcomp : ∀ f : Fin n → ι, f ∘ σ ∈ fib n k ↔ f ∈ fib n k := mem_fib_comp k σ
  have hsingle : ∀ f : Fin n → ι,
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

/-- **The symmetric sector is spanned by the orbit sums, for any finite label type and any
Hilbert basis of the one-particle space.**  Expand a symmetric tensor in the basis of label
families and regroup the sum by the occupation function; the coefficients are constant on
each fibre by `coeff_comp`, so each block is a multiple of one orbit sum. -/
theorem mem_span_orbitSum (n : ℕ) {x : (Hs.pow n).carrier}
    (hx : x ∈ sector (bosonicProj Hs n)) :
    x ∈ Submodule.span ℂ (Set.range fun k : ι → ℕ => orbitSum Hs b n k) := by
  classical
  rw [sum_coeff Hs b n x]
  set g : (Fin n → ι) → (ι → ℕ) := fun f => occFun f with hg
  have hregroup : (∑ f : Fin n → ι, coeff Hs b n x f • powVec Hs b n f)
      = ∑ k ∈ Finset.univ.image g,
          ∑ f ∈ Finset.univ.filter (fun f => g f = k),
            coeff Hs b n x f • powVec Hs b n f :=
    (Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i)) _).symm
  rw [hregroup]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hfilter : Finset.univ.filter (fun f : Fin n → ι => g f = k) = fib n k := by
    ext f
    rw [Finset.mem_filter, mem_fib_iff, hg]
    simp
  rw [hfilter]
  by_cases hne : (fib n k).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hsum : (∑ f ∈ fib n k, coeff Hs b n x f • powVec Hs b n f)
        = coeff Hs b n x r • orbitSum Hs b n k := by
      rw [orbitSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hocc : occFun f = occFun r := by
        rw [mem_fib_iff] at hf hr
        rw [hf, hr]
      obtain ⟨σ, hσ⟩ := exists_perm_comp hocc.symm
      rw [hσ, coeff_comp Hs b hx]
    rw [hsum]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have hempty : fib n k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    simp only [Finset.sum_empty]
    exact Submodule.zero_mem _

end Orbit

end

end BookProof.OccupationGeneral
