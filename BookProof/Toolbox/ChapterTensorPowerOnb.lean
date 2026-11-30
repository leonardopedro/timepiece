import BookProof.Toolbox.ChapterTensorPermutation

/-!
# Orthonormal bases of tensor powers

`BookProof.TensorCore.IPSpace.pow` presents the `n`-particle space as the nested tensor power
`E ⊗ (E ⊗ (⋯ ⊗ ℂ))`, and `BookProof.TensorPerm.purePow` writes the pure tensor of a family
`f : Fin n → E` in that presentation.  The occupation-number description of Fock space rests
on one fact:

> if `b` is an orthonormal basis of `E` indexed by `ι`, then the pure tensors
> `purePow (fun i => b (f i))`, indexed by the label families `f : Fin n → ι`, are an
> orthonormal basis of `E^{⊗n}`.

This module proves exactly that, directly from the inner-product formula for pure tensors
(`inner_purePow`) and multilinearity.  The basis is therefore the pure-tensor family itself;
no transport of bases along the recursion defining `IPSpace.pow` is needed.

## Contents

* `powVec E b n` — the family `f ↦ purePow E n (fun i => b (f i))` of basis tensors.
* `orthonormal_powVec` — it is orthonormal, because two pure tensors are orthogonal as soon
  as one of their factors is.
* `tmul_basis_mem_span`, `tmul_mem_span` — the telescoping steps of the spanning proof.
* `span_powVec` — it spans, by multilinearity and the spanning of `b` and of the lower
  particle number.
* **`powOnb E b n`** — the resulting orthonormal basis of `E^{⊗n}` indexed by `Fin n → ι`.
* `powOnb_apply` — its value on an index is the pure tensor of the corresponding basis
  vectors, and `inner_powOnb` / `repr_powOnb` / `sum_repr_powOnb` are the inner-product,
  coordinate and expansion formulas.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.TensorOnb

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm

noncomputable section

universe u

variable (E : BookProof.TensorCore.IPSpace) {ι : Type u} [Fintype ι]

/-- The family of pure tensors of one-particle basis vectors, indexed by the label families
`Fin n → ι`. -/
def powVec (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ) :
    (Fin n → ι) → (E.pow n).carrier :=
  fun f => purePow E n (fun i => b (f i))

@[simp] theorem powVec_zero (b : OrthonormalBasis ι ℂ E.carrier) (f : Fin 0 → ι) :
    powVec E b 0 f = (1 : ℂ) := rfl

@[simp] theorem powVec_succ (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ)
    (f : Fin (n + 1) → ι) :
    powVec E b (n + 1) f = b (f 0) ⊗ₜ[ℂ] powVec E b n (Fin.tail f) := rfl

/-- **The basis tensors are orthonormal.**  Two pure tensors are orthogonal as soon as one
of their factors is, and by orthonormality of `b` that happens exactly when the label
families differ. -/
theorem orthonormal_powVec (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ) :
    Orthonormal ℂ (powVec E b n) := by
  classical
  rw [orthonormal_iff_ite]
  intro f g
  rw [powVec, powVec, inner_purePow]
  by_cases h : f = g
  · subst h
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [orthonormal_iff_ite.mp b.orthonormal (f i) (g i), if_neg hi]

section Spanning

variable (b : OrthonormalBasis ι ℂ E.carrier)

/-- **The telescoping step, head factor fixed.**  For a basis vector `b i` in the head
position, tensoring with arbitrary tails stays inside the span of the `(n+1)`-particle basis
tensors, because those tails are spanned by the `n`-particle basis tensors by hypothesis. -/
theorem tmul_basis_mem_span (n : ℕ) (hind : (⊤ : Submodule ℂ (E.pow n).carrier) ≤
    Submodule.span ℂ (Set.range (powVec E b n))) (i : ι) (y : (E.pow n).carrier) :
    b i ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (Set.range (powVec E b (n + 1))) := by
  classical
  refine Submodule.span_induction
    (p := fun z _ => b i ⊗ₜ[ℂ] z ∈ Submodule.span ℂ (Set.range (powVec E b (n + 1))))
    ?_ ?_ ?_ ?_ (hind Submodule.mem_top)
  · rintro z ⟨g, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons i g, by simp⟩
  · simp
  · intro x z _ _ hx hz
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _ hx hz
  · intro c x _ hx
    rw [TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ c hx

/-- **The spanning of the basis tensors.**  Every elementary tensor of `E^{⊗(n+1)}` is in the
span of the basis tensors: by linearity in the head factor, using that `b` spans the
one-particle space, and the induction hypothesis for the tail. -/
theorem tmul_mem_span (n : ℕ) (hind : (⊤ : Submodule ℂ (E.pow n).carrier) ≤
    Submodule.span ℂ (Set.range (powVec E b n))) (a : E.carrier) (y : (E.pow n).carrier) :
    a ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (Set.range (powVec E b (n + 1))) := by
  classical
  have hspan : Submodule.span ℂ (Set.range ⇑b) = ⊤ := by
    have h := Module.Basis.span_eq b.toBasis
    rwa [OrthonormalBasis.coe_toBasis] at h
  refine Submodule.span_induction
    (p := fun u _ => u ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (Set.range (powVec E b (n + 1))))
    ?_ ?_ ?_ ?_ (hspan ▸ Submodule.mem_top)
  · rintro z ⟨i, rfl⟩
    exact tmul_basis_mem_span E b n hind i y
  · simp
  · intro x z _ _ hx hz
    rw [TensorProduct.add_tmul]
    exact Submodule.add_mem _ hx hz
  · intro c x _ hx
    have h : (c • x) ⊗ₜ[ℂ] y = c • (x ⊗ₜ[ℂ] y) := by
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    rw [h]
    exact Submodule.smul_mem _ c hx

/-- **The basis tensors span the tensor power.** -/
theorem span_powVec (b : OrthonormalBasis ι ℂ E.carrier) :
    ∀ n : ℕ, (⊤ : Submodule ℂ (E.pow n).carrier) ≤
      Submodule.span ℂ (Set.range (powVec E b n))
  | 0 => by
      classical
      -- at particle number `0` the space is `ℂ` definitionally, so work there
      change (⊤ : Submodule ℂ ℂ) ≤
        Submodule.span ℂ
          (Set.range (fun f : Fin 0 → ι => (purePow E 0 (fun i => b (f i)) : ℂ)))
      intro z _
      have h1 : (1 : ℂ) ∈ Submodule.span ℂ
          (Set.range (fun f : Fin 0 → ι => (purePow E 0 (fun i => b (f i)) : ℂ))) :=
        Submodule.subset_span ⟨fun i => i.elim0, rfl⟩
      have hz : z = z • (1 : ℂ) := by simp
      rw [hz]
      exact Submodule.smul_mem _ z h1
  | n + 1 => by
      classical
      have hind := span_powVec b n
      intro x _
      have hx : x ∈ Submodule.span ℂ
          {t : E.carrier ⊗[ℂ] (E.pow n).carrier | ∃ a y, a ⊗ₜ[ℂ] y = t} := by
        rw [TensorProduct.span_tmul_eq_top]; trivial
      refine Submodule.span_le.mpr ?_ hx
      rintro t ⟨a, y, rfl⟩
      exact tmul_mem_span E b n hind a y

end Spanning

/-- **The orthonormal basis of the `n`-fold tensor power** induced by a basis `b` of the
one-particle space: the index is the family of one-particle basis labels, read off the
nested presentation `E ⊗ (E ⊗ (⋯ ⊗ ℂ))` from the front. -/
def powOnb (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ) :
    OrthonormalBasis (Fin n → ι) ℂ (E.pow n).carrier :=
  OrthonormalBasis.mk (orthonormal_powVec E b n) (span_powVec E b n)

/-- **The basis vector of a label family is the pure tensor of the corresponding basis
vectors.**  This is the bridge between the abstract basis and the pure tensors that the
permutation and sector chapters use. -/
@[simp] theorem powOnb_apply (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ)
    (f : Fin n → ι) : powOnb E b n f = purePow E n (fun i => b (f i)) :=
  congrFun (OrthonormalBasis.coe_mk (orthonormal_powVec E b n) (span_powVec E b n)) f

/-- **A basis tensor has norm one.** -/
theorem inner_powOnb_self (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ) (f : Fin n → ι) :
    (inner ℂ (purePow E n (fun i => b (f i))) (purePow E n (fun i => b (f i))) : ℂ) = 1 := by
  classical
  simpa using (orthonormal_iff_ite.mp (orthonormal_powVec E b n) f f)

/-- **Two distinct basis tensors are orthogonal.** -/
theorem inner_powOnb_ne (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ) {f g : Fin n → ι}
    (h : f ≠ g) :
    (inner ℂ (purePow E n (fun i => b (f i))) (purePow E n (fun i => b (g i))) : ℂ) = 0 := by
  classical
  simpa [h] using (orthonormal_iff_ite.mp (orthonormal_powVec E b n) f g)

/-- A vector's coordinates in the tensor-power basis are its inner products against the
pure tensors of basis vectors. -/
theorem repr_powOnb (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ)
    (x : (E.pow n).carrier) (f : Fin n → ι) :
    ((powOnb E b n).repr x).ofLp f
      = inner ℂ (purePow E n (fun i => b (f i))) x := by
  classical
  rw [OrthonormalBasis.repr_apply_apply, powOnb_apply]

/-- The basis expansion of a vector in the tensor power.  This is the identity that turns a
statement about arbitrary tensors into a statement about label families. -/
theorem sum_repr_powOnb (b : OrthonormalBasis ι ℂ E.carrier) (n : ℕ)
    (x : (E.pow n).carrier) :
    x = ∑ f : Fin n → ι,
      ((powOnb E b n).repr x).ofLp f • purePow E n (fun i => b (f i)) := by
  classical
  conv_lhs => rw [← (powOnb E b n).sum_repr x]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [powOnb_apply]

end

end BookProof.TensorOnb
