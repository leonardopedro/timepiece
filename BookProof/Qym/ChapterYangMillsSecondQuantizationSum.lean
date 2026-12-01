import BookProof.Qym.ChapterYangMillsOccupationBasis
import BookProof.Toolbox.ChapterTensorGraphCore

/-!
# The sum form `dΓ(A) = Σⱼ A` of second quantization, on the nested tensor presentation

`BookProof.SecondQuantToy.dGammaDiag` quantises only the *product* form `Γ(A)`, whose
eigenvalue on a label family is `∏ⱼ lam (f j)`.  The other form, the **sum form**
`dΓ(A) = Σⱼ A` acting in one tensor slot at a time, is the one the number operator and the
free Hamiltonian are written in, and `BookProof.TensorCore.derPow` already contains it on the
algebraic tensor power of a core — but only there, as a map `D^{⊗n} → H^{⊗n}` with the core
carried along, and nothing in the corpus says what it does to a basis tensor.

This module defines the sum form on the whole `n`-particle space `H^{⊗n}` of the nested
presentation `E ⊗ (E ⊗ (⋯ ⊗ ℂ))` by the Leibniz recursion

> `dΓ(A)⁽⁰⁾ = 0`,  `dΓ(A)⁽ⁿ⁺¹⁾ = A ⊗ 1 + 1 ⊗ dΓ(A)⁽ⁿ⁾`,

which is exactly `derPow` with the core dropped.  It then proves what the recursion means:

* **`dGammaSum_purePow`** — on a pure tensor the operator is the sum over slots,
  `Σⱼ x₀ ⊗ ⋯ ⊗ A xⱼ ⊗ ⋯ ⊗ xₙ₋₁`.  This is the "sum form" the toy module's header records as
  missing for the nested presentation.
* **`dGammaSum_powVec_matrix`** — for a *non-diagonal* one-particle operator, presented by
  its matrix `M` in a Hilbert basis (`A (b i) = Σᵢ' M i' i • b i'`), the image of a basis
  tensor is `Σⱼ Σᵢ' M i' (f j) • (the tensor with label `f j` replaced by `i'`).  Unlike the
  product form this mixes basis tensors across all labels, which is the non-diagonal content.
* `dGammaSum_powVec_diag` — for a diagonal `A` it is diagonal, with the *sum* of the
  one-particle eigenvalues over the labels (compare `dGammaDiag`'s *product*).
* `dGammaSum_orbitSum`, `dGammaSector_occVecGen` — on the occupation basis of the symmetric
  sector the diagonal action is multiplication by `Σᵢ kᵢ λᵢ`; together with
  `BookProof.OccupationBasis.occOnbGen` this identifies the sum form on `ℓ²(occIndex n)`.
* `dGammaSum_permOp`, `dGammaSum_mem_sector`, `dGammaSector` — the sum form commutes with the
  permutation action (each slot is treated the same way), hence preserves the symmetric
  sector and descends to an operator on it.  Note this needs **no** hypothesis on `A`: the
  sum form is permutation-invariant even when `A` is not normal.
* `dGammaSum_add`, `dGammaSum_id_apply` — it is additive in `A`, and `dΓ(1)` is the degree
  operator `n • id`, i.e. the number operator.
* `dGammaSum_inclPow` — on the algebraic tensor power of a core it agrees with `derPow`, so
  the domain and essential-self-adjointness theory already built for `derPow` applies.

## Honest boundary

Only the *algebraic* operator is defined here: nothing is claimed about boundedness,
closedness, self-adjointness, or a Friedrichs extension of `dΓ(A)` at this level.  The
identity `dΓ(A) = d/dt Γ(e^{tA})|_{t=0}` — the bridge between the sum and the product form —
is not formalised; the two forms are compared only through their diagonal eigenvalues, which
differ (`Σⱼ λ (f j)` here, `∏ⱼ λ (f j)` in the toy).  Nothing here is instantiated at the
`99`-mode QYM space; the sector results are stated for an arbitrary inner product space.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantSum

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.TensorOnb BookProof.PermSector
export BookProof.OccupationGeneral (orbitSum occFun)
open BookProof.ReducedEsa

noncomputable section

universe u

section Definition

variable (Hs : BookProof.TensorCore.IPSpace)

/-- **The sum-form second quantization** `dΓ(A)⁽ⁿ⁾` on the nested tensor presentation, by the
Leibniz recursion `dΓ⁽ⁿ⁺¹⁾ = A ⊗ 1 + 1 ⊗ dΓ⁽ⁿ⁾`. -/
def dGammaSum (A : Hs.carrier →ₗ[ℂ] Hs.carrier) : ∀ n : ℕ,
    (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier
  | 0 => 0
  | (n + 1) =>
      TensorProduct.map A (LinearMap.id : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier)
        + TensorProduct.map (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) (dGammaSum A n)

@[simp] theorem dGammaSum_zero (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (x : (Hs.pow 0).carrier) : dGammaSum Hs A 0 x = 0 := rfl

@[simp] theorem dGammaSum_succ_apply (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (x : Hs.carrier ⊗[ℂ] (Hs.pow n).carrier) :
    dGammaSum Hs A (n + 1) x
      = TensorProduct.map A (LinearMap.id : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier) x
        + TensorProduct.map (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier)
            (dGammaSum Hs A n) x := rfl

@[simp] theorem dGammaSum_tmul (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (a : Hs.carrier) (b : (Hs.pow n).carrier) :
    dGammaSum Hs A (n + 1) (a ⊗ₜ[ℂ] b)
      = (A a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] dGammaSum Hs A n b := by
  rw [dGammaSum_succ_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.id_apply]

/-! ## Pure tensors -/

/-- Replacing the head coordinate of a pure tensor. -/
theorem purePow_update_zero {n : ℕ} (f : Fin (n + 1) → Hs.carrier) (v : Hs.carrier) :
    purePow Hs (n + 1) (Function.update f 0 v) = v ⊗ₜ[ℂ] purePow Hs n (Fin.tail f) := by
  rw [purePow_succ, Fin.tail_update_zero, Function.update_self]

/-- Replacing a tail coordinate of a pure tensor. -/
theorem purePow_update_succ {n : ℕ} (f : Fin (n + 1) → Hs.carrier) (j : Fin n)
    (v : Hs.carrier) :
    purePow Hs (n + 1) (Function.update f j.succ v)
      = f 0 ⊗ₜ[ℂ] purePow Hs n (Function.update (Fin.tail f) j v) := by
  rw [purePow_succ, Fin.tail_update_succ,
    Function.update_of_ne (Fin.succ_ne_zero j).symm v f]

/-- **Replacing one coordinate is additive** in the replacement. -/
theorem purePow_update_add : ∀ (n : ℕ) (f : Fin n → Hs.carrier) (j : Fin n)
    (u v : Hs.carrier),
    purePow Hs n (Function.update f j (u + v))
      = purePow Hs n (Function.update f j u) + purePow Hs n (Function.update f j v)
  | 0, _, j, _, _ => j.elim0
  | n + 1, f, j, u, v => by
      cases j using Fin.cases with
      | zero => rw [purePow_update_zero, purePow_update_zero, purePow_update_zero,
          TensorProduct.add_tmul]
      | succ k => rw [purePow_update_succ, purePow_update_succ, purePow_update_succ,
          purePow_update_add n (Fin.tail f) k u v, TensorProduct.tmul_add]

/-- **Replacing one coordinate is homogeneous** in the replacement. -/
theorem purePow_update_smul_gen : ∀ (n : ℕ) (f : Fin n → Hs.carrier) (j : Fin n)
    (c : ℂ) (w : Hs.carrier),
    purePow Hs n (Function.update f j (c • w)) = c • purePow Hs n (Function.update f j w)
  | 0, _, j, _, _ => j.elim0
  | n + 1, f, j, c, w => by
      cases j using Fin.cases with
      | zero => rw [purePow_update_zero, purePow_update_zero, TensorProduct.smul_tmul,
          TensorProduct.tmul_smul]
      | succ k => rw [purePow_update_succ, purePow_update_succ,
          purePow_update_smul_gen n (Fin.tail f) k c w, TensorProduct.tmul_smul]

/-- Rescaling the coordinate a pure tensor carries. -/
theorem purePow_update_smul {n : ℕ} (f : Fin n → Hs.carrier) (j : Fin n) (c : ℂ) :
    purePow Hs n (Function.update f j (c • f j)) = c • purePow Hs n f := by
  rw [purePow_update_smul_gen, Function.update_eq_self]

/-- **Replacing one coordinate of a pure tensor is a linear map** in the replacement. -/
def purePowUpdate {n : ℕ} (f : Fin n → Hs.carrier) (j : Fin n) :
    Hs.carrier →ₗ[ℂ] (Hs.pow n).carrier where
  toFun w := purePow Hs n (Function.update f j w)
  map_add' u v := purePow_update_add Hs n f j u v
  map_smul' c w := purePow_update_smul_gen Hs n f j c w

@[simp] theorem purePowUpdate_apply {n : ℕ} (f : Fin n → Hs.carrier) (j : Fin n)
    (w : Hs.carrier) :
    purePowUpdate Hs f j w = purePow Hs n (Function.update f j w) := rfl

/-- **The sum form on a pure tensor is the sum over slots.** -/
theorem dGammaSum_purePow (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (f : Fin n → Hs.carrier) :
    dGammaSum Hs A n (purePow Hs n f)
      = ∑ j : Fin n, purePow Hs n (Function.update f j (A (f j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [purePow_succ, dGammaSum_tmul, ih, TensorProduct.tmul_sum, Fin.sum_univ_succ,
        purePow_update_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [purePow_update_succ]
      rfl

/-! ## The action on a Hilbert basis, diagonal and not -/

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Over a basis, updating a label family and applying the basis differ by updating the
family of basis vectors. -/
theorem label_update (b : OrthonormalBasis ι ℂ Hs.carrier) {n : ℕ} (f : Fin n → ι)
    (j : Fin n) (i' : ι) :
    (fun i => b (Function.update f j i' i))
      = Function.update (fun i => b (f i)) j (b i') := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

omit [DecidableEq ι] in
/-- The basis tensor of an updated label family is the pure tensor with that coordinate
replaced by the corresponding basis vector. -/
theorem powVec_update (b : OrthonormalBasis ι ℂ Hs.carrier) {n : ℕ} (f : Fin n → ι)
    (j : Fin n) (i' : ι) :
    powVec Hs b n (Function.update f j i')
      = purePow Hs n (Function.update (fun i => b (f i)) j (b i')) := by
  rw [powVec, label_update]

omit [DecidableEq ι] in
/-- **A diagonal one-particle operator acts diagonally, with the sum of its eigenvalues over
the labels.**  This is the sum form's eigenvalue, to be compared with the product form's
`∏ⱼ lam (f j)`. -/
theorem dGammaSum_powVec_diag (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (b : OrthonormalBasis ι ℂ Hs.carrier) (lam : ι → ℂ) (hA : ∀ i, A (b i) = lam i • b i)
    (n : ℕ) (f : Fin n → ι) :
    dGammaSum Hs A n (powVec Hs b n f) = (∑ j : Fin n, lam (f j)) • powVec Hs b n f := by
  rw [powVec, dGammaSum_purePow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA (f j), purePow_update_smul_gen, Function.update_eq_self]

omit [DecidableEq ι] in
/-- **A general one-particle operator mixes the labels**: on a basis tensor it is the sum over
slots and over the matrix column of the slot's label, each term the tensor with that label
replaced by the column index. -/
theorem dGammaSum_powVec_matrix (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (b : OrthonormalBasis ι ℂ Hs.carrier) (M : ι → ι → ℂ)
    (hA : ∀ i, A (b i) = ∑ i', M i' i • b i') (n : ℕ) (f : Fin n → ι) :
    dGammaSum Hs A n (powVec Hs b n f)
      = ∑ j : Fin n, ∑ i' : ι, M i' (f j) • powVec Hs b n (Function.update f j i') := by
  rw [powVec, dGammaSum_purePow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show A (b (f j)) = ∑ i' : ι, M i' (f j) • b i' from hA (f j), ← purePowUpdate_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [map_smul, powVec_update]
  rfl

/-! ## The double counting behind the occupation weight -/

/-- **Summing a label weight over the positions is summing it against the occupation
numbers.** -/
theorem sum_lam_comp_eq (lam : ι → ℂ) {n : ℕ} (f : Fin n → ι) (k : ι → ℕ)
    (hf : BookProof.OccupationGeneral.occFun f = k) :
    ∑ j : Fin n, lam (f j) = ∑ i : ι, (k i : ℂ) * lam i := by
  classical
  have hcard : ∀ i : ι, (Finset.univ.filter fun j : Fin n => f j = i).card = k i := by
    intro i
    rw [← congrFun hf i]
    rfl
  have h1 : ∀ j : Fin n, lam (f j) = ∑ i : ι, (if f j = i then lam i else 0) := by
    intro j
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hi
      rw [if_neg (fun h => hi h.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ j : Fin n, lam (f j)
      = ∑ j : Fin n, ∑ i : ι, (if f j = i then lam i else 0) :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ i : ι, ∑ j : Fin n, (if f j = i then lam i else 0) := Finset.sum_comm
    _ = ∑ i : ι, (k i : ℂ) * lam i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard i]

/-- **The sum form on an orbit sum.**  For a diagonal `A` all basis tensors of one occupation
have the same eigenvalue `Σᵢ kᵢ λᵢ`, so the orbit sum is an eigenvector. -/
theorem dGammaSum_orbitSum (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (b : OrthonormalBasis ι ℂ Hs.carrier) (lam : ι → ℂ) (hA : ∀ i, A (b i) = lam i • b i)
    (n : ℕ) (k : ι → ℕ) :
    dGammaSum Hs A n (orbitSum Hs b n k)
      = (∑ i : ι, (k i : ℂ) * lam i) • orbitSum Hs b n k := by
  classical
  rw [orbitSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hw : (∑ j : Fin n, lam (f j)) = ∑ i : ι, (k i : ℂ) * lam i :=
    sum_lam_comp_eq lam f k (Finset.mem_filter.mp hf).2
  rw [dGammaSum_powVec_diag Hs A b lam hA n f, hw]

end Definition

section Algebra

variable (Hs : BookProof.TensorCore.IPSpace)

/-- **The sum form is additive in the one-particle operator.** -/
theorem dGammaSum_add (A B : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    dGammaSum Hs (A + B) n = dGammaSum Hs A n + dGammaSum Hs B n := by
  refine linearMap_ext_purePow Hs ?_
  intro f
  rw [dGammaSum_purePow, LinearMap.add_apply, dGammaSum_purePow, dGammaSum_purePow,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.add_apply, purePow_update_add]

/-- The sum form is homogeneous in the one-particle operator. -/
theorem dGammaSum_smul (c : ℂ) (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    dGammaSum Hs (c • A) n = c • dGammaSum Hs A n := by
  refine linearMap_ext_purePow Hs ?_
  intro f
  rw [LinearMap.smul_apply, dGammaSum_purePow, dGammaSum_purePow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [LinearMap.smul_apply]
  exact purePow_update_smul_gen Hs n f j c (A (f j))

/-- **`dΓ(1)` is the number operator**: on the `n`-particle space the sum form of the
identity multiplies by `n`. -/
theorem dGammaSum_id_apply (n : ℕ) (x : (Hs.pow n).carrier) :
    dGammaSum Hs (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) n x = (n : ℂ) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b
        have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
        rw [dGammaSum_tmul, LinearMap.id_apply, ih, TensorProduct.tmul_smul, hcast, add_smul,
          one_smul]
        exact add_comm _ _
      · intro u v hu hv
        rw [map_add, hu, hv, smul_add]

end Algebra

section Permutation

variable (Hs : BookProof.TensorCore.IPSpace)

/-- Replacing a coordinate and permuting the positions commute, in the form needed to compare
the two sides of the commutation with the permutation action. -/
theorem update_comp_perm {n : ℕ} (f : Fin n → Hs.carrier) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (v : Hs.carrier) :
    (Function.update f (σ j) v) ∘ σ = Function.update (f ∘ σ) j v := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · have h' : σ i ≠ σ j := fun hh => h (σ.injective hh)
    simp [Function.comp_apply, h, h']

/-- **The sum form commutes with the permutation action**, for every one-particle operator:
each slot is treated in the same way, so relabelling the slots commutes with the sum. -/
theorem dGammaSum_permOp (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (dGammaSum Hs A n).comp (permOp Hs n σ).toLinearMap
      = (permOp Hs n σ).toLinearMap.comp (dGammaSum Hs A n) := by
  have hperm : ∀ g : Fin n → Hs.carrier,
      (permOp Hs n σ).toLinearMap (purePow Hs n g) = purePow Hs n (g ∘ σ) :=
    fun g => permOp_purePow Hs n σ g
  refine linearMap_ext_purePow Hs ?_
  intro f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hperm, dGammaSum_purePow, dGammaSum_purePow,
    map_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hperm, update_comp_perm]
  rfl

/-- The pointwise form of the commutation with the permutation action. -/
theorem dGammaSum_permOp_apply (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : (Hs.pow n).carrier) :
    dGammaSum Hs A n (permOp Hs n σ x) = permOp Hs n σ (dGammaSum Hs A n x) :=
  LinearMap.congr_fun (dGammaSum_permOp Hs A n σ) x

/-- **The sum form preserves the symmetric sector**, with no hypothesis on `A`. -/
theorem dGammaSum_mem_sector (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    {x : (Hs.pow n).carrier} (hx : x ∈ sector (bosonicProj Hs n)) :
    dGammaSum Hs A n x ∈ sector (bosonicProj Hs n) := by
  rw [mem_bosonicSector_iff] at hx ⊢
  intro σ
  rw [← dGammaSum_permOp_apply Hs A n σ x, hx]

/-- **The sum form on the symmetric sector.** -/
def dGammaSector (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    sector (bosonicProj Hs n) →ₗ[ℂ] sector (bosonicProj Hs n) where
  toFun x := ⟨dGammaSum Hs A n x.1, dGammaSum_mem_sector Hs A n x.2⟩
  map_add' x y := Subtype.ext (map_add (dGammaSum Hs A n) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (dGammaSum Hs A n) c x.1)

@[simp] theorem dGammaSector_apply (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (x : sector (bosonicProj Hs n)) :
    ((dGammaSector Hs A n x : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = dGammaSum Hs A n x.1 := rfl

section Occupation

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The sum form on the normalised occupation basis** is the diagonal weight
`Σᵢ kᵢ λᵢ`. -/
theorem dGammaSector_occVecGen (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (b : OrthonormalBasis ι ℂ Hs.carrier) (lam : ι → ℂ) (hA : ∀ i, A (b i) = lam i • b i)
    (n : ℕ) (k : BookProof.OccupationBasis.occIndex (ι := ι) n) :
    ((dGammaSector Hs A n (BookProof.OccupationBasis.occVecGen Hs b n k)
        : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = (∑ i : ι, (k.1 i : ℂ) * lam i) •
          (BookProof.OccupationBasis.occVecGen Hs b n k : (Hs.pow n).carrier) := by
  have hcoe : ((BookProof.OccupationBasis.occVecGen Hs b n k : sector (bosonicProj Hs n))
      : (Hs.pow n).carrier)
      = BookProof.OccupationBasis.occWeightGen n k • orbitSum Hs b n k.1 := rfl
  rw [dGammaSector_apply, hcoe, map_smul, dGammaSum_orbitSum Hs A b lam hA n k.1, smul_smul,
    smul_smul, mul_comm]

end Occupation

end Permutation

section Bridge

variable (Hs : BookProof.TensorCore.IPSpace)

/-- **Agreement with the core-level `derPow`**: if `A'` extends the core operator `A`, the sum
form on the whole space restricts to the sector derivation on the algebraic tensor power of
the core, so the domain and essential-self-adjointness theory of `derPow` applies to it. -/
theorem dGammaSum_inclPow (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
    (A' : Hs.carrier →ₗ[ℂ] Hs.carrier) (hA : ∀ a : D₂, A' (a : Hs.carrier) = A a) :
    ∀ (n : ℕ) (x : ((domSpace Hs D₂).pow n)),
      dGammaSum Hs A' n (inclPow Hs D₂ n x) = derPow Hs D₂ A n x
  | 0, _ => by simp
  | n + 1, x => by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b
        rw [inclPow_tmul, dGammaSum_tmul, hA a, dGammaSum_inclPow D₂ A A' hA n b,
          derPow_tmul]
      · intro u v hu hv
        rw [map_add, map_add, hu, hv, map_add]

end Bridge

end

end BookProof.SecondQuantSum
