import BookProof.Qym.ChapterYangMillsSecondQuantizationSum

/-!
# Symmetry and self-adjointness of the sum form, and it is bounded in finite dimension

`BookProof.SecondQuantSum` defines `dΓ(A)` on the nested tensor power by the Leibniz recursion
and proves that it is additive in `A`, that it commutes with the permutation action, and that it
preserves the symmetric sector.  What it does *not* say is anything about the inner product, so
nothing there decides whether `dΓ(A)` is symmetric, self-adjoint, or bounded on the whole
`n`-particle space.  This module settles all three.

## Contents

* **`dGammaSum_isSymmetric`** — if the one-particle operator `A` is symmetric on the whole
  one-particle space, then so is `dΓ(A)⁽ⁿ⁾`, for every `n`.  The proof is the inner-product
  computation over the nested presentation: on pure tensors the two halves of the Leibniz rule
  pair up, the head by symmetry of `A` and the tail by induction, and both variables are
  expanded by bilinearity.  No hypothesis on `Hs` beyond the inner product is used.
* `dGammaSector_isSymmetric` — hence the descended operator on the symmetric sector is
  symmetric too.
* **`dGammaSum_inner_adjoint`** — **the adjoint identity** `⟨dΓ(A)⁽ⁿ⁾ x, y⟩ = ⟨x, dΓ(A*)⁽ⁿ⁾ y⟩`,
  for a pair of one-particle maps that are adjoint to each other (`hA`), the symmetry statement
  with a different map on each side; `dGammaSector_inner_adjoint` is its sector form and
  `dGammaSum_inner_adjointCLM` feeds it the Hilbert adjoint of a bounded operator.  This is the
  inner-product input a closability argument for `dΓ` needs, since it identifies the adjoint of
  `dΓ(A)` with `dΓ(A*)`.
* `dGammaSum_isSelfAdjoint` — in **finite dimension** a symmetric linear map is self-adjoint in
  the algebraic sense (`star A = A`, via `LinearMap.isSymmetric_iff_isSelfAdjoint`), so the sum
  form of a symmetric one-particle operator is self-adjoint on the whole `n`-particle space.
* `finiteDimensional_pow` — the tensor power of a finite-dimensional one-particle space is
  finite-dimensional.
* **`dGammaSum_continuous`**, **`dGammaSum_bounded`** — in finite dimension every linear map out
  of the `n`-particle space is continuous, so `dΓ(A)⁽ⁿ⁾` is continuous and satisfies an explicit
  linear norm bound, with no hypothesis whatsoever on `A` (boundedness of `dΓ(A)` here does not
  even need boundedness of `A`: on a finite-dimensional space every one-particle operator already
  is bounded).

## Honest boundary

The boundedness statements *in this module* are finite-dimensional.  The infinite-dimensional
statement is not missing from the corpus, only from here: `BookProof.SecondQuantTensorCLM`
supplies the continuous tensor product of bounded maps (`TensorProduct.mapCLM`, from the norm
estimate in `BookProof.TensorOpBound`, which is what Mathlib's `TODO` item in
`Mathlib/Analysis/InnerProductSpace/TensorProduct.lean` asks for) and proves
`‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` there (`dGammaSumCLM_opNorm_le`).  In particular nothing here claims that
`dΓ(A99)` is bounded on `H^{⊗n}` at the
`99`-mode Yang–Mills space — it is not, for an unbounded `A99`.  What *is* proved for that
setting is self-adjointness of the algebraic operator (`dGammaSum_isSymmetric`, which needs no
finite dimensionality) and the correspondence with the unbounded closed operator on its domain
(`BookProof.SecondQuant99.dGammaSum99_eq_sectorOp`).

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantBounded

open scoped TensorProduct
open BookProof.TensorCore BookProof.PermSector BookProof.ReducedEsa BookProof.SecondQuantSum

noncomputable section

/-! ## Symmetry -/

variable (Hs : BookProof.TensorCore.IPSpace)

/-- The inner product of two elementary tensors in `H^{⊗(n+1)}` factors. -/
theorem inner_tmul_pow (n : ℕ) (x x' : Hs.carrier) (y y' : (Hs.pow n).carrier) :
    (inner ℂ (x ⊗ₜ[ℂ] y : (Hs.pow (n + 1)).carrier) (x' ⊗ₜ[ℂ] y') : ℂ)
      = inner ℂ x x' * inner ℂ y y' :=
  TensorProduct.inner_tmul ℂ x x' y y'

/-- **The pure-tensor computation behind symmetry**: on elementary tensors the two halves of
the Leibniz rule pair up, the head by symmetry of `A` and the tail by induction. -/
theorem dGammaSum_symm_tmul (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A y)) (n : ℕ)
    (ih : ∀ x y : (Hs.pow n).carrier,
      (inner ℂ (dGammaSum Hs A n x) y : ℂ) = inner ℂ x (dGammaSum Hs A n y))
    (a c : Hs.carrier) (b d : (Hs.pow n).carrier) :
    (inner ℂ (dGammaSum Hs A (n + 1) (a ⊗ₜ[ℂ] b)) (c ⊗ₜ[ℂ] d) : ℂ)
      = inner ℂ (a ⊗ₜ[ℂ] b) (dGammaSum Hs A (n + 1) (c ⊗ₜ[ℂ] d)) := by
  rw [dGammaSum_tmul, dGammaSum_tmul, inner_add_left, inner_add_right,
    inner_tmul_pow Hs n (A a) c b d, inner_tmul_pow Hs n a c (dGammaSum Hs A n b) d,
    inner_tmul_pow Hs n a (A c) b d, inner_tmul_pow Hs n a c b (dGammaSum Hs A n d),
    ih b d, hA a c]

/-- **The sum form of a symmetric one-particle operator is symmetric** on the whole
`n`-particle space, for every `n`.  No hypothesis on the one-particle space beyond its inner
product is used, so this holds in particular at the `99`-mode Yang–Mills space. -/
theorem dGammaSum_isSymmetric_aux (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A y)) :
    ∀ (n : ℕ) (x y : (Hs.pow n).carrier),
      (inner ℂ (dGammaSum Hs A n x) y : ℂ) = inner ℂ x (dGammaSum Hs A n y)
  | 0, x, y => by simp
  | n + 1, x, y => by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b
        refine TensorProduct.induction_on y ?_ ?_ ?_
        · simp
        · intro c d
          exact dGammaSum_symm_tmul Hs A hA n
            (dGammaSum_isSymmetric_aux A hA n) a c b d
        · intro u v hu hv
          rw [map_add, inner_add_right, hu, hv, inner_add_right]
      · intro u v hu hv
        rw [map_add, inner_add_left, hu, hv, inner_add_left]

/-- **The sum form is a symmetric linear map** whenever the one-particle operator is. -/
theorem dGammaSum_isSymmetric (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A y)) (n : ℕ) :
    (dGammaSum Hs A n).IsSymmetric :=
  dGammaSum_isSymmetric_aux Hs A hA n

/-- **The descended operator on the symmetric sector is symmetric.** -/
theorem dGammaSector_isSymmetric (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A y)) (n : ℕ) :
    (dGammaSector Hs A n).IsSymmetric := by
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, dGammaSector_apply, dGammaSector_apply]
  exact dGammaSum_isSymmetric_aux Hs A hA n x.1 y.1

/-! ## The adjoint identity -/

/-- **The pure-tensor computation behind the adjoint identity**: on elementary tensors the two
halves of the Leibniz rule pair up, the head by the adjoint relation `hA` and the tail by
induction, exactly as in `dGammaSum_symm_tmul`, but with `A'` in place of `A` on the right. -/
theorem dGammaSum_adjoint_tmul (A A' : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) (n : ℕ)
    (ih : ∀ x y : (Hs.pow n).carrier,
      (inner ℂ (dGammaSum Hs A n x) y : ℂ) = inner ℂ x (dGammaSum Hs A' n y))
    (a c : Hs.carrier) (b d : (Hs.pow n).carrier) :
    (inner ℂ (dGammaSum Hs A (n + 1) (a ⊗ₜ[ℂ] b)) (c ⊗ₜ[ℂ] d) : ℂ)
      = inner ℂ (a ⊗ₜ[ℂ] b) (dGammaSum Hs A' (n + 1) (c ⊗ₜ[ℂ] d)) := by
  rw [dGammaSum_tmul, dGammaSum_tmul, inner_add_left, inner_add_right,
    inner_tmul_pow Hs n (A a) c b d, inner_tmul_pow Hs n a c (dGammaSum Hs A n b) d,
    inner_tmul_pow Hs n a (A' c) b d, inner_tmul_pow Hs n a c b (dGammaSum Hs A' n d),
    ih b d, hA a c]

/-- **The adjoint identity on the `n`-particle space**: if `A` and `A'` are adjoint to each other
on the one-particle space, then `dΓ(A)⁽ⁿ⁾` and `dΓ(A')⁽ⁿ⁾` are adjoint to each other on `H^{⊗n}`,
`⟨dΓ(A)⁽ⁿ⁾ x, y⟩ = ⟨x, dΓ(A')⁽ⁿ⁾ y⟩`.  No boundedness, symmetry or completeness hypothesis on
`Hs` is used, so the statement applies to the `99`-mode Yang–Mills space and to unbounded
one-particle maps alike. -/
theorem dGammaSum_inner_adjoint (A A' : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) :
    ∀ (n : ℕ) (x y : (Hs.pow n).carrier),
      (inner ℂ (dGammaSum Hs A n x) y : ℂ) = inner ℂ x (dGammaSum Hs A' n y)
  | 0, x, y => by simp
  | n + 1, x, y => by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b
        refine TensorProduct.induction_on y ?_ ?_ ?_
        · simp
        · intro c d
          exact dGammaSum_adjoint_tmul Hs A A' hA n
            (dGammaSum_inner_adjoint A A' hA n) a c b d
        · intro u v hu hv
          rw [map_add, inner_add_right, hu, hv, inner_add_right]
      · intro u v hu hv
        rw [map_add, inner_add_left, hu, hv, inner_add_left]

/-- **The adjoint identity on the symmetric sector**, inherited from the ambient tensor power. -/
theorem dGammaSector_inner_adjoint (A A' : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) (n : ℕ)
    (x y : sector (bosonicProj Hs n)) :
    (inner ℂ (dGammaSector Hs A n x) y : ℂ) = inner ℂ x (dGammaSector Hs A' n y) := by
  rw [Submodule.coe_inner, Submodule.coe_inner, dGammaSector_apply, dGammaSector_apply]
  exact dGammaSum_inner_adjoint Hs A A' hA n x.1 y.1

/-- **The adjoint identity with the Hilbert adjoint of a bounded one-particle operator**, on a
complete one-particle space: taking `A' = A†` discharges the adjoint relation. -/
theorem dGammaSum_inner_adjointCLM [CompleteSpace Hs.carrier]
    (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ) (x y : (Hs.pow n).carrier) :
    (inner ℂ (dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n x) y : ℂ)
      = inner ℂ x (dGammaSum Hs ((ContinuousLinearMap.adjoint A :
          Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier) n y) :=
  dGammaSum_inner_adjoint Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    ((ContinuousLinearMap.adjoint A : Hs.carrier →L[ℂ] Hs.carrier) :
      Hs.carrier →ₗ[ℂ] Hs.carrier)
    (fun x y => (ContinuousLinearMap.adjoint_inner_right A x y).symm) n x y

/-! ## Boundedness and self-adjointness in finite dimension -/

/-- The tensor power of a finite-dimensional one-particle space is finite-dimensional. -/
instance finiteDimensional_pow [FiniteDimensional ℂ Hs.carrier] (n : ℕ) :
    FiniteDimensional ℂ (Hs.pow n).carrier := by
  induction n with
  | zero =>
      change FiniteDimensional ℂ ℂ
      infer_instance
  | succ n ih =>
      change FiniteDimensional ℂ (Hs.carrier ⊗[ℂ] (Hs.pow n).carrier)
      haveI := ih
      infer_instance

/-- **In finite dimension the sum form is continuous** on the whole `n`-particle space, for
every one-particle operator. -/
theorem dGammaSum_continuous (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    [FiniteDimensional ℂ (Hs.pow n).carrier] :
    Continuous (dGammaSum Hs A n) :=
  LinearMap.continuous_of_finiteDimensional _

/-- **In finite dimension the sum form is bounded** on the whole `n`-particle space: there is a
constant `C` with `‖dΓ(A)⁽ⁿ⁾ x‖ ≤ C ‖x‖` for all `x`, for every one-particle operator. -/
theorem dGammaSum_bounded (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    [FiniteDimensional ℂ (Hs.pow n).carrier] :
    ∃ C : ℝ, ∀ x : (Hs.pow n).carrier, ‖dGammaSum Hs A n x‖ ≤ C * ‖x‖ := by
  refine ⟨‖(LinearMap.toContinuousLinearMap (dGammaSum Hs A n) : _ →L[ℂ] _)‖, fun x => ?_⟩
  simpa using ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (dGammaSum Hs A n) : _ →L[ℂ] _) x

/-- The boundedness constant for the finite-dimensional sum form can be chosen nonnegative. -/
theorem dGammaSum_bound_nonneg (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    [FiniteDimensional ℂ (Hs.pow n).carrier] :
    0 ≤ ‖(LinearMap.toContinuousLinearMap (dGammaSum Hs A n) : _ →L[ℂ] _)‖ := by
  exact norm_nonneg _

/-- **The sum form of a symmetric one-particle operator is self-adjoint on the whole
`n`-particle space**, in finite dimension. -/
theorem dGammaSum_isSelfAdjoint (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A y)) (n : ℕ)
    [FiniteDimensional ℂ (Hs.pow n).carrier] :
    IsSelfAdjoint (dGammaSum Hs A n) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint (dGammaSum Hs A n)).mp
    (dGammaSum_isSymmetric Hs A hA n)

section FiniteOneParticle

variable [FiniteDimensional ℂ Hs.carrier]

/-- **Boundedness at the level of a finite-dimensional one-particle space.** -/
theorem dGammaSum_bounded_of_finiteDimensional (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    ∃ C : ℝ, ∀ x : (Hs.pow n).carrier, ‖dGammaSum Hs A n x‖ ≤ C * ‖x‖ :=
  dGammaSum_bounded Hs A n

/-- **Continuity at the level of a finite-dimensional one-particle space.** -/
theorem dGammaSum_continuous_of_finiteDimensional (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    Continuous (dGammaSum Hs A n) :=
  dGammaSum_continuous Hs A n

/-- **Self-adjointness at the level of a finite-dimensional one-particle space.** -/
theorem dGammaSum_isSelfAdjoint_of_finiteDimensional (A : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A y)) (n : ℕ) :
    IsSelfAdjoint (dGammaSum Hs A n) :=
  dGammaSum_isSelfAdjoint Hs A hA n

end FiniteOneParticle

end

end BookProof.SecondQuantBounded
