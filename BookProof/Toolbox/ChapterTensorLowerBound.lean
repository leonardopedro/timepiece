import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The tensor lower bound

If a symmetric one-particle operator `A` on `E` satisfies `c ‖u‖² ≤ Re ⟨u, A u⟩` for every `u`, then
the same bound holds for `A ⊗ id` on the algebraic tensor product `E ⊗ F`:

    c ‖z‖² ≤ Re ⟨z, (A ⊗ id) z⟩.

The proof reduces an arbitrary `z` to a finite orthonormal slice: `z` lies in `E' ⊗ F'` for
finite-dimensional submodules (`TensorProduct.exists_finite_submodule_of_setFinite`), the second
factor has a finite orthonormal basis (`stdOrthonormalBasis`), and on such a slice the tensor
quadratic form is the sum of the one-particle forms of the coefficients while the norm is the sum of
their squared norms, so the bound is termwise.

This is the missing lemma of `CONSOLIDATED_PLAN.md` §2026-11-30h: it is what turns a one-particle
gap into the sectorwise gap `hsector` of the λφ⁴ `Q2` track.  Nothing is assumed beyond inner
product algebra; there is no spectral theory, no matrix algebra and no completeness hypothesis.
-/


open scoped TensorProduct ComplexOrder

namespace BookProof.TensorBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The squared norm of a finite sum of tensors against an orthonormal family in the second
factor is the sum of the squared norms of the coefficients. -/
theorem norm_sq_sum_tmul_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → F)
    (hf : ∀ i j : ι, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0) (u : ι → E) :
    RCLike.re (inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j) (∑ j, u j ⊗ₜ[ℂ] f j)) = ∑ j, ‖u j‖ ^ 2 := by
  have h1 : RCLike.re (inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j) (∑ j, u j ⊗ₜ[ℂ] f j))
      = ∑ j, RCLike.re (∑ i,
          inner ℂ (u i) (u j) * (if i = j then (1 : ℂ) else 0)) := by
    simp only [inner_sum, sum_inner, TensorProduct.inner_tmul, hf, map_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
    exact inner_self_eq_norm_sq (u j)
  · intro i _ hij
    simp [hij]
  · intro hj
    simp at hj

/-- The tensor quadratic form of a finite sum against an orthonormal family in the second factor is
the sum of the one-particle quadratic forms of the coefficients. -/
theorem inner_sum_tmul_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → F)
    (hf : ∀ i j : ι, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0)
    (u : ι → E) (A : E →ₗ[ℂ] E) :
    inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j)
        (TensorProduct.map A LinearMap.id (∑ j, u j ⊗ₜ[ℂ] f j))
      = ∑ j, inner ℂ (u j) (A (u j)) := by
  rw [map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← inner_conj_symm (𝕜 := ℂ)]
  simp only [inner_sum, map_sum, inner_conj_symm]
  rw [Finset.sum_eq_single j]
  · rw [TensorProduct.inner_tmul, hf, if_pos rfl, mul_one]
  · intro i _ hij
    rw [TensorProduct.inner_tmul, hf, if_neg hij, mul_zero]
  · intro hj
    simp at hj

/-- **The finite-slice tensor lower bound.**  A quadratic lower bound for a one-particle operator
survives tensoring with the identity on a finite orthonormal slice. -/
theorem tensor_lower_bound_orthonormal {c : ℝ} {A : E →ₗ[ℂ] E}
    (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ RCLike.re (inner ℂ u (A u)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → F)
    (hf : ∀ i j : ι, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0) (u : ι → E) :
    c * ‖(∑ j, u j ⊗ₜ[ℂ] f j : E ⊗[ℂ] F)‖ ^ 2
      ≤ RCLike.re (inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j)
          (TensorProduct.map A LinearMap.id (∑ j, u j ⊗ₜ[ℂ] f j))) := by
  rw [show ‖(∑ j, u j ⊗ₜ[ℂ] f j : E ⊗[ℂ] F)‖ ^ 2
      = RCLike.re (inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j) (∑ j, u j ⊗ₜ[ℂ] f j))
      from (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
    norm_sq_sum_tmul_orthonormal f hf u, inner_sum_tmul_orthonormal f hf u A,
    map_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hA (u j)

/-- **Reduction to the finite orthonormal slice.**  Every tensor lies in the tensor product of
finite-dimensional submodules of the two factors, where the second factor has a finite orthonormal
basis. -/
theorem exists_orthonormal_expansion (z : E ⊗[ℂ] F) :
    ∃ (n : ℕ) (f : Fin n → F) (u : Fin n → E),
      (∀ i j : Fin n, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0) ∧
        z = ∑ j, u j ⊗ₜ[ℂ] f j := by
  classical
  obtain ⟨E', F', hE', hF', hz⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {z} (Set.finite_singleton z)
  obtain ⟨y, rfl⟩ := Set.singleton_subset_iff.mp hz
  haveI := hE'
  haveI := hF'
  obtain e := stdOrthonormalBasis ℂ E'
  obtain f := stdOrthonormalBasis ℂ F'
  refine ⟨Module.finrank ℂ F', fun j => (f j : F),
    fun j => ∑ i, (e.toBasis.tensorProduct f.toBasis).repr y (i, j) • (e i : E),
    ?_, ?_⟩
  · intro i j
    simpa using f.inner_eq_ite i j
  · conv_lhs => rw [← (e.toBasis.tensorProduct f.toBasis).sum_repr y]
    simp only [map_sum, map_smul, TensorProduct.mapIncl,
      Module.Basis.tensorProduct_apply']
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.sum_tmul]
    simp only [TensorProduct.map_tmul, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, OrthonormalBasis.coe_toBasis, Submodule.coe_subtype]

/-- **The tensor lower bound.**  A quadratic lower bound for a one-particle operator survives
tensoring with the identity on the other factor. -/
theorem tensor_lower_bound {c : ℝ} {A : E →ₗ[ℂ] E}
    (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ RCLike.re (inner ℂ u (A u))) (z : E ⊗[ℂ] F) :
    c * ‖z‖ ^ 2 ≤ RCLike.re (inner ℂ z (TensorProduct.map A LinearMap.id z)) := by
  obtain ⟨n, f, u, hf, rfl⟩ := exists_orthonormal_expansion (E := E) z
  exact tensor_lower_bound_orthonormal hA f hf u

/-- **The norm form of the tensor lower bound.**  If `‖A u‖² ≥ m ‖u‖²` for every `u`, then
`‖(A ⊗ id) z‖² ≥ m ‖z‖²`.  This is the shape needed for a *column* of one-particle operators: take
`G := Π j, G j`, whose squared norm is the sum of the components' squared norms, and the hypothesis
`½ ∑ j ‖A j u‖² ≥ m ‖u‖²` becomes `‖column u‖² ≥ 2 m ‖u‖²`. -/
theorem tensor_norm_lower_bound {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {A : E →ₗ[ℂ] G} {m : ℝ} (hA : ∀ u : E, m * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2) (z : E ⊗[ℂ] F) :
    m * ‖z‖ ^ 2 ≤ ‖TensorProduct.map A LinearMap.id z‖ ^ 2 := by
  obtain ⟨n, f, u, hf, rfl⟩ := exists_orthonormal_expansion (E := E) z
  have hmap : TensorProduct.map A LinearMap.id (∑ j, u j ⊗ₜ[ℂ] f j)
      = ∑ j, (A (u j)) ⊗ₜ[ℂ] f j := by
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  rw [hmap,
    show ‖(∑ j, u j ⊗ₜ[ℂ] f j : E ⊗[ℂ] F)‖ ^ 2
        = RCLike.re (inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j) (∑ j, u j ⊗ₜ[ℂ] f j))
        from (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
    show ‖(∑ j, A (u j) ⊗ₜ[ℂ] f j : G ⊗[ℂ] F)‖ ^ 2
        = RCLike.re (inner ℂ (∑ j, A (u j) ⊗ₜ[ℂ] f j)
            (∑ j, A (u j) ⊗ₜ[ℂ] f j))
        from (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
    norm_sq_sum_tmul_orthonormal f hf u,
    norm_sq_sum_tmul_orthonormal f hf (fun j => A (u j)), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hA (u j)

/-- **The finite-slice family lower bound.**  A family of one-particle operators whose combined
squared norms dominate `c ‖u‖²` keeps that bound after tensoring with an isometric inclusion of the
other factor.  This is the per-slot estimate the sectorwise induction consumes. -/
theorem sum_tensor_norm_lower_bound {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (A : ∀ i, E →ₗ[ℂ] G i) (S : F →ₗᵢ[ℂ] F') {c : ℝ}
    (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ ∑ i, ‖A i u‖ ^ 2) (z : E ⊗[ℂ] F) :
    c * ‖z‖ ^ 2 ≤ ∑ i, ‖TensorProduct.map (A i) S.toLinearMap z‖ ^ 2 := by
  obtain ⟨n, f, u, hf, rfl⟩ := exists_orthonormal_expansion (E := E) z
  have horth : ∀ i j : Fin n, inner ℂ (S (f i)) (S (f j)) = if i = j then (1 : ℂ) else 0 :=
    fun i j => by rw [LinearIsometry.inner_map_map, hf i j]
  have hmap : ∀ i, TensorProduct.map (A i) S.toLinearMap (∑ j, u j ⊗ₜ[ℂ] f j)
      = ∑ j, (A i (u j)) ⊗ₜ[ℂ] S.toLinearMap (f j) := by
    intro i
    simp only [map_sum, TensorProduct.map_tmul]
  have hnorm : ∀ i, ‖(∑ j, (A i (u j)) ⊗ₜ[ℂ] S.toLinearMap (f j) : G i ⊗[ℂ] F')‖ ^ 2
      = ∑ j, ‖A i (u j)‖ ^ 2 := by
    intro i
    rw [show ‖(∑ j, (A i (u j)) ⊗ₜ[ℂ] S.toLinearMap (f j) : G i ⊗[ℂ] F')‖ ^ 2
        = RCLike.re (inner ℂ (∑ j, (A i (u j)) ⊗ₜ[ℂ] S.toLinearMap (f j))
            (∑ j, (A i (u j)) ⊗ₜ[ℂ] S.toLinearMap (f j)))
        from (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
      norm_sq_sum_tmul_orthonormal (fun j => S.toLinearMap (f j)) horth (fun j => A i (u j))]
  have hz : ‖(∑ j, u j ⊗ₜ[ℂ] f j : E ⊗[ℂ] F)‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
    rw [show ‖(∑ j, u j ⊗ₜ[ℂ] f j : E ⊗[ℂ] F)‖ ^ 2
        = RCLike.re (inner ℂ (∑ j, u j ⊗ₜ[ℂ] f j) (∑ j, u j ⊗ₜ[ℂ] f j))
        from (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
      norm_sq_sum_tmul_orthonormal f hf u]
  rw [hz]
  simp only [hmap, hnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hA (u j)

/-- **The right-factor family lower bound.**  The same estimate with the isometric inclusion on the
*first* factor: `∑ i ‖(S ⊗ B i) z‖² ≥ c ‖z‖²`.  This is the shape of the slots at positions
`1, …, n-1` of the sector derivation, which read `subtype ⊗ slot`. -/
theorem sum_tensor_norm_lower_bound_right {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (S : E →ₗᵢ[ℂ] E') (B : ∀ i, F →ₗ[ℂ] G i) {c : ℝ}
    (hB : ∀ v : F, c * ‖v‖ ^ 2 ≤ ∑ i, ‖B i v‖ ^ 2) (z : E ⊗[ℂ] F) :
    c * ‖z‖ ^ 2 ≤ ∑ i, ‖TensorProduct.map S.toLinearMap (B i) z‖ ^ 2 := by
  have hnorm : ∀ i, ‖TensorProduct.map S.toLinearMap (B i) z‖
      = ‖TensorProduct.map (B i) S.toLinearMap (TensorProduct.comm ℂ E F z)‖ := by
    intro i
    rw [← TensorProduct.norm_comm (TensorProduct.map S.toLinearMap (B i) z),
      TensorProduct.map_comm (B i) S.toLinearMap z]
  calc c * ‖z‖ ^ 2 = c * ‖TensorProduct.comm ℂ E F z‖ ^ 2 := by
        rw [TensorProduct.norm_comm]
    _ ≤ ∑ i, ‖TensorProduct.map (B i) S.toLinearMap (TensorProduct.comm ℂ E F z)‖ ^ 2 :=
        sum_tensor_norm_lower_bound B S hB (TensorProduct.comm ℂ E F z)
    _ = ∑ i, ‖TensorProduct.map S.toLinearMap (B i) z‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hnorm i]

end BookProof.TensorBound
