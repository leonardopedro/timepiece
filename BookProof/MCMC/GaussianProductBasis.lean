/-
# The product Hermite basis of `L²(π ⊗ μ)`

`GaussianProductGap` bounds a product operator's norm from the eigenvalue structure of a
`HilbertBasis` indexed by product modes, but it takes that basis as a hypothesis.  This
module builds the basis: given a Hilbert basis `b` of `L²(μ)` and `c` of `L²(ν)`, the
products `(x, y) ↦ b i x * c j y` form a Hilbert basis of `L²(μ ⊗ ν)` indexed by `ι × κ`.

## What is proved

* `norm_prodMk` — `‖prodMk a c‖ = ‖a‖ ‖c‖` (the Fubini inner product `inner_prodMk`
  of `ChapterNsScalarVectorCurry` turned into a norm identity);
* `continuous_prodMk_left` / `continuous_prodMk_right` — the product is continuous in
  each variable separately (Lipschitz with the norm of the other factor);
* `orthonormal_prodMk_family` — the product family is orthonormal;
* `prodBasis_dense_span` — its span is dense: generators with factors in the two dense
  spans are dense by continuity, and `denseRange_prodTensor` closes the argument;
* **`prodBasis`** — the product Hilbert basis, plus `coeFn_prodBasis`
  (`prodBasis p` is a.e. the pointwise product `b p.1 x * c p.2 y`);
* **`gaussianProdHermiteBasis`** — the two-variable product Hermite basis of
  `L²(γ ⊗ γ)`, the concrete instance: by `coeFn_prodBasis` and
  `gaussianPCNHilbertBasis_apply` its vectors are the product Hermite functions.

## Where this stops

The complement `μ_n` has `n` coordinates, so `π ⊗ μ_n` is the two-factor product
`π.prod μ_n` once `L²(μ_n)` has its own basis.  Iterating `prodBasis` along
`Measure.prod` (or transporting `piMeasure`'s tensor-power basis through
`tensorPowUnitary`) is the remaining step; both routes reuse the orthonormality and the
density argument here and only change the measure identification.
-/

import BookProof.MCMC.GaussianPCNGap
import BookProof.Ns.ChapterNsScalarVectorCurry

namespace BookProof.MCMC

open MeasureTheory ProbabilityTheory
open BookProof.NsScalarVectorCurry

open scoped ENNReal

section ProductZero

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {μ : Measure V} {ν : Measure W}

/-- The product of a generator with zero vanishes. -/
@[simp] theorem prodMk_zero_right (a : Lp ℂ 2 μ) : prodMk a (0 : Lp ℂ 2 ν) = 0 := by
  simpa using prodMk_smul_right (a := a) (0 : ℂ) (0 : Lp ℂ 2 ν)

/-- The product of zero with a generator vanishes. -/
@[simp] theorem prodMk_zero_left (c : Lp ℂ 2 ν) : prodMk (0 : Lp ℂ 2 μ) c = 0 := by
  simpa using prodMk_smul_left (0 : ℂ) (0 : Lp ℂ 2 μ) c

end ProductZero

section ProductBasis

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {μ : Measure V} {ν : Measure W} [SigmaFinite μ] [SigmaFinite ν]

/-- **The product norm.** The inner product of two generators factorizes by Fubini, so the
norm of a generator is the product of the norms of the factors. -/
theorem norm_prodMk (a : Lp ℂ 2 μ) (c : Lp ℂ 2 ν) : ‖prodMk a c‖ = ‖a‖ * ‖c‖ := by
  have hsq : ‖prodMk a c‖ ^ 2 = (‖a‖ * ‖c‖) ^ 2 := by
    have h0 := inner_prodMk a a c c
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h0
    have h0' : ((‖prodMk a c‖ ^ 2 : ℝ) : ℂ) = ((‖a‖ ^ 2 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
      exact h0
    have hreal : ‖prodMk a c‖ ^ 2 = ‖a‖ ^ 2 * ‖c‖ ^ 2 := by exact_mod_cast h0'
    rw [mul_pow, ← hreal]
  rw [← Real.sqrt_sq (norm_nonneg (prodMk a c)), hsq,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ‖a‖ * ‖c‖)]

/-- Multiplication in the second variable, as a linear map. -/
noncomputable def prodMkRight (a : Lp ℂ 2 μ) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun := prodMk a
  map_add' := prodMk_add_right a
  map_smul' r c := prodMk_smul_right r a c

/-- Multiplication in the first variable, as a linear map. -/
noncomputable def prodMkLeft (c : Lp ℂ 2 ν) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun := fun a => prodMk a c
  map_add' := fun a a' => prodMk_add_left a a' c
  map_smul' r a := prodMk_smul_left r a c

/-- The generator map is continuous in its second argument. -/
theorem continuous_prodMk_right (a : Lp ℂ 2 μ) :
    Continuous fun c : Lp ℂ 2 ν => prodMk a c :=
  AddMonoidHomClass.continuous_of_bound (prodMkRight a) ‖a‖ fun c => by
    rw [prodMkRight, LinearMap.coe_mk, AddHom.coe_mk, norm_prodMk]

/-- The generator map is continuous in its first argument. -/
theorem continuous_prodMk_left (c : Lp ℂ 2 ν) :
    Continuous fun a : Lp ℂ 2 μ => prodMk a c :=
  AddMonoidHomClass.continuous_of_bound (prodMkLeft c) ‖c‖ fun a => by
    rw [prodMkLeft, LinearMap.coe_mk, AddHom.coe_mk, norm_prodMk]
    exact le_of_eq (mul_comm _ _)

/-- **Orthonormality of the product family.** -/
theorem orthonormal_prodMk_family {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    Orthonormal ℂ (fun p : ι × κ => prodMk (b p.1) (c p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨i', j'⟩
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have hc := orthonormal_iff_ite.mp c.orthonormal
  rw [inner_prodMk, hb i i', hc j j']
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- **The span of the product family is dense.** Generators with factors in the two dense
spans are dense in the tensor product, and their images are dense in `L²(μ ⊗ ν)`. -/
theorem prodBasis_dense_span {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    (⊤ : Submodule ℂ (Lp ℂ 2 (μ.prod ν))) ≤
      (Submodule.span ℂ
        (Set.range fun p : ι × κ => prodMk (b p.1) (c p.2))).topologicalClosure := by
  classical
  set S : Submodule ℂ (Lp ℂ 2 (μ.prod ν)) :=
    (Submodule.span ℂ (Set.range fun p : ι × κ => prodMk (b p.1) (c p.2))).topologicalClosure
    with hS
  have hclosed : IsClosed (S : Set (Lp ℂ 2 (μ.prod ν))) :=
    Submodule.isClosed_topologicalClosure _
  have hmem : ∀ (i : ι) (j : κ), prodMk (b i) (c j) ∈ S := fun i j =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  -- (1) linearity in both variables inside the two spans
  have hstep1 : ∀ a ∈ Submodule.span ℂ (Set.range b), ∀ u ∈ Submodule.span ℂ (Set.range c),
      prodMk a u ∈ S := by
    intro a ha
    refine Submodule.span_induction
      (p := fun a _ => ∀ u ∈ Submodule.span ℂ (Set.range c), prodMk a u ∈ S) ?_ ?_ ?_ ?_ ha
    · rintro a ⟨i, rfl⟩ u hu
      refine Submodule.span_induction (p := fun u _ => prodMk (b i) u ∈ S) ?_ ?_ ?_ ?_ hu
      · rintro u ⟨j, rfl⟩
        exact hmem i j
      · simp
      · intro x y _ _ hx hy
        rw [prodMk_add_right]
        exact S.add_mem hx hy
      · intro r x _ hx
        rw [prodMk_smul_right]
        exact S.smul_mem r hx
    · intro u _
      simp
    · intro x y _ _ hx hy u hu
      rw [prodMk_add_left]
      exact S.add_mem (hx u hu) (hy u hu)
    · intro r x _ hx u hu
      rw [prodMk_smul_left]
      exact S.smul_mem r (hx u hu)
  -- (2) continuity in the second variable, using that `span (range c)` is dense
  have hstep2 : ∀ a ∈ Submodule.span ℂ (Set.range b), ∀ u, prodMk a u ∈ S := by
    intro a ha u
    have himg : (fun u => prodMk a u) '' (Submodule.span ℂ (Set.range c) : Set (Lp ℂ 2 ν))
        ⊆ (S : Set (Lp ℂ 2 (μ.prod ν))) :=
      fun z ⟨y, hy, hzy⟩ => hzy ▸ hstep1 a ha y hy
    have hu : u ∈ closure ((Submodule.span ℂ (Set.range c) : Submodule ℂ (Lp ℂ 2 ν)) :
        Set (Lp ℂ 2 ν)) := by
      rw [← Submodule.topologicalClosure_coe, c.dense_span]
      exact Submodule.mem_top
    exact closure_minimal himg hclosed
      (image_closure_subset_closure_image (continuous_prodMk_right a) ⟨u, hu, rfl⟩)
  -- (3) continuity in the first variable, using that `span (range b)` is dense
  have hstep3 : ∀ a, ∀ u, prodMk a u ∈ S := by
    intro a u
    have himg : (fun a => prodMk a u) '' (Submodule.span ℂ (Set.range b) : Set (Lp ℂ 2 μ))
        ⊆ (S : Set (Lp ℂ 2 (μ.prod ν))) :=
      fun z ⟨y, hy, hzy⟩ => hzy ▸ hstep2 y hy u
    have ha : a ∈ closure ((Submodule.span ℂ (Set.range b) : Submodule ℂ (Lp ℂ 2 μ)) :
        Set (Lp ℂ 2 μ)) := by
      rw [← Submodule.topologicalClosure_coe, b.dense_span]
      exact Submodule.mem_top
    exact closure_minimal himg hclosed
      (image_closure_subset_closure_image (continuous_prodMk_left u) ⟨a, ha, rfl⟩)
  -- (4) the tensor product's range lands in `S`, and that range is dense
  have hrange : Set.range (prodTensor (μ := μ) (ν := ν)) ⊆ (S : Set (Lp ℂ 2 (μ.prod ν))) := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul a u => simpa only [prodTensor_tmul] using hstep3 a u
    | add x y hx hy =>
        rw [map_add]
        exact S.add_mem hx hy
  intro x _
  have hx : x ∈ closure (Set.range (prodTensor (μ := μ) (ν := ν))) := by
    rw [(denseRange_prodTensor (μ := μ) (ν := ν)).closure_eq]
    exact Set.mem_univ x
  exact closure_minimal hrange hclosed hx

/-- **The product Hilbert basis**: products of the basis vectors of the two factors, with
the product modes as index. -/
noncomputable def prodBasis {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    HilbertBasis (ι × κ) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mk (orthonormal_prodMk_family b c) (prodBasis_dense_span b c)

/-- The product basis vector of a mode pair is the generator of the two factor vectors. -/
@[simp] theorem prodBasis_apply {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) (p : ι × κ) :
    prodBasis b c p = prodMk (b p.1) (c p.2) :=
  by simp [prodBasis]

/-- **The product basis vector is a.e. the pointwise product** of the two factor vectors. -/
theorem coeFn_prodBasis {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 ν)) (p : ι × κ) :
    ((prodBasis b c p : Lp ℂ 2 (μ.prod ν)) : V × W → ℂ)
      =ᵐ[μ.prod ν] fun z => (b p.1 : V → ℂ) z.1 * (c p.2 : W → ℂ) z.2 := by
  rw [prodBasis_apply]
  exact coeFn_prodMk _ _

end ProductBasis

section GaussianProduct

open ProbabilityTheory

/-- **The two-variable product Hermite basis of `L²(γ ⊗ γ)`.** Its vectors are the product
Hermite functions `z ↦ Heₘ(z.1) Heₙ(z.2)` (normalised), in the sense of
`coeFn_prodBasis` together with `gaussianPCNHilbertBasis_apply`. -/
noncomputable def gaussianProdHermiteBasis :
    HilbertBasis (ℕ × ℕ) ℂ
      (Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
  prodBasis gaussianPCNHilbertBasis gaussianPCNHilbertBasis

/-- The product Hermite basis vectors are the products of the one-dimensional Hermite
classes. -/
theorem gaussianProdHermiteBasis_apply (m n : ℕ) :
    gaussianProdHermiteBasis (m, n) = prodMk (hermiteLpNorm m) (hermiteLpNorm n) := by
  simp [gaussianProdHermiteBasis, gaussianPCNHilbertBasis_apply]

/-- The product Hermite functions are orthonormal in `L²(γ ⊗ γ)`. -/
theorem inner_gaussianProdHermiteBasis (p q : ℕ × ℕ) :
    inner ℂ (gaussianProdHermiteBasis p) (gaussianProdHermiteBasis q) =
      if p = q then 1 else 0 :=
  orthonormal_iff_ite.mp gaussianProdHermiteBasis.orthonormal p q

end GaussianProduct

end BookProof.MCMC
