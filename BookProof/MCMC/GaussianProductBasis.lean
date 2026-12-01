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

## The `n`-coordinate iteration

The complement `μ_n` of the product target has `n` coordinates, so its space is
`L²(μ^{⊗n})` on `Fin n → V` (the measure `piPow μ n`), and a basis of it must be indexed by
the exponent vectors `Fin n → ℕ`.  Two generic tools make the iteration painless:

* `mapBasis` — transport a Hilbert basis along a **linear isometry equivalence** (Mathlib has no
  such transport); `mapBasis_apply` says the vectors are the images of the original ones;
* `lpCompEquiv` — composition with a **measure-preserving measurable equivalence** is a linear
  isometry equivalence of `L²` spaces, and `lpCompEquiv_coeFn` identifies it a.e.;
* `reindexBasis` — reindex along an equivalence, rebuilt from orthonormality and density
  (moved here from `GaussianProductGap`, which imports this module); `reindexBasis_apply` and
  `reindexBasis_repr` are the vector and coordinate formulas.

On that base:

* `onePow` (the constant `1` of `L²` of the empty product), with `norm_onePow`,
  `coeFn_onePow` and `eq_smul_onePow` (every vector of `L²(V⁰)` is a multiple of it), gives
  **`piBasisZero`** — the basis of `L²(μ^{⊗0})`, indexed by the unique `Fin 0 → ℕ`;
* `piSplitEquiv` — the unitary `L²(μ ⊗ μ^{⊗n}) ≅ L²(μ^{⊗(n+1)})` that splits off coordinate `0`
  (`measurePreserving_piFinSuccAbove`);
* **`piBasis`** — from a basis `b` of `L²(μ)` indexed by `ℕ`, the product basis of
  `L²(μ^{⊗n})` indexed by `Fin n → ℕ`, by iterating `prodBasis` along `piSplitEquiv`;
  `piBasis_succ_coeFn` records that a basis vector is a.e. the first-coordinate vector times
  the `tail` vector;
* **`gaussianPiHermiteBasis`** — the Gaussian instance: the `n`-coordinate Hermite basis of
  `L²(γ^{⊗n})`, whose vectors are products of the one-coordinate Hermite classes by
  `piBasis_succ_coeFn` and `gaussianPCNHilbertBasis_apply`.

What this does **not** supply is the `n`-coordinate product pCN operator itself (the
coordinatewise kernel on `μ^{⊗n}`): `productBasis_norm_le` takes the operator as a parameter and
only needs its diagonal action on this basis, so that kernel is the next item, not this one.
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

/-! ## Basis transport

Two operations Mathlib does not provide: transporting a Hilbert basis along a linear isometry
equivalence, and reading composition with a measure-preserving equivalence as an `L²`
equivalence.  Both are used by the `n`-coordinate iteration below.
-/

section BasisTransport

variable {ι 𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Transporting a Hilbert basis along a linear isometry equivalence.** -/
noncomputable def mapBasis (b : HilbertBasis ι 𝕜 E) (u : E ≃ₗᵢ[𝕜] F) : HilbertBasis ι 𝕜 F :=
  HilbertBasis.mk (b.orthonormal.comp_linearIsometryEquiv u) (by
    have h := DenseRange.topologicalClosure_map_submodule
      (f := u.toLinearIsometry.toContinuousLinearMap) u.surjective.denseRange b.dense_span
    rw [Submodule.map_span] at h
    simpa [Set.range_comp] using h)

omit [CompleteSpace E] in
/-- The transported basis vectors are the images of the original ones. -/
@[simp] theorem mapBasis_apply (b : HilbertBasis ι 𝕜 E) (u : E ≃ₗᵢ[𝕜] F) (i : ι) :
    mapBasis b u i = u (b i) := by
  simp [mapBasis]

end BasisTransport

section LpMeasureEquiv

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {μ : Measure V} {ν : Measure W} [SigmaFinite μ] [SigmaFinite ν]

/-- **Composition with a measure-preserving equivalence is a linear isometry equivalence** of
`L²` spaces: it is an isometry by `Lp.norm_compMeasurePreserving`, and `e.symm` provides the
inverse. -/
noncomputable def lpCompEquiv (e : V ≃ᵐ W) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e he) (by
      intro g
      refine ⟨Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e.symm he.symm g, ?_⟩
      refine Lp.ext ?_
      have h1 : ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e he
          (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e.symm he.symm g) :
            Lp ℂ 2 μ) : V → ℂ)
          =ᵐ[μ] fun x => ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e.symm he.symm g :
            Lp ℂ 2 ν) : W → ℂ) (e x) :=
        Lp.coeFn_compMeasurePreserving _ he
      have h2 : ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e.symm he.symm g :
          Lp ℂ 2 ν) : W → ℂ) =ᵐ[ν] fun y => (g : V → ℂ) (e.symm y) :=
        Lp.coeFn_compMeasurePreserving g he.symm
      have h3 : (fun x => ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e.symm he.symm g :
            Lp ℂ 2 ν) : W → ℂ) (e x)) =ᵐ[μ] (g : V → ℂ) := by
        have h2' : ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (p := 2) e.symm he.symm g :
            Lp ℂ 2 ν) : W → ℂ) =ᵐ[Measure.map e μ] fun y => (g : V → ℂ) (e.symm y) := by
          rwa [he.map_eq]
        have := ae_eq_comp he.aemeasurable h2'
        filter_upwards [this] with x hx
        simpa using hx
      exact h1.trans h3)

omit [SigmaFinite μ] [SigmaFinite ν] in
/-- The equivalence is composition with `e`. -/
theorem lpCompEquiv_coeFn (e : V ≃ᵐ W) (he : MeasurePreserving e μ ν) (g : Lp ℂ 2 ν) :
    ((lpCompEquiv e he g : Lp ℂ 2 μ) : V → ℂ) =ᵐ[μ] (g : W → ℂ) ∘ e :=
  Lp.coeFn_compMeasurePreserving g he

end LpMeasureEquiv

section Reindex

variable {ι ι' : Type*} {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Reindexing a Hilbert basis along an equivalence**: the same vectors, indexed through `e`.
Mathlib has no reindexing operation for `HilbertBasis`, so this rebuilds one from the orthonormal
family and the density of its span. -/
noncomputable def reindexBasis (b : HilbertBasis ι 𝕜 E) (e : ι' ≃ ι) : HilbertBasis ι' 𝕜 E :=
  HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    have hrange : Set.range (⇑b ∘ ⇑e) = Set.range ⇑b := by
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    rw [hrange, b.dense_span])

/-- The reindexed basis vectors are the original ones. -/
theorem reindexBasis_apply (b : HilbertBasis ι 𝕜 E) (e : ι' ≃ ι) (p : ι') :
    reindexBasis b e p = b (e p) := by
  simp [reindexBasis, HilbertBasis.coe_mk]

/-- **The reindexed basis's coordinates are the original coordinates at `e p`.** -/
theorem reindexBasis_repr (b : HilbertBasis ι 𝕜 E) (e : ι' ≃ ι) (x : E) (p : ι') :
    (reindexBasis b e).repr x p = b.repr x (e p) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, reindexBasis_apply]

end Reindex

/-! ## The `n`-coordinate product basis

`piPow μ n` is the `n`-fold product measure on `Fin n → V`; the empty product is a probability
space, and its `L²` is spanned by the constant `1` (`piBasisZero`).  Splitting off the first
coordinate with `piSplitEquiv` and applying `prodBasis` iterates the two-coordinate construction
to any number of coordinates, with index `Fin n → ℕ`.
-/

section PiPow

variable {V : Type*} [MeasurableSpace V]

/-- The `n`-fold product measure on `Fin n → V`. -/
noncomputable abbrev piPow (μ : Measure V) (n : ℕ) : Measure (Fin n → V) :=
  Measure.pi fun _ : Fin n => μ

variable (μ : Measure V) [SigmaFinite μ]

theorem piPow_zero_univ : piPow μ 0 Set.univ = 1 := by
  rw [piPow, Measure.pi_univ]
  simp

/-- The constant `1` of `L²` of the empty product (a probability space). -/
noncomputable def onePow : Lp ℂ 2 (piPow μ 0) :=
  indicatorConstLp 2 MeasurableSet.univ (by rw [piPow_zero_univ μ]; exact ENNReal.one_ne_top)
    (1 : ℂ)

theorem norm_onePow : ‖onePow μ‖ = 1 := by
  rw [onePow, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real, piPow_zero_univ μ]

/-- `onePow` is a.e. the constant `1`. -/
theorem coeFn_onePow : ((onePow μ : Lp ℂ 2 (piPow μ 0)) : (Fin 0 → V) → ℂ)
    =ᵐ[piPow μ 0] fun _ => 1 := by
  rw [onePow]
  simpa using indicatorConstLp_coeFn (p := 2) (s := Set.univ) (hs := MeasurableSet.univ)
    (hμs := by rw [piPow_zero_univ μ]; exact ENNReal.one_ne_top) (c := (1 : ℂ))

/-- **Every element of `L²` of the empty product is a multiple of the constant `1`.** The space
`V⁰` is a singleton, so a function there is constant, and `onePow` is a.e. `1`. -/
theorem eq_smul_onePow (f : Lp ℂ 2 (piPow μ 0)) :
    f = ((f : (Fin 0 → V) → ℂ) (fun i => isEmptyElim i)) • onePow μ := by
  refine Lp.ext ?_
  have hf : (f : (Fin 0 → V) → ℂ) =ᵐ[piPow μ 0]
      fun _ => (f : (Fin 0 → V) → ℂ) (fun i => isEmptyElim i) :=
    Filter.Eventually.of_forall fun y => by
      have hy : y = (fun i : Fin 0 => isEmptyElim i) := Subsingleton.elim y _
      rw [hy]
  have hs : (((f : (Fin 0 → V) → ℂ) (fun i => isEmptyElim i)) • ↑↑(onePow μ) :
      (Fin 0 → V) → ℂ)
      =ᵐ[piPow μ 0] fun _ => (f : (Fin 0 → V) → ℂ) (fun i => isEmptyElim i) := by
    filter_upwards [coeFn_onePow μ] with x hx
    simp [hx]
  have hsmul := Lp.coeFn_smul ((f : (Fin 0 → V) → ℂ) (fun i => isEmptyElim i)) (onePow μ)
  exact hf.trans (hs.symm.trans hsmul.symm)

theorem span_onePow : (Submodule.span ℂ (Set.range fun _ : Fin 0 → ℕ => onePow μ)) = ⊤ :=
  eq_top_iff.mpr fun f _ => by
    rw [eq_smul_onePow μ f]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ => 0, rfl⟩)

/-- **The basis of `L²` of the empty product**: the single vector `1`, indexed by the unique
`Fin 0 → ℕ`. -/
noncomputable def piBasisZero : HilbertBasis (Fin 0 → ℕ) ℂ (Lp ℂ 2 (piPow μ 0)) :=
  HilbertBasis.mk (v := fun _ => onePow μ) (by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, norm_onePow]
    norm_num) (by
    rw [span_onePow μ]
    exact Submodule.le_topologicalClosure _)

end PiPow

section PiBasis

variable {V : Type*} [MeasurableSpace V] (μ : Measure V) [SigmaFinite μ]

/-- The unitary splitting the first coordinate off an `(n+1)`-fold product. -/
noncomputable def piSplitEquiv (n : ℕ) :
    Lp ℂ 2 (μ.prod (piPow μ n)) ≃ₗᵢ[ℂ] Lp ℂ 2 (piPow μ (n + 1)) :=
  lpCompEquiv (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0)
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)

/-- **The `n`-coordinate product basis.** From a Hilbert basis of `L²(μ)` indexed by `ℕ`, the
products of `n` basis vectors form a Hilbert basis of `L²(μ^{⊗n})`, indexed by the exponent
vectors `Fin n → ℕ`.  Built by iterating `prodBasis` along `Measure.prod`, with the empty
product base case `piBasisZero`. -/
noncomputable def piBasis (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) :
    (n : ℕ) → HilbertBasis (Fin n → ℕ) ℂ (Lp ℂ 2 (piPow μ n))
  | 0 => piBasisZero μ
  | n + 1 =>
      reindexBasis (mapBasis (prodBasis b (piBasis b n)) (piSplitEquiv μ n))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0).toEquiv

/-- **The `(n+1)`-coordinate basis vector as a split product**: the basis vector of a mode
`m : Fin (n+1) → ℕ` is the image under `piSplitEquiv` of the product of its first-coordinate
vector and its `tail` vector. -/
theorem piBasis_succ_eq (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (n : ℕ) (m : Fin (n + 1) → ℕ) :
    piBasis μ b (n + 1) m
      = piSplitEquiv μ n (prodMk (b (m 0)) (piBasis μ b n (Fin.tail m))) := by
  simp only [piBasis, reindexBasis_apply, mapBasis_apply, prodBasis_apply]
  rfl

/-- **The `(n+1)`-coordinate basis vector is a product**: the `m 0`-th one-coordinate vector
in the first factor times the `tail m`-th `n`-coordinate vector in the others, a.e. -/
theorem piBasis_succ_coeFn (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (n : ℕ) (m : Fin (n + 1) → ℕ) :
    ((piBasis μ b (n + 1) m : Lp ℂ 2 (piPow μ (n + 1))) : (Fin (n + 1) → V) → ℂ)
      =ᵐ[piPow μ (n + 1)] fun x => (b (m 0) : V → ℂ) (x 0) *
        ((piBasis μ b n (Fin.tail m) : Lp ℂ 2 (piPow μ n)) : (Fin n → V) → ℂ) (Fin.tail x) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  rw [piBasis_succ_eq (μ := μ) b n m]
  refine (lpCompEquiv_coeFn _ he _).trans ?_
  set P : Lp ℂ 2 (μ.prod (piPow μ n)) :=
    prodMk (b (m 0)) (piBasis μ b n (Fin.tail m)) with hP
  set g : V × (Fin n → V) → ℂ := fun z => (b (m 0) : V → ℂ) z.1 *
    ((piBasis μ b n (Fin.tail m) : Lp ℂ 2 (piPow μ n)) : (Fin n → V) → ℂ) z.2 with hg
  have hprod : ((P : Lp ℂ 2 (μ.prod (piPow μ n))) : V × (Fin n → V) → ℂ) =ᵐ[
      μ.prod (piPow μ n)] g := coeFn_prodMk _ _
  have h : ((P : Lp ℂ 2 (μ.prod (piPow μ n))) : V × (Fin n → V) → ℂ) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0) =ᵐ[piPow μ (n + 1)]
      g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0) := by
    refine ae_eq_comp he.aemeasurable ?_
    rwa [he.map_eq]
  filter_upwards [h] with x hx
  have hxe : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0 x
      = (x 0, Fin.tail x) := rfl
  rw [Function.comp_apply, hxe] at hx
  simpa [hg] using hx

/-- The Gaussian `n`-coordinate Hermite basis of `L²(γ^{⊗n})`. -/
noncomputable def gaussianPiHermiteBasis (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℂ (Lp ℂ 2 (piPow (gaussianReal 0 1) n)) :=
  piBasis (gaussianReal 0 1) gaussianPCNHilbertBasis n

end PiBasis

end BookProof.MCMC
