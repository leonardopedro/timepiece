/-
# The product pCN kernel on the product target

`GaussianProductBasis` builds the product Hermite basis of `L²(π ⊗ μ)`, and
`GaussianProductGap` bounds a product operator from its eigenvalues on a basis indexed by
product modes.  This module supplies the operator: the pCN kernel of the product target is
the product of the one-dimensional pCN kernels, and it is diagonal on the product modes.

## What is proved

* `prodKernel` — the product of two Markov kernels on the product space, through
  `Kernel.comap` and `Kernel.prod`, with `prodKernel_apply`;
* `kernelIntegral_prodKernel` — **the product kernel acts coordinatewise**: the integral of a
  product `a (z.1) * c (z.2)` factorizes as the product of the two one-dimensional integrals
  (Fubini, `integral_prod_mul`).  This is the content of "the product pCN kernel on the
  product target";
* `markovOpLp_prodKernel_prodMk` — at the `Lp` level, the product Markov operator sends the
  generator `prodMk a c` to `prodMk (P a) (P c)`;
* `prodMk_smul_smul` — `prodMk` respects scalar multiplication;
* `markovOpLp_prodBasis_diagonal` — if `P` scales the basis `b` by `lam` and `Q` scales `c`
  by `gam`, the product operator scales the product basis vector `p` by `lam p.1 * gam p.2`:
  **diagonal on the product modes**;
* `repr_of_diagonal` — a map diagonal on a Hilbert basis scales every coordinate;
* `markovOpLp_prodBasis_repr_diagonal` — the coordinate form
  `b.repr (T x) p = (lam p.1 * gam p.2) * b.repr x p`, which is the `hdiag` hypothesis of
  `GaussianProductGap.productBasis_norm_le`;
* `gaussianProdPCNOp` — the two-coordinate Gaussian instance, with eigenvalues
  `ρ ^ p.1 * ρ ^ p.2`.

## The one input that is not derived here

`markovOpLp` needs the product measure to be invariant for the product kernel, and each state
of the product kernel to be absolutely continuous with respect to the product measure.  Both
are stated as hypotheses (`hπ`, `hac`) and not derived: the invariance of a product kernel for
a product measure needs "two σ-finite measures that agree on measurable rectangles are equal",
which Mathlib does not have.  The rest of the chain — the kernel, its coordinatewise action,
the operator, and the diagonalisation — is unconditional.
-/

import BookProof.MCMC.GaussianProductBasis
import BookProof.MCMC.LpKernelOperator

namespace BookProof.MCMC

open MeasureTheory ProbabilityTheory
open BookProof.NsScalarVectorCurry

open scoped ENNReal

section ProdKernel

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]

/-- **The product of two Markov kernels** on the product space: the first kernel reads only
the first coordinate, the second only the second coordinate. -/
noncomputable def prodKernel (κ : Kernel V V) (η : Kernel W W) : Kernel (V × W) (V × W) :=
  (κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd)

/-- The product kernel at a point is the product of the two state measures. -/
theorem prodKernel_apply (κ : Kernel V V) [IsSFiniteKernel κ] (η : Kernel W W)
    [IsSFiniteKernel η] (z : V × W) :
    prodKernel κ η z = (κ z.1).prod (η z.2) := by
  rw [prodKernel, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

instance prodKernel_isMarkovKernel (κ : Kernel V V) [IsMarkovKernel κ] (η : Kernel W W)
    [IsMarkovKernel η] : IsMarkovKernel (prodKernel κ η) :=
  ⟨fun z => by rw [prodKernel_apply]; infer_instance⟩

/-- **The product kernel acts coordinatewise.**  The `κ × η`-integral of a product of a
function of the first coordinate and a function of the second is the product of the two
one-dimensional integrals. -/
theorem kernelIntegral_prodKernel (κ : Kernel V V) [IsMarkovKernel κ] (η : Kernel W W)
    [IsMarkovKernel η] (a : V → ℂ) (c : W → ℂ) (z : V × W) :
    kernelIntegral (prodKernel κ η) (fun z' => a z'.1 * c z'.2) z
      = kernelIntegral κ a z.1 * kernelIntegral η c z.2 := by
  rw [kernelIntegral, prodKernel_apply, kernelIntegral, kernelIntegral]
  exact integral_prod_mul a c

end ProdKernel

section ProdScalar

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {π : Measure V} {μ : Measure W}

/-- `prodMk` respects scalar multiplication in both factors. -/
theorem prodMk_smul_smul (r t : ℂ) (a : Lp ℂ 2 π) (c : Lp ℂ 2 μ) :
    prodMk (r • a) (t • c) = (r * t) • prodMk a c := by
  rw [prodMk_smul_left, prodMk_smul_right, smul_smul]

end ProdScalar

section ProdOperator

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {κ : Kernel V V} [IsMarkovKernel κ] {π : Measure V} [IsProbabilityMeasure π]
  {η : Kernel W W} [IsMarkovKernel η] {μ : Measure W} [IsProbabilityMeasure μ]

/-- **The product Markov operator on a generator.**  On products, the operator of the product
kernel is the pair of one-dimensional operators. -/
theorem markovOpLp_prodKernel_prodMk (hκ : κ.Invariant π) (hacκ : ∀ x, κ x ≪ π)
    (hη : η.Invariant μ) (hacη : ∀ y, η y ≪ μ)
    (hπ : (prodKernel κ η).Invariant (π.prod μ)) (hac : ∀ z, prodKernel κ η z ≪ π.prod μ)
    (a : Lp ℂ 2 π) (c : Lp ℂ 2 μ) :
    markovOpLp (prodKernel κ η) (π.prod μ) hπ hac (prodMk a c)
      = prodMk (markovOpLp κ π hκ hacκ a) (markovOpLp η μ hη hacη c) := by
  apply Lp.ext
  -- the one-dimensional a.e. actions, transported to the product measure
  have h4' : ∀ᵐ z ∂(π.prod μ),
      (markovOpLp κ π hκ hacκ a : V → ℂ) z.1 = kernelIntegral κ (a : V → ℂ) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (markovOpLp_coeFn κ π hκ hacκ a)
  have h5' : ∀ᵐ z ∂(π.prod μ),
      (markovOpLp η μ hη hacη c : W → ℂ) z.2 = kernelIntegral η (c : W → ℂ) z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (markovOpLp_coeFn η μ hη hacη c)
  have h2ae : ((prodMk a c : Lp ℂ 2 (π.prod μ)) : V × W → ℂ)
      =ᵐ[π.prod μ] fun z' => (a : V → ℂ) z'.1 * (c : W → ℂ) z'.2 := coeFn_prodMk a c
  filter_upwards [markovOpLp_coeFn (prodKernel κ η) (π.prod μ) hπ hac (prodMk a c), h2ae,
    coeFn_prodMk (markovOpLp κ π hκ hacκ a) (markovOpLp η μ hη hacη c), h4', h5'] with
    z h1 h2 h3 h4 h5
  rw [h1, h3]
  -- the product kernel's integral of the generator factorizes
  have hcongr : kernelIntegral (prodKernel κ η) ((prodMk a c : Lp ℂ 2 (π.prod μ)) : V × W → ℂ) z
      = kernelIntegral (prodKernel κ η)
          (fun z' => (a : V → ℂ) z'.1 * (c : W → ℂ) z'.2) z :=
    integral_congr_ae ((hac z).ae_le h2ae)
  rw [hcongr, kernelIntegral_prodKernel, ← h4, ← h5]

end ProdOperator

section Diagonal

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]

/-- **A map diagonal on a Hilbert basis scales the coordinates.**  If `T` multiplies the basis
vector `i` by `w i`, then every coordinate of `T x` is `w` times the corresponding coordinate
of `x`.  This is the step that turns "diagonal on the product modes" into the `hdiag` form used
by `productBasis_norm_le`. -/
theorem repr_of_diagonal {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] E) (w : ι → 𝕜)
    (hT : ∀ i, T (b i) = w i • b i) (x : E) (p : ι) :
    b.repr (T x) p = w p * b.repr x p := by
  classical
  -- expand `x`, apply `T`, and read off the `p`-th coordinate
  have hsum : HasSum (fun i => (b.repr x i * w i) • b i) (T x) := by
    refine ((b.hasSum_repr x).map T T.continuous).congr_fun (fun i => ?_)
    rw [Function.comp_apply, map_smul, hT, smul_smul]
  have hmap := hsum.map (innerSL 𝕜 (b p)) (innerSL 𝕜 (b p)).continuous
  have hone := orthonormal_iff_ite.mp b.orthonormal p
  have hfun : (fun i => inner 𝕜 (b p) ((b.repr x i * w i) • b i))
      = fun i => if i = p then b.repr x p * w p else 0 := by
    funext i
    rw [inner_smul_right, hone i]
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  have hsum_eq : (∑' i, inner 𝕜 (b p) ((b.repr x i * w i) • b i)) =
      inner 𝕜 (b p) (T x) := by
    have h := hmap.tsum_eq
    rw [innerSL_apply_apply] at h
    simpa using h
  have hval : inner 𝕜 (b p) (T x) = b.repr x p * w p := by
    rw [← hsum_eq, hfun, tsum_ite_eq]
  have hTx := HilbertBasis.repr_apply_apply b (T x) p
  calc b.repr (T x) p = inner 𝕜 (b p) (T x) := hTx
    _ = b.repr x p * w p := hval
    _ = w p * b.repr x p := mul_comm _ _

end Diagonal

section ProductDiagonal

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {κ : Kernel V V} [IsMarkovKernel κ] {π : Measure V} [IsProbabilityMeasure π]
  {η : Kernel W W} [IsMarkovKernel η] {μ : Measure W} [IsProbabilityMeasure μ]

/-- **The product pCN operator is diagonal on the product modes.**  If the one-dimensional
operators scale their bases by `lam` and `gam`, the product operator scales the product basis
vector `p : ι × κ` by `lam p.1 * gam p.2`. -/
theorem markovOpLp_prodBasis_diagonal (hκ : κ.Invariant π) (hacκ : ∀ x, κ x ≪ π)
    (hη : η.Invariant μ) (hacη : ∀ y, η y ≪ μ)
    (hπ : (prodKernel κ η).Invariant (π.prod μ)) (hac : ∀ z, prodKernel κ η z ≪ π.prod μ)
    {ι κ' : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 π)) (c : HilbertBasis κ' ℂ (Lp ℂ 2 μ))
    (lam : ι → ℝ) (gam : κ' → ℝ)
    (hlam : ∀ i, markovOpLp κ π hκ hacκ (b i) = (lam i : ℂ) • b i)
    (hgam : ∀ j, markovOpLp η μ hη hacη (c j) = (gam j : ℂ) • c j) (p : ι × κ') :
    markovOpLp (prodKernel κ η) (π.prod μ) hπ hac (prodBasis b c p)
      = ((lam p.1 * gam p.2 : ℝ) : ℂ) • prodBasis b c p := by
  rw [prodBasis_apply, markovOpLp_prodKernel_prodMk hκ hacκ hη hacη hπ hac, hlam, hgam,
    prodMk_smul_smul, ← Complex.ofReal_mul]

/-- **The coordinate form**: the product operator is diagonal in the coordinates of the
product basis, with the product eigenvalues `lam p.1 * gam p.2`.  This is exactly the `hdiag`
hypothesis of `productBasis_norm_le`. -/
theorem markovOpLp_prodBasis_repr_diagonal (hκ : κ.Invariant π) (hacκ : ∀ x, κ x ≪ π)
    (hη : η.Invariant μ) (hacη : ∀ y, η y ≪ μ)
    (hπ : (prodKernel κ η).Invariant (π.prod μ)) (hac : ∀ z, prodKernel κ η z ≪ π.prod μ)
    {ι κ' : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 π)) (c : HilbertBasis κ' ℂ (Lp ℂ 2 μ))
    (lam : ι → ℝ) (gam : κ' → ℝ)
    (hlam : ∀ i, markovOpLp κ π hκ hacκ (b i) = (lam i : ℂ) • b i)
    (hgam : ∀ j, markovOpLp η μ hη hacη (c j) = (gam j : ℂ) • c j)
    (x : Lp ℂ 2 (π.prod μ)) (p : ι × κ') :
    (prodBasis b c).repr (markovOpLp (prodKernel κ η) (π.prod μ) hπ hac x) p
      = ((lam p.1 * gam p.2 : ℝ) : ℂ) * (prodBasis b c).repr x p :=
  repr_of_diagonal (prodBasis b c) _ (fun p => ((lam p.1 * gam p.2 : ℝ) : ℂ))
    (fun p => markovOpLp_prodBasis_diagonal hκ hacκ hη hacη hπ hac b c lam gam hlam hgam p)
    x p

end ProductDiagonal

section GaussianProduct

open ProbabilityTheory

/-- **The product pCN operator on the product target `γ ⊗ γ`**: the operator of the product
of the two one-dimensional pCN kernels.  Invariance and absolute continuity of the product
kernel for the product Gaussian are inputs (see the module note). -/
noncomputable def gaussianProdPCNOp (ρ s : ℝ)
    (hπ : (prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s)).Invariant
      ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hac : ∀ z, prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s) z ≪
      (gaussianReal 0 1).prod (gaussianReal 0 1)) :
    Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) →L[ℂ]
      Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  markovOpLp (prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s))
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) hπ hac

/-- **The product pCN operator is diagonal on the product Hermite modes**, with eigenvalue
`ρ ^ m * ρ ^ n`. -/
theorem gaussianProdPCNOp_hermiteBasis (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hπ : (prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s)).Invariant
      ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hac : ∀ z, prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s) z ≪
      (gaussianReal 0 1).prod (gaussianReal 0 1)) (m n : ℕ) :
    gaussianProdPCNOp ρ s hπ hac (gaussianProdHermiteBasis (m, n))
      = ((ρ ^ m * ρ ^ n : ℝ) : ℂ) • gaussianProdHermiteBasis (m, n) := by
  have hlam : ∀ i, markovOpLp (gaussianPCNKernel ρ s) (gaussianReal 0 1)
      (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs)
        (gaussianPCNHilbertBasis i) = ((ρ ^ i : ℝ) : ℂ) • gaussianPCNHilbertBasis i := by
    intro i
    change gaussianPCNOp ρ s hρs hs (gaussianPCNHilbertBasis i) = _
    rw [gaussianPCNHilbertBasis_apply, gaussianPCNOp_hermiteLpNorm, ← Complex.ofReal_pow]
  rw [gaussianProdPCNOp, gaussianProdHermiteBasis]
  exact markovOpLp_prodBasis_diagonal (gaussianPCNKernel_invariant ρ s hρs)
    (gaussianPCNKernel_absolutelyContinuous hs) (gaussianPCNKernel_invariant ρ s hρs)
    (gaussianPCNKernel_absolutelyContinuous hs) hπ hac gaussianPCNHilbertBasis
    gaussianPCNHilbertBasis (fun i => ρ ^ i) (fun j => ρ ^ j) hlam hlam (m, n)

end GaussianProduct

end BookProof.MCMC
