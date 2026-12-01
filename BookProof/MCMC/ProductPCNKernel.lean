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

## The `n`-coordinate iteration

`prodKernel` acts on two coordinates; iterating it gives the pCN kernel of the `n`-coordinate
target `μ^{⊗n}`:

* `piKernel κ n` — **the `n`-coordinate product kernel**, built by splitting coordinate `0` off
  `Fin (n+1) → V` (`piSplitMeas`), applying `prodKernel` to the pair, and pushing the product
  state back; the empty product is `Kernel.id`, and `piKernel_succ_apply` records the state;
* `kernelIntegral_piKernel_succ` — **the integral recursion**: the integral against an
  `(n+1)`-coordinate state is the integral against the product state of the split coordinates;
* `markovOpLp_id_of_subsingleton` — on a subsingleton state space the identity kernel acts as
  the identity on `L²` (the empty product's base case);
* `markovOpLp_piKernel_piBasis_diagonal` — **the `n`-coordinate operator is diagonal on
  `GaussianProductBasis.piBasis`**, with eigenvalue `∏ j, lam (m j)`;
* `gaussianPiPCNOp` with `gaussianPiPCNOp_hermiteBasis` — the `n`-coordinate Gaussian instance,
  diagonal on the `n`-coordinate Hermite basis with eigenvalue `∏ j, ρ ^ (m j)`.

The operator norm at the concrete complement is `GaussianProductGap.gaussianPiPCNOp_norm_le`
(that module imports this one, so the instantiation of `productBasis_norm_le` lives there).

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

/-! ## The `n`-coordinate product kernel

`prodKernel` acts on two coordinates.  Iterating it gives the pCN kernel of the `n`-coordinate
target `μ^{⊗n}`: `piKernel κ n` applies `κ` in every coordinate, and its state at a point is the
`n`-fold product of the coordinate states (`kernelIntegral_piKernel_succ` is the Fubini step).
The resulting operator is diagonal on `piBasis` with eigenvalues `∏ j, λ (m j)`
(`markovOpLp_piKernel_piBasis_diagonal`), and the Gaussian instance `gaussianPiPCNOp` contracts
the orthogonal complement of the constant mode by `ρ`, for every `n` (`gaussianPiPCNOp_norm_le`).

As for the two-coordinate target, invariance of the `n`-coordinate kernel for `μ^{⊗n}` and its
absolute continuity are **inputs** (`hπ`, `hac`), not derived: they are the same
"two σ-finite measures agreeing on measurable rectangles are equal" gap as in the module note.
-/

section PiKernel

/-- The measurable equivalence splitting coordinate `0` off `Fin (n+1) → V`. -/
def piSplitMeas {V : Type*} [MeasurableSpace V] (n : ℕ) :
    (Fin (n + 1) → V) ≃ᵐ V × (Fin n → V) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0

/-- **The `n`-coordinate product kernel**: the kernel whose state at a point is the product of
the coordinate states.  It is built by splitting off coordinate `0` with `piSplitMeas`, applying
the two-coordinate `prodKernel`, and pushing the product state back onto `Fin (n+1) → V`; the
empty product is the identity kernel. -/
noncomputable def piKernel {V : Type*} [MeasurableSpace V] (κ : Kernel V V) :
    (n : ℕ) → Kernel (Fin n → V) (Fin n → V)
  | 0 => Kernel.id
  | n + 1 =>
      Kernel.map ((prodKernel κ (piKernel κ n)).comap (piSplitMeas n) (piSplitMeas n).measurable)
        (piSplitMeas n).symm

/-- The `(n+1)`-coordinate kernel's state at a point: the two-coordinate product kernel at the
split point, pushed back along the splitting equivalence. -/
theorem piKernel_succ_apply {V : Type*} [MeasurableSpace V] (κ : Kernel V V) (n : ℕ)
    (x : Fin (n + 1) → V) :
    piKernel κ (n + 1) x
      = (prodKernel κ (piKernel κ n) (piSplitMeas n x)).map (piSplitMeas n).symm := by
  simp only [piKernel]
  rw [Kernel.map_apply _ (piSplitMeas n).symm.measurable]
  rfl

/-- The `n`-coordinate product kernel is Markov whenever `κ` is. -/
theorem isMarkovKernel_piKernel {V : Type*} [MeasurableSpace V] (κ : Kernel V V)
    [IsMarkovKernel κ] : ∀ n, IsMarkovKernel (piKernel κ n)
  | 0 => by simp only [piKernel]; infer_instance
  | n + 1 => by
      haveI := isMarkovKernel_piKernel κ n
      simp only [piKernel]
      exact Kernel.IsMarkovKernel.map _ (piSplitMeas n).symm.measurable

instance piKernel.instIsMarkovKernel {V : Type*} [MeasurableSpace V] (κ : Kernel V V)
    [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (piKernel κ n) :=
  isMarkovKernel_piKernel κ n

/-- **The integral recursion for the `n`-coordinate kernel.**  The integral against the
`(n+1)`-coordinate state is the integral against the product state of the split coordinates: the
first coordinate is read by `κ`, the remaining `n` by `piKernel κ n`. -/
theorem kernelIntegral_piKernel_succ {V : Type*} [MeasurableSpace V] (κ : Kernel V V)
    [IsMarkovKernel κ] (n : ℕ) (g : (Fin (n + 1) → V) → ℂ) (x : Fin (n + 1) → V)
    (hg : AEStronglyMeasurable g (piKernel κ (n + 1) x)) :
    kernelIntegral (piKernel κ (n + 1)) g x
      = kernelIntegral (prodKernel κ (piKernel κ n)) (fun z => g ((piSplitMeas n).symm z))
          (piSplitMeas n x) := by
  rw [piKernel_succ_apply] at hg
  rw [kernelIntegral, kernelIntegral, piKernel_succ_apply]
  exact integral_map (piSplitMeas n).symm.measurable.aemeasurable hg

/-- **The identity kernel acts as the identity on `L²`** if the state space is a subsingleton:
then every point is the base point, so the Dirac integral is evaluation. -/
theorem markovOpLp_id_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (π : Measure α) [IsProbabilityMeasure π] (hπ : (Kernel.id : Kernel α α).Invariant π)
    (hac : ∀ x, (Kernel.id : Kernel α α) x ≪ π) (f : Lp ℂ 2 π) :
    markovOpLp (Kernel.id : Kernel α α) π hπ hac f = f := by
  refine Lp.ext ?_
  filter_upwards [markovOpLp_coeFn (Kernel.id : Kernel α α) π hπ hac f] with x hx
  rw [hx]
  have hconst : (fun y : α => (f : α → ℂ) y) = fun _ => (f : α → ℂ) x :=
    funext fun y => by rw [Subsingleton.elim y x]
  rw [kernelIntegral, Kernel.id_apply, hconst, integral_const]
  simp [Measure.real]

/-- Splitting the first factor off a product of numbers. -/
theorem prod_univ_succ_tail {n : ℕ} (m : Fin (n + 1) → ℕ) (lam : ℕ → ℝ) :
    (∏ j : Fin (n + 1), lam (m j)) = lam (m 0) * ∏ j : Fin n, lam ((Fin.tail m) j) := by
  rw [Fin.prod_univ_succ]
  congr 2

section PiDiagonal

variable {V : Type*} [MeasurableSpace V] {κ : Kernel V V} [IsMarkovKernel κ]
  {μ : Measure V} [IsProbabilityMeasure μ]

/-- **The `n`-coordinate operator is diagonal on the product basis**, with eigenvalue
`∏ j, λ (m j)`.  This is the `n`-coordinate analogue of `markovOpLp_prodBasis_diagonal`: the
kernel reads the coordinates independently, so a basis vector — a product of coordinate vectors —
is an eigenvector with the product eigenvalue.  `hπ`/`hac` are the invariance and absolute
continuity of every `piKernel κ n` (the product-measure input documented in the module note). -/
theorem markovOpLp_piKernel_piBasis_diagonal (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) {lam : ℕ → ℝ}
    (hκ : κ.Invariant μ) (hacκ : ∀ x, κ x ≪ μ)
    (hlam : ∀ i, markovOpLp κ μ hκ hacκ (b i) = (lam i : ℂ) • b i)
    (hπ : ∀ n, (piKernel κ n).Invariant (piPow μ n))
    (hac : ∀ n, ∀ x, piKernel κ n x ≪ piPow μ n) :
    ∀ (n : ℕ) (m : Fin n → ℕ),
      markovOpLp (piKernel κ n) (piPow μ n) (hπ n) (hac n) (piBasis μ b n m)
        = ((∏ j, lam (m j) : ℝ) : ℂ) • piBasis μ b n m := by
  intro n
  induction n with
  | zero =>
      intro m
      have hm : piBasis μ b 0 m = onePow μ := by simp [piBasis, piBasisZero]
      rw [hm]
      change markovOpLp (Kernel.id : Kernel (Fin 0 → V) (Fin 0 → V)) (piPow μ 0) (hπ 0) (hac 0)
          (onePow μ) = ((∏ j : Fin 0, lam (m j) : ℝ) : ℂ) • onePow μ
      rw [markovOpLp_id_of_subsingleton, Fin.prod_univ_zero]
      simp
  | succ n ih =>
      intro m
      rw [piBasis_succ_eq (μ := μ) b n m]
      set b' : Lp ℂ 2 μ := b (m 0) with hb'
      set cn : Lp ℂ 2 (piPow μ n) := piBasis μ b n (Fin.tail m) with hcn
      -- the split basis vector is a.e. the pointwise product of its two factors
      have hbasis : ((piSplitEquiv μ n (prodMk b' cn) : Lp ℂ 2 (piPow μ (n + 1))) :
          (Fin (n + 1) → V) → ℂ)
          =ᵐ[piPow μ (n + 1)] fun x =>
            (b' : V → ℂ) (x 0) * (cn : (Fin n → V) → ℂ) (Fin.tail x) := by
        have h := piBasis_succ_coeFn μ b n m
        rw [piBasis_succ_eq (μ := μ) b n m] at h
        simpa [hb', hcn] using h
      -- the induction hypothesis at level `n`, as an `Lp` identity
      have hIH : markovOpLp (piKernel κ n) (piPow μ n) (hπ n) (hac n) cn
          = ((∏ j : Fin n, lam ((Fin.tail m) j) : ℝ) : ℂ) • cn := ih (Fin.tail m)
      -- a.e. identifications of the two factor integrals
      have hfac1 : ∀ᵐ x ∂(piPow μ (n + 1)),
          kernelIntegral κ (b' : V → ℂ) (x 0)
            = ((lam (m 0) : ℝ) : ℂ) * (b' : V → ℂ) (x 0) := by
        have h0 : kernelIntegral κ (b' : V → ℂ)
            =ᵐ[μ] fun y => ((lam (m 0) : ℝ) : ℂ) * (b' : V → ℂ) y := by
          refine (markovOpLp_coeFn κ μ hκ hacκ b').symm.trans ?_
          rw [show markovOpLp κ μ hκ hacκ b' = ((lam (m 0) : ℝ) : ℂ) • b' from by
            simpa [hb'] using hlam (m 0)]
          exact Lp.coeFn_smul _ _
        have h2 : (fun z : V × (Fin n → V) => kernelIntegral κ (b' : V → ℂ) z.1)
            =ᵐ[μ.prod (piPow μ n)]
              fun z => ((lam (m 0) : ℝ) : ℂ) * (b' : V → ℂ) z.1 :=
          (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := piPow μ n)).ae_eq_comp h0
        have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)
          |>.quasiMeasurePreserving.ae_eq_comp h2
        filter_upwards [h3] with x hx
        simpa using hx
      have hfac2 : ∀ᵐ x ∂(piPow μ (n + 1)),
          kernelIntegral (piKernel κ n) (cn : (Fin n → V) → ℂ) (Fin.tail x)
            = ((∏ j : Fin n, lam ((Fin.tail m) j) : ℝ) : ℂ)
              * (cn : (Fin n → V) → ℂ) (Fin.tail x) := by
        have h0 : kernelIntegral (piKernel κ n) (cn : (Fin n → V) → ℂ)
            =ᵐ[piPow μ n] fun y =>
              ((∏ j : Fin n, lam ((Fin.tail m) j) : ℝ) : ℂ) * (cn : (Fin n → V) → ℂ) y := by
          refine (markovOpLp_coeFn (piKernel κ n) (piPow μ n) (hπ n) (hac n) cn).symm.trans ?_
          rw [hIH]
          exact Lp.coeFn_smul _ _
        have h2 : (fun z : V × (Fin n → V) =>
              kernelIntegral (piKernel κ n) (cn : (Fin n → V) → ℂ) z.2)
            =ᵐ[μ.prod (piPow μ n)]
              fun z => ((∏ j : Fin n, lam ((Fin.tail m) j) : ℝ) : ℂ)
                * (cn : (Fin n → V) → ℂ) z.2 :=
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := piPow μ n)).ae_eq_comp h0
        have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)
          |>.quasiMeasurePreserving.ae_eq_comp h2
        filter_upwards [h3] with x hx
        simpa using hx
      -- the product integrand is a.e. strongly measurable for the product state
      have hprod : AEStronglyMeasurable
          (fun y : Fin (n + 1) → V =>
            (b' : V → ℂ) (y 0) * (cn : (Fin n → V) → ℂ) (Fin.tail y))
          (piPow μ (n + 1)) :=
        (Lp.memLp (piSplitEquiv μ n (prodMk b' cn))).aestronglyMeasurable.congr hbasis
      refine Lp.ext ?_
      filter_upwards [markovOpLp_coeFn (piKernel κ (n + 1)) (piPow μ (n + 1)) (hπ (n + 1))
          (hac (n + 1)) (piSplitEquiv μ n (prodMk b' cn)),
        Lp.coeFn_smul (((∏ j : Fin (n + 1), lam (m j) : ℝ) : ℂ))
          (piSplitEquiv μ n (prodMk b' cn)),
        hbasis, hfac1, hfac2] with x hxop hxsmul hxb hx1 hx2
      -- the operator value is the integral of the basis vector
      have hstep1 : kernelIntegral (piKernel κ (n + 1))
          ((piSplitEquiv μ n (prodMk b' cn) : Lp ℂ 2 (piPow μ (n + 1))) :
            (Fin (n + 1) → V) → ℂ) x
          = kernelIntegral (piKernel κ (n + 1))
              (fun y : Fin (n + 1) → V =>
                (b' : V → ℂ) (y 0) * (cn : (Fin n → V) → ℂ) (Fin.tail y)) x :=
        integral_congr_ae ((hac (n + 1) x).ae_le hbasis)
      -- the integral recursion to the product state
      have hstep2 : kernelIntegral (piKernel κ (n + 1))
          (fun y : Fin (n + 1) → V =>
            (b' : V → ℂ) (y 0) * (cn : (Fin n → V) → ℂ) (Fin.tail y)) x
          = kernelIntegral (prodKernel κ (piKernel κ n))
              (fun z : V × (Fin n → V) => (b' : V → ℂ) z.1 * (cn : (Fin n → V) → ℂ) z.2)
              (piSplitMeas n x) := by
        rw [kernelIntegral_piKernel_succ κ n _ x
          (AEStronglyMeasurable.mono_ac (hac (n + 1) x) hprod)]
        rfl
      -- Fubini for the product kernel, at the split point
      have hstep3 : kernelIntegral (prodKernel κ (piKernel κ n))
          (fun z : V × (Fin n → V) => (b' : V → ℂ) z.1 * (cn : (Fin n → V) → ℂ) z.2)
          (piSplitMeas n x)
          = kernelIntegral κ (b' : V → ℂ) (x 0)
            * kernelIntegral (piKernel κ n) (cn : (Fin n → V) → ℂ) (Fin.tail x) := by
        simpa [piSplitMeas] using
          kernelIntegral_prodKernel κ (piKernel κ n) (b' : V → ℂ)
            (cn : (Fin n → V) → ℂ) (piSplitMeas n x)
      rw [hxop, hxsmul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hstep1, hstep2, hstep3, hx1, hx2, hxb, prod_univ_succ_tail]
      push_cast
      ring

end PiDiagonal

end PiKernel

/-! ## The `n`-coordinate Gaussian pCN operator

The concrete case: `n` independent copies of the one-coordinate pCN kernel.  Its operator is
diagonal on the `n`-coordinate Hermite basis with eigenvalue `∏ j, ρ ^ (m j)`, and it contracts
every vector orthogonal to the constant mode by `ρ`, uniformly in `n` — the product gap of
`GaussianProductGap` at the concrete complement.
-/

section GaussianPi

open ProbabilityTheory

/-- **The `n`-coordinate pCN operator on `γ^{⊗n}`**: the operator of the coordinatewise product
of `n` one-coordinate pCN kernels.  Invariance and absolute continuity for `γ^{⊗n}` are inputs
(see the module note). -/
noncomputable def gaussianPiPCNOp (ρ s : ℝ) (n : ℕ)
    (hπ : (piKernel (gaussianPCNKernel ρ s) n).Invariant (piPow (gaussianReal 0 1) n))
    (hac : ∀ x, piKernel (gaussianPCNKernel ρ s) n x ≪ piPow (gaussianReal 0 1) n) :
    Lp ℂ 2 (piPow (gaussianReal 0 1) n) →L[ℂ] Lp ℂ 2 (piPow (gaussianReal 0 1) n) :=
  markovOpLp _ _ hπ hac

/-- **The `n`-coordinate Gaussian operator is diagonal on the `n`-coordinate Hermite basis**,
with eigenvalue `ρ ^ (m 0) * ⋯ * ρ ^ (m (n-1)) = ∏ j, ρ ^ (m j)`. -/
theorem gaussianPiPCNOp_hermiteBasis (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hπ : ∀ n, (piKernel (gaussianPCNKernel ρ s) n).Invariant (piPow (gaussianReal 0 1) n))
    (hac : ∀ n, ∀ x, piKernel (gaussianPCNKernel ρ s) n x ≪ piPow (gaussianReal 0 1) n)
    (n : ℕ) (m : Fin n → ℕ) :
    gaussianPiPCNOp ρ s n (hπ n) (hac n) (gaussianPiHermiteBasis n m)
      = ((∏ j, ρ ^ (m j) : ℝ) : ℂ) • gaussianPiHermiteBasis n m := by
  have hlam : ∀ i, markovOpLp (gaussianPCNKernel ρ s) (gaussianReal 0 1)
      (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs)
        (gaussianPCNHilbertBasis i) = ((ρ ^ i : ℝ) : ℂ) • gaussianPCNHilbertBasis i := by
    intro i
    change gaussianPCNOp ρ s hρs hs (gaussianPCNHilbertBasis i) = _
    rw [gaussianPCNHilbertBasis_apply, gaussianPCNOp_hermiteLpNorm, ← Complex.ofReal_pow]
  exact markovOpLp_piKernel_piBasis_diagonal gaussianPCNHilbertBasis
    (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs) hlam
    hπ hac n m

end GaussianPi

end BookProof.MCMC
