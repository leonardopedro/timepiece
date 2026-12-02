/-
# The product pCN kernel on the product target

`GaussianProductBasis` builds the product Hermite basis of `L²(π ⊗ μ)`, and
`GaussianProductGap` bounds a product operator from its eigenvalues on a basis indexed by
product modes.  This module supplies the operator: the pCN kernel of the product target is
the product of the one-dimensional pCN kernels, and it is diagonal on the product modes.

## What is proved

* `prodKernel` — the product of two Markov kernels on the product space, through
  `Kernel.comap` and `Kernel.prod`, with `prodKernel_apply`;
* `prodKernel_invariant`, `prodKernel_absolutelyContinuous` — **the product measure is
  invariant for the product kernel, and every state is absolutely continuous**, derived from the
  factor statements by rectangle uniqueness (`Measure.prod_eq`, `AbsolutelyContinuous.prod`);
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

## Rectangle uniqueness: the invariance inputs are derived

`markovOpLp` needs the product measure to be invariant for the product kernel, and each state
of the product kernel to be absolutely continuous with respect to the product measure.  Both are
**derived**, not assumed.  `prodKernel_invariant` evaluates the bound measure on a rectangle,
where Fubini factorizes it into `(π.bind κ) s * (μ.bind η) t`; invariance of the factors makes
that `π s * μ t`, and rectangle uniqueness for σ-finite measures (`Measure.prod_eq`) identifies
the bound measure with `π.prod μ`.  `prodKernel_absolutelyContinuous` is
`AbsolutelyContinuous.prod` of the factor statements.  The conjugation along the splitting
equivalence carries both statements to `piKernel κ n` (`piKernel_invariant`,
`piKernel_absolutelyContinuous`).  The rest of the chain — the kernel, its coordinatewise
action, the operator, and the diagonalisation — was already unconditional.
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

/-! ### Rectangle uniqueness: the product kernel preserves a product measure

The invariance and absolute continuity of the product kernel are not extra inputs: they follow
from the factor statements by rectangle uniqueness for σ-finite measures, which Mathlib does have
in the form `Measure.prod_eq` (two σ-finite measures equal on measurable rectangles are equal).
This removes the `hπ`/`hac` parameters of the two-coordinate and `n`-coordinate operators.
-/

section ProdKernelInvariant

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {κ : Kernel V V} [IsMarkovKernel κ] {π : Measure V} [IsProbabilityMeasure π]
  {η : Kernel W W} [IsMarkovKernel η] {μ : Measure W} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure π] in
/-- **The product kernel's states are absolutely continuous** when both factors are: the state
at `z` is the product of the two factor states (`prodKernel_apply`), and a product of absolutely
continuous measures is absolutely continuous for the product (`AbsolutelyContinuous.prod`). -/
theorem prodKernel_absolutelyContinuous (hacκ : ∀ x, κ x ≪ π) (hacη : ∀ y, η y ≪ μ)
    (z : V × W) : prodKernel κ η z ≪ π.prod μ := by
  rw [prodKernel_apply]
  exact (hacκ z.1).prod (hacη z.2)

/-- **The product kernel preserves the product of invariant measures.**  On a rectangle
`s ×ˢ t` the bound measure is the integral of `κ z.1 s * η z.2 t`, which factorizes by Fubini
into `(π.bind κ) s * (μ.bind η) t`, and invariance of the factors makes that `π s * μ t`.  The
measure is therefore the product measure, by rectangle uniqueness (`Measure.prod_eq`). -/
theorem prodKernel_invariant (hκ : κ.Invariant π) (hη : η.Invariant μ) :
    (prodKernel κ η).Invariant (π.prod μ) := by
  refine (Measure.prod_eq ?_).symm
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) (prodKernel κ η).measurable.aemeasurable]
  have hpt : ∀ z : V × W, prodKernel κ η z (s ×ˢ t) = κ z.1 s * η z.2 t := by
    intro z
    rw [prodKernel_apply, Measure.prod_prod]
  simp_rw [hpt]
  rw [lintegral_prod_mul (Kernel.measurable_coe κ hs).aemeasurable
    (Kernel.measurable_coe η ht).aemeasurable]
  rw [← Measure.bind_apply hs κ.measurable.aemeasurable,
    ← Measure.bind_apply ht η.measurable.aemeasurable, hκ.def, hη.def]

end ProdKernelInvariant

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
kernel are derived from the one-dimensional statements (`prodKernel_invariant`,
`prodKernel_absolutelyContinuous`), not assumed. -/
noncomputable def gaussianProdPCNOp (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) →L[ℂ]
      Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  markovOpLp (prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s))
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
    (prodKernel_invariant (gaussianPCNKernel_invariant ρ s hρs)
      (gaussianPCNKernel_invariant ρ s hρs))
    (prodKernel_absolutelyContinuous (gaussianPCNKernel_absolutelyContinuous hs)
      (gaussianPCNKernel_absolutelyContinuous hs))

/-- **The product pCN operator is diagonal on the product Hermite modes**, with eigenvalue
`ρ ^ m * ρ ^ n`. -/
theorem gaussianProdPCNOp_hermiteBasis (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (m n : ℕ) :
    gaussianProdPCNOp ρ s hρs hs (gaussianProdHermiteBasis (m, n))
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
    (gaussianPCNKernel_absolutelyContinuous hs)
    (prodKernel_invariant (gaussianPCNKernel_invariant ρ s hρs)
      (gaussianPCNKernel_invariant ρ s hρs))
    (prodKernel_absolutelyContinuous (gaussianPCNKernel_absolutelyContinuous hs)
      (gaussianPCNKernel_absolutelyContinuous hs)) gaussianPCNHilbertBasis
    gaussianPCNHilbertBasis (fun i => ρ ^ i) (fun j => ρ ^ j) hlam hlam (m, n)

end GaussianProduct

/-! ## The `n`-coordinate product kernel

`prodKernel` acts on two coordinates.  Iterating it gives the pCN kernel of the `n`-coordinate
target `μ^{⊗n}`: `piKernel κ n` applies `κ` in every coordinate, and its state at a point is the
`n`-fold product of the coordinate states (`kernelIntegral_piKernel_succ` is the Fubini step).
The resulting operator is diagonal on `piBasis` with eigenvalues `∏ j, λ (m j)`
(`markovOpLp_piKernel_piBasis_diagonal`), and the Gaussian instance `gaussianPiPCNOp` contracts
the orthogonal complement of the constant mode by `ρ`, for every `n` (`gaussianPiPCNOp_norm_le`).

Invariance of `piKernel κ n` for `μ^{⊗n}` and the absolute continuity of its states are
derived too, by induction on `n` (`piKernel_invariant`, `piKernel_absolutelyContinuous`): the
empty product is the identity kernel on a probability space, and the successor case conjugates
the two-coordinate statements along the measure-preserving splitting `piSplitMeas`.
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

/-! ### The `n`-coordinate measure is a pushforward

The recursion `piKernel κ (n+1) = (prodKernel κ (piKernel κ n) ∘ piSplitMeas).map piSplitMeas.symm`
conjugates the kernel by a measure-preserving equivalence; the same conjugation carries the
invariance and absolute-continuity statements of the two-coordinate factors to `μ^{⊗n}`.
-/

/-- **Pushing a measure forward and then binding** is binding the composed kernel. -/
theorem Measure.bind_map_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure α) {f : α → β} (hf : Measurable f)
    {g : β → Measure γ} (hg : AEMeasurable g (ν.map f)) :
    (ν.map f).bind g = ν.bind fun a => g (f a) := by
  ext s hs
  calc (Measure.map f ν).bind g s
      = ∫⁻ b, g b s ∂(Measure.map f ν) := Measure.bind_apply hs hg
    _ = ∫⁻ a, g (f a) s ∂ν :=
        lintegral_map' ((Measure.measurable_coe hs).comp_aemeasurable hg) hf.aemeasurable
    _ = (ν.bind fun a => g (f a)) s :=
        (Measure.bind_apply hs (hg.comp_aemeasurable hf.aemeasurable)).symm

/-- **Pushing a bind forward** is binding the pushed-forward states. -/
theorem Measure.map_bind_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure α) {g : α → Measure β} (hg : AEMeasurable g ν)
    {f : β → γ} (hf : Measurable f) :
    (ν.bind g).map f = ν.bind fun a => (g a).map f := by
  ext s hs
  calc (ν.bind g).map f s
      = (ν.bind g) (f ⁻¹' s) := Measure.map_apply hf hs
    _ = ∫⁻ a, g a (f ⁻¹' s) ∂ν := Measure.bind_apply (hf hs) hg
    _ = ∫⁻ a, (g a).map f s ∂ν :=
        lintegral_congr fun a => (Measure.map_apply hf hs).symm
    _ = (ν.bind fun a => (g a).map f) s :=
        (Measure.bind_apply hs ((Measure.measurable_map f hf).comp_aemeasurable hg)).symm

/-- The `n`-coordinate product measure is the pushforward of the split product measure. -/
theorem piPow_succ_map {V : Type*} [MeasurableSpace V] (μ : Measure V) [SigmaFinite μ]
    (n : ℕ) : Measure.map (piSplitMeas n).symm (μ.prod (piPow μ n)) = piPow μ (n + 1) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).map_eq
  simp only [piSplitMeas] at h ⊢
  rw [← h, Measure.map_map (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    (MeasurableEquiv.piFinSuccAbove _ 0).measurable]
  simp

/-- **The `n`-coordinate product kernel preserves `μ^{⊗n}`**, by induction on `n`: the empty
product is the identity kernel, and the successor case conjugates the two-coordinate invariance
`prodKernel_invariant` along the measure-preserving splitting `piSplitMeas`. -/
theorem piKernel_invariant {V : Type*} [MeasurableSpace V] (κ : Kernel V V) [IsMarkovKernel κ]
    {μ : Measure V} [IsProbabilityMeasure μ] (hκ : κ.Invariant μ) :
    ∀ n, (piKernel κ n).Invariant (piPow μ n)
  | 0 => by
      rw [Kernel.Invariant]
      simp only [piKernel]
      have hid : (⇑(Kernel.id : Kernel (Fin 0 → V) (Fin 0 → V)))
          = fun x => Measure.dirac x := by
        funext x
        rw [Kernel.id_apply]
      rw [hid]
      exact Measure.bind_dirac
  | n + 1 => by
      have hIH := piKernel_invariant κ hκ n
      have hK : (prodKernel κ (piKernel κ n)).Invariant (μ.prod (piPow μ n)) :=
        prodKernel_invariant hκ hIH
      have hfun : (fun y : V × (Fin n → V) => piKernel κ (n + 1) ((piSplitMeas n).symm y))
          = fun y => (prodKernel κ (piKernel κ n) y).map (piSplitMeas n).symm := by
        funext y
        rw [piKernel_succ_apply]
        simp
      rw [Kernel.Invariant, ← piPow_succ_map μ n,
        Measure.bind_map_comp _ (piSplitMeas n).symm.measurable
          (piKernel κ (n + 1)).aemeasurable, hfun]
      rw [← Measure.map_bind_comp _ (prodKernel κ (piKernel κ n)).aemeasurable
        (piSplitMeas n).symm.measurable, hK.def]

/-- **The `n`-coordinate product kernel's states are absolutely continuous** when the factor
kernel's states are: the empty product is a Dirac mass on a probability space, and the successor
case pushes the two-coordinate statement along the splitting. -/
theorem piKernel_absolutelyContinuous {V : Type*} [MeasurableSpace V] (κ : Kernel V V)
    [IsMarkovKernel κ] {μ : Measure V} [IsProbabilityMeasure μ] (hac : ∀ x, κ x ≪ μ) :
    ∀ n (x : Fin n → V), piKernel κ n x ≪ piPow μ n
  | 0, x => by
      simp only [piKernel]
      rw [Kernel.id_apply]
      refine Measure.AbsolutelyContinuous.mk fun s _ hs0 => ?_
      have hx : x ∉ s := by
        intro hxs
        have huniv : s = Set.univ := by
          ext y
          simp only [Set.mem_univ, iff_true]
          exact Subsingleton.elim y x ▸ hxs
        rw [huniv, piPow_zero_univ] at hs0
        exact one_ne_zero hs0
      have hempty : s = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => hx (Subsingleton.elim y x ▸ hy)
      rw [hempty]
      exact measure_empty
  | n + 1, x => by
      have hIH := piKernel_absolutelyContinuous κ hac n
      rw [piKernel_succ_apply, ← piPow_succ_map μ n]
      exact Measure.AbsolutelyContinuous.map
        (prodKernel_absolutelyContinuous hac hIH (piSplitMeas n x)) (piSplitMeas n).symm.measurable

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
of `n` one-coordinate pCN kernels.  Invariance and absolute continuity for `γ^{⊗n}` are derived
from the one-dimensional statements (`piKernel_invariant`, `piKernel_absolutelyContinuous`). -/
noncomputable def gaussianPiPCNOp (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) :
    Lp ℂ 2 (piPow (gaussianReal 0 1) n) →L[ℂ] Lp ℂ 2 (piPow (gaussianReal 0 1) n) :=
  markovOpLp _ _ (piKernel_invariant (gaussianPCNKernel ρ s)
    (gaussianPCNKernel_invariant ρ s hρs) n)
    (piKernel_absolutelyContinuous (gaussianPCNKernel ρ s)
      (gaussianPCNKernel_absolutelyContinuous hs) n)

/-- **The `n`-coordinate Gaussian operator is diagonal on the `n`-coordinate Hermite basis**,
with eigenvalue `ρ ^ (m 0) * ⋯ * ρ ^ (m (n-1)) = ∏ j, ρ ^ (m j)`. -/
theorem gaussianPiPCNOp_hermiteBasis (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (n : ℕ) (m : Fin n → ℕ) :
    gaussianPiPCNOp ρ s hρs hs n (gaussianPiHermiteBasis n m)
      = ((∏ j, ρ ^ (m j) : ℝ) : ℂ) • gaussianPiHermiteBasis n m := by
  have hlam : ∀ i, markovOpLp (gaussianPCNKernel ρ s) (gaussianReal 0 1)
      (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs)
        (gaussianPCNHilbertBasis i) = ((ρ ^ i : ℝ) : ℂ) • gaussianPCNHilbertBasis i := by
    intro i
    change gaussianPCNOp ρ s hρs hs (gaussianPCNHilbertBasis i) = _
    rw [gaussianPCNHilbertBasis_apply, gaussianPCNOp_hermiteLpNorm, ← Complex.ofReal_pow]
  exact markovOpLp_piKernel_piBasis_diagonal gaussianPCNHilbertBasis
    (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs) hlam
    (piKernel_invariant (gaussianPCNKernel ρ s) (gaussianPCNKernel_invariant ρ s hρs))
    (piKernel_absolutelyContinuous (gaussianPCNKernel ρ s)
      (gaussianPCNKernel_absolutelyContinuous hs)) n m

end GaussianPi

end BookProof.MCMC
