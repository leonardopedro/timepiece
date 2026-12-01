import Mathlib
import BookProof.MCMC.GaussianPCNGap
-- the product basis that discharges `productBasis_norm_le`'s basis hypothesis
import BookProof.MCMC.GaussianProductBasis
-- the product pCN kernel, diagonal on the product modes
import BookProof.MCMC.ProductPCNKernel

/-!
# Chapter GaussianProductGap — the product gap and the bounded-oscillation comparison

This is packet **S1** (second module) of `pcnl.md`'s active S0–S6 work order, executing
Q2/T3.  Two independent statements are collected here.

## §1. The product gap

For the *exact* product target `π_r ⊗ μ_n` with `Φ(z,w) = Φ_r(z)`, the posterior factors and the
simultaneous product kernel acts on product Hermite modes with eigenvalues
`a_i · ρ^{j}` (the `z`-block spectrum times the complement pCN modes).  The centred operator
norm is therefore the supremum of `|a_i ρ^j|` over `(i,j) ≠ (0,0)`.  Since the constant modes
have `a_0 = 1` and `ρ⁰ = 1`, this supremum is

`max (1 − γ_r) |ρ|  =  1 − min (γ_r) (1 − |ρ|)`,

which is **independent of the complement dimension `n`**.  `prod_eigen_le` proves the numerical
supremum, `product_eigenvalue_bound` instantiates the complement factors at the Gaussian pCN
modes `|ρ|^j` (using `abs_rho_pow_le` from `GaussianPCNGap`), and
`product_gap_eq_one_sub_min` rewrites the contraction as `1 − min(γ_r, 1 − |ρ|)`.

The complement's actual dimension enters through its index type, and that is where
independence has to be shown: `complement_mode_le_one` and `complement_mode_le_abs_rho` bound the
mode `α : Fin n → ℕ` by `1` and, unless `α = 0`, by `|ρ|` — `n` is absent from both bounds — so
`product_eigenvalue_bound_fin` states the gap for every `n` at once.

**B:** this is the spectrum/contraction arithmetic of the product factorisation, not a new
construction of the product Hilbert basis.  The concrete Gaussian product measure and its
Hermite basis are not rebuilt here; the `z`-block spectrum `a` is an explicit input, exactly
as the plan's `γ_r` is.

## §1b. From the mode bound to an operator norm

The mode bound is a statement about numbers.  `tsum_norm_repr_sq` (Parseval in the coordinates
of a Hilbert basis, `b.repr` being a linear isometry to `lp 2`) and
`norm_apply_le_of_repr_diagonal` (a map that is diagonal on a Hilbert basis with `|λ i| ≤ c` off
an index set `S` contracts vectors vanishing on `S` by `c`) turn it into one about norms.
`productBasis_norm_le` is the product instance: on a Hilbert basis indexed by the product modes
`ι × (Fin n → ℕ)` and diagonal with the product eigenvalues `a i · ∏ j, |ρ| ^ (α j)`, `T`
contracts the orthogonal complement of the constant mode by `1 − min (γ, 1 − |ρ|)`.

## §1c. The same bound at the concrete target

The bound becomes a statement about the actual product pCN operator: `reindexBasis` moves the
product Hermite basis from `ℕ × ℕ` to the `Fin 1 → ℕ` complement index, and
`gaussianProdPCNOp_norm_le` applies `productBasis_norm_le` to `gaussianProdPCNOp`, giving the
contraction `ρ` on the orthogonal complement of the constant mode.  Invariance and absolute
continuity of the product kernel are no longer inputs: `BookProof.MCMC.ProductPCNKernel` derives
them from the one-dimensional statements.

## §1d. The full product target `π_r ⊗ μ_n`

`prodPiPCNOp_norm_le` is the operator the plan's product target asks for: the tilt block's
operator times the `n`-coordinate pCN operator, read at the product basis `prodBasis bz
(piBasis μ bv n)`, whose index `ι × (Fin n → ℕ)` is the tilt mode set times the complement
modes.  The bound `1 − min (γ, 1 − |ρ|)` contains neither `n` nor `ι`.  At the Gaussian tilt
block the operator is `gaussianTiltPiPCNOp`, and `gaussianTiltPiPCNOp_norm_le` reads the gap as
`max ρz ρ`.

**B:** the bound is stated for an abstract basis, since it uses only the eigenvalue structure
`a i · ∏ j, |ρ| ^ (α j)` on the product index set, which is what `product_eigenvalue_bound_fin`
supplies.  The basis itself is now supplied by `BookProof.MCMC.GaussianProductBasis` (its vectors
are `prodMk` of the factor vectors, orthonormal and dense by `orthonormal_prodMk_family` and
`prodBasis_dense_span`) and the product kernel by `BookProof.MCMC.ProductPCNKernel`; §1c below
instantiates the bound with both.

## §2. T3's bounded-oscillation comparison

With `osc Φ ≤ B`, the Gibbs density ratios obey `q(y)/q(x) ≤ e^B` (`gibbs_ratio_le_exp`).  The
Dirichlet and target-variance comparisons then transfer a prior Poincaré gap `g₀` to
`(q₋/q₊) g₀`, and the density bound turns the ratio into `e^{−B}` (`gap_comparison`,
`gap_comparison_exp`).  Lazifying doubles the absolute gap, giving `½ e^{−B} g₀`
(`lazy_absolute_gap_nonneg`, `lazy_absolute_gap_le_half`).  At the pCN value `g₀ = 1 − ρ` this
is T3's `½ e^{−B}(1 − ρ)`.

**C:** the two analytic comparisons (`E_MH ≥ q₋ E₀` and `Var_π ≤ q₊ Var_μ₀`) are taken as the
named hypotheses of `gap_comparison`, matching T3's proof chain; this module proves the
algebraic transfer and the density bound, not the two form/variance comparisons themselves.
-/

namespace BookProof.MCMC.GaussianProductGap

open Filter MeasureTheory

/-! ## §1. The product gap -/

/-- **The product eigenvalue bound.**  If the constant `z`-mode is an eigenvalue `1`, the
non-constant `z`-modes contract by `1 − γ`, and the complement modes are bounded by `ρ ≤ 1`,
then every non-constant product mode contracts by at most `max (1 − γ) ρ`. -/
theorem prod_eigen_le {ι κ : Type*} [Zero ι] [Zero κ] {a : ι → ℝ} {b : κ → ℝ} {γ ρ : ℝ}
    (ha0 : a 0 = 1) (ha : ∀ i, i ≠ 0 → |a i| ≤ 1 - γ)
    (hb1 : ∀ j, |b j| ≤ 1) (hb : ∀ j, j ≠ 0 → |b j| ≤ ρ)
    (hγ1 : γ ≤ 1) {p : ι × κ} (hp : p ≠ (0, 0)) :
    |a p.1 * b p.2| ≤ max (1 - γ) ρ := by
  rw [abs_mul]
  rcases eq_or_ne p.1 0 with hi | hi
  · rcases eq_or_ne p.2 0 with hj | hj
    · exact absurd (Prod.ext hi hj) hp
    · rw [hi, ha0, abs_one, one_mul]
      exact le_trans (hb p.2 hj) (le_max_right _ _)
  · have h1 : |a p.1| ≤ 1 - γ := ha p.1 hi
    have h2 : |b p.2| ≤ 1 := hb1 p.2
    calc |a p.1| * |b p.2| ≤ (1 - γ) * 1 := by
          exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      _ = 1 - γ := mul_one _
      _ ≤ max (1 - γ) ρ := le_max_left _ _

/-- **The Gaussian complement instance.**  For the pCN multiplier `ρ` with `ρ² + s² = 1` and
`s ≠ 0`, the complement modes `|ρ|^j` satisfy §1's hypotheses, so the product contraction is
`max (1 − γ) |ρ|` — independent of the complement dimension. -/
theorem product_eigenvalue_bound {ρ s γ : ℝ} (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    {ι : Type*} [Zero ι] {a : ι → ℝ} (ha0 : a 0 = 1)
    (ha : ∀ i, i ≠ 0 → |a i| ≤ 1 - γ) (hγ1 : γ ≤ 1) {p : ι × ℕ}
    (hp : p ≠ (0, 0)) :
    |a p.1 * |ρ| ^ p.2| ≤ max (1 - γ) |ρ| := by
  refine prod_eigen_le ha0 ha ?_ ?_ hγ1 hp
  · intro j
    rw [abs_pow, abs_abs]
    exact pow_le_one₀ (abs_nonneg ρ) (abs_rho_lt_one hρs hs).le
  · intro j hj
    rw [abs_pow, abs_abs]
    exact abs_rho_pow_le hρs hs (Nat.one_le_iff_ne_zero.mpr hj)

/-- The product contraction rewrites as `1 − min(γ, 1 − |ρ|)`: the absolute gap is
`min(γ, 1 − |ρ|)`, the plan's complement-dimension-independent value. -/
theorem product_gap_eq_one_sub_min {γ ρ : ℝ} :
    max (1 - γ) |ρ| = 1 - min γ (1 - |ρ|) := by
  rcases le_total γ (1 - |ρ|) with h | h
  · rw [min_eq_left h]
    have hle : |ρ| ≤ 1 - γ := by linarith
    rw [max_eq_left hle]
  · rw [min_eq_right h]
    have hle : 1 - γ ≤ |ρ| := by linarith
    rw [max_eq_right hle]
    ring

/-- **The complement is `n` pCN coordinates.**  A product of `n` Gaussian coordinates has modes
indexed by `α : Fin n → ℕ`, with eigenvalue `∏ j, |ρ| ^ (α j) = |ρ| ^ (∑ j, α j)`.  Every mode
contracts by at most `1`.  At `n = 0` the only mode is `α = 0`, the constant one. -/
theorem complement_mode_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {n : ℕ} (α : Fin n → ℕ) :
    |∏ j, |ρ| ^ (α j)| ≤ 1 := by
  rw [Finset.abs_prod]
  simp only [abs_pow, abs_abs]
  exact Finset.prod_le_one (fun i _ => pow_nonneg (abs_nonneg ρ) _) fun i _ =>
    pow_le_one₀ (abs_nonneg ρ) hρ

/-- **No non-constant complement mode beats `|ρ|`.**  A multiindex `α ≠ 0` has some `α j > 0`, so
the eigenvalue `|ρ| ^ (∑ j, α j)` has exponent at least one; with `|ρ| ≤ 1`, that is at most
`|ρ|` itself.  The number `n` of coordinates does not enter the bound. -/
theorem complement_mode_le_abs_rho {ρ : ℝ} (hρ : |ρ| ≤ 1) {n : ℕ} {α : Fin n → ℕ}
    (hα : α ≠ 0) : |∏ j, |ρ| ^ (α j)| ≤ |ρ| := by
  rw [Finset.abs_prod]
  simp only [abs_pow, abs_abs]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
  have hpos : 0 < α j := Nat.pos_of_ne_zero hj
  have hsum : 1 ≤ ∑ i, α i :=
    le_trans hpos (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j))
  have hrewrite : ∏ i, |ρ| ^ (α i) = |ρ| ^ (∑ i, α i) := Finset.prod_pow_eq_pow_sum _ _ _
  rw [hrewrite]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsum
  rw [hk, pow_add, pow_one]
  exact mul_le_of_le_one_right (abs_nonneg ρ) (pow_le_one₀ (abs_nonneg ρ) hρ)

/-- **The product gap with an `n`-coordinate complement.**  With the `z`-block contracting at
`1 − γ` off its constant mode and the complement's `n` coordinates contributing the modes
`∏ j, |ρ| ^ (α j)`, every non-constant product mode contracts by at most
`max (1 − γ) |ρ| = 1 − min (γ, 1 − |ρ|)`, for every `n`.  The bound contains no `n`: additional
untouched coordinates only add multiindices, and none of them beats `|ρ|`. -/
theorem product_eigenvalue_bound_fin {ρ s γ : ℝ} (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    {ι : Type*} [Zero ι] {a : ι → ℝ} (ha0 : a 0 = 1)
    (ha : ∀ i, i ≠ 0 → |a i| ≤ 1 - γ) (hγ1 : γ ≤ 1) {n : ℕ} {p : ι × (Fin n → ℕ)}
    (hp : p ≠ (0, 0)) :
    |a p.1 * ∏ j, |ρ| ^ (p.2 j)| ≤ 1 - min γ (1 - |ρ|) := by
  rw [← product_gap_eq_one_sub_min]
  refine prod_eigen_le (b := fun α : Fin n → ℕ => ∏ j, |ρ| ^ (α j)) ha0 ha ?_ ?_ hγ1 hp
  · intro j
    exact complement_mode_le_one (abs_rho_lt_one hρs hs).le j
  · intro j hj
    exact complement_mode_le_abs_rho (abs_rho_lt_one hρs hs).le hj

/-! ## §1b. From a diagonalised product to an operator norm

The mode bound above is a statement about numbers.  Turning it into an operator-norm statement
needs one Hilbert-space step: on a Hilbert basis, a bounded linear map whose coordinates are
diagonal is controlled by its eigenvalues.  The two lemmas here are general; the third is the
product-target instance, whose index type `ι × (Fin n → ℕ)` is exactly the product mode set of
`π_r ⊗ μ_n` (`ι` for the tilted `z`-block, `Fin n → ℕ` for the complement). -/

/-- **Parseval in coordinates.**  For a Hilbert basis `b` of `E`, the coordinate family of `y`
has squared norm summing to `‖y‖ ^ 2`.  (`b.repr` is a linear isometry to `lp 2`, and the `lp`
norm is the `2`-power sum, so this is `lp.norm_eq_tsum_rpow` read backwards.) -/
theorem tsum_norm_repr_sq {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) (y : E) :
    ∑' i, ‖b.repr y i‖ ^ 2 = ‖y‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_eq_tsum_rpow (p := (2 : ENNReal)) hp (b.repr y)
  rw [show (2 : ENNReal).toReal = 2 by norm_num] at h
  rw [← b.repr.norm_map y, h, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  exact tsum_congr fun i => (Real.rpow_two (‖b.repr y i‖)).symm

/-- **A diagonal operator is bounded by its eigenvalues.**  If `T` multiplies the `i`-th
coordinate by `lam i`, and `|lam i| ≤ c` off a set `S` of indices, then on vectors whose `S`
coordinates vanish `T` contracts by `c`.  This is the step that converts `prod_eigen_le` into a
statement about norms; nothing here depends on the dimension or on the cardinality of `S`. -/
theorem norm_apply_le_of_repr_diagonal {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] E) (lam : ι → ℝ)
    (hdiag : ∀ (x : E) (i : ι), b.repr (T x) i = (lam i : 𝕜) * b.repr x i)
    {c : ℝ} (hc : 0 ≤ c) {S : ι → Prop} (hS : ∀ i, ¬ S i → |lam i| ≤ c)
    {x : E} (hx : ∀ i, S i → b.repr x i = 0) : ‖T x‖ ≤ c * ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hterm : ∀ i, ‖b.repr (T x) i‖ ^ 2 ≤ c ^ 2 * ‖b.repr x i‖ ^ 2 := by
    intro i
    rw [hdiag x i, norm_mul, mul_pow, RCLike.norm_ofReal]
    by_cases hi : S i
    · simp [hx i hi]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hS i hi) 2)
        (by positivity)
  have hsq : ‖T x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
    calc ‖T x‖ ^ 2 = ∑' i, ‖b.repr (T x) i‖ ^ 2 := (tsum_norm_repr_sq b (T x)).symm
      _ ≤ ∑' i, c ^ 2 * ‖b.repr x i‖ ^ 2 :=
          Summable.tsum_le_tsum hterm (by simpa using (lp.memℓp (b.repr (T x))).summable h2)
            (by simpa using (((lp.memℓp (b.repr x)).summable h2).mul_left _))
      _ = c ^ 2 * ‖x‖ ^ 2 := by rw [tsum_mul_left, tsum_norm_repr_sq b x]
  rw [show c ^ 2 * ‖x‖ ^ 2 = (c * ‖x‖) ^ 2 by ring] at hsq
  have := sq_le_sq.mp hsq
  simpa [abs_of_nonneg hc, abs_of_nonneg (norm_nonneg x)] using this

/-- **The product gap as an operator norm.**  Let `b` be a Hilbert basis of the product target's
space indexed by the product modes `ι × (Fin n → ℕ)` — the tilted `z`-block's modes and the
`n`-dimensional complement's modes — and suppose `T` is diagonal on it with the product
eigenvalues `a i · ∏ j, |ρ| ^ (α j)`.  Then every vector orthogonal to the constant mode `(0, 0)`
contracted by `T` by at most

`1 − min (γ, 1 − |ρ|)`,

independently of `n`.  The mode set grows with `n`, but `complement_mode_le_abs_rho` bounds every
non-constant complement mode by `|ρ|`, so no additional coordinate can beat the two factors. -/
theorem productBasis_norm_le {ι : Type*} [Zero ι] {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {n : ℕ}
    (b : HilbertBasis (ι × (Fin n → ℕ)) 𝕜 E) (T : E →L[𝕜] E) (a : ι → ℝ)
    {ρ s γ : ℝ} (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (ha0 : a 0 = 1) (ha : ∀ i, i ≠ 0 → |a i| ≤ 1 - γ) (hγ1 : γ ≤ 1)
    (hdiag : ∀ (x : E) (p : ι × (Fin n → ℕ)),
      b.repr (T x) p = ((a p.1 * ∏ j, |ρ| ^ (p.2 j) : ℝ) : 𝕜) * b.repr x p)
    {x : E} (hx : b.repr x (0, 0) = 0) :
    ‖T x‖ ≤ (1 - min γ (1 - |ρ|)) * ‖x‖ := by
  have hρ1 : |ρ| < 1 := abs_rho_lt_one hρs hs
  have hc : 0 ≤ 1 - min γ (1 - |ρ|) := by
    have h1 := min_le_right γ (1 - |ρ|)
    have h2 := abs_nonneg ρ
    linarith
  refine norm_apply_le_of_repr_diagonal b T
    (fun p : ι × (Fin n → ℕ) => a p.1 * ∏ j, |ρ| ^ (p.2 j)) hdiag hc
    (S := fun p => p = (0, 0)) ?_ (x := x) ?_
  · intro p hp
    exact product_eigenvalue_bound_fin hρs hs ha0 ha hγ1 hp
  · intro p hp
    rw [hp]
    exact hx

/-! ## §1c. The concrete product gap

`productBasis_norm_le` bounds an abstract `T` that is diagonal on a basis indexed by
`ι × (Fin n → ℕ)`.  For the two-coordinate target `γ ⊗ γ` the complement is one coordinate, so
`n = 1`, and `Fin 1 → ℕ` is equivalent to `ℕ`.  `reindexBasis` carries the product Hermite basis
to that index, and `gaussianProdPCNOp_norm_le` instantiates the abstract bound with the concrete
operator `gaussianProdPCNOp` and the product modes: on the orthogonal complement of the constant
mode the product kernel contracts by `ρ`, the one-coordinate pCN rate, with the second coordinate
adding no factor.  The bound is met exactly: `gaussianProdPCNOp_hermiteBasis` gives the mode
`(0, 1)` the eigenvalue `ρ`.
-/

section ConcreteProductGap

open MeasureTheory ProbabilityTheory

/-- **The concrete product gap.**  For the two-coordinate Gaussian target `γ ⊗ γ` and the
product pCN operator with multiplier `ρ ∈ [0, 1]`, every vector orthogonal to the constant product
mode contracts by `ρ`: the two particle coordinates each contribute their one-coordinate pCN rate
`ρ`, and `n = 1` coordinate of the complement already exhausts the bound.  This is
`productBasis_norm_le` instantiated at the product Hermite basis, reindexed from `ℕ × ℕ` to the
`Fin 1 → ℕ` complement index. -/
theorem gaussianProdPCNOp_norm_le (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {x : Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))}
    (hx : gaussianProdHermiteBasis.repr x (0, 0) = 0) :
    ‖gaussianProdPCNOp ρ s hρs hs x‖ ≤ ρ * ‖x‖ := by
  have hπ : (prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s)).Invariant
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    prodKernel_invariant (gaussianPCNKernel_invariant ρ s hρs)
      (gaussianPCNKernel_invariant ρ s hρs)
  have hac : ∀ z, prodKernel (gaussianPCNKernel ρ s) (gaussianPCNKernel ρ s) z ≪
      (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    prodKernel_absolutelyContinuous (gaussianPCNKernel_absolutelyContinuous hs)
      (gaussianPCNKernel_absolutelyContinuous hs)
  have hlam : ∀ i, markovOpLp (gaussianPCNKernel ρ s) (gaussianReal 0 1)
      (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs)
        (gaussianPCNHilbertBasis i) = ((ρ ^ i : ℝ) : ℂ) • gaussianPCNHilbertBasis i := by
    intro i
    change gaussianPCNOp ρ s hρs hs (gaussianPCNHilbertBasis i) = _
    rw [gaussianPCNHilbertBasis_apply, gaussianPCNOp_hermiteLpNorm, ← Complex.ofReal_pow]
  -- the operator is diagonal in the coordinates of the product basis
  have hdiag : ∀ (y : Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) (q : ℕ × ℕ),
      gaussianProdHermiteBasis.repr (gaussianProdPCNOp ρ s hρs hs y) q
        = ((ρ ^ q.1 * ρ ^ q.2 : ℝ) : ℂ) * gaussianProdHermiteBasis.repr y q := by
    intro y q
    rw [gaussianProdPCNOp, gaussianProdHermiteBasis]
    exact markovOpLp_prodBasis_repr_diagonal (gaussianPCNKernel_invariant ρ s hρs)
      (gaussianPCNKernel_absolutelyContinuous hs) (gaussianPCNKernel_invariant ρ s hρs)
      (gaussianPCNKernel_absolutelyContinuous hs) hπ hac gaussianPCNHilbertBasis
      gaussianPCNHilbertBasis (fun i => ρ ^ i) (fun j => ρ ^ j) hlam hlam y q
  -- the concrete complement is one coordinate, at the index `Fin 1 → ℕ`
  set e : (ℕ × (Fin 1 → ℕ)) ≃ (ℕ × ℕ) :=
    Equiv.prodCongr (Equiv.refl ℕ) (Equiv.funUnique (Fin 1) ℕ) with he
  set b : HilbertBasis (ℕ × (Fin 1 → ℕ)) ℂ
      (Lp ℂ 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
    reindexBasis gaussianProdHermiteBasis e with hb
  have hbound := productBasis_norm_le (b := b) (T := gaussianProdPCNOp ρ s hρs hs)
    (a := fun m : ℕ => ρ ^ m) (γ := 1 - ρ) hρs hs (by simp) ?_ (by linarith) ?_ (x := x) ?_
  · calc ‖gaussianProdPCNOp ρ s hρs hs x‖
        ≤ (1 - min (1 - ρ) (1 - |ρ|)) * ‖x‖ := hbound
      _ = ρ * ‖x‖ := by
          rw [abs_of_nonneg hρ0, min_self]
          ring
  · intro i hi
    have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    have h2 : ρ ^ i ≤ ρ := by simpa using pow_le_pow_of_le_one hρ0 hρ1 h1
    rw [abs_of_nonneg (pow_nonneg hρ0 i)]
    linarith
  · intro y p
    rw [hb, reindexBasis_repr, reindexBasis_repr, hdiag y (e p)]
    have hcoord : ((ρ ^ (e p).1 * ρ ^ (e p).2 : ℝ) : ℂ)
        = ((ρ ^ p.1 * ∏ j : Fin 1, |ρ| ^ (p.2 j) : ℝ) : ℂ) := by
      have h1 : (e p).1 = p.1 := by rw [he]; rfl
      have h2 : (e p).2 = p.2 0 := by rw [he]; rfl
      rw [Fin.prod_univ_one, abs_of_nonneg hρ0, h1, h2]
    rw [hcoord]
    rfl
  · rw [hb, reindexBasis_repr]
    simpa using hx

/-- **The `n`-coordinate product gap.**  For the pCN multiplier `ρ ∈ [0, 1]`, the `n`-coordinate
Gaussian pCN operator contracts every vector orthogonal to the constant Hermite mode by `ρ` —
with no dependence on the number `n` of coordinates.  This is `productBasis_norm_le` at the
`n`-coordinate Hermite basis, with the `z`-block trivial (its only mode is the constant one). -/
theorem gaussianPiPCNOp_norm_le (ρ s : ℝ) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hρ0 : 0 ≤ ρ)
    {n : ℕ} {x : Lp ℂ 2 (piPow (gaussianReal 0 1) n)}
    (hx : (gaussianPiHermiteBasis n).repr x (fun _ => 0) = 0) :
    ‖gaussianPiPCNOp ρ s hρs hs n x‖ ≤ ρ * ‖x‖ := by
  have hπ : ∀ n, (piKernel (gaussianPCNKernel ρ s) n).Invariant (piPow (gaussianReal 0 1) n) :=
    piKernel_invariant (gaussianPCNKernel ρ s) (gaussianPCNKernel_invariant ρ s hρs)
  have hac : ∀ n, ∀ x, piKernel (gaussianPCNKernel ρ s) n x ≪ piPow (gaussianReal 0 1) n :=
    piKernel_absolutelyContinuous (gaussianPCNKernel ρ s)
      (gaussianPCNKernel_absolutelyContinuous hs)
  -- the complement index gains a dummy trivial block
  set e : Fin 1 × (Fin n → ℕ) ≃ (Fin n → ℕ) := Equiv.uniqueProd (Fin n → ℕ) (Fin 1) with he
  set b : HilbertBasis (Fin 1 × (Fin n → ℕ)) ℂ (Lp ℂ 2 (piPow (gaussianReal 0 1) n)) :=
    reindexBasis (gaussianPiHermiteBasis n) e with hb
  have hdiag : ∀ (y : Lp ℂ 2 (piPow (gaussianReal 0 1) n)) (p : Fin 1 × (Fin n → ℕ)),
      b.repr (gaussianPiPCNOp ρ s hρs hs n y) p
        = ((1 * ∏ j, |ρ| ^ (p.2 j) : ℝ) : ℂ) * b.repr y p := by
    intro y p
    rw [hb, reindexBasis_repr, reindexBasis_repr]
    have h := repr_of_diagonal (gaussianPiHermiteBasis n) (gaussianPiPCNOp ρ s hρs hs n)
      (fun m : Fin n → ℕ => ((∏ j, ρ ^ (m j) : ℝ) : ℂ))
      (fun m => gaussianPiPCNOp_hermiteBasis ρ s hρs hs n m) y (e p)
    have hp : e p = p.2 := rfl
    rw [h, one_mul, hp]
    rw [show (∏ j : Fin n, ρ ^ (p.2 j)) = ∏ j : Fin n, |ρ| ^ (p.2 j) from
      Finset.prod_congr rfl fun j _ => by rw [abs_of_nonneg hρ0]]
  have hbound := productBasis_norm_le (b := b) (T := gaussianPiPCNOp ρ s hρs hs n)
    (a := fun _ : Fin 1 => 1) (γ := 1) (n := n) hρs hs rfl
    (by intro i hi; exact absurd (Subsingleton.elim i 0) hi) le_rfl hdiag (x := x) ?_
  · calc ‖gaussianPiPCNOp ρ s hρs hs n x‖
        ≤ (1 - min 1 (1 - |ρ|)) * ‖x‖ := hbound
      _ = ρ * ‖x‖ := by
          rw [min_eq_right (by linarith [abs_nonneg ρ]), abs_of_nonneg hρ0]
          ring
  · rw [hb, reindexBasis_repr]
    change (gaussianPiHermiteBasis n).repr x (e (0, 0)) = 0
    simpa using hx

/-! ### §1d. The full product target `π_r ⊗ μ_n`

`gaussianPiPCNOp_norm_le` bounds the complement alone.  The product target also has its tilted
`z`-block, whose operator is diagonal on a basis indexed by a mode set `ι` with eigenvalues `a`.
`prodPiPCNOp_norm_le` multiplies the two operators — the product kernel `prodKernel κz
(piKernel κ n)` on `ν × (Fin n → V)` — and reads `productBasis_norm_le` at the product basis
`prodBasis bz (piBasis μ bv n)`, whose index `ι × (Fin n → ℕ)` has the tilt mode set `ι` as its
first factor.  The contraction is `1 − min (γ, 1 − |ρ|)`: the `n` complement coordinates never
beat the two factors, and `ι` is not bounded at all. -/

/-- The Markov operator of the product kernel on the full product target, with the invariance and
absolute continuity supplied from the factor statements. -/
noncomputable def prodPiPCNOp {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    {κz : Kernel Z Z} [IsMarkovKernel κz] {ν : Measure Z} [IsProbabilityMeasure ν]
    {κ : Kernel V V} [IsMarkovKernel κ] {μ : Measure V} [IsProbabilityMeasure μ]
    (hκz : κz.Invariant ν) (hacz : ∀ z, κz z ≪ ν) (hκ : κ.Invariant μ)
    (hacκ : ∀ x, κ x ≪ μ) (n : ℕ) :
    Lp ℂ 2 (ν.prod (piPow μ n)) →L[ℂ] Lp ℂ 2 (ν.prod (piPow μ n)) :=
  markovOpLp (prodKernel κz (piKernel κ n)) (ν.prod (piPow μ n))
    (prodKernel_invariant hκz (piKernel_invariant κ hκ n))
    (prodKernel_absolutelyContinuous hacz (piKernel_absolutelyContinuous κ hacκ n))

theorem prodPiPCNOp_norm_le {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]
    {κz : Kernel Z Z} [IsMarkovKernel κz] {ν : Measure Z} [IsProbabilityMeasure ν]
    {κ : Kernel V V} [IsMarkovKernel κ] {μ : Measure V} [IsProbabilityMeasure μ]
    {ι : Type*} [Zero ι] (bz : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (bv : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (a : ι → ℝ) {ρ s γ : ℝ}
    (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hκz : κz.Invariant ν) (hacz : ∀ z, κz z ≪ ν)
    (haz : ∀ i, markovOpLp κz ν hκz hacz (bz i) = (a i : ℂ) • bz i)
    (hκ : κ.Invariant μ) (hacκ : ∀ x, κ x ≪ μ)
    (hav : ∀ i, markovOpLp κ μ hκ hacκ (bv i) = ((ρ ^ i : ℝ) : ℂ) • bv i)
    (ha0 : a 0 = 1) (ha : ∀ i, i ≠ 0 → |a i| ≤ 1 - γ) (hγ1 : γ ≤ 1) (hρ0 : 0 ≤ ρ)
    {n : ℕ} {x : Lp ℂ 2 (ν.prod (piPow μ n))}
    (hx : (prodBasis bz (piBasis μ bv n)).repr x (0, 0) = 0) :
    ‖prodPiPCNOp hκz hacz hκ hacκ n x‖ ≤ (1 - min γ (1 - |ρ|)) * ‖x‖ := by
  have hπ : (prodKernel κz (piKernel κ n)).Invariant (ν.prod (piPow μ n)) :=
    prodKernel_invariant hκz (piKernel_invariant κ hκ n)
  have hac : ∀ z, prodKernel κz (piKernel κ n) z ≪ ν.prod (piPow μ n) :=
    prodKernel_absolutelyContinuous hacz (piKernel_absolutelyContinuous κ hacκ n)
  change ‖markovOpLp (prodKernel κz (piKernel κ n)) (ν.prod (piPow μ n)) hπ hac x‖
    ≤ (1 - min γ (1 - |ρ|)) * ‖x‖
  refine productBasis_norm_le (b := prodBasis bz (piBasis μ bv n)) (T := markovOpLp _ _ hπ hac)
    (a := a) hρs hs ha0 ha hγ1 ?_ hx
  intro y p
  have hprod : (a p.1 * ∏ j : Fin n, ρ ^ (p.2 j) : ℝ)
      = (a p.1 * ∏ j : Fin n, |ρ| ^ (p.2 j) : ℝ) := by
    rw [show (∏ j : Fin n, ρ ^ (p.2 j)) = ∏ j : Fin n, |ρ| ^ (p.2 j) from
      Finset.prod_congr rfl fun j _ => by rw [abs_of_nonneg hρ0]]
  rw [← hprod]
  exact markovOpLp_prodBasis_repr_diagonal (η := piKernel κ n) (μ := piPow μ n)
    hκz hacz (piKernel_invariant κ hκ n) (piKernel_absolutelyContinuous κ hacκ n)
    hπ hac bz (piBasis μ bv n) a
    (fun m : Fin n → ℕ => ∏ j, ρ ^ (m j)) haz
    (markovOpLp_piKernel_piBasis_diagonal bv hκ hacκ hav
      (piKernel_invariant κ hκ) (piKernel_absolutelyContinuous κ hacκ) n) y p

/-- **The full product operator `π_r ⊗ μ_n` for Gaussian blocks.**  Coordinate `0` is the tilt
block with its own pCN rate `ρz`, the remaining `n` coordinates carry the rate `ρ`.  Its bound
below is `1 − min (1 − ρz) (1 − ρ) = max ρz ρ`, independent of `n`. -/
noncomputable def gaussianTiltPiPCNOp (ρz sz ρ s : ℝ) (hρzs : ρz ^ 2 + sz ^ 2 = 1)
    (hsz : sz ≠ 0) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) :
    Lp ℂ 2 ((gaussianReal 0 1).prod (piPow (gaussianReal 0 1) n)) →L[ℂ]
      Lp ℂ 2 ((gaussianReal 0 1).prod (piPow (gaussianReal 0 1) n)) :=
  prodPiPCNOp (gaussianPCNKernel_invariant ρz sz hρzs)
    (gaussianPCNKernel_absolutelyContinuous hsz) (gaussianPCNKernel_invariant ρ s hρs)
    (gaussianPCNKernel_absolutelyContinuous hs) n

/-- **The full product gap, uniformly in `n`.**  Every vector orthogonal to the constant product
mode contracts by `1 − min (1 − ρz) (1 − ρ) = max ρz ρ`. -/
theorem gaussianTiltPiPCNOp_norm_le (ρz sz ρ s : ℝ) (hρzs : ρz ^ 2 + sz ^ 2 = 1)
    (hsz : sz ≠ 0) (hρs : ρ ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hρz0 : 0 ≤ ρz) (hρz1 : ρz ≤ 1) (hρ0 : 0 ≤ ρ) {n : ℕ}
    {x : Lp ℂ 2 ((gaussianReal 0 1).prod (piPow (gaussianReal 0 1) n))}
    (hx : (prodBasis gaussianPCNHilbertBasis (piBasis (gaussianReal 0 1)
      gaussianPCNHilbertBasis n)).repr x (0, 0) = 0) :
    ‖gaussianTiltPiPCNOp ρz sz ρ s hρzs hsz hρs hs n x‖ ≤ max ρz ρ * ‖x‖ := by
  have hlamz : ∀ i, markovOpLp (gaussianPCNKernel ρz sz) (gaussianReal 0 1)
      (gaussianPCNKernel_invariant ρz sz hρzs)
      (gaussianPCNKernel_absolutelyContinuous hsz) (gaussianPCNHilbertBasis i)
        = ((ρz ^ i : ℝ) : ℂ) • gaussianPCNHilbertBasis i := by
    intro i
    change gaussianPCNOp ρz sz hρzs hsz (gaussianPCNHilbertBasis i) = _
    rw [gaussianPCNHilbertBasis_apply, gaussianPCNOp_hermiteLpNorm, ← Complex.ofReal_pow]
  have hlam : ∀ i, markovOpLp (gaussianPCNKernel ρ s) (gaussianReal 0 1)
      (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs)
        (gaussianPCNHilbertBasis i) = ((ρ ^ i : ℝ) : ℂ) • gaussianPCNHilbertBasis i := by
    intro i
    change gaussianPCNOp ρ s hρs hs (gaussianPCNHilbertBasis i) = _
    rw [gaussianPCNHilbertBasis_apply, gaussianPCNOp_hermiteLpNorm, ← Complex.ofReal_pow]
  have hbound := prodPiPCNOp_norm_le (κz := gaussianPCNKernel ρz sz) (ν := gaussianReal 0 1)
    (κ := gaussianPCNKernel ρ s) (μ := gaussianReal 0 1) (γ := 1 - ρz) gaussianPCNHilbertBasis
    gaussianPCNHilbertBasis (fun i : ℕ => ρz ^ i) hρs hs
    (gaussianPCNKernel_invariant ρz sz hρzs) (gaussianPCNKernel_absolutelyContinuous hsz)
    hlamz (gaussianPCNKernel_invariant ρ s hρs) (gaussianPCNKernel_absolutelyContinuous hs)
    hlam (by simp) ?_ ?_ hρ0 (x := x) hx
  · change ‖prodPiPCNOp (gaussianPCNKernel_invariant ρz sz hρzs)
      (gaussianPCNKernel_absolutelyContinuous hsz) (gaussianPCNKernel_invariant ρ s hρs)
      (gaussianPCNKernel_absolutelyContinuous hs) n x‖ ≤ max ρz ρ * ‖x‖
    have hgap : (1 : ℝ) - min (1 - ρz) (1 - |ρ|) = max ρz ρ := by
      rw [← product_gap_eq_one_sub_min, abs_of_nonneg hρ0,
        show (1 : ℝ) - (1 - ρz) = ρz by ring]
    calc _ ≤ (1 - min (1 - ρz) (1 - |ρ|)) * ‖x‖ := hbound
      _ = max ρz ρ * ‖x‖ := by rw [hgap]
  · intro i hi
    have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    have h2 : ρz ^ i ≤ ρz := by simpa using pow_le_pow_of_le_one hρz0 hρz1 h1
    rw [abs_of_nonneg (pow_nonneg hρz0 i)]
    linarith
  · linarith

end ConcreteProductGap

/-! ## §2. The bounded-oscillation comparison -/

/-- **The Gibbs density ratio.**  If the potential oscillation is at most `B`, the density
ratio of two points is at most `e^B`. -/
theorem gibbs_ratio_le_exp {Φ : Ω → ℝ} {B : ℝ} (hosc : ∀ x y, Φ x - Φ y ≤ B)
    (x y : Ω) :
    Real.exp (-Φ y) / Real.exp (-Φ x) ≤ Real.exp B := by
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have := hosc x y
  linarith

/-- **The gap transfer.**  A Dirichlet comparison `q₋ E₀ ≤ Eπ` and a variance comparison
`Vπ ≤ q₊ V₀` transfer a prior gap `g₀ V₀ ≤ E₀` to `(q₋/q₊) g₀ Vπ ≤ Eπ`.  This is T3's
Poincaré comparison chain, with the two analytic comparisons named as hypotheses. -/
theorem gap_comparison {E0 Epi V0 Vpi qminus qplus g0 : ℝ} (hqm : 0 < qminus) (hqp : 0 < qplus)
    (hg0 : 0 ≤ g0) (hE : qminus * E0 ≤ Epi) (hV : Vpi ≤ qplus * V0)
    (hG : g0 * V0 ≤ E0) :
    (qminus / qplus * g0) * Vpi ≤ Epi := by
  have h1 : Vpi * (qminus / qplus) ≤ V0 * qminus := by
    have hq : 0 ≤ qminus / qplus := le_of_lt (div_pos hqm hqp)
    calc Vpi * (qminus / qplus) ≤ (qplus * V0) * (qminus / qplus) := by
          exact mul_le_mul_of_nonneg_right hV hq
      _ = V0 * qminus := by field_simp
  have h2 : (qminus / qplus * g0) * Vpi ≤ qminus * E0 := by
    calc (qminus / qplus * g0) * Vpi = g0 * (Vpi * (qminus / qplus)) := by ring
      _ ≤ g0 * (V0 * qminus) := by
          exact mul_le_mul_of_nonneg_left h1 hg0
      _ = qminus * (g0 * V0) := by ring
      _ ≤ qminus * E0 := by
          exact mul_le_mul_of_nonneg_left hG hqm.le
  exact le_trans h2 hE

/-- **T3 with `e^{−B}`.**  If the density ratio is at most `e^B`, the transferred gap is at
least `e^{−B} g₀`: `e^{−B} g₀ Vπ ≤ Eπ`. -/
theorem gap_comparison_exp {E0 Epi V0 Vpi qminus qplus g0 B : ℝ} (hqm : 0 < qminus)
    (hqp : 0 < qplus) (hg0 : 0 ≤ g0) (hVpi : 0 ≤ Vpi) (hE : qminus * E0 ≤ Epi)
    (hV : Vpi ≤ qplus * V0) (hG : g0 * V0 ≤ E0)
    (hratio : qplus ≤ qminus * Real.exp B) :
    (Real.exp (-B) * g0) * Vpi ≤ Epi := by
  have htransfer := gap_comparison hqm hqp hg0 hE hV hG
  have hratio' : qplus / qminus ≤ Real.exp B := by
    rw [div_le_iff₀ hqm]
    linarith
  have hcoef : Real.exp (-B) * g0 ≤ qminus / qplus * g0 := by
    refine mul_le_mul_of_nonneg_right ?_ hg0
    have hpos : 0 < qplus / qminus := div_pos hqp hqm
    have hexpB : 0 < Real.exp B := Real.exp_pos B
    have hinv : (Real.exp B)⁻¹ ≤ (qplus / qminus)⁻¹ :=
      (inv_le_inv₀ hexpB hpos).mpr hratio'
    rw [Real.exp_neg, inv_div] at *
    exact hinv
  calc (Real.exp (-B) * g0) * Vpi ≤ (qminus / qplus * g0) * Vpi := by
        exact mul_le_mul_of_nonneg_right hcoef hVpi
    _ ≤ Epi := htransfer

/-- The lazy absolute-gap constant `½ e^{−B} g₀` is nonnegative. -/
theorem lazy_absolute_gap_nonneg {B g0 : ℝ} (hg0 : 0 ≤ g0) :
    0 ≤ (1 / 2) * Real.exp (-B) * g0 := by positivity

/-- At the pCN prior gap `g₀ = 1 − ρ` the lazy constant is at most `½`. -/
theorem lazy_absolute_gap_le_half {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 / 2) * Real.exp (-B) * (1 - ρ) ≤ 1 / 2 := by
  have hexp : Real.exp (-B) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hfac : 0 ≤ 1 - ρ := by linarith
  have hfirst : (1 / 2) * Real.exp (-B) ≤ 1 / 2 := by nlinarith
  calc (1 / 2) * Real.exp (-B) * (1 - ρ) ≤ (1 / 2) * (1 - ρ) := by
        exact mul_le_mul_of_nonneg_right hfirst hfac
    _ ≤ 1 / 2 := by nlinarith

/-- T3's stated constant: with `g₀ = 1 − ρ`, the lazy absolute gap is exactly
`½ e^{−B}(1 − ρ)`. -/
theorem lazy_absolute_gap_eq (B ρ : ℝ) :
    (1 / 2) * Real.exp (-B) * (1 - ρ) = Real.exp (-B) * ((1 - ρ) / 2) := by ring

end BookProof.MCMC.GaussianProductGap
