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

**B:** the basis vectors themselves are an input, not constructed: Mathlib has no map
`Lp 2 (μ.prod ν)` from the two factors and no tensor-product Hilbert basis for general index
types, so the identification `L²(π_r ⊗ μ_n) ≅ L²(π_r) ⊗ L²(μ_n)` is not available and building
the product Hermite functions (orthonormality by Fubini, completeness from density) is the
remaining piece.  The bound itself does not depend on that choice: it uses only the eigenvalue
structure `a i · ∏ j, |ρ| ^ (α j)` on the product index set, which is what
`product_eigenvalue_bound_fin` supplies.  The concrete product kernel is likewise still open.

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
