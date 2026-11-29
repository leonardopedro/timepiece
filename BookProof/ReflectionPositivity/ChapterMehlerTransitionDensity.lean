import Mathlib
import BookProof.MCMC.MehlerEigenfunction
import BookProof.ReflectionPositivity.FeynmanKac

/-!
# Chapter MehlerTransitionDensity — H1's closed-form kernel and Feynman–Kac bridge

`cftproof.md` H1 asks for the closed-form Mehler transition density `K_ε(x,y)` and a bridge
to `FeynmanKac.freeTransferKernel`.  The corpus has the *operator* form
`MehlerEigenfunction.mehlerOp` (`ρ x + √(1−ρ²) y` against a normalized Gaussian) and the
*lattice* kernel `freeTransferKernel lam` (`exp(−(lam/2)Σ(z'−z)²)`), but no density in closed
form.  This module supplies it:

* `mehlerKernel ρ x z = (√(π(1−ρ²)))⁻¹ exp(−(z−ρx)²/(1−ρ²))` for `ρ² < 1`;
* `mehlerKernel_pos` and `mehlerKernel_integral` — positivity and unit mass;
* `mehlerKernel_eq_freeTransferKernel` — on a one-site configuration space the exponent is
  exactly `freeTransferKernel (2/(1−ρ²))`, so the Mehler density is a normalized free
  transfer kernel with drift `ρx` and stiffness `2/(1−ρ²)`;
* `mehlerOp_eq_integral_mehlerKernel` — the density realizes the pCN operator as
  `∫ z, f z * K(x,z) dz`, by translation and scaling of the Lebesgue integral.

This is the analytic equivalence at the level of one Euclidean slice.  No `N → ∞` limit,
Markov path measure, reflection positivity of the interacting theory or cutoff removal is
proved here (H3/H7).  Axioms are `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace BookProof.MehlerTransitionDensity

open BookProof.MCMC
open BookProof.ReflectionPositivity

/-- The closed-form transition density of one Mehler/pCN step at parameter `ρ` with
    `ρ² < 1`: mean `ρx`, variance `(1−ρ²)/2` in the physicists' normalization. -/
def mehlerKernel (ρ x z : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
    Real.exp (-(z - ρ * x) ^ 2 / (1 - ρ ^ 2))

/-- The density is strictly positive everywhere. -/
theorem mehlerKernel_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x z : ℝ) : 0 < mehlerKernel ρ x z := by
  have hpi : 0 < Real.pi * (1 - ρ ^ 2) := mul_pos Real.pi_pos (by linarith)
  dsimp [mehlerKernel]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hpi)) (Real.exp_pos _)

/-- The Mehler density is a normalized `freeTransferKernel`: the square exponent of the
    latter at stiffness `2/(1−ρ²)` is exactly the Mehler exponent. -/
theorem mehlerKernel_eq_freeTransferKernel {ρ x z : ℝ} (hρ : ρ ^ 2 < 1) :
    mehlerKernel ρ x z =
      (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
        freeTransferKernel (2 / (1 - ρ ^ 2)) (fun _ : Fin 1 => ρ * x) (fun _ : Fin 1 => z) := by
  have hden : 1 - ρ ^ 2 ≠ 0 := by linarith
  dsimp [mehlerKernel, freeTransferKernel]
  congr 1
  rw [Fin.sum_univ_one]
  field_simp [hden]

/-- At the stationary parameter `ρ = 0` the kernel is the standard Gaussian density,
    independent of the starting configuration. -/
theorem mehlerKernel_zero (x z : ℝ) :
    mehlerKernel 0 x z = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(z ^ 2)) := by
  dsimp [mehlerKernel]
  norm_num

/-- The density integrates to one over the final configuration. -/
theorem mehlerKernel_integral {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x : ℝ) :
    (∫ z : ℝ, mehlerKernel ρ x z) = 1 := by
  have hdenpos : 0 < 1 - ρ ^ 2 := by linarith
  have ha : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 hdenpos
  have htrans : (∫ z : ℝ, Real.exp (-(z - ρ * x) ^ 2 / (1 - ρ ^ 2))) =
      ∫ u : ℝ, Real.exp (-(u ^ 2) / (1 - ρ ^ 2)) := by
    let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / (1 - ρ ^ 2))
    have h := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume) g (-(ρ * x))
    simpa [g, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hgauss : (∫ u : ℝ, Real.exp (-(u ^ 2) / (1 - ρ ^ 2))) =
      Real.sqrt (Real.pi * (1 - ρ ^ 2)) := by
    have hb : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr hdenpos
    have h := integral_gaussian ((1 - ρ ^ 2)⁻¹)
    have harg : (fun u : ℝ => Real.exp (-((1 - ρ ^ 2)⁻¹) * u ^ 2)) =
        fun u : ℝ => Real.exp (-(u ^ 2) / (1 - ρ ^ 2)) := by
      funext u
      congr 1
      field_simp [ne_of_gt hdenpos]
    rw [harg] at h
    rw [h]
    congr 1
    field_simp [ne_of_gt hdenpos]
  dsimp [mehlerKernel]
  rw [MeasureTheory.integral_const_mul]
  rw [htrans, hgauss]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (mul_pos Real.pi_pos hdenpos)))

/-- **The density realizes the pCN operator.**  The normalized Gaussian average
    `mehlerOp ρ f x` equals `∫ z, f z * mehlerKernel ρ x z dz`; the identity is translation
    and scaling of the Lebesgue integral, with the prefactors cancelling because
    `√(π(1−ρ²)) = √π · √(1−ρ²)`. -/
theorem mehlerOp_eq_integral_mehlerKernel {ρ : ℝ} (hρ : ρ ^ 2 < 1) (f : ℝ → ℝ) (x : ℝ) :
    mehlerOp ρ f x = ∫ z : ℝ, f z * mehlerKernel ρ x z := by
  have hdenpos : 0 < 1 - ρ ^ 2 := by linarith
  let a : ℝ := Real.sqrt (1 - ρ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 hdenpos
  have ha_sq : a ^ 2 = 1 - ρ ^ 2 := by
    dsimp [a]
    exact Real.sq_sqrt (le_of_lt hdenpos)
  have hsqrt_mul : Real.sqrt (Real.pi * (1 - ρ ^ 2)) = Real.sqrt Real.pi * a := by
    rw [Real.sqrt_mul (le_of_lt Real.pi_pos)]
  have htrans :
      (∫ z : ℝ, f z * Real.exp (-(z - ρ * x) ^ 2 / (1 - ρ ^ 2))) =
        ∫ u : ℝ, f (u + ρ * x) * Real.exp (-(u ^ 2) / (1 - ρ ^ 2)) := by
    let h : ℝ → ℝ := fun z => f z * Real.exp (-(z - ρ * x) ^ 2 / (1 - ρ ^ 2))
    have ht := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume) h (ρ * x)
    change (∫ u : ℝ, h (u + ρ * x)) = ∫ z : ℝ, h z at ht
    rw [← ht]
    congr 1
    funext u
    dsimp [h]
    congr 2
    ring
  have hsquare (u : ℝ) : (a * u) ^ 2 / (1 - ρ ^ 2) = u ^ 2 := by
    rw [← ha_sq]
    field_simp [ne_of_gt ha]
  have hscale :
      (∫ y : ℝ, f (a * y + ρ * x) * Real.exp (-(y ^ 2))) =
        a⁻¹ * ∫ u : ℝ, f (u + ρ * x) * Real.exp (-(u ^ 2) / (1 - ρ ^ 2)) := by
    let g : ℝ → ℝ := fun u => f (u + ρ * x) * Real.exp (-(u ^ 2) / (1 - ρ ^ 2))
    have hs := MeasureTheory.Measure.integral_comp_mul_left g a
    change (∫ u : ℝ, g (a * u)) = |a⁻¹| * ∫ z : ℝ, g z at hs
    calc
      (∫ y : ℝ, f (a * y + ρ * x) * Real.exp (-(y ^ 2))) = ∫ u : ℝ, g (a * u) := by
        congr 1
        funext u
        dsimp [g]
        rw [← hsquare u]
        ring_nf
      _ = |a⁻¹| * ∫ z : ℝ, g z := hs
      _ = a⁻¹ * ∫ u : ℝ, f (u + ρ * x) * Real.exp (-(u ^ 2) / (1 - ρ ^ 2)) := by
        rw [abs_of_pos (inv_pos.mpr ha)]
  have hpref : a * (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ = (Real.sqrt Real.pi)⁻¹ := by
    rw [hsqrt_mul]
    field_simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos), ne_of_gt ha]
  have hR :
      (∫ z : ℝ, f z * mehlerKernel ρ x z) =
        (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
          ∫ z : ℝ, f z * Real.exp (-(z - ρ * x) ^ 2 / (1 - ρ ^ 2)) := by
    dsimp [mehlerKernel]
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    ring
  have hscale' :
      (∫ y : ℝ, f (ρ * x + a * y) * Real.exp (-(y ^ 2))) =
        a⁻¹ * ∫ u : ℝ, f (u + ρ * x) * Real.exp (-(u ^ 2) / (1 - ρ ^ 2)) := by
    simpa [add_comm] using hscale
  dsimp [mehlerOp, mehlerArg]
  change (Real.sqrt Real.pi)⁻¹ *
      (∫ y : ℝ, f (ρ * x + a * y) * Real.exp (-(y ^ 2))) =
    ∫ z : ℝ, f z * mehlerKernel ρ x z
  rw [hR, hscale', htrans]
  rw [← hpref]
  field_simp [ne_of_gt ha]

/-- Detailed balance of the Mehler kernel in its stationary Gaussian convention: with
    `γ(dx) = exp(−x²) dx` (up to normalization), `γ(dx)·k(x,y) = γ(dy)·k(y,x)` pointwise.
    The prefactor of the kernel cancels and the exponent reduces to the symmetric form
    `−(x² + y² − 2ρxy)/(1 − ρ²)`.  This is the H1 input `cftproof.md` asks for — detailed balance
    in the stationary Gaussian `γ`-convention — before any finite-mode product or domain claim. -/
theorem mehlerKernel_detailedBalance (ρ x y : ℝ) (hρ : ρ ^ 2 < 1) :
    Real.exp (-(x ^ 2)) * mehlerKernel ρ x y =
      Real.exp (-(y ^ 2)) * mehlerKernel ρ y x := by
  have hden : 1 - ρ ^ 2 ≠ 0 := by linarith
  have hexp : Real.exp (-(x ^ 2)) * Real.exp (-((y - ρ * x) ^ 2) / (1 - ρ ^ 2)) =
      Real.exp (-(y ^ 2)) * Real.exp (-((x - ρ * y) ^ 2) / (1 - ρ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hden]
    ring
  dsimp [mehlerKernel]
  calc
    Real.exp (-(x ^ 2)) *
        ((Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
          Real.exp (-((y - ρ * x) ^ 2) / (1 - ρ ^ 2))) =
        (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
          (Real.exp (-(x ^ 2)) * Real.exp (-((y - ρ * x) ^ 2) / (1 - ρ ^ 2))) := by ring
    _ = (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
          (Real.exp (-(y ^ 2)) * Real.exp (-((x - ρ * y) ^ 2) / (1 - ρ ^ 2))) := by
            rw [hexp]
    _ = Real.exp (-(y ^ 2)) *
        ((Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
          Real.exp (-((x - ρ * y) ^ 2) / (1 - ρ ^ 2))) := by ring

/-- The Gaussian density is stationary for the Mehler kernel: integrating its product with
    `k(x,y)` over the *starting* point gives the density at `y`.  This follows from detailed
    balance and normalization of the kernel in its second argument, not from a separate
    Gaussian integral. -/
theorem mehlerKernel_stationary (ρ y : ℝ) (hρ : ρ ^ 2 < 1) :
    (∫ x : ℝ, Real.exp (-(x ^ 2)) * mehlerKernel ρ x y) = Real.exp (-(y ^ 2)) := by
  have hpoint : ∀ x : ℝ, Real.exp (-(x ^ 2)) * mehlerKernel ρ x y =
      Real.exp (-(y ^ 2)) * mehlerKernel ρ y x := fun x => mehlerKernel_detailedBalance ρ x y hρ
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  rw [mehlerKernel_integral hρ y]
  ring

/-- The product Mehler kernel on `d` independent coordinates, the finite-mode density of the
    H1 product transition.  No product Gaussian measure on `Fin d → ℝ` is assumed — this is just
    the pointwise density obtained by multiplying the one-coordinate kernels. -/
def mehlerProductKernel {d : ℕ} (ρ : Fin d → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, mehlerKernel (ρ i) (x i) (y i)

/-- Detailed balance of the product kernel follows coordinatewise from the one-dimensional
    identity: the product of the stationary Gaussian densities times the product kernel is
    invariant under swapping `x` and `y`. -/
theorem mehlerProductKernel_detailedBalance {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x y : Fin d → ℝ) :
    (∏ i : Fin d, Real.exp (-(x i ^ 2))) * mehlerProductKernel ρ x y =
      (∏ i : Fin d, Real.exp (-(y i ^ 2))) * mehlerProductKernel ρ y x := by
  dsimp [mehlerProductKernel]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact mehlerKernel_detailedBalance (ρ i) (x i) (y i) (hρ i)

/-- The product stationary density is a single Gaussian of the summed coordinates:
    `∏ exp(−x_i²) = exp(−Σ x_i²)`.  This is the exponent form used when comparing the
    finite-mode product kernel with the `L²(γ)` operator. -/
theorem prod_gaussWeight_eq_exp_sum {d : ℕ} (x : Fin d → ℝ) :
    (∏ i : Fin d, Real.exp (-(x i ^ 2))) = Real.exp (-(∑ i : Fin d, x i ^ 2)) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib]

/-- The finite-mode product kernel is Markov: it integrates to one over all final coordinates.
    This is Fubini over `Fin d` (`integral_fintype_prod_volume_eq_prod`) plus the one-coordinate
    normalization, with no integrability hypothesis left to discharge. -/
theorem mehlerProductKernel_integral {d : ℕ} (ρ : Fin d → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (x : Fin d → ℝ) :
    (∫ y : Fin d → ℝ, mehlerProductKernel ρ x y) = 1 := by
  dsimp [mehlerProductKernel]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hpoint : ∀ i : Fin d, (∫ y : ℝ, mehlerKernel (ρ i) (x i) y) = 1 :=
    fun i => mehlerKernel_integral (hρ i) (x i)
  simp_rw [hpoint]
  simp

/-- Stationarity of the finite-mode product kernel: integrating the product stationary density
    times the kernel over the starting configuration gives the density at `y`.  This is the
    product-level analogue of `mehlerKernel_stationary`, from detailed balance plus the product
    Markov normalization. -/
theorem mehlerProductKernel_stationary {d : ℕ} (ρ : Fin d → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (y : Fin d → ℝ) :
    (∫ x : Fin d → ℝ, (∏ i : Fin d, Real.exp (-(x i ^ 2))) * mehlerProductKernel ρ x y) =
      (∏ i : Fin d, Real.exp (-(y i ^ 2))) := by
  have hpoint : ∀ x : Fin d → ℝ,
      (∏ i : Fin d, Real.exp (-(x i ^ 2))) * mehlerProductKernel ρ x y =
        (∏ i : Fin d, Real.exp (-(y i ^ 2))) * mehlerProductKernel ρ y x :=
    fun x => mehlerProductKernel_detailedBalance ρ hρ x y
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  rw [mehlerProductKernel_integral ρ hρ y]
  ring

/-- Symmetry of the Mehler operator on `L²(γ)`, in the weighted pairing with density
    `exp(−x²)`.  Under the explicit Fubini integrability hypothesis on the joint integrand,
    `∫ γ(dx) (Tf)(x) g(x) = ∫ γ(dx) f(x) (Tg)(x)`.  The proof is Fubini plus the pointwise
    detailed balance `mehlerKernel_detailedBalance`; no spectral assumption is used.  This is the
    operator-symmetry half of H1's `L²(γ)` convention, stated conditionally because Bochner
    Fubini needs integrability of the joint product. -/
theorem mehlerOp_inner_symm (ρ : ℝ) (hρ : ρ ^ 2 < 1) (f g : ℝ → ℝ)
    (hint : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2)) * mehlerKernel ρ p.1 p.2 * f p.2 * g p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume)) :
    (∫ x : ℝ, Real.exp (-(x ^ 2)) * (∫ y : ℝ, mehlerKernel ρ x y * f y) * g x) =
      ∫ x : ℝ, Real.exp (-(x ^ 2)) * f x * (∫ y : ℝ, mehlerKernel ρ x y * g y) := by
  have hswap := MeasureTheory.integral_integral_swap (μ := MeasureTheory.volume)
    (ν := MeasureTheory.volume)
    (f := fun x y : ℝ => Real.exp (-(x ^ 2)) * mehlerKernel ρ x y * f y * g x) hint
  calc
    (∫ x : ℝ, Real.exp (-(x ^ 2)) * (∫ y : ℝ, mehlerKernel ρ x y * f y) * g x) =
        ∫ x : ℝ, ∫ y : ℝ, Real.exp (-(x ^ 2)) * mehlerKernel ρ x y * f y * g x := by
          congr 1
          funext x
          have h1 : (Real.exp (-(x ^ 2)) * (∫ y : ℝ, mehlerKernel ρ x y * f y)) * g x =
              Real.exp (-(x ^ 2)) * ((∫ y : ℝ, mehlerKernel ρ x y * f y) * g x) := by ring
          rw [h1]
          rw [← MeasureTheory.integral_mul_const]
          rw [← MeasureTheory.integral_const_mul]
          congr 1
          funext y
          ring
    _ = ∫ y : ℝ, ∫ x : ℝ, Real.exp (-(x ^ 2)) * mehlerKernel ρ x y * f y * g x := hswap
    _ = ∫ y : ℝ, ∫ x : ℝ, Real.exp (-(y ^ 2)) * mehlerKernel ρ y x * f y * g x := by
          congr 1
          funext y
          congr 1
          funext x
          calc
            Real.exp (-(x ^ 2)) * mehlerKernel ρ x y * f y * g x =
                (Real.exp (-(x ^ 2)) * mehlerKernel ρ x y) * f y * g x := by ring
            _ = (Real.exp (-(y ^ 2)) * mehlerKernel ρ y x) * f y * g x := by
                rw [mehlerKernel_detailedBalance ρ x y hρ]
            _ = Real.exp (-(y ^ 2)) * mehlerKernel ρ y x * f y * g x := by ring
    _ = ∫ y : ℝ, Real.exp (-(y ^ 2)) * f y * (∫ x : ℝ, mehlerKernel ρ y x * g x) := by
          congr 1
          funext y
          have h1 : Real.exp (-(y ^ 2)) * f y * (∫ x : ℝ, mehlerKernel ρ y x * g x) =
              (Real.exp (-(y ^ 2)) * f y) * (∫ x : ℝ, mehlerKernel ρ y x * g x) := by ring
          rw [h1, ← MeasureTheory.integral_const_mul]
          congr 1
          funext x
          ring

/-- Markov positivity: the Mehler operator sends a pointwise nonnegative observable to a
    pointwise nonnegative function.  This is the order-theoretic half of the `L²(γ)` convention,
    complementary to `mehlerOp_inner_symm`. -/
theorem mehlerOp_nonneg_of_nonneg (ρ : ℝ) (hρ : ρ ^ 2 < 1) (f : ℝ → ℝ)
    (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ ∫ y : ℝ, mehlerKernel ρ x y * f y := by
  exact MeasureTheory.integral_nonneg (fun y =>
    mul_nonneg (le_of_lt (mehlerKernel_pos hρ x y)) (hf y))

/-- The weighted pairing of two nonnegative observables through the Mehler operator is
    nonnegative, with no integrability hypothesis (the Bochner integral of a nonnegative
    function is nonnegative by convention). -/
theorem mehlerOp_weighted_inner_nonneg (ρ : ℝ) (hρ : ρ ^ 2 < 1) (f g : ℝ → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ x : ℝ, Real.exp (-(x ^ 2)) * (∫ y : ℝ, mehlerKernel ρ x y * f y) * g x := by
  exact MeasureTheory.integral_nonneg (fun x =>
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mehlerOp_nonneg_of_nonneg ρ hρ f hf x)) (hg x))

/-- The finite-mode product kernel is strictly positive at every pair of configurations. -/
theorem mehlerProductKernel_pos {d : ℕ} (ρ : Fin d → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (x y : Fin d → ℝ) : 0 < mehlerProductKernel ρ x y := by
  dsimp [mehlerProductKernel]
  exact Finset.prod_pos (fun i hi => mehlerKernel_pos (hρ i) (x i) (y i))

/-- At the stationary parameter `ρ = 0` the product kernel does not depend on the starting
    configuration. -/
theorem mehlerProductKernel_zero_indep_start {d : ℕ} (x x' y : Fin d → ℝ) :
    mehlerProductKernel (fun _ : Fin d => 0) x y =
      mehlerProductKernel (fun _ : Fin d => 0) x' y := by
  simp [mehlerProductKernel, mehlerKernel_zero]

/-- The stationary product kernel is the product Gaussian density in the final configuration,
    with no dependence on the start. -/
theorem mehlerProductKernel_zero_eq {d : ℕ} (x y : Fin d → ℝ) :
    mehlerProductKernel (fun _ : Fin d => 0) x y =
      (Real.sqrt Real.pi) ^ (-d : ℤ) * Real.exp (-(∑ i : Fin d, y i ^ 2)) := by
  simp [mehlerProductKernel, mehlerKernel_zero, Finset.prod_mul_distrib, Finset.prod_const,
    ← Real.exp_sum, ← Finset.sum_neg_distrib]

/-- Symmetry of the finite-mode product Mehler operator in the product-Gaussian pairing,
    conditional on the same Fubini integrability hypothesis as `mehlerOp_inner_symm`.  The
    weighted density is `exp(−Σ x_i²)`, the product kernel is `mehlerProductKernel`, and the
    proof is Fubini plus `mehlerProductKernel_detailedBalance`. -/
theorem mehlerProductOp_inner_symm {d : ℕ} (ρ : Fin d → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (f g : (Fin d → ℝ) → ℝ)
    (hint : MeasureTheory.Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.exp (-(∑ i : Fin d, p.1 i ^ 2)) * mehlerProductKernel ρ p.1 p.2 * f p.2 * g p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume)) :
    (∫ x : Fin d → ℝ, Real.exp (-(∑ i : Fin d, x i ^ 2)) *
        (∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * f y) * g x) =
      ∫ x : Fin d → ℝ, Real.exp (-(∑ i : Fin d, x i ^ 2)) * f x *
        (∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * g y) := by
  have hswap := MeasureTheory.integral_integral_swap (μ := MeasureTheory.volume)
    (ν := MeasureTheory.volume)
    (f := fun x y : Fin d → ℝ =>
      Real.exp (-(∑ i : Fin d, x i ^ 2)) * mehlerProductKernel ρ x y * f y * g x) hint
  calc
    (∫ x : Fin d → ℝ, Real.exp (-(∑ i : Fin d, x i ^ 2)) *
        (∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * f y) * g x) =
        ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
          Real.exp (-(∑ i : Fin d, x i ^ 2)) * mehlerProductKernel ρ x y * f y * g x := by
          congr 1
          funext x
          have h1 : (Real.exp (-(∑ i : Fin d, x i ^ 2)) *
              (∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * f y)) * g x =
              Real.exp (-(∑ i : Fin d, x i ^ 2)) *
                ((∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * f y) * g x) := by ring
          rw [h1]
          rw [← MeasureTheory.integral_mul_const]
          rw [← MeasureTheory.integral_const_mul]
          congr 1
          funext y
          ring
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ,
          Real.exp (-(∑ i : Fin d, x i ^ 2)) * mehlerProductKernel ρ x y * f y * g x := hswap
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ,
          (∏ i : Fin d, Real.exp (-(x i ^ 2))) * mehlerProductKernel ρ x y * f y * g x := by
          congr 1
          funext y
          congr 1
          funext x
          rw [prod_gaussWeight_eq_exp_sum]
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ,
          (∏ i : Fin d, Real.exp (-(y i ^ 2))) * mehlerProductKernel ρ y x * f y * g x := by
          congr 1
          funext y
          congr 1
          funext x
          calc
            (∏ i : Fin d, Real.exp (-(x i ^ 2))) * mehlerProductKernel ρ x y * f y * g x =
                ((∏ i : Fin d, Real.exp (-(x i ^ 2))) * mehlerProductKernel ρ x y) *
                  f y * g x := by ring
            _ = ((∏ i : Fin d, Real.exp (-(y i ^ 2))) * mehlerProductKernel ρ y x) *
                  f y * g x := by rw [mehlerProductKernel_detailedBalance ρ hρ x y]
            _ = (∏ i : Fin d, Real.exp (-(y i ^ 2))) * mehlerProductKernel ρ y x * f y * g x := by
                ring
    _ = ∫ y : Fin d → ℝ, Real.exp (-(∑ i : Fin d, y i ^ 2)) * f y *
          (∫ x : Fin d → ℝ, mehlerProductKernel ρ y x * g x) := by
          congr 1
          funext y
          have hy : (∏ i : Fin d, Real.exp (-(y i ^ 2))) =
              Real.exp (-(∑ i : Fin d, y i ^ 2)) := by
            rw [prod_gaussWeight_eq_exp_sum]
          rw [hy]
          have h1 : Real.exp (-(∑ i : Fin d, y i ^ 2)) * f y *
              (∫ x : Fin d → ℝ, mehlerProductKernel ρ y x * g x) =
              (Real.exp (-(∑ i : Fin d, y i ^ 2)) * f y) *
                (∫ x : Fin d → ℝ, mehlerProductKernel ρ y x * g x) := by ring
          rw [h1, ← MeasureTheory.integral_const_mul]
          congr 1
          funext x
          ring

/-- Markov positivity at finite mode dimension: the product Mehler operator preserves pointwise
    nonnegative observables, from the strict positivity of `mehlerProductKernel`. -/
theorem mehlerProductOp_nonneg_of_nonneg {d : ℕ} (ρ : Fin d → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (f : (Fin d → ℝ) → ℝ) (hf : ∀ y, 0 ≤ f y) (x : Fin d → ℝ) :
    0 ≤ ∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * f y := by
  exact MeasureTheory.integral_nonneg (fun y =>
    mul_nonneg (le_of_lt (mehlerProductKernel_pos ρ hρ x y)) (hf y))

/-- The finite-mode weighted pairing of two nonnegative observables through the product kernel
    is nonnegative, with no integrability hypothesis. -/
theorem mehlerProductOp_weighted_inner_nonneg {d : ℕ} (ρ : Fin d → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (f g : (Fin d → ℝ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ x : Fin d → ℝ, Real.exp (-(∑ i : Fin d, x i ^ 2)) *
      (∫ y : Fin d → ℝ, mehlerProductKernel ρ x y * f y) * g x := by
  exact MeasureTheory.integral_nonneg (fun x =>
    mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mehlerProductOp_nonneg_of_nonneg ρ hρ f hf x)) (hg x))

end BookProof.MehlerTransitionDensity
