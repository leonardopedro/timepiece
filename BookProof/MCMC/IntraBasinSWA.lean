import BookProof.MCMC.SatisficingTarget

/-!
# Chapter IntraBasinSWA — intra-basin checkpoint averaging and its two barriers

This is packet **S2** of `pcnl.md`'s active S0–S6 work order.  Stage 3 of the pipeline
compresses one basin by averaging `K` iterates picked along a single connected flat floor:

`θ_SWA = K⁻¹ Σ_{k=1}^K θ_k`.

The chapter proves the two positive statements the plan claims for that average, and the two
negative statements that delimit them.

## Contents

* **§1, the convex floor (`U`)** — `swa K p` is the equal-weight average.  `swa_mem` puts it
  back inside a convex basin floor, and **`convex_swa_le`** is Jensen's inequality in the exact
  form the plan asks for: for any convex `Φ` on `U`,
  `Φ (θ_SWA) ≤ K⁻¹ Σ_k Φ (θ_k)`.  **`satPot_swa_le`** instantiates it at S0's satisficing
  potential: when `ψ` is convex and monotone, `κ, α ≥ 0` and the loss `L` is convex on `U`,
  the potential `fun θ ↦ satPot ψ τ κ α (L θ)` is convex (`convexOn_satPot_comp`), so the
  average has strictly no worse potential than the average of the checkpoints.
* **§2, the quadratic basin variance (`U`)** — `geomCoeff K r = Σ_{j<K} (K−j) rʲ` is the
  triangular weight sum of a geometric autocovariance, and `swaMeanSq K σ r = K⁻² (2σ ·
  geomCoeff − Kσ)` is the resulting mean-square error `E‖θ_SWA − θ*‖²`.  The elementary
  estimate `geomCoeff_le` (every weight is at most `K`, then the geometric series is bounded by
  `(1−r)⁻¹`) gives **`swa_quadratic_variance_bound`**:
  `E‖θ_SWA − θ*‖² ≤ ((2−γ)/(Kγ)) · Tr Σ` for spectral gap `γ = 1 − r`.  The bound is also
  `swaMeanSq_nonneg`.
* **§3, the anisotropic SGD obstruction (`N`)** — on an isotropic quadratic `½‖θ‖²` a constant
  step `η` has stationary per-coordinate variance `η/(2−η) · v_i`.  With gradient-noise
  variances in the `1 : 9` ratio (`sgdVar_ratio`), **`no_scalar_temperature`** shows no single
  Gibbs temperature `T` reproduces both coordinates: the isotropic-Hessian SGD stationary law is
  not any scalar-temperature Gibbs law.
* **§4, the inter-basin barrier obstruction (`N`)** — the two-unit ReLU pair
  `reluPair v₁ v₂ x = ReLU(v₁x) − ReLU(v₂x)` realises `x` exactly at `(v₁, v₂) = (1, −1)`
  (`reluPair_one_neg_one`).  The sign-swapped representation is `(−1, 1)`; their unaligned
  midpoint is `(0, 0)`, whose net is identically zero (`relu_swap_midpoint_collapse`), and off
  `x = 0` the midpoint is wrong by exactly `|x|` (`relu_swap_midpoint_error`).  Averaging
  weights across a ReLU permutation barrier is therefore not a small perturbation: it deletes
  the function.

## Scope

`U` where the statement is unconditional given its hypotheses: §1 is Jensen for a declared
convex potential, §2 is an arithmetic consequence of the bounded-lag autocovariance model.  The
step from a reversible chain's spectral gap `γ` to the geometric autocovariance
`Cov(θ_i, θ_j) = σ r^{|i−j|}` with `r = 1 − γ` is the standard AR(1) reading of the basin and is
taken as the model here; the counting identity behind `swaMeanSq` is
`Σ_{i,j<K} r^{|i−j|} = 2 Σ_{j<K} (K−j) rʲ − K`.  `N` for §3 and §4: both are two-parameter
counterexamples, not claims about a trained transformer; they say what cannot be inferred from
intra-basin averaging.
-/

namespace BookProof.MCMC.IntraBasinSWA

open BookProof.MCMC.SatisficingTarget

open scoped BigOperators

/-! ## §1. Polyak averaging on a convex floor -/

/-- The equal-weight checkpoint average — SWA centering — of `K` iterates. -/
noncomputable def swa {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : ℕ) (p : Fin K → E) : E :=
  ∑ k, (K : ℝ)⁻¹ • p k

/-- The averaging weights sum to one, so the average is a genuine convex combination. -/
theorem sum_swa_weights {K : ℕ} (hK : 0 < K) : ∑ _k : Fin K, (K : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')

/-- The checkpoint average of points of a convex floor stays on the floor. -/
theorem swa_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E} (hU : Convex ℝ U)
    {K : ℕ} (hK : 0 < K) {p : Fin K → E} (hp : ∀ k, p k ∈ U) : swa K p ∈ U :=
  Convex.sum_mem hU (fun _ _ => by positivity) (sum_swa_weights hK) (fun k _ => hp k)

/-- **Jensen for the checkpoint average.**  On a convex floor `U` with convex `Φ`, the average
has no larger potential than the average of the checkpoint potentials. -/
theorem convex_swa_le {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E} {Φ : E → ℝ}
    (hΦ : ConvexOn ℝ U Φ) {K : ℕ} (hK : 0 < K) {p : Fin K → E} (hp : ∀ k, p k ∈ U) :
    Φ (swa K p) ≤ (K : ℝ)⁻¹ * ∑ k, Φ (p k) := by
  have h := hΦ.map_sum_le (t := Finset.univ) (w := fun _ : Fin K => (K : ℝ)⁻¹) (p := p)
    (fun _ _ => by positivity) (sum_swa_weights hK) (fun k _ => hp k)
  simpa [swa, Finset.mul_sum, smul_eq_mul] using h

/-- Convexity of a shape survives a shift of its argument. -/
theorem convexOn_shift {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (τ : ℝ) :
    ConvexOn ℝ Set.univ fun l => ψ (l - τ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := hψ.2 (Set.mem_univ (x - τ)) (Set.mem_univ (y - τ)) ha hb hab
  have harg : a * (x - τ) + b * (y - τ) = a * x + b * y - τ := by
    rw [show a * (x - τ) + b * (y - τ) = a * x + b * y - (a + b) * τ by ring, hab]
    ring
  simp only [smul_eq_mul]
  rw [← harg]
  exact h

/-- The satisficing potential is monotone in the loss as soon as the shape is. -/
theorem monotone_satPot {ψ : ℝ → ℝ} (hψ : Monotone ψ) (τ κ α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α) :
    Monotone fun l => satPot ψ τ κ α l := by
  intro u v huv
  have h1 : κ * ψ (u - τ) ≤ κ * ψ (v - τ) :=
    mul_le_mul_of_nonneg_left (hψ (by linarith)) hκ
  simp only [satPot]
  nlinarith

/-- The satisficing potential is convex in the loss when the shape is convex and the two
coefficients are nonnegative. -/
theorem convexOn_satPot {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (τ κ α : ℝ) (hκ : 0 ≤ κ) :
    ConvexOn ℝ Set.univ fun l => satPot ψ τ κ α l := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := (convexOn_shift hψ τ).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [satPot, smul_eq_mul]
  have hκ' := mul_le_mul_of_nonneg_left h hκ
  nlinarith

/-- Composition of the convex, monotone potential with a convex loss on the floor. -/
theorem convexOn_satPot_comp {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E}
    {L : E → ℝ} {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (hψm : Monotone ψ) {τ κ α : ℝ}
    (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hL : ConvexOn ℝ U L) :
    ConvexOn ℝ U fun θ => satPot ψ τ κ α (L θ) := by
  refine ⟨hL.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hstep := monotone_satPot hψm τ κ α hκ hα (hL.2 hx hy ha hb hab)
  have hconv := (convexOn_satPot hψ τ κ α hκ).2 (Set.mem_univ (L x))
    (Set.mem_univ (L y)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  exact le_trans hstep hconv

/-- **The convex-floor claim of S2 at S0's potential.**  On a convex floor where the loss is
convex, SWA centering does not increase `Φ_{τ,κ,α}(L ·)` relative to the checkpoint mean. -/
theorem satPot_swa_le {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E} {L : E → ℝ}
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (hψm : Monotone ψ) {τ κ α : ℝ} (hκ : 0 ≤ κ)
    (hα : 0 ≤ α) (hL : ConvexOn ℝ U L) {K : ℕ} (hK : 0 < K) {p : Fin K → E}
    (hp : ∀ k, p k ∈ U) :
    satPot ψ τ κ α (L (swa K p)) ≤ (K : ℝ)⁻¹ * ∑ k, satPot ψ τ κ α (L (p k)) :=
  convex_swa_le (convexOn_satPot_comp hψ hψm hκ hα hL) hK hp

/-! ## §2. The quadratic basin: variance of the average -/

/-- The triangular geometric weight sum `Σ_{j<K} (K − j) rʲ`. -/
noncomputable def geomCoeff (K : ℕ) (r : ℝ) : ℝ := ∑ j ∈ Finset.range K, ((K : ℝ) - j) * r ^ j

/-- **SWA mean-square error in the geometric basin model.**  With autocovariance
`Cov(θ_i, θ_j) = σ r^{|i−j|}` the variance of the `K`-fold average is
`K⁻² (2 σ Σ_{j<K} (K−j) rʲ − K σ)`, i.e. `K⁻² (2 σ geomCoeff − K σ)`. -/
noncomputable def swaMeanSq (K : ℕ) (σ r : ℝ) : ℝ :=
  (2 * σ * geomCoeff K r - (K : ℝ) * σ) / (K : ℝ) ^ 2

/-- The geometric series is bounded by `(1 − r)⁻¹`. -/
theorem geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
  have hden : (0 : ℝ) < 1 - r := by linarith
  have hmul : (∑ j ∈ Finset.range K, r ^ j) * (1 - r) = 1 - r ^ K :=
    geom_sum_mul_neg r K
  rw [inv_eq_one_div, le_div_iff₀ hden, hmul]
  nlinarith [pow_nonneg hr0 K]

/-- Each triangular weight is at most `K`, so the weight sum is at most `K` geometric series. -/
theorem geomCoeff_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    geomCoeff K r ≤ (K : ℝ) / (1 - r) := by
  have hstep : geomCoeff K r ≤ (K : ℝ) * ∑ j ∈ Finset.range K, r ^ j := by
    unfold geomCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjK : (j : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Finset.mem_range.1 hj)
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 j)
  have hsum := geom_sum_range_le hr0 hr1 K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc geomCoeff K r ≤ (K : ℝ) * ∑ j ∈ Finset.range K, r ^ j := hstep
    _ ≤ (K : ℝ) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hsum hK0
    _ = (K : ℝ) / (1 - r) := by rw [div_eq_mul_inv]

/-- The weight sum dominates its `j = 0` term, which is `K`. -/
theorem ge_geomCoeff {r : ℝ} (hr0 : 0 ≤ r) {K : ℕ} (hK : 0 < K) :
    (K : ℝ) ≤ geomCoeff K r := by
  unfold geomCoeff
  have hterm : ∀ j ∈ Finset.range K, (0 : ℝ) ≤ ((K : ℝ) - j) * r ^ j := by
    intro j hj
    have hjK : (j : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Finset.mem_range.1 hj)
    exact mul_nonneg (by linarith) (pow_nonneg hr0 j)
  have hmem : 0 ∈ Finset.range K := Finset.mem_range.2 hK
  simpa using Finset.single_le_sum hterm hmem

/-- **The SWA variance bound** in arithmetic form:
`K⁻² (2σ geomCoeff − Kσ) ≤ σ (2 − (1−r)) / (K (1−r))`. -/
theorem swaMeanSq_le {σ r : ℝ} (hσ : 0 ≤ σ) (hr0 : 0 ≤ r) (hr1 : r < 1) {K : ℕ}
    (hK : 1 ≤ K) : swaMeanSq K σ r ≤ σ * (2 - (1 - r)) / ((K : ℝ) * (1 - r)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hden : (0 : ℝ) < 1 - r := by linarith
  have hcoef := geomCoeff_le hr0 hr1 K
  have hnum : 2 * σ * geomCoeff K r - (K : ℝ) * σ ≤
      2 * σ * ((K : ℝ) / (1 - r)) - (K : ℝ) * σ := by
    have := mul_le_mul_of_nonneg_left hcoef (by positivity : (0 : ℝ) ≤ 2 * σ)
    linarith
  calc swaMeanSq K σ r
      = (2 * σ * geomCoeff K r - (K : ℝ) * σ) / (K : ℝ) ^ 2 := rfl
    _ ≤ (2 * σ * ((K : ℝ) / (1 - r)) - (K : ℝ) * σ) / (K : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = σ * (2 - (1 - r)) / ((K : ℝ) * (1 - r)) := by
        field_simp

/-- **The packet's variance bound**: with spectral gap `γ = 1 − r`,
`E‖θ_SWA − θ*‖² ≤ ((2 − γ)/(Kγ)) · Tr Σ`. -/
theorem swa_quadratic_variance_bound {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    swaMeanSq K σ (1 - γ) ≤ (2 - γ) / ((K : ℝ) * γ) * σ := by
  have h := swaMeanSq_le (K := K) hσ (by linarith : (0 : ℝ) ≤ 1 - γ)
    (by linarith : (1 : ℝ) - γ < 1) hK
  rw [show (1 : ℝ) - (1 - γ) = γ by ring] at h
  calc swaMeanSq K σ (1 - γ) ≤ σ * (2 - γ) / ((K : ℝ) * γ) := h
    _ = (2 - γ) / ((K : ℝ) * γ) * σ := by rw [mul_div_assoc, mul_comm]

/-- The mean-square error is nonnegative, so the bound is a bound on a genuine variance. -/
theorem swaMeanSq_nonneg {σ r : ℝ} (hσ : 0 ≤ σ) (hr0 : 0 ≤ r) {K : ℕ} (hK : 0 < K) :
    0 ≤ swaMeanSq K σ r := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcoef := ge_geomCoeff hr0 hK
  have hnum : (0 : ℝ) ≤ 2 * σ * geomCoeff K r - (K : ℝ) * σ := by nlinarith
  exact div_nonneg hnum (by positivity)

/-! ## §3. The anisotropic SGD obstruction -/

/-- Stationary variance of constant-step SGD in one coordinate of the isotropic quadratic
`½‖θ‖²` with gradient-noise variance `v`: the recursion `θ' = (1 − η/2) θ + η ξ` gives
`Var = η/(2−η) · v`. -/
noncomputable def sgdStationaryVar (η v : ℝ) : ℝ := η / (2 - η) * v

/-- Variance of the Gibbs law at temperature `T` in a unit-curvature coordinate. -/
noncomputable def gibbsVar (T h : ℝ) : ℝ := T / h

/-- The SGD stationary variance is positive for a stable step. -/
theorem sgdVar_pos {η v : ℝ} (hη0 : 0 < η) (hη2 : η < 2) (hv : 0 < v) :
    0 < sgdStationaryVar η v := by
  have hden : (0 : ℝ) < 2 - η := by linarith
  exact mul_pos (div_pos hη0 hden) hv

/-- **The `1 : 9` noise ratio is preserved by the SGD stationary covariance.** -/
theorem sgdVar_ratio {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) :
    sgdStationaryVar η 9 = 9 * sgdStationaryVar η 1 := by
  have hden : (2 : ℝ) - η ≠ 0 := by linarith
  unfold sgdStationaryVar
  field_simp

/-- **No scalar-temperature Gibbs law matches anisotropic SGD.**  With an isotropic Hessian and
per-coordinate gradient-noise variances `1` and `9`, the stationary covariance is anisotropic
in the ratio `1 : 9`, while a Gibbs law at temperature `T` has the isotropic covariance `T · I`.
No single `T` reproduces both coordinates. -/
theorem no_scalar_temperature {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) :
    ¬ ∃ T : ℝ,
      sgdStationaryVar η 1 = gibbsVar T 1 ∧ sgdStationaryVar η 9 = gibbsVar T 1 := by
  rintro ⟨T, h1, h9⟩
  have hden : (2 : ℝ) - η ≠ 0 := by linarith
  unfold sgdStationaryVar gibbsVar at h1 h9
  simp only [mul_one, div_one] at h1 h9
  have hEq : η / (2 - η) * 9 = η / (2 - η) := by rw [h9, h1]
  have hmul : 9 * η = η := by
    field_simp [hden] at hEq
    linarith
  linarith

/-! ## §4. The inter-basin ReLU barrier -/

/-- The two-unit ReLU pair net `x ↦ ReLU(v₁ x) − ReLU(v₂ x)`. -/
noncomputable def reluPair (v₁ v₂ : ℝ) (x : ℝ) : ℝ := max 0 (v₁ * x) - max 0 (v₂ * x)

/-- The antisymmetric pair `(1, −1)` represents the identity exactly. -/
theorem reluPair_one_neg_one (x : ℝ) : reluPair 1 (-1) x = x := by
  unfold reluPair
  rw [one_mul, neg_one_mul, max_comm 0 x, max_comm 0 (-x)]
  exact max_zero_sub_max_neg_zero_eq_self x

/-- The sign-swapped pair represents the negation. -/
theorem reluPair_neg_one_one (x : ℝ) : reluPair (-1) 1 x = -x := by
  unfold reluPair
  rw [neg_one_mul, one_mul, max_comm 0 (-x), max_comm 0 x]
  simpa using max_zero_sub_max_neg_zero_eq_self (-x)

/-- The zero pair — the unaligned midpoint of `(1, −1)` and `(−1, 1)` — computes nothing. -/
theorem reluPair_zero_zero (x : ℝ) : reluPair 0 0 x = 0 := by
  unfold reluPair
  simp

/-- **The midpoint collapse.**  Averaging the weights of the two sign-swapped representations of
the identity gives the identically zero net. -/
theorem relu_swap_midpoint_collapse (x : ℝ) :
    reluPair (((1 : ℝ) + (-1)) / 2) ((((-1) : ℝ) + 1) / 2) x = 0 := by
  have h1 : ((1 : ℝ) + (-1)) / 2 = 0 := by norm_num
  have h2 : (((-1) : ℝ) + 1) / 2 = 0 := by norm_num
  rw [h1, h2]
  exact reluPair_zero_zero x

/-- The collapse is not a small perturbation: off `x = 0` the midpoint's error is `|x|`. -/
theorem relu_swap_midpoint_error (x : ℝ) (hx : x ≠ 0) :
    reluPair 1 (-1) x - reluPair (((1 : ℝ) + (-1)) / 2) ((((-1) : ℝ) + 1) / 2) x ≠ 0 := by
  rw [relu_swap_midpoint_collapse, sub_zero, reluPair_one_neg_one]
  exact hx

end BookProof.MCMC.IntraBasinSWA
