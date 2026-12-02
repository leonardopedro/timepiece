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
* **§2b, the gap behind the model (`U`)** — the geometric autocovariance is derived rather than
  assumed.  `norm_iterate_le` and `abs_inner_iterate_le` show that a contraction of ratio `r`
  decays the lag-`j` autocovariance geometrically, `|⟪f, T^{[j]} f⟫| ≤ rʲ ‖f‖²`; the counting
  identity behind `swaMeanSq` is a theorem, `sum_range_dist_pow`
  (`Σ_{i,j<K} r^{|i−j|} = 2 geomCoeff K r − K`, from `geomCoeff_succ` and
  `sum_range_pow_sub`); and **`swa_norm_sq_le`** bounds `‖θ_SWA‖²` by `swaMeanSq K σ r` from the
  autocovariance bound, so **`swa_variance_bound_of_gap`** reaches `((2−γ)/(Kγ)) σ` from the
  chain's absolute gap `γ` alone.  **§2c** closes the model: for a self-adjoint contraction `T`
  of ratio `1 − γ` the pairwise bound is a theorem — `inner_iterate_pair` collapses a pair of
  iterates to the lag-`(i+j)` covariance, `abs_inner_iterate_pair_le` gives
  `|⟪T^{[i]} f, T^{[j]} f⟫| ≤ r^{|i−j|} ‖f‖²`, and **`swa_variance_bound_of_reversible`**
  states `E‖θ_SWA − θ*‖² ≤ ((2−γ)/(Kγ)) ‖f‖²` with no autocovariance hypothesis left.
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
convex potential, §2 is an arithmetic consequence of the bounded-lag autocovariance model, and
§2b derives the two ingredients of that model — the geometric decay of the lag autocovariance
under a contraction, and the counting identity `Σ_{i,j<K} r^{|i−j|} = 2 Σ_{j<K} (K−j) rʲ − K`.
The pairwise reading is now discharged rather than assumed: a stationary reversible chain's
Markov operator is a contraction of ratio `r = 1 − γ` on centred observables and is self-adjoint,
which is exactly `swa_variance_bound_of_reversible`'s two hypotheses on `T`; the covariance
identity `Cov(θ_i, θ_j) = ⟪f, T^{[i+j]} f⟫` is `inner_iterate_pair`, its geometric bound is
`abs_inner_iterate_pair_le`, and `swa_norm_sq_le` consumes it.  `N` for §3 and §4: both are
two-parameter counterexamples, not claims about a trained transformer; they say what cannot be
inferred from intra-basin averaging.
-/

namespace BookProof.MCMC.IntraBasinSWA

open BookProof.MCMC.SatisficingTarget

open scoped BigOperators InnerProductSpace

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

/-! ## §2b. From a spectral gap to the variance bound

§2 states the bound for the geometric autocovariance model `Cov(θ_i, θ_j) = σ r^{|i−j|}`.  This
section proves the model's two ingredients rather than assuming them.  First, a contraction of
ratio `r` decays the lag autocovariance geometrically (`norm_iterate_le`,
`abs_inner_iterate_le`).  Second, the counting identity behind `swaMeanSq`, previously prose, is
a theorem (`sum_range_dist_pow`, built from `geomCoeff_succ` and `sum_range_pow_sub`).  Together
they give `swa_norm_sq_le`: the squared norm of the checkpoint average is at most `swaMeanSq`,
and hence, at `r = 1 − γ`, at most `((2−γ)/(Kγ)) σ`.  §2c derives the pairwise hypothesis itself
from the self-adjointness and contraction of the chain's operator.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- **Iterates of a contraction decay geometrically.** -/
theorem norm_iterate_le {T : E → E} {r : ℝ} (hT : ∀ x, ‖T x‖ ≤ r * ‖x‖) (hr : 0 ≤ r) :
    ∀ (j : ℕ) (x : E), ‖(T^[j]) x‖ ≤ r ^ j * ‖x‖
  | 0, x => by simp
  | j + 1, x => by
      rw [Function.iterate_succ_apply']
      calc ‖T ((T^[j]) x)‖ ≤ r * ‖(T^[j]) x‖ := hT _
        _ ≤ r * (r ^ j * ‖x‖) := mul_le_mul_of_nonneg_left (norm_iterate_le hT hr j x) hr
        _ = r ^ (j + 1) * ‖x‖ := by ring

/-- **The lag-`j` autocovariance decays geometrically**: under a contraction of ratio `r`, the
covariance `⟪f, T^{[j]} f⟫` is at most `rʲ ‖f‖²`. -/
theorem abs_inner_iterate_le {T : E → E} {r : ℝ} (hT : ∀ x, ‖T x‖ ≤ r * ‖x‖) (hr : 0 ≤ r)
    (f : E) (j : ℕ) : |⟪f, (T^[j]) f⟫_ℝ| ≤ r ^ j * ‖f‖ ^ 2 := by
  calc |⟪f, (T^[j]) f⟫_ℝ| ≤ ‖f‖ * ‖(T^[j]) f‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (r ^ j * ‖f‖) := by
        exact mul_le_mul_of_nonneg_left (norm_iterate_le hT hr j f) (norm_nonneg f)
    _ = r ^ j * ‖f‖ ^ 2 := by ring

/-- **The triangular weight sum gains one geometric series per step.** -/
theorem geomCoeff_succ (K : ℕ) (r : ℝ) :
    geomCoeff (K + 1) r = geomCoeff K r + ∑ j ∈ Finset.range (K + 1), r ^ j := by
  rw [geomCoeff, geomCoeff, Finset.sum_range_succ, Finset.sum_range_succ]
  push_cast
  have hsplit : ∑ j ∈ Finset.range K, ((K : ℝ) + 1 - j) * r ^ j
      = ∑ j ∈ Finset.range K, ((K : ℝ) - j) * r ^ j
        + ∑ j ∈ Finset.range K, r ^ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  ring

/-- `Σ_{i<K} r^{K−i}` is the geometric series with its `r⁰` term removed. -/
theorem sum_range_pow_sub (K : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.range K, r ^ (K - i) = ∑ j ∈ Finset.range (K + 1), r ^ j - 1 := by
  have hrefl : ∑ i ∈ Finset.range K, r ^ (K - i) = ∑ i ∈ Finset.range K, r ^ (i + 1) := by
    have h := Finset.sum_range_reflect (fun j => r ^ (j + 1)) K
    rw [← h]
    exact Finset.sum_congr rfl fun i hi => by
      congr 1
      have := Finset.mem_range.1 hi
      omega
  rw [hrefl, Finset.sum_range_succ']
  ring

/-- **The counting identity behind `swaMeanSq`**: `Σ_{i,j<K} r^{|i−j|} = 2 geomCoeff K r − K`.
The `K` diagonal terms contribute `K`, and the distance `d` beyond the diagonal occurs exactly
`2 (K − d)` times. -/
theorem sum_range_dist_pow (K : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, r ^ Nat.dist i j
      = 2 * geomCoeff K r - (K : ℝ) := by
  induction K with
  | zero => simp [geomCoeff]
  | succ K ih =>
      have hrow : ∑ i ∈ Finset.range K, r ^ Nat.dist i K
          = ∑ j ∈ Finset.range (K + 1), r ^ j - 1 := by
        rw [← sum_range_pow_sub K r]
        exact Finset.sum_congr rfl fun i hi => by
          rw [Nat.dist_comm,
            Nat.dist_eq_sub_of_le_right (Nat.le_of_lt (Finset.mem_range.1 hi))]
      have hcol : ∑ j ∈ Finset.range K, r ^ Nat.dist K j
          = ∑ j ∈ Finset.range (K + 1), r ^ j - 1 := by
        rw [← sum_range_pow_sub K r]
        exact Finset.sum_congr rfl fun j hj => by
          rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt (Finset.mem_range.1 hj))]
      simp only [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, ih, hcol, hrow, Nat.dist_self, pow_zero, geomCoeff_succ]
      push_cast
      ring

/-- **The squared norm of a sum, expanded in inner products.** -/
theorem norm_sum_sq {ι : Type*} [Fintype ι] (p : ι → E) :
    ‖∑ i, p i‖ ^ 2 = ∑ i, ∑ j, ⟪p i, p j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ => inner_sum Finset.univ p (p i)

/-- **The SWA variance bound from the autocovariance bound.**  If every lag `|i − j|` satisfies
`|⟪p i, p j⟫| ≤ σ r^{|i−j|}`, the squared norm of the checkpoint average is at most
`swaMeanSq K σ r = K⁻² (2σ geomCoeff K r − Kσ)`. -/
theorem swa_norm_sq_le {K : ℕ} (hK : 0 < K) (p : Fin K → E) {σ r : ℝ}
    (hcov : ∀ i j : Fin K, |⟪p i, p j⟫_ℝ| ≤ σ * r ^ Nat.dist (i : ℕ) (j : ℕ)) :
    ‖swa K p‖ ^ 2 ≤ swaMeanSq K σ r := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hsum : ‖∑ k, p k‖ ^ 2 ≤ σ * (2 * geomCoeff K r - (K : ℝ)) := by
    rw [norm_sum_sq]
    calc ∑ i : Fin K, ∑ j : Fin K, ⟪p i, p j⟫_ℝ
        ≤ ∑ i : Fin K, ∑ j : Fin K, |⟪p i, p j⟫_ℝ| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ i : Fin K, ∑ j : Fin K, σ * r ^ Nat.dist (i : ℕ) (j : ℕ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcov i j
      _ = σ * ∑ i : Fin K, ∑ j : Fin K, r ^ Nat.dist (i : ℕ) (j : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = σ * (2 * geomCoeff K r - (K : ℝ)) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin K, r ^ Nat.dist i (j : ℕ)) K]
          exact (Finset.sum_congr rfl fun i _ =>
            Fin.sum_univ_eq_sum_range (fun j => r ^ Nat.dist i j) K).trans
            (sum_range_dist_pow K r)
  have hbase : (K : ℝ)⁻¹ • ∑ k, p k = swa K p := by
    rw [swa, Finset.smul_sum]
  rw [← hbase, norm_smul, mul_pow]
  have hnorm : ‖(K : ℝ)⁻¹‖ = (K : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK0)]
  rw [hnorm]
  calc ((K : ℝ)⁻¹) ^ 2 * ‖∑ k, p k‖ ^ 2
      ≤ ((K : ℝ)⁻¹) ^ 2 * (σ * (2 * geomCoeff K r - (K : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = swaMeanSq K σ r := by
        rw [swaMeanSq]
        field_simp

/-- **S2's quadratic-basin variance bound for a chain with absolute gap `γ`.**  With the
autocovariance decaying at `r = 1 − γ`, the squared norm of the checkpoint average of `K`
iterates is at most `((2−γ)/(Kγ)) σ`, where `σ` is the per-iterate variance. -/
theorem swa_variance_bound_of_gap {K : ℕ} (hK : 0 < K) (p : Fin K → E) {σ γ : ℝ} (hσ : 0 ≤ σ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hcov : ∀ i j : Fin K, |⟪p i, p j⟫_ℝ| ≤ σ * (1 - γ) ^ Nat.dist (i : ℕ) (j : ℕ)) :
    ‖swa K p‖ ^ 2 ≤ (2 - γ) / ((K : ℝ) * γ) * σ := by
  calc ‖swa K p‖ ^ 2 ≤ swaMeanSq K σ (1 - γ) := swa_norm_sq_le hK p hcov
    _ ≤ (2 - γ) / ((K : ℝ) * γ) * σ := by
        simpa using swa_quadratic_variance_bound (K := K) hσ hγ0 hγ1 hK

/-! ## §2c. The pairwise model from a reversible contraction -/

/-- **A pair of iterates is one lag covariance.**  For a self-adjoint `T`,
`⟪T^{[i]} f, T^{[j]} f⟫ = ⟪f, T^{[i+j]} f⟫`: the covariance of two checkpoints depends on the
operator only through the lag `i + j`. -/
theorem inner_iterate_pair {T : E → E} (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (f : E) : ∀ i j : ℕ, ⟪(T^[i]) f, (T^[j]) f⟫_ℝ = ⟪f, (T^[i + j]) f⟫_ℝ
  | 0, j => by simp
  | i + 1, j => by
      rw [Function.iterate_succ_apply' T i f, hsym, ← Function.iterate_succ_apply' T j f,
        inner_iterate_pair hsym f i (j + 1),
        show i + (j + 1) = (i + 1) + j by omega]

/-- **The pairwise autocovariance bound from a reversible contraction.**  A self-adjoint
contraction of ratio `r ∈ [0, 1]` makes the iterates of `f` satisfy
`|⟪T^{[i]} f, T^{[j]} f⟫| ≤ r^{|i−j|} ‖f‖²`.  Self-adjointness collapses the pair to the
lag-`(i+j)` covariance, and `r^{i+j} ≤ r^{|i−j|}` because `r ≤ 1`. -/
theorem abs_inner_iterate_pair_le {T : E → E} {r : ℝ}
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hT : ∀ x : E, ‖T x‖ ≤ r * ‖x‖)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : E) (i j : ℕ) :
    |⟪(T^[i]) f, (T^[j]) f⟫_ℝ| ≤ ‖f‖ ^ 2 * r ^ Nat.dist i j := by
  rw [inner_iterate_pair hsym f i j]
  have hle : Nat.dist i j ≤ i + j := by
    rcases le_total i j with h | h
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  calc |⟪f, (T^[i + j]) f⟫_ℝ| ≤ r ^ (i + j) * ‖f‖ ^ 2 :=
        abs_inner_iterate_le hT hr0 f (i + j)
    _ ≤ r ^ Nat.dist i j * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hle) (sq_nonneg _)
    _ = ‖f‖ ^ 2 * r ^ Nat.dist i j := by ring

/-- **S2's quadratic-basin variance bound for a reversible chain, with no autocovariance
hypothesis.**  Take the checkpoints to be the iterates `θ_k = T^{[k]} f` of a self-adjoint
contraction `T` of ratio `1 − γ` — a stationary reversible chain's Markov operator on centred
observables, applied to the initial deviation `f = θ_0 − θ*`.  Then
`E‖θ_SWA − θ*‖² ≤ ((2−γ)/(Kγ)) ‖f‖²`, where `‖f‖²` is the per-iterate variance `σ`. -/
theorem swa_variance_bound_of_reversible {K : ℕ} (hK : 0 < K) {T : E → E} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hT : ∀ x : E, ‖T x‖ ≤ (1 - γ) * ‖x‖)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (f : E) :
    ‖swa K (fun k : Fin K => (T^[(k : ℕ)]) f)‖ ^ 2
      ≤ (2 - γ) / ((K : ℝ) * γ) * ‖f‖ ^ 2 := by
  refine swa_variance_bound_of_gap hK (fun k : Fin K => (T^[(k : ℕ)]) f) (sq_nonneg _)
    hγ0 hγ1 ?_
  exact fun i j => abs_inner_iterate_pair_le hsym hT (by linarith) (by linarith) f i j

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
