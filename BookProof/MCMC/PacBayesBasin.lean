import BookProof.MCMC.IntraBasinSWA

/-!
# Chapter PacBayesBasin — Gibbs variational identity, basin conditioning, PAC-Bayes

This is packet **S3** of `pcnl.md`'s active S0–S6 work order.  Stages 2–4 need a quantitative
account of what a basin costs in information, and of what a bounded score can certify from
finitely many samples.  This chapter supplies it at the density level: all divergences below are
integrals against a fixed reference measure `μ`, which keeps the statements free of change of
measure bookkeeping while retaining the exact identities the plan asks for.

## Contents

* **§1, the density-level KL** — `klDens μ p q = ∫ p log (p/q) dμ`, with `klDens_self` and
  **`klDens_nonneg`**: Gibbs' inequality `0 ≤ KL(p‖q)`, proved from `log x ≤ x − 1` and the two
  unit masses.
* **§2, the Gibbs variational identity (`U`)** — `gibbsDens T Z U p₀ = Z⁻¹ e^{−U/T} p₀` is the
  Boltzmann density.  **`klDens_gibbs`** is the packet's identity
  `KL(Q‖π_T) = KL(Q‖P₀) + T⁻¹ E_Q[U] + log Z_T`, and `gibbsDens_mass` / `gibbs_variational_ineq`
  turn it into the variational inequality `−KL(Q‖P₀) ≤ T⁻¹ E_Q[U] + log Z_T`.
* **§3, the exact basin conditioning cost (`U`)** — `condDens A m` is the density `1_A / P₀(A)`
  of the conditioned prior, and **`klDens_conditioning`** proves
  `KL(P₀|_A ‖ P₀) = −log P₀(A)`: conditioning a basin costs exactly the log of its mass.
* **§4, mixture convexity (`U`)** — on a finite alphabet, `klFin_mixture_le` proves
  `KL(Σ_m ω_m Q_m ‖ P₀) ≤ Σ_m ω_m KL(Q_m ‖ P₀)`, via the log-sum inequality
  (`klFin_pointwise_le`) built on Mathlib's convexity of `t log t`.
* **§5, diagonal Gaussians (`B`)** — `gaussKL` is the closed-form diagonal-Gaussian divergence
  `log (σ₂/σ₁) + (σ₁² + (μ₁−μ₂)²)/(2σ₂²) − ½` of `unfer/pcnl` P3, with `gaussKL_nonneg`, the
  zero-at-equality characterisation, and additivity over coordinates.  The passage from a
  Gaussian measure to this formula is the declared modelling step: the formula is read off the
  first two moments, not reproved from the Lebesgue density.
* **§6, PAC-Bayes (`B`)** — the Donsker–Varadhan inequality `dv_inequality`
  (`E_Q[f] ≤ log E_{P₀}[e^f] + KL(Q‖P₀)`), the McAllester/Maurer arithmetic core
  `pacBayes_bound`, and its optimised form `pacBayes_sqrt_bound`
  `E_Q[b] ≤ E_Q[b̂] + sqrt((KL + log (1/δ))/(2N))`.  The sampling step that produces the
  Chernoff hypothesis — `N` i.i.d. bounded scores and Hoeffding's lemma — is stated as a
  hypothesis and is the `B` boundary of this packet.

## Scope

`U` for §§1–4 and the arithmetic of §6: given the stated positivity, integrability and mass
hypotheses, the identities and inequalities are unconditional.  `B` for §5's moment-to-formula
step and for §6's i.i.d. Chernoff input: nothing here proves that a trained model's basin
distribution *is* a Gibbs density, or that a finite sample behaves as Hoeffding's lemma
requires; it prices those assumptions.
-/

namespace BookProof.MCMC.PacBayesBasin

open MeasureTheory

/-! ## §1. The density-level KL -/

/-- The Kullback–Leibler divergence of two positive densities against a reference measure. -/
noncomputable def klDens {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) : ℝ :=
  ∫ θ, p θ * Real.log (p θ / q θ) ∂μ

/-- A density is at divergence zero from itself. -/
theorem klDens_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p : Ω → ℝ) :
    klDens μ p p = 0 := by
  simp [klDens]

/-- **Gibbs' inequality.**  Two unit-mass positive densities have nonnegative divergence. -/
theorem klDens_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ∀ θ, 0 < p θ) (hq : ∀ θ, 0 < q θ) (hpint : Integrable p μ)
    (hqint : Integrable q μ) (hkl : Integrable (fun θ => p θ * Real.log (p θ / q θ)) μ)
    (hp1 : ∫ θ, p θ ∂μ = 1) (hq1 : ∫ θ, q θ ∂μ = 1) : 0 ≤ klDens μ p q := by
  have hle : ∀ θ, p θ - q θ ≤ p θ * Real.log (p θ / q θ) := by
    intro θ
    have hlog : Real.log (p θ / q θ) = -Real.log (q θ / p θ) := by
      rw [Real.log_div (ne_of_gt (hp θ)) (ne_of_gt (hq θ)),
        Real.log_div (ne_of_gt (hq θ)) (ne_of_gt (hp θ))]
      ring
    have hb := Real.log_le_sub_one_of_pos (div_pos (hq θ) (hp θ))
    have hq_eq : p θ * (q θ / p θ) = q θ := by
      field_simp [ne_of_gt (hp θ)]
    rw [hlog]
    nlinarith [hb, hp θ]
  have hint := integral_mono_ae (hpint.sub hqint) hkl (Filter.Eventually.of_forall hle)
  simp only [Pi.sub_apply] at hint
  have hsub : ∫ x, (p x - q x) ∂μ = ∫ x, p x ∂μ - ∫ x, q x ∂μ := integral_sub hpint hqint
  rw [hsub, hp1, hq1, sub_self] at hint
  simpa [klDens] using hint

/-! ## §2. The Gibbs variational identity -/

/-- The Boltzmann density `Z⁻¹ exp(−U/T) p₀`. -/
noncomputable def gibbsDens {Ω : Type*} (T Z : ℝ) (U : Ω → ℝ) (p₀ : Ω → ℝ) (θ : Ω) : ℝ :=
  Z⁻¹ * Real.exp (-(U θ) * T⁻¹) * p₀ θ

/-- **The Gibbs variational identity.**
`KL(Q‖π_T) = KL(Q‖P₀) + T⁻¹ E_Q[U] + log Z_T` for `Q` of unit mass with density `p` and
`π_T` the Boltzmann density `Z⁻¹ e^{−U/T} p₀`. -/
theorem klDens_gibbs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p p₀ U : Ω → ℝ}
    {T Z : ℝ} (hp : ∀ θ, 0 < p θ) (hp₀ : ∀ θ, 0 < p₀ θ) (hZ0 : 0 < Z)
    (hpint : Integrable p μ) (hp1 : ∫ θ, p θ ∂μ = 1)
    (hI1 : Integrable (fun θ => p θ * Real.log (p θ / p₀ θ)) μ)
    (hI2 : Integrable (fun θ => p θ * U θ) μ) :
    klDens μ p (gibbsDens T Z U p₀)
      = klDens μ p p₀ + T⁻¹ * (∫ θ, p θ * U θ ∂μ) + Real.log Z := by
  have hpt : ∀ θ, p θ * Real.log (p θ / gibbsDens T Z U p₀ θ)
      = p θ * Real.log (p θ / p₀ θ) + T⁻¹ * (p θ * U θ) + Real.log Z * p θ := by
    intro θ
    have hq : gibbsDens T Z U p₀ θ = Real.exp (-(U θ) * T⁻¹) * p₀ θ / Z := by
      unfold gibbsDens
      field_simp
    have hratio : p θ / gibbsDens T Z U p₀ θ
        = Z * (p θ / p₀ θ) / Real.exp (-(U θ) * T⁻¹) := by
      rw [hq]
      field_simp
    have hlog : Real.log (p θ / gibbsDens T Z U p₀ θ)
        = Real.log Z + Real.log (p θ / p₀ θ) + U θ * T⁻¹ := by
      rw [hratio,
        Real.log_div (mul_ne_zero (ne_of_gt hZ0) (ne_of_gt (div_pos (hp θ) (hp₀ θ))))
          (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (ne_of_gt hZ0) (ne_of_gt (div_pos (hp θ) (hp₀ θ))),
        Real.log_exp]
      ring
    rw [hlog]
    ring
  have hI3 : Integrable (fun θ => T⁻¹ * (p θ * U θ)) μ := hI2.const_mul _
  have hI4 : Integrable (fun θ => Real.log Z * p θ) μ := hpint.const_mul _
  have hcongr : klDens μ p (gibbsDens T Z U p₀)
      = ∫ θ, (p θ * Real.log (p θ / p₀ θ) + T⁻¹ * (p θ * U θ) + Real.log Z * p θ) ∂μ := by
    unfold klDens
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have step1 : ∫ θ, (p θ * Real.log (p θ / p₀ θ) + T⁻¹ * (p θ * U θ) + Real.log Z * p θ) ∂μ
      = ∫ θ, (p θ * Real.log (p θ / p₀ θ) + T⁻¹ * (p θ * U θ)) ∂μ
        + ∫ θ, Real.log Z * p θ ∂μ := by
    simpa using integral_add (hI1.add hI3) hI4
  have step2 : ∫ θ, (p θ * Real.log (p θ / p₀ θ) + T⁻¹ * (p θ * U θ)) ∂μ
      = ∫ θ, p θ * Real.log (p θ / p₀ θ) ∂μ + ∫ θ, T⁻¹ * (p θ * U θ) ∂μ := by
    simpa using integral_add hI1 hI3
  rw [hcongr, step1, step2, integral_const_mul, integral_const_mul, hp1]
  unfold klDens
  ring_nf

/-- The Boltzmann density has unit mass when `Z` is its normaliser. -/
theorem gibbsDens_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U p₀ : Ω → ℝ}
    {T Z : ℝ} (hZ0 : 0 < Z)
    (hZdef : Z = ∫ θ, Real.exp (-(U θ) * T⁻¹) * p₀ θ ∂μ) :
    ∫ θ, gibbsDens T Z U p₀ θ ∂μ = 1 := by
  have hcongr : (fun θ => gibbsDens T Z U p₀ θ)
      = fun θ => Z⁻¹ * (Real.exp (-(U θ) * T⁻¹) * p₀ θ) := by
    funext θ
    unfold gibbsDens
    ring
  rw [hcongr, integral_const_mul, ← hZdef]
  exact inv_mul_cancel₀ (ne_of_gt hZ0)

/-- **The variational inequality.**  At the Boltzmann density,
`−KL(Q‖P₀) ≤ T⁻¹ E_Q[U] + log Z_T`. -/
theorem gibbs_variational_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p p₀ U : Ω → ℝ}
    {T Z : ℝ} (hp : ∀ θ, 0 < p θ) (hp₀ : ∀ θ, 0 < p₀ θ) (hZ0 : 0 < Z)
    (hpint : Integrable p μ) (hp1 : ∫ θ, p θ ∂μ = 1)
    (hI1 : Integrable (fun θ => p θ * Real.log (p θ / p₀ θ)) μ)
    (hI2 : Integrable (fun θ => p θ * U θ) μ)
    (hIg : Integrable (gibbsDens T Z U p₀) μ)
    (hIkl : Integrable (fun θ => p θ * Real.log (p θ / gibbsDens T Z U p₀ θ)) μ)
    (hmass : ∫ θ, gibbsDens T Z U p₀ θ ∂μ = 1) :
    -(klDens μ p p₀) ≤ T⁻¹ * (∫ θ, p θ * U θ ∂μ) + Real.log Z := by
  have hqpos : ∀ θ, 0 < gibbsDens T Z U p₀ θ := by
    intro θ
    unfold gibbsDens
    exact mul_pos (mul_pos (inv_pos.2 hZ0) (Real.exp_pos _)) (hp₀ θ)
  have hnonneg := klDens_nonneg hp hqpos hpint hIg hIkl hp1 hmass
  have hid := klDens_gibbs (T := T) (Z := Z) hp hp₀ hZ0 hpint hp1 hI1 hI2
  linarith

/-! ## §3. The exact basin conditioning cost -/

/-- The density of the prior conditioned on a set `A` of mass `m`: `1_A / m`. -/
noncomputable def condDens {Ω : Type*} (A : Set Ω) (m : ℝ) : Ω → ℝ :=
  A.indicator fun _ => m⁻¹

/-- **Conditioning costs the log of the mass**: `KL(P₀|_A ‖ P₀) = −log P₀(A)`. -/
theorem klDens_conditioning {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω}
    {m : ℝ} (hA : MeasurableSet A) (hm : 0 < m) (hμm : μ.real A = m) :
    klDens μ (condDens A m) (fun _ => 1) = -Real.log m := by
  have hfun : (fun θ => condDens A m θ * Real.log (condDens A m θ / 1))
      = A.indicator (fun _ => m⁻¹ * Real.log m⁻¹) := by
    funext θ
    by_cases h : θ ∈ A
    · simp [condDens, h]
    · simp [condDens, h]
  unfold klDens
  rw [hfun, integral_indicator hA, setIntegral_const, smul_eq_mul, hμm, Real.log_inv]
  field_simp

/-! ## §4. Mixture convexity on a finite alphabet -/

/-- KL between two positive densities on a finite alphabet. -/
noncomputable def klFin {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- The log-sum inequality at one letter: the divergence of a mixture is at most the mixture of
divergences. -/
theorem klFin_pointwise_le {M : ℕ} (ω : Fin M → ℝ) (pp : Fin M → ℝ)
    (hω0 : ∀ m, 0 ≤ ω m) (hω1 : ∑ m, ω m = 1) {q : ℝ} (hq : 0 < q)
    (hp : ∀ m, 0 < pp m) :
    (∑ m, ω m * pp m) * Real.log ((∑ m, ω m * pp m) / q)
      ≤ ∑ m, ω m * (pp m * Real.log (pp m / q)) := by
  have hconv := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := ω) (p := pp)
    (fun m _ => hω0 m) hω1 (fun m _ => Set.mem_Ici.2 (le_of_lt (hp m)))
  simp only [smul_eq_mul] at hconv
  obtain ⟨m₀, -, hm₀⟩ : ∃ m ∈ Finset.univ, ω m ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hω1]; exact one_ne_zero)
  have hx : 0 < ∑ m, ω m * pp m := by
    have hle := Finset.single_le_sum (f := fun m => ω m * pp m)
      (fun m _ => mul_nonneg (hω0 m) (le_of_lt (hp m))) (Finset.mem_univ m₀)
    have hpos : 0 < ω m₀ * pp m₀ :=
      mul_pos (lt_of_le_of_ne (hω0 m₀) (Ne.symm hm₀)) (hp m₀)
    linarith
  have hsplit : (∑ m, ω m * pp m) * Real.log ((∑ m, ω m * pp m) / q)
      = (∑ m, ω m * pp m) * Real.log (∑ m, ω m * pp m)
        - (∑ m, ω m * pp m) * Real.log q := by
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hq)]
    ring
  have hrhs : ∑ m, ω m * (pp m * Real.log (pp m / q))
      = ∑ m, ω m * (pp m * Real.log (pp m)) - ∑ m, ω m * (pp m * Real.log q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Real.log_div (ne_of_gt (hp m)) (ne_of_gt hq)]
    ring
  have hlin : ∑ m, ω m * (pp m * Real.log q) = (∑ m, ω m * pp m) * Real.log q := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  rw [hsplit, hrhs, hlin]
  linarith

/-- **Mixture convexity**: averaging posteriors cannot cost more information than averaging
their divergences. -/
theorem klFin_mixture_le {n M : ℕ} (ω : Fin M → ℝ) (p : Fin M → Fin n → ℝ) (q : Fin n → ℝ)
    (hω0 : ∀ m, 0 ≤ ω m) (hω1 : ∑ m, ω m = 1) (hq : ∀ i, 0 < q i)
    (hp : ∀ m i, 0 < p m i) :
    klFin (fun i => ∑ m, ω m * p m i) q ≤ ∑ m, ω m * klFin (p m) q := by
  have hpoint : ∀ i, (∑ m, ω m * p m i) * Real.log ((∑ m, ω m * p m i) / q i)
      ≤ ∑ m, ω m * (p m i * Real.log (p m i / q i)) :=
    fun i => klFin_pointwise_le ω (fun m => p m i) hω0 hω1 (hq i) (fun m => hp m i)
  calc klFin (fun i => ∑ m, ω m * p m i) q
      = ∑ i, (∑ m, ω m * p m i) * Real.log ((∑ m, ω m * p m i) / q i) := rfl
    _ ≤ ∑ i, ∑ m, ω m * (p m i * Real.log (p m i / q i)) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ∑ m, ω m * ∑ i, p m i * Real.log (p m i / q i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro m _
        rw [Finset.mul_sum]
    _ = ∑ m, ω m * klFin (p m) q := rfl

/-! ## §5. Diagonal Gaussians -/

/-- The closed-form KL between two one-dimensional Gaussians,
`log (σ₂/σ₁) + (σ₁² + (μ₁ − μ₂)²)/(2σ₂²) − ½`. -/
noncomputable def gaussKL (μ₁ σ₁ μ₂ σ₂ : ℝ) : ℝ :=
  Real.log (σ₂ / σ₁) + (σ₁ ^ 2 + (μ₁ - μ₂) ^ 2) / (2 * σ₂ ^ 2) - 1 / 2

/-- The Gaussian divergence in the normalised form
`½ (t − 1 − log t) + (μ₁ − μ₂)²/(2σ₂²)` with `t = σ₁²/σ₂²`. -/
theorem gaussKL_eq_split {μ₁ σ₁ μ₂ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    gaussKL μ₁ σ₁ μ₂ σ₂
      = (1 / 2) * (σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2))
        + (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by
  have hkey : Real.log (σ₂ / σ₁) = -(1 / 2) * Real.log (σ₁ ^ 2 / σ₂ ^ 2) := by
    rw [Real.log_div (ne_of_gt h₂) (ne_of_gt h₁),
      Real.log_div (pow_ne_zero 2 (ne_of_gt h₁)) (pow_ne_zero 2 (ne_of_gt h₂)),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  unfold gaussKL
  rw [hkey]
  field_simp [ne_of_gt h₂]
  ring

/-- The Gaussian divergence of a law from itself vanishes. -/
theorem gaussKL_self {μ σ : ℝ} (hσ : 0 < σ) : gaussKL μ σ μ σ = 0 := by
  rw [gaussKL_eq_split hσ hσ]
  simp [div_self (pow_ne_zero 2 (ne_of_gt hσ))]

/-- **The Gaussian divergence is nonnegative**, by `log t ≤ t − 1`. -/
theorem gaussKL_nonneg {μ₁ σ₁ μ₂ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    0 ≤ gaussKL μ₁ σ₁ μ₂ σ₂ := by
  rw [gaussKL_eq_split h₁ h₂]
  have hq : 0 < σ₁ ^ 2 / σ₂ ^ 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hq
  have hfirst : 0 ≤ σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2) := by linarith
  have hterm : 0 ≤ (1 / 2) * (σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2)) :=
    mul_nonneg (by norm_num) hfirst
  have hd : 0 ≤ (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by positivity
  linarith

/-- `gaussKL` vanishes exactly at coincident Gaussians. -/
theorem gaussKL_eq_zero_iff {μ₁ σ₁ μ₂ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    gaussKL μ₁ σ₁ μ₂ σ₂ = 0 ↔ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  have hq : 0 < σ₁ ^ 2 / σ₂ ^ 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hq
  have hsplit := gaussKL_eq_split (μ₁ := μ₁) (μ₂ := μ₂) h₁ h₂
  have hfirst : 0 ≤ σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2) := by linarith
  have hterm : 0 ≤ (1 / 2) * (σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2)) :=
    mul_nonneg (by norm_num) hfirst
  have hd : 0 ≤ (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by positivity
  constructor
  · intro hzero
    rw [hsplit] at hzero
    have hd0 : (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) = 0 := by linarith
    have hmu : μ₁ = μ₂ := by
      have hpos : (0 : ℝ) < 2 * σ₂ ^ 2 := by positivity
      field_simp [ne_of_gt hpos] at hd0
      have hsq : (μ₁ - μ₂) ^ 2 = 0 := by linarith
      exact sub_eq_zero.1 ((pow_eq_zero_iff (n := 2) (by norm_num)).1 hsq)
    have ht0 : (1 / 2) * (σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2)) = 0 := by
      linarith
    have ht1 : σ₁ ^ 2 / σ₂ ^ 2 - 1 - Real.log (σ₁ ^ 2 / σ₂ ^ 2) = 0 := by linarith
    have ht : σ₁ ^ 2 / σ₂ ^ 2 = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hq hne
      linarith
    have hs : σ₁ ^ 2 = σ₂ ^ 2 := by
      field_simp [ne_of_gt h₂] at ht
      linarith
    refine ⟨hmu, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
    · exact h
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact gaussKL_self h₁

/-- The diagonal product divergence is the coordinate sum. -/
noncomputable def gaussKLDiag {d : ℕ} (μ₁ σ₁ μ₂ σ₂ : Fin d → ℝ) : ℝ :=
  ∑ i, gaussKL (μ₁ i) (σ₁ i) (μ₂ i) (σ₂ i)

/-- A diagonal product of Gaussians has nonnegative divergence. -/
theorem gaussKLDiag_nonneg {d : ℕ} {μ₁ σ₁ μ₂ σ₂ : Fin d → ℝ}
    (h₁ : ∀ i, 0 < σ₁ i) (h₂ : ∀ i, 0 < σ₂ i) : 0 ≤ gaussKLDiag μ₁ σ₁ μ₂ σ₂ :=
  Finset.sum_nonneg (fun i _ => gaussKL_nonneg (h₁ i) (h₂ i))

/-! ## §6. Donsker–Varadhan and the PAC-Bayes bound -/

/-- The exponentially tilted density `e^f q / W`. -/
noncomputable def tiltDens {Ω : Type*} (f q : Ω → ℝ) (W : ℝ) (θ : Ω) : ℝ :=
  Real.exp (f θ) * q θ / W

/-- The pointwise log-ratio decomposition against a tilted density:
`p log (p / (e^f q / W)) = p log (p/q) − f p + log W · p`. -/
theorem log_div_tiltDens {Ω : Type*} {p q f : Ω → ℝ} {W : ℝ}
    (hp : ∀ θ, 0 < p θ) (hq : ∀ θ, 0 < q θ) (hW : 0 < W) (θ : Ω) :
    p θ * Real.log (p θ / tiltDens f q W θ)
      = p θ * Real.log (p θ / q θ) - f θ * p θ + Real.log W * p θ := by
  have hqpos : 0 < q θ := hq θ
  have hratio : p θ / tiltDens f q W θ = p θ * W / (Real.exp (f θ) * q θ) := by
    unfold tiltDens
    field_simp
  have hlog : Real.log (p θ / tiltDens f q W θ)
      = Real.log W + (Real.log (p θ / q θ) - f θ) := by
    rw [hratio,
      Real.log_div (mul_ne_zero (ne_of_gt (hp θ)) (ne_of_gt hW))
        (mul_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt hqpos)),
      Real.log_mul (ne_of_gt (hp θ)) (ne_of_gt hW),
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hqpos), Real.log_exp,
      Real.log_div (ne_of_gt (hp θ)) (ne_of_gt hqpos)]
    ring
  rw [hlog]
  ring

/-- The KL against a tilted density, in terms of the KL against the base density. -/
theorem klDens_tilt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q f : Ω → ℝ} {W : ℝ}
    (hp : ∀ θ, 0 < p θ) (hq : ∀ θ, 0 < q θ) (hW : 0 < W)
    (hpint : Integrable p μ) (hp1 : ∫ θ, p θ ∂μ = 1)
    (hI1 : Integrable (fun θ => p θ * Real.log (p θ / q θ)) μ)
    (hIf : Integrable (fun θ => f θ * p θ) μ) :
    klDens μ p (tiltDens f q W)
      = klDens μ p q - ∫ θ, f θ * p θ ∂μ + Real.log W := by
  have hpt : ∀ θ, p θ * Real.log (p θ / tiltDens f q W θ)
      = p θ * Real.log (p θ / q θ) - f θ * p θ + Real.log W * p θ :=
    log_div_tiltDens hp hq hW
  have hI3 : Integrable (fun θ => f θ * p θ) μ := hIf
  have hI4 : Integrable (fun θ => Real.log W * p θ) μ := hpint.const_mul _
  have hcongr : klDens μ p (tiltDens f q W)
      = ∫ θ, (p θ * Real.log (p θ / q θ) - f θ * p θ + Real.log W * p θ) ∂μ := by
    unfold klDens
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have step1 : ∫ θ, (p θ * Real.log (p θ / q θ) - f θ * p θ + Real.log W * p θ) ∂μ
      = ∫ θ, (p θ * Real.log (p θ / q θ) - f θ * p θ) ∂μ
        + ∫ θ, Real.log W * p θ ∂μ := by
    simpa using integral_add (hI1.sub hI3) hI4
  have step2 : ∫ θ, (p θ * Real.log (p θ / q θ) - f θ * p θ) ∂μ
      = ∫ θ, p θ * Real.log (p θ / q θ) ∂μ - ∫ θ, f θ * p θ ∂μ := by
    simpa using integral_sub hI1 hI3
  rw [hcongr, step1, step2, integral_const_mul, hp1, mul_one]
  rw [show klDens μ p q = ∫ θ, p θ * Real.log (p θ / q θ) ∂μ from rfl]

/-- **Donsker–Varadhan**: `E_Q[f] ≤ log E_{P₀}[e^f] + KL(Q‖P₀)`. -/
theorem dv_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q f : Ω → ℝ}
    (hp : ∀ θ, 0 < p θ) (hq : ∀ θ, 0 < q θ) (hpint : Integrable p μ)
    (hp1 : ∫ θ, p θ ∂μ = 1)
    (hI1 : Integrable (fun θ => p θ * Real.log (p θ / q θ)) μ)
    (hIf : Integrable (fun θ => f θ * p θ) μ)
    (hIe : Integrable (fun θ => Real.exp (f θ) * q θ) μ)
    (hWpos : 0 < ∫ θ, Real.exp (f θ) * q θ ∂μ) :
    ∫ θ, f θ * p θ ∂μ ≤ Real.log (∫ θ, Real.exp (f θ) * q θ ∂μ) + klDens μ p q := by
  set W := ∫ θ, Real.exp (f θ) * q θ ∂μ with hWdef
  have htpos : ∀ θ, 0 < tiltDens f q W θ := by
    intro θ
    unfold tiltDens
    exact div_pos (mul_pos (Real.exp_pos _) (hq θ)) hWpos
  have hcongr : (fun θ => tiltDens f q W θ)
      = fun θ => W⁻¹ * (Real.exp (f θ) * q θ) := by
    funext θ
    unfold tiltDens
    ring
  have hmass : ∫ θ, tiltDens f q W θ ∂μ = 1 := by
    rw [hcongr, integral_const_mul, ← hWdef]
    exact inv_mul_cancel₀ (ne_of_gt hWpos)
  have htint : Integrable (tiltDens f q W) μ := by
    change Integrable (fun θ => tiltDens f q W θ) μ
    rw [hcongr]
    exact hIe.const_mul _
  have hIkl : Integrable (fun θ => p θ * Real.log (p θ / tiltDens f q W θ)) μ := by
    have hpt2 : (fun θ => p θ * Real.log (p θ / tiltDens f q W θ))
        = fun θ => p θ * Real.log (p θ / q θ) - f θ * p θ + Real.log W * p θ :=
      funext fun θ => log_div_tiltDens hp hq hWpos θ
    rw [hpt2]
    exact (hI1.sub hIf).add (hpint.const_mul _)
  have hnonneg := klDens_nonneg hp htpos hpint htint hIkl hp1 hmass
  have hid := klDens_tilt hp hq hWpos hpint hp1 hI1 hIf
  linarith

/-- **The PAC-Bayes arithmetic core.**  With the `N`-sample Chernoff input
`lam (E_Q[b] − E_Q[b̂]) ≤ A + lam²/(8N)` the McAllester/Maurer bound follows. -/
theorem pacBayes_bound {B Bhat A lam N : ℝ} (hlam : 0 < lam) (hN : 0 < N)
    (hChernoff : lam * (B - Bhat) ≤ A + lam ^ 2 / (8 * N)) :
    B ≤ Bhat + A / lam + lam / (8 * N) := by
  have hstep : B - Bhat ≤ (A + lam ^ 2 / (8 * N)) / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith [hChernoff]
  have hsplit : (A + lam ^ 2 / (8 * N)) / lam = A / lam + lam / (8 * N) := by
    field_simp [ne_of_gt hlam, ne_of_gt hN]
  linarith

/-- **The optimised PAC-Bayes bound**: minimising over `lam` gives
`E_Q[b] ≤ E_Q[b̂] + sqrt(A/(2N))` with `A = KL(Q‖P₀) + log (1/δ)`. -/
theorem pacBayes_sqrt_bound {B Bhat A N : ℝ} (hN : 0 < N) (hA : 0 ≤ A)
    (h : ∀ lam : ℝ, 0 < lam → lam * (B - Bhat) ≤ A + lam ^ 2 / (8 * N)) :
    B ≤ Bhat + Real.sqrt (A / (2 * N)) := by
  rcases lt_or_eq_of_le hA with hApos | hAzero
  · set lam := Real.sqrt (8 * A * N) with hlamdef
    have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
    have hsq : lam ^ 2 = 8 * A * N := Real.sq_sqrt (by positivity)
    have h1 := h lam hlam
    have hstep : B - Bhat ≤ (A + lam ^ 2 / (8 * N)) / lam := by
      rw [le_div_iff₀ hlam]
      nlinarith [h1]
    have heq : (A + lam ^ 2 / (8 * N)) / lam = Real.sqrt (A / (2 * N)) := by
      rw [hsq]
      have hnum : A + 8 * A * N / (8 * N) = 2 * A := by
        field_simp [ne_of_gt hN]
        ring
      rw [hnum]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, hsq]
      field_simp [ne_of_gt hN]
      ring
    linarith
  · rw [← hAzero, zero_div, Real.sqrt_zero]
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hlam : (0 : ℝ) < 8 * N * ε := by positivity
    have h1 := h (8 * N * ε) hlam
    rw [← hAzero, zero_add] at h1
    have hsimp : (8 * N * ε) ^ 2 / (8 * N) = 8 * N * ε ^ 2 := by
      field_simp [ne_of_gt hN]
    rw [hsimp] at h1
    have : B - Bhat ≤ ε := by nlinarith [h1, hε, hN]
    linarith

end BookProof.MCMC.PacBayesBasin
