import BookProof.MCMC.PacBayesBasin

/-!
# Chapter PosteriorDistillation — ensemble distillation, ambiguity and its blind spot

This is packet **S4** of `pcnl.md`'s active S0–S6 work order.  Stage 4 produces `M` basin
representatives and compresses them into one student.  This chapter proves what that compression
can and cannot see, on a finite alphabet for the predictive distributions and in a real inner
product space for vector outputs.

## Contents

* **§1, entropy, cross-entropy and KL** — `entropy`, `crossEntropy` and
  **`klFin_eq_crossEntropy_sub_entropy`**: `KL(p‖q) = H(p,q) − H(p)`.  `klFin_nonneg` is Gibbs'
  inequality on a finite alphabet, and **`klFin_eq_zero_iff`** identifies `q = p` as the unique
  minimiser.
* **§2, dark knowledge** — with the ensemble `mix ω p = Σ_m ω_m p_m` and unit weights `ω`,
  **`jsd_identity`** proves
  `H(p_ens) − Σ_m ω_m H(p_m) = Σ_m ω_m KL(p_m ‖ p_ens)`, the Jensen–Shannon decomposition: the
  ensemble's entropy deficit is exactly the total disagreement of its members with it.  Its
  nonnegativity (`jsd_nonneg`) is the statement that distillation never gains information.
* **§3, a Pinsker-type total-variation bound** — `tvFin p q = ½ Σ |p − q|`, and
  **`tvFin_sq_le_kl`**: `TV(p,q)² ≤ (KL(p‖q) + KL(q‖p))/4`.  The proof is the classical one: the
  logarithmic Padé bound `log r ≥ 2 (r − 1)/(r + 1)` (`log_ge_pade`, proved here by monotonicity
  of `log r − 2 (r − 1)/(r + 1)` on `r ≥ 1`) gives `(p − q)²/(p + q) ≤ ½ (p − q) log (p/q)`
  pointwise, Cauchy–Schwarz in Engel form turns it into the total-variation estimate.  The
  two-sided form is what the pointwise inequality yields without discarding the negative
  `p < q` contributions; the one-sided sharp constant `½` is recorded as a boundary below.
* **§4, the squared-error ambiguity identity** — `meanVec f = M⁻¹ Σ_m f_m` and
  **`sq_ambiguity_identity`**: in any real inner product space,
  `‖f̄ − y‖² = M⁻¹ Σ_m ‖f_m − y‖² − M⁻¹ Σ_m ‖f_m − f̄‖²`.  The student's error is the
  ensemble's mean squared error *minus* the ensemble's own disagreement: a mean-matching student
  inherits the bias and none of the variance.  `student_triangle_transfer` bounds the student by
  the mean member error, and **`mean_only_collapse`** is the `±v` counterexample: two members whose
  disagreement is `v²` have mean zero error at `y = 0`, so a mean-only distillation target sees
  nothing.

## Scope

`U` for §§1, 2 and 4 and for `log_ge_pade`: every statement is unconditional given positivity and
unit mass.  `B` for the sharp Pinsker constant: §3 proves the symmetric two-sided form
`TV² ≤ (KL(p‖q) + KL(q‖p))/4`, which is what the pointwise Padé inequality gives; the
one-sided `TV² ≤ KL(p‖q)/2` needs the second-order log bound and is not claimed here.  The
finite-alphabet layer models a softmax head on `n` labels; nothing here asserts that a trained
network's predictive distribution is of that form.
-/

namespace BookProof.MCMC.PosteriorDistillation

open BookProof.MCMC.PacBayesBasin (klFin)
open MeasureTheory

/-! ## §1. Entropy, cross-entropy and the KL identity -/

/-- The Shannon entropy `−Σ p log p` of a finite distribution. -/
noncomputable def entropy {n : ℕ} (p : Fin n → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

/-- The cross-entropy `−Σ p log q`. -/
noncomputable def crossEntropy {n : ℕ} (p q : Fin n → ℝ) : ℝ := -∑ i, p i * Real.log (q i)

/-- **Cross-entropy minus entropy is the divergence.** -/
theorem klFin_eq_crossEntropy_sub_entropy {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    klFin p q = crossEntropy p q - entropy p := by
  have hterm : ∀ i, p i * Real.log (p i / q i)
      = -(p i * Real.log (q i)) + p i * Real.log (p i) := by
    intro i
    rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i))]
    ring
  unfold klFin crossEntropy entropy
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- **Gibbs' inequality on a finite alphabet.** -/
theorem klFin_nonneg {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) : 0 ≤ klFin p q := by
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hlog : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i)),
        Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
      ring
    have hb := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hq_eq : p i * (q i / p i) = q i := by
      field_simp [ne_of_gt (hp i)]
    rw [hlog]
    nlinarith [hb, hp i]
  have hsum : (0 : ℝ) ≤ ∑ i, (p i * Real.log (p i / q i)) := by
    have h1 : ∑ i, (p i - q i) ≤ ∑ i, p i * Real.log (p i / q i) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at h1
    exact h1
  simpa [klFin] using hsum

/-- **The unique minimiser.**  On a finite alphabet the divergence vanishes exactly at `q = p`. -/
theorem klFin_eq_zero_iff {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) : klFin p q = 0 ↔ p = q := by
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hlog : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i)),
        Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
      ring
    have hb := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hq_eq : p i * (q i / p i) = q i := by
      field_simp [ne_of_gt (hp i)]
    rw [hlog]
    nlinarith [hb, hp i]
  constructor
  · intro hzero
    funext i
    have heq : ∑ j, (p j * Real.log (p j / q j)) = 0 := by simpa [klFin] using hzero
    have hnonneg : ∀ j, 0 ≤ p j * Real.log (p j / q j) - (p j - q j) := by
      intro j; linarith [hterm j]
    have hsum0 : ∑ j, (p j * Real.log (p j / q j) - (p j - q j)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1, sub_self, heq, sub_zero]
    have hsingle := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).1 hsum0 i
      (Finset.mem_univ i)
    by_contra hne
    have hrat : q i / p i ≠ 1 := by
      intro h
      apply hne
      field_simp [ne_of_gt (hp i)] at h
      linarith
    have hb := Real.log_lt_sub_one_of_pos (div_pos (hq i) (hp i)) hrat
    have hlog : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i)),
        Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
      ring
    have hprod : p i * (q i / p i) = q i := by field_simp [ne_of_gt (hp i)]
    rw [hlog] at hsingle
    nlinarith [hsingle, hb, hp i]
  · intro hpq
    rw [hpq]
    simp [klFin]

/-! ## §2. Dark knowledge -/

/-- The ensemble mixture of member distributions. -/
noncomputable def mix {M n : ℕ} (ω : Fin M → ℝ) (p : Fin M → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ m, ω m * p m i

/-- Every mixture coordinate is positive when the weights are a probability vector. -/
theorem mix_pos {M n : ℕ} {ω : Fin M → ℝ} {p : Fin M → Fin n → ℝ}
    (hω0 : ∀ m, 0 ≤ ω m) (hω1 : ∑ m, ω m = 1) (hp : ∀ m i, 0 < p m i) (i : Fin n) :
    0 < mix ω p i := by
  obtain ⟨m₀, -, hm₀⟩ : ∃ m ∈ Finset.univ, ω m ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hω1]; exact one_ne_zero)
  have hle := Finset.single_le_sum (f := fun m => ω m * p m i)
    (fun m _ => mul_nonneg (hω0 m) (le_of_lt (hp m i))) (Finset.mem_univ m₀)
  have hpos : 0 < ω m₀ * p m₀ i :=
    mul_pos (lt_of_le_of_ne (hω0 m₀) (Ne.symm hm₀)) (hp m₀ i)
  exact lt_of_lt_of_le hpos hle

/-- The mixture has unit mass. -/
theorem mix_mass {M n : ℕ} {ω : Fin M → ℝ} {p : Fin M → Fin n → ℝ}
    (hω1 : ∑ m, ω m = 1) (hm : ∀ m, ∑ i, p m i = 1) : ∑ i, mix ω p i = 1 := by
  unfold mix
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hm, mul_one, hω1]

/-- **The Jensen–Shannon (dark-knowledge) identity**:
`H(p_ens) − Σ ω_m H(p_m) = Σ ω_m KL(p_m ‖ p_ens)`. -/
theorem jsd_identity {M n : ℕ} (ω : Fin M → ℝ) (p : Fin M → Fin n → ℝ)
    (hω0 : ∀ m, 0 ≤ ω m) (hω1 : ∑ m, ω m = 1) (hp : ∀ m i, 0 < p m i) :
    entropy (mix ω p) - ∑ m, ω m * entropy (p m)
      = ∑ m, ω m * klFin (p m) (mix ω p) := by
  have hmixpos : ∀ i, 0 < mix ω p i := fun i => mix_pos hω0 hω1 hp i
  have hterm : ∀ m i, p m i * Real.log (p m i / mix ω p i)
      = p m i * Real.log (p m i) - p m i * Real.log (mix ω p i) := by
    intro m i
    rw [Real.log_div (ne_of_gt (hp m i)) (ne_of_gt (hmixpos i))]
    ring
  have hswap : (∑ m, ω m * ∑ i, p m i * Real.log (mix ω p i))
      = ∑ i, mix ω p i * Real.log (mix ω p i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [← mul_assoc, mix]
    rw [Finset.sum_mul]
  have hB : (∑ m, ω m * entropy (p m))
      = -∑ m, ∑ i, ω m * (p m i * Real.log (p m i)) := by
    unfold entropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [mul_neg, Finset.mul_sum]
  have hC : (∑ m, ω m * klFin (p m) (mix ω p))
      = ∑ m, ∑ i, ω m * (p m i * Real.log (p m i))
        - ∑ m, ∑ i, ω m * (p m i * Real.log (mix ω p i)) := by
    unfold klFin
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hterm m i]
    ring
  rw [hB, hC]
  have hlast : (∑ m, ∑ i, ω m * (p m i * Real.log (mix ω p i)))
      = ∑ i, mix ω p i * Real.log (mix ω p i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [← mul_assoc, mix]
    rw [Finset.sum_mul]
  rw [hlast]
  unfold entropy
  ring


/-- **Dark knowledge is nonnegative**: the ensemble's entropy deficit is a mixture of
divergences with it. -/
theorem jsd_nonneg {M n : ℕ} (ω : Fin M → ℝ) (p : Fin M → Fin n → ℝ)
    (hω0 : ∀ m, 0 ≤ ω m) (hω1 : ∑ m, ω m = 1) (hp : ∀ m i, 0 < p m i)
    (hm : ∀ m, ∑ i, p m i = 1) :
    0 ≤ entropy (mix ω p) - ∑ m, ω m * entropy (p m) := by
  rw [jsd_identity ω p hω0 hω1 hp]
  refine Finset.sum_nonneg (fun m _ => ?_)
  exact mul_nonneg (hω0 m) (klFin_nonneg (fun i => hp m i) (fun i => mix_pos hω0 hω1 hp i)
    (hm m) (mix_mass hω1 hm))

/-! ## §3. A Pinsker-type total-variation bound -/

/-- Derivative of the Padé comparison function `log r − 2 (r − 1)/(r + 1)`. -/
theorem hasDerivAt_padeAux (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y - 2 * (y - 1) / (y + 1))
      ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hden : x + 1 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1))
      ((2 * (x + 1) - 2 * (x - 1) * 1) / (x + 1) ^ 2) x := by
    have hnum : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
    have hd : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const 1
    simpa only [Pi.div_apply] using hnum.div hd hden
  convert h1.sub h2 using 1
  field_simp
  ring

/-- **The logarithmic Padé bound** `log r ≥ 2 (r − 1)/(r + 1)` for `r ≥ 1`. -/
theorem log_ge_pade {r : ℝ} (hr : 1 ≤ r) : 2 * (r - 1) / (r + 1) ≤ Real.log r := by
  set f : ℝ → ℝ := fun y => Real.log y - 2 * (y - 1) / (y + 1) with hf
  have hcont : ContinuousOn f (Set.Ici 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine Real.continuousOn_log.mono ?_
      intro y hy
      have hy1 : (1 : ℝ) ≤ y := hy
      exact ne_of_gt (by linarith)
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro y hy
        have hy1 : (1 : ℝ) ≤ y := hy
        positivity
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 1)) := by
    intro y hy
    have hy1 : (1 : ℝ) < y := by simpa using hy
    exact (hasDerivAt_padeAux y (by linarith)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ y ∈ interior (Set.Ici 1), 0 ≤ deriv f y := by
    intro y hy
    have hy1 : (1 : ℝ) < y := by simpa using hy
    rw [(hasDerivAt_padeAux y (by linarith)).deriv]
    positivity
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff hderiv
  have h1 : f 1 ≤ f r := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  simp only [hf] at h1
  norm_num at h1
  linarith

/-- The pointwise Pinsker ingredient: `(p − q)²/(p + q) ≤ ½ (p − q) log (p/q)`. -/
theorem pade_term {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p - q) ^ 2 / (p + q) ≤ (p - q) * Real.log (p / q) / 2 := by
  have hpos : 0 < p + q := by linarith
  have hlog : Real.log (p / q) = Real.log p - Real.log q :=
    Real.log_div (ne_of_gt hp) (ne_of_gt hq)
  rcases lt_trichotomy q p with hlt | heq | hgt
  · have hr : 1 ≤ p / q := (le_div_iff₀ hq).2 (by linarith)
    have hpade := log_ge_pade hr
    have hrw : 2 * (p / q - 1) / (p / q + 1) = 2 * (p - q) / (p + q) := by
      field_simp
    rw [hrw, hlog] at hpade
    have hnn : 0 ≤ (p - q) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpade hnn
    have hlhs : (p - q) / 2 * (2 * (p - q) / (p + q)) = (p - q) ^ 2 / (p + q) := by
      field_simp
    have hrhs : (p - q) / 2 * (Real.log p - Real.log q)
        = (p - q) * Real.log (p / q) / 2 := by
      rw [hlog]
      ring
    rwa [hlhs, hrhs] at hmul
  · subst heq
    simp
  · have hr : 1 ≤ q / p := (le_div_iff₀ hp).2 (by linarith)
    have hpade := log_ge_pade hr
    have hrw : 2 * (q / p - 1) / (q / p + 1) = 2 * (q - p) / (p + q) := by
      field_simp
      ring
    rw [hrw, show Real.log (q / p) = Real.log q - Real.log p from
      Real.log_div (ne_of_gt hq) (ne_of_gt hp)] at hpade
    have hnn : 0 ≤ (q - p) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpade hnn
    have hlhs : (q - p) / 2 * (2 * (q - p) / (p + q)) = (p - q) ^ 2 / (p + q) := by
      field_simp
      ring
    have hrhs : (q - p) / 2 * (Real.log q - Real.log p)
        = (p - q) * Real.log (p / q) / 2 := by
      rw [hlog]
      ring
    rwa [hlhs, hrhs] at hmul

/-- Total variation on a finite alphabet. -/
noncomputable def tvFin {n : ℕ} (p q : Fin n → ℝ) : ℝ := (1 / 2) * ∑ i, |p i - q i|

/-- **The Pinsker-type total-variation bound**, in its symmetric form:
`TV(p,q)² ≤ (KL(p‖q) + KL(q‖p))/4`. -/
theorem tvFin_sq_le_kl {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    tvFin p q ^ 2 ≤ (klFin p q + klFin q p) / 4 := by
  have hsum : (∑ i, (p i - q i) * Real.log (p i / q i))
      = klFin p q + klFin q p := by
    have hterm : ∀ i, (p i - q i) * Real.log (p i / q i)
        = p i * Real.log (p i / q i) - q i * Real.log (p i / q i) := by
      intro i; ring
    have hrev : ∀ i, q i * Real.log (p i / q i) = -(q i * Real.log (q i / p i)) := by
      intro i
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i)),
        Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
    have hneg : (∑ i, q i * Real.log (p i / q i))
        = -∑ i, q i * Real.log (q i / p i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => hrev i)
    rw [hneg]
    unfold klFin
    ring
  have hterm : ∀ i, (p i - q i) ^ 2 / (p i + q i)
      ≤ (p i - q i) * Real.log (p i / q i) / 2 :=
    fun i => pade_term (hp i) (hq i)
  have hstep : (∑ i, (p i - q i) ^ 2 / (p i + q i))
      ≤ (klFin p q + klFin q p) / 2 := by
    have h1 : (∑ i, (p i - q i) ^ 2 / (p i + q i))
        ≤ ∑ i, (p i - q i) * Real.log (p i / q i) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
    rw [← Finset.sum_div, hsum] at h1
    linarith
  have hpsq : ∀ i, (0 : ℝ) < p i + q i := fun i => by linarith [hp i, hq i]
  have hcs : (∑ i, |p i - q i|) ^ 2
      ≤ (∑ i, (p i + q i)) * ∑ i, (p i - q i) ^ 2 / (p i + q i) := by
    have hmain := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun i => Real.sqrt (p i + q i)) (fun i => |p i - q i| / Real.sqrt (p i + q i))
    have hleft : (∑ i, Real.sqrt (p i + q i) * (|p i - q i| / Real.sqrt (p i + q i)))
        = ∑ i, |p i - q i| := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hs : Real.sqrt (p i + q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hpsq i))
      field_simp
    have hright1 : (∑ i, Real.sqrt (p i + q i) ^ 2) = ∑ i, (p i + q i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Real.sq_sqrt (le_of_lt (hpsq i))
    have hright2 : (∑ i, (|p i - q i| / Real.sqrt (p i + q i)) ^ 2)
        = ∑ i, (p i - q i) ^ 2 / (p i + q i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hs : Real.sqrt (p i + q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hpsq i))
      have hsq : Real.sqrt (p i + q i) ^ 2 = p i + q i := Real.sq_sqrt (le_of_lt (hpsq i))
      rw [div_pow, sq_abs, hsq]
    rwa [hleft, hright1, hright2] at hmain
  have hmass : (∑ i, (p i + q i)) = 2 := by
    rw [Finset.sum_add_distrib, hp1, hq1]
    norm_num
  have htv : tvFin p q ^ 2 = (1 / 4) * (∑ i, |p i - q i|) ^ 2 := by
    unfold tvFin
    ring
  have hkey : (∑ i, |p i - q i|) ^ 2 ≤ klFin p q + klFin q p := by
    nlinarith [hcs, hstep, hmass]
  rw [htv]
  nlinarith [hkey]

/-- The total-variation consequence used by distillation: `TV ≤ ½√(KL + KL_rev)`. -/
theorem tvFin_le_sqrt_kl {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    tvFin p q ≤ Real.sqrt ((klFin p q + klFin q p) / 4) := by
  have h := tvFin_sq_le_kl hp hq hp1 hq1
  have hnn : 0 ≤ tvFin p q := by
    unfold tvFin
    positivity
  calc tvFin p q = Real.sqrt (tvFin p q ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((klFin p q + klFin q p) / 4) := Real.sqrt_le_sqrt h

/-! ## §4. The squared-error ambiguity identity -/

/-- The ensemble mean of vector outputs. -/
noncomputable def meanVec {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ}
    (f : Fin M → E) : E :=
  (M : ℝ)⁻¹ • ∑ m, f m

/-- The ambiguity identity in the `set`-abbreviated form used for the algebra. -/
theorem sq_ambiguity_identity_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (hM : 0 < M) (f : Fin M → E) (y : E) :
    ‖(M : ℝ)⁻¹ • (∑ m, f m) - y‖ ^ 2
      = (M : ℝ)⁻¹ * (∑ m, ‖f m - y‖ ^ 2)
        - (M : ℝ)⁻¹ * (∑ m, ‖f m - (M : ℝ)⁻¹ • (∑ k, f k)‖ ^ 2) := by
  set fb : E := (M : ℝ)⁻¹ • (∑ k, f k) with hfb
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum : (∑ k, f k) = (M : ℝ) • fb := by
    rw [hfb, smul_smul, mul_inv_cancel₀ hMne, one_smul]
  have h1 : (∑ m, inner ℝ (f m) y) = (M : ℝ) * inner ℝ fb y := by
    rw [← sum_inner, hsum, real_inner_smul_left, mul_comm]
  have h2 : (∑ m, inner ℝ (f m) fb) = (M : ℝ) * ‖fb‖ ^ 2 := by
    rw [← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_comm]
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  field_simp
  ring

/-- **The exact squared-error ambiguity identity.**  In any real inner product space,
`‖f̄ − y‖² = M⁻¹ Σ_m ‖f_m − y‖² − M⁻¹ Σ_m ‖f_m − f̄‖²`. -/
theorem sq_ambiguity_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (hM : 0 < M) (f : Fin M → E) (y : E) :
    ‖meanVec f - y‖ ^ 2
      = (M : ℝ)⁻¹ * (∑ m, ‖f m - y‖ ^ 2)
        - (M : ℝ)⁻¹ * (∑ m, ‖f m - meanVec f‖ ^ 2) := by
  simpa [meanVec] using sq_ambiguity_identity_aux hM f y

/-- **Student triangle transfer**: the mean-output student is no worse than the mean member
error. -/
theorem student_triangle_transfer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (hM : 0 < M) (f : Fin M → E) (y : E) :
    ‖meanVec f - y‖ ≤ (M : ℝ)⁻¹ * ∑ m, ‖f m - y‖ := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsumy : (∑ m : Fin M, (f m - y)) = (∑ m, f m) - M • y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsub : meanVec f - y = (M : ℝ)⁻¹ • ∑ m, (f m - y) := by
    rw [hsumy, meanVec, smul_sub]
    have hc : (M : ℝ)⁻¹ • (M • y) = y := by
      rw [show M • y = (M : ℝ) • y from (Nat.cast_smul_eq_nsmul ℝ M y).symm]
      rw [smul_smul, inv_mul_cancel₀ hMne, one_smul]
    rw [hc]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- The `±v` member pair: its mean is zero. -/
theorem mean_plus_minus {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    meanVec (fun m : Fin 2 => if m = 0 then v else -v) = 0 := by
  unfold meanVec
  rw [Fin.sum_univ_two]
  norm_num

/-- **The mean-only variance collapse.**  The `±v` ensemble has zero mean — so a mean-matching
student has no error at `y = 0` — while its mean squared member error is `‖v‖²`. -/
theorem mean_only_collapse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    (2 : ℝ)⁻¹ * (‖v - (0 : E)‖ ^ 2 + ‖-v - (0 : E)‖ ^ 2) = ‖v‖ ^ 2 := by
  simp
  ring

end BookProof.MCMC.PosteriorDistillation
