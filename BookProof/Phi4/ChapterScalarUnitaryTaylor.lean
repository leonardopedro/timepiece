import BookProof.Phi4.ChapterScalarSirkIntegration

/-!
# Unitary flow-symbol Taylor bounds

This module adds the first assembly pieces for `G-X1-1`: Cauchy coefficient
bounds for the unitary flow symbol `phi4_flowSymbol` on discs away from `0`,
together with measurability and a uniform bound for the finite Taylor
polynomial `phi4_unitaryTaylorSymbol`.
-/

namespace BookProof.Phi4

open MeasureTheory
open scoped ComplexOrder Topology

noncomputable section

/-- **Taylor coefficient bound for the unitary flow symbol** on any closed
disc in `ℂ \ {0}`. -/
theorem phi4_flowSymbol_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hRc : R < ‖c‖) (n : ℕ) :
    ‖iteratedDeriv n (phi4_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t * γ + t / (‖c‖ - R)) / R ^ n := by
  have hdist : 0 < ‖c‖ - R := by linarith
  have hne : ∀ z ∈ Metric.closedBall c R, z ≠ 0 := by
    intro z hz h0
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [h0] at hz'
    have hc : ‖c‖ ≤ R := by simpa using hz'
    linarith
  have hdiff : DifferentiableOn ℂ (phi4_flowSymbol t γ) (Metric.closedBall c R) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    unfold phi4_flowSymbol
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (t : ℂ) / w) z :=
      (differentiableAt_const _).div differentiableAt_id hz0
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (t * γ : ℂ) +
        Complex.I * (t : ℂ) / w) z :=
      (differentiableAt_const _).add hdiv
    exact h1.cexp.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.closedBall c R,
      ‖phi4_flowSymbol t γ z‖ ≤ Real.exp (t * γ + t / (‖c‖ - R)) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzn : ‖c‖ - R ≤ ‖z‖ := by
      have hc : ‖c‖ ≤ ‖z - c‖ + ‖z‖ := by
        calc ‖c‖ = ‖(c - z) + z‖ := by ring_nf
          _ ≤ ‖c - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - c‖ + ‖z‖ := by rw [norm_sub_rev]
      linarith
    have hznpos : 0 < ‖z‖ := lt_of_lt_of_le hdist hzn
    have hre : ((t * γ : ℂ) + Complex.I * (t : ℂ) / z).re =
        t * γ + t * (Complex.I / z).re := by
      have hsplit : Complex.I * (t : ℂ) / z = (t : ℂ) * (Complex.I / z) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hsplit, Complex.add_re, Complex.mul_re]
      simp [Complex.ofReal_re, Complex.ofReal_im]
    rw [phi4_flowSymbol, Complex.norm_exp, hre]
    have hre_le : (Complex.I / z).re ≤ 1 / ‖z‖ := by
      have h1 : (Complex.I / z).re ≤ |(Complex.I / z).re| := le_abs_self _
      have h2 : |(Complex.I / z).re| ≤ ‖Complex.I / z‖ := Complex.abs_re_le_norm _
      have h3 : ‖Complex.I / z‖ = 1 / ‖z‖ := by
        rw [norm_div, Complex.norm_I]
      linarith
    have h1 : t * (Complex.I / z).re ≤ t * (1 / ‖z‖) :=
      mul_le_mul_of_nonneg_left hre_le ht
    have h2 : 1 / ‖z‖ ≤ 1 / (‖c‖ - R) := one_div_le_one_div_of_le hdist hzn
    have h3 : t * (1 / ‖z‖) ≤ t * (1 / (‖c‖ - R)) :=
      mul_le_mul_of_nonneg_left h2 ht
    have h4 : t * (1 / (‖c‖ - R)) = t / (‖c‖ - R) := by ring
    exact Real.exp_le_exp.mpr (by linarith)
  exact cauchy_coeff_bound hR hdiff hbound n

/-- Measurability of the finite Taylor polynomial of the unitary flow symbol. -/
theorem phi4_unitaryTaylorSymbol_measurable (t γ A : ℝ) (N : ℕ) :
    Measurable (phi4_unitaryTaylorSymbol t γ A N) := by
  unfold phi4_unitaryTaylorSymbol
  apply Finset.measurable_sum
  intro n _
  apply measurable_const.mul
  have hz : Measurable fun E : ℝ => phi4_spectralPoint γ E :=
    phi4_spectralPoint_measurable γ
  exact (hz.add_const _).pow_const n

/-- Explicit uniform bound constant for `phi4_unitaryTaylorSymbol`. -/
noncomputable def phi4_unitaryTaylorConstant (t γ A : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    ‖iteratedDeriv n (phi4_flowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)‖ *
      (|A| + 1 / γ) ^ n

theorem phi4_unitaryTaylorConstant_nonneg {t γ A : ℝ} (hγ : 0 < γ) (N : ℕ) :
    0 ≤ phi4_unitaryTaylorConstant t γ A N := by
  unfold phi4_unitaryTaylorConstant
  refine Finset.sum_nonneg fun n _ => ?_
  exact mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) n)

/-- Uniform bound of `phi4_unitaryTaylorSymbol` on the real energy axis. -/
theorem phi4_unitaryTaylorSymbol_bound {t γ A : ℝ} (hγ : 0 < γ) (N : ℕ) (E : ℝ) :
    ‖phi4_unitaryTaylorSymbol t γ A N E‖ ≤ phi4_unitaryTaylorConstant t γ A N := by
  unfold phi4_unitaryTaylorSymbol phi4_unitaryTaylorConstant
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hz : ‖phi4_spectralPoint γ E + (A : ℂ)‖ ≤ |A| + 1 / γ := by
    calc ‖phi4_spectralPoint γ E + (A : ℂ)‖
        ≤ ‖phi4_spectralPoint γ E‖ + ‖(A : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / γ + |A| :=
        add_le_add (phi4_spectralPoint_bound hγ E) (le_of_eq (Complex.norm_real A))
      _ = |A| + 1 / γ := add_comm _ _
  exact pow_le_pow_left₀ (norm_nonneg _) hz n

lemma phi4_flowSymbol_diff_ball {t γ : ℝ} {c : ℂ} {R : ℝ} (hRc : R < ‖c‖) :
    DifferentiableOn ℂ (phi4_flowSymbol t γ) (Metric.ball c R) := by
  intro z hz
  have hz' : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hzn : ‖c‖ - R < ‖z‖ := by
    have hc : ‖c‖ ≤ ‖z - c‖ + ‖z‖ := by
      calc ‖c‖ = ‖(c - z) + z‖ := by ring_nf
        _ ≤ ‖c - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - c‖ + ‖z‖ := by rw [norm_sub_rev]
    linarith
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hzn
    linarith
  unfold phi4_flowSymbol
  have hdiv : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (t : ℂ) / w) z :=
    (differentiableAt_const _).div differentiableAt_id hz0
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (t * γ : ℂ) +
      Complex.I * (t : ℂ) / w) z :=
    (differentiableAt_const _).add hdiv
  exact h1.cexp.differentiableWithinAt

/-- **Compact-window Taylor coefficient bound for `phi4_flowSymbol`.** -/
theorem phi4_unitary_spectralPoint_window_taylor_bound (γ : ℝ) {t μ M : ℝ}
    (ht : 0 ≤ t) (hμ : 0 < μ) (hμM : μ ≤ M) :
    let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / μ ^ 3
    let R : ℝ := A - 1 / (2 * A * μ ^ 2)
    0 < R ∧ R < A ∧
      (∀ E : ℝ, μ ≤ E → E ≤ M →
        phi4_spectralPoint γ E ∈ Metric.ball (-(A : ℂ)) R) ∧
      (∀ n : ℕ, ‖iteratedDeriv n (phi4_flowSymbol t γ) (-(A : ℂ)) /
          (n.factorial : ℂ)‖ ≤ Real.exp (t * γ + t / (A - R)) / R ^ n) := by
  intro A R
  obtain ⟨hR, hRA, hcover⟩ := phi4_spectralPoint_window_disc γ hμ hμM
  refine ⟨hR, hRA, hcover, fun n => ?_⟩
  have hApos : 0 < A := lt_trans hR hRA
  have hnorm : ‖(-(A : ℂ))‖ = A := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
  have hRc : R < ‖(-(A : ℂ))‖ := by rw [hnorm]; exact hRA
  have h := phi4_flowSymbol_taylor_bound (t := t) (γ := γ) ht hR hRc n
  rwa [hnorm] at h

/-- **Compact-window Taylor remainder bound for the unitary flow symbol.** -/
theorem phi4_unitary_spectralPoint_window_taylor_remainder (γ : ℝ) {t μ M : ℝ}
    (ht : 0 ≤ t) (hμ : 0 < μ) (hμM : μ ≤ M) :
    let A : ℝ := (M ^ 2 + γ ^ 2 + 1) / μ ^ 3
    let R : ℝ := A - 1 / (2 * A * μ ^ 2)
    let R0 : ℝ := A - 1 / (2 * A * μ ^ 2) - 1 / (16 * A ^ 3 * μ ^ 4)
    ∀ E : ℝ, μ ≤ E → E ≤ M → ∀ N : ℕ,
      ‖phi4_flowSymbol t γ (phi4_spectralPoint γ E) -
        ∑ n ∈ Finset.range N,
          (iteratedDeriv n (phi4_flowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)) *
            (phi4_spectralPoint γ E + (A : ℂ)) ^ n‖
        ≤ Real.exp (t * γ + t / (A - R)) * (R0 / R) ^ N / (1 - R0 / R) := by
  intro A R R0 E hEμ hEM N
  have hApos : 0 < A := by
    have hnum : 0 < M ^ 2 + γ ^ 2 + 1 := by
      nlinarith [sq_nonneg γ, sq_nonneg M]
    exact div_pos hnum (pow_pos hμ 3)
  obtain ⟨hR0pos, hR0ltR, hcover⟩ :=
    phi4_spectralPoint_window_inner_radius γ hμ hμM
  have hRpos : 0 < R := lt_trans hR0pos hR0ltR
  have hRA : R < A := by
    dsimp [R]
    have hq : 0 < 1 / (2 * A * μ ^ 2) := by positivity
    linarith
  have hnorm : ‖(-(A : ℂ))‖ = A := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
  have hRc : R < ‖(-(A : ℂ))‖ := by rw [hnorm]; exact hRA
  have hdiff : DifferentiableOn ℂ (phi4_flowSymbol t γ) (Metric.ball (-(A : ℂ)) R) :=
    phi4_flowSymbol_diff_ball hRc
  have ha : ∀ n : ℕ,
      ‖iteratedDeriv n (phi4_flowSymbol t γ) (-(A : ℂ)) / (n.factorial : ℂ)‖ ≤
        Real.exp (t * γ + t / (A - R)) / R ^ n := by
    intro n
    have h := phi4_flowSymbol_taylor_bound (t := t) (γ := γ) ht hRpos hRc n
    rwa [hnorm] at h
  have hz : ‖phi4_spectralPoint γ E - (-(A : ℂ))‖ ≤ R0 := by
    have h := hcover E hEμ hEM
    simpa [A, R0] using h
  have hrem := analytic_taylor_remainder_le hRpos hR0pos.le hR0ltR
    (Real.exp_nonneg (t * γ + t / (A - R))) hdiff ha (phi4_spectralPoint γ E) hz N
  simpa [A, R0] using hrem

end

end BookProof.Phi4
