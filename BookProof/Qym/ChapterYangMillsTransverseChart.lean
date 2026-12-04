import BookProof.Qym.ChapterYangMillsWeightedSpectator

/-! # The transverse chart and its conditional volume

A finite chart of the two-mode plane, after quotienting by the full local gauge
group.  Whitening the ambient packet metric makes the ambient packet columns
orthonormal, and diagonalizing the overlap `U^* P_A U` of the gauge projection
leaves the horizontal Gram matrix `G = 1 - diag μ`, where `μ i` is the squared
ambient length the gauge projection removes from column `i`.

The two determinant tests of the plan are `μ i ≤ c < 1` on every column and
`∑ i, μ i ≤ L` on the total removed length.  Read on the diagonal chart they
give the lower eigenvalue `1 - c` and the total eigenvalue deficit `L`, hence
the conditional volume `√det G`, uniformly in the cutoff.

The chart Jacobian is a factor constant along the two selected coordinates, so
it divides out of the conditional density before the floor test.  What is left
is the identification of the conditional volume with the physical measure and
the transverse chart's absolute kinetic form; those stay the open order, stated
here as the boundary rather than claimed.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory
open scoped Matrix

noncomputable section

/-- The finite-cutoff horizontal Gram matrix of a transverse chart.  The chart is
whitened in the ambient packet metric and diagonalized on the gauge overlap, so
entry `i` is `1 - μ i`, the squared ambient length the gauge projection keeps. -/
def chartGram {n : ℕ} (μ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => 1 - μ i

theorem chartGram_isHermitian {n : ℕ} (μ : Fin n → ℝ) :
    (chartGram μ).IsHermitian :=
  Matrix.isHermitian_diagonal _

theorem chartGram_det {n : ℕ} (μ : Fin n → ℝ) :
    (chartGram μ).det = ∏ i, (1 - μ i) :=
  Matrix.det_diagonal

/-- The conditional volume of the chart, as the square root of the determinant
of its horizontal Gram matrix. -/
def chartVolume {n : ℕ} (μ : Fin n → ℝ) : ℝ := Real.sqrt (chartGram μ).det

theorem chartVolume_nonneg {n : ℕ} (μ : Fin n → ℝ) : 0 ≤ chartVolume μ :=
  Real.sqrt_nonneg _

/-- The chart's absolute kinetic form: the conditional volume times the weighted
kinetic energy of the two selected coordinate directions. -/
def chartKinetic {n : ℕ} (μ : Fin n → ℝ) (α β : ℝ) (q₁ q₂ u : Plane → ℝ) : ℝ :=
  chartVolume μ * (α * driftEnergy (1, 0) q₁ u + β * driftEnergy (0, 1) q₂ u)

theorem chartKinetic_nonneg {n : ℕ} (μ : Fin n → ℝ) {α β : ℝ}
    (q₁ q₂ u : Plane → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ chartKinetic μ α β q₁ q₂ u :=
  mul_nonneg (chartVolume_nonneg μ)
    (add_nonneg (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hβ (integral_nonneg fun _ => sq_nonneg _)))

/-- A lower eigenvalue and the total deficit bound on the chart's Gram matrix
follow from the two determinant tests. -/
theorem chart_lower_eigenvalue {n : ℕ} (μ : Fin n → ℝ) {c : ℝ}
    (hlo : ∀ i, μ i ≤ c) : ∀ i, 1 - c ≤ 1 - μ i :=
  fun i => by linarith only [hlo i]

/-- The conditional volume of the transverse chart, uniformly in the cutoff:
with `μ i ≤ c < 1` and `∑ μ i ≤ L`, the volume lies between
`exp(-L/(2(1-c)))` and one.  Both fits are the determinant tests of the plan. -/
theorem chart_volume_bounds {n : ℕ} (μ : Fin n → ℝ) {δ L : ℝ} (hδ : 0 < δ)
    (hlo : ∀ i, δ ≤ 1 - μ i) (hhi : ∀ i, 1 - μ i ≤ 1) (htr : ∑ i, μ i ≤ L) :
    Real.exp (-L / (2 * δ)) ≤ chartVolume μ ∧ chartVolume μ ≤ 1 := by
  have hp (i : Fin n) : 0 < 1 - μ i := hδ.trans_le (hlo i)
  have hdet : (chartGram μ).det = ∏ i, (1 - μ i) := chartGram_det μ
  have hdetpos : 0 < (chartGram μ).det := by
    rw [hdet]
    exact Finset.prod_pos fun i _ => hp i
  have hl (i : Fin n) : -((1 - (1 - μ i)) / δ) ≤ Real.log (1 - μ i) := by
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr (hhi i)) hδ (hlo i)
    calc
      -((1 - (1 - μ i)) / δ) ≤ -((1 - (1 - μ i)) / (1 - μ i)) := neg_le_neg h
      _ = 1 - (1 - μ i)⁻¹ := by field_simp [(hp i).ne']; ring
      _ ≤ Real.log (1 - μ i) := Real.one_sub_inv_le_log_of_pos (hp i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_neg_distrib, ← Finset.sum_div] at hsum
  have htrace : ∑ i, (1 - (1 - μ i)) ≤ L := by
    rw [Finset.sum_congr rfl fun i _ => by ring]
    exact htr
  have hvol := Real.sqrt_pos.2 hdetpos
  constructor
  · unfold chartVolume
    rw [← Real.log_le_log_iff (Real.exp_pos _) hvol, Real.log_exp,
      Real.log_sqrt hdetpos.le, hdet, Real.log_prod (fun i _ => (hp i).ne')]
    have h := div_le_div_of_nonneg_right htrace hδ.le
    linarith only [hsum, h, show -L / (2 * δ) = -(L / δ) / 2 by ring]
  · rw [chartVolume, hdet]
    have hprod : ∏ i, (1 - μ i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => (hp i).le) fun i _ => hhi i
    simpa using Real.sqrt_le_sqrt hprod

/-- The two determinant tests of the plan, read on the diagonal chart.  Test one
bounds every column overlap by `c < 1`, test two bounds the total overlap by
`L`; together they give the conditional volume bound of the chart, uniformly in
the cutoff. -/
theorem chart_conditional_volume {n : ℕ} (μ : Fin n → ℝ) {c L : ℝ} (hc : c < 1)
    (hpos : ∀ i, 0 ≤ μ i) (hlo : ∀ i, μ i ≤ c) (htr : ∑ i, μ i ≤ L) :
    Real.exp (-L / (2 * (1 - c))) ≤ chartVolume μ ∧ chartVolume μ ≤ 1 := by
  have hδ : 0 < 1 - c := by linarith
  refine chart_volume_bounds μ hδ (fun i => by linarith only [hlo i]) ?_ htr
  intro i
  linarith only [hpos i]

/-- The chart Jacobian is a factor constant along the two selected coordinates.
Dividing it out of the conditional density leaves the floor comparison of
`comparable_density_floor` unchanged. -/
theorem chart_density_division {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ K w E : Ω → ℝ) {a b k m : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hk : 0 < k)
    (hm : 0 ≤ m) (hK : ∀ x, K x = k) (hρ : ∀ x, a ≤ ρ x ∧ ρ x ≤ b)
    (hw : ∀ x, 0 ≤ w x) (hE : ∀ x, 0 ≤ E x)
    (iw : Integrable w μ) (iE : Integrable E μ) (iρw : Integrable (fun x => ρ x * w x) μ)
    (iρE : Integrable (fun x => ρ x * E x) μ)
    (hflat : m * (∫ x, w x ∂μ) ≤ ∫ x, E x ∂μ) :
    (a / b * m) * (∫ x, K x * (ρ x * w x) ∂μ) ≤
      ∫ x, K x * (ρ x * E x) ∂μ := by
  have h := comparable_density_floor μ ρ w E ha hb hm hw hE hρ iw iE iρw iρE hflat
  have hkw : (∫ x, K x * (ρ x * w x) ∂μ) = k * ∫ x, ρ x * w x ∂μ := by
    simp_rw [hK]
    rw [integral_const_mul]
  have hke : (∫ x, K x * (ρ x * E x) ∂μ) = k * ∫ x, ρ x * E x ∂μ := by
    simp_rw [hK]
    rw [integral_const_mul]
  rw [hkw, hke]
  calc
    (a / b * m) * (k * ∫ x, ρ x * w x ∂μ) =
        k * ((a / b * m) * ∫ x, ρ x * w x ∂μ) := by ring
    _ ≤ k * (∫ x, ρ x * E x ∂μ) := mul_le_mul_of_nonneg_left h hk.le
    _ = _ := by ring

end

end BookProof.YangMillsGaussDilation
