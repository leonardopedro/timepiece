import BookProof.Qym.ChapterYangMillsWeightedSpectator
import BookProof.Sirk.ChapterSirkEndToEnd
import Mathlib.Analysis.Matrix.Spectrum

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

The final section drops the diagonal ansatz.  For a real inner product space,
an orthonormal packet family `U`, and the orthogonal projection onto the
gauge-velocity span `K`, `projectedGram K U` is the general `I - U^* P_A U`.
Its quadratic form is the squared distance to `K` (`projectedGram_quotient`),
its trace deficit is `∑ i, ‖P_A U i‖²`, and the first determinant test reads as
a lower bound on that quadratic form.  `projectedGram_diagonal` recovers
`chartGram` when the gauge projection acts diagonally.  The determinant volume
bound stays on the diagonal model: a general overlap needs its eigenvalues.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory
open scoped Matrix InnerProductSpace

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

theorem chartGram_trace {n : ℕ} (μ : Fin n → ℝ) :
    (chartGram μ).trace = ∑ i, (1 - μ i) :=
  by simp [chartGram, Matrix.trace, Matrix.diag_apply]

/-- The trace deficit of the chart's Gram matrix is the total removed length
`∑ i, μ i` — the second determinant test, read on the diagonal chart.  This is
`projectedGram_trace_eq`'s `∑ i, ‖P_A U i‖²` with `μ i = ‖P_A U i‖²`. -/
theorem chart_trace_deficit {n : ℕ} (μ : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - chartGram μ).trace = ∑ i, μ i := by
  rw [Matrix.trace_sub, chartGram_trace, Matrix.trace_one, Finset.sum_sub_distrib]
  simp

/-- `(√δ)^n = √(δ^n)` for `δ ≥ 0`, the arithmetic behind the eigenvalue-only bound. -/
theorem sqrt_pow_eq {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (Real.sqrt δ) ^ n = Real.sqrt (δ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_comm, ← Real.sqrt_mul hδ]
    congr 1
    ring

/-- Controlling only the lower eigenvalue loses the dimension: a lower bound
`δ ≤ 1 - μ i` on every column gives only `δ^{n/2} ≤ √det G`, not `δ`.  This is
the plan's arithmetic remark that the product can be as small as `δ^{n/2}`; the
total-deficit test `chart_conditional_volume` is what rules that decay out. -/
theorem chartVolume_ge_delta_rpow {n : ℕ} (μ : Fin n → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hlo : ∀ i, δ ≤ 1 - μ i) :
    δ ^ ((n : ℝ) / 2) ≤ chartVolume μ := by
  have hone : (∏ _i : Fin n, δ) = δ ^ n := by simp
  have hprod : δ ^ n ≤ ∏ i, (1 - μ i) := by
    rw [← hone]
    exact Finset.prod_le_prod (fun i _ => hδ) fun i _ => hlo i
  have hsqrt : Real.sqrt (δ ^ n) ≤ chartVolume μ := by
    rw [chartVolume, chartGram_det]
    exact Real.sqrt_le_sqrt hprod
  have hrpow : δ ^ ((n : ℝ) / 2) = Real.sqrt (δ ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast δ n, ← Real.rpow_mul hδ]
    congr 1
    ring
  rw [hrpow]
  exact hsqrt

/-- The chart Jacobian as a product: the factor `k` constant along the two selected
coordinates times the conditional density `ρ` of those coordinates.  This is the
factorization the determinant route asks for made explicit: the Jacobian is not
assumed constant, only its non-density factor is. -/
noncomputable def chartJacobian {Ω : Type*} (k : ℝ) (ρ : Ω → ℝ) : Ω → ℝ :=
  fun x => k * ρ x
theorem chartJacobian_apply {Ω : Type*} (k : ℝ) (ρ : Ω → ℝ) (x : Ω) :
    chartJacobian k ρ x = k * ρ x := rfl

/-- The constant factor divides out of every integral against the chart Jacobian,
which is the sense in which it is removed "before testing the variation". -/
theorem integral_chartJacobian_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℝ) (ρ w : Ω → ℝ) :
    (∫ x, chartJacobian k ρ x * w x ∂μ) = k * ∫ x, ρ x * w x ∂μ := by
  have hfun : (fun x => chartJacobian k ρ x * w x) = fun x => k * (ρ x * w x) := by
    funext x
    rw [chartJacobian_apply, mul_assoc]
  rw [hfun, integral_const_mul]

/-- The Jacobian's comparable bounds are the density's, scaled by the constant factor:
the factorization lets the density test run at either weight. -/
theorem chartJacobian_bounds {Ω : Type*} {k : ℝ} {ρ : Ω → ℝ} {a b : ℝ}
    (hk : 0 < k) (hρ : ∀ x, a ≤ ρ x ∧ ρ x ≤ b) (x : Ω) :
    k * a ≤ chartJacobian k ρ x ∧ chartJacobian k ρ x ≤ k * b := by
  rw [chartJacobian_apply]
  exact ⟨mul_le_mul_of_nonneg_left (hρ x).1 hk.le,
    mul_le_mul_of_nonneg_left (hρ x).2 hk.le⟩

/-- **The chart Jacobian factorization behind `chart_density_division`.**  When the
Jacobian is the chart's constant factor times the conditional density, the factor
divides out and the floor comparison holds at the Jacobian weight with the same floor
`a/b`: the constant cancels because both sides carry it. -/
theorem chart_jacobian_density_division {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ w E : Ω → ℝ) {a b k m : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hk : 0 < k) (hm : 0 ≤ m)
    (hρ : ∀ x, a ≤ ρ x ∧ ρ x ≤ b) (hw : ∀ x, 0 ≤ w x) (hE : ∀ x, 0 ≤ E x)
    (iw : Integrable w μ) (iE : Integrable E μ) (iρw : Integrable (fun x => ρ x * w x) μ)
    (iρE : Integrable (fun x => ρ x * E x) μ)
    (hflat : m * (∫ x, w x ∂μ) ≤ ∫ x, E x ∂μ) :
    (a / b * m) * (∫ x, chartJacobian k ρ x * w x ∂μ) ≤
      ∫ x, chartJacobian k ρ x * E x ∂μ := by
  have h := comparable_density_floor μ ρ w E ha hb hm hw hE hρ iw iE iρw iρE hflat
  rw [integral_chartJacobian_mul μ k ρ w, integral_chartJacobian_mul μ k ρ E]
  calc
    (a / b * m) * (k * ∫ x, ρ x * w x ∂μ) =
        k * ((a / b * m) * ∫ x, ρ x * w x ∂μ) := by ring
    _ ≤ k * ∫ x, ρ x * E x ∂μ := mul_le_mul_of_nonneg_left h hk.le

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

/-- The density loss of a transverse chart: the reciprocal of the conditional-volume
floor `exp(-L/(2(1-c)))` of `chart_conditional_volume`.  A bound proved in the reference
measure is multiplied by this factor when it is read in the chart's conditional measure. -/
noncomputable def chartDensityLoss (c L : ℝ) : ℝ := Real.exp (L / (2 * (1 - c)))

/-- The SIRK omitted-space budget of the QYM spectator chart.  `B` is the
reference-measure allocation of `sirk_error_le_budget` — transfer, tail, accumulated
solves and certified rounding — and the chart's density loss inflates it to the
conditional measure. -/
noncomputable def chartSirkBudget (c L B : ℝ) : ℝ := chartDensityLoss c L * B

/-- **The chart budget is the reference allocation divided by the volume floor.**  With
the two determinant tests of `chart_conditional_volume` the conditional volume absorbs
the density loss exactly: `B ≤ √det G · chartSirkBudget c L B`.  This is what it means
to price the chart's omitted space rather than assume it. -/
theorem chart_sirk_budget_spec {n : ℕ} (μ : Fin n → ℝ) {c L B : ℝ} (hc : c < 1)
    (hpos : ∀ i, 0 ≤ μ i) (hlo : ∀ i, μ i ≤ c) (htr : ∑ i, μ i ≤ L) (hB : 0 ≤ B) :
    B ≤ chartVolume μ * chartSirkBudget c L B := by
  have hδ : 0 < 1 - c := by linarith
  have hvol := (chart_conditional_volume μ hc hpos hlo htr).1
  have hone : Real.exp (-L / (2 * (1 - c))) * chartDensityLoss c L = 1 := by
    rw [chartDensityLoss, ← Real.exp_add]
    have hzero : -L / (2 * (1 - c)) + L / (2 * (1 - c)) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hnon : 0 ≤ chartDensityLoss c L * B := mul_nonneg (Real.exp_pos _).le hB
  rw [chartSirkBudget]
  calc
    B = (Real.exp (-L / (2 * (1 - c))) * chartDensityLoss c L) * B := by
      rw [hone, one_mul]
    _ = Real.exp (-L / (2 * (1 - c))) * (chartDensityLoss c L * B) := by ring
    _ ≤ chartVolume μ * (chartDensityLoss c L * B) :=
      mul_le_mul_of_nonneg_right hvol hnon

/-- The chart budget is monotone in the total deficit `L` and in the reference
allocation, so a bound uniform in the spatial cutoff passes to the chart: `M`, `N`, `K`
enter only through `B`, `c` and `L`. -/
theorem chartSirkBudget_mono {c L₁ L₂ B₁ B₂ : ℝ} (hc : c < 1)
    (hL : L₁ ≤ L₂) (hB : 0 ≤ B₁) (hBB : B₁ ≤ B₂) :
    chartSirkBudget c L₁ B₁ ≤ chartSirkBudget c L₂ B₂ := by
  have hδ : 0 < 2 * (1 - c) := by linarith
  have hle : chartDensityLoss c L₁ ≤ chartDensityLoss c L₂ := by
    rw [chartDensityLoss]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hL hδ.le)
  calc
    chartSirkBudget c L₁ B₁ = chartDensityLoss c L₁ * B₁ := rfl
    _ ≤ chartDensityLoss c L₂ * B₁ := mul_le_mul_of_nonneg_right hle hB
    _ ≤ chartDensityLoss c L₂ * B₂ :=
      mul_le_mul_of_nonneg_left hBB (Real.exp_pos _).le

section SirkAttached

open BookProof.ChapterSirkEndToEnd

/-- **The chart budget with the SIRK allocations attached.**  This is
`chartSirkBudget` at the concrete number `sirk_error_le_budget` bounds: transfer plus
tail plus solves plus rounding.  The chart's conditional volume covers the density
loss, and the volume is at most one, so the actual resolvent error is at most the
chart budget of that allocation. -/
theorem chart_sirk_error_le_budget {n : ℕ} (μ : Fin n → ℝ) {c L : ℝ} (hc : c < 1)
    (hpos : ∀ i, 0 ≤ μ i) (hlo : ∀ i, μ i ≤ c) (htr : ∑ i, μ i ≤ L)
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : F →L[ℂ] E) (H R : E →L[ℂ] E) (z : ℂ) (B Bhat : F →L[ℂ] F) (m : ℕ)
    (ε Fg : ℝ) (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖) (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hR : IsSelfAdjoint R) (hRright : (H - z • 1).comp R = ContinuousLinearMap.id ℂ E)
    (hBleft : B.comp (V.adjoint.comp ((H - z • 1).comp V)) =
      ContinuousLinearMap.id ℂ F)
    (hBhat : ‖B - Bhat‖ ≤ sirkSolveBudget m ε + Fg)
    (hball : 0 ≤ sirkTransferBudget V H R z B + sirkTailBudget V R
      + (sirkSolveBudget m ε + Fg)) :
    ‖R - sirkApprox V Bhat‖ ≤ chartSirkBudget c L
      (sirkTransferBudget V H R z B + sirkTailBudget V R
        + (sirkSolveBudget m ε + Fg)) := by
  have herr := sirk_error_le_budget V H R z B Bhat m ε Fg hVV hViso hVadj hR hRright
    hBleft hBhat
  have hBle := chart_sirk_budget_spec μ hc hpos hlo htr hball
  have hvol : chartVolume μ ≤ 1 := (chart_conditional_volume μ hc hpos hlo htr).2
  have hnon : 0 ≤ chartSirkBudget c L
      (sirkTransferBudget V H R z B + sirkTailBudget V R
        + (sirkSolveBudget m ε + Fg)) := by
    rw [chartSirkBudget, chartDensityLoss]
    exact mul_nonneg (Real.exp_pos _).le hball
  calc
    ‖R - sirkApprox V Bhat‖ ≤ sirkTransferBudget V H R z B + sirkTailBudget V R
        + (sirkSolveBudget m ε + Fg) := herr
    _ ≤ chartVolume μ * chartSirkBudget c L
        (sirkTransferBudget V H R z B + sirkTailBudget V R
          + (sirkSolveBudget m ε + Fg)) := hBle
    _ ≤ 1 * chartSirkBudget c L
        (sirkTransferBudget V H R z B + sirkTailBudget V R
          + (sirkSolveBudget m ε + Fg)) := mul_le_mul_of_nonneg_right hvol hnon
    _ = _ := one_mul _

end SirkAttached

/-! ## The general projected Gram matrix `I - U^* P_A U` -/

section ProjectedGram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The overlap matrix `U^* P_A U`: entry `(i,j)` is the ambient inner product of
packet column `i` with the gauge projection of column `j`. -/
noncomputable def gaugeOverlap {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ⟪U i, K.starProjection (U j)⟫_ℝ)

/-- The general projected Gram matrix `G = I - U^* P_A U` of a transverse chart.
The diagonal chart `chartGram` is the special case in which the gauge projection
acts diagonally on the packet columns. -/
noncomputable def projectedGram {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - gaugeOverlap K U

theorem projectedGram_apply {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (i j : Fin n) :
    projectedGram K U i j = (if i = j then 1 else 0) - ⟪U i, K.starProjection (U j)⟫_ℝ := by
  simp [projectedGram, gaugeOverlap, Matrix.one_apply]

/-- The overlap of one packet column with the projection of another is symmetric. -/
theorem inner_starProjection_comm (K : Submodule ℝ E) [K.HasOrthogonalProjection] (u v : E) :
    ⟪u, K.starProjection v⟫_ℝ = ⟪v, K.starProjection u⟫_ℝ := by
  rw [← real_inner_comm u (K.starProjection v)]
  exact Submodule.inner_starProjection_left_eq_right K v u

theorem gaugeOverlap_isHermitian {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : (gaugeOverlap K U).IsHermitian := by
  ext i j
  simp only [gaugeOverlap, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial]
  exact inner_starProjection_comm K (U j) (U i)

theorem projectedGram_isHermitian {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : (projectedGram K U).IsHermitian :=
  Matrix.isHermitian_one.sub (gaugeOverlap_isHermitian K U)

/-- The inner product with a star projection is the squared length of the projection. -/
theorem inner_starProjection_self (K : Submodule ℝ E) [K.HasOrthogonalProjection] (v : E) :
    ⟪v, K.starProjection v⟫_ℝ = ‖K.starProjection v‖^2 := by
  have hmem : K.starProjection v ∈ K := K.starProjection_apply_mem v
  have hidem : K.starProjection (K.starProjection v) = K.starProjection v :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  calc
    ⟪v, K.starProjection v⟫_ℝ = ⟪v, K.starProjection (K.starProjection v)⟫_ℝ := by rw [hidem]
    _ = ⟪K.starProjection v, K.starProjection v⟫_ℝ :=
      (Submodule.inner_starProjection_left_eq_right K v (K.starProjection v)).symm
    _ = ‖K.starProjection v‖^2 := real_inner_self_eq_norm_sq _

/-- The trace of `I - G = U^* P_A U` is the total squared length removed by the
gauge projection, `∑ i, ‖P_A U i‖²` — the second determinant test. -/
theorem gaugeOverlap_trace {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : (gaugeOverlap K U).trace = ∑ i, ‖K.starProjection (U i)‖^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, gaugeOverlap, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => inner_starProjection_self K (U i)

theorem projectedGram_trace_eq {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) :
    (1 - projectedGram K U).trace = ∑ i, ‖K.starProjection (U i)‖^2 := by
  rw [projectedGram, sub_sub_cancel]
  exact gaugeOverlap_trace K U

/-- The packet combination in the ambient space. -/
def packetCombination {n : ℕ} (U : Fin n → E) (q : Amplitudes n) : E :=
  ∑ i, q i • U i

theorem norm_packetCombination_sq {n : ℕ} (U : Fin n → E) (hU : Orthonormal ℝ U)
    (q : Amplitudes n) : ‖packetCombination U q‖^2 = ∑ i, (q i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold packetCombination
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp [orthonormal_iff_ite.mp hU, sq]

theorem dotProduct_self {n : ℕ} (q : Amplitudes n) : q ⬝ᵥ q = ∑ i, (q i)^2 := by
  simp [dotProduct, sq]

theorem inner_combination_starProjection {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (q : Amplitudes n) :
    ⟪packetCombination U q, K.starProjection (packetCombination U q)⟫_ℝ =
      ∑ i, ∑ j, q i * q j * ⟪U i, K.starProjection (U j)⟫_ℝ := by
  unfold packetCombination
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_starProjection_comm K (U j) (U i)]
  ring

theorem dotProduct_gaugeOverlap {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (q : Amplitudes n) :
    q ⬝ᵥ gaugeOverlap K U *ᵥ q =
      ⟪packetCombination U q, K.starProjection (packetCombination U q)⟫_ℝ := by
  rw [inner_combination_starProjection]
  simp only [dotProduct, Matrix.mulVec, gaugeOverlap, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The quadratic form of the general projected Gram matrix is the squared distance
from the packet combination to the gauge-velocity span. -/
theorem projectedGram_quadratic {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (hU : Orthonormal ℝ U) (q : Amplitudes n) :
    q ⬝ᵥ projectedGram K U *ᵥ q =
      ‖packetCombination U q - K.starProjection (packetCombination U q)‖^2 := by
  have hsplit : q ⬝ᵥ projectedGram K U *ᵥ q =
      q ⬝ᵥ q - q ⬝ᵥ gaugeOverlap K U *ᵥ q := by
    rw [projectedGram, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
  rw [hsplit, dotProduct_gaugeOverlap, inner_starProjection_self, dotProduct_self,
    norm_sub_sq_real, norm_packetCombination_sq U hU q, inner_starProjection_self]
  ring

/-- The same form is the square of the quotient distance to the gauge-velocity span. -/
theorem projectedGram_quotient {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (hU : Orthonormal ℝ U) (q : Amplitudes n) :
    q ⬝ᵥ projectedGram K U *ᵥ q =
      (⨅ x : K, ‖packetCombination U q - (x : E)‖)^2 := by
  rw [← Submodule.starProjection_minimal (U := K) (packetCombination U q)]
  exact projectedGram_quadratic K U hU q

/-- The first determinant test read on the general matrix: if the overlap form is
bounded by `1 - δ` on every amplitude vector, the projected Gram form is bounded
below by `δ`.  No spectral decomposition is used. -/
theorem projectedGram_quadratic_lower {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) {δ : ℝ}
    (hB : ∀ v : Amplitudes n, v ⬝ᵥ gaugeOverlap K U *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v))
    (q : Amplitudes n) : δ * (q ⬝ᵥ q) ≤ q ⬝ᵥ projectedGram K U *ᵥ q := by
  have hsplit : q ⬝ᵥ projectedGram K U *ᵥ q =
      q ⬝ᵥ q - q ⬝ᵥ gaugeOverlap K U *ᵥ q := by
    rw [projectedGram, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
  rw [hsplit]
  have := hB q
  linarith

/-- The diagonal chart is the special case in which the gauge projection acts
diagonally on the packet columns. -/
theorem projectedGram_diagonal {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (hU : Orthonormal ℝ U) (μ : Fin n → ℝ)
    (hdiag : ∀ i, K.starProjection (U i) = μ i • U i) :
    projectedGram K U = chartGram μ := by
  ext i j
  rw [projectedGram_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, hdiag, real_inner_smul_right, orthonormal_iff_ite.mp hU i i, if_pos rfl]
    simp [chartGram]
  · rw [if_neg h, hdiag, real_inner_smul_right, orthonormal_iff_ite.mp hU i j, if_neg h]
    simp [chartGram, h]

/-- **The diagonal-chart corollary.**  When the gauge projection acts diagonally on an
orthonormal packet family, `chart_trace_deficit` and `projectedGram_trace_eq` are the same
statement: the general trace deficit `∑ i, ‖P_A U i‖²` is the chart's removed length
`∑ i, μ i`, because `projectedGram K U = chartGram μ`. -/
theorem chart_trace_deficit_eq_projected {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (hU : Orthonormal ℝ U) (μ : Fin n → ℝ)
    (hdiag : ∀ i, K.starProjection (U i) = μ i • U i) :
    (1 - chartGram μ).trace = ∑ i, ‖K.starProjection (U i)‖^2 := by
  rw [← projectedGram_diagonal K U hU μ hdiag]
  exact projectedGram_trace_eq K U

/-- The same corollary as an identity between the two sums: on the diagonal chart the
removed length is the total squared projection length. -/
theorem chart_removed_length_eq_projected {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (hU : Orthonormal ℝ U) (μ : Fin n → ℝ)
    (hdiag : ∀ i, K.starProjection (U i) = μ i • U i) :
    ∑ i, μ i = ∑ i, ‖K.starProjection (U i)‖^2 := by
  rw [← chart_trace_deficit]
  exact chart_trace_deficit_eq_projected K U hU μ hdiag

/-- The conditional volume of a general transverse chart, as the square root of the
determinant of `I - U^* P_A U`. -/
noncomputable def projectedVolume {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : ℝ := Real.sqrt (projectedGram K U).det

theorem projectedVolume_nonneg {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : 0 ≤ projectedVolume K U := Real.sqrt_nonneg _

/-- On a chart whose gauge projection is diagonal in the packet basis, the general
conditional volume is the diagonal `chartVolume` of the plan's determinant test. -/
theorem projectedVolume_diagonal {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (hU : Orthonormal ℝ U) (μ : Fin n → ℝ)
    (hdiag : ∀ i, K.starProjection (U i) = μ i • U i) :
    projectedVolume K U = chartVolume μ := by
  rw [projectedVolume, projectedGram_diagonal K U hU μ hdiag, chartVolume]

/-- **The determinant of the general chart is the product of `1 - λ i` over the
eigenvalues of the gauge overlap.**  This is the general form of `chartGram_det`: the
diagonal chart has the `μ i` themselves as eigenvalues.  The route is the
characteristic polynomial, `det (1 - A) = A.charpoly.eval 1`, with the spectrum of
`A` as its linear factorization — no diagonal ansatz is used. -/
theorem projectedGram_det_eq_prod_eigenvalues {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) :
    (projectedGram K U).det =
      ∏ i, (1 - (gaugeOverlap_isHermitian K U).eigenvalues i) := by
  have hA := gaugeOverlap_isHermitian K U
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar (Fin n) (1 : ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, h]
  rw [projectedGram, hone, ← Matrix.eval_charpoly (gaugeOverlap K U) 1, hA.charpoly_eq,
    Polynomial.eval_prod]
  simp

/-- **The general conditional volume is the chart volume of the overlap's spectrum.**
The determinant estimate above divides out every trace of the diagonal ansatz: whatever
the gauge projection does to the packet columns, the conditional volume only depends on
the eigenvalues of `U^* P_A U`. -/
theorem projectedVolume_eq_chartVolume_eigenvalues {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) :
    projectedVolume K U =
      chartVolume (fun i => (gaugeOverlap_isHermitian K U).eigenvalues i) := by
  simp only [projectedVolume, chartVolume, projectedGram_det_eq_prod_eigenvalues, chartGram_det]

/-- **The general determinant estimate, read on the spectrum.**  The two determinant
tests of the plan — eigenvalue at most `c < 1`, total deficit at most `L` — give the
general chart the same uniform two-sided volume bound as the diagonal chart.  This is
`chart_conditional_volume` applied to the eigenvalues, so nothing is lost by working on
the diagonal model. -/
theorem projectedVolume_conditional {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) {c L : ℝ} (hc : c < 1)
    (hpos : ∀ i, 0 ≤ (gaugeOverlap_isHermitian K U).eigenvalues i)
    (hlo : ∀ i, (gaugeOverlap_isHermitian K U).eigenvalues i ≤ c)
    (htr : ∑ i, (gaugeOverlap_isHermitian K U).eigenvalues i ≤ L) :
    Real.exp (-L / (2 * (1 - c))) ≤ projectedVolume K U ∧ projectedVolume K U ≤ 1 := by
  rw [projectedVolume_eq_chartVolume_eigenvalues]
  exact chart_conditional_volume _ hc hpos hlo htr

/-- The eigenvalue-only lower bound of `chartVolume_ge_delta_rpow` carries over to the
general chart: a lower bound `δ ≤ 1 - λ i` alone gives only `δ^{n/2} ≤ √det G`, which
is why the total-deficit test is the one that rules out the decay. -/
theorem projectedVolume_ge_delta_rpow {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ i, δ ≤ 1 - (gaugeOverlap_isHermitian K U).eigenvalues i) :
    δ ^ ((n : ℝ) / 2) ≤ projectedVolume K U := by
  rw [projectedVolume_eq_chartVolume_eigenvalues]
  exact chartVolume_ge_delta_rpow _ hδ hlo

end ProjectedGram

end

end BookProof.YangMillsGaussDilation
