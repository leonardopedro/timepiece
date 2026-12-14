import BookProof.Qym.ChapterYangMillsWeightedSpectator
import BookProof.Sirk.ChapterSirkEndToEnd
import BookProof.Sirk.ChapterSirkCrtPrecision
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
`chartGram` when the gauge projection acts diagonally.

The determinant volume bound is read on the spectrum: the eigenvalues are
nonnegative because the overlap form is a squared norm, and bounded by `1 - δ`
by evaluating the first test at each eigenvalue's own eigenvector, so the
two-sided volume bound follows from the quadratic-form test and the trace
debt without eigenvalue hypotheses.  `projectedMeasure` then turns the volume
factor into a measure on the packet coordinates and inherits the two-sided
bound as a measure sandwich.

The last four sections address the parts of that order that are finite
-dimensional.  The
*kinetic* side is `weightedKineticEnergy` and the chart's `chartKinetic` as
that energy times the conditional volume, with the two-sided comparison to the
weighted energy and its general-chart form `projectedKinetic` inheriting the
volume sandwich.  The *covariance* side is invariance of the volume factor and
the measure under an ambient linear isometry (`projectedMeasure_map_isometry`)
and under an orthogonal re-framing of the packet family
(`projectedMeasure_reframe`), which is what makes the density a function of the
plane rather than of the frame.  The *Grassmannian* side is
`IsGrassmannSlice`: an orbit-saturated slice has overlap `1`, so its frame
measure vanishes (`projectedMeasure_of_grassmann`), while the transverse
directions — what survives the quotient — carry the reference Lebesgue measure
exactly (`projectedMeasure_of_mem_orthogonal`), which is
`grassmannSlice_quotient_measure`.  Finally the *concrete* side is the tilt
chart of `TiltSpace`: a gauge subspace spanned by one standard copy and packet
columns tilted into it by `t`, where the quadratic-form test is computed rather
than assumed (`tilt_quadratic_test`, `tilt_volume_bounds`).

The physical-quotient identification on a general slice is still not claimed:
the Grassmannian result is the orbit-saturated case, and uniqueness of the
invariant measure on a homogeneous space is quoted, not formalized.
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

open BookProof.SirkCrtPrecision in
/-- **The chart budget with explicit CRT matrix quantization attached.** Combines the
chart's conditional volume bound with `sirk_error_le_budget_crt`, pricing CRT rounding `m / S`
inside `chartSirkBudget c L`. -/
theorem chart_sirk_error_le_budget_crt {n : ℕ} (μ : Fin n → ℝ) {c L : ℝ} (hc : c < 1)
    (hpos : ∀ i, 0 ≤ μ i) (hlo : ∀ i, μ i ≤ c) (htr : ∑ i, μ i ≤ L)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {k m : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] E) (H R : E →L[ℂ] E) (z : ℂ)
    (B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (Bmat : Matrix (Fin m) (Fin m) ℂ) (ε : ℝ)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hViso : ∀ x, ‖V x‖ = ‖x‖) (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hR : IsSelfAdjoint R) (hRright : (H - z • 1).comp R = ContinuousLinearMap.id ℂ E)
    (hBleft : B.comp (V.adjoint.comp ((H - z • 1).comp V)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hBhat : ‖B - matToCLM Bmat‖ ≤ sirkSolveBudget m ε)
    (hre : ∀ i j, 2 * (S : ℝ) * |(Bmat i j).re| + 1 < (sys.modulus : ℝ))
    (him : ∀ i j, 2 * (S : ℝ) * |(Bmat i j).im| + 1 < (sys.modulus : ℝ))
    (hball : 0 ≤ sirkTransferBudget V H R z B + sirkTailBudget V R
      + (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ))) :
    ‖R - sirkApprox V (matToCLM (crtQuantMatrix sys S Bmat))‖ ≤ chartSirkBudget c L
      (sirkTransferBudget V H R z B + sirkTailBudget V R
        + (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ))) := by
  have herr := sirk_error_le_budget_crt sys hS V H R z B Bmat ε
    hVV hViso hVadj hR hRright hBleft hBhat hre him
  have hBle := chart_sirk_budget_spec μ hc hpos hlo htr hball
  have hvol : chartVolume μ ≤ 1 := (chart_conditional_volume μ hc hpos hlo htr).2
  have hnon : 0 ≤ chartSirkBudget c L
      (sirkTransferBudget V H R z B + sirkTailBudget V R
        + (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ))) := by
    rw [chartSirkBudget, chartDensityLoss]
    exact mul_nonneg (Real.exp_pos _).le hball
  calc
    ‖R - sirkApprox V (matToCLM (crtQuantMatrix sys S Bmat))‖
        ≤ sirkTransferBudget V H R z B + sirkTailBudget V R
          + (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ)) := herr
    _ ≤ chartVolume μ * chartSirkBudget c L
        (sirkTransferBudget V H R z B + sirkTailBudget V R
          + (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ))) := hBle
    _ ≤ 1 * chartSirkBudget c L
        (sirkTransferBudget V H R z B + sirkTailBudget V R
          + (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ))) := mul_le_mul_of_nonneg_right hvol hnon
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

/-! ## The eigenvalue bounds of the overlap, read off the quadratic form -/

/-- The quadratic form of the gauge overlap is a squared ambient length, so it is
nonnegative with no hypothesis on the packet family. -/
theorem gaugeOverlap_quadratic_nonneg {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (q : Amplitudes n) :
    0 ≤ q ⬝ᵥ gaugeOverlap K U *ᵥ q := by
  rw [dotProduct_gaugeOverlap, inner_starProjection_self]
  exact sq_nonneg _

/-- An eigenvalue of a Hermitian matrix is the quadratic form on its own unit
eigenvector. -/
theorem gaugeOverlap_eigenvalues_eq_eigenvector_form {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (i : Fin n) :
    (gaugeOverlap_isHermitian K U).eigenvalues i =
      ((gaugeOverlap_isHermitian K U).eigenvectorBasis i).ofLp ⬝ᵥ
        gaugeOverlap K U *ᵥ
          ((gaugeOverlap_isHermitian K U).eigenvectorBasis i).ofLp := by
  rw [Matrix.IsHermitian.eigenvalues_eq]
  simp

/-- The eigenvectors of the overlap are unit vectors in the packet coordinates. -/
theorem gaugeOverlap_eigenvector_dotProduct {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (i : Fin n) :
    ((gaugeOverlap_isHermitian K U).eigenvectorBasis i).ofLp ⬝ᵥ
      ((gaugeOverlap_isHermitian K U).eigenvectorBasis i).ofLp = 1 := by
  have horth := orthonormal_iff_ite.mp
    (gaugeOverlap_isHermitian K U).eigenvectorBasis.orthonormal i i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simpa using horth

/-- **The eigenvalues of the overlap are nonnegative**, because the overlap form is
`‖P_A V‖²` (`dotProduct_gaugeOverlap`) — no spectral hypothesis is needed for this
half of `δ ≤ λ`. -/
theorem gaugeOverlap_eigenvalues_nonneg {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (i : Fin n) :
    0 ≤ (gaugeOverlap_isHermitian K U).eigenvalues i := by
  rw [gaugeOverlap_eigenvalues_eq_eigenvector_form]
  exact gaugeOverlap_quadratic_nonneg K U _

/-- **The first determinant test passes to the spectrum.**  If the overlap form is at
most `(1 - δ)` times the packet quadratic form, then every eigenvalue is at most
`1 - δ`; the test vector is the eigenvalue's own eigenvector, so this is the min–max
step in its one-vector form rather than a variational argument. -/
theorem gaugeOverlap_eigenvalues_le_of_quadratic {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) {δ : ℝ}
    (hB : ∀ v : Amplitudes n, v ⬝ᵥ gaugeOverlap K U *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v))
    (i : Fin n) :
    (gaugeOverlap_isHermitian K U).eigenvalues i ≤ 1 - δ := by
  rw [gaugeOverlap_eigenvalues_eq_eigenvector_form]
  have h := hB ((gaugeOverlap_isHermitian K U).eigenvectorBasis i).ofLp
  rwa [gaugeOverlap_eigenvector_dotProduct K U i, mul_one] at h

/-- The overlap eigenvalues never exceed one: on an orthonormal packet family the
projected Gram form is a squared distance (`projectedGram_quadratic`), so the overlap
form is bounded by the packet form. -/
theorem gaugeOverlap_eigenvalues_le_one {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (hU : Orthonormal ℝ U) (i : Fin n) :
    (gaugeOverlap_isHermitian K U).eigenvalues i ≤ 1 := by
  have hB : ∀ v : Amplitudes n,
      v ⬝ᵥ gaugeOverlap K U *ᵥ v ≤ (1 - 0) * (v ⬝ᵥ v) := by
    intro v
    have hsplit : v ⬝ᵥ projectedGram K U *ᵥ v =
        v ⬝ᵥ v - v ⬝ᵥ gaugeOverlap K U *ᵥ v := by
      rw [projectedGram, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
    have hnon : 0 ≤ v ⬝ᵥ projectedGram K U *ᵥ v := by
      rw [projectedGram_quadratic K U hU v]
      exact sq_nonneg _
    rw [hsplit] at hnon
    linarith
  simpa using gaugeOverlap_eigenvalues_le_of_quadratic K U hB i

/-- **The two determinant tests, derived from the quadratic form.**  The first test is
the hypothesis `hB` on the overlap form (the quadratic-form reading of
`projectedGram_quadratic_lower`); the second is the total removed length `∑ ‖P_A U i‖²`.
Both eigenvalue hypotheses of `projectedVolume_conditional` are now conclusions:
nonnegativity from `gaugeOverlap_quadratic_nonneg`, the upper bound
`λ i ≤ 1 - δ` from `gaugeOverlap_eigenvalues_le_of_quadratic`, and the total deficit
from the trace identity `gaugeOverlap_trace`. -/
theorem projectedVolume_conditional_of_quadratic {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) {δ L : ℝ} (hδ : 0 < δ)
    (hB : ∀ v : Amplitudes n, v ⬝ᵥ gaugeOverlap K U *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v))
    (htr : ∑ i, ‖K.starProjection (U i)‖^2 ≤ L) :
    Real.exp (-L / (2 * δ)) ≤ projectedVolume K U ∧ projectedVolume K U ≤ 1 := by
  have hA := gaugeOverlap_isHermitian K U
  have htr' : ∑ i, hA.eigenvalues i ≤ L := by
    have hsum : (gaugeOverlap K U).trace = ∑ i, hA.eigenvalues i := by
      simpa using Matrix.IsHermitian.trace_eq_sum_eigenvalues hA
    rw [← hsum, gaugeOverlap_trace]
    exact htr
  have hres := projectedVolume_conditional K U (c := 1 - δ) (by linarith)
    (fun i => gaugeOverlap_eigenvalues_nonneg K U i)
    (fun i => gaugeOverlap_eigenvalues_le_of_quadratic K U hB i) htr'
  simpa [show (2 : ℝ) * (1 - (1 - δ)) = 2 * δ by ring] using hres

/-! ## The quotient measure induced by the chart -/

/-- **The chart's quotient measure.**  Pulling the packet-coordinate Lebesgue measure
back through a transverse chart whose Gram matrix is `G` multiplies it by the volume
factor `√det G = projectedVolume K U`.  This is the measure the chart induces on the
packet coordinates; identifying those coordinates with the physical gauge quotient is
the remaining extra input, so the definition makes the volume factor the density and
leaves the identification out. -/
noncomputable def projectedMeasure {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : Measure (Amplitudes n) :=
  volume.withDensity (fun _ => ENNReal.ofReal (projectedVolume K U))

/-- The quotient measure is a density against the packet-coordinate measure. -/
theorem projectedMeasure_absolutelyContinuous {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) : projectedMeasure K U ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- The mass the quotient measure gives a coordinate set is the volume factor times the
ambient volume of that set. -/
theorem projectedMeasure_apply {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) {s : Set (Amplitudes n)} (hs : MeasurableSet s) :
    projectedMeasure K U s = ENNReal.ofReal (projectedVolume K U) * volume s := by
  rw [projectedMeasure, withDensity_apply _ hs, lintegral_const, Measure.restrict_apply_univ]

/-- **The quotient measure is sandwiched by the reference measure.**  A two-sided bound
`a ≤ √det G ≤ 1` on the volume factor becomes a two-sided inequality of measures:
`a · volume ≤ projectedMeasure ≤ volume`.  The upper side is the reason the chart can
only shrink the reference allocation; the lower side is the same floor the SIRK budget
is priced by. -/
theorem projectedMeasure_bounds {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) {a : ℝ} (ha : a ≤ projectedVolume K U)
    (hb : projectedVolume K U ≤ 1) :
    volume.withDensity (fun _ => ENNReal.ofReal a) ≤ projectedMeasure K U ∧
      projectedMeasure K U ≤ volume := by
  refine ⟨?_, ?_⟩
  · rw [projectedMeasure]
    exact withDensity_mono (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal ha)
  · calc projectedMeasure K U
        = volume.withDensity (fun _ => ENNReal.ofReal (projectedVolume K U)) := rfl
      _ ≤ volume.withDensity 1 := withDensity_mono
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_le_one.2 hb)
      _ = volume := withDensity_one

/-- **The quotient measure from the quadratic-form test.**  Composing
`projectedVolume_conditional_of_quadratic` with `projectedMeasure_bounds`: if the overlap
form is at most `(1 - δ)‖q‖²` and the total removed length is at most `L`, the quotient
measure is at least `e^{-L/(2δ)}` times the packet-coordinate measure and at most it. -/
theorem projectedMeasure_bounds_of_quadratic {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) {δ L : ℝ} (hδ : 0 < δ)
    (hB : ∀ v : Amplitudes n, v ⬝ᵥ gaugeOverlap K U *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v))
    (htr : ∑ i, ‖K.starProjection (U i)‖^2 ≤ L) :
    volume.withDensity (fun _ => ENNReal.ofReal (Real.exp (-L / (2 * δ)))) ≤
        projectedMeasure K U ∧
      projectedMeasure K U ≤ volume := by
  obtain ⟨hlo, hhi⟩ := projectedVolume_conditional_of_quadratic K U hδ hB htr
  exact projectedMeasure_bounds K U hlo hhi

end ProjectedGram

/-! ## The kinetic form of the chart -/

/-- The weighted kinetic energy of the two selected coordinate directions: the
quantity the chart's absolute kinetic form multiplies by its conditional volume. -/
def weightedKineticEnergy (α β : ℝ) (q₁ q₂ u : Plane → ℝ) : ℝ :=
  α * driftEnergy (1, 0) q₁ u + β * driftEnergy (0, 1) q₂ u

theorem weightedKineticEnergy_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (q₁ q₂ u : Plane → ℝ) : 0 ≤ weightedKineticEnergy α β q₁ q₂ u :=
  add_nonneg (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg hβ (integral_nonneg fun _ => sq_nonneg _))

theorem chartKinetic_eq_mul {n : ℕ} (μ : Fin n → ℝ) (α β : ℝ) (q₁ q₂ u : Plane → ℝ) :
    chartKinetic μ α β q₁ q₂ u = chartVolume μ * weightedKineticEnergy α β q₁ q₂ u := rfl

theorem chartKinetic_le_weighted {n : ℕ} (μ : Fin n → ℝ) (α β : ℝ) (q₁ q₂ u : Plane → ℝ)
    (hvol : chartVolume μ ≤ 1) (hen : 0 ≤ weightedKineticEnergy α β q₁ q₂ u) :
    chartKinetic μ α β q₁ q₂ u ≤ weightedKineticEnergy α β q₁ q₂ u := by
  rw [chartKinetic_eq_mul]
  simpa using mul_le_of_le_one_left hen hvol

theorem chartKinetic_bounds {n : ℕ} (μ : Fin n → ℝ) (α β : ℝ) (q₁ q₂ u : Plane → ℝ)
    {a : ℝ} (ha : a ≤ chartVolume μ) (hvol : chartVolume μ ≤ 1)
    (hen : 0 ≤ weightedKineticEnergy α β q₁ q₂ u) :
    a * weightedKineticEnergy α β q₁ q₂ u ≤ chartKinetic μ α β q₁ q₂ u ∧
      chartKinetic μ α β q₁ q₂ u ≤ weightedKineticEnergy α β q₁ q₂ u := by
  refine ⟨?_, chartKinetic_le_weighted μ α β q₁ q₂ u hvol hen⟩
  rw [chartKinetic_eq_mul]
  exact mul_le_mul_of_nonneg_right ha hen

/-! ## The kinetic form of the general chart -/

section ProjectedKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The general chart's absolute kinetic form: the conditional volume of
`I - U^* P_A U` times the weighted kinetic energy. -/
noncomputable def projectedKinetic {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (α β : ℝ) (q₁ q₂ u : Plane → ℝ) : ℝ :=
  projectedVolume K U * weightedKineticEnergy α β q₁ q₂ u

theorem projectedKinetic_nonneg {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (q₁ q₂ u : Plane → ℝ) :
    0 ≤ projectedKinetic K U α β q₁ q₂ u :=
  mul_nonneg (projectedVolume_nonneg K U) (weightedKineticEnergy_nonneg hα hβ q₁ q₂ u)

theorem projectedKinetic_bounds {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (α β : ℝ) (q₁ q₂ u : Plane → ℝ) {a : ℝ}
    (ha : a ≤ projectedVolume K U) (hvol : projectedVolume K U ≤ 1)
    (hen : 0 ≤ weightedKineticEnergy α β q₁ q₂ u) :
    a * weightedKineticEnergy α β q₁ q₂ u ≤ projectedKinetic K U α β q₁ q₂ u ∧
      projectedKinetic K U α β q₁ q₂ u ≤ weightedKineticEnergy α β q₁ q₂ u := by
  refine ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right ha hen
  · exact mul_le_of_le_one_left hen hvol

theorem projectedKinetic_bounds_of_quadratic {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) {δ L : ℝ} (hδ : 0 < δ)
    (hB : ∀ v : Amplitudes n, v ⬝ᵥ gaugeOverlap K U *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v))
    (htr : ∑ i, ‖K.starProjection (U i)‖ ^ 2 ≤ L) (α β : ℝ) (q₁ q₂ u : Plane → ℝ)
    (hen : 0 ≤ weightedKineticEnergy α β q₁ q₂ u) :
    Real.exp (-L / (2 * δ)) * weightedKineticEnergy α β q₁ q₂ u ≤
        projectedKinetic K U α β q₁ q₂ u ∧
      projectedKinetic K U α β q₁ q₂ u ≤ weightedKineticEnergy α β q₁ q₂ u := by
  obtain ⟨hlo, hhi⟩ := projectedVolume_conditional_of_quadratic K U hδ hB htr
  exact projectedKinetic_bounds K U α β q₁ q₂ u hlo hhi hen

end ProjectedKinetic

/-! ## Isometry covariance of the chart measure -/

section IsometryCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

theorem gaugeOverlap_map_isometry {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (f : E →ₗᵢ[ℝ] E') [(K.map f.toLinearMap).HasOrthogonalProjection] (U : Fin n → E) :
    gaugeOverlap (K.map f.toLinearMap) (fun i => f (U i)) = gaugeOverlap K U := by
  ext i j
  simp only [gaugeOverlap, Matrix.of_apply]
  rw [← f.map_starProjection K (U j)]
  exact f.inner_map_map _ _

theorem projectedGram_map_isometry {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (f : E →ₗᵢ[ℝ] E') [(K.map f.toLinearMap).HasOrthogonalProjection] (U : Fin n → E) :
    projectedGram (K.map f.toLinearMap) (fun i => f (U i)) = projectedGram K U := by
  rw [projectedGram, projectedGram, gaugeOverlap_map_isometry K f U]

theorem projectedVolume_map_isometry {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (f : E →ₗᵢ[ℝ] E')
    [(K.map f.toLinearMap).HasOrthogonalProjection] (U : Fin n → E) :
    projectedVolume (K.map f.toLinearMap) (fun i => f (U i)) = projectedVolume K U := by
  rw [projectedVolume, projectedVolume, projectedGram_map_isometry K f U]

theorem projectedMeasure_map_isometry {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (f : E →ₗᵢ[ℝ] E')
    [(K.map f.toLinearMap).HasOrthogonalProjection] (U : Fin n → E) :
    projectedMeasure (K.map f.toLinearMap) (fun i => f (U i)) = projectedMeasure K U := by
  rw [projectedMeasure, projectedMeasure, projectedVolume_map_isometry K f U]

end IsometryCovariance

/-! ## Re-framing the packet family -/

section Reframe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A packet family re-framed by a matrix `O`: column `i` of the new frame is the
combination of the old columns with the coefficients in column `i` of `O`. -/
noncomputable def reframe {n : ℕ} (U : Fin n → E) (O : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → E :=
  fun i => ∑ j, O j i • U j

theorem reframe_apply {n : ℕ} (U : Fin n → E) (O : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    reframe U O i = ∑ j, O j i • U j := rfl

theorem gaugeOverlap_reframe {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (O : Matrix (Fin n) (Fin n) ℝ) :
    gaugeOverlap K (reframe U O) = Oᵀ * gaugeOverlap K U * O := by
  ext i i'
  simp only [gaugeOverlap, Matrix.of_apply, reframe]
  rw [map_sum]
  simp only [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem projectedGram_reframe {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    projectedGram K (reframe U O) = Oᵀ * projectedGram K U * O := by
  rw [projectedGram, gaugeOverlap_reframe, projectedGram]
  calc (1 : Matrix (Fin n) (Fin n) ℝ) - Oᵀ * gaugeOverlap K U * O
      = Oᵀ * O - Oᵀ * gaugeOverlap K U * O := by rw [← hO]
    _ = Oᵀ * (1 - gaugeOverlap K U) * O := by
        rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]

theorem projectedVolume_reframe {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    projectedVolume K (reframe U O) = projectedVolume K U := by
  have hdet : O.det * O.det = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_one] at h
    rwa [Matrix.det_transpose] at h
  rw [projectedVolume, projectedVolume, projectedGram_reframe K U O hO]
  congr 1
  calc (Oᵀ * projectedGram K U * O).det
      = O.det * (projectedGram K U).det * O.det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    _ = (O.det * O.det) * (projectedGram K U).det := by ring
    _ = (projectedGram K U).det := by rw [hdet, one_mul]

theorem projectedMeasure_reframe {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    projectedMeasure K (reframe U O) = projectedMeasure K U := by
  rw [projectedMeasure, projectedMeasure, projectedVolume_reframe K U O hO]

end Reframe

/-! ## The Grassmannian-type slice -/

section GrassmannSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orbit-saturated Grassmannian-type slice: every packet column is already a
gauge direction, so the whole frame lies in the gauge subspace and the residual
group acts on it through the Grassmannian of its `k`-planes. -/
def IsGrassmannSlice {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : Prop :=
  ∀ i, K.starProjection (U i) = U i

theorem isGrassmannSlice_iff {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) : IsGrassmannSlice K U ↔ ∀ i, U i ∈ K := by
  simp [IsGrassmannSlice, Submodule.starProjection_eq_self_iff]

theorem gaugeOverlap_of_grassmann {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (hU : Orthonormal ℝ U) (h : IsGrassmannSlice K U) :
    gaugeOverlap K U = 1 := by
  ext i j
  rw [gaugeOverlap, Matrix.of_apply, h j, Matrix.one_apply]
  exact orthonormal_iff_ite.mp hU i j

theorem projectedGram_of_grassmann {n : ℕ} (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (U : Fin n → E) (hU : Orthonormal ℝ U) (h : IsGrassmannSlice K U) :
    projectedGram K U = 0 := by
  rw [projectedGram, gaugeOverlap_of_grassmann K U hU h, sub_self]

theorem projectedVolume_of_grassmann {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (hU : Orthonormal ℝ U)
    (h : IsGrassmannSlice K U) (hn : Nonempty (Fin n)) : projectedVolume K U = 0 := by
  have h0 : (projectedGram K U).det = 0 := by
    rw [projectedGram_of_grassmann K U hU h]
    exact Matrix.det_zero hn
  rw [projectedVolume, h0, Real.sqrt_zero]

theorem projectedMeasure_of_grassmann {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (hU : Orthonormal ℝ U)
    (h : IsGrassmannSlice K U) (hn : Nonempty (Fin n)) : projectedMeasure K U = 0 := by
  rw [projectedMeasure, projectedVolume_of_grassmann K U hU h hn]
  simp

theorem gaugeOverlap_of_mem_orthogonal {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (h : ∀ i, U i ∈ Kᗮ) :
    gaugeOverlap K U = 0 := by
  ext i j
  rw [gaugeOverlap, Matrix.of_apply, Matrix.zero_apply]
  exact (Submodule.mem_orthogonal' K (U i)).mp (h i) (K.starProjection (U j))
    (K.starProjection_apply_mem (U j))

theorem projectedGram_of_mem_orthogonal {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (h : ∀ i, U i ∈ Kᗮ) :
    projectedGram K U = 1 := by
  rw [projectedGram, gaugeOverlap_of_mem_orthogonal K U h, sub_zero]

theorem projectedVolume_of_mem_orthogonal {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (h : ∀ i, U i ∈ Kᗮ) :
    projectedVolume K U = 1 := by
  rw [projectedVolume, projectedGram_of_mem_orthogonal K U h, Matrix.det_one, Real.sqrt_one]

theorem projectedMeasure_of_mem_orthogonal {n : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (h : ∀ i, U i ∈ Kᗮ) :
    projectedMeasure K U = volume := by
  rw [projectedMeasure, projectedVolume_of_mem_orthogonal K U h]
  simp

/-- **On a Grassmannian-type slice the chart's quotient measure is the physical one.**
The frame measure vanishes — the slice is orbit-saturated, so every packet column is a
gauge direction — while the transverse directions, the ones that survive the quotient,
carry the reference Lebesgue measure with no density correction at all. -/
theorem grassmannSlice_quotient_measure {n m : ℕ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (U : Fin n → E) (V : Fin m → E) (hU : Orthonormal ℝ U)
    (h : IsGrassmannSlice K U) (hn : Nonempty (Fin n)) (hV : ∀ i, V i ∈ Kᗮ) :
    projectedMeasure K U = 0 ∧ projectedMeasure K V = volume :=
  ⟨projectedMeasure_of_grassmann K U hU h hn,
    projectedMeasure_of_mem_orthogonal K V hV⟩

end GrassmannSlice

/-! ## A concrete finite chart -/

section ConcreteChart

/-- The concrete chart's ambient space: the packet coordinates plus a gauge copy. -/
abbrev TiltSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 2)

/-- The gauge subspace of the concrete chart, spanned by the second standard copy. -/
def gaugeSpan (n : ℕ) : Submodule ℝ (TiltSpace n) :=
  Submodule.span ℝ (Set.range fun i : Fin n => EuclideanSpace.single (i, 1) (1 : ℝ))

/-- The tilted packet column: the `i`-th standard packet direction tilted by `t` into
its own gauge direction. -/
def tilt (n : ℕ) (t : ℝ) (i : Fin n) : TiltSpace n :=
  Real.sqrt (1 - t ^ 2) • EuclideanSpace.single (i, 0) (1 : ℝ)
    + t • EuclideanSpace.single (i, 1) (1 : ℝ)

theorem starProjection_single_gauge (n : ℕ) (i : Fin n) :
    (gaugeSpan n).starProjection (EuclideanSpace.single (i, 1) (1 : ℝ))
      = EuclideanSpace.single (i, 1) (1 : ℝ) :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, rfl⟩)

theorem single_normal_mem_orthogonal (n : ℕ) (i : Fin n) :
    EuclideanSpace.single (i, 0) (1 : ℝ) ∈ (gaugeSpan n)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro w hw
  refine Submodule.span_induction
    (p := fun x _ => ⟪EuclideanSpace.single (i, 0) (1 : ℝ), x⟫_ℝ = 0) ?_ ?_ ?_ ?_ hw
  · rintro x ⟨j, rfl⟩
    simp [EuclideanSpace.inner_single_left]
  · simp
  · intro x y _ _ hx hy
    simp [inner_add_right, hx, hy]
  · intro a x _ hx
    simp [inner_smul_right, hx]

theorem starProjection_single_normal (n : ℕ) (i : Fin n) :
    (gaugeSpan n).starProjection (EuclideanSpace.single (i, 0) (1 : ℝ)) = 0 := by
  have hmem := single_normal_mem_orthogonal n i
  have h := Submodule.starProjection_orthogonal_val (K := gaugeSpan n)
    (EuclideanSpace.single (i, 0) (1 : ℝ))
  rw [Submodule.starProjection_eq_self_iff.mpr hmem] at h
  exact sub_eq_self.mp h.symm

theorem starProjection_tilt (n : ℕ) (t : ℝ) (i : Fin n) :
    (gaugeSpan n).starProjection (tilt n t i) = t • EuclideanSpace.single (i, 1) (1 : ℝ) := by
  simp [tilt, starProjection_single_gauge, starProjection_single_normal]

theorem inner_tilt_single (n : ℕ) (t : ℝ) (i j : Fin n) :
    ⟪tilt n t i, EuclideanSpace.single (j, 1) (1 : ℝ)⟫_ℝ = if i = j then t else 0 := by
  rw [tilt]
  simp only [inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  by_cases h : i = j <;> simp [h]

theorem gaugeOverlap_tilt (n : ℕ) (t : ℝ) :
    gaugeOverlap (gaugeSpan n) (tilt n t) = Matrix.diagonal (fun _ : Fin n => t ^ 2) := by
  ext i j
  rw [gaugeOverlap, Matrix.of_apply, starProjection_tilt, real_inner_smul_right,
    inner_tilt_single, Matrix.diagonal_apply]
  split_ifs <;> ring

theorem tilt_overlap_form (n : ℕ) (t : ℝ) (v : Amplitudes n) :
    v ⬝ᵥ gaugeOverlap (gaugeSpan n) (tilt n t) *ᵥ v = t ^ 2 * (v ⬝ᵥ v) := by
  rw [gaugeOverlap_tilt]
  have hmv : (Matrix.diagonal (fun _ : Fin n => t ^ 2) *ᵥ v) =
      fun i => t ^ 2 * v i := by
    funext i
    rw [Matrix.mulVec_diagonal]
  rw [hmv, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tilt_trace (n : ℕ) (t : ℝ) :
    ∑ i, ‖(gaugeSpan n).starProjection (tilt n t i)‖ ^ 2 = (n : ℝ) * t ^ 2 := by
  have hterm : ∀ i : Fin n, ‖(gaugeSpan n).starProjection (tilt n t i)‖ ^ 2 = t ^ 2 := by
    intro i
    rw [starProjection_tilt, norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs,
      norm_one, mul_one, sq_abs]
  simp [hterm, Finset.card_univ, nsmul_eq_mul]

theorem projectedGram_tilt (n : ℕ) (t : ℝ) :
    projectedGram (gaugeSpan n) (tilt n t) = chartGram (fun _ : Fin n => t ^ 2) := by
  ext i j
  rw [projectedGram, gaugeOverlap_tilt, chartGram]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]

theorem projectedVolume_tilt (n : ℕ) (t : ℝ) :
    projectedVolume (gaugeSpan n) (tilt n t) = Real.sqrt ((1 - t ^ 2) ^ n) := by
  rw [projectedVolume, projectedGram_tilt]
  congr 1
  rw [chartGram_det]
  simp

theorem tilt_quadratic_test (n : ℕ) (t : ℝ) :
    ∀ v : Amplitudes n,
      v ⬝ᵥ gaugeOverlap (gaugeSpan n) (tilt n t) *ᵥ v ≤ (1 - (1 - t ^ 2)) * (v ⬝ᵥ v) := by
  intro v
  rw [tilt_overlap_form]
  have h : (1 : ℝ) - (1 - t ^ 2) = t ^ 2 := by ring
  rw [h]

theorem tilt_volume_bounds (n : ℕ) {t : ℝ} (ht : t ^ 2 < 1) :
    Real.exp (-((n : ℝ) * t ^ 2) / (2 * (1 - t ^ 2))) ≤
        projectedVolume (gaugeSpan n) (tilt n t) ∧
      projectedVolume (gaugeSpan n) (tilt n t) ≤ 1 := by
  have hδ : 0 < 1 - t ^ 2 := by linarith
  exact projectedVolume_conditional_of_quadratic (gaugeSpan n) (tilt n t) hδ
    (tilt_quadratic_test n t) (le_of_eq (tilt_trace n t))

theorem tilt_projectedMeasure_bounds (n : ℕ) {t : ℝ} (ht : t ^ 2 < 1) :
    volume.withDensity (fun _ : Amplitudes n =>
        ENNReal.ofReal (Real.exp (-((n : ℝ) * t ^ 2) / (2 * (1 - t ^ 2))))) ≤
        projectedMeasure (gaugeSpan n) (tilt n t) ∧
      projectedMeasure (gaugeSpan n) (tilt n t) ≤ volume :=
  projectedMeasure_bounds_of_quadratic (gaugeSpan n) (tilt n t) (by linarith)
    (tilt_quadratic_test n t) (le_of_eq (tilt_trace n t))

end ConcreteChart

/-! ## The multi-mode tilt slice -/

section TiltFamily

/-- The general diagonal gauge slice: mode `i` is tilted by its own angle `θ i` into its
own gauge direction, so the slice carries one independent parameter per mode.  The
common tilt `tilt n t` is the special case `θ i = arcsin t`. -/
def tiltFamily (n : ℕ) (θ : Fin n → ℝ) (i : Fin n) : TiltSpace n :=
  Real.cos (θ i) • EuclideanSpace.single (i, 0) (1 : ℝ)
    + Real.sin (θ i) • EuclideanSpace.single (i, 1) (1 : ℝ)

theorem starProjection_tiltFamily (n : ℕ) (θ : Fin n → ℝ) (i : Fin n) :
    (gaugeSpan n).starProjection (tiltFamily n θ i) =
      Real.sin (θ i) • EuclideanSpace.single (i, 1) (1 : ℝ) := by
  simp [tiltFamily, starProjection_single_gauge, starProjection_single_normal]

theorem inner_tiltFamily_single (n : ℕ) (θ : Fin n → ℝ) (i j : Fin n) :
    ⟪tiltFamily n θ i, EuclideanSpace.single (j, 1) (1 : ℝ)⟫_ℝ =
      if i = j then Real.sin (θ i) else 0 := by
  rw [tiltFamily]
  simp only [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  by_cases h : i = j <;> simp [h]

/-- The overlap stays diagonal with one entry per mode, `sin² θ i`. -/
theorem gaugeOverlap_tiltFamily (n : ℕ) (θ : Fin n → ℝ) :
    gaugeOverlap (gaugeSpan n) (tiltFamily n θ) =
      Matrix.diagonal (fun i : Fin n => Real.sin (θ i) ^ 2) := by
  ext i j
  rw [gaugeOverlap, Matrix.of_apply, starProjection_tiltFamily, real_inner_smul_right,
    inner_tiltFamily_single, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    ring
  · ring

theorem tiltFamily_overlap_form (n : ℕ) (θ : Fin n → ℝ) (v : Amplitudes n) :
    v ⬝ᵥ gaugeOverlap (gaugeSpan n) (tiltFamily n θ) *ᵥ v =
      ∑ i, Real.sin (θ i) ^ 2 * v i ^ 2 := by
  have hmv : (Matrix.diagonal (fun i : Fin n => Real.sin (θ i) ^ 2) *ᵥ v) =
      fun i => Real.sin (θ i) ^ 2 * v i := by
    funext i
    rw [Matrix.mulVec_diagonal]
  rw [gaugeOverlap_tiltFamily, hmv, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem tiltFamily_trace (n : ℕ) (θ : Fin n → ℝ) :
    ∑ i, ‖(gaugeSpan n).starProjection (tiltFamily n θ i)‖ ^ 2 =
      ∑ i, Real.sin (θ i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starProjection_tiltFamily, norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs,
    norm_one, mul_one, sq_abs]

theorem projectedGram_tiltFamily (n : ℕ) (θ : Fin n → ℝ) :
    projectedGram (gaugeSpan n) (tiltFamily n θ) =
      chartGram (fun i : Fin n => Real.sin (θ i) ^ 2) := by
  ext i j
  rw [projectedGram, gaugeOverlap_tiltFamily, chartGram]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]

theorem projectedVolume_tiltFamily (n : ℕ) (θ : Fin n → ℝ) :
    projectedVolume (gaugeSpan n) (tiltFamily n θ) =
      Real.sqrt (∏ i, (1 - Real.sin (θ i) ^ 2)) := by
  rw [projectedVolume, projectedGram_tiltFamily, chartGram_det]

/-- The volume factor of the multi-mode slice is the product of the cosines: the mutual
tilts do not interact, so the slice's Jacobian factorizes mode by mode. -/
theorem projectedVolume_tiltFamily_eq_prod_abs_cos (n : ℕ) (θ : Fin n → ℝ) :
    projectedVolume (gaugeSpan n) (tiltFamily n θ) =
      ∏ i, |Real.cos (θ i)| := by
  rw [projectedVolume_tiltFamily]
  have hsq : ∀ i : Fin n, 1 - Real.sin (θ i) ^ 2 = Real.cos (θ i) ^ 2 := by
    intro i
    have h := Real.sin_sq_add_cos_sq (θ i)
    linarith
  simp only [hsq]
  rw [Real.sqrt_prod Finset.univ (fun i _ => sq_nonneg (Real.cos (θ i)))]
  simp [Real.sqrt_sq_eq_abs]

/-- **The quadratic-form test on the whole slice.**  A uniform margin `sin² θ i ≤ 1 - δ`
over the modes is exactly the first determinant test for the multi-mode chart: the overlap
form is at most `(1 - δ)` times the packet form. -/
theorem tiltFamily_quadratic_test (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ}
    (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    ∀ v : Amplitudes n,
      v ⬝ᵥ gaugeOverlap (gaugeSpan n) (tiltFamily n θ) *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v) := by
  intro v
  rw [tiltFamily_overlap_form, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa [sq] using mul_le_mul_of_nonneg_right (hθ i) (sq_nonneg (v i))

/-- The determinant and trace tests give the slice's volume sandwich at the actual
total removed length `∑ sin² θ i`. -/
theorem tiltFamily_volume_bounds (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    Real.exp (-(∑ i, Real.sin (θ i) ^ 2) / (2 * δ)) ≤
        projectedVolume (gaugeSpan n) (tiltFamily n θ) ∧
      projectedVolume (gaugeSpan n) (tiltFamily n θ) ≤ 1 :=
  projectedVolume_conditional_of_quadratic (gaugeSpan n) (tiltFamily n θ) hδ
    (tiltFamily_quadratic_test n θ hθ) (le_of_eq (tiltFamily_trace n θ))

/-- **Uniform volume floor over the whole slice.**  Each mode carries at most `1 - δ` of
removed length, so the total is at most `n (1 - δ)`: the volume factor can never fall below
`exp (-(n (1 - δ)) / (2 δ))`, whatever the individual tilts are.  This is the slice-level
form of the chart's floor, and it is uniform in `θ`. -/
theorem tiltFamily_volume_uniform (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    Real.exp (-((n : ℝ) * (1 - δ)) / (2 * δ)) ≤
        projectedVolume (gaugeSpan n) (tiltFamily n θ) ∧
      projectedVolume (gaugeSpan n) (tiltFamily n θ) ≤ 1 := by
  refine ⟨?_, (tiltFamily_volume_bounds n θ hδ hθ).2⟩
  have hcard : ∑ i, Real.sin (θ i) ^ 2 ≤ (n : ℝ) * (1 - δ) := by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
      (fun i => Real.sin (θ i) ^ 2) (1 - δ) (fun i _ => hθ i)
    simpa [Finset.card_univ, nsmul_eq_mul] using h
  have hmono : Real.exp (-((n : ℝ) * (1 - δ)) / (2 * δ)) ≤
      Real.exp (-(∑ i, Real.sin (θ i) ^ 2) / (2 * δ)) := by
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg hcard) (by linarith)
  exact le_trans hmono (tiltFamily_volume_bounds n θ hδ hθ).1

/-- The quotient measure of the multi-mode slice, sandwiched at the slice's own total
removed length. -/
theorem tiltFamily_measure_bounds (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    volume.withDensity (fun _ : Amplitudes n =>
        ENNReal.ofReal (Real.exp (-(∑ i, Real.sin (θ i) ^ 2) / (2 * δ)))) ≤
        projectedMeasure (gaugeSpan n) (tiltFamily n θ) ∧
      projectedMeasure (gaugeSpan n) (tiltFamily n θ) ≤ volume :=
  projectedMeasure_bounds_of_quadratic (gaugeSpan n) (tiltFamily n θ) hδ
    (tiltFamily_quadratic_test n θ hθ) (le_of_eq (tiltFamily_trace n θ))

/-- **The quotient measure's uniform floor.**  The same measure sandwich, with the mode
count replacing the tilt profile: on the whole `δ`-margin slice the chart's measure is
never thinner than `e^{-n(1-δ)/(2δ)}` times the packet-coordinate measure. -/
theorem tiltFamily_measure_uniform (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    volume.withDensity (fun _ : Amplitudes n =>
        ENNReal.ofReal (Real.exp (-((n : ℝ) * (1 - δ)) / (2 * δ)))) ≤
        projectedMeasure (gaugeSpan n) (tiltFamily n θ) ∧
      projectedMeasure (gaugeSpan n) (tiltFamily n θ) ≤ volume :=
  projectedMeasure_bounds (gaugeSpan n) (tiltFamily n θ)
    (tiltFamily_volume_uniform n θ hδ hθ).1 (tiltFamily_volume_uniform n θ hδ hθ).2

/-- The common tilt chart is the multi-mode slice at a constant angle, `θ i = arcsin t`:
the one-parameter chart is not a separate model. -/
theorem tilt_eq_tiltFamily_arcsin (n : ℕ) {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    tilt n t = tiltFamily n (fun _ : Fin n => Real.arcsin t) := by
  funext i
  simp [tilt, tiltFamily, Real.sin_arcsin h1 h2, Real.cos_arcsin]

/-! ## The joint spectrum of the slice and its exact volume floor -/

section TiltSpectrum

/-- **The joint spectrum of the multi-mode tilt slice.**  The overlap is diagonal with
entry `sin² θ i`, so its characteristic polynomial is the product of one linear factor per
mode: the spectrum is exactly `{sin² θ i}`, with the mode index as multiplicity. -/
theorem tiltFamily_charpoly (n : ℕ) (θ : Fin n → ℝ) :
    (gaugeOverlap (gaugeSpan n) (tiltFamily n θ)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (Real.sin (θ i) ^ 2)) := by
  rw [gaugeOverlap_tiltFamily, Matrix.charpoly_diagonal]

/-- **The exact volume floor of the tilt slice.**  Every spectral factor is
`|cos θ i| = √(1 - sin² θ i) ≥ √δ` on the `δ`-margin slice, so the volume factor is at
least `(√δ) ^ n`.  This is the slice's own floor: it uses the whole spectrum rather than
only the trace, so it replaces the exponential bound `exp(-n(1-δ)/(2δ))`. -/
theorem tiltFamily_volume_ge_sqrt_pow (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ} (_hδ : 0 < δ)
    (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    Real.sqrt δ ^ n ≤ projectedVolume (gaugeSpan n) (tiltFamily n θ) := by
  rw [projectedVolume_tiltFamily_eq_prod_abs_cos]
  have hcos : ∀ i : Fin n, Real.sqrt δ ≤ |Real.cos (θ i)| := by
    intro i
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h := Real.sin_sq_add_cos_sq (θ i)
    linarith [hθ i]
  calc Real.sqrt δ ^ n = ∏ _i : Fin n, Real.sqrt δ := by
        simp [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, |Real.cos (θ i)| :=
        Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg δ) (fun i _ => hcos i)

end TiltSpectrum

/-! ## The `√δ` floor dominates the exponential floor -/

section ExpFloor

/-- The arithmetic comparison behind the two floors: for every `δ > 0` and every mode
count `n`, `exp (-n (1 - δ) / (2 δ)) ≤ (√δ) ^ n`.  The proof takes logarithms; the
only input is `log δ ≥ (δ - 1) / δ`, i.e. `log x ≤ x - 1` at `x = 1 / δ`. -/
theorem exp_neg_le_sqrt_pow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Real.exp (-((n : ℝ) * (1 - δ)) / (2 * δ)) ≤ Real.sqrt δ ^ n := by
  have hlog : (δ - 1) / δ ≤ Real.log δ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
    rw [Real.log_inv] at h
    have h' : (δ - 1) / δ = 1 - δ⁻¹ := by
      field_simp
    rw [h']
    linarith
  have hkey : -((n : ℝ) * (1 - δ)) / (2 * δ) ≤ (n : ℝ) * Real.log δ / 2 := by
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    have heq : -((n : ℝ) * (1 - δ)) / (2 * δ) = ((n : ℝ) / 2) * ((δ - 1) / δ) := by
      field_simp
      ring
    rw [heq]
    calc ((n : ℝ) / 2) * ((δ - 1) / δ) ≤ ((n : ℝ) / 2) * Real.log δ := hm
      _ = (n : ℝ) * Real.log δ / 2 := by ring
  have hsqrt : Real.sqrt δ ^ n = Real.exp ((n : ℝ) * Real.log δ / 2) := by
    conv_lhs => rw [← Real.exp_log (Real.sqrt_pos.2 hδ)]
    rw [← Real.exp_nat_mul, Real.log_sqrt hδ.le]
    congr 1
    ring
  rw [hsqrt]
  exact Real.exp_le_exp.mpr hkey

/-- **The slice's own floor implies the exponential floor.**  On the `δ`-margin slice
the volume is at least `(√δ) ^ n`, and `(√δ) ^ n` is at least the generic conditional
floor `exp (-n (1 - δ) / (2 δ))` of `tiltFamily_volume_uniform`.  So the spectral
floor is strictly stronger than the trace floor, not merely a second estimate. -/
theorem exp_neg_le_projectedVolume_tiltFamily (n : ℕ) (θ : Fin n → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hθ : ∀ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    Real.exp (-((n : ℝ) * (1 - δ)) / (2 * δ)) ≤
      projectedVolume (gaugeSpan n) (tiltFamily n θ) :=
  le_trans (exp_neg_le_sqrt_pow hδ n) (tiltFamily_volume_ge_sqrt_pow n θ hδ hθ)

end ExpFloor

/-! ## Tilting every mode into one shared gauge direction -/

section MixedTilt

/-- The mixed slice: packet column `i` is tilted toward one common unit gauge direction
`u` instead of its own gauge copy.  The overlap is no longer diagonal. -/
noncomputable def mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ) (i : Fin n) :
    TiltSpace n :=
  Real.cos (θ i) • EuclideanSpace.single (i, 0) (1 : ℝ) + Real.sin (θ i) • u

/-- The packet normal direction is orthogonal to any vector of the gauge span. -/
theorem inner_single_normal_gauge (n : ℕ) (u : TiltSpace n) (h : u ∈ gaugeSpan n)
    (i : Fin n) : inner ℝ (EuclideanSpace.single (i, 0) (1 : ℝ)) u = 0 :=
  (Submodule.mem_orthogonal' _ _).mp (single_normal_mem_orthogonal n i) u h

theorem starProjection_mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (i : Fin n) :
    (gaugeSpan n).starProjection (mixTilt n u θ i) = Real.sin (θ i) • u := by
  simp [mixTilt, starProjection_single_normal,
    Submodule.starProjection_eq_self_iff.mpr huK]

theorem inner_mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (i : Fin n) :
    inner ℝ (mixTilt n u θ i) u = Real.sin (θ i) * ‖u‖ ^ 2 := by
  rw [mixTilt, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_single_normal_gauge n u huK i, real_inner_self_eq_norm_sq]
  ring

/-- **The overlap of the mixed slice is rank one.**  Every entry with a different gauge
direction cancels because the packet normals are orthogonal to the gauge span, so the
overlap is the outer product of the sine profile with itself. -/
theorem gaugeOverlap_mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) :
    gaugeOverlap (gaugeSpan n) (mixTilt n u θ) =
      Matrix.vecMulVec (fun i : Fin n => Real.sin (θ i)) (fun i : Fin n => Real.sin (θ i)) := by
  ext i j
  rw [gaugeOverlap, Matrix.of_apply, Matrix.vecMulVec_apply,
    starProjection_mixTilt n u θ huK j, real_inner_smul_right,
    inner_mixTilt n u θ huK i, hu]
  ring

theorem mixTilt_overlap_form (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) (v : Amplitudes n) :
    v ⬝ᵥ gaugeOverlap (gaugeSpan n) (mixTilt n u θ) *ᵥ v =
      (∑ i, Real.sin (θ i) * v i) ^ 2 := by
  rw [gaugeOverlap_mixTilt n u θ huK hu, sq, Finset.sum_mul_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mixTilt_trace (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) :
    ∑ i, ‖(gaugeSpan n).starProjection (mixTilt n u θ i)‖ ^ 2 =
      ∑ i, Real.sin (θ i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starProjection_mixTilt n u θ huK i, norm_smul, hu, mul_one, Real.norm_eq_abs,
    sq_abs]

/-- The determinant of `I` minus a rank-one outer product: only the direction along
`a` loses length, and it loses exactly `∑ a i ^ 2`. -/
theorem det_one_sub_vecMulVec {m : ℕ} (a : Fin m → ℝ) :
    (1 - Matrix.vecMulVec a a : Matrix (Fin m) (Fin m) ℝ).det = 1 - ∑ i, a i ^ 2 := by
  have hAB : (Matrix.of fun (i : Fin m) (_ : Fin 1) => a i) *
      (Matrix.of fun (_ : Fin 1) (j : Fin m) => -a j) = -Matrix.vecMulVec a a := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hBA : (Matrix.of fun (_ : Fin 1) (j : Fin m) => -a j) *
      (Matrix.of fun (i : Fin m) (_ : Fin 1) => a i) =
        fun _ _ => -(∑ i, a i ^ 2) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_neg_distrib, sq]
  have h1 : (1 - Matrix.vecMulVec a a : Matrix (Fin m) (Fin m) ℝ) =
      1 + (Matrix.of fun (i : Fin m) (_ : Fin 1) => a i) *
        (Matrix.of fun (_ : Fin 1) (j : Fin m) => -a j) := by
    rw [hAB]
    abel
  rw [h1, Matrix.det_one_add_mul_comm, hBA, Matrix.det_fin_one]
  simp
  ring

theorem projectedGram_mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) :
    projectedGram (gaugeSpan n) (mixTilt n u θ) =
      1 - Matrix.vecMulVec (fun i : Fin n => Real.sin (θ i))
        (fun i : Fin n => Real.sin (θ i)) := by
  rw [projectedGram, gaugeOverlap_mixTilt n u θ huK hu]

/-- **The volume of the mixed slice, exactly.**  The rank-one overlap leaves all but one
transverse direction at unit length, so the volume factor is `√(1 - ∑ sin² θ i)` with no
product over modes. -/
theorem projectedVolume_mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) :
    projectedVolume (gaugeSpan n) (mixTilt n u θ) =
      Real.sqrt (1 - ∑ i, Real.sin (θ i) ^ 2) := by
  rw [projectedVolume, projectedGram_mixTilt n u θ huK hu, det_one_sub_vecMulVec]

/-- **The quadratic-form test on the mixed slice.**  The overlap form is a square, so
Cauchy–Schwarz makes the whole slice pass the first determinant test as soon as the total
removed length is at most `1 - δ`: no per-mode hypothesis is needed. -/
theorem mixTilt_quadratic_test (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) {δ : ℝ}
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    ∀ v : Amplitudes n,
      v ⬝ᵥ gaugeOverlap (gaugeSpan n) (mixTilt n u θ) *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v) := by
  intro v
  rw [mixTilt_overlap_form n u θ huK hu, dotProduct]
  have hsq : (∑ i, v i ^ 2) = ∑ i, v i * v i := by simp [sq]
  calc (∑ i, Real.sin (θ i) * v i) ^ 2
      ≤ (∑ i, Real.sin (θ i) ^ 2) * (∑ i, v i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i, Real.sin (θ i) ^ 2) * (∑ i, v i * v i) := by rw [hsq]
    _ ≤ (1 - δ) * (∑ i, v i * v i) :=
        mul_le_mul_of_nonneg_right hθ (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

/-- **The uniform volume floor of the mixed slice is `√δ`.**  Because the exact volume is
`√(1 - S)` and `S ≤ 1 - δ`, the floor does not decay with the mode count at all. -/
theorem mixTilt_volume_uniform (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) {δ : ℝ} (_hδ : 0 < δ)
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    Real.sqrt δ ≤ projectedVolume (gaugeSpan n) (mixTilt n u θ) ∧
      projectedVolume (gaugeSpan n) (mixTilt n u θ) ≤ 1 := by
  have hS0 : 0 ≤ ∑ i, Real.sin (θ i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (Real.sin (θ i))
  rw [projectedVolume_mixTilt n u θ huK hu]
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_one.mpr (by linarith)⟩

theorem mixTilt_measure_uniform (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    volume.withDensity (fun _ : Amplitudes n => ENNReal.ofReal (Real.sqrt δ)) ≤
        projectedMeasure (gaugeSpan n) (mixTilt n u θ) ∧
      projectedMeasure (gaugeSpan n) (mixTilt n u θ) ≤ volume :=
  projectedMeasure_bounds _ _ (mixTilt_volume_uniform n u θ huK hu hδ hθ).1
    (mixTilt_volume_uniform n u θ huK hu hδ hθ).2

/-! ### The slice factor as a SIRK energy budget -/

/-- The density loss of a slice of total removed length `S`: the reciprocal of its exact
volume `√(1 - S)`. -/
noncomputable def sliceDensityLoss (S : ℝ) : ℝ := (1 - S) ^ (-(1 / 2) : ℝ)

/-- **The exact slice loss is cheaper than the generic chart loss.**  The generic chart
prices the omitted space by `exp(S/(2(1-S)))` from the volume floor; the slice's own
factor is `(1 - S)^{-1/2}`, and `-log(1-S) ≤ S/(1-S)` makes it no larger.  So the SIRK
allocation, read on this slice, is never more expensive than the chart's. -/
theorem sliceDensityLoss_le_chartDensityLoss {S : ℝ} (_h0 : 0 ≤ S) (h1 : S < 1) :
    sliceDensityLoss S ≤ chartDensityLoss S S := by
  have hu : 0 < 1 - S := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlog
  have hkey : (1 - S)⁻¹ - 1 = S / (1 - S) := by
    field_simp
    ring
  have hhalf : S / (2 * (1 - S)) = S / (1 - S) / 2 := by
    field_simp
  rw [hkey] at hlog
  rw [sliceDensityLoss, chartDensityLoss, Real.rpow_def_of_pos hu, hhalf, Real.exp_le_exp]
  linarith

theorem mixTilt_volume_mul_sliceDensityLoss (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1)
    (hS : ∑ i, Real.sin (θ i) ^ 2 < 1) :
    projectedVolume (gaugeSpan n) (mixTilt n u θ) *
        sliceDensityLoss (∑ i, Real.sin (θ i) ^ 2) = 1 := by
  rw [projectedVolume_mixTilt n u θ huK hu, sliceDensityLoss, Real.sqrt_eq_rpow,
    ← Real.rpow_add (by linarith : (0 : ℝ) < 1 - ∑ i, Real.sin (θ i) ^ 2)]
  rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by ring, Real.rpow_zero]

/-- **The SIRK budget on the mixed slice.**  The reference allocation `B` is recovered
exactly by the slice's volume times its exact density loss, so the chart's volume factor is
literally the price of the omitted space. -/
theorem mixTilt_sirk_budget (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) {B : ℝ}
    (hS : ∑ i, Real.sin (θ i) ^ 2 < 1) :
    B = projectedVolume (gaugeSpan n) (mixTilt n u θ) *
        (sliceDensityLoss (∑ i, Real.sin (θ i) ^ 2) * B) := by
  rw [← mul_assoc, mixTilt_volume_mul_sliceDensityLoss n u θ huK hu hS, one_mul]

/-- The slice's budget is dominated by the chart's: the volume factor times the exact
loss is at most the volume factor times the chart's `chartSirkBudget` at `c = L = S`. -/
theorem mixTilt_sirk_budget_le_chart (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hS0 : 0 ≤ ∑ i, Real.sin (θ i) ^ 2) (hS : ∑ i, Real.sin (θ i) ^ 2 < 1) :
    projectedVolume (gaugeSpan n) (mixTilt n u θ) *
        (sliceDensityLoss (∑ i, Real.sin (θ i) ^ 2) * B) ≤
      projectedVolume (gaugeSpan n) (mixTilt n u θ) *
        chartSirkBudget (∑ i, Real.sin (θ i) ^ 2) (∑ i, Real.sin (θ i) ^ 2) B := by
  refine mul_le_mul_of_nonneg_left ?_ (projectedVolume_nonneg _ _)
  rw [chartSirkBudget]
  exact mul_le_mul_of_nonneg_right (sliceDensityLoss_le_chartDensityLoss hS0 hS) hB

/-- The slice's kinetic energy budget: its volume factor multiplies the weighted kinetic
energy from below by `√δ` and never exceeds it. -/
theorem mixTilt_kinetic_bounds (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ)
    (huK : u ∈ gaugeSpan n) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) (α β : ℝ) (q₁ q₂ φ : Plane → ℝ)
    (hen : 0 ≤ weightedKineticEnergy α β q₁ q₂ φ) :
    Real.sqrt δ * weightedKineticEnergy α β q₁ q₂ φ ≤
        projectedKinetic (gaugeSpan n) (mixTilt n u θ) α β q₁ q₂ φ ∧
      projectedKinetic (gaugeSpan n) (mixTilt n u θ) α β q₁ q₂ φ ≤
        weightedKineticEnergy α β q₁ q₂ φ :=
  projectedKinetic_bounds _ _ α β q₁ q₂ φ (mixTilt_volume_uniform n u θ huK hu hδ hθ).1
    (mixTilt_volume_uniform n u θ huK hu hδ hθ).2 hen

/-! ### A concrete gauge direction mixed across two copies -/

/-- The normalized sum of two gauge basis vectors: a genuinely mixed gauge direction, not
a basis vector of the gauge span. -/
noncomputable def mixedGauge (n : ℕ) (i₀ i₁ : Fin n) : TiltSpace n :=
  (Real.sqrt 2)⁻¹ • (EuclideanSpace.single (i₀, (1 : Fin 2)) (1 : ℝ)
    + EuclideanSpace.single (i₁, (1 : Fin 2)) (1 : ℝ))

theorem mixedGauge_mem (n : ℕ) (i₀ i₁ : Fin n) : mixedGauge n i₀ i₁ ∈ gaugeSpan n := by
  rw [mixedGauge]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
  · exact Submodule.subset_span ⟨i₀, rfl⟩
  · exact Submodule.subset_span ⟨i₁, rfl⟩

theorem mixedGauge_inner (n : ℕ) (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁) :
    inner ℝ (EuclideanSpace.single (i₀, (1 : Fin 2)) (1 : ℝ)
        + EuclideanSpace.single (i₁, (1 : Fin 2)) (1 : ℝ))
      (EuclideanSpace.single (i₀, (1 : Fin 2)) (1 : ℝ)
        + EuclideanSpace.single (i₁, (1 : Fin 2)) (1 : ℝ)) = 2 := by
  have h01 : (i₀, (1 : Fin 2)) ≠ (i₁, (1 : Fin 2)) := by simp [hne]
  have h10 : (i₁, (1 : Fin 2)) ≠ (i₀, (1 : Fin 2)) := by simp [Ne.symm hne]
  simp only [inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply, h01, h10, if_true, if_false, mul_one, mul_zero,
    add_zero, zero_add]
  norm_num

theorem mixedGauge_norm (n : ℕ) (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁) :
    ‖mixedGauge n i₀ i₁‖ = 1 := by
  have hsq : ‖mixedGauge n i₀ i₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, mixedGauge, real_inner_smul_left,
      real_inner_smul_right, mixedGauge_inner n i₀ i₁ hne]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [h2]
  nlinarith [norm_nonneg (mixedGauge n i₀ i₁)]

end MixedTilt

/-! ## A general rank-`k` mixed gauge family -/

section RankKMix

/-- The rank-`k` mixed slice: packet column `i` keeps `cos θ i` of its own packet
direction and tilts the coefficient vector `C i ·` into `k` gauge directions `U j`.
The `U j` are orthonormal; the unit-column condition `∑ j, C i j ^ 2 = sin² θ i` is
carried as a hypothesis where a mode-count-independent volume needs it, not built
into the definition. -/
noncomputable def rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) (i : Fin n) : TiltSpace n :=
  Real.cos (θ i) • EuclideanSpace.single (i, 0) (1 : ℝ) + ∑ j, C i j • U j

/-- Every coefficient-weighted gauge direction stays in the gauge span. -/
theorem rankKTilt_gaugePart_mem (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n) (C : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (∑ j, C i j • U j) ∈ gaugeSpan n :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hU j)

/-- The gauge projection of a rank-`k` mixed column is exactly its gauge part. -/
theorem starProjection_rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n) (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ)
    (i : Fin n) :
    (gaugeSpan n).starProjection (rankKTilt n k U C θ i) = ∑ j, C i j • U j := by
  simp [rankKTilt, starProjection_single_normal,
    Submodule.starProjection_eq_self_iff.mpr (rankKTilt_gaugePart_mem n k U hU C i)]

/-- Packet column `i` has coefficient `C i j` against the `j`-th gauge direction: the
packet normals are orthogonal to the gauge span and the `U j` are orthonormal. -/
theorem inner_rankKTilt_gauge (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) (i : Fin n) (j : Fin k) :
    inner ℝ (rankKTilt n k U C θ i) (U j) = C i j := by
  rw [rankKTilt, inner_add_left, real_inner_smul_left,
    inner_single_normal_gauge n (U j) (hU j) i, mul_zero, zero_add]
  simp only [sum_inner, real_inner_smul_left]
  rw [Finset.sum_eq_single j]
  · rw [hO j j, if_pos rfl, mul_one]
  · intro j' _ hj'
    rw [hO j' j, if_neg hj']
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The overlap of two projected mixed columns is the `k`-term coefficient pairing. -/
theorem inner_rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n) (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) (i i' : Fin n) :
    inner ℝ ((gaugeSpan n).starProjection (rankKTilt n k U C θ i))
      ((gaugeSpan n).starProjection (rankKTilt n k U C θ i')) = ∑ j, C i j * C i' j := by
  rw [starProjection_rankKTilt n k U hU C θ i, starProjection_rankKTilt n k U hU C θ i']
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hO]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
    ring
  · intro j' _ hj'
    rw [if_neg hj']
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The overlap of the rank-`k` slice is `C Cᵀ`.**  It depends only on the coefficient
matrix, and its rank is at most `k` however many modes `n` the chart has. -/
theorem gaugeOverlap_rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) :
    gaugeOverlap (gaugeSpan n) (rankKTilt n k U C θ) = C * Cᵀ := by
  ext i i'
  rw [gaugeOverlap, Matrix.of_apply, starProjection_rankKTilt n k U hU C θ i',
    Matrix.mul_apply]
  simp only [inner_sum, real_inner_smul_right,
    inner_rankKTilt_gauge n k U hU hO C θ i, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem projectedGram_rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) :
    projectedGram (gaugeSpan n) (rankKTilt n k U C θ) = 1 - C * Cᵀ := by
  rw [projectedGram, gaugeOverlap_rankKTilt n k U hU hO C θ]

/-- The determinant of `I` minus a product with its transpose is computed on the
`k × k` side: `det (1 - C Cᵀ) = det (1 - Cᵀ C)`. -/
theorem det_one_sub_mul_transpose {n k : ℕ} (C : Matrix (Fin n) (Fin k) ℝ) :
    (1 - C * Cᵀ : Matrix (Fin n) (Fin n) ℝ).det =
      (1 - Cᵀ * C : Matrix (Fin k) (Fin k) ℝ).det := by
  have h := Matrix.det_one_add_mul_comm C (-Cᵀ)
  simpa [sub_eq_add_neg] using h

/-- **The volume of the rank-`k` slice, exactly.**  The `n × n` chart determinant is
the `k × k` determinant of `1 - Cᵀ C`: only the `k` directions that receive tilt
contribute, and the other `n - k` transverse directions keep unit length. -/
theorem projectedVolume_rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) :
    projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) =
      Real.sqrt ((1 - Cᵀ * C : Matrix (Fin k) (Fin k) ℝ).det) := by
  rw [projectedVolume, projectedGram_rankKTilt n k U hU hO C θ, det_one_sub_mul_transpose]

/-- The removed length of the rank-`k` slice is the squared Frobenius norm of the
coefficient matrix, `∑ i, ∑ j, C i j ^ 2`. -/
theorem rankKTilt_trace (n k : ℕ) (U : Fin k → TiltSpace n) (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) :
    ∑ i, ‖(gaugeSpan n).starProjection (rankKTilt n k U C θ i)‖ ^ 2 =
      ∑ i, ∑ j, C i j ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_rankKTilt n k U hU hO C θ i i]
  simp [sq]

/-- **The joint spectrum of the rank-`k` mixed slice.**  `C Cᵀ` is `n × n` but of rank
at most `k`, so its characteristic polynomial is `X ^ (n - k)` times that of the
`k × k` compressed Gram matrix `Cᵀ C`: the `k` tilt directions carry the whole
spectrum and the remaining `n - k` eigenvalues vanish. -/
theorem rankKTilt_charpoly (n k : ℕ) (hk : k ≤ n) (C : Matrix (Fin n) (Fin k) ℝ) :
    (C * Cᵀ).charpoly = Polynomial.X ^ (n - k) * (Cᵀ * C).charpoly := by
  have h := Matrix.charpoly_mul_comm_of_le C Cᵀ (by simpa using hk)
  simpa using h

/-! ### The `δ^{k/2}` volume floor and the chart's SIRK budget -/

/-- An eigenvalue of a real Hermitian matrix is the quadratic form on its own unit
eigenvector.  This is `gaugeOverlap_eigenvalues_eq_eigenvector_form` with the overlap
specialization removed, so it applies to the `k × k` Gram matrix `Cᵀ C`. -/
theorem isHermitian_eigenvalues_eq_eigenvector_form {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (i : Fin k) :
    hM.eigenvalues i =
      (hM.eigenvectorBasis i).ofLp ⬝ᵥ M *ᵥ (hM.eigenvectorBasis i).ofLp := by
  rw [Matrix.IsHermitian.eigenvalues_eq]
  simp

/-- The eigenvectors of a real Hermitian matrix are unit vectors in the coordinate
dot product. -/
theorem isHermitian_eigenvector_dotProduct {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (i : Fin k) :
    (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
  have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simpa using horth

/-- The Gram matrix `Cᵀ C` of a real coefficient matrix is Hermitian — it has a real
eigenbasis even though `C` is rectangular. -/
theorem transpose_mul_self_isHermitian {n k : ℕ} (C : Matrix (Fin n) (Fin k) ℝ) :
    (Cᵀ * C).IsHermitian := by
  have h := Matrix.isHermitian_mul_conjTranspose_self (Cᵀ : Matrix (Fin k) (Fin n) ℝ)
  simpa using h

/-- **`det (1 - M)` is the product of `1 - λ` over the eigenvalues of a Hermitian
`M`.**  This is `projectedGram_det_eq_prod_eigenvalues` with the overlap specialization
removed; it turns the `k × k` determinant `det (1 - Cᵀ C)` into a product of `k`
factors, which is what the dimension-counted floor is read from. -/
theorem det_one_sub_eq_prod_eigenvalues {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) :
    (1 - M).det = ∏ i, (1 - hM.eigenvalues i) := by
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.scalar (Fin k) (1 : ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, h]
  rw [hone, ← Matrix.eval_charpoly M 1, hM.charpoly_eq, Polynomial.eval_prod]
  simp

/-- **The rank-`k` volume read on the spectrum of `Cᵀ C`.**  The volume is the chart
volume of the eigenvalues of the `k × k` Gram matrix, so the chart's determinant tests
apply to the slice without any further computation. -/
theorem rankKTilt_volume_eq_chartVolume_eigenvalues (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) :
    projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) =
      chartVolume (fun i => (transpose_mul_self_isHermitian C).eigenvalues i) := by
  rw [projectedVolume_rankKTilt n k U hU hO C θ, chartVolume, chartGram_det,
    det_one_sub_eq_prod_eigenvalues (M := Cᵀ * C) (transpose_mul_self_isHermitian C)]

/-- **The `δ^{k/2}` volume floor of the rank-`k` mixed slice.**  If the `k × k` Gram
form has the quadratic-form margin `v ⬝ᵥ (Cᵀ C) *ᵥ v ≤ (1 - δ) (v ⬝ᵥ v)`, every
eigenvalue of `Cᵀ C` is at most `1 - δ`, so `det (1 - Cᵀ C)` is a product of `k` factors
each at least `δ`.  Hence the volume is at least `δ^{k/2}` — the `k`-fold version of
`mixTilt_volume_uniform`, and the reason the rank-`k` floor, like the rank-one one, does
not decay with the mode count `n`. -/
theorem rankKTilt_volume_floor (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hquad : ∀ v : Fin k → ℝ, v ⬝ᵥ (Cᵀ * C) *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v)) :
    δ ^ ((k : ℝ) / 2) ≤ projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) := by
  have hM := transpose_mul_self_isHermitian C
  have hfactor : ∀ i : Fin k, δ ≤ 1 - hM.eigenvalues i := by
    intro i
    have h := hquad ((hM.eigenvectorBasis i).ofLp)
    rw [isHermitian_eigenvector_dotProduct hM i, mul_one] at h
    rw [isHermitian_eigenvalues_eq_eigenvector_form hM i]
    linarith
  have hone : (∏ _i : Fin k, δ) = δ ^ k := by simp
  have hprod : δ ^ k ≤ (1 - Cᵀ * C).det := by
    rw [det_one_sub_eq_prod_eigenvalues (M := Cᵀ * C) hM, ← hone]
    exact Finset.prod_le_prod (fun i _ => hδ.le) fun i _ => hfactor i
  have hsq : Real.sqrt (δ ^ k) ≤
      projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) := by
    rw [projectedVolume_rankKTilt n k U hU hO C θ]
    exact Real.sqrt_le_sqrt hprod
  have hrpow : δ ^ ((k : ℝ) / 2) = Real.sqrt (δ ^ k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast δ k, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [hrpow]
  exact hsq

/-- **The `δ^{k/2}` floor is tight on the constant spectrum.**  If every eigenvalue of
`Cᵀ C` is exactly `1 - δ`, every factor of `det (1 - Cᵀ C)` is exactly `δ`, so the volume
is exactly `δ^{k/2}`: the inequality of `rankKTilt_volume_floor` is an equality there,
and the exponent `k/2` cannot be improved on this spectrum. -/
theorem rankKTilt_volume_eq_delta_rpow_of_eigenvalues (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ i, (transpose_mul_self_isHermitian C).eigenvalues i = 1 - δ) :
    projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) = δ ^ ((k : ℝ) / 2) := by
  rw [rankKTilt_volume_eq_chartVolume_eigenvalues n k U hU hO C θ, chartVolume, chartGram_det]
  have hprod : ∏ i, (1 - (transpose_mul_self_isHermitian C).eigenvalues i) =
      ∏ _i : Fin k, δ :=
    Finset.prod_congr rfl fun i _ => by rw [hspec i]; ring
  rw [hprod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrpow : δ ^ ((k : ℝ) / 2) = Real.sqrt (δ ^ k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast δ k, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [hrpow]

/-- A real Hermitian multiple of the identity has every eigenvalue equal to that
multiple: the eigenvector equation `(a • 1) *ᵥ v = a • v` pairs with the unit eigenvector
to give `a = λ`. -/
theorem isHermitian_eigenvalues_eq_of_smul_one {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {a : ℝ}
    (h : M = a • (1 : Matrix (Fin k) (Fin k) ℝ)) (i : Fin k) :
    hM.eigenvalues i = a := by
  set v : Fin k → ℝ := ⇑(hM.eigenvectorBasis i) with hv
  have hsq : v ⬝ᵥ v = 1 := by
    rw [hv]
    exact isHermitian_eigenvector_dotProduct hM i
  have hev : M *ᵥ v = (hM.eigenvalues i) • v := by
    rw [hv]
    exact hM.mulVec_eigenvectorBasis i
  have hpair := congrArg (fun w => v ⬝ᵥ w) hev
  simp only [dotProduct_smul, smul_eq_mul] at hpair
  rw [hsq, mul_one] at hpair
  have hleft : v ⬝ᵥ M *ᵥ v = a := by
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      hsq, mul_one]
  rw [hleft] at hpair
  exact hpair.symm

/-- A concrete rank-`k` coefficient matrix with constant Gram spectrum: the scalar
matrix `√(1 - δ) • 1`. -/
noncomputable def rankKTiltConstantCoefficients (k : ℕ) (δ : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Real.sqrt (1 - δ) • (1 : Matrix (Fin k) (Fin k) ℝ)

/-- Its Gram matrix is `(1 - δ)` times the identity. -/
theorem transpose_mul_self_constantCoefficients (k : ℕ) {δ : ℝ} (hδ : 0 ≤ 1 - δ) :
    (rankKTiltConstantCoefficients k δ)ᵀ * rankKTiltConstantCoefficients k δ =
      (1 - δ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [rankKTiltConstantCoefficients, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hδ]

/-- **The concrete constant-spectrum matrix has every eigenvalue `1 - δ`.** -/
theorem rankKTilt_constantCoefficients_eigenvalues (k : ℕ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (i : Fin k) :
    (transpose_mul_self_isHermitian (rankKTiltConstantCoefficients k δ)).eigenvalues i =
      1 - δ :=
  isHermitian_eigenvalues_eq_of_smul_one _
    (transpose_mul_self_constantCoefficients k (by linarith)) i

/-- **The concrete constant-spectrum matrix attains the floor exactly.**  This supplies a
non-vacuous instance of `rankKTilt_volume_eq_delta_rpow_of_eigenvalues`: the coefficients
are written down, and the Gram matrix is the scalar `(1 - δ) • 1`. -/
theorem rankKTilt_volume_constantCoefficients (k : ℕ) (U : Fin k → TiltSpace k)
    (hU : ∀ j, U j ∈ gaugeSpan k)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (θ : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    projectedVolume (gaugeSpan k)
        (rankKTilt k k U (rankKTiltConstantCoefficients k δ) θ) = δ ^ ((k : ℝ) / 2) :=
  rankKTilt_volume_eq_delta_rpow_of_eigenvalues k k U hU hO _ θ hδ
    (rankKTilt_constantCoefficients_eigenvalues k hδ1)

/-- **The floor is strict as soon as one eigenvalue drops below `1 - δ`.**  Every factor
of `det (1 - Cᵀ C)` is at least `δ` and one is strictly larger, so the product is strictly
larger than `δ ^ k` and the volume strictly exceeds `δ^{k/2}`. -/
theorem rankKTilt_volume_gt_delta_rpow_of_eigenvalue_lt (n k : ℕ)
    (U : Fin k → TiltSpace n) (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ i, (transpose_mul_self_isHermitian C).eigenvalues i ≤ 1 - δ)
    (hlt : ∃ i, (transpose_mul_self_isHermitian C).eigenvalues i < 1 - δ) :
    δ ^ ((k : ℝ) / 2) < projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) := by
  have hM := transpose_mul_self_isHermitian C
  obtain ⟨i₀, hi₀⟩ := hlt
  have hone : (∏ _i : Fin k, δ) = δ ^ k := by simp
  have hprod : δ ^ k < (1 - Cᵀ * C).det := by
    rw [det_one_sub_eq_prod_eigenvalues (M := Cᵀ * C) hM, ← hone]
    refine Finset.prod_lt_prod (fun i _ => hδ) (fun i _ => ?_)
      ⟨i₀, Finset.mem_univ _, ?_⟩
    · linarith [hle i]
    · linarith
  have hsqrt : Real.sqrt (δ ^ k) <
      projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) := by
    rw [projectedVolume_rankKTilt n k U hU hO C θ]
    exact Real.sqrt_lt_sqrt (by positivity) hprod
  have hrpow : δ ^ ((k : ℝ) / 2) = Real.sqrt (δ ^ k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast δ k, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [hrpow]
  exact hsqrt

/-- **The strictness is quantitative.**  If every eigenvalue is at most `1 - δ` and one is
at most `1 - (δ + ε)`, the determinant is at least `δ^(k-1) (δ + ε)`: the other `k - 1`
factors contribute at least `δ` each and the exceptional one at least `δ + ε`. -/
theorem rankKTilt_volume_ge_sqrt_gap (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hle : ∀ i, (transpose_mul_self_isHermitian C).eigenvalues i ≤ 1 - δ)
    (hgap : ∃ i, (transpose_mul_self_isHermitian C).eigenvalues i ≤ 1 - (δ + ε)) :
    Real.sqrt (δ ^ (k - 1) * (δ + ε)) ≤
      projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) := by
  have hM := transpose_mul_self_isHermitian C
  obtain ⟨i₀, hi₀⟩ := hgap
  have hf : ∀ i, δ ≤ 1 - hM.eigenvalues i := fun i => by linarith [hle i]
  have hfi : δ + ε ≤ 1 - hM.eigenvalues i₀ := by linarith
  have hcard : (Finset.univ.erase i₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
  have hrest : δ ^ (k - 1) ≤
      (Finset.univ.erase i₀).prod (fun i => 1 - hM.eigenvalues i) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => hδ.le) fun i _ => hf i
  have hnonneg : 0 ≤ (Finset.univ.erase i₀).prod (fun i => 1 - hM.eigenvalues i) :=
    Finset.prod_nonneg fun i _ => by linarith [hf i]
  have hdet : δ ^ (k - 1) * (δ + ε) ≤ (1 - Cᵀ * C).det := by
    rw [det_one_sub_eq_prod_eigenvalues (M := Cᵀ * C) hM]
    calc δ ^ (k - 1) * (δ + ε)
        ≤ ((Finset.univ.erase i₀).prod (fun i => 1 - hM.eigenvalues i)) *
            (1 - hM.eigenvalues i₀) :=
          mul_le_mul hrest hfi (by linarith) hnonneg
      _ = ∏ i, (1 - hM.eigenvalues i) :=
          Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)
  rw [projectedVolume_rankKTilt n k U hU hO C θ]
  exact Real.sqrt_le_sqrt hdet

/-- **The quantitative gap is attained on the tight spectrum.**  If every eigenvalue of
`Cᵀ C` other than `i₀` is exactly `1 - δ` and the exceptional one is exactly
`1 - (δ + ε)`, every determinant factor is `δ` except the exceptional `δ + ε`, so the
volume is exactly `√(δ^(k-1) (δ + ε))`: the lower bound of
`rankKTilt_volume_ge_sqrt_gap` is an equality there. -/
theorem rankKTilt_volume_eq_sqrt_gap_of_eigenvalues (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {δ ε : ℝ} (i₀ : Fin k)
    (hrest : ∀ i, i ≠ i₀ →
      (transpose_mul_self_isHermitian C).eigenvalues i = 1 - δ)
    (hspec : (transpose_mul_self_isHermitian C).eigenvalues i₀ = 1 - (δ + ε)) :
    projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) =
      Real.sqrt (δ ^ (k - 1) * (δ + ε)) := by
  have hM := transpose_mul_self_isHermitian C
  rw [projectedVolume_rankKTilt n k U hU hO C θ,
    det_one_sub_eq_prod_eigenvalues (M := Cᵀ * C) hM, ← Finset.prod_erase_mul
      Finset.univ _ (Finset.mem_univ i₀), hspec]
  have hprod : (Finset.univ.erase i₀).prod (fun i => 1 - hM.eigenvalues i) =
      (Finset.univ.erase i₀).prod (fun _ => δ) :=
    Finset.prod_congr rfl fun i hi => by
      rw [hrest i (Finset.ne_of_mem_erase hi)]
      ring
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]
  ring

/-- A concrete coefficient matrix realizing the quantitative gap: every diagonal entry is
`√(1 - δ)` except entry `i₀`, which is `√(1 - (δ + ε))`. -/
noncomputable def rankKTiltGapCoefficients (k : ℕ) (δ ε : ℝ) (i₀ : Fin k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i => if i = i₀ then Real.sqrt (1 - (δ + ε)) else Real.sqrt (1 - δ)

/-- The Gram matrix of `rankKTiltGapCoefficients` is diagonal with entries
`1 - (δ + ε)` at `i₀` and `1 - δ` elsewhere. -/
theorem transpose_mul_self_gapCoefficients (k : ℕ) {δ ε : ℝ} (hδ : 0 ≤ 1 - δ)
    (hε : 0 ≤ 1 - (δ + ε)) (i₀ : Fin k) :
    (rankKTiltGapCoefficients k δ ε i₀)ᵀ * rankKTiltGapCoefficients k δ ε i₀ =
      Matrix.diagonal (fun i => if i = i₀ then 1 - (δ + ε) else 1 - δ) := by
  rw [rankKTiltGapCoefficients, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = i₀
  · rw [if_pos h, if_pos h, Real.mul_self_sqrt hε]
  · rw [if_neg h, if_neg h, Real.mul_self_sqrt hδ]

/-- The determinant of `1` minus a real diagonal matrix is the product of `1 - d i`. -/
theorem det_one_sub_diagonal {k : ℕ} (d : Fin k → ℝ) :
    (1 - Matrix.diagonal d).det = ∏ i, (1 - d i) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]

/-- The determinant product of the tight gap spectrum: `δ` at every index but `i₀`, and
`δ + ε` at `i₀`. -/
theorem prod_one_sub_gapSpectrum (k : ℕ) {δ ε : ℝ} (i₀ : Fin k) :
    (∏ i, (1 - (if i = i₀ then 1 - (δ + ε) else 1 - δ))) =
      δ ^ (k - 1) * (δ + ε) := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : (Finset.univ.erase i₀).prod
      (fun i => 1 - (if i = i₀ then 1 - (δ + ε) else 1 - δ)) =
      (Finset.univ.erase i₀).prod (fun _ => δ) :=
    Finset.prod_congr rfl fun i hi => by
      rw [if_neg (Finset.ne_of_mem_erase hi)]
      ring
  rw [hrest, if_pos rfl, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  ring

/-- **The concrete gap-spectrum matrix attains the quantitative bound.**  The volume is
exactly `√(δ^(k-1) (δ + ε))`, the lower bound proved by
`rankKTilt_volume_ge_sqrt_gap`, so that estimate cannot be improved without excluding
this spectrum. -/
theorem rankKTilt_volume_gapCoefficients (k : ℕ) (U : Fin k → TiltSpace k)
    (hU : ∀ j, U j ∈ gaugeSpan k)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (θ : Fin k → ℝ) {δ ε : ℝ} (hε : 0 < ε) (hsum : δ + ε ≤ 1)
    (i₀ : Fin k) :
    projectedVolume (gaugeSpan k)
        (rankKTilt k k U (rankKTiltGapCoefficients k δ ε i₀) θ) =
      Real.sqrt (δ ^ (k - 1) * (δ + ε)) := by
  rw [projectedVolume_rankKTilt k k U hU hO _ θ,
    transpose_mul_self_gapCoefficients k (by linarith) (by linarith) i₀,
    det_one_sub_diagonal, prod_one_sub_gapSpectrum]

/-- The gap product of an eigenvalue profile: `δ` at every index outside `S` and
`δ + ε` at every index of `S`. -/
theorem prod_ite_gapProfile {k : ℕ} (S : Finset (Fin k)) {δ ε : ℝ} :
    (∏ i, (if i ∈ S then δ + ε else δ)) = δ ^ (k - S.card) * (δ + ε) ^ S.card := by
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hS : (∏ i ∈ S, (if i ∈ S then δ + ε else δ)) = ∏ _i ∈ S, (δ + ε) :=
    Finset.prod_congr rfl fun i hi => if_pos hi
  have hS' : (∏ i ∈ Finset.univ \ S, (if i ∈ S then δ + ε else δ)) =
      ∏ _i ∈ Finset.univ \ S, δ :=
    Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
  rw [hS', hS, Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

/-- **The quantitative gap is attained on any prescribed exceptional profile.**  If every
eigenvalue outside `S` is exactly `1 - δ` and every eigenvalue in `S` is exactly
`1 - (δ + ε)`, the determinant factors are `δ` off `S` and `δ + ε` on it, so the volume
is exactly `√(δ^(k - S.card) (δ + ε)^S.card)`.  Taking `S` a singleton recovers
`rankKTilt_volume_eq_sqrt_gap_of_eigenvalues`. -/
theorem rankKTilt_volume_eq_sqrt_gap_of_eigenvalue_profile (n k : ℕ)
    (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {δ ε : ℝ} (S : Finset (Fin k))
    (hprof : ∀ i, (transpose_mul_self_isHermitian C).eigenvalues i =
      if i ∈ S then 1 - (δ + ε) else 1 - δ) :
    projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) =
      Real.sqrt (δ ^ (k - S.card) * (δ + ε) ^ S.card) := by
  have hM := transpose_mul_self_isHermitian C
  have hprod : (∏ i, (1 - hM.eigenvalues i)) =
      ∏ i, (if i ∈ S then δ + ε else δ) :=
    Finset.prod_congr rfl fun i _ => by
      rw [hprof i]
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos hi]; ring
      · rw [if_neg hi, if_neg hi]; ring
  rw [projectedVolume_rankKTilt n k U hU hO C θ,
    det_one_sub_eq_prod_eigenvalues (M := Cᵀ * C) hM, hprod, prod_ite_gapProfile S]

/-- A concrete coefficient matrix realizing a whole exceptional profile: every diagonal
entry is `√(1 - δ)` except those in `S`, which are `√(1 - (δ + ε))`. -/
noncomputable def rankKTiltGapProfileCoefficients (k : ℕ) (δ ε : ℝ)
    (S : Finset (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i => if i ∈ S then Real.sqrt (1 - (δ + ε)) else Real.sqrt (1 - δ)

/-- The Gram matrix of `rankKTiltGapProfileCoefficients` is diagonal with entries
`1 - (δ + ε)` on `S` and `1 - δ` off it. -/
theorem transpose_mul_self_gapProfileCoefficients (k : ℕ) {δ ε : ℝ}
    (hδ : 0 ≤ 1 - δ) (hε : 0 ≤ 1 - (δ + ε)) (S : Finset (Fin k)) :
    (rankKTiltGapProfileCoefficients k δ ε S)ᵀ *
        rankKTiltGapProfileCoefficients k δ ε S =
      Matrix.diagonal (fun i => if i ∈ S then 1 - (δ + ε) else 1 - δ) := by
  rw [rankKTiltGapProfileCoefficients, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i ∈ S
  · rw [if_pos h, if_pos h, Real.mul_self_sqrt hε]
  · rw [if_neg h, if_neg h, Real.mul_self_sqrt hδ]

/-- The determinant product of a gap spectrum with exceptional set `S`: `δ` off `S` and
`δ + ε` on it. -/
theorem prod_one_sub_gapProfileSpectrum (k : ℕ) {δ ε : ℝ} (S : Finset (Fin k)) :
    (∏ i, (1 - (if i ∈ S then 1 - (δ + ε) else 1 - δ))) =
      δ ^ (k - S.card) * (δ + ε) ^ S.card := by
  have h : (∏ i, (1 - (if i ∈ S then 1 - (δ + ε) else 1 - δ))) =
      ∏ i, (if i ∈ S then δ + ε else δ) :=
    Finset.prod_congr rfl fun i _ => by
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos hi]; ring
      · rw [if_neg hi, if_neg hi]; ring
  rw [h, prod_ite_gapProfile S]

/-- **The concrete profile matrix attains the quantitative bound.**  Its volume is
exactly `√(δ^(k - S.card) (δ + ε)^S.card)`, so that estimate cannot be improved
without excluding this whole eigenvalue profile. -/
theorem rankKTilt_volume_gapProfileCoefficients (k : ℕ) (U : Fin k → TiltSpace k)
    (hU : ∀ j, U j ∈ gaugeSpan k)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (θ : Fin k → ℝ) {δ ε : ℝ} (hε : 0 < ε) (hsum : δ + ε ≤ 1)
    (S : Finset (Fin k)) :
    projectedVolume (gaugeSpan k)
        (rankKTilt k k U (rankKTiltGapProfileCoefficients k δ ε S) θ) =
      Real.sqrt (δ ^ (k - S.card) * (δ + ε) ^ S.card) := by
  rw [projectedVolume_rankKTilt k k U hU hO _ θ,
    transpose_mul_self_gapProfileCoefficients k (by linarith) (by linarith) S,
    det_one_sub_diagonal, prod_one_sub_gapProfileSpectrum]

/-- **The quadratic form of `Cᵀ C` is the squared length of `C v`.**  Each coordinate of
`C v` is the pairing of one row of `C` with `v`, so this identity is what reads the
margin off the concrete coefficient columns. -/
theorem dotProduct_transpose_mul_self {n k : ℕ} (C : Matrix (Fin n) (Fin k) ℝ)
    (v : Fin k → ℝ) :
    v ⬝ᵥ (Cᵀ * C) *ᵥ v = ∑ i, (∑ j, C i j * v j) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec, sq]

/-- **The quadratic-form margin of the rank-`k` slice, derived from the concrete
columns.**  Cauchy–Schwarz on each row of `C` bounds the form by the total squared
coefficient length `∑ i, ∑ j, C i j ^ 2`, which `rankKTilt_trace` reads from the
projected columns as the removed length.  So the margin is not an independent
spectral assumption on `Cᵀ C`: the concrete columns supply it. -/
theorem rankKTilt_quadratic_margin (n k : ℕ) (C : Matrix (Fin n) (Fin k) ℝ) {δ : ℝ}
    (hC : ∑ i, ∑ j, C i j ^ 2 ≤ 1 - δ) :
    ∀ v : Fin k → ℝ, v ⬝ᵥ (Cᵀ * C) *ᵥ v ≤ (1 - δ) * (v ⬝ᵥ v) := by
  intro v
  rw [dotProduct_transpose_mul_self]
  have hnonneg : 0 ≤ v ⬝ᵥ v := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hsq : ∑ j, v j ^ 2 = v ⬝ᵥ v := by
    simp [dotProduct, sq]
  calc ∑ i, (∑ j, C i j * v j) ^ 2
      ≤ ∑ i, (∑ j, C i j ^ 2) * (∑ j, v j ^ 2) :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i, ∑ j, C i j ^ 2) * (∑ j, v j ^ 2) := by rw [Finset.sum_mul]
    _ = (∑ i, ∑ j, C i j ^ 2) * (v ⬝ᵥ v) := by rw [hsq]
    _ ≤ (1 - δ) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hC hnonneg

/-- **The `δ^{k/2}` floor from the concrete rank-`k` columns.**  If every column is a
unit vector — the coefficient row has squared length `sin² θ i`, the other part being
the packet normal `cos² θ i` — and the total removed length `∑ i, sin² θ i` is at most
`1 - δ`, then the volume is at least `δ^{k/2}`.  The margin fed to
`rankKTilt_volume_floor` is derived from the columns by
`rankKTilt_quadratic_margin`, not assumed. -/
theorem rankKTilt_volume_floor_of_columns (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ)
    (hcol : ∀ i, ∑ j, C i j ^ 2 = Real.sin (θ i) ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    δ ^ ((k : ℝ) / 2) ≤ projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) := by
  have hC : ∑ i, ∑ j, C i j ^ 2 ≤ 1 - δ := by
    simp only [hcol]
    exact hθ
  exact rankKTilt_volume_floor n k U hU hO C θ hδ (rankKTilt_quadratic_margin n k C hC)

/-- **The squared length of a rank-`k` column.**  The packet normal and the gauge part
are orthogonal, so the norm splits into `cos² θ i` from the normal and the squared
coefficient row from the gauge part. -/
theorem norm_sq_rankKTilt (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    ‖rankKTilt n k U C θ i‖ ^ 2 = Real.cos (θ i) ^ 2 + ∑ j, C i j ^ 2 := by
  have hg : (∑ j, C i j • U j) ∈ gaugeSpan n :=
    rankKTilt_gaugePart_mem n k U hU C i
  have horth : inner ℝ
      (Real.cos (θ i) • EuclideanSpace.single (i, (0 : Fin 2)) (1 : ℝ))
      (∑ j, C i j • U j) = 0 := by
    rw [real_inner_smul_left, inner_single_normal_gauge n _ hg i, mul_zero]
  have hnormal :
      ‖Real.cos (θ i) • EuclideanSpace.single (i, (0 : Fin 2)) (1 : ℝ)‖ ^ 2 =
      Real.cos (θ i) ^ 2 := by
    rw [norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs, norm_one, mul_one, sq_abs]
  have hgauge : ‖∑ j, C i j • U j‖ ^ 2 = ∑ j, C i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hO]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      ring
    · intro j' _ hj'
      rw [if_neg hj']
      ring
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [rankKTilt, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← pow_two,
    hnormal, ← pow_two, hgauge]

/-- **A unit column has a coefficient row of squared length `sin² θ i`.**  This
derives the unit-column condition `rankKTilt_volume_floor_of_columns` takes from the
column being a unit vector, using `sin² + cos² = 1`. -/
theorem rankKTilt_coefficient_row_of_unit (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ)
    (hunit : ∀ i, ‖rankKTilt n k U C θ i‖ = 1) (i : Fin n) :
    ∑ j, C i j ^ 2 = Real.sin (θ i) ^ 2 := by
  have h := norm_sq_rankKTilt n k U hU hO C θ i
  rw [hunit i, one_pow] at h
  linarith [Real.sin_sq_add_cos_sq (θ i)]

/-- **The `δ^{k/2}` floor from unit rank-`k` columns.**  The unit-column condition is
now derived from the columns themselves (`rankKTilt_coefficient_row_of_unit`) rather
than assumed, so the only slice inputs left are the unit columns and the total removed
length `∑ i, sin² θ i ≤ 1 - δ`. -/
theorem rankKTilt_volume_floor_of_unit_columns (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ)
    (hunit : ∀ i, ‖rankKTilt n k U C θ i‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    δ ^ ((k : ℝ) / 2) ≤ projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) :=
  rankKTilt_volume_floor_of_columns n k U hU hO C θ
    (rankKTilt_coefficient_row_of_unit n k U hU hO C θ hunit) hδ hθ

/-- The constant-spectrum matrix scaled row-wise to a prescribed angle profile: row `i`
gets the factor `sin (θ i) / √(1 - δ)`, so its squared length is `sin² (θ i)` and the
resulting `rankKTilt` columns are unit vectors. -/
noncomputable def rankKTiltScaledConstantCoefficients (k : ℕ) (δ : ℝ) (θ : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (fun i => Real.sin (θ i) / Real.sqrt (1 - δ)) *
    rankKTiltConstantCoefficients k δ

/-- Each row of the scaled constant matrix has squared length `sin² (θ i)`. -/
theorem coefficient_row_sq_scaledConstant (k : ℕ) {δ : ℝ} (hδ1 : δ < 1)
    (θ : Fin k → ℝ) (i : Fin k) :
    ∑ j, rankKTiltScaledConstantCoefficients k δ θ i j ^ 2 = Real.sin (θ i) ^ 2 := by
  have hsqrt : Real.sqrt (1 - δ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hentry : ∀ a b : Fin k,
      rankKTiltScaledConstantCoefficients k δ θ a b =
        if a = b then Real.sin (θ a) else 0 := by
    intro a b
    simp only [rankKTiltScaledConstantCoefficients, Matrix.mul_apply, Matrix.diagonal_apply,
      rankKTiltConstantCoefficients, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
      by_cases h : a = b
      · subst h
        simp only [if_true, mul_one]
        field_simp
      · simp [h]
    · intro c _ hc
      rw [if_neg (Ne.symm hc)]
      ring
    · intro hc
      exact absurd (Finset.mem_univ a) hc
  rw [Finset.sum_congr rfl fun b _ => by rw [hentry i b]]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    simp
  · intro hb
    exact absurd (Finset.mem_univ i) hb

/-- **The scaled constant matrix gives unit columns at the prescribed angles.**  This is
the `rankKTilt` slice whose coefficient rows have length `sin (θ i)`, built from the
constant-spectrum matrix. -/
theorem norm_rankKTilt_scaledConstant (k : ℕ) {δ : ℝ} (hδ1 : δ < 1)
    (U : Fin k → TiltSpace k) (hU : ∀ j, U j ∈ gaugeSpan k)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0) (θ : Fin k → ℝ)
    (i : Fin k) :
    ‖rankKTilt k k U (rankKTiltScaledConstantCoefficients k δ θ) θ i‖ = 1 := by
  have hsq := norm_sq_rankKTilt k k U hU hO (rankKTiltScaledConstantCoefficients k δ θ)
    θ i
  rw [coefficient_row_sq_scaledConstant k hδ1 θ i] at hsq
  have hsquare : ‖rankKTilt k k U (rankKTiltScaledConstantCoefficients k δ θ) θ i‖ ^ 2 =
      1 := by linarith [Real.sin_sq_add_cos_sq (θ i)]
  rcases sq_eq_one_iff.mp hsquare with h | h
  · exact h
  · linarith [norm_nonneg (rankKTilt k k U (rankKTiltScaledConstantCoefficients k δ θ) θ i)]

/-- **The prescribed-angle slice meets the floor.**  The unit columns are supplied by
`norm_rankKTilt_scaledConstant`, so the only input left is the angle budget
`∑ i, sin² (θ i) ≤ 1 - δ`. -/
theorem rankKTilt_volume_floor_scaledConstant (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (U : Fin k → TiltSpace k) (hU : ∀ j, U j ∈ gaugeSpan k)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0) (θ : Fin k → ℝ)
    (hθ : ∑ i, Real.sin (θ i) ^ 2 ≤ 1 - δ) :
    δ ^ ((k : ℝ) / 2) ≤ projectedVolume (gaugeSpan k)
      (rankKTilt k k U (rankKTiltScaledConstantCoefficients k δ θ) θ) :=
  rankKTilt_volume_floor_of_unit_columns k k U hU hO _ θ
    (fun i => norm_rankKTilt_scaledConstant k hδ1 U hU hO θ i) hδ hθ

/-! ### The angle budget from the concrete gauge projection

`rankKTilt_volume_floor_scaledConstant` takes the angle budget
`∑ i, sin² (θ i) ≤ 1 - δ` as an input.  On this chart the budget is not an abstract
property of the angles: it is the removed length of the concrete gauge projection
`gaugeSpan k` on the slice columns.  `rankKTilt_trace_scaledConstant` identifies the
removed length with `∑ i, sin² (θ i)`, and the uniform tilt profile
`θ i = arcsin √((1 - δ) / k)` makes that removed length exactly `1 - δ`.  The floor
then holds with no angle-budget hypothesis. -/

/-- The unit gauge directions of the concrete rank-`k` chart: the `j`-th second-copy
coordinate vector. -/
def gaugeUnit (k : ℕ) (j : Fin k) : TiltSpace k :=
  EuclideanSpace.single (j, (1 : Fin 2)) (1 : ℝ)

theorem gaugeUnit_mem_gaugeSpan (k : ℕ) (j : Fin k) : gaugeUnit k j ∈ gaugeSpan k :=
  Submodule.subset_span ⟨j, rfl⟩

theorem inner_gaugeUnit (k : ℕ) (j j' : Fin k) :
    inner ℝ (gaugeUnit k j) (gaugeUnit k j') = if j = j' then 1 else 0 := by
  unfold gaugeUnit
  rw [EuclideanSpace.inner_single_left]
  by_cases h : j = j'
  · subst h
    simp
  · simp [EuclideanSpace.single_apply, h]

theorem orthonormal_gaugeUnit (k : ℕ) : Orthonormal ℝ (gaugeUnit k) :=
  orthonormal_iff_ite.mpr (inner_gaugeUnit k)

/-- **The removed length of the concrete scaled-constant slice is the sum of the
squared sines.**  This is `rankKTilt_trace` read on the diagonal coefficient rows: the
concrete gauge projection `gaugeSpan k` removes exactly `∑ i, sin² (θ i)` of squared
length from the slice. -/
theorem rankKTilt_trace_scaledConstant (k : ℕ) {δ : ℝ} (hδ1 : δ < 1)
    (U : Fin k → TiltSpace k) (hU : ∀ j, U j ∈ gaugeSpan k)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0) (θ : Fin k → ℝ) :
    ∑ i, ‖(gaugeSpan k).starProjection
        (rankKTilt k k U (rankKTiltScaledConstantCoefficients k δ θ) θ i)‖ ^ 2 =
      ∑ i, Real.sin (θ i) ^ 2 := by
  rw [rankKTilt_trace k k U hU hO _ θ]
  exact Finset.sum_congr rfl fun i _ => coefficient_row_sq_scaledConstant k hδ1 θ i

/-- The uniform tilt angle that makes the concrete gauge projection remove exactly
`1 - δ` of squared length on `k` modes. -/
noncomputable def uniformTiltAngle (k : ℕ) (δ : ℝ) : Fin k → ℝ :=
  fun _ => Real.arcsin (Real.sqrt ((1 - δ) / k))

theorem sin_sq_uniformTiltAngle {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (i : Fin k) :
    Real.sin (uniformTiltAngle k δ i) ^ 2 = (1 - δ) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 ≤ (1 - δ) / k := div_nonneg (by linarith) hk0.le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 - δ) / k ≤ 1 := by
    rw [div_le_one hk0]
    linarith
  have hsin : Real.sin (Real.arcsin (Real.sqrt ((1 - δ) / k))) =
      Real.sqrt ((1 - δ) / k) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((1 - δ) / k)])
      (Real.sqrt_le_one.mpr hx1)
  rw [uniformTiltAngle, hsin, Real.sq_sqrt hx0]

/-- The uniform profile's total removed length is exactly `1 - δ`, so the angle budget
holds by computation rather than by hypothesis. -/
theorem sum_sin_sq_uniformTiltAngle {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∑ i, Real.sin (uniformTiltAngle k δ i) ^ 2 = 1 - δ := by
  simp only [sin_sq_uniformTiltAngle hk hδ hδ1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

/-- **The `δ^{k/2}` floor with the angle budget proved from the concrete gauge
projection.**  The chart's gauge directions are the concrete `gaugeUnit k`, and the
uniform tilt profile is fixed by `1 - δ`; `rankKTilt_trace_scaledConstant` and
`sum_sin_sq_uniformTiltAngle` show that the concrete projection `gaugeSpan k` removes
exactly `1 - δ`, so `rankKTilt_volume_floor_scaledConstant` applies with no angle-budget
hypothesis. -/
theorem rankKTilt_volume_floor_uniformTilt {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    δ ^ ((k : ℝ) / 2) ≤ projectedVolume (gaugeSpan k)
      (rankKTilt k k (gaugeUnit k)
        (rankKTiltScaledConstantCoefficients k δ (uniformTiltAngle k δ))
        (uniformTiltAngle k δ)) :=
  rankKTilt_volume_floor_scaledConstant k hδ hδ1 (gaugeUnit k)
    (gaugeUnit_mem_gaugeSpan k) (inner_gaugeUnit k) (uniformTiltAngle k δ)
    (le_of_eq (sum_sin_sq_uniformTiltAngle hk hδ hδ1))

/-- The exact density loss of the rank-`k` slice: the reciprocal of its volume,
`(det (1 - Cᵀ C))^{-1/2}`. -/
noncomputable def rankKDensityLoss {n k : ℕ} (C : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ((1 - Cᵀ * C).det) ^ (-(1 / 2) : ℝ)

theorem rankKTilt_volume_mul_rankKDensityLoss (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ)
    (hdet : 0 < (1 - Cᵀ * C : Matrix (Fin k) (Fin k) ℝ).det) :
    projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) * rankKDensityLoss C = 1 := by
  rw [projectedVolume_rankKTilt n k U hU hO C θ, rankKDensityLoss, Real.sqrt_eq_rpow,
    ← Real.rpow_add hdet]
  rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by ring, Real.rpow_zero]

/-- **The rank-`k` slice's SIRK allocation is recovered exactly.**  The reference
allocation `B` equals the slice volume times its exact density loss times `B`: the
volume determinant is literally the price the chart pays for the omitted space. -/
theorem rankKTilt_sirk_budget (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {B : ℝ}
    (hdet : 0 < (1 - Cᵀ * C : Matrix (Fin k) (Fin k) ℝ).det) :
    B = projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) * (rankKDensityLoss C * B) := by
  rw [← mul_assoc, rankKTilt_volume_mul_rankKDensityLoss n k U hU hO C θ hdet, one_mul]

/-- **The chart's SIRK budget prices the rank-`k` slice.**  Read on the eigenvalues of
`Cᵀ C`, the two determinant tests — every eigenvalue at most `c < 1`, total deficit at
most `L` — give `B ≤ √det (1 - Cᵀ C) · chartSirkBudget c L B`.  This is
`chart_sirk_budget_spec` on the rank-`k` slice, so the chart's reference allocation is
exactly the slice's volume times its density loss, with no new pricing constant. -/
theorem rankKTilt_sirk_budget_le_chart (n k : ℕ) (U : Fin k → TiltSpace n)
    (hU : ∀ j, U j ∈ gaugeSpan n)
    (hO : ∀ j j', inner ℝ (U j) (U j') = if j = j' then 1 else 0)
    (C : Matrix (Fin n) (Fin k) ℝ) (θ : Fin n → ℝ) {c L B : ℝ} (hc : c < 1)
    (hpos : ∀ i, 0 ≤ (transpose_mul_self_isHermitian C).eigenvalues i)
    (hlo : ∀ i, (transpose_mul_self_isHermitian C).eigenvalues i ≤ c)
    (htr : ∑ i, (transpose_mul_self_isHermitian C).eigenvalues i ≤ L) (hB : 0 ≤ B) :
    B ≤ projectedVolume (gaugeSpan n) (rankKTilt n k U C θ) * chartSirkBudget c L B := by
  rw [rankKTilt_volume_eq_chartVolume_eigenvalues n k U hU hO C θ]
  exact chart_sirk_budget_spec _ hc hpos hlo htr hB

/-- The rank-one family is the shared-direction slice of `mixTilt`: `k = 1`, direction
`u`, coefficient `C i 0 = sin θ i`. -/
theorem rankKTilt_one_eq_mixTilt (n : ℕ) (u : TiltSpace n) (θ : Fin n → ℝ) :
    rankKTilt n 1 (fun _ => u) (fun i _ => Real.sin (θ i)) θ = mixTilt n u θ := by
  funext i
  simp [rankKTilt, mixTilt]

end RankKMix

end TiltFamily

end

end BookProof.YangMillsGaussDilation
