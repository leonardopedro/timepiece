import BookProof.Qym.ChapterYangMillsGaussDilation

/-! # Magnetic energy and confinement of two spectator coordinates

Two individually commuting spatial modes can have a nonzero mixed colour bracket.
Independence, centering and the two variances determine their exact magnetic cost
for each fixed background connection. The standard Mehler law is one instance.
For correlated trials with flat kinetic energy, completing the curvature square gives a
shifted oscillator on each fibre and a linear potential in the remaining coordinate.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory LineDeriv ProbabilityTheory
open scoped SchwartzMap Matrix

noncomputable section

/-- Curvature components indexed by the two spatial directions and the colour. -/
abbrev CurvatureTensor := Fin 3 → Fin 3 → Fin 3 → Profile

def magneticNormSq (U : CurvatureTensor) : ℝ :=
  (∑ i, ∑ j, ∑ a, mass (U i j a)) / 4

def mixedCurvature (g : ℝ) (S T : Field) : CurvatureTensor := fun i j a =>
  g • (bracket (S i) (T j) a + bracket (T i) (S j) a)

def curvatureVariation (g : ℝ) (A S : Field) : CurvatureTensor := fun i j a =>
  ∂_{axis i} (S j a) - ∂_{axis j} (S i a) + mixedCurvature g A S i j a

def CommutingMode (S : Field) : Prop := ∀ i j a, bracket (S i) (S j) a = 0

/-- Along two commuting modes the only quadratic term is their mixed bracket. -/
theorem curvature_two_modes (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (s t : ℝ) :
    curvature g (A + s • S + t • T) =
      (curvature g A + s • curvatureVariation g A S) +
        t • (curvatureVariation g A T + s • mixedCurvature g S T) := by
  funext i j a
  ext x
  have hs := congrArg (fun u : Profile => u x) (hS i j a)
  have ht := congrArg (fun u : Profile => u x) (hT i j a)
  fin_cases a <;>
    simp [curvature, curvatureVariation, mixedCurvature, lineDerivOp_add, lineDerivOp_smul,
      bracket_apply, cross_apply, Matrix.cons_val] at hs ht ⊢ <;>
    linear_combination g * s^2 * hs + g * t^2 * ht

private theorem magneticNormSq_nonneg (U : CurvatureTensor) : 0 ≤ magneticNormSq U :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by norm_num)

/-- On each affine line, the magnetic square dominates its quadratic part around
a suitable centre, including when that quadratic part vanishes. -/
private theorem magnetic_affine_center (U V : CurvatureTensor) :
    ∃ c : ℝ, ∀ t : ℝ, magneticNormSq V * (t - c)^2 ≤ magneticNormSq (U + t • V) := by
  let k := magneticNormSq V
  let b := (∑ i, ∑ j, ∑ a, 2 * ∫ x, U i j a x * V i j a x) / 4
  have he (t : ℝ) : magneticNormSq (U + t • V) = magneticNormSq U + t^2 * k + t * b := by
    simp only [magneticNormSq, k, b, Pi.add_apply, Pi.smul_apply, mass_add_smul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  by_cases hk : k = 0
  · exact ⟨0, fun t => by simpa [← show k = magneticNormSq V from rfl, hk] using
      magneticNormSq_nonneg (U + t • V)⟩
  let c := -b / (2 * k)
  have hc : 2 * k * c = -b := by dsimp [c]; field_simp
  have hmin := magneticNormSq_nonneg (U + c • V)
  rw [he] at hmin
  refine ⟨c, fun t => ?_⟩
  change k * (t - c)^2 ≤ _
  rw [he]
  nlinarith only [hmin, congrArg (· * t) hc, congrArg (· * c) hc]

/-- Pointwise in the two amplitudes, even for correlated trials. The second centre may
depend on the first coordinate and the background. The mixed coefficient does not. -/
theorem magnetic_spectator_centers (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) : ∃ c : ℝ, ∀ s : ℝ, ∃ d : ℝ, ∀ t : ℝ,
      magneticNormSq (mixedCurvature g S T) * (s - c)^2 * (t - d)^2 ≤
        magnetic g (A + s • S + t • T) := by
  let X := mixedCurvature g S T
  let W := curvatureVariation g A T
  obtain ⟨c, hc⟩ := magnetic_affine_center W X
  refine ⟨c, fun s => ?_⟩
  obtain ⟨d, hd⟩ := magnetic_affine_center
    (curvature g A + s • curvatureVariation g A S) (W + s • X)
  refine ⟨d, fun t => ?_⟩
  change _ ≤ magneticNormSq (curvature g (A + s • S + t • T))
  rw [curvature_two_modes g A S T hS hT]
  exact (mul_le_mul_of_nonneg_right (hc s) (sq_nonneg _)).trans (hd t)

/-- The shifted oscillator inequality for a real Schwartz amplitude in the flat
coordinate. The two coefficients multiply the kinetic and potential squares. -/
theorem flat_shifted_oscillator (u : 𝓢(ℝ, ℝ)) (c a b : ℝ) :
    a * b * (∫ x, (u x)^2) ≤ a^2 * (∫ x, (deriv u x)^2) +
      b^2 * (∫ x, ((x - c) * u x)^2) := by
  let D := SchwartzMap.derivCLM ℝ ℝ u
  let Y := SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x - c) u
  have hY : (Y : ℝ → ℝ) = fun x => (x - c) * u x := by
    exact SchwartzMap.smulLeftCLM_apply
      (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const c)) u
  have hdY (x : ℝ) : deriv Y x = u x + (x - c) * D x := by
    rw [hY]
    simpa [D, SchwartzMap.derivCLM_apply] using
      (((hasDerivAt_id x).sub_const c).mul (u.hasDerivAt x)).deriv
  have pair (f h : 𝓢(ℝ, ℝ)) : Integrable fun x => f x * h x :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f h).integrable
  have ibp := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul Y u
  change (∫ x, Y x * D x) = -∫ x, deriv Y x * u x at ibp
  have hd (x : ℝ) : deriv Y x * u x = u x * u x + Y x * D x := by
    rw [hdY, congrFun hY x]
    ring
  simp_rw [hd] at ibp
  rw [integral_add (pair u u) (pair Y D)] at ibp
  have hpos : 0 ≤ ∫ x : ℝ, (a * D x + b * Y x)^2 := integral_nonneg fun _ => sq_nonneg _
  have he (x : ℝ) : (a * D x + b * Y x)^2 =
      a^2 * (D x * D x) + b^2 * (Y x * Y x) + (2*a*b) * (Y x * D x) := by ring
  simp_rw [he] at hpos
  rw [integral_add (f := fun x => a^2 * (D x * D x) + b^2 * (Y x * Y x))
    (((pair D D).const_mul _).add ((pair Y Y).const_mul _)) ((pair Y D).const_mul _),
    integral_add ((pair D D).const_mul _) ((pair Y Y).const_mul _)] at hpos
  simp only [integral_const_mul] at hpos
  change a * b * (∫ x, (u x)^2) ≤ a^2 * (∫ x, (D x)^2) + b^2 * (∫ x, ((x-c)*u x)^2)
  have ev (x : ℝ) : (x - c) * u x = Y x := (congrFun hY x).symm
  simp only [ev, sq]
  nlinarith only [hpos, congrArg (· * (a*b)) ibp]

/-- A linear potential confines a compactly supported amplitude at any centre and scale.
The bounded multiplier is the sine of the rescaled coordinate. -/
theorem flat_linear_well (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (c r : ℝ) (hr : 0 < r) :
    (∫ x, (u x)^2) ≤ r^2 * (∫ x, (deriv u x)^2) + (2/r) * ∫ x, |x-c| * (u x)^2 := by
  let y (x : ℝ) := (x-c)/r
  let J (x : ℝ) := r * Real.sin (y x) * (u x)^2
  have hc : ContDiff ℝ 1 J := by dsimp [J, y]; fun_prop
  have hj : HasCompactSupport J := by
    simpa [J, sq] using (hs.mul_left (f := u)).mul_left (f := fun x => r * Real.sin (y x))
  have hI : Integrable (deriv J) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hj.deriv
  have hJ := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hc.differentiable (by norm_num) x).hasDerivAt) hI
    (hc.continuous.integrable_of_hasCompactSupport hj)
  have hU : Integrable fun x => (u x)^2 :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hs.mul_left (f := u))
  have hD : Integrable fun x => (deriv u x)^2 := by
    apply ((hu.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
    simpa [sq] using hs.deriv.mul_left (f := deriv u)
  have hP : Integrable fun x => |x-c| * (u x)^2 := by
    have hcont := hu.continuous
    apply (show Continuous (fun x => |x-c| * (u x)^2) by fun_prop).integrable_of_hasCompactSupport
    simpa [sq] using (hs.mul_left (f := u)).mul_left (f := fun x => |x-c|)
  have point (x : ℝ) : (u x)^2 ≤
      (r^2 * (deriv u x)^2 + (2/r) * (|x-c| * (u x)^2)) + deriv J x := by
    have hd := (((hasDerivAt_id x).sub_const c).div_const r).sin.const_mul r
    have hdJ := (hd.mul (((hu.differentiable (by norm_num) x).hasDerivAt).pow 2)).deriv
    change deriv J x = _ at hdJ
    have hjx : deriv J x = Real.cos (y x) * (u x)^2 +
        2 * r * Real.sin (y x) * u x * deriv u x := by
      rw [hdJ]
      dsimp [y]
      field_simp [hr.ne']
    rw [hjx]
    have hcos : 1 - Real.cos (y x) ≤ |y x| := by
      have hc0 := (abs_le.mp (Real.abs_cos_sub_cos_le (y x) 0)).1
      simp only [Real.cos_zero, sub_zero] at hc0
      linarith only [hc0]
    have hsin : (Real.sin (y x))^2 ≤ |y x| := by
      nlinarith only [mul_le_mul (Real.abs_sin_le_one (y x)) (Real.abs_sin_le_abs (x := y x))
        (abs_nonneg _) zero_le_one, sq_abs (Real.sin (y x))]
    have hy : |y x| = |x-c| / r := by simp [y, abs_div, abs_of_pos hr]
    have bound := mul_le_mul_of_nonneg_right (show 1 ≤ 2*|y x| +
      Real.cos (y x) - (Real.sin (y x))^2 by linarith only [hcos, hsin]) (sq_nonneg (u x))
    have hp : (2/r) * (|x-c| * (u x)^2) = 2 * |y x| * (u x)^2 := by rw [hy]; ring
    rw [hp]
    nlinarith only [bound, sq_nonneg (r * deriv u x + Real.sin (y x) * u x)]
  have h := integral_mono hU (((hD.const_mul _).add (hP.const_mul _)).add hI) point
  simp only [Pi.add_apply] at h
  rw [integral_add (f := fun x => r^2 * (deriv u x)^2 + (2/r) * (|x-c| * (u x)^2))
    ((hD.const_mul _).add (hP.const_mul _)) hI, integral_add (hD.const_mul _) (hP.const_mul _),
    integral_const_mul, integral_const_mul, hJ, add_zero] at h
  exact h

/-- A centred coefficient with finite second moment. Its variance may depend on the cutoff. -/
structure SpectatorLaw (μ : Measure ℝ) (v : ℝ) : Prop where
  memLp : MemLp id 2 μ
  mean : ∫ t : ℝ, t ∂μ = 0
  second : ∫ t : ℝ, t^2 ∂μ = v

theorem standardGaussian_spectatorLaw : SpectatorLaw (gaussianReal 0 1) 1 := by
  refine ⟨memLp_id_gaussianReal 2, by simp [integral_id_gaussianReal], ?_⟩
  have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) measurable_id.aemeasurable
  simpa [id_def, integral_id_gaussianReal] using h.symm

/-- The measured coordinate of a uniform finite rational packet. -/
def finiteCoordinateLaw {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ) : Measure ℝ :=
  ((PMF.uniformOfFintype Ω).map fun x => (f x : ℝ)).toMeasure

instance {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ) :
    IsProbabilityMeasure (finiteCoordinateLaw f) := PMF.toMeasure.isProbabilityMeasure _

/-- Only the first two rational sums are needed to pass the finite packet to the
spatial energy formula. -/
theorem finiteCoordinate_spectatorLaw {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ)
    (h₁ : ∑ x, f x = 0) (h₂ : ∑ x, (f x) ^ 2 = Fintype.card Ω) :
    SpectatorLaw (finiteCoordinateLaw f) 1 := by
  letI : MeasurableSpace Ω := ⊤
  haveI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let p := PMF.uniformOfFintype Ω
  have hf : Measurable (fun x => (f x : ℝ)) := measurable_of_finite _
  have he : finiteCoordinateLaw f = p.toMeasure.map (fun x => (f x : ℝ)) :=
    (PMF.toMeasure_map _ p hf).symm
  rw [he]
  refine ⟨(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 ?_, ?_, ?_⟩
  · exact (integrable_map_measure (by fun_prop) hf.aemeasurable).2 (.of_finite)
  · rw [integral_map hf.aemeasurable (by fun_prop), p.integral_eq_sum]
    simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← Finset.mul_sum, ← Rat.cast_sum, h₁, Rat.cast_zero, mul_zero]
  · rw [integral_map hf.aemeasurable (by fun_prop), p.integral_eq_sum]
    simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← Finset.mul_sum, ← Rat.cast_pow, ← Rat.cast_sum, h₂, Rat.cast_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

private theorem affine_mass_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (h : SpectatorLaw μ v) (u w : Profile) :
    Integrable (fun t : ℝ => mass (u + t • w)) μ := by
  simp only [mass_add_smul]
  exact ((integrable_const _).add (h.memLp.integrable_sq.mul_const _)).add
    ((h.memLp.integrable (by norm_num)).mul_const _)

private theorem affine_mass_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (h : SpectatorLaw μ v) (u w : Profile) :
    (∫ t : ℝ, mass (u + t • w) ∂μ) = mass u + v * mass w := by
  have hi : Integrable (fun t : ℝ => t) μ := h.memLp.integrable (by norm_num)
  have hi₂ : Integrable (fun t : ℝ => t^2) μ := h.memLp.integrable_sq
  simp only [mass_add_smul]
  rw [integral_add (f := fun t => mass u + t^2 * mass w)
      ((integrable_const _).add (hi₂.mul_const _)) (hi.mul_const _),
    integral_add (f := fun _ => mass u) (integrable_const _) (hi₂.mul_const _)]
  simp [integral_mul_const, h.mean, h.second]

private theorem affine_magnetic_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (h : SpectatorLaw μ v) (U V : CurvatureTensor) :
    Integrable (fun t : ℝ => magneticNormSq (U + t • V)) μ := by
  apply Integrable.div_const
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun a _ => affine_mass_integrable h (U i j a) (V i j a)

private theorem affine_magnetic_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (h : SpectatorLaw μ v) (U V : CurvatureTensor) :
    (∫ t : ℝ, magneticNormSq (U + t • V) ∂μ) = magneticNormSq U + v * magneticNormSq V := by
  simp only [magneticNormSq, Pi.add_apply, Pi.smul_apply, integral_div]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun a _ => affine_mass_integrable h (U i j a) (V i j a)]
  simp_rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun a _ =>
    affine_mass_integrable h _ _), integral_finset_sum _ (fun a _ => affine_mass_integrable h _ _),
    affine_mass_integral h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Exact iterated product average of the unshifted magnetic form. -/
theorem magnetic_two_spectators {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {v w : ℝ} (hμ : SpectatorLaw μ v) (hν : SpectatorLaw ν w)
    (g : ℝ) (A S T : Field) (hS : CommutingMode S) (hT : CommutingMode T) :
    (∫ s, ∫ t, magnetic g (A + s • S + t • T) ∂ν ∂μ) =
      magnetic g A + v * magneticNormSq (curvatureVariation g A S) +
      w * (magneticNormSq (curvatureVariation g A T) +
        v * magneticNormSq (mixedCurvature g S T)) := by
  change (∫ s, ∫ t, magneticNormSq (curvature g (A + s • S + t • T)) ∂ν ∂μ) = _
  simp_rw [curvature_two_modes g A S T hS hT, affine_magnetic_integral hν]
  rw [integral_add (affine_magnetic_integrable hμ _ _)
    ((affine_magnetic_integrable hμ _ _).const_mul w), integral_const_mul,
    affine_magnetic_integral hμ, affine_magnetic_integral hμ]
  rfl

private theorem continuous_mass : Continuous mass := by
  have he (u : Profile) : mass u = ‖u.toLp 2 volume‖^2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [u.coeFn_toLp 2 volume] with x hx
    simp [hx, sq]
  simp_rw [show mass = fun u : Profile => ‖u.toLp 2 volume‖^2 from funext he]
  fun_prop

theorem continuous_magneticNormSq : Continuous magneticNormSq := by
  unfold magneticNormSq
  have hm := continuous_mass
  fun_prop

/-- For every background the flat kinetic energy in the second coordinate and the
unshifted magnetic energy dominate a linear well in the first coordinate. The amplitude
on each slice is arbitrary, so no independence hypothesis occurs. -/
theorem spectator_fiber_confinement (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (b : ℝ) : ∃ c : ℝ, ∀ s : ℝ, ∀ u : 𝓢(ℝ, ℝ),
      HasCompactSupport u →
      b * (Real.sqrt (magneticNormSq (mixedCurvature g S T)) * |s-c|) * (∫ t, (u t)^2) ≤
        b^2 * (∫ t, (deriv u t)^2) + ∫ t, magnetic g (A + s • S + t • T) * (u t)^2 := by
  let K := magneticNormSq (mixedCurvature g S T)
  have hK : 0 ≤ K := magneticNormSq_nonneg _
  obtain ⟨c, hc⟩ := magnetic_spectator_centers g A S T hS hT
  refine ⟨c, fun s u hu => ?_⟩
  obtain ⟨d, hd⟩ := hc s
  apply (flat_shifted_oscillator u d b (Real.sqrt K * |s-c|)).trans
  apply add_le_add_right
  rw [← integral_const_mul]
  have hB : Continuous (fun t : ℝ => magnetic g (A + s • S + t • T)) := by
    change Continuous (fun t : ℝ => magneticNormSq (curvature g (A + s • S + t • T)))
    simp_rw [curvature_two_modes g A S T hS hT]
    exact continuous_magneticNormSq.comp (by fun_prop)
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · apply (hB.mul (u.continuous.pow 2)).integrable_of_hasCompactSupport
    simpa [sq] using (hu.mul_left (f := u)).mul_left (f := fun t => magnetic g (A + s • S + t • T))
  · apply Filter.Eventually.of_forall
    intro t
    simpa only [mul_pow, Real.sq_sqrt hK, sq_abs, ← mul_assoc] using
      mul_le_mul_of_nonneg_right (hd t) (sq_nonneg (u t))

private theorem magnetic_two_modes_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {v w : ℝ} (hμ : SpectatorLaw μ v) (hν : SpectatorLaw ν w)
    (U V W X : CurvatureTensor) :
    Integrable (fun p : ℝ × ℝ => magneticNormSq
      ((U + p.1 • V) + p.2 • (W + p.1 • X))) (μ.prod ν) := by
  have hc : Continuous (fun p : ℝ × ℝ => (U + p.1 • V) + p.2 • (W + p.1 • X)) := by
    fun_prop
  apply (integrable_prod_iff (continuous_magneticNormSq.comp hc).aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun s => affine_magnetic_integrable hν (U + s • V) (W + s • X), ?_⟩
  change Integrable (fun s : ℝ => ∫ t : ℝ, ‖magneticNormSq
    ((U + s • V) + t • (W + s • X))‖ ∂ν) μ
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (magneticNormSq_nonneg _), affine_magnetic_integral hν]
  exact (affine_magnetic_integrable hμ _ _).add ((affine_magnetic_integrable hμ _ _).const_mul w)

/-- The two-coordinate energy is integrable for the actual product measure. -/
theorem magnetic_spectator_product {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {v w : ℝ} (hμ : SpectatorLaw μ v) (hν : SpectatorLaw ν w)
    (g : ℝ) (A S T : Field) (hS : CommutingMode S) (hT : CommutingMode T) :
    (∫ p : ℝ × ℝ, magnetic g (A + p.1 • S + p.2 • T) ∂(μ.prod ν)) =
      ∫ s, ∫ t, magnetic g (A + s • S + t • T) ∂ν ∂μ := by
  apply integral_prod
  change Integrable (fun p : ℝ × ℝ => magneticNormSq
    (curvature g (A + p.1 • S + p.2 • T))) _
  simp_rw [curvature_two_modes g A S T hS hT]
  exact magnetic_two_modes_integrable hμ hν _ _ _ _

private theorem mixedCurvature_zero (g : ℝ) (S : Field) : mixedCurvature g 0 S = 0 := by
  funext i j a
  ext x
  fin_cases a <;> simp [mixedCurvature, bracket_apply, cross_apply, Matrix.cons_val]

private theorem magnetic_zero (g : ℝ) : magnetic g 0 = 0 := by
  have he (i j a : Fin 3) : curvature g 0 i j a = 0 := by
    ext x
    simp [curvature, bracket_apply]
  simp [magnetic, he, mass]

/-- If the head has zero mixed curvature with each spectator, subtracting the same
two-mode reference energy leaves exactly the head magnetic energy. -/
theorem magnetic_spectator_reference_difference {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {v w : ℝ} (hμ : SpectatorLaw μ v) (hν : SpectatorLaw ν w)
    (g : ℝ) (A S T : Field) (hS : CommutingMode S) (hT : CommutingMode T)
    (hAS : mixedCurvature g A S = 0) (hAT : mixedCurvature g A T = 0) :
    (∫ p : ℝ × ℝ, magnetic g (A + p.1 • S + p.2 • T) ∂(μ.prod ν)) -
      (∫ p : ℝ × ℝ, magnetic g (p.1 • S + p.2 • T) ∂(μ.prod ν)) = magnetic g A := by
  have he (R : Field) (hR : mixedCurvature g A R = 0) :
      curvatureVariation g A R = curvatureVariation g 0 R := by
    funext i j a
    unfold curvatureVariation
    rw [hR, mixedCurvature_zero]
  have ref := (magnetic_spectator_product hμ hν g 0 S T hS hT).trans
    (magnetic_two_spectators hμ hν g 0 S T hS hT)
  simp only [zero_add, magnetic_zero] at ref
  rw [magnetic_spectator_product hμ hν g A S T hS hT, magnetic_two_spectators hμ hν g A S T hS hT,
    ref, he S hAS, he T hAT]
  ring

/-- Project to a single Lie-algebra colour without changing the spatial profile. -/
def colourPart (c : Fin 3) (S : Field) : Field := fun i b => if b = c then S i b else 0

theorem colourPart_commuting (c : Fin 3) (S : Field) : CommutingMode (colourPart c S) := by
  intro i j a
  ext x
  fin_cases c <;> fin_cases a <;> simp [bracket_apply, cross_apply, Matrix.cons_val, colourPart]

theorem colourPart_divergenceFree (c : Fin 3) {S : Field} (hS : DivergenceFree S) :
    DivergenceFree (colourPart c S) := by
  intro a
  by_cases ha : a = c
  · simpa only [colourPart, if_pos ha] using hS a
  · simp [colourPart, ha]

/-- Each stream colour commutes separately. Together they have positive magnetic energy
in their mixed curvature component for every nonzero coupling. -/
theorem stream_mixed_positive {g : ℝ} (hg : g ≠ 0) :
    0 < magneticNormSq (mixedCurvature g (colourPart 0 (streamField testStream))
      (colourPart 1 (streamField testStream))) := by
  let X := mixedCurvature g (colourPart 0 (streamField testStream))
    (colourPart 1 (streamField testStream))
  have hx : X 0 2 2 0 = g := by
    simp [X, mixedCurvature, colourPart, bracket_apply, cross_apply, Matrix.cons_val,
      streamField, testStream_derivative]
  have hp : 0 < mass (X 0 2 2) := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space)) ((X 0 2 2).continuous.pow 2)
    · exact ((X 0 2 2).memLp 2).integrable_sq
    · exact fun _ => sq_nonneg _
    · simp [hx, hg]
  have hn (i j a : Fin 3) : 0 ≤ mass (X i j a) := integral_nonneg fun _ => sq_nonneg _
  have row (i j : Fin 3) := Finset.sum_nonneg (s := Finset.univ) fun a _ => hn i j a
  have plane (i : Fin 3) := Finset.sum_nonneg (s := Finset.univ) fun j _ => row i j
  apply div_pos _ (by norm_num)
  exact hp.trans_le <| (Finset.single_le_sum (fun a _ => hn 0 2 a) (Finset.mem_univ 2)).trans
    ((Finset.single_le_sum (fun j _ => row 0 j) (Finset.mem_univ 2)).trans
      (Finset.single_le_sum (fun i _ => plane i) (Finset.mem_univ 0)))

/-- The mixed cost survives every choice of fixed background. -/
theorem spectator_cost_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v w : ℝ} (hμ : SpectatorLaw μ v) (hν : SpectatorLaw ν w) (g : ℝ) (A S T : Field)
    (hS : CommutingMode S) (hT : CommutingMode T) :
    v * w * magneticNormSq (mixedCurvature g S T) ≤
      ∫ s, ∫ t, magnetic g (A + s • S + t • T) ∂ν ∂μ := by
  rw [magnetic_two_spectators hμ hν g A S T hS hT]
  have hv : 0 ≤ v := hμ.second ▸ integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ w := hν.second ▸ integral_nonneg fun _ => sq_nonneg _
  have hA := magneticNormSq_nonneg (curvature g A)
  change 0 ≤ magnetic g A at hA
  linarith [mul_nonneg hv (magneticNormSq_nonneg (curvatureVariation g A S)),
    mul_nonneg hw (magneticNormSq_nonneg (curvatureVariation g A T))]

/-- Reweighting an independent head preserves the spectator floor. The hypothesis on the
averaged energy is precisely the finiteness required by the real Bochner integral. -/
theorem spectator_cost_le_head_average {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v w : ℝ} (hμ : SpectatorLaw μ v) (hν : SpectatorLaw ν w) (g : ℝ) (A : Ω → Field)
    (S T : Field) (hS : CommutingMode S) (hT : CommutingMode T)
    (hE : Integrable (fun x => ∫ p : ℝ × ℝ, magnetic g (A x + p.1 • S + p.2 • T)
      ∂(μ.prod ν)) ρ) :
    v * w * magneticNormSq (mixedCurvature g S T) ≤
      ∫ x, ∫ p : ℝ × ℝ, magnetic g (A x + p.1 • S + p.2 • T) ∂(μ.prod ν) ∂ρ := by
  calc
    _ = ∫ _ : Ω, v * w * magneticNormSq (mixedCurvature g S T) ∂ρ := by simp
    _ ≤ _ := integral_mono (integrable_const _) hE fun x => by
      rw [magnetic_spectator_product hμ hν g (A x) S T hS hT]
      exact spectator_cost_le hμ hν g (A x) S T hS hT

end

end BookProof.YangMillsGaussDilation
