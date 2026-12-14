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

theorem continuous_mass : Continuous mass := by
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

private theorem stream_mixed_positive_of_derivatives {g : ℝ} (hg : g ≠ 0) (u v : Profile)
    (hu : (∂_{axis 1} u) 0 = 1) (hv : (∂_{axis 1} v) 0 = 1) :
    0 < magneticNormSq (mixedCurvature g (colourPart 0 (streamField u))
      (colourPart 1 (streamField v))) := by
  let X := mixedCurvature g (colourPart 0 (streamField u))
    (colourPart 1 (streamField v))
  have hx : X 0 2 2 0 = g := by
    simp [X, mixedCurvature, colourPart, bracket_apply, cross_apply, Matrix.cons_val,
      streamField, hu, hv]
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

/-- Each stream colour commutes separately. Together they have positive magnetic energy
in their mixed curvature component for every nonzero coupling. -/
theorem stream_mixed_positive {g : ℝ} (hg : g ≠ 0) :
    0 < magneticNormSq (mixedCurvature g (colourPart 0 (streamField testStream))
      (colourPart 1 (streamField testStream))) :=
  stream_mixed_positive_of_derivatives hg _ _ testStream_derivative testStream_derivative

/-- A wider compact stream, equal to the second coordinate throughout the support of
the inner packet. Its first-colour velocity there points along the first spatial axis. -/
def outerStream : Profile :=
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  let f : Space → ℝ := fun x => b x * x 1
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right
  hc.toSchwartzMap (b.contDiff.mul (contDiff_apply ℝ ℝ 1))

theorem outerStream_deriv {x : Space} (hx : ‖x‖ < 3) (i : Fin 3) :
    (∂_{axis i} outerStream) x = axis i 1 := by
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  let p : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hb : x ∈ Metric.ball 0 b.rIn := by simpa [Metric.mem_ball, b] using hx
  have he : (outerStream : Space → ℝ) =ᶠ[nhds x] p := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with z hz
    change b z * z 1 = z 1
    rw [show b z = 1 from hz, one_mul]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq, p.fderiv]
  rfl

private theorem innerStream_deriv {x : Space} (hx : 2 < ‖x‖) (i : Fin 3) :
    (∂_{axis i} testStream) x = 0 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, by norm_num⟩
  have he : (testStream : Space → ℝ) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    change b z * z 1 = 0
    rw [b.zero_of_le_dist (by simpa [b] using hz.le), zero_mul]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq]
  simp

private theorem stream_derivatives_disjoint (x : Space) :
    (∂_{axis 0} outerStream) x = 0 ∨ (∂_{axis 2} testStream) x = 0 := by
  by_cases hx : ‖x‖ < 3
  · left
    rw [outerStream_deriv hx]
    simp [axis]
  · exact Or.inr (innerStream_deriv (by linarith) 2)

theorem streamSpatial_pair_zero (x : Space) :
    ∑ i, streamField outerStream i 0 x * streamField testStream i 1 x = 0 := by
  rcases stream_derivatives_disjoint x with h | h <;>
    simp [Fin.sum_univ_three, streamField, Matrix.cons_val, h]

/-- Two independent amplitude coordinates with spatially orthogonal velocities wherever
the two colours overlap. -/
def nestedStreamPlane (s t : ℝ) : Field :=
  s • colourPart 0 (streamField outerStream) + t • colourPart 1 (streamField testStream)

/-- Every velocity in this plane has zero loss to the complete local Gauss tangent space
at every background in the same plane. -/
theorem nestedStreamPlane_horizontal (g s t u v : ℝ) :
    horizontalSq g (nestedStreamPlane s t) (nestedStreamPlane u v) =
      fieldMass (nestedStreamPlane u v) := by
  apply horizontalSq_of_rotation_orthogonal
  · intro a
    have hs := colourPart_divergenceFree 0 (streamField_divergenceFree outerStream) a
    have ht := colourPart_divergenceFree 1 (streamField_divergenceFree testStream) a
    simp only [nestedStreamPlane, Pi.add_apply, Pi.smul_apply, lineDerivOp_add,
      lineDerivOp_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hs, ht, smul_zero, add_zero]
  · intro ω x
    rcases stream_derivatives_disjoint x with h | h <;>
      simp [Fin.sum_univ_three, nestedStreamPlane, colourPart, streamField, bracket_apply,
        cross_apply, Matrix.cons_val, h]

/-- The spatial orthogonality leaves a nonzero curvature component at the common core. -/
theorem nestedStreamPlane_mixed_positive {g : ℝ} (hg : g ≠ 0) :
    0 < magneticNormSq (mixedCurvature g (colourPart 0 (streamField outerStream))
      (colourPart 1 (streamField testStream))) := by
  apply stream_mixed_positive_of_derivatives hg _ _ _ testStream_derivative
  rw [outerStream_deriv (x := 0) (by simp)]
  simp [axis]

theorem fieldMass_pos_of_component (A : Field) (i a : Fin 3) (x : Space)
    (hx : A i a x ≠ 0) : 0 < fieldMass A := by
  have hp : 0 < mass (A i a) := integral_pos_of_integrable_nonneg_nonzero (x := x)
    ((A i a).continuous.pow 2) (((A i a).memLp 2).integrable_sq)
    (fun _ => sq_nonneg _) (pow_ne_zero _ hx)
  have hn (j b) : 0 ≤ mass (A j b) := integral_nonneg fun _ => sq_nonneg _
  exact hp.trans_le <| (Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun b _ => hn j b) (Finset.mem_univ i))

theorem nestedStreamPlane_masses_pos :
    0 < fieldMass (colourPart 0 (streamField outerStream)) ∧
      0 < fieldMass (colourPart 1 (streamField testStream)) := by
  constructor
  · apply fieldMass_pos_of_component _ 0 0 0
    change (∂_{axis 1} outerStream) 0 ≠ 0
    rw [outerStream_deriv (by simp)]
    simp [axis]
  · apply fieldMass_pos_of_component _ 2 1 0
    change (∂_{axis 1} testStream) 0 ≠ 0
    rw [testStream_derivative]
    exact one_ne_zero

/-- Put the inner stream's second-colour spatial profile in the third colour. -/
def frozenStreamColour (i : Fin 3) : Gauge := ![0, 0, streamField testStream i 1]

/-- The compact colour rotation is constant across the inner stream support. -/
def streamCutoff : Profile :=
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

def streamRotation : Gauge := ![streamCutoff, 0, 0]

def streamTranslation (i a : Fin 3) : Profile := ∂_{axis i} (streamRotation a)

theorem streamCutoff_mul (i : Fin 3) (x : Space) :
    streamCutoff x * streamField testStream i 1 x = streamField testStream i 1 x := by
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  by_cases hx : ‖x‖ ≤ 3
  · have hb : streamCutoff x = 1 :=
      b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, b] using hx)
    rw [hb, one_mul]
  · have hz := innerStream_deriv (x := x) (by linarith : 2 < ‖x‖)
    fin_cases i <;> simp [streamField, Matrix.cons_val, hz]

theorem streamTranslation_mass_pos : 0 < fieldMass streamTranslation := by
  by_contra! h
  have hd (x : Space) : fderiv ℝ (streamCutoff : Space → ℝ) x = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have haxis (i : Fin 3) : fderiv ℝ (streamCutoff : Space → ℝ) x (axis i) = 0 := by
      by_contra hn
      exact h.not_gt (fieldMass_pos_of_component streamTranslation i 0 x hn)
    rw [pi_eq_sum_univ' w, map_sum]
    dsimp only [axis] at haxis
    simp [haxis]
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  let z : Space := fun _ => 5
  have h0 : streamCutoff 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hz : streamCutoff z = 0 := b.zero_of_le_dist (by
    have hz' := norm_le_pi_norm z (0 : Fin 3)
    change 4 ≤ dist z 0
    rw [dist_zero_right]
    exact le_trans (by norm_num [z]) hz')
  have he := is_const_of_fderiv_eq_zero (streamCutoff.smooth 1 |>.differentiable (by simp))
    hd 0 z
  linarith

/-- The two spectator coordinates and the independent third-colour amplitude. -/
def streamChart (s t R : ℝ) (i : Fin 3) : Gauge :=
  ![s • streamField outerStream i 0, t • streamField testStream i 1, R • streamField testStream i 1]

theorem streamChart_divFree (s t R : ℝ) : DivergenceFree (streamChart s t R) := by
  intro a
  fin_cases a <;> simp [streamChart, Matrix.cons_val, lineDerivOp_smul, ← Finset.smul_sum,
    streamField_divergenceFree outerStream 0, streamField_divergenceFree testStream 1]

theorem streamChart_mass (s t R : ℝ) :
    fieldMass (streamChart s t R) = fieldMass (colourPart 0 (streamField outerStream)) * s ^ 2 +
      fieldMass (colourPart 1 (streamField testStream)) * (t ^ 2 + R ^ 2) := by
  have scale (c : ℝ) (p : Profile) : mass (c • p) = c ^ 2 * mass p := by
    simp [mass, mul_pow, integral_const_mul]
  have zeroMass : mass 0 = 0 := by simp [mass]
  simp [fieldMass, Fin.sum_univ_three, streamChart, colourPart, Matrix.cons_val, scale, zeroMass]
  ring

/-- Exact squared tangent cost before minimizing the one real gauge parameter.
The colour rotation mixes the two amplitudes with the same inner spatial profile. -/
theorem streamChart_rotation_cost (g s t R u v w q : ℝ) :
    tangentCost g (streamChart s t R) (streamChart u v w) (q • streamRotation) =
      fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 +
      fieldMass (colourPart 1 (streamField testStream)) *
        ((v - q*g*R) ^ 2 + (w + q*g*t) ^ 2) + fieldMass streamTranslation * q ^ 2 := by
  let V := streamChart u (v - q*g*R) (w + q*g*t)
  have he (i a : Fin 3) : streamChart u v w i a - gauss g (streamChart s t R)
      (q • streamRotation) i a = V i a - gauss 0 ((0 : ℝ) • V) (q • streamRotation) i a := by
    ext x
    fin_cases a <;>
      simp [V, gauss, bracket_apply, cross_apply, streamChart, Matrix.cons_val, streamRotation]
    · linear_combination -(q*g*R) * streamCutoff_mul i x
    · linear_combination q*g*t * streamCutoff_mul i x
  have hz (i a : Fin 3) : gauss 0 ((0 : ℝ) • V) (q • streamRotation) i a =
      q • streamTranslation i a := by simp [gauss, streamTranslation, lineDerivOp_smul]
  have hmass : fieldMass (gauss 0 ((0 : ℝ) • V) (q • streamRotation)) =
      fieldMass streamTranslation * q ^ 2 := by
    rw [mul_comm _ (q ^ 2)]
    simp only [fieldMass, hz, mass, SchwartzMap.smul_apply, smul_eq_mul, mul_pow,
      integral_const_mul, Finset.mul_sum]
  calc
    _ = tangentCost 0 ((0 : ℝ) • V) V (q • streamRotation) := by simp only [tangentCost, he]
    _ = _ := by
      rw [ray_cost_pythagoras 0 0 V (streamChart_divFree _ _ _), hmass, streamChart_mass]

/-- Every gauge tangent pairs with a stream velocity through its angular component. -/
theorem streamChart_pair_ratio (g s t R u v w : ℝ) (ω : Gauge) :
    let A := streamChart s t R
    let V := streamChart u v w
    let W := streamChart 0 R (-t)
    let θ := (R*v-t*w)/(R^2+t^2)
    fieldPair V (gauss g A ω) = θ * fieldPair W (gauss g A ω) := by
  intro A V W θ
  have hθ : θ*(R^2+t^2) = R*v-t*w := by
    by_cases h : R^2+t^2 = 0
    · have hR : R = 0 := by nlinarith [sq_nonneg t, sq_nonneg R]
      have ht : t = 0 := by nlinarith [sq_nonneg R, sq_nonneg t]
      simp [hR, ht]
    · exact div_mul_cancel₀ _ h
  let v' := v-θ*R
  let w' := w+θ*t
  have hrad : v'*R - w'*t = 0 := by dsimp [v',w']; linear_combination -hθ
  have hsplit : V - θ • W = streamChart u v' w' := by
    funext i a
    fin_cases a <;> simp [V, W, streamChart, Matrix.cons_val, v', w', sub_smul, add_smul,
      smul_smul]
  apply sub_eq_zero.mp
  rw [← fieldPair_smul_left, ← fieldPair_sub_left, hsplit]
  apply fieldPair_gauss_zero _ _ _ _ (streamChart_divFree _ _ _)
  intro x
  let X (i : Fin 3) := streamField outerStream i 0 x
  let Y (i : Fin 3) := streamField testStream i 1 x
  have hxy : ∑ i, X i * Y i = 0 := streamSpatial_pair_zero x
  let k := (u*t-s*v')*ω 2 x+(s*w'-u*R)*ω 1 x
  have hterm (i : Fin 3) : (∑ a, streamChart u v' w' i a x * bracket (A i) ω a x) =
      k * (X i * Y i) := by
    simp [Fin.sum_univ_three, A, k, X, Y, streamChart, bracket_apply, cross_apply, Matrix.cons_val]
    linear_combination (ω 0 x * (streamField testStream i 1 x)^2) * hrad
  simp only [hterm, ← Finset.mul_sum, hxy, mul_zero]

/-- For unrestricted local gauge parameters the loss in the full three-dimensional
quadratic form is determined by one angular velocity, including at the colour axis. -/
theorem streamChart_full_horizontal (g s t R u v w : ℝ) :
    let A := streamChart s t R
    let V := streamChart u v w
    let W := streamChart 0 R (-t)
    let θ := (R*v-t*w)/(R^2+t^2)
    horizontalSq g A V = fieldMass V + θ^2*(horizontalSq g A W - fieldMass W) := by
  intro A V W θ
  exact horizontalSq_of_pair_ratio g A V W θ (streamChart_pair_ratio g s t R u v w)

/-- Squared inner spatial profile, used to average the first-colour gauge parameter. -/
def streamWeight (x : Space) : ℝ := ∑ i, (streamField testStream i 1 x)^2

theorem streamWeight_eq_zero_of_lt_norm {x : Space} (hx : 2 < ‖x‖) : streamWeight x = 0 := by
  simp [streamWeight, Fin.sum_univ_three, streamField, Matrix.cons_val, innerStream_deriv hx]

def streamMean (f : Profile) : ℝ :=
  (∫ x, f x * streamWeight x) / fieldMass (colourPart 1 (streamField testStream))

/-- The angular packet detects exactly the weighted first-colour mean of the parameter. -/
theorem streamChart_angular_pair (g s t R : ℝ) (ω : Gauge) :
    let A := streamChart s t R
    let W := streamChart 0 R (-t)
    fieldPair W (gauss g A ω) = (g * streamMean (ω 0)) * fieldMass W := by
  intro A W
  rw [fieldPair_gauss_of_divFree _ _ _ _ (streamChart_divFree _ _ _), fieldPair_eq_integral]
  have he (x : Space) : (∑ i, ∑ a, W i a x * bracket (A i) ω a x) =
      (R^2+t^2)*(ω 0 x * streamWeight x) := by
    rcases stream_derivatives_disjoint x with h | h <;>
      simp [W, A, streamWeight, Fin.sum_univ_three, streamChart, streamField, bracket_apply,
        cross_apply, Matrix.cons_val, h] <;> ring
  simp only [he, integral_const_mul, W, streamChart_mass, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, neg_sq, streamMean]
  field_simp [nestedStreamPlane_masses_pos.2.ne']

/-- The first-colour residual sees just one directional derivative on the entire space,
and all three derivatives on the exterior half-space. -/
theorem streamChart_first_components (g s t R : ℝ) (ω : Gauge) :
    gauss g (streamChart s t R) ω 0 0 = ∂_{axis 0} (ω 0) ∧
      ∀ (i : Fin 3) (x : Space), 2 < x 0 →
        gauss g (streamChart s t R) ω i 0 x = (∂_{axis i} (ω 0)) x := by
  constructor
  · ext x
    simp [gauss, streamChart, streamField, bracket_apply, cross_apply, Matrix.cons_val]
  · intro i x hx
    have hn : 2 < ‖x‖ := hx.trans_le ((le_abs_self _).trans (norm_le_pi_norm x 0))
    have hz := innerStream_deriv hn
    fin_cases i <;> simp [gauss, streamChart, streamField, bracket_apply, cross_apply,
      Matrix.cons_val, hz]

/-- The remaining angular lower bound requires only an estimate on this scalar energy. -/
def streamFirstEnergy (g s t R : ℝ) (ω : Gauge) : ℝ :=
  ∑ i, mass (gauss g (streamChart s t R) ω i 0)

theorem streamAngular_cost_split_at (A : Field) (g t R : ℝ) (ω : Gauge)
    (hp : let W := streamChart 0 R (-t)
          fieldPair W (gauss g A ω) = (g * streamMean (ω 0)) * fieldMass W) :
    fieldMass (colourPart 1 (streamField testStream))*(R^2+t^2)*(1-g*streamMean (ω 0))^2 +
      (∑ i, mass (gauss g A ω i 0)) ≤ tangentCost g A (streamChart 0 R (-t)) ω := by
  let W := streamChart 0 R (-t)
  let a := g * streamMean (ω 0)
  have he : tangentCost g A W ω = (1-a)^2 * fieldMass W + tangentCost g A (a • W) ω := by
    change fieldPair W (gauss g A ω) = a * fieldMass W at hp
    rw [tangentCost_eq_pair, tangentCost_eq_pair, fieldMass_smul, fieldPair_smul_left, hp]
    ring
  have hc : (∑ i, mass (gauss g A ω i 0)) ≤ tangentCost g A (a • W) ω := by
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.single_le_sum (f := fun j => mass ((a • W) i j - gauss g A ω i j))
      (fun j _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ 0)
    simpa [W, streamChart, Matrix.cons_val, mass, sq] using h
  change _ ≤ tangentCost g A W ω
  rw [he]
  have hw : fieldMass W = fieldMass (colourPart 1 (streamField testStream))*(R^2+t^2) := by
    simp [W, streamChart_mass]
  rw [hw, mul_comm ((1-a)^2)]
  exact add_le_add_right hc _

theorem streamAngular_cost_split (g s t R : ℝ) (ω : Gauge) :
    fieldMass (colourPart 1 (streamField testStream))*(R^2+t^2)*(1-g*streamMean (ω 0))^2 +
      streamFirstEnergy g s t R ω ≤
        tangentCost g (streamChart s t R) (streamChart 0 R (-t)) ω :=
  streamAngular_cost_split_at _ g t R ω (streamChart_angular_pair g s t R ω)

/-- A first-colour profile with a constant value on the inner stream support. -/
def StreamPlateau (f : Profile) (q : ℝ) : Prop := ∀ x : Space, ‖x‖ < 3 → f x = q

theorem streamCutoff_plateau : StreamPlateau streamCutoff 1 := by
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  exact fun x hx => b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, b] using hx.le)

private theorem plateau_mul_inner {f : Profile} {q : ℝ} (hf : StreamPlateau f q)
    (i : Fin 3) (x : Space) :
    f x * streamField testStream i 1 x = q * streamField testStream i 1 x := by
  by_cases hx : ‖x‖ < 3
  · rw [hf x hx]
  · have hz := innerStream_deriv (x := x) (by linarith : 2 < ‖x‖)
    fin_cases i <;> simp [streamField, Matrix.cons_val, hz]

private theorem plateau_deriv_mul_inner {f : Profile} {q : ℝ} (hf : StreamPlateau f q)
    (i : Fin 3) (x : Space) :
    (∂_{axis i} f) x * streamField testStream i 1 x = 0 := by
  by_cases hx : ‖x‖ < 3
  · have he : (f : Space → ℝ) =ᶠ[nhds x] fun _ => q := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact hf y hy
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq]
    simp
  · have hz := innerStream_deriv (x := x) (by linarith : 2 < ‖x‖)
    fin_cases i <;> simp [streamField, Matrix.cons_val, hz]

private theorem streamChart_transverse_colours (g s t R u v w : ℝ) (b c : Profile) :
    fieldPair (streamChart u v w) (gauss g (streamChart s t R) ![0,b,c]) = 0 := by
  apply fieldPair_gauss_zero _ _ _ _ (streamChart_divFree _ _ _)
  intro x
  rcases stream_derivatives_disjoint x with h | h <;>
    simp [Fin.sum_univ_three, streamChart, streamField, bracket_apply, cross_apply,
      Matrix.cons_val, h]

/-- Every second- and third-colour smearing is orthogonal to the projected residual,
even when the first colour has an arbitrary extension off its inner plateau. -/
theorem streamChart_plateau_cost (g s t R u v w q : ℝ) (f b c : Profile)
    (hf : StreamPlateau f q) :
    tangentCost g (streamChart s t R) (streamChart u v w) ![f,b,c] =
      fieldMass (colourPart 0 (streamField outerStream)) * u^2 +
      fieldMass (colourPart 1 (streamField testStream)) *
        ((v-q*g*R)^2 + (w+q*g*t)^2) + (∑ i, mass (∂_{axis i} f)) +
      fieldMass (gauss g (streamChart s t R) ![0,b,c]) := by
  let A := streamChart s t R
  let V := streamChart u v w
  let W := streamChart u (v-q*g*R) (w+q*g*t)
  let η : Gauge := ![f,0,0]
  let Z : Field := fun i a => ∂_{axis i} (η a)
  let ξ : Gauge := ![0,b,c]
  have hr : V - gauss g A η = W - Z := by
    funext i a
    ext x
    fin_cases a <;> simp [V, A, W, Z, η, gauss, bracket_apply, cross_apply, streamChart,
      Matrix.cons_val]
    · linear_combination -(g*R) * plateau_mul_inner hf i x
    · linear_combination g*t * plateau_mul_inner hf i x
  have hz : fieldPair Z (gauss g A ξ) = 0 := by
    apply fieldPair_zero_of_pointwise
    intro x
    apply Finset.sum_eq_zero
    intro i _
    rcases mul_eq_zero.mp (plateau_deriv_mul_inner hf i x) with h | h <;>
      simp [Fin.sum_univ_three, Z, η, A, ξ, gauss, bracket_apply, cross_apply, streamChart,
        Matrix.cons_val, h]
  have hp : fieldPair (V - gauss g A η) (gauss g A ξ) = 0 := by
    rw [hr, fieldPair_sub_left, hz, sub_zero]
    exact streamChart_transverse_colours _ _ _ _ _ _ _ _ _
  have hsum : (![f,b,c] : Gauge) = η + ξ := by
    funext a
    fin_cases a <;> simp [η, ξ, Matrix.cons_val]
  have hgrad : gauss 0 ((0 : ℝ) • W) η = Z := by
    funext i a
    simp [gauss, Z]
  have hmass : fieldMass Z = ∑ i, mass (∂_{axis i} f) := by
    simp [fieldMass, Z, η, Fin.sum_univ_three, Matrix.cons_val, show mass 0 = 0 by simp [mass]]
  change tangentCost g A V _ = _
  rw [hsum, tangentCost_add_of_fieldPair_zero _ _ _ _ _ hp]
  congr 1
  calc
    tangentCost g A V η = fieldMass (V-gauss g A η) := rfl
    _ = tangentCost 0 ((0 : ℝ) • W) W η := by
      change _ = fieldMass (W - gauss 0 ((0 : ℝ) • W) η)
      rw [hr, hgrad]
    _ = _ := by
      rw [ray_cost_pythagoras 0 0 W (streamChart_divFree _ _ _), hgrad, hmass, streamChart_mass]

/-- A common bounded smearing region controls the squared mass by one spatial derivative. -/
private theorem stream_box_poincare (f : Profile) (hout : ∀ x : Space, 4 < ‖x‖ → f x = 0) :
    mass f ≤ 64 * mass (∂_{axis 0} f) := by
  let d := ∂_{axis 0} f
  let X : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let u := SchwartzMap.smulLeftCLM ℝ (fun x : Space => X x) f
  have hu (x : Space) : u x = x 0 * f x :=
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) f x
  have hd (x : Space) : (∂_{axis 0} u) x = f x + x 0 * d x := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he : (u : Space → ℝ) = fun x => X x * f x := funext hu
    rw [he, fderiv_fun_mul (X.differentiableAt) f.differentiableAt, X.fderiv]
    simp [X, axis, d, SchwartzMap.lineDerivOp_apply_eq_fderiv, add_comm]
  have hi (p r : Profile) : Integrable (fun x => p x * r x) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) p r).integrable
  have hibp := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left u f (axis 0) (μ := volume)
  have he (x : Space) : (∂_{axis 0} u) x * f x = (f x)^2 + u x * d x := by
    rw [hu, hd]
    ring
  simp only [he, integral_add (f.memLp 2).integrable_sq (hi u d)] at hibp
  have hpt (x : Space) : -(u x * d x) ≤ (f x)^2/4 + 16*(d x)^2 := by
    rw [hu]
    by_cases h : 4 < ‖x‖
    · simp [hout x h, sq_nonneg]
    · have h4 : |x 0| ≤ 4 := (norm_le_pi_norm x 0).trans (le_of_not_gt h)
      have hprod : -(x 0 * f x * d x) ≤ 4 * |f x| * |d x| := by
        calc
          _ ≤ |x 0 * f x * d x| := neg_le_abs _
          _ ≤ _ := by simp only [abs_mul]; gcongr
      nlinarith only [hprod, sq_nonneg (|f x| / 2 - 4*|d x|), sq_abs (f x), sq_abs (d x)]
  have hint := integral_mono (hi u d).neg
    (((f.memLp 2).integrable_sq.div_const 4).add ((d.memLp 2).integrable_sq.const_mul 16)) hpt
  simp only [Pi.neg_apply, integral_neg, integral_add ((f.memLp 2).integrable_sq.div_const 4)
    ((d.memLp 2).integrable_sq.const_mul 16), integral_div, integral_const_mul] at hint
  change (∫ x, f x ^ 2) ≤ 64 * ∫ x, d x ^ 2
  change (∫ x, u x * d x) = -_ at hibp
  linarith

/-- Squared translation length for a scalar local gauge profile. -/
def streamDirichlet (f : Profile) : ℝ := ∑ i, mass (∂_{axis i} f)

theorem streamDirichlet_smul (q : ℝ) (f : Profile) :
    streamDirichlet (q • f) = q^2 * streamDirichlet f := by
  simp [streamDirichlet, mass, lineDerivOp_smul, mul_pow, integral_const_mul, Finset.mul_sum]

private def innerCoreBump : Profile :=
  let b : ContDiffBump (0 : Space) := ⟨1,2,one_pos,by norm_num⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

/-- A common positive lower bound for the energy of every unit plateau in the box. -/
def streamCapacityFloor : ℝ := mass innerCoreBump / 64

theorem streamCapacityFloor_pos : 0 < streamCapacityFloor := by
  let b : ContDiffBump (0 : Space) := ⟨1,2,one_pos,by norm_num⟩
  have he : innerCoreBump 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space))
    (innerCoreBump.continuous.pow 2) ((innerCoreBump.memLp 2).integrable_sq)
    (fun _ => sq_nonneg _) (by simp [he])) (by norm_num)

theorem streamCapacityFloor_le (f : Profile) (hf : StreamPlateau f 1)
    (hout : ∀ x : Space, 4 < ‖x‖ → f x = 0) : streamCapacityFloor ≤ streamDirichlet f := by
  let b : ContDiffBump (0 : Space) := ⟨1,2,one_pos,by norm_num⟩
  have hm : mass innerCoreBump ≤ mass f := by
    unfold mass
    apply integral_mono (μ := volume) (g := fun x => (f x)^2)
      (innerCoreBump.memLp 2).integrable_sq (f.memLp 2).integrable_sq
    intro x
    change b x ^ 2 ≤ f x ^ 2
    by_cases h : ‖x‖ < 3
    · rw [hf x h]
      exact pow_le_pow_left₀ b.nonneg b.le_one _
    · rw [b.zero_of_le_dist (by change 2 ≤ dist x 0; rw [dist_zero_right]; linarith)]
      simp [sq_nonneg]
  have hsum : mass (∂_{axis 0} f) ≤ streamDirichlet f :=
    Finset.single_le_sum (f := fun i : Fin 3 => mass (∂_{axis i} f))
      (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ 0)
  unfold streamCapacityFloor
  linarith [stream_box_poincare f hout]

/-- The maximal scalar smearing space for this fixed plateau and outer box. -/
def streamPlateauSpace : Submodule ℝ Profile where
  carrier := {f | StreamPlateau f (f 0) ∧ ∀ x : Space, 4 < ‖x‖ → f x = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun hf hk => ⟨fun x hx => by simp [hf.1 x hx, hk.1 x hx],
    fun x hx => by simp [hf.2 x hx, hk.2 x hx]⟩
  smul_mem' := fun q _ hf => ⟨fun x hx => by simp [hf.1 x hx],
    fun x hx => by simp [hf.2 x hx]⟩

theorem streamCutoff_mem_plateauSpace : streamCutoff ∈ streamPlateauSpace := by
  let b : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩
  exact ⟨fun x hx => (streamCutoff_plateau x hx).trans (streamCutoff_plateau 0 (by simp)).symm,
    fun x hx => b.zero_of_le_dist (by simpa [b] using hx.le)⟩

/-- The current-algebra bracket preserves the common plateau and support at every depth. -/
theorem streamPlateauSpace_bracket (η ω : Gauge) (hη : ∀ a, η a ∈ streamPlateauSpace)
    (hω : ∀ a, ω a ∈ streamPlateauSpace) (a : Fin 3) : bracket η ω a ∈ streamPlateauSpace := by
  constructor
  · intro x hx
    simp only [bracket_apply, fun b => (hη b).1 x hx, fun b => (hω b).1 x hx]
  · intro x hx
    simp [bracket_apply, fun b => (hη b).2 x hx, fun b => (hω b).2 x hx]

/-- Dirichlet capacity within the chosen first-colour space, with unit plateau data. -/
def streamCapacity (E : Submodule ℝ Profile) : ℝ :=
  ⨅ f : {f : E // StreamPlateau f.val 1}, streamDirichlet f.val.val

theorem streamCapacity_bounds (E : Submodule ℝ Profile) (hχ : streamCutoff ∈ E)
    (hout : ∀ f ∈ E, ∀ x : Space, 4 < ‖x‖ → f x = 0) :
    streamCapacityFloor ≤ streamCapacity E ∧ streamCapacity E ≤ streamDirichlet streamCutoff := by
  let χ : {f : E // StreamPlateau f.val 1} := ⟨⟨streamCutoff,hχ⟩,streamCutoff_plateau⟩
  letI : Nonempty {f : E // StreamPlateau f.val 1} := ⟨χ⟩
  have hl (f : {f : E // StreamPlateau f.val 1}) :=
    streamCapacityFloor_le f.val.val f.property (hout _ f.val.property)
  exact ⟨le_ciInf hl, ciInf_le ⟨_, Set.forall_mem_range.mpr hl⟩ χ⟩

theorem streamDirichlet_nonneg (f : Profile) : 0 ≤ streamDirichlet f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem streamCapacity_mul_sq_le (E : Submodule ℝ Profile) (f : E) (q : ℝ)
    (hf : StreamPlateau f.val q) : streamCapacity E * q^2 ≤ streamDirichlet f.val := by
  by_cases hq : q = 0
  · simpa [hq] using streamDirichlet_nonneg f.val
  let v : E := q⁻¹ • f
  have hv : StreamPlateau v.val 1 := by
    intro x hx
    change q⁻¹ * f.val x = 1
    rw [hf x hx, inv_mul_cancel₀ hq]
  let U := {z : E // StreamPlateau z.val 1}
  have hb : BddBelow (Set.range (fun z : U => streamDirichlet z.val.val)) :=
    ⟨0, Set.forall_mem_range.mpr (fun z => streamDirichlet_nonneg z.val.val)⟩
  have hl : streamCapacity E ≤ streamDirichlet v.val := ciInf_le hb (⟨v,hv⟩ : U)
  have he : streamDirichlet v.val = q⁻¹^2 * streamDirichlet f.val :=
    streamDirichlet_smul q⁻¹ f.val
  rw [he] at hl
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (sq_nonneg q)
    _ = _ := by field_simp

/-- At third-colour backgrounds of increasing amplitude, the inner spectator can be
removed by an almost constant colour rotation on its compact support. Only the cutoff
gradient remains, with squared cost proportional to the inverse squared amplitude. -/
theorem frozenStreamColour_horizontal_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g R : ℝ), g * R ≠ 0 →
      horizontalSq g (R • frozenStreamColour) (colourPart 1 (streamField testStream)) ≤
        C / (g * R) ^ 2 := by
  let η := streamRotation
  let Z := streamTranslation
  let T := colourPart 1 (streamField testStream)
  refine ⟨fieldMass Z, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    integral_nonneg fun _ => sq_nonneg _, ?_⟩
  intro g R h
  let c := (g * R)⁻¹
  have residual (i a : Fin 3) :
      T i a - gauss g (R • frozenStreamColour) (c • η) i a = (-c) • Z i a := by
    ext x
    simp only [gauss, Pi.smul_apply, lineDerivOp_smul, SchwartzMap.sub_apply,
      SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, Z, streamTranslation, η]
    have hrot : bracket (R • frozenStreamColour i) (c • η) a x =
        R * c * T i a x := by
      fin_cases a <;> simp [frozenStreamColour, T, colourPart, η, streamRotation, bracket_apply,
        cross_apply, Matrix.cons_val]
      linear_combination R * c * streamCutoff_mul i x
    rw [hrot]
    have hcoef : g * (R * c) = 1 := by
      rw [← mul_assoc]
      exact mul_inv_cancel₀ h
    linear_combination -(T i a x) * hcoef
  have hn (ω : Gauge) : 0 ≤ tangentCost g (R • frozenStreamColour) T ω :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _
  apply (ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr hn⟩ (c • η) le_rfl).trans
  change tangentCost g (R • frozenStreamColour) T (c • η) ≤ _
  simp only [tangentCost, residual, mass, SchwartzMap.smul_apply, smul_eq_mul,
    mul_pow, integral_const_mul, ← Finset.mul_sum]
  simp [c, fieldMass, mass, div_eq_inv_mul, mul_pow, inv_pow]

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
