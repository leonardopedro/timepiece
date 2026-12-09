import BookProof.Qym.ChapterYangMillsGaussianSpectator
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # A trace bound for the angular Gauss residual

Translate the inner packet to an exterior half-space along the one controlled derivative.
Expanding the translated packet by a factor of z⁻² makes its average vanish as z → 0
and keeps its derivative in z uniformly bounded in dimension three.
-/

namespace BookProof.YangMillsGaussDilation
open MeasureTheory Set Topology Filter LineDeriv
open scoped SchwartzMap
noncomputable section

private abbrev box := Metric.closedBall (0 : Space) 2

private theorem boxCompact : IsCompact box := isCompact_closedBall _ _

private theorem affine_average_deriv (k : Space → ℝ) (hk : Continuous k) (f : Space → ℝ)
    (hf₁ : ContDiff ℝ 1 f)
    (a b : Space → Space) (ha : Continuous a) (hb : Continuous b) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ x in box, k x * f (a x + r • b x))
      (∫ x in box, k x * fderiv ℝ f (a x + t • b x) (b x)) t := by
  let G (z : ℝ × Space) := k z.2 * fderiv ℝ f (a z.2 + z.1 • b z.2) (b z.2)
  have hc : Continuous G := by
    apply (hk.comp continuous_snd).mul
    apply Continuous.clm_apply _ (hb.comp continuous_snd)
    exact (hf₁.continuous_fderiv (by simp)).comp
      ((ha.comp continuous_snd).add (continuous_fst.smul (hb.comp continuous_snd)))
  let I := Icc (t-1) (t+1)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod boxCompact).exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn G (I ×ˢ box))
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hf (r : ℝ) : Continuous (fun x => k x * f (a x + r • b x)) :=
    hk.mul (hf₁.continuous.comp (ha.add (continuous_const.smul hb)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict box)
    (F := fun r x => k x * f (a x + r • b x)) (F' := fun r x => G (r,x))
    (bound := fun _ => C) hI (.of_forall fun r => (hf r).aestronglyMeasurable)
    (ContinuousOn.integrableOn_compact boxCompact (hf t).continuousOn)
    ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    (ContinuousOn.integrableOn_compact boxCompact continuousOn_const) ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet]
      with x hx r hr
    exact hC _ ⟨hr, hx⟩
  · apply ae_of_all
    intro x r _
    apply HasDerivAt.const_mul
    apply ((hf₁.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
    simpa using ((hasDerivAt_id r).smul_const (b x)).const_add (a x)

private theorem box_cauchy (k u : Space → ℝ) (hk : Continuous k) (hu : Continuous u) :
    |∫ x in box, k x * u x| ≤
      Real.sqrt (∫ x in box, (k x)^2) * Real.sqrt (∫ x in box, (u x)^2) := by
  letI : IsFiniteMeasure (volume.restrict box) := ⟨by
    simpa using (boxCompact.measure_lt_top (μ := volume))⟩
  have lp (v : Space → ℝ) (hv : Continuous v) :
      MemLp v (ENNReal.ofReal 2) (volume.restrict box) := by
    obtain ⟨C, hC⟩ := boxCompact.exists_bound_of_continuousOn hv.continuousOn
    apply MemLp.of_bound hv.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet]
      with x hx
    exact hC x hx
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (lp k hk) (lp u hu)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  exact abs_integral_le_integral_abs.trans ((by simpa only [abs_mul] using h) :
    (∫ x in box, |k x * u x|) ≤ _)

private theorem affine_energy_bound (e : Space → ℝ) (he : Integrable e)
    (hn : ∀ x, 0 ≤ e x) (r : ℝ) (hr : 0 < r) (b : Space) :
    (∫ x in box, e (r • (x+b))) ≤ (r^3)⁻¹ * ∫ x, e x := by
  have hi := (integrable_comp_smul_iff volume e hr.ne').2 he
  have hi' := (measurePreserving_add_right volume b).integrable_comp_emb
    (Homeomorph.addRight b).measurableEmbedding |>.2 hi
  refine (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun x => hn _) hi').trans_eq ?_
  rw [integral_add_right_eq_self (fun x => e (r • x)), Measure.integral_comp_smul_of_nonneg
    volume e r (hR := hr.le)]
  simp

private theorem box_average_bound (k u e : Space → ℝ) (hk : Continuous k) (hu : Continuous u)
    (he : Integrable e) (hn : ∀ x, 0 ≤ e x) (c z : ℝ) (hc : 0 ≤ c) (hz : 0 < z)
    (b : Space) (hp : ∀ x ∈ box, (u x) ^ 2 ≤ c ^ 2 * e ((z ^ 2)⁻¹ • (x + b))) :
    |∫ x in box, k x * u x| ≤
      Real.sqrt (∫ x in box, (k x)^2) * (c*z^3*Real.sqrt (∫ x, e x)) := by
  apply (box_cauchy k u hk hu).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have he' := (integrable_comp_smul_iff volume e (by positivity : (z^2)⁻¹ ≠ 0)).2 he
  have he'' := (measurePreserving_add_right volume b).integrable_comp_emb
    (Homeomorph.addRight b).measurableEmbedding |>.2 he'
  have hl := integral_mono_ae
    (ContinuousOn.integrableOn_compact boxCompact (hu.pow 2).continuousOn)
    ((he''.const_mul (c^2)).integrableOn (s := box))
    ((ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet).mono hp)
  rw [integral_const_mul] at hl
  have hs := hl.trans (mul_le_mul_of_nonneg_left
    (affine_energy_bound e he hn (z^2)⁻¹ (by positivity) b) (sq_nonneg _))
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, hs.trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt (integral_nonneg hn)]
  simp [mul_pow]
  ring

private def shift : Space := (7 : ℝ) • axis 0

private theorem shifted_box (x : Space) (hx : x ∈ box) :
    5 ≤ (x+shift) 0 ∧ ∀ i, |(x+shift) i| ≤ 9 := by
  have hnorm : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx
  have hx' (i : Fin 3) : |x i| ≤ 2 := (norm_le_pi_norm x i).trans hnorm
  constructor
  · have := (abs_le.mp (hx' 0)).1
    simp [shift, axis]
    linarith
  · intro i
    fin_cases i <;> simp [shift, axis, abs_le] <;> constructor <;>
      linarith [(abs_le.mp (hx' 0)).1, (abs_le.mp (hx' 0)).2,
        (abs_le.mp (hx' 1)).1, (abs_le.mp (hx' 1)).2,
        (abs_le.mp (hx' 2)).1, (abs_le.mp (hx' 2)).2]

/-- A direction controlled throughout space and three derivatives controlled beyond
the packet bound its weighted mean on the radius-two cube. -/
theorem streamBox_weighted_trace_of_integrable (k : Space → ℝ) (hk : Continuous k) (f : Space → ℝ)
    (hf₁ : ContDiff ℝ 1 f) (hL₂ : Integrable fun x => (f x) ^ 2)
    (e : Space → ℝ) (he : Integrable e) (hn : ∀ x, 0 ≤ e x)
    (hline : ∀ x, (fderiv ℝ f x (axis 0)) ^ 2 ≤ e x)
    (hext : ∀ x : Space, 2 < x 0 → ∀ i, (fderiv ℝ f x (axis i))^2 ≤ e x) :
    |∫ x in Metric.closedBall (0 : Space) 2, k x * f x| ≤
      61 * Real.sqrt (∫ x in Metric.closedBall (0 : Space) 2, (k x)^2) * Real.sqrt (∫ x, e x) := by
  let K := Real.sqrt (∫ x in box, (k x)^2)
  let E := Real.sqrt (∫ x, e x)
  let G (t : ℝ) := ∫ x in box, k x * f (x + t • axis 0)
  let G' (t : ℝ) := ∫ x in box, k x * fderiv ℝ f (x+t • axis 0) (axis 0)
  have hg (t : ℝ) : HasDerivAt G (G' t) t :=
    affine_average_deriv k hk f hf₁ id (fun _ => axis 0) continuous_id continuous_const t
  have hfc := hf₁.continuous_fderiv (by simp)
  have hgb (t : ℝ) : ‖G' t‖ ≤ K*E := by
    have hc : Continuous (fun x : Space => fderiv ℝ f (x+t • axis 0) (axis 0)) :=
      (hfc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
    have h := box_average_bound k _ e hk hc he hn 1 1 zero_le_one zero_lt_one (t • axis 0)
      (fun x _ => by simpa using hline (x+t • axis 0))
    simpa [G',K,E, Real.norm_eq_abs] using h
  have hg7 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 7)
    (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => hgb t) 7 (by norm_num)
  let F (r : ℝ) := ∫ x in box, k x * f (r • (x+shift))
  let F' (r : ℝ) := ∫ x in box, k x * fderiv ℝ f (r • (x+shift)) (x+shift)
  have hf (r : ℝ) : HasDerivAt F (F' r) r := by
    simpa only [zero_add] using affine_average_deriv k hk f hf₁ (fun _ => 0) (fun x => x+shift)
      continuous_const (continuous_id.add continuous_const) r
  have hfb (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
      |F' (z^2)⁻¹| ≤ K * (27*z^3*E) := by
    refine box_average_bound k _ e hk ?_ he hn 27 z (by norm_num) hz shift ?_
    · have hshift : Continuous (fun x : Space => x + shift) := continuous_id.add continuous_const
      exact (hfc.comp ((continuous_const (y := (z^2)⁻¹)).smul hshift)).clm_apply hshift
    · intro x hx
      let v := x+shift
      let y := (z^2)⁻¹ • v
      have hy : 2 < y 0 := by
        have h10 : 1 ≤ (z^2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith [sq_nonneg (1-z)])
        have h5 := (shifted_box x hx).1
        change 2 < (z^2)⁻¹ * v 0
        change 5 ≤ v 0 at h5
        nlinarith [mul_nonneg (sub_nonneg.mpr h10) (show 0 ≤ v 0 by linarith)]
      let L := fderiv ℝ f y
      have hh (i : Fin 3) : |v i * L (axis i)| ≤ 9 * Real.sqrt (e y) := by
        rw [abs_mul]
        apply mul_le_mul ((shifted_box x hx).2 i) _ (abs_nonneg _) (by norm_num)
        exact (Real.le_sqrt (abs_nonneg _) (hn _)).2 (by simpa using hext y hy i)
      have hv : L v = ∑ i, v i * L (axis i) := by
        conv_lhs => rw [pi_eq_sum_univ' v]
        simp [axis]
      have hsum : |L v| ≤ 27 * Real.sqrt (e y) := by
        rw [hv]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hh i).trans_eq
          (by simp; ring))
      have hs := pow_le_pow_left₀ (abs_nonneg _) hsum 2
      change (L v)^2 ≤ 27^2*e y
      simpa only [sq_abs, mul_pow, Real.sq_sqrt (hn y)] using hs
  let H (z : ℝ) := F (z^2)⁻¹
  let H' (z : ℝ) := F' (z^2)⁻¹ * (-2/z^3)
  have hh (z : ℝ) (hz : 0 < z) : HasDerivAt H (H' z) z := by
    have hz' := (((hasDerivAt_id z).pow 2).inv (by simpa using hz.ne'))
    refine ((hf _).comp z hz').congr_deriv ?_
    dsimp [H']
    field_simp
  have hhb (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) : ‖H' z‖ ≤ 54*K*E := by
    change ‖F' (z^2)⁻¹ * (-2/z^3)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hz _)]
    calc
      _ ≤ (K*(27*z^3*E))*(|-2|/z^3) :=
        mul_le_mul_of_nonneg_right (hfb z hz hz1) (by positivity)
      _ = _ := by norm_num; field_simp; ring
  have hmass (z : ℝ) (hz : 0 < z) : |H z| ≤ K * (z^3 * Real.sqrt (∫ x, (f x)^2)) := by
    have hu := hf₁.continuous.comp ((continuous_const (y := (z^2)⁻¹)).smul
      (continuous_id.add (continuous_const (y := shift))))
    simpa [H, F, K] using box_average_bound k _ (fun x => (f x)^2) hk hu
      hL₂ (fun _ => sq_nonneg _) 1 z zero_le_one hz shift
      (fun x _ => by simp)
  have hH : |H 1| ≤ 54*K*E := by
    have hl : Tendsto (fun z : ℝ => 54*K*E + K*(z^3*Real.sqrt (∫ x, (f x)^2))) (𝓝[>] 0)
        (𝓝 (54*K*E)) := by
      have hc : Continuous (fun z : ℝ => 54*K*E + K*(z^3*Real.sqrt (∫ x, (f x)^2))) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with z hz hz1
    have hz1' : z ≤ 1 := le_of_lt hz1
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (a := z) (b := 1)
      (fun y hy => (hh y (lt_of_lt_of_le hz hy.1)).hasDerivWithinAt)
      (fun y hy => hhb y (lt_of_lt_of_le hz hy.1) hy.2.le) 1 ⟨hz1', le_rfl⟩
    rw [Real.norm_eq_abs] at hb
    have ht := abs_add_le (H 1 - H z) (H z)
    rw [sub_add_cancel] at ht
    have hKE : 0 ≤ 54*K*E := by dsimp [K,E]; positivity
    linarith only [ht, hb, hmass z hz, mul_nonneg hKE (le_of_lt hz)]
  have heq : H 1 = G 7 := by simp [H, F, G, shift]
  rw [heq] at hH
  have h0 : G 0 = ∫ x in box, k x * f x := by simp [G]
  rw [← h0]
  have ht := abs_add_le (G 0 - G 7) (G 7)
  rw [sub_add_cancel, abs_sub_comm] at ht
  rw [Real.norm_eq_abs] at hg7
  change _ ≤ 61*K*E
  linarith only [ht, hg7, hH]

theorem streamBox_weighted_trace (k : Space → ℝ) (hk : Continuous k) (f : Profile)
    (e : Space → ℝ) (he : Integrable e) (hn : ∀ x, 0 ≤ e x)
    (hline : ∀ x, (fderiv ℝ f x (axis 0)) ^ 2 ≤ e x)
    (hext : ∀ x : Space, 2 < x 0 → ∀ i, (fderiv ℝ f x (axis i))^2 ≤ e x) :
    |∫ x in Metric.closedBall (0 : Space) 2, k x * f x| ≤
      61 * Real.sqrt (∫ x in Metric.closedBall (0 : Space) 2, (k x)^2) * Real.sqrt (∫ x, e x) :=
  streamBox_weighted_trace_of_integrable k hk f (f.smooth 1) (f.memLp 2).integrable_sq
    e he hn hline hext

/-- Uniform capacity for the weighted mean detected by the angular velocity. -/
def streamTraceCapacity : ℝ :=
  let M := fieldMass (colourPart 1 (streamField testStream))
  min (fieldMass streamTranslation)
    ((M / (1 + 61 * Real.sqrt (∫ x in box, (streamWeight x)^2)))^2)

theorem streamTraceCapacity_pos : 0 < streamTraceCapacity :=
  lt_min streamTranslation_mass_pos (sq_pos_of_pos (div_pos nestedStreamPlane_masses_pos.2
    (by positivity)))

theorem streamFirstEnergy_controls_mean (g s t R : ℝ) (η : Gauge) :
    streamTraceCapacity * streamMean (η 0)^2 ≤ streamFirstEnergy g s t R η := by
  let f := η 0
  let D (i : Fin 3) := gauss g (streamChart s t R) η i 0
  let e (x : Space) := ∑ i, (D i x)^2
  have hn x : 0 ≤ e x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi (i : Fin 3) : Integrable (fun x => (D i x)^2) := ((D i).memLp 2).integrable_sq
  have hei : Integrable e := integrable_finset_sum _ (fun i _ => hi i)
  have he : (∫ x, e x) = streamFirstEnergy g s t R η :=
    integral_finset_sum _ (fun i _ => hi i)
  have hD (x : Space) (i : Fin 3) : (D i x)^2 ≤ e x :=
    Finset.single_le_sum (f := fun i => (D i x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨hl, hx⟩ := streamChart_first_components g s t R η
  have hre := streamBox_weighted_trace streamWeight (continuous_finset_sum _ fun i _ =>
    (streamField testStream i 1).continuous.pow 2) f e hei hn
    (fun x => by
      simpa only [D, hl, SchwartzMap.lineDerivOp_apply_eq_fderiv, f] using hD x 0)
    (fun x h i => by
      simpa only [D, hx i x h, SchwartzMap.lineDerivOp_apply_eq_fderiv, f] using hD x i)
  have hs : (∫ x in box, streamWeight x * f x) = ∫ x, f x * streamWeight x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [mul_comm (streamWeight _) _]
    · intro x hx'
      have hout : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx'
      rw [streamWeight_eq_zero_of_lt_norm hout, zero_mul]
  rw [hs, he] at hre
  let M := fieldMass (colourPart 1 (streamField testStream))
  let C := 61 * Real.sqrt (∫ x in box, (streamWeight x)^2)
  let m := streamMean f
  let E := streamFirstEnergy g s t R η
  have hM : 0 < M := nestedStreamPlane_masses_pos.2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := (integral_nonneg hn).trans_eq he
  have hm : |m| * M ≤ C * Real.sqrt E := by
    change |(∫ x, f x * streamWeight x)/M| * M ≤ _
    rwa [abs_div, abs_of_pos hM, div_mul_cancel₀ _ hM.ne']
  have hb : M/(1+C) * |m| ≤ Real.sqrt E := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith only [hm, Real.sqrt_nonneg E]
  have hcap : streamTraceCapacity ≤ (M/(1+C))^2 := min_le_right _ _
  refine (mul_le_mul_of_nonneg_right hcap (sq_nonneg m)).trans ?_
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _)) hb 2
  simpa only [mul_pow, sq_abs, Real.sq_sqrt hE] using h2

/-- Euclidean colour norm squared of an infinitesimal gauge parameter at a spatial point. -/
def gaugeNormSq (η : Gauge) (x : Space) : ℝ := ∑ a, (η a x)^2

private theorem gaugeNormSq_nonneg (η : Gauge) (x : Space) : 0 ≤ gaugeNormSq η x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def smoothGaugeNorm (η : Gauge) (ε : ℝ) (x : Space) : ℝ :=
  Real.sqrt (ε^2 + gaugeNormSq η x) - ε

private theorem gaugeNormSq_smooth (η : Gauge) : ContDiff ℝ 1 (gaugeNormSq η) :=
  ContDiff.sum fun a _ => ((η a).smooth 1).pow 2

private theorem smoothGaugeNorm_smooth (η : Gauge) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothGaugeNorm η ε) :=
  ((contDiff_const.add (gaugeNormSq_smooth η)).sqrt (fun x =>
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (gaugeNormSq_nonneg η x)).ne')).sub contDiff_const

/-- Antisymmetry of the colour bracket cancels the connection in the radial derivative. -/
private theorem smoothGaugeNorm_deriv (g : ℝ) (A : Field) (η : Gauge) {ε : ℝ} (hε : 0 < ε)
    (x : Space) (i : Fin 3) :
    (fderiv ℝ (smoothGaugeNorm η ε) x (axis i))^2 ≤ ∑ a, (gauss g A η i a x)^2 := by
  let L := Real.sqrt (ε^2+gaugeNormSq η x)
  have hL2 : 0 < ε^2+gaugeNormSq η x :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (gaugeNormSq_nonneg η x)
  have hL : 0 < L := Real.sqrt_pos.2 hL2
  have hd : fderiv ℝ (smoothGaugeNorm η ε) x (axis i) =
      (∑ a, η a x * gauss g A η i a x)/L := by
    have hc : DifferentiableAt ℝ (fun y => ε^2 + gaugeNormSq η y) x :=
      (differentiableAt_const (ε^2)).add ((gaugeNormSq_smooth η).differentiable (by simp) x)
    unfold smoothGaugeNorm
    rw [fderiv_fun_sub (hc.sqrt hL2.ne') (differentiableAt_const ε), fderiv_sqrt hc hL2.ne',
      fderiv_fun_add (differentiableAt_const (ε^2)) ((gaugeNormSq_smooth η).differentiable (by simp) x)]
    unfold gaugeNormSq
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun a y => (η a y)^2)
      (fun a _ => (η a).differentiableAt.pow 2)]
    simp only [fderiv_fun_pow 2 (η _).differentiableAt, fderiv_fun_const, Pi.zero_apply,
      zero_add, sub_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
    change 1/(2*L) * _ = _/L
    simp [gauss, bracket_apply, cross_apply, Fin.sum_univ_three, Matrix.cons_val,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    field_simp
    ring
  rw [hd, div_pow, div_le_iff₀ (sq_pos_of_pos hL), show L^2 = _ from Real.sq_sqrt hL2.le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => η a x)
    (fun a => gauss g A η i a x)
  change _ ≤ gaugeNormSq η x * _ at hcs
  have hnon : 0 ≤ ∑ a, (gauss g A η i a x)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (by nlinarith only [mul_nonneg (sq_nonneg ε) hnon])

/-- The trace of the full colour modulus is controlled for every connection. It suffices
for the tested velocity to vanish on the transport axis and in the exterior half-space. -/
theorem stream_covariant_modulus_trace (g : ℝ) (A V : Field) (η : Gauge)
    (hline : ∀ a, V 0 a = 0)
    (hext : ∀ (x : Space), 2 < x 0 → ∀ i a, V i a x = 0) :
    (∫ x in Metric.closedBall (0 : Space) 2, streamWeight x * Real.sqrt (gaugeNormSq η x)) ≤
      61 * Real.sqrt (∫ x in Metric.closedBall (0 : Space) 2, (streamWeight x)^2) *
        Real.sqrt (tangentCost g A V η) := by
  let e (x : Space) := ∑ i, ∑ a, ((V i a - gauss g A η i a) x)^2
  have hi (i a : Fin 3) : Integrable (fun x => ((V i a - gauss g A η i a) x)^2) :=
    ((V i a - gauss g A η i a).memLp 2).integrable_sq
  have hei : Integrable e := integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ =>
    hi i a
  have hn x : 0 ≤ e x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∫ x, e x) = tangentCost g A V η := by
    unfold e tangentCost mass
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ => hi i a]
    simp_rw [integral_finset_sum _ fun a _ => hi _ a]
  have hw : Continuous streamWeight :=
    continuous_finset_sum _ fun i _ => (streamField testStream i 1).continuous.pow 2
  have hweight x : 0 ≤ streamWeight x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let B := 61 * Real.sqrt (∫ x in box, (streamWeight x)^2) * Real.sqrt (tangentCost g A V η)
  have hb (ε : ℝ) (hε : 0 < ε) :
      (∫ x in box, streamWeight x * Real.sqrt (gaugeNormSq η x)) ≤
        B + ε * ∫ x in box, streamWeight x := by
    let f := smoothGaugeNorm η ε
    have hfc := smoothGaugeNorm_smooth η hε
    have hL₂ : Integrable (fun x => (f x)^2) := by
      have hI : Integrable (gaugeNormSq η) :=
        integrable_finset_sum _ fun a _ => ((η a).memLp 2).integrable_sq
      apply hI.mono' (hfc.continuous.pow 2).aestronglyMeasurable
      apply ae_of_all
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hq := gaugeNormSq_nonneg η x
      have hL := Real.sq_sqrt (add_nonneg (sq_nonneg ε) hq)
      have hle : ε ≤ Real.sqrt (ε^2+gaugeNormSq η x) := (Real.le_sqrt hε.le (by positivity)).2
        (le_add_of_nonneg_right hq)
      dsimp [f, smoothGaugeNorm]
      nlinarith only [hL, mul_nonneg hε.le (sub_nonneg.mpr hle)]
    have hbnd (i : Fin 3) (x : Space) (hz : ∀ a, V i a x = 0) :
        (fderiv ℝ f x (axis i))^2 ≤ e x := by
      have hs := Finset.single_le_sum (f := fun j => ∑ a, ((V j a - gauss g A η j a) x)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      apply (smoothGaugeNorm_deriv g A η hε x i).trans
      simpa only [SchwartzMap.sub_apply, hz, zero_sub, neg_sq] using hs
    have ht := streamBox_weighted_trace_of_integrable streamWeight hw f hfc hL₂ e hei hn
      (fun x => hbnd 0 x fun a => by rw [hline]; rfl) (fun x hx i => hbnd i x (hext x hx i))
    rw [he] at ht
    have hle (x : Space) : Real.sqrt (gaugeNormSq η x) ≤ f x + ε := by
      dsimp [f, smoothGaugeNorm]
      rw [sub_add_cancel]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ε))
    have h₁ := ContinuousOn.integrableOn_compact (μ := volume) boxCompact
      (hw.mul ((gaugeNormSq_smooth η).continuous.sqrt)).continuousOn
    have h₂ := ContinuousOn.integrableOn_compact (μ := volume) boxCompact
      (hw.mul hfc.continuous).continuousOn
    have h₃ := (ContinuousOn.integrableOn_compact (μ := volume) boxCompact
      hw.continuousOn).const_mul ε
    have hsum := integral_mono h₁ (h₂.add h₃) (fun x => by
      change streamWeight x * _ ≤ streamWeight x * f x + ε*streamWeight x
      nlinarith only [mul_le_mul_of_nonneg_left (hle x) (hweight x)])
    simp only [Pi.add_apply, Pi.mul_apply] at hsum
    have h₂' : IntegrableOn (fun x => streamWeight x * f x) box := h₂
    rw [integral_add h₂' h₃, integral_const_mul] at hsum
    exact hsum.trans (add_le_add_left ((le_abs_self _).trans ht) _)
  have hlim : Filter.Tendsto (fun ε : ℝ => B + ε * ∫ x in box, streamWeight x)
      (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun ε : ℝ => B + ε * ∫ x in box, streamWeight x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
  exact hb ε hε

end
end BookProof.YangMillsGaussDilation
