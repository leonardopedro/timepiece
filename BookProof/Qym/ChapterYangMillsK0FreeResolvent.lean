import Mathlib
import BookProof.Qym.ChapterYangMillsK0ExcitationGap
import BookProof.Qg.ChapterQgOneParticleCcEsa

/-!
# Free Gaussian heat semigroup and free resolvent on `L²(ℝ^d)`

This module constructs the free heat semigroup `P_t = exp(t Δ / 2)` as convolution
with the explicit strictly positive Gaussian heat kernel on `Vd d = EuclideanSpace ℝ (Fin d)`,
and defines the free resolvent `R₀(λ) = (-½ Δ + λ)⁻¹` via the Laplace transform
Bochner integral

  `R₀(λ) f = ∫ t in Ioi 0, e^{-λ t} • P_t f`   (`λ > 0`).

Main results:
- `norm_freeResolvent_le`: `‖R₀(λ)‖ ≤ λ⁻¹`.
- `l2Nonnegative_of_tendsto`: sequential closedness of the `L²` nonnegative cone.
- `freeResolvent_positivityPreserving`: `L2Nonnegative f → L2Nonnegative (R₀(λ) f)`.
- `freeResolvent_freeKinetic_add`: `R₀(λ) ((½) kinPoly p + λ p) = pgLp p` on `polyGaussCore`.

No Brownian motion, Feynman–Kac formula, or Trotter product formula is used.
-/

set_option maxHeartbeats 1200000

noncomputable section

namespace BookProof.YangMillsK0FreeResolvent

open MeasureTheory Filter Topology MvPolynomial
open BookProof.HermiteProductCore
open BookProof.QgHermiteFriedrichs
open BookProof.QgOneParticleCc
open BookProof.YangMillsK0ExcitationGap
open scoped ENNReal

/-! ## 1. The 1D and `d`-D Gaussian heat kernel -/

/-- The 1D heat kernel `p_t(s) = (2πt)^{-1/2} exp(-s² / (2t))`. -/
def heatKernel1D (t s : ℝ) : ℝ :=
  (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) / (2 * t))

/-- The `d`-dimensional product Gaussian heat kernel. -/
def heatKernelD (d : ℕ) (t : ℝ) (x : Vd d) : ℝ :=
  ∏ j : Fin d, heatKernel1D t (x j)

theorem heatKernel1D_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < heatKernel1D t s := by
  unfold heatKernel1D
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem heatKernel1D_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ heatKernel1D t s :=
  (heatKernel1D_pos ht s).le

theorem heatKernelD_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Vd d) :
    0 < heatKernelD d t x := by
  unfold heatKernelD
  exact Finset.prod_pos fun j _ => heatKernel1D_pos ht (x j)

theorem heatKernelD_nonneg {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Vd d) :
    0 ≤ heatKernelD d t x :=
  (heatKernelD_pos ht x).le

theorem continuous_heatKernel1D (t : ℝ) : Continuous (heatKernel1D t) := by
  unfold heatKernel1D
  fun_prop

theorem continuous_heatKernelD (d : ℕ) (t : ℝ) : Continuous (heatKernelD d t) := by
  unfold heatKernelD
  refine continuous_finset_prod Finset.univ fun j _ => ?_
  exact (continuous_heatKernel1D t).comp (EuclideanSpace.proj j).continuous

theorem heatKernel1D_eq_exp_mul (t s : ℝ) :
    heatKernel1D t s =
      (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * t)⁻¹ * s ^ 2) := by
  unfold heatKernel1D
  congr 2
  ring

theorem integrable_heatKernel1D {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel1D t) (volume : Measure ℝ) := by
  have hb : 0 < (2 * t)⁻¹ := by positivity
  have heq : heatKernel1D t = fun s =>
      (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * t)⁻¹ * s ^ 2) := by
    funext s
    exact heatKernel1D_eq_exp_mul t s
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

theorem integral_heatKernel1D {t : ℝ} (ht : 0 < t) :
    ∫ s : ℝ, heatKernel1D t s = 1 := by
  have heq : heatKernel1D t = fun s =>
      (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * t)⁻¹ * s ^ 2) := by
    funext s
    exact heatKernel1D_eq_exp_mul t s
  rw [heq, integral_const_mul, integral_gaussian]
  have hpos : 0 < 2 * Real.pi * t := by positivity
  have hdiv : Real.pi / (2 * t)⁻¹ = 2 * Real.pi * t := by
    field_simp [ne_of_gt ht]
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  norm_num

theorem integrable_heatKernelD (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernelD d t) (volume : Measure (Vd d)) := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ j : Fin d, heatKernel1D t (x j)) volume :=
    Integrable.fintype_prod (f := fun _ : Fin d => heatKernel1D t)
      (fun _ => integrable_heatKernel1D ht)
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp hprod

theorem integral_heatKernelD (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : Vd d, heatKernelD d t x = 1 := by
  have hmp := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (heatKernelD d t)
  rw [← hmp]
  change ∫ x : Fin d → ℝ, ∏ j : Fin d, heatKernel1D t (x j) ∂(volume : Measure (Fin d → ℝ)) = 1
  rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    from rfl]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp [integral_heatKernel1D ht]

theorem heatKernel1D_le_bound {a b t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) (s : ℝ) :
    heatKernel1D t s ≤ (b / a) ^ (1 / 2 : ℝ) * heatKernel1D b s := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  unfold heatKernel1D
  have hpref : (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) ≤
      (b / a) ^ (1 / 2 : ℝ) * (2 * Real.pi * b) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
    have h2 : (b / a) ^ (1 / 2 : ℝ) * (2 * Real.pi * b) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by
      have hba : (b / a) ^ (1 / 2 : ℝ) = (a / b) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [hba, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [ne_of_gt hb]
    rwa [h2]
  have hexp : Real.exp (-(s ^ 2) / (2 * t)) ≤ Real.exp (-(s ^ 2) / (2 * b)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : s ^ 2 / (2 * b) ≤ s ^ 2 / (2 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
    rw [neg_div, neg_div]
    linarith
  calc (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) / (2 * t))
      ≤ ((b / a) ^ (1 / 2 : ℝ) * (2 * Real.pi * b) ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(s ^ 2) / (2 * b)) :=
        mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
    _ = (b / a) ^ (1 / 2 : ℝ) *
          ((2 * Real.pi * b) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) / (2 * b))) := by ring

theorem heatKernelD_le_bound {d : ℕ} {a b t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (x : Vd d) :
    heatKernelD d t x ≤ ((b / a) ^ (1 / 2 : ℝ)) ^ d * heatKernelD d b x := by
  unfold heatKernelD
  calc ∏ j : Fin d, heatKernel1D t (x j)
      ≤ ∏ j : Fin d, ((b / a) ^ (1 / 2 : ℝ) * heatKernel1D b (x j)) :=
        Finset.prod_le_prod (fun j _ => heatKernel1D_nonneg (lt_of_lt_of_le ha hat) (x j))
          (fun j _ => heatKernel1D_le_bound ha hat htb (x j))
    _ = ((b / a) ^ (1 / 2 : ℝ)) ^ d * ∏ j : Fin d, heatKernel1D b (x j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tendsto_integral_abs_heatKernelD_sub (d : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (fun t : ℝ => ∫ x : Vd d, |heatKernelD d t x - heatKernelD d t₀ x|)
      (𝓝 t₀) (𝓝 0) := by
  let a : ℝ := t₀ / 2
  let b : ℝ := 2 * t₀
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hmem : Set.Icc a b ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  let C : ℝ := ((b / a) ^ (1 / 2 : ℝ)) ^ d
  let bound : Vd d → ℝ := fun x => (2 * C) * heatKernelD d b x
  have hbound_int : Integrable bound (volume : Measure (Vd d)) :=
    (integrable_heatKernelD d hb).const_mul _
  have hmeas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x : Vd d => |heatKernelD d t x - heatKernelD d t₀ x|) volume :=
    Filter.Eventually.of_forall fun t =>
      ((continuous_heatKernelD d t).sub (continuous_heatKernelD d t₀)).abs.aestronglyMeasurable
  have hdom : ∀ᶠ t in 𝓝 t₀, ∀ᵐ x : Vd d ∂volume,
      ‖|heatKernelD d t x - heatKernelD d t₀ x|‖ ≤ bound x := by
    filter_upwards [hmem] with t ht
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : heatKernelD d t x ≤ C * heatKernelD d b x :=
      heatKernelD_le_bound ha ht.1 ht.2 x
    have h2 : heatKernelD d t₀ x ≤ C * heatKernelD d b x :=
      heatKernelD_le_bound ha (by dsimp [a]; linarith) (by dsimp [b]; linarith) x
    have hpos1 := heatKernelD_nonneg htpos x
    have hpos2 := heatKernelD_nonneg ht₀ x
    calc |heatKernelD d t x - heatKernelD d t₀ x|
        ≤ heatKernelD d t x + heatKernelD d t₀ x := by
          have := abs_sub (heatKernelD d t x) (heatKernelD d t₀ x)
          rwa [abs_of_nonneg hpos1, abs_of_nonneg hpos2] at this
      _ ≤ C * heatKernelD d b x + C * heatKernelD d b x := add_le_add h1 h2
      _ = bound x := by dsimp [bound]; ring
  have hlim : ∀ᵐ x : Vd d ∂volume,
      Tendsto (fun t : ℝ => |heatKernelD d t x - heatKernelD d t₀ x|) (𝓝 t₀) (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hcont : ContinuousAt (fun t : ℝ => heatKernelD d t x) t₀ := by
      unfold heatKernelD heatKernel1D
      refine (tendsto_finset_prod Finset.univ fun j _ => ?_)
      have hne : 2 * Real.pi * t₀ ≠ 0 := by positivity
      have h2t : 2 * t₀ ≠ 0 := by positivity
      exact ((ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl hne)).mul
        (Real.continuous_exp.continuousAt.comp
          (ContinuousAt.div continuousAt_const (by fun_prop) h2t))).tendsto
    have hsub : Tendsto (fun t : ℝ => heatKernelD d t x - heatKernelD d t₀ x) (𝓝 t₀) (𝓝 0) := by
      simpa using hcont.tendsto.sub_const (heatKernelD d t₀ x)
    simpa using continuous_abs.continuousAt.tendsto.comp hsub
  simpa using tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim

/-! ## 2. General `L¹` convolution operator on `L²(ℝ^d)` -/

/-- Pointwise convolution `(K * f)(x) = ∫ y, K(y) f(x - y)`. -/
def convFun {d : ℕ} (K : Vd d → ℝ) (f : Vd d → ℂ) (x : Vd d) : ℂ :=
  ∫ y : Vd d, ((K y : ℝ) : ℂ) * f (x - y)

private lemma quasiMeasurePreserving_sub_prod' {d : ℕ} :
    MeasureTheory.Measure.QuasiMeasurePreserving (fun p : Vd d × Vd d => p.1 - p.2)
      ((volume : Measure (Vd d)).prod volume) volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_sub_prod (volume : Measure (Vd d)) volume).quasiMeasurePreserving

private lemma measurePreserving_sub_left' {d : ℕ} (x : Vd d) :
    MeasurePreserving (fun y : Vd d => x - y) (volume : Measure (Vd d)) volume := by
  have h1 : MeasurePreserving (fun y : Vd d => x + y) (volume : Measure (Vd d)) volume :=
    MeasureTheory.measurePreserving_add_left (volume : Measure (Vd d)) x
  have h2 : MeasurePreserving (fun y : Vd d => -y) (volume : Measure (Vd d)) volume :=
    Measure.measurePreserving_neg (volume : Measure (Vd d))
  simpa [sub_eq_add_neg, Function.comp_def] using h1.comp h2

private lemma aestronglyMeasurable_convFun {d : ℕ} {K : Vd d → ℝ}
    (hK : Integrable K volume) {f : Vd d → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (convFun K f) volume := by
  have h1 : AEStronglyMeasurable (fun p : Vd d × Vd d => ((K p.2 : ℝ) : ℂ))
      (volume.prod volume) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hK.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h2 : AEStronglyMeasurable (fun p : Vd d × Vd d => f (p.1 - p.2)) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod'
  exact (h1.mul h2).integral_prod_right'

private lemma lintegral_conv_norm_sq_le {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume)
    (f : L2d d) :
    ∫⁻ x : Vd d, (∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ)
      ≤ (∫⁻ y : Vd d, ENNReal.ofReal |K y|) ^ (2 : ℝ) *
          ∫⁻ x : Vd d, ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2) := by
  have hKmeas : AEMeasurable (fun y : Vd d => ENNReal.ofReal |K y|) volume :=
    hK.abs.aemeasurable.ennreal_ofReal
  have hKhalf : AEMeasurable (fun y : Vd d => ENNReal.ofReal (Real.sqrt |K y|)) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      hK.abs.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hinner : ∀ x : Vd d,
      (∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ)
        ≤ (∫⁻ y : Vd d, ENNReal.ofReal |K y|) *
            ∫⁻ y : Vd d, ENNReal.ofReal |K y| * ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2) := by
    intro x
    have hfmeas : AEMeasurable (fun y : Vd d =>
        ENNReal.ofReal (Real.sqrt |K y| * ‖(f : Vd d → ℂ) (x - y)‖)) volume := by
      have hfs : AEStronglyMeasurable (fun y : Vd d => (f : Vd d → ℂ) (x - y)) volume :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_sub_left' x).quasiMeasurePreserving
      exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hK.abs.aestronglyMeasurable).mul
        hfs.norm).aemeasurable.ennreal_ofReal
    have hsplit : (fun y : Vd d => ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) =
        fun y => ENNReal.ofReal (Real.sqrt |K y|) *
          ENNReal.ofReal (Real.sqrt |K y| * ‖(f : Vd d → ℂ) (x - y)‖) := by
      funext y
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (abs_nonneg _)]
    rw [hsplit]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hKhalf hfmeas
    have hrhs1 : (∫⁻ y : Vd d, ENNReal.ofReal (Real.sqrt |K y|) ^ (2 : ℝ)) =
        ∫⁻ y : Vd d, ENNReal.ofReal |K y| := by
      refine lintegral_congr fun y => ?_
      rw [ENNReal.rpow_two, pow_two, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        Real.mul_self_sqrt (abs_nonneg _)]
    have hrhs2 : (∫⁻ y : Vd d,
        ENNReal.ofReal (Real.sqrt |K y| * ‖(f : Vd d → ℂ) (x - y)‖) ^ (2 : ℝ)) =
        ∫⁻ y : Vd d, ENNReal.ofReal |K y| * ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2) := by
      refine lintegral_congr fun y => ?_
      have hnn : 0 ≤ Real.sqrt |K y| * ‖(f : Vd d → ℂ) (x - y)‖ := by positivity
      rw [ENNReal.rpow_two, pow_two, ← ENNReal.ofReal_mul hnn, ← pow_two, mul_pow,
        Real.sq_sqrt (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hrhs1, hrhs2] at hcs
    calc (∫⁻ y : Vd d, ENNReal.ofReal (Real.sqrt |K y|) *
            ENNReal.ofReal (Real.sqrt |K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ)
        ≤ ((∫⁻ y : Vd d, ENNReal.ofReal |K y|) ^ (1 / 2 : ℝ) *
            (∫⁻ y : Vd d, ENNReal.ofReal |K y| *
              ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hcs (by norm_num)
      _ = (∫⁻ y : Vd d, ENNReal.ofReal |K y|) *
            ∫⁻ y : Vd d, ENNReal.ofReal |K y| * ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
  have hprod_meas : AEMeasurable
      (fun p : Vd d × Vd d =>
        ENNReal.ofReal |K p.2| * ENNReal.ofReal (‖(f : Vd d → ℂ) (p.1 - p.2)‖ ^ 2))
      ((volume : Measure (Vd d)).prod volume) := by
    have h1 : AEMeasurable (fun p : Vd d × Vd d => ENNReal.ofReal |K p.2|) (volume.prod volume) :=
      hKmeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : AEStronglyMeasurable (fun p : Vd d × Vd d => (f : Vd d → ℂ) (p.1 - p.2))
        (volume.prod volume) :=
      (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod'
    exact h1.mul ((h2.norm.pow 2).aemeasurable.ennreal_ofReal)
  have hKfin : ∫⁻ y : Vd d, ENNReal.ofReal |K y| ≠ ⊤ := by
    have hlt := hK.abs.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => abs_nonneg (K y))] at hlt
    exact hlt.ne
  have hffin : ∫⁻ x : Vd d, ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2) ≠ ⊤ := by
    have hint : Integrable (fun x : Vd d => ‖(f : Vd d → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp f).integrable_norm_pow (by norm_num)
    have hlt := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)] at hlt
    exact hlt.ne
  calc ∫⁻ x : Vd d, (∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ)
      ≤ ∫⁻ x : Vd d, (∫⁻ y : Vd d, ENNReal.ofReal |K y|) *
          ∫⁻ y : Vd d, ENNReal.ofReal |K y| * ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2) :=
        lintegral_mono hinner
    _ = (∫⁻ y : Vd d, ENNReal.ofReal |K y|) *
          ∫⁻ x : Vd d, ∫⁻ y : Vd d,
            ENNReal.ofReal |K y| * ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2) :=
        lintegral_const_mul' _ _ hKfin
    _ = (∫⁻ y : Vd d, ENNReal.ofReal |K y|) *
          ∫⁻ y : Vd d, ∫⁻ x : Vd d,
            ENNReal.ofReal |K y| * ENNReal.ofReal (‖(f : Vd d → ℂ) (x - y)‖ ^ 2) := by
        rw [lintegral_lintegral_swap hprod_meas]
    _ = (∫⁻ y : Vd d, ENNReal.ofReal |K y|) *
          ∫⁻ y : Vd d, ENNReal.ofReal |K y| *
            ∫⁻ x : Vd d, ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2) := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2)) y
    _ = (∫⁻ y : Vd d, ENNReal.ofReal |K y|) ^ (2 : ℝ) *
          ∫⁻ x : Vd d, ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2) := by
        rw [lintegral_mul_const' _ _ hffin, ← mul_assoc, ENNReal.rpow_two, pow_two]

private lemma ae_integrable_conv_integrand {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume)
    (f : L2d d) :
    ∀ᵐ x : Vd d ∂volume,
      Integrable (fun y : Vd d => ((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)) volume := by
  have hKfin : ∫⁻ y : Vd d, ENNReal.ofReal |K y| ≠ ⊤ := by
    have hlt := hK.abs.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => abs_nonneg (K y))] at hlt
    exact hlt.ne
  have hffin : ∫⁻ x : Vd d, ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2) ≠ ⊤ := by
    have hint : Integrable (fun x : Vd d => ‖(f : Vd d → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp f).integrable_norm_pow (by norm_num)
    have hlt := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)] at hlt
    exact hlt.ne
  have hlt_top : ∫⁻ x : Vd d,
      (∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ) < ⊤ :=
    lt_of_le_of_lt (lintegral_conv_norm_sq_le K hK f)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hKfin) hffin.lt_top)
  have hae : ∀ᵐ x : Vd d ∂volume,
      (∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ) < ⊤ :=
    ae_lt_top' (by
      have h1 : AEMeasurable (fun p : Vd d × Vd d =>
          ENNReal.ofReal (|K p.2| * ‖(f : Vd d → ℂ) (p.1 - p.2)‖)) (volume.prod volume) := by
        have hk : AEStronglyMeasurable (fun p : Vd d × Vd d => |K p.2|) (volume.prod volume) :=
          hK.abs.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have hfs : AEStronglyMeasurable (fun p : Vd d × Vd d => (f : Vd d → ℂ) (p.1 - p.2))
            (volume.prod volume) :=
          (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod'
        exact (hk.mul hfs.norm).aemeasurable.ennreal_ofReal
      exact (h1.lintegral_prod_right').pow_const (2 : ℝ)) hlt_top.ne
  filter_upwards [hae] with x hx
  have hmeas : AEStronglyMeasurable
      (fun y : Vd d => ((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hK.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (measurePreserving_sub_left' x).quasiMeasurePreserving)
  refine ⟨hmeas, ?_⟩
  have hfin : ∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖) < ⊤ := by
    by_contra h
    push_neg at h
    rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact lt_irrefl ⊤ hx
  have heq : (fun y : Vd d => ‖((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)‖ₑ) =
      fun y => ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖) := by
    funext y
    rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change ∫⁻ y : Vd d, ‖((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)‖ₑ < ⊤
  rwa [heq]

theorem eLpNorm_convFun_le {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume) (f : L2d d) :
    eLpNorm (convFun K (f : Vd d → ℂ)) 2 volume
      ≤ ENNReal.ofReal (∫ y : Vd d, |K y|) * eLpNorm (f : Vd d → ℂ) 2 volume := by
  have hpt : ∀ x : Vd d, ‖convFun K (f : Vd d → ℂ) x‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖)) ^ (2 : ℝ) := by
    intro x
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc ‖∫ y : Vd d, ((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)‖ₑ
        ≤ ∫⁻ y : Vd d, ‖((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y : Vd d, ENNReal.ofReal (|K y| * ‖(f : Vd d → ℂ) (x - y)‖) := by
          refine lintegral_congr fun y => ?_
          rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq := (lintegral_mono hpt).trans (lintegral_conv_norm_sq_le K hK f)
  have hKeq : ∫⁻ y : Vd d, ENNReal.ofReal |K y| = ENNReal.ofReal (∫ y : Vd d, |K y|) :=
    (ofReal_integral_eq_lintegral_ofReal hK.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
  have hfeq : ∫⁻ x : Vd d, ENNReal.ofReal (‖(f : Vd d → ℂ) x‖ ^ 2) =
      ∫⁻ x : Vd d, ‖(f : Vd d → ℂ) x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, pow_two, ← ofReal_norm_eq_enorm, pow_two,
      ENNReal.ofReal_mul (norm_nonneg _)]
  rw [hKeq, hfeq] at hsq
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  calc (∫⁻ x : Vd d, ‖convFun K (f : Vd d → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (∫ y : Vd d, |K y|) ^ (2 : ℝ) *
          ∫⁻ x : Vd d, ‖(f : Vd d → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa using ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = ENNReal.ofReal (∫ y : Vd d, |K y|) *
          (∫⁻ x : Vd d, ‖(f : Vd d → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

theorem memLp_convFun {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume) (f : L2d d) :
    MemLp (convFun K (f : Vd d → ℂ)) 2 volume := by
  refine ⟨aestronglyMeasurable_convFun hK (Lp.aestronglyMeasurable f), ?_⟩
  exact lt_of_le_of_lt (eLpNorm_convFun_le K hK f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top)

/-- Convolution with an `L¹` real kernel as a bounded operator on `L²(ℝ^d)`. -/
def convOp {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume) : L2d d →L[ℂ] L2d d :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_convFun K hK f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_convFun K hK (f + g)),
          Lp.coeFn_add ((memLp_convFun K hK f).toLp _) ((memLp_convFun K hK g).toLp _),
          MemLp.coeFn_toLp (memLp_convFun K hK f),
          MemLp.coeFn_toLp (memLp_convFun K hK g),
          ae_integrable_conv_integrand K hK f,
          ae_integrable_conv_integrand K hK g] with x h1 h2 h3 h4 hif hig
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold convFun
        have hadd : (fun y : Vd d => ((K y : ℝ) : ℂ) * ((f + g : L2d d) : Vd d → ℂ) (x - y))
            =ᵐ[volume] fun y => ((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y) +
              ((K y : ℝ) : ℂ) * (g : Vd d → ℂ) (x - y) := by
          have hsub := (measurePreserving_sub_left' x).quasiMeasurePreserving.ae (Lp.coeFn_add f g)
          filter_upwards [hsub] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hadd, integral_add hif hig]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_convFun K hK (c • f)),
          Lp.coeFn_smul c ((memLp_convFun K hK f).toLp _),
          MemLp.coeFn_toLp (memLp_convFun K hK f)] with x h1 h2 h3
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        unfold convFun
        have hsm : (fun y : Vd d => ((K y : ℝ) : ℂ) * ((c • f : L2d d) : Vd d → ℂ) (x - y))
            =ᵐ[volume] fun y => c * (((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)) := by
          have hsub := (measurePreserving_sub_left' x).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
          filter_upwards [hsub] with y hy
          simp only [hy, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae hsm, integral_const_mul] }
    (∫ y : Vd d, |K y|)
    (fun f => by
      change ‖(memLp_convFun K hK f).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      calc (eLpNorm (convFun K (f : Vd d → ℂ)) 2 volume).toReal
          ≤ (ENNReal.ofReal (∫ y : Vd d, |K y|) * eLpNorm (f : Vd d → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne)
              (eLpNorm_convFun_le K hK f)
        _ = (∫ y : Vd d, |K y|) * (eLpNorm (f : Vd d → ℂ) 2 volume).toReal := by
            rw [ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)])

theorem convOp_coeFn {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume) (f : L2d d) :
    ((convOp K hK f : L2d d) : Vd d → ℂ) =ᵐ[volume] convFun K (f : Vd d → ℂ) :=
  MemLp.coeFn_toLp (memLp_convFun K hK f)

theorem norm_convOp_le {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume) :
    ‖convOp K hK‖ ≤ ∫ y : Vd d, |K y| :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => abs_nonneg _) _

theorem convOp_sub {d : ℕ} (K₁ K₂ : Vd d → ℝ) (hK₁ : Integrable K₁ volume)
    (hK₂ : Integrable K₂ volume) :
    convOp K₁ hK₁ - convOp K₂ hK₂ = convOp (K₁ - K₂) (hK₁.sub hK₂) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (convOp K₁ hK₁ f) (convOp K₂ hK₂ f),
    convOp_coeFn K₁ hK₁ f, convOp_coeFn K₂ hK₂ f,
    convOp_coeFn (K₁ - K₂) (hK₁.sub hK₂) f,
    ae_integrable_conv_integrand K₁ hK₁ f,
    ae_integrable_conv_integrand K₂ hK₂ f] with x hsub h1 h2 h3 hi1 hi2
  simp only [ContinuousLinearMap.sub_apply, hsub, Pi.sub_apply, h1, h2, h3]
  unfold convFun
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, Complex.ofReal_sub]
  ring

theorem convOp_positivityPreserving {d : ℕ} (K : Vd d → ℝ) (hK : Integrable K volume)
    (hKpos : ∀ y, 0 ≤ K y) {f : L2d d} (hf : L2Nonnegative f) :
    L2Nonnegative (convOp K hK f) := by
  filter_upwards [convOp_coeFn K hK f, ae_integrable_conv_integrand K hK f] with x hx hi
  rw [hx]
  unfold convFun
  have hfsub : ∀ᵐ y : Vd d ∂volume, ((f : Vd d → ℂ) (x - y)).im = 0 ∧
      0 ≤ ((f : Vd d → ℂ) (x - y)).re :=
    (measurePreserving_sub_left' x).quasiMeasurePreserving.ae hf
  constructor
  · change Complex.imCLM (∫ y : Vd d, ((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y)) = 0
    rw [← Complex.imCLM.integral_comp_comm hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hfsub] with y hy
    simp [Complex.imCLM_apply, Complex.mul_im, hy.1]
  · change 0 ≤ Complex.reCLM (∫ y : Vd d, ((K y : ℝ) : ℂ) * (f : Vd d → ℂ) (x - y))
    rw [← Complex.reCLM.integral_comp_comm hi]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hfsub] with y hy
    simp [Complex.reCLM_apply, Complex.mul_re, hy.1]
    exact mul_nonneg (hKpos y) hy.2

/-! ## 3. Free heat semigroup and free resolvent `R₀(λ) = (-½Δ + λ)⁻¹` -/

/-- The free heat semigroup `P_t = exp(t Δ / 2)` as convolution with `heatKernelD d t`. -/
def freeHeatOp (d : ℕ) (t : ℝ) (ht : 0 < t) : L2d d →L[ℂ] L2d d :=
  convOp (heatKernelD d t) (integrable_heatKernelD d ht)

/-- Total extension of `freeHeatOp` (zero for `t ≤ 0`). -/
def freeHeatOpTotal (d : ℕ) (t : ℝ) : L2d d →L[ℂ] L2d d :=
  if ht : 0 < t then freeHeatOp d t ht else 0

theorem norm_freeHeatOp_le (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖freeHeatOp d t ht‖ ≤ 1 := by
  calc ‖freeHeatOp d t ht‖
      ≤ ∫ y : Vd d, |heatKernelD d t y| := norm_convOp_le _ _
    _ = ∫ y : Vd d, heatKernelD d t y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        exact abs_of_nonneg (heatKernelD_nonneg ht y)
    _ = 1 := integral_heatKernelD d ht

theorem norm_freeHeatOpTotal_le (d : ℕ) (t : ℝ) : ‖freeHeatOpTotal d t‖ ≤ 1 := by
  unfold freeHeatOpTotal
  split_ifs with ht
  · exact norm_freeHeatOp_le d ht
  · rw [norm_zero]; exact zero_le_one

theorem freeHeatOp_positivityPreserving (d : ℕ) {t : ℝ} (ht : 0 < t) {f : L2d d}
    (hf : L2Nonnegative f) : L2Nonnegative (freeHeatOp d t ht f) :=
  convOp_positivityPreserving _ _ (heatKernelD_nonneg ht) hf

theorem freeHeatOpTotal_positivityPreserving (d : ℕ) (t : ℝ) {f : L2d d}
    (hf : L2Nonnegative f) : L2Nonnegative (freeHeatOpTotal d t f) := by
  unfold freeHeatOpTotal
  split_ifs with ht
  · exact freeHeatOp_positivityPreserving d ht hf
  · simp only [ContinuousLinearMap.zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vd d))] with x hx
    simp

theorem continuousOn_freeHeatOpTotal_apply (d : ℕ) (f : L2d d) :
    ContinuousOn (fun t : ℝ => freeHeatOpTotal d t f) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀pos : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hlt := tendsto_integral_abs_heatKernelD_sub d ht₀pos
  have hev : ∀ᶠ t in 𝓝 t₀,
      (∫ x : Vd d, |heatKernelD d t x - heatKernelD d t₀ x|) * ‖f‖ < ε := by
    have hmul : Tendsto (fun t : ℝ =>
        (∫ x : Vd d, |heatKernelD d t x - heatKernelD d t₀ x|) * ‖f‖) (𝓝 t₀) (𝓝 0) := by
      simpa using hlt.mul_const ‖f‖
    exact hmul.eventually (gt_mem_nhds hε)
  filter_upwards [Ioi_mem_nhds ht₀pos, hev] with t ht hbd
  have htpos : 0 < t := ht
  rw [dist_eq_norm]
  rw [show freeHeatOpTotal d t = freeHeatOp d t htpos from dif_pos htpos]
  rw [show freeHeatOpTotal d t₀ = freeHeatOp d t₀ ht₀pos from dif_pos ht₀pos]
  calc ‖freeHeatOp d t htpos f - freeHeatOp d t₀ ht₀pos f‖
      = ‖(convOp (heatKernelD d t) (integrable_heatKernelD d htpos) -
            convOp (heatKernelD d t₀) (integrable_heatKernelD d ht₀pos)) f‖ := rfl
    _ = ‖convOp (heatKernelD d t - heatKernelD d t₀)
            ((integrable_heatKernelD d htpos).sub (integrable_heatKernelD d ht₀pos)) f‖ := by
          rw [convOp_sub]
    _ ≤ ‖convOp (heatKernelD d t - heatKernelD d t₀)
            ((integrable_heatKernelD d htpos).sub (integrable_heatKernelD d ht₀pos))‖ * ‖f‖ :=
          ContinuousLinearMap.le_opNorm _ f
    _ ≤ (∫ x : Vd d, |heatKernelD d t x - heatKernelD d t₀ x|) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (norm_convOp_le _ _) (norm_nonneg f)
    _ < ε := hbd

theorem integrableOn_exp_freeHeatOpTotal (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (f : L2d d) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)
      (Set.Ioi 0) volume := by
  have hcont : ContinuousOn
      (fun t : ℝ => ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn.smul
      (continuousOn_freeHeatOpTotal_apply d f)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)
      (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * ‖f‖) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖f‖
  refine hbound.mono' hmeas ?_
  filter_upwards with t
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hle : ‖freeHeatOpTotal d t f‖ ≤ ‖f‖ :=
    ((freeHeatOpTotal d t).le_opNorm f).trans
      (by
        have h := mul_le_mul_of_nonneg_right (norm_freeHeatOpTotal_le d t) (norm_nonneg f)
        rwa [one_mul] at h)
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

theorem integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) = lam⁻¹ := by
  rw [integral_exp_mul_Ioi (by linarith : -lam < 0) 0, mul_zero, Real.exp_zero]
  field_simp [ne_of_gt hlam]

/-- **The free resolvent `R₀(λ) = (-½Δ + λ)⁻¹`** on `L²(ℝ^d)` for `λ > 0`. -/
def freeResolvent (d : ℕ) (lam : ℝ) (hlam : 0 < lam) : L2d d →L[ℂ] L2d d :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f
      map_add' := fun f g => by
        have h := integral_add (integrableOn_exp_freeHeatOpTotal d hlam f)
          (integrableOn_exp_freeHeatOpTotal d hlam g)
        rw [← h]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [map_add, smul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [map_smul, smul_comm] }
    lam⁻¹
    (fun f => by
      calc ‖∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f‖
          ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * ‖f‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖f‖) ?_
            filter_upwards with t
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            have hle : ‖freeHeatOpTotal d t f‖ ≤ ‖f‖ :=
              ((freeHeatOpTotal d t).le_opNorm f).trans
                (by
                  have h := mul_le_mul_of_nonneg_right (norm_freeHeatOpTotal_le d t) (norm_nonneg f)
                  rwa [one_mul] at h)
            exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = lam⁻¹ * ‖f‖ := by
            rw [integral_mul_const, integral_exp_neg_mul_Ioi hlam])

theorem freeResolvent_apply (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (f : L2d d) :
    freeResolvent d lam hlam f =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f := rfl

theorem norm_freeResolvent_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ‖freeResolvent d lam hlam‖ ≤ lam⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hlam.le) _

/-! ## 4. Closedness and positivity preservation of `L2Nonnegative` -/

private lemma integrableOn_of_L2 {d : ℕ} (u : L2d d) {s : Set (Vd d)}
    (hsfin : volume s ≠ ⊤) : IntegrableOn (u : Vd d → ℂ) s volume := by
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hsfin.lt_top]⟩
  exact ((Lp.memLp u).restrict s).integrable one_le_two

/-- Set-integral characterization of `L2Nonnegative`. -/
theorem l2Nonnegative_iff_setIntegral {d : ℕ} (u : L2d d) :
    L2Nonnegative u ↔
      ∀ (s : Set (Vd d)), MeasurableSet s → (volume s) ≠ ⊤ →
        (∫ x in s, (u : Vd d → ℂ) x).im = 0 ∧ 0 ≤ (∫ x in s, (u : Vd d → ℂ) x).re := by
  constructor
  · intro hu s _ hsfin
    have hint : IntegrableOn (u : Vd d → ℂ) s volume := integrableOn_of_L2 u hsfin
    constructor
    · change Complex.imCLM (∫ x in s, (u : Vd d → ℂ) x) = 0
      rw [← Complex.imCLM.integral_comp_comm hint]
      exact integral_eq_zero_of_ae (ae_restrict_of_ae (hu.mono fun _ hx => hx.1))
    · change 0 ≤ Complex.reCLM (∫ x in s, (u : Vd d → ℂ) x)
      rw [← Complex.reCLM.integral_comp_comm hint]
      exact integral_nonneg_of_ae (ae_restrict_of_ae (hu.mono fun _ hx => hx.2))
  · intro h
    let g : Vd d → ℂ := (Lp.aestronglyMeasurable u).mk u
    have hgm : Measurable g := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
    have hgu : (u : Vd d → ℂ) =ᵐ[volume] g := (Lp.aestronglyMeasurable u).ae_eq_mk
    have him_pos : volume {x : Vd d | 0 < (g x).im} = 0 := by
      have hcov : {x : Vd d | 0 < (g x).im} =
          ⋃ n : ℕ, {x : Vd d | 0 < (g x).im} ∩ Metric.closedBall 0 n := by
        ext x; simp [exists_nat_ge ‖x‖]
      rw [hcov]
      refine measure_iUnion_null fun n => ?_
      set s := {x : Vd d | 0 < (g x).im} ∩ Metric.closedBall 0 n
      have hsm : MeasurableSet s :=
        (measurableSet_lt measurable_const (Complex.continuous_im.measurable.comp hgm)).inter
          Metric.isClosed_closedBall.measurableSet
      have hsfin : volume s ≠ ⊤ :=
        (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
      have hint : IntegrableOn (u : Vd d → ℂ) s volume := integrableOn_of_L2 u hsfin
      have hzero : ∫ x in s, (g x).im = 0 := by
        have h1 := (h s hsm hsfin).1
        change Complex.imCLM (∫ x in s, (u : Vd d → ℂ) x) = 0 at h1
        rw [← Complex.imCLM.integral_comp_comm hint] at h1
        rw [← integral_congr_ae (ae_restrict_of_ae (hgu.mono fun _ hx => congrArg Complex.im hx))]
        exact h1
      have hnn : 0 ≤ᵐ[volume.restrict s] fun x : Vd d => (g x).im :=
        (ae_restrict_mem hsm).mono fun _ hx => hx.1.le
      have hint_im : IntegrableOn (fun x : Vd d => (g x).im) s volume :=
        (Complex.imCLM.integrable_comp hint).congr
          (ae_restrict_of_ae (hgu.mono fun _ hx => congrArg Complex.im hx))
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_im).mp hzero
      have hbad : ∀ᵐ x : Vd d ∂(volume.restrict s), False := by
        filter_upwards [hae0, ae_restrict_mem hsm] with x hx0 hx
        exact (ne_of_gt hx.1) hx0
      exact ae_iff.mp hbad |> fun h => by simpa using h
    have him_neg : volume {x : Vd d | (g x).im < 0} = 0 := by
      have hcov : {x : Vd d | (g x).im < 0} =
          ⋃ n : ℕ, {x : Vd d | (g x).im < 0} ∩ Metric.closedBall 0 n := by
        ext x; simp [exists_nat_ge ‖x‖]
      rw [hcov]
      refine measure_iUnion_null fun n => ?_
      set s := {x : Vd d | (g x).im < 0} ∩ Metric.closedBall 0 n
      have hsm : MeasurableSet s :=
        (measurableSet_lt (Complex.continuous_im.measurable.comp hgm) measurable_const).inter
          Metric.isClosed_closedBall.measurableSet
      have hsfin : volume s ≠ ⊤ :=
        (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
      have hint : IntegrableOn (u : Vd d → ℂ) s volume := integrableOn_of_L2 u hsfin
      have hzero : ∫ x in s, -(g x).im = 0 := by
        have h1 := (h s hsm hsfin).1
        change Complex.imCLM (∫ x in s, (u : Vd d → ℂ) x) = 0 at h1
        rw [← Complex.imCLM.integral_comp_comm hint] at h1
        have h2 : ∫ x in s, (g x).im = 0 := by
          rw [← integral_congr_ae (ae_restrict_of_ae (hgu.mono fun _ hx => congrArg Complex.im hx))]
          exact h1
        rw [integral_neg, h2, neg_zero]
      have hnn : 0 ≤ᵐ[volume.restrict s] fun x : Vd d => -(g x).im :=
        (ae_restrict_mem hsm).mono fun x hx => by
          show 0 ≤ -(g x).im
          have : (g x).im < 0 := hx.1; linarith
      have hint_im : IntegrableOn (fun x : Vd d => -(g x).im) s volume :=
        ((Complex.imCLM.integrable_comp hint).congr
          (ae_restrict_of_ae (hgu.mono fun _ hx => congrArg Complex.im hx))).neg
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_im).mp hzero
      have hbad : ∀ᵐ x : Vd d ∂(volume.restrict s), False := by
        filter_upwards [hae0, ae_restrict_mem hsm] with x hx0 hx
        change -(g x).im = 0 at hx0
        have : (g x).im < 0 := hx.1; linarith
      exact ae_iff.mp hbad |> fun h => by simpa using h
    have hre_neg : volume {x : Vd d | (g x).re < 0} = 0 := by
      have hcov : {x : Vd d | (g x).re < 0} =
          ⋃ n : ℕ, {x : Vd d | (g x).re < 0} ∩ Metric.closedBall 0 n := by
        ext x; simp [exists_nat_ge ‖x‖]
      rw [hcov]
      refine measure_iUnion_null fun n => ?_
      set s := {x : Vd d | (g x).re < 0} ∩ Metric.closedBall 0 n
      have hsm : MeasurableSet s :=
        (measurableSet_lt (Complex.continuous_re.measurable.comp hgm) measurable_const).inter
          Metric.isClosed_closedBall.measurableSet
      have hsfin : volume s ≠ ⊤ :=
        (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
      have hint : IntegrableOn (u : Vd d → ℂ) s volume := integrableOn_of_L2 u hsfin
      have hle : ∫ x in s, -(g x).re ≤ 0 := by
        have h1 := (h s hsm hsfin).2
        change 0 ≤ Complex.reCLM (∫ x in s, (u : Vd d → ℂ) x) at h1
        rw [← Complex.reCLM.integral_comp_comm hint] at h1
        have h2 : 0 ≤ ∫ x in s, (g x).re := by
          rw [← integral_congr_ae (ae_restrict_of_ae (hgu.mono fun _ hx => congrArg Complex.re hx))]
          exact h1
        rw [integral_neg]
        linarith
      have hnn : 0 ≤ᵐ[volume.restrict s] fun x : Vd d => -(g x).re :=
        (ae_restrict_mem hsm).mono fun x hx => by
          show 0 ≤ -(g x).re
          have : (g x).re < 0 := hx.1; linarith
      have hint_re : IntegrableOn (fun x : Vd d => -(g x).re) s volume :=
        ((Complex.reCLM.integrable_comp hint).congr
          (ae_restrict_of_ae (hgu.mono fun _ hx => congrArg Complex.re hx))).neg
      have hzero : ∫ x in s, -(g x).re = 0 :=
        le_antisymm hle (integral_nonneg_of_ae hnn)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_re).mp hzero
      have hbad : ∀ᵐ x : Vd d ∂(volume.restrict s), False := by
        filter_upwards [hae0, ae_restrict_mem hsm] with x hx0 hx
        change -(g x).re = 0 at hx0
        have : (g x).re < 0 := hx.1; linarith
      exact ae_iff.mp hbad |> fun h => by simpa using h
    have h1 : ∀ᵐ x : Vd d ∂volume, (g x).im ≤ 0 := ae_iff.mpr (by simpa [not_le] using him_pos)
    have h2 : ∀ᵐ x : Vd d ∂volume, 0 ≤ (g x).im := ae_iff.mpr (by simpa [not_le] using him_neg)
    have h3 : ∀ᵐ x : Vd d ∂volume, 0 ≤ (g x).re := ae_iff.mpr (by simpa [not_le] using hre_neg)
    filter_upwards [hgu, h1, h2, h3] with x hgx hx1 hx2 hx3
    rw [hgx]
    exact ⟨le_antisymm hx1 hx2, hx3⟩

theorem l2Nonnegative_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {d : ℕ}
    {u : α → L2d d} {u₀ : L2d d} (hnonneg : ∀ a, L2Nonnegative (u a))
    (htend : Tendsto u l (𝓝 u₀)) : L2Nonnegative u₀ := by
  rw [l2Nonnegative_iff_setIntegral]
  intro s hs hsfin
  let χ : L2d d := indicatorConstLp 2 hs hsfin (1 : ℂ)
  have hinner : Tendsto (fun a => inner ℂ χ (u a)) l (𝓝 (inner ℂ χ u₀)) :=
    ((innerSL ℂ χ).continuous.tendsto u₀).comp htend
  have heq : ∀ w : L2d d, inner ℂ χ w = ∫ x in s, (w : Vd d → ℂ) x := fun w =>
    L2.inner_indicatorConstLp_one hs hsfin w
  rw [← heq u₀]
  have hcond : ∀ a, (inner ℂ χ (u a)).im = 0 ∧ 0 ≤ (inner ℂ χ (u a)).re := by
    intro a
    rw [heq (u a)]
    exact (l2Nonnegative_iff_setIntegral (u a)).mp (hnonneg a) s hs hsfin
  have him : Tendsto (fun a => (inner ℂ χ (u a)).im) l (𝓝 (inner ℂ χ u₀).im) :=
    (Complex.continuous_im.tendsto _).comp hinner
  have hre : Tendsto (fun a => (inner ℂ χ (u a)).re) l (𝓝 (inner ℂ χ u₀).re) :=
    (Complex.continuous_re.tendsto _).comp hinner
  exact ⟨tendsto_nhds_unique him (by simpa [fun a => (hcond a).1] using tendsto_const_nhds),
    ge_of_tendsto' hre (fun a => (hcond a).2)⟩

theorem l2Nonnegative_add {d : ℕ} {f g : L2d d} (hf : L2Nonnegative f) (hg : L2Nonnegative g) :
    L2Nonnegative (f + g) := by
  filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx
  rw [hadd, Pi.add_apply, Complex.add_im, Complex.add_re]
  exact ⟨by linarith [hfx.1, hgx.1], by linarith [hfx.2, hgx.2]⟩

theorem l2Nonnegative_zero {d : ℕ} : L2Nonnegative (0 : L2d d) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Vd d))] with x _
  simp

theorem l2Nonnegative_smul_of_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : L2d d}
    (hf : L2Nonnegative f) : L2Nonnegative (((c : ℝ) : ℂ) • f) := by
  filter_upwards [Lp.coeFn_smul ((c : ℝ) : ℂ) f, hf] with x hsm hx
  rw [hsm, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, hx.1, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg hc hx.2⟩

/-- **The free resolvent `R₀(λ)` is positivity preserving** for every `λ > 0`. -/
theorem freeResolvent_positivityPreserving (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {f : L2d d}
    (hf : L2Nonnegative f) : L2Nonnegative (freeResolvent d lam hlam f) := by
  rw [l2Nonnegative_iff_setIntegral]
  intro s hs hsfin
  let χ : L2d d := indicatorConstLp 2 hs hsfin (1 : ℂ)
  have heq : ∀ w : L2d d, inner ℂ χ w = ∫ x in s, (w : Vd d → ℂ) x := fun w =>
    L2.inner_indicatorConstLp_one hs hsfin w
  rw [← heq (freeResolvent d lam hlam f), freeResolvent_apply]
  have hint := integrableOn_exp_freeHeatOpTotal d hlam f
  have hcomm := (innerSL ℂ χ).integral_comp_comm hint
  change (innerSL ℂ χ (∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)).im = 0 ∧
    0 ≤ (innerSL ℂ χ (∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)).re
  rw [← hcomm]
  have hci := (innerSL ℂ χ).integrable_comp hint
  have hcond : ∀ t : ℝ,
      (innerSL ℂ χ (((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)).im = 0 ∧
      0 ≤ (innerSL ℂ χ (((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)).re := by
    intro t
    have hnn := l2Nonnegative_smul_of_nonneg (Real.exp_pos (-lam * t)).le
      (freeHeatOpTotal_positivityPreserving d t hf)
    change (inner ℂ χ _).im = 0 ∧ 0 ≤ (inner ℂ χ _).re
    rw [heq]
    exact (l2Nonnegative_iff_setIntegral _).mp hnn s hs hsfin
  constructor
  · change Complex.imCLM (∫ t in Set.Ioi (0 : ℝ),
      innerSL ℂ χ (((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f)) = 0
    rw [← Complex.imCLM.integral_comp_comm hci]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => (hcond t).1)
  · change 0 ≤ Complex.reCLM (∫ t in Set.Ioi (0 : ℝ),
      innerSL ℂ χ (((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t f))
    rw [← Complex.reCLM.integral_comp_comm hci]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun t => (hcond t).2)

/-! ## 5. Inversion of `-½Δ + λ` on `polyGaussCore` -/

/-- The 1D twisted derivative `p'(s) - ½ s p(s)` on univariate complex polynomials. -/
def coreD1 (p : Polynomial ℂ) : Polynomial ℂ :=
  p.derivative - Polynomial.C (1 / 2 : ℂ) * (Polynomial.X * p)

/-- The 1D kinetic operator `-coreD1²` on univariate complex polynomials. -/
def kin1 (p : Polynomial ℂ) : Polynomial ℂ :=
  -coreD1 (coreD1 p)

/-- The 1D polynomial-Gaussian function `p(s) exp(-s² / 4)`. -/
def pgFun1 (p : Polynomial ℂ) (s : ℝ) : ℂ :=
  Polynomial.eval (s : ℂ) p * ((Real.exp (-(s ^ 2) / 4) : ℝ) : ℂ)

private lemma hasDerivAt_gauss1D (s : ℝ) :
    HasDerivAt (fun r : ℝ => ((Real.exp (-(r ^ 2) / 4) : ℝ) : ℂ))
      ((-(s / 2) : ℝ) * ((Real.exp (-(s ^ 2) / 4) : ℝ) : ℂ)) s := by
  have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2) / 4) (-(s / 2)) s := by
    have := ((hasDerivAt_pow 2 s).neg).div_const (4 : ℝ)
    convert this using 1
    ring
  have h2 := (Real.hasDerivAt_exp (-(s ^ 2) / 4)).comp s h1
  have h3 := h2.ofReal_comp
  convert h3 using 1
  push_cast
  ring

private lemma hasDerivAt_polyEval1D (p : Polynomial ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => Polynomial.eval (r : ℂ) p)
      (Polynomial.eval (s : ℂ) p.derivative) s := by
  have h1 := p.hasDerivAt (s : ℂ)
  have h2 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := by
    simpa using Complex.ofRealCLM.hasDerivAt (x := s)
  have h3 := h1.scomp s h2
  simpa [Function.comp_def] using h3

lemma hasDerivAt_pgFun1 (p : Polynomial ℂ) (s : ℝ) :
    HasDerivAt (pgFun1 p) (pgFun1 (coreD1 p) s) s := by
  unfold pgFun1
  have h := (hasDerivAt_polyEval1D p s).mul (hasDerivAt_gauss1D s)
  convert h using 1
  simp only [coreD1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  push_cast
  ring

lemma norm_pgFun1_le_exp (p : Polynomial ℂ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ s : ℝ, ‖pgFun1 p s‖ ≤ C * (1 + |s|) ^ N * Real.exp (-(s ^ 2) / 4) := by
  refine ⟨∑ i ∈ p.support, ‖p.coeff i‖, p.natDegree,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun s => ?_⟩
  unfold pgFun1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hev : ‖Polynomial.eval (s : ℂ) p‖ ≤
      (∑ i ∈ p.support, ‖p.coeff i‖) * (1 + |s|) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum]
    calc ‖∑ i ∈ p.support, p.coeff i * (s : ℂ) ^ i‖
        ≤ ∑ i ∈ p.support, ‖p.coeff i * (s : ℂ) ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ p.support, ‖p.coeff i‖ * |s| ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ * (1 + |s|) ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc |s| ^ i ≤ (1 + |s|) ^ i :=
                pow_le_pow_left₀ (abs_nonneg s) (by linarith) i
            _ ≤ (1 + |s|) ^ p.natDegree :=
                pow_le_pow_right₀ (by linarith [abs_nonneg s])
              (Polynomial.le_natDegree_of_mem_supp i hi)
      _ = (∑ i ∈ p.support, ‖p.coeff i‖) * (1 + |s|) ^ p.natDegree :=
          (Finset.sum_mul ..).symm
  exact mul_le_mul_of_nonneg_right hev (Real.exp_pos _).le

lemma integrable_pow_mul_exp {b : ℝ} (hb : 0 < b) (N : ℕ) :
    Integrable (fun s : ℝ => (1 + |s|) ^ N * Real.exp (-b * s ^ 2)) volume := by
  let ε : ℝ := b / (2 * ((N : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let C : ℝ := 2 + ε⁻¹
  have hC : 0 ≤ C := by positivity
  have hlin : ∀ s : ℝ, 1 + |s| ≤ C * Real.exp (ε * s ^ 2) := by
    intro s
    have h1 : |s| ≤ 1 + s ^ 2 := by
      nlinarith [sq_nonneg (|s| - 1), sq_abs s]
    have h2 : 1 + |s| ≤ C * (1 + ε * s ^ 2) := by
      have hC1 : 2 ≤ C := by dsimp [C]; linarith [inv_pos.mpr hε]
      have hC2 : 1 ≤ C * ε := by
        dsimp [C]
        rw [add_mul, inv_mul_cancel₀ (ne_of_gt hε)]
        linarith
      nlinarith [sq_nonneg s]
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε * s ^ 2) |> fun h => by
      linarith) hC)
  have hdom : ∀ s : ℝ, (1 + |s|) ^ N * Real.exp (-b * s ^ 2) ≤
      C ^ N * Real.exp (-(b / 2) * s ^ 2) := by
    intro s
    have hpow : (1 + |s|) ^ N ≤ C ^ N * Real.exp ((N : ℝ) * ε * s ^ 2) := by
      calc (1 + |s|) ^ N ≤ (C * Real.exp (ε * s ^ 2)) ^ N :=
            pow_le_pow_left₀ (by positivity) (hlin s) N
        _ = C ^ N * (Real.exp (ε * s ^ 2)) ^ N := mul_pow _ _ _
        _ = C ^ N * Real.exp ((N : ℝ) * ε * s ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 2
            ring
    have hexp_le : (N : ℝ) * ε * s ^ 2 - b * s ^ 2 ≤ -(b / 2) * s ^ 2 := by
      have hle : (N : ℝ) * ε ≤ b / 2 := by
        dsimp [ε]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hfrac : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hpos]; linarith
        calc (N : ℝ) * (b / (2 * ((N : ℝ) + 1)))
            = ((N : ℝ) / ((N : ℝ) + 1)) * (b / 2) := by
              field_simp [ne_of_gt hpos]
          _ ≤ 1 * (b / 2) := mul_le_mul_of_nonneg_right hfrac (by linarith)
          _ = b / 2 := one_mul _
      nlinarith [sq_nonneg s]
    calc (1 + |s|) ^ N * Real.exp (-b * s ^ 2)
        ≤ C ^ N * Real.exp ((N : ℝ) * ε * s ^ 2) * Real.exp (-b * s ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = C ^ N * Real.exp ((N : ℝ) * ε * s ^ 2 - b * s ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ C ^ N * Real.exp (-(b / 2) * s ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  have hint := (integrable_exp_neg_mul_sq (by linarith : 0 < b / 2)).const_mul (C ^ N)
  refine hint.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hdom s

lemma integrable_pgFun1 (p : Polynomial ℂ) : Integrable (pgFun1 p) volume := by
  obtain ⟨C, N, _, hle⟩ := norm_pgFun1_le_exp p
  have hint := (integrable_pow_mul_exp (by norm_num : (0 : ℝ) < 1 / 4) N).const_mul C
  refine hint.mono' (by unfold pgFun1; fun_prop) (Filter.Eventually.of_forall fun s => ?_)
  have h := hle s
  have heq : -(s ^ 2) / 4 = -(1 / 4 : ℝ) * s ^ 2 := by ring
  rw [heq] at h
  linarith

private lemma hasDerivAt_heatKernel1D_time {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun r : ℝ => heatKernel1D r u)
      (((u ^ 2 / (2 * t ^ 2)) - 1 / (2 * t)) * heatKernel1D t u) t := by
  unfold heatKernel1D
  have h1 : HasDerivAt (fun r : ℝ => (2 * Real.pi * r) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ) - 1) * (2 * Real.pi)) t := by
    have hlin : HasDerivAt (fun r : ℝ => 2 * Real.pi * r) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hrpow := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by positivity :
      2 * Real.pi * t ≠ 0))
    simpa [Function.comp_def] using hrpow.comp t hlin
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(u ^ 2) / (2 * r)))
      (Real.exp (-(u ^ 2) / (2 * t)) * (u ^ 2 / (2 * t ^ 2))) t := by
    have hlin : HasDerivAt (fun r : ℝ => 2 * r) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hdiv := (hasDerivAt_const t (-(u ^ 2))).div hlin (by positivity : 2 * t ≠ 0)
    have h := (Real.hasDerivAt_exp (-(u ^ 2) / (2 * t))).comp t hdiv
    convert h using 1
    field_simp [ne_of_gt ht]
    ring
  convert h1.mul h2 using 1
  have hpos : 0 < 2 * Real.pi * t := by positivity
  have hpow : (2 * Real.pi * t) ^ (-(1 / 2 : ℝ) - 1) =
      (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * t)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  rw [hpow]
  field_simp [ne_of_gt ht, ne_of_gt Real.pi_pos]
  ring

private lemma hasDerivAt_heatKernel1D_space {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun s : ℝ => heatKernel1D t s)
      (-(u / t) * heatKernel1D t u) u := by
  unfold heatKernel1D
  have hdiv : HasDerivAt (fun s : ℝ => -(s ^ 2) / (2 * t)) (-(u / t)) u := by
    have h := ((hasDerivAt_pow 2 u).neg).div_const (2 * t)
    convert h using 1
    field_simp [ne_of_gt ht]
    ring
  have h := ((Real.hasDerivAt_exp _).comp u hdiv).const_mul ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)))
  convert h using 1
  ring

private lemma hasDerivAt_heatKernel1D_space2 {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun s : ℝ => -(s / t) * heatKernel1D t s)
      (((u ^ 2 / t ^ 2) - 1 / t) * heatKernel1D t u) u := by
  have h1 : HasDerivAt (fun s : ℝ => -(s / t)) (-(1 / t)) u := by
    simpa using ((hasDerivAt_id u).div_const t).neg
  have h2 := hasDerivAt_heatKernel1D_space ht u
  convert h1.mul h2 using 1
  field_simp [ne_of_gt ht]
  ring

private lemma mul_exp_neg_le_one (r : ℝ) : r * Real.exp (-r) ≤ 1 := by
  have h := Real.add_one_le_exp r
  have hpos : 0 < Real.exp r := Real.exp_pos r
  rw [Real.exp_neg, mul_inv_le_iff₀ hpos, one_mul]
  linarith

private lemma abs_heatKernel1D_time_deriv_le {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (u : ℝ) :
    |((u ^ 2 / (2 * t ^ 2)) - 1 / (2 * t)) * heatKernel1D t u| ≤
      (5 / (2 * a)) * (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hpref : (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
  have hterm1 : (u ^ 2 / (2 * t ^ 2)) * Real.exp (-(u ^ 2) / (2 * t)) ≤ 2 / t := by
    have hme := mul_exp_neg_le_one (u ^ 2 / (4 * t))
    have hexp_split : Real.exp (-(u ^ 2) / (2 * t)) =
        Real.exp (-(u ^ 2 / (4 * t))) * Real.exp (-(u ^ 2 / (4 * t))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le1 : Real.exp (-(u ^ 2 / (4 * t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ u ^ 2 / (4 * t) := div_nonneg (sq_nonneg u) (by linarith)
        linarith)
    calc (u ^ 2 / (2 * t ^ 2)) * Real.exp (-(u ^ 2) / (2 * t))
        = (2 / t) * ((u ^ 2 / (4 * t)) * Real.exp (-(u ^ 2 / (4 * t)))) *
            Real.exp (-(u ^ 2 / (4 * t))) := by
          rw [hexp_split]; field_simp [ne_of_gt ht]; ring
      _ ≤ (2 / t) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hme (by positivity)) hexp_le1
            (Real.exp_pos _).le (by positivity)
      _ = 2 / t := by ring
  have hterm2 : (1 / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t)) ≤ 1 / (2 * t) := by
    have hexp_le1 : Real.exp (-(u ^ 2) / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        rw [neg_div]
        have : 0 ≤ u ^ 2 / (2 * t) := div_nonneg (sq_nonneg u) (by linarith)
        linarith)
    calc (1 / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t))
        ≤ (1 / (2 * t)) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = 1 / (2 * t) := mul_one _
  have habs_mid : |u ^ 2 / (2 * t ^ 2) - 1 / (2 * t)| * Real.exp (-(u ^ 2) / (2 * t)) ≤
      5 / (2 * a) := by
    have htri : |u ^ 2 / (2 * t ^ 2) - 1 / (2 * t)| ≤
        u ^ 2 / (2 * t ^ 2) + 1 / (2 * t) := by
      have hsub := abs_sub (u ^ 2 / (2 * t ^ 2)) (1 / (2 * t))
      have h1 : 0 ≤ u ^ 2 / (2 * t ^ 2) := by positivity
      have h2 : 0 ≤ 1 / (2 * t) := by positivity
      rwa [abs_of_nonneg h1, abs_of_nonneg h2] at hsub
    have hsum : (u ^ 2 / (2 * t ^ 2) + 1 / (2 * t)) * Real.exp (-(u ^ 2) / (2 * t)) ≤
        5 / (2 * t) := by
      rw [add_mul]
      have h5 : (2 / t) + (1 / (2 * t)) = 5 / (2 * t) := by field_simp [ne_of_gt ht]; ring
      linarith [hterm1, hterm2, h5]
    have h5 : 5 / (2 * t) ≤ 5 / (2 * a) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le).trans (hsum.trans h5)
  unfold heatKernel1D
  rw [abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))]
  calc |u ^ 2 / (2 * t ^ 2) - 1 / (2 * t)| *
        ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2) / (2 * t)))
      = (|u ^ 2 / (2 * t ^ 2) - 1 / (2 * t)| * Real.exp (-(u ^ 2) / (2 * t))) *
          (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (5 / (2 * a)) * (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul habs_mid hpref (Real.rpow_pos_of_pos (by positivity) _).le (by positivity)

private lemma heatKernel1D_bound_const {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (u : ℝ) :
    heatKernel1D t u ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by
  unfold heatKernel1D
  have h1 : (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
  have h2 : Real.exp (-(u ^ 2) / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      rw [neg_div]
      have : 0 ≤ u ^ 2 / (2 * t) := div_nonneg (sq_nonneg u) (by linarith)
      linarith)
  calc (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2) / (2 * t))
      ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_pos_of_pos (by positivity) _).le
    _ = (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := mul_one _

private lemma integrable_heatKernel1D_deriv1_mul {t : ℝ} (ht : 0 < t) (x : ℝ) (p : Polynomial ℂ) :
    Integrable (fun y : ℝ =>
      (((-((x - y) / t) * heatKernel1D t (x - y)) : ℝ) : ℂ) * pgFun1 p y) volume := by
  have hbd : ∀ u : ℝ, |-(u / t) * heatKernel1D t u| ≤
      ((1 / t) + 2) * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
    intro u
    unfold heatKernel1D
    have hsq : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have hexp_le1 : Real.exp (-(u ^ 2) / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith [div_nonneg (sq_nonneg u) (by positivity :
        0 ≤ 2 * t)])
    have hme : (u ^ 2 / (2 * t)) * Real.exp (-(u ^ 2 / (2 * t))) ≤ 1 :=
      mul_exp_neg_le_one (u ^ 2 / (2 * t))
    have hterm : (|u| / t) * Real.exp (-(u ^ 2) / (2 * t)) ≤ (1 / t) + 2 := by
      have h1 : (|u| / t) * Real.exp (-(u ^ 2) / (2 * t)) ≤
          (1 / t + u ^ 2 / t) * Real.exp (-(u ^ 2) / (2 * t)) :=
        mul_le_mul_of_nonneg_right (by
          rw [show (1 / t + u ^ 2 / t : ℝ) = (1 + u ^ 2) / t by ring]
          exact div_le_div_of_nonneg_right hsq ht.le) (Real.exp_pos _).le
      have hrew : (u ^ 2 / t) * Real.exp (-(u ^ 2) / (2 * t)) =
          2 * ((u ^ 2 / (2 * t)) * Real.exp (-(u ^ 2 / (2 * t)))) := by
        rw [neg_div]; ring
      rw [add_mul, hrew] at h1
      have h1t : (1 / t) * Real.exp (-(u ^ 2) / (2 * t)) ≤ (1 / t) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      linarith
    rw [abs_mul, abs_neg, abs_div, abs_of_pos ht,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))]
    calc |u| / t * ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2) / (2 * t)))
        = (|u| / t * Real.exp (-(u ^ 2) / (2 * t))) * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (1 / t + 2) * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hterm (Real.rpow_pos_of_pos (by positivity) _).le
  refine ((integrable_pgFun1 p).norm.const_mul
    (((1 / t) + 2) * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)))).mono' ?_ ?_
  · have h1 : Continuous (fun y : ℝ => (((-((x - y) / t) * heatKernel1D t (x - y)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((by fun_prop : Continuous (fun y : ℝ => -((x - y) / t))).mul
        ((continuous_heatKernel1D t).comp (by fun_prop)))
    have h2 : Continuous (pgFun1 p) := by unfold pgFun1; fun_prop
    exact (h1.mul h2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbd (x - y)) (norm_nonneg _)

/-- 1D heat-kernel action on a univariate polynomial-Gaussian `p(s) e^{-s²/4}`. -/
def heat1DOp (t : ℝ) (p : Polynomial ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, ((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 p y

/-- 1D `L²` matrix element `⟪q, P_t p⟫`. -/
def heat1DInner (q p : Polynomial ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, (starRingEnd ℂ) (pgFun1 q x) * heat1DOp t p x

private lemma heat1DOp_ibp {t : ℝ} (ht : 0 < t) (p : Polynomial ℂ) (x : ℝ) :
    ∫ y : ℝ, ((((x - y) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * heatKernel1D t (x - y) : ℝ) : ℂ) *
        pgFun1 p y =
      (-(1 / 2 : ℂ)) * heat1DOp t (kin1 p) x := by
  let K : ℝ → ℂ := fun y => ((heatKernel1D t (x - y) : ℝ) : ℂ)
  let K1 : ℝ → ℂ := fun y => (((x - y) / t * heatKernel1D t (x - y) : ℝ) : ℂ)
  let K2 : ℝ → ℂ := fun y => ((((x - y) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x - y) : ℝ) : ℂ)
  have hK : ∀ y : ℝ, HasDerivAt K (K1 y) y := by
    intro y
    have hsub : HasDerivAt (fun r : ℝ => x - r) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    have h := (hasDerivAt_heatKernel1D_space ht (x - y)).comp y hsub
    have h' := h.ofReal_comp
    convert h' using 1
    simp only [K1]
    push_cast
    ring
  have hK1 : ∀ y : ℝ, HasDerivAt K1 (K2 y) y := by
    intro y
    have hsub : HasDerivAt (fun r : ℝ => x - r) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    have hneg : HasDerivAt (fun r : ℝ => -(-((x - r) / t) * heatKernel1D t (x - r)))
        (-(((x - y) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x - y) * (-1))) y :=
      ((hasDerivAt_heatKernel1D_space2 ht (x - y)).comp y hsub).neg
    have h' := hneg.ofReal_comp
    have hK1eq : (fun r : ℝ => ((-(-((x - r) / t) * heatKernel1D t (x - r)) : ℝ) : ℂ)) =
        K1 := by
      funext r; simp [K1]
    rw [hK1eq] at h'
    convert h' using 1
    simp only [K2]
    push_cast
    ring
  have hKbd : Integrable (fun y => K y * pgFun1 (coreD1 p) y) volume := by
    refine ((integrable_pgFun1 (coreD1 p)).norm.const_mul
      ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)))).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp (by fun_prop))).mul
        (by unfold pgFun1; fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
      exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y)) (norm_nonneg _)
  have hKbd2 : Integrable (fun y => K y * pgFun1 (coreD1 (coreD1 p)) y) volume := by
    refine ((integrable_pgFun1 (coreD1 (coreD1 p))).norm.const_mul
      ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)))).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp (by fun_prop))).mul
        (by unfold pgFun1; fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
      exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y)) (norm_nonneg _)
  have hK1_int : ∀ q : Polynomial ℂ, Integrable (fun y => K1 y * pgFun1 q y) volume := by
    intro q
    have h := (integrable_heatKernel1D_deriv1_mul ht x q).neg
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [K1, Pi.neg_apply, neg_mul]
    push_cast
    ring
  have hK2_int : Integrable (fun y => K2 y * pgFun1 p y) volume := by
    refine ((integrable_pgFun1 p).norm.const_mul
      (2 * ((5 / (2 * t)) * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ))))).mono' ?_ ?_
    · have hc : Continuous K2 :=
        Complex.continuous_ofReal.comp ((by fun_prop : Continuous (fun y : ℝ =>
          (x - y) ^ 2 / t ^ 2 - 1 / t)).mul ((continuous_heatKernel1D t).comp (by fun_prop)))
      exact (hc.mul (by unfold pgFun1; fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbd := abs_heatKernel1D_time_deriv_le ht le_rfl (x - y)
      have heq : ((x - y) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (x - y) =
          2 * (((x - y) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * heatKernel1D t (x - y)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by norm_num))
        (norm_nonneg _)
  have hibp1 : ∫ y : ℝ, K2 y * pgFun1 p y = -∫ y : ℝ, K1 y * pgFun1 (coreD1 p) y := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := pgFun1 p) (v := K1)
      (hasDerivAt_pgFun1 p) hK1
      (hK2_int.congr (Filter.Eventually.of_forall fun y => mul_comm _ _))
      (by simpa [Pi.mul_def, mul_comm] using hK1_int (coreD1 p))
      ((hK1_int p).congr (Filter.Eventually.of_forall fun y => mul_comm _ _))
    simpa [mul_comm] using h
  have hibp2 : ∫ y : ℝ, K1 y * pgFun1 (coreD1 p) y =
      -∫ y : ℝ, K y * pgFun1 (coreD1 (coreD1 p)) y := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := pgFun1 (coreD1 p)) (v := K)
      (hasDerivAt_pgFun1 (coreD1 p)) hK
      (by simpa [Pi.mul_def, mul_comm] using hK1_int (coreD1 p))
      (by simpa [Pi.mul_def, mul_comm] using hKbd2)
      (by simpa [Pi.mul_def, mul_comm] using hKbd)
    simpa [mul_comm] using h
  have hhalf : ∫ y : ℝ,
      ((((x - y) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * heatKernel1D t (x - y) : ℝ) : ℂ) *
        pgFun1 p y = (1 / 2 : ℂ) * ∫ y : ℝ, K2 y * pgFun1 p y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [K2]
    push_cast
    ring
  rw [hhalf, hibp1, hibp2, neg_neg]
  unfold heat1DOp kin1
  have hneg : ∀ y : ℝ, pgFun1 (-coreD1 (coreD1 p)) y = -pgFun1 (coreD1 (coreD1 p)) y := by
    intro y; unfold pgFun1; simp [Polynomial.eval_neg]
  simp only [hneg, mul_neg, integral_neg]
  ring

private lemma hasDerivAt_heat1DOp (p : Polynomial ℂ) (x : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => heat1DOp t p x) ((-(1 / 2 : ℂ)) * heat1DOp t₀ (kin1 p) x) t₀ := by
  let a : ℝ := t₀ / 2
  have ha : 0 < a := by positivity
  let s : Set ℝ := Set.Ioo a (2 * t₀)
  have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by dsimp [a]; linarith) (by linarith)
  let M : ℝ := (5 / (2 * a)) * (2 * Real.pi * a) ^ (-(1 / 2 : ℝ))
  let F : ℝ → ℝ → ℂ := fun t y => ((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 p y
  let F' : ℝ → ℝ → ℂ := fun t y =>
    ((((x - y) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 p y
  let bound : ℝ → ℝ := fun y => M * ‖pgFun1 p y‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t =>
      ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp (by fun_prop))).mul
        (by unfold pgFun1; fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    refine ((integrable_pgFun1 p).norm.const_mul
      ((2 * Real.pi * t₀) ^ (-(1 / 2 : ℝ)))).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t₀).comp (by fun_prop))).mul
        (by unfold pgFun1; fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht₀ _)]
      exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht₀ le_rfl (x - y)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    ((Complex.continuous_ofReal.comp ((by fun_prop : Continuous (fun y : ℝ =>
      (x - y) ^ 2 / (2 * t₀ ^ 2) - 1 / (2 * t₀))).mul
      ((continuous_heatKernel1D t₀).comp (by fun_prop)))).mul
      (by unfold pgFun1; fun_prop)).aestronglyMeasurable
  have h_bound : ∀ᵐ y : ℝ ∂volume, ∀ t ∈ s, ‖F' t y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y t ht => ?_
    dsimp only [F', bound, M]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_heatKernel1D_time_deriv_le ha ht.1.le (x - y))
      (norm_nonneg _)
  have h_int_bound : Integrable bound volume := (integrable_pgFun1 p).norm.const_mul M
  have h_diff : ∀ᵐ y : ℝ ∂volume, ∀ t ∈ s, HasDerivAt (fun r => F r y) (F' t y) t := by
    refine Filter.Eventually.of_forall fun y t ht => ?_
    have htpos : 0 < t := lt_trans ha ht.1
    have h1 := (hasDerivAt_heatKernel1D_time htpos (x - y)).ofReal_comp
    have h2 := h1.mul_const (pgFun1 p y)
    simpa [F, F'] using h2
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_int_bound h_diff).2
  rwa [heat1DOp_ibp ht₀ p x] at hres

lemma hasDerivAt_heat1DInner (q p : Polynomial ℂ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (heat1DInner q p) ((-(1 / 2 : ℂ)) * heat1DInner q (kin1 p) t₀) t₀ := by
  let a : ℝ := t₀ / 2
  have ha : 0 < a := by positivity
  let s : Set ℝ := Set.Ioo a (2 * t₀)
  have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by dsimp [a]; linarith) (by linarith)
  let M : ℝ := (2 * Real.pi * a) ^ (-(1 / 2 : ℝ))
  let F : ℝ → ℝ → ℂ := fun t x => (starRingEnd ℂ) (pgFun1 q x) * heat1DOp t p x
  let F' : ℝ → ℝ → ℂ := fun t x =>
    (starRingEnd ℂ) (pgFun1 q x) * ((-(1 / 2 : ℂ)) * heat1DOp t (kin1 p) x)
  have hnorm_heat : ∀ (r : Polynomial ℂ) {t : ℝ}, a ≤ t → ∀ x : ℝ,
      ‖heat1DOp t r x‖ ≤ M * ∫ y : ℝ, ‖pgFun1 r y‖ := by
    intro r t hat x
    have ht : 0 < t := lt_of_lt_of_le ha hat
    calc ‖∫ y : ℝ, ((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 r y‖
        ≤ ∫ y : ℝ, ‖((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 r y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, M * ‖pgFun1 r y‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_pgFun1 r).norm.const_mul M) (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
          exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ha hat (x - y))
            (norm_nonneg _)
      _ = M * ∫ y : ℝ, ‖pgFun1 r y‖ := integral_const_mul _ _
  let B : ℝ := (1 / 2 : ℝ) * (M * ∫ y : ℝ, ‖pgFun1 (kin1 p) y‖)
  let bound : ℝ → ℝ := fun x => B * ‖pgFun1 q x‖
  have hcont_heat : ∀ (r : Polynomial ℂ) {t : ℝ}, 0 < t → Continuous (heat1DOp t r) := by
    intro r t ht
    refine continuous_of_dominated (bound := fun y => (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      ‖pgFun1 r y‖) ?_ ?_ ((integrable_pgFun1 r).norm.const_mul _) ?_
    · intro x
      exact ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp (by fun_prop))).mul
        (by unfold pgFun1; fun_prop)).aestronglyMeasurable
    · intro x
      refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
      exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun y => ?_
      exact (Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp
        (by fun_prop))).mul continuous_const
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hs] with t ht
    exact ((Complex.continuous_conj.comp (by unfold pgFun1; fun_prop)).mul
      (hcont_heat p (lt_trans ha ht.1))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    refine ((integrable_pgFun1 q).norm.const_mul (M * ∫ y : ℝ, ‖pgFun1 p y‖)).mono' ?_ ?_
    · exact ((Complex.continuous_conj.comp (by unfold pgFun1; fun_prop)).mul
        (hcont_heat p ht₀)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [F]
      rw [norm_mul, RingHomIsometric.norm_map, mul_comm]
      exact mul_le_mul_of_nonneg_right (hnorm_heat p (by dsimp [a]; linarith) x) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    ((Complex.continuous_conj.comp (by unfold pgFun1; fun_prop)).mul
      (continuous_const.mul (hcont_heat (kin1 p) ht₀))).aestronglyMeasurable
  have h_bound : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, ‖F' t x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x t ht => ?_
    dsimp only [F', bound, B]
    rw [norm_mul, norm_mul, RingHomIsometric.norm_map]
    have hhalf : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hh := hnorm_heat (kin1 p) ht.1.le x
    nlinarith [norm_nonneg (pgFun1 q x)]
  have h_int_bound : Integrable bound volume := (integrable_pgFun1 q).norm.const_mul B
  have h_diff : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ s, HasDerivAt (fun r => F r x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t ht => ?_
    exact (hasDerivAt_heat1DOp p x (lt_trans ha ht.1)).const_mul ((starRingEnd ℂ) (pgFun1 q x))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_int_bound h_diff).2
  have heq : ∫ x : ℝ, F' t₀ x = (-(1 / 2 : ℂ)) * heat1DInner q (kin1 p) t₀ := by
    unfold heat1DInner
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F']
    ring
  rwa [heq] at hres

private lemma heat1DOp_eq_rescale (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heat1DOp t p x = ∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z) := by
  unfold heat1DOp
  have h1 : ∫ y : ℝ, ((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 p y =
      ∫ u : ℝ, ((heatKernel1D t u : ℝ) : ℂ) * pgFun1 p (x - u) := by
    simpa using integral_sub_left_eq_self
      (fun u : ℝ => ((heatKernel1D t u : ℝ) : ℂ) * pgFun1 p (x - u)) volume x
  rw [h1]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h2 := Measure.integral_comp_mul_left
    (fun u : ℝ => ((heatKernel1D t u : ℝ) : ℂ) * pgFun1 p (x - u)) (Real.sqrt t)
  simp only at h2
  have hker : ∀ z : ℝ, Real.sqrt t * heatKernel1D t (Real.sqrt t * z) = heatKernel1D 1 z := by
    intro z
    unfold heatKernel1D
    have hsq : (Real.sqrt t * z) ^ 2 / (2 * t) = z ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le]
      field_simp [ne_of_gt ht]
    have hpref : Real.sqrt t * (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi * 1) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_one, Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) ht.le,
        ← mul_assoc, mul_comm (Real.sqrt t) ((2 * Real.pi) ^ (-(1 / 2 : ℝ))), mul_assoc,
        Real.sqrt_eq_rpow, ← Real.rpow_add ht]
      norm_num
    rw [← mul_assoc, hpref, neg_div, neg_div, mul_one, hsq]
    congr 2
    ring
  have hmul : ∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z) =
      ((Real.sqrt t : ℝ) : ℂ) *
        ∫ z : ℝ, ((heatKernel1D t (Real.sqrt t * z) : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, hker z]
  rw [hmul, h2, abs_of_pos (inv_pos.mpr hs)]
  have hsm : ((Real.sqrt t : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) •
      ∫ u : ℝ, ((heatKernel1D t u : ℝ) : ℂ) * pgFun1 p (x - u)) =
      ∫ u : ℝ, ((heatKernel1D t u : ℝ) : ℂ) * pgFun1 p (x - u) := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hs),
      Complex.ofReal_one, one_mul]
  exact hsm.symm

lemma tendsto_heat1DInner_zero (q p : Polynomial ℂ) :
    Tendsto (heat1DInner q p) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (starRingEnd ℂ) (pgFun1 q x) * pgFun1 p x)) := by
  obtain ⟨Cp, Np, hCp, hp⟩ := norm_pgFun1_le_exp p
  have hK_int : Integrable (fun z : ℝ => (1 + |z|) ^ Np * heatKernel1D 1 z) volume := by
    have h := (integrable_pow_mul_exp (by norm_num : (0 : ℝ) < 1 / 2) Np).const_mul
      ((2 * Real.pi * 1) ^ (-(1 / 2 : ℝ)))
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    unfold heatKernel1D
    have heq : -(z ^ 2) / (2 * 1) = -(1 / 2 : ℝ) * z ^ 2 := by ring
    rw [heq]; ring
  have hpt_lim : ∀ x : ℝ,
      Tendsto (fun t : ℝ => heat1DOp t p x) (𝓝[>] 0) (𝓝 (pgFun1 p x)) := by
    intro x
    let bound : ℝ → ℝ := fun z =>
      Cp * (1 + |x|) ^ Np * ((1 + |z|) ^ Np * heatKernel1D 1 z)
    have hbound_int : Integrable bound volume := hK_int.const_mul _
    have hcongr : (fun t : ℝ => heat1DOp t p x) =ᶠ[𝓝[>] 0]
        fun t : ℝ => ∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact heat1DOp_eq_rescale p ht x
    refine Tendsto.congr' hcongr.symm ?_
    have hlim_eq : pgFun1 p x = ∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p x := by
      rw [integral_mul_const]
      have h1 : ∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) = 1 := by
        have hc := (Complex.ofRealCLM.integral_comp_comm (integrable_heatKernel1D one_pos)).symm
        change ∫ z : ℝ, Complex.ofRealCLM (heatKernel1D 1 z) = 1
        rw [← hc, integral_heatKernel1D one_pos]
        simp
      rw [h1, one_mul]
    rw [hlim_eq]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun t =>
        ((Complex.continuous_ofReal.comp (continuous_heatKernel1D 1)).mul
          ((by unfold pgFun1; fun_prop : Continuous (pgFun1 p)).comp
            (continuous_const.sub (continuous_const.mul
              continuous_id)))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos one_pos z)]
      have hst : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2.le
      have habs : 1 + |x - Real.sqrt t * z| ≤ (1 + |x|) * (1 + |z|) := by
        have htri : |x - Real.sqrt t * z| ≤ |x| + |z| := by
          calc |x - Real.sqrt t * z| ≤ |x| + |Real.sqrt t * z| := abs_sub _ _
            _ = |x| + Real.sqrt t * |z| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ |x| + 1 * |z| := by nlinarith [abs_nonneg z]
            _ = |x| + |z| := by ring
        nlinarith [abs_nonneg x, abs_nonneg z]
      have hexp : Real.exp (-((x - Real.sqrt t * z) ^ 2) / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          rw [neg_div]
          have : 0 ≤ (x - Real.sqrt t * z) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
          linarith)
      calc heatKernel1D 1 z * ‖pgFun1 p (x - Real.sqrt t * z)‖
          ≤ heatKernel1D 1 z * (Cp * (1 + |x - Real.sqrt t * z|) ^ Np *
              Real.exp (-((x - Real.sqrt t * z) ^ 2) / 4)) :=
            mul_le_mul_of_nonneg_left (hp _) (heatKernel1D_nonneg one_pos z)
        _ ≤ heatKernel1D 1 z * (Cp * ((1 + |x|) * (1 + |z|)) ^ Np * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (heatKernel1D_nonneg one_pos z)
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) habs Np) hCp) hexp (Real.exp_pos _).le (by positivity)
        _ = bound z := by dsimp [bound]; rw [mul_pow]; ring
    · refine Filter.Eventually.of_forall fun z => ?_
      have hcont : Continuous fun t : ℝ =>
          ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z) :=
        continuous_const.mul ((by unfold pgFun1; fun_prop : Continuous (pgFun1 p)).comp
          (continuous_const.sub (Real.continuous_sqrt.mul continuous_const)))
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  let outerBound : ℝ → ℝ := fun x =>
    Cp * (1 + |x|) ^ Np * (∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z) * ‖pgFun1 q x‖
  have houter_int : Integrable outerBound volume := by
    obtain ⟨Cq, Nq, _, hq⟩ := norm_pgFun1_le_exp q
    have hbd := (integrable_pow_mul_exp (by norm_num : (0 : ℝ) < 1 / 4) (Np + Nq)).const_mul
      (Cp * (∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z) * Cq)
    refine hbd.mono' (by dsimp [outerBound]; unfold pgFun1; fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    have hI : 0 ≤ ∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z :=
      integral_nonneg fun z => mul_nonneg (by positivity) (heatKernel1D_nonneg one_pos z)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [outerBound]; positivity)]
    have hqx := hq x
    rw [show -(x ^ 2) / 4 = -(1 / 4 : ℝ) * x ^ 2 by ring] at hqx
    calc outerBound x
        ≤ Cp * (1 + |x|) ^ Np * (∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z) *
            (Cq * (1 + |x|) ^ Nq * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hqx (by positivity)
      _ = Cp * (∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z) * Cq *
            ((1 + |x|) ^ (Np + Nq) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
          rw [pow_add]; ring
  refine tendsto_integral_filter_of_dominated_convergence outerBound ?_ ?_ houter_int ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hct : Continuous (heat1DOp t p) := by
      refine continuous_of_dominated
        (bound := fun y => (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ‖pgFun1 p y‖)
        (fun x => ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp
          (by fun_prop))).mul (by unfold pgFun1; fun_prop)).aestronglyMeasurable)
        (fun x => Filter.Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
          exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y))
            (norm_nonneg _))
        ((integrable_pgFun1 p).norm.const_mul _)
        (Filter.Eventually.of_forall fun y =>
          (Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp
            (by fun_prop))).mul continuous_const)
    exact ((Complex.continuous_conj.comp (by unfold pgFun1; fun_prop)).mul hct).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, RingHomIsometric.norm_map, heat1DOp_eq_rescale p ht.1 x]
    have hbound_x : ‖∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z)‖ ≤
        Cp * (1 + |x|) ^ Np * ∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z := by
      calc ‖∫ z : ℝ, ((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z)‖
          ≤ ∫ z : ℝ, ‖((heatKernel1D 1 z : ℝ) : ℂ) * pgFun1 p (x - Real.sqrt t * z)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℝ, (Cp * (1 + |x|) ^ Np) * ((1 + |z|) ^ Np * heatKernel1D 1 z) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hK_int.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (heatKernel1D_pos one_pos z)]
            have hst : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2.le
            have habs : 1 + |x - Real.sqrt t * z| ≤ (1 + |x|) * (1 + |z|) := by
              have htri : |x - Real.sqrt t * z| ≤ |x| + |z| := by
                calc |x - Real.sqrt t * z| ≤ |x| + |Real.sqrt t * z| := abs_sub _ _
                  _ = |x| + Real.sqrt t * |z| := by
                      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                  _ ≤ |x| + 1 * |z| := by nlinarith [abs_nonneg z]
                  _ = |x| + |z| := by ring
              nlinarith [abs_nonneg x, abs_nonneg z]
            have hexp : Real.exp (-((x - Real.sqrt t * z) ^ 2) / 4) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                rw [neg_div]
                have : 0 ≤ (x - Real.sqrt t * z) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
                linarith)
            calc heatKernel1D 1 z * ‖pgFun1 p (x - Real.sqrt t * z)‖
                ≤ heatKernel1D 1 z * (Cp * (1 + |x - Real.sqrt t * z|) ^ Np *
                    Real.exp (-((x - Real.sqrt t * z) ^ 2) / 4)) :=
                  mul_le_mul_of_nonneg_left (hp _) (heatKernel1D_nonneg one_pos z)
              _ ≤ heatKernel1D 1 z * (Cp * ((1 + |x|) * (1 + |z|)) ^ Np * 1) := by
                  refine mul_le_mul_of_nonneg_left ?_ (heatKernel1D_nonneg one_pos z)
                  refine mul_le_mul (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) habs Np) hCp) hexp (Real.exp_pos _).le
                    (by positivity)
              _ = Cp * (1 + |x|) ^ Np * ((1 + |z|) ^ Np * heatKernel1D 1 z) := by
                  rw [mul_pow]; ring
        _ = Cp * (1 + |x|) ^ Np * ∫ z : ℝ, (1 + |z|) ^ Np * heatKernel1D 1 z :=
            integral_const_mul _ _
    dsimp only [outerBound]
    rw [mul_comm (‖pgFun1 q x‖)]
    exact mul_le_mul_of_nonneg_right hbound_x (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (hpt_lim x).const_mul ((starRingEnd ℂ) (pgFun1 q x))

private lemma pgFun_monomial {d : ℕ} (α : Fin d →₀ ℕ) (x : Vd d) :
    pgFun (monomial α (1 : ℂ)) x = ∏ j : Fin d, pgFun1 (Polynomial.X ^ α j) (x j) := by
  unfold pgFun pgFun1
  have heval : MvPolynomial.eval (fun i => (x i : ℂ)) (monomial α (1 : ℂ)) =
      ∏ j : Fin d, (x j : ℂ) ^ α j := by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hexp : ((gaussD x : ℝ) : ℂ) = ∏ j : Fin d, ((Real.exp (-((x j) ^ 2) / 4) : ℝ) : ℂ) := by
    unfold gaussD
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum : -(∑ j : Fin d, ‖x j‖ ^ 2) / 4 = ∑ j : Fin d, -((x j) ^ 2) / 4 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.exp_sum, Complex.ofReal_prod]
  rw [heval, hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Polynomial.eval_pow, Polynomial.eval_X]

private lemma inner_freeHeatOp_monomial {d : ℕ} {t : ℝ} (ht : 0 < t) (β α : Fin d →₀ ℕ) :
    inner ℂ (pgLp (monomial β (1 : ℂ)))
        (freeHeatOp d t ht (pgLp (monomial α (1 : ℂ)))) =
      ∏ j : Fin d, heat1DInner (Polynomial.X ^ β j) (Polynomial.X ^ α j) t := by
  rw [L2.inner_def]
  have h1 : (fun x : Vd d => inner ℂ (pgLp (monomial β (1 : ℂ)) x)
        (freeHeatOp d t ht (pgLp (monomial α (1 : ℂ))) x)) =ᵐ[volume]
      fun x : Vd d => (starRingEnd ℂ) (pgFun (monomial β (1 : ℂ)) x) *
        ∫ y : Vd d, ((heatKernelD d t (x - y) : ℝ) : ℂ) * pgFun (monomial α (1 : ℂ)) y := by
    filter_upwards [pgLp_coeFn (monomial β (1 : ℂ)),
      convOp_coeFn (heatKernelD d t) (integrable_heatKernelD d ht) (pgLp (monomial α (1 : ℂ)))]
      with x hβ hconv
    rw [hβ, show (freeHeatOp d t ht (pgLp (monomial α (1 : ℂ))) : Vd d → ℂ) x =
        convFun (heatKernelD d t) (pgLp (monomial α (1 : ℂ)) : Vd d → ℂ) x from hconv]
    simp only [RCLike.inner_apply, mul_comm ((starRingEnd ℂ) _)]
    congr 1
    unfold convFun
    have h2 : ∫ y : Vd d, ((heatKernelD d t y : ℝ) : ℂ) *
          (pgLp (monomial α (1 : ℂ)) : Vd d → ℂ) (x - y) =
        ∫ y : Vd d, ((heatKernelD d t (x - y) : ℝ) : ℂ) *
          (pgLp (monomial α (1 : ℂ)) : Vd d → ℂ) y := by
      simpa [sub_sub_cancel] using integral_sub_left_eq_self
        (fun y : Vd d => ((heatKernelD d t (x - y) : ℝ) : ℂ) *
          (pgLp (monomial α (1 : ℂ)) : Vd d → ℂ) y) volume x
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [pgLp_coeFn (monomial α (1 : ℂ))] with y hy
    rw [hy]
  rw [integral_congr_ae h1]
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hme := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hme]
  have hinner_eq : ∀ x : Fin d → ℝ,
      (starRingEnd ℂ) (pgFun (monomial β (1 : ℂ)) (WithLp.toLp 2 x)) *
        (∫ y : Vd d, ((heatKernelD d t (WithLp.toLp 2 x - y) : ℝ) : ℂ) *
          pgFun (monomial α (1 : ℂ)) y) =
      ∏ j : Fin d, (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) (x j)) *
        heat1DOp t (Polynomial.X ^ α j) (x j) := by
    intro x
    rw [← hmp.integral_comp hme (fun y : Vd d =>
      ((heatKernelD d t (WithLp.toLp 2 x - y) : ℝ) : ℂ) * pgFun (monomial α (1 : ℂ)) y)]
    have hprod_y : ∀ y : Fin d → ℝ,
        ((heatKernelD d t (WithLp.toLp 2 x - WithLp.toLp 2 y) : ℝ) : ℂ) *
          pgFun (monomial α (1 : ℂ)) (WithLp.toLp 2 y) =
        ∏ j : Fin d, ((heatKernel1D t (x j - y j) : ℝ) : ℂ) *
          pgFun1 (Polynomial.X ^ α j) (y j) := by
      intro y
      rw [pgFun_monomial]
      unfold heatKernelD
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      rfl
    have hy_int := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun j (s : ℝ) => ((heatKernel1D t (x j - s) : ℝ) : ℂ) *
        pgFun1 (Polynomial.X ^ α j) s)
    simp_rw [hprod_y]
    rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
      from rfl, hy_int, pgFun_monomial, map_prod, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hinner_eq]
  rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    from rfl]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := fun j (s : ℝ) => (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) s) *
      heat1DOp t (Polynomial.X ^ α j) s)

private lemma poly_sum_monomial {d : ℕ} (α : Fin d →₀ ℕ) (j : Fin d) (n : ℕ) (c : ℂ) :
    ((Polynomial.monomial n c).sum fun k a => monomial (Finsupp.update α j k) a) =
      monomial (Finsupp.update α j n) c := by
  rw [Polynomial.sum_def]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.support_monomial n hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]

private lemma coreD_monomial_eq {d : ℕ} (j : Fin d) (α : Fin d →₀ ℕ) :
    coreD j (coreD j (monomial α (1 : ℂ))) =
      -((kin1 (Polynomial.X ^ α j)).sum fun k c =>
        monomial (Finsupp.update α j k) c) := by
  have h1 : ∀ (q : Polynomial ℂ),
      coreD j (q.sum fun k c => monomial (Finsupp.update α j k) c) =
      (coreD1 q).sum fun k c => monomial (Finsupp.update α j k) c := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g ihf ihg =>
      have hsum : ∀ p r : Polynomial ℂ,
          ((p + r).sum fun k c => monomial (Finsupp.update α j k) c) =
          (p.sum fun k c => monomial (Finsupp.update α j k) c) +
            (r.sum fun k c => monomial (Finsupp.update α j k) c) := fun p r =>
        Polynomial.sum_add_index p r _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])
      rw [hsum, coreD_add, ihf, ihg, show coreD1 (f + g) = coreD1 f + coreD1 g by
        unfold coreD1; simp [mul_add]; ring, hsum]
    | monomial n c =>
      rw [poly_sum_monomial]
      have hlin : coreD1 (Polynomial.monomial n c) =
          Polynomial.monomial (n - 1) ((n : ℂ) * c) -
            Polynomial.monomial (n + 1) ((1 / 2 : ℂ) * c) := by
        unfold coreD1
        rw [Polynomial.derivative_monomial]
        congr 1
        · rw [mul_comm]
        · rw [Polynomial.X_mul_monomial, Polynomial.C_mul_monomial]
      rw [hlin]
      have hsub : ∀ p r : Polynomial ℂ,
          ((p - r).sum fun k c => monomial (Finsupp.update α j k) c) =
          (p.sum fun k c => monomial (Finsupp.update α j k) c) -
            (r.sum fun k c => monomial (Finsupp.update α j k) c) := by
        intro p r
        rw [sub_eq_add_neg, Polynomial.sum_add_index p (-r) _ (fun _ => by simp)
          (fun _ _ _ => by simp [map_add])]
        have hneg : ((-r).sum fun k c => monomial (Finsupp.update α j k) c) =
            -(r.sum fun k c => monomial (Finsupp.update α j k) c) := by
          rw [Polynomial.sum_def, Polynomial.sum_def]
          simp [Polynomial.support_neg, ← Finset.sum_neg_distrib]
        rw [hneg, ← sub_eq_add_neg]
      rw [hsub, poly_sum_monomial, poly_sum_monomial]
      unfold coreD
      congr 1
      · rw [MvPolynomial.pderiv_monomial]
        simp only [Finsupp.coe_update, Function.update_self]
        by_cases hn : n = 0
        · subst hn; simp
        · rw [show Finsupp.update α j n - Finsupp.single j 1 = Finsupp.update α j (n - 1) by
            ext i; by_cases hi : i = j <;> simp [hi]]
          rw [mul_comm]
      · rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, one_mul,
          show Finsupp.single j 1 + Finsupp.update α j n = Finsupp.update α j (n + 1) by
            ext i; by_cases hi : i = j <;> simp [hi, add_comm]]
  have hbase : monomial α (1 : ℂ) =
      (Polynomial.X ^ α j).sum fun k c => monomial (Finsupp.update α j k) c := by
    rw [Polynomial.X_pow_eq_monomial, poly_sum_monomial]
    have hupd : Finsupp.update α j (α j) = α := by
      ext i; by_cases hi : i = j <;> simp [hi]
    rw [hupd]
  rw [hbase, h1, h1, show coreD1 (coreD1 (Polynomial.X ^ α j)) = -kin1 (Polynomial.X ^ α j) by
    unfold kin1; ring]
  rw [Polynomial.sum_def, Polynomial.sum_def]
  simp only [Polynomial.support_neg, Polynomial.coeff_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_neg]

private lemma inner_freeHeatOp_kinPoly_monomial {d : ℕ} {t : ℝ} (ht : 0 < t)
    (β α : Fin d →₀ ℕ) :
    inner ℂ (pgLp (monomial β (1 : ℂ)))
        (freeHeatOp d t ht (pgLp (kinPoly (monomial α (1 : ℂ))))) =
      ∑ j : Fin d,
        heat1DInner (Polynomial.X ^ β j) (kin1 (Polynomial.X ^ α j)) t *
          ∏ i ∈ Finset.univ.erase j, heat1DInner (Polynomial.X ^ β i) (Polynomial.X ^ α i) t := by
  have hkin : kinPoly (monomial α (1 : ℂ)) =
      ∑ j : Fin d, (kin1 (Polynomial.X ^ α j)).sum fun k c =>
        monomial (Finsupp.update α j k) c := by
    unfold kinPoly
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coreD_monomial_eq j α, neg_neg]
  rw [hkin, show ∀ (f : Fin d → MvPolynomial (Fin d) ℂ),
        pgLp (∑ j : Fin d, f j) = ∑ j : Fin d, pgLp (f j) from fun f =>
          map_sum (pgMap (d := d)) f Finset.univ,
    map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.sum_def,
    show pgLp (∑ k ∈ (kin1 (Polynomial.X ^ α j)).support,
          monomial (Finsupp.update α j k) ((kin1 (Polynomial.X ^ α j)).coeff k)) =
      ∑ k ∈ (kin1 (Polynomial.X ^ α j)).support,
          pgLp (monomial (Finsupp.update α j k) ((kin1 (Polynomial.X ^ α j)).coeff k)) from
      map_sum (pgMap (d := d)) _ _,
    map_sum, inner_sum]
  have hterm : ∀ k ∈ (kin1 (Polynomial.X ^ α j)).support,
      inner ℂ (pgLp (monomial β (1 : ℂ)))
        (freeHeatOp d t ht (pgLp (monomial (Finsupp.update α j k)
          ((kin1 (Polynomial.X ^ α j)).coeff k)))) =
      (kin1 (Polynomial.X ^ α j)).coeff k *
        (heat1DInner (Polynomial.X ^ β j) (Polynomial.X ^ k) t *
          ∏ i ∈ Finset.univ.erase j, heat1DInner (Polynomial.X ^ β i) (Polynomial.X ^ α i) t) := by
    intro k _
    have hsm : monomial (Finsupp.update α j k) ((kin1 (Polynomial.X ^ α j)).coeff k) =
        ((kin1 (Polynomial.X ^ α j)).coeff k) • monomial (Finsupp.update α j k) (1 : ℂ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm, show pgLp (((kin1 (Polynomial.X ^ α j)).coeff k) •
          monomial (Finsupp.update α j k) (1 : ℂ)) =
        ((kin1 (Polynomial.X ^ α j)).coeff k) •
          pgLp (monomial (Finsupp.update α j k) (1 : ℂ)) from
      map_smul (pgMap (d := d)) _ _,
      map_smul, inner_smul_right, inner_freeHeatOp_monomial ht β]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Finsupp.coe_update,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hij]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  unfold heat1DInner heat1DOp
  have heval : ∀ s : ℝ, pgFun1 (kin1 (Polynomial.X ^ α j)) s =
      ∑ k ∈ (kin1 (Polynomial.X ^ α j)).support,
        (kin1 (Polynomial.X ^ α j)).coeff k * pgFun1 (Polynomial.X ^ k) s := by
    intro s
    unfold pgFun1
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
  have h1 : ∀ x : ℝ, (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) x) *
      (∫ y : ℝ, ((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 (kin1 (Polynomial.X ^ α j)) y) =
      ∑ k ∈ (kin1 (Polynomial.X ^ α j)).support,
        (kin1 (Polynomial.X ^ α j)).coeff k *
          ((starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) x) *
            ∫ y : ℝ, ((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 (Polynomial.X ^ k) y) := by
    intro x
    simp_rw [heval, Finset.mul_sum]
    have hki : ∀ k ∈ (kin1 (Polynomial.X ^ α j)).support,
        Integrable (fun y : ℝ => ((heatKernel1D t (x - y) : ℝ) : ℂ) *
          ((kin1 (Polynomial.X ^ α j)).coeff k * pgFun1 (Polynomial.X ^ k) y)) volume := by
      intro k _
      refine (((integrable_pgFun1 (Polynomial.X ^ k)).norm.const_mul
        ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ‖(kin1 (Polynomial.X ^ α j)).coeff k‖))).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp (by fun_prop))).mul
          (continuous_const.mul (by unfold pgFun1; fun_prop))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun y => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (heatKernel1D_pos ht _)]
        calc heatKernel1D t (x - y) * (‖(kin1 (Polynomial.X ^ α j)).coeff k‖ *
              ‖pgFun1 (Polynomial.X ^ k) y‖)
            ≤ (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * (‖(kin1 (Polynomial.X ^ α j)).coeff k‖ *
              ‖pgFun1 (Polynomial.X ^ k) y‖) :=
              mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y))
                (by positivity)
          _ = (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ‖(kin1 (Polynomial.X ^ α j)).coeff k‖ *
                ‖pgFun1 (Polynomial.X ^ k) y‖ := by ring
    rw [integral_finset_sum _ hki, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrew : (fun y : ℝ => ((heatKernel1D t (x - y) : ℝ) : ℂ) *
        ((kin1 (Polynomial.X ^ α j)).coeff k * pgFun1 (Polynomial.X ^ k) y)) =
        fun y => (kin1 (Polynomial.X ^ α j)).coeff k *
          (((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 (Polynomial.X ^ k) y) := by
      funext y; ring
    rw [hrew, integral_const_mul]
    ring
  simp_rw [h1]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  · intro k _
    have hct : Continuous (heat1DOp t (Polynomial.X ^ k)) := by
      refine continuous_of_dominated
        (bound := fun y => (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ‖pgFun1 (Polynomial.X ^ k) y‖)
        (fun x => ((Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp
          (by fun_prop))).mul (by unfold pgFun1; fun_prop)).aestronglyMeasurable)
        (fun x => Filter.Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
          exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y))
            (norm_nonneg _))
        ((integrable_pgFun1 (Polynomial.X ^ k)).norm.const_mul _)
        (Filter.Eventually.of_forall fun y =>
          (Complex.continuous_ofReal.comp ((continuous_heatKernel1D t).comp
            (by fun_prop))).mul continuous_const)
    have hbd : Integrable (fun x : ℝ =>
        (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) x) * heat1DOp t (Polynomial.X ^ k) x)
        volume := by
      refine ((integrable_pgFun1 (Polynomial.X ^ β j)).norm.const_mul
        ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ∫ y : ℝ, ‖pgFun1 (Polynomial.X ^ k) y‖)).mono'
        (((Complex.continuous_conj.comp (by unfold pgFun1; fun_prop)).mul hct).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, RingHomIsometric.norm_map, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖heat1DOp t (Polynomial.X ^ k) x‖
          ≤ ∫ y : ℝ, ‖((heatKernel1D t (x - y) : ℝ) : ℂ) * pgFun1 (Polynomial.X ^ k) y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ‖pgFun1 (Polynomial.X ^ k) y‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_pgFun1 (Polynomial.X ^ k)).norm.const_mul _)
              (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heatKernel1D_pos ht _)]
            exact mul_le_mul_of_nonneg_right (heatKernel1D_bound_const ht le_rfl (x - y))
              (norm_nonneg _)
        _ = (2 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ∫ y : ℝ, ‖pgFun1 (Polynomial.X ^ k) y‖ :=
            integral_const_mul _ _
    exact hbd.const_mul _

private lemma freeResolvent_freeKinetic_add_inner_monomial {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (β α : Fin d →₀ ℕ) :
    inner ℂ (pgLp (monomial β (1 : ℂ)))
        (freeResolvent d lam hlam
          (((1 / 2 : ℂ) • pgLp (kinPoly (monomial α (1 : ℂ)))) +
            (lam : ℂ) • pgLp (monomial α (1 : ℂ)))) =
      inner ℂ (pgLp (monomial β (1 : ℂ))) (pgLp (monomial α (1 : ℂ))) := by
  let q := pgLp (monomial β (1 : ℂ))
  let p := pgLp (monomial α (1 : ℂ))
  let kp := pgLp (kinPoly (monomial α (1 : ℂ)))
  let v := (1 / 2 : ℂ) • kp + (lam : ℂ) • p
  let F : ℝ → ℂ := fun t =>
    ((Real.exp (-lam * t) : ℝ) : ℂ) * inner ℂ q (freeHeatOpTotal d t p)
  let G : ℝ → ℂ := fun t =>
    ((Real.exp (-lam * t) : ℝ) : ℂ) * inner ℂ q (freeHeatOpTotal d t v)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt F (-G t) t := by
    intro t ht
    have hprod_eq : (fun r : ℝ => inner ℂ q (freeHeatOpTotal d r p)) =ᶠ[𝓝 t]
        fun r : ℝ => ∏ j : Fin d, heat1DInner (Polynomial.X ^ β j) (Polynomial.X ^ α j) r := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      rw [show freeHeatOpTotal d r = freeHeatOp d r hr from dif_pos hr]
      exact inner_freeHeatOp_monomial hr β α
    have hPderiv : HasDerivAt (fun r : ℝ => inner ℂ q (freeHeatOpTotal d r p))
        ((-(1 / 2 : ℂ)) * inner ℂ q (freeHeatOpTotal d t kp)) t := by
      have hp := HasDerivAt.finset_prod (u := Finset.univ)
        (fun j _ => hasDerivAt_heat1DInner (Polynomial.X ^ β j) (Polynomial.X ^ α j) ht)
      have hp' := hp.congr_of_eventuallyEq (by
        filter_upwards [hprod_eq] with r hr
        simpa [Finset.prod_apply] using hr)
      convert hp' using 1
      rw [show freeHeatOpTotal d t = freeHeatOp d t ht from dif_pos ht,
        inner_freeHeatOp_kinPoly_monomial ht β α, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_eq_mul]
      ring
    have hexp : HasDerivAt (fun r : ℝ => ((Real.exp (-lam * r) : ℝ) : ℂ))
        ((-(lam : ℂ)) * ((Real.exp (-lam * t) : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun r : ℝ => -lam * r) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      have h2 := ((Real.hasDerivAt_exp _).comp t h1).ofReal_comp
      convert h2 using 1
      push_cast
      ring
    have hmul := hexp.mul hPderiv
    convert hmul using 1
    dsimp only [G, v]
    rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hG_int : IntegrableOn G (Set.Ioi 0) volume := by
    have h := (innerSL ℂ q).integrable_comp (integrableOn_exp_freeHeatOpTotal d hlam v)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G]
    simp only [innerSL_apply_apply, inner_smul_right]
  have hG_eq : inner ℂ q (freeResolvent d lam hlam v) = ∫ t in Set.Ioi (0 : ℝ), G t := by
    rw [freeResolvent_apply]
    change innerSL ℂ q (∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-lam * t) : ℝ) : ℂ) • freeHeatOpTotal d t v) = _
    rw [← (innerSL ℂ q).integral_comp_comm (integrableOn_exp_freeHeatOpTotal d hlam v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G]
    simp only [innerSL_apply_apply, inner_smul_right]
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 (inner ℂ q p)) := by
    have h1 : Tendsto (fun t : ℝ => ((Real.exp (-lam * t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ => ((Real.exp (-lam * t) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => inner ℂ q (freeHeatOpTotal d t p)) (𝓝[>] 0)
        (𝓝 (inner ℂ q p)) := by
      have hcongr : (fun t : ℝ => inner ℂ q (freeHeatOpTotal d t p)) =ᶠ[𝓝[>] 0]
          fun t : ℝ => ∏ j : Fin d, heat1DInner (Polynomial.X ^ β j) (Polynomial.X ^ α j) t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [show freeHeatOpTotal d t = freeHeatOp d t ht from dif_pos ht]
        exact inner_freeHeatOp_monomial ht β α
      refine Tendsto.congr' hcongr.symm ?_
      have ht_prod : Tendsto
          (fun t : ℝ => ∏ j : Fin d, heat1DInner (Polynomial.X ^ β j) (Polynomial.X ^ α j) t)
          (𝓝[>] 0)
          (𝓝 (∏ j : Fin d, ∫ x : ℝ, (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) x) *
            pgFun1 (Polynomial.X ^ α j) x)) :=
        tendsto_finset_prod Finset.univ fun j _ => tendsto_heat1DInner_zero _ _
      have heq : inner ℂ q p =
          ∏ j : Fin d, ∫ x : ℝ, (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) x) *
            pgFun1 (Polynomial.X ^ α j) x := by
        rw [L2.inner_def]
        have hcoe : (fun x : Vd d => inner ℂ (q x) (p x)) =ᵐ[volume]
            fun x : Vd d => (starRingEnd ℂ) (pgFun (monomial β (1 : ℂ)) x) *
              pgFun (monomial α (1 : ℂ)) x := by
          filter_upwards [pgLp_coeFn (monomial β (1 : ℂ)), pgLp_coeFn (monomial α (1 : ℂ))]
            with x hβ hα
          rw [hβ, hα]
          simp [RCLike.inner_apply, mul_comm]
        rw [integral_congr_ae hcoe]
        have hmp := PiLp.volume_preserving_toLp (Fin d)
        rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
        have hpeq : ∀ x : Fin d → ℝ,
            (starRingEnd ℂ) (pgFun (monomial β (1 : ℂ)) (WithLp.toLp 2 x)) *
              pgFun (monomial α (1 : ℂ)) (WithLp.toLp 2 x) =
            ∏ j : Fin d, (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) (x j)) *
              pgFun1 (Polynomial.X ^ α j) (x j) := by
          intro x
          rw [pgFun_monomial, pgFun_monomial, map_prod, ← Finset.prod_mul_distrib]
        simp_rw [hpeq]
        refine MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun j (s : ℝ) => (starRingEnd ℂ) (pgFun1 (Polynomial.X ^ β j) s) *
            pgFun1 (Polynomial.X ^ α j) s)
      rwa [heq]
    simpa [F] using h1.mul h2
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (by
        simpa [neg_mul] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by linarith : -lam < 0))).mul_const (‖q‖ * ‖p‖))
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hneg_eq : Real.exp (-(lam * t)) = Real.exp (-lam * t) := by congr 1; ring
    rw [show Real.exp (-(lam * t)) = Real.exp (-lam * t) from hneg_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ‖inner ℂ q (freeHeatOpTotal d t p)‖
        ≤ ‖q‖ * ‖freeHeatOpTotal d t p‖ := norm_inner_le_norm _ _
      _ ≤ ‖q‖ * (‖freeHeatOpTotal d t‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_left ((freeHeatOpTotal d t).le_opNorm p) (norm_nonneg _)
      _ ≤ ‖q‖ * (1 * ‖p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_freeHeatOpTotal_le d t)
            (norm_nonneg _)) (norm_nonneg _)
      _ = ‖q‖ * ‖p‖ := by ring
  let Fext : ℝ → ℂ := Function.update (fun t => -F t) 0 (-(inner ℂ q p))
  have hcont_zero : ContinuousWithinAt Fext (Set.Ici 0) 0 := by
    rw [show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) from by
      ext x; simp [le_iff_eq_or_lt, eq_comm]]
    have h1 : Tendsto (fun t => -F t) (𝓝[>] 0) (𝓝 (-(inner ℂ q p))) := hF_zero.neg
    have h2 : Tendsto Fext (𝓝[>] 0) (𝓝 (Fext 0)) := by
      refine (by simpa [Fext] using h1 : Tendsto (fun t => -F t) (𝓝[>] 0) (𝓝 (Fext 0))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp only [Fext]
      rw [Function.update_of_ne (ne_of_gt ht)]
    exact continuousWithinAt_insert_self.mpr h2
  have hderiv_ext : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt Fext (G t) t := by
    intro t ht
    refine (by simpa using (hderiv t ht).neg : HasDerivAt (fun r => -F r) (G t) t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (ne_of_gt ht)] with r hr
    exact Function.update_of_ne hr _ _
  have htop_ext : Tendsto Fext atTop (𝓝 0) := by
    refine (by simpa using hF_top.neg : Tendsto (fun t => -F t) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Fext]
    rw [Function.update_of_ne (ne_of_gt ht)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_zero hderiv_ext hG_int htop_ext
  rw [hG_eq]
  simpa [Fext] using hftc

/-- **The free resolvent inverts `-½Δ + λ` on the Gauss–polynomial core.** -/
theorem freeResolvent_freeKinetic_add (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (p : MvPolynomial (Fin d) ℂ) :
    freeResolvent d lam hlam (((1 / 2 : ℂ) • pgLp (kinPoly p)) + (lam : ℂ) • pgLp p) =
      pgLp p := by
  have hpair : ∀ (q : MvPolynomial (Fin d) ℂ),
      inner ℂ (pgLp q)
        (freeResolvent d lam hlam (((1 / 2 : ℂ) • pgLp (kinPoly p)) + (lam : ℂ) • pgLp p)) =
      inner ℂ (pgLp q) (pgLp p) := by
    intro q
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [show pgLp (q₁ + q₂) = pgLp q₁ + pgLp q₂ from map_add (pgMap (d := d)) q₁ q₂,
        inner_add_left, inner_add_left, ih₁, ih₂]
    | monomial β c =>
      have hqsm : monomial β c = c • monomial β (1 : ℂ) := by
        simp [MvPolynomial.smul_monomial]
      have h1 : ∀ (c : ℂ) (p : MvPolynomial (Fin d) ℂ), pgLp (c • p) = c • pgLp p :=
        fun c p => map_smul (pgMap (d := d)) c p
      have h2 : ∀ (p₁ p₂ : MvPolynomial (Fin d) ℂ), pgLp (p₁ + p₂) = pgLp p₁ + pgLp p₂ :=
        fun p₁ p₂ => map_add (pgMap (d := d)) p₁ p₂
      rw [hqsm, h1, inner_smul_left, inner_smul_left]
      congr 1
      induction p using MvPolynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [kinPoly_add, h2, h2,
          smul_add, smul_add,
          show ((1 / 2 : ℂ) • pgLp (kinPoly p₁) + (1 / 2 : ℂ) • pgLp (kinPoly p₂)) +
              ((lam : ℂ) • pgLp p₁ + (lam : ℂ) • pgLp p₂) =
            ((1 / 2 : ℂ) • pgLp (kinPoly p₁) + (lam : ℂ) • pgLp p₁) +
              ((1 / 2 : ℂ) • pgLp (kinPoly p₂) + (lam : ℂ) • pgLp p₂) by abel,
          map_add, inner_add_right, inner_add_right, ih₁, ih₂]
      | monomial α a =>
        have hpsm : monomial α a = a • monomial α (1 : ℂ) := by
          simp [MvPolynomial.smul_monomial]
        rw [hpsm, kinPoly_smul, h1, h1, smul_comm (1 / 2 : ℂ) a,
          smul_comm (lam : ℂ) a, ← smul_add, map_smul, inner_smul_right, inner_smul_right,
          freeResolvent_freeKinetic_add_inner_monomial hlam β α]
  have heq : ∀ w : L2d d,
      inner ℂ w (freeResolvent d lam hlam
          (((1 / 2 : ℂ) • pgLp (kinPoly p)) + (lam : ℂ) • pgLp p) - pgLp p) = 0 := by
    intro w
    have hcont : Continuous fun z : L2d d =>
        inner ℂ z (freeResolvent d lam hlam
          (((1 / 2 : ℂ) • pgLp (kinPoly p)) + (lam : ℂ) • pgLp p) - pgLp p) :=
      continuous_id.inner continuous_const
    refine congrFun (Continuous.ext_on polyGaussCore_dense hcont continuous_const ?_) w
    rintro _ ⟨q, rfl⟩
    change inner ℂ (pgLp q) _ = 0
    rw [inner_sub_right, hpair q, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq _))

end BookProof.YangMillsK0FreeResolvent
