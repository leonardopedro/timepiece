import Mathlib
import BookProof.Qym.ChapterYangMillsMomCont
import BookProof.Qym.ChapterYangMillsFockGapChain
import BookProof.Qym.ChapterYangMillsSpectralPvm
import BookProof.Phi4.ChapterScalarMomentumGap

/-!
# Unconditional bilinear-slice mass gap of nested-Fock Yang–Mills (`ymMomContModel` and `ymHamiltonian`)

This chapter closes the one-particle form-gap inequality `⟪x, H₁ x⟫ ≥ μ‖x‖²` unconditionally
for **both** continuous nested-Fock Yang–Mills realizations inside `book.tex`'s formalism:

1. Direct-Fourier continuous-momentum Yang–Mills `ymMomContModel` on `L²(ℝ³_k × ℝ^{3 Nc}_A)`
   (`ymMomCont_inner_gap`, `ymMomCont_closure_floor`, `ymMomCont_outer_gap`,
   `su2MomCont_inner_gap`, `su2MomCont_outer_gap`, `su3MomCont_inner_gap`, `su3MomCont_outer_gap`).
2. The `99`-coordinate first-order jet realization `ymHamiltonian` on `L²(ℝ⁹⁹)`
   (`ymHamiltonian_inner_gap`, `ym_ritzInf_pos`, `ym_ritzInf_pos_iff_not_symm`,
   `ym_fock_mass_gap_unconditional`), closing target `Y2` of `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`
   for every gauge group whose structure constants are not symmetric (`∃ a b c, f a b c ≠ f a c b`).

## Method

Hold all coordinates frozen except two distinct gauge-field coordinates `(s, t) = (A_{0,b}, A_{1,c})`.
In a single magnetic component `B_{2,a}`, Levi-Civita antisymmetry excludes `s²` and `t²`, so
`B_{2,a}(s, t) = α (s - s₀)(t - t₀) + C₀` is strictly bilinear in `(s, t)` with `α = g(f_{abc}-f_{acb})`
(or `f_{abc}-f_{acb}` in `magPoly`). On each 1D `t`-slice, the shifted oscillator inequality gives
`(|α|/2) ∫ |s - s₀| ‖ψ‖² ≤ ½‖π_t ψ‖² + ½‖B_{2,a} ψ‖²`; on each 1D `s`-slice (`s₀` independent
of `s`), the 1D linear-well inequality eliminates `s₀` and gives `(α²/32)^{1/3} ‖ψ‖²`.

## Honest boundary

This proves the one-particle form gap and nested-Fock gap above the empty outer vacuum `Ω_out`
for `ymMomContModel` and `ymHamiltonian` inside `book.tex`'s formalism. It makes **no** claim
about the Clay Millennium / Osterwalder–Schrader 4D continuum Yang–Mills mass gap, nor about
`Y4` (`HamControlsChargeOnCore`).
-/

namespace BookProof.YangMillsMomContGap

open MeasureTheory Complex MvPolynomial Filter
open scoped InnerProductSpace
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite BookProof.YangMillsMomCont
open BookProof.YangMillsFriedrichs BookProof.FarisLavine BookProof.EsaClosure
open BookProof.YangMillsFockGapChain BookProof.YangMillsSpectralPvm
open BookProof.YangMillsFieldStrengthSplit BookProof.YangMillsMehlerBridge
open BookProof.YangMillsNonAbelianEsa BookProof.HermiteGalerkin
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap BookProof.Phi4

noncomputable section

/-! ## 1. 1D Gaussian-integrable slice inequalities -/

/-- The 1D shifted-oscillator uncertainty inequality for `L²`-integrable `C¹` functions on `ℝ`
(replacing `HasCompactSupport` in `flat_shifted_oscillator` by direct Gaussian integrability). -/
theorem oneD_shifted_osc_of_integrable (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (c a b : ℝ)
    (hU : Integrable fun t => u t ^ 2)
    (hD : Integrable fun t => deriv u t ^ 2)
    (hY : Integrable fun t => ((t - c) * u t) ^ 2)
    (hJ : Integrable fun t => (t - c) * u t ^ 2) :
    a * b * (∫ t, u t ^ 2) ≤ a ^ 2 * (∫ t, deriv u t ^ 2) +
      b ^ 2 * (∫ t, ((t - c) * u t) ^ 2) := by
  let J (t : ℝ) := (t - c) * u t ^ 2
  have hdJ : ∀ t : ℝ, HasDerivAt J (u t ^ 2 + 2 * ((t - c) * u t * deriv u t)) t := by
    intro t
    have hu_d : HasDerivAt u (deriv u t) t := (hu.differentiable one_ne_zero t).hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => x - c) 1 t := (hasDerivAt_id t).sub_const c
    have h2 : HasDerivAt (fun x : ℝ => u x ^ 2) (2 * u t * deriv u t) t := by
      simpa [pow_two] using (hu_d.mul hu_d).congr_deriv (by ring)
    convert h1.mul h2 using 1
    ring
  have hprodInt : Integrable fun t => (t - c) * u t * deriv u t := by
    have hdom : Integrable fun t => (1 / 2 : ℝ) * (((t - c) * u t) ^ 2 + deriv u t ^ 2) :=
      (hY.add hD).const_mul (1 / 2)
    refine hdom.mono' ?_ ?_
    · exact (((continuous_id.sub continuous_const).mul hu.continuous).mul
        (hu.continuous_deriv le_rfl)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg ((t - c) * u t - deriv u t),
        sq_nonneg ((t - c) * u t + deriv u t)]
  have hderInt : Integrable (deriv J) := by
    have hfun : deriv J = fun t => u t ^ 2 + 2 * ((t - c) * u t * deriv u t) := by
      funext t; exact (hdJ t).deriv
    rw [hfun]
    exact hU.add (hprodInt.const_mul 2)
  have hzero : ∫ t, deriv J t = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun t => (hdJ t).deriv ▸ hdJ t) hderInt hJ
  have hfun : deriv J = fun t => u t ^ 2 + 2 * ((t - c) * u t * deriv u t) := by
    funext t; exact (hdJ t).deriv
  rw [hfun, integral_add hU (hprodInt.const_mul 2), integral_const_mul] at hzero
  have hibp : ∫ t, (t - c) * u t * deriv u t = -(1 / 2 : ℝ) * ∫ t, u t ^ 2 := by linarith
  have hpos : 0 ≤ ∫ t, (a * deriv u t + b * ((t - c) * u t)) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun t => (a * deriv u t + b * ((t - c) * u t)) ^ 2) =
      fun t => (a ^ 2 * deriv u t ^ 2 + b ^ 2 * ((t - c) * u t) ^ 2) +
        (2 * a * b) * ((t - c) * u t * deriv u t) := by
    funext t; ring
  have hsum_d : Integrable fun t => a ^ 2 * deriv u t ^ 2 + b ^ 2 * ((t - c) * u t) ^ 2 :=
    (hD.const_mul (a ^ 2)).add (hY.const_mul (b ^ 2))
  rw [hexp, integral_add hsum_d (hprodInt.const_mul (2 * a * b)),
    integral_add (hD.const_mul (a ^ 2)) (hY.const_mul (b ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, hibp] at hpos
  linarith

/-- The 1D linear-well uncertainty inequality for `L²`-integrable `C¹` functions on `ℝ`
(matching `flat_linear_well` without requiring `HasCompactSupport`). -/
theorem oneD_linear_well_of_integrable (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (c r : ℝ) (hr : 0 < r)
    (hU : Integrable fun s => u s ^ 2)
    (hD : Integrable fun s => deriv u s ^ 2)
    (hP : Integrable fun s => |s - c| * u s ^ 2) :
    (∫ s, u s ^ 2) ≤ r ^ 2 * (∫ s, deriv u s ^ 2) + (2 / r) * ∫ s, |s - c| * u s ^ 2 := by
  let y (s : ℝ) := (s - c) / r
  let J (s : ℝ) := r * Real.sin (y s) * u s ^ 2
  have hcJ : ContDiff ℝ 1 J := by dsimp [J, y]; fun_prop
  have hdJ : ∀ s : ℝ, HasDerivAt J
      (Real.cos (y s) * u s ^ 2 + 2 * r * Real.sin (y s) * u s * deriv u s) s := by
    intro s
    have hy : HasDerivAt y (1 / r) s := by
      simpa [y, div_eq_mul_inv] using ((hasDerivAt_id s).sub_const c).div_const r
    have hsin : HasDerivAt (fun x => r * Real.sin (y x)) (r * (Real.cos (y s) * (1 / r))) s :=
      (hy.sin).const_mul r
    have hu_d : HasDerivAt u (deriv u s) s := (hu.differentiable one_ne_zero s).hasDerivAt
    have hu2 : HasDerivAt (fun x => u x ^ 2) (2 * u s * deriv u s) s := by
      simpa [pow_two] using (hu_d.mul hu_d).congr_deriv (by ring)
    convert hsin.mul hu2 using 1
    field_simp [hr.ne']
  have hJint : Integrable J := by
    refine (hU.const_mul r).mono' hcJ.continuous.aestronglyMeasurable ?_
    filter_upwards with s
    have hs1 : |Real.sin (y s)| ≤ 1 := Real.abs_sin_le_one _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (sq_nonneg (u s))]
    calc r * |Real.sin (y s)| * u s ^ 2
        ≤ r * 1 * u s ^ 2 := by gcongr
      _ = r * u s ^ 2 := by ring
  have hderInt : Integrable (deriv J) := by
    have hfun : deriv J = fun s =>
        Real.cos (y s) * u s ^ 2 + 2 * r * Real.sin (y s) * u s * deriv u s := by
      funext s; exact (hdJ s).deriv
    rw [hfun]
    have hdom : Integrable fun s => (1 + r ^ 2) * u s ^ 2 + deriv u s ^ 2 :=
      (hU.const_mul (1 + r ^ 2)).add hD
    refine hdom.mono' ?_ ?_
    · have hcy : Continuous y := by dsimp [y]; fun_prop
      exact ((Real.continuous_cos.comp hcy).mul (hu.continuous.pow 2)).add
        (((continuous_const.mul (Real.continuous_sin.comp hcy)).mul hu.continuous).mul
          (hu.continuous_deriv le_rfl)) |>.aestronglyMeasurable
    · filter_upwards with s
      have hcos : |Real.cos (y s)| ≤ 1 := Real.abs_cos_le_one _
      have hsin2 : Real.sin (y s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h1 : Real.cos (y s) * u s ^ 2 ≤ u s ^ 2 := by
        nlinarith [sq_nonneg (u s), (abs_le.mp hcos).2]
      have h2 : -u s ^ 2 ≤ Real.cos (y s) * u s ^ 2 := by
        nlinarith [sq_nonneg (u s), (abs_le.mp hcos).1]
      have h3 : (r * Real.sin (y s) * u s) ^ 2 ≤ r ^ 2 * u s ^ 2 := by
        have hnn : 0 ≤ r ^ 2 * u s ^ 2 := by positivity
        nlinarith [show (r * Real.sin (y s) * u s) ^ 2 = (r ^ 2 * u s ^ 2) * Real.sin (y s) ^ 2 by ring]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (r * Real.sin (y s) * u s - deriv u s),
        sq_nonneg (r * Real.sin (y s) * u s + deriv u s)]
  have hzero : ∫ s, deriv J s = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun s => (hdJ s).deriv ▸ hdJ s) hderInt hJint
  have point (s : ℝ) : u s ^ 2 ≤
      (r ^ 2 * deriv u s ^ 2 + (2 / r) * (|s - c| * u s ^ 2)) + deriv J s := by
    rw [(hdJ s).deriv]
    have hcos : 1 - Real.cos (y s) ≤ |y s| := by
      have hc0 := (abs_le.mp (Real.abs_cos_sub_cos_le (y s) 0)).1
      simp only [Real.cos_zero, sub_zero] at hc0
      linarith
    have hsin : Real.sin (y s) ^ 2 ≤ |y s| := by
      nlinarith [mul_le_mul (Real.abs_sin_le_one (y s)) (Real.abs_sin_le_abs (x := y s))
        (abs_nonneg _) zero_le_one, sq_abs (Real.sin (y s))]
    have hy : |y s| = |s - c| / r := by simp [y, abs_div, abs_of_pos hr]
    have bound := mul_le_mul_of_nonneg_right
      (show 1 ≤ 2 * |y s| + Real.cos (y s) - Real.sin (y s) ^ 2 by linarith) (sq_nonneg (u s))
    have hp : (2 / r) * (|s - c| * u s ^ 2) = 2 * |y s| * u s ^ 2 := by rw [hy]; ring
    rw [hp]
    nlinarith [bound, sq_nonneg (r * deriv u s + Real.sin (y s) * u s)]
  have hsum_dp : Integrable fun s => r ^ 2 * deriv u s ^ 2 + (2 / r) * (|s - c| * u s ^ 2) :=
    (hD.const_mul (r ^ 2)).add (hP.const_mul (2 / r))
  have h := integral_mono hU (hsum_dp.add hderInt) point
  dsimp only [Pi.add_apply] at h
  rw [integral_add hsum_dp hderInt,
    integral_add (hD.const_mul (r ^ 2)) (hP.const_mul (2 / r)),
    integral_const_mul, integral_const_mul, hzero, add_zero] at h
  exact h

private lemma complex_re_im_split {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun t => (u t).re) ∧
    ContDiff ℝ 1 (fun t => (u t).im) ∧
    (∀ t, ‖u t‖ ^ 2 = (u t).re ^ 2 + (u t).im ^ 2) ∧
    (∀ t, ‖deriv u t‖ ^ 2 = deriv (fun x => (u x).re) t ^ 2 + deriv (fun x => (u x).im) t ^ 2) := by
  refine ⟨Complex.reCLM.contDiff.comp hu, Complex.imCLM.contDiff.comp hu, ?_, ?_⟩
  · intro t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  · intro t
    have hd : HasDerivAt u (deriv u t) t := (hu.differentiable one_ne_zero t).hasDerivAt
    have hre : deriv (fun x => (u x).re) t = (deriv u t).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
    have him : deriv (fun x => (u x).im) t = (deriv u t).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
    rw [hre, him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Complex-valued `1D` shifted-oscillator inequality by splitting into real and imaginary parts. -/
theorem oneD_shifted_osc_complex (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (c a b : ℝ)
    (hU : Integrable fun t => ‖u t‖ ^ 2)
    (hD : Integrable fun t => ‖deriv u t‖ ^ 2)
    (hY : Integrable fun t => ((t - c) * ‖u t‖) ^ 2)
    (hJ : Integrable fun t => |t - c| * ‖u t‖ ^ 2) :
    a * b * (∫ t, ‖u t‖ ^ 2) ≤ a ^ 2 * (∫ t, ‖deriv u t‖ ^ 2) +
      b ^ 2 * (∫ t, ((t - c) * ‖u t‖) ^ 2) := by
  obtain ⟨hcre, hcim, hnorm, hdnorm⟩ := complex_re_im_split hu
  let ure (t : ℝ) := (u t).re
  let uim (t : ℝ) := (u t).im
  have hYeq (t : ℝ) : ((t - c) * ‖u t‖) ^ 2 = ((t - c) * ure t) ^ 2 + ((t - c) * uim t) ^ 2 := by
    calc ((t - c) * ‖u t‖) ^ 2 = (t - c) ^ 2 * ‖u t‖ ^ 2 := by ring
      _ = (t - c) ^ 2 * (ure t ^ 2 + uim t ^ 2) := by rw [hnorm]
      _ = _ := by ring
  have hUre : Integrable fun t => ure t ^ 2 := hU.mono' (hcre.continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ure t)), hnorm]; nlinarith [sq_nonneg (uim t)])
  have hUim : Integrable fun t => uim t ^ 2 := hU.mono' (hcim.continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (uim t)), hnorm]; nlinarith [sq_nonneg (ure t)])
  have hDre : Integrable fun t => deriv ure t ^ 2 := hD.mono' ((hcre.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv ure t)), hdnorm]; nlinarith [sq_nonneg (deriv uim t)])
  have hDim : Integrable fun t => deriv uim t ^ 2 := hD.mono' ((hcim.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv uim t)), hdnorm]; nlinarith [sq_nonneg (deriv ure t)])
  have hYre : Integrable fun t => ((t - c) * ure t) ^ 2 := hY.mono' (((continuous_id.sub continuous_const).mul hcre.continuous).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hYeq]; nlinarith [sq_nonneg ((t - c) * uim t)])
  have hYim : Integrable fun t => ((t - c) * uim t) ^ 2 := hY.mono' (((continuous_id.sub continuous_const).mul hcim.continuous).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hYeq]; nlinarith [sq_nonneg ((t - c) * ure t)])
  have hJre : Integrable fun t => (t - c) * ure t ^ 2 := hJ.mono' (((continuous_id.sub continuous_const).mul (hcre.continuous.pow 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ure t)), hnorm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (uim t)]) (abs_nonneg _))
  have hJim : Integrable fun t => (t - c) * uim t ^ 2 := hJ.mono' (((continuous_id.sub continuous_const).mul (hcim.continuous.pow 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (uim t)), hnorm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ure t)]) (abs_nonneg _))
  have hre := oneD_shifted_osc_of_integrable ure hcre c a b hUre hDre hYre hJre
  have him := oneD_shifted_osc_of_integrable uim hcim c a b hUim hDim hYim hJim
  simp_rw [hnorm, hdnorm, hYeq]
  rw [integral_add hUre hUim, integral_add hDre hDim, integral_add hYre hYim]
  linarith

/-- Complex-valued `1D` linear-well inequality by splitting into real and imaginary parts. -/
theorem oneD_linear_well_complex (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (c r : ℝ) (hr : 0 < r)
    (hU : Integrable fun s => ‖u s‖ ^ 2)
    (hD : Integrable fun s => ‖deriv u s‖ ^ 2)
    (hP : Integrable fun s => |s - c| * ‖u s‖ ^ 2) :
    (∫ s, ‖u s‖ ^ 2) ≤ r ^ 2 * (∫ s, ‖deriv u s‖ ^ 2) + (2 / r) * ∫ s, |s - c| * ‖u s‖ ^ 2 := by
  obtain ⟨hcre, hcim, hnorm, hdnorm⟩ := complex_re_im_split hu
  let ure (s : ℝ) := (u s).re
  let uim (s : ℝ) := (u s).im
  have hUre : Integrable fun s => ure s ^ 2 := hU.mono' (hcre.continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ure s)), hnorm]; nlinarith [sq_nonneg (uim s)])
  have hUim : Integrable fun s => uim s ^ 2 := hU.mono' (hcim.continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (uim s)), hnorm]; nlinarith [sq_nonneg (ure s)])
  have hDre : Integrable fun s => deriv ure s ^ 2 := hD.mono' ((hcre.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv ure s)), hdnorm]; nlinarith [sq_nonneg (deriv uim s)])
  have hDim : Integrable fun s => deriv uim s ^ 2 := hD.mono' ((hcim.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv uim s)), hdnorm]; nlinarith [sq_nonneg (deriv ure s)])
  have hPre : Integrable fun s => |s - c| * ure s ^ 2 := hP.mono'
    (((continuous_abs.comp (continuous_id.sub continuous_const)).mul (hcre.continuous.pow 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (ure s)), hnorm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (uim s)]) (abs_nonneg _))
  have hPim : Integrable fun s => |s - c| * uim s ^ 2 := hP.mono'
    (((continuous_abs.comp (continuous_id.sub continuous_const)).mul (hcim.continuous.pow 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (uim s)), hnorm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ure s)]) (abs_nonneg _))
  have hre := oneD_linear_well_of_integrable ure hcre c r hr hUre hDre hPre
  have him := oneD_linear_well_of_integrable uim hcim c r hr hUim hDim hPim
  simp_rw [hnorm, hdnorm]
  rw [integral_add hUre hUim, integral_add hDre hDim]
  have hPeq : (fun s => |s - c| * (ure s ^ 2 + uim s ^ 2)) =
      fun s => |s - c| * ure s ^ 2 + |s - c| * uim s ^ 2 := by funext s; ring
  rw [hPeq, integral_add hPre hPim]
  linarith

/-! ## 2. Single-coordinate slice bridge on `pgFun` and `bilinear_slice_lower_bound` -/

section SliceBridge

private def insertR {n : ℕ} (k : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) k t y

private def insertV {n : ℕ} (k : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) : Vd (n + 1) :=
  WithLp.toLp 2 (insertR k t y)

private lemma insertR_self {n : ℕ} (k : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    insertR k t y k = t := by
  simp [insertR]

private lemma insertR_eval_ne {n : ℕ} (k i : Fin (n + 1)) (hik : i ≠ k) (y : Fin n → ℝ) (t : ℝ) :
    insertR k t y i = insertR k 0 y i := by
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hik
  simp [insertR]

/-- Restricting an `n + 1`-variable polynomial along coordinate `k` produces a 1-variable polynomial. -/
private def slicePoly {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => if i = k then Polynomial.X else Polynomial.C ((insertR k 0 y i : ℝ) : ℂ)) p

private lemma slicePoly_eval {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ) :
    (slicePoly k y p).eval (t : ℂ) =
      MvPolynomial.eval (fun i => ((insertR k t y i : ℝ) : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [slicePoly]
  | add p q hp hq => simp only [slicePoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
      simp only [slicePoly, map_mul, Polynomial.eval_mul] at hp ⊢
      rw [hp, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X']
      by_cases h : i = k
      · subst h; simp [insertR_self]
      · simp [h, insertR_eval_ne k i h y t]

/-- Derivative of polynomial evaluation along coordinate `k`. -/
private lemma hasDerivAt_eval_insertNth {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (fun i => ((insertR k s y i : ℝ) : ℂ)) p)
      (MvPolynomial.eval (fun i => ((insertR k t y i : ℝ) : ℂ)) (pderiv k p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      by_cases h : i = k
      · subst i
        have hX : HasDerivAt
            (fun s : ℝ => MvPolynomial.eval (fun j => ((insertR k s y j : ℝ) : ℂ)) (X k)) 1 t := by
          simp_rw [MvPolynomial.eval_X, insertR_self]
          exact Complex.ofRealCLM.hasDerivAt (x := t)
        convert hp.mul hX using 1
        · funext s; simp [map_mul, MvPolynomial.eval_X, insertR_self]
        · simp [Derivation.leibniz, insertR_self]; ring
      · have hconst : ∀ s : ℝ,
            MvPolynomial.eval (fun j => ((insertR k s y j : ℝ) : ℂ)) (X i) =
              ((insertR k 0 y i : ℝ) : ℂ) := fun s => by
          simp [insertR_eval_ne k i h y s]
        have hX : HasDerivAt
            (fun s : ℝ => MvPolynomial.eval (fun j => ((insertR k s y j : ℝ) : ℂ)) (X i)) 0 t := by
          simp_rw [hconst]; exact hasDerivAt_const t _
        simpa [map_mul, Derivation.leibniz, pderiv_X_of_ne h, hconst t, mul_comm] using
          hp.mul hX

/-- If `pderiv k P = 0`, then evaluating `P` along `insertR k t y` does not depend on `t`. -/
private lemma eval_insertNth_eq_of_pderiv_eq_zero {n : ℕ} {k : Fin (n + 1)}
    {P : MvPolynomial (Fin (n + 1)) ℂ} (hk : pderiv k P = 0) (y : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun i => ((insertR k t y i : ℝ) : ℂ)) P =
      MvPolynomial.eval (fun i => ((insertR k 0 y i : ℝ) : ℂ)) P := by
  let f : ℝ → ℂ := fun s => MvPolynomial.eval (fun i => ((insertR k s y i : ℝ) : ℂ)) P
  have hd : ∀ s : ℝ, HasDerivAt f 0 s := fun s => by
    simpa [f, hk, map_zero] using hasDerivAt_eval_insertNth k y P s
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- A polynomial with `RealCoeff` evaluates to a real number at every real point. -/
private lemma realCoeff_evalR_im {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : RealCoeff P)
    (x : Fin d → ℝ) : (evalR P x).im = 0 := by
  have hconj : starRingEnd ℂ (evalR P x) = evalR P x := by
    have hev := eval_starP P (WithLp.toLp 2 x)
    rw [hP] at hev
    simpa [evalR] using hev.symm
  exact Complex.conj_eq_iff_im.mp hconj

private lemma realCoeff_evalR_eq_re {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : RealCoeff P)
    (x : Fin d → ℝ) : evalR P x = ((evalR P x).re : ℂ) := by
  apply Complex.ext
  · rfl
  · exact realCoeff_evalR_im hP x

private lemma gaussD_insertNth {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    gaussD (insertV k t y) = gaussH t * Real.exp (-(∑ r : Fin n, y r ^ 2) / 4) := by
  have hnorm : ‖insertV k t y‖ ^ 2 = t ^ 2 + ∑ r : Fin n, y r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [insertV, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succAbove (fun i => insertR k t y i ^ 2) k, insertR_self]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [insertR]
  simp only [gaussD, gaussH, hnorm, ← Real.exp_add]
  congr 1
  ring

private lemma slice_contDiff {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    ContDiff ℝ 1 (fun t : ℝ => pgFun p (insertV k t y)) := by
  have heq : (fun t : ℝ => pgFun p (insertV k t y)) =
      fun t : ℝ => ((slicePoly k y p).eval (t : ℂ)) *
        (((gaussH t * Real.exp (-(∑ r : Fin n, y r ^ 2) / 4) : ℝ) : ℂ)) := by
    funext t
    have hgd := gaussD_insertNth k y t
    simp only [pgFun, slicePoly_eval] at hgd ⊢
    rw [hgd]
    rfl
  rw [heq]
  have hpoly : ContDiff ℝ 1 (fun t : ℝ => (slicePoly k y p).eval (t : ℂ)) := by
    induction slicePoly k y p using Polynomial.induction_on' with
    | add a b ha hb => simpa only [Polynomial.eval_add] using ha.add hb
    | monomial m a =>
        simpa only [Polynomial.eval_monomial] using
          contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow m)
  have hgauss : ContDiff ℝ 1 (fun t : ℝ =>
      (((gaussH t * Real.exp (-(∑ r : Fin n, y r ^ 2) / 4) : ℝ) : ℂ))) := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    have hg : ContDiff ℝ 1 gaussH := by
      unfold gaussH
      exact ((contDiff_id.pow 2).neg.div_const 4).exp
    exact hg.mul contDiff_const
  exact hpoly.mul hgauss

private lemma slice_hasDerivAt_pgFun {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pgFun p (insertV k s y))
      (pgFun (derOp k p) (insertV k t y)) t := by
  let gfn (s : ℝ) : ℂ := ((gaussH s * Real.exp (-(∑ r : Fin n, y r ^ 2) / 4) : ℝ) : ℂ)
  have heq : (fun s : ℝ => pgFun p (insertV k s y)) =
      fun s : ℝ => MvPolynomial.eval (fun i => ((insertR k s y i : ℝ) : ℂ)) p * gfn s := by
    funext s
    change MvPolynomial.eval (fun i => ((insertR k s y i : ℝ) : ℂ)) p *
        ((gaussD (insertV k s y) : ℝ) : ℂ) = _
    rw [gaussD_insertNth]
  rw [heq]
  have hpe := hasDerivAt_eval_insertNth k y p t
  have hg : HasDerivAt gfn ((-(t / 2 : ℝ) : ℂ) * gfn t) t := by
    have hg0 : HasDerivAt (fun s : ℝ => gaussH s * Real.exp (-(∑ r : Fin n, y r ^ 2) / 4))
        ((-(t / 2) * gaussH t) * Real.exp (-(∑ r : Fin n, y r ^ 2) / 4)) t :=
      (hasDerivAt_gaussH t).mul_const _
    simpa [gfn, mul_assoc] using hg0.ofReal_comp
  convert hpe.mul hg using 1
  change MvPolynomial.eval (fun i => ((insertR k t y i : ℝ) : ℂ)) (derOp k p) *
      ((gaussD (insertV k t y) : ℝ) : ℂ) = _
  rw [gaussD_insertNth]
  simp only [derOp_apply, map_sub, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, insertR_self, gfn]
  push_cast
  ring

private lemma norm_pgFun_momOp_insertNth {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ) :
    ‖pgFun (momOp k p) (insertV k t y)‖ ^ 2 =
      ‖deriv (fun s : ℝ => pgFun p (insertV k s y)) t‖ ^ 2 := by
  have hd : deriv (fun s : ℝ => pgFun p (insertV k s y)) t =
      pgFun (derOp k p) (insertV k t y) :=
    (slice_hasDerivAt_pgFun k y p t).deriv
  have hmom : pgFun (momOp k p) (insertV k t y) =
      (-Complex.I) * pgFun (derOp k p) (insertV k t y) := by
    change pgFun ((-Complex.I) • derOp k p) (insertV k t y) = _
    rw [pgFun_smul]
    rfl
  rw [hd, hmom, norm_mul, norm_neg, Complex.norm_I, one_mul]

private lemma integrable_polyC_mul_gaussW (P : Polynomial ℂ) :
    Integrable (fun t : ℝ => ‖P.eval (t : ℂ)‖ ^ 2 * gaussW t) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      have hcont : Continuous fun t : ℝ => ‖(P + Q).eval (t : ℂ)‖ ^ 2 * gaussW t := by
        have hp : Continuous fun t : ℝ => (P + Q).eval (t : ℂ) := by
          induction (P + Q) using Polynomial.induction_on' with
          | add a b ha hb => simpa only [Polynomial.eval_add] using ha.add hb
          | monomial m a => simpa only [Polynomial.eval_monomial] using continuous_const.mul ((Complex.continuous_ofReal).pow m)
        exact (hp.norm.pow 2).mul continuous_gaussW
      refine ((hP.const_mul 2).add (hQ.const_mul 2)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with t
      have hnn : 0 ≤ gaussW t := (gaussW_pos t).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn), Polynomial.eval_add]
      have htri : ‖P.eval (t : ℂ) + Q.eval (t : ℂ)‖ ^ 2 ≤
          2 * ‖P.eval (t : ℂ)‖ ^ 2 + 2 * ‖Q.eval (t : ℂ)‖ ^ 2 := by
        have h1 : ‖P.eval (t : ℂ) + Q.eval (t : ℂ)‖ ≤ ‖P.eval (t : ℂ)‖ + ‖Q.eval (t : ℂ)‖ := norm_add_le _ _
        nlinarith [sq_nonneg (‖P.eval (t : ℂ)‖ - ‖Q.eval (t : ℂ)‖), norm_nonneg (P.eval (t : ℂ) + Q.eval (t : ℂ))]
      calc ‖P.eval (t : ℂ) + Q.eval (t : ℂ)‖ ^ 2 * gaussW t
          ≤ (2 * ‖P.eval (t : ℂ)‖ ^ 2 + 2 * ‖Q.eval (t : ℂ)‖ ^ 2) * gaussW t :=
            mul_le_mul_of_nonneg_right htri hnn
        _ = 2 * (‖P.eval (t : ℂ)‖ ^ 2 * gaussW t) + 2 * (‖Q.eval (t : ℂ)‖ ^ 2 * gaussW t) := by ring
  | monomial m a =>
      have h0 : Integrable fun t : ℝ => ‖a‖ ^ 2 * (t ^ (2 * m) * gaussW t) := by
        have hpow : Integrable fun t : ℝ => t ^ (2 * m) * gaussW t := by
          have h := integrable_pow_mul_exp_neg (2 * m) (b := 1 / 2) (by norm_num)
          refine h.congr (Filter.Eventually.of_forall fun t => ?_)
          simp only [gaussW]; ring_nf
        exact hpow.const_mul _
      refine h0.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [Polynomial.eval_monomial, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hsq : (|t| ^ m) ^ 2 = t ^ (2 * m) := by
        rw [← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
      rw [hsq]
      ring

private lemma slice_integrable_pgFun_sq {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (q : MvPolynomial (Fin (n + 1)) ℂ) :
    Integrable (fun t : ℝ => ‖pgFun q (insertV k t y)‖ ^ 2) := by
  let c : ℝ := Real.exp (-(∑ r : Fin n, y r ^ 2) / 2)
  have heq : (fun t : ℝ => ‖pgFun q (insertV k t y)‖ ^ 2) =
      fun t : ℝ => c * (‖(slicePoly k y q).eval (t : ℂ)‖ ^ 2 * gaussW t) := by
    funext t
    have hgd := gaussD_insertNth k y t
    change ‖MvPolynomial.eval (fun i => ((insertR k t y i : ℝ) : ℂ)) q *
        ((gaussD (insertV k t y) : ℝ) : ℂ)‖ ^ 2 = _
    rw [hgd, slicePoly_eval]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (gaussH_pos t), abs_of_pos (Real.exp_pos _), mul_pow]
    have hsq : gaussH t ^ 2 = gaussW t := by simpa [pow_two] using gaussH_sq t
    have hce : Real.exp (-(∑ r : Fin n, y r ^ 2) / 4) ^ 2 = c := by
      simp only [c, pow_two, ← Real.exp_add]; congr 1; ring
    rw [hsq, hce]; ring
  rw [heq]
  exact (integrable_polyC_mul_gaussW (slicePoly k y q)).const_mul c

private lemma slice_integrable_abs_mul_pgFun_sq {n : ℕ} (k : Fin (n + 1)) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (c₀ : ℝ) :
    Integrable (fun t : ℝ => |t - c₀| * ‖pgFun p (insertV k t y)‖ ^ 2) := by
  have h1 := slice_integrable_pgFun_sq k y p
  have h2 := slice_integrable_pgFun_sq k y ((X k - C (c₀ : ℂ)) * p)
  have heq : (fun t : ℝ => ‖pgFun ((X k - C (c₀ : ℂ)) * p) (insertV k t y)‖ ^ 2) =
      fun t : ℝ => (t - c₀) ^ 2 * ‖pgFun p (insertV k t y)‖ ^ 2 := by
    funext t
    have hpt : pgFun ((X k - C (c₀ : ℂ)) * p) (insertV k t y) =
        ((t - c₀ : ℝ) : ℂ) * pgFun p (insertV k t y) := by
      simp only [pgFun, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        insertV, WithLp.ofLp_toLp, insertR_self]
      push_cast; ring
    rw [hpt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq] at h2
  refine (h1.add h2).mono' ?_ ?_
  · have hmeas : Continuous fun t : ℝ => |t - c₀| * ‖pgFun p (insertV k t y)‖ ^ 2 := by
      have hi : Continuous fun t : ℝ => insertV k t y :=
        (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp
          (continuous_pi fun i => by
            by_cases h : i = k
            · subst h; simp only [insertR_self]; exact continuous_id
            · simp_rw [insertR_eval_ne k i h y]; exact continuous_const)
      exact (continuous_abs.comp (continuous_id.sub continuous_const)).mul
        (((continuous_pgFun p).comp hi).norm.pow 2)
    exact hmeas.aestronglyMeasurable
  · filter_upwards with t
    have hnn : 0 ≤ ‖pgFun p (insertV k t y)‖ ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hnn)]
    have hab : |t - c₀| ≤ 1 + (t - c₀) ^ 2 := by
      have : |t - c₀| ^ 2 = (t - c₀) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|t - c₀| - 1), abs_nonneg (t - c₀)]
    calc |t - c₀| * ‖pgFun p (insertV k t y)‖ ^ 2
        ≤ (1 + (t - c₀) ^ 2) * ‖pgFun p (insertV k t y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hab hnn
      _ = ‖pgFun p (insertV k t y)‖ ^ 2 +
          (t - c₀) ^ 2 * ‖pgFun p (insertV k t y)‖ ^ 2 := by ring

private lemma norm_pgLp_sq {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ‖pgLp p‖ ^ 2 = ∫ x : Vd d, ‖pgFun p x‖ ^ 2 := by
  rw [← Complex.ofReal_inj]
  have h1 : ((‖pgLp p‖ ^ 2 : ℝ) : ℂ) = inner ℂ (pgLp p) (pgLp p) := by
    exact_mod_cast (inner_self_eq_norm_sq_to_K (pgLp p)).symm
  rw [h1, L2.inner_def]
  have h2 : (fun x : Vd d => inner ℂ ((pgLp p : Vd d → ℂ) x) ((pgLp p : Vd d → ℂ) x)) =ᵐ[volume]
      fun x : Vd d => ((‖pgFun p x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [pgLp_coeFn p] with x hx
    rw [hx]
    exact_mod_cast inner_self_eq_norm_sq_to_K (pgFun p x)
  rw [integral_congr_ae h2]
  exact integral_ofReal

private lemma integrable_pgFun_sq {d : ℕ} (q : MvPolynomial (Fin d) ℂ) :
    Integrable (fun x : Vd d => ‖pgFun q x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (continuous_pgFun q).aestronglyMeasurable).mp (memLp_pgFun q)

private lemma integral_vd_slice {n : ℕ} (k : Fin (n + 1)) {f : Vd (n + 1) → ℝ}
    (hf : Integrable f) :
    ∫ x : Vd (n + 1), f x = ∫ y : Fin n → ℝ, ∫ t : ℝ, f (insertV k t y) := by
  have h1 : ∫ x : Vd (n + 1), f x = ∫ x : Fin (n + 1) → ℝ, f (WithLp.toLp 2 x) :=
    ((PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding f).symm
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm _
  have h2 : ∫ x : Fin (n + 1) → ℝ, f (WithLp.toLp 2 x) =
      ∫ p : ℝ × (Fin n → ℝ), f (insertV k p.1 p.2) := by
    rw [← hem.integral_comp e.measurableEmbedding (fun x => f (WithLp.toLp 2 x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨t, y⟩
    simp only [e, insertV, insertR, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hf1 : Integrable (fun x : Fin (n + 1) → ℝ => f (WithLp.toLp 2 x)) volume :=
    ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding).mpr hf
  have hfprod : Integrable (fun p : ℝ × (Fin n → ℝ) => f (insertV k p.1 p.2)) := by
    have hf2 : Integrable (fun p : ℝ × (Fin n → ℝ) => f (WithLp.toLp 2 (e p))) volume :=
      (hem.integrable_comp_emb e.measurableEmbedding).mpr hf1
    refine hf2.congr (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨t, y⟩
    simp only [e, insertV, insertR, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  rw [h1, h2, Measure.volume_eq_prod, integral_prod_symm _ hfprod]

private lemma slice_integrable_y {n : ℕ} (k : Fin (n + 1)) {f : Vd (n + 1) → ℝ}
    (hf : Integrable f) :
    Integrable (fun y : Fin n → ℝ => ∫ t : ℝ, f (insertV k t y)) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm _
  have hf1 : Integrable (fun x : Fin (n + 1) → ℝ => f (WithLp.toLp 2 x)) volume :=
    ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding).mpr hf
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) => f (insertV k p.1 p.2)) := by
    have hf2 : Integrable (fun p : ℝ × (Fin n → ℝ) => f (WithLp.toLp 2 (e p))) volume :=
      (hem.integrable_comp_emb e.measurableEmbedding).mpr hf1
    refine hf2.congr (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨t, y⟩
    simp only [e, insertV, insertR, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  exact hint.integral_prod_right

/-- **Oscillator-slice bound along coordinate `l`**:
`(|α| / 2) ∫ |x_j + (evalR γ x).re / α| ‖pgFun p x‖² ≤ ½ ‖pgLp (momOp l p)‖² + ½ ‖pgLp (mulOp B p)‖²`. -/
private lemma slice_osc_lower_bound {n : ℕ} (j l : Fin (n + 1)) (hjl : j ≠ l)
    {α : ℝ} (hα : α ≠ 0) {β γ δ B : MvPolynomial (Fin (n + 1)) ℂ}
    (hdecomp : B = C (α : ℂ) * X j * X l + β * X j + γ * X l + δ)
    (hβ_real : RealCoeff β) (hγ_real : RealCoeff γ) (hδ_real : RealCoeff δ)
    (hβ_l : pderiv l β = 0) (hγ_l : pderiv l γ = 0) (hδ_l : pderiv l δ = 0)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    (|α| / 2) * ∫ x : Vd (n + 1),
        |x j + (evalR γ x).re / α| * ‖pgFun p x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖pgLp (momOp l p)‖ ^ 2 + (1 / 2 : ℝ) * ‖pgLp (mulOp B p)‖ ^ 2 := by
  let S : MvPolynomial (Fin (n + 1)) ℂ := X j + ((1 / α : ℝ) : ℂ) • γ
  have hLHS_int : Integrable fun x : Vd (n + 1) =>
      |x j + (evalR γ x).re / α| * ‖pgFun p x‖ ^ 2 := by
    have h1 := integrable_pgFun_sq p
    have h2 := integrable_pgFun_sq (S * p)
    have hcont : Continuous fun x : Vd (n + 1) =>
        |x j + (evalR γ x).re / α| * ‖pgFun p x‖ ^ 2 := by
      have hg : Continuous fun x : Vd (n + 1) => (evalR γ x).re :=
        Complex.continuous_re.comp (continuous_polyEval γ)
      exact (continuous_abs.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.add
        (hg.div_const α))).mul ((continuous_pgFun p).norm.pow 2)
    refine (h1.add h2).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hSev : ‖pgFun (S * p) x‖ ^ 2 = (x j + (evalR γ x).re / α) ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hSr : evalR S x = ((x j + (evalR γ x).re / α : ℝ) : ℂ) := by
        simp only [S, evalR, map_add, map_mul, MvPolynomial.eval_X, smul_eq_C_mul, MvPolynomial.eval_C]
        rw [show MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) γ = evalR γ x from rfl,
          realCoeff_evalR_eq_re hγ_real x]
        simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_re]
        ring
      have hpt : pgFun (S * p) x = ((x j + (evalR γ x).re / α : ℝ) : ℂ) * pgFun p x := by
        simp only [pgFun, map_mul]
        rw [show MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) S = evalR S x from rfl, hSr]
        ring
      rw [hpt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ‖pgFun p x‖ ^ 2 := sq_nonneg _
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hnn), hSev]
    have hab : |x j + (evalR γ x).re / α| ≤ 1 + (x j + (evalR γ x).re / α) ^ 2 := by
      have : |x j + (evalR γ x).re / α| ^ 2 = (x j + (evalR γ x).re / α) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|x j + (evalR γ x).re / α| - 1), abs_nonneg (x j + (evalR γ x).re / α)]
    nlinarith
  have hL_y := slice_integrable_y l (hLHS_int.const_mul (|α| / 2))
  have h1_y := slice_integrable_y l ((integrable_pgFun_sq (momOp l p)).const_mul (1 / 2))
  have h2_y := slice_integrable_y l ((integrable_pgFun_sq (mulOp B p)).const_mul (1 / 2))
  rw [norm_pgLp_sq, norm_pgLp_sq,
    ← integral_const_mul,
    ← integral_const_mul (1 / 2 : ℝ),
    ← integral_const_mul (1 / 2 : ℝ),
    integral_vd_slice l (hLHS_int.const_mul (|α| / 2)),
    integral_vd_slice l ((integrable_pgFun_sq (momOp l p)).const_mul (1 / 2)),
    integral_vd_slice l ((integrable_pgFun_sq (mulOp B p)).const_mul (1 / 2))]
  have hmono : ∀ y : Fin n → ℝ,
      (∫ t : ℝ, (|α| / 2) * (|insertV l t y j + (evalR γ (insertV l t y)).re / α| *
        ‖pgFun p (insertV l t y)‖ ^ 2)) ≤
      (∫ t : ℝ, (1 / 2 : ℝ) * ‖pgFun (momOp l p) (insertV l t y)‖ ^ 2) +
        (∫ t : ℝ, (1 / 2 : ℝ) * ‖pgFun (mulOp B p) (insertV l t y)‖ ^ 2) := by
    intro y
    let x₀ := insertR l 0 y
    have hx₀_j : ∀ t : ℝ, insertV l t y j = x₀ j := fun t => by
      change insertR l t y j = insertR l 0 y j
      exact insertR_eval_ne l j hjl y t
    have hβc : ∀ t : ℝ, evalR β (insertR l t y) = evalR β x₀ :=
      fun t => eval_insertNth_eq_of_pderiv_eq_zero hβ_l y t
    have hγc : ∀ t : ℝ, evalR γ (insertR l t y) = evalR γ x₀ :=
      fun t => eval_insertNth_eq_of_pderiv_eq_zero hγ_l y t
    have hδc : ∀ t : ℝ, evalR δ (insertR l t y) = evalR δ x₀ :=
      fun t => eval_insertNth_eq_of_pderiv_eq_zero hδ_l y t
    let sdiff : ℝ := x₀ j + (evalR γ x₀).re / α
    let E0 : ℝ := (evalR β x₀).re * x₀ j + (evalR δ x₀).re
    have hBpt : ∀ t : ℝ, ‖pgFun (mulOp B p) (insertV l t y)‖ ^ 2 =
        ((α * sdiff) * t + E0) ^ 2 * ‖pgFun p (insertV l t y)‖ ^ 2 := by
      intro t
      have hBr : MvPolynomial.eval (fun i => ((insertR l t y i : ℝ) : ℂ)) B =
          (((α * sdiff) * t + E0 : ℝ) : ℂ) := by
        rw [hdecomp]
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, insertR_self]
        rw [show ((insertR l t y j : ℝ) : ℂ) = ((x₀ j : ℝ) : ℂ) from
          congrArg (fun r : ℝ => (r : ℂ)) (hx₀_j t)]
        change (((α : ℝ) : ℂ) * ((x₀ j : ℝ) : ℂ) * ((t : ℝ) : ℂ) +
          evalR β (insertR l t y) * ((x₀ j : ℝ) : ℂ) +
          evalR γ (insertR l t y) * ((t : ℝ) : ℂ) +
          evalR δ (insertR l t y)) = _
        rw [hβc t, hγc t, hδc t, realCoeff_evalR_eq_re hβ_real x₀,
          realCoeff_evalR_eq_re hγ_real x₀, realCoeff_evalR_eq_re hδ_real x₀]
        have hreal : α * x₀ j * t + (evalR β x₀).re * x₀ j + (evalR γ x₀).re * t +
            (evalR δ x₀).re = (α * sdiff) * t + E0 := by
          dsimp [sdiff, E0]; field_simp [hα]; ring
        rw [← hreal]
        push_cast; ring
      have hpg : pgFun (mulOp B p) (insertV l t y) =
          (((α * sdiff) * t + E0 : ℝ) : ℂ) * pgFun p (insertV l t y) := by
        simp only [pgFun, mulOp_apply, map_mul, insertV, WithLp.ofLp_toLp]
        rw [hBr]; ring
      rw [hpg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hL_eq : (fun t : ℝ => (|α| / 2) * (|insertV l t y j + (evalR γ (insertV l t y)).re / α| *
        ‖pgFun p (insertV l t y)‖ ^ 2)) =
        fun t : ℝ => ((|α| / 2) * |sdiff|) * ‖pgFun p (insertV l t y)‖ ^ 2 := by
      funext t
      have h1 : insertV l t y j = x₀ j := hx₀_j t
      have h2 : (evalR γ (insertV l t y)).re = (evalR γ x₀).re := by
        change (evalR γ (insertR l t y)).re = (evalR γ x₀).re
        rw [hγc t]
      rw [h1, h2]
      simp only [sdiff]; ring
    rw [hL_eq, integral_const_mul]
    simp_rw [norm_pgFun_momOp_insertNth, hBpt]
    rw [integral_const_mul, integral_const_mul]
    by_cases hs0 : sdiff = 0
    · simp only [hs0, abs_zero, mul_zero, zero_mul]
      exact add_nonneg
        (mul_nonneg (by positivity) (integral_nonneg fun _ => by dsimp only [Pi.zero_apply]; positivity))
        (mul_nonneg (by positivity) (integral_nonneg fun _ => by dsimp only [Pi.zero_apply]; positivity))
    · let d₀ : ℝ := -E0 / (α * sdiff)
      have has : α * sdiff ≠ 0 := mul_ne_zero hα hs0
      have hfac : ∀ t : ℝ, ((α * sdiff) * t + E0) ^ 2 * ‖pgFun p (insertV l t y)‖ ^ 2 =
          (α * sdiff) ^ 2 * ((t - d₀) * ‖pgFun p (insertV l t y)‖) ^ 2 := fun t => by
        have : (α * sdiff) * t + E0 = (α * sdiff) * (t - d₀) := by
          dsimp [d₀]; field_simp [has]; ring
        rw [this]; ring
      simp_rw [hfac]
      have hYint : Integrable fun t : ℝ => ((t - d₀) * ‖pgFun p (insertV l t y)‖) ^ 2 := by
        have hcomp := (slice_integrable_pgFun_sq l y ((X l - C (d₀ : ℂ)) * p))
        refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
        have hpg : pgFun ((X l - C (d₀ : ℂ)) * p) (insertV l t y) =
            ((t - d₀ : ℝ) : ℂ) * pgFun p (insertV l t y) := by
          simp only [pgFun, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
            insertV, WithLp.ofLp_toLp, insertR_self]
          push_cast; ring
        dsimp only
        rw [hpg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      have hosc := oneD_shifted_osc_complex (fun t => pgFun p (insertV l t y))
        (slice_contDiff l y p) d₀ (1 / Real.sqrt 2) (|α * sdiff| / Real.sqrt 2)
        (slice_integrable_pgFun_sq l y p)
        (by
          have hcomp := slice_integrable_pgFun_sq l y (momOp l p)
          refine hcomp.congr (Filter.Eventually.of_forall fun t => norm_pgFun_momOp_insertNth l y p t))
        hYint (slice_integrable_abs_mul_pgFun_sq l y p d₀)
      have ha2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hb2 : (|α * sdiff| / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * (α * sdiff) ^ 2 := by
        rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]; ring
      have hab : (1 / Real.sqrt 2) * (|α * sdiff| / Real.sqrt 2) = (|α| / 2) * |sdiff| := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num), abs_mul]; ring
      rw [ha2, hb2, hab] at hosc
      rw [integral_const_mul]
      linarith
  have hM := integral_mono hL_y (h1_y.add h2_y) hmono
  dsimp only [Pi.add_apply] at hM
  rw [integral_add h1_y h2_y] at hM
  exact hM

/-- **General linear-slice oscillator bound along coordinate `l`**:
for `B = L * X l + R` with `L, R` real-coefficient and independent of `X l`,
`(1 / 2) * ∫ |(evalR L x).re| * ‖pgFun p x‖² ≤ ½ ‖pgLp (momOp l p)‖² + ½ ‖pgLp (mulOp B p)‖²`. -/
theorem linear_slice_osc_bound {n : ℕ} (l : Fin (n + 1))
    {L R B : MvPolynomial (Fin (n + 1)) ℂ}
    (hdecomp : B = L * X l + R)
    (hL_real : RealCoeff L) (hR_real : RealCoeff R)
    (hL_l : pderiv l L = 0) (hR_l : pderiv l R = 0)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    (1 / 2 : ℝ) * ∫ x : Vd (n + 1), |(evalR L x).re| * ‖pgFun p x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖pgLp (momOp l p)‖ ^ 2 + (1 / 2 : ℝ) * ‖pgLp (mulOp B p)‖ ^ 2 := by
  have hLHS_int : Integrable fun x : Vd (n + 1) => |(evalR L x).re| * ‖pgFun p x‖ ^ 2 := by
    have h1 := integrable_pgFun_sq p
    have h2 := integrable_pgFun_sq (L * p)
    have hcont : Continuous fun x : Vd (n + 1) => |(evalR L x).re| * ‖pgFun p x‖ ^ 2 :=
      (continuous_abs.comp (Complex.continuous_re.comp (continuous_polyEval L))).mul
        ((continuous_pgFun p).norm.pow 2)
    refine (h1.add h2).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hLev : ‖pgFun (L * p) x‖ ^ 2 = (evalR L x).re ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hpt : pgFun (L * p) x = ((evalR L x).re : ℂ) * pgFun p x := by
        simp only [pgFun, map_mul]
        rw [show MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) L = evalR L x from rfl,
          realCoeff_evalR_eq_re hL_real x, Complex.ofReal_re]
        ring
      rw [hpt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ‖pgFun p x‖ ^ 2 := sq_nonneg _
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hnn), hLev]
    have hab : |(evalR L x).re| ≤ 1 + (evalR L x).re ^ 2 := by
      have : |(evalR L x).re| ^ 2 = (evalR L x).re ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(evalR L x).re| - 1), abs_nonneg (evalR L x).re]
    nlinarith
  have hL_y := slice_integrable_y l (hLHS_int.const_mul (1 / 2))
  have h1_y := slice_integrable_y l ((integrable_pgFun_sq (momOp l p)).const_mul (1 / 2))
  have h2_y := slice_integrable_y l ((integrable_pgFun_sq (mulOp B p)).const_mul (1 / 2))
  rw [norm_pgLp_sq, norm_pgLp_sq,
    ← integral_const_mul (1 / 2 : ℝ),
    ← integral_const_mul (1 / 2 : ℝ),
    ← integral_const_mul (1 / 2 : ℝ),
    integral_vd_slice l (hLHS_int.const_mul (1 / 2)),
    integral_vd_slice l ((integrable_pgFun_sq (momOp l p)).const_mul (1 / 2)),
    integral_vd_slice l ((integrable_pgFun_sq (mulOp B p)).const_mul (1 / 2))]
  have hmono : ∀ y : Fin n → ℝ,
      (∫ t : ℝ, (1 / 2 : ℝ) * (|(evalR L (insertV l t y)).re| * ‖pgFun p (insertV l t y)‖ ^ 2)) ≤
      (∫ t : ℝ, (1 / 2 : ℝ) * ‖pgFun (momOp l p) (insertV l t y)‖ ^ 2) +
        (∫ t : ℝ, (1 / 2 : ℝ) * ‖pgFun (mulOp B p) (insertV l t y)‖ ^ 2) := by
    intro y
    let x₀ := insertR l 0 y
    have hLc : ∀ t : ℝ, evalR L (insertR l t y) = evalR L x₀ :=
      fun t => eval_insertNth_eq_of_pderiv_eq_zero hL_l y t
    have hRc : ∀ t : ℝ, evalR R (insertR l t y) = evalR R x₀ :=
      fun t => eval_insertNth_eq_of_pderiv_eq_zero hR_l y t
    let sval : ℝ := (evalR L x₀).re
    let E0 : ℝ := (evalR R x₀).re
    have hBpt : ∀ t : ℝ, ‖pgFun (mulOp B p) (insertV l t y)‖ ^ 2 =
        (sval * t + E0) ^ 2 * ‖pgFun p (insertV l t y)‖ ^ 2 := by
      intro t
      have hBr : MvPolynomial.eval (fun i => ((insertR l t y i : ℝ) : ℂ)) B =
          ((sval * t + E0 : ℝ) : ℂ) := by
        rw [hdecomp]
        simp only [map_add, map_mul, MvPolynomial.eval_X, insertR_self]
        change evalR L (insertR l t y) * ((t : ℝ) : ℂ) + evalR R (insertR l t y) = _
        rw [hLc t, hRc t, realCoeff_evalR_eq_re hL_real x₀, realCoeff_evalR_eq_re hR_real x₀]
        dsimp only [sval, E0]
        push_cast; ring
      have hpg : pgFun (mulOp B p) (insertV l t y) =
          ((sval * t + E0 : ℝ) : ℂ) * pgFun p (insertV l t y) := by
        simp only [pgFun, mulOp_apply, map_mul, insertV, WithLp.ofLp_toLp]
        rw [hBr]; ring
      rw [hpg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hL_eq :
        (fun t : ℝ => (1 / 2 : ℝ) * (|(evalR L (insertV l t y)).re| *
          ‖pgFun p (insertV l t y)‖ ^ 2)) =
        fun t : ℝ => ((1 / 2 : ℝ) * |sval|) * ‖pgFun p (insertV l t y)‖ ^ 2 := by
      funext t
      have h1 : (evalR L (insertV l t y)).re = sval := by
        change (evalR L (insertR l t y)).re = (evalR L x₀).re
        rw [hLc t]
      rw [h1]; ring
    rw [hL_eq, integral_const_mul]
    simp_rw [norm_pgFun_momOp_insertNth, hBpt]
    rw [integral_const_mul, integral_const_mul]
    by_cases hs0 : sval = 0
    · simp only [hs0, abs_zero, mul_zero, zero_mul]
      exact add_nonneg
        (mul_nonneg (by positivity)
          (integral_nonneg fun _ => by dsimp only [Pi.zero_apply]; positivity))
        (mul_nonneg (by positivity)
          (integral_nonneg fun _ => by dsimp only [Pi.zero_apply]; positivity))
    · let d₀ : ℝ := -E0 / sval
      have hfac : ∀ t : ℝ, (sval * t + E0) ^ 2 * ‖pgFun p (insertV l t y)‖ ^ 2 =
          sval ^ 2 * ((t - d₀) * ‖pgFun p (insertV l t y)‖) ^ 2 := fun t => by
        have : sval * t + E0 = sval * (t - d₀) := by
          dsimp [d₀]; field_simp [hs0]; ring
        rw [this]; ring
      simp_rw [hfac]
      have hYint : Integrable fun t : ℝ => ((t - d₀) * ‖pgFun p (insertV l t y)‖) ^ 2 := by
        have hcomp := slice_integrable_pgFun_sq l y ((X l - C (d₀ : ℂ)) * p)
        refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
        have hpg : pgFun ((X l - C (d₀ : ℂ)) * p) (insertV l t y) =
            ((t - d₀ : ℝ) : ℂ) * pgFun p (insertV l t y) := by
          simp only [pgFun, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
            insertV, WithLp.ofLp_toLp, insertR_self]
          push_cast; ring
        dsimp only
        rw [hpg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      have hosc := oneD_shifted_osc_complex (fun t => pgFun p (insertV l t y))
        (slice_contDiff l y p) d₀ (1 / Real.sqrt 2) (|sval| / Real.sqrt 2)
        (slice_integrable_pgFun_sq l y p)
        (by
          have hcomp := slice_integrable_pgFun_sq l y (momOp l p)
          refine hcomp.congr (Filter.Eventually.of_forall fun t =>
            norm_pgFun_momOp_insertNth l y p t))
        hYint (slice_integrable_abs_mul_pgFun_sq l y p d₀)
      have ha2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hb2 : (|sval| / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * sval ^ 2 := by
        rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]; ring
      have hab : (1 / Real.sqrt 2) * (|sval| / Real.sqrt 2) = (1 / 2 : ℝ) * |sval| := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; ring
      rw [ha2, hb2, hab] at hosc
      rw [integral_const_mul]
      linarith
  have hM := integral_mono hL_y (h1_y.add h2_y) hmono
  dsimp only [Pi.add_apply] at hM
  rw [integral_add h1_y h2_y] at hM
  exact hM

/-- **Linear-well slice bound along coordinate `j`**:
`(α² / 32)^{1/3} ‖pgLp p‖² ≤ ½ ‖pgLp (momOp j p)‖² + (|α| / 2) ∫ |x_j + (evalR γ x).re / α| ‖pgFun p x‖²`. -/
private lemma slice_linear_lower_bound {n : ℕ} (j : Fin (n + 1))
    {α : ℝ} (hα : α ≠ 0) {γ : MvPolynomial (Fin (n + 1)) ℂ}
    (hγ_real : RealCoeff γ) (hγ_j : pderiv j γ = 0)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    (α ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) * ‖pgLp p‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖pgLp (momOp j p)‖ ^ 2 +
        (|α| / 2) * ∫ x : Vd (n + 1), |x j + (evalR γ x).re / α| * ‖pgFun p x‖ ^ 2 := by
  let S : MvPolynomial (Fin (n + 1)) ℂ := X j + ((1 / α : ℝ) : ℂ) • γ
  have hLHS_int : Integrable fun x : Vd (n + 1) =>
      |x j + (evalR γ x).re / α| * ‖pgFun p x‖ ^ 2 := by
    have h1 := integrable_pgFun_sq p
    have h2 := integrable_pgFun_sq (S * p)
    have hcont : Continuous fun x : Vd (n + 1) =>
        |x j + (evalR γ x).re / α| * ‖pgFun p x‖ ^ 2 := by
      have hg : Continuous fun x : Vd (n + 1) => (evalR γ x).re :=
        Complex.continuous_re.comp (continuous_polyEval γ)
      exact (continuous_abs.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.add
        (hg.div_const α))).mul ((continuous_pgFun p).norm.pow 2)
    refine (h1.add h2).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hSev : ‖pgFun (S * p) x‖ ^ 2 = (x j + (evalR γ x).re / α) ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hSr : evalR S x = ((x j + (evalR γ x).re / α : ℝ) : ℂ) := by
        simp only [S, evalR, map_add, map_mul, MvPolynomial.eval_X, smul_eq_C_mul, MvPolynomial.eval_C]
        rw [show MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) γ = evalR γ x from rfl,
          realCoeff_evalR_eq_re hγ_real x]
        simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_re]
        ring
      have hpt : pgFun (S * p) x = ((x j + (evalR γ x).re / α : ℝ) : ℂ) * pgFun p x := by
        simp only [pgFun, map_mul]
        rw [show MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) S = evalR S x from rfl, hSr]
        ring
      rw [hpt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ‖pgFun p x‖ ^ 2 := sq_nonneg _
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hnn), hSev]
    have hab : |x j + (evalR γ x).re / α| ≤ 1 + (x j + (evalR γ x).re / α) ^ 2 := by
      have : |x j + (evalR γ x).re / α| ^ 2 = (x j + (evalR γ x).re / α) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|x j + (evalR γ x).re / α| - 1), abs_nonneg (x j + (evalR γ x).re / α)]
    nlinarith
  let μ : ℝ := (α ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)
  let r : ℝ := (2 / |α|) ^ (1 / 3 : ℝ)
  have ha : 0 < |α| := abs_pos.mpr hα
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos (by norm_num) ha) _
  have hr3 : r ^ 3 = 2 / |α| := by
    have h := Real.rpow_inv_natCast_pow (x := 2 / |α|) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
    simpa [r, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using h
  have hμ_eq : μ = 1 / (2 * r ^ 2) := by
    have hμ0 : 0 < μ := Real.rpow_pos_of_pos (by positivity) _
    have hμ3 : μ ^ 3 = α ^ 2 / 32 := by
      have h := Real.rpow_inv_natCast_pow (x := α ^ 2 / 32) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
      simpa [μ, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using h
    have hcube : (2 * μ * r ^ 2) ^ 3 = 1 ^ 3 := by
      calc (2 * μ * r ^ 2) ^ 3 = 8 * μ ^ 3 * (r ^ 3) ^ 2 := by ring
        _ = 8 * (α ^ 2 / 32) * (2 / |α|) ^ 2 := by rw [hμ3, hr3]
        _ = 1 ^ 3 := by rw [div_pow, sq_abs]; field_simp [hα]; ring
    have hne : 2 * μ * r ^ 2 = 1 := by
      have hnonneg : 0 ≤ 2 * μ * r ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * μ * r ^ 2 - 1), hcube]
    field_simp [hr.ne']
    linarith
  have h1r3 : 1 / r ^ 3 = |α| / 2 := by rw [hr3]; field_simp [ha.ne']
  have hL_y := slice_integrable_y j ((integrable_pgFun_sq p).const_mul μ)
  have h1_y := slice_integrable_y j ((integrable_pgFun_sq (momOp j p)).const_mul (1 / 2))
  have h2_y := slice_integrable_y j (hLHS_int.const_mul (|α| / 2))
  change μ * ‖pgLp p‖ ^ 2 ≤ _
  rw [norm_pgLp_sq, norm_pgLp_sq,
    ← integral_const_mul,
    ← integral_const_mul (1 / 2 : ℝ),
    ← integral_const_mul (|α| / 2),
    integral_vd_slice j ((integrable_pgFun_sq p).const_mul μ),
    integral_vd_slice j ((integrable_pgFun_sq (momOp j p)).const_mul (1 / 2)),
    integral_vd_slice j (hLHS_int.const_mul (|α| / 2))]
  have hmono : ∀ y : Fin n → ℝ,
      (∫ s : ℝ, μ * ‖pgFun p (insertV j s y)‖ ^ 2) ≤
      (∫ s : ℝ, (1 / 2 : ℝ) * ‖pgFun (momOp j p) (insertV j s y)‖ ^ 2) +
        (∫ s : ℝ, (|α| / 2) * (|insertV j s y j + (evalR γ (insertV j s y)).re / α| *
          ‖pgFun p (insertV j s y)‖ ^ 2)) := by
    intro y
    let x₀ := insertR j 0 y
    let c₀ : ℝ := -(evalR γ x₀).re / α
    have hγc : ∀ s : ℝ, (evalR γ (insertV j s y)).re = (evalR γ x₀).re := fun s => by
      change (evalR γ (insertR j s y)).re = (evalR γ x₀).re
      simp only [evalR]
      rw [eval_insertNth_eq_of_pderiv_eq_zero hγ_j y s]
    have habs_eq : ∀ s : ℝ, |insertV j s y j + (evalR γ (insertV j s y)).re / α| = |s - c₀| := fun s => by
      have hs : insertV j s y j = s := insertR_self j s y
      rw [hs, hγc s]
      congr 1
      dsimp [c₀]; ring
    simp_rw [habs_eq, norm_pgFun_momOp_insertNth]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hlin := oneD_linear_well_complex (fun s => pgFun p (insertV j s y))
      (slice_contDiff j y p) c₀ r hr
      (slice_integrable_pgFun_sq j y p)
      (by
        have hcomp := slice_integrable_pgFun_sq j y (momOp j p)
        refine hcomp.congr (Filter.Eventually.of_forall fun s => norm_pgFun_momOp_insertNth j y p s))
      (slice_integrable_abs_mul_pgFun_sq j y p c₀)
    have hdiv := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 1 / (2 * r ^ 2))
    have hcoef1 : (1 / (2 * r ^ 2)) * r ^ 2 = (1 / 2 : ℝ) := by
      field_simp [hr.ne']
    have hcoef2 : (1 / (2 * r ^ 2)) * (2 / r) = |α| / 2 := by
      calc (1 / (2 * r ^ 2)) * (2 / r) = 1 / r ^ 3 := by field_simp [hr.ne']
        _ = |α| / 2 := h1r3
    rw [mul_add, ← mul_assoc, hcoef1, ← mul_assoc, hcoef2, ← hμ_eq] at hdiv
    exact hdiv
  have hM := integral_mono hL_y (h1_y.add h2_y) hmono
  dsimp only [Pi.add_apply] at hM
  rw [integral_add h1_y h2_y] at hM
  exact hM

set_option maxHeartbeats 1000000 in
-- unifying coreP / mulOp coercions on L2d (n + 1) requires extra heartbeats
/-- **General bilinear-slice uncertainty lower bound** on `polyGaussCore (d := d)`.
Whenever a real multiplication polynomial `B` has a bilinear cross term `α X_j X_l` (`j ≠ l`,
`α ≠ 0`) with `j, l`-free remainder `(β, γ, δ)`, the two momenta and `B` satisfy
`(α² / 32)^{1/3} ‖x‖² ≤ ½ (‖coreP j x‖² + ‖coreP l x‖² + ‖coreB x‖²)`. -/
theorem bilinear_slice_lower_bound {d : ℕ} (j l : Fin d) (hjl : j ≠ l)
    {α : ℝ} (hα : α ≠ 0) {β γ δ B : MvPolynomial (Fin d) ℂ}
    (hdecomp : B = C (α : ℂ) * X j * X l + β * X j + γ * X l + δ)
    (hβ_real : RealCoeff β) (hγ_real : RealCoeff γ) (hδ_real : RealCoeff δ)
    (hβ_j : pderiv j β = 0) (hβ_l : pderiv l β = 0)
    (hγ_j : pderiv j γ = 0) (hγ_l : pderiv l γ = 0)
    (hδ_j : pderiv j δ = 0) (hδ_l : pderiv l δ = 0)
    (x : polyGaussCore (d := d)) :
    (α ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) * ‖(x : L2d d)‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖coreP j x‖ ^ 2 + ‖coreP l x‖ ^ 2 +
        ‖((coreRepPoly d).op (mulOp B) x : L2d d)‖ ^ 2) := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
      let p := (coreRepPoly (n + 1)).equiv.symm x
      have hx : (x : L2d (n + 1)) = pgLp p := by
        simpa [p] using (coreRepPoly (n + 1)).coe_symm x
      have hPj : coreP j x = pgLp (momOp j p) := by
        simpa [coreP, p] using (coreRepPoly (n + 1)).coe_op (momOp j) x
      have hPl : coreP l x = pgLp (momOp l p) := by
        simpa [coreP, p] using (coreRepPoly (n + 1)).coe_op (momOp l) x
      have hB : (((coreRepPoly (n + 1)).op (mulOp B) x : polyGaussCore (d := n + 1)) : L2d (n + 1)) =
          pgLp (mulOp B p) := by
        simpa [p] using (coreRepPoly (n + 1)).coe_op (mulOp B) x
      rw [hx, hPj, hPl, hB]
      have hosc := slice_osc_lower_bound j l hjl hα hdecomp hβ_real hγ_real hδ_real hβ_l hγ_l hδ_l p
      have hlin := slice_linear_lower_bound j hα hγ_real hγ_j p
      have hsum := add_le_add hosc hlin
      linarith only [hsum]

end SliceBridge

/-! ## 3. Unconditional mass gap for `ymMomContModel` (`L²(ℝ³_k × ℝ^{3 Nc}_A)`) -/

section MomContGap

private lemma double_sum_bilinear_split {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → Fin d) (w : ι → ι → ℝ) (b₀ c₀ : ι) :
    (∑ b : ι, ∑ c : ι, ((w b c : ℝ) : ℂ) • (X (u b) * X (v c))) =
      C ((w b₀ c₀ : ℝ) : ℂ) * X (u b₀) * X (v c₀) +
        (∑ c ∈ Finset.univ.erase c₀, ((w b₀ c : ℝ) : ℂ) • X (v c)) * X (u b₀) +
        (∑ b ∈ Finset.univ.erase b₀, ((w b c₀ : ℝ) : ℂ) • X (u b)) * X (v c₀) +
        ∑ b ∈ Finset.univ.erase b₀, ∑ c ∈ Finset.univ.erase c₀,
          ((w b c : ℝ) : ℂ) • (X (u b) * X (v c)) := by
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun b => ∑ c : ι, ((w b c : ℝ) : ℂ) • (X (u b) * X (v c))) (Finset.mem_univ b₀)]
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun c => ((w b₀ c : ℝ) : ℂ) • (X (u b₀) * X (v c))) (Finset.mem_univ c₀)]
  have hrow : (∑ b ∈ Finset.univ.erase b₀,
      ∑ c : ι, ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ)) =
      (∑ b ∈ Finset.univ.erase b₀,
        ((w b c₀ : ℝ) : ℂ) • (X (u b) * X (v c₀) : MvPolynomial (Fin d) ℂ)) +
        ∑ b ∈ Finset.univ.erase b₀, ∑ c ∈ Finset.univ.erase c₀,
          ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ) := by
    rw [← Finset.sum_add_distrib
      (f := fun b => ((w b c₀ : ℝ) : ℂ) • (X (u b) * X (v c₀) : MvPolynomial (Fin d) ℂ))
      (g := fun b => ∑ c ∈ Finset.univ.erase c₀,
        ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.add_sum_erase (s := Finset.univ)
      (f := fun c => ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ))
      (Finset.mem_univ c₀)]
  rw [hrow]
  simp only [Finset.sum_mul, smul_eq_C_mul]
  have h1 : (∑ c ∈ Finset.univ.erase c₀, C ((w b₀ c : ℝ) : ℂ) * X (v c) * X (u b₀)) =
      ∑ c ∈ Finset.univ.erase c₀, C ((w b₀ c : ℝ) : ℂ) * (X (u b₀) * X (v c)) :=
    Finset.sum_congr rfl fun c _ => by ring
  have h2 : (∑ b ∈ Finset.univ.erase b₀, C ((w b c₀ : ℝ) : ℂ) * X (u b) * X (v c₀)) =
      ∑ b ∈ Finset.univ.erase b₀, C ((w b c₀ : ℝ) : ℂ) * (X (u b) * X (v c₀)) :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  ring

private lemma pderiv_sum_eq_zero {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℂ) (k : Fin d)
    (hf : ∀ i ∈ s, pderiv k (f i) = 0) : pderiv k (∑ i ∈ s, f i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero hf

private lemma pderiv_smul_X_eq_zero {d : ℕ} (c : ℂ) {i k : Fin d} (hik : i ≠ k) :
    pderiv k (c • (X i : MvPolynomial (Fin d) ℂ)) = 0 := by
  simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hik]

private lemma pderiv_smul_X_mul_X_eq_zero {d : ℕ} (c : ℂ) {i j k : Fin d}
    (hik : i ≠ k) (hjk : j ≠ k) :
    pderiv k (c • (X i * X j : MvPolynomial (Fin d) ℂ)) = 0 := by
  simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hik, pderiv_X_of_ne hjk]

private lemma levi2_sum {d : ℕ} (F : Fin 3 → Fin 3 → MvPolynomial (Fin d) ℂ) :
    (∑ j : Fin 3, ∑ l : Fin 3, ((levi 2 j l : ℝ) : ℂ) • F j l) = F 0 1 - F 1 0 := by
  have h00 : ((levi 2 0 0 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h01 : ((levi 2 0 1 : ℝ) : ℂ) = 1 := by norm_num [levi]
  have h02 : ((levi 2 0 2 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h10 : ((levi 2 1 0 : ℝ) : ℂ) = -1 := by norm_num [levi]
  have h11 : ((levi 2 1 1 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h12 : ((levi 2 1 2 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h20 : ((levi 2 2 0 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h21 : ((levi 2 2 1 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h22 : ((levi 2 2 2 : ℝ) : ℂ) = 0 := by norm_num [levi]
  simp only [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22,
    zero_smul, one_smul, neg_smul, zero_add, add_zero, sub_eq_add_neg]

private lemma aCoord_eq_iff (Nc : ℕ) (j l : Fin 3) (b c : Fin Nc) :
    aCoord Nc j b = aCoord Nc l c ↔ j = l ∧ b = c := by
  simp [aCoord]

lemma aCoord_zero_ne_one (Nc : ℕ) (b c : Fin Nc) : aCoord Nc 0 b ≠ aCoord Nc 1 c := by
  rw [ne_eq, aCoord_eq_iff]
  simp

/-- **Bilinear decomposition of the continuous-momentum magnetic commutator form**
`commForm Nc g fabc 2 a` in the two distinct gauge-field coordinates `(A_{0,b}, A_{1,c})`. -/
theorem commForm_bilinear_decomp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a b c : Fin Nc) :
    ∃ (β γ δ : MvPolynomial (Fin (3 + 3 * Nc)) ℂ),
      YangMillsMomCont.commForm Nc g fabc 2 a =
        C (((g / 2) * (fabc a b c - fabc a c b) : ℝ) : ℂ) *
          X (aCoord Nc 0 b) * X (aCoord Nc 1 c) +
          β * X (aCoord Nc 0 b) + γ * X (aCoord Nc 1 c) + δ ∧
      RealCoeff β ∧ RealCoeff γ ∧ RealCoeff δ ∧
      pderiv (aCoord Nc 0 b) β = 0 ∧ pderiv (aCoord Nc 1 c) β = 0 ∧
      pderiv (aCoord Nc 0 b) γ = 0 ∧ pderiv (aCoord Nc 1 c) γ = 0 ∧
      pderiv (aCoord Nc 0 b) δ = 0 ∧ pderiv (aCoord Nc 1 c) δ = 0 := by
  let w : Fin Nc → Fin Nc → ℝ := fun b' c' => (g / 2) * (fabc a b' c' - fabc a c' b')
  let β : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
    ∑ c' ∈ Finset.univ.erase c, ((w b c' : ℝ) : ℂ) • X (aCoord Nc 1 c')
  let γ : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
    ∑ b' ∈ Finset.univ.erase b, ((w b' c : ℝ) : ℂ) • X (aCoord Nc 0 b')
  let δ : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
    ∑ b' ∈ Finset.univ.erase b, ∑ c' ∈ Finset.univ.erase c,
      ((w b' c' : ℝ) : ℂ) • (X (aCoord Nc 0 b') * X (aCoord Nc 1 c'))
  have hcomm : YangMillsMomCont.commForm Nc g fabc 2 a =
      ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((w b' c' : ℝ) : ℂ) •
        (X (aCoord Nc 0 b') * X (aCoord Nc 1 c')) := by
    unfold YangMillsMomCont.commForm
    rw [levi2_sum (fun j l => ∑ b₁ : Fin Nc, ∑ c₁ : Fin Nc,
      ((fabc a b₁ c₁ : ℝ) : ℂ) •
        (X (aCoord Nc j b₁) * X (aCoord Nc l c₁) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ))]
    have hswap :
        (∑ x : Fin Nc, ∑ y : Fin Nc,
          ((fabc a x y : ℝ) : ℂ) •
            (X (aCoord Nc 1 x) * X (aCoord Nc 0 y) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ)) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((fabc a c' b' : ℝ) : ℂ) •
            (X (aCoord Nc 0 b') * X (aCoord Nc 1 c') : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) := by
      rw [Finset.sum_comm (f := fun x y =>
        ((fabc a x y : ℝ) : ℂ) •
          (X (aCoord Nc 1 x) * X (aCoord Nc 0 y) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ))]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_comm (X (aCoord Nc 1 c')) (X (aCoord Nc 0 b'))]
    rw [hswap, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [w, smul_eq_C_mul, Complex.ofReal_mul, Complex.ofReal_sub, map_mul, map_sub]
    ring
  refine ⟨β, γ, δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomm]
    exact double_sum_bilinear_split (fun b' => aCoord Nc 0 b') (fun c' => aCoord Nc 1 c') w b c
  · exact RealCoeff.sum fun c' _ => RealCoeff.smul (realCoeff_X _)
  · exact RealCoeff.sum fun b' _ => RealCoeff.smul (realCoeff_X _)
  · exact RealCoeff.sum fun b' _ => RealCoeff.sum fun c' _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))
  · exact pderiv_sum_eq_zero _ _ _ fun c' _ =>
      pderiv_smul_X_eq_zero _ (aCoord_zero_ne_one Nc b c').symm
  · exact pderiv_sum_eq_zero _ _ _ fun c' hc' =>
      pderiv_smul_X_eq_zero _ fun h => (Finset.mem_erase.mp hc').1
        (((aCoord_eq_iff Nc 1 1 c' c).mp h).2)
  · exact pderiv_sum_eq_zero _ _ _ fun b' hb' =>
      pderiv_smul_X_eq_zero _ fun h => (Finset.mem_erase.mp hb').1
        (((aCoord_eq_iff Nc 0 0 b' b).mp h).2)
  · exact pderiv_sum_eq_zero _ _ _ fun b' _ =>
      pderiv_smul_X_eq_zero _ (aCoord_zero_ne_one Nc b' c)
  · exact pderiv_sum_eq_zero _ _ _ fun b' hb' =>
      pderiv_sum_eq_zero _ _ _ fun c' _ =>
        pderiv_smul_X_mul_X_eq_zero _
          (fun h => (Finset.mem_erase.mp hb').1 (((aCoord_eq_iff Nc 0 0 b' b).mp h).2))
          (aCoord_zero_ne_one Nc b c').symm
  · exact pderiv_sum_eq_zero _ _ _ fun b' _ =>
      pderiv_sum_eq_zero _ _ _ fun c' hc' =>
        pderiv_smul_X_mul_X_eq_zero _
          (aCoord_zero_ne_one Nc b' c)
          (fun h => (Finset.mem_erase.mp hc').1 (((aCoord_eq_iff Nc 1 1 c' c).mp h).2))

/-- The explicit bilinear-slice coercivity gap of `ymMomContModel Nc g fabc`
along the gauge-field slice `(A_{0,b}, A_{1,c})`. -/
def ymMomContGap {Nc : ℕ} (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (a b c : Fin Nc) : ℝ :=
  (((g / 2) * (fabc a b c - fabc a c b)) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)

theorem ymMomContGap_pos {Nc : ℕ} {g : ℝ} (hg : g ≠ 0)
    {fabc : Fin Nc → Fin Nc → Fin Nc → ℝ} {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) : 0 < ymMomContGap g fabc a b c := by
  have h1 : fabc a b c - fabc a c b ≠ 0 := sub_ne_zero.mpr hfabc
  have hα : (g / 2) * (fabc a b c - fabc a c b) ≠ 0 := mul_ne_zero (div_ne_zero hg (by norm_num)) h1
  exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hα) (by norm_num)) _

private noncomputable def ymFactor {d k r : ℕ} (M : Model d k r) :
    Fin k ⊕ Fin r → polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  Sum.elim (fun i => polyGaussCore.subtype.comp ((coreRepPoly d).op (momOp (M.momentum i))))
    (fun j => polyGaussCore.subtype.comp ((coreRepPoly d).op (mulOp (M.form j))))

private theorem ymInner_pair {d k r : ℕ} (M : Model d k r) (x y : polyGaussCore (d := d)) :
    inner ℂ (x : L2d d) (Model.innerHam M y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (ymFactor M i x) (ymFactor M i y) := by
  rw [Model.innerHam, YangMillsNonAbelianEsa.weylPoly, weylOp_apply, inner_smul_right,
    inner_add_right, inner_sum, inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin k) := (coreRepPoly d).symmetricOn_op
    (momOp_polySym (M.momentum i)) x ((coreRepPoly d).op (momOp (M.momentum i)) y)
  have hf (j : Fin r) := (coreRepPoly d).symmetricOn_op
    (mulOp_polySym (M.real_form j)) x ((coreRepPoly d).op (mulOp (M.form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [ymFactor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, Submodule.subtype_apply,
    hpi, hf, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma sum_one_le_univ_eq {α : Type*} [Fintype α]
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (a : α) {A₀ : ℝ} (h0 : f a = A₀) :
    A₀ ≤ ∑ i, f i := by
  subst h0
  exact Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ a)

private lemma sum_two_le_univ_eq {α : Type*} [Fintype α]
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {a b : α} (hab : a ≠ b)
    {A₀ A₁ : ℝ} (h0 : f a = A₀) (h1 : f b = A₁) :
    A₀ + A₁ ≤ ∑ i, f i := by
  classical
  subst h0 h1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := ({a, b} : Finset α))
    (Finset.subset_univ _) (fun i _ _ => hf i) (f := f)
  rwa [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hle

private lemma sum_three_le_univ_eq {α : Type*} [Fintype α]
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {A₀ A₁ A₂ : ℝ} (h0 : f a = A₀) (h1 : f b = A₁) (h2 : f c = A₂) :
    A₀ + A₁ + A₂ ≤ ∑ i, f i := by
  classical
  subst h0 h1 h2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := ({a, b, c} : Finset α))
    (Finset.subset_univ _) (fun i _ _ => hf i) (f := f)
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hle
  linarith [hle]

private lemma half_sum_three_chain {μ x y z w : ℝ}
    (hbi : μ ≤ (1 / 2 : ℝ) * (x + y + z)) (hsub : x + y + z ≤ w) :
    2 * μ ≤ w := by linarith

private lemma half_split_chain {μ x y z S1 S2 : ℝ}
    (hbi : μ ≤ (1 / 2 : ℝ) * (x + y + z)) (h12 : x + y ≤ S1) (h3 : z ≤ S2) :
    μ ≤ (1 / 2 : ℝ) * S1 + (1 / 2 : ℝ) * S2 := by linarith

set_option maxHeartbeats 2000000 in
-- L2d (3 + 3 * Nc) norm unification for ymFactor and formOf exceeds default heartbeats
private lemma ymMomCont_factor_norm (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 3 + 3 * Nc)) :
    2 * ymMomContGap g fabc a b c * ‖(ψ : L2d (3 + 3 * Nc))‖ ^ 2 ≤
      ∑ i, ‖ymFactor (ymMomContModel Nc g fabc) i ψ‖ ^ 2 := by
  obtain ⟨β, γ, δ, hdec, hβr, hγr, hδr, hβj, hβl, hγj, hγl, hδj, hδl⟩ :=
    commForm_bilinear_decomp Nc g fabc a b c
  have hα : (g / 2) * (fabc a b c - fabc a c b) ≠ 0 :=
    mul_ne_zero (div_ne_zero hg (by norm_num)) (sub_ne_zero.mpr hfabc)
  have hbi := bilinear_slice_lower_bound (aCoord Nc 0 b) (aCoord Nc 1 c)
    (aCoord_zero_ne_one Nc b c) hα hdec hβr hγr hδr hβj hβl hγj hγl hδj hδl ψ
  let i0 : Fin (3 * Nc) ⊕ Fin (3 * Nc + 3 * Nc) := Sum.inl (finProdFinEquiv (0, b))
  let i1 : Fin (3 * Nc) ⊕ Fin (3 * Nc + 3 * Nc) := Sum.inl (finProdFinEquiv (1, c))
  let i2 : Fin (3 * Nc) ⊕ Fin (3 * Nc + 3 * Nc) :=
    Sum.inr (finSumFinEquiv (Sum.inr (finProdFinEquiv (2, a))))
  have h01 : i0 ≠ i1 := by
    intro h
    have h' := Sum.inl.inj h
    have h'' := finProdFinEquiv.injective h'
    have hfst : (0 : Fin 3) = (1 : Fin 3) := congrArg Prod.fst h''
    simp at hfst
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  have hf0 : ymFactor (ymMomContModel Nc g fabc) i0 ψ = coreP (aCoord Nc 0 b) ψ := by
    change ((coreRepPoly (3 + 3 * Nc)).op (momOp (aCoord Nc
      (finProdFinEquiv.symm (finProdFinEquiv (0, b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (0, b))).2)) ψ : L2d (3 + 3 * Nc)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hf1 : ymFactor (ymMomContModel Nc g fabc) i1 ψ = coreP (aCoord Nc 1 c) ψ := by
    change ((coreRepPoly (3 + 3 * Nc)).op (momOp (aCoord Nc
      (finProdFinEquiv.symm (finProdFinEquiv (1, c))).1
      (finProdFinEquiv.symm (finProdFinEquiv (1, c))).2)) ψ : L2d (3 + 3 * Nc)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hf2 : ymFactor (ymMomContModel Nc g fabc) i2 ψ =
      ((coreRepPoly (3 + 3 * Nc)).op (mulOp (YangMillsMomCont.commForm Nc g fabc 2 a)) ψ :
        L2d (3 + 3 * Nc)) := by
    change ((coreRepPoly (3 + 3 * Nc)).op (mulOp (formOf Nc g fabc
      (finSumFinEquiv (Sum.inr (finProdFinEquiv (2, a)))))) ψ : L2d (3 + 3 * Nc)) = _
    dsimp only [formOf]
    rw [Equiv.symm_apply_apply]
    dsimp only
    rw [Equiv.symm_apply_apply]
  have hsub := sum_three_le_univ_eq
    (fun i => ‖ymFactor (ymMomContModel Nc g fabc) i ψ‖ ^ 2)
    (fun _ => sq_nonneg _) h01 h02 h12
    (congrArg (fun v : L2d (3 + 3 * Nc) => ‖v‖ ^ 2) hf0)
    (congrArg (fun v : L2d (3 + 3 * Nc) => ‖v‖ ^ 2) hf1)
    (congrArg (fun v : L2d (3 + 3 * Nc) => ‖v‖ ^ 2) hf2)
  have hres := half_sum_three_chain hbi hsub
  simpa only [ymMomContGap, mul_assoc] using hres

set_option maxHeartbeats 1000000 in
-- L2d (3 + 3 * Nc) inner product normalization requires extra heartbeats
/-- **Unconditional continuous-momentum inner form gap** for `ymMomContModel`. -/
theorem ymMomCont_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 3 + 3 * Nc)) :
    ymMomContGap g fabc a b c * ‖(ψ : L2d (3 + 3 * Nc))‖ ^ 2 ≤
      quadForm (ymMomContModel Nc g fabc).innerHam ψ := by
  have hfac := ymMomCont_factor_norm Nc hg fabc hfabc ψ
  change ymMomContGap g fabc a b c * ‖(ψ : L2d (3 + 3 * Nc))‖ ^ 2 ≤
    (inner ℂ (ψ : L2d (3 + 3 * Nc)) ((ymMomContModel Nc g fabc).innerHam ψ)).re
  rw [ymInner_pair (ymMomContModel Nc g fabc) ψ ψ,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
  have hnorm : ∑ i, (inner ℂ (ymFactor (ymMomContModel Nc g fabc) i ψ)
      (ymFactor (ymMomContModel Nc g fabc) i ψ)).re =
      ∑ i, ‖ymFactor (ymMomContModel Nc g fabc) i ψ‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hnorm]
  linarith only [hfac]

private theorem floor_on_closure {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (hd : Dense (D : Set F)) (hs : SymmetricOn D T)
    (m : ℝ) (hm : ∀ ψ : D, m * ‖(ψ : F)‖ ^ 2 ≤ (inner ℂ (ψ : F) (T ψ)).re)
    (x : clDom T) : m * ‖(x : F)‖ ^ 2 ≤ (inner ℂ (x : F) (clExt T hd hs x)).re := by
  let S : Set (F × F) := {p | m * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re}
  have hl : Continuous (fun p : F × F => m * ‖p.1‖ ^ 2) :=
    continuous_const.mul (continuous_fst.norm.pow 2)
  have hr : Continuous (fun p : F × F => (inner ℂ p.1 p.2).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hclosed : IsClosed S := isClosed_le hl hr
  have hsub : (opGraph T : Set _) ⊆ S := by
    rintro _ ⟨ψ, rfl⟩
    exact hm ψ
  have hgraph : ((x : F), clFun T x) ∈ closure (opGraph T : Set _) := clFun_spec T x
  exact (closure_minimal hsub hclosed) hgraph

/-- **The continuous-momentum form gap passes to the closed Friedrichs operator domain.** -/
theorem ymMomCont_closure_floor (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (x : clDom (ymMomContModel Nc g fabc).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 + 3 * Nc))‖ ^ 2 ≤
      quadForm (clExt (ymMomContModel Nc g fabc).innerHam polyGaussCore_dense
        (ymMomContModel Nc g fabc).symmetric) x :=
  floor_on_closure (ymMomContModel Nc g fabc).innerHam polyGaussCore_dense
    (ymMomContModel Nc g fabc).symmetric (ymMomContGap g fabc a b c)
    (ymMomCont_inner_gap Nc hg fabc hfabc) x

/-- **Unconditional continuous-momentum outer bosonic Fock gap** above `Ω_out`. -/
theorem ymMomCont_outer_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace (3 + 3 * Nc)) polyGaussCore)
    (hx0 : (x : FockStatistics.hbosonicFock (L2dSpace (3 + 3 * Nc))) 0 = 0) :
    ymMomContGap g fabc a b c *
        ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 + 3 * Nc)))‖ ^ 2 ≤
      quadForm (ymMomContModel Nc g fabc).outerHam x :=
  Model.outer_gap_of_sector_gap (ymMomContModel Nc g fabc)
    (ymMomContGap_pos hg hfabc).le
    (Model.sector_gap (ymMomContModel Nc g fabc) (ymMomCont_factor_norm Nc hg fabc hfabc)) x hx0

/-- **Unconditional continuous-momentum outer form bound off the vacuum sector.** -/
theorem ymMomCont_outer_gap_sub (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace (3 + 3 * Nc)) polyGaussCore) :
    ymMomContGap g fabc a b c *
        (‖(x : FockStatistics.hbosonicFock (L2dSpace (3 + 3 * Nc)))‖ ^ 2 -
          ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 + 3 * Nc))) 0‖ ^ 2) ≤
      quadForm (ymMomContModel Nc g fabc).outerHam x :=
  Model.outer_gap_of_sector_gap_sub (ymMomContModel Nc g fabc)
    (ymMomContGap_pos hg hfabc).le
    (Model.sector_gap (ymMomContModel Nc g fabc) (ymMomCont_factor_norm Nc hg fabc hfabc)) x

private lemma su2_gap_eq (g : ℝ) :
    ymMomContGap g su2Fabc 2 0 1 = (g ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) := by
  have hdiff : su2Fabc 2 0 1 - su2Fabc 2 1 0 = 2 := by
    simp [su2Fabc]; norm_num [levi]
  simp only [ymMomContGap, hdiff]
  congr 1; ring

private lemma su2_fabc_ne : su2Fabc 2 0 1 ≠ su2Fabc 2 1 0 := by
  simp [su2Fabc]; norm_num [levi]

/-- **Concrete `SU(2)` continuous-momentum inner gap:** `μ = (g² / 32)^{1/3} > 0` for `g ≠ 0`. -/
theorem su2MomCont_inner_gap {g : ℝ} (hg : g ≠ 0) (ψ : polyGaussCore (d := 12)) :
    (g ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) * ‖(ψ : L2d 12)‖ ^ 2 ≤
      quadForm (su2MomContModel g).innerHam ψ := by
  rw [← su2_gap_eq g]
  exact ymMomCont_inner_gap 3 hg su2Fabc su2_fabc_ne ψ

/-- **Concrete `SU(2)` continuous-momentum closure floor.** -/
theorem su2MomCont_closure_floor {g : ℝ} (hg : g ≠ 0)
    (x : clDom (su2MomContModel g).innerHam) :
    (g ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) * ‖(x : L2d 12)‖ ^ 2 ≤
      quadForm (clExt (su2MomContModel g).innerHam polyGaussCore_dense
        (su2MomContModel g).symmetric) x := by
  rw [← su2_gap_eq g]
  exact ymMomCont_closure_floor 3 hg su2Fabc su2_fabc_ne x

/-- **Concrete `SU(2)` continuous-momentum outer Fock gap** (`μ = (g² / 32)^{1/3} > 0`). -/
theorem su2MomCont_outer_gap {g : ℝ} (hg : g ≠ 0)
    (x : FockStatistics.hbosonicFockDom (L2dSpace 12) polyGaussCore)
    (hx0 : (x : FockStatistics.hbosonicFock (L2dSpace 12)) 0 = 0) :
    (g ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) *
        ‖(x : FockStatistics.hbosonicFock (L2dSpace 12))‖ ^ 2 ≤
      quadForm (su2MomContModel g).outerHam x := by
  rw [← su2_gap_eq g]
  exact ymMomCont_outer_gap 3 hg su2Fabc su2_fabc_ne x hx0

/-- **Concrete `SU(3)` continuous-momentum inner gap** for asymmetric `fabc`. -/
theorem su3MomCont_inner_gap {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a b c : Fin 8}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 27)) :
    ymMomContGap g fabc a b c * ‖(ψ : L2d 27)‖ ^ 2 ≤
      quadForm (su3MomContModel g fabc).innerHam ψ :=
  ymMomCont_inner_gap 8 hg fabc hfabc ψ

/-- **Concrete `SU(3)` continuous-momentum outer Fock gap** for asymmetric `fabc`. -/
theorem su3MomCont_outer_gap {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a b c : Fin 8}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace 27) polyGaussCore)
    (hx0 : (x : FockStatistics.hbosonicFock (L2dSpace 27)) 0 = 0) :
    ymMomContGap g fabc a b c *
        ‖(x : FockStatistics.hbosonicFock (L2dSpace 27))‖ ^ 2 ≤
      quadForm (su3MomContModel g fabc).outerHam x :=
  ymMomCont_outer_gap 8 hg fabc hfabc x hx0

end MomContGap

/-! ## 4. Unconditional `99`-coordinate `ymHamiltonian` mass gap (closing `Y2`) -/

section RealJetGap

private lemma idxA_eq_iff (j l : Fin 3) (b c : Fin 8) :
    idxA j b = idxA l c ↔ j = l ∧ b = c := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [idxA] at hv
    have hb := b.isLt
    have hc := c.isLt
    refine ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma idxA_zero_ne_one (b c : Fin 8) : idxA 0 b ≠ idxA 1 c := by
  rw [ne_eq, idxA_eq_iff]
  simp

private lemma idxA_ne_idxD (j : Fin 3) (b : Fin 8) (j' k' : Fin 3) (a' : Fin 8) :
    idxA j b ≠ idxD j' k' a' := by
  intro h
  have hv := congrArg Fin.val h
  simp only [idxA, idxD] at hv
  omega

/-- **Bilinear decomposition of `magPoly fabc 2 a`** in `(A_{0,b}, A_{1,c})`. -/
theorem magPoly_bilinear_decomp (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a b c : Fin 8) :
    ∃ (β γ δ : MvPolynomial (Fin 99) ℂ),
      magPoly fabc 2 a =
        C ((fabc a b c - fabc a c b : ℝ) : ℂ) * X (idxA 0 b) * X (idxA 1 c) +
          β * X (idxA 0 b) + γ * X (idxA 1 c) + δ ∧
      RealCoeff β ∧ RealCoeff γ ∧ RealCoeff δ ∧
      pderiv (idxA 0 b) β = 0 ∧ pderiv (idxA 1 c) β = 0 ∧
      pderiv (idxA 0 b) γ = 0 ∧ pderiv (idxA 1 c) γ = 0 ∧
      pderiv (idxA 0 b) δ = 0 ∧ pderiv (idxA 1 c) δ = 0 := by
  let w : Fin 8 → Fin 8 → ℝ := fun b' c' => fabc a b' c' - fabc a c' b'
  let β : MvPolynomial (Fin 99) ℂ :=
    ∑ c' ∈ Finset.univ.erase c, ((w b c' : ℝ) : ℂ) • X (idxA 1 c')
  let γ : MvPolynomial (Fin 99) ℂ :=
    ∑ b' ∈ Finset.univ.erase b, ((w b' c : ℝ) : ℂ) • X (idxA 0 b')
  let δ : MvPolynomial (Fin 99) ℂ :=
    (X (idxD 0 1 a) - X (idxD 1 0 a)) +
      ∑ b' ∈ Finset.univ.erase b, ∑ c' ∈ Finset.univ.erase c,
        ((w b' c' : ℝ) : ℂ) • (X (idxA 0 b') * X (idxA 1 c'))
  have hmag : magPoly fabc 2 a =
      (X (idxD 0 1 a) - X (idxD 1 0 a)) +
        ∑ b' : Fin 8, ∑ c' : Fin 8, ((w b' c' : ℝ) : ℂ) • (X (idxA 0 b') * X (idxA 1 c')) := by
    unfold magPoly
    rw [levi2_sum (fun j k => (X (idxD j k a) + ∑ b : Fin 8, ∑ c : Fin 8,
      ((fabc a b c : ℝ) : ℂ) • (X (idxA j b) * X (idxA k c)) : MvPolynomial (Fin 99) ℂ))]
    have hswap :
        (∑ x : Fin 8, ∑ y : Fin 8,
          ((fabc a x y : ℝ) : ℂ) • (X (idxA 1 x) * X (idxA 0 y) : MvPolynomial (Fin 99) ℂ)) =
        ∑ b' : Fin 8, ∑ c' : Fin 8,
          ((fabc a c' b' : ℝ) : ℂ) • (X (idxA 0 b') * X (idxA 1 c') : MvPolynomial (Fin 99) ℂ) := by
      rw [Finset.sum_comm (f := fun x y =>
        ((fabc a x y : ℝ) : ℂ) • (X (idxA 1 x) * X (idxA 0 y) : MvPolynomial (Fin 99) ℂ))]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_comm (X (idxA 1 c')) (X (idxA 0 b'))]
    have hsubsum :
        (∑ b' : Fin 8, ∑ c' : Fin 8,
          ((fabc a b' c' : ℝ) : ℂ) • (X (idxA 0 b') * X (idxA 1 c') : MvPolynomial (Fin 99) ℂ)) -
          (∑ b' : Fin 8, ∑ c' : Fin 8,
            ((fabc a c' b' : ℝ) : ℂ) • (X (idxA 0 b') * X (idxA 1 c') : MvPolynomial (Fin 99) ℂ)) =
        ∑ b' : Fin 8, ∑ c' : Fin 8,
          ((w b' c' : ℝ) : ℂ) • (X (idxA 0 b') * X (idxA 1 c') : MvPolynomial (Fin 99) ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [w, smul_eq_C_mul, Complex.ofReal_sub, map_sub]
      ring
    rw [hswap, ← hsubsum]
    ring
  refine ⟨β, γ, δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmag, double_sum_bilinear_split (fun b' => idxA 0 b') (fun c' => idxA 1 c') w b c]
    dsimp [β, γ, δ, w]
    ring
  · exact RealCoeff.sum fun c' _ => RealCoeff.smul (realCoeff_X _)
  · exact RealCoeff.sum fun b' _ => RealCoeff.smul (realCoeff_X _)
  · have hsub : RealCoeff (X (idxD 0 1 a) - X (idxD 1 0 a)) := by
      rw [sub_eq_add_neg]
      exact (realCoeff_X _).add (by
        rw [show -(X (idxD 1 0 a) : MvPolynomial (Fin 99) ℂ) = ((-1 : ℝ) : ℂ) • X (idxD 1 0 a) by
          simp]
        exact RealCoeff.smul (realCoeff_X _))
    exact hsub.add (RealCoeff.sum fun b' _ => RealCoeff.sum fun c' _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _)))
  · exact pderiv_sum_eq_zero _ _ _ fun c' _ =>
      pderiv_smul_X_eq_zero _ (idxA_zero_ne_one b c').symm
  · exact pderiv_sum_eq_zero _ _ _ fun c' hc' =>
      pderiv_smul_X_eq_zero _ fun h => (Finset.mem_erase.mp hc').1
        (((idxA_eq_iff 1 1 c' c).mp h).2)
  · exact pderiv_sum_eq_zero _ _ _ fun b' hb' =>
      pderiv_smul_X_eq_zero _ fun h => (Finset.mem_erase.mp hb').1
        (((idxA_eq_iff 0 0 b' b).mp h).2)
  · exact pderiv_sum_eq_zero _ _ _ fun b' _ =>
      pderiv_smul_X_eq_zero _ (idxA_zero_ne_one b' c)
  · rw [map_add, map_sub, pderiv_X_of_ne (idxA_ne_idxD 0 b 0 1 a).symm,
      pderiv_X_of_ne (idxA_ne_idxD 0 b 1 0 a).symm, sub_self, zero_add]
    exact pderiv_sum_eq_zero _ _ _ fun b' hb' =>
      pderiv_sum_eq_zero _ _ _ fun c' _ =>
        pderiv_smul_X_mul_X_eq_zero _
          (fun h => (Finset.mem_erase.mp hb').1 (((idxA_eq_iff 0 0 b' b).mp h).2))
          (idxA_zero_ne_one b c').symm
  · rw [map_add, map_sub, pderiv_X_of_ne (idxA_ne_idxD 1 c 0 1 a).symm,
      pderiv_X_of_ne (idxA_ne_idxD 1 c 1 0 a).symm, sub_self, zero_add]
    exact pderiv_sum_eq_zero _ _ _ fun b' _ =>
      pderiv_sum_eq_zero _ _ _ fun c' hc' =>
        pderiv_smul_X_mul_X_eq_zero _
          (idxA_zero_ne_one b' c)
          (fun h => (Finset.mem_erase.mp hc').1 (((idxA_eq_iff 1 1 c' c).mp h).2))

/-- **Unconditional `99`-coordinate one-particle form gap** (`Y2` on `polyGaussCore (d := 99)`)
whenever `fabc a b c ≠ fabc a c b`: `μ = ((fabc a b c - fabc a c b)² / 32)^{1/3} > 0`. -/
theorem ymHamiltonian_inner_gap (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a b c : Fin 8}
    (hfabc : fabc a b c ≠ fabc a c b) :
    HasOneParticleFormGapPoly fabc (((fabc a b c - fabc a c b) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)) := by
  intro x
  obtain ⟨β, γ, δ, hdec, hβr, hγr, hδr, hβj, hβl, hγj, hγl, hδj, hδl⟩ :=
    magPoly_bilinear_decomp fabc a b c
  have hα : fabc a b c - fabc a c b ≠ 0 := sub_ne_zero.mpr hfabc
  have hbi := bilinear_slice_lower_bound (idxA 0 b) (idxA 1 c)
    (idxA_zero_ne_one b c) hα hdec hβr hγr hδr hβj hβl hγj hγl hδj hδl x
  let m0 : Fin 24 := ⟨b.val, by omega⟩
  let m1 : Fin 24 := ⟨8 + c.val, by omega⟩
  let mB : Fin 24 := ⟨16 + a.val, by omega⟩
  have hm01 : m0 ≠ m1 := by
    intro h; have := congrArg Fin.val h; simp [m0, m1] at this; omega
  have hp0 : ((piOps (coreRepPoly 99) m0 x : polyGaussCore (d := 99)) : L2d 99) =
      coreP (idxA 0 b) x := by
    have hd1 : decodeSpace m0 = 0 := by ext; simp [decodeSpace, m0]
    have hd2 : decodeColor m0 = b := by ext; simp [decodeColor, m0]
    simp [piOps, coreP, hd1, hd2]
  have hp1 : ((piOps (coreRepPoly 99) m1 x : polyGaussCore (d := 99)) : L2d 99) =
      coreP (idxA 1 c) x := by
    have hd1 : decodeSpace m1 = 1 := by ext; simp [decodeSpace, m1]
    have hd2 : decodeColor m1 = c := by ext; simp [decodeColor, m1]
    simp [piOps, coreP, hd1, hd2]
  have hB : ((magOps (coreRepPoly 99) fabc mB x : polyGaussCore (d := 99)) : L2d 99) =
      ((coreRepPoly 99).op (mulOp (magPoly fabc 2 a)) x : L2d 99) := by
    have ha := a.isLt
    have hd1 : decodeSpace mB = 2 := by ext; simp [decodeSpace, mB]; omega
    have hd2 : decodeColor mB = a := by ext; simp [decodeColor, mB]; omega
    simp [magOps, hd1, hd2]
  have hpisum := sum_two_le_univ_eq
    (fun m : Fin 24 => ‖((piOps (coreRepPoly 99) m x : polyGaussCore (d := 99)) : L2d 99)‖ ^ 2)
    (fun _ => sq_nonneg _) hm01
    (congrArg (fun v : L2d 99 => ‖v‖ ^ 2) hp0)
    (congrArg (fun v : L2d 99 => ‖v‖ ^ 2) hp1)
  have hmagsum := sum_one_le_univ_eq
    (fun m : Fin 24 => ‖((magOps (coreRepPoly 99) fabc m x : polyGaussCore (d := 99)) : L2d 99)‖ ^ 2)
    (fun _ => sq_nonneg _) mB
    (congrArg (fun v : L2d 99 => ‖v‖ ^ 2) hB)
  rw [ymHamiltonian_quadForm (coreRepPoly 99) fabc x]
  exact half_split_chain hbi hpisum hmagsum

/-- **Positivity of the canonical `99`-coordinate Ritz bottom** (`Y2` closed) for every
asymmetric structure-constant tensor. -/
theorem ym_ritzInf_pos (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hnsym : ∃ a b c : Fin 8, fabc a b c ≠ fabc a c b) :
    0 < ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) := by
  obtain ⟨a, b, c, hfabc⟩ := hnsym
  have hpos : 0 < (((fabc a b c - fabc a c b) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hfabc)) (by norm_num)) _
  exact (exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos fabc).mp
    ⟨_, hpos, ymHamiltonian_inner_gap fabc hfabc⟩

/-- **Exact dichotomy for the `99`-coordinate Ritz bottom (`Y2`):**
`0 < ritzInf H₁` holds on `polyGaussCore (d := 99)` if and only if `fabc` is not symmetric
in its last two colour arguments. -/
theorem ym_ritzInf_pos_iff_not_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    0 < ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) ↔
      ∃ a b c : Fin 8, fabc a b c ≠ fabc a c b := by
  constructor
  · intro hpos
    by_contra hsym
    push_neg at hsym
    have h0 := ritzInf_eq_zero_of_symm fabc hsym
    linarith
  · exact ym_ritzInf_pos fabc

/-- **Unconditional nested-Fock Yang–Mills mass gap and spectral PVM void** on `L²(ℝ⁹⁹)` and
its bosonic Fock space above the empty outer vacuum `Ω_out`. -/
theorem ym_fock_mass_gap_unconditional (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a b c : Fin 8} (hfabc : fabc a b c ≠ fabc a c b) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension (dGammaOp (ymFockCol e fabc)) A) ∧
      dGamma (ymFockCol e fabc) vac = 0 ∧
      (∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re) ∧
      (ymInnerPvm fabc).p
        (Set.Ioo 0 (((fabc a b c - fabc a c b) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ))) = 0 := by
  have hmu : 0 < (((fabc a b c - fabc a c b) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hfabc)) (by norm_num)) _
  have hpoly := ymHamiltonian_inner_gap fabc hfabc
  have hgap : ∀ x : finiteModeDomain (coreBasis e),
      (((fabc a b c - fabc a c b) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)) * ‖(x : L2d 99)‖ ^ 2 ≤
        quadForm (ymHamiltonian (coreRepBasis e) fabc) x :=
    (hasOneParticleFormGap_iff_poly e fabc).mpr hpoly
  obtain ⟨hfr, hvac, hpos⟩ := ym_fock_mass_gap_of_one_particle_form_gap e fabc hmu hgap
  exact ⟨hfr, hvac, hpos, ymInnerPvm_Ioo_zero_gap_eq_zero fabc hmu hpoly⟩

end RealJetGap

end

end BookProof.YangMillsMomContGap
