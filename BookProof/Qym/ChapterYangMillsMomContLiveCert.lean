import BookProof.Qym.ChapterYangMillsMomContDynamic
import BookProof.Phi4.ChapterScalarLiveCert

/-!
# Continuous-momentum Taylor–Duhamel return interface (`Y16d` interface part)

This module ports the generic Taylor–Duhamel return-probability interface from
`ChapterYangMillsDynamicLiveCert` to the continuous-momentum model
`ymMomContModel`.  It proves the conditional CRT enclosure theorem for any
self-adjoint extension of `ymMomContModel.innerHam`.  The concrete live matrix
certificate data themselves remain to be exported from Rust.
-/

namespace BookProof.YangMillsMomContLiveCert

open BookProof.Phi4 BookProof.Phi4.Model
open BookProof.YangMillsMomCont BookProof.YangMillsMomContDynamic
open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open BookProof.ChapterStoneResolvent BookProof.StoneBridge BookProof.EsaClosure
open BookProof.YangMillsNonAbelianEsa BookProof.HermiteProductCore BookProof.FarisLavine
open scoped InnerProductSpace
open intervalIntegral Complex

noncomputable section

/-- **Generic Taylor–Duhamel return-probability bound with CRT quantization**:
for a real-symmetric seed of norm at most `1`, a curve `w` in `T.domain`, and a
polynomial approximation `p_d`, the CRT-quantized amplitude matches the exact
amplitude and the return probability stays within the Duhamel error. -/
theorem model_taylor_duhamel_return_bound {d km r : ℕ} (M : Model d km r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {kc : ℕ} (sys : CrtSystem kc)
    (ψ : L2d d) (hψ : conjL2 d ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d d}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d d) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖w s - p_d s‖ ≤ rem)
    (q_re q_im : ℚ) (K : ℕ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, T.stoneU t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 d (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * (η_duh + rem) + (η_duh + rem) ^ 2 := by
  intro a_exact a_crt η_duh
  have hcrt_eq : a_crt = ⟪ψ, p_d t⟫_ℂ := by
    apply Complex.ext
    · simp only [a_crt, crtQuantComplex, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im,
        mul_one, sub_zero, add_zero]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψ, p_d t⟫_ℂ).re) = q_re := by
        rw [hre_eq]
        exact dyadic_crt_exact_recovery sys K q_re hre_dvd
          (by simpa [hre_eq] using hre_range)
      rw [hq, ← hre_eq]
    · simp only [a_crt, crtQuantComplex, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
        mul_zero, add_zero, zero_add]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψ, p_d t⟫_ℂ).im) = q_im := by
        rw [him_eq]
        exact dyadic_crt_exact_recovery sys K q_im him_dvd
          (by simpa [him_eq] using him_range)
      rw [hq, ← him_eq]
  refine ⟨hcrt_eq, ?_⟩
  have ht_mem : t ∈ Set.uIcc 0 t := Set.right_mem_uIcc
  have hduh : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    have hst := model_duhamel_signed_amplitude_bound M T hext hψ ht
      hw_dom hw_deriv hr_eq hr_cont
    simpa only [a_exact, η_duh] using hst
  have hinner_rem : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm (hrem t ht_mem) (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
      (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by abel
  have hamp_raw : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ η_duh + rem := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hduh hinner_rem)
  have hamp : ‖a_exact - a_crt‖ ≤ η_duh + rem := by rwa [hcrt_eq]
  have ha_le : ‖a_exact‖ ≤ 1 := by
    calc ‖a_exact‖ = ‖⟪ψ, T.stoneU t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖T.stoneU t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by
          rw [T.norm_stoneU_apply]
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (a := a_exact) (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_duh + rem := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_duh + rem) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith

/-- Continuous-momentum form of the Taylor–Duhamel return-probability bound,
for any self-adjoint extension of `ymMomContModel.innerHam`. -/
theorem ymMomCont_taylor_duhamel_return_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    {kc : ℕ} (sys : CrtSystem kc)
    (ψ : L2d (3 + 3 * Nc)) (hψ : conjL2 (3 + 3 * Nc) ψ = ψ)
    (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d (3 + 3 * Nc)}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d (3 + 3 * Nc)) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖w s - p_d s‖ ≤ rem)
    (q_re q_im : ℚ) (K : ℕ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, T.stoneU t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 (3 + 3 * Nc) (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * (η_duh + rem) + (η_duh + rem) ^ 2 := by
  exact model_taylor_duhamel_return_bound (M := ymMomContModel Nc g fabc) T hext
    sys ψ hψ hnorm ht hw_dom hw_deriv hr_eq hr_cont p_d rem hrem q_re q_im K
    hre_eq him_eq hre_dvd him_dvd hre_range him_range

/-- **Generic two-seed transition-amplitude Duhamel bound**: for a real-symmetric
final seed `ψf`, two approximate forward paths `wi` and `wf`, the exact transition
amplitude is bounded by initial leakage, the coherent overlap against
`conjL2 d (wf (t - s))`, and the two residual-error terms. -/
theorem model_duhamel_transition_amplitude_bound {d km r : ℕ} (M : Model d km r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {ψi ψf : L2d d} (hψf : conjL2 d ψf = ψf)
    {t : ℝ} (ht : 0 ≤ t) {wi wi' ri : ℝ → L2d d}
    (hwi_dom : ∀ s ∈ Set.uIcc 0 t, wi s ∈ T.domain)
    (hwi_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wi (wi' s) s)
    (hri_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      ri s = wi' s + Complex.I • T.op ⟨wi s, hwi_dom s hs⟩)
    (hri_cont : ContinuousOn ri (Set.uIcc 0 t))
    {wf wf' rf : ℝ → L2d d}
    (hwf_dom : ∀ s ∈ Set.uIcc 0 t, wf s ∈ T.domain)
    (hwf_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wf (wf' s) s)
    (hrf_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      rf s = wf' s + Complex.I • T.op ⟨wf s, hwf_dom s hs⟩)
    (hrf_cont : ContinuousOn rf (Set.uIcc 0 t)) :
    ‖⟪ψf, T.stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ‖ ≤
      ‖ψi - wi 0‖ * ‖ψf‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 d (wf (t - s)), ri s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ := by
  have hwi_cont : ContinuousOn wi (Set.uIcc 0 t) := fun s hs =>
    (hwi_deriv s hs).continuousAt.continuousWithinAt
  have hwf_cont : ContinuousOn wf (Set.uIcc 0 t) := fun s hs =>
    (hwf_deriv s hs).continuousAt.continuousWithinAt
  have hid := duhamel_inner_eq_all T ht hwi_dom hwi_deriv hri_eq hri_cont ψf
  have hsplit_lhs : ⟪ψf, T.stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ =
      ⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ - (⟪ψf, wi t - T.stoneU t (wi 0)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit_lhs, hid]
  have hsub_icc : ∀ {s : ℝ}, s ∈ Set.uIcc 0 t →
      Set.uIcc 0 (t - s) ⊆ Set.uIcc 0 t := by
    intro s hs u hu
    rw [Set.uIcc_of_le ht] at hs ⊢
    rw [Set.uIcc_of_le (by linarith [hs.1, hs.2])] at hu
    exact ⟨hu.1, by linarith [hu.2, hs.1]⟩
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 d (wf (t - s)), ri s⟫_ℂ
  let f2 : ℝ → ℂ := fun s =>
    ⟪conjL2 d (T.stoneU (t - s) ψf - wf (t - s)), ri s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hwf_rev_cont : ContinuousOn (fun s => wf (t - s)) (Set.uIcc 0 t) :=
    hwf_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM d).continuous.comp_continuousOn hwf_rev_cont).inner hri_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψf) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψf).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM d).continuous.comp_continuousOn
      (hU_rev_cont.sub hwf_rev_cont)).inner hri_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ) = fun s => f1 s + f2 s := by
    funext s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, model_inner_time_reversal_seed M T hext hψf (t - s)]
    have hdecomp : T.stoneU (t - s) ψf = wf (t - s) +
        (T.stoneU (t - s) ψf - wf (t - s)) := by abel
    conv_lhs => rw [hdecomp, conjL2_add, inner_add_left]
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + ∫ s in (0 : ℝ)..t, f2 s := by
    rw [hfun_eq, intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      ∫ s in (0 : ℝ)..t,
        (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ := by
    let g : ℝ → ℝ := fun s =>
      (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖
    have hI_cont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, ‖rf u‖) (Set.uIcc 0 t) :=
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        (ContinuousOn.norm hrf_cont).integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn (fun s => ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) (Set.uIcc 0 t) :=
        hI_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
      exact (continuousOn_const.add hcI).mul (ContinuousOn.norm hri_cont)
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s hs => ?_) hg_cont.intervalIntegrable
    have hts_nonneg : 0 ≤ t - s := by linarith [hs.2]
    have hs_u : s ∈ Set.uIcc 0 t := Set.uIcc_of_le ht ▸ Set.Ioc_subset_Icc_self hs
    have hsub := hsub_icc hs_u
    have herr := duhamel_state_error_bound T hts_nonneg
      (fun u hu => hwf_dom u (hsub hu)) (fun u hu => hwf_deriv u (hsub hu))
      (fun u hu => hrf_eq u (hsub hu)) (hrf_cont.mono hsub) ψf
    calc ‖f2 s‖
        ≤ ‖conjL2 d (T.stoneU (t - s) ψf - wf (t - s))‖ * ‖ri s‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψf - wf (t - s)‖ * ‖ri s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hleak : ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖ ≤ ‖ψi - wi 0‖ * ‖ψf‖ := by
    calc ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖
        ≤ ‖ψf‖ * ‖T.stoneU t (ψi - wi 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψf‖ * ‖ψi - wi 0‖ := by rw [T.norm_stoneU_apply]
      _ = ‖ψi - wi 0‖ * ‖ψf‖ := mul_comm _ _
  calc ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ -
        ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ‖
      ≤ ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖ +
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖ψi - wi 0‖ * ‖ψf‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (norm_add_le _ _)
    _ ≤ ‖ψi - wi 0‖ * ‖ψf‖ + ‖∫ s in (0 : ℝ)..t, f1 s‖ +
          ∫ s in (0 : ℝ)..t,
            (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ := by
        linarith [hf2_le]

/-- **Generic two-seed transition return-probability bound with CRT quantization**:
the CRT-quantized off-diagonal transition amplitude matches the initial-path
polynomial approximation and its squared modulus stays within the transition
Duhamel error. -/
theorem model_transition_taylor_duhamel_return_bound {d km r : ℕ} (M : Model d km r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {kc : ℕ} (sys : CrtSystem kc)
    (ψi ψf : L2d d) (hnormi : ‖ψi‖ ≤ 1) (hnormf : ‖ψf‖ ≤ 1)
    (hψf : conjL2 d ψf = ψf)
    {t : ℝ} (ht : 0 ≤ t) {wi wi' ri : ℝ → L2d d}
    (hwi_dom : ∀ s ∈ Set.uIcc 0 t, wi s ∈ T.domain)
    (hwi_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wi (wi' s) s)
    (hri_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      ri s = wi' s + Complex.I • T.op ⟨wi s, hwi_dom s hs⟩)
    (hri_cont : ContinuousOn ri (Set.uIcc 0 t))
    {wf wf' rf : ℝ → L2d d}
    (hwf_dom : ∀ s ∈ Set.uIcc 0 t, wf s ∈ T.domain)
    (hwf_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wf (wf' s) s)
    (hrf_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      rf s = wf' s + Complex.I • T.op ⟨wf s, hwf_dom s hs⟩)
    (hrf_cont : ContinuousOn rf (Set.uIcc 0 t))
    (pi : ℝ → L2d d) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖wi s - pi s‖ ≤ rem)
    (q_re q_im : ℚ) (K : ℕ)
    (hre_eq : (⟪ψf, pi t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψf, pi t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψf, pi t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψf, pi t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψf, T.stoneU t ψi⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψf, pi t⟫_ℂ
    let η_tr : ℝ :=
      ‖ψi - wi 0‖ * ‖ψf‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 d (wf (t - s)), ri s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖
    a_crt = ⟪ψf, pi t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * (η_tr + rem) + (η_tr + rem) ^ 2 := by
  intro a_exact a_crt η_tr
  have hcrt_eq : a_crt = ⟪ψf, pi t⟫_ℂ := by
    apply Complex.ext
    · simp only [a_crt, crtQuantComplex, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im,
        mul_one, sub_zero, add_zero]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψf, pi t⟫_ℂ).re) = q_re := by
        rw [hre_eq]
        exact dyadic_crt_exact_recovery sys K q_re hre_dvd
          (by simpa [hre_eq] using hre_range)
      rw [hq, ← hre_eq]
    · simp only [a_crt, crtQuantComplex, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
        mul_zero, add_zero, zero_add]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψf, pi t⟫_ℂ).im) = q_im := by
        rw [him_eq]
        exact dyadic_crt_exact_recovery sys K q_im him_dvd
          (by simpa [him_eq] using him_range)
      rw [hq, ← him_eq]
  refine ⟨hcrt_eq, ?_⟩
  have ht_mem : t ∈ Set.uIcc 0 t := Set.right_mem_uIcc
  have hduh : ‖a_exact - ⟪ψf, wi t⟫_ℂ‖ ≤ η_tr := by
    have hst := model_duhamel_transition_amplitude_bound (M := M) (T := T)
      (hext := hext) (ψi := ψi) (ψf := ψf) hψf ht
      hwi_dom hwi_deriv hri_eq hri_cont hwf_dom hwf_deriv hrf_eq hrf_cont
    simpa only [a_exact, η_tr] using hst
  have hinner_rem : ‖⟪ψf, wi t⟫_ℂ - ⟪ψf, pi t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψf, wi t - pi t⟫_ℂ‖
        ≤ ‖ψf‖ * ‖wi t - pi t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnormf (hrem t ht_mem) (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hsplit : a_exact - ⟪ψf, pi t⟫_ℂ =
      (a_exact - ⟪ψf, wi t⟫_ℂ) + (⟪ψf, wi t⟫_ℂ - ⟪ψf, pi t⟫_ℂ) := by abel
  have hamp_raw : ‖a_exact - ⟪ψf, pi t⟫_ℂ‖ ≤ η_tr + rem := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hduh hinner_rem)
  have hamp : ‖a_exact - a_crt‖ ≤ η_tr + rem := by rwa [hcrt_eq]
  have ha_le : ‖a_exact‖ ≤ 1 := by
    calc ‖a_exact‖ = ‖⟪ψf, T.stoneU t ψi⟫_ℂ‖ := rfl
      _ ≤ ‖ψf‖ * ‖T.stoneU t ψi‖ := norm_inner_le_norm _ _
      _ = ‖ψf‖ * ‖ψi‖ := by rw [T.norm_stoneU_apply]
      _ ≤ 1 * 1 := mul_le_mul hnormf hnormi (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (a := a_exact) (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_tr + rem := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_tr + rem) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith

/-- Continuous-momentum form of the two-seed transition return-probability bound
for any self-adjoint extension of `ymMomContModel.innerHam`. -/
theorem ymMomCont_transition_taylor_duhamel_return_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    {kc : ℕ} (sys : CrtSystem kc)
    (ψi ψf : L2d (3 + 3 * Nc)) (hnormi : ‖ψi‖ ≤ 1) (hnormf : ‖ψf‖ ≤ 1)
    (hψf : conjL2 (3 + 3 * Nc) ψf = ψf)
    {t : ℝ} (ht : 0 ≤ t) {wi wi' ri : ℝ → L2d (3 + 3 * Nc)}
    (hwi_dom : ∀ s ∈ Set.uIcc 0 t, wi s ∈ T.domain)
    (hwi_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wi (wi' s) s)
    (hri_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      ri s = wi' s + Complex.I • T.op ⟨wi s, hwi_dom s hs⟩)
    (hri_cont : ContinuousOn ri (Set.uIcc 0 t))
    {wf wf' rf : ℝ → L2d (3 + 3 * Nc)}
    (hwf_dom : ∀ s ∈ Set.uIcc 0 t, wf s ∈ T.domain)
    (hwf_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wf (wf' s) s)
    (hrf_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      rf s = wf' s + Complex.I • T.op ⟨wf s, hwf_dom s hs⟩)
    (hrf_cont : ContinuousOn rf (Set.uIcc 0 t))
    (pi : ℝ → L2d (3 + 3 * Nc)) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖wi s - pi s‖ ≤ rem)
    (q_re q_im : ℚ) (K : ℕ)
    (hre_eq : (⟪ψf, pi t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψf, pi t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψf, pi t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψf, pi t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψf, T.stoneU t ψi⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψf, pi t⟫_ℂ
    let η_tr : ℝ :=
      ‖ψi - wi 0‖ * ‖ψf‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 (3 + 3 * Nc) (wf (t - s)), ri s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖
    a_crt = ⟪ψf, pi t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * (η_tr + rem) + (η_tr + rem) ^ 2 := by
  exact model_transition_taylor_duhamel_return_bound
    (M := ymMomContModel Nc g fabc) T hext sys ψi ψf hnormi hnormf hψf ht
    hwi_dom hwi_deriv hri_eq hri_cont hwf_dom hwf_deriv hrf_eq hrf_cont
    pi rem hrem q_re q_im K hre_eq him_eq hre_dvd him_dvd hre_range him_range


/-! ## Live continuous dynamic scalar data from the Rust payload -/

/-- Real amplitude from the continuous `YangMillsMomCont` dynamic cell
(`g = 1`, three colours, `t = 0.05`, rank `3`). -/
def ymMomContDynAmpRe : ℚ := (1134299253093731 : ℚ) / (2 : ℚ) ^ 51

/-- Imaginary amplitude from the same exported dynamic cell. -/
def ymMomContDynAmpIm : ℚ := (-5325430666346073 : ℚ) / (2 : ℚ) ^ 53

/-- Exported Duhamel bound for the same cell. -/
def ymMomContDynDuh : ℚ := (730855339299821 : ℚ) / (2 : ℚ) ^ 52

def ymMomContDynAmpLo : ℚ := (3 : ℚ) / 4
def ymMomContDynAmpHi : ℚ := (4 : ℚ) / 5
def ymMomContDynProbLo : ℚ := (3 : ℚ) / 10
def ymMomContDynProbHi : ℚ := (1 : ℚ) / 1

theorem ymMomContDyn_arithmetic :
    (ymMomContDynAmpLo : ℝ) < 1 ∧ 0 ≤ (ymMomContDynDuh : ℝ) ∧
    (ymMomContDynDuh : ℝ) ≤ (ymMomContDynAmpLo : ℝ) ∧
    0 ≤ (ymMomContDynAmpHi : ℝ) ∧
    (ymMomContDynAmpLo : ℝ) ^ 2 ≤
      (ymMomContDynAmpRe : ℝ) ^ 2 + (ymMomContDynAmpIm : ℝ) ^ 2 ∧
    (ymMomContDynAmpRe : ℝ) ^ 2 + (ymMomContDynAmpIm : ℝ) ^ 2 ≤
      (ymMomContDynAmpHi : ℝ) ^ 2 ∧
    (ymMomContDynProbLo : ℝ) ≤
      ((ymMomContDynAmpLo : ℝ) - (ymMomContDynDuh : ℝ)) ^ 2 ∧
    ((ymMomContDynAmpHi : ℝ) + (ymMomContDynDuh : ℝ)) ^ 2 ≤
      (ymMomContDynProbHi : ℝ) := by
  norm_num [ymMomContDynAmpLo, ymMomContDynAmpHi, ymMomContDynProbLo,
    ymMomContDynProbHi, ymMomContDynAmpRe, ymMomContDynAmpIm, ymMomContDynDuh]

theorem ymMomContDyn_crt_range :
    2 * ((2 ^ 53 : ℕ) : ℝ) * |(ymMomContDynAmpRe : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) ∧
    2 * ((2 ^ 53 : ℕ) : ℝ) * |(ymMomContDynAmpIm : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  norm_num [ymMomContDynAmpRe, ymMomContDynAmpIm]

/-- Concrete live dynamic return enclosure for the continuous `YangMillsMomCont`
cell (`Nc = 3`, `g = 1`, `SU(2)` structure constants, `t = 0.05`). -/
theorem ymMomCont_live_dynamic_return_certificate
    (T : UnboundedSelfAdjoint (L2d 12))
    (hext : IsSelfAdjointExtension (ymMomContModel 3 1 su2Fabc).innerHam T.op)
    (ψ : L2d 12) (hψ : conjL2 12 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 12}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 12) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖w s - p_d s‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (ymMomContDynAmpRe : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (ymMomContDynAmpIm : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 12 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (ymMomContDynDuh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, T.stoneU t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 53) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (ymMomContDynProbLo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧
        ‖a_exact‖ ^ 2 ≤ (ymMomContDynProbHi : ℝ) := by
  intro a_exact a_crt
  rcases ymMomContDyn_arithmetic with
    ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases ymMomContDyn_crt_range with ⟨hrr, hir⟩
  have hre_dvd : ymMomContDynAmpRe.den ∣ 2 ^ 53 := by
    norm_num [ymMomContDynAmpRe]
  have him_dvd : ymMomContDynAmpIm.den ∣ 2 ^ 53 := by
    norm_num [ymMomContDynAmpIm]
  have hre_range :
      2 * ((2 ^ 53 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range :
      2 * ((2 ^ 53 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  have hbound := ymMomCont_taylor_duhamel_return_bound 3 1 su2Fabc T hext
    crtSystem_47 ψ hψ hnorm ht hw_dom hw_deriv hr_eq hr_cont p_d rem hrem
    ymMomContDynAmpRe ymMomContDynAmpIm 53 hre_eq him_eq hre_dvd him_dvd
    hre_range him_range
  dsimp only at hbound ⊢
  refine ⟨hbound.1, ?_⟩
  let η_duh : ℝ :=
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 12 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
  have hcharge' : η_duh + rem ≤ (ymMomContDynDuh : ℝ) := by
    simpa [η_duh] using hcharge
  have hduh := model_duhamel_signed_amplitude_bound
    (M := ymMomContModel 3 1 su2Fabc) T hext hψ ht
    hw_dom hw_deriv hr_eq hr_cont
  have hduh' : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    simpa only [a_exact, η_duh] using hduh
  have hrem_inner : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm (hrem t Set.right_mem_uIcc)
          (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hamp : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ (ymMomContDynDuh : ℝ) := by
    have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
        (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by ring
    rw [hsplit]
    calc ‖(a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ)‖
        ≤ ‖a_exact - ⟪ψ, w t⟫_ℂ‖ + ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ η_duh + rem := add_le_add hduh' hrem_inner
      _ ≤ (ymMomContDynDuh : ℝ) := hcharge'
  let qz : ℂ := (ymMomContDynAmpRe : ℂ) + (ymMomContDynAmpIm : ℂ) * Complex.I
  have hq_eq : ⟪ψ, p_d t⟫_ℂ = qz := by
    apply Complex.ext
    · simpa [qz] using hre_eq
    · simpa [qz] using him_eq
  have hq_bound : ‖a_exact - qz‖ ≤ (ymMomContDynDuh : ℝ) := by
    rwa [← hq_eq]
  have hq_sq : ‖qz‖ ^ 2 =
      (ymMomContDynAmpRe : ℝ) ^ 2 + (ymMomContDynAmpIm : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [qz]
    ring
  have hlo_nn : 0 ≤ (ymMomContDynAmpLo : ℝ) := by linarith [hduh0, hduhlo]
  have hq_lo : (ymMomContDynAmpLo : ℝ) ≤ ‖qz‖ := by
    have hsq : (ymMomContDynAmpLo : ℝ) ^ 2 ≤ ‖qz‖ ^ 2 := by rwa [hq_sq]
    have habs : |(ymMomContDynAmpLo : ℝ)| ≤ |‖qz‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hlo_nn, abs_of_nonneg (norm_nonneg qz)] at habs
  have hq_hi : ‖qz‖ ≤ (ymMomContDynAmpHi : ℝ) := by
    have hsq : ‖qz‖ ^ 2 ≤ (ymMomContDynAmpHi : ℝ) ^ 2 := by rwa [hq_sq]
    have habs : |‖qz‖| ≤ |(ymMomContDynAmpHi : ℝ)| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg qz), abs_of_nonneg hhinn] at habs
  have hA_lo : (ymMomContDynAmpLo : ℝ) - (ymMomContDynDuh : ℝ) ≤ ‖a_exact‖ := by
    have htri : ‖qz‖ - ‖a_exact‖ ≤ ‖qz - a_exact‖ := norm_sub_norm_le qz a_exact
    have hrev : ‖qz - a_exact‖ = ‖a_exact - qz‖ := norm_sub_rev _ _
    linarith
  have hA_hi : ‖a_exact‖ ≤
      (ymMomContDynAmpHi : ℝ) + (ymMomContDynDuh : ℝ) := by
    have hsplit : a_exact = qz + (a_exact - qz) := by ring
    rw [hsplit]
    calc ‖qz + (a_exact - qz)‖
        ≤ ‖qz‖ + ‖a_exact - qz‖ := norm_add_le _ _
      _ ≤ (ymMomContDynAmpHi : ℝ) + (ymMomContDynDuh : ℝ) := add_le_add hq_hi hq_bound
  have hA_lo_nn : 0 ≤ (ymMomContDynAmpLo : ℝ) - (ymMomContDynDuh : ℝ) := by linarith
  have hsq_lower : ((ymMomContDynAmpLo : ℝ) - (ymMomContDynDuh : ℝ)) ^ 2 ≤
      ‖a_exact‖ ^ 2 := pow_le_pow_left₀ hA_lo_nn hA_lo 2
  have hsq_upper : ‖a_exact‖ ^ 2 ≤
      ((ymMomContDynAmpHi : ℝ) + (ymMomContDynDuh : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_hi 2
  exact ⟨le_trans hplo hsq_lower, le_trans hsq_upper hphi⟩


end

end BookProof.YangMillsMomContLiveCert
