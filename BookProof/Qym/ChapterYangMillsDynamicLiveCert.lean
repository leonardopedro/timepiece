import BookProof.Qym.ChapterYangMillsDynamicOps
import BookProof.Phi4.ChapterScalarLiveCert

/-!
# Live Shift-Invert dyadic certificates for the Yang–Mills inner flow (`Y8`)

This module connects the live Rust dynamic exporter
`qym_certificate::qym_dynamic_certificate_json` (cell `g = 0.5, n_max = 2,
t = 0.05`, Taylor degree `4`) to the Yang–Mills inner flow.  It proves the
Yang–Mills Taylor–Duhamel return-probability interface using
`duhamel_signed_amplitude_bound_ym`, transcribes the exported dyadic amplitude
and Duhamel bound, and checks the isarithmic conditions in the kernel with
`norm_num`.  The CRT modulus system is the shared fourteen-prime
`BookProof.Phi4.crtSystem_47` system.
-/

namespace BookProof.YangMillsDynamicLiveCert

open BookProof.YangMillsDynamicOps
open BookProof.YangMillsHermite
open BookProof.YangMillsAbelianEsa
open BookProof.YangMillsBandBounds
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsFriedrichsFlow
open BookProof.YangMillsSpectralPvm
open BookProof.YangMillsCoreComparison
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsQuarticEntry
open BookProof.HermiteProductCore
open BookProof.FarisLavine
open BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.StoneBridge
open BookProof.FriedrichsCanonical
open BookProof.FriedrichsExtension
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleySpectralModel
open BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.NonnegSemigroup
open BookProof.PositiveSquareRoot
open BookProof.SecondQuantizationFriedrichs
open BookProof.Phi4
open BookProof.BrstUnboundedLeakage
open BookProof.BrstLeakage
open BookProof.HermiteLadder
open BookProof.DegreeEnumeration
open BookProof.HermiteGalerkin
open BookProof.HermiteProductBasis
open BookProof.HashimotoShiftInvert
open BookProof.SirkSingleTime
open BookProof.ChapterSirkCrouzeixNumericalRange
open BookProof.ChapterNumericalRangeCrouzeix
open BookProof.ChapterSirkEndToEnd
open BookProof.ChapterSirkTruncation
open BookProof.ChapterH9
open BookProof.ChapterH4
open BookProof.ChapterSirkSpectralGeometry
open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open scoped InnerProductSpace

noncomputable section

/-- Yang–Mills Taylor–Duhamel return-probability bound.  This is the `Y8`
analogue of `BookProof.Phi4.phi4_taylor_duhamel_return_bound`, using the
signed Duhamel bound `duhamel_signed_amplitude_bound_ym` and the shared CRT map. -/
theorem ym_taylor_duhamel_return_bound (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {k K : ℕ} (sys : CrtSystem k)
    (ψ : L2d 99) (hψ : conjL2 99 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 99}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (ymInnerFriedrichsUSA fabc).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (ymInnerFriedrichsUSA fabc).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 99) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖w s - p_d s‖ ≤ rem)
    (q_re q_im : ℚ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 99 (w (t - s)), r s⟫_ℂ‖ +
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
    have hst := duhamel_signed_amplitude_bound_ym fabc hψ ht hw_dom hw_deriv
      hr_eq hr_cont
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
    calc ‖a_exact‖ = ‖⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖ymInnerStoneFlow fabc t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by
          rw [ymInnerStoneFlow]
          exact congrArg (‖ψ‖ * ·) ((ymInnerFriedrichsUSA fabc).norm_stoneU_apply t ψ)
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_duh + rem := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_duh + rem) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith

/-! ## Live dynamic dyadic certificate values from Rust -/

def qymDynAmpRe : ℚ := (562049137949187 : ℚ) / (2 : ℚ) ^ 49
def qymDynAmpIm : ℚ := (-7254756337734297 : ℚ) / (2 : ℚ) ^ 57
def qymDynDuh : ℚ := (1638579839540729 : ℚ) / (2 : ℚ) ^ 53
def qymDynAmpLo : ℚ := (999 : ℚ) / (1000 : ℚ)
def qymDynAmpHi : ℚ := (1001 : ℚ) / (1000 : ℚ)
def qymDynProbLo : ℚ := (66 : ℚ) / (100 : ℚ)
def qymDynProbHi : ℚ := (14 : ℚ) / (10 : ℚ)

theorem qymDyn_arithmetic :
    (qymDynAmpLo : ℝ) < 1 ∧ 0 ≤ (qymDynDuh : ℝ) ∧
    (qymDynDuh : ℝ) ≤ (qymDynAmpLo : ℝ) ∧
    0 ≤ (qymDynAmpHi : ℝ) ∧
    (qymDynAmpLo : ℝ) ^ 2 ≤ (qymDynAmpRe : ℝ) ^ 2 + (qymDynAmpIm : ℝ) ^ 2 ∧
    (qymDynAmpRe : ℝ) ^ 2 + (qymDynAmpIm : ℝ) ^ 2 ≤ (qymDynAmpHi : ℝ) ^ 2 ∧
    (qymDynProbLo : ℝ) ≤ ((qymDynAmpLo : ℝ) - (qymDynDuh : ℝ)) ^ 2 ∧
    ((qymDynAmpHi : ℝ) + (qymDynDuh : ℝ)) ^ 2 ≤ (qymDynProbHi : ℝ) := by
  norm_num [qymDynAmpLo, qymDynAmpHi, qymDynProbLo, qymDynProbHi,
    qymDynAmpRe, qymDynAmpIm, qymDynDuh]

theorem qymDyn_crt_range :
    2 * ((2 ^ 57 : ℕ) : ℝ) * |(qymDynAmpRe : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) ∧
    2 * ((2 ^ 57 : ℕ) : ℝ) * |(qymDynAmpIm : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  norm_num [qymDynAmpRe, qymDynAmpIm]

/-- Concrete live dynamic certificate enclosure (`g = 0.5, n_max = 2, t = 0.05`,
Taylor degree `4`). -/
theorem qym_live_dynamic_return_certificate (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (ψ : L2d 99) (hψ : conjL2 99 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 99}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (ymInnerFriedrichsUSA fabc).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (ymInnerFriedrichsUSA fabc).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 99) (rem : ℝ)
    (hrem : ∀ s ∈ Set.uIcc 0 t, ‖w s - p_d s‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (qymDynAmpRe : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (qymDynAmpIm : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 99 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (qymDynDuh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 57) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (qymDynProbLo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (qymDynProbHi : ℝ) := by
  rcases qymDyn_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases qymDyn_crt_range with ⟨hrr, hir⟩
  have hre_dvd : qymDynAmpRe.den ∣ 2 ^ 57 := by norm_num [qymDynAmpRe]
  have him_dvd : qymDynAmpIm.den ∣ 2 ^ 57 := by norm_num [qymDynAmpIm]
  have hre_range :
      2 * ((2 ^ 57 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range :
      2 * ((2 ^ 57 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  have hbound := ym_taylor_duhamel_return_bound fabc crtSystem_47 ψ hψ hnorm ht
    hw_dom hw_deriv hr_eq hr_cont p_d rem hrem qymDynAmpRe qymDynAmpIm
    hre_eq him_eq hre_dvd him_dvd hre_range him_range
  dsimp only
  refine ⟨hbound.1, ?_⟩
  set a_exact : ℂ := ⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ
  let η_duh : ℝ :=
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 99 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
  have hduh := duhamel_signed_amplitude_bound_ym fabc hψ ht hw_dom hw_deriv
    hr_eq hr_cont
  have hduh' : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    simpa only [a_exact, η_duh] using hduh
  have hrem_inner : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm (hrem t Set.right_mem_uIcc)
          (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hamp : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ (qymDynDuh : ℝ) := by
    have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
        (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by ring
    rw [hsplit]
    calc ‖(a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ)‖
        ≤ ‖a_exact - ⟪ψ, w t⟫_ℂ‖ + ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ η_duh + rem := add_le_add hduh' hrem_inner
      _ ≤ (qymDynDuh : ℝ) := hcharge
  let qz : ℂ := (qymDynAmpRe : ℂ) + (qymDynAmpIm : ℂ) * Complex.I
  have hq_eq : ⟪ψ, p_d t⟫_ℂ = qz := by
    apply Complex.ext
    · simpa [qz] using hre_eq
    · simpa [qz] using him_eq
  have hq_bound : ‖a_exact - qz‖ ≤ (qymDynDuh : ℝ) := by
    rwa [← hq_eq]
  have hq_sq : ‖qz‖ ^ 2 = (qymDynAmpRe : ℝ) ^ 2 + (qymDynAmpIm : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [qz]
    ring
  have hlo_nn : 0 ≤ (qymDynAmpLo : ℝ) := by linarith [hduh0, hduhlo]
  have hq_lo : (qymDynAmpLo : ℝ) ≤ ‖qz‖ := by
    have hsq : (qymDynAmpLo : ℝ) ^ 2 ≤ ‖qz‖ ^ 2 := by rwa [hq_sq]
    have habs : |(qymDynAmpLo : ℝ)| ≤ |‖qz‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hlo_nn, abs_of_nonneg (norm_nonneg qz)] at habs
  have hq_hi : ‖qz‖ ≤ (qymDynAmpHi : ℝ) := by
    have hsq : ‖qz‖ ^ 2 ≤ (qymDynAmpHi : ℝ) ^ 2 := by rwa [hq_sq]
    have habs : |‖qz‖| ≤ |(qymDynAmpHi : ℝ)| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg qz), abs_of_nonneg hhinn] at habs
  have hA_lo : (qymDynAmpLo : ℝ) - (qymDynDuh : ℝ) ≤ ‖a_exact‖ := by
    have htri : ‖qz‖ - ‖a_exact‖ ≤ ‖qz - a_exact‖ := norm_sub_norm_le qz a_exact
    have hrev : ‖qz - a_exact‖ = ‖a_exact - qz‖ := norm_sub_rev _ _
    linarith
  have hA_hi : ‖a_exact‖ ≤ (qymDynAmpHi : ℝ) + (qymDynDuh : ℝ) := by
    have hsplit : a_exact = qz + (a_exact - qz) := by ring
    rw [hsplit]
    calc ‖qz + (a_exact - qz)‖
        ≤ ‖qz‖ + ‖a_exact - qz‖ := norm_add_le _ _
      _ ≤ (qymDynAmpHi : ℝ) + (qymDynDuh : ℝ) := add_le_add hq_hi hq_bound
  have hA_lo_nn : 0 ≤ (qymDynAmpLo : ℝ) - (qymDynDuh : ℝ) := by linarith
  have hsq_lower : ((qymDynAmpLo : ℝ) - (qymDynDuh : ℝ)) ^ 2 ≤ ‖a_exact‖ ^ 2 :=
    pow_le_pow_left₀ hA_lo_nn hA_lo 2
  have hsq_upper : ‖a_exact‖ ^ 2 ≤ ((qymDynAmpHi : ℝ) + (qymDynDuh : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_hi 2
  exact ⟨le_trans hplo hsq_lower, le_trans hsq_upper hphi⟩

end

end BookProof.YangMillsDynamicLiveCert
