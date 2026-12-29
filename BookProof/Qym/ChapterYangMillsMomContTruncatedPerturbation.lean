import BookProof.Qym.ChapterYangMillsMomContPerturbation
import BookProof.Qym.ChapterYangMillsMomContCutoff
import BookProof.Qym.ChapterYangMillsDysonPerturbation

/-!
# Truncated free-flow residual estimate for the continuous-momentum QYM fibre (`Y17`)

This module closes the concrete-curve step of `Y17`: the free Stone curve is
replaced by the free flow compressed to the finite-dimensional polynomial window
`polyWindow (3 + 3 Nc) C`.  The compressed flow stays in the Gauss core and in
the domain of the full self-adjoint extension, so the domain and core
hypotheses of `ymMomCont_free_flow_interaction_picture_bound` are discharged.
Its residual `r(s) = w'(s) + i T w(s)` equals
`i (truncDefect w(s) + g² V₄ w(s))`, which gives the estimate
`‖T.stoneU t ψ - w t‖ ≤ (|g|² L_C + D_C) ‖ψ‖ t` with the window quartic norm
`L_C` and the discarded-block norm `D_C`.
-/

namespace BookProof.YangMillsMomContTruncatedPerturbation

open BookProof.YangMillsMomCont
open BookProof.YangMillsMomContPerturbation
open BookProof.YangMillsMomContDynamic
open BookProof.YangMillsMomContCutoff
open BookProof.Phi4
open BookProof.BrstLeakage BookProof.BrstUnboundedLeakage
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.EsaClosure BookProof.HermiteProductCore
open BookProof.YangMillsNonAbelianEsa BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.HermiteLadder BookProof.DegSchrodinger
open scoped InnerProductSpace ENNReal
open intervalIntegral Complex MvPolynomial

noncomputable section

/-- The unit-coupling quartic form restricted to the polynomial window, as a
bounded operator on the finite-dimensional window. -/
noncomputable def ymMomContQuarticWindowOp (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (C : ℕ) :
    polyWindow (3 + 3 * Nc) C →L[ℂ] L2d (3 + 3 * Nc) :=
  LinearMap.toContinuousLinearMap
    ((ymMomContQuarticHam Nc fabc).comp
      (Submodule.inclusion (ymMomCont_polyWindow_le_core Nc C)))

/-- The operator norm of the quartic form on the polynomial window. -/
noncomputable def ymMomContQuarticWindowNorm (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (C : ℕ) : ℝ :=
  ‖ymMomContQuarticWindowOp Nc fabc C‖

theorem ymMomContQuarticWindowNorm_nonneg (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (C : ℕ) :
    0 ≤ ymMomContQuarticWindowNorm Nc fabc C :=
  norm_nonneg _

theorem ymMomContQuarticHam_mem_window_le (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (C : ℕ)
    {x : L2d (3 + 3 * Nc)} (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    ‖ymMomContQuarticHam Nc fabc
        ⟨x, ymMomCont_polyWindow_le_core Nc C hx⟩‖ ≤
      ymMomContQuarticWindowNorm Nc fabc C * ‖x‖ := by
  have hap : ymMomContQuarticWindowOp Nc fabc C ⟨x, hx⟩ =
      ymMomContQuarticHam Nc fabc
        ⟨x, ymMomCont_polyWindow_le_core Nc C hx⟩ := by
    simp only [ymMomContQuarticWindowOp, ContinuousLinearMap.coe_coe,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.inclusion_apply]
  have hn : ‖(⟨x, hx⟩ : polyWindow (3 + 3 * Nc) C)‖ = ‖x‖ := rfl
  rw [← hap, ← hn]
  exact (ymMomContQuarticWindowOp Nc fabc C).le_opNorm ⟨x, hx⟩

set_option maxHeartbeats 30000000 in
-- rewriting the model split through the compressed-flow terms needs extra budget
/-- **Truncated free-flow residual estimate**: for any self-adjoint extension
`T` of the full `ymMomContModel.innerHam` and `T₀` of the free Hamiltonian, and
any window seed `ψ ∈ polyWindow (3 + 3 Nc) C`, the compressed free flow
`w(s) = e^{-is P T₀ P} ψ` stays in the Gauss core and in `T.domain`, and the
full Stone flow differs from it by at most
`(|g|² L_C + D_C) ‖ψ‖ t`. -/
theorem ymMomCont_truncated_free_flow_residual_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T T₀ : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (hext₀ : IsSelfAdjointExtension (ymMomContFreeHam Nc g fabc) T₀.op)
    (C : ℕ) (hV₀ : polyWindow (3 + 3 * Nc) C ≤ T₀.domain)
    {ψ : L2d (3 + 3 * Nc)} (hψ : ψ ∈ polyWindow (3 + 3 * Nc) C)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖T.stoneU t ψ -
        flow (truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀) t ψ‖ ≤
      (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C +
        ‖truncDefect T₀ (polyWindow (3 + 3 * Nc) C) hV₀‖) * ‖ψ‖ * t := by
  let V := polyWindow (3 + 3 * Nc) C
  let B₀ := truncGen T₀ V hV₀
  let D := truncDefect T₀ V hV₀
  let L := ymMomContQuarticWindowNorm Nc fabc C
  let w : ℝ → L2d (3 + 3 * Nc) := fun s => flow B₀ s ψ
  have hwV : ∀ s, w s ∈ V := fun s => flow_truncGen_mem T₀ V hV₀ s hψ
  have hwCore : ∀ s, w s ∈ polyGaussCore (d := 3 + 3 * Nc) :=
    fun s => ymMomCont_polyWindow_le_core Nc C (hwV s)
  have hw_dom : ∀ s, w s ∈ T.domain := fun s =>
    (hext.1 ⟨w s, hwCore s⟩).choose
  have hcont_w : Continuous w :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_flow B₀ ψ s).continuousAt
  have hw_deriv : ∀ s, HasDerivAt w ((-Complex.I) • B₀ (w s)) s :=
    fun s => hasDerivAt_flow B₀ ψ s
  -- The full extension action on the core trajectory.
  have hTop : ∀ s, T.op ⟨w s, hw_dom s⟩ =
      B₀ (w s) + D (w s) +
        ((g ^ 2 : ℝ) : ℂ) •
          ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩ := by
    intro s
    have hTval : T.op ⟨w s, hw_dom s⟩ =
        (ymMomContModel Nc g fabc).innerHam ⟨w s, hwCore s⟩ := by
      obtain ⟨h, he⟩ := hext.1 ⟨w s, hwCore s⟩
      have hsub : (⟨w s, hw_dom s⟩ : T.domain) = ⟨w s, h⟩ := Subtype.ext rfl
      rw [hsub, he]
    have hT0val : T₀.op ⟨w s, hV₀ (hwV s)⟩ =
        ymMomContFreeHam Nc g fabc ⟨w s, hwCore s⟩ := by
      obtain ⟨h, he⟩ := hext₀.1 ⟨w s, hwCore s⟩
      have hsub : (⟨w s, hV₀ (hwV s)⟩ : T₀.domain) = ⟨w s, h⟩ := Subtype.ext rfl
      rw [hsub, he]
    have hFval : ymMomContFreeHam Nc g fabc ⟨w s, hwCore s⟩ =
        B₀ (w s) + D (w s) := by
      have hdef := defect_eq_truncDefect (T := T₀) (V := V) (hV := hV₀) (hwV s)
      rw [hT0val] at hdef
      dsimp only [B₀, D]
      rw [← hdef]
      abel
    rw [hTval, ymMomCont_innerHam_eq_free_add_g_sq_quartic Nc g fabc,
      LinearMap.add_apply, LinearMap.smul_apply]
    rw [hFval]
  -- Residual of the compressed free curve relative to the full Stone flow.
  let r : ℝ → L2d (3 + 3 * Nc) := fun s =>
    (-Complex.I) • B₀ (w s) + Complex.I • T.op ⟨w s, hw_dom s⟩
  have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = (-Complex.I) • B₀ (w s) + Complex.I • T.op ⟨w s, hw_dom s⟩ :=
    fun _ _ => rfl
  have hr_form : ∀ s, r s =
      Complex.I • (D (w s) +
        ((g ^ 2 : ℝ) : ℂ) •
          ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩) := by
    intro s
    have h1 : Complex.I • (B₀ (w s) + D (w s) +
          ((g ^ 2 : ℝ) : ℂ) •
            ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩) =
        Complex.I • B₀ (w s) + Complex.I • D (w s) +
          Complex.I • (((g ^ 2 : ℝ) : ℂ) •
            ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩) := by
      rw [smul_add, smul_add, add_assoc]
    have hc : (-Complex.I) • B₀ (w s) + Complex.I • B₀ (w s) = 0 := by
      rw [neg_smul, neg_add_cancel]
    calc r s
        = (-Complex.I) • B₀ (w s) +
            (Complex.I • B₀ (w s) + Complex.I • D (w s) +
              Complex.I • (((g ^ 2 : ℝ) : ℂ) •
                ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩)) := by
          dsimp only [r]
          rw [hTop s, h1]
      _ = ((-Complex.I) • B₀ (w s) + Complex.I • B₀ (w s)) +
            (Complex.I • D (w s) +
              Complex.I • (((g ^ 2 : ℝ) : ℂ) •
                ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩)) := by
          abel
      _ = Complex.I • D (w s) +
              Complex.I • (((g ^ 2 : ℝ) : ℂ) •
                ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩) := by
          rw [hc, zero_add]
      _ = Complex.I • (D (w s) +
              ((g ^ 2 : ℝ) : ℂ) •
                ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩) := by
          rw [smul_add]
  have hcont_V : Continuous fun s => (⟨w s, hwV s⟩ : V) :=
    Continuous.subtype_mk hcont_w hwV
  have hcont_q : Continuous fun s =>
      ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩ := by
    have h := (ymMomContQuarticWindowOp Nc fabc C).continuous.comp hcont_V
    simpa [ymMomContQuarticWindowOp, L, hwCore] using h
  have hcont_D : Continuous fun s => D (w s) := D.continuous.comp hcont_w
  have hr_cont : ContinuousOn r (Set.uIcc 0 t) := by
    have hr_fun : r = fun s => Complex.I • (D (w s) +
        ((g ^ 2 : ℝ) : ℂ) •
          ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩) := funext hr_form
    rw [hr_fun]
    exact (continuous_const.smul
      (hcont_D.add (continuous_const.smul hcont_q))).continuousOn
  have hw_norm : ∀ s, ‖w s‖ = ‖ψ‖ := fun s =>
    norm_flow_apply (truncGen_isSelfAdjoint T₀ V hV₀) s ψ
  have hq_bound : ∀ s,
      ‖ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩‖ ≤ L * ‖ψ‖ := by
    intro s
    have h := ymMomContQuarticHam_mem_window_le Nc fabc C (hwV s)
    rw [hw_norm s] at h
    exact h
  have hr_bound : ∀ s, ‖r s‖ ≤ (|g| ^ 2 * L + ‖D‖) * ‖ψ‖ := by
    intro s
    have hDle : ‖D (w s)‖ ≤ ‖D‖ * ‖ψ‖ := by
      calc ‖D (w s)‖ ≤ ‖D‖ * ‖w s‖ := D.le_opNorm _
        _ = ‖D‖ * ‖ψ‖ := by rw [hw_norm s]
    have hcoef : ‖((g ^ 2 : ℝ) : ℂ)‖ = |g| ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g), sq_abs]
    have hQle : ‖((g ^ 2 : ℝ) : ℂ) •
          ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩‖ ≤
        |g| ^ 2 * (L * ‖ψ‖) := by
      rw [norm_smul, hcoef]
      exact mul_le_mul_of_nonneg_left (hq_bound s) (sq_nonneg |g|)
    have hsum := norm_add_le (D (w s))
      (((g ^ 2 : ℝ) : ℂ) •
        ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩)
    have hnorm_r : ‖r s‖ = ‖D (w s) +
        ((g ^ 2 : ℝ) : ℂ) •
          ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩‖ := by
      rw [hr_form s, norm_smul, Complex.norm_I, one_mul]
    calc ‖r s‖
        = ‖D (w s) + ((g ^ 2 : ℝ) : ℂ) •
            ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩‖ := hnorm_r
      _ ≤ ‖D (w s)‖ + ‖((g ^ 2 : ℝ) : ℂ) •
            ymMomContQuarticHam Nc fabc ⟨w s, hwCore s⟩‖ := hsum
      _ ≤ ‖D‖ * ‖ψ‖ + |g| ^ 2 * (L * ‖ψ‖) := add_le_add hDle hQle
      _ = (|g| ^ 2 * L + ‖D‖) * ‖ψ‖ := by ring
  have hbase := duhamel_state_error_bound T ht
    (fun s _ => hw_dom s)
    (fun s _ => hw_deriv s)
    hr_eq hr_cont ψ
  have hw0 : w 0 = ψ := by simp [w]
  rw [hw0, sub_self, norm_zero, zero_add] at hbase
  have hcont_norm : ContinuousOn (fun s => ‖r s‖) (Set.uIcc 0 t) :=
    ContinuousOn.norm hr_cont
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖r s‖ ≤ (|g| ^ 2 * L + ‖D‖) * ‖ψ‖ := fun s _ => hr_bound s
  have hmono := intervalIntegral.integral_mono_on ht
    (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume))
    (intervalIntegral.intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  have hconst : (∫ s in (0 : ℝ)..t, ((|g| ^ 2 * L + ‖D‖) * ‖ψ‖)) =
      (|g| ^ 2 * L + ‖D‖) * ‖ψ‖ * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst] at hmono
  have hfin : ‖T.stoneU t ψ - w t‖ ≤ (|g| ^ 2 * L + ‖D‖) * ‖ψ‖ * t := by
    linarith
  exact hfin

/-- The polynomial realization of the quartic interaction on the Gauss core. -/
noncomputable def ymMomContQuarticPolyHam (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    MvPolynomial (Fin (3 + 3 * Nc)) ℂ →ₗ[ℂ] MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  (((1 / 2 : ℝ)) : ℂ) • hamPolyL ∅
    (∑ q : Fin (3 * Nc), unitCommForm Nc fabc q * unitCommForm Nc fabc q)

lemma ymMomContQuarticHam_pgLp (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (p : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    ymMomContQuarticHam Nc fabc ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (ymMomContQuarticPolyHam Nc fabc p) := by
  unfold ymMomContQuarticHam ymMomContQuarticPolyHam
  rw [weylPoly_apply_pgLp]
  congr 1
  simp only [Fin.sum_univ_zero, zero_add, hamPolyL_apply, LinearMap.smul_apply]
  have hk : kinPolyS (∅ : Finset (Fin (3 + 3 * Nc))) p = 0 := by
    simp [kinPolyS]
  rw [hk, zero_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The polynomial realizing the unit-coupling quartic interaction. -/
noncomputable def ymMomContQuarticPoly (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  (((1 / 2 : ℝ)) : ℂ) •
    (∑ q : Fin (3 * Nc), unitCommForm Nc fabc q * unitCommForm Nc fabc q)

private lemma ymMomContQuarticPolyHam_eq_mulL (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ymMomContQuarticPolyHam Nc fabc = mulL (ymMomContQuarticPoly Nc fabc) := by
  let W := ∑ q : Fin (3 * Nc), unitCommForm Nc fabc q * unitCommForm Nc fabc q
  have hW : hamPolyL (d := 3 + 3 * Nc) ∅ W = mulL W := by
    refine LinearMap.ext fun p => ?_
    simp only [hamPolyL_apply, mulL_apply]
    rw [show kinPolyS (∅ : Finset (Fin (3 + 3 * Nc))) p = 0 by simp [kinPolyS],
      zero_add]
  unfold ymMomContQuarticPolyHam ymMomContQuarticPoly
  change (((1 / 2 : ℝ)) : ℂ) • hamPolyL (d := 3 + 3 * Nc) ∅ W =
    mulL ((((1 / 2 : ℝ)) : ℂ) • W)
  rw [hW]
  refine LinearMap.ext fun p => ?_
  simp [mulL_apply, smul_eq_C_mul, mul_assoc]

section ExplicitLadder

open BookProof.HermiteProductBasis

variable {d : ℕ}

private theorem hn_annPoly_le (i : Fin d) (m : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    hn m (pgLp (annPoly i p)) ≤ 1 * hn (m + 1) (pgLp p) := by
  rw [one_mul]
  unfold hn
  calc ∑' b, wt m b * ‖coef b (pgLp (annPoly i p))‖ₑ ^ 2
      ≤ ∑' b, wt (m + 1) (b + Finsupp.single i 1)
          * ‖coef (b + Finsupp.single i 1) (pgLp p)‖ₑ ^ 2 := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        rw [coef_annPoly, enorm_sqrt_mul_sq (by positivity), ← mul_assoc]
        gcongr
        have hdeg : (b + Finsupp.single i 1).degree = b.degree + 1 := by
          rw [map_add, Finsupp.degree_single]
        have hbi : b i ≤ b.degree := Finsupp.le_degree i b
        rw [wt, wt, hdeg, show ENNReal.ofReal ((b i : ℝ) + 1) = ((b i + 1 : ℕ) : ℝ≥0∞) by
          rw [show ((b i : ℝ) + 1) = ((b i + 1 : ℕ) : ℝ) by push_cast; ring,
            ENNReal.ofReal_natCast]]
        rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, pow_succ]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) m) (by omega)
    _ ≤ ∑' a, wt (m + 1) a * ‖coef a (pgLp p)‖ₑ ^ 2 :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective _)
          (fun a => wt (m + 1) a * ‖coef a (pgLp p)‖ₑ ^ 2)

private theorem hn_crePoly_le (i : Fin d) (m : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    hn m (pgLp (crePoly i p)) ≤ (2 : ℝ≥0∞) ^ m * hn (m + 1) (pgLp p) := by
  unfold hn
  have hsupp : Function.support (fun b => wt m b * ‖coef b (pgLp (crePoly i p))‖ₑ ^ 2)
      ⊆ Set.range (fun a : Fin d →₀ ℕ => a + Finsupp.single i 1) := by
    intro b hb
    by_cases hbi : b i = 0
    · exfalso
      apply hb
      simp only
      rw [coef_crePoly, hbi]
      simp
    · refine ⟨b - Finsupp.single i 1, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
  rw [← (add_left_injective (Finsupp.single i 1)).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [coef_crePoly, enorm_sqrt_mul_sq (by positivity), add_tsub_cancel_right, ← mul_assoc,
    ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hdeg : (a + Finsupp.single i 1).degree = a.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hai : a i ≤ a.degree := Finsupp.le_degree i a
  have hcast : ENNReal.ofReal (((a + Finsupp.single i 1 : Fin d →₀ ℕ) i : ℕ) : ℝ)
      = ((a i + 1 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_natCast]
    simp
  rw [wt, wt, hdeg, hcast, show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.cast_le, pow_succ, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) m) (by omega)

private def cx (m : ℕ) : ℝ≥0∞ := 2 + (2 : ℝ≥0∞) ^ (m + 1)

private theorem hn_mulL_X_le (i : Fin d) (m : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    hn m (pgLp (mulL (X i) p)) ≤ cx m * hn (m + 1) (pgLp p) := by
  have hX : mulL (X i) p = annPoly i p + crePoly i p := by
    rw [mulL_X_eq]
    rfl
  rw [hX, pgLp_add']
  have h1 := hn_annPoly_le i m p
  have h2 := hn_crePoly_le i m p
  calc hn m (pgLp (annPoly i p) + pgLp (crePoly i p))
      ≤ 2 * hn m (pgLp (annPoly i p)) + 2 * hn m (pgLp (crePoly i p)) :=
        hn_add_le _ _ _
    _ ≤ 2 * (1 * hn (m + 1) (pgLp p)) +
          2 * ((2 : ℝ≥0∞) ^ m * hn (m + 1) (pgLp p)) := by
        gcongr
    _ = cx m * hn (m + 1) (pgLp p) := by
        unfold cx
        rw [pow_succ]
        ring

private theorem cx_ne_top (m : ℕ) : cx m ≠ ⊤ := by
  unfold cx
  rw [ENNReal.add_ne_top]
  exact ⟨by norm_num, ENNReal.pow_ne_top (by norm_num)⟩

private def cxProd (m k : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range k, cx (m + j)

private theorem cxProd_ne_top (m k : ℕ) : cxProd m k ≠ ⊤ :=
  ENNReal.prod_ne_top (fun j _ => cx_ne_top (m + j))

private theorem cxProd_succ (m n : ℕ) :
    cxProd m (n + 1) = cx m * cxProd (m + 1) n := by
  unfold cxProd
  rw [Finset.prod_range_succ']
  have h0 : cx (m + 0) = cx m := by rw [add_zero]
  rw [h0, mul_comm]
  apply congrArg (fun z => cx m * z)
  apply Finset.prod_congr rfl
  intro j _
  rw [show m + (j + 1) = m + 1 + j by ring]

private theorem hn_mulL_Xprod_multiset_le (m : ℕ) (s : Multiset (Fin d))
    (p : MvPolynomial (Fin d) ℂ) :
    hn m (pgLp (mulL ((s.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod) p)) ≤
      cxProd m s.card * hn (m + s.card) (pgLp p) := by
  classical
  induction s using Multiset.induction_on generalizing m with
  | empty =>
      have hcard0 : Multiset.card (0 : Multiset (Fin d)) = 0 := rfl
      rw [hcard0]
      have h : mulL ((Multiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))
          (0 : Multiset (Fin d))).prod) p = p := by
        simp [mulL_apply]
      rw [h]
      simp [cxProd]
  | cons i s ih =>
      have hprod : ((i ::ₘ s).map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod
          = (X i : MvPolynomial (Fin d) ℂ)
              * (s.map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod := by
        simp
      rw [hprod]
      have hcomp : mulL ((X i : MvPolynomial (Fin d) ℂ) *
          (s.map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod) p =
          mulL (X i) (mulL ((s.map fun j =>
            (X j : MvPolynomial (Fin d) ℂ)).prod) p) := by
        simp [mulL_apply, mul_assoc]
      rw [hcomp, Multiset.card_cons]
      have hstep := hn_mulL_X_le i m
        (mulL ((s.map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod) p)
      calc hn m (pgLp (mulL (X i) (mulL ((s.map fun j =>
              (X j : MvPolynomial (Fin d) ℂ)).prod) p)))
          ≤ cx m * hn (m + 1) (pgLp (mulL ((s.map fun j =>
              (X j : MvPolynomial (Fin d) ℂ)).prod) p)) := hstep
        _ ≤ cx m * (cxProd (m + 1) s.card *
              hn (m + 1 + s.card) (pgLp p)) := by
            gcongr
            exact ih (m + 1)
        _ = cxProd m (s.card + 1) * hn (m + (s.card + 1)) (pgLp p) := by
            rw [cxProd_succ, mul_assoc]
            congr 1
            ring

private theorem hn_mulL_monomial_le (m : ℕ) (s : Fin d →₀ ℕ) (c : ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    hn m (pgLp (mulL (monomial s c) p)) ≤
      ‖c‖ₑ ^ 2 * cxProd m s.degree * hn (m + s.degree) (pgLp p) := by
  classical
  have hprod : ((s.toMultiset.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod)
      = s.prod fun i k => (X i : MvPolynomial (Fin d) ℂ) ^ k := by
    induction s using Finsupp.induction with
    | zero => simp
    | single_add a b f _ha _hb ih =>
        rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add,
          Multiset.prod_add, ih, Finsupp.prod_add_index'
            (fun i => pow_zero (X i : MvPolynomial (Fin d) ℂ))
            (fun i k₁ k₂ => pow_add (X i : MvPolynomial (Fin d) ℂ) k₁ k₂)]
        have hL : (Multiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))
              (b • ({a} : Multiset (Fin d)))).prod
            = (X a : MvPolynomial (Fin d) ℂ) ^ b := by
          rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul,
            Multiset.prod_singleton]
        have hR : ((Finsupp.single a b).prod fun i k =>
              (X i : MvPolynomial (Fin d) ℂ) ^ k)
            = (X a : MvPolynomial (Fin d) ℂ) ^ b :=
          Finsupp.prod_single_index (pow_zero _)
        rw [hL, hR]
  have hprod2 : (s.prod fun i k => (X i : MvPolynomial (Fin d) ℂ) ^ k) =
      monomial s (1 : ℂ) := by
    simpa [Finsupp.prod] using
      (MvPolynomial.prod_X_pow_eq_monomial (R := ℂ) (s := s))
  have hmon : (monomial s c : MvPolynomial (Fin d) ℂ)
      = c • ((s.toMultiset.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod) := by
    rw [hprod, hprod2, smul_eq_C_mul, C_mul_monomial, mul_one]
  have hmul : mulL (monomial s c) p =
      c • mulL ((s.toMultiset.map fun i =>
        (X i : MvPolynomial (Fin d) ℂ)).prod) p := by
    rw [hmon]
    simp [mulL_apply, smul_eq_C_mul, mul_assoc]
  rw [hmul, pgLp_smul', hn_smul]
  have hcard : Multiset.card s.toMultiset = s.degree := by
    rw [Finsupp.card_toMultiset]
    simp [Finsupp.degree, Finsupp.sum]
  rw [← hcard]
  calc ‖c‖ₑ ^ 2 * hn m (pgLp (mulL ((s.toMultiset.map fun i =>
          (X i : MvPolynomial (Fin d) ℂ)).prod) p))
      ≤ ‖c‖ₑ ^ 2 * (cxProd m s.toMultiset.card *
          hn (m + s.toMultiset.card) (pgLp p)) := by
        gcongr
        exact hn_mulL_Xprod_multiset_le m s.toMultiset p
    _ = ‖c‖ₑ ^ 2 * cxProd m s.toMultiset.card *
          hn (m + s.toMultiset.card) (pgLp p) := by
        rw [mul_assoc]

private theorem hn_finset_sum_le {ι : Type*} (s : Finset ι) (m : ℕ)
    (w : ι → L2d d) :
    hn m (∑ i ∈ s, w i) ≤
      (2 : ℝ≥0∞) ^ s.card * ∑ i ∈ s, hn m (w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hn_zero_vec]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have hpow : (2 : ℝ≥0∞) ≤ 2 ^ (s.card + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (show 1 ≤ s.card + 1 by omega)
      set A := hn m (w i)
      set T := ∑ j ∈ s, hn m (w j)
      have h1 : 2 * A ≤ (2 : ℝ≥0∞) ^ (s.card + 1) * A := by
        gcongr
      have h2 : 2 * ((2 : ℝ≥0∞) ^ s.card * T) =
          (2 : ℝ≥0∞) ^ (s.card + 1) * T := by
        rw [pow_succ]
        ring
      calc hn m (w i + ∑ j ∈ s, w j)
          ≤ 2 * hn m (w i) + 2 * hn m (∑ j ∈ s, w j) :=
            hn_add_le _ _ _
        _ ≤ 2 * A + 2 * ((2 : ℝ≥0∞) ^ s.card * T) := by
            gcongr
        _ = 2 * A + (2 : ℝ≥0∞) ^ (s.card + 1) * T := by rw [h2]
        _ ≤ (2 : ℝ≥0∞) ^ (s.card + 1) * A +
              (2 : ℝ≥0∞) ^ (s.card + 1) * T := by
            exact add_le_add h1 le_rfl
        _ = (2 : ℝ≥0∞) ^ (s.card + 1) * (A + T) := by ring

private def polyBound (m : ℕ) (q : MvPolynomial (Fin d) ℂ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ q.support.card *
    ∑ s ∈ q.support, ‖coeff s q‖ₑ ^ 2 * cxProd m s.degree

private theorem hn_mulL_le_explicit (m : ℕ) (q : MvPolynomial (Fin d) ℂ)
    (hdeg : ∀ s ∈ q.support, s.degree ≤ 4) (p : MvPolynomial (Fin d) ℂ) :
    hn m (pgLp (mulL q p)) ≤ polyBound m q * hn (m + 4) (pgLp p) := by
  classical
  have hqsum : mulL q p =
      ∑ s ∈ q.support, mulL (monomial s (coeff s q)) p := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
    simp only [mulL_apply, Finset.sum_mul]
  have hpgsum : pgLp (∑ s ∈ q.support, mulL (monomial s (coeff s q)) p) =
      ∑ s ∈ q.support, pgLp (mulL (monomial s (coeff s q)) p) := by
    rw [← HermiteProductCore.pgMap_apply, map_sum]
    rfl
  rw [hqsum, hpgsum]
  have hsum := hn_finset_sum_le q.support m
    (fun s => pgLp (mulL (monomial s (coeff s q)) p))
  calc hn m (∑ s ∈ q.support, pgLp (mulL (monomial s (coeff s q)) p))
      ≤ (2 : ℝ≥0∞) ^ q.support.card *
          ∑ s ∈ q.support, hn m (pgLp (mulL (monomial s (coeff s q)) p)) :=
        hsum
    _ ≤ (2 : ℝ≥0∞) ^ q.support.card *
          ∑ s ∈ q.support, (‖coeff s q‖ₑ ^ 2 * cxProd m s.degree *
            hn (m + 4) (pgLp p)) := by
        gcongr with s hs
        have hm := hn_mulL_monomial_le m s (coeff s q) p
        have hmono : hn (m + s.degree) (pgLp p) ≤ hn (m + 4) (pgLp p) :=
          hn_mono (by have := hdeg s hs; omega) _
        calc hn m (pgLp (mulL (monomial s (coeff s q)) p))
            ≤ ‖coeff s q‖ₑ ^ 2 * cxProd m s.degree *
                hn (m + s.degree) (pgLp p) := hm
          _ ≤ ‖coeff s q‖ₑ ^ 2 * cxProd m s.degree *
                hn (m + 4) (pgLp p) := by gcongr
    _ = polyBound m q * hn (m + 4) (pgLp p) := by
        unfold polyBound
        rw [← Finset.sum_mul, mul_assoc]

end ExplicitLadder

private theorem ladderOrd_mulL_X_prod_multiset {d : ℕ} (s : Multiset (Fin d)) :
    LadderOrd (mulL ((s.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod)) s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
      have hcard0 : Multiset.card (0 : Multiset (Fin d)) = 0 := rfl
      rw [hcard0]
      have h : mulL ((Multiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))
          (0 : Multiset (Fin d))).prod) = LinearMap.id := by
        refine LinearMap.ext fun p => ?_
        simp [mulL_apply]
      rw [h]
      exact ladderOrd_id
  | cons i s ih =>
      have hprod : ((i ::ₘ s).map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod
          = (X i : MvPolynomial (Fin d) ℂ)
              * (s.map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod := by
        simp
      rw [hprod, Multiset.card_cons]
      have hcomp : mulL ((X i : MvPolynomial (Fin d) ℂ) *
          (s.map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod)
          = (mulL (X i : MvPolynomial (Fin d) ℂ)).comp
              (mulL ((s.map fun j => (X j : MvPolynomial (Fin d) ℂ)).prod)) := by
        refine LinearMap.ext fun p => ?_
        simp [mulL_apply, mul_assoc]
      rw [hcomp]
      have := (ladderOrd_mulL_X (d := d) i).comp ih
      simpa [Nat.add_comm] using this

private theorem ladderOrd_mulL_monomial {d : ℕ} (s : Fin d →₀ ℕ) (c : ℂ) :
    LadderOrd (mulL (monomial s c : MvPolynomial (Fin d) ℂ)) s.degree := by
  classical
  have hprod : ((s.toMultiset.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod)
      = s.prod fun i k => (X i : MvPolynomial (Fin d) ℂ) ^ k := by
    induction s using Finsupp.induction with
    | zero => simp
    | single_add a b f _ha _hb ih =>
        rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add,
          Multiset.prod_add, ih, Finsupp.prod_add_index'
            (fun i => pow_zero (X i : MvPolynomial (Fin d) ℂ))
            (fun i k₁ k₂ => pow_add (X i : MvPolynomial (Fin d) ℂ) k₁ k₂)]
        have hL : (Multiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))
              (b • ({a} : Multiset (Fin d)))).prod
            = (X a : MvPolynomial (Fin d) ℂ) ^ b := by
          rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul,
            Multiset.prod_singleton]
        have hR : ((Finsupp.single a b).prod fun i k =>
              (X i : MvPolynomial (Fin d) ℂ) ^ k)
            = (X a : MvPolynomial (Fin d) ℂ) ^ b :=
          Finsupp.prod_single_index (pow_zero _)
        rw [hL, hR]
  have hprod2 : (s.prod fun i k => (X i : MvPolynomial (Fin d) ℂ) ^ k) =
      monomial s (1 : ℂ) := by
    simpa [Finsupp.prod] using (MvPolynomial.prod_X_pow_eq_monomial (R := ℂ) (s := s))
  have hmon : (monomial s c : MvPolynomial (Fin d) ℂ)
      = c • ((s.toMultiset.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod) := by
    rw [hprod, hprod2, smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [hmon]
  have hmul : mulL (c • ((s.toMultiset.map fun i =>
        (X i : MvPolynomial (Fin d) ℂ)).prod)) =
      c • mulL ((s.toMultiset.map fun i => (X i : MvPolynomial (Fin d) ℂ)).prod) := by
    refine LinearMap.ext fun p => ?_
    simp [mulL_apply, smul_eq_C_mul, mul_assoc]
  rw [hmul]
  have hcard : Multiset.card s.toMultiset = s.degree := by
    rw [Finsupp.card_toMultiset]
    simp [Finsupp.degree, Finsupp.sum]
  rw [← hcard]
  exact (ladderOrd_mulL_X_prod_multiset s.toMultiset).smul c

private theorem ladderOrd_mulL_of_totalDegree_le_four {d : ℕ}
    (q : MvPolynomial (Fin d) ℂ) (hq : q.totalDegree ≤ 4) :
    LadderOrd (mulL q) 4 := by
  classical
  have hp : q = ∑ s ∈ q.support, (monomial s (coeff s q) : MvPolynomial (Fin d) ℂ) :=
    (MvPolynomial.support_sum_monomial_coeff q).symm
  conv_lhs => rw [hp]
  have hsum : mulL (∑ s ∈ q.support, (monomial s (coeff s q) : MvPolynomial (Fin d) ℂ)) =
      ∑ s ∈ q.support, mulL (monomial s (coeff s q) : MvPolynomial (Fin d) ℂ) := by
    refine LinearMap.ext fun p => ?_
    rw [mulL_apply]
    simp only [LinearMap.sum_apply, Finset.sum_apply, mulL_apply]
    rw [Finset.sum_mul]
  rw [hsum]
  refine LadderOrd.sum (s := q.support) (n := 4)
    (T := fun s => mulL (monomial s (coeff s q) : MvPolynomial (Fin d) ℂ)) fun s hs => ?_
  have hdeg : s.degree ≤ 4 := (MvPolynomial.le_totalDegree hs).trans hq
  exact (ladderOrd_mulL_monomial s (coeff s q)).mono hdeg

lemma totalDegree_unitCommForm_le_two (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin (3 * Nc)) :
    (unitCommForm Nc fabc q).totalDegree ≤ 2 := by
  unfold unitCommForm
  exact totalDegree_commForm_le_two Nc 1 fabc _ _

lemma totalDegree_ymMomContQuarticPotential_le_four (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (∑ q : Fin (3 * Nc), unitCommForm Nc fabc q * unitCommForm Nc fabc q).totalDegree ≤ 4 := by
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun q _ => ?_
  calc (unitCommForm Nc fabc q * unitCommForm Nc fabc q).totalDegree
      ≤ (unitCommForm Nc fabc q).totalDegree + (unitCommForm Nc fabc q).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 2 + 2 := Nat.add_le_add (totalDegree_unitCommForm_le_two Nc fabc q)
        (totalDegree_unitCommForm_le_two Nc fabc q)
    _ = 4 := rfl

private lemma totalDegree_ymMomContQuarticPoly_le_four (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymMomContQuarticPoly Nc fabc).totalDegree ≤ 4 := by
  unfold ymMomContQuarticPoly
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  exact totalDegree_ymMomContQuarticPotential_le_four Nc fabc

private lemma quarticPoly_support_degree (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (s : Fin (3 + 3 * Nc) →₀ ℕ)
    (hs : s ∈ (ymMomContQuarticPoly Nc fabc).support) : s.degree ≤ 4 :=
  (MvPolynomial.le_totalDegree hs).trans
    (totalDegree_ymMomContQuarticPoly_le_four Nc fabc)

lemma ymMomContQuarticPolyHam_ladderOrd_four (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    LadderOrd (ymMomContQuarticPolyHam Nc fabc) 4 := by
  let W := ∑ q : Fin (3 * Nc), unitCommForm Nc fabc q * unitCommForm Nc fabc q
  have hdeg := totalDegree_ymMomContQuarticPotential_le_four Nc fabc
  have hL := ladderOrd_mulL_of_totalDegree_le_four (d := 3 + 3 * Nc) W hdeg
  have hham : hamPolyL (d := 3 + 3 * Nc) ∅ W = mulL W := by
    refine LinearMap.ext fun p => ?_
    simp only [hamPolyL_apply, mulL_apply]
    rw [show kinPolyS (∅ : Finset (Fin (3 + 3 * Nc))) p = 0 by simp [kinPolyS], zero_add]
  unfold ymMomContQuarticPolyHam
  change LadderOrd (((1 / 2 : ℝ) : ℂ) • hamPolyL ∅ W) 4
  rw [hham]
  exact hL.smul ((1 / 2 : ℝ) : ℂ)

lemma ymMomContQuarticPolyHam_ladderOrd (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∃ n, LadderOrd (ymMomContQuarticPolyHam Nc fabc) n :=
  ⟨4, ymMomContQuarticPolyHam_ladderOrd_four Nc fabc⟩

noncomputable def ymMomContQuarticLadderOrder (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) : ℕ :=
  4

lemma ymMomContQuarticLadderOrder_spec (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    LadderOrd (ymMomContQuarticPolyHam Nc fabc)
      (ymMomContQuarticLadderOrder Nc fabc) :=
  ymMomContQuarticPolyHam_ladderOrd_four Nc fabc

lemma ymMomContQuarticLadderOrder_eval (Nc : ℕ)
    (_fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ymMomContQuarticLadderOrder Nc _fabc = 4 := rfl

private theorem quarticPolyBound_ne_top (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ) :
    polyBound m (ymMomContQuarticPoly Nc fabc) ≠ ⊤ := by
  unfold polyBound
  refine ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num)) ?_
  rw [ENNReal.sum_ne_top]
  intro s _
  refine ENNReal.mul_ne_top
    (ENNReal.pow_ne_top enorm_ne_top) (cxProd_ne_top m s.degree)

/-- The explicit Hermite-ladder constant `K₄` for the quartic interaction:
`2^{|supp Q₄|} ∑_s ‖coeff_s Q₄‖² ∏_{j<deg s} (2 + 2^{m+j+1})` with
`Q₄ = ½ ∑_q (unitCommForm q)²`.  It replaces the opaque `Classical.choose`
constant of `LadderOrd`. -/
noncomputable def ymMomContQuarticLadderConst (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ) : ℝ :=
  (polyBound m (ymMomContQuarticPoly Nc fabc)).toReal

lemma ymMomContQuarticLadderConst_nonneg (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ) :
    0 ≤ ymMomContQuarticLadderConst Nc fabc m := ENNReal.toReal_nonneg

lemma hn_ymMomContQuartic_le (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ)
    (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    hn m (pgLp (ymMomContQuarticPolyHam Nc fabc q)) ≤
      ENNReal.ofReal (ymMomContQuarticLadderConst Nc fabc m) *
        hn (m + ymMomContQuarticLadderOrder Nc fabc) (pgLp q) := by
  have hof : ENNReal.ofReal (ymMomContQuarticLadderConst Nc fabc m) =
      polyBound m (ymMomContQuarticPoly Nc fabc) := by
    rw [ymMomContQuarticLadderConst,
      ENNReal.ofReal_toReal (quarticPolyBound_ne_top Nc fabc m)]
  rw [ymMomContQuarticLadderOrder_eval, hof, ymMomContQuarticPolyHam_eq_mulL]
  exact hn_mulL_le_explicit m (ymMomContQuarticPoly Nc fabc)
    (quarticPoly_support_degree Nc fabc) q

set_option maxHeartbeats 4000000 in
-- the ladder-to-window comparison and the operator-norm coercion need extra budget
/-- Explicit ladder bound for the quartic window norm `L_C`. -/
theorem ymMomContQuarticWindowNorm_le (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (C : ℕ) :
    ymMomContQuarticWindowNorm Nc fabc C ≤
      Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
        (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) := by
  set L := ymMomContQuarticLadderOrder Nc fabc
  set K := ymMomContQuarticLadderConst Nc fabc 0
  set B : ℝ := K * (C + 1 : ℝ) ^ L
  have hB : 0 ≤ B := mul_nonneg (ymMomContQuarticLadderConst_nonneg Nc fabc 0) (by positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B)
  intro x
  have hxcore : (x : L2d (3 + 3 * Nc)) ∈ polyGaussCore (d := 3 + 3 * Nc) :=
    ymMomCont_polyWindow_le_core Nc C x.2
  let q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
    (coreRepPoly (d := 3 + 3 * Nc)).equiv.symm
      ⟨(x : L2d (3 + 3 * Nc)), hxcore⟩
  have hqval : (x : L2d (3 + 3 * Nc)) = pgLp q :=
    (coreRepPoly (d := 3 + 3 * Nc)).coe_symm ⟨(x : L2d (3 + 3 * Nc)), hxcore⟩
  have hap : ymMomContQuarticWindowOp Nc fabc C x =
      ymMomContQuarticHam Nc fabc ⟨(x : L2d (3 + 3 * Nc)), hxcore⟩ := by
    simp only [ymMomContQuarticWindowOp, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, Submodule.inclusion_apply]
  have hT : ymMomContQuarticWindowOp Nc fabc C x =
      pgLp (ymMomContQuarticPolyHam Nc fabc q) := by
    rw [hap]
    have h2 := ymMomContQuarticHam_pgLp Nc fabc q
    simpa [← hqval] using h2
  have hstep1 : hn 0 (pgLp (ymMomContQuarticPolyHam Nc fabc q)) ≤
      ENNReal.ofReal K * hn L (pgLp q) := by
    have h := hn_ymMomContQuartic_le Nc fabc 0 q
    simpa [L, K, zero_add] using h
  have hstep2 : hn L (pgLp q) ≤
      (((C + 1 : ℕ) : ℝ≥0∞) ^ L) * hn 0 (pgLp q) := by
    have hmem : pgLp q ∈ polyWindow (3 + 3 * Nc) C := hqval ▸ x.2
    exact hn_polyWindow_le (d := 3 + 3 * Nc) (by omega) L C hmem
  have hstep3 : hn L (pgLp q) ≤ ENNReal.ofReal ((C + 1 : ℝ) ^ L) * hn 0 (pgLp q) := by
    refine hstep2.trans ?_
    have h1 : ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    have hcast : (((C + 1 : ℕ) : ℝ≥0∞) ^ L) = ENNReal.ofReal ((C + 1 : ℝ) ^ L) := by
      rw [h1, ← ENNReal.ofReal_pow (by positivity)]
      norm_num
    rw [hcast]
  have hbound : hn 0 (pgLp (ymMomContQuarticPolyHam Nc fabc q)) ≤
      ENNReal.ofReal B * hn 0 (pgLp q) := by
    calc hn 0 (pgLp (ymMomContQuarticPolyHam Nc fabc q))
        ≤ ENNReal.ofReal K * hn L (pgLp q) := hstep1
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((C + 1 : ℝ) ^ L) * hn 0 (pgLp q)) := by
          gcongr
      _ = ENNReal.ofReal B * hn 0 (pgLp q) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (ymMomContQuarticLadderConst_nonneg Nc fabc 0)]
  rw [hT]
  have hnorm0 : hn 0 (pgLp q) = ENNReal.ofReal (‖(x : L2d (3 + 3 * Nc))‖ ^ 2) := by
    rw [← hqval, hn_zero_eq]
  rw [hn_zero_eq, hnorm0, ← ENNReal.ofReal_mul hB] at hbound
  have hsq : ‖pgLp (ymMomContQuarticPolyHam Nc fabc q)‖ ^ 2 ≤
      B * ‖(x : L2d (3 + 3 * Nc))‖ ^ 2 := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (sq_nonneg (‖pgLp (ymMomContQuarticPolyHam Nc fabc q)‖)),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ B * ‖(x : L2d (3 + 3 * Nc))‖ ^ 2)] at hreal
    exact hreal
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hsqrt2 : ‖pgLp (ymMomContQuarticPolyHam Nc fabc q)‖ ≤
      Real.sqrt B * ‖(x : L2d (3 + 3 * Nc))‖ := by
    calc ‖pgLp (ymMomContQuarticPolyHam Nc fabc q)‖
        ≤ Real.sqrt (B * ‖(x : L2d (3 + 3 * Nc))‖ ^ 2) := hsqrt
      _ = Real.sqrt B * Real.sqrt (‖(x : L2d (3 + 3 * Nc))‖ ^ 2) :=
          Real.sqrt_mul hB _
      _ = Real.sqrt B * ‖(x : L2d (3 + 3 * Nc))‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  simpa using hsqrt2

set_option maxHeartbeats 4000000 in
-- transporting the extension and applying the boundary-band window bound need extra budget
/-- Explicit ladder bound for the discarded-block norm `D_C`. -/
theorem ymMomCont_free_truncDefect_norm_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T₀ : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext₀ : IsSelfAdjointExtension (ymMomContFreeHam Nc g fabc) T₀.op)
    (C : ℕ) (hC : 4 ≤ C)
    (hV₀ : polyWindow (3 + 3 * Nc) C ≤ T₀.domain) :
    ‖truncDefect T₀ (polyWindow (3 + 3 * Nc) C) hV₀‖ ≤
      Real.sqrt (ymMomContLadderConst Nc 0 fabc 0 *
        (C + 1 : ℝ) ^ ymMomContLadderOrder Nc 0 fabc) := by
  have hfree : ymMomContFreeHam Nc 0 fabc = ymMomContFreeHam Nc g fabc := rfl
  have hsum_eq : ymMomContFreeHam Nc 0 fabc +
      ((0 ^ 2 : ℝ) : ℂ) • ymMomContQuarticHam Nc fabc =
      ymMomContFreeHam Nc g fabc := by
    have hz : ((0 ^ 2 : ℝ) : ℂ) • ymMomContQuarticHam Nc fabc = 0 := by
      rw [zero_pow (two_ne_zero), Complex.ofReal_zero, zero_smul]
    rw [hz, add_zero]
    exact hfree
  have hsplit : (ymMomContModel Nc 0 fabc).innerHam =
      ymMomContFreeHam Nc g fabc := by
    rw [ymMomCont_innerHam_eq_free_add_g_sq_quartic Nc 0 fabc]
    exact hsum_eq
  have hext0 : IsSelfAdjointExtension (ymMomContModel Nc 0 fabc).innerHam T₀.op := by
    rw [hsplit]
    exact hext₀
  have hVstd := ymMomCont_polyWindow_le_domain Nc 0 fabc T₀ hext0 C
  have hVeq : hV₀ = hVstd := Subsingleton.elim _ _
  have hD := ymMomCont_window_truncDefect_norm_le Nc 0 fabc T₀ hext0 C 0 hC
  rw [hVeq]
  simpa only [mul_zero, zero_add, pow_zero, div_one] using hD

/-- Explicit residual estimate for the compressed free flow: both window
constants are bounded by the Hermite ladder constants. -/
theorem ymMomCont_truncated_free_flow_residual_bound_explicit (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T T₀ : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (hext₀ : IsSelfAdjointExtension (ymMomContFreeHam Nc g fabc) T₀.op)
    (C : ℕ) (hC : 4 ≤ C)
    (hV₀ : polyWindow (3 + 3 * Nc) C ≤ T₀.domain)
    {ψ : L2d (3 + 3 * Nc)} (hψ : ψ ∈ polyWindow (3 + 3 * Nc) C)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖T.stoneU t ψ -
        flow (truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀) t ψ‖ ≤
      (|g| ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
          (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) +
        Real.sqrt (ymMomContLadderConst Nc 0 fabc 0 *
          (C + 1 : ℝ) ^ ymMomContLadderOrder Nc 0 fabc)) * ‖ψ‖ * t := by
  have hbase := ymMomCont_truncated_free_flow_residual_bound Nc g fabc T T₀
    hext hext₀ C hV₀ hψ ht
  have hL := ymMomContQuarticWindowNorm_le Nc fabc C
  have hD := ymMomCont_free_truncDefect_norm_le Nc g fabc T₀ hext₀ C hC hV₀
  have hcoef : |g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C +
        ‖truncDefect T₀ (polyWindow (3 + 3 * Nc) C) hV₀‖ ≤
      |g| ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
          (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) +
        Real.sqrt (ymMomContLadderConst Nc 0 fabc 0 *
          (C + 1 : ℝ) ^ ymMomContLadderOrder Nc 0 fabc) := by
    gcongr
  calc ‖T.stoneU t ψ - flow (truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀) t ψ‖
      ≤ (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C +
          ‖truncDefect T₀ (polyWindow (3 + 3 * Nc) C) hV₀‖) * ‖ψ‖ * t := hbase
    _ ≤ (|g| ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
          (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) +
        Real.sqrt (ymMomContLadderConst Nc 0 fabc 0 *
          (C + 1 : ℝ) ^ ymMomContLadderOrder Nc 0 fabc)) * ‖ψ‖ * t := by
        gcongr

set_option maxHeartbeats 4000000 in
-- unfolding the two compressed generators to their polynomial actions needs extra budget
/-- Norm bound for the difference of the full and free compressed generators:
`‖P T P - P T₀ P‖ ≤ |g|² L_C`. -/
theorem ymMomCont_windowTrunc_sub_norm_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T T₀ : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (hext₀ : IsSelfAdjointExtension (ymMomContFreeHam Nc g fabc) T₀.op)
    (C : ℕ)
    (hV : polyWindow (3 + 3 * Nc) C ≤ T.domain)
    (hV₀ : polyWindow (3 + 3 * Nc) C ≤ T₀.domain) :
    ‖truncGen T (polyWindow (3 + 3 * Nc) C) hV -
        truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀‖ ≤
      |g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C := by
  set V := polyWindow (3 + 3 * Nc) C
  have hcoef : ‖((g ^ 2 : ℝ) : ℂ)‖ = |g| ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g), sq_abs]
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sq_nonneg |g|) (ymMomContQuarticWindowNorm_nonneg Nc fabc C))
  intro x
  let p : L2d (3 + 3 * Nc) := projOp V x
  have hpV : p ∈ V := projOp_apply_mem V x
  have hpcore : p ∈ polyGaussCore (d := 3 + 3 * Nc) :=
    ymMomCont_polyWindow_le_core Nc C hpV
  have hTval : opProj T V hV x = (ymMomContModel Nc g fabc).innerHam ⟨p, hpcore⟩ := by
    rw [opProj_apply]
    obtain ⟨h, he⟩ := hext.1 ⟨p, hpcore⟩
    have hsub : (⟨p, hV hpV⟩ : T.domain) = ⟨p, h⟩ := Subtype.ext rfl
    rw [hsub, he]
  have hT0val : opProj T₀ V hV₀ x = ymMomContFreeHam Nc g fabc ⟨p, hpcore⟩ := by
    rw [opProj_apply]
    obtain ⟨h, he⟩ := hext₀.1 ⟨p, hpcore⟩
    have hsub : (⟨p, hV₀ hpV⟩ : T₀.domain) = ⟨p, h⟩ := Subtype.ext rfl
    rw [hsub, he]
  have hdiff : opProj T V hV x - opProj T₀ V hV₀ x =
      ((g ^ 2 : ℝ) : ℂ) • ymMomContQuarticHam Nc fabc ⟨p, hpcore⟩ := by
    have hinner := DFunLike.congr_fun
      (ymMomCont_innerHam_eq_free_add_g_sq_quartic Nc g fabc) ⟨p, hpcore⟩
    rw [hTval, hT0val, hinner, LinearMap.add_apply, LinearMap.smul_apply,
      add_sub_cancel_left]
  change ‖projOp V (opProj T V hV x) - projOp V (opProj T₀ V hV₀ x)‖ ≤
    (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C) * ‖x‖
  rw [← map_sub, hdiff, map_smul, norm_smul, hcoef]
  have hnorm : ‖projOp V (ymMomContQuarticHam Nc fabc ⟨p, hpcore⟩)‖ ≤
      ymMomContQuarticWindowNorm Nc fabc C * ‖x‖ := by
    calc ‖projOp V (ymMomContQuarticHam Nc fabc ⟨p, hpcore⟩)‖
        ≤ ‖ymMomContQuarticHam Nc fabc ⟨p, hpcore⟩‖ :=
          V.norm_starProjection_apply_le _
      _ ≤ ymMomContQuarticWindowNorm Nc fabc C * ‖p‖ :=
          ymMomContQuarticHam_mem_window_le Nc fabc C hpV
      _ ≤ ymMomContQuarticWindowNorm Nc fabc C * ‖x‖ :=
          mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le x)
            (ymMomContQuarticWindowNorm_nonneg Nc fabc C)
  calc |g| ^ 2 * ‖projOp V (ymMomContQuarticHam Nc fabc ⟨p, hpcore⟩)‖
      ≤ |g| ^ 2 * (ymMomContQuarticWindowNorm Nc fabc C * ‖x‖) :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg |g|)
    _ = (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C) * ‖x‖ := by ring

set_option maxHeartbeats 20000000 in
-- combining the unbounded Stone flow, the two window compressions and the
-- bounded Dyson remainder needs a large elaboration budget
/-- **Unbounded flow vs finite-window Dyson expansion on `ymMomContModel`.**
On a vector in the polynomial window, the full Stone flow differs from the
`K`-th order Dyson partial sum of the compressed full and free generators by
the window cutoff defect plus an `O(|g|^{2(K+1)})` Dyson remainder. -/
theorem ymMomCont_unbounded_flow_window_dyson_error (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T T₀ : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (hext₀ : IsSelfAdjointExtension (ymMomContFreeHam Nc g fabc) T₀.op)
    (C K : ℕ)
    (hV : polyWindow (3 + 3 * Nc) C ≤ T.domain)
    (hV₀ : polyWindow (3 + 3 * Nc) C ≤ T₀.domain)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    ‖T.stoneU t x -
        BookProof.YangMillsDysonPerturbation.dysonPsi
          (truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀)
          (truncGen T (polyWindow (3 + 3 * Nc) C) hV -
            truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀) x K t‖ ≤
      ‖truncDefect T (polyWindow (3 + 3 * Nc) C) hV‖ * ‖x‖ * t +
        (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  set V := polyWindow (3 + 3 * Nc) C
  set B1 := truncGen T V hV
  set B0 := truncGen T₀ V hV₀
  set D := B1 - B0
  have hB1 : IsSelfAdjoint B1 := truncGen_isSelfAdjoint T V hV
  have hB0 : IsSelfAdjoint B0 := truncGen_isSelfAdjoint T₀ V hV₀
  have hD : IsSelfAdjoint D := by
    change star (B1 - B0) = B1 - B0
    rw [star_sub, hB1, hB0]
  have hsum : B0 + D = B1 := by
    dsimp only [D]
    abel
  have hdyson := BookProof.YangMillsDysonPerturbation.dyson_remainder_bound
    B0 D hB0 hD x K ht
  rw [hsum] at hdyson
  have hdyson' : ‖flow B1 t x -
      BookProof.YangMillsDysonPerturbation.dysonPsi B0 D x K t‖ ≤
      (‖D‖ * t) ^ (K + 1) * ‖x‖ / ((K + 1).factorial : ℝ) :=
    hdyson
  have hflow := norm_flow_truncGen_sub_stoneU_le T V hV t ht hx
  have hDnorm := ymMomCont_windowTrunc_sub_norm_le Nc g fabc T T₀ hext hext₀ C hV hV₀
  have hDle : ‖D‖ * t ≤ |g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t :=
    mul_le_mul_of_nonneg_right hDnorm ht
  have hpow : (‖D‖ * t) ^ (K + 1) ≤
      (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ (K + 1) :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) ht) hDle (K + 1)
  have hrem : (‖D‖ * t) ^ (K + 1) * ‖x‖ / ((K + 1).factorial : ℝ) ≤
      (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ (K + 1) /
        ((K + 1).factorial : ℝ) * ‖x‖ := by
    have hfact : (0 : ℝ) ≤ ((K + 1).factorial : ℝ) := by positivity
    calc (‖D‖ * t) ^ (K + 1) * ‖x‖ / ((K + 1).factorial : ℝ)
        = (‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖ := by ring
      _ ≤ (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ (K + 1) /
            ((K + 1).factorial : ℝ) * ‖x‖ := by
          gcongr
  calc ‖T.stoneU t x -
        BookProof.YangMillsDysonPerturbation.dysonPsi B0 D x K t‖
      = ‖(T.stoneU t x - flow B1 t x) +
          (flow B1 t x -
            BookProof.YangMillsDysonPerturbation.dysonPsi B0 D x K t)‖ := by
          congr 1
          abel
    _ ≤ ‖T.stoneU t x - flow B1 t x‖ +
          ‖flow B1 t x -
            BookProof.YangMillsDysonPerturbation.dysonPsi B0 D x K t‖ :=
        norm_add_le _ _
    _ ≤ ‖flow B1 t x - T.stoneU t x‖ + (‖D‖ * t) ^ (K + 1) * ‖x‖ /
          ((K + 1).factorial : ℝ) := by
        rw [norm_sub_rev (T.stoneU t x) (flow B1 t x)]
        exact add_le_add le_rfl hdyson'
    _ ≤ ‖truncDefect T V hV‖ * ‖x‖ * t +
          (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ (K + 1) /
            ((K + 1).factorial : ℝ) * ‖x‖ :=
        add_le_add hflow hrem

/-- First-order corrected version (`K = 1`) with the explicit ladder bound for
the quartic window norm: the Dyson remainder is `O(|g|⁴)` in the coupling. -/
theorem ymMomCont_unbounded_flow_window_dyson_error_first_order (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T T₀ : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (hext₀ : IsSelfAdjointExtension (ymMomContFreeHam Nc g fabc) T₀.op)
    (C : ℕ)
    (hV : polyWindow (3 + 3 * Nc) C ≤ T.domain)
    (hV₀ : polyWindow (3 + 3 * Nc) C ≤ T₀.domain)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    ‖T.stoneU t x -
        BookProof.YangMillsDysonPerturbation.dysonPsi
          (truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀)
          (truncGen T (polyWindow (3 + 3 * Nc) C) hV -
            truncGen T₀ (polyWindow (3 + 3 * Nc) C) hV₀) x 1 t‖ ≤
      ‖truncDefect T (polyWindow (3 + 3 * Nc) C) hV‖ * ‖x‖ * t +
        ((|g| ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
            (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) * t) ^ 2 /
          2) * ‖x‖ := by
  have h := ymMomCont_unbounded_flow_window_dyson_error Nc g fabc T T₀ hext hext₀
    C 1 hV hV₀ t ht hx
  have hL := ymMomContQuarticWindowNorm_le Nc fabc C
  have hLnn := ymMomContQuarticWindowNorm_nonneg Nc fabc C
  have hAnn : 0 ≤ g ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t :=
    mul_nonneg (mul_nonneg (sq_nonneg g) hLnn) ht
  have hbase : g ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t ≤
      g ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
        (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) * t := by
    have h1 := mul_le_mul_of_nonneg_right hL ht
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg g)
    calc g ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t
        = g ^ 2 * (ymMomContQuarticWindowNorm Nc fabc C * t) := by ring
      _ ≤ g ^ 2 * (Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
            (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) * t) := h2
      _ = g ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
            (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) * t := by ring
  have hpow : (g ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ 2 ≤
      (g ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
          (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) * t) ^ 2 :=
    pow_le_pow_left₀ hAnn hbase 2
  have hrem : (|g| ^ 2 * ymMomContQuarticWindowNorm Nc fabc C * t) ^ (1 + 1) /
        ((1 + 1).factorial : ℝ) * ‖x‖ ≤
      ((|g| ^ 2 * Real.sqrt (ymMomContQuarticLadderConst Nc fabc 0 *
          (C + 1 : ℝ) ^ ymMomContQuarticLadderOrder Nc fabc) * t) ^ 2 / 2) *
        ‖x‖ := by
    norm_num
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow (by norm_num)) (norm_nonneg x)
  exact h.trans (add_le_add le_rfl hrem)

private abbrev v (j a : Fin 3) : MvPolynomial (Fin 12) ℂ := X (aCoord 3 j a)

private lemma half4 (A B : MvPolynomial (Fin 12) ℂ) :
    C (1/2 : ℂ) * A * B * 2 = A * B := by
  have h : (C (1/2 : ℂ) : MvPolynomial (Fin 12) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 12) ℂ) = C (2 : ℂ) from (map_ofNat C 2).symm,
      ← map_mul]
    norm_num
  calc C (1/2 : ℂ) * A * B * 2 = (C (1/2 : ℂ) * 2) * (A * B) := by ring
    _ = A * B := by rw [h, one_mul]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_00 :
    commForm 3 1 su2Fabc 0 0 =
      v 1 1 * v 2 2 +
        -(v 1 2 * v 2 1) := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_01 :
    commForm 3 1 su2Fabc 0 1 =
      -(v 1 0 * v 2 2) +
        v 1 2 * v 2 0 := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_02 :
    commForm 3 1 su2Fabc 0 2 =
      v 1 0 * v 2 1 +
        -(v 1 1 * v 2 0) := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_10 :
    commForm 3 1 su2Fabc 1 0 =
      -(v 0 1 * v 2 2) +
        v 0 2 * v 2 1 := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_11 :
    commForm 3 1 su2Fabc 1 1 =
      v 0 0 * v 2 2 +
        -(v 0 2 * v 2 0) := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_12 :
    commForm 3 1 su2Fabc 1 2 =
      -(v 0 0 * v 2 1) +
        v 0 1 * v 2 0 := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_20 :
    commForm 3 1 su2Fabc 2 0 =
      v 0 1 * v 1 2 +
        -(v 0 2 * v 1 1) := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_21 :
    commForm 3 1 su2Fabc 2 1 =
      -(v 0 0 * v 1 2) +
        v 0 2 * v 1 0 := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]

set_option maxHeartbeats 2000000 in
private lemma commForm_su2_22 :
    commForm 3 1 su2Fabc 2 2 =
      v 0 0 * v 1 1 +
        -(v 0 1 * v 1 0) := by
  simp only [BookProof.YangMillsMomCont.commForm, BookProof.YangMillsMomCont.su2Fabc,
    Fin.sum_univ_three]
  norm_num [levi]
  simp only [smul_eq_C_mul]
  ring_nf
  rw [half4, half4]


private def monVars : Fin 27 → Fin 4 → Fin 3 × Fin 3 :=
  ![ ![(0, 0), (0, 0), (1, 1), (1, 1)],
     ![(0, 0), (0, 0), (1, 2), (1, 2)],
     ![(0, 0), (0, 0), (2, 1), (2, 1)],
     ![(0, 0), (0, 0), (2, 2), (2, 2)],
     ![(0, 0), (0, 1), (1, 0), (1, 1)],
     ![(0, 0), (0, 1), (2, 0), (2, 1)],
     ![(0, 0), (0, 2), (1, 0), (1, 2)],
     ![(0, 0), (0, 2), (2, 0), (2, 2)],
     ![(0, 1), (0, 1), (1, 0), (1, 0)],
     ![(0, 1), (0, 1), (1, 2), (1, 2)],
     ![(0, 1), (0, 1), (2, 0), (2, 0)],
     ![(0, 1), (0, 1), (2, 2), (2, 2)],
     ![(0, 1), (0, 2), (1, 1), (1, 2)],
     ![(0, 1), (0, 2), (2, 1), (2, 2)],
     ![(0, 2), (0, 2), (1, 0), (1, 0)],
     ![(0, 2), (0, 2), (1, 1), (1, 1)],
     ![(0, 2), (0, 2), (2, 0), (2, 0)],
     ![(0, 2), (0, 2), (2, 1), (2, 1)],
     ![(1, 0), (1, 0), (2, 1), (2, 1)],
     ![(1, 0), (1, 0), (2, 2), (2, 2)],
     ![(1, 0), (1, 1), (2, 0), (2, 1)],
     ![(1, 0), (1, 2), (2, 0), (2, 2)],
     ![(1, 1), (1, 1), (2, 0), (2, 0)],
     ![(1, 1), (1, 1), (2, 2), (2, 2)],
     ![(1, 1), (1, 2), (2, 1), (2, 2)],
     ![(1, 2), (1, 2), (2, 0), (2, 0)],
     ![(1, 2), (1, 2), (2, 1), (2, 1)]]

private def monCoeffWInt : Fin 27 → ℤ :=
  ![1, 1, 1, 1, -2, -2, -2, -2, 1, 1, 1, 1, -2, -2, 1, 1, 1, 1,
    1, 1, -2, -2, 1, 1, -2, 1, 1]

private def monCoeffW : Fin 27 → ℂ := fun k => (monCoeffWInt k : ℂ)

private def monCoord (k : Fin 27) (r : Fin 4) : Fin 12 :=
  aCoord 3 (monVars k r).1 (monVars k r).2

private def monFun (k : Fin 27) (c : Fin 12) : ℕ :=
  (if monCoord k 0 = c then 1 else 0) +
  (if monCoord k 1 = c then 1 else 0) +
  (if monCoord k 2 = c then 1 else 0) +
  (if monCoord k 3 = c then 1 else 0)

private noncomputable def monExp (k : Fin 27) : Fin 12 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (monFun k)

private lemma monFun_injective : Function.Injective monFun := by decide

private lemma monExp_injective : Function.Injective monExp := by
  intro a b h
  apply monFun_injective
  have h' := congrArg Finsupp.equivFunOnFinite h
  simpa [monExp] using h'

private lemma monExp_eq_singles (k : Fin 27) :
    monExp k = Finsupp.single (monCoord k 0) 1 +
      Finsupp.single (monCoord k 1) 1 +
      Finsupp.single (monCoord k 2) 1 +
      Finsupp.single (monCoord k 3) 1 := by
  apply Finsupp.equivFunOnFinite.injective
  funext c
  rw [Finsupp.equivFunOnFinite_apply, Finsupp.equivFunOnFinite_apply]
  change monFun k c =
    ((Finsupp.single (monCoord k 0) 1 + Finsupp.single (monCoord k 1) 1 +
      Finsupp.single (monCoord k 2) 1 +
      Finsupp.single (monCoord k 3) 1) : Fin 12 →₀ ℕ) c
  simp [monFun, Finsupp.add_apply, Finsupp.single_apply]

private lemma monomial_four (c : ℂ) (i j k l : Fin 12) :
    monomial (Finsupp.single i 1 + Finsupp.single j 1 +
      Finsupp.single k 1 + Finsupp.single l 1) c =
      C c * X i * X j * X k * X l := by
  rw [MvPolynomial.C_apply]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  congr 1
  ac_rfl

private lemma monomial_monExp (k : Fin 27) (c : ℂ) :
    monomial (monExp k) c =
      C c * v (monVars k 0).1 (monVars k 0).2 *
        v (monVars k 1).1 (monVars k 1).2 *
        v (monVars k 2).1 (monVars k 2).2 *
        v (monVars k 3).1 (monVars k 3).2 := by
  rw [monExp_eq_singles k]
  have h := monomial_four c (monCoord k 0) (monCoord k 1)
    (monCoord k 2) (monCoord k 3)
  simpa [monCoord, v, mul_assoc] using h

private lemma sum_fin27_expand {M : Type*} [AddCommMonoid M] (f : Fin 27 → M) :
    (∑ k : Fin 27, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 +
      f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 := by
  let g : ℕ → M := fun n => if h : n < 27 then f ⟨n, h⟩ else 0
  have h1 : (∑ k : Fin 27, f k) = ∑ k : Fin 27, g k := by
    refine Finset.sum_congr rfl ?_
    intro k _
    simp [g, k.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g 27]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [g, add_assoc]

-- Large finite sum expansion needs a raised heartbeat limit.
set_option maxHeartbeats 30000000 in
private lemma su2QuarticSum_eq_monomialSum :
    (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2) =
      ∑ k : Fin 27, monomial (monExp k) (monCoeffW k) := by
  simp only [Fin.sum_univ_three, commForm_su2_00, commForm_su2_01,
    commForm_su2_02, commForm_su2_10, commForm_su2_11, commForm_su2_12,
    commForm_su2_20, commForm_su2_21, commForm_su2_22]
  rw [sum_fin27_expand (fun k => monomial (monExp k) (monCoeffW k))]
  simp [monomial_monExp, monCoeffW, monCoeffWInt, monVars, v]
  simp only [map_ofNat]
  ring



private lemma unitCommForm_su2_index (i a : Fin 3) :
    unitCommForm 3 su2Fabc (finProdFinEquiv (m := 3) (n := 3) (i, a)) =
      commForm 3 1 su2Fabc i a := by
  simp [unitCommForm]

private lemma sum_fin9_su2 (f : Fin 9 → MvPolynomial (Fin 12) ℂ) :
    (∑ q : Fin 9, f q) = ∑ i : Fin 3, ∑ a : Fin 3,
      f (finProdFinEquiv (m := 3) (n := 3) (i, a)) := by
  rw [← Fintype.sum_prod_type (fun x : Fin 3 × Fin 3 =>
    f (finProdFinEquiv (m := 3) (n := 3) x))]
  exact (Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 3)) f).symm

private lemma quarticPoly_eq_half_smul_sum :
    ymMomContQuarticPoly 3 su2Fabc =
      (((1 / 2 : ℝ)) : ℂ) •
        (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2) := by
  unfold ymMomContQuarticPoly
  rw [sum_fin9_su2]
  simp only [unitCommForm_su2_index, pow_two]

private lemma monCoeffWInt_ne_zero : ∀ k : Fin 27, monCoeffWInt k ≠ 0 := by
  decide

private lemma monCoeffW_ne_zero (k : Fin 27) : monCoeffW k ≠ 0 := by
  intro h
  apply monCoeffWInt_ne_zero k
  have h' : (monCoeffWInt k : ℂ) = 0 := by simpa [monCoeffW] using h
  exact_mod_cast h'

private lemma quarticCoeff_su2 (s : Fin 12 →₀ ℕ) :
    MvPolynomial.coeff s
        (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2) =
      ∑ k : Fin 27, if monExp k = s then monCoeffW k else 0 := by
  rw [su2QuarticSum_eq_monomialSum]
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

private lemma quarticSum_mem_support_iff (s : Fin 12 →₀ ℕ) :
    s ∈ (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2).support ↔
      ∃ k : Fin 27, monExp k = s := by
  rw [MvPolynomial.mem_support_iff, quarticCoeff_su2]
  constructor
  · intro h
    by_contra hno
    push_neg at hno
    have h0 : (∑ k : Fin 27, if monExp k = s then monCoeffW k else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k _
      simp [hno k]
    exact h h0
  · rintro ⟨k, rfl⟩
    rw [Finset.sum_eq_single k]
    · simpa using monCoeffW_ne_zero k
    · intro j _ hjk
      have hne : monExp j ≠ monExp k := fun h => hjk (monExp_injective h)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

private lemma quarticSum_support_su2 :
    (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2).support =
      Finset.univ.image monExp := by
  ext s
  rw [quarticSum_mem_support_iff, Finset.mem_image]
  simp

private lemma quarticSum_coeff_su2 (k : Fin 27) :
    MvPolynomial.coeff (monExp k)
        (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2) =
      monCoeffW k := by
  rw [quarticCoeff_su2]
  rw [Finset.sum_eq_single k]
  · simpa using monCoeffW_ne_zero k
  · intro j _ hjk
    have hne : monExp j ≠ monExp k := fun h => hjk (monExp_injective h)
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk


private lemma monExp_degree_su2 (k : Fin 27) : (monExp k).degree = 4 := by
  rw [monExp_eq_singles k]
  simp [Finsupp.degree_single]

private lemma quarticPoly_support_su2 :
    (ymMomContQuarticPoly 3 su2Fabc).support =
      Finset.univ.image monExp := by
  rw [quarticPoly_eq_half_smul_sum]
  have ha : (((1 / 2 : ℝ)) : ℂ) ≠ 0 := by norm_num
  have hsupp :
      ((((1 / 2 : ℝ)) : ℂ) •
        (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2)).support =
      (∑ i : Fin 3, ∑ a : Fin 3, commForm 3 1 su2Fabc i a ^ 2).support := by
    ext s
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_smul]
    simp only [smul_eq_mul]
    constructor
    · intro h hc
      exact h (by simp [hc])
    · intro h
      exact mul_ne_zero ha h
  rw [hsupp, quarticSum_support_su2]

private lemma quarticPoly_support_card_su2 :
    (ymMomContQuarticPoly 3 su2Fabc).support.card = 27 := by
  rw [quarticPoly_support_su2, Finset.card_image_of_injective _ monExp_injective]
  simp

private lemma quarticPoly_coeff_su2 (k : Fin 27) :
    MvPolynomial.coeff (monExp k) (ymMomContQuarticPoly 3 su2Fabc) =
      (((1 / 2 : ℝ)) : ℂ) * monCoeffW k := by
  rw [quarticPoly_eq_half_smul_sum, MvPolynomial.coeff_smul]
  simp [smul_eq_mul, quarticSum_coeff_su2 k]

private lemma cxProd_zero_four : cxProd 0 4 = 4320 := by
  norm_num [cxProd, cx, Finset.prod_range_succ]


private lemma monCoeffWInt_sq_sum : (∑ k : Fin 27, (monCoeffWInt k) ^ 2) = 54 := by
  decide

private lemma norm_sq_coeff_formula (k : Fin 27) :
    ‖(((1 / 2 : ℝ)) : ℂ) * monCoeffW k‖ ^ 2 =
      (1 / 4 : ℝ) * ((monCoeffWInt k : ℝ) ^ 2) := by
  rw [norm_mul, mul_pow]
  have h1 : ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h2 : ‖monCoeffW k‖ ^ 2 = ((monCoeffWInt k : ℝ) ^ 2) := by
    have hcast : monCoeffW k = ((monCoeffWInt k : ℝ) : ℂ) := by
      simp [monCoeffW]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

private lemma sum_coeff_norm_sq_su2 :
    (∑ k : Fin 27,
      ‖MvPolynomial.coeff (monExp k) (ymMomContQuarticPoly 3 su2Fabc)‖ₑ ^ 2) =
      ENNReal.ofReal (27 / 2) := by
  have hterm : ∀ k : Fin 27,
      ‖MvPolynomial.coeff (monExp k) (ymMomContQuarticPoly 3 su2Fabc)‖ₑ ^ 2 =
        ENNReal.ofReal (‖(((1 / 2 : ℝ)) : ℂ) * monCoeffW k‖ ^ 2) := by
    intro k
    rw [quarticPoly_coeff_su2 k, ← ofReal_norm_eq_enorm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  congr 1
  have hsum : (∑ k : Fin 27, ‖(((1 / 2 : ℝ)) : ℂ) * monCoeffW k‖ ^ 2) =
      ∑ k : Fin 27, (1 / 4 : ℝ) * ((monCoeffWInt k : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_sq_coeff_formula k]
  rw [hsum, ← Finset.mul_sum]
  have h54int := monCoeffWInt_sq_sum
  have h54 : (∑ k : Fin 27, ((monCoeffWInt k : ℝ) ^ 2)) = 54 := by
    exact_mod_cast h54int
  rw [h54]
  norm_num


-- Kernel reduction of the finite SU(2) polynomial bound needs a raised heartbeat limit.
set_option maxHeartbeats 4000000 in
private lemma polyBound_su2 :
    polyBound 0 (ymMomContQuarticPoly 3 su2Fabc) =
      (7827577896960 : ℝ≥0∞) := by
  classical
  unfold polyBound
  rw [quarticPoly_support_card_su2]
  have hsum : (∑ s ∈ (ymMomContQuarticPoly 3 su2Fabc).support,
      ‖MvPolynomial.coeff s (ymMomContQuarticPoly 3 su2Fabc)‖ₑ ^ 2 *
        cxProd 0 s.degree) =
      ∑ k : Fin 27,
        ‖MvPolynomial.coeff (monExp k) (ymMomContQuarticPoly 3 su2Fabc)‖ₑ ^ 2 *
          4320 := by
    rw [quarticPoly_support_su2, Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [quarticPoly_coeff_su2 k, monExp_degree_su2 k, cxProd_zero_four]
    · intro x _ y _ h
      exact monExp_injective h
  rw [hsum]
  rw [← Finset.sum_mul]
  rw [sum_coeff_norm_sq_su2]
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ 27) = (2 : ℝ≥0∞) ^ 27 := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [ENNReal.ofReal_ofNat]
  rw [← h2]
  have h4320 : ENNReal.ofReal (4320 : ℝ) = (4320 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_ofNat]
  rw [← h4320]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27 / 2)]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 27)]
  norm_num [ENNReal.ofReal_ofNat]


lemma ymMomContQuarticLadderConst_su2 :
    ymMomContQuarticLadderConst 3 su2Fabc 0 = 7827577896960 := by
  unfold ymMomContQuarticLadderConst
  rw [polyBound_su2]
  norm_num

end

end BookProof.YangMillsMomContTruncatedPerturbation
