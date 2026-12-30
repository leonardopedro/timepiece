import BookProof.Phi4.ChapterScalarPairedResponsePath

/-!
# Generic charge bound from constant residual and inner-product bounds

This module proves the elementary integral reduction used by the paired-response
charge estimates: if the continuous residual and the Duhamel inner product have
constant bounds `R` and `C` on `[0, t]`, then the charge is bounded explicitly.
-/

namespace BookProof.Phi4.PairedResponsePath

open BookProof.Phi4
open BookProof.Phi4.PairedResponsePath
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open MeasureTheory
open scoped InnerProductSpace Topology
open intervalIntegral

lemma paired_inner_integral_le_const
    {path res : ℝ → L2d 4} {t C : ℝ} (ht : 0 ≤ t) (_hC : 0 ≤ C)
    (hcont : Continuous (fun s : ℝ =>
      ⟪conjL2 4 (path (t - s)), res s⟫_ℂ))
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ ≤ C) :
    ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ ≤ C * t := by
  calc ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖
      ≤ ∫ s in (0 : ℝ)..t, ‖⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _s in (0 : ℝ)..t, C :=
        intervalIntegral.integral_mono_on ht
          (hcont.norm.intervalIntegrable 0 t)
          (_root_.intervalIntegrable_const (a := (0:ℝ)) (b := t)) hbound
    _ = C * t := by
        rw [intervalIntegral.integral_const]
        simp [sub_eq_add_neg, mul_comm]

lemma paired_residual_integral_le_const
    {res : ℝ → L2d 4} {t R : ℝ} (ht : 0 ≤ t) (_hR : 0 ≤ R)
    (hcont : Continuous (fun s : ℝ => ‖res s‖))
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖res s‖ ≤ R) :
    ∫ s in (0 : ℝ)..t, ‖res s‖ ≤ R * t := by
  calc ∫ s in (0 : ℝ)..t, ‖res s‖
      ≤ ∫ _s in (0 : ℝ)..t, R :=
        intervalIntegral.integral_mono_on ht
          (hcont.intervalIntegrable 0 t)
          (_root_.intervalIntegrable_const (a := (0:ℝ)) (b := t)) hbound
    _ = R * t := by
        rw [intervalIntegral.integral_const]
        simp [sub_eq_add_neg, mul_comm]

lemma paired_double_integral_le_const
    {res : ℝ → L2d 4} {t leak R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hleak : 0 ≤ leak) (hcont : Continuous res)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖res s‖ ≤ R) :
    ∫ s in (0 : ℝ)..t,
        (leak + ∫ u in (0 : ℝ)..(t - s), ‖res u‖) * ‖res s‖
      ≤ leak * (R * t) + R ^ 2 * t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun s => ‖res s‖
  have hfcont : Continuous f := by
    simpa [f] using hcont.norm
  have hinner_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∫ u in (0 : ℝ)..(t - s), f u ≤ R * (t - s) := by
    intro s hs
    have hsub : 0 ≤ t - s := by linarith [hs.2]
    calc ∫ u in (0 : ℝ)..(t - s), f u
        ≤ ∫ _u in (0 : ℝ)..(t - s), R := by
          refine intervalIntegral.integral_mono_on hsub
            (hfcont.intervalIntegrable _ _)
            (_root_.intervalIntegrable_const (a := (0:ℝ)) (b := t - s)) ?_
          intro u hu
          exact hbound u ⟨hu.1, by
            have : u ≤ t - s := hu.2
            linarith [hs.1]⟩
      _ = R * (t - s) := by
          rw [intervalIntegral.integral_const]
          simp [sub_eq_add_neg, mul_comm]
  have hleft : IntervalIntegrable (fun s : ℝ =>
      (leak + ∫ u in (0 : ℝ)..(t - s), f u) * f s) volume 0 t := by
    have hprim : Continuous (fun s : ℝ =>
        ∫ u in (0 : ℝ)..(t - s), f u) :=
      (intervalIntegral.continuous_primitive
        (fun a b => hfcont.intervalIntegrable a b) 0).comp
        (continuous_const.sub continuous_id)
    exact ((continuous_const.add hprim).mul hfcont).intervalIntegrable 0 t
  let g : ℝ → ℝ := fun s => (leak + R * (t - s)) * R
  have hgc : Continuous g := by
    unfold g
    fun_prop
  have hright : IntervalIntegrable g volume 0 t := hgc.intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t,
      (leak + ∫ u in (0 : ℝ)..(t - s), f u) * f s ≤
      ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_mono_on ht hleft hright ?_
    intro s hs
    have h1 := hinner_le s hs
    have h2 := hbound s hs
    have hinner_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(t - s), f u := by
      refine intervalIntegral.integral_nonneg (by linarith [hs.2]) ?_
      intro u _ ; exact norm_nonneg _
    have hfac : leak + ∫ u in (0 : ℝ)..(t - s), f u ≤
        leak + R * (t - s) := by linarith
    have hfac_nonneg : 0 ≤ leak + R * (t - s) := by
      have : 0 ≤ t - s := by linarith [hs.2]
      positivity
    exact mul_le_mul hfac h2 (norm_nonneg _) hfac_nonneg
  have hgint : ∫ s in (0 : ℝ)..t, g s =
      leak * (R * t) + R ^ 2 * t ^ 2 / 2 := by
    have hfun : g = fun s : ℝ => leak * R + R^2 * t - R^2 * s := by
      funext s; unfold g; ring
    rw [hfun]
    have h1 : IntervalIntegrable (fun s : ℝ => leak * R + R^2 * t)
        volume 0 t := _root_.intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ => R^2 * s) volume 0 t :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 t
    rw [intervalIntegral.integral_sub h1 h2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        intro x _
        have h := (hasDerivAt_pow 2 x)
        convert h.div_const 2 using 1
        ring
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => y ^ 2 / 2) (f' := fun y : ℝ => y)
        hderiv (continuous_id.intervalIntegrable 0 t))
    rw [hid]
    simp only [smul_eq_mul]
    ring
  exact hmono.trans (le_of_eq hgint)

lemma pairedCharge_le_of_constant_bounds
    {path res : ℝ → L2d 4} {t leak C R seedNorm : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hR : 0 ≤ R) (hleak : 0 ≤ leak)
    (hpath : Continuous path) (hres : Continuous res)
    (hInner : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ ≤ C)
    (hRes : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖res s‖ ≤ R) :
    leak * seedNorm +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t,
        (leak + ∫ u in (0 : ℝ)..(t - s), ‖res u‖) * ‖res s‖
      ≤ leak * seedNorm + C * t + leak * (R * t) + R ^ 2 * t ^ 2 / 2 := by
  have hinner_cont : Continuous (fun s : ℝ =>
      ⟪conjL2 4 (path (t - s)), res s⟫_ℂ) := by
    have hpath' : Continuous (fun s : ℝ => path (t - s)) :=
      hpath.comp (continuous_const.sub continuous_id)
    exact (conjL2CLM 4).continuous.comp hpath' |>.inner hres
  have hmain := paired_inner_integral_le_const (path := path) (res := res)
    (t := t) (C := C) ht hC hinner_cont hInner
  have hdouble := paired_double_integral_le_const (res := res) (t := t)
    (leak := leak) (R := R) ht hR hleak hres hRes
  linarith

end BookProof.Phi4.PairedResponsePath
