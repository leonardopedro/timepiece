import BookProof.Qym.ChapterYangMillsK0ExcitationGap

open MeasureTheory Complex BookProof.HermiteProductCore
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical BookProof.HashimotoShiftInvert
open BookProof.YangMillsFriedrichs BookProof.FarisLavine
open BookProof.FriedrichsFormGap BookProof.SecondQuantizationFriedrichs
open scoped InnerProductSpace

noncomputable section
namespace BookProof.YangMillsK0ExcitationGap

/-- The Friedrichs resolvent `(P + 1)^{-1}` inherits a top-of-numerical-range bound from a
core form gap `mu`: `Re⟪u, (P+1)^{-1}u⟫ ≤ (1+mu)^{-1}‖u‖²`. -/
theorem friedrichsResolvent_numericalRange_bound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F) {mu : ℝ} (hmu : 0 ≤ mu)
    (hcore : ∀ x : P.dom, mu * ‖(x : F)‖ ^ 2 ≤ quadForm P.op x) :
    ∀ u : F,
      (inner ℂ u (friedrichsResolvent P u)).re ≤
        (1 / (mu + 1)) * ‖u‖ ^ 2 := by
  intro u
  let R := friedrichsResolvent P
  have hq : (inner ℂ u (R u)).re = ‖formRiesz P u‖ ^ 2 := by
    rw [inner_friedrichsResolvent]
    exact BookProof.FriedrichsExtension.re_inner_self (F := FormSpace P) (formRiesz P u)
  have hq_nonneg : 0 ≤ (inner ℂ u (R u)).re := by
    rw [hq]
    positivity
  have hspec := formSpace_norm_bound P hcore (formRiesz P u)
  rw [← friedrichsResolvent_apply P u] at hspec
  have hlower : (mu + 1) * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
    rw [hq]
    have hrew : (mu + 1) * ‖R u‖ ^ 2 = (1 + mu) * ‖R u‖ ^ 2 := by ring
    rw [hrew]
    exact hspec
  have hupper : (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := by
    calc (inner ℂ u (R u)).re ≤ ‖inner ℂ u (R u)‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖R u‖ := norm_inner_le_norm _ _
  have h1mu : 0 < mu + 1 := by linarith
  have hnormR : ‖R u‖ ≤ ‖u‖ / (mu + 1) := by
    by_cases ht : ‖R u‖ = 0
    · rw [ht]
      positivity
    · have htpos : 0 < ‖R u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
      have hle : (1 + mu) * ‖R u‖ ≤ ‖u‖ := by
        have hmul : ((mu + 1) * ‖R u‖ - ‖u‖) * ‖R u‖ ≤ 0 := by
          nlinarith [hlower.trans hupper, norm_nonneg (R u), norm_nonneg u]
        have hnonpos : (mu + 1) * ‖R u‖ - ‖u‖ ≤ 0 := by
          by_contra hpos
          push_neg at hpos
          have := mul_pos hpos htpos
          linarith
        linarith
      rw [le_div_iff₀ h1mu]
      linarith
  calc (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := hupper
    _ ≤ ‖u‖ * (‖u‖ / (mu + 1)) :=
        mul_le_mul_of_nonneg_left hnormR (norm_nonneg u)
    _ = (1 / (mu + 1)) * ‖u‖ ^ 2 := by
        field_simp

/-- An eigenvector of the Friedrichs operator at `mu` is an eigenvector of `(P + 1)^{-1}`
at `1 / (mu + 1)`. -/
theorem friedrichsOp_eigen_to_resolvent_eigen {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F))
    {y : friedrichsDomain P} {mu : ℝ} (hmu1 : mu + 1 ≠ 0)
    (heig : friedrichsOp P hdense y = (mu : ℂ) • (y : F)) :
    friedrichsResolvent P (y : F) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (y : F) := by
  have hpre : preim (friedrichsResolvent P) y =
      ((mu + 1 : ℝ) : ℂ) • (y : F) := by
    rw [friedrichsOp_apply] at heig
    have h1 : preim (friedrichsResolvent P) y =
        (mu : ℂ) • (y : F) + ((1 : ℝ) : ℂ) • (y : F) := by
      rw [sub_eq_iff_eq_add] at heig
      exact heig
    rw [h1, ← add_smul]
    congr 1
    push_cast
    ring
  have hRpre : friedrichsResolvent P (preim (friedrichsResolvent P) y) = (y : F) :=
    preim_spec _ y
  rw [hpre, map_smul] at hRpre
  have hne : ((mu + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu1
  have hscale : friedrichsResolvent P (y : F) =
      (((mu + 1 : ℝ) : ℂ)⁻¹) • (y : F) := by
    calc friedrichsResolvent P (y : F)
        = ((((mu + 1 : ℝ) : ℂ)⁻¹) * ((mu + 1 : ℝ) : ℂ)) •
            friedrichsResolvent P (y : F) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (((mu + 1 : ℝ) : ℂ)⁻¹) •
            (((mu + 1 : ℝ) : ℂ) • friedrichsResolvent P (y : F)) := by
          rw [smul_smul]
      _ = (((mu + 1 : ℝ) : ℂ)⁻¹) • (y : F) := by rw [hRpre]
  have hcoef : ((1 / (mu + 1) : ℝ) : ℂ) = (((mu + 1 : ℝ) : ℂ))⁻¹ := by
    rw [one_div, Complex.ofReal_inv]
  rw [hcoef]
  exact hscale

set_option maxHeartbeats 2000000 in
/-- **Conditional ground-state simplicity from positivity improving of the Friedrichs
resolvent.**  If the `k = 0` inner realization has form gap `mu > 0`, its Friedrichs
resolvent `(H + 1)^{-1}` is positivity improving and conjugation invariant, and a
nonnegative unit `mu`-eigenvector exists, then the ground eigenspace at `mu` is
one-dimensional (`HasK0InnerSimpleGroundState`). -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hconj : ∀ f : L2d (3 * Nc),
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) (star f) =
        star ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Nonnegative (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  let P := ymK0PosSymOp Nc g fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hcore : ∀ x : P.dom, mu * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P.op x := by
    intro x
    obtain ⟨hdom, hop⟩ :=
      (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 x
    have hx : (x : L2d (3 * Nc)) ∈ A.domain := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hdom
    have hb := hgap ⟨(x : L2d (3 * Nc)), hx⟩
    have hquad : quadForm A.op ⟨(x : L2d (3 * Nc)), hx⟩ = quadForm P.op x := by
      simp only [quadForm]
      have hop' : A.op ⟨(x : L2d (3 * Nc)), hx⟩ = P.op x := by
        simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hop
      rw [hop']
    rwa [hquad] at hb
  have hmax : ∀ u : L2d (3 * Nc),
      (inner ℂ u (R u)).re ≤ (1 / (mu + 1)) * ‖u‖ ^ 2 :=
    friedrichsResolvent_numericalRange_bound P hmu.le hcore
  have heigR : ∀ y : A.domain, A.op y = (mu : ℂ) • (y : L2d (3 * Nc)) →
      R (y : L2d (3 * Nc)) =
        ((1 / (mu + 1) : ℝ) : ℂ) • (y : L2d (3 * Nc)) := by
    intro y hy
    have hyeig : friedrichsOp P hdense y = (mu : ℂ) • (y : L2d (3 * Nc)) := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hy
    have h := friedrichsOp_eigen_to_resolvent_eigen P hdense
      (by linarith : mu + 1 ≠ 0) hyeig
    simpa only [R] using h
  obtain ⟨ψ, hψnorm, hψeig, hψnonneg⟩ := hex
  have hψeigR : R (ψ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) :=
    heigR ψ hψeig
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψnorm
    simp at hψnorm
  have hψpos : L2StrictlyPositive (ψ : L2d (3 * Nc)) := by
    have hRψpos : L2StrictlyPositive (R (ψ : L2d (3 * Nc))) :=
      hRpos (ψ : L2d (3 * Nc)) hψnonneg hψne
    have hsc := l2StrictlyPositive_smul_of_pos (by linarith : (0 : ℝ) < 1 + mu) hRψpos
    have hscale : (((1 + mu : ℝ) : ℂ) • R (ψ : L2d (3 * Nc))) =
        (ψ : L2d (3 * Nc)) := by
      rw [hψeigR, smul_smul]
      have hmul : ((1 + mu : ℝ) : ℂ) * ((1 / (mu + 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hreal : (1 + mu : ℝ) * (1 / (mu + 1)) = 1 := by
          field_simp
          ring
        rw [hreal, Complex.ofReal_one]
      rw [hmul, one_smul]
    rwa [hscale] at hsc
  refine ⟨ψ, hψnorm, hψeig, fun φ hφeig => ?_⟩
  have hφeigR : R (φ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (φ : L2d (3 * Nc)) :=
    heigR φ hφeig
  exact l2_eigenvector_proportional_of_positivityImproving_conjInvariant
    hRpos hconj hψpos hψeigR hφeigR hmax

end BookProof.YangMillsK0ExcitationGap
