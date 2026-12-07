import Mathlib
import BookProof.OSReconstruction.MultiplierSelfAdjoint
import BookProof.OSReconstruction.ChapterBridgeGapInvariance

/-!
# A model-specific gap theorem: the multiplier Hamiltonian under a density gap

`C9Separation.lean` records what a `FlowGap` *does* and what it does not buy, and the audit of
`CONSOLIDATED_PLAN.md` 2026-12-06g records the gap it leaves open: *no gap theorem for a specific
interacting model*.  `MultiplierSelfAdjoint` already proves the conditional half — if the
Hamiltonian density `f` is bounded below by `δ > 0` off its zero set, then the flow converges to the
density-kernel projection at rate `e^{−τδ}` in operator norm
(`norm_flowOfHCLM_sub_limitProjection`).  This module turns that estimate into the statements a gap
theorem is expected to make, for the model rather than for an abstract flow:

* `limitMulL2_eq_zero` / `limitProjection_eq_zero` — where the density is a.e. strictly positive its
  kernel is null, so the large-time projection is the zero operator; the gap is a decay to the
  vacuum, not to a proper subspace;
* `mulModel_flow_gap` — the Hamiltonian flow `e^{−τH}` itself then *has* a `FlowGap` at the vacuum
  with `m = δ`, `C = 1`: `‖e^{−τH}y‖ ≤ e^{−τδ}‖y‖` for every `y` and `τ ≥ 0`.  This is the
  positive statement `C9Separation.not_flowGapOn_id` contrasts with;
* `mulModel_expFlow_gap` and `mulModel_os_gap` — the same gap on the model's `L²(ν)` chart and,
  transported across the OS bridge, on the transfer semigroup: the OS and Fock presentations of the
  *same* model carry the same rate (not merely that one carries it);
* `norm_resolventMulModel_le_gap` — the equivalent resolvent form `‖(λ + H)⁻¹‖ ≤ (λ + δ)⁻¹` for
  `λ > 0`.  A density gap is a spectral gap: it bounds the resolvent norm by the gapped
  Hille–Yosida constant rather than by `λ⁻¹`.

`mulModel_densityGap` bundles the three quantitative faces (resolvent, flow, OS transfer) in one
statement.

## Boundary

The gap is an *input* (`hgap : ∀ᵐ x, δ ≤ D.f x`), exactly as the density is an input of
`MulModel`: the model's Hamiltonian is its density, so nothing here derives a gap from an
interaction.  `MultiplierSelfAdjoint`'s no-gap counterexample shows the hypothesis is not removable
inside the model, and `tendsto_opNorm_flowOfHCLM_sub_limitProjection_iff_gap` shows the density gap
is *equivalent* to operator-norm convergence of the flow.  What is new here is the direction that
makes the model a witness for `C9`: a concrete operator with a rate, in both presentations.
-/

namespace BookProof.OSReconstruction

open BookProof.BridgeGapInvariance
open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

variable {Λ : OSState} {T : TimeTranslation}
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-! ## A strictly positive density has null kernel -/

/-- **The limit multiplier vanishes** when the density is a.e. strictly positive: the indicator
of `{f = 0}` is zero a.e. -/
theorem limitMulL2_eq_zero (D : MulModel X ν Λ T) (hpos : ∀ᵐ x ∂ν, 0 < D.f x)
    (u : Lp ℝ 2 ν) : limitMulL2 D u = 0 := by
  refine Lp.ext ?_
  filter_upwards [limitMulL2_coeFn D u, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν), hpos]
    with x h1 h2 h3
  rw [h1, h2]
  have hne : D.f x ≠ 0 := ne_of_gt h3
  simp [hne]

/-- **The large-time projection is the zero operator** for an a.e. strictly positive density: the
flow decays to the vacuum, so the `FlowGap` below is a statement about the vacuum. -/
theorem limitProjection_eq_zero (D : MulModel X ν Λ T) (hpos : ∀ᵐ x ∂ν, 0 < D.f x) :
    limitProjection D = 0 := by
  refine ContinuousLinearMap.ext fun y => ?_
  refine D.U.injective ?_
  have h0 : (0 : Hphys Λ →L[ℝ] Hphys Λ) y = (0 : Hphys Λ) := rfl
  rw [h0, U_limitProjection, limitMulL2_eq_zero D hpos, map_zero]

/-! ## The gap, on the three presentations of the model -/

/-- **The gap as a `FlowGapOn` at the vacuum**: a density bounded below by `δ > 0` makes the
Hamiltonian flow `e^{−τH}` decay to `0` from every vector at rate `δ`, with constant `1`.  This is
`C9Separation`'s `FlowGapOn` predicate instantiated by a concrete model. -/
theorem mulModel_flow_gap (D : MulModel X ν Λ T) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ x ∂ν, δ ≤ D.f x) :
    FlowGapOn (fun τ : ℝ => flowOfHCLM D τ) (0 : Hphys Λ) δ 1 := by
  have hpos : ∀ᵐ x ∂ν, 0 < D.f x := hgap.mono fun x hx => lt_of_lt_of_le hδ hx
  have hgap' : ∀ᵐ x ∂ν, D.f x ≠ 0 → δ ≤ D.f x := hgap.mono fun x hx _ => hx
  intro τ hτ y
  have h := norm_flowOfHCLM_sub_limitProjection_le D hgap' hτ y
  rw [limitProjection_eq_zero D hpos, mul_comm τ δ] at h
  simpa using h

/-- **The chart form of the gap**: on `L²(ν)` the multiplier flow decays at rate `δ` from every
class. -/
theorem norm_expFlow_le_gap (D : MulModel X ν Λ T) {δ : ℝ} (hgap : ∀ᵐ x ∂ν, δ ≤ D.f x)
    {τ : ℝ} (hτ : 0 ≤ τ) (u : Lp ℝ 2 ν) :
    ‖expFlow D.f D.hf D.hpos τ u‖ ≤ Real.exp (-(δ * τ)) * ‖u‖ := by
  have hle : ‖expFlow D.f D.hf D.hpos τ u‖ ≤ ‖Real.exp (-(δ * τ)) • u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [expFlow_coeFn D.hf D.hpos hτ u, Lp.coeFn_smul (Real.exp (-(δ * τ))) u,
      hgap] with x h1 h2 hg
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg ((u : X → ℝ) x))
    refine Real.exp_le_exp.2 ?_
    have hle : δ * τ ≤ (D.f x : ℝ) * τ := by
      have hsub : 0 ≤ ((D.f x : ℝ) - δ) * τ := mul_nonneg (sub_nonneg.mpr hg) hτ
      nlinarith
    linarith
  calc ‖expFlow D.f D.hf D.hpos τ u‖ ≤ ‖Real.exp (-(δ * τ)) • u‖ := hle
    _ = Real.exp (-(δ * τ)) * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]

/-- **The chart form as a `FlowGapOn`** on the Fock side of the bridge. -/
theorem mulModel_expFlow_gap (D : MulModel X ν Λ T) {δ : ℝ} (_hδ : 0 < δ)
    (hgap : ∀ᵐ x ∂ν, δ ≤ D.f x) :
    FlowGapOn (expFlow D.f D.hf D.hpos) (0 : Lp ℝ 2 ν) δ 1 := by
  intro τ hτ u
  simpa using norm_expFlow_le_gap D hgap hτ u

/-- **The OS presentation has the same gap.**  The bridge transports the chart gap to the transfer
semigroup, so the model's gap does not depend on which side of the OS reconstruction it is read
on. -/
theorem mulModel_os_gap (D : MulModel X ν Λ T) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ x ∂ν, δ ≤ D.f x) :
    FlowGap (physEvolCompletionRightFun D.hinv) (0 : Hphys Λ) δ 1 := by
  have hiff := flowGap_bridge_iff (P := physEvolCompletionRightFun D.hinv)
    (Q := expFlow D.f D.hf D.hpos) D.bridge (x := (0 : Hphys Λ)) (m := δ) (C := 1)
  refine hiff.2 ?_
  simpa using mulModel_expFlow_gap D hδ hgap

/-! ## The resolvent form of the gap -/

/-- **A density gap bounds the resolvent by the gapped constant**: `‖(λ + H)⁻¹‖ ≤ (λ + δ)⁻¹` for
`λ > 0`.  Without the gap the bound is the Hille–Yosida one `λ⁻¹` (`resolventMulModel`'s
construction); with it, the spectral gap enters the resolvent norm. -/
theorem norm_resolventMulModel_le_gap (D : MulModel X ν Λ T) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hgap : ∀ᵐ x ∂ν, δ ≤ D.f x) :
    ‖resolventMulModel D hlam‖ ≤ (lam + δ)⁻¹ := by
  have hpos : 0 < lam + δ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hpos.le) fun x => ?_
  have hW : ∀ᵐ t ∂ν, ‖(resolventWeight D hlam : X → ℝ) t‖ ≤ (lam + δ)⁻¹ := by
    filter_upwards [coeFn_resolventWeight D hlam, hgap] with t h1 hg
    rw [h1, resolventFun, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < lam + D.f t))]
    refine (inv_le_inv₀ (by linarith : (0 : ℝ) < lam + D.f t) hpos).2 ?_
    linarith
  have h := norm_mulL2_le (resolventWeight D hlam) hpos hW (D.U x)
  rw [D.U.norm_map] at h
  have hnorm : ‖resolventMulModel D hlam x‖
      = ‖mulL2 (resolventWeight D hlam) (D.U x)‖ := by
    rw [← D.U.norm_map (resolventMulModel D hlam x), resolventMulModel_apply_map]
  rw [hnorm]
  exact h

/-! ## The bundled gap theorem -/

/-- **The multiplier Hamiltonian has a gap `δ` when its density is bounded below by `δ`.**  The
three quantitative faces, in one statement: the resolvent norm bound, the flow's decay rate from
every vector, and the OS transfer semigroup's decay with the same rate and constant. -/
theorem mulModel_densityGap (D : MulModel X ν Λ T) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ x ∂ν, δ ≤ D.f x) :
    (∀ (lam : ℝ) (hlam : 0 < lam), ‖resolventMulModel D hlam‖ ≤ (lam + δ)⁻¹) ∧
      (∀ (τ : ℝ), 0 ≤ τ → ∀ y : Hphys Λ,
        ‖flowOfHCLM D τ y‖ ≤ Real.exp (-(δ * τ)) * ‖y‖) ∧
      FlowGapOn (fun τ : ℝ => flowOfHCLM D τ) (0 : Hphys Λ) δ 1 ∧
      FlowGap (physEvolCompletionRightFun D.hinv) (0 : Hphys Λ) δ 1 := by
  refine ⟨fun lam hlam => norm_resolventMulModel_le_gap D hlam hδ hgap, ?_,
    mulModel_flow_gap D hδ hgap, mulModel_os_gap D hδ hgap⟩
  intro τ hτ y
  have h := mulModel_flow_gap D hδ hgap τ hτ y
  simpa using h

end

end BookProof.OSReconstruction
