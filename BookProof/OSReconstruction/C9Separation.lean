import Mathlib
import BookProof.OSReconstruction.ContinuumManifest

/-!
# `C9` — what a flow gap does and does not buy

`cftproof.md` **C9** asks to keep three claims apart: *existence* of the continuum object,
*uniqueness* of the vacuum/limit, and an *infrared mass gap*.  The corpus's existing witnesses
(`ContinuumManifest.phase_unique_not_forced`, `irMassGap_not_forced`, `existence_settles_neither`)
state the separation with `Prop` variables — syntactically honest, but vacuous: they do not
mention any of the objects the rest of the corpus defines, so they cannot detect a regression in
the real statements.  This module replaces that with statements about the corpus's own
definitions, `BridgeGapInvariance.FlowGap` / `FlowGapOn` and `ContinuumManifest.C8Diagram`.

Two things are proved, and they are the two directions C9 needs:

* **A gap is stronger than convergence.**  `flowGapOn_tendsto`: a positive exponential gap
  `‖Q τ y − z‖ ≤ C e^{−mτ}‖y − z‖` with `m > 0` forces `Q τ y → z`.  `flowGapOn_unique_fixed`:
  consequently a fixed point of the flow is *the* limit — a gap pins the vacuum uniquely.
  So a gap is not a relabelling of existence; it is a quantitative decay claim with
  uniqueness built in.
* **Existence and the C8 diagram do not give a gap.**  On the identity flow every vector is
  fixed, the bridge is `OsFockBridge.id`, the whole C8 acceptance diagram holds
  (`c8_diagram`), and yet there is no exponential gap at any positive rate
  (`not_flowGapOn_id`, `c9_gap_separates_existence`).  So neither the semigroup nor the C8
  diagram implies the gap, exactly as C9 warns.

## Boundary

What is *not* here, and is the actual open C9 content, is the analytic half: the corpus has no
statement that a *specific* interacting model has a gap (that would be a spectral theorem for
`hamiltonianMulModel` plus a uniform-in-cutoff estimate), and no statement of phase uniqueness
for the OS reconstruction (uniqueness of the limiting vacuum along different sequences).  The
one implication that is proved is the direction C9 can prove from its own definitions: gap ⇒
convergence to a unique limit.  The converse fails, and `c9_gap_separates_existence` is the
counterexample *inside* the corpus's own objects rather than a syntactic `True ∧ ¬ False`.
-/

namespace BookProof.OSReconstruction

open Filter BookProof.BridgeGapInvariance
open BookProof.OSReconstruction.ContinuumManifest
open scoped Topology RealInnerProductSpace

noncomputable section

/-! ## A positive gap forces convergence -/

/-- The geometric decay factor: for a positive rate `m`, `τ ↦ e^{−mτ}` tends to `0` at `+∞`. -/
theorem tendsto_exp_neg_mul_atTop_nhds_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (fun τ : ℝ => Real.exp (-m * τ)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun τ : ℝ => m * τ) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hm).mpr tendsto_id
  have hcomp : Tendsto (fun τ : ℝ => Real.exp (-(m * τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simpa [neg_mul] using hcomp

/-- **A positive exponential gap forces convergence to the fixed vector.**  This is the
quantitative content of `FlowGapOn`: the exponential envelope is summable in `τ`, so the flow
converges to `z` from every starting point. -/
theorem flowGapOn_tendsto {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Q : ℝ → F →L[ℝ] F} {z : F} {m C : ℝ} (hm : 0 < m)
    (h : FlowGapOn Q z m C) (y : F) :
    Tendsto (fun τ : ℝ => Q τ y) atTop (𝓝 z) := by
  have hexp : Tendsto (fun τ : ℝ => Real.exp (-m * τ)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop_nhds_zero hm
  set K : ℝ := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right C 0
  have hCK : C ≤ K := le_max_left C 0
  have hbound : ∀ τ : ℝ, 0 ≤ τ → ‖Q τ y - z‖ ≤ K * Real.exp (-m * τ) * ‖y - z‖ := by
    intro τ hτ
    refine le_trans (h τ hτ y) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK (Real.exp_pos (-m * τ)).le) (norm_nonneg _)
  have hKt : Tendsto (fun τ : ℝ => K * Real.exp (-m * τ) * ‖y - z‖) atTop (𝓝 0) := by
    have hprod := (hexp.const_mul K).mul_const ‖y - z‖
    simpa using hprod
  have hnorm : Tendsto (fun τ : ℝ => ‖Q τ y - z‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKt
      (Filter.Eventually.of_forall fun τ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ => hbound τ hτ)
  have hsub : Tendsto (fun τ : ℝ => Q τ y - z) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hadd := hsub.add_const z
  simpa [sub_add_cancel] using hadd

/-- **A gap pins the limit uniquely**: any fixed point of the flow is the gap's limit `z`.  So
`FlowGapOn` is a uniqueness statement about the reconstruction, not only a decay estimate. -/
theorem flowGapOn_unique_fixed {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Q : ℝ → F →L[ℝ] F} {z : F} {m C : ℝ} (hm : 0 < m) (h : FlowGapOn Q z m C)
    {w : F} (hw : ∀ τ : ℝ, 0 ≤ τ → Q τ w = w) : w = z := by
  have hlim := flowGapOn_tendsto hm h w
  have hconst : Tendsto (fun _ : ℝ => w) atTop (𝓝 z) :=
    hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ => hw τ hτ)
  exact tendsto_const_nhds_iff.mp hconst

/-! ## Existence and the `C8` diagram without a gap -/

/-- **The identity flow has no positive-rate exponential gap** on a nontrivial space: every
vector is fixed, so `flowGapOn_unique_fixed` would make them all equal to `z`. -/
theorem not_flowGapOn_id {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] (z : F) {m C : ℝ} (hm : 0 < m) :
    ¬ FlowGapOn (fun _ => ContinuousLinearMap.id ℝ F) z m C := by
  intro h
  obtain ⟨y, hy⟩ : ∃ y : F, y ≠ z := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne F
    by_cases h1 : a = z
    · exact ⟨b, fun hbz => hab (h1.trans hbz.symm)⟩
    · exact ⟨a, h1⟩
  exact hy (flowGapOn_unique_fixed hm h (fun _ _ => rfl))

/-- **`C9` separation, inside the corpus's own objects.**  On any nontrivial `Hphys Λ` there is a
bridge satisfying the whole `C8` acceptance diagram (the identity bridge) whose flow has no
exponential gap at any positive rate.  Existence and the C8 diagram therefore do not imply the
mass gap. -/
theorem c9_gap_separates_existence {Λ : OSState} [Nontrivial (Hphys Λ)]
    {z : Hphys Λ} {m C : ℝ} (hm : 0 < m) :
    (∃ B : OsFockBridge (Hphys Λ) (fun _ => ContinuousLinearMap.id ℝ (Hphys Λ))
        (fun _ => ContinuousLinearMap.id ℝ (Hphys Λ)), C8Diagram B) ∧
      ¬ FlowGap (fun _ => ContinuousLinearMap.id ℝ (Hphys Λ)) z m C := by
  refine ⟨⟨OsFockBridge.id _, c8_diagram _⟩, fun hgap => ?_⟩
  have hgapOn := (flowGap_bridge_iff
    (B := OsFockBridge.id (fun _ => ContinuousLinearMap.id ℝ (Hphys Λ)))).mp hgap
  simpa using not_flowGapOn_id z hm hgapOn

/-- **`C9` separation for uniqueness**: the same identity flow has *every* vector as a fixed
point, so existence of the flow and the C8 diagram do not select a vacuum either.  Pairing this
with `flowGapOn_unique_fixed` gives the exact split C9 asks for — a gap is what upgrades
convergence to uniqueness, and neither is implied by the diagram alone. -/
theorem c9_existence_separates_vacuum_uniqueness {Λ : OSState} [Nontrivial (Hphys Λ)] :
    ∃ (Q : ℝ → Hphys Λ →L[ℝ] Hphys Λ) (B : OsFockBridge (Hphys Λ) Q Q),
      C8Diagram B ∧
        ∃ z₁ z₂ : Hphys Λ, z₁ ≠ z₂ ∧ (∀ τ : ℝ, 0 ≤ τ → Q τ z₁ = z₁) ∧
          (∀ τ : ℝ, 0 ≤ τ → Q τ z₂ = z₂) := by
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne (Hphys Λ)
  refine ⟨fun _ => ContinuousLinearMap.id ℝ (Hphys Λ), OsFockBridge.id _,
    c8_diagram _, z₁, z₂, hne, fun _ _ => rfl, fun _ _ => rfl⟩

end

end BookProof.OSReconstruction
