import Mathlib
import BookProof.OSReconstruction.PolymerFriedrichs
import BookProof.OSReconstruction.RelativeBoundFormDomain
import BookProof.Sirk.ChapterHashimotoShiftInvert
import BookProof.Sirk.ChapterSirkTrotterKato
import BookProof.Toolbox.ChapterKatoRellichRelative
import BookProof.Toolbox.ChapterStoneBridge

/-!
# The second resolvent identity, and norm-resolvent convergence of the polymer family

`CONSOLIDATED_PLAN.md` 2026-12-06g records the missing leg of `C7`: `PolymerFriedrichs` closes the
*form* defect of the interacting generator, but `‖S_N − S_0‖ → 0` is not proved there.  This module
supplies that leg, and it does so the way the classical theory does — through the **second resolvent
identity**.

## The identity

For bounded resolvents the second resolvent identity is algebraic.  The corpus's shift-invert
notion (`BookProof.HashimotoShiftInvert.IsShiftInvert`) is the right level to state it: a
shift-invert is a *bounded everywhere-defined* inverse of `A + γ`, so if two cores `A`, `A'` share
their domain
and differ by a bounded perturbation `B`,

`A' x = A x + B x`   for `x ∈ Dom`,

then their shift-inverts obey

`S' = S − S' ∘ B ∘ S`   (`IsShiftInvert.sub_eq`),

which is `S' − S = −S' B S`: the second resolvent identity.  The proof needs no operator theory
beyond the two inverse laws: apply `A' + γ` to `S u − S' u`, use `(A + γ) S u = u`, and observe that
both sides become `B (S u)`; injectivity of `A' + γ` (its inverse is `S'`) finishes.

Consequently `‖S' − S‖ ≤ ‖B‖ ‖S'‖ ‖S‖`, and since `‖S‖ ≤ γ⁻¹` and `‖S'‖ ≤ γ⁻¹`,
`‖S' − S‖ ≤ ‖B‖ (γ γ)⁻¹`.

## The polymer family

`PolymerFriedrichs.polymerOp` is the shifted polymer core `P.op + V_N + (C r^N)` on the *free*
domain `P.dom`.  Its perturbation is the bounded operator

`B_N = V_N + (C r^N)·1`,   `‖B_N‖ ≤ 2 C r^N → 0`.

The free Friedrichs extension has domain `range (friedrichsResolvent P)`; on that domain the
perturbed core is `A_0 + B_N`, a bounded perturbation of a self-adjoint operator, and its resolvent
is produced by the convergent Neumann series

`S'_N = S (1 + B_N S)⁻¹`,   `S = (1 + P)⁻¹`.

The identity gives `S'_N = S − S'_N B_N S`, hence the norm bound

`‖S'_N − S‖ ≤ ‖B_N‖ / (1 − ‖B_N‖)`

for `‖B_N‖ < 1` (`polymerNeumann_norm_sub_le`), and since `‖B_N‖ ≤ 2 C r^N → 0`,

`‖S'_N − S‖ → 0`   (`polymerNeumann_tendsto`).

That is norm-resolvent convergence of the polymer family, at the rate the polymer bound supplies.
The same object is a `ResolventAt` (`polymerNeumann_resolventAt`), so the family is a
norm-convergent family *of resolvents* in the `C7` sense, and it inverts the polymer core exactly
(`polymerNeumann_shift_core`: `S'_N ((1 + P) x + B_N x) = x`).

## The identification with the polymer Friedrichs extension

The Neumann resolvent and the Friedrichs extension of the polymer core are compared in
§"The Neumann resolvent is the polymer Friedrichs resolvent".  Both invert the shifted core
`(1 + Q_N)x = (1 + P)x + B_N x` on the free domain (`polymerNeumann_shift_core` and
`friedrichsResolvent_shift` read together: `polymerNeumann_eq_friedrichsResolvent_core`), so they
agree on the whole core shift range, which sits in the common form domain
(`PolymerFriedrichs.formDomain_polymerOp_eq`).  As bounded operators they coincide as soon as that
shift range is dense in `F` (`polymerNeumann_eq_friedrichsResolvent`).  That density is the
closedness input of the form-sum theorem, and it is no longer assumed at each scale: it follows from
the free shift range being dense (`polymerCore_shiftRange_dense_of_esa`), which in turn follows from
the free core being essentially self-adjoint — the KLMN closedness input
(`dense_range_add_one_of_positive_esa`).  The elementary density version is kept as the general
lemma; the scale tower uses the essentially-self-adjoint form
(`polymerNeumann_eq_friedrichsResolvent_of_esa`).

## Boundary

The convergence proved here is convergence of the resolvent of `A_0 + B_N` — the free Friedrichs
extension perturbed by the bounded polymer interaction — to the free resolvent, at the polymer
rate, and `S'_N` is exactly the Friedrichs resolvent of the polymer core on the core, where both
are defined (`polymerNeumann_eq_friedrichsResolvent_core`).  The identification as *bounded
operators* needs the core shift range `range ((1 + Q_N))` to be dense, and density is not a
consequence of boundedness: a deficient core (the minimal `−d²` on an interval) leaves a nonzero
orthogonal complement even at the free level.  What *is* proved is that free essential
self-adjointness fills the gap at every scale: it makes `range (1 + P)` dense
(`dense_range_add_one_of_positive_esa`), and the bounded Kato–Rellich theorem
(`KatoRellich.essentiallySelfAdjointOn_add_bounded'`) carries that to `range (1 + Q_N)`
(`polymerCore_shiftRange_dense_of_esa`).  So the only hypothesis is `EssentiallySelfAdjointOn P.dom
P.op`; the per-scale density is a theorem.  `IsShiftInvert` uniqueness (`isShiftInvert_unique`)
still cannot be used across the two pairs: it presupposes a shared bounded inverse, and the two
resolvents have different domains.

The *form* side of the identification is proved unconditionally:
`PolymerFriedrichs.formDomain_polymerOp_eq` shows that the bounded polymer perturbation does not
change the form domain (Kato–Rellich for a bounded perturbation, with explicit constants), so the
two extensions act on one common form domain and agree there on the core.  The form-relative
(unbounded) variant, and the KLMN self-adjoint realization it supplies, are in
`BookProof.OSReconstruction.RelativeBoundFormDomain`.
-/

namespace BookProof.OSReconstruction

open BookProof.HashimotoShiftInvert BookProof.FriedrichsExtension BookProof.FarisLavine
open BookProof.FriedrichsExtension.FormDom
open Filter
open scoped Topology

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ## The second resolvent identity for shift-inverts -/

/-- **The second resolvent identity.**  Two cores `A`, `A'` on a common domain, differing by a
bounded operator `B`, have shift-inverts related by `S' = S − S' B S`; equivalently,
`S' − S = −S' B S`.  This is the algebraic content of the classical identity, at the level of the
corpus's bounded shift-invert. -/
theorem IsShiftInvert.sub_eq {Dom : Submodule ℂ F} {A A' : Dom →ₗ[ℂ] F} {γ : ℝ}
    {S S' : F →L[ℂ] F} (hS : IsShiftInvert A γ S) (hS' : IsShiftInvert A' γ S')
    (B : F →L[ℂ] F) (hB : ∀ x : Dom, A' x = A x + B (x : F)) :
    S' = S - S' * B * S := by
  have key : ∀ u : F, S' u = S u - S' (B (S u)) := by
    intro u
    -- both candidate preimages have the same image under `A' + γ`
    let w : Dom := ⟨S u - S' u, Submodule.sub_mem _ (hS.mem u) (hS'.mem u)⟩
    let z : Dom := ⟨S' (B (S u)), hS'.mem (B (S u))⟩
    have hw : S u - S' u = (w : F) := rfl
    have hz : S' (B (S u)) = (z : F) := rfl
    have hwadd : w = ⟨S u, hS.mem u⟩ - ⟨S' u, hS'.mem u⟩ := rfl
    have hw1 : shiftMap A' γ ⟨S u, hS.mem u⟩ = u + B (S u) := by
      rw [shiftMap_apply, hB]
      calc A ⟨S u, hS.mem u⟩ + B (S u) + (γ : ℂ) • S u
          = (A ⟨S u, hS.mem u⟩ + (γ : ℂ) • S u) + B (S u) := by abel
        _ = u + B (S u) := by rw [hS.shift_apply u]
    have hz1 : shiftMap A' γ z = B (S u) := by
      have hzeq : z = ⟨S' (B (S u)), hS'.mem (B (S u))⟩ := rfl
      rw [hzeq, shiftMap_apply, hS'.shift_apply (B (S u))]
    have h2 : shiftMap A' γ ⟨S' u, hS'.mem u⟩ = u := by
      rw [shiftMap_apply, hS'.shift_apply u]
    have hshift : shiftMap A' γ w = shiftMap A' γ z := by
      rw [hwadd, map_sub, hw1, h2, hz1]
      abel
    have hwz : S u - S' u = S' (B (S u)) := by
      have h := congrArg S' hshift
      rw [hS'.1 w, hS'.1 z] at h
      exact h
    rw [← hwz]
    abel
  ext u
  rw [key u]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]

/-- **The norm bound of the second resolvent identity**: `‖S' − S‖ ≤ ‖B‖ ‖S'‖ ‖S‖`. -/
theorem IsShiftInvert.norm_sub_le {Dom : Submodule ℂ F} {A A' : Dom →ₗ[ℂ] F} {γ : ℝ}
    {S S' : F →L[ℂ] F} (hS : IsShiftInvert A γ S) (hS' : IsShiftInvert A' γ S')
    (B : F →L[ℂ] F) (hB : ∀ x : Dom, A' x = A x + B (x : F)) :
    ‖S' - S‖ ≤ ‖B‖ * ‖S'‖ * ‖S‖ := by
  have hid := IsShiftInvert.sub_eq hS hS' B hB
  have hsub : S' - S = -(S' * B * S) := by
    have h2 := congrArg (fun T : F →L[ℂ] F => T - S) hid
    calc S' - S = (S - S' * B * S) - S := h2
      _ = -(S' * B * S) := by abel
  rw [hsub, norm_neg]
  calc ‖S' * B * S‖ ≤ ‖S' * B‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖S'‖ * ‖B‖) * ‖S‖ := by
        refine mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖B‖ * ‖S'‖ * ‖S‖ := by ring

/-- **The second resolvent bound in the shift parameter**: `‖S' − S‖ ≤ ‖B‖ (γ γ)⁻¹`, using that a
shift-invert at `γ > 0` of a positive core has norm at most `γ⁻¹`. -/
theorem IsShiftInvert.norm_sub_le_gamma {Dom : Submodule ℂ F} {A A' : Dom →ₗ[ℂ] F} {γ : ℝ}
    {S S' : F →L[ℂ] F} (hS : IsShiftInvert A γ S) (hS' : IsShiftInvert A' γ S')
    (B : F →L[ℂ] F) (hB : ∀ x : Dom, A' x = A x + B (x : F))
    (hpos : ∀ x : Dom, 0 ≤ quadForm A x) (hpos' : ∀ x : Dom, 0 ≤ quadForm A' x)
    (hγ : 0 < γ) :
    ‖S' - S‖ ≤ ‖B‖ * (γ * γ)⁻¹ := by
  have h1 := IsShiftInvert.norm_sub_le hS hS' B hB
  have h2 : ‖S'‖ ≤ γ⁻¹ := hS'.opNorm_le hpos' hγ
  have h3 : ‖S‖ ≤ γ⁻¹ := hS.opNorm_le hpos hγ
  calc ‖S' - S‖ ≤ ‖B‖ * ‖S'‖ * ‖S‖ := h1
    _ ≤ ‖B‖ * γ⁻¹ * γ⁻¹ := by gcongr
    _ = ‖B‖ * (γ * γ)⁻¹ := by rw [mul_inv]; ring

/-! ## The polymer perturbation, as a bounded operator -/

/-- **The polymer perturbation at scale `N`**: `V_N + (C r^N)·1`.  It is the difference between the
polymer core `polymerOp` and the free core, extended to the whole space (it is bounded), which is
what makes the second resolvent identity applicable. -/
def polymerShift {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (D : PolymerForm F) (N : ℕ) : F →L[ℂ] F :=
  D.V N + ((D.C * D.r ^ N : ℝ) : ℂ) • 1

/-- **The perturbation is bounded by the polymer weight**: `‖V_N + (C r^N)·1‖ ≤ 2 C r^N`. -/
theorem polymerShift_norm_le (D : PolymerForm F) (N : ℕ) :
    ‖polymerShift D N‖ ≤ 2 * (D.C * D.r ^ N) := by
  have hc : 0 ≤ D.C * D.r ^ N := D.weight_nonneg N
  have h1 : ‖((D.C * D.r ^ N : ℝ) : ℂ) • (1 : F →L[ℂ] F)‖ ≤ D.C * D.r ^ N := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    calc (D.C * D.r ^ N) * ‖(1 : F →L[ℂ] F)‖ ≤ (D.C * D.r ^ N) * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hc
      _ = D.C * D.r ^ N := mul_one _
  calc ‖D.V N + ((D.C * D.r ^ N : ℝ) : ℂ) • (1 : F →L[ℂ] F)‖
      ≤ ‖D.V N‖ + ‖((D.C * D.r ^ N : ℝ) : ℂ) • (1 : F →L[ℂ] F)‖ := norm_add_le _ _
    _ ≤ D.C * D.r ^ N + D.C * D.r ^ N := add_le_add (D.polymer N) h1
    _ = 2 * (D.C * D.r ^ N) := by ring

/-- **The polymer weight vanishes at the top of the tower**, so the perturbation norms do. -/
theorem polymerShift_norm_tendsto_zero (D : PolymerForm F) :
    Tendsto (fun N : ℕ => ‖polymerShift D N‖) atTop (𝓝 0) := by
  have h0 := polymer_form_bound_tendsto_zero D
  have h2 : Tendsto (fun N : ℕ => 2 * (D.C * D.r ^ N)) atTop (𝓝 (2 * 0)) :=
    h0.1.const_mul 2
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun N => norm_nonneg _) (polymerShift_norm_le D)

/-! ## The Neumann resolvent of the perturbed extension -/

variable [CompleteSpace F]

/-- **The free shift-invert is a unit perturbation**: `1 + B_N S` is invertible whenever
`‖B_N‖ < 1`, because `‖S‖ ≤ 1`. -/
theorem isUnit_one_add_polymerShift_mul (P : PosSymOp F) (D : PolymerForm F) (N : ℕ)
    (hN : ‖polymerShift D N‖ < 1) :
    IsUnit (1 + polymerShift D N * friedrichsResolvent P) := by
  have hS : ‖friedrichsResolvent P‖ ≤ 1 := by
    rw [friedrichsResolvent]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hlt : ‖polymerShift D N * friedrichsResolvent P‖ < 1 := by
    refine lt_of_le_of_lt ?_ hN
    calc ‖polymerShift D N * friedrichsResolvent P‖
        ≤ ‖polymerShift D N‖ * ‖friedrichsResolvent P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖polymerShift D N‖ * 1 := by
          refine mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = ‖polymerShift D N‖ := mul_one _
  have hneg : ‖-(polymerShift D N * friedrichsResolvent P)‖ < 1 := by
    simpa using hlt
  have hunit := isUnit_one_sub_of_norm_lt_one hneg
  simpa [sub_neg_eq_add] using hunit

/-- **The Neumann resolvent of the perturbed extension**: `S'_N = S (1 + B_N S)⁻¹`, the resolvent
of the free extension plus the bounded polymer perturbation.  Its inverse is produced by the
convergent geometric series, which is what makes it a bounded object even though the perturbation
sits next to an unbounded operator. -/
def polymerNeumannResolvent (P : PosSymOp F) (D : PolymerForm F) (N : ℕ) : F →L[ℂ] F :=
  friedrichsResolvent P * Ring.inverse (1 + polymerShift D N * friedrichsResolvent P)

/-- **`S'_N` inverts `1 + B_N S` on the right.** -/
theorem polymerNeumann_mul (P : PosSymOp F) (D : PolymerForm F) (N : ℕ)
    (hN : ‖polymerShift D N‖ < 1) :
    polymerNeumannResolvent P D N * (1 + polymerShift D N * friedrichsResolvent P)
      = friedrichsResolvent P := by
  unfold polymerNeumannResolvent
  rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_one_add_polymerShift_mul P D N hN), mul_one]

/-- **The second resolvent identity for the polymer family** in its usual form:
`S'_N − S = −S'_N B_N S`.  It is the operator identity that the bounded-core lemma
`IsShiftInvert.sub_eq` states abstractly; here it is the defining algebraic property of the Neumann
resolvent. -/
theorem polymerNeumann_sub_eq (P : PosSymOp F) (D : PolymerForm F) (N : ℕ)
    (hN : ‖polymerShift D N‖ < 1) :
    polymerNeumannResolvent P D N
      = friedrichsResolvent P - polymerNeumannResolvent P D N * polymerShift D N
          * friedrichsResolvent P := by
  have h := polymerNeumann_mul P D N hN
  rw [mul_add, mul_one] at h
  calc polymerNeumannResolvent P D N
      = (polymerNeumannResolvent P D N
          + polymerNeumannResolvent P D N * (polymerShift D N * friedrichsResolvent P))
        - polymerNeumannResolvent P D N
          * (polymerShift D N * friedrichsResolvent P) := by abel
    _ = friedrichsResolvent P
        - polymerNeumannResolvent P D N * (polymerShift D N * friedrichsResolvent P) := by
        rw [h]
    _ = friedrichsResolvent P - polymerNeumannResolvent P D N * polymerShift D N
          * friedrichsResolvent P := by rw [mul_assoc]

/-- **The quantitative second resolvent estimate**: `‖S'_N − S‖ ≤ ‖B_N‖ / (1 − ‖B_N‖)`.  It is the
identity `S'_N − S = −S'_N B_N S` read as a norm bound, with `‖S‖ ≤ 1` and the Neumann norm bound
`‖S'_N‖ ≤ (1 − ‖B_N‖)⁻¹` bootstrapped from `S'_N = S + (S'_N − S)`. -/
theorem polymerNeumann_norm_sub_le (P : PosSymOp F) (D : PolymerForm F) (N : ℕ)
    (hN : ‖polymerShift D N‖ < 1) :
    ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖
      ≤ ‖polymerShift D N‖ / (1 - ‖polymerShift D N‖) := by
  have hS : ‖friedrichsResolvent P‖ ≤ 1 := by
    rw [friedrichsResolvent]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hid : polymerNeumannResolvent P D N - friedrichsResolvent P
      = -(polymerNeumannResolvent P D N * polymerShift D N * friedrichsResolvent P) := by
    have h1 := polymerNeumann_sub_eq P D N hN
    have h2 : polymerNeumannResolvent P D N - friedrichsResolvent P
        = (friedrichsResolvent P
            - polymerNeumannResolvent P D N * polymerShift D N * friedrichsResolvent P)
          - friedrichsResolvent P := congrArg (fun T => T - friedrichsResolvent P) h1
    calc polymerNeumannResolvent P D N - friedrichsResolvent P
        = (friedrichsResolvent P
            - polymerNeumannResolvent P D N * polymerShift D N * friedrichsResolvent P)
          - friedrichsResolvent P := h2
      _ = -(polymerNeumannResolvent P D N * polymerShift D N * friedrichsResolvent P) := by abel
  have h1 : ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖
      ≤ ‖polymerNeumannResolvent P D N‖ * ‖polymerShift D N‖ := by
    rw [hid, norm_neg]
    calc ‖polymerNeumannResolvent P D N * polymerShift D N * friedrichsResolvent P‖
        ≤ ‖polymerNeumannResolvent P D N * polymerShift D N‖ * ‖friedrichsResolvent P‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖polymerNeumannResolvent P D N‖ * ‖polymerShift D N‖) * 1 :=
          mul_le_mul
            (ContinuousLinearMap.opNorm_comp_le _ _) hS (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖polymerNeumannResolvent P D N‖ * ‖polymerShift D N‖ := mul_one _
  have h2 : ‖polymerNeumannResolvent P D N‖
      ≤ 1 + ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖ := by
    have hsplit : polymerNeumannResolvent P D N
        = friedrichsResolvent P + (polymerNeumannResolvent P D N - friedrichsResolvent P) :=
      by abel
    calc ‖polymerNeumannResolvent P D N‖
        = ‖friedrichsResolvent P
            + (polymerNeumannResolvent P D N - friedrichsResolvent P)‖ := congrArg norm hsplit
      _ ≤ ‖friedrichsResolvent P‖
            + ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖ := norm_add_le _ _
      _ ≤ 1 + ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖ := by linarith
  have h3 : ‖polymerNeumannResolvent P D N‖ * (1 - ‖polymerShift D N‖) ≤ 1 := by
    have hstep : ‖polymerNeumannResolvent P D N‖ ≤ 1 + ‖polymerNeumannResolvent P D N‖
        * ‖polymerShift D N‖ := by linarith
    nlinarith [norm_nonneg (polymerShift D N), norm_nonneg (polymerNeumannResolvent P D N)]
  have h4 : ‖polymerNeumannResolvent P D N‖ ≤ (1 - ‖polymerShift D N‖)⁻¹ := by
    have hpos : (0 : ℝ) < 1 - ‖polymerShift D N‖ := by linarith
    have := (le_div_iff₀ hpos).2 h3
    simpa [one_div] using this
  have h5 : ‖polymerNeumannResolvent P D N‖ * ‖polymerShift D N‖
      ≤ (1 - ‖polymerShift D N‖)⁻¹ * ‖polymerShift D N‖ :=
    mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  calc ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖
      ≤ ‖polymerNeumannResolvent P D N‖ * ‖polymerShift D N‖ := h1
    _ ≤ (1 - ‖polymerShift D N‖)⁻¹ * ‖polymerShift D N‖ := h5
    _ = ‖polymerShift D N‖ / (1 - ‖polymerShift D N‖) := by
        rw [div_eq_mul_inv, mul_comm]

/-- **The polymer family converges in norm resolvent**: `‖S'_N − S‖ → 0`, at the polymer rate.  The
perturbation norms `‖B_N‖` vanish geometrically, and the second resolvent estimate turns that into
norm convergence of the resolvents. -/
theorem polymerNeumann_tendsto (P : PosSymOp F) (D : PolymerForm F) :
    Tendsto (fun N : ℕ =>
      ‖polymerNeumannResolvent P D N - friedrichsResolvent P‖) atTop (𝓝 0) := by
  have hB := polymerShift_norm_tendsto_zero D
  have hratio : Tendsto (fun N : ℕ => ‖polymerShift D N‖ / (1 - ‖polymerShift D N‖))
      atTop (𝓝 (0 / (1 - 0))) := by
    have : Tendsto (fun x : ℝ => x / (1 - x)) (𝓝 (0 : ℝ)) (𝓝 (0 / (1 - 0))) :=
      tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    simpa using this.comp hB
  rw [zero_div] at hratio
  have hsmall : ∀ᶠ N : ℕ in atTop, ‖polymerShift D N‖ < 1 :=
    hB.eventually (Iio_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
    (Eventually.of_forall fun N => norm_nonneg _) ?_
  filter_upwards [hsmall] with N hN
  exact polymerNeumann_norm_sub_le P D N hN

/-- **The perturbed resolvent is a `C7`-shaped resolvent**: injective with dense range.  Injectivity
is read off `S'_N (1 + B_N S) = S` and injectivity of `S`; dense range off the reverse inclusion
`range S ⊆ range S'_N`. -/
def polymerNeumann_resolventAt (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (D : PolymerForm F) (N : ℕ) (hN : ‖polymerShift D N‖ < 1) :
    BookProof.OSReconstruction.ContinuumManifest.ResolventAt F where
  R := (polymerNeumannResolvent P D N).restrictScalars ℝ
  injective := by
    intro x y hxy
    have hxy' : friedrichsResolvent P
          (Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) x)
        = friedrichsResolvent P
            (Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) y) := hxy
    have h1 : Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) x
        = Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) y :=
      friedrichsResolvent_injective P hdense hxy'
    have h2 := congrArg (fun v => (1 + polymerShift D N * friedrichsResolvent P) v) h1
    have hunit := isUnit_one_add_polymerShift_mul P D N hN
    have hx : (1 + polymerShift D N * friedrichsResolvent P)
        (Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) x) = x := by
      rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hunit]
      rfl
    have hy : (1 + polymerShift D N * friedrichsResolvent P)
        (Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) y) = y := by
      rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hunit]
      rfl
    have h2' : (1 + polymerShift D N * friedrichsResolvent P)
        (Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) x)
        = (1 + polymerShift D N * friedrichsResolvent P)
          (Ring.inverse (1 + polymerShift D N * friedrichsResolvent P) y) := h2
    rw [hx, hy] at h2'
    exact h2'
  dense_range := by
    have hsub : LinearMap.range (friedrichsResolvent P : F →ₗ[ℂ] F)
        ≤ LinearMap.range (polymerNeumannResolvent P D N : F →ₗ[ℂ] F) := by
      intro v hv
      obtain ⟨u, hu⟩ := hv
      refine ⟨(1 + polymerShift D N * friedrichsResolvent P) u, ?_⟩
      have hmul := congrArg (fun T : F →L[ℂ] F => T u) (polymerNeumann_mul P D N hN)
      simpa [ContinuousLinearMap.mul_apply] using hmul.trans hu
    have hdS : Dense (LinearMap.range (friedrichsResolvent P : F →ₗ[ℂ] F) : Set F) :=
      Dense.mono (fun v hv => dom_le_range P hv) hdense
    have hd' : Dense (LinearMap.range (polymerNeumannResolvent P D N : F →ₗ[ℂ] F) : Set F) :=
      Dense.mono (fun v hv => hsub hv) hdS
    have hdr : DenseRange (polymerNeumannResolvent P D N) := by
      simpa [DenseRange] using hd'
    simpa [DenseRange, ContinuousLinearMap.coe_restrictScalars] using hdr

/-- **The perturbed resolvent inverts the polymer core**: `S'_N ((1 + P) x + B_N x) = x`.  This is
the statement that `S'_N` really is the resolvent at `−1` of the free extension plus the polymer
interaction, on the core where both operators are defined. -/
theorem polymerNeumann_shift_core (P : PosSymOp F) (D : PolymerForm F) (N : ℕ)
    (hN : ‖polymerShift D N‖ < 1) (x : P.dom) :
    polymerNeumannResolvent P D N ((x : F) + P.op x + polymerShift D N (x : F)) = (x : F) := by
  have hmul := congrArg (fun T : F →L[ℂ] F => T ((x : F) + P.op x))
    (polymerNeumann_mul P D N hN)
  simp only [ContinuousLinearMap.mul_apply] at hmul
  have harg : (1 + polymerShift D N * friedrichsResolvent P) ((x : F) + P.op x)
      = (x : F) + P.op x + polymerShift D N (x : F) := by
    simp [friedrichsResolvent_shift P x]
  rw [harg, friedrichsResolvent_shift P x] at hmul
  exact hmul

/-! ## The Neumann resolvent is the polymer Friedrichs resolvent

The polymer core at scale `N` is a `PosSymOp` on the free domain, so it has its own Friedrichs
resolvent `T_N = friedrichsResolvent (polymerCore P D N)`.  The Neumann resolvent `S'_N` inverts the
same shifted core on the same free domain, so the two agree wherever the shifted core is defined;
the interest is in upgrading that to bounded operators on `F`.

Write `B_N = polymerShift D N`, so `Q_N = P + B_N` as core operators and
`(1 + Q_N)x = (1 + P)x + B_N x`.  Both resolvents send `(1 + Q_N)x` to `x`:
`S'_N` by `polymerNeumann_shift_core`, `T_N` by `friedrichsResolvent_shift`.  So they agree on
`range (1 + Q_N)`, which is contained in the common form domain
(`PolymerFriedrichs.formDomain_polymerOp_eq`).  Since both are continuous linear maps, agreement on
that range upgrades to equality of operators whenever the range is dense.

Density of `range (1 + Q_N)` is *not* automatic: it fails for a core with deficiency (the minimal
`−d²` on an interval: `eˣ` is orthogonal to `range (1 + P)`), and it is exactly the closedness input
of the KLMN form-sum theorem.  It is carried as an explicit hypothesis rather than assumed silent.
-/

/-- **The polymer core at scale `N`**, as a `PosSymOp` on the domain of the free operator. -/
abbrev polymerCore (P : PosSymOp F) (D : PolymerForm F) (N : ℕ) : PosSymOp F :=
  polymerOp P (D.V N) (D.sym N) (D.C * D.r ^ N) (D.polymer N)

omit [CompleteSpace F] in
/-- The polymer core differs from the free core by the bounded shift `B_N`. -/
theorem polymerCore_op_eq (P : PosSymOp F) (D : PolymerForm F) (N : ℕ) (x : P.dom) :
    (polymerCore P D N).op x = P.op x + polymerShift D N (x : F) := by
  rw [polymerOp_apply, polymerOpMap, polymerShift]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  abel

omit [CompleteSpace F] in
/-- The core shift of the polymer operator is the free shift plus the perturbation:
`(1 + Q_N)x = (1 + P)x + B_N x`. -/
theorem polymerCore_shiftMap_eq (P : PosSymOp F) (D : PolymerForm F) (N : ℕ) (x : P.dom) :
    (x : F) + (polymerCore P D N).op x
      = (x : F) + P.op x + polymerShift D N (x : F) := by
  rw [polymerCore_op_eq]
  abel

/-- **The Neumann resolvent and the polymer Friedrichs resolvent agree on the common core**: both
send `(1 + Q_N) x` to `x`, for every `x` in the free domain.  This is the identification on the set
where the two extensions are compared, and that set lies in the common form domain. -/
theorem polymerNeumann_eq_friedrichsResolvent_core (P : PosSymOp F) (D : PolymerForm F)
    (N : ℕ) (hN : ‖polymerShift D N‖ < 1) (x : P.dom) :
    polymerNeumannResolvent P D N ((x : F) + (polymerCore P D N).op x)
      = friedrichsResolvent (polymerCore P D N) ((x : F) + (polymerCore P D N).op x) := by
  have h1 : polymerNeumannResolvent P D N ((x : F) + (polymerCore P D N).op x) = (x : F) := by
    rw [polymerCore_shiftMap_eq]
    exact polymerNeumann_shift_core P D N hN x
  have h2 : friedrichsResolvent (polymerCore P D N)
      ((x : F) + (polymerCore P D N).op x) = (x : F) :=
    friedrichsResolvent_shift (polymerCore P D N) x
  rw [h1, h2]

/-- **The Neumann resolvent is the polymer Friedrichs resolvent**, given density of the core shift
range.  The two bounded operators agree on `range (1 + Q_N)`
(`polymerNeumann_eq_friedrichsResolvent_core`), and a continuous linear map is determined by a dense
set.  The density hypothesis is the closedness input of the form-sum theorem; it is stated, not
assumed silently. -/
theorem polymerNeumann_eq_friedrichsResolvent (P : PosSymOp F) (D : PolymerForm F)
    (N : ℕ) (hN : ‖polymerShift D N‖ < 1)
    (hdense : Dense (Set.range fun x : P.dom =>
      (x : F) + (polymerCore P D N).op x)) :
    polymerNeumannResolvent P D N = friedrichsResolvent (polymerCore P D N) := by
  refine ContinuousLinearMap.ext_on (s := Set.range fun x : P.dom =>
    (x : F) + (polymerCore P D N).op x) ?_ ?_
  · exact hdense.mono (fun y hy => Submodule.subset_span hy)
  · rintro _ ⟨x, rfl⟩
    exact polymerNeumann_eq_friedrichsResolvent_core P D N hN x

/-- **The core shift range is dense when the free core is essentially self-adjoint.**  The bounded
Kato–Rellich theorem transfers essential self-adjointness to `Q_N = P + B_N`, and a positive
essentially self-adjoint symmetric operator has dense shift range
(`dense_range_add_one_of_positive_esa`).  This is the closedness input of the form sum, derived
rather than assumed. -/
theorem polymerCore_shiftRange_dense_of_esa (P : PosSymOp F) (D : PolymerForm F) (N : ℕ)
    (hesa : EssentiallySelfAdjointOn P.dom P.op) :
    Dense (Set.range fun x : P.dom => (x : F) + (polymerCore P D N).op x) := by
  have hBsym : ∀ x y : F,
      (inner ℂ (polymerShift D N x) y : ℂ) = inner ℂ x (polymerShift D N y) := by
    intro x y
    simp only [polymerShift, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    rw [D.sym N x y]
  have hesacore : EssentiallySelfAdjointOn P.dom (polymerCore P D N).op := by
    have h := BookProof.KatoRellich.essentiallySelfAdjointOn_add_bounded' (D := P.dom)
      P.op P.sym hesa (polymerShift D N) hBsym
    have hop : (P.op + (polymerShift D N).toLinearMap ∘ₗ P.dom.subtype)
        = (polymerCore P D N).op := by
      ext x
      exact (polymerCore_op_eq P D N x).symm
    rwa [hop] at h
  exact dense_range_add_one_of_positive_esa (polymerCore P D N).sym (polymerCore P D N).pos
    hesacore

/-- **The Neumann resolvent is the polymer Friedrichs resolvent when the free core is essentially
self-adjoint.**  This is `polymerNeumann_eq_friedrichsResolvent` with the per-scale density of the
core shift range replaced by `EssentiallySelfAdjointOn P.dom P.op`. -/
theorem polymerNeumann_eq_friedrichsResolvent_of_esa (P : PosSymOp F) (D : PolymerForm F)
    (N : ℕ) (hN : ‖polymerShift D N‖ < 1)
    (hesa : EssentiallySelfAdjointOn P.dom P.op) :
    polymerNeumannResolvent P D N = friedrichsResolvent (polymerCore P D N) :=
  polymerNeumann_eq_friedrichsResolvent P D N hN
    (polymerCore_shiftRange_dense_of_esa P D N hesa)

/-- **Norm-resolvent convergence of the polymer Friedrichs extensions to the free one**, from the
free essential-self-adjointness input alone: the polymer family's limit operator is the free
Friedrichs extension, and the rate is the polymer rate. -/
theorem polymerFriedrichsResolvent_tendsto (P : PosSymOp F) (D : PolymerForm F)
    (hesa : EssentiallySelfAdjointOn P.dom P.op) :
    Tendsto (fun N : ℕ =>
      ‖friedrichsResolvent (polymerCore P D N) - friedrichsResolvent P‖) atTop (𝓝 0) := by
  have hsmall : ∀ᶠ N : ℕ in atTop, ‖polymerShift D N‖ < 1 :=
    (polymerShift_norm_tendsto_zero D).eventually (Iio_mem_nhds zero_lt_one)
  refine Tendsto.congr' ?_ (polymerNeumann_tendsto P D)
  filter_upwards [hsmall] with N hN
  rw [polymerNeumann_eq_friedrichsResolvent_of_esa P D N hN hesa]

/-- **Norm-resolvent convergence for a free operator given as a positive self-adjoint
realization.**  If the free `PosSymOp` is the Friedrichs realization of a symmetric core, then
`EssentiallySelfAdjointOn P.dom P.op` is a theorem (`essentiallySelfAdjointOn_friedrichsPosSymOp`),
so the polymer Friedrichs resolvents converge to the free one with no further hypothesis. -/
theorem polymerFriedrichsResolvent_tendsto_of_selfAdjoint
    (Q : PosSymOp F) (hdense : Dense (Q.dom : Set F)) (D : PolymerForm F) :
    Tendsto (fun N : ℕ =>
      ‖friedrichsResolvent (polymerCore (friedrichsPosSymOp Q hdense) D N)
        - friedrichsResolvent (friedrichsPosSymOp Q hdense)‖) atTop (𝓝 0) :=
  polymerFriedrichsResolvent_tendsto (friedrichsPosSymOp Q hdense) D
    (essentiallySelfAdjointOn_friedrichsPosSymOp Q hdense)

/-- **Norm-resolvent convergence for a free operator on a graph core of a self-adjoint
extension.**  When the free `PosSymOp` is given on a core that is dense in the graph norm of a
self-adjoint realization `A` (`IsGraphCore P.dom A`), essential self-adjointness follows from the
core transfer principle (`essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore`), so the
polymer Friedrichs resolvents converge with no separate closedness hypothesis. -/
theorem polymerFriedrichsResolvent_tendsto_of_graphCore
    (P : PosSymOp F) {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F}
    (hA : BookProof.EsaClosure.IsSelfAdjointExtension P.op A)
    (hcore : BookProof.GraphCore.IsGraphCore P.dom A) (D : PolymerForm F) :
    Tendsto (fun N : ℕ =>
      ‖friedrichsResolvent (polymerCore P D N) - friedrichsResolvent P‖) atTop (𝓝 0) :=
  polymerFriedrichsResolvent_tendsto P D
    (essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore hA hcore)

/-! ## The Stone flow of the polymer family

Norm-resolvent convergence at the real shift `-1`, `S_N = (A_N + 1)⁻¹ → S = (A + 1)⁻¹`, is
transferred to the resolvent point `i` of Trotter–Kato.  Because `S` is self-adjoint, the
operator `1 - (1 + i) S` is invertible with inverse bounded by `√2`
(`norm_sq_le_two_mul_norm_sq_complexShift`), so `(A - i)⁻¹ = S (1 - (1 + i) S)⁻¹`; the inverse
depends continuously on the norm-convergent family `S_N`, giving strong resolvent convergence.
Trotter–Kato then yields strong convergence of the polymer Stone flows to the free flow. -/

open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato BookProof.StoneBridge
open BookProof.FriedrichsCanonical

omit [CompleteSpace F] in
/-- The shift `1 - (1 + i) S` used to pass from the real resolvent `(A + 1)⁻¹ = S` to
`(A - i)⁻¹`. -/
def complexShiftCLM (S : F →L[ℂ] F) : F →L[ℂ] F :=
  1 - ((1 : ℂ) + Complex.I) • S

theorem norm_sq_le_two_mul_norm_sq_complexShift (S : F →L[ℂ] F) (hS : IsSelfAdjoint S) (x : F) :
    ‖x‖ ^ 2 ≤ 2 * ‖complexShiftCLM S x‖ ^ 2 := by
  have hsym : ∀ u v : F, inner ℂ (S u) v = inner ℂ u (S v) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS
  let a : F := x - S x
  let b : F := S x
  have hB : complexShiftCLM S x = a - Complex.I • b := by
    simp only [complexShiftCLM, a, b, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply]
    rw [add_smul, one_smul]
    abel
  have hreal : (starRingEnd ℂ) (inner ℂ a b) = inner ℂ a b := by
    have h1 : (starRingEnd ℂ) (inner ℂ a b) = inner ℂ b a := inner_conj_symm b a
    have h2 : inner ℂ b a = inner ℂ a b := by
      simp only [a, b, inner_sub_left, inner_sub_right, hsym x x]
    rw [h1, h2]
  have him : (inner ℂ a b).im = 0 := Complex.conj_eq_iff_im.mp hreal
  have hcross : RCLike.re (inner ℂ a (Complex.I • b)) = 0 := by
    rw [inner_smul_right]
    change (Complex.I * inner ℂ a b).re = 0
    rw [Complex.mul_re]
    simp [Complex.I_re, Complex.I_im, him]
  have hB_sq : ‖complexShiftCLM S x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hB, norm_sub_sq (𝕜 := ℂ), hcross]
    simp [norm_smul, Complex.norm_I, mul_comm]
  have hx_sq : ‖x‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (inner ℂ a b) + ‖b‖ ^ 2 := by
    have hx : x = a + b := by
      simp [a, b]
    rw [hx, norm_add_sq (𝕜 := ℂ)]
  have hr_eq : RCLike.re (inner ℂ a b) = (inner ℂ a b).re := rfl
  have hr_le : (inner ℂ a b).re ≤ ‖a‖ * ‖b‖ := by
    have h1 : |(inner ℂ a b).re| ≤ ‖inner ℂ a b‖ := Complex.abs_re_le_norm _
    exact le_trans (le_abs_self _) (le_trans h1 (norm_inner_le_norm a b))
  have hsq : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
  nlinarith [norm_nonneg (complexShiftCLM S x), hsq, hr_le, hB_sq, hx_sq, hr_eq]

/-- The Friedrichs realization of a positive symmetric operator, bundled as an unbounded
self-adjoint operator. -/
def polymerFriedrichsUSA (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    UnboundedSelfAdjoint F :=
  unboundedSelfAdjointOf hdense (friedrichsOp_isSelfAdjointExtension P hdense)

@[simp] theorem polymerFriedrichsUSA_domain (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    (polymerFriedrichsUSA P hdense).domain = friedrichsDomain P := rfl

@[simp] theorem polymerFriedrichsUSA_op (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    (polymerFriedrichsUSA P hdense).op = friedrichsOp P hdense := rfl

/-- The Friedrichs resolvent as a linear equivalence `F ≃ friedrichsDomain P`. -/
def friedrichsResolventEquiv (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    F ≃ₗ[ℂ] friedrichsDomain P := by
  refine LinearEquiv.ofBijective
    { toFun := fun u => ⟨friedrichsResolvent P u, ⟨u, rfl⟩⟩
      map_add' := ?_
      map_smul' := ?_ } ⟨?_, ?_⟩
  · intro u v
    exact Subtype.ext (map_add (friedrichsResolvent P) u v)
  · intro c u
    exact Subtype.ext (map_smul (friedrichsResolvent P) c u)
  · intro u v h
    exact friedrichsResolvent_injective P hdense (congrArg Subtype.val h)
  · intro x
    obtain ⟨u, hu⟩ := x.2
    refine ⟨u, Subtype.ext ?_⟩
    simpa using hu

/-- The corresponding linear equivalence presenting `1 - (1 + i) S` as an automorphism. -/
def complexShiftEquiv (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    F ≃ₗ[ℂ] F :=
  (friedrichsResolventEquiv P hdense).trans
    ((polymerFriedrichsUSA P hdense).shiftEquiv one_ne_zero)

theorem complexShiftEquiv_apply (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (u : F) :
    complexShiftEquiv P hdense u = complexShiftCLM (friedrichsResolvent P) u := by
  rw [complexShiftEquiv, LinearEquiv.trans_apply]
  change (polymerFriedrichsUSA P hdense).shift 1
    (friedrichsResolventEquiv P hdense u) = _
  rw [UnboundedSelfAdjoint.shift_apply]
  change friedrichsOp P hdense
      ⟨friedrichsResolvent P u, resolvent_mem_friedrichsDomain P u⟩
    - (((1 : ℝ) : ℂ) * Complex.I) •
      (friedrichsResolventEquiv P hdense u : F) = _
  rw [show ((friedrichsResolventEquiv P hdense u : friedrichsDomain P) : F) =
    friedrichsResolvent P u from rfl]
  rw [friedrichsOp_resolvent]
  simp only [complexShiftCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply]
  push_cast
  simp only [one_mul]
  rw [add_smul, one_smul]
  abel

/-- The inverse of `1 - (1 + i) S`, as a bounded operator. -/
def complexShiftInverse (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    F →L[ℂ] F :=
  LinearMap.mkContinuous (complexShiftEquiv P hdense).symm.toLinearMap (Real.sqrt 2) fun y => by
    set x : F := (complexShiftEquiv P hdense).symm y with hx
    have hBeq : complexShiftCLM (friedrichsResolvent P) x = y := by
      rw [← complexShiftEquiv_apply P hdense x, hx, LinearEquiv.apply_symm_apply]
    have hsq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
      have h := norm_sq_le_two_mul_norm_sq_complexShift (friedrichsResolvent P)
        (friedrichsResolvent_isSelfAdjoint P) x
      rwa [hBeq] at h
    have h2 : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsq
    have h := Real.sqrt_le_sqrt h2
    simpa [Real.sqrt_sq (norm_nonneg x),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg y))] using h

theorem complexShiftCLM_complexShiftInverse (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (y : F) : complexShiftCLM (friedrichsResolvent P) (complexShiftInverse P hdense y) = y := by
  rw [← complexShiftEquiv_apply P hdense]
  exact LinearEquiv.apply_symm_apply _ _

theorem complexShiftInverse_complexShiftCLM (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (x : F) : complexShiftInverse P hdense (complexShiftCLM (friedrichsResolvent P) x) = x := by
  rw [← complexShiftEquiv_apply P hdense]
  exact LinearEquiv.symm_apply_apply _ _

theorem norm_complexShiftInverse_le (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    ‖complexShiftInverse P hdense‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun y => ?_
  set x : F := (complexShiftEquiv P hdense).symm y with hx
  have hBeq : complexShiftCLM (friedrichsResolvent P) x = y := by
    rw [← complexShiftEquiv_apply P hdense x, hx, LinearEquiv.apply_symm_apply]
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
    have h := norm_sq_le_two_mul_norm_sq_complexShift (friedrichsResolvent P)
      (friedrichsResolvent_isSelfAdjoint P) x
    rwa [hBeq] at h
  have h2 : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsq
  have h := Real.sqrt_le_sqrt h2
  have hxle : ‖x‖ ≤ Real.sqrt 2 * ‖y‖ := by
    simpa [Real.sqrt_sq (norm_nonneg x),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg y))] using h
  simpa [complexShiftInverse, x] using hxle

/-- The resolvent `(A - i)⁻¹` of the Friedrichs realization in terms of `S = (A + 1)⁻¹`. -/
theorem resCLM_one_eq_friedrichsResolvent_comp (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F)) (y : F) :
    (polymerFriedrichsUSA P hdense).resCLM 1 y =
      friedrichsResolvent P (complexShiftInverse P hdense y) := by
  set x : F := complexShiftInverse P hdense y with hx
  let z : friedrichsDomain P := ⟨friedrichsResolvent P x,
    resolvent_mem_friedrichsDomain P x⟩
  have hshift : (polymerFriedrichsUSA P hdense).shift 1 z = y := by
    rw [UnboundedSelfAdjoint.shift_apply]
    change friedrichsOp P hdense z - (((1 : ℝ) : ℂ) * Complex.I) • (z : F) = y
    rw [show friedrichsOp P hdense z = x - friedrichsResolvent P x from
      friedrichsOp_resolvent P hdense x]
    have hB : complexShiftCLM (friedrichsResolvent P) x = y :=
      complexShiftCLM_complexShiftInverse P hdense y
    change (x - friedrichsResolvent P x)
      - (((1 : ℝ) : ℂ) * Complex.I) • (friedrichsResolvent P x) = y
    rw [← hB]
    simp only [complexShiftCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply]
    push_cast
    simp only [one_mul]
    rw [add_smul, one_smul]
    abel
  have hres : (polymerFriedrichsUSA P hdense).res 1 y = z := by
    apply (polymerFriedrichsUSA P hdense).shift_injective one_ne_zero
    rw [UnboundedSelfAdjoint.shift_res _ one_ne_zero y, hshift]
  rw [UnboundedSelfAdjoint.resCLM_apply, hres]

omit [CompleteSpace F] in
theorem complexShiftCLM_sub (S S' : F →L[ℂ] F) :
    complexShiftCLM S - complexShiftCLM S' = ((1 : ℂ) + Complex.I) • (S' - S) := by
  simp only [complexShiftCLM, sub_sub_sub_cancel_left, smul_sub]

theorem norm_sub_complexShiftCLM_le (S S' : F →L[ℂ] F) :
    ‖complexShiftCLM S - complexShiftCLM S'‖ ≤ 2 * ‖S - S'‖ := by
  rw [complexShiftCLM_sub]
  have hc : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
    calc ‖(1 : ℂ) + Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = 2 := by norm_num
  calc ‖((1 : ℂ) + Complex.I) • (S' - S)‖
      ≤ ‖(1 : ℂ) + Complex.I‖ * ‖S' - S‖ := norm_smul_le _ _
    _ ≤ 2 * ‖S' - S‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = 2 * ‖S - S'‖ := by rw [norm_sub_rev S' S]

theorem norm_sub_complexShiftInverse_le (P Q : PosSymOp F)
    (hP : Dense (P.dom : Set F)) (hQ : Dense (Q.dom : Set F)) :
    ‖complexShiftInverse P hP - complexShiftInverse Q hQ‖ ≤
      2 * ‖complexShiftCLM (friedrichsResolvent P)
        - complexShiftCLM (friedrichsResolvent Q)‖ := by
  set SP := friedrichsResolvent P
  set SQ := friedrichsResolvent Q
  set BP := complexShiftCLM SP
  set BQ := complexShiftCLM SQ
  set BinvP := complexShiftInverse P hP
  set BinvQ := complexShiftInverse Q hQ
  have hBP (y : F) : BP y = complexShiftCLM SP y := rfl
  have hBQ (y : F) : BQ y = complexShiftCLM SQ y := rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hpoint : (BinvP - BinvQ) y = BinvP ((BQ - BP) (BinvQ y)) := by
    rw [ContinuousLinearMap.sub_apply]
    calc BinvP y - BinvQ y
        = BinvP y - BinvP (BP (BinvQ y)) := by
            rw [complexShiftInverse_complexShiftCLM P hP (BinvQ y)]
      _ = BinvP (y - BP (BinvQ y)) := by rw [map_sub]
      _ = BinvP ((BQ - BP) (BinvQ y)) := by
            congr 1
            rw [ContinuousLinearMap.sub_apply]
            congr 1
            exact (complexShiftCLM_complexShiftInverse Q hQ y).symm
  have h1 : ‖BinvP ((BQ - BP) (BinvQ y))‖ ≤ ‖BinvP‖ * ‖(BQ - BP) (BinvQ y)‖ :=
    ContinuousLinearMap.le_opNorm BinvP _
  have h2 : ‖(BQ - BP) (BinvQ y)‖ ≤ ‖BQ - BP‖ * ‖BinvQ y‖ :=
    ContinuousLinearMap.le_opNorm (BQ - BP) _
  have h3 : ‖BinvQ y‖ ≤ ‖BinvQ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm BinvQ y
  have hPnorm : ‖BinvP‖ ≤ Real.sqrt 2 := norm_complexShiftInverse_le P hP
  have hQnorm : ‖BinvQ‖ ≤ Real.sqrt 2 := norm_complexShiftInverse_le Q hQ
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnonneg : 0 ≤ ‖BQ - BP‖ := norm_nonneg _
  rw [hpoint]
  calc ‖BinvP ((BQ - BP) (BinvQ y))‖
      ≤ ‖BinvP‖ * (‖BQ - BP‖ * (‖BinvQ‖ * ‖y‖)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2
          (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (norm_nonneg _))
    _ ≤ Real.sqrt 2 * (‖BQ - BP‖ * (Real.sqrt 2 * ‖y‖)) := by
        refine mul_le_mul hPnorm ?_ (by positivity) (Real.sqrt_nonneg 2)
        refine mul_le_mul_of_nonneg_left ?_ hnonneg
        exact mul_le_mul_of_nonneg_right hQnorm (norm_nonneg y)
    _ = (Real.sqrt 2 * Real.sqrt 2) * ‖BQ - BP‖ * ‖y‖ := by ring
    _ = 2 * ‖BQ - BP‖ * ‖y‖ := by rw [hsq]
    _ = 2 * ‖BP - BQ‖ * ‖y‖ := by rw [norm_sub_rev BQ BP]

theorem friedrichsResolvent_norm_le_one (P : PosSymOp F) :
    ‖friedrichsResolvent P‖ ≤ 1 := by
  rw [friedrichsResolvent]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem resCLM_one_eq_mul_complexShiftInverse (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F)) :
    (polymerFriedrichsUSA P hdense).resCLM 1 =
      friedrichsResolvent P * complexShiftInverse P hdense := by
  ext y
  rw [resCLM_one_eq_friedrichsResolvent_comp]
  simp [ContinuousLinearMap.mul_apply]

theorem polymerResolvent_one_tendsto (P : PosSymOp F) (D : PolymerForm F)
    (hdense : Dense (P.dom : Set F)) (hesa : EssentiallySelfAdjointOn P.dom P.op) :
    Tendsto (fun N : ℕ => ‖(polymerFriedrichsUSA (polymerCore P D N) hdense).resCLM 1
        - (polymerFriedrichsUSA P hdense).resCLM 1‖) atTop (𝓝 0) := by
  have hS : Tendsto (fun N : ℕ =>
      ‖friedrichsResolvent (polymerCore P D N) - friedrichsResolvent P‖) atTop (𝓝 0) :=
    polymerFriedrichsResolvent_tendsto P D hesa
  have hbound : Tendsto (fun N : ℕ => (4 + Real.sqrt 2) *
      ‖friedrichsResolvent (polymerCore P D N) - friedrichsResolvent P‖) atTop (𝓝 0) := by
    have h := hS.const_mul (4 + Real.sqrt 2)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun N => norm_nonneg _) fun N => ?_
  rw [resCLM_one_eq_mul_complexShiftInverse (polymerCore P D N) hdense,
    resCLM_one_eq_mul_complexShiftInverse P hdense]
  let SN := friedrichsResolvent (polymerCore P D N)
  let S0 := friedrichsResolvent P
  let BN := complexShiftCLM SN
  let B0 := complexShiftCLM S0
  let BinvN := complexShiftInverse (polymerCore P D N) hdense
  let Binv0 := complexShiftInverse P hdense
  have hBN0 : SN * BinvN - S0 * Binv0 =
      (SN - S0) * BinvN + S0 * (BinvN - Binv0) := by
    rw [sub_mul, mul_sub]
    abel
  rw [hBN0]
  have h1 : ‖(SN - S0) * BinvN‖ ≤ ‖SN - S0‖ * Real.sqrt 2 :=
    le_trans (ContinuousLinearMap.opNorm_comp_le (SN - S0) BinvN)
      (mul_le_mul_of_nonneg_left (norm_complexShiftInverse_le (polymerCore P D N) hdense)
        (norm_nonneg _))
  have h2 : ‖S0 * (BinvN - Binv0)‖ ≤ ‖BinvN - Binv0‖ := by
    change ‖S0.comp (BinvN - Binv0)‖ ≤ ‖BinvN - Binv0‖
    calc ‖S0.comp (BinvN - Binv0)‖
        ≤ ‖S0‖ * ‖BinvN - Binv0‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖BinvN - Binv0‖ :=
          mul_le_mul_of_nonneg_right (friedrichsResolvent_norm_le_one P) (norm_nonneg _)
      _ = ‖BinvN - Binv0‖ := one_mul _
  have h3 : ‖BinvN - Binv0‖ ≤ 2 * ‖B0 - BN‖ := by
    have h := norm_sub_complexShiftInverse_le (polymerCore P D N) P hdense hdense
    rw [norm_sub_rev (complexShiftCLM (friedrichsResolvent (polymerCore P D N)))
      (complexShiftCLM (friedrichsResolvent P))] at h
    simpa [BinvN, Binv0, B0, BN] using h
  have h4 : ‖B0 - BN‖ ≤ 2 * ‖SN - S0‖ := by
    have h := norm_sub_complexShiftCLM_le (friedrichsResolvent P)
      (friedrichsResolvent (polymerCore P D N))
    rw [norm_sub_rev (friedrichsResolvent P)
      (friedrichsResolvent (polymerCore P D N))] at h
    simpa [B0, BN, S0, SN] using h
  have h34 : ‖BinvN - Binv0‖ ≤ 4 * ‖SN - S0‖ := by
    calc ‖BinvN - Binv0‖ ≤ 2 * ‖B0 - BN‖ := h3
      _ ≤ 2 * (2 * ‖SN - S0‖) := mul_le_mul_of_nonneg_left h4 zero_le_two
      _ = 4 * ‖SN - S0‖ := by ring
  have hsum : ‖(SN - S0) * BinvN + S0 * (BinvN - Binv0)‖ ≤
      ‖SN - S0‖ * Real.sqrt 2 + ‖BinvN - Binv0‖ :=
    le_trans (norm_add_le _ _) (add_le_add h1 h2)
  have hsum2 : ‖(SN - S0) * BinvN + S0 * (BinvN - Binv0)‖ ≤
      (4 + Real.sqrt 2) * ‖SN - S0‖ := by
    calc ‖(SN - S0) * BinvN + S0 * (BinvN - Binv0)‖
        ≤ ‖SN - S0‖ * Real.sqrt 2 + ‖BinvN - Binv0‖ := hsum
      _ ≤ ‖SN - S0‖ * Real.sqrt 2 + 4 * ‖SN - S0‖ := by
          linarith [hsum, h34]
      _ = (4 + Real.sqrt 2) * ‖SN - S0‖ := by ring
  exact hsum2

/-- **Strong resolvent convergence of the polymer family at the Trotter–Kato point `i`.**
There is one strong-convergence hypothesis, used by both the fixed-time and the locally uniform
Stone-flow statements. -/
theorem polymerResolvent_strongConvergence (P : PosSymOp F) (D : PolymerForm F)
    (hdense : Dense (P.dom : Set F)) (hesa : EssentiallySelfAdjointOn P.dom P.op) :
    StrongResolventConvergence (polymerFriedrichsUSA P hdense)
      (fun N => polymerFriedrichsUSA (polymerCore P D N) hdense) := by
  intro y
  have hnorm := polymerResolvent_one_tendsto P D hdense hesa
  have hb : Tendsto (fun N : ℕ =>
      ‖(polymerFriedrichsUSA (polymerCore P D N) hdense).resCLM 1
        - (polymerFriedrichsUSA P hdense).resCLM 1‖ * ‖y‖) atTop (𝓝 0) := by
    have := hnorm.mul_const ‖y‖
    simpa using this
  have hzero : Tendsto (fun N : ℕ =>
      ‖((polymerFriedrichsUSA (polymerCore P D N) hdense).resCLM 1
        - (polymerFriedrichsUSA P hdense).resCLM 1) y‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun N : ℕ =>
      ‖(polymerFriedrichsUSA (polymerCore P D N) hdense).resCLM 1
        - (polymerFriedrichsUSA P hdense).resCLM 1‖ * ‖y‖)
      (fun N => norm_nonneg _) (fun N => ContinuousLinearMap.le_opNorm _ y) hb
  have hsub : Tendsto (fun N : ℕ =>
      (polymerFriedrichsUSA (polymerCore P D N) hdense).resCLM 1 y
        - (polymerFriedrichsUSA P hdense).resCLM 1 y) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hzero
  simpa using hsub.add_const ((polymerFriedrichsUSA P hdense).resCLM 1 y)

theorem polymerFriedrichs_flow_tendsto (P : PosSymOp F) (D : PolymerForm F)
    (hdense : Dense (P.dom : Set F)) (hesa : EssentiallySelfAdjointOn P.dom P.op)
    (v : F) (t : ℝ) :
    Tendsto (fun N : ℕ => (polymerFriedrichsUSA (polymerCore P D N) hdense).stoneU t v)
      atTop (𝓝 ((polymerFriedrichsUSA P hdense).stoneU t v)) :=
  trotterKato_tendsto (polymerFriedrichsUSA P hdense)
    (fun N => polymerFriedrichsUSA (polymerCore P D N) hdense)
    (polymerResolvent_strongConvergence P D hdense hesa) v t

/-- **The polymer Stone flows converge locally uniformly in time.**  Strong resolvent
convergence at `i` (`polymerResolvent_strongConvergence`) upgrades by Trotter–Kato to uniform
convergence on every bounded time interval `[-T₀, T₀]`. -/
theorem polymerFriedrichs_flow_tendstoUniformlyOn (P : PosSymOp F) (D : PolymerForm F)
    (hdense : Dense (P.dom : Set F)) (hesa : EssentiallySelfAdjointOn P.dom P.op)
    (v : F) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    TendstoUniformlyOn
      (fun N t => (polymerFriedrichsUSA (polymerCore P D N) hdense).stoneU t v)
      (fun t => (polymerFriedrichsUSA P hdense).stoneU t v) atTop (Set.Icc (-T₀) T₀) :=
  trotterKato_tendstoUniformlyOn (polymerFriedrichsUSA P hdense)
    (fun N => polymerFriedrichsUSA (polymerCore P D N) hdense)
    (polymerResolvent_strongConvergence P D hdense hesa) v hT₀

theorem dense_friedrichsDomain (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) :
    Dense (friedrichsDomain P : Set F) :=
  dense_domain_of_isSelfAdjointExtension hdense
    (friedrichsOp_isSelfAdjointExtension P hdense)

/-- **The polymer Stone flows converge for a free operator given as a positive self-adjoint
realization.**  The 07h realization input already carries essential self-adjointness
(`essentiallySelfAdjointOn_friedrichsPosSymOp`), and its Friedrichs domain is dense, so the
polymer flows converge to the free flow by `polymerFriedrichs_flow_tendsto`. -/
theorem polymerFriedrichs_flow_tendsto_of_selfAdjoint (Q : PosSymOp F)
    (hdense : Dense (Q.dom : Set F)) (D : PolymerForm F) (v : F) (t : ℝ) :
    Tendsto (fun N : ℕ =>
        (polymerFriedrichsUSA (polymerCore (friedrichsPosSymOp Q hdense) D N)
          (dense_friedrichsDomain Q hdense)).stoneU t v) atTop
      (𝓝 ((polymerFriedrichsUSA (friedrichsPosSymOp Q hdense)
          (dense_friedrichsDomain Q hdense)).stoneU t v)) :=
  polymerFriedrichs_flow_tendsto (friedrichsPosSymOp Q hdense) D
    (dense_friedrichsDomain Q hdense)
    (essentiallySelfAdjointOn_friedrichsPosSymOp Q hdense) v t

/-- **The polymer Stone flows converge from a graph-core input.**  When the free operator is
given on a graph core of a self-adjoint extension, essential self-adjointness follows from the
core-transfer principle, so the polymer flows converge to the free flow. -/
theorem polymerFriedrichs_flow_tendsto_of_graphCore
    (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F}
    (hA : BookProof.EsaClosure.IsSelfAdjointExtension P.op A)
    (hcore : BookProof.GraphCore.IsGraphCore P.dom A) (D : PolymerForm F)
    (v : F) (t : ℝ) :
    Tendsto (fun N : ℕ => (polymerFriedrichsUSA (polymerCore P D N) hdense).stoneU t v)
      atTop (𝓝 ((polymerFriedrichsUSA P hdense).stoneU t v)) :=
  polymerFriedrichs_flow_tendsto P D hdense
    (essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore hA hcore) v t

/-- **Locally uniform flow convergence for a free positive self-adjoint realization.** -/
theorem polymerFriedrichs_flow_tendstoUniformlyOn_of_selfAdjoint (Q : PosSymOp F)
    (hdense : Dense (Q.dom : Set F)) (D : PolymerForm F) (v : F) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    TendstoUniformlyOn
      (fun N t => (polymerFriedrichsUSA (polymerCore (friedrichsPosSymOp Q hdense) D N)
        (dense_friedrichsDomain Q hdense)).stoneU t v)
      (fun t => (polymerFriedrichsUSA (friedrichsPosSymOp Q hdense)
        (dense_friedrichsDomain Q hdense)).stoneU t v) atTop (Set.Icc (-T₀) T₀) :=
  polymerFriedrichs_flow_tendstoUniformlyOn (friedrichsPosSymOp Q hdense) D
    (dense_friedrichsDomain Q hdense)
    (essentiallySelfAdjointOn_friedrichsPosSymOp Q hdense) v hT₀

/-- **Locally uniform flow convergence from a graph-core input.** -/
theorem polymerFriedrichs_flow_tendstoUniformlyOn_of_graphCore
    (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F}
    (hA : BookProof.EsaClosure.IsSelfAdjointExtension P.op A)
    (hcore : BookProof.GraphCore.IsGraphCore P.dom A) (D : PolymerForm F)
    (v : F) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    TendstoUniformlyOn
      (fun N t => (polymerFriedrichsUSA (polymerCore P D N) hdense).stoneU t v)
      (fun t => (polymerFriedrichsUSA P hdense).stoneU t v) atTop (Set.Icc (-T₀) T₀) :=
  polymerFriedrichs_flow_tendstoUniformlyOn P D hdense
    (essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore hA hcore) v hT₀


end
