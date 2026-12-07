import Mathlib
import BookProof.OSReconstruction.PolymerFriedrichs
import BookProof.Sirk.ChapterHashimotoShiftInvert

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

## Boundary

The convergence proved here is convergence of the resolvent of `A_0 + B_N` — the free Friedrichs
extension perturbed by the bounded polymer interaction — to the free resolvent.  That the resulting
operator coincides with the Friedrichs extension of the *polymer core* (`polymerOp`) is **not**
claimed: both are positive self-adjoint extensions of the same symmetric operator, but the corpus
has no uniqueness theorem for Friedrichs extensions of form-perturbed cores, and `IsShiftInvert`
uniqueness (`isShiftInvert_unique`) presupposes a shared bounded inverse, which is exactly what is
being proved.  The identification is the boundary; the convergence itself is not conditional.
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

end
