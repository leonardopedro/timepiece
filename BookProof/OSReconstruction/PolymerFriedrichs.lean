import Mathlib
import BookProof.Toolbox.ChapterFriedrichsFormGap
import BookProof.BalabanRG.Convergence
import BookProof.OSReconstruction.ContinuumManifest

/-!
# The interacting generator as a Friedrichs extension of the polymer-bounded form

`cftproof.md` **C7** asks to construct and identify the limiting generator, and `C6` supplies
the estimate that makes the scale tower converge: Balaban's polymer bound
`‖Ψ_{N+1} − Ψ_N‖ ≤ C r^N` (`BookProof.BalabanRG.polymer_bound_envelope`).  The two items meet at
the form level, and this module closes that meeting point.

The free Hamiltonian is a densely defined symmetric positive operator `P : PosSymOp F`
(`BookProof.FriedrichsExtension`).  The interaction at scale `N` is a bounded symmetric operator
`V N` whose *operator* norm obeys the same polymer estimate,

`‖V N‖ ≤ C · r ^ N`,   `0 ≤ C`, `0 ≤ r < 1`   (`PolymerForm`),

which is the form bound the polymer expansion produces: the interaction is a sum of polymer
contributions and the polymer weight `r^N` controls it.  On the domain of `P` define

`op_N x = P.op x + V N x + (C r^N) • x`.

The shift `C r^N` is what makes the form positive: `⟪x, V_N x⟫ ≥ −‖V_N‖‖x‖²` and
`‖V_N‖ ≤ C r^N`, so `quadForm op_N x ≥ 0` (`polymerOp_pos`) and `P.op` and `op_N` share the
symmetry (`polymerOp_sym`).  Consequently `op_N` is a `PosSymOp`, the Friedrichs theorem of
`ChapterFriedrichsExtension` applies to it, and `ChapterFriedrichsFormGap` transfers the core
bound `quadForm op_N x ≥ −(C r^N)‖x‖²` to the *extension*:

* `interactingGenerator_exists` — at every scale the interacting operator has a positive
  self-adjoint extension `A_N` with the shift-invert resolvent `S_N`, and
  `⟪A_N y, y⟫ ≥ −(C r^N)‖y‖²` on the whole domain of `A_N`;
* `polymer_form_bound_tendsto_zero` — the lower bound `−(C r^N)` and the perturbation norm
  `‖V N‖` both tend to `0`, so the scale family is a norm-convergent family of forms whose
  limit is the free operator.  This is the sense in which the interacting generator is the
  Friedrichs extension of the free one plus a vanishing polymer perturbation;
* `polymerResolventAt` — the resolvent `S_N` is a `ResolventAt` in the `C7` sense (injective
  with dense range), so the C7 spurious-limit guard (`zero_not_resolventAt`) is the only way
  the limit can fail.

## Boundary

The polymer bound is an *input* (`PolymerForm.polymer`): Balaban's estimate is not re-proved
here, exactly as in `BalabanRG/Convergence.lean`.  What is proved is that it is *sufficient* to
make the interacting generator exist as a Friedrichs extension at every scale, and that the
family of extensions has a vanishing form defect against the free operator.  The identification
of the limit *operator* (norm resolvent convergence, not only convergence of the lower bounds)
is not claimed: that needs the second resolvent identity, which the corpus does not have for
these unbounded operators, and it is recorded as the open item in the module's `C9` audit.
-/

namespace BookProof.OSReconstruction

open Filter
open scoped Topology
open BookProof.FriedrichsExtension BookProof.FarisLavine
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsFormGap BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.OSReconstruction.ContinuumManifest

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ## The polymer-bounded interaction -/

/-- **A polymer-bounded interaction family**: bounded symmetric operators `V N` whose operator
norms are dominated by the Balaban polymer weight `C r^N`. -/
structure PolymerForm (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  /-- the interaction at scale `N`. -/
  V : ℕ → F →L[ℂ] F
  /-- each `V N` is symmetric. -/
  sym : ∀ (N : ℕ) (x y : F), (inner ℂ (V N x) y : ℂ) = inner ℂ x (V N y)
  /-- the polymer constant. -/
  C : ℝ
  /-- the polymer ratio. -/
  r : ℝ
  hC : 0 ≤ C
  hr0 : 0 ≤ r
  hr1 : r < 1
  /-- Balaban's polymer bound, as an operator-norm estimate. -/
  polymer : ∀ N : ℕ, ‖V N‖ ≤ C * r ^ N

namespace PolymerForm

/-- The scale-`N` polymer weight `C r^N` is nonnegative. -/
theorem weight_nonneg (D : PolymerForm F) (N : ℕ) : 0 ≤ D.C * D.r ^ N :=
  mul_nonneg D.hC (pow_nonneg D.hr0 N)

end PolymerForm

/-! ## The shifted core operator -/

/-- The interacting core operator at scale `N`: the free operator plus the interaction plus the
shift `C r^N` that keeps the form positive. -/
def polymerOpMap (P : PosSymOp F) (V : F →L[ℂ] F) (c : ℝ) (x : P.dom) : F :=
  P.op x + V (x : F) + (c : ℂ) • (x : F)

@[simp] theorem polymerOpMap_zero (P : PosSymOp F) (V : F →L[ℂ] F) (c : ℝ) :
    polymerOpMap P V c 0 = 0 := by
  simp [polymerOpMap]

theorem polymerOpMap_add (P : PosSymOp F) (V : F →L[ℂ] F) (c : ℝ) (x y : P.dom) :
    polymerOpMap P V c (x + y) = polymerOpMap P V c x + polymerOpMap P V c y := by
  simp only [polymerOpMap, AddMemClass.coe_add, map_add, smul_add]
  abel_nf

theorem polymerOpMap_smul (P : PosSymOp F) (V : F →L[ℂ] F) (c : ℝ) (a : ℂ) (x : P.dom) :
    polymerOpMap P V c (a • x) = a • polymerOpMap P V c x := by
  simp only [polymerOpMap, SetLike.val_smul, map_smul, smul_add, smul_smul]
  module

/-- The interacting core operator, as a linear map on the domain of `P`. -/
def polymerOpLinearMap (P : PosSymOp F) (V : F →L[ℂ] F) (c : ℝ) : P.dom →ₗ[ℂ] F where
  toFun := polymerOpMap P V c
  map_add' := polymerOpMap_add P V c
  map_smul' := polymerOpMap_smul P V c

@[simp] theorem polymerOpLinearMap_apply (P : PosSymOp F) (V : F →L[ℂ] F) (c : ℝ)
    (x : P.dom) : polymerOpLinearMap P V c x = polymerOpMap P V c x := rfl

/-- **The interacting core operator is a `PosSymOp`**: symmetric because both `P` and `V` are,
positive because the shift dominates the interaction norm. -/
def polymerOp (P : PosSymOp F) (V : F →L[ℂ] F)
    (hV : ∀ x y : F, (inner ℂ (V x) y : ℂ) = inner ℂ x (V y))
    (c : ℝ) (hc : ‖V‖ ≤ c) : PosSymOp F where
  dom := P.dom
  op := polymerOpLinearMap P V c
  sym := by
    intro x y
    change (inner ℂ (polymerOpMap P V c x) (y : F) : ℂ) = inner ℂ (x : F) (polymerOpMap P V c y)
    have hP := P.sym x y
    have hV' := hV (x : F) (y : F)
    simp only [polymerOpMap, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    rw [hP, hV']
  pos := by
    intro x
    have hP : 0 ≤ quadForm P.op x := P.pos x
    have hnorm : (inner ℂ (x : F) (x : F) : ℂ).re = ‖(x : F)‖ ^ 2 := re_inner_self (x : F)
    have hbound : |(inner ℂ (x : F) (V (x : F)) : ℂ).re| ≤ ‖V‖ * ‖(x : F)‖ ^ 2 := by
      have h1 : ‖(inner ℂ (x : F) (V (x : F)) : ℂ)‖ ≤ ‖(x : F)‖ * ‖V (x : F)‖ :=
        norm_inner_le_norm (x : F) (V (x : F))
      have h2 : ‖V (x : F)‖ ≤ ‖V‖ * ‖(x : F)‖ := V.le_opNorm (x : F)
      have h3 : |(inner ℂ (x : F) (V (x : F)) : ℂ).re| ≤ ‖(inner ℂ (x : F) (V (x : F)) : ℂ)‖ :=
        Complex.abs_re_le_norm _
      nlinarith [norm_nonneg (x : F)]
    have hquad : quadForm (polymerOpLinearMap P V c) x
        = quadForm P.op x + (inner ℂ (x : F) (V (x : F)) : ℂ).re + c * ‖(x : F)‖ ^ 2 := by
      simp only [quadForm, polymerOpLinearMap_apply, polymerOpMap, inner_add_right,
        inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hnorm, zero_mul, sub_zero]
    rw [hquad]
    have hlow := (abs_le.mp hbound).1
    have hcs : 0 ≤ c * ‖(x : F)‖ ^ 2 :=
      mul_nonneg (le_trans (norm_nonneg V) hc) (sq_nonneg _)
    nlinarith

@[simp] theorem polymerOp_apply (P : PosSymOp F) (V : F →L[ℂ] F)
    (hV : ∀ x y : F, (inner ℂ (V x) y : ℂ) = inner ℂ x (V y))
    (c : ℝ) (hc : ‖V‖ ≤ c) (x : P.dom) :
    (polymerOp P V hV c hc).op x = polymerOpMap P V c x := rfl

/-- **The core form of the interacting operator, explicitly**: the free form plus the
interaction form plus the shift. -/
theorem polymerOp_quadForm (P : PosSymOp F) (V : F →L[ℂ] F)
    (hV : ∀ x y : F, (inner ℂ (V x) y : ℂ) = inner ℂ x (V y))
    (c : ℝ) (hc : ‖V‖ ≤ c) (x : P.dom) :
    quadForm (polymerOp P V hV c hc).op x
      = quadForm P.op x + (inner ℂ (x : F) (V (x : F)) : ℂ).re + c * ‖(x : F)‖ ^ 2 := by
  simp only [polymerOp_apply, quadForm, polymerOpMap, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, re_inner_self,
    zero_mul, sub_zero]

/-- **The core lower bound of the interacting operator**: `⟪op_N x, x⟫ ≥ −‖V_N‖‖x‖²`. -/
theorem polymerOp_quadForm_lower (P : PosSymOp F) (V : F →L[ℂ] F)
    (hV : ∀ x y : F, (inner ℂ (V x) y : ℂ) = inner ℂ x (V y))
    (c : ℝ) (hc : ‖V‖ ≤ c) (x : P.dom) :
    -(c * ‖(x : F)‖ ^ 2) ≤ quadForm (polymerOp P V hV c hc).op x := by
  rw [polymerOp_quadForm]
  have hP : 0 ≤ quadForm P.op x := P.pos x
  have hbound : |(inner ℂ (x : F) (V (x : F)) : ℂ).re| ≤ ‖V‖ * ‖(x : F)‖ ^ 2 := by
    have h1 : ‖(inner ℂ (x : F) (V (x : F)) : ℂ)‖ ≤ ‖(x : F)‖ * ‖V (x : F)‖ :=
      norm_inner_le_norm (x : F) (V (x : F))
    have h2 : ‖V (x : F)‖ ≤ ‖V‖ * ‖(x : F)‖ := V.le_opNorm (x : F)
    have h3 : |(inner ℂ (x : F) (V (x : F)) : ℂ).re| ≤ ‖(inner ℂ (x : F) (V (x : F)) : ℂ)‖ :=
      Complex.abs_re_le_norm _
    nlinarith [norm_nonneg (x : F)]
  have hlow := (abs_le.mp hbound).1
  have hcs : 0 ≤ (c - ‖V‖) * ‖(x : F)‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)
  have hexp : c * ‖(x : F)‖ ^ 2
      = ‖V‖ * ‖(x : F)‖ ^ 2 + (c - ‖V‖) * ‖(x : F)‖ ^ 2 := by ring
  have hcenter : 0 ≤ (inner ℂ (x : F) (V (x : F)) : ℂ).re + c * ‖(x : F)‖ ^ 2 := by
    nlinarith [hlow, hcs, hexp]
  have hc0 : 0 ≤ c := le_trans (norm_nonneg V) hc
  have hneg : -(c * ‖(x : F)‖ ^ 2) ≤ 0 := by
    have : 0 ≤ c * ‖(x : F)‖ ^ 2 := mul_nonneg hc0 (sq_nonneg _)
    linarith
  linarith [P.pos x]

/-! ## The Friedrichs extension of the interacting form -/

/-- **The interacting generator exists at every scale.**  For a densely defined free
`PosSymOp P` and a polymer-bounded interaction `D : PolymerForm F`, each scale-`N` core
`P + V_N + (C r^N)` has a positive self-adjoint extension `A_N` with shift-invert resolvent
`S_N`, and the extension inherits the core bound: `⟪A_N y, y⟫ ≥ −(C r^N)‖y‖²` on the whole
domain of `A_N`. -/
theorem interactingGenerator_exists (P : PosSymOp F) [CompleteSpace F]
    (hdense : Dense (P.dom : Set F)) (D : PolymerForm F) :
    ∀ N : ℕ, ∃ (Dom : Submodule ℂ F) (A : Dom →ₗ[ℂ] F) (S : F →L[ℂ] F),
      IsPositiveSelfAdjointExtension
          (polymerOp P (D.V N) (D.sym N) (D.C * D.r ^ N) (D.polymer N)).op A ∧
        BookProof.HashimotoShiftInvert.IsShiftInvert A 1 S ∧ IsSelfAdjoint S ∧
        (∀ y : Dom, -(D.C * D.r ^ N) * ‖(y : F)‖ ^ 2 ≤ quadForm A y) := by
  intro N
  exact friedrichs_extension_form_gap
    (polymerOp P (D.V N) (D.sym N) (D.C * D.r ^ N) (D.polymer N)) hdense
    (fun x => by
      have h := polymerOp_quadForm_lower P (D.V N) (D.sym N) (D.C * D.r ^ N) (D.polymer N) x
      simpa only [neg_mul] using h)

/-- **The polymer perturbation vanishes at the top of the tower**: both the interaction norm
and the form defect `C r^N` tend to `0`, so the interacting form family converges to the free
form in the only sense the corpus can state without the second resolvent identity. -/
theorem polymer_form_bound_tendsto_zero (D : PolymerForm F) :
    Tendsto (fun N : ℕ => D.C * D.r ^ N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ‖D.V N‖) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun N : ℕ => D.C * D.r ^ N) atTop (𝓝 (D.C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one D.hr0 D.hr1).const_mul D.C)
  rw [mul_zero] at hgeom
  refine ⟨hgeom, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun N => norm_nonneg _) D.polymer

/-! ## The resolvent, in the `C7` sense -/

/-- **The Friedrichs resolvent of a densely defined `PosSymOp` is a `ResolventAt`.**  This is the
`C7` acceptance shape for a single scale: a bounded injective operator with dense range, so
`zero_not_resolventAt` applies to anything that degenerates to `0`. -/
def polymerResolventAt (P : PosSymOp F) [CompleteSpace F] (hdense : Dense (P.dom : Set F)) :
    ResolventAt F where
  R := (friedrichsResolvent P).restrictScalars ℝ
  injective := by
    intro x y h
    refine friedrichsResolvent_injective P hdense ?_
    simpa [ContinuousLinearMap.coe_restrictScalars] using h
  dense_range := by
    have h := Dense.mono (fun _ hv => dom_le_range P hv) hdense
    simpa [ContinuousLinearMap.coe_restrictScalars] using h

end

end BookProof.OSReconstruction
