import BookProof.Qym.ChapterYangMillsSecondQuantizationTensorCLM

/-!
# The bound `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` is attained on a pure tensor at an eigenvector of `‖A‖`

`BookProof.SecondQuantTensorCLM.dGammaSumCLM_opNorm_le` proves `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` for a bounded
one-particle operator, in any dimension.  This module exhibits the vectors on which the constant is
reached, and states precisely when that happens.

## Contents

* **`dGammaSum_purePow_const`** — on a pure tensor whose slots are all the *same* vector `a`, the
  sum form acts by a scalar: if `A a = ρ • a` then
  `dΓ(A)⁽ⁿ⁾ (a ⊗ ⋯ ⊗ a) = (n ρ) • (a ⊗ ⋯ ⊗ a)`.  One slot differentiates at a time and every slot
  differentiates the same way, so the sum over slots is the factor `n` — this is where the constant
  `n` in the bound comes from.
* `norm_purePow_const` — `‖a ⊗ ⋯ ⊗ a‖ = ‖a‖ ^ n`, the cross norm read off slot by slot.
* `norm_dGammaSum_purePow_const` — hence `‖dΓ(A)⁽ⁿ⁾ x‖ = n ‖ρ‖ ‖x‖` on that pure tensor `x`.
* **`dGammaSumCLM_opNorm_eq_of_eigen`** — if `‖A‖` is an **eigenvalue** of `A`, with eigenvector
  `a ≠ 0` (`A a = ‖A‖ • a`), then `‖dΓ(A)⁽ⁿ⁾‖ = n ‖A‖` **exactly**: the upper bound is
  `dGammaSumCLM_opNorm_le` and the lower bound is the pure tensor above, on which the bound is
  attained.
* **`dGammaSum_opNorm_attained`** — the attainment statement itself: that pure tensor satisfies
  `‖dΓ(A)⁽ⁿ⁾ x‖ = n ‖A‖ ‖x‖` with `x ≠ 0`.

## Honest boundary

The eigenvalue hypothesis is **not** removable, and no claim is made without it.  For a bounded `A`
whose norm is not attained on a unit vector — a one-sided shift on `ℓ²`, a multiplication operator
on `L²` — `‖dΓ(A)⁽ⁿ⁾‖ = n ‖A‖` still holds for the *operator norm* (the bound here is the sharp one,
by the standard argument on near-maximising vectors), but no single pure tensor attains it: on
`a ⊗ ⋯ ⊗ a` the cross terms collapse the value to at most `√n ‖A a‖ ‖a‖^{n-1}` when `A a ⊥ a`,
and to `n ‖A‖ ‖a‖^n` only in the eigenvector case proved here.  Nothing here identifies the
spectrum of `dΓ(A)` beyond these eigenvectors: `dΓ` is additive on eigenvalues of a common
eigenbasis (`Σⱼ λ(f j)`, cf. `BookProof.SecondQuantSum.dGammaSum_powVec_diag`), which is a
different statement.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantSharp

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.SecondQuantSum
open BookProof.SecondQuantTensorCLM

noncomputable section

variable (Hs : BookProof.TensorCore.IPSpace)

/-! ## The pure tensor of one repeated vector -/

/-- **On a constant pure tensor the sum form is multiplication by `n ρ`.**  If `A a = ρ • a`, then
`dΓ(A)⁽ⁿ⁾` acts on `a ⊗ ⋯ ⊗ a` by the scalar `n • ρ`: each of the `n` slots differentiates the same
way, so the Leibniz recursion accumulates `n` copies of `ρ`. -/
theorem dGammaSum_purePow_const (A : Hs.carrier →ₗ[ℂ] Hs.carrier) {ρ : ℂ} {a : Hs.carrier}
    (ha : A a = ρ • a) (n : ℕ) :
    dGammaSum Hs A n (purePow Hs n (fun _ => a)) = ((n : ℂ) * ρ) • purePow Hs n (fun _ => a) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [purePow_succ, dGammaSum_tmul]
      have htail : Fin.tail (fun _ : Fin (n + 1) => a) = (fun _ : Fin n => a) := by
        funext i
        rfl
      rw [htail, ha, ih]
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
      congr 1
      push_cast
      ring

/-- **The norm of a constant pure tensor** is the `n`-th power of the slot norm. -/
theorem norm_purePow_const (a : Hs.carrier) (n : ℕ) :
    ‖purePow Hs n (fun _ : Fin n => a)‖ = ‖a‖ ^ n := by
  induction n with
  | zero =>
      change ‖(1 : ℂ)‖ = ‖a‖ ^ 0
      rw [pow_zero, norm_one]
  | succ n ih =>
      rw [purePow_succ]
      have htail : Fin.tail (fun _ : Fin (n + 1) => a) = (fun _ : Fin n => a) := by
        funext i
        rfl
      rw [htail, TensorProduct.norm_tmul, ih, pow_succ]
      ring

/-- **`dΓ(A)⁽ⁿ⁾` scales a constant pure tensor by `n ‖ρ‖`** when `A a = ρ • a`. -/
theorem norm_dGammaSum_purePow_const (A : Hs.carrier →ₗ[ℂ] Hs.carrier) {ρ : ℂ} {a : Hs.carrier}
    (ha : A a = ρ • a) (n : ℕ) :
    ‖dGammaSum Hs A n (purePow Hs n (fun _ => a))‖
      = (n : ℝ) * ‖ρ‖ * ‖purePow Hs n (fun _ : Fin n => a)‖ := by
  rw [dGammaSum_purePow_const Hs A ha n, norm_smul, norm_mul, Complex.norm_natCast,
    norm_purePow_const]

/-! ## Sharpness at an eigenvector of the norm -/

/-- **The bound `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` is attained at a pure tensor** when `‖A‖` is an eigenvalue of
`A`: for an eigenvector `a ≠ 0` with eigenvalue `‖A‖`, the pure tensor `a ⊗ ⋯ ⊗ a` satisfies
`‖dΓ(A)⁽ⁿ⁾ x‖ = n ‖A‖ ‖x‖`. -/
theorem dGammaSum_opNorm_attained (A : Hs.carrier →L[ℂ] Hs.carrier) {a : Hs.carrier}
    (ha : A a = (‖A‖ : ℂ) • a) (ha0 : a ≠ 0) (n : ℕ) :
    ‖dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (purePow Hs n (fun _ => a))‖
        = (n : ℝ) * ‖A‖ * ‖purePow Hs n (fun _ : Fin n => a)‖
      ∧ purePow Hs n (fun _ : Fin n => a) ≠ 0 := by
  have hρ : ‖(((‖A‖ : ℝ)) : ℂ)‖ = ‖A‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg A)]
  have hne : (purePow Hs n (fun _ : Fin n => a)) ≠ 0 :=
    norm_ne_zero_iff.mp (by
      rw [norm_purePow_const]
      exact pow_ne_zero n (norm_ne_zero_iff.mpr ha0))
  refine ⟨?_, hne⟩
  have h := norm_dGammaSum_purePow_const Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) ha n
  rw [hρ] at h
  exact h

/-- **Sharpness of the boundedness constant.**  If `‖A‖` is an eigenvalue of the bounded
one-particle operator `A`, then `‖dΓ(A)⁽ⁿ⁾‖ = n ‖A‖` exactly: the inequality is
`dGammaSumCLM_opNorm_le`, and equality is read off the constant pure tensor built from an
eigenvector of `‖A‖`. -/
theorem dGammaSumCLM_opNorm_eq_of_eigen (A : Hs.carrier →L[ℂ] Hs.carrier) {a : Hs.carrier}
    (ha : A a = (‖A‖ : ℂ) • a) (ha0 : a ≠ 0) (n : ℕ) :
    ‖dGammaSumCLM Hs A n‖ = (n : ℝ) * ‖A‖ := by
  refine le_antisymm (dGammaSumCLM_opNorm_le Hs A n) ?_
  set x : (Hs.pow n).carrier := purePow Hs n (fun _ : Fin n => a) with hx
  have hxnorm : ‖x‖ = ‖a‖ ^ n := by
    rw [hx, norm_purePow_const]
  have hxpos : 0 < ‖x‖ := by
    rw [hxnorm]
    exact pow_pos (norm_pos_iff.mpr ha0) n
  have hρ : ‖(((‖A‖ : ℝ)) : ℂ)‖ = ‖A‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg A)]
  have hattain : ‖dGammaSumCLM Hs A n x‖ = (n : ℝ) * ‖A‖ * ‖x‖ := by
    have h := norm_dGammaSum_purePow_const Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) ha n
    rw [hρ] at h
    rw [hx, dGammaSumCLM_apply]
    exact h
  refine le_of_mul_le_mul_right ?_ hxpos
  rw [← hattain]
  exact ContinuousLinearMap.le_opNorm (dGammaSumCLM Hs A n) x

end

end BookProof.SecondQuantSharp
