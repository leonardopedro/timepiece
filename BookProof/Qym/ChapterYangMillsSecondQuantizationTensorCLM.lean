import BookProof.Qym.ChapterYangMillsSecondQuantizationBounded
import BookProof.Toolbox.ChapterTensorOperatorBound

/-!
# The continuous tensor product of bounded maps, and `dΓ(A)` is bounded

`Mathlib`'s `TensorProduct.map` is a plain linear map: `Mathlib` knows that it is continuous when
both factors are *isometries* (`TensorProduct.mapIsometry`), but the continuous linear map version
is still on its TODO list.  `BookProof.TensorOpBound.norm_map_le` supplies the missing norm
estimate for arbitrary bounded factors, and this module turns it into the bundled map

> `TensorProduct.mapCLM S T : E ⊗[ℂ] F →L[ℂ] E' ⊗[ℂ] F'`,  with `‖mapCLM S T‖ ≤ ‖S‖ ‖T‖`.

That is the tool `BookProof.SecondQuantBounded` was missing: with it the sum form can be built
inside the bounded operators *without any finite dimensionality*, by the same Leibniz recursion
that defines it algebraically.

## Contents

* `TensorProduct.mapCLM`, `mapCLM_apply`, `mapCLM_tmul` — the bundled tensor product of bounded
  maps, its underlying linear map and its value on an elementary tensor.
* `TensorProduct.norm_mapCLM_le` — `‖mapCLM S T u‖ ≤ ‖S‖ ‖T‖ ‖u‖`, and
  `TensorProduct.opNorm_mapCLM_le` — `‖mapCLM S T‖ ≤ ‖S‖ ‖T‖` at the level of operator norms.
* `dGammaSumCLM` — the sum form `dΓ(A)⁽ⁿ⁾` as a **bounded** operator, by the recursion
  `dΓ⁽⁰⁾ = 0`, `dΓ⁽ⁿ⁺¹⁾ = A ⊗ 1 + 1 ⊗ dΓ⁽ⁿ⁾`, now with `mapCLM` in place of `TensorProduct.map`.
* `dGammaSumCLM_coe` — it is the algebraic sum form: forgetting the continuity recovers
  `BookProof.SecondQuantSum.dGammaSum`.  So the two are the same operator, one with a norm
  bound attached.
* **`dGammaSum_bounded_univ`** — for a bounded one-particle operator `A`, the sum form is
  continuous and satisfies `‖dΓ(A)⁽ⁿ⁾ x‖ ≤ ‖dΓ(A)⁽ⁿ⁾‖ ‖x‖` on the whole `n`-particle space, with
  **no finite-dimensionality hypothesis** (compare
  `BookProof.SecondQuantBounded.dGammaSum_bounded`, which needs `FiniteDimensional`).
* **`dGammaSumCLM_opNorm_le`** — the sharp classical bound `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖`.
* **`dGammaSum_opNorm_le`** — the same bound for the algebraic sum form, on vectors,
  `‖dΓ(A)⁽ⁿ⁾ x‖ ≤ n ‖A‖ ‖x‖`, which is the form a graph-norm argument consumes; and
  **`dGammaSector_opNorm_le`** — its symmetric-sector form, on `sector (bosonicProj n)`.

## Honest boundary

The bound `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖` is not claimed here to be attained; that is
`BookProof.SecondQuantSharp.dGammaSumCLM_opNorm_eq_of_eigen`, where `‖A‖` is an eigenvalue with an
eigenvector (and that module records why no single pure tensor need attain it otherwise).

A bounded `A` is what this module is about: the `99`-mode Yang–Mills operator `A99` is
*unbounded*, and `dΓ(A99)` is not a bounded operator, so nothing here claims it is — what holds
for that operator is symmetry on the whole space (`dGammaSum_isSymmetric`, no boundedness needed)
and the correspondence with the sector operator on its domain
(`BookProof.SecondQuant99.dGammaSum99_eq_sectorOp`).

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantTensorCLM

open scoped TensorProduct
open BookProof.TensorCore BookProof.SecondQuantSum BookProof.PermSector BookProof.ReducedEsa

noncomputable section

/-! ## The continuous tensor product of bounded maps -/

section MapCLM

variable {E E' F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- **The tensor product of two bounded maps, as a bounded map.**  `Mathlib` has this only for
isometries; the norm estimate `‖(S ⊗ T) u‖ ≤ ‖S‖ ‖T‖ ‖u‖` of
`BookProof.TensorOpBound.norm_map_le` is what makes the bundled version possible. -/
def _root_.TensorProduct.mapCLM (S : E →L[ℂ] E') (T : F →L[ℂ] F') :
    E ⊗[ℂ] F →L[ℂ] E' ⊗[ℂ] F' :=
  LinearMap.mkContinuous (TensorProduct.map S.toLinearMap T.toLinearMap) (‖S‖ * ‖T‖)
    (fun u => by
      simpa using BookProof.TensorOpBound.norm_map_le S.toLinearMap T.toLinearMap
        (norm_nonneg S) (norm_nonneg T) (fun a => S.le_opNorm a)
        (fun b => T.le_opNorm b) u)

/-- The underlying linear map of `mapCLM` is `TensorProduct.map`. -/
@[simp] theorem _root_.TensorProduct.mapCLM_apply (S : E →L[ℂ] E') (T : F →L[ℂ] F')
    (u : E ⊗[ℂ] F) :
    TensorProduct.mapCLM S T u = TensorProduct.map S.toLinearMap T.toLinearMap u := rfl

/-- `mapCLM` on an elementary tensor. -/
@[simp] theorem _root_.TensorProduct.mapCLM_tmul (S : E →L[ℂ] E') (T : F →L[ℂ] F')
    (a : E) (b : F) :
    TensorProduct.mapCLM S T (a ⊗ₜ[ℂ] b) = S a ⊗ₜ[ℂ] T b := by
  rw [TensorProduct.mapCLM_apply, TensorProduct.map_tmul]
  rfl

/-- As a linear map, `mapCLM` is `TensorProduct.map`. -/
theorem _root_.TensorProduct.toLinearMap_mapCLM (S : E →L[ℂ] E') (T : F →L[ℂ] F') :
    ((TensorProduct.mapCLM S T : E ⊗[ℂ] F →L[ℂ] E' ⊗[ℂ] F') :
        E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
      = TensorProduct.map S.toLinearMap T.toLinearMap := rfl

/-- `mapCLM` is additive in the left factor. -/
theorem _root_.TensorProduct.mapCLM_add_left (S₁ S₂ : E →L[ℂ] E') (T : F →L[ℂ] F') :
    TensorProduct.mapCLM (S₁ + S₂) T =
      TensorProduct.mapCLM S₁ T + TensorProduct.mapCLM S₂ T := by
  ext u
  change TensorProduct.map (S₁.toLinearMap + S₂.toLinearMap) T.toLinearMap u =
    (TensorProduct.map S₁.toLinearMap T.toLinearMap +
      TensorProduct.map S₂.toLinearMap T.toLinearMap) u
  rw [TensorProduct.map_add_left]

/-- `mapCLM` is additive in the right factor. -/
theorem _root_.TensorProduct.mapCLM_add_right (S : E →L[ℂ] E') (T₁ T₂ : F →L[ℂ] F') :
    TensorProduct.mapCLM S (T₁ + T₂) =
      TensorProduct.mapCLM S T₁ + TensorProduct.mapCLM S T₂ := by
  ext u
  change TensorProduct.map S.toLinearMap (T₁.toLinearMap + T₂.toLinearMap) u =
    (TensorProduct.map S.toLinearMap T₁.toLinearMap +
      TensorProduct.map S.toLinearMap T₂.toLinearMap) u
  rw [TensorProduct.map_add_right]

/-- **The norm estimate for `mapCLM`**: `‖(S ⊗ T) u‖ ≤ ‖S‖ ‖T‖ ‖u‖`. -/
theorem _root_.TensorProduct.norm_mapCLM_le (S : E →L[ℂ] E') (T : F →L[ℂ] F')
    (u : E ⊗[ℂ] F) :
    ‖TensorProduct.mapCLM S T u‖ ≤ ‖S‖ * ‖T‖ * ‖u‖ := by
  rw [TensorProduct.mapCLM_apply]
  exact BookProof.TensorOpBound.norm_map_le S.toLinearMap T.toLinearMap
    (norm_nonneg S) (norm_nonneg T) (fun a => S.le_opNorm a) (fun b => T.le_opNorm b) u

/-- **The operator norm of `mapCLM`**: `‖S ⊗ T‖ ≤ ‖S‖ ‖T‖`. -/
theorem _root_.TensorProduct.opNorm_mapCLM_le (S : E →L[ℂ] E') (T : F →L[ℂ] F') :
    ‖TensorProduct.mapCLM S T‖ ≤ ‖S‖ * ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg S) (norm_nonneg T))
    (fun u => by
      simpa only [mul_assoc] using TensorProduct.norm_mapCLM_le S T u)

end MapCLM

/-! ## The sum form as a bounded operator -/

variable (Hs : BookProof.TensorCore.IPSpace)

/-- **The sum form of a bounded one-particle operator, as a bounded operator.**  The Leibniz
recursion `dΓ⁽ⁿ⁺¹⁾ = A ⊗ 1 + 1 ⊗ dΓ⁽ⁿ⁾` is carried out in `→L[ℂ]`, which is possible because
`TensorProduct.mapCLM` bounds the tensor product of bounded maps. -/
def dGammaSumCLM (A : Hs.carrier →L[ℂ] Hs.carrier) :
    ∀ n : ℕ, (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier
  | 0 => 0
  | n + 1 =>
      TensorProduct.mapCLM A (1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)
        + TensorProduct.mapCLM (1 : Hs.carrier →L[ℂ] Hs.carrier) (dGammaSumCLM A n)

/-- **The bounded sum form is the algebraic sum form** on every tensor power: forgetting the
continuity gives back `BookProof.SecondQuantSum.dGammaSum`. -/
theorem dGammaSumCLM_coe (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ) :
    ((dGammaSumCLM Hs A n : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier) :
        (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier)
      = dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [dGammaSumCLM, ContinuousLinearMap.coe_add, TensorProduct.toLinearMap_mapCLM,
        TensorProduct.toLinearMap_mapCLM, ih]
      rfl

/-- `dΓ(A)⁽ⁿ⁾` in the bounded operators really is `dΓ(A)⁽ⁿ⁾` of the algebraic definition. -/
theorem dGammaSumCLM_apply (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ)
    (x : (Hs.pow n).carrier) :
    dGammaSumCLM Hs A n x = dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n x :=
  congrFun (congrArg DFunLike.coe (dGammaSumCLM_coe Hs A n)) x

/-- **The sum form of a bounded one-particle operator is bounded on the whole `n`-particle
space**, in *any* dimension: it is the bounded operator `dGammaSumCLM`, and its operator norm
bounds it. -/
theorem dGammaSum_bounded_univ (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : (Hs.pow n).carrier,
      ‖dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n x‖ ≤ C * ‖x‖ :=
  ⟨‖dGammaSumCLM Hs A n‖, norm_nonneg _,
    fun x => by rw [← dGammaSumCLM_apply]; exact ContinuousLinearMap.le_opNorm _ x⟩

/-- **The sum form of a bounded one-particle operator is continuous** on the whole `n`-particle
space, in any dimension.  (Compare `dGammaSum_continuous`, which needs finite dimensionality.) -/
theorem dGammaSum_continuous_univ (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ) :
    Continuous (dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n) := by
  have h : (dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n)
      = ((dGammaSumCLM Hs A n : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier) :
          (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier) :=
    (dGammaSumCLM_coe Hs A n).symm
  rw [h]
  exact (dGammaSumCLM Hs A n).continuous

/-- **The classical bound `‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖`**, for a bounded one-particle operator, by
induction on the Leibniz recursion. -/
theorem dGammaSumCLM_opNorm_le (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ) :
    ‖dGammaSumCLM Hs A n‖ ≤ (n : ℝ) * ‖A‖ := by
  induction n with
  | zero =>
      change ‖(0 : (Hs.pow 0).carrier →L[ℂ] (Hs.pow 0).carrier)‖ ≤ ((0 : ℕ) : ℝ) * ‖A‖
      rw [norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
      have hsplit : dGammaSumCLM Hs A (n + 1)
          = TensorProduct.mapCLM A (1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)
            + TensorProduct.mapCLM (1 : Hs.carrier →L[ℂ] Hs.carrier) (dGammaSumCLM Hs A n) :=
        rfl
      rw [hsplit]
      have h1 : ‖TensorProduct.mapCLM A (1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)‖
          ≤ ‖A‖ := by
        calc ‖TensorProduct.mapCLM A (1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)‖
            ≤ ‖A‖ * ‖(1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)‖ :=
              TensorProduct.opNorm_mapCLM_le _ _
          _ ≤ ‖A‖ * 1 := by
              exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg A)
          _ = ‖A‖ := mul_one _
      have h2 : ‖TensorProduct.mapCLM (1 : Hs.carrier →L[ℂ] Hs.carrier) (dGammaSumCLM Hs A n)‖
          ≤ (n : ℝ) * ‖A‖ := by
        calc ‖TensorProduct.mapCLM (1 : Hs.carrier →L[ℂ] Hs.carrier) (dGammaSumCLM Hs A n)‖
            ≤ ‖(1 : Hs.carrier →L[ℂ] Hs.carrier)‖ * ‖dGammaSumCLM Hs A n‖ :=
              TensorProduct.opNorm_mapCLM_le _ _
          _ ≤ 1 * ((n : ℝ) * ‖A‖) := by
              refine mul_le_mul ContinuousLinearMap.norm_id_le ih (norm_nonneg _) (by norm_num)
          _ = (n : ℝ) * ‖A‖ := one_mul _
      calc ‖TensorProduct.mapCLM A (1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)
              + TensorProduct.mapCLM (1 : Hs.carrier →L[ℂ] Hs.carrier) (dGammaSumCLM Hs A n)‖
          ≤ ‖TensorProduct.mapCLM A (1 : (Hs.pow n).carrier →L[ℂ] (Hs.pow n).carrier)‖
            + ‖TensorProduct.mapCLM (1 : Hs.carrier →L[ℂ] Hs.carrier)
                (dGammaSumCLM Hs A n)‖ := norm_add_le _ _
        _ ≤ ‖A‖ + (n : ℝ) * ‖A‖ := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * ‖A‖ := by push_cast; ring

/-- **`‖dΓ(A)⁽ⁿ⁾‖ ≤ n ‖A‖`, stated for the algebraic operator.**  The algebraic sum form of a
bounded `A` is the bounded operator `dGammaSumCLM`, so it inherits the bound. -/
theorem dGammaSum_opNorm_le (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ)
    (x : (Hs.pow n).carrier) :
    ‖dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n x‖ ≤ (n : ℝ) * ‖A‖ * ‖x‖ := by
  rw [← dGammaSumCLM_apply]
  refine (ContinuousLinearMap.le_opNorm _ x).trans ?_
  exact mul_le_mul_of_nonneg_right (dGammaSumCLM_opNorm_le Hs A n) (norm_nonneg x)

/-- **The level bound on the symmetric sector**: the sector norm is the ambient tensor norm, so
`dΓ(A)⁽ⁿ⁾` obeys the same `n ‖A‖` bound on `sector (bosonicProj n)` as on `H^{⊗n}`.  This is the
per-level input a closedness or graph-norm argument for the bosonic generator needs. -/
theorem dGammaSector_opNorm_le (A : Hs.carrier →L[ℂ] Hs.carrier) (n : ℕ)
    (x : sector (bosonicProj Hs n)) :
    ‖dGammaSector Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n x‖ ≤ (n : ℝ) * ‖A‖ * ‖x‖ := by
  simpa only [dGammaSector_apply] using
    dGammaSum_opNorm_le Hs A n (x : (Hs.pow n).carrier)

end

end BookProof.SecondQuantTensorCLM
