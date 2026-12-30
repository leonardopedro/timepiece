import Mathlib
import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.Qym.ChapterYangMillsSUNFlow
import BookProof.ChapterBookBrstGaugeFixing

/-!
# Weyl + Spatial-Lorenz Longitudinal Gauge Fixing, Non-Normal Ladder Operators, and
Coherent-State / `A_∥`-Diagonal Density Matrices for Pure Yang–Mills

This module formalizes `book.tex`'s post-Weyl-gauge (`A_0^a = 0`) longitudinal spatial-Lorenz /
Coulomb gauge-fixing formalism directly for the **pure Yang–Mills** continuous-momentum
Hamiltonian `ymMomContModel Nc g G.f` on `L²(ℝ³_k × ℝ^{3 Nc}_A)` — completely independent of the
Standard Model's 96-fermion sector — for any compact `GaugeAlgebra Nc` (including the Abelian
`u1GaugeAlgebra` limit `Nc = 1`, `suNGaugeAlgebra N hN` for all `N ≥ 2`, and `su3GaugeAlgebra`
with `Nc = 8` on `L²(ℝ²⁷)`).

## Structure

1. **Part 1 — Momentum-space Helmholtz split `A^a(k) = A_∥^a + A_⊥^a` on `ℝ^{3 + 3 Nc}`:**
   - `vec3Dot`, `vec3NormSq`, `vec3Unit`, `vec3LongScalar`, `vec3LongVec`, `vec3TransVec`,
     `vec3Cross`, exact orthogonality (`vec3Trans_dot_k`, `vec3Long_dot_trans`), Pythagorean norm
     split (`vec3_norm_sq_split`), and curl invariance (`vec3Cross_eq_cross_trans`).
   - Field projections `ymMomVec`, `ymGaugeVec`, `ymGaugeLongScalar`, `ymGaugeLongVec`,
     `ymGaugeTransVec`.
   - Global `adFlow` covariance of the Helmholtz split under `ymMomContColorMat G d t`, plus
     `MeasurePreserving` lemmas for `adFlow` on both `Fin Nc → ℝ` and `Fin Nc → ℂ`.
   - Local longitudinal gauge shifts `ymLocalGaugeShift Nc θ x` (`A_j^a ↦ A_j^a + θ_a k_j`) move
     `A_∥^a` by `|k| θ_a` while leaving all transverse components `A_⊥^a` and `k × A^a` strictly
     fixed.

2. **Part 2 — Direct-Fourier real Faddeev–Popov operator `M_YM(k, A_∥) = |k| I − g ad(A_∥)`:**
   - Skew-symmetry of `ymFpAdMat G g A_par`.
   - Exact coercivity `⟨θ, M_YM θ⟩ = |k| ‖θ‖²` and lower bound `|k|² ‖θ‖² ≤ ‖M_YM θ‖²`.
   - Global invertibility (`ymFpMat_injective`, `ymFpMat_det_ne_zero`, `ymFpMat_isUnit`) for
     **all** `k ≠ 0`, `g : ℝ`, and `A_par : Fin Nc → ℝ` (zero single-mode Gribov horizon in the
     real spatial-Lorenz slice).

3. **Part 3 — Positive-definite CAR longitudinal BRST gauge-fixing fermion `Ψ_∥` & Abelian `U(1)`:**
   - `ymLongGaugeFixFermion Nc = ∑_a β_a (k·A^a)` and `ymLongBrstGaugeFix G = {Ω_YM, Ψ_∥}` on
     the positive-definite exterior-algebra ghost space `GhostSpace Nc` (zero Krein metric).
   - BRST closure `ymLongBrstGaugeFix_brst_closed`, exact expansion via `brstCharge_gf_anticomm`,
     ghost-vacuum evaluation `ymLongBrstGaugeFix_on_ghostVac`, and vanishing on colour-singlet
     ghost-vacuum states (`ymLongBrstGaugeFix_kills_singlet_ghostVac`).
   - Abelian `U(1)` limit `u1GaugeAlgebra`: `(Ω_{U(1)}^loc)² = 0`, `[Ω_{U(1)}^loc, H_0] = 0`, and
     the exact `|k|²` ghost mass term in `{Ω_{U(1)}^loc, Ψ_∥}`.

4. **Part 4 — Longitudinal ladder operators (`+` sign, non-normality) & complex coherent-state FP
   operator `M_coh(k, α_∥)`:**
   - In the Mehler `e^{-‖x‖²/4}` convention (`momOp_apply`), `a_∥^a(k) = ½ A_∥^a + i π_∥^a =
     k̂·∇_{A^a}` (the **plus** sign) annihilates `pgLp 1`, while `(a_∥^a(k))† = ½ A_∥^a − i π_∥^a`
     (the **minus** sign) is creation (`(a_∥^a)† 1 ≠ 0` for `k ≠ 0`).
   - Exact CCR `[a_∥^a(k), (a_∥^b(k))†] = δ_{ab}` for `k ≠ 0`, hence **explicit non-normality**
     (`ymLongAnnih_nonNormal`): `a_∥^a` has no orthonormal eigenbasis, so a density matrix cannot
     be diagonal in `a_∥^a` and is instead diagonal in the **overcomplete coherent states
     `|α_∥⟩⟨α_∥|`** (Glauber–Sudarshan `P`-representation) for `A_∥`.
   - Transverse commutativity (`ymLongAnnih_comm_trans`), global `adFlow` covariance
     (`ymLongAnnih_rot_covariant`), Abelian `U(1)` annihilation-operator BRST gauge fixing
     (`ymU1AnnihBrstGaugeFix_eq`), and the complex Faddeev–Popov operator
     `ymCohFpMat G g k α = (|k|/√2) I − g ad(α)` (real-slice reduction to `(1/√2) M_YM(k, A_∥)`
     and invertibility on the explicit small-imaginary Frobenius ball).

5. **Part 5 — Partially-diagonal QYM density matrices (`A_∥`-diagonal and coherent-state diagonal):**
   - `YmLongDiagDensity Nc H_perp`: classical normalized distribution only in `(k, A_∥)` paired
     with an arbitrary coherent unit state in the transverse gluon Hilbert space `H_perp`
     (preserving circular-polarization coherence `⟨σ_y⟩ = 1 ≠ 0`, shift invariance for transverse
     observables, global `adFlow` gauge invariance, and parity vanishing of `⟨A_∥^a⟩`).
   - `YmLongCohDiagDensity Nc H_perp`: Glauber–Sudarshan `P`-representation diagonal only in
     longitudinal `(k, |α_∥⟩⟨α_∥|)` (preserving full transverse coherence, shift invariance,
     global `adFlow` covariance, and exact real-slice reduction to `YmLongDiagDensity`).
   - Master corollaries `su3_ym_longitudinal_gauge_fixing_package` and
     `suN_ym_longitudinal_gauge_fixing_package` (`N ≥ 2`).

## Honest boundary

This formalizes the single-mode direct-Fourier spatial-Lorenz/Coulomb longitudinal gauge fixing
and partially-diagonal density matrices in the Weyl gauge (`book.tex`). Multi-mode position-space
non-Abelian local Gauss (`ymMomCont_local_shift_not_comm_of_nonabelian`) and continuum 3D Gribov
horizons remain explicitly separate open problems.
-/

namespace BookProof.YangMillsLongitudinalBrstDensity

open MeasureTheory MvPolynomial Complex Filter Topology Matrix
open BookProof.YangMillsMomCont
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsSUNFlow
open BookProof.YangMillsSU3
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore
open BookProof.BookBrstYangMills
open BookProof.BookBrstGaugeFixing
open BookProof.BRSTNilpotent
open BookProof.QuantumGravityBrstCharge
open BookProof.QuadraticRotation
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ## Helpers: `u1GaugeAlgebra` and `mcBos` / `mcGh` tensor-lift rules -/

/-- Abelian `U(1)` gauge algebra (`Nc = 1`, `f = 0`, `D = 0`). -/
def u1GaugeAlgebra : GaugeAlgebra 1 where
  f := fun _ _ _ => 0
  antisymm := fun _ _ _ => by simp
  cyclic := fun _ _ _ => by simp
  jacobi := fun _ _ _ _ => by simp
  D := fun _ _ _ => 0
  leibniz := fun _ _ _ _ => by simp

private theorem mcBos_mul' {Nc : ℕ} (S T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (S * T) = mcBos S * mcBos T := by
  simp [mcBos, Module.End.mul_eq_comp, LinearMap.rTensor_comp]

private theorem mcBos_add' {Nc : ℕ} (S T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (S + T) = mcBos S + mcBos T := by
  simp [mcBos]

private theorem mcBos_sub' {Nc : ℕ} (S T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (S - T) = mcBos S - mcBos T := by
  simp [mcBos]

private theorem mcBos_smul' {Nc : ℕ} (c : ℂ) (T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (c • T) = c • mcBos T := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mcBos, TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

private theorem mcBos_mcGh_comm' {Nc : ℕ} (S : Module.End ℂ (YmMomContPoly Nc))
    (T : Module.End ℂ (GhostSpace Nc)) : mcBos S * mcGh T = mcGh T * mcBos S := by
  simp [mcBos, mcGh, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

private theorem mcGh_mul' {Nc : ℕ} (S T : Module.End ℂ (GhostSpace Nc)) :
    mcGh (S * T) = mcGh S * mcGh T := by
  simp [mcGh, Module.End.mul_eq_comp, LinearMap.lTensor_comp]

private theorem mcGh_add' {Nc : ℕ} (S T : Module.End ℂ (GhostSpace Nc)) :
    mcGh (S + T) = mcGh S + mcGh T := by
  simp [mcGh]

private theorem mcBos_sum' {Nc n : ℕ} (T : Fin n → Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (∑ e, T e) = ∑ e, mcBos (T e) := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [mcBos]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mcBos_add', ih]

private theorem kCoord_ne_aCoord_loc (Nc : ℕ) (i j : Fin 3) (a : Fin Nc) :
    kCoord Nc i ≠ aCoord Nc j a := by
  intro he
  exact Sum.inl_ne_inr (finSumFinEquiv.injective he)

private theorem aCoord_eq_iff_loc {Nc : ℕ} {j₁ j₂ : Fin 3} {a₁ a₂ : Fin Nc} :
    aCoord Nc j₁ a₁ = aCoord Nc j₂ a₂ ↔ j₁ = j₂ ∧ a₁ = a₂ := by
  constructor
  · intro h
    exact Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
  · rintro ⟨rfl, rfl⟩; rfl

private theorem kCoord_eq_iff_loc {Nc : ℕ} {i₁ i₂ : Fin 3} :
    kCoord Nc i₁ = kCoord Nc i₂ ↔ i₁ = i₂ := by
  constructor
  · intro h
    exact Sum.inl.inj (finSumFinEquiv.injective h)
  · rintro rfl; rfl

/-! ## Part 1 — Momentum-space Helmholtz split `A^a(k) = A_∥^a + A_⊥^a` on `ℝ^{3 + 3 Nc}` -/

/-- Dot product on `ℝ³`. -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, u j * v j

/-- Squared Euclidean norm on `ℝ³`. -/
def vec3NormSq (u : Fin 3 → ℝ) : ℝ := vec3Dot u u

theorem vec3NormSq_nonneg (u : Fin 3 → ℝ) : 0 ≤ vec3NormSq u := by
  unfold vec3NormSq vec3Dot
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)

theorem vec3NormSq_eq_zero_iff (u : Fin 3 → ℝ) : vec3NormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    have hj : (u j) ^ 2 = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u i * u i :=
        fun i _ => mul_self_nonneg (u i)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h j (Finset.mem_univ j)
      simpa [sq] using h0
    exact sq_eq_zero_iff.mp hj
  · rintro rfl; simp [vec3NormSq, vec3Dot]

theorem vec3NormSq_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < vec3NormSq u :=
  lt_of_le_of_ne (vec3NormSq_nonneg u) (Ne.symm fun h => hu ((vec3NormSq_eq_zero_iff u).mp h))

theorem vec3Dot_comm (u v : Fin 3 → ℝ) : vec3Dot u v = vec3Dot v u :=
  Finset.sum_congr rfl fun j _ => mul_comm (u j) (v j)

theorem vec3Dot_add_right (u v w : Fin 3 → ℝ) :
    vec3Dot u (v + w) = vec3Dot u v + vec3Dot u w := by
  simp [vec3Dot, mul_add, Finset.sum_add_distrib]

theorem vec3Dot_sub_right (u v w : Fin 3 → ℝ) :
    vec3Dot u (v - w) = vec3Dot u v - vec3Dot u w := by
  simp [vec3Dot, mul_sub, Finset.sum_sub_distrib]

theorem vec3Dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot u (c • v) = c * vec3Dot u v := by
  simp [vec3Dot, Finset.mul_sum, mul_left_comm]

/-- Unit direction vector `k̂_j = k_j / |k|` (and `0` at `k = 0`). -/
def vec3Unit (k : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  if vec3NormSq k = 0 then 0 else k j / Real.sqrt (vec3NormSq k)

theorem vec3Unit_normSq {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    vec3NormSq (vec3Unit k) = 1 := by
  have hpos : 0 < vec3NormSq k := vec3NormSq_pos_of_ne_zero hk
  have hne : vec3NormSq k ≠ 0 := ne_of_gt hpos
  unfold vec3NormSq vec3Dot vec3Unit
  simp only [hne, ite_false]
  calc ∑ j : Fin 3, k j / Real.sqrt (vec3NormSq k) * (k j / Real.sqrt (vec3NormSq k))
      = (∑ j : Fin 3, k j * k j) / (Real.sqrt (vec3NormSq k)) ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = vec3NormSq k / vec3NormSq k := by rw [Real.sq_sqrt (le_of_lt hpos)]; rfl
    _ = 1 := div_self hne

/-- Scalar longitudinal component `v_∥ = (k·v)/|k|` (and `0` at `k = 0`). -/
def vec3LongScalar (k v : Fin 3 → ℝ) : ℝ :=
  if vec3NormSq k = 0 then 0 else vec3Dot k v / Real.sqrt (vec3NormSq k)

/-- Vector longitudinal component `v_∥ = ((k·v)/|k|²) k` (and `0` at `k = 0`). -/
def vec3LongVec (k v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if vec3NormSq k = 0 then 0 else (vec3Dot k v / vec3NormSq k) • k

/-- Transverse component `v_⊥ = v − v_∥`. -/
def vec3TransVec (k v : Fin 3 → ℝ) : Fin 3 → ℝ := v - vec3LongVec k v

theorem vec3_eq_long_add_trans (k v : Fin 3 → ℝ) :
    v = vec3LongVec k v + vec3TransVec k v := by
  simp [vec3TransVec]

theorem vec3Trans_dot_k (k v : Fin 3 → ℝ) : vec3Dot k (vec3TransVec k v) = 0 := by
  unfold vec3TransVec vec3LongVec
  by_cases hk : vec3NormSq k = 0
  · rw [if_pos hk, sub_zero]
    have hk0 : k = 0 := (vec3NormSq_eq_zero_iff k).mp hk
    simp [hk0, vec3Dot]
  · rw [if_neg hk, vec3Dot_sub_right, vec3Dot_smul_right]
    change vec3Dot k v - vec3Dot k v / vec3NormSq k * vec3NormSq k = 0
    rw [div_mul_cancel₀ _ hk, sub_self]

theorem vec3Long_dot_trans (k v : Fin 3 → ℝ) :
    vec3Dot (vec3LongVec k v) (vec3TransVec k v) = 0 := by
  unfold vec3LongVec
  by_cases hk : vec3NormSq k = 0
  · simp [hk, vec3Dot]
  · rw [if_neg hk, vec3Dot_comm, vec3Dot_smul_right, vec3Dot_comm (vec3TransVec k v) k,
      vec3Trans_dot_k, mul_zero]

theorem vec3_norm_sq_split (k v : Fin 3 → ℝ) :
    vec3NormSq v = vec3NormSq (vec3LongVec k v) + vec3NormSq (vec3TransVec k v) := by
  have horth := vec3Long_dot_trans k v
  have horth' : vec3Dot (vec3TransVec k v) (vec3LongVec k v) = 0 := by
    rw [vec3Dot_comm]; exact horth
  conv_lhs => rw [vec3_eq_long_add_trans k v]
  unfold vec3NormSq
  rw [vec3Dot_add_right, vec3Dot_comm (vec3LongVec k v + vec3TransVec k v),
    vec3Dot_add_right, vec3Dot_comm (vec3LongVec k v + vec3TransVec k v),
    vec3Dot_add_right, vec3Dot_comm (vec3TransVec k v) (vec3LongVec k v),
    vec3Dot_comm (vec3TransVec k v) (vec3TransVec k v), horth, horth']
  ring

/-- 3D cross product `(k × v)_i = ∑_{j,l} ε_{ijl} k_j v_l`. -/
def vec3Cross (k v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ l : Fin 3, levi i j l * k j * v l

/-- `k × v = k × v_⊥`: the longitudinal component drops out of the magnetic field `k × A`. -/
theorem vec3Cross_eq_cross_trans (k v : Fin 3 → ℝ) :
    vec3Cross k v = vec3Cross k (vec3TransVec k v) := by
  funext i
  have hkk : vec3Cross k k i = 0 := by
    fin_cases i <;> simp [vec3Cross, Fin.sum_univ_three, levi] <;> ring
  have hlong : vec3Cross k (vec3LongVec k v) i = 0 := by
    unfold vec3LongVec
    by_cases hk : vec3NormSq k = 0
    · simp [hk, vec3Cross]
    · rw [if_neg hk]
      have hsmul : vec3Cross k ((vec3Dot k v / vec3NormSq k) • k) i =
          (vec3Dot k v / vec3NormSq k) * vec3Cross k k i := by
        simp only [vec3Cross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hsmul, hkk, mul_zero]
  conv_lhs => rw [vec3_eq_long_add_trans k v]
  have hadd : vec3Cross k (vec3LongVec k v + vec3TransVec k v) i =
      vec3Cross k (vec3LongVec k v) i + vec3Cross k (vec3TransVec k v) i := by
    simp [vec3Cross, mul_add, Finset.sum_add_distrib]
  rw [hadd, hlong, zero_add]

/-- Momentum vector `k ∈ ℝ³` extracted from `x ∈ Vd (3 + 3 * Nc)`. -/
def ymMomVec {Nc : ℕ} (x : Vd (3 + 3 * Nc)) : Fin 3 → ℝ := fun j => x (kCoord Nc j)

/-- Spatial gauge-potential vector `A^a ∈ ℝ³` extracted from `x ∈ Vd (3 + 3 * Nc)`. -/
def ymGaugeVec {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) : Fin 3 → ℝ :=
  fun j => x (aCoord Nc j a)

/-- Scalar longitudinal gauge component `A_∥^a = (k·A^a)/|k|`. -/
def ymGaugeLongScalar {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) : ℝ :=
  vec3LongScalar (ymMomVec x) (ymGaugeVec x a)

/-- Vector longitudinal gauge component `A_{∥,j}^a`. -/
def ymGaugeLongVec {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) : Fin 3 → ℝ :=
  vec3LongVec (ymMomVec x) (ymGaugeVec x a)

/-- Transverse gauge component `A_{⊥,j}^a`. -/
def ymGaugeTransVec {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) : Fin 3 → ℝ :=
  vec3TransVec (ymMomVec x) (ymGaugeVec x a)

theorem ymGaugeVec_eq_long_add_trans {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) :
    ymGaugeVec x a = ymGaugeLongVec x a + ymGaugeTransVec x a :=
  vec3_eq_long_add_trans _ _

theorem ymGaugeTrans_dot_k {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) :
    vec3Dot (ymMomVec x) (ymGaugeTransVec x a) = 0 :=
  vec3Trans_dot_k _ _

theorem ymGaugeLong_dot_trans {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) :
    vec3Dot (ymGaugeLongVec x a) (ymGaugeTransVec x a) = 0 :=
  vec3Long_dot_trans _ _

theorem ymGaugeVec_norm_sq {Nc : ℕ} (x : Vd (3 + 3 * Nc)) (a : Fin Nc) :
    vec3NormSq (ymGaugeVec x a) =
      vec3NormSq (ymGaugeLongVec x a) + vec3NormSq (ymGaugeTransVec x a) :=
  vec3_norm_sq_split _ _

/-! ### Global `adFlow` covariance of the Helmholtz split & Lebesgue preservation -/

/-- `ymMomContColorMat G d t` fixes the momentum vector `k`. -/
theorem ymMomContColorMat_preserves_k {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (x : Fin (3 + 3 * Nc) → ℝ) :
    (fun j : Fin 3 => (ymMomContColorMat G d t *ᵥ x) (kCoord Nc j)) =
      fun j : Fin 3 => x (kCoord Nc j) := by
  funext j
  rw [Matrix.mulVec, dotProduct, ← (finSumFinEquiv (m := 3) (n := 3 * Nc)).sum_comp,
    Fintype.sum_sum_type]
  have h1 : ∑ i : Fin 3,
      ymMomContColorMat G d t (kCoord Nc j) (finSumFinEquiv (Sum.inl i)) *
        x (finSumFinEquiv (Sum.inl i)) = x (kCoord Nc j) := by
    have : ∀ i : Fin 3,
        ymMomContColorMat G d t (kCoord Nc j) (finSumFinEquiv (Sum.inl i)) =
          if j = i then 1 else 0 := fun i => ymMomContColorMat_kk G d t j i
    simp_rw [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have h2 : ∑ q : Fin (3 * Nc),
      ymMomContColorMat G d t (kCoord Nc j) (finSumFinEquiv (Sum.inr q)) *
        x (finSumFinEquiv (Sum.inr q)) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      have hq : finSumFinEquiv (Sum.inr q) =
          aCoord Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
        unfold aCoord
        congr 1; congr 1
        exact (Equiv.apply_symm_apply finProdFinEquiv q).symm
      rw [hq, ymMomContColorMat_ka, zero_mul]
  rw [h1, h2, add_zero]

/-- `ymMomContColorMat G d t` rotates each spatial gauge slice `A_{j,·}` by `adFlow G d t`. -/
theorem ymMomContColorMat_action_a {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (x : Fin (3 + 3 * Nc) → ℝ) (j : Fin 3) (a : Fin Nc) :
    (ymMomContColorMat G d t *ᵥ x) (aCoord Nc j a) =
      ∑ b : Fin Nc, adFlow G d t a b * x (aCoord Nc j b) := by
  rw [Matrix.mulVec, dotProduct, ← (finSumFinEquiv (m := 3) (n := 3 * Nc)).sum_comp,
    Fintype.sum_sum_type]
  have h1 : ∑ i : Fin 3,
      ymMomContColorMat G d t (aCoord Nc j a) (finSumFinEquiv (Sum.inl i)) *
        x (finSumFinEquiv (Sum.inl i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      change ymMomContColorMat G d t (aCoord Nc j a) (kCoord Nc i) * _ = 0
      rw [ymMomContColorMat_ak, zero_mul]
  have h2 : ∑ q : Fin (3 * Nc),
      ymMomContColorMat G d t (aCoord Nc j a) (finSumFinEquiv (Sum.inr q)) *
        x (finSumFinEquiv (Sum.inr q)) =
      ∑ b : Fin Nc, adFlow G d t a b * x (aCoord Nc j b) := by
    rw [← (finProdFinEquiv (m := 3) (n := Nc)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun b _ => ?_
      change ymMomContColorMat G d t (aCoord Nc j a) (aCoord Nc j b) * _ = _
      simp [ymMomContColorMat, aCoord]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun b _ => ?_
      change ymMomContColorMat G d t (aCoord Nc j a) (aCoord Nc j' b) * _ = 0
      have hne : j ≠ j' := hj'.symm
      simp [ymMomContColorMat, aCoord, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1, h2, zero_add]

/-- Global `adFlow` commutes with the scalar longitudinal projection `A_∥^a`. -/
theorem ymMomContColorMat_comm_longScalar {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (x : Fin (3 + 3 * Nc) → ℝ) (a : Fin Nc) :
    vec3LongScalar (fun j => (ymMomContColorMat G d t *ᵥ x) (kCoord Nc j))
        (fun j => (ymMomContColorMat G d t *ᵥ x) (aCoord Nc j a)) =
      ∑ b : Fin Nc, adFlow G d t a b *
        vec3LongScalar (fun j => x (kCoord Nc j)) (fun j => x (aCoord Nc j b)) := by
  rw [ymMomContColorMat_preserves_k]
  unfold vec3LongScalar
  by_cases hk : vec3NormSq (fun j => x (kCoord Nc j)) = 0
  · simp [hk]
  · simp only [hk, ite_false]
    have hdot : vec3Dot (fun j => x (kCoord Nc j))
        (fun j => (ymMomContColorMat G d t *ᵥ x) (aCoord Nc j a)) =
        ∑ b : Fin Nc, adFlow G d t a b *
          vec3Dot (fun j => x (kCoord Nc j)) (fun j => x (aCoord Nc j b)) := by
      unfold vec3Dot
      simp_rw [ymMomContColorMat_action_a, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- Global `adFlow` commutes with the vector longitudinal projection `A_{∥,j}^a`. -/
theorem ymMomContColorMat_comm_longVec {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (x : Fin (3 + 3 * Nc) → ℝ) (a : Fin Nc) (j : Fin 3) :
    vec3LongVec (fun i => (ymMomContColorMat G d t *ᵥ x) (kCoord Nc i))
        (fun i => (ymMomContColorMat G d t *ᵥ x) (aCoord Nc i a)) j =
      ∑ b : Fin Nc, adFlow G d t a b *
        vec3LongVec (fun i => x (kCoord Nc i)) (fun i => x (aCoord Nc i b)) j := by
  rw [ymMomContColorMat_preserves_k]
  unfold vec3LongVec
  by_cases hk : vec3NormSq (fun i => x (kCoord Nc i)) = 0
  · simp [hk]
  · simp only [hk, ite_false, Pi.smul_apply, smul_eq_mul]
    have hdot : vec3Dot (fun i => x (kCoord Nc i))
        (fun i => (ymMomContColorMat G d t *ᵥ x) (aCoord Nc i a)) =
        ∑ b : Fin Nc, adFlow G d t a b *
          vec3Dot (fun i => x (kCoord Nc i)) (fun i => x (aCoord Nc i b)) := by
      unfold vec3Dot
      simp_rw [ymMomContColorMat_action_a, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- Global `adFlow` commutes with the transverse projection `A_{⊥,j}^a`. -/
theorem ymMomContColorMat_comm_transVec {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (x : Fin (3 + 3 * Nc) → ℝ) (a : Fin Nc) (j : Fin 3) :
    vec3TransVec (fun i => (ymMomContColorMat G d t *ᵥ x) (kCoord Nc i))
        (fun i => (ymMomContColorMat G d t *ᵥ x) (aCoord Nc i a)) j =
      ∑ b : Fin Nc, adFlow G d t a b *
        vec3TransVec (fun i => x (kCoord Nc i)) (fun i => x (aCoord Nc i b)) j := by
  unfold vec3TransVec
  change (ymMomContColorMat G d t *ᵥ x) (aCoord Nc j a) -
      vec3LongVec (fun i => (ymMomContColorMat G d t *ᵥ x) (kCoord Nc i))
        (fun i => (ymMomContColorMat G d t *ᵥ x) (aCoord Nc i a)) j = _
  rw [ymMomContColorMat_action_a, ymMomContColorMat_comm_longVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by
    change _ = adFlow G d t a b * (x (aCoord Nc j b) - _)
    ring

/-- `(det adFlow G d t)² = 1` (orthogonality). -/
theorem adFlow_det_sq {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    (adFlow G d t).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (adFlow_transpose_mul G d t)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  simpa [sq] using h

/-- `adFlow G d t` preserves Lebesgue measure on `ℝ^{Nc}`. -/
theorem measurePreserving_adFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    MeasurePreserving (fun v : Fin Nc → ℝ => adFlow G d t *ᵥ v) volume volume := by
  let L : (Fin Nc → ℝ) →ₗ[ℝ] (Fin Nc → ℝ) := (adFlow G d t).mulVecLin
  have hdet : |(LinearMap.det L)| = 1 := by
    have hLd : LinearMap.det L = (adFlow G d t).det := LinearMap.det_toLin' (adFlow G d t)
    rw [hLd]
    have hsq : (adFlow G d t).det ^ 2 = 1 := adFlow_det_sq G d t
    have : |(adFlow G d t).det| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg (adFlow G d t).det]
  have hne : LinearMap.det L ≠ 0 := fun h0 => by rw [h0, abs_zero] at hdet; norm_num at hdet
  have hmp : Measure.map L volume = volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hne, hdet, inv_one,
      ENNReal.ofReal_one, one_smul]
  exact ⟨L.continuous_of_finiteDimensional.measurable, hmp⟩

/-- `adFlow G d t` preserves Lebesgue measure on `ℂ^{Nc}` (acting on real & imaginary parts). -/
theorem measurePreserving_adFlow_complex {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    MeasurePreserving (fun α : Fin Nc → ℂ => fun a =>
      ∑ b : Fin Nc, (adFlow G d t a b : ℂ) * α b) volume volume := by
  let e₁ : (Fin Nc → ℂ) ≃ᵐ (Fin Nc → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin Nc =>
      Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  let e₂ : (Fin Nc → ℝ × ℝ) ≃ᵐ ((Fin Nc → ℝ) × (Fin Nc → ℝ)) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin Nc)
  let e : (Fin Nc → ℂ) ≃ᵐ ((Fin Nc → ℝ) × (Fin Nc → ℝ)) := e₁.trans e₂
  have hmp_e₁ : MeasurePreserving e₁ volume volume :=
    volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod
  have hmp_e₂ : MeasurePreserving e₂ volume volume :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin Nc)
  have hmp_e : MeasurePreserving e volume volume := hmp_e₂.comp hmp_e₁
  let R := adFlow G d t
  have hmp_R : MeasurePreserving (fun x : Fin Nc → ℝ => R *ᵥ x) volume volume :=
    measurePreserving_adFlow G d t
  have hmp_pair : MeasurePreserving (Prod.map (fun x => R *ᵥ x) (fun y => R *ᵥ y))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact hmp_R.prod hmp_R
  have heq : (fun α : Fin Nc → ℂ => fun a => ∑ b : Fin Nc, (R a b : ℂ) * α b) =
      e.symm ∘ Prod.map (fun x => R *ᵥ x) (fun y => R *ᵥ y) ∘ e := by
    funext α a
    apply Complex.ext
    · change (∑ b, (R a b : ℂ) * α b).re = ∑ b, R a b * (α b).re
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun b _ => by simp
    · change (∑ b, (R a b : ℂ) * α b).im = ∑ b, R a b * (α b).im
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun b _ => by simp
  rw [heq]
  exact hmp_e.symm.comp (hmp_pair.comp hmp_e)

/-! ### Local longitudinal gauge shifts `A_j^a ↦ A_j^a + θ_a k_j` -/

/-- Local momentum-space gauge shift `A_j^a(k) ↦ A_j^a(k) + θ_a k_j` (fixing `k`). -/
def ymLocalGaugeShift (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc)) : Vd (3 + 3 * Nc) :=
  WithLp.toLp 2 fun m =>
    match finSumFinEquiv.symm m with
    | Sum.inl _ => x m
    | Sum.inr q =>
        let p := finProdFinEquiv.symm q
        x m + θ p.2 * x (kCoord Nc p.1)

@[simp] theorem ymLocalGaugeShift_k (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc)) (i : Fin 3) :
    ymLocalGaugeShift Nc θ x (kCoord Nc i) = x (kCoord Nc i) := by
  simp [ymLocalGaugeShift, kCoord]

@[simp] theorem ymLocalGaugeShift_a (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc))
    (j : Fin 3) (a : Fin Nc) :
    ymLocalGaugeShift Nc θ x (aCoord Nc j a) = x (aCoord Nc j a) + θ a * x (kCoord Nc j) := by
  unfold ymLocalGaugeShift aCoord
  simp only [WithLp.ofLp_toLp, Equiv.symm_apply_apply]

theorem ymLocalGaugeShift_momVec (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc)) :
    ymMomVec (ymLocalGaugeShift Nc θ x) = ymMomVec x := by
  funext i; exact ymLocalGaugeShift_k Nc θ x i

/-- **Local longitudinal shift translates `A_∥^a` by `|k| θ_a`** (for `k ≠ 0`). -/
theorem ymLocalGaugeShift_longScalar (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc))
    (a : Fin Nc) (hk : ymMomVec x ≠ 0) :
    ymGaugeLongScalar (ymLocalGaugeShift Nc θ x) a =
      ymGaugeLongScalar x a + Real.sqrt (vec3NormSq (ymMomVec x)) * θ a := by
  have hpos : 0 < vec3NormSq (ymMomVec x) := vec3NormSq_pos_of_ne_zero hk
  have hne : vec3NormSq (ymMomVec x) ≠ 0 := ne_of_gt hpos
  unfold ymGaugeLongScalar vec3LongScalar
  rw [ymLocalGaugeShift_momVec, if_neg hne, if_neg hne]
  have hdot : vec3Dot (ymMomVec x) (ymGaugeVec (ymLocalGaugeShift Nc θ x) a) =
      vec3Dot (ymMomVec x) (ymGaugeVec x a) + θ a * vec3NormSq (ymMomVec x) := by
    unfold vec3Dot vec3NormSq ymGaugeVec ymMomVec
    have : ∀ j : Fin 3, x (kCoord Nc j) * ymLocalGaugeShift Nc θ x (aCoord Nc j a) =
        x (kCoord Nc j) * x (aCoord Nc j a) + θ a * (x (kCoord Nc j) * x (kCoord Nc j)) := fun j => by
      rw [ymLocalGaugeShift_a]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hdot, add_div]
  congr 1
  have hsqrt_ne : Real.sqrt (vec3NormSq (ymMomVec x)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt (le_of_lt hpos)]

/-- **Local longitudinal shift leaves all `2 Nc` transverse components `A_⊥^a` strictly fixed.** -/
theorem ymLocalGaugeShift_transVec (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc)) (a : Fin Nc) :
    ymGaugeTransVec (ymLocalGaugeShift Nc θ x) a = ymGaugeTransVec x a := by
  unfold ymGaugeTransVec vec3TransVec vec3LongVec
  rw [ymLocalGaugeShift_momVec]
  funext j
  by_cases hk : vec3NormSq (ymMomVec x) = 0
  · have hk0 : ymMomVec x = 0 := (vec3NormSq_eq_zero_iff _).mp hk
    have hkj : x (kCoord Nc j) = 0 := congrFun hk0 j
    simp [hk, ymGaugeVec, ymLocalGaugeShift_a, hkj]
  · simp only [hk, ite_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hdot : vec3Dot (ymMomVec x) (ymGaugeVec (ymLocalGaugeShift Nc θ x) a) =
        vec3Dot (ymMomVec x) (ymGaugeVec x a) + θ a * vec3NormSq (ymMomVec x) := by
      unfold vec3Dot vec3NormSq ymGaugeVec ymMomVec
      have : ∀ i : Fin 3, x (kCoord Nc i) * ymLocalGaugeShift Nc θ x (aCoord Nc i a) =
          x (kCoord Nc i) * x (aCoord Nc i a) + θ a * (x (kCoord Nc i) * x (kCoord Nc i)) := fun i => by
        rw [ymLocalGaugeShift_a]; ring
      simp_rw [this, Finset.sum_add_distrib, Finset.mul_sum]
    have hg : ymGaugeVec (ymLocalGaugeShift Nc θ x) a j =
        ymGaugeVec x a j + θ a * ymMomVec x j := ymLocalGaugeShift_a Nc θ x j a
    rw [hdot, hg, add_div, mul_div_cancel_right₀ _ hk]
    ring

/-- **Local longitudinal shift preserves the magnetic curl `k × A^a`.** -/
theorem ymLocalGaugeShift_cross (Nc : ℕ) (θ : Fin Nc → ℝ) (x : Vd (3 + 3 * Nc)) (a : Fin Nc) :
    vec3Cross (ymMomVec (ymLocalGaugeShift Nc θ x))
        (ymGaugeVec (ymLocalGaugeShift Nc θ x) a) =
      vec3Cross (ymMomVec x) (ymGaugeVec x a) := by
  rw [ymLocalGaugeShift_momVec, vec3Cross_eq_cross_trans,
    vec3Cross_eq_cross_trans (ymMomVec x) (ymGaugeVec x a)]
  have htr : vec3TransVec (ymMomVec x) (ymGaugeVec (ymLocalGaugeShift Nc θ x) a) =
      vec3TransVec (ymMomVec x) (ymGaugeVec x a) := by
    have h := ymLocalGaugeShift_transVec Nc θ x a
    unfold ymGaugeTransVec at h
    rw [ymLocalGaugeShift_momVec] at h
    exact h
  exact congrArg (vec3Cross (ymMomVec x)) htr

/-! ## Part 2 — Direct-Fourier real Faddeev–Popov operator `M_YM(k, A_∥) = |k| I − g ad(A_∥)` -/

/-- Real skew-symmetric adjoint matrix `ad(A_∥)_{ab} = g ∑_c f_{acb} A_∥^c`. -/
def ymFpAdMat {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (A_par : Fin Nc → ℝ) :
    Matrix (Fin Nc) (Fin Nc) ℝ :=
  fun a b => g * ∑ c : Fin Nc, G.f a c b * A_par c

theorem ymFpAdMat_skewSymm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (A_par : Fin Nc → ℝ) :
    (ymFpAdMat G g A_par)ᵀ = -ymFpAdMat G g A_par := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, ymFpAdMat, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : G.f b c a = -G.f a c b := by
    calc G.f b c a = G.f c a b := G.cyclic b c a
      _ = -G.f a c b := G.antisymm c a b
  rw [h1]; ring

/-- Direct-Fourier real spatial-Lorenz Faddeev–Popov operator `M_YM(k, A_∥) = |k| I − g ad(A_∥)`. -/
def ymFpMat {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (k : Fin 3 → ℝ) (A_par : Fin Nc → ℝ) :
    Matrix (Fin Nc) (Fin Nc) ℝ :=
  Real.sqrt (vec3NormSq k) • 1 - ymFpAdMat G g A_par

/-- Exact coercivity: the skew-symmetric adjoint term drops out of `⟨θ, M_YM θ⟩ = |k| ‖θ‖²`. -/
theorem ymFpMat_quadForm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (k : Fin 3 → ℝ)
    (A_par θ : Fin Nc → ℝ) :
    ∑ a : Fin Nc, θ a * (ymFpMat G g k A_par *ᵥ θ) a =
      Real.sqrt (vec3NormSq k) * ∑ a : Fin Nc, θ a ^ 2 := by
  have had0 : ∑ a : Fin Nc, ∑ b : Fin Nc, θ a * ymFpAdMat G g A_par a b * θ b = 0 := by
    have hneg : ∑ a : Fin Nc, ∑ b : Fin Nc, θ a * ymFpAdMat G g A_par a b * θ b =
        -(∑ a : Fin Nc, ∑ b : Fin Nc, θ a * ymFpAdMat G g A_par a b * θ b) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hskew : ymFpAdMat G g A_par b a = -ymFpAdMat G g A_par a b := by
        have := congrFun (congrFun (ymFpAdMat_skewSymm G g A_par) a) b
        simpa using this
      rw [hskew]; ring
    linarith
  have hexp : ∑ a : Fin Nc, θ a * (ymFpMat G g k A_par *ᵥ θ) a =
      Real.sqrt (vec3NormSq k) * (∑ a : Fin Nc, θ a ^ 2) -
        ∑ a : Fin Nc, ∑ b : Fin Nc, θ a * ymFpAdMat G g A_par a b * θ b := by
    unfold ymFpMat
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      have : ∀ b : Fin Nc, θ a * (Real.sqrt (vec3NormSq k) * (if a = b then 1 else 0)) * θ b =
          if a = b then Real.sqrt (vec3NormSq k) * θ a ^ 2 else 0 := fun b => by
        by_cases h : a = b <;> subst_vars <;> simp [sq] <;> ring
      simp_rw [this]; simp
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hexp, had0, sub_zero]

/-- Norm lower bound `|k|² ‖θ‖² ≤ ‖M_YM θ‖²` (by skew-symmetry of `ad(A_∥)`). -/
theorem ymFpMat_norm_sq_ge {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (k : Fin 3 → ℝ)
    (A_par θ : Fin Nc → ℝ) :
    vec3NormSq k * ∑ a : Fin Nc, θ a ^ 2 ≤
      ∑ a : Fin Nc, (ymFpMat G g k A_par *ᵥ θ) a ^ 2 := by
  let c := Real.sqrt (vec3NormSq k)
  let v := ymFpAdMat G g A_par *ᵥ θ
  have hcross : ∑ a : Fin Nc, θ a * v a = 0 := by
    have hq := ymFpMat_quadForm G g k A_par θ
    have hexp : ∑ a : Fin Nc, θ a * (ymFpMat G g k A_par *ᵥ θ) a =
        c * (∑ a : Fin Nc, θ a ^ 2) - ∑ a : Fin Nc, θ a * v a := by
      unfold ymFpMat v
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have : ∀ b : Fin Nc, θ a * (c * (if a = b then 1 else 0)) * θ b =
          if a = b then c * θ a ^ 2 else 0 := fun b => by
        by_cases h : a = b <;> subst_vars <;> simp [sq] <;> ring
      simp_rw [this]; simp
    linarith
  have hcsq : c ^ 2 = vec3NormSq k := Real.sq_sqrt (vec3NormSq_nonneg k)
  have hsq : ∑ a : Fin Nc, (ymFpMat G g k A_par *ᵥ θ) a ^ 2 =
      c ^ 2 * (∑ a : Fin Nc, θ a ^ 2) + ∑ a : Fin Nc, v a ^ 2 := by
    have hpt : ∀ a : Fin Nc, (ymFpMat G g k A_par *ᵥ θ) a = c * θ a - v a := fun a => by
      simp [ymFpMat, v, c, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp_rw [hpt, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid : ∑ a : Fin Nc, 2 * (c * θ a) * v a = 0 := by
      have : ∑ a : Fin Nc, 2 * (c * θ a) * v a = 2 * c * ∑ a : Fin Nc, θ a * v a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hcross, mul_zero]
    rw [hmid, sub_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsq, hcsq]
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin Nc))) fun a _ => sq_nonneg (v a)]

theorem ymFpMat_injective {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0)
    (A_par : Fin Nc → ℝ) : Function.Injective (ymFpMat G g k A_par).mulVecLin := by
  intro θ₁ θ₂ h
  suffices h0 : ∀ θ : Fin Nc → ℝ, ymFpMat G g k A_par *ᵥ θ = 0 → θ = 0 by
    exact sub_eq_zero.mp (h0 (θ₁ - θ₂) (by
      change ymFpMat G g k A_par *ᵥ (θ₁ - θ₂) = 0
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr h))
  intro θ hθ
  have hle := ymFpMat_norm_sq_ge G g k A_par θ
  rw [hθ] at hle
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hle
  have hpos : 0 < vec3NormSq k := vec3NormSq_pos_of_ne_zero hk
  have hsum0 : ∑ a : Fin Nc, θ a ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hpos)
      (Finset.sum_nonneg fun a _ => sq_nonneg (θ a))
  funext a
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (θ b)).mp
    hsum0 a (Finset.mem_univ a))

/-- **Global invertibility of the real direct-Fourier Faddeev–Popov operator:**
for all `k ≠ 0`, all `g : ℝ`, and ALL `A_∥ ∈ ℝ^{Nc}`, `det M_YM(k, A_∥) ≠ 0`
(zero single-mode Gribov horizon in the real spatial-Lorenz slice). -/
theorem ymFpMat_det_ne_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0)
    (A_par : Fin Nc → ℝ) : (ymFpMat G g k A_par).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hv_ne (ymFpMat_injective G g hk A_par (by simpa [Matrix.mulVecLin_apply] using hv0))

theorem ymFpMat_isUnit {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0)
    (A_par : Fin Nc → ℝ) : IsUnit (ymFpMat G g k A_par) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ymFpMat_det_ne_zero G g hk A_par))

/-! ## Part 3 — Positive-definite CAR longitudinal BRST gauge-fixing fermion `Ψ_∥` & `U(1)` -/

/-- Longitudinal gauge-fixing polynomial `k·A^a = ∑_j k_j A_j^a`. -/
def ymLongGaugePoly (Nc : ℕ) (a : Fin Nc) : YmMomContPoly Nc :=
  ∑ j : Fin 3, X (kCoord Nc j) * X (aCoord Nc j a)

/-- Longitudinal gauge-fixing multiplication operator on `YmMomContState Nc`. -/
def ymLongGaugeOp (Nc : ℕ) (a : Fin Nc) : Module.End ℂ (YmMomContState Nc) :=
  mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly Nc a))

/-- Longitudinal BRST gauge-fixing fermion `Ψ_∥ = ∑_a β_a (k·A^a)` (positive-definite CAR
ghosts, zero Krein metric). -/
def ymLongGaugeFixFermion (Nc : ℕ) : Module.End ℂ (YmMomContState Nc) :=
  gfFermion (ymMomContBeta (Nc := Nc)) (ymLongGaugeOp Nc)

/-- BRST-exact longitudinal gauge-fixing term `{Ω_YM, Ψ_∥}`. -/
def ymLongBrstGaugeFix {Nc : ℕ} (G : GaugeAlgebra Nc) : Module.End ℂ (YmMomContState Nc) :=
  ymMomContOmega G * ymLongGaugeFixFermion Nc + ymLongGaugeFixFermion Nc * ymMomContOmega G

/-- **`{Ω_YM, Ψ_∥}` is BRST-closed** (`Ω_YM² = 0`). -/
theorem ymLongBrstGaugeFix_brst_closed {Nc : ℕ} (G : GaugeAlgebra Nc) :
    ymMomContOmega G * ymLongBrstGaugeFix G = ymLongBrstGaugeFix G * ymMomContOmega G :=
  brst_exact_comm (ymMomContOmega_nilpotent G)

/-- **Exact expansion of `{Ω_YM, Ψ_∥}`** via `brstCharge_gf_anticomm`. -/
theorem ymLongBrstGaugeFix_exact_formula {Nc : ℕ} (G : GaugeAlgebra Nc) :
    ymLongBrstGaugeFix G =
      Complex.I • ((∑ c : Fin Nc, ymMomContGauss G c * ymLongGaugeOp Nc c) -
        (∑ c : Fin Nc, ∑ d : Fin Nc,
          (ymMomContGauss G c * ymLongGaugeOp Nc d - ymLongGaugeOp Nc d * ymMomContGauss G c) *
            (ymMomContBeta d * ymMomContChi c)) -
        ∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
          G.f a b c • (ymLongGaugeOp Nc a * (ymMomContChi b * ymMomContBeta c))) := by
  have h := brstCharge_gf_anticomm (R := Module.End ℂ (YmMomContState Nc)) (f := G.f)
    (Gc := ymMomContGauss G) (χ := ymMomContChi) (β := ymMomContBeta) (B := ymLongGaugeOp Nc)
    (ymMomContGhostCar Nc) G.antisymm
    (fun a b => mcBos_mcGh_comm' (ymMomContGaussPoly G a) (ghostAnnN b))
    (fun a b => mcBos_mcGh_comm' (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly Nc a))
      (ghostCreN b))
    (fun a b => mcBos_mcGh_comm' (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly Nc a))
      (ghostAnnN b))
  unfold ymLongBrstGaugeFix ymMomContOmega ymLongGaugeFixFermion
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h]

private theorem ghostAnnN_one {Nc : ℕ} (a : Fin Nc) :
    ghostAnnN a (1 : GhostSpace Nc) = 0 := by
  change CliffordAlgebra.contractLeft (LinearMap.proj a) (1 : ExteriorAlgebra ℂ (Fin Nc → ℂ)) = 0
  rw [show (1 : ExteriorAlgebra ℂ (Fin Nc → ℂ)) = algebraMap ℂ _ 1 from (map_one _).symm,
    CliffordAlgebra.contractLeft_algebraMap]

private theorem ghostAnnN_ghostCreN_one {Nc : ℕ} (a b : Fin Nc) :
    ghostAnnN a (ghostCreN b (1 : GhostSpace Nc)) = if a = b then 1 else 0 := by
  have h := LinearMap.congr_fun ((ghostN_car (N := Nc)).betachi a b) (1 : GhostSpace Nc)
  simp only [LinearMap.add_apply, Module.End.mul_apply, ghostAnnN_one, map_zero, add_zero] at h
  by_cases hab : a = b
  · subst hab; simpa using h
  · simpa [hab] using h

/-- Action of `Ψ_∥` on the ghost vacuum `p ⊗ₜ 1` vanishes identically. -/
theorem ymLongGaugeFixFermion_ghostVac {Nc : ℕ} (p : YmMomContPoly Nc) :
    ymLongGaugeFixFermion Nc (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 := by
  unfold ymLongGaugeFixFermion gfFermion
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Module.End.mul_apply]
  change (mcGh (ghostAnnN a)) ((mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly Nc a)))
    (p ⊗ₜ[ℂ] (1 : GhostSpace Nc))) = 0
  simp [mcBos, mcGh, ghostAnnN_one]

/-- **Ghost-vacuum evaluation of `{Ω_YM, Ψ_∥}`:**
on any ghost-vacuum state `p ⊗ₜ 1`, the ghost cubic and commutator terms cancel and
`{Ω_YM, Ψ_∥} (p ⊗ₜ 1) = i ∑_a ((k·A^a) 𝒢_a p) ⊗ₜ 1`. -/
theorem ymLongBrstGaugeFix_on_ghostVac {Nc : ℕ} (G : GaugeAlgebra Nc) (p : YmMomContPoly Nc) :
    ymLongBrstGaugeFix G (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) =
      Complex.I • ((∑ a : Fin Nc, ymLongGaugePoly Nc a * ymMomContGaussPoly G a p) ⊗ₜ[ℂ]
        (1 : GhostSpace Nc)) := by
  unfold ymLongBrstGaugeFix
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    ymLongGaugeFixFermion_ghostVac, map_zero, zero_add]
  have hQ : Q G.f (ymMomContChi (Nc := Nc)) (ymMomContBeta (Nc := Nc))
      (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 := by
    unfold Q
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, ymMomContBeta,
      mcGh, LinearMap.lTensor_tmul, ghostAnnN_one, TensorProduct.tmul_zero, map_zero,
      smul_zero, Finset.sum_const_zero]
  have hΩ : ymMomContOmega G (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) =
      Complex.I • ∑ c : Fin Nc, (ymMomContGaussPoly G c p) ⊗ₜ[ℂ]
        (ghostCreN c (1 : GhostSpace Nc)) := by
    unfold ymMomContOmega brstCharge glin
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hQ, smul_zero, sub_zero,
      LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Module.End.mul_apply]
    change mcBos (ymMomContGaussPoly G c) (mcGh (ghostCreN c) (p ⊗ₜ[ℂ] (1 : GhostSpace Nc))) = _
    simp [mcBos, mcGh]
  rw [hΩ, map_smul]
  congr 1
  unfold ymLongGaugeFixFermion gfFermion
  rw [LinearMap.sum_apply, TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  rw [Finset.sum_eq_single c]
  · rw [Module.End.mul_apply]
    change mcGh (ghostAnnN c)
      (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly Nc c))
        ((ymMomContGaussPoly G c p) ⊗ₜ[ℂ] (ghostCreN c (1 : GhostSpace Nc)))) = _
    simp [mcBos, mcGh, BookProof.YangMillsHermite.mulOp_apply, ghostAnnN_ghostCreN_one]
  · intro d _ hdc
    rw [Module.End.mul_apply]
    change mcGh (ghostAnnN d)
      (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly Nc d))
        ((ymMomContGaussPoly G c p) ⊗ₜ[ℂ] (ghostCreN c (1 : GhostSpace Nc)))) = 0
    simp [mcBos, mcGh, ghostAnnN_ghostCreN_one, hdc]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Colour-singlet ghost-vacuum states are annihilated by `{Ω_YM, Ψ_∥}`. -/
theorem ymLongBrstGaugeFix_kills_singlet_ghostVac {Nc : ℕ} (G : GaugeAlgebra Nc)
    (p : YmMomContPoly Nc) (hsing : ∀ a : Fin Nc, ymMomContGaussPoly G a p = 0) :
    ymLongBrstGaugeFix G (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 := by
  rw [ymLongBrstGaugeFix_on_ghostVac]
  simp [hsing]

/-! ### Abelian `U(1)` local BRST gauge fixing & exact `|k|²` ghost mass -/

/-- Abelian `U(1)` local BRST charge `Ω_{U(1)}^loc = i G_loc ⊗ χ_0` on `YmMomContState 1`. -/
def ymU1LocalOmega : Module.End ℂ (YmMomContState 1) :=
  Complex.I • (mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContChi 0)

theorem ymU1LocalOmega_nilpotent : ymU1LocalOmega * ymU1LocalOmega = 0 := by
  have hχ2 : ghostCreN (0 : Fin 1) * ghostCreN 0 = 0 := by
    have h := (ghostN_car (N := 1)).chichi 0 0
    have h2 : (2 : ℂ) • (ghostCreN (0 : Fin 1) * ghostCreN 0) = 0 := by rw [two_smul]; exact h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcomm : ymMomContChi (0 : Fin 1) * mcBos (ymMomContAbelianGaussPoly 1 0) =
      mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContChi 0 :=
    (mcBos_mcGh_comm' (ymMomContAbelianGaussPoly 1 0) (ghostCreN (0 : Fin 1))).symm
  unfold ymU1LocalOmega
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, ← mul_assoc (ymMomContChi 0),
    hcomm, mul_assoc,
    show ymMomContChi (0 : Fin 1) * ymMomContChi 0 = mcGh (ghostCreN 0 * ghostCreN 0) from
      (mcGh_mul' _ _).symm,
    hχ2, show mcGh (0 : Module.End ℂ (GhostSpace 1)) = 0 from by simp [mcGh],
    mul_zero, smul_zero]

theorem ymU1LocalOmega_comm_H0 :
    ymU1LocalOmega * ymMomContH u1GaugeAlgebra 0 =
      ymMomContH u1GaugeAlgebra 0 * ymU1LocalOmega := by
  have hcomm : ymMomContChi (0 : Fin 1) * mcBos (ymMomContHamPoly u1GaugeAlgebra 0) =
      mcBos (ymMomContHamPoly u1GaugeAlgebra 0) * ymMomContChi 0 :=
    (mcBos_mcGh_comm' (ymMomContHamPoly u1GaugeAlgebra 0) (ghostCreN (0 : Fin 1))).symm
  unfold ymU1LocalOmega ymMomContH
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [mul_assoc, hcomm, ← mul_assoc, ← mcBos_mul',
    ymMomCont_abelian_local_gauss_comm u1GaugeAlgebra 0,
    mcBos_mul', mul_assoc, ← hcomm, ← mul_assoc]

/-- **Abelian `U(1)` longitudinal BRST gauge fixing:**
`{Ω_{U(1)}^loc, Ψ_∥} = i (G_loc · (k·A)) ⊗ 1 − |k|² ⊗ (β_0 χ_0)`. -/
theorem ymU1LongBrstGaugeFix_eq :
    let Ksq : YmMomContPoly 1 := ∑ j : Fin 3, X (kCoord 1 j) * X (kCoord 1 j)
    ymU1LocalOmega * ymLongGaugeFixFermion 1 + ymLongGaugeFixFermion 1 * ymU1LocalOmega =
      Complex.I • (mcBos (ymMomContAbelianGaussPoly 1 0 *
        BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))) -
      mcBos (BookProof.YangMillsHermite.mulOp Ksq) * (ymMomContBeta 0 * ymMomContChi 0) := by
  intro Ksq
  have hcomm_GB : ymMomContAbelianGaussPoly 1 0 *
      BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0) -
      BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0) *
      ymMomContAbelianGaussPoly 1 0 =
      (-Complex.I) • BookProof.YangMillsHermite.mulOp Ksq := by
    refine LinearMap.ext fun p => ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.smul_apply, BookProof.YangMillsHermite.mulOp_apply,
      BookProof.YangMillsHermite.mulOp_apply, BookProof.YangMillsHermite.mulOp_apply]
    unfold ymMomContAbelianGaussPoly ymLongGaugePoly Ksq
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep : ∀ i : Fin 3,
        (BookProof.YangMillsHermite.mulOp (X (kCoord 1 i)) *
          BookProof.YangMillsHermite.momOp (aCoord 1 i 0))
          ((∑ j : Fin 3, X (kCoord 1 j) * X (aCoord 1 j 0)) * p) -
        (∑ j : Fin 3, X (kCoord 1 j) * X (aCoord 1 j 0)) *
          ((BookProof.YangMillsHermite.mulOp (X (kCoord 1 i)) *
            BookProof.YangMillsHermite.momOp (aCoord 1 i 0)) p) =
        (-Complex.I) • (X (kCoord 1 i) * X (kCoord 1 i) * p) := fun i => by
      simp only [Module.End.mul_apply, BookProof.YangMillsHermite.mulOp_apply,
        BookProof.YangMillsHermite.momOp_apply, Finset.sum_mul, map_sum, mul_sub,
        Finset.mul_sum, mul_smul_comm, smul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin 3,
          X (kCoord 1 i) * ((-Complex.I) • (pderiv (aCoord 1 i 0)
            (X (kCoord 1 j) * X (aCoord 1 j 0) * p) -
            ((1 / 2 : ℝ) : ℂ) • (X (aCoord 1 i 0) * (X (kCoord 1 j) * X (aCoord 1 j 0) * p)))) -
          X (kCoord 1 j) * X (aCoord 1 j 0) * (X (kCoord 1 i) *
            ((-Complex.I) • (pderiv (aCoord 1 i 0) p -
              ((1 / 2 : ℝ) : ℂ) • (X (aCoord 1 i 0) * p)))) =
          if j = i then (-Complex.I) • (X (kCoord 1 i) * X (kCoord 1 i) * p) else 0 := fun j => by
        rw [pderiv_mul, pderiv_mul, pderiv_X_of_ne (kCoord_ne_aCoord_loc 1 j i 0),
          zero_mul, zero_add]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, pderiv_X_self, one_mul]
          simp only [MvPolynomial.smul_eq_C_mul]; ring
        · rw [if_neg hji, pderiv_X_of_ne (fun h => hji (aCoord_eq_iff_loc.mp h).1),
            zero_mul, zero_add]
          simp only [MvPolynomial.smul_eq_C_mul]; ring
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (by simp)
      have ht := hterm j
      simpa only [MvPolynomial.smul_eq_C_mul, mul_sub, mul_add] using ht
    simp_rw [hstep, Finset.smul_sum]
  have hcar0 : ymMomContBeta (0 : Fin 1) * ymMomContChi 0 +
      ymMomContChi 0 * ymMomContBeta 0 = 1 := by
    have h := (ymMomContGhostCar 1).betachi 0 0
    simpa using h
  unfold ymU1LocalOmega ymLongGaugeFixFermion gfFermion
  simp only [Fin.sum_univ_one]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
  have hGβ := mcBos_mcGh_comm' (ymMomContAbelianGaussPoly 1 0) (ghostAnnN (0 : Fin 1))
  have hBχ := mcBos_mcGh_comm' (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))
    (ghostCreN (0 : Fin 1))
  have hBβ := mcBos_mcGh_comm' (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))
    (ghostAnnN (0 : Fin 1))
  have hL : (mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContChi 0) *
      (ymMomContBeta 0 * ymLongGaugeOp 1 0) =
      mcBos (ymMomContAbelianGaussPoly 1 0 *
        BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
      (ymMomContChi 0 * ymMomContBeta 0) := by
    rw [ymLongGaugeOp, mcBos_mul']
    calc (mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContChi 0) *
          (ymMomContBeta 0 * mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)))
        = mcBos (ymMomContAbelianGaussPoly 1 0) * (ymMomContChi 0 *
          (ymMomContBeta 0 * mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)))) := by
          noncomm_ring
      _ = mcBos (ymMomContAbelianGaussPoly 1 0) *
          (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
            (ymMomContChi 0 * ymMomContBeta 0)) := by
          rw [show ymMomContBeta 0 *
              mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) =
              mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
                ymMomContBeta 0 from hBβ.symm,
            ← mul_assoc (ymMomContChi 0),
            show ymMomContChi 0 *
              mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) =
              mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
                ymMomContChi 0 from hBχ.symm,
            mul_assoc]
      _ = (mcBos (ymMomContAbelianGaussPoly 1 0) *
            mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))) *
            (ymMomContChi 0 * ymMomContBeta 0) := by noncomm_ring
  have hR : (ymMomContBeta 0 * ymLongGaugeOp 1 0) *
      (mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContChi 0) =
      mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0) *
        ymMomContAbelianGaussPoly 1 0) *
      (ymMomContBeta 0 * ymMomContChi 0) := by
    rw [ymLongGaugeOp, mcBos_mul']
    calc (ymMomContBeta 0 * mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))) *
          (mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContChi 0)
        = (ymMomContBeta 0 *
          (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
            mcBos (ymMomContAbelianGaussPoly 1 0))) * ymMomContChi 0 := by noncomm_ring
      _ = ((mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
            mcBos (ymMomContAbelianGaussPoly 1 0)) * ymMomContBeta 0) * ymMomContChi 0 := by
          rw [mul_assoc (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))),
            ← mul_assoc (ymMomContBeta 0),
            show ymMomContBeta 0 *
              mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) =
              mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
                ymMomContBeta 0 from hBβ.symm,
            mul_assoc (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0))),
            show ymMomContBeta 0 * mcBos (ymMomContAbelianGaussPoly 1 0) =
              mcBos (ymMomContAbelianGaussPoly 1 0) * ymMomContBeta 0 from hGβ.symm,
            ← mul_assoc]
      _ = (mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
            mcBos (ymMomContAbelianGaussPoly 1 0)) *
            (ymMomContBeta 0 * ymMomContChi 0) := by noncomm_ring
  rw [hL, hR]
  have hcb : ymMomContChi (0 : Fin 1) * ymMomContBeta 0 = 1 - ymMomContBeta 0 * ymMomContChi 0 :=
    eq_sub_of_add_eq' hcar0
  have hsub_eq : mcBos (ymMomContAbelianGaussPoly 1 0 *
      BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) *
        (1 - ymMomContBeta 0 * ymMomContChi 0) +
      mcBos (BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0) *
        ymMomContAbelianGaussPoly 1 0) *
        (ymMomContBeta 0 * ymMomContChi 0) =
      mcBos (ymMomContAbelianGaussPoly 1 0 *
        BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0)) -
      mcBos (ymMomContAbelianGaussPoly 1 0 *
        BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0) -
        BookProof.YangMillsHermite.mulOp (ymLongGaugePoly 1 0) *
        ymMomContAbelianGaussPoly 1 0) *
        (ymMomContBeta 0 * ymMomContChi 0) := by
    rw [mcBos_sub', mul_sub, mul_one, sub_mul]; abel
  rw [hcb, hsub_eq, hcomm_GB, mcBos_smul', smul_sub, smul_mul_assoc, smul_smul,
    show Complex.I * (-Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]

/-! ## Part 4 — Longitudinal ladder operators (`+` sign, non-normality) & complex FP operator -/

/-- **Longitudinal annihilation operator (Mehler `e^{-‖x‖²/4}` convention):**
`a_∥^a(k) = ∑_j k̂_j (½ A_j^a + i π_j^a)` (**plus** sign — kills `pgLp 1`). -/
def ymLongAnnihPoly (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin Nc) : Module.End ℂ (YmMomContPoly Nc) :=
  ∑ j : Fin 3, (vec3Unit k j : ℂ) •
    (((1 / 2 : ℝ) : ℂ) • BookProof.YangMillsHermite.mulOp (X (aCoord Nc j a)) +
      Complex.I • BookProof.YangMillsHermite.momOp (aCoord Nc j a))

/-- **Longitudinal creation operator (Mehler `e^{-‖x‖²/4}` convention):**
`(a_∥^a(k))† = ∑_j k̂_j (½ A_j^a − i π_j^a)` (**minus** sign). -/
def ymLongCreatPoly (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin Nc) : Module.End ℂ (YmMomContPoly Nc) :=
  ∑ j : Fin 3, (vec3Unit k j : ℂ) •
    (((1 / 2 : ℝ) : ℂ) • BookProof.YangMillsHermite.mulOp (X (aCoord Nc j a)) -
      Complex.I • BookProof.YangMillsHermite.momOp (aCoord Nc j a))

/-- **Exact `+` sign action:** `a_∥^a(k) = k̂·∇_{A^a}`. -/
theorem ymLongAnnihPoly_eq_plus_i_pi (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin Nc)
    (p : YmMomContPoly Nc) :
    ymLongAnnihPoly Nc k a p =
      ∑ j : Fin 3, (vec3Unit k j : ℂ) • pderiv (aCoord Nc j a) p := by
  unfold ymLongAnnihPoly
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    BookProof.YangMillsHermite.mulOp_apply, BookProof.YangMillsHermite.momOp_apply, smul_smul,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  congr 1; abel

/-- **Exact `−` sign action:** `(a_∥^a(k))† = A_∥^a − k̂·∇_{A^a}`. -/
theorem ymLongCreatPoly_eq_minus_i_pi (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin Nc)
    (p : YmMomContPoly Nc) :
    ymLongCreatPoly Nc k a p =
      ∑ j : Fin 3, (vec3Unit k j : ℂ) • (X (aCoord Nc j a) * p - pderiv (aCoord Nc j a) p) := by
  unfold ymLongCreatPoly
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    BookProof.YangMillsHermite.mulOp_apply, BookProof.YangMillsHermite.momOp_apply, smul_smul,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  congr 1
  simp only [MvPolynomial.smul_eq_C_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, map_div₀, map_one, map_ofNat]
  ring

/-- `a_∥^a(k)` annihilates the Mehler ground Gaussian `pgLp 1`. -/
theorem ymLongAnnihPoly_one_eq_zero (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin Nc) :
    ymLongAnnihPoly Nc k a (1 : YmMomContPoly Nc) = 0 := by
  rw [ymLongAnnihPoly_eq_plus_i_pi]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show (1 : YmMomContPoly Nc) = C 1 from (map_one C).symm, pderiv_C, smul_zero]

/-- For `k ≠ 0`, `(a_∥^a(k))† 1 ≠ 0` (proving the `−` sign is creation, not annihilation). -/
theorem ymLongCreatPoly_one_ne_zero (Nc : ℕ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (a : Fin Nc) :
    ymLongCreatPoly Nc k a (1 : YmMomContPoly Nc) ≠ 0 := by
  intro h0
  rw [ymLongCreatPoly_eq_minus_i_pi] at h0
  have h1 : ∀ j : Fin 3, pderiv (aCoord Nc j a) (1 : YmMomContPoly Nc) = 0 := fun j => by
    rw [show (1 : YmMomContPoly Nc) = C 1 from (map_one C).symm, pderiv_C]
  simp_rw [h1, mul_one, sub_zero] at h0
  have hcoeff : ∀ j : Fin 3, vec3Unit k j = 0 := fun j => by
    have hev := congrArg (fun p : YmMomContPoly Nc =>
      MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ) (pderiv (aCoord Nc j a) p)) h0
    simp only [map_sum, map_zero] at hev
    rw [Finset.sum_eq_single j] at hev
    · rw [smul_eq_C_mul, pderiv_C_mul, pderiv_X_self, mul_one, eval_C] at hev
      exact Complex.ofReal_injective hev
    · intro l _ hlj
      rw [smul_eq_C_mul, pderiv_C_mul,
        pderiv_X_of_ne (fun h => hlj (aCoord_eq_iff_loc.mp h).1), mul_zero, map_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hnorm1 := vec3Unit_normSq hk
  have hnorm0 : vec3NormSq (vec3Unit k) = 0 := by simp [vec3NormSq, vec3Dot, hcoeff]
  linarith

/-- **Canonical commutation relation:** `[a_∥^a(k), (a_∥^b(k))†] = δ_{ab}` for all `k ≠ 0`. -/
theorem ymLongAnnih_creat_comm (Nc : ℕ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (a b : Fin Nc) :
    ymLongAnnihPoly Nc k a * ymLongCreatPoly Nc k b -
      ymLongCreatPoly Nc k b * ymLongAnnihPoly Nc k a =
      if a = b then 1 else 0 := by
  refine LinearMap.ext fun p => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    ymLongAnnihPoly_eq_plus_i_pi, ymLongCreatPoly_eq_minus_i_pi,
    ymLongCreatPoly_eq_minus_i_pi, ymLongAnnihPoly_eq_plus_i_pi]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  have hstep : ∀ j l : Fin 3,
      (vec3Unit k j : ℂ) • (vec3Unit k l : ℂ) •
          pderiv (aCoord Nc j a) (X (aCoord Nc l b) * p - pderiv (aCoord Nc l b) p) -
      (vec3Unit k l : ℂ) • (vec3Unit k j : ℂ) •
          (X (aCoord Nc l b) * pderiv (aCoord Nc j a) p -
            pderiv (aCoord Nc l b) (pderiv (aCoord Nc j a) p)) =
      if j = l ∧ a = b then ((vec3Unit k j * vec3Unit k j : ℝ) : ℂ) • p else 0 := fun j l => by
    rw [map_sub, pderiv_mul, pderiv_pderiv (aCoord Nc j a) (aCoord Nc l b)]
    by_cases h : j = l ∧ a = b
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, pderiv_X_self, one_mul]
      simp only [MvPolynomial.smul_eq_C_mul, Complex.ofReal_mul, map_mul]; ring
    · rw [if_neg h, pderiv_X_of_ne (fun he => h (aCoord_eq_iff_loc.mp he).symm),
        zero_mul, zero_add]
      simp only [MvPolynomial.smul_eq_C_mul]; ring
  have hsum : ∑ j : Fin 3, ∑ l : Fin 3,
      ((vec3Unit k j : ℂ) • (vec3Unit k l : ℂ) •
          pderiv (aCoord Nc j a) (X (aCoord Nc l b) * p - pderiv (aCoord Nc l b) p) -
      (vec3Unit k l : ℂ) • (vec3Unit k j : ℂ) •
          (X (aCoord Nc l b) * pderiv (aCoord Nc j a) p -
            pderiv (aCoord Nc l b) (pderiv (aCoord Nc j a) p))) =
      if a = b then ((vec3NormSq (vec3Unit k) : ℝ) : ℂ) • p else 0 := by
    simp_rw [hstep]
    by_cases hab : a = b
    · simp only [hab, and_true, ite_true, Finset.sum_ite_eq, Finset.mem_univ,
        ← Finset.sum_smul, vec3NormSq, vec3Dot, Complex.ofReal_sum]
    · simp [hab]
  rw [show (∑ j : Fin 3, (vec3Unit k j : ℂ) • ∑ l : Fin 3, (vec3Unit k l : ℂ) •
          pderiv (aCoord Nc j a) (X (aCoord Nc l b) * p - pderiv (aCoord Nc l b) p)) -
      (∑ l : Fin 3, (vec3Unit k l : ℂ) • ∑ j : Fin 3, (vec3Unit k j : ℂ) •
          (X (aCoord Nc l b) * pderiv (aCoord Nc j a) p -
            pderiv (aCoord Nc l b) (pderiv (aCoord Nc j a) p))) =
      ∑ j : Fin 3, ∑ l : Fin 3,
        ((vec3Unit k j : ℂ) • (vec3Unit k l : ℂ) •
            pderiv (aCoord Nc j a) (X (aCoord Nc l b) * p - pderiv (aCoord Nc l b) p) -
        (vec3Unit k l : ℂ) • (vec3Unit k j : ℂ) •
            (X (aCoord Nc l b) * pderiv (aCoord Nc j a) p -
              pderiv (aCoord Nc l b) (pderiv (aCoord Nc j a) p))) from by
        conv_lhs => rw [Finset.sum_comm (f := fun l j => _)]
        simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib],
    hsum, vec3Unit_normSq hk]
  by_cases hab : a = b <;> simp [hab]

/-- **Non-normality of `a_∥^a(k)`:**
because `[a_∥^a(k), (a_∥^a(k))†] = 1 ≠ 0` for `k ≠ 0`, `a_∥^a(k)` is **non-normal** and admits
**no orthonormal eigenbasis**. Consequently, a density matrix cannot be diagonal in `a_∥^a(k)`
and is instead diagonal in the **overcomplete coherent states `|α_∥⟩⟨α_∥|`**
(Glauber–Sudarshan `P`-representation). -/
theorem ymLongAnnih_nonNormal (Nc : ℕ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (a : Fin Nc) :
    ymLongAnnihPoly Nc k a * ymLongCreatPoly Nc k a ≠
      ymLongCreatPoly Nc k a * ymLongAnnihPoly Nc k a := by
  intro heq
  have h := ymLongAnnih_creat_comm Nc hk a a
  rw [if_pos rfl, sub_eq_zero.mpr heq] at h
  have h1 := LinearMap.congr_fun h (1 : YmMomContPoly Nc)
  simp only [LinearMap.zero_apply, LinearMap.one_apply] at h1
  exact zero_ne_one h1

/-- **`a_∥^a(k)` strictly commutes with every transverse field component `v·A^b` (`k·v = 0`).** -/
theorem ymLongAnnih_comm_trans (Nc : ℕ) (k v : Fin 3 → ℝ) (horth : vec3Dot k v = 0)
    (a b : Fin Nc) :
    ymLongAnnihPoly Nc k a *
      BookProof.YangMillsHermite.mulOp (∑ l : Fin 3, (v l : ℂ) • X (aCoord Nc l b)) =
    BookProof.YangMillsHermite.mulOp (∑ l : Fin 3, (v l : ℂ) • X (aCoord Nc l b)) *
      ymLongAnnihPoly Nc k a := by
  refine LinearMap.ext fun p => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, ymLongAnnihPoly_eq_plus_i_pi,
    ymLongAnnihPoly_eq_plus_i_pi, BookProof.YangMillsHermite.mulOp_apply,
    BookProof.YangMillsHermite.mulOp_apply, Finset.mul_sum]
  have hunit_dot : vec3Dot (vec3Unit k) v = 0 := by
    unfold vec3Dot vec3Unit
    by_cases hk : vec3NormSq k = 0
    · simp [hk]
    · simp only [hk, ite_false]
      have : ∑ j : Fin 3, k j / Real.sqrt (vec3NormSq k) * v j =
          vec3Dot k v / Real.sqrt (vec3NormSq k) := by
        unfold vec3Dot; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, horth, zero_div]
  have hderiv : ∑ j : Fin 3, (vec3Unit k j : ℂ) •
      pderiv (aCoord Nc j a) (∑ l : Fin 3, (v l : ℂ) • X (aCoord Nc l b)) = 0 := by
    simp only [map_sum, map_smul, pderiv_X]
    have hpt : ∀ j : Fin 3, ∑ l : Fin 3, (v l : ℂ) •
        (Pi.single (aCoord Nc l b) (1 : YmMomContPoly Nc) (aCoord Nc j a)) =
        if a = b then (v j : ℂ) else 0 := fun j => by
      rw [Finset.sum_eq_single j]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Pi.single_apply, aCoord_eq_iff_loc]
      · intro l _ hlj
        simp [Pi.single_apply, aCoord_eq_iff_loc, hlj.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hpt]
    by_cases hab : a = b
    · simp only [hab, ite_true, smul_eq_C_mul]
      have : ∑ j : Fin 3, C (vec3Unit k j : ℂ) * C (v j : ℂ) =
          C ((vec3Dot (vec3Unit k) v : ℝ) : ℂ) := by
        rw [vec3Dot, Complex.ofReal_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← map_mul, Complex.ofReal_mul]
      rw [this, hunit_dot, Complex.ofReal_zero, map_zero]
    · simp [hab]
  have hleib : ∑ j : Fin 3, (vec3Unit k j : ℂ) •
      pderiv (aCoord Nc j a) ((∑ l : Fin 3, (v l : ℂ) • X (aCoord Nc l b)) * p) =
      (∑ j : Fin 3, (vec3Unit k j : ℂ) •
        pderiv (aCoord Nc j a) (∑ l : Fin 3, (v l : ℂ) • X (aCoord Nc l b))) * p +
      ∑ j : Fin 3, (vec3Unit k j : ℂ) •
        ((∑ l : Fin 3, (v l : ℂ) • X (aCoord Nc l b)) * pderiv (aCoord Nc j a) p) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_mul, smul_add, smul_mul_assoc]
  rw [hleib, hderiv, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm]

/-- **Global `adFlow` covariance of `a_∥^a(k)`.** -/
theorem ymLongAnnih_rot_covariant {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (k : Fin 3 → ℝ) (a : Fin Nc) (p : YmMomContPoly Nc) :
    ymLongAnnihPoly Nc k a (rotPoly (ymMomContColorMat G d t) p) =
      ∑ b : Fin Nc, (adFlow G d t a b : ℂ) •
        rotPoly (ymMomContColorMat G d t) (ymLongAnnihPoly Nc k b p) := by
  have hpderiv : ∀ (j : Fin 3),
      pderiv (aCoord Nc j a) (rotPoly (ymMomContColorMat G d t) p) =
        ∑ c : Fin Nc, C (adFlow G d t a c : ℂ) *
          rotPoly (ymMomContColorMat G d t) (pderiv (aCoord Nc j c) p) := fun j => by
    rw [pderiv_rotPoly (O := ymMomContColorMat G d t)]
    rw [← (finSumFinEquiv (m := 3) (n := 3 * Nc)).sum_comp, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin 3,
        C (ymMomContColorMat G d t (aCoord Nc j a) (finSumFinEquiv (Sum.inl i)) : ℂ) *
          rotPoly (ymMomContColorMat G d t) (pderiv (finSumFinEquiv (Sum.inl i)) p) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        change C (ymMomContColorMat G d t (aCoord Nc j a) (kCoord Nc i) : ℂ) * _ = 0
        rw [ymMomContColorMat_ak, Complex.ofReal_zero, map_zero, zero_mul]
    rw [h1, zero_add, ← (finProdFinEquiv (m := 3) (n := Nc)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun c _ => ?_
      change C (ymMomContColorMat G d t (aCoord Nc j a) (aCoord Nc j c) : ℂ) * _ = _
      simp [ymMomContColorMat, aCoord]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun c _ => ?_
      change C (ymMomContColorMat G d t (aCoord Nc j a) (aCoord Nc j' c) : ℂ) * _ = 0
      have hne : j ≠ j' := hj'.symm
      simp [ymMomContColorMat, aCoord, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [ymLongAnnihPoly_eq_plus_i_pi]
  simp_rw [hpderiv, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ymLongAnnihPoly_eq_plus_i_pi, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, rotPoly_C]
  ring

/-- **Abelian `U(1)` longitudinal-annihilation BRST gauge fixing** on positive-definite CAR ghosts
(zero Krein metric): with the physical Gauss generator `G_phys = ∑_j k_j (i π_{A_j})` and
`L_a = ∑_j k_j (½ A_j + i π_{A_j}) = ∑_j k_j ∂_{A_j}`,
`{Ω_{U(1)}^phys, L_a ⊗ β_0} = (L_a G_phys) ⊗ 1 + (½ |k|²) ⊗ (χ_0 β_0)` while
`(Ω_{U(1)}^phys)² = 0` and `[Ω_{U(1)}^phys, (k × A)_i ⊗ 1] = 0`. -/
theorem ymU1AnnihBrstGaugeFix_eq :
    let G : Module.End ℂ (YmMomContPoly 1) :=
      ∑ j : Fin 3, BookProof.YangMillsHermite.mulOp (X (kCoord 1 j)) *
        (Complex.I • BookProof.YangMillsHermite.momOp (aCoord 1 j 0))
    let La : Module.End ℂ (YmMomContPoly 1) :=
      ∑ j : Fin 3, BookProof.YangMillsHermite.mulOp (X (kCoord 1 j)) *
        (((1 / 2 : ℝ) : ℂ) • BookProof.YangMillsHermite.mulOp (X (aCoord 1 j 0)) +
          Complex.I • BookProof.YangMillsHermite.momOp (aCoord 1 j 0))
    let KsqHalf : Module.End ℂ (YmMomContPoly 1) :=
      ((1 / 2 : ℝ) : ℂ) • BookProof.YangMillsHermite.mulOp
        (∑ j : Fin 3, X (kCoord 1 j) * X (kCoord 1 j))
    let Ω : Module.End ℂ (YmMomContState 1) := mcBos G * ymMomContChi 0
    let Ψa : Module.End ℂ (YmMomContState 1) := mcBos La * ymMomContBeta 0
    Ω * Ω = 0 ∧
    (∀ i : Fin 3,
      Ω * mcBos (BookProof.YangMillsHermite.mulOp (crossForm 1 i 0)) =
        mcBos (BookProof.YangMillsHermite.mulOp (crossForm 1 i 0)) * Ω) ∧
    Ω * Ψa + Ψa * Ω = mcBos (La * G) + mcBos KsqHalf * (ymMomContChi 0 * ymMomContBeta 0) := by
  intro G La KsqHalf Ω Ψa
  have hImom : ∀ (j : Fin 3) (p : YmMomContPoly 1),
      (Complex.I • BookProof.YangMillsHermite.momOp (aCoord 1 j 0)) p =
        pderiv (aCoord 1 j 0) p - ((1 / 2 : ℝ) : ℂ) • (X (aCoord 1 j 0) * p) := fun j p => by
    rw [LinearMap.smul_apply, BookProof.YangMillsHermite.momOp_apply, smul_smul,
      show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  have hG : ∀ p : YmMomContPoly 1,
      G p = La p - ((1 / 2 : ℝ) : ℂ) • (ymLongGaugePoly 1 0 * p) := fun p => by
    unfold G La ymLongGaugePoly
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
      BookProof.YangMillsHermite.mulOp_apply, BookProof.YangMillsHermite.mulOp_apply]
    change X (kCoord 1 j) * ((Complex.I • BookProof.YangMillsHermite.momOp (aCoord 1 j 0)) p) =
      X (kCoord 1 j) * (((1 / 2 : ℝ) : ℂ) • (X (aCoord 1 j 0) * p) +
        (Complex.I • BookProof.YangMillsHermite.momOp (aCoord 1 j 0)) p) -
      ((1 / 2 : ℝ) : ℂ) • (X (kCoord 1 j) * X (aCoord 1 j 0) * p)
    rw [hImom j p]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  have hLa : ∀ p : YmMomContPoly 1,
      La p = ∑ j : Fin 3, X (kCoord 1 j) * pderiv (aCoord 1 j 0) p := fun p => by
    unfold La
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, LinearMap.add_apply,
      BookProof.YangMillsHermite.mulOp_apply]
    change X (kCoord 1 j) * (((1 / 2 : ℝ) : ℂ) • (X (aCoord 1 j 0) * p) +
      (Complex.I • BookProof.YangMillsHermite.momOp (aCoord 1 j 0)) p) = _
    rw [hImom j p]
    congr 1; abel
  have hLa_mul : ∀ (q p : YmMomContPoly 1), La (q * p) = La q * p + q * La p := fun q p => by
    rw [hLa, hLa, hLa, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_mul]; ring
  have hLa_long : La (ymLongGaugePoly 1 0) = ∑ j : Fin 3, X (kCoord 1 j) * X (kCoord 1 j) := by
    rw [hLa]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold ymLongGaugePoly
    rw [map_sum, Finset.sum_eq_single j]
    · rw [pderiv_mul, pderiv_X_of_ne (kCoord_ne_aCoord_loc 1 j j 0), zero_mul, zero_add,
        pderiv_X_self, mul_one]
    · intro l _ hlj
      rw [pderiv_mul, pderiv_X_of_ne (kCoord_ne_aCoord_loc 1 l j 0), zero_mul, zero_add,
        pderiv_X_of_ne (fun h => hlj (aCoord_eq_iff_loc.mp h).1), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hLa_cross : ∀ i : Fin 3, La (crossForm 1 i 0) = 0 := fun i => by
    rw [hLa]
    unfold crossForm
    have hpt : ∀ j : Fin 3, pderiv (aCoord 1 j 0)
        (∑ j' : Fin 3, ∑ l : Fin 3, ((levi i j' l : ℝ) : ℂ) •
          (X (kCoord 1 j') * X (aCoord 1 l 0))) =
        ∑ j' : Fin 3, ((levi i j' j : ℝ) : ℂ) • X (kCoord 1 j') := fun j => by
      simp only [map_sum, smul_eq_C_mul, pderiv_C_mul, pderiv_mul,
        pderiv_X_of_ne (kCoord_ne_aCoord_loc 1 _ j 0), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self, mul_one]
      · intro l _ hlj
        rw [pderiv_X_of_ne (fun h => hlj (aCoord_eq_iff_loc.mp h).1), mul_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hpt]
    fin_cases i <;> simp [Fin.sum_univ_three, levi, MvPolynomial.smul_eq_C_mul] <;> ring
  have hcomm_GL : G * La = La * G + KsqHalf := by
    refine LinearMap.ext fun p => ?_
    rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, BookProof.YangMillsHermite.mulOp_apply,
      hG, hG, map_sub, map_smul, hLa_mul, hLa_long]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  have hcomm_GB : ∀ i : Fin 3,
      G * BookProof.YangMillsHermite.mulOp (crossForm 1 i 0) =
      BookProof.YangMillsHermite.mulOp (crossForm 1 i 0) * G := fun i => by
    refine LinearMap.ext fun p => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply,
      BookProof.YangMillsHermite.mulOp_apply, BookProof.YangMillsHermite.mulOp_apply,
      hG, hG, hLa_mul, hLa_cross i, zero_mul, zero_add]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  have hχ2 : ghostCreN (0 : Fin 1) * ghostCreN 0 = 0 := by
    have h := (ghostN_car (N := 1)).chichi 0 0
    have h2 : (2 : ℂ) • (ghostCreN (0 : Fin 1) * ghostCreN 0) = 0 := by rw [two_smul]; exact h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcar1 : ymMomContChi (0 : Fin 1) * ymMomContBeta 0 +
      ymMomContBeta 0 * ymMomContChi 0 = 1 := by
    rw [add_comm]; simpa using (ymMomContGhostCar 1).betachi 0 0
  have hχG : ymMomContChi (0 : Fin 1) * mcBos G = mcBos G * ymMomContChi 0 :=
    (mcBos_mcGh_comm' G (ghostCreN (0 : Fin 1))).symm
  have hχL : ymMomContChi (0 : Fin 1) * mcBos La = mcBos La * ymMomContChi 0 :=
    (mcBos_mcGh_comm' La (ghostCreN (0 : Fin 1))).symm
  have hβG : ymMomContBeta (0 : Fin 1) * mcBos G = mcBos G * ymMomContBeta 0 :=
    (mcBos_mcGh_comm' G (ghostAnnN (0 : Fin 1))).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold Ω
    rw [mul_assoc, ← mul_assoc (ymMomContChi 0), hχG, mul_assoc,
      show ymMomContChi (0 : Fin 1) * ymMomContChi 0 = mcGh (ghostCreN 0 * ghostCreN 0) from
        (mcGh_mul' _ _).symm,
      hχ2, show mcGh (0 : Module.End ℂ (GhostSpace 1)) = 0 from by simp [mcGh], mul_zero]
  · intro i; unfold Ω
    have hχB : ymMomContChi (0 : Fin 1) *
        mcBos (BookProof.YangMillsHermite.mulOp (crossForm 1 i 0)) =
        mcBos (BookProof.YangMillsHermite.mulOp (crossForm 1 i 0)) * ymMomContChi 0 :=
      (mcBos_mcGh_comm' (BookProof.YangMillsHermite.mulOp (crossForm 1 i 0))
        (ghostCreN (0 : Fin 1))).symm
    rw [mul_assoc, hχB, ← mul_assoc, ← mcBos_mul', hcomm_GB i,
      mcBos_mul', mul_assoc, ← hχB, ← mul_assoc]
  · unfold Ω Ψa
    have hcb : ymMomContBeta (0 : Fin 1) * ymMomContChi 0 =
        1 - ymMomContChi 0 * ymMomContBeta 0 := eq_sub_of_add_eq' hcar1
    rw [show (mcBos G * ymMomContChi 0) * (mcBos La * ymMomContBeta 0) =
          mcBos (G * La) * (ymMomContChi 0 * ymMomContBeta 0) by
          rw [mcBos_mul', mul_assoc, ← mul_assoc (ymMomContChi 0), hχL, mul_assoc, ← mul_assoc],
        show (mcBos La * ymMomContBeta 0) * (mcBos G * ymMomContChi 0) =
          mcBos (La * G) * (ymMomContBeta 0 * ymMomContChi 0) by
          rw [mcBos_mul', mul_assoc, ← mul_assoc (ymMomContBeta 0), hβG, mul_assoc, ← mul_assoc],
        hcomm_GL, mcBos_add', add_mul, hcb, mul_sub, mul_one, add_assoc]
    abel

/-! ### Complex coherent-state Faddeev–Popov operator `M_coh(k, α_∥)` -/

/-- Local coherent-amplitude shift `α_∥^a ↦ α_∥^a + (|k|/√2) θ_a`. -/
def ymLongCohShift (Nc : ℕ) (k : Fin 3 → ℝ) (θ : Fin Nc → ℝ) (α : Fin Nc → ℂ) : Fin Nc → ℂ :=
  fun a => α a + (((Real.sqrt (vec3NormSq k) / Real.sqrt 2) * θ a : ℝ) : ℂ)

/-- **Complex non-Abelian coherent-state Faddeev–Popov operator**
`M_coh(k, α_∥) = (|k|/√2) I − g ad(α_∥)` for longitudinal coherent amplitudes `α_∥ ∈ ℂ^{Nc}`. -/
def ymCohFpMat {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (k : Fin 3 → ℝ) (α : Fin Nc → ℂ) :
    Matrix (Fin Nc) (Fin Nc) ℂ :=
  ((Real.sqrt (vec3NormSq k) / Real.sqrt 2 : ℝ) : ℂ) • 1 -
    (ymFpAdMat G g (fun a => (α a).re)).map Complex.ofReal -
    Complex.I • (ymFpAdMat G g (fun a => (α a).im)).map Complex.ofReal

/-- **Real-slice reduction:** since `α_∥ = (A_∥ + i π_∥)/√2`, on the real slice `π_∥ = 0`
(`α_∥ = A_∥/√2`), `M_coh(k, A_∥/√2) = (1/√2) M_YM(k, A_∥)`. -/
theorem ymCohFpMat_real_slice_eq {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (k : Fin 3 → ℝ)
    (A_par : Fin Nc → ℝ) :
    ymCohFpMat G g k (fun a => ((A_par a / Real.sqrt 2 : ℝ) : ℂ)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ymFpMat G g k A_par).map Complex.ofReal := by
  ext a b
  have him0 : ymFpAdMat G g (fun _ : Fin Nc => (0 : ℝ)) = 0 := by
    ext i j; simp [ymFpAdMat]
  have hre : ymFpAdMat G g (fun c : Fin Nc => A_par c / Real.sqrt 2) a b =
      (1 / Real.sqrt 2) * ymFpAdMat G g A_par a b := by
    unfold ymFpAdMat
    have hL : g * ∑ c : Fin Nc, G.f a c b * (A_par c / Real.sqrt 2) =
        ∑ c : Fin Nc, g * (G.f a c b * (A_par c / Real.sqrt 2)) := Finset.mul_sum _ _ _
    have hR : g * ∑ c : Fin Nc, G.f a c b * A_par c =
        ∑ c : Fin Nc, g * (G.f a c b * A_par c) := Finset.mul_sum _ _ _
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  simp only [ymCohFpMat, ymFpMat, Complex.ofReal_re, Complex.ofReal_im, him0,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Matrix.zero_apply, Complex.ofReal_zero,
    mul_zero, sub_zero, hre]
  by_cases hab : a = b <;> simp [hab] <;> ring

/-- **Explicit coherent-state invertibility ball:**
whenever `k ≠ 0` and `∑_{a,b} (ad(Im α_∥)_{ab})² < |k|² / 2`, `M_coh(k, α_∥)` is strictly
coercive (`Re ⟪u, M_coh u⟫ > 0`), hence `det M_coh ≠ 0` and `IsUnit`. -/
theorem ymCohFpMat_det_ne_zero_of_small_imag {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    {k : Fin 3 → ℝ} (hk : k ≠ 0) (α : Fin Nc → ℂ)
    (hball : ∑ a : Fin Nc, ∑ b : Fin Nc, (ymFpAdMat G g (fun c => (α c).im) a b) ^ 2 <
      vec3NormSq k / 2) :
    (ymCohFpMat G g k α).det ≠ 0 ∧ IsUnit (ymCohFpMat G g k α) := by
  let c : ℝ := Real.sqrt (vec3NormSq k) / Real.sqrt 2
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr (vec3NormSq_pos_of_ne_zero hk))
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hcsq : c ^ 2 = vec3NormSq k / 2 := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt (vec3NormSq_nonneg k),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let A := ymFpAdMat G g (fun a => (α a).re)
  let B := ymFpAdMat G g (fun a => (α a).im)
  have hinj : Function.Injective (ymCohFpMat G g k α).mulVec := by
    intro v w hvw
    suffices h0 : ∀ u : Fin Nc → ℂ, (ymCohFpMat G g k α).mulVec u = 0 → u = 0 by
      exact sub_eq_zero.mp (h0 (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))
    intro u hu
    by_contra hne
    have hnorm_pos : 0 < ∑ a : Fin Nc, ‖u a‖ ^ 2 := by
      have : ∃ a : Fin Nc, u a ≠ 0 := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      obtain ⟨a₀, ha₀⟩ := this
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha₀))
        (Finset.single_le_sum (fun a _ => sq_nonneg ‖u a‖) (Finset.mem_univ a₀))
    let q : ℂ := ∑ a : Fin Nc, (starRingEnd ℂ) (u a) * ((ymCohFpMat G g k α).mulVec u a)
    have hq0 : q = 0 := by simp [q, hu]
    have hA_re : (∑ a : Fin Nc, (starRingEnd ℂ) (u a) * (∑ b : Fin Nc, (A a b : ℂ) * u b)).re = 0 := by
      have hskew : ∀ a b, A b a = -A a b := fun a b => by
        have := congrFun (congrFun (ymFpAdMat_skewSymm G g (fun a => (α a).re)) a) b
        simpa using this
      have hsum : (∑ a : Fin Nc, ∑ b : Fin Nc, (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b)).re =
          -(∑ a : Fin Nc, ∑ b : Fin Nc, (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b)).re := by
        conv_lhs => rw [Finset.sum_comm]
        rw [Complex.re_sum]
        conv_rhs => rw [Complex.re_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Complex.conj_re (z := (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b))]
        simp [hskew b a]; ring
      have heq : ∑ a : Fin Nc, (starRingEnd ℂ) (u a) * (∑ b : Fin Nc, (A a b : ℂ) * u b) =
          ∑ a : Fin Nc, ∑ b : Fin Nc, (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b) :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [heq]; linarith
    have hB_bound : |(∑ a : Fin Nc, (starRingEnd ℂ) (u a) *
        (Complex.I * ∑ b : Fin Nc, (B a b : ℂ) * u b)).re| ≤
        Real.sqrt (∑ a : Fin Nc, ∑ b : Fin Nc, (B a b) ^ 2) *
          (∑ a : Fin Nc, ‖u a‖ ^ 2) := by
      calc |(∑ a : Fin Nc, (starRingEnd ℂ) (u a) *
              (Complex.I * ∑ b : Fin Nc, (B a b : ℂ) * u b)).re|
          ≤ ‖∑ a : Fin Nc, ∑ b : Fin Nc,
              Complex.I * ((B a b : ℂ) * ((starRingEnd ℂ) (u a) * u b))‖ := by
            have heq : ∑ a : Fin Nc, (starRingEnd ℂ) (u a) *
                (Complex.I * ∑ b : Fin Nc, (B a b : ℂ) * u b) =
                ∑ a : Fin Nc, ∑ b : Fin Nc,
                  Complex.I * ((B a b : ℂ) * ((starRingEnd ℂ) (u a) * u b)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by ring
            rw [heq]; exact Complex.abs_re_le_norm _
        _ ≤ ∑ a : Fin Nc, ∑ b : Fin Nc, |B a b| * (‖u a‖ * ‖u b‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.sqrt (∑ a : Fin Nc, ∑ b : Fin Nc, (B a b) ^ 2) *
              Real.sqrt (∑ a : Fin Nc, ∑ b : Fin Nc, (‖u a‖ * ‖u b‖) ^ 2) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Nc × Fin Nc))
              (fun p => |B p.1 p.2|) (fun p => ‖u p.1‖ * ‖u p.2‖)
            have hsum_L : ∑ p : Fin Nc × Fin Nc, |B p.1 p.2| * (‖u p.1‖ * ‖u p.2‖) =
                ∑ a : Fin Nc, ∑ b : Fin Nc, |B a b| * (‖u a‖ * ‖u b‖) := Fintype.sum_prod_type _
            have hsum_B : ∑ p : Fin Nc × Fin Nc, |B p.1 p.2| ^ 2 =
                ∑ a : Fin Nc, ∑ b : Fin Nc, (B a b) ^ 2 := by
              rw [Fintype.sum_prod_type]; simp [sq_abs]
            have hsum_U : ∑ p : Fin Nc × Fin Nc, (‖u p.1‖ * ‖u p.2‖) ^ 2 =
                ∑ a : Fin Nc, ∑ b : Fin Nc, (‖u a‖ * ‖u b‖) ^ 2 := Fintype.sum_prod_type _
            rw [hsum_L, hsum_B, hsum_U] at hcs
            have hnn2 : 0 ≤ ∑ a : Fin Nc, ∑ b : Fin Nc, (B a b) ^ 2 :=
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
            rw [← Real.sqrt_mul hnn2]
            exact Real.le_sqrt_of_sq_le hcs
        _ = Real.sqrt (∑ a : Fin Nc, ∑ b : Fin Nc, (B a b) ^ 2) *
              (∑ a : Fin Nc, ‖u a‖ ^ 2) := by
            congr 1
            have hfact : ∑ a : Fin Nc, ∑ b : Fin Nc, (‖u a‖ * ‖u b‖) ^ 2 =
                (∑ a : Fin Nc, ‖u a‖ ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            rw [hfact, Real.sqrt_sq (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    have hqre : q.re = c * (∑ a : Fin Nc, ‖u a‖ ^ 2) -
        (∑ a : Fin Nc, (starRingEnd ℂ) (u a) * (∑ b : Fin Nc, (A a b : ℂ) * u b)).re -
        (∑ a : Fin Nc, (starRingEnd ℂ) (u a) *
          (Complex.I * ∑ b : Fin Nc, (B a b : ℂ) * u b)).re := by
      have hexp : q = (c : ℂ) * (∑ a : Fin Nc, (starRingEnd ℂ) (u a) * u a) -
          (∑ a : Fin Nc, (starRingEnd ℂ) (u a) * (∑ b : Fin Nc, (A a b : ℂ) * u b)) -
          (∑ a : Fin Nc, (starRingEnd ℂ) (u a) *
            (Complex.I * ∑ b : Fin Nc, (B a b : ℂ) * u b)) := by
        dsimp only [q, ymCohFpMat, A, B, c]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          mul_sub, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          have : ∀ b : Fin Nc,
              (starRingEnd ℂ) (u a) *
                (((Real.sqrt (vec3NormSq k) / Real.sqrt 2 : ℝ) : ℂ) *
                  (if a = b then 1 else 0)) * u b =
              if a = b then ((Real.sqrt (vec3NormSq k) / Real.sqrt 2 : ℝ) : ℂ) *
                ((starRingEnd ℂ) (u a) * u a) else 0 := fun b => by
            by_cases h : a = b <;> subst_vars <;> simp <;> ring
          simp_rw [this]; simp
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hexp, Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsqrt_lt : Real.sqrt (∑ a : Fin Nc, ∑ b : Fin Nc, (B a b) ^ 2) < c := by
      rw [← hcsq] at hball
      exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _) hball).trans_eq (Real.sqrt_sq hc_pos.le)
    have hpos : 0 < q.re := by
      rw [hqre, hA_re, sub_zero]
      have hle := (abs_le.mp hB_bound).2
      nlinarith [mul_lt_mul_of_pos_right hsqrt_lt hnorm_pos]
    rw [hq0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hdet : (ymCohFpMat G g k α).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv_ne (hinj (by simpa using hv0))
  exact ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩

/-! ## Part 5 — Partially-diagonal QYM density matrices (`A_∥`-diagonal & `|α_∥⟩⟨α_∥|`-diagonal) -/

/-- **`A_∥`-only diagonal density matrix** for pure Yang–Mills: classical normalized distribution
only in `(k, A_∥) ∈ ℝ³ × ℝ^{Nc}`, paired with an arbitrary coherent unit state in the transverse
gluon Hilbert space `H_perp`. -/
structure YmLongDiagDensity (Nc : ℕ) (H_perp : Type*)
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp] where
  prob : (Fin 3 → ℝ) × (Fin Nc → ℝ) → ℝ
  prob_nonneg : ∀ z, 0 ≤ prob z
  prob_integrable : Integrable prob volume
  prob_integral_one : ∫ z, prob z = 1
  state : (Fin 3 → ℝ) × (Fin Nc → ℝ) → H_perp
  state_norm : ∀ z, ‖state z‖ = 1

/-- Expectation value of an operator family `O(k, A_∥)` on `H_perp` under `YmLongDiagDensity`. -/
def YmLongDiagDensity.exp {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongDiagDensity Nc H_perp)
    (O : (Fin 3 → ℝ) × (Fin Nc → ℝ) → (H_perp →L[ℂ] H_perp)) : ℂ :=
  ∫ z, (ρ.prob z : ℂ) * ⟪ρ.state z, O z (ρ.state z)⟫_ℂ

theorem ymLongDiagDensity_exp_one {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongDiagDensity Nc H_perp) :
    ρ.exp (fun _ => ContinuousLinearMap.id ℂ H_perp) = 1 := by
  unfold YmLongDiagDensity.exp
  have h1 : ∀ z, ⟪ρ.state z, ρ.state z⟫_ℂ = (1 : ℂ) := fun z => by
    rw [inner_self_eq_norm_sq_to_K, ρ.state_norm z]; simp
  simp only [ContinuousLinearMap.id_apply, h1, mul_one]
  calc ∫ z, (ρ.prob z : ℂ)
      = Complex.ofRealCLM (∫ z, ρ.prob z) := Complex.ofRealCLM.integral_comp_comm ρ.prob_integrable
    _ = 1 := by rw [ρ.prob_integral_one]; simp

/-- Every kernel vanishing on the `(k, A_∥)` diagonal has zero expectation under
`YmLongDiagDensity`. -/
theorem ymLongDiagDensity_kills_longOffDiag {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongDiagDensity Nc H_perp)
    (K : ((Fin 3 → ℝ) × (Fin Nc → ℝ)) → ((Fin 3 → ℝ) × (Fin Nc → ℝ)) → (H_perp →L[ℂ] H_perp))
    (hoff : ∀ z, K z z = 0) :
    ρ.exp (fun z => K z z) = 0 := by
  unfold YmLongDiagDensity.exp
  simp [hoff]

/-- **Transverse coherence survives `A_∥`-diagonalization:**
the circularly polarized transverse gluon state `(e₁ + i e₂)/√2 ∈ ℂ²` has `⟨σ_y⟩ = 1 ≠ 0`
under `YmLongDiagDensity`. -/
theorem ymLongDiagDensity_transverse_coherence_preserved (Nc : ℕ)
    (p : (Fin 3 → ℝ) × (Fin Nc → ℝ) → ℝ)
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_one : ∫ z, p z = 1) :
    let ψ_circ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 =>
        if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else Complex.I / (Real.sqrt 2 : ℝ)
    let σy : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 =>
            if i = 0 then -Complex.I * v 1 else Complex.I * v 0
          map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
    ∃ ρ : YmLongDiagDensity Nc (EuclideanSpace ℂ (Fin 2)),
      (∀ z, ρ.prob z = p z) ∧ (∀ z, ρ.state z = ψ_circ) ∧ ρ.exp (fun _ => σy) = 1 := by
  intro ψ_circ σy
  have hnorm : ‖ψ_circ‖ = 1 := by
    have hsq : ‖ψ_circ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ψ_circ, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ_circ]
  let ρ : YmLongDiagDensity Nc (EuclideanSpace ℂ (Fin 2)) :=
    { prob := p, prob_nonneg := hp_nn, prob_integrable := hp_int,
      prob_integral_one := hp_one, state := fun _ => ψ_circ, state_norm := fun _ => hnorm }
  refine ⟨ρ, fun _ => rfl, fun _ => rfl, ?_⟩
  unfold YmLongDiagDensity.exp
  have hσy : ⟪ψ_circ, σy ψ_circ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ψ_circ, σy, Complex.conj_I, Complex.conj_ofReal]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
    field_simp [hne]; rw [hs, Complex.I_sq]; norm_num
  simp only [ρ, hσy, mul_one]
  calc ∫ z, (p z : ℂ)
      = Complex.ofRealCLM (∫ z, p z) := Complex.ofRealCLM.integral_comp_comm hp_int
    _ = 1 := by rw [hp_one]; simp

/-- Longitudinal shift `A_∥ ↦ A_∥ − |k| θ` leaves every `A_∥`-independent transverse observable
expectation strictly invariant. -/
theorem ymLongDiagDensity_shift_invariant_transverse_obs {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongDiagDensity Nc H_perp) (θ : Fin Nc → ℝ)
    (O_trans : (Fin 3 → ℝ) → (H_perp →L[ℂ] H_perp)) :
    let sh : (Fin 3 → ℝ) × (Fin Nc → ℝ) → (Fin 3 → ℝ) × (Fin Nc → ℝ) :=
      fun z => (z.1, fun a => z.2 a - Real.sqrt (vec3NormSq z.1) * θ a)
    ∃ ρ' : YmLongDiagDensity Nc H_perp,
      (∀ z, ρ'.prob z = ρ.prob (sh z)) ∧
      (∀ z, ρ'.state z = ρ.state (sh z)) ∧
      ρ'.exp (fun z => O_trans z.1) = ρ.exp (fun z => O_trans z.1) := by
  intro sh
  have hmp : MeasurePreserving sh volume volume := by
    let g : (Fin 3 → ℝ) → (Fin Nc → ℝ) → (Fin Nc → ℝ) :=
      fun k A a => A a - Real.sqrt (vec3NormSq k) * θ a
    have hg_meas : Measurable (Function.uncurry g) :=
      measurable_pi_lambda _ fun a =>
        ((measurable_pi_apply a).comp measurable_snd).sub
          (((Real.continuous_sqrt.comp (by
            unfold vec3NormSq vec3Dot
            exact continuous_finset_sum _ fun j _ =>
              (continuous_apply j).mul (continuous_apply j))).measurable.comp measurable_fst).mul
            measurable_const)
    have hmap : ∀ k : Fin 3 → ℝ, Measure.map (g k) volume = volume := fun k => by
      have : g k = fun A : Fin Nc → ℝ => A + fun a => -(Real.sqrt (vec3NormSq k) * θ a) := by
        funext A a; simp [g, sub_eq_add_neg]
      rw [this]
      exact (measurePreserving_add_right volume _).map_eq
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.skew_product (g := g) (MeasurePreserving.id volume) hg_meas
      (Eventually.of_forall hmap)
  let ρ' : YmLongDiagDensity Nc H_perp :=
    { prob := fun z => ρ.prob (sh z)
      prob_nonneg := fun z => ρ.prob_nonneg _
      prob_integrable := hmp.integrable_comp_of_integrable ρ.prob_integrable
      prob_integral_one := by
        have h := hmp.integral_comp' (g := ρ.prob)
        exact h.trans ρ.prob_integral_one
      state := fun z => ρ.state (sh z)
      state_norm := fun z => ρ.state_norm _ }
  refine ⟨ρ', fun _ => rfl, fun _ => rfl, ?_⟩
  unfold YmLongDiagDensity.exp
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O_trans w.1 (ρ.state w)⟫_ℂ)

/-- Global `adFlow` gauge invariance of `YmLongDiagDensity`. -/
theorem ymLongDiagDensity_rot_gauge_invariant {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (ρ : YmLongDiagDensity Nc H_perp)
    (U_perp : H_perp ≃ₗᵢ[ℂ] H_perp)
    (O : (Fin 3 → ℝ) × (Fin Nc → ℝ) → (H_perp →L[ℂ] H_perp))
    (hginv : ∀ k A ψ, ⟪U_perp ψ, O (k, adFlow G d t *ᵥ A) (U_perp ψ)⟫_ℂ = ⟪ψ, O (k, A) ψ⟫_ℂ) :
    ∃ ρ' : YmLongDiagDensity Nc H_perp,
      (∀ z, ρ'.prob z = ρ.prob (z.1, adFlow G d (-t) *ᵥ z.2)) ∧
      (∀ z, ρ'.state z = U_perp (ρ.state (z.1, adFlow G d (-t) *ᵥ z.2))) ∧
      ρ'.exp O = ρ.exp O := by
  have hmp : MeasurePreserving (Prod.map id (fun A : Fin Nc → ℝ => adFlow G d (-t) *ᵥ A))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_adFlow G d (-t))
  let ρ' : YmLongDiagDensity Nc H_perp :=
    { prob := fun z => ρ.prob (z.1, adFlow G d (-t) *ᵥ z.2)
      prob_nonneg := fun z => ρ.prob_nonneg _
      prob_integrable := hmp.integrable_comp_of_integrable ρ.prob_integrable
      prob_integral_one := (hmp.integral_comp' (g := ρ.prob)).trans ρ.prob_integral_one
      state := fun z => U_perp (ρ.state (z.1, adFlow G d (-t) *ᵥ z.2))
      state_norm := fun z => by rw [U_perp.norm_map, ρ.state_norm] }
  refine ⟨ρ', fun _ => rfl, fun _ => rfl, ?_⟩
  unfold YmLongDiagDensity.exp
  have hpt : ∀ z : (Fin 3 → ℝ) × (Fin Nc → ℝ),
      (ρ'.prob z : ℂ) * ⟪ρ'.state z, O z (ρ'.state z)⟫_ℂ =
        (ρ.prob (z.1, adFlow G d (-t) *ᵥ z.2) : ℂ) *
          ⟪ρ.state (z.1, adFlow G d (-t) *ᵥ z.2),
            O (z.1, adFlow G d (-t) *ᵥ z.2) (ρ.state (z.1, adFlow G d (-t) *ᵥ z.2))⟫_ℂ := fun z => by
    dsimp only [ρ']; congr 1
    have hinv : adFlow G d t *ᵥ (adFlow G d (-t) *ᵥ z.2) = z.2 := by
      rw [Matrix.mulVec_mulVec, adFlow_add, add_neg_cancel, adFlow_zero, Matrix.one_mulVec]
    conv_lhs => rw [show z = (z.1, adFlow G d t *ᵥ (adFlow G d (-t) *ᵥ z.2)) from
      Prod.ext rfl hinv.symm]
    exact hginv z.1 (adFlow G d (-t) *ᵥ z.2) (ρ.state (z.1, adFlow G d (-t) *ᵥ z.2))
  simp_rw [hpt]
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O w (ρ.state w)⟫_ℂ)

/-- Parity-even longitudinal distribution kills all gauge-variant one-point functions `⟨A_∥^a⟩`. -/
theorem ymLongDiagDensity_parity_kills_long_field {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongDiagDensity Nc H_perp)
    (heven : ∀ k A, ρ.prob (k, -A) = ρ.prob (k, A)) (a : Fin Nc) :
    ρ.exp (fun z => (z.2 a : ℂ) • ContinuousLinearMap.id ℂ H_perp) = 0 := by
  unfold YmLongDiagDensity.exp
  have hmp : MeasurePreserving (Prod.map id (Neg.neg : (Fin Nc → ℝ) → (Fin Nc → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg
      (volume : Measure (Fin Nc → ℝ)))
  have hsimp : ∀ z : (Fin 3 → ℝ) × (Fin Nc → ℝ),
      (ρ.prob z : ℂ) * ⟪ρ.state z, (z.2 a : ℂ) • ρ.state z⟫_ℂ =
        (ρ.prob z : ℂ) * (z.2 a : ℂ) := fun z => by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ρ.state_norm z]; simp
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, hsimp]
  set I := ∫ z : (Fin 3 → ℝ) × (Fin Nc → ℝ), (ρ.prob z : ℂ) * (z.2 a : ℂ)
  have hneg : I = -I := by
    calc I = ∫ z : (Fin 3 → ℝ) × (Fin Nc → ℝ),
            (ρ.prob (z.1, -z.2) : ℂ) * ((-z.2) a : ℂ) :=
          (hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * (w.2 a : ℂ))).symm
      _ = ∫ z : (Fin 3 → ℝ) × (Fin Nc → ℝ), -((ρ.prob z : ℂ) * (z.2 a : ℂ)) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          rw [heven z.1 z.2, Pi.neg_apply, Complex.ofReal_neg, mul_neg]
      _ = -I := integral_neg _
  have h2 : (2 : ℂ) * I = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Coherent-state diagonal density matrix (Glauber–Sudarshan `P`-representation)** for pure
Yang–Mills: classical normalized distribution only in the longitudinal coherent amplitudes
`(k, α_∥) ∈ ℝ³ × ℂ^{Nc}` (`|α_∥⟩⟨α_∥|`), paired with an arbitrary coherent unit state in the
transverse gluon Hilbert space `H_perp`. -/
structure YmLongCohDiagDensity (Nc : ℕ) (H_perp : Type*)
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp] where
  prob : (Fin 3 → ℝ) × (Fin Nc → ℂ) → ℝ
  prob_nonneg : ∀ z, 0 ≤ prob z
  prob_integrable : Integrable prob volume
  prob_integral_one : ∫ z, prob z = 1
  state : (Fin 3 → ℝ) × (Fin Nc → ℂ) → H_perp
  state_norm : ∀ z, ‖state z‖ = 1

/-- Expectation value under `YmLongCohDiagDensity`. -/
def YmLongCohDiagDensity.exp {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongCohDiagDensity Nc H_perp)
    (O : (Fin 3 → ℝ) × (Fin Nc → ℂ) → (H_perp →L[ℂ] H_perp)) : ℂ :=
  ∫ z, (ρ.prob z : ℂ) * ⟪ρ.state z, O z (ρ.state z)⟫_ℂ

theorem ymLongCohDiagDensity_exp_one {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongCohDiagDensity Nc H_perp) :
    ρ.exp (fun _ => ContinuousLinearMap.id ℂ H_perp) = 1 := by
  unfold YmLongCohDiagDensity.exp
  have h1 : ∀ z, ⟪ρ.state z, ρ.state z⟫_ℂ = (1 : ℂ) := fun z => by
    rw [inner_self_eq_norm_sq_to_K, ρ.state_norm z]; simp
  simp only [ContinuousLinearMap.id_apply, h1, mul_one]
  calc ∫ z, (ρ.prob z : ℂ)
      = Complex.ofRealCLM (∫ z, ρ.prob z) := Complex.ofRealCLM.integral_comp_comm ρ.prob_integrable
    _ = 1 := by rw [ρ.prob_integral_one]; simp

/-- Every kernel vanishing on the longitudinal coherent-state diagonal `|α_∥⟩⟨α_∥|` has zero
expectation under `YmLongCohDiagDensity`. -/
theorem ymLongCohDiagDensity_kills_cohOffDiag {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongCohDiagDensity Nc H_perp)
    (K : ((Fin 3 → ℝ) × (Fin Nc → ℂ)) → ((Fin 3 → ℝ) × (Fin Nc → ℂ)) → (H_perp →L[ℂ] H_perp))
    (hoff : ∀ z, K z z = 0) :
    ρ.exp (fun z => K z z) = 0 := by
  unfold YmLongCohDiagDensity.exp
  simp [hoff]

/-- **Transverse coherence survives longitudinal coherent-state diagonalization:**
circular polarization `(e₁ + i e₂)/√2` retains `⟨σ_y⟩ = 1 ≠ 0` under `YmLongCohDiagDensity`. -/
theorem ymLongCohDiagDensity_transverse_coherence_preserved (Nc : ℕ)
    (p : (Fin 3 → ℝ) × (Fin Nc → ℂ) → ℝ)
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_one : ∫ z, p z = 1) :
    let ψ_circ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 =>
        if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else Complex.I / (Real.sqrt 2 : ℝ)
    let σy : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 =>
            if i = 0 then -Complex.I * v 1 else Complex.I * v 0
          map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
    ∃ ρ : YmLongCohDiagDensity Nc (EuclideanSpace ℂ (Fin 2)),
      (∀ z, ρ.prob z = p z) ∧ (∀ z, ρ.state z = ψ_circ) ∧ ρ.exp (fun _ => σy) = 1 := by
  intro ψ_circ σy
  have hnorm : ‖ψ_circ‖ = 1 := by
    have hsq : ‖ψ_circ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ψ_circ, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ_circ]
  let ρ : YmLongCohDiagDensity Nc (EuclideanSpace ℂ (Fin 2)) :=
    { prob := p, prob_nonneg := hp_nn, prob_integrable := hp_int,
      prob_integral_one := hp_one, state := fun _ => ψ_circ, state_norm := fun _ => hnorm }
  refine ⟨ρ, fun _ => rfl, fun _ => rfl, ?_⟩
  unfold YmLongCohDiagDensity.exp
  have hσy : ⟪ψ_circ, σy ψ_circ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ψ_circ, σy, Complex.conj_I, Complex.conj_ofReal]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
    field_simp [hne]; rw [hs, Complex.I_sq]; norm_num
  simp only [ρ, hσy, mul_one]
  calc ∫ z, (p z : ℂ)
      = Complex.ofRealCLM (∫ z, p z) := Complex.ofRealCLM.integral_comp_comm hp_int
    _ = 1 := by rw [hp_one]; simp

/-- Coherent longitudinal shift `α_∥ ↦ α_∥ − (|k|/√2) θ` leaves every `α_∥`-independent transverse
observable unchanged. -/
theorem ymLongCohDiagDensity_shift_invariant_transverse_obs {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : YmLongCohDiagDensity Nc H_perp) (θ : Fin Nc → ℝ)
    (O_trans : (Fin 3 → ℝ) → (H_perp →L[ℂ] H_perp)) :
    let sh : (Fin 3 → ℝ) × (Fin Nc → ℂ) → (Fin 3 → ℝ) × (Fin Nc → ℂ) :=
      fun z => (z.1, ymLongCohShift Nc z.1 (-θ) z.2)
    ∃ ρ' : YmLongCohDiagDensity Nc H_perp,
      (∀ z, ρ'.prob z = ρ.prob (sh z)) ∧
      (∀ z, ρ'.state z = ρ.state (sh z)) ∧
      ρ'.exp (fun z => O_trans z.1) = ρ.exp (fun z => O_trans z.1) := by
  intro sh
  let g : (Fin 3 → ℝ) → (Fin Nc → ℂ) → (Fin Nc → ℂ) :=
    fun k α a => α a + (((Real.sqrt (vec3NormSq k) / Real.sqrt 2) * (-θ a) : ℝ) : ℂ)
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_pi_lambda _ fun a =>
      ((measurable_pi_apply a).comp measurable_snd).add
        (Complex.continuous_ofReal.measurable.comp
          ((((Real.continuous_sqrt.comp (by
            unfold vec3NormSq vec3Dot
            exact continuous_finset_sum _ fun j _ =>
              (continuous_apply j).mul (continuous_apply j))).div_const _).measurable.comp
            measurable_fst).mul measurable_const))
  have hmap : ∀ k : Fin 3 → ℝ, Measure.map (g k) volume = volume := fun k => by
    have : g k = fun α : Fin Nc → ℂ => α + fun a =>
        (((Real.sqrt (vec3NormSq k) / Real.sqrt 2) * (-θ a) : ℝ) : ℂ) := rfl
    rw [this]
    exact (measurePreserving_add_right volume _).map_eq
  have hmp : MeasurePreserving sh volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.skew_product (g := g) (MeasurePreserving.id volume) hg_meas
      (Eventually.of_forall hmap)
  let ρ' : YmLongCohDiagDensity Nc H_perp :=
    { prob := fun z => ρ.prob (sh z)
      prob_nonneg := fun z => ρ.prob_nonneg _
      prob_integrable := hmp.integrable_comp_of_integrable ρ.prob_integrable
      prob_integral_one := (hmp.integral_comp' (g := ρ.prob)).trans ρ.prob_integral_one
      state := fun z => ρ.state (sh z)
      state_norm := fun z => ρ.state_norm _ }
  refine ⟨ρ', fun _ => rfl, fun _ => rfl, ?_⟩
  unfold YmLongCohDiagDensity.exp
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O_trans w.1 (ρ.state w)⟫_ℂ)

/-- Global `adFlow` covariance of `YmLongCohDiagDensity`. -/
theorem ymLongCohDiagDensity_rot_gauge_invariant {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (ρ : YmLongCohDiagDensity Nc H_perp)
    (U_perp : H_perp ≃ₗᵢ[ℂ] H_perp)
    (O : (Fin 3 → ℝ) × (Fin Nc → ℂ) → (H_perp →L[ℂ] H_perp))
    (hginv : ∀ k α ψ,
      ⟪U_perp ψ, O (k, fun a => ∑ b : Fin Nc, (adFlow G d t a b : ℂ) * α b) (U_perp ψ)⟫_ℂ =
        ⟪ψ, O (k, α) ψ⟫_ℂ) :
    let rotInv : (Fin Nc → ℂ) → (Fin Nc → ℂ) := fun α a =>
      ∑ b : Fin Nc, (adFlow G d (-t) a b : ℂ) * α b
    ∃ ρ' : YmLongCohDiagDensity Nc H_perp,
      (∀ z, ρ'.prob z = ρ.prob (z.1, rotInv z.2)) ∧
      (∀ z, ρ'.state z = U_perp (ρ.state (z.1, rotInv z.2))) ∧
      ρ'.exp O = ρ.exp O := by
  intro rotInv
  have hmp : MeasurePreserving (Prod.map id rotInv :
      (Fin 3 → ℝ) × (Fin Nc → ℂ) → (Fin 3 → ℝ) × (Fin Nc → ℂ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_adFlow_complex G d (-t))
  let ρ' : YmLongCohDiagDensity Nc H_perp :=
    { prob := fun z => ρ.prob (z.1, rotInv z.2)
      prob_nonneg := fun z => ρ.prob_nonneg _
      prob_integrable := hmp.integrable_comp_of_integrable ρ.prob_integrable
      prob_integral_one := (hmp.integral_comp' (g := ρ.prob)).trans ρ.prob_integral_one
      state := fun z => U_perp (ρ.state (z.1, rotInv z.2))
      state_norm := fun z => by rw [U_perp.norm_map, ρ.state_norm] }
  refine ⟨ρ', fun _ => rfl, fun _ => rfl, ?_⟩
  unfold YmLongCohDiagDensity.exp
  have hinv_id : ∀ α : Fin Nc → ℂ,
      (fun a => ∑ b : Fin Nc, (adFlow G d t a b : ℂ) * rotInv α b) = α := fun α => by
    funext a
    dsimp only [rotInv]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hmul : adFlow G d t * adFlow G d (-t) = 1 := by
      rw [adFlow_add, add_neg_cancel, adFlow_zero]
    have hent : ∀ c : Fin Nc,
        ∑ b : Fin Nc, (adFlow G d t a b : ℂ) * (adFlow G d (-t) b c : ℂ) =
          if a = c then 1 else 0 := fun c => by
      have h := congrFun (congrFun hmul a) c
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    simp_rw [← Finset.sum_mul, hent, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hpt : ∀ z : (Fin 3 → ℝ) × (Fin Nc → ℂ),
      (ρ'.prob z : ℂ) * ⟪ρ'.state z, O z (ρ'.state z)⟫_ℂ =
        (ρ.prob (z.1, rotInv z.2) : ℂ) *
          ⟪ρ.state (z.1, rotInv z.2), O (z.1, rotInv z.2) (ρ.state (z.1, rotInv z.2))⟫_ℂ := fun z => by
    dsimp only [ρ']; congr 1
    conv_lhs => rw [show z = (z.1, fun a => ∑ b, (adFlow G d t a b : ℂ) * rotInv z.2 b) from
      Prod.ext rfl (hinv_id z.2).symm]
    exact hginv z.1 (rotInv z.2) (ρ.state (z.1, rotInv z.2))
  simp_rw [hpt]
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O w (ρ.state w)⟫_ℂ)

/-- **Real-slice reduction:** `YmLongCohDiagDensity` reproduces `YmLongDiagDensity` exactly
when the imaginary-part density factorizes and the state/observable depend only on `(k, Re α_∥)`. -/
theorem ymLongCohDiagDensity_real_slice_reduces_to_A_diag {Nc : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ_real : YmLongDiagDensity Nc H_perp)
    (p_im : (Fin Nc → ℝ) → ℝ)
    (hp_nonneg : ∀ y, 0 ≤ p_im y) (hp_int : Integrable p_im volume) (hp_one : ∫ y, p_im y = 1)
    (O_real : (Fin 3 → ℝ) × (Fin Nc → ℝ) → (H_perp →L[ℂ] H_perp)) :
    ∃ ρ_coh : YmLongCohDiagDensity Nc H_perp,
      (∀ k α, ρ_coh.prob (k, α) = ρ_real.prob (k, fun a => (α a).re) * p_im (fun a => (α a).im)) ∧
      ρ_coh.exp (fun z => O_real (z.1, fun a => (z.2 a).re)) = ρ_real.exp O_real := by
  let e₁ : (Fin Nc → ℂ) ≃ᵐ (Fin Nc → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin Nc =>
      Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  let e₂ : (Fin Nc → ℝ × ℝ) ≃ᵐ ((Fin Nc → ℝ) × (Fin Nc → ℝ)) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin Nc)
  let e₃ : ((Fin 3 → ℝ) × (Fin Nc → ℂ)) ≃ᵐ ((Fin 3 → ℝ) × ((Fin Nc → ℝ) × (Fin Nc → ℝ))) :=
    (MeasurableEquiv.refl (Fin 3 → ℝ)).prodCongr (e₁.trans e₂)
  let e : ((Fin 3 → ℝ) × (Fin Nc → ℂ)) ≃ᵐ (((Fin 3 → ℝ) × (Fin Nc → ℝ)) × (Fin Nc → ℝ)) :=
    e₃.trans MeasurableEquiv.prodAssoc.symm
  have hmp_e₁ : MeasurePreserving e₁ volume volume :=
    volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod
  have hmp_e₂ : MeasurePreserving e₂ volume volume :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin Nc)
  have hmp_e₃ : MeasurePreserving e₃ volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (hmp_e₂.comp hmp_e₁)
  have hmp_e : MeasurePreserving e volume volume :=
    (measurePreserving_prodAssoc.symm).comp hmp_e₃
  have he_val : ∀ z : (Fin 3 → ℝ) × (Fin Nc → ℂ),
      e z = ((z.1, fun a => (z.2 a).re), fun a => (z.2 a).im) := fun _ => rfl
  have hprob_int : Integrable
      (fun z : (Fin 3 → ℝ) × (Fin Nc → ℂ) =>
        ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im)) volume :=
    hmp_e.integrable_comp_of_integrable (ρ_real.prob_integrable.mul_prod hp_int)
  have hprob_one : ∫ z : (Fin 3 → ℝ) × (Fin Nc → ℂ),
      ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im) = 1 := by
    calc ∫ z : (Fin 3 → ℝ) × (Fin Nc → ℂ),
            ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im)
        = ∫ w : ((Fin 3 → ℝ) × (Fin Nc → ℝ)) × (Fin Nc → ℝ),
            ρ_real.prob w.1 * p_im w.2 :=
          hmp_e.integral_comp' (g := fun w => ρ_real.prob w.1 * p_im w.2)
      _ = (∫ z, ρ_real.prob z) * (∫ y, p_im y) := by
          rw [Measure.volume_eq_prod]; exact integral_prod_mul _ _
      _ = 1 := by rw [ρ_real.prob_integral_one, hp_one, mul_one]
  let ρ_coh : YmLongCohDiagDensity Nc H_perp :=
    { prob := fun z => ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im)
      prob_nonneg := fun z => mul_nonneg (ρ_real.prob_nonneg _) (hp_nonneg _)
      prob_integrable := hprob_int
      prob_integral_one := hprob_one
      state := fun z => ρ_real.state (z.1, fun a => (z.2 a).re)
      state_norm := fun z => ρ_real.state_norm _ }
  refine ⟨ρ_coh, fun _ _ => rfl, ?_⟩
  unfold YmLongCohDiagDensity.exp YmLongDiagDensity.exp
  calc ∫ z : (Fin 3 → ℝ) × (Fin Nc → ℂ),
          (ρ_coh.prob z : ℂ) * ⟪ρ_coh.state z, O_real (z.1, fun a => (z.2 a).re) (ρ_coh.state z)⟫_ℂ
      = ∫ w : ((Fin 3 → ℝ) × (Fin Nc → ℝ)) × (Fin Nc → ℝ),
          ((ρ_real.prob w.1 : ℂ) * ⟪ρ_real.state w.1, O_real w.1 (ρ_real.state w.1)⟫_ℂ) *
            (p_im w.2 : ℂ) := by
        have hcomp := hmp_e.integral_comp'
          (g := fun w : ((Fin 3 → ℝ) × (Fin Nc → ℝ)) × (Fin Nc → ℝ) =>
            ((ρ_real.prob w.1 : ℂ) * ⟪ρ_real.state w.1, O_real w.1 (ρ_real.state w.1)⟫_ℂ) *
              (p_im w.2 : ℂ))
        refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans hcomp
        dsimp only [ρ_coh]
        rw [he_val z, Complex.ofReal_mul]; ring
    _ = (∫ z, (ρ_real.prob z : ℂ) * ⟪ρ_real.state z, O_real z (ρ_real.state z)⟫_ℂ) *
          (∫ y, (p_im y : ℂ)) := by
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (μ := volume) (ν := volume)
          (fun z : (Fin 3 → ℝ) × (Fin Nc → ℝ) =>
            (ρ_real.prob z : ℂ) * ⟪ρ_real.state z, O_real z (ρ_real.state z)⟫_ℂ)
          (fun y : Fin Nc → ℝ => (p_im y : ℂ))
    _ = ∫ z, (ρ_real.prob z : ℂ) * ⟪ρ_real.state z, O_real z (ρ_real.state z)⟫_ℂ := by
        have hy : ∫ y, (p_im y : ℂ) = 1 := by
          calc ∫ y, (p_im y : ℂ)
              = Complex.ofRealCLM (∫ y, p_im y) := Complex.ofRealCLM.integral_comp_comm hp_int
            _ = 1 := by rw [hp_one]; simp
        rw [hy, mul_one]

/-! ### Master `SU(3)` and arbitrary-`SU(N)` (`N ≥ 2`) QYM longitudinal gauge-fixing packages -/

/-- **Master `SU(3)` (`Nc = 8`, `L²(ℝ²⁷)`) QYM longitudinal gauge-fixing package.** -/
theorem su3_ym_longitudinal_gauge_fixing_package (g : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    let G := su3GaugeAlgebra
    (∀ A_par : Fin 8 → ℝ, (ymFpMat G g k A_par).det ≠ 0 ∧ IsUnit (ymFpMat G g k A_par)) ∧
    ymMomContOmega G * ymLongBrstGaugeFix G = ymLongBrstGaugeFix G * ymMomContOmega G ∧
    ymMomContOmega G * ymMomContH G g = ymMomContH G g * ymMomContOmega G ∧
    (∀ a : Fin 8,
      ymLongAnnihPoly 8 k a * ymLongCreatPoly 8 k a ≠
        ymLongCreatPoly 8 k a * ymLongAnnihPoly 8 k a) ∧
    (∀ α : Fin 8 → ℂ,
      (∑ a : Fin 8, ∑ b : Fin 8, (ymFpAdMat G g (fun c => (α c).im) a b) ^ 2 <
        vec3NormSq k / 2) →
      (ymCohFpMat G g k α).det ≠ 0 ∧ IsUnit (ymCohFpMat G g k α)) :=
  ⟨fun A_par => ⟨ymFpMat_det_ne_zero su3GaugeAlgebra g hk A_par,
      ymFpMat_isUnit su3GaugeAlgebra g hk A_par⟩,
    ymLongBrstGaugeFix_brst_closed su3GaugeAlgebra,
    ymMomContOmega_comm_H su3GaugeAlgebra g,
    fun a => ymLongAnnih_nonNormal 8 hk a,
    fun α hball => ymCohFpMat_det_ne_zero_of_small_imag su3GaugeAlgebra g hk α hball⟩

/-- **Master arbitrary-`SU(N)` (`N ≥ 2`, `Nc = N² − 1`) QYM longitudinal gauge-fixing package**
(covers `SU(2)`, `SU(3)`, and all higher `SU(N)` uniformly). -/
theorem suN_ym_longitudinal_gauge_fixing_package (N : ℕ) (hN : 2 ≤ N) (g : ℝ)
    {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    let G := suNGaugeAlgebra N hN
    (∀ A_par : Fin (N ^ 2 - 1) → ℝ, (ymFpMat G g k A_par).det ≠ 0 ∧ IsUnit (ymFpMat G g k A_par)) ∧
    ymMomContOmega G * ymLongBrstGaugeFix G = ymLongBrstGaugeFix G * ymMomContOmega G ∧
    ymMomContOmega G * ymMomContH G g = ymMomContH G g * ymMomContOmega G ∧
    (∀ a : Fin (N ^ 2 - 1),
      ymLongAnnihPoly (N ^ 2 - 1) k a * ymLongCreatPoly (N ^ 2 - 1) k a ≠
        ymLongCreatPoly (N ^ 2 - 1) k a * ymLongAnnihPoly (N ^ 2 - 1) k a) ∧
    (∀ α : Fin (N ^ 2 - 1) → ℂ,
      (∑ a : Fin (N ^ 2 - 1), ∑ b : Fin (N ^ 2 - 1),
        (ymFpAdMat G g (fun c => (α c).im) a b) ^ 2 < vec3NormSq k / 2) →
      (ymCohFpMat G g k α).det ≠ 0 ∧ IsUnit (ymCohFpMat G g k α)) :=
  ⟨fun A_par => ⟨ymFpMat_det_ne_zero (suNGaugeAlgebra N hN) g hk A_par,
      ymFpMat_isUnit (suNGaugeAlgebra N hN) g hk A_par⟩,
    ymLongBrstGaugeFix_brst_closed (suNGaugeAlgebra N hN),
    ymMomContOmega_comm_H (suNGaugeAlgebra N hN) g,
    fun a => ymLongAnnih_nonNormal (N ^ 2 - 1) hk a,
    fun α hball => ymCohFpMat_det_ne_zero_of_small_imag (suNGaugeAlgebra N hN) g hk α hball⟩

end

end BookProof.YangMillsLongitudinalBrstDensity
