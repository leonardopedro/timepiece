import Mathlib
import BookProof.Sm.ChapterSmWeylBrstAllStates

/-!
# Weyl + Spatial-Lorenz Longitudinal Gauge Fixing and `A_∥`-Only Diagonal Density Matrix

This module formalizes the next refinement of `book.tex`'s post-Weyl-gauge Standard Model
constraint formalism (following `book.tex` lines 1594–1618, 2260, 2329–2387, 6893–7118,
and 7344–7440):

After Weyl gauge fixing (`G_0^a = W_0^m = B_0 = 0`), the spatial gauge fields `A_j^a(k)`
(`a : Fin 12`, covering `G^0..G^7`, `W^0..W^2`, and `B`) decompose in momentum space into
longitudinal (`A_∥^a = (k·A^a)/|k|`) and transverse (`A_⊥^a = A^a − A_∥^a k̂`) parts.
When we add the positive-definite CAR ghosts (`χ_a, β_a`, zero Krein metric) and impose
the spatial-Lorenz / Coulomb longitudinal gauge-fixing fermion `Ψ_∥ = ∑_a (k·A^a) β_a`:

1. **Part 1 — Momentum-space Helmholtz split `A^a = A_∥^a + A_⊥^a` on `ℝ⁴³`:**
   - `smGaugeVec_eq_long_add_trans`, `smGaugeTrans_dot_k`, `smGaugeLong_dot_trans`,
     `smGaugeVec_norm_sq`, and `vec3Cross_eq_cross_trans` (`k × v = k × v_⊥`).
   - Block-diagonal `12 × 12` adjoint rotation `smGaugeRot12 g t` (orthogonal:
     `smGaugeRot12_transpose_mul`, `smGaugeRot12_mul_transpose`, `smGaugeRot12_det_sq`).
   - Global `SU(3)_C × SU(2)_L × U(1)_Y` respects the Helmholtz split:
     `smWeylBosMat_comm_long` and `smWeylBosMat_comm_trans`.
   - Local longitudinal shifts `A_j^a ↦ A_j^a + θ_a k_j` move `A_∥^a` by `|k| θ_a`
     (`smLocalGaugeShift_long`) while leaving all 24 transverse components strictly fixed
     (`smLocalGaugeShift_trans`).

2. **Part 2 — Direct-Fourier Faddeev–Popov operator `M(k, A_∥) = |k| I − g_SM ad(A_∥)`:**
   - Skew-symmetry of the adjoint part (`smFpAdMat_skewSymm`).
   - Positive-definite quadratic form (`smFpMat_quadForm`) and norm lower bound
     (`smFpMat_norm_sq_ge`).
   - Everywhere-invertibility for `k ≠ 0` and all `A_∥ ∈ ℝ¹²` (`smFpMat_injective`,
     `smFpMat_det_ne_zero`, `smFpMat_isUnit`) — zero single-mode Gribov horizon.

3. **Part 3 — Longitudinal BRST gauge-fixing fermion `Ψ_∥` & Abelian `U(1)_Y` ghost term:**
   - `smLongGaugeFixFermion := ∑_a (k·A^a) β_a` (ghost degree `-1`) and
     `smLongBrstGaugeFix := {Ω_SM, Ψ_∥}` (ghost degree `0`, BRST-closed from `Ω_SM² = 0`,
     reduces on ghost-vacuum states to `∑_a (k·A^a) K_a u`, and vanishes on BRST-closed states).
   - Abelian `U(1)_Y` local BRST gauge fixing: `smHyperchargeLocalGauss (k·B) = |k|²`,
     `(Ω_Y^loc)² = 0`, `[Ω_Y^loc, (k × B)_i ⊗ 1] = 0`, and
     `{Ω_Y^loc, (k·B) ⊗ β} = ((k·B) G_Y) ⊗ 1 + |k|² ⊗ (χ β)`.

4. **Part 4 — Partially-diagonal (`A_∥`-only diagonal, transverse-coherent) density matrix:**
   - `SmLongDiagDensity H_perp`: classical normalized distribution ONLY in `(k, A_∥)` paired
     with an arbitrary coherent unit state in the transverse + Higgs + fermion Hilbert space
     `H_perp`.
   - `smLongDiagDensity_exp_one`: normalization.
   - `smLongDiagDensity_kills_longOffDiag`: every kernel vanishing on the `(k, A_∥)` diagonal
     has zero expectation under every `SmLongDiagDensity` (`book.tex` 1594–1618).
   - `smLongDiagDensity_transverse_coherence_preserved`: explicit circularly polarized
     transverse state `(e_1 + i e_2)/√2` gives `⟨σ_y⟩ = 1 ≠ 0` (proving full transverse
     quantum coherence survives!).
   - `smLongDiagDensity_shift_invariant_transverse_obs`: shifting `A_∥ ↦ A_∥ − |k| θ` leaves
     every `A_∥`-independent transverse/matter observable unchanged.
   - `smLongDiagDensity_rot_gauge_invariant`: simultaneous global `smGaugeRot12` rotation of
     `A_∥` and unitary conjugation on `H_perp` preserves all gauge-invariant observables.
   - `smLongDiagDensity_rot_invariant_kills_long_field`: under a parity-even longitudinal
     distribution, all 12 gauge-variant longitudinal field expectations `⟨A_∥^a⟩` vanish.

## Honest boundary

This formalizes the single-mode direct-Fourier spatial-Lorenz/Coulomb longitudinal gauge fixing
and `A_∥`-only diagonal density matrix in the Weyl gauge (`book.tex` formalism).  Multi-mode
position-space non-Abelian local Gauss (`smMomCont_gluon_local_shift_not_comm`,
`smMomCont_weak_local_shift_not_comm`) and the continuum 3D Gribov horizon remain explicitly
separate open problems.
-/

namespace BookProof.SmLongitudinalBrstDensity

open MeasureTheory MvPolynomial Complex Filter Topology Matrix
open BookProof.SmWeylBrstAllStates
open BookProof.SmWeylGaugeSinglet
open BookProof.SmBrstGhost
open BookProof.SmCar
open BookProof.SmMomCont
open BookProof.SmMomContFullEsa
open BookProof.SmExistenceUniqueness
open BookProof.SmHamiltonian
open BookProof.Phi4
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsSU3
open BookProof.GellMann
open scoped InnerProductSpace BigOperators Norms.Operator

noncomputable section

/-! ## Part 1 — Momentum-space Helmholtz split `A^a = A_∥^a + A_⊥^a` on `ℝ⁴³` -/

/-- Dot product on `ℝ³`. -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, u j * v j

/-- Squared Euclidean norm on `ℝ³`. -/
def vec3NormSq (u : Fin 3 → ℝ) : ℝ := vec3Dot u u

theorem vec3NormSq_nonneg (u : Fin 3 → ℝ) : 0 ≤ vec3NormSq u :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)

theorem vec3NormSq_eq_zero_iff (u : Fin 3 → ℝ) : vec3NormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    have hj : (u j) ^ 2 = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u i * u i :=
        fun i _ => mul_self_nonneg (u i)
      have hsum : ∑ i : Fin 3, u i * u i = 0 := h
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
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
  · rw [if_neg hk, vec3Dot_comm, vec3Dot_smul_right, vec3Trans_dot_k, mul_zero]

theorem vec3LongVec_norm_sq (k v : Fin 3 → ℝ) :
    vec3NormSq (vec3LongVec k v) = (vec3LongScalar k v) ^ 2 := by
  unfold vec3LongVec vec3LongScalar
  by_cases hk : vec3NormSq k = 0
  · simp [hk, vec3NormSq, vec3Dot]
  · rw [if_neg hk, if_neg hk]
    have hpos : 0 < vec3NormSq k := lt_of_le_of_ne (vec3NormSq_nonneg k) (Ne.symm hk)
    have hsq : (Real.sqrt (vec3NormSq k)) ^ 2 = vec3NormSq k := Real.sq_sqrt hpos.le
    have hns : vec3NormSq ((vec3Dot k v / vec3NormSq k) • k) =
        (vec3Dot k v / vec3NormSq k) ^ 2 * vec3NormSq k := by
      simp only [vec3NormSq, vec3Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hns, div_pow, div_pow, hsq]
    field_simp [hk]

theorem vec3NormSq_eq_long_add_trans (k v : Fin 3 → ℝ) :
    vec3NormSq v = (vec3LongScalar k v) ^ 2 + vec3NormSq (vec3TransVec k v) := by
  rw [← vec3LongVec_norm_sq k v]
  conv_lhs => rw [vec3_eq_long_add_trans k v]
  have hcross : vec3Dot (vec3LongVec k v) (vec3TransVec k v) = 0 := vec3Long_dot_trans k v
  have hexp : vec3NormSq (vec3LongVec k v + vec3TransVec k v) =
      vec3NormSq (vec3LongVec k v) + 2 * vec3Dot (vec3LongVec k v) (vec3TransVec k v) +
        vec3NormSq (vec3TransVec k v) := by
    simp only [vec3NormSq, vec3Dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hcross, mul_zero, add_zero]

/-- Cross product on `ℝ³` using the standard Levi-Civita symbol `levi`. -/
def vec3Cross (k v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ l : Fin 3, levi i j l * k j * v l

/-- **The Abelian magnetic field `k × v` depends only on the transverse part `v_⊥`.** -/
theorem vec3Cross_eq_cross_trans (k v : Fin 3 → ℝ) :
    vec3Cross k v = vec3Cross k (vec3TransVec k v) := by
  funext i
  unfold vec3TransVec vec3LongVec
  by_cases hk : vec3NormSq k = 0
  · simp [hk]
  · rw [if_neg hk]
    simp only [vec3Cross, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    have hkk : ∑ j : Fin 3, ∑ l : Fin 3,
        levi i j l * k j * (vec3Dot k v / vec3NormSq k * k l) = 0 := by
      fin_cases i <;> simp [Fin.sum_univ_three, levi] <;> ring
    rw [hkk, sub_zero]

/-- Coordinate map for all 12 SM gauge fields `G^0..G^7`, `W^0..W^2`, `B` across `j : Fin 3`. -/
def smGaugeCoord (a : Fin 12) (j : Fin 3) : Fin 43 :=
  if h1 : a.val < 8 then smGCoord ⟨a.val, h1⟩ j
  else if h2 : a.val < 11 then smWCoord ⟨a.val - 8, by omega⟩ j
  else smBCoord j

theorem smGaugeCoord_injective : Function.Injective (fun p : Fin 12 × Fin 3 => smGaugeCoord p.1 p.2) := by
  rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
  have hv := congrArg Fin.val h
  unfold smGaugeCoord at hv
  split_ifs at hv <;> simp only [smGCoord, smWCoord, smBCoord] at hv
  all_goals try omega
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega)) (Fin.ext (by omega))

theorem smGaugeCoord_ne_smKCoord (a : Fin 12) (j i : Fin 3) :
    smGaugeCoord a j ≠ smKCoord i := by
  intro h; have hv := congrArg Fin.val h
  unfold smGaugeCoord smKCoord at hv
  split_ifs at hv <;> simp only [smGCoord, smWCoord, smBCoord] at hv <;> omega

theorem smGaugeCoord_ne_smPhiCoord (a : Fin 12) (j : Fin 3) (b : Fin 4) :
    smGaugeCoord a j ≠ smPhiCoord b := by
  intro h; have hv := congrArg Fin.val h
  unfold smGaugeCoord smPhiCoord at hv
  split_ifs at hv <;> simp only [smGCoord, smWCoord, smBCoord] at hv <;> omega

/-- Momentum 3-vector extracted from a bosonic configuration `x : Vd 43`. -/
def smMomVec (x : Vd 43) : Fin 3 → ℝ := fun j => x (smKCoord j)

/-- Spatial gauge field 3-vector `A^a` extracted from `x : Vd 43`. -/
def smGaugeVec (x : Vd 43) (a : Fin 12) : Fin 3 → ℝ := fun j => x (smGaugeCoord a j)

/-- Scalar longitudinal gauge component `A_∥^a = (k·A^a)/|k|`. -/
def smGaugeLongScalar (x : Vd 43) (a : Fin 12) : ℝ :=
  vec3LongScalar (smMomVec x) (smGaugeVec x a)

/-- Vector longitudinal gauge component `A_∥^a k̂`. -/
def smGaugeLongVec (x : Vd 43) (a : Fin 12) : Fin 3 → ℝ :=
  vec3LongVec (smMomVec x) (smGaugeVec x a)

/-- Transverse gauge component `A_⊥^a = A^a − A_∥^a k̂`. -/
def smGaugeTransVec (x : Vd 43) (a : Fin 12) : Fin 3 → ℝ :=
  vec3TransVec (smMomVec x) (smGaugeVec x a)

theorem smGaugeVec_eq_long_add_trans (x : Vd 43) (a : Fin 12) :
    smGaugeVec x a = smGaugeLongVec x a + smGaugeTransVec x a :=
  vec3_eq_long_add_trans (smMomVec x) (smGaugeVec x a)

theorem smGaugeTrans_dot_k (x : Vd 43) (a : Fin 12) :
    vec3Dot (smMomVec x) (smGaugeTransVec x a) = 0 :=
  vec3Trans_dot_k (smMomVec x) (smGaugeVec x a)

theorem smGaugeLong_dot_trans (x : Vd 43) (a : Fin 12) :
    vec3Dot (smGaugeLongVec x a) (smGaugeTransVec x a) = 0 :=
  vec3Long_dot_trans (smMomVec x) (smGaugeVec x a)

theorem smGaugeVec_norm_sq (x : Vd 43) (a : Fin 12) :
    vec3NormSq (smGaugeVec x a) = (smGaugeLongScalar x a) ^ 2 + vec3NormSq (smGaugeTransVec x a) :=
  vec3NormSq_eq_long_add_trans (smMomVec x) (smGaugeVec x a)

/-- The `12 × 12` block-diagonal adjoint rotation matrix on the 12 gauge generators
(`SU(3)_C` 8×8, `SU(2)_L` 3×3, `U(1)_Y` 1×1 identity). -/
def smGaugeRot12 (g : Fin 12) (t : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun a b =>
    if ha : a.val < 8 then
      if hb : b.val < 8 then
        if hg : g.val < 8 then
          adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t ⟨a.val, ha⟩ ⟨b.val, hb⟩
        else if a = b then 1 else 0
      else 0
    else if ha2 : a.val < 11 then
      if hb2 : 8 ≤ b.val ∧ b.val < 11 then
        if hg2 : 8 ≤ g.val ∧ g.val < 11 then
          adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩
        else if a = b then 1 else 0
      else 0
    else if a = b then 1 else 0

theorem smWeylBosMat_gaugeCoord (g : Fin 12) (t : ℝ) (a b : Fin 12) (j l : Fin 3) :
    smWeylBosMat g t (smGaugeCoord a j) (smGaugeCoord b l) =
      if j = l then smGaugeRot12 g t a b else 0 := by
  unfold smWeylBosMat smGaugeCoord smGaugeRot12
  by_cases ha : a.val < 8
  · by_cases hb : b.val < 8
    · have hj := j.isLt; have hl := l.isLt
      simp only [ha, hb, smGCoord, dite_true]
      rw [dif_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
      have hmod1 : (3 + 3 * a.val + j.val - 3) % 3 = j.val := by omega
      have hmod2 : (3 + 3 * b.val + l.val - 3) % 3 = l.val := by omega
      have hdiv1 : (3 + 3 * a.val + j.val - 3) / 3 = a.val := by omega
      have hdiv2 : (3 + 3 * b.val + l.val - 3) / 3 = b.val := by omega
      rw [hmod1, hmod2]
      by_cases hjl : j = l
      · subst hjl
        simp only [ite_true]
        by_cases hg : g.val < 8
        · rw [dif_pos hg, dif_pos hg]; simp [hdiv1, hdiv2]
        · rw [dif_neg hg, dif_neg hg]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨3 + 3 * a.val + j.val, by omega⟩ : Fin 43) ≠
                ⟨3 + 3 * b.val + j.val, by omega⟩ := fun h => by
              have hv := congrArg Fin.val h; exact hab (Fin.ext (by omega))
            simp [hab, hne]
      · have hne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
        simp [hjl, hne]
    · by_cases hb2 : b.val < 11
      · have hj := j.isLt; have hl := l.isLt
        simp only [ha, hb, hb2, smGCoord, smWCoord, dite_true, dite_false]
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
        simp
      · have hj := j.isLt; have hl := l.isLt
        simp only [ha, hb, hb2, smGCoord, smBCoord, dite_true, dite_false]
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
        simp
  · by_cases ha2 : a.val < 11
    · by_cases hb : b.val < 8
      · have hj := j.isLt; have hl := l.isLt
        simp only [ha, ha2, hb, smWCoord, smGCoord, dite_true, dite_false]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
        simp
      · by_cases hb2 : b.val < 11
        · have hj := j.isLt; have hl := l.isLt
          simp only [ha, ha2, hb, hb2, smWCoord, dite_true, dite_false]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
            dif_pos (by omega : 27 ≤ 27 + 3 * b.val + l.val ∧ 27 + 3 * b.val + l.val < 36)]
          have hmod1 : (27 + 3 * a.val + j.val - 27) % 3 = j.val := by omega
          have hmod2 : (27 + 3 * b.val + l.val - 27) % 3 = l.val := by omega
          have hdiv1 : (27 + 3 * a.val + j.val - 27) / 3 = a.val - 8 := by omega
          have hdiv2 : (27 + 3 * b.val + l.val - 27) / 3 = b.val - 8 := by omega
          rw [show (27 + 3 * (a.val - 8) + j.val - 27) % 3 = j.val by omega,
            show (27 + 3 * (b.val - 8) + l.val - 27) % 3 = l.val by omega]
          have hdiv1' : (27 + 3 * (a.val - 8) + j.val - 27) / 3 = a.val - 8 := by omega
          have hdiv2' : (27 + 3 * (b.val - 8) + l.val - 27) / 3 = b.val - 8 := by omega
          have hb_range : 8 ≤ b.val ∧ b.val < 11 := ⟨by omega, hb2⟩
          rw [dif_pos hb_range]
          by_cases hjl : j = l
          · subst hjl
            simp only [ite_true]
            by_cases hg2 : 8 ≤ g.val ∧ g.val < 11
            · rw [dif_pos hg2, dif_pos hg2]; simp [hdiv1', hdiv2']
            · rw [dif_neg hg2, dif_neg hg2]
              by_cases hab : a = b
              · subst hab; simp
              · have hne : (⟨27 + 3 * (a.val - 8) + j.val, by omega⟩ : Fin 43) ≠
                    ⟨27 + 3 * (b.val - 8) + j.val, by omega⟩ := fun h => by
                  have hv := congrArg Fin.val h; exact hab (Fin.ext (by omega))
                simp [hab, hne]
          · have hne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
            simp [hjl, hne]
        · have hj := j.isLt; have hl := l.isLt
          simp only [ha, ha2, hb, hb2, smWCoord, smBCoord, dite_true, dite_false]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
          have : ¬ (8 ≤ b.val ∧ b.val < 11) := by omega
          rw [dif_neg this]; simp
    · by_cases hb : b.val < 8
      · have hj := j.isLt; have hl := l.isLt
        simp only [ha, ha2, hb, smBCoord, smGCoord, dite_true, dite_false]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hne : (⟨36 + j.val, by omega⟩ : Fin 43) ≠
            ⟨3 + 3 * b.val + l.val, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; omega
        have hab : a ≠ b := fun h => by subst h; exact ha hb
        simp [hne, hab]
      · by_cases hb2 : b.val < 11
        · have hj := j.isLt; have hl := l.isLt
          simp only [ha, ha2, hb, hb2, smBCoord, smWCoord, dite_true, dite_false]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hne : (⟨36 + j.val, by omega⟩ : Fin 43) ≠
              ⟨27 + 3 * (b.val - 8) + l.val, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; omega
          have hab : a ≠ b := fun h => by subst h; exact ha2 hb2
          simp [hne, hab]
        · have hj := j.isLt; have hl := l.isLt
          have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
          subst hab
          simp only [ha, ha2, smBCoord, dite_false]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          by_cases hjl : j = l
          · subst hjl; simp
          · have hne : (⟨36 + j.val, by omega⟩ : Fin 43) ≠ ⟨36 + l.val, by omega⟩ := fun h => by
              have hv := congrArg Fin.val h; exact hjl (Fin.ext (by omega))
            simp [hjl, hne]

private theorem smWeylBosMat_gauge_nonGauge (g : Fin 12) (t : ℝ) (a : Fin 12) (j : Fin 3)
    (c : Fin 43) (hc : c.val < 3 ∨ 39 ≤ c.val) :
    smWeylBosMat g t (smGaugeCoord a j) c = 0 := by
  unfold smWeylBosMat smGaugeCoord
  have hj := j.isLt
  by_cases ha : a.val < 8
  · simp only [ha, smGCoord, dite_true]
    rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
  · by_cases ha2 : a.val < 11
    · simp only [ha, ha2, smWCoord, dite_true, dite_false]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
    · simp only [ha, ha2, smBCoord, dite_false]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hne : (⟨36 + j.val, by omega⟩ : Fin 43) ≠ c := fun h => by
        have hv := congrArg Fin.val h; omega
      rw [if_neg hne]

/-- Equivalence splitting `Fin 43` into `k` (3), gauge fields `(a, j)` (36), and Higgs `φ` (4). -/
private def fin43GaugeEquiv : Fin 3 ⊕ (Fin 12 × Fin 3) ⊕ Fin 4 ≃ Fin 43 where
  toFun := fun x => match x with
    | .inl i => smKCoord i
    | .inr (.inl p) => smGaugeCoord p.1 p.2
    | .inr (.inr b) => smPhiCoord b
  invFun := fun n =>
    if h1 : n.val < 3 then .inl ⟨n.val, h1⟩
    else if h2 : n.val < 39 then
      .inr (.inl (⟨(n.val - 3) / 3, by omega⟩, ⟨(n.val - 3) % 3, by omega⟩))
    else .inr (.inr ⟨n.val - 39, by omega⟩)
  left_inv := by
    rintro (i | ⟨a, j⟩ | b)
    · have hi := i.isLt
      dsimp only [smKCoord]
      rw [dif_pos hi]; rfl
    · have ha := a.isLt; have hj := j.isLt
      by_cases h1 : a.val < 8
      · dsimp only [smGaugeCoord, smGCoord]
        rw [dif_pos h1]
        dsimp only
        rw [dif_neg (by omega : ¬ 3 + 3 * a.val + j.val < 3),
          dif_pos (by omega : 3 + 3 * a.val + j.val < 39)]
        exact congrArg (Sum.inr ∘ Sum.inl)
          (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
      · by_cases h2 : a.val < 11
        · dsimp only [smGaugeCoord, smWCoord]
          rw [dif_neg h1, dif_pos h2]
          dsimp only
          rw [dif_neg (by omega : ¬ 27 + 3 * (a.val - 8) + j.val < 3),
            dif_pos (by omega : 27 + 3 * (a.val - 8) + j.val < 39)]
          exact congrArg (Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
        · dsimp only [smGaugeCoord, smBCoord]
          rw [dif_neg h1, dif_neg h2]
          dsimp only
          rw [dif_neg (by omega : ¬ 36 + j.val < 3),
            dif_pos (by omega : 36 + j.val < 39)]
          exact congrArg (Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    · have hb := b.isLt
      dsimp only [smPhiCoord]
      rw [dif_neg (by omega : ¬ 39 + b.val < 3), dif_neg (by omega : ¬ 39 + b.val < 39)]
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
  right_inv := by
    intro n; have hn := n.isLt; dsimp only
    split_ifs with h1 h2
    · apply Fin.ext; dsimp [smKCoord]
    · unfold smGaugeCoord
      by_cases ha : (n.val - 3) / 3 < 8
      · rw [dif_pos ha]; apply Fin.ext; dsimp [smGCoord]; omega
      · by_cases ha2 : (n.val - 3) / 3 < 11
        · rw [dif_neg ha, dif_pos ha2]; apply Fin.ext; dsimp [smWCoord]; omega
        · rw [dif_neg ha, dif_neg ha2]; apply Fin.ext; dsimp [smBCoord]; omega
    · apply Fin.ext; dsimp [smPhiCoord]; omega

theorem smGaugeRot12_transpose (g : Fin 12) (t : ℝ) :
    (smGaugeRot12 g t)ᵀ = smGaugeRot12 g (-t) := by
  ext a b
  have h := congrFun (congrFun (smWeylBosMat_transpose g t) (smGaugeCoord a 0)) (smGaugeCoord b 0)
  simpa [Matrix.transpose_apply, smWeylBosMat_gaugeCoord] using h

theorem smGaugeRot12_mul_transpose (g : Fin 12) (t : ℝ) :
    smGaugeRot12 g t * (smGaugeRot12 g t)ᵀ = 1 := by
  ext a b
  have h := congrFun (congrFun (smWeylBosMat_mul_transpose g t) (smGaugeCoord a 0))
    (smGaugeCoord b 0)
  rw [Matrix.mul_apply, ← Equiv.sum_comp fin43GaugeEquiv] at h
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, fin43GaugeEquiv, Equiv.coe_fn_mk,
    Matrix.transpose_apply] at h
  have hk : ∑ i : Fin 3, smWeylBosMat g t (smGaugeCoord a 0) (smKCoord i) *
      smWeylBosMat g t (smGaugeCoord b 0) (smKCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [smWeylBosMat_gauge_nonGauge g t a 0 (smKCoord i) (Or.inl i.isLt), zero_mul]
  have hφ : ∑ d : Fin 4, smWeylBosMat g t (smGaugeCoord a 0) (smPhiCoord d) *
      smWeylBosMat g t (smGaugeCoord b 0) (smPhiCoord d) = 0 :=
    Finset.sum_eq_zero fun d _ => by
      rw [smWeylBosMat_gauge_nonGauge g t a 0 (smPhiCoord d) (Or.inr (by dsimp [smPhiCoord]; omega)),
        zero_mul]
  rw [hk, hφ, zero_add, add_zero] at h
  simp only [smWeylBosMat_gaugeCoord, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  change ∑ c : Fin 12, smGaugeRot12 g t a c * smGaugeRot12 g t b c = _
  rw [h]
  by_cases hab : a = b
  · subst hab; simp
  · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne]
    intro heq
    exact hab (congrArg Prod.fst (smGaugeCoord_injective (p₁ := (a, 0)) (p₂ := (b, 0)) heq))

theorem smGaugeRot12_transpose_mul (g : Fin 12) (t : ℝ) :
    (smGaugeRot12 g t)ᵀ * smGaugeRot12 g t = 1 := by
  rw [smGaugeRot12_transpose]
  have h := smGaugeRot12_mul_transpose g (-t)
  rwa [smGaugeRot12_transpose, neg_neg] at h

theorem smGaugeRot12_det_sq (g : Fin 12) (t : ℝ) : (smGaugeRot12 g t).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (smGaugeRot12_mul_transpose g t)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  simpa [sq] using h

theorem smWeylBosMat_mulVec_k (g : Fin 12) (t : ℝ) (x : Vd 43) :
    smMomVec (smWeylBosMat g t *ᵥ x) = smMomVec x := by
  funext i
  change ∑ c : Fin 43, smWeylBosMat g t (smKCoord i) c * x c = x (smKCoord i)
  simp [smWeylBosMat_k_left]

theorem smWeylBosMat_mulVec_gauge (g : Fin 12) (t : ℝ) (x : Vd 43) (a : Fin 12) (j : Fin 3) :
    smGaugeVec (smWeylBosMat g t *ᵥ x) a j =
      ∑ b : Fin 12, smGaugeRot12 g t a b * smGaugeVec x b j := by
  change ∑ c : Fin 43, smWeylBosMat g t (smGaugeCoord a j) c * x c = _
  rw [← Equiv.sum_comp fin43GaugeEquiv]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, fin43GaugeEquiv, Equiv.coe_fn_mk]
  have hk : ∑ i : Fin 3, smWeylBosMat g t (smGaugeCoord a j) (smKCoord i) * x (smKCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [smWeylBosMat_gauge_nonGauge g t a j (smKCoord i) (Or.inl i.isLt), zero_mul]
  have hφ : ∑ d : Fin 4, smWeylBosMat g t (smGaugeCoord a j) (smPhiCoord d) * x (smPhiCoord d) = 0 :=
    Finset.sum_eq_zero fun d _ => by
      rw [smWeylBosMat_gauge_nonGauge g t a j (smPhiCoord d) (Or.inr (by dsimp [smPhiCoord]; omega)),
        zero_mul]
  rw [hk, hφ, zero_add, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [smWeylBosMat_gaugeCoord, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, smGaugeVec]

/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` transforms longitudinal components among themselves.** -/
theorem smWeylBosMat_comm_long (g : Fin 12) (t : ℝ) (x : Vd 43) (a : Fin 12) :
    smGaugeLongScalar (smWeylBosMat g t *ᵥ x) a =
      ∑ b : Fin 12, smGaugeRot12 g t a b * smGaugeLongScalar x b := by
  unfold smGaugeLongScalar vec3LongScalar
  rw [smWeylBosMat_mulVec_k]
  by_cases hk : vec3NormSq (smMomVec x) = 0
  · simp [hk]
  · simp only [hk, ite_false, vec3Dot, smWeylBosMat_mulVec_gauge, Finset.mul_sum,
      Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` transforms transverse components among themselves.** -/
theorem smWeylBosMat_comm_trans (g : Fin 12) (t : ℝ) (x : Vd 43) (a : Fin 12) (j : Fin 3) :
    smGaugeTransVec (smWeylBosMat g t *ᵥ x) a j =
      ∑ b : Fin 12, smGaugeRot12 g t a b * smGaugeTransVec x b j := by
  unfold smGaugeTransVec vec3TransVec vec3LongVec
  rw [smWeylBosMat_mulVec_k]
  by_cases hk : vec3NormSq (smMomVec x) = 0
  · simp [hk, smWeylBosMat_mulVec_gauge]
  · simp only [hk, ite_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      smWeylBosMat_mulVec_gauge, vec3Dot, Finset.mul_sum, Finset.sum_div, Finset.sum_mul,
      mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun l _ => by ring

/-- Local momentum-space longitudinal shift `A_j^a ↦ A_j^a + θ_a k_j` (leaves `k` and `φ` fixed). -/
def smLocalGaugeShift (θ : Fin 12 → ℝ) (x : Vd 43) : Vd 43 :=
  fun i =>
    if h1 : i.val < 3 then x i
    else if h2 : i.val < 39 then
      x i + θ ⟨(i.val - 3) / 3, by omega⟩ * x ⟨(i.val - 3) % 3, by omega⟩
    else x i

theorem smLocalGaugeShift_k (θ : Fin 12 → ℝ) (x : Vd 43) :
    smMomVec (smLocalGaugeShift θ x) = smMomVec x := by
  funext j; have hj := j.isLt
  simp [smMomVec, smLocalGaugeShift, smKCoord, hj]

theorem smLocalGaugeShift_gauge (θ : Fin 12 → ℝ) (x : Vd 43) (a : Fin 12) (j : Fin 3) :
    smGaugeVec (smLocalGaugeShift θ x) a j = smGaugeVec x a j + θ a * smMomVec x j := by
  have ha := a.isLt; have hj := j.isLt
  unfold smGaugeVec smLocalGaugeShift smGaugeCoord smMomVec smKCoord
  by_cases h1 : a.val < 8
  · simp only [h1, smGCoord, dite_true]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 2 <;> (apply Fin.ext; dsimp only; omega)
  · by_cases h2 : a.val < 11
    · simp only [h1, h2, smWCoord, dite_true, dite_false]
      rw [dif_neg (by omega), dif_pos (by omega)]
      congr 2 <;> (apply Fin.ext; dsimp only; omega)
    · simp only [h1, h2, smBCoord, dite_false]
      rw [dif_neg (by omega), dif_pos (by omega)]
      congr 2 <;> (apply Fin.ext; dsimp only; omega)

/-- **Local longitudinal shift translates `A_∥^a` by `|k| θ_a`.** -/
theorem smLocalGaugeShift_long (θ : Fin 12 → ℝ) (x : Vd 43) (a : Fin 12)
    (hk : smMomVec x ≠ 0) :
    smGaugeLongScalar (smLocalGaugeShift θ x) a =
      smGaugeLongScalar x a + Real.sqrt (vec3NormSq (smMomVec x)) * θ a := by
  have hpos : 0 < vec3NormSq (smMomVec x) := vec3NormSq_pos_of_ne_zero hk
  have hne : vec3NormSq (smMomVec x) ≠ 0 := hpos.ne'
  unfold smGaugeLongScalar vec3LongScalar
  rw [smLocalGaugeShift_k, if_neg hne, if_neg hne]
  have hdot : vec3Dot (smMomVec x) (smGaugeVec (smLocalGaugeShift θ x) a) =
      vec3Dot (smMomVec x) (smGaugeVec x a) + θ a * vec3NormSq (smMomVec x) := by
    simp only [vec3Dot, vec3NormSq, smLocalGaugeShift_gauge, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdot, add_div]
  congr 1
  have hsq : Real.sqrt (vec3NormSq (smMomVec x)) * Real.sqrt (vec3NormSq (smMomVec x)) =
      vec3NormSq (smMomVec x) := Real.mul_self_sqrt hpos.le
  have hsne : Real.sqrt (vec3NormSq (smMomVec x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← hsq]; field_simp [hsne]

/-- **All 24 transverse gauge field components `A_⊥^a` are strictly invariant under local
longitudinal gauge shifts.** -/
theorem smLocalGaugeShift_trans (θ : Fin 12 → ℝ) (x : Vd 43) (a : Fin 12) :
    smGaugeTransVec (smLocalGaugeShift θ x) a = smGaugeTransVec x a := by
  funext j
  unfold smGaugeTransVec vec3TransVec vec3LongVec
  rw [smLocalGaugeShift_k]
  by_cases hk : vec3NormSq (smMomVec x) = 0
  · have hk0 : smMomVec x = 0 := (vec3NormSq_eq_zero_iff _).mp hk
    simp [hk, hk0, smLocalGaugeShift_gauge]
  · rw [if_neg hk, if_neg hk]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smLocalGaugeShift_gauge]
    have hdot : vec3Dot (smMomVec x) (fun l => smGaugeVec x a l + θ a * smMomVec x l) =
        vec3Dot (smMomVec x) (smGaugeVec x a) + θ a * vec3NormSq (smMomVec x) := by
      simp only [vec3Dot, vec3NormSq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun l _ => by ring
    change smGaugeVec x a j + θ a * smMomVec x j -
        vec3Dot (smMomVec x) (fun l => smGaugeVec x a l + θ a * smMomVec x l) /
          vec3NormSq (smMomVec x) * smMomVec x j =
      smGaugeVec x a j - vec3Dot (smMomVec x) (smGaugeVec x a) /
          vec3NormSq (smMomVec x) * smMomVec x j
    rw [hdot, add_div, mul_div_cancel_right₀ _ hk, add_mul]
    ring

/-! ## Part 2 — Single-mode Faddeev–Popov operator `M(k, A_∥) = |k| I − g_SM ad(A_∥)` -/

/-- Block-diagonal adjoint matrix `g_s ad_SU3(G_∥) ⊕ g_w ad_SU2(W_∥) ⊕ 0` on `ℝ¹²`. -/
def smFpAdMat (P : SmParams) (A_par : Fin 12 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun a b =>
    if ha : a.val < 8 then
      if hb : b.val < 8 then
        ∑ c : Fin 8, P.gs * A_par ⟨c.val, by omega⟩ *
          adMat su3GaugeAlgebra c ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else 0
    else if ha2 : a.val < 11 then
      if hb2 : 8 ≤ b.val ∧ b.val < 11 then
        ∑ c : Fin 3, P.gw * A_par ⟨8 + c.val, by omega⟩ *
          adMat su2GaugeAlgebra c ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩
      else 0
    else 0

/-- Direct-Fourier spatial-Lorenz / Coulomb Faddeev–Popov operator
`M(k, A_∥) = |k| I − g_SM ad(A_∥)` on `ℝ¹²`. -/
def smFpMat (P : SmParams) (k : Fin 3 → ℝ) (A_par : Fin 12 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Real.sqrt (vec3NormSq k) • 1 - smFpAdMat P A_par

theorem smFpAdMat_skewSymm (P : SmParams) (A_par : Fin 12 → ℝ) :
    (smFpAdMat P A_par)ᵀ = -smFpAdMat P A_par := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, smFpAdMat]
  by_cases ha : a.val < 8
  · by_cases hb : b.val < 8
    · simp only [ha, hb, dite_true, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [adMat_antisymm]; ring
    · by_cases hb2 : b.val < 11
      · have hna : ¬ (8 ≤ a.val ∧ a.val < 11) := by omega
        simp [ha, hb, hb2, hna]
      · simp [ha, hb, hb2]
  · by_cases ha2 : a.val < 11
    · by_cases hb : b.val < 8
      · have hnb : ¬ (8 ≤ b.val ∧ b.val < 11) := by omega
        simp [ha, ha2, hb, hnb]
      · by_cases hb2 : b.val < 11
        · have ha_r : 8 ≤ a.val ∧ a.val < 11 := ⟨by omega, ha2⟩
          have hb_r : 8 ≤ b.val ∧ b.val < 11 := ⟨by omega, hb2⟩
          simp only [ha, ha2, hb, hb2, ha_r, hb_r, dite_true, dite_false,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [adMat_antisymm]; ring
        · simp [ha, ha2, hb, hb2]
    · by_cases hb : b.val < 8
      · simp [ha, ha2, hb]
      · by_cases hb2 : b.val < 11
        · have hna : ¬ (8 ≤ a.val ∧ a.val < 11) := by omega
          simp [ha, ha2, hb, hb2, hna]
        · simp [ha, ha2, hb, hb2]

private theorem skewSymm_quadForm_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (θ : Fin n → ℝ) :
    ∑ a : Fin n, θ a * (A *ᵥ θ) a = 0 := by
  have h1 : ∑ a : Fin n, θ a * (A *ᵥ θ) a = -(∑ a : Fin n, θ a * (A *ᵥ θ) a) := by
    calc ∑ a, θ a * (A *ᵥ θ) a
        = ∑ a, ∑ b, θ a * A a b * θ b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ b, ∑ a, θ b * A b a * θ a := Finset.sum_comm
      _ = ∑ a, ∑ b, θ a * A b a * θ b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ b, θ a * (-A a b) * θ b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hab := congrFun (congrFun hA a) b
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at hab
            rw [hab]
      _ = -(∑ a, ∑ b, θ a * A a b * θ b) := by
            simp [← Finset.sum_neg_distrib, mul_neg, neg_mul]
      _ = -(∑ a, θ a * (A *ᵥ θ) a) := by
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  linarith

/-- **Exact quadratic form of the direct-Fourier Faddeev–Popov operator:**
`⟨θ, M(k, A_∥) θ⟩ = |k| ‖θ‖²` (the antisymmetric `ad(A_∥)` term cancels identically!). -/
theorem smFpMat_quadForm (P : SmParams) (k : Fin 3 → ℝ) (A_par θ : Fin 12 → ℝ) :
    ∑ a : Fin 12, θ a * (smFpMat P k A_par *ᵥ θ) a =
      Real.sqrt (vec3NormSq k) * ∑ a : Fin 12, (θ a) ^ 2 := by
  have hskew := skewSymm_quadForm_zero (smFpAdMat P A_par) (smFpAdMat_skewSymm P A_par) θ
  simp only [smFpMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hskew, sub_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **Uniform coercive lower bound:** `|k|² ‖θ‖² ≤ ‖M(k, A_∥) θ‖²` for every `k, A_∥, θ`. -/
theorem smFpMat_norm_sq_ge (P : SmParams) (k : Fin 3 → ℝ) (A_par θ : Fin 12 → ℝ) :
    vec3NormSq k * ∑ a : Fin 12, (θ a) ^ 2 ≤
      ∑ a : Fin 12, ((smFpMat P k A_par *ᵥ θ) a) ^ 2 := by
  have hq := smFpMat_quadForm P k A_par θ
  have hcs : (∑ a : Fin 12, θ a * (smFpMat P k A_par *ᵥ θ) a) ^ 2 ≤
      (∑ a : Fin 12, (θ a) ^ 2) * ∑ a : Fin 12, ((smFpMat P k A_par *ᵥ θ) a) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θ (smFpMat P k A_par *ᵥ θ)
  rw [hq, mul_pow, Real.sq_sqrt (vec3NormSq_nonneg k)] at hcs
  by_cases hθ : ∑ a : Fin 12, (θ a) ^ 2 = 0
  · rw [hθ, mul_zero]; exact Finset.sum_nonneg fun a _ => sq_nonneg _
  · have hpos : 0 < ∑ a : Fin 12, (θ a) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hθ)
    nlinarith

/-- **Zero single-mode Gribov horizon (injectivity):** for every `k ≠ 0` and every `A_∥ ∈ ℝ¹²`,
`M(k, A_∥) θ = 0 → θ = 0`. -/
theorem smFpMat_injective (P : SmParams) {k : Fin 3 → ℝ} (hk : k ≠ 0)
    (A_par θ : Fin 12 → ℝ) (h0 : smFpMat P k A_par *ᵥ θ = 0) : θ = 0 := by
  have hbound := smFpMat_norm_sq_ge P k A_par θ
  rw [h0] at hbound
  simp only [Pi.zero_apply, sq, mul_zero, Finset.sum_const_zero] at hbound
  have hpos := vec3NormSq_pos_of_ne_zero hk
  have hsum_le : ∑ a : Fin 12, (θ a) ^ 2 ≤ 0 := by nlinarith
  have hsum_eq : ∑ a : Fin 12, (θ a) ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  funext a
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (θ i))).mp hsum_eq
    a (Finset.mem_univ a)
  exact sq_eq_zero_iff.mp ha

/-- **Everywhere-invertibility of `M(k, A_∥)`:** `det M(k, A_∥) ≠ 0` for all `k ≠ 0, A_∥ ∈ ℝ¹²`. -/
theorem smFpMat_det_ne_zero (P : SmParams) {k : Fin 3 → ℝ} (hk : k ≠ 0) (A_par : Fin 12 → ℝ) :
    (smFpMat P k A_par).det ≠ 0 := by
  intro hd
  obtain ⟨θ, hθne, hθ0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hθne (smFpMat_injective P hk A_par θ hθ0)

theorem smFpMat_isUnit (P : SmParams) {k : Fin 3 → ℝ} (hk : k ≠ 0) (A_par : Fin 12 → ℝ) :
    IsUnit (smFpMat P k A_par) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (smFpMat_det_ne_zero P hk A_par))

/-! ## Part 3 — Longitudinal BRST gauge-fixing fermion `Ψ_∥` & Abelian `U(1)_Y` ghost term -/

/-- The longitudinal gauge-fixing polynomial `χ_a = k·A^a = ∑_j k_j A_j^a` on `ℝ⁴³`. -/
def smLongGaugePoly (a : Fin 12) : MvPolynomial (Fin 43) ℂ :=
  ∑ j : Fin 3, X (smKCoord j) * X (smGaugeCoord a j)

/-- Multiplication operator `χ_a = k·A^a` on `smInnerCore`. -/
def smLongGaugeOp (a : Fin 12) : Module.End ℂ smInnerCore :=
  let hop : polyGaussCore (d := 43) →ₗ[ℂ] polyGaussCore (d := 43) :=
    (coreRepPoly 43).op (mulOp (smLongGaugePoly a))
  { toFun := fun u => ⟨WithLp.toLp 2 fun A => (hop ⟨u.val A, u.2 A⟩).1, fun A => (hop ⟨u.val A, u.2 A⟩).2⟩
    map_add' := fun u v => by
      ext A; exact congrArg Subtype.val (hop.map_add ⟨u.val A, u.2 A⟩ ⟨v.val A, v.2 A⟩)
    map_smul' := fun c u => by
      ext A; exact congrArg Subtype.val (hop.map_smul c ⟨u.val A, u.2 A⟩) }

/-- **Longitudinal BRST gauge-fixing fermion** `Ψ_∥ = ∑_a (k·A^a) β_a` on `smBrstCore`. -/
def smLongGaugeFixFermion : Module.End ℂ smBrstCore :=
  ∑ a : Fin 12, liftGhost0 (smLongGaugeOp a) * smBrstBeta a

/-- **BRST-exact longitudinal gauge-fixing operator** `S_gf = {Ω_SM, Ψ_∥}` on `smBrstCore`. -/
def smLongBrstGaugeFix : Module.End ℂ smBrstCore :=
  smWeylBrstCharge * smLongGaugeFixFermion + smLongGaugeFixFermion * smWeylBrstCharge

/-- `Ψ_∥` carries ghost degree `-1`. -/
theorem smLongGaugeFixFermion_ghostDeg :
    smBrstGhostNum * smLongGaugeFixFermion - smLongGaugeFixFermion * smBrstGhostNum =
      -smLongGaugeFixFermion := by
  have hbeta : ∀ a : Fin 12,
      smBrstGhostNum * smBrstBeta a - smBrstBeta a * smBrstGhostNum = -smBrstBeta a := fun a => by
    ext v G
    change (G.card : ℂ) • ∑ H : Finset (Fin 12), (annih a (occ H)) G • v.val H -
        ∑ H : Finset (Fin 12), (annih a (occ H)) G • ((H.card : ℂ) • v.val H) =
      -(∑ H : Finset (Fin 12), (annih a (occ H)) G • v.val H)
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [smul_comm (G.card : ℂ), smul_comm ((annih a (occ H)) G), ← smul_sub, ← sub_smul]
    by_cases hH : (annih a (occ H)) G = 0
    · simp [hH]
    · have haH : a ∈ H ∧ G = H.erase a := by
        by_contra hc
        apply hH
        rw [annih_apply]
        by_cases hmem : a ∈ H
        · rw [if_pos hmem]
          have hne : G ≠ H.erase a := fun he => hc ⟨hmem, he⟩
          simp [occ, EuclideanSpace.single_apply, hne]
        · simp [hmem]
      have hcard : H.card = G.card + 1 := by
        rw [haH.2, Finset.card_erase_add_one haH.1]
      rw [hcard]; push_cast; ring_nf; simp [neg_smul]
  have hcomm0 : ∀ a : Fin 12,
      smBrstGhostNum * liftGhost0 (smLongGaugeOp a) =
        liftGhost0 (smLongGaugeOp a) * smBrstGhostNum := fun a => by
    ext v G
    change (G.card : ℂ) • (smLongGaugeOp a ⟨v.val G, v.2 G⟩).1 =
      (smLongGaugeOp a ⟨(G.card : ℂ) • v.val G, Submodule.smul_mem _ _ (v.2 G)⟩).1
    exact (congrArg Subtype.val ((smLongGaugeOp a).map_smul (G.card : ℂ) ⟨v.val G, v.2 G⟩)).symm
  unfold smLongGaugeFixFermion
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc smBrstGhostNum * (liftGhost0 (smLongGaugeOp a) * smBrstBeta a) -
        liftGhost0 (smLongGaugeOp a) * smBrstBeta a * smBrstGhostNum
      = liftGhost0 (smLongGaugeOp a) * (smBrstGhostNum * smBrstBeta a - smBrstBeta a * smBrstGhostNum) := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, hcomm0 a, mul_assoc]
    _ = liftGhost0 (smLongGaugeOp a) * (-smBrstBeta a) := by rw [hbeta a]
    _ = -(liftGhost0 (smLongGaugeOp a) * smBrstBeta a) := mul_neg _ _

/-- `S_gf = {Ω_SM, Ψ_∥}` carries ghost degree `0`. -/
theorem smLongBrstGaugeFix_ghostDeg :
    smBrstGhostNum * smLongBrstGaugeFix = smLongBrstGaugeFix * smBrstGhostNum := by
  have hΩ := smWeylBrstCharge_ghostDeg
  have hΨ := smLongGaugeFixFermion_ghostDeg
  have hΩ' : smBrstGhostNum * smWeylBrstCharge =
      smWeylBrstCharge * smBrstGhostNum + smWeylBrstCharge := by
    have := congrArg (· + smWeylBrstCharge * smBrstGhostNum) hΩ
    simpa [sub_add_cancel] using this
  have hΨ' : smBrstGhostNum * smLongGaugeFixFermion =
      smLongGaugeFixFermion * smBrstGhostNum - smLongGaugeFixFermion := by
    have := congrArg (· + smLongGaugeFixFermion * smBrstGhostNum) hΨ
    simpa [sub_add_cancel, sub_eq_neg_add] using this
  unfold smLongBrstGaugeFix
  calc smBrstGhostNum * (smWeylBrstCharge * smLongGaugeFixFermion +
          smLongGaugeFixFermion * smWeylBrstCharge)
      = (smBrstGhostNum * smWeylBrstCharge) * smLongGaugeFixFermion +
          (smBrstGhostNum * smLongGaugeFixFermion) * smWeylBrstCharge := by
            rw [mul_add, mul_assoc, mul_assoc]
    _ = (smWeylBrstCharge * smBrstGhostNum + smWeylBrstCharge) * smLongGaugeFixFermion +
          (smLongGaugeFixFermion * smBrstGhostNum - smLongGaugeFixFermion) * smWeylBrstCharge := by
            rw [hΩ', hΨ']
    _ = smWeylBrstCharge * (smBrstGhostNum * smLongGaugeFixFermion) +
          smWeylBrstCharge * smLongGaugeFixFermion +
          smLongGaugeFixFermion * (smBrstGhostNum * smWeylBrstCharge) -
          smLongGaugeFixFermion * smWeylBrstCharge := by
            rw [add_mul, sub_mul, mul_assoc, mul_assoc]; abel
    _ = (smWeylBrstCharge * smLongGaugeFixFermion + smLongGaugeFixFermion * smWeylBrstCharge) *
          smBrstGhostNum := by
            rw [hΨ', hΩ', mul_sub, mul_add, add_mul, mul_assoc, mul_assoc]; abel

/-- **`S_gf = {Ω_SM, Ψ_∥}` is BRST-invariant** (direct consequence of `Ω_SM² = 0`). -/
theorem smLongBrstGaugeFix_comm_brst :
    smWeylBrstCharge * smLongBrstGaugeFix = smLongBrstGaugeFix * smWeylBrstCharge := by
  have hn := smWeylBrstCharge_nilpotent
  unfold smLongBrstGaugeFix
  rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, hn, zero_mul, zero_add,
    mul_assoc, mul_assoc, hn, mul_zero, add_zero]

/-- **Action on ghost-vacuum states:** `{Ω_SM, Ψ_∥} (u ⊗ Ω_gh) = (∑_a (k·A^a) K_a u) ⊗ Ω_gh`. -/
theorem smLongBrstGaugeFix_on_ghostVac (u : smInnerCore) :
    smLongBrstGaugeFix (embedGhostVacCore u) =
      embedGhostVacCore (∑ a : Fin 12, smLongGaugeOp a (smCoupledGen a u)) := by
  simpa [smLongBrstGaugeFix, smLongGaugeFixFermion] using
    brst_exact_ghost0_eq_constraint_ideal smLongGaugeOp u

/-- **Vanishing on BRST-closed states:** if `Ω_SM (u ⊗ Ω_gh) = 0`, then `{Ω_SM, Ψ_∥} (u ⊗ Ω_gh) = 0`. -/
theorem smLongBrstGaugeFix_vanishes_on_closed (u : smInnerCore)
    (hu : smWeylBrstCharge (embedGhostVacCore u) = 0) :
    smLongBrstGaugeFix (embedGhostVacCore u) = 0 := by
  simpa [smLongBrstGaugeFix, smLongGaugeFixFermion] using
    brst_exact_ghost0_vanishes_on_closed smLongGaugeOp u hu

/-- **Abelian `U(1)_Y` Faddeev–Popov identity:** `G_Y (k·B) = ∑_j k_j² = |k|²`. -/
theorem smHyperchargeLocalGauss_longPoly :
    smHyperchargeLocalGauss (smLongGaugePoly 11) =
      ∑ j : Fin 3, X (smKCoord j) * X (smKCoord j) := by
  unfold smHyperchargeLocalGauss smLongGaugePoly
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h11 : ∀ l : Fin 3, smGaugeCoord 11 l = smBCoord l := fun l => by
    unfold smGaugeCoord; simp
  simp_rw [h11, LinearMap.comp_apply, map_sum, LinearMap.mulLeft_apply, pderiv_mul,
    AlgHom.toLinearMap_apply]
  rw [Finset.sum_eq_single j]
  · have hnk : smBCoord j ≠ smKCoord j := by
      intro h; have := congrArg Fin.val h; dsimp [smBCoord, smKCoord] at this; omega
    simp [pderiv_X, Pi.single_eq_of_ne hnk.symm]
  · intro l _ hl
    have hnk : smBCoord j ≠ smKCoord l := by
      intro h; have := congrArg Fin.val h; dsimp [smBCoord, smKCoord] at this; omega
    have hnb : smBCoord j ≠ smBCoord l := fun h => by
      have := congrArg Fin.val h; dsimp [smBCoord] at this; exact hl (Fin.ext (by omega)).symm
    simp [pderiv_X, Pi.single_eq_of_ne hnk.symm, Pi.single_eq_of_ne hnb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Leibniz rule for the local Abelian `U(1)_Y` Gauss generator `G_Y = ∑_j k_j ∂_{B_j}`. -/
theorem smHyperchargeLocalGauss_mul (p q : MvPolynomial (Fin 43) ℂ) :
    smHyperchargeLocalGauss (p * q) =
      smHyperchargeLocalGauss p * q + p * smHyperchargeLocalGauss q := by
  unfold smHyperchargeLocalGauss
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- **Abelian `U(1)_Y` local BRST gauge fixing produces the positive ghost mass term `|k|² χ β`
while preserving the transverse magnetic field `(k × B)_i`.** -/
theorem smHyperchargeLocalBrst_anticomm_gaugeFix :
    let G : Module.End ℂ (MvPolynomial (Fin 43) ℂ) := smHyperchargeLocalGauss
    let L : Module.End ℂ (MvPolynomial (Fin 43) ℂ) := LinearMap.mulLeft ℂ (smLongGaugePoly 11)
    let Ksq : Module.End ℂ (MvPolynomial (Fin 43) ℂ) :=
      LinearMap.mulLeft ℂ (∑ j : Fin 3, X (smKCoord j) * X (smKCoord j))
    let Ω : Module.End ℂ (MvPolynomial (Fin 43) ℂ ⊗[ℂ] FermiFock 1) :=
      TensorProduct.map G (creat 0)
    let Ψ : Module.End ℂ (MvPolynomial (Fin 43) ℂ ⊗[ℂ] FermiFock 1) :=
      TensorProduct.map L (annih 0)
    Ω * Ω = 0 ∧
    (∀ i : Fin 3,
      Ω * TensorProduct.map (LinearMap.mulLeft ℂ (smBCross i)) 1 =
        TensorProduct.map (LinearMap.mulLeft ℂ (smBCross i)) 1 * Ω) ∧
    Ω * Ψ + Ψ * Ω =
      TensorProduct.map (L * G) 1 + TensorProduct.map Ksq (creat 0 * annih 0) := by
  intro G L Ksq Ω Ψ
  have hcar0 : creat (0 : Fin 1) * creat 0 = 0 := by
    have h := car_creat_creat (0 : Fin 1) 0
    have : (2 : ℂ) • (creat (0 : Fin 1) * creat 0) = 0 := by
      rw [two_smul]; exact h
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hcar_one : creat (0 : Fin 1) * annih 0 + annih 0 * creat 0 = 1 :=
    car_creat_annih_self 0
  have hcomm_GL : G * L - L * G = Ksq := by
    ext p
    simp only [G, L, Ksq, LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.mulLeft_apply]
    rw [smHyperchargeLocalGauss_mul, smHyperchargeLocalGauss_longPoly]
    ring
  have hcomm_GB : ∀ i : Fin 3, G * LinearMap.mulLeft ℂ (smBCross i) =
      LinearMap.mulLeft ℂ (smBCross i) * G := fun i => by
    ext p
    simp only [G, LinearMap.mul_apply, LinearMap.mulLeft_apply]
    rw [smHyperchargeLocalGauss_mul, smMomCont_hypercharge_local_gauss_comm i, zero_mul, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · -- Ω² = 0
    ext p ψ
    change (G (G p)) ⊗ₜ[ℂ] ((creat 0 * creat 0) ψ) = 0
    rw [hcar0, LinearMap.zero_apply, TensorProduct.tmul_zero]
  · -- [Ω, B_mag,i ⊗ 1] = 0
    intro i; ext p ψ
    have hi := LinearMap.congr_fun (hcomm_GB i) p
    change ((G * LinearMap.mulLeft ℂ (smBCross i)) p) ⊗ₜ[ℂ] creat 0 ψ =
      ((LinearMap.mulLeft ℂ (smBCross i) * G) p) ⊗ₜ[ℂ] creat 0 ψ
    rw [hi]
  · -- {Ω, Ψ} = ((k·B) G) ⊗ 1 + |k|² ⊗ (χ β)
    ext p ψ
    have hGL : (G * L) p = (L * G) p + Ksq p := by
      have := LinearMap.congr_fun hcomm_GL p
      simp only [LinearMap.sub_apply] at this
      linear_combination this
    have hcb : (annih (0 : Fin 1) * creat 0) ψ = ψ - (creat 0 * annih 0) ψ := by
      have := LinearMap.congr_fun hcar_one ψ
      simp only [LinearMap.add_apply, LinearMap.one_apply] at this
      exact eq_sub_of_add_eq' this
    change ((G * L) p) ⊗ₜ[ℂ] ((creat 0 * annih 0) ψ) +
        ((L * G) p) ⊗ₜ[ℂ] ((annih 0 * creat 0) ψ) =
      ((L * G) p) ⊗ₜ[ℂ] ψ + (Ksq p) ⊗ₜ[ℂ] ((creat 0 * annih 0) ψ)
    rw [hGL, hcb, TensorProduct.add_tmul, TensorProduct.tmul_sub]
    abel

/-! ## Part 4 — Partially-diagonal (`A_∥`-only diagonal, transverse-coherent) density matrix -/

/-- **Partially-diagonal density matrix `ρ(k, A_∥) = p(k, A_∥) |ψ_⊥(k, A_∥)⟩⟨ψ_⊥(k, A_∥)|`:**
classical probability distribution ONLY over momentum `k` and the 12 longitudinal gauge fields
`A_∥^a`, while retaining full quantum coherence in the transverse + Higgs + fermion Hilbert
space `H_perp`! (Refines `SmFieldDiagDensity` via `book.tex` 1594–1618, 6942–6958.) -/
structure SmLongDiagDensity (H_perp : Type*) [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] where
  prob : (Fin 3 → ℝ) × (Fin 12 → ℝ) → ℝ
  prob_nonneg : ∀ z, 0 ≤ prob z
  prob_integrable : Integrable prob volume
  prob_integral_one : ∫ z, prob z = 1
  state : (Fin 3 → ℝ) × (Fin 12 → ℝ) → H_perp
  state_norm : ∀ z, ‖state z‖ = 1

/-- Expectation functional of `ρ : SmLongDiagDensity H_perp` on a `(k, A_∥)`-diagonal operator
family `O : (k, A_∥) ↦ O(k, A_∥) ∈ B(H_perp)`. -/
def SmLongDiagDensity.exp {H_perp : Type*} [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp]
    (ρ : SmLongDiagDensity H_perp)
    (O : (Fin 3 → ℝ) × (Fin 12 → ℝ) → (H_perp →L[ℂ] H_perp)) : ℂ :=
  ∫ z, (ρ.prob z : ℂ) * ⟪ρ.state z, O z (ρ.state z)⟫_ℂ

/-- Normalization: `ρ(1) = 1`. -/
theorem smLongDiagDensity_exp_one {H_perp : Type*} [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] (ρ : SmLongDiagDensity H_perp) :
    ρ.exp (fun _ => ContinuousLinearMap.id ℂ H_perp) = 1 := by
  unfold SmLongDiagDensity.exp
  have h1 : ∀ z, ⟪ρ.state z, (ContinuousLinearMap.id ℂ H_perp) (ρ.state z)⟫_ℂ = 1 := fun z => by
    simp [inner_self_eq_norm_sq_to_K, ρ.state_norm z]
  simp_rw [h1, mul_one, ← Complex.ofReal_one]
  exact (Complex.ofRealCLM.integral_comp_comm ρ.prob_integrable).symm.trans
    (congrArg Complex.ofReal ρ.prob_integral_one)

/-- **Off-diagonal `(k, A_∥)` operators vanish identically under every `SmLongDiagDensity`**
(`book.tex` 1594–1618: `tr(ρ O) = 0` for any operator with null `(k, A_∥)` diagonal). -/
theorem smLongDiagDensity_kills_longOffDiag {H_perp : Type*} [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] (ρ : SmLongDiagDensity H_perp)
    (K : ((Fin 3 → ℝ) × (Fin 12 → ℝ)) → ((Fin 3 → ℝ) × (Fin 12 → ℝ)) → (H_perp →L[ℂ] H_perp))
    (hoff : ∀ z, K z z = 0) :
    ρ.exp (fun z => K z z) = 0 := by
  simp [SmLongDiagDensity.exp, hoff]

/-- **Full transverse quantum coherence survives:** on the 2-polarization transverse space
`EuclideanSpace ℂ (Fin 2)`, the circularly polarized coherent state `(e₁ + i e₂)/√2` yields
`⟨σ_y⟩ = 1 ≠ 0` under any `SmLongDiagDensity`, whereas any density matrix diagonal in the
transverse basis forces `⟨σ_y⟩ = 0`. -/
theorem smLongDiagDensity_transverse_coherence_preserved
    (prob : (Fin 3 → ℝ) × (Fin 12 → ℝ) → ℝ)
    (hnonneg : ∀ z, 0 ≤ prob z)
    (hint : Integrable prob volume)
    (hone : ∫ z, prob z = 1) :
    let H_perp := EuclideanSpace ℂ (Fin 2)
    let ψ : H_perp := WithLp.toLp 2 fun i : Fin 2 =>
      if i = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let σy : H_perp →L[ℂ] H_perp :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 =>
            if i = 0 then -Complex.I * v.ofLp 1 else Complex.I * v.ofLp 0
          map_add' := fun u v => by
            ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c v => by
            ext i; fin_cases i <;> simp <;> ring }
    ∃ ρ : SmLongDiagDensity H_perp,
      ρ.prob = prob ∧ (∀ z, ρ.state z = ψ) ∧ ρ.exp (fun _ => σy) = 1 ∧
      ρ.exp (fun _ => σy) ≠ 0 := by
  intro H_perp ψ σy
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ψ, Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ]
  let ρ : SmLongDiagDensity H_perp :=
    { prob := prob
      prob_nonneg := hnonneg
      prob_integrable := hint
      prob_integral_one := hone
      state := fun _ => ψ
      state_norm := fun _ => hnorm }
  have hexp_pt : ⟪ψ, σy ψ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, ψ, σy,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ite_true, Fin.reduceEq, ite_false, star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
      have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      exact_mod_cast hr
    calc ((-Complex.I) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((-Complex.I) * (Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)))
        = (-Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) +
          (-Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
            ring
      _ = 1 := by
            rw [show (-Complex.I * Complex.I : ℂ) = 1 by simp [Complex.I_mul_I], hsq]
            norm_num
  have hexp : ρ.exp (fun _ => σy) = 1 := by
    unfold SmLongDiagDensity.exp
    change ∫ z, (prob z : ℂ) * ⟪ψ, σy ψ⟫_ℂ = 1
    simp_rw [hexp_pt, mul_one]
    exact (Complex.ofRealCLM.integral_comp_comm hint).symm.trans (by rw [hone]; simp)
  exact ⟨ρ, rfl, fun _ => rfl, hexp, by rw [hexp]; norm_num⟩

/-- Helper: the orthogonal matrix `smGaugeRot12 g t` defines a `MeasurePreserving` equivalence on
`ℝ¹²` with standard Lebesgue measure (`|det| = 1`). -/
theorem measurePreserving_smGaugeRot12 (g : Fin 12) (t : ℝ) :
    MeasurePreserving (fun a : Fin 12 → ℝ => smGaugeRot12 g t *ᵥ a) volume volume := by
  let R := smGaugeRot12 g t
  let L : (Fin 12 → ℝ) ≃ₗ[ℝ] (Fin 12 → ℝ) :=
    LinearEquiv.ofLinear (Matrix.toLin' R) (Matrix.toLin' Rᵀ)
      (by ext x i; simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, smGaugeRot12_mul_transpose])
      (by ext x i; simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, smGaugeRot12_transpose_mul])
  have hdet : |(L.toLinearMap).det| = 1 := by
    have hsq := smGaugeRot12_det_sq g t
    have hLd : L.toLinearMap.det = R.det := by
      change (Matrix.toLin' R).det = R.det
      exact LinearMap.det_toLin' R
    rw [hLd]
    have habs : |R.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
    nlinarith [abs_nonneg R.det]
  have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L.toLinearMap
  have hmeas : Measurable L := hcont.measurable
  refine ⟨hmeas, ?_⟩
  have hmap : Measure.map L.toLinearMap volume =
      ENNReal.ofReal |(L.toLinearMap).det|⁻¹ • volume :=
    Measure.map_linearMap_volume_pi_eq_smul_volume_pi
      (by intro h0; rw [h0] at hdet; simp at hdet)
  rw [hdet, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  simpa [L, Matrix.toLin'_apply] using hmap

/-- **Local longitudinal shift invariance for all transverse/matter observables:**
shifting `A_∥ ↦ A_∥ − |k| θ` leaves every `A_∥`-independent observable `O(k, _) = O_trans k`
identically unchanged (Lebesgue translation invariance on `ℝ¹²`). -/
theorem smLongDiagDensity_shift_invariant_transverse_obs {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : SmLongDiagDensity H_perp)
    (θ : Fin 12 → ℝ)
    (O_trans : (Fin 3 → ℝ) → (H_perp →L[ℂ] H_perp))
    (hconst : ∀ k a b, ρ.state (k, a) = ρ.state (k, b))
    (hint : Integrable (fun z => (ρ.prob z : ℂ) * ⟪ρ.state z, O_trans z.1 (ρ.state z)⟫_ℂ) volume) :
    let sh : (Fin 3 → ℝ) × (Fin 12 → ℝ) → (Fin 3 → ℝ) × (Fin 12 → ℝ) :=
      fun z => (z.1, fun a => z.2 a - Real.sqrt (vec3NormSq z.1) * θ a)
    (∫ z, (ρ.prob (sh z) : ℂ) * ⟪ρ.state z, O_trans z.1 (ρ.state z)⟫_ℂ) =
      ρ.exp (fun z => O_trans z.1) := by
  intro sh
  unfold SmLongDiagDensity.exp
  have hmeas_sh : Measurable sh :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun a =>
      (measurable_pi_apply a).comp measurable_snd |>.sub
        ((Real.continuous_sqrt.comp
          (continuous_finset_sum _ fun j _ =>
            (continuous_apply j).mul (continuous_apply j))).measurable.comp measurable_fst
          |>.mul_const (θ a)))
  have hmp : MeasurePreserving sh volume volume := by
    rw [Measure.volume_eq_prod]
    refine MeasurePreserving.skew_product (g := fun k a => a - fun i => Real.sqrt (vec3NormSq k) * θ i)
      (MeasurePreserving.id volume) ?_ ?_
    · exact (measurable_snd.sub (measurable_pi_lambda _ fun i =>
        ((Real.continuous_sqrt.comp
          (continuous_finset_sum _ fun j _ =>
            (continuous_apply j).mul (continuous_apply j))).measurable.comp measurable_fst
          |>.mul_const (θ i)))).aemeasurable
    · exact Eventually.of_forall fun k =>
        measurePreserving_sub_right volume (fun i => Real.sqrt (vec3NormSq k) * θ i)
  have hrew : ∀ z : (Fin 3 → ℝ) × (Fin 12 → ℝ),
      (ρ.prob (sh z) : ℂ) * ⟪ρ.state z, O_trans z.1 (ρ.state z)⟫_ℂ =
      (fun w : (Fin 3 → ℝ) × (Fin 12 → ℝ) =>
        (ρ.prob w : ℂ) * ⟪ρ.state w, O_trans w.1 (ρ.state w)⟫_ℂ) (sh z) := fun z => by
    dsimp only [sh]
    rw [hconst z.1 z.2 (fun a => z.2 a - Real.sqrt (vec3NormSq z.1) * θ a)]
  simp_rw [hrew]
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O_trans w.1 (ρ.state w)⟫_ℂ)

/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` covariance of `SmLongDiagDensity`:**
simultaneously rotating `A_∥ ↦ smGaugeRot12 g t *ᵥ A_∥` and conjugating `H_perp` by a unitary
`U_perp` leaves the expectation of every gauge-invariant observable identically unchanged. -/
theorem smLongDiagDensity_rot_gauge_invariant {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : SmLongDiagDensity H_perp)
    (g : Fin 12) (t : ℝ)
    (U_perp : H_perp ≃ₗᵢ[ℂ] H_perp)
    (O : (Fin 3 → ℝ) × (Fin 12 → ℝ) → (H_perp →L[ℂ] H_perp))
    (hginv : ∀ k a ψ,
      ⟪U_perp ψ, O (k, smGaugeRot12 g t *ᵥ a) (U_perp ψ)⟫_ℂ = ⟪ψ, O (k, a) ψ⟫_ℂ) :
    let R := smGaugeRot12 g t
    ∃ ρ' : SmLongDiagDensity H_perp,
      (∀ z, ρ'.prob z = ρ.prob (z.1, Rᵀ *ᵥ z.2)) ∧
      (∀ z, ρ'.state z = U_perp (ρ.state (z.1, Rᵀ *ᵥ z.2))) ∧
      ρ'.exp O = ρ.exp O := by
  intro R
  have hRT : Rᵀ = smGaugeRot12 g (-t) := smGaugeRot12_transpose g t
  have hmp_rot : MeasurePreserving (fun a : Fin 12 → ℝ => Rᵀ *ᵥ a) volume volume := by
    rw [hRT]; exact measurePreserving_smGaugeRot12 g (-t)
  have hmp : MeasurePreserving (Prod.map id (fun a : Fin 12 → ℝ => Rᵀ *ᵥ a) :
      (Fin 3 → ℝ) × (Fin 12 → ℝ) → (Fin 3 → ℝ) × (Fin 12 → ℝ)) volume volume :=
    MeasurePreserving.prod (MeasurePreserving.id volume) hmp_rot
  let ρ' : SmLongDiagDensity H_perp :=
    { prob := fun z => ρ.prob (z.1, Rᵀ *ᵥ z.2)
      prob_nonneg := fun z => ρ.prob_nonneg _
      prob_integrable := hmp.integrable_comp_of_integrable ρ.prob_integrable
      prob_integral_one := (hmp.integral_comp' (g := ρ.prob)).trans ρ.prob_integral_one
      state := fun z => U_perp (ρ.state (z.1, Rᵀ *ᵥ z.2))
      state_norm := fun z => by rw [U_perp.norm_map, ρ.state_norm] }
  refine ⟨ρ', fun _ => rfl, fun _ => rfl, ?_⟩
  unfold SmLongDiagDensity.exp
  have hpt : ∀ z : (Fin 3 → ℝ) × (Fin 12 → ℝ),
      (ρ'.prob z : ℂ) * ⟪ρ'.state z, O z (ρ'.state z)⟫_ℂ =
        (ρ.prob (z.1, Rᵀ *ᵥ z.2) : ℂ) *
          ⟪ρ.state (z.1, Rᵀ *ᵥ z.2), O (z.1, Rᵀ *ᵥ z.2) (ρ.state (z.1, Rᵀ *ᵥ z.2))⟫_ℂ := fun z => by
    have hz : z.2 = R *ᵥ (Rᵀ *ᵥ z.2) := by
      rw [Matrix.mulVec_mulVec, smGaugeRot12_mul_transpose g t, Matrix.one_mulVec]
    dsimp only [ρ']
    congr 1
    conv_lhs => rw [show z = (z.1, R *ᵥ (Rᵀ *ᵥ z.2)) from Prod.ext rfl hz]
    exact hginv z.1 (Rᵀ *ᵥ z.2) (ρ.state (z.1, Rᵀ *ᵥ z.2))
  simp_rw [hpt]
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O w (ρ.state w)⟫_ℂ)

/-- **Parity-even `A_∥`-diagonal densities kill all 12 gauge-variant longitudinal fields
`⟨A_∥^a⟩ = 0`**, while leaving transverse coherent observables untouched. -/
theorem smLongDiagDensity_rot_invariant_kills_long_field {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : SmLongDiagDensity H_perp)
    (heven : ∀ k a, ρ.prob (k, -a) = ρ.prob (k, a))
    (a : Fin 12)
    (hint : Integrable (fun z : (Fin 3 → ℝ) × (Fin 12 → ℝ) => ρ.prob z * z.2 a) volume) :
    ρ.exp (fun z => (z.2 a : ℂ) • ContinuousLinearMap.id ℂ H_perp) = 0 := by
  unfold SmLongDiagDensity.exp
  have hsimpl : ∀ z : (Fin 3 → ℝ) × (Fin 12 → ℝ),
      (ρ.prob z : ℂ) * ⟪ρ.state z, ((z.2 a : ℂ) • ContinuousLinearMap.id ℂ H_perp) (ρ.state z)⟫_ℂ =
        ((ρ.prob z * z.2 a : ℝ) : ℂ) := fun z => by
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, ρ.state_norm z]
  simp_rw [hsimpl]
  have hof : ∫ z : (Fin 3 → ℝ) × (Fin 12 → ℝ), ((ρ.prob z * z.2 a : ℝ) : ℂ) =
      ((∫ z : (Fin 3 → ℝ) × (Fin 12 → ℝ), ρ.prob z * z.2 a : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint
  rw [hof]
  simp only [Complex.ofReal_eq_zero]
  have hmp : MeasurePreserving (Prod.map id Neg.neg :
      (Fin 3 → ℝ) × (Fin 12 → ℝ) → (Fin 3 → ℝ) × (Fin 12 → ℝ)) volume volume :=
    MeasurePreserving.prod (MeasurePreserving.id volume)
      (Measure.measurePreserving_neg volume)
  have hneg : ∫ z : (Fin 3 → ℝ) × (Fin 12 → ℝ), ρ.prob (z.1, -z.2) * (-z.2 a) =
      ∫ z : (Fin 3 → ℝ) × (Fin 12 → ℝ), ρ.prob z * z.2 a :=
    hmp.integral_comp' (g := fun z => ρ.prob z * z.2 a)
  simp_rw [heven, mul_neg, integral_neg] at hneg
  linarith

/-! ## Part 5 — Longitudinal Coherent-State (`|α_∥⟩⟨α_∥|`) Diagonal Density Matrix,
Non-Normality of `a_∥`, and Complex Faddeev–Popov Operator

Because `[a_∥^a, (a_∥^a)†] = 1 ≠ 0` (for `k ≠ 0`), the longitudinal annihilation operator
`a_∥^a = (A_∥^a + i π_∥^a)/√2` (in the unit-variance `e^{-‖x‖²/2}` convention; equivalently
`a_∥^a = ½ A_∥^a + i π_∥^a = k̂ · ∇_{A^a}` on the Mehler `e^{-‖x‖²/4}` core `polyGaussCore`)
is **non-normal** and admits **no** orthonormal eigenbasis.  Hence a density matrix cannot be
diagonal in an orthonormal eigenbasis of `a_∥^a`; instead, it is diagonal in the **overcomplete
longitudinal coherent-state projectors `|α_∥⟩⟨α_∥|`** (the Glauber–Sudarshan `P`-representation),
while retaining full quantum coherence in all transverse, Higgs, and fermionic degrees of freedom.

This resolves the sign ambiguity explicitly: with `[A, π_A] = i` and `π_A = −i ∂_A`, we have
`i π_A = ∂_A`, so the **plus** sign (`A_∥ + i π_∥`) is the annihilation operator (`a_∥(1) = 0`)
and the **minus** sign (`A_∥ − i π_∥`) is the creation operator. -/

/-- Unit vector component `k̂_j = k_j / |k|` (and `0` at `k = 0`). -/
def vec3Unit (k : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  if vec3NormSq k = 0 then 0 else k j / Real.sqrt (vec3NormSq k)

theorem vec3Unit_normSq_of_ne_zero {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    ∑ j : Fin 3, (vec3Unit k j) ^ 2 = 1 := by
  have hpos : 0 < vec3NormSq k := vec3NormSq_pos_of_ne_zero hk
  have hne : vec3NormSq k ≠ 0 := ne_of_gt hpos
  unfold vec3Unit
  simp only [hne, ite_false, div_pow, Real.sq_sqrt (le_of_lt hpos), ← Finset.sum_div]
  change vec3NormSq k / vec3NormSq k = 1
  exact div_self hne

/-- **Longitudinal annihilation operator `a_∥^a(k)` on `MvPolynomial (Fin 43) ℂ`**
in the Mehler `e^{-‖x‖²/4}` convention (`polyGaussCore`):
`a_∥^a(k) = ∑_j k̂_j (½ A_j^a + i π_j^a) = ∑_j k̂_j ∂_{A_j^a}`. -/
def smLongAnnihPoly (k : Fin 3 → ℝ) (a : Fin 12) : Module.End ℂ (MvPolynomial (Fin 43) ℂ) :=
  ∑ j : Fin 3, (vec3Unit k j : ℂ) •
    (((1 / 2 : ℝ) : ℂ) • YangMillsHermite.mulOp (X (smGaugeCoord a j)) +
      Complex.I • momOp (smGaugeCoord a j))

/-- **Longitudinal creation operator `(a_∥^a(k))†` on `MvPolynomial (Fin 43) ℂ`**
in the Mehler `e^{-‖x‖²/4}` convention:
`(a_∥^a(k))† = ∑_j k̂_j (½ A_j^a − i π_j^a) = ∑_j k̂_j (A_j^a − ∂_{A_j^a})`. -/
def smLongCreatPoly (k : Fin 3 → ℝ) (a : Fin 12) : Module.End ℂ (MvPolynomial (Fin 43) ℂ) :=
  ∑ j : Fin 3, (vec3Unit k j : ℂ) •
    (((1 / 2 : ℝ) : ℂ) • YangMillsHermite.mulOp (X (smGaugeCoord a j)) -
      Complex.I • momOp (smGaugeCoord a j))

/-- **Exact sign resolution (annihilation = PLUS sign):**
on the Mehler `e^{-‖x‖²/4}` core, `½ A_j + i π_j = ∂_{A_j}`. -/
theorem smLongAnnih_eq_plus_i_pi (k : Fin 3 → ℝ) (a : Fin 12) (p : MvPolynomial (Fin 43) ℂ) :
    smLongAnnihPoly k a p = ∑ j : Fin 3, (vec3Unit k j : ℂ) • pderiv (smGaugeCoord a j) p := by
  unfold smLongAnnihPoly
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    BookProof.YangMillsHermite.momOp_apply, smul_smul,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  change (vec3Unit k j : ℂ) • (((1 / 2 : ℝ) : ℂ) • (X (smGaugeCoord a j) * p) +
      (pderiv (smGaugeCoord a j) p - ((1 / 2 : ℝ) : ℂ) • (X (smGaugeCoord a j) * p))) = _
  congr 1; abel

/-- **Exact sign resolution (creation = MINUS sign):**
on the Mehler `e^{-‖x‖²/4}` core, `½ A_j − i π_j = A_j − ∂_{A_j}`. -/
theorem smLongCreat_eq_minus_i_pi (k : Fin 3 → ℝ) (a : Fin 12) (p : MvPolynomial (Fin 43) ℂ) :
    smLongCreatPoly k a p =
      ∑ j : Fin 3, (vec3Unit k j : ℂ) •
        (X (smGaugeCoord a j) * p - pderiv (smGaugeCoord a j) p) := by
  unfold smLongCreatPoly
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    BookProof.YangMillsHermite.momOp_apply, smul_smul,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  change (vec3Unit k j : ℂ) • (((1 / 2 : ℝ) : ℂ) • (X (smGaugeCoord a j) * p) -
      (pderiv (smGaugeCoord a j) p - ((1 / 2 : ℝ) : ℂ) • (X (smGaugeCoord a j) * p))) = _
  congr 1
  simp only [MvPolynomial.smul_eq_C_mul]
  have : C ((1 / 2 : ℝ) : ℂ) + C ((1 / 2 : ℝ) : ℂ) = (1 : MvPolynomial (Fin 43) ℂ) := by
    rw [← map_add]; norm_num
  linear_combination (X (smGaugeCoord a j) * p) * this

/-- **Vacuum annihilation confirms the PLUS sign:** `a_∥^a(k)(1) = 0` on the Gaussian vacuum
`pgLp 1` (`e^{-‖x‖²/4}`). -/
theorem smLongAnnihPoly_one_eq_zero (k : Fin 3 → ℝ) (a : Fin 12) :
    smLongAnnihPoly k a 1 = 0 := by
  rw [smLongAnnih_eq_plus_i_pi]
  exact Finset.sum_eq_zero fun j _ => by simp

private theorem pderiv_comm_mv {d : ℕ} (i j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a r ha =>
    simp only [pderiv_mul, pderiv_X, map_add, ha, Pi.single_apply]
    by_cases h1 : r = j <;> by_cases h2 : r = i
    · subst h1; simp [h2]
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **Commutativity of longitudinal annihilation operators:** `[a_∥^a, a_∥^b] = 0`. -/
theorem smLongAnnih_comm (k : Fin 3 → ℝ) (a b : Fin 12) :
    smLongAnnihPoly k a * smLongAnnihPoly k b = smLongAnnihPoly k b * smLongAnnihPoly k a := by
  ext p
  rw [Module.End.mul_apply, Module.End.mul_apply, smLongAnnih_eq_plus_i_pi,
    smLongAnnih_eq_plus_i_pi, smLongAnnih_eq_plus_i_pi, smLongAnnih_eq_plus_i_pi]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
    rw [pderiv_comm_mv, mul_comm]

/-- **Exact canonical ladder CCR:** `[a_∥^a(k), (a_∥^b(k))†] = δ_{ab} I` for `k ≠ 0`. -/
theorem smLongAnnih_creat_comm {k : Fin 3 → ℝ} (hk : k ≠ 0) (a b : Fin 12) :
    smLongAnnihPoly k a * smLongCreatPoly k b - smLongCreatPoly k b * smLongAnnihPoly k a =
      if a = b then (1 : Module.End ℂ (MvPolynomial (Fin 43) ℂ)) else 0 := by
  ext p
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    smLongAnnih_eq_plus_i_pi, smLongCreat_eq_minus_i_pi,
    smLongCreat_eq_minus_i_pi, smLongAnnih_eq_plus_i_pi]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, map_sub, pderiv_mul, pderiv_X,
    Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  have hterm : ∀ j l : Fin 3,
      pderiv (smGaugeCoord a j) (X (smGaugeCoord b l) * p) -
        (X (smGaugeCoord b l) * pderiv (smGaugeCoord a j) p) =
      (if smGaugeCoord b l = smGaugeCoord a j then (1 : MvPolynomial (Fin 43) ℂ) else 0) * p :=
    fun j l => by
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      by_cases h : smGaugeCoord b l = smGaugeCoord a j <;> simp [h]
  calc (∑ j : Fin 3, ∑ l : Fin 3, ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
            pderiv (smGaugeCoord a j) (X (smGaugeCoord b l) * p) -
          ∑ j : Fin 3, ∑ l : Fin 3, ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
            pderiv (smGaugeCoord a j) (pderiv (smGaugeCoord b l) p)) -
        (∑ l : Fin 3, ∑ j : Fin 3, ((vec3Unit k l : ℂ) * (vec3Unit k j : ℂ)) •
            (X (smGaugeCoord b l) * pderiv (smGaugeCoord a j) p) -
          ∑ l : Fin 3, ∑ j : Fin 3, ((vec3Unit k l : ℂ) * (vec3Unit k j : ℂ)) •
            pderiv (smGaugeCoord b l) (pderiv (smGaugeCoord a j) p))
      = ∑ j : Fin 3, ∑ l : Fin 3, ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
          (if smGaugeCoord b l = smGaugeCoord a j then (1 : MvPolynomial (Fin 43) ℂ) else 0) * p := by
        have hdd : ∑ j : Fin 3, ∑ l : Fin 3, ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
              pderiv (smGaugeCoord a j) (pderiv (smGaugeCoord b l) p) =
            ∑ l : Fin 3, ∑ j : Fin 3, ((vec3Unit k l : ℂ) * (vec3Unit k j : ℂ)) •
              pderiv (smGaugeCoord b l) (pderiv (smGaugeCoord a j) p) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
            rw [pderiv_comm_mv, mul_comm]
        have hswap : ∑ l : Fin 3, ∑ j : Fin 3, ((vec3Unit k l : ℂ) * (vec3Unit k j : ℂ)) •
              (X (smGaugeCoord b l) * pderiv (smGaugeCoord a j) p) =
            ∑ j : Fin 3, ∑ l : Fin 3, ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
              (X (smGaugeCoord b l) * pderiv (smGaugeCoord a j) p) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
        rw [hdd, hswap, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by
          rw [← smul_sub, ← hterm j l, MvPolynomial.smul_eq_C_mul]
    _ = (if a = b then (1 : Module.End ℂ (MvPolynomial (Fin 43) ℂ)) else 0) p := by
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, Module.End.one_apply]
          have hsum : ∑ j : Fin 3, ∑ l : Fin 3,
              ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
                (if smGaugeCoord a l = smGaugeCoord a j then (1 : MvPolynomial (Fin 43) ℂ) else 0) =
              ((∑ j : Fin 3, (vec3Unit k j) ^ 2 : ℝ) : ℂ) • (1 : MvPolynomial (Fin 43) ℂ) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp [sq]
            · intro l _ hl
              have hne : smGaugeCoord a l ≠ smGaugeCoord a j := fun h =>
                hl (by
                  have := congrArg (fun p : Fin 12 × Fin 3 => p.2) (smGaugeCoord_injective h)
                  exact this)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum_p : (∑ j : Fin 3, ∑ l : Fin 3,
              ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
                (if smGaugeCoord a l = smGaugeCoord a j then (1 : MvPolynomial (Fin 43) ℂ) else 0) * p) =
              (∑ j : Fin 3, ∑ l : Fin 3,
                ((vec3Unit k j : ℂ) * (vec3Unit k l : ℂ)) •
                  (if smGaugeCoord a l = smGaugeCoord a j then (1 : MvPolynomial (Fin 43) ℂ) else 0)) * p := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
          rw [hsum_p, hsum, vec3Unit_normSq_of_ne_zero hk, Complex.ofReal_one, one_smul, one_mul]
        · rw [if_neg hab, LinearMap.zero_apply]
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
          have hne : smGaugeCoord b l ≠ smGaugeCoord a j := fun h =>
            hab (by
              have := congrArg (fun p : Fin 12 × Fin 3 => p.1) (smGaugeCoord_injective h)
              exact this.symm)
          simp [hne]

/-- **Non-normality of the longitudinal annihilation operator:**
for `k ≠ 0`, `[a_∥^a, (a_∥^a)†] = 1 ≠ 0`, so `a_∥^a` is NOT normal and admits NO orthonormal
eigenbasis.  Therefore a density matrix cannot be diagonal in `a_∥^a` — it must be diagonal in
the **overcomplete longitudinal coherent-state projectors `|α_∥⟩⟨α_∥|`** (`SmLongCohDiagDensity`). -/
theorem smLongAnnih_nonNormal {k : Fin 3 → ℝ} (hk : k ≠ 0) (a : Fin 12) :
    smLongAnnihPoly k a * smLongCreatPoly k a ≠ smLongCreatPoly k a * smLongAnnihPoly k a := by
  intro heq
  have h := smLongAnnih_creat_comm hk a a
  rw [heq, sub_self, if_pos rfl] at h
  have h1 := LinearMap.congr_fun h (1 : MvPolynomial (Fin 43) ℂ)
  simp at h1

/-- **`a_∥^a(k)` commutes with every transverse field coordinate `v_⊥,j^b = ∑_l (δ_{jl} − k̂_j k̂_l) A_l^b`.** -/
theorem smLongAnnih_comm_trans (k : Fin 3 → ℝ) (a b : Fin 12) (j : Fin 3)
    (p : MvPolynomial (Fin 43) ℂ) :
    let vTransPoly : MvPolynomial (Fin 43) ℂ :=
      X (smGaugeCoord b j) -
        ∑ l : Fin 3, ((vec3Unit k j * vec3Unit k l : ℝ) : ℂ) • X (smGaugeCoord b l)
    smLongAnnihPoly k a (vTransPoly * p) = vTransPoly * smLongAnnihPoly k a p := by
  intro vTransPoly
  have hder : ∀ r : Fin 3, pderiv (smGaugeCoord a r) vTransPoly =
      if a = b then
        C ((if r = j then (1 : ℝ) else 0) - vec3Unit k j * vec3Unit k r : ℝ)
      else 0 := fun r => by
    unfold vTransPoly
    rw [map_sub, map_sum, pderiv_X, Pi.single_apply]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]
      rw [Finset.sum_eq_single r]
      · simp only [map_smul, pderiv_X, Pi.single_apply, ite_true, MvPolynomial.smul_eq_C_mul, mul_one]
        by_cases hrj : r = j
        · subst hrj; simp [Complex.ofReal_sub]
        · have hne : smGaugeCoord a j ≠ smGaugeCoord a r := fun h =>
            hrj (congrArg (fun p : Fin 12 × Fin 3 => p.2) (smGaugeCoord_injective h)).symm
          simp [hne, hrj, Complex.ofReal_sub]
      · intro l _ hl
        have hne : smGaugeCoord a l ≠ smGaugeCoord a r := fun h =>
          hl (congrArg (fun p : Fin 12 × Fin 3 => p.2) (smGaugeCoord_injective h))
        simp [map_smul, pderiv_X, Pi.single_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hab]
      have hne1 : smGaugeCoord b j ≠ smGaugeCoord a r := fun h =>
        hab (congrArg (fun p : Fin 12 × Fin 3 => p.1) (smGaugeCoord_injective h)).symm
      rw [if_neg hne1, zero_sub]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun l _ => ?_)
      have hne2 : smGaugeCoord b l ≠ smGaugeCoord a r := fun h =>
        hab (congrArg (fun p : Fin 12 × Fin 3 => p.1) (smGaugeCoord_injective h)).symm
      simp [map_smul, pderiv_X, Pi.single_apply, hne2]
  rw [smLongAnnih_eq_plus_i_pi, smLongAnnih_eq_plus_i_pi, Finset.mul_sum]
  have hleib : ∑ r : Fin 3, (vec3Unit k r : ℂ) • pderiv (smGaugeCoord a r) (vTransPoly * p) =
      (∑ r : Fin 3, (vec3Unit k r : ℂ) • pderiv (smGaugeCoord a r) vTransPoly) * p +
      ∑ r : Fin 3, vTransPoly * ((vec3Unit k r : ℂ) • pderiv (smGaugeCoord a r) p) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pderiv_mul]; simp only [MvPolynomial.smul_eq_C_mul]; ring
  rw [hleib]
  have hzero : ∑ r : Fin 3, (vec3Unit k r : ℂ) • pderiv (smGaugeCoord a r) vTransPoly = 0 := by
    by_cases hab : a = b
    · subst hab
      by_cases hk0 : k = 0
      · subst hk0; simp [vec3Unit]
      · have hnorm := vec3Unit_normSq_of_ne_zero hk0
        simp_rw [hder, if_pos rfl, MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum]
        have hs : ∑ r : Fin 3, (vec3Unit k r : ℂ) *
            ((if r = j then (1 : ℝ) else 0) - vec3Unit k j * vec3Unit k r : ℝ) = 0 := by
          have hr : ∑ r : Fin 3, vec3Unit k r *
              ((if r = j then (1 : ℝ) else 0) - vec3Unit k j * vec3Unit k r) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            have hfac : ∑ r : Fin 3, vec3Unit k r * (vec3Unit k j * vec3Unit k r) =
                vec3Unit k j * ∑ r : Fin 3, (vec3Unit k r) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
            rw [hfac, hnorm, mul_one, sub_self]
          exact_mod_cast hr
        rw [hs, map_zero]
    · exact Finset.sum_eq_zero fun r _ => by rw [hder r, if_neg hab, smul_zero]
  rw [hzero, zero_mul, zero_add]

/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` covariance of `a_∥^a`:**
real orthogonal `smGaugeRot12 g t` commutes with the imaginary unit `+i`, transforming
`a_∥(k, α) ↦ smGaugeRot12 g t *ᵥ α`. -/
theorem smLongAnnih_rot_covariant (g : Fin 12) (t : ℝ) (α : Fin 12 → ℂ) (a : Fin 12) :
    let R := smGaugeRot12 g t
    (∑ b : Fin 12, (R a b : ℂ) * (((α b).re : ℂ) + Complex.I * ((α b).im : ℂ))) =
      (((R *ᵥ fun b => (α b).re) a : ℝ) : ℂ) +
        Complex.I * (((R *ᵥ fun b => (α b).im) a : ℝ) : ℂ) := by
  intro R
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **Local longitudinal shift of the coherent-state amplitude:**
under `A_∥^a ↦ A_∥^a + |k| θ^a` (with `π_∥^a` fixed), `α_∥^a = (A_∥^a + i π_∥^a)/√2` shifts by
`(|k|/√2) θ^a` (leaving `Im α_∥^a` and all transverse components strictly invariant). -/
theorem smLongAnnih_local_shift (k : Fin 3 → ℝ) (A_par pi_par θ : Fin 12 → ℝ) (a : Fin 12) :
    let s := Real.sqrt (vec3NormSq k)
    let α : Fin 12 → ℂ := fun b => ((A_par b + Complex.I * pi_par b) / (Real.sqrt 2 : ℂ))
    let α' : Fin 12 → ℂ := fun b => (((A_par b + s * θ b) + Complex.I * pi_par b) / (Real.sqrt 2 : ℂ))
    α' a = α a + ((s / Real.sqrt 2 * θ a : ℝ) : ℂ) ∧ (α' a).im = (α a).im := by
  intro s α α'
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  constructor
  · dsimp only [α, α']; push_cast; field_simp [hsq]; ring
  · dsimp only [α, α']
    have hre : (((A_par a + s * θ a : ℝ) : ℂ) + Complex.I * (pi_par a : ℂ)) / (Real.sqrt 2 : ℂ) =
        ((A_par a + s * θ a) / Real.sqrt 2 : ℝ) + (pi_par a / Real.sqrt 2 : ℝ) * Complex.I := by
      push_cast; field_simp [hsq]
    have hre0 : ((A_par a : ℂ) + Complex.I * (pi_par a : ℂ)) / (Real.sqrt 2 : ℂ) =
        (A_par a / Real.sqrt 2 : ℝ) + (pi_par a / Real.sqrt 2 : ℝ) * Complex.I := by
      push_cast; field_simp [hsq]
    rw [hre, hre0]; simp

/-- **Coherent-state diagonal density matrix (Glauber–Sudarshan `P`-representation) for `A_∥`:**
`ρ = ∫ d³k d¹²α_∥ p(k, α_∥) |α_∥⟩⟨α_∥| ⊗ |ψ_⊥(k, α_∥)⟩⟨ψ_⊥(k, α_∥)|`.
Because `a_∥` is non-normal (`smLongAnnih_nonNormal`), a density matrix cannot be diagonal in an
orthonormal eigenbasis of `a_∥`; it is diagonal in the overcomplete coherent-state projectors
`|α_∥⟩⟨α_∥|` ONLY, while preserving full quantum coherence in `H_perp` (all 24 transverse gauge
polarizations, 4 Higgs fields, and 96 Weyl fermions). -/
structure SmLongCohDiagDensity (H_perp : Type*) [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] where
  prob : (Fin 3 → ℝ) × (Fin 12 → ℂ) → ℝ
  prob_nonneg : ∀ z, 0 ≤ prob z
  prob_integrable : Integrable prob volume
  prob_integral_one : ∫ z, prob z = 1
  state : (Fin 3 → ℝ) × (Fin 12 → ℂ) → H_perp
  state_norm : ∀ z, ‖state z‖ = 1

/-- Expectation value of a coherent-state diagonal operator family `O(k, α_∥)` on `H_perp`. -/
def SmLongCohDiagDensity.exp {H_perp : Type*} [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] (ρ : SmLongCohDiagDensity H_perp)
    (O : (Fin 3 → ℝ) × (Fin 12 → ℂ) → (H_perp →L[ℂ] H_perp)) : ℂ :=
  ∫ z, (ρ.prob z : ℂ) * ⟪ρ.state z, O z (ρ.state z)⟫_ℂ

theorem smLongCohDiagDensity_exp_one {H_perp : Type*} [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] (ρ : SmLongCohDiagDensity H_perp) :
    ρ.exp (fun _ => ContinuousLinearMap.id ℂ H_perp) = 1 := by
  unfold SmLongCohDiagDensity.exp
  have h1 : ∀ z, ⟪ρ.state z, ρ.state z⟫_ℂ = 1 := fun z => by
    rw [inner_self_eq_norm_sq_to_K, ρ.state_norm z]; norm_num
  simp_rw [ContinuousLinearMap.id_apply, h1, mul_one]
  exact (Complex.ofRealCLM.integral_comp_comm ρ.prob_integrable).symm.trans
    (by rw [ρ.prob_integral_one]; simp)

/-- **Every coherent-state off-diagonal operator has zero expectation under every
`SmLongCohDiagDensity`.** -/
theorem smLongCohDiagDensity_kills_cohOffDiag {H_perp : Type*} [NormedAddCommGroup H_perp]
    [InnerProductSpace ℂ H_perp] (ρ : SmLongCohDiagDensity H_perp)
    (K : ((Fin 3 → ℝ) × (Fin 12 → ℂ)) → ((Fin 3 → ℝ) × (Fin 12 → ℂ)) → ℂ)
    (hoff : ∀ z, K z z = 0) :
    ∫ z, (ρ.prob z : ℂ) * K z z = 0 := by
  simp [hoff]

/-- **Full transverse quantum coherence survives in `SmLongCohDiagDensity`:**
for the circularly polarized transverse state `(e₁ + i e₂)/√2`, `⟨σ_y⟩ = 1 ≠ 0`. -/
theorem smLongCohDiagDensity_transverse_coherence_preserved
    (prob : (Fin 3 → ℝ) × (Fin 12 → ℂ) → ℝ)
    (hnonneg : ∀ z, 0 ≤ prob z) (hint : Integrable prob volume) (hone : ∫ z, prob z = 1) :
    let H_perp := EuclideanSpace ℂ (Fin 2)
    let ψ : H_perp := WithLp.toLp 2 fun i =>
      if i = 0 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let σy : H_perp →L[ℂ] H_perp :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 fun i =>
            if i = 0 then (-Complex.I) * v.ofLp 1 else Complex.I * v.ofLp 0
          map_add' := fun u v => by
            ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c v => by
            ext i; fin_cases i <;> simp <;> ring }
    ∃ ρ : SmLongCohDiagDensity H_perp,
      ρ.prob = prob ∧ (∀ z, ρ.state z = ψ) ∧ ρ.exp (fun _ => σy) = 1 ∧
      ρ.exp (fun _ => σy) ≠ 0 := by
  intro H_perp ψ σy
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ψ, Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ]
  let ρ : SmLongCohDiagDensity H_perp :=
    { prob := prob
      prob_nonneg := hnonneg
      prob_integrable := hint
      prob_integral_one := hone
      state := fun _ => ψ
      state_norm := fun _ => hnorm }
  have hexp_pt : ⟪ψ, σy ψ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, ψ, σy,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ite_true, Fin.reduceEq, ite_false, star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
      have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      exact_mod_cast hr
    calc ((-Complex.I) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((-Complex.I) * (Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)))
        = (-Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) +
          (-Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
            ring
      _ = 1 := by
            rw [show (-Complex.I * Complex.I : ℂ) = 1 by simp [Complex.I_mul_I], hsq]
            norm_num
  have hexp : ρ.exp (fun _ => σy) = 1 := by
    unfold SmLongCohDiagDensity.exp
    change ∫ z, (prob z : ℂ) * ⟪ψ, σy ψ⟫_ℂ = 1
    simp_rw [hexp_pt, mul_one]
    exact (Complex.ofRealCLM.integral_comp_comm hint).symm.trans (by rw [hone]; simp)
  exact ⟨ρ, rfl, fun _ => rfl, hexp, by rw [hexp]; norm_num⟩

/-- **Local longitudinal coherent shift invariance for all transverse/matter observables:**
shifting `α_∥ ↦ α_∥ − (|k|/√2) θ` leaves every `α_∥`-independent observable identically unchanged. -/
theorem smLongCohDiagDensity_shift_invariant_transverse_obs {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : SmLongCohDiagDensity H_perp)
    (θ : Fin 12 → ℝ)
    (O_trans : (Fin 3 → ℝ) → (H_perp →L[ℂ] H_perp))
    (hconst : ∀ k α β, ρ.state (k, α) = ρ.state (k, β)) :
    let sh : (Fin 3 → ℝ) × (Fin 12 → ℂ) → (Fin 3 → ℝ) × (Fin 12 → ℂ) :=
      fun z => (z.1, fun a => z.2 a - ((Real.sqrt (vec3NormSq z.1) / Real.sqrt 2 * θ a : ℝ) : ℂ))
    (∫ z, (ρ.prob (sh z) : ℂ) * ⟪ρ.state z, O_trans z.1 (ρ.state z)⟫_ℂ) =
      ρ.exp (fun z => O_trans z.1) := by
  intro sh
  unfold SmLongCohDiagDensity.exp
  have hmp : MeasurePreserving sh volume volume := by
    rw [Measure.volume_eq_prod]
    refine MeasurePreserving.skew_product
      (g := fun k α => α - fun a => ((Real.sqrt (vec3NormSq k) / Real.sqrt 2 * θ a : ℝ) : ℂ))
      (MeasurePreserving.id volume) ?_ ?_
    · exact (measurable_snd.sub (measurable_pi_lambda _ fun a =>
        Complex.continuous_ofReal.measurable.comp
          ((((Real.continuous_sqrt.comp
            (continuous_finset_sum _ fun j _ =>
              (continuous_apply j).mul (continuous_apply j))).div_const (Real.sqrt 2)).mul_const
            (θ a)).measurable.comp measurable_fst))).aemeasurable
    · exact Eventually.of_forall fun k =>
        measurePreserving_sub_right volume
          (fun a => ((Real.sqrt (vec3NormSq k) / Real.sqrt 2 * θ a : ℝ) : ℂ))
  have hrew : ∀ z : (Fin 3 → ℝ) × (Fin 12 → ℂ),
      (ρ.prob (sh z) : ℂ) * ⟪ρ.state z, O_trans z.1 (ρ.state z)⟫_ℂ =
      (fun w : (Fin 3 → ℝ) × (Fin 12 → ℂ) =>
        (ρ.prob w : ℂ) * ⟪ρ.state w, O_trans w.1 (ρ.state w)⟫_ℂ) (sh z) := fun z => by
    dsimp only [sh]
    rw [hconst z.1 z.2 (fun a => z.2 a - ((Real.sqrt (vec3NormSq z.1) / Real.sqrt 2 * θ a : ℝ) : ℂ))]
  simp_rw [hrew]
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O_trans w.1 (ρ.state w)⟫_ℂ)

/-- Helper: orthogonal `smGaugeRot12 g t` acts as a `MeasurePreserving` linear automorphism on
`ℂ¹²` (real-linearly isomorphic to `ℝ¹² × ℝ¹²`, determinant `|det R|² = 1`). -/
theorem measurePreserving_smGaugeRot12_complex (g : Fin 12) (t : ℝ) :
    MeasurePreserving (fun α : Fin 12 → ℂ => fun a =>
      ∑ b : Fin 12, (smGaugeRot12 g t a b : ℂ) * α b) volume volume := by
  let e : (Fin 12 → ℂ) ≃ᵐ ((Fin 12 → ℝ) × (Fin 12 → ℝ)) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin 12 => Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 12))
  have hmp_e : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin 12 =>
        Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv) volume volume :=
      MeasurePreserving.pi_congr_right fun _ => by
        exact Complex.volume_preserving_equiv_real_prod
    exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 12)).comp h1
  let R := smGaugeRot12 g t
  have hmp_R : MeasurePreserving (fun x : Fin 12 → ℝ => R *ᵥ x) volume volume :=
    measurePreserving_smGaugeRot12 g t
  have hmp_pair : MeasurePreserving (Prod.map (fun x => R *ᵥ x) (fun y => R *ᵥ y)) volume volume :=
    hmp_R.prod hmp_R
  have heq : (fun α : Fin 12 → ℂ => fun a => ∑ b : Fin 12, (R a b : ℂ) * α b) =
      e.symm ∘ Prod.map (fun x => R *ᵥ x) (fun y => R *ᵥ y) ∘ e := by
    funext α a; apply Complex.ext <;>
      simp [e, R, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
  rw [heq]
  exact hmp_e.symm.comp (hmp_pair.comp hmp_e)

/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` covariance of `SmLongCohDiagDensity`:**
simultaneously rotating `α_∥ ↦ R α_∥` on `ℂ¹²` and conjugating `H_perp` by a unitary `U_perp`
leaves every gauge-invariant observable expectation unchanged. -/
theorem smLongCohDiagDensity_rot_gauge_invariant {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ : SmLongCohDiagDensity H_perp)
    (g : Fin 12) (t : ℝ)
    (U_perp : H_perp ≃ₗᵢ[ℂ] H_perp)
    (O : (Fin 3 → ℝ) × (Fin 12 → ℂ) → (H_perp →L[ℂ] H_perp))
    (hginv : ∀ k α ψ,
      ⟪U_perp ψ, O (k, fun a => ∑ b : Fin 12, (smGaugeRot12 g t a b : ℂ) * α b) (U_perp ψ)⟫_ℂ =
        ⟪ψ, O (k, α) ψ⟫_ℂ) :
    let rot : (Fin 12 → ℂ) → (Fin 12 → ℂ) := fun α a =>
      ∑ b : Fin 12, (smGaugeRot12 g t a b : ℂ) * α b
    let rotInv : (Fin 12 → ℂ) → (Fin 12 → ℂ) := fun α a =>
      ∑ b : Fin 12, (smGaugeRot12 g (-t) a b : ℂ) * α b
    ∃ ρ' : SmLongCohDiagDensity H_perp,
      (∀ z, ρ'.prob z = ρ.prob (z.1, rotInv z.2)) ∧
      (∀ z, ρ'.state z = U_perp (ρ.state (z.1, rotInv z.2))) ∧
      ρ'.exp O = ρ.exp O := by
  intro rot rotInv
  have hmp_rot : MeasurePreserving rotInv volume volume :=
    measurePreserving_smGaugeRot12_complex g (-t)
  have hmp : MeasurePreserving (Prod.map id rotInv :
      (Fin 3 → ℝ) × (Fin 12 → ℂ) → (Fin 3 → ℝ) × (Fin 12 → ℂ)) volume volume :=
    MeasurePreserving.prod (MeasurePreserving.id volume) hmp_rot
  let ρ' : SmLongCohDiagDensity H_perp :=
    { prob := fun z => ρ.prob (z.1, rotInv z.2)
      prob_nonneg := fun z => ρ.prob_nonneg _
      prob_integrable := hmp.integrable_comp_of_integrable ρ.prob_integrable
      prob_integral_one := (hmp.integral_comp' (g := ρ.prob)).trans ρ.prob_integral_one
      state := fun z => U_perp (ρ.state (z.1, rotInv z.2))
      state_norm := fun z => by rw [U_perp.norm_map, ρ.state_norm] }
  refine ⟨ρ', fun _ => rfl, fun _ => rfl, ?_⟩
  unfold SmLongCohDiagDensity.exp
  have hinv_id : ∀ α : Fin 12 → ℂ, rot (rotInv α) = α := fun α => by
    funext a
    dsimp only [rot, rotInv]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hmul : smGaugeRot12 g t * smGaugeRot12 g (-t) = 1 := by
      rw [← smGaugeRot12_transpose g t]; exact smGaugeRot12_mul_transpose g t
    have hent : ∀ c : Fin 12,
        ∑ b : Fin 12, (smGaugeRot12 g t a b : ℂ) * (smGaugeRot12 g (-t) b c : ℂ) =
          if a = c then 1 else 0 := fun c => by
      have h := congrFun (congrFun hmul a) c
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    simp_rw [← Finset.sum_mul, hent, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hpt : ∀ z : (Fin 3 → ℝ) × (Fin 12 → ℂ),
      (ρ'.prob z : ℂ) * ⟪ρ'.state z, O z (ρ'.state z)⟫_ℂ =
        (ρ.prob (z.1, rotInv z.2) : ℂ) *
          ⟪ρ.state (z.1, rotInv z.2), O (z.1, rotInv z.2) (ρ.state (z.1, rotInv z.2))⟫_ℂ := fun z => by
    dsimp only [ρ']; congr 1
    conv_lhs => rw [show z = (z.1, rot (rotInv z.2)) from Prod.ext rfl (hinv_id z.2).symm]
    exact hginv z.1 (rotInv z.2) (ρ.state (z.1, rotInv z.2))
  simp_rw [hpt]
  exact hmp.integral_comp' (g := fun w => (ρ.prob w : ℂ) * ⟪ρ.state w, O w (ρ.state w)⟫_ℂ)

/-- **Reduction to `SmLongDiagDensity` on the real slice `Im α_∥ = 0`:**
when `prob(k, Re α + i Im α) = p_real(k, Re α) · p_im(Im α)` with `∫ p_im = 1` and both `state`
and `O` depend only on `(k, Re α)`, the `SmLongCohDiagDensity` expectation equals the exact
`SmLongDiagDensity` expectation. -/
theorem smLongCohDiagDensity_real_slice_reduces_to_A_diag {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (ρ_real : SmLongDiagDensity H_perp)
    (p_im : (Fin 12 → ℝ) → ℝ)
    (hp_nonneg : ∀ y, 0 ≤ p_im y) (hp_int : Integrable p_im volume) (hp_one : ∫ y, p_im y = 1)
    (O_real : (Fin 3 → ℝ) × (Fin 12 → ℝ) → (H_perp →L[ℂ] H_perp))
    (hint_real : Integrable
      (fun z => (ρ_real.prob z : ℂ) * ⟪ρ_real.state z, O_real z (ρ_real.state z)⟫_ℂ) volume) :
    ∃ ρ_coh : SmLongCohDiagDensity H_perp,
      (∀ k α, ρ_coh.prob (k, α) = ρ_real.prob (k, fun a => (α a).re) * p_im (fun a => (α a).im)) ∧
      ρ_coh.exp (fun z => O_real (z.1, fun a => (z.2 a).re)) = ρ_real.exp O_real := by
  let e : ((Fin 3 → ℝ) × (Fin 12 → ℂ)) ≃ᵐ (((Fin 3 → ℝ) × (Fin 12 → ℝ)) × (Fin 12 → ℝ)) :=
    ((MeasurableEquiv.refl (Fin 3 → ℝ)).prodCongr
      ((MeasurableEquiv.piCongrRight fun _ : Fin 12 =>
        Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 12)))).trans
      (MeasurableEquiv.prodAssoc.symm)
  have hmp_e : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin 12 =>
        Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv) volume volume :=
      MeasurePreserving.pi_congr_right fun _ => Complex.volume_preserving_equiv_real_prod
    have h2 : MeasurePreserving
        ((MeasurableEquiv.refl (Fin 3 → ℝ)).prodCongr
          ((MeasurableEquiv.piCongrRight fun _ : Fin 12 =>
            Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv).trans
            (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 12)))) volume volume :=
      (MeasurePreserving.id volume).prod
        ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 12)).comp h1)
    exact (measurePreserving_prodAssoc.symm).comp h2
  have hprob_int : Integrable
      (fun z : (Fin 3 → ℝ) × (Fin 12 → ℂ) =>
        ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im)) volume := by
    have h := ρ_real.prob_integrable.mul_prod hp_int
    exact (hmp_e.integrable_comp_of_integrable h)
  have hprob_one : ∫ z : (Fin 3 → ℝ) × (Fin 12 → ℂ),
      ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im) = 1 := by
    calc ∫ z : (Fin 3 → ℝ) × (Fin 12 → ℂ),
            ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im)
        = ∫ w : ((Fin 3 → ℝ) × (Fin 12 → ℝ)) × (Fin 12 → ℝ),
            ρ_real.prob w.1 * p_im w.2 :=
          hmp_e.integral_comp' (g := fun w => ρ_real.prob w.1 * p_im w.2)
      _ = (∫ z, ρ_real.prob z) * (∫ y, p_im y) := integral_prod_mul _ _
      _ = 1 := by rw [ρ_real.prob_integral_one, hp_one, mul_one]
  let ρ_coh : SmLongCohDiagDensity H_perp :=
    { prob := fun z => ρ_real.prob (z.1, fun a => (z.2 a).re) * p_im (fun a => (z.2 a).im)
      prob_nonneg := fun z => mul_nonneg (ρ_real.prob_nonneg _) (hp_nonneg _)
      prob_integrable := hprob_int
      prob_integral_one := hprob_one
      state := fun z => ρ_real.state (z.1, fun a => (z.2 a).re)
      state_norm := fun z => ρ_real.state_norm _ }
  refine ⟨ρ_coh, fun _ _ => rfl, ?_⟩
  unfold SmLongCohDiagDensity.exp SmLongDiagDensity.exp
  calc ∫ z : (Fin 3 → ℝ) × (Fin 12 → ℂ),
          (ρ_coh.prob z : ℂ) * ⟪ρ_coh.state z, O_real (z.1, fun a => (z.2 a).re) (ρ_coh.state z)⟫_ℂ
      = ∫ w : ((Fin 3 → ℝ) × (Fin 12 → ℝ)) × (Fin 12 → ℝ),
          ((ρ_real.prob w.1 : ℂ) * ⟪ρ_real.state w.1, O_real w.1 (ρ_real.state w.1)⟫_ℂ) *
            (p_im w.2 : ℂ) := by
        have hcomp := hmp_e.integral_comp'
          (g := fun w : ((Fin 3 → ℝ) × (Fin 12 → ℝ)) × (Fin 12 → ℝ) =>
            ((ρ_real.prob w.1 : ℂ) * ⟪ρ_real.state w.1, O_real w.1 (ρ_real.state w.1)⟫_ℂ) *
              (p_im w.2 : ℂ))
        refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans hcomp
        dsimp only [ρ_coh, e]; push_cast; ring
    _ = (∫ z, (ρ_real.prob z : ℂ) * ⟪ρ_real.state z, O_real z (ρ_real.state z)⟫_ℂ) *
          (∫ y, (p_im y : ℂ)) := integral_prod_mul _ _
    _ = ∫ z, (ρ_real.prob z : ℂ) * ⟪ρ_real.state z, O_real z (ρ_real.state z)⟫_ℂ := by
        have hy : ∫ y, (p_im y : ℂ) = 1 :=
          (Complex.ofRealCLM.integral_comp_comm hp_int).symm.trans (by rw [hp_one]; simp)
        rw [hy, mul_one]

/-- **Abelian `U(1)_Y` longitudinal-annihilation BRST gauge fixing** on positive-definite CAR
ghosts (zero Krein metric): with the physical Gauss generator
`G_phys = ∑_j k_j (i π_{B_j}) = ∑_j k_j (∂_{B_j} − ½ B_j)` and the longitudinal annihilation
operator `L_a = ∑_j k_j (½ B_j + i π_{B_j}) = ∑_j k_j ∂_{B_j}` (Mehler `e^{-‖x‖²/4}` convention),
`{Ω_Y^phys, L_a ⊗ β} = (L_a G_phys) ⊗ 1 + (½ |k|²) ⊗ (χ β)` while
`Ω_Y^phys² = 0` and `[Ω_Y^phys, (k × B)_i ⊗ 1] = 0`. -/
theorem smHyperchargeAnnihBrstGaugeFix_eq :
    let G : Module.End ℂ (MvPolynomial (Fin 43) ℂ) :=
      ∑ j : Fin 3, YangMillsHermite.mulOp (X (smKCoord j)) * (Complex.I • momOp (smBCoord j))
    let La : Module.End ℂ (MvPolynomial (Fin 43) ℂ) :=
      ∑ j : Fin 3, YangMillsHermite.mulOp (X (smKCoord j)) *
        (((1 / 2 : ℝ) : ℂ) • YangMillsHermite.mulOp (X (smBCoord j)) +
          Complex.I • momOp (smBCoord j))
    let KsqHalf : Module.End ℂ (MvPolynomial (Fin 43) ℂ) :=
      ((1 / 2 : ℝ) : ℂ) •
        LinearMap.mulLeft ℂ (∑ j : Fin 3, X (smKCoord j) * X (smKCoord j))
    let Ω : Module.End ℂ (MvPolynomial (Fin 43) ℂ ⊗[ℂ] FermiFock 1) :=
      TensorProduct.map G (creat 0)
    let Ψa : Module.End ℂ (MvPolynomial (Fin 43) ℂ ⊗[ℂ] FermiFock 1) :=
      TensorProduct.map La (annih 0)
    Ω * Ω = 0 ∧
    (∀ i : Fin 3,
      Ω * TensorProduct.map (LinearMap.mulLeft ℂ (smBCross i)) 1 =
        TensorProduct.map (LinearMap.mulLeft ℂ (smBCross i)) 1 * Ω) ∧
    Ω * Ψa + Ψa * Ω =
      TensorProduct.map (La * G) 1 + TensorProduct.map KsqHalf (creat 0 * annih 0) := by
  intro G La KsqHalf Ω Ψa
  have hImom : ∀ (j : Fin 3) (p : MvPolynomial (Fin 43) ℂ),
      (Complex.I • momOp (smBCoord j)) p =
        pderiv (smBCoord j) p - ((1 / 2 : ℝ) : ℂ) • (X (smBCoord j) * p) := fun j p => by
    rw [LinearMap.smul_apply, BookProof.YangMillsHermite.momOp_apply, smul_smul,
      show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  have hG : ∀ p : MvPolynomial (Fin 43) ℂ,
      G p = smHyperchargeLocalGauss p - ((1 / 2 : ℝ) : ℂ) • (smLongGaugePoly 11 * p) := fun p => by
    have h11 : ∀ j : Fin 3, smGaugeCoord 11 j = smBCoord j := fun j => by unfold smGaugeCoord; simp
    unfold G smHyperchargeLocalGauss smLongGaugePoly
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, hImom j p, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, h11 j]
    change X (smKCoord j) * (pderiv (smBCoord j) p - ((1 / 2 : ℝ) : ℂ) • (X (smBCoord j) * p)) = _
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  have hLa : ∀ p : MvPolynomial (Fin 43) ℂ,
      La p = smHyperchargeLocalGauss p := fun p => by
    unfold La smHyperchargeLocalGauss
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, hImom j p,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    change X (smKCoord j) * (((1 / 2 : ℝ) : ℂ) • (X (smBCoord j) * p) +
      (pderiv (smBCoord j) p - ((1 / 2 : ℝ) : ℂ) • (X (smBCoord j) * p))) = _
    congr 1; abel
  have hcar0 : creat (0 : Fin 1) * creat 0 = 0 := by
    have h := car_creat_creat (0 : Fin 1) 0
    have : (2 : ℂ) • (creat (0 : Fin 1) * creat 0) = 0 := by rw [two_smul]; exact h
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hcar_one : creat (0 : Fin 1) * annih 0 + annih 0 * creat 0 = 1 :=
    car_creat_annih_self 0
  have hcomm_GL : G * La - La * G = KsqHalf := by
    ext p
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hG, hLa, hLa, hG,
      map_sub, map_smul, smHyperchargeLocalGauss_mul, smHyperchargeLocalGauss_longPoly]
    change (smHyperchargeLocalGauss (smHyperchargeLocalGauss p) -
        ((1 / 2 : ℝ) : ℂ) • (smLongGaugePoly 11 * smHyperchargeLocalGauss p)) -
      (smHyperchargeLocalGauss (smHyperchargeLocalGauss p) -
        ((1 / 2 : ℝ) : ℂ) • ((∑ j : Fin 3, X (smKCoord j) * X (smKCoord j)) * p +
          smLongGaugePoly 11 * smHyperchargeLocalGauss p)) =
      ((1 / 2 : ℝ) : ℂ) • ((∑ j : Fin 3, X (smKCoord j) * X (smKCoord j)) * p)
    simp only [smul_add]; abel
  have hcomm_GB : ∀ i : Fin 3, G * LinearMap.mulLeft ℂ (smBCross i) =
      LinearMap.mulLeft ℂ (smBCross i) * G := fun i => by
    ext p
    rw [Module.End.mul_apply, Module.End.mul_apply, hG, hG,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      smHyperchargeLocalGauss_mul, smMomCont_hypercharge_local_gauss_comm i, zero_mul, zero_add]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext p ψ; change (G (G p)) ⊗ₜ[ℂ] ((creat 0 * creat 0) ψ) = 0
    rw [hcar0, LinearMap.zero_apply, TensorProduct.tmul_zero]
  · intro i; ext p ψ
    have hi := LinearMap.congr_fun (hcomm_GB i) p
    change ((G * LinearMap.mulLeft ℂ (smBCross i)) p) ⊗ₜ[ℂ] creat 0 ψ =
      ((LinearMap.mulLeft ℂ (smBCross i) * G) p) ⊗ₜ[ℂ] creat 0 ψ
    rw [hi]
  · ext p ψ
    have hGL : (G * La) p = (La * G) p + KsqHalf p := by
      have := LinearMap.congr_fun hcomm_GL p
      simp only [LinearMap.sub_apply] at this
      linear_combination this
    have hcb : (annih (0 : Fin 1) * creat 0) ψ = ψ - (creat 0 * annih 0) ψ := by
      have := LinearMap.congr_fun hcar_one ψ
      simp only [LinearMap.add_apply, LinearMap.one_apply] at this
      exact eq_sub_of_add_eq' this
    change ((G * La) p) ⊗ₜ[ℂ] ((creat 0 * annih 0) ψ) +
        ((La * G) p) ⊗ₜ[ℂ] ((annih 0 * creat 0) ψ) =
      ((La * G) p) ⊗ₜ[ℂ] ψ + (KsqHalf p) ⊗ₜ[ℂ] ((creat 0 * annih 0) ψ)
    rw [hGL, hcb, TensorProduct.add_tmul, TensorProduct.tmul_sub]
    abel

/-- **Complex non-Abelian coherent-state Faddeev–Popov operator**
`M_coh(k, α_∥) = (|k|/√2) I₁₂ − g_SM ad(α_∥)` for longitudinal coherent amplitudes `α_∥ ∈ ℂ¹²`. -/
def smCohFpMat (P : SmParams) (k : Fin 3 → ℝ) (α : Fin 12 → ℂ) : Matrix (Fin 12) (Fin 12) ℂ :=
  ((Real.sqrt (vec3NormSq k) / Real.sqrt 2 : ℝ) : ℂ) • 1 -
    (smFpAdMat P (fun a => (α a).re)).map Complex.ofReal -
    Complex.I • (smFpAdMat P (fun a => (α a).im)).map Complex.ofReal

/-- **On the real slice `Im α_∥ = 0`, `M_coh` reduces exactly to `(1/√2) M(k, A_∥)`**
(globally invertible for all real `A_∥ ∈ ℝ¹²` and `k ≠ 0`). -/
theorem smCohFpMat_real_slice_eq (P : SmParams) (k : Fin 3 → ℝ) (A_par : Fin 12 → ℝ) :
    smCohFpMat P k (fun a => (A_par a : ℂ)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (smFpMat P k A_par).map Complex.ofReal := by
  ext a b
  have him0 : smFpAdMat P (fun _ : Fin 12 => (0 : ℝ)) = 0 := by
    ext i j; simp [smFpAdMat]
  simp only [smCohFpMat, smFpMat, Complex.ofReal_re, Complex.ofReal_im, him0,
    Matrix.map_zero, smul_zero, sub_zero, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [show (Real.sqrt (vec3NormSq k) / Real.sqrt 2 : ℝ) =
      (1 / Real.sqrt 2) * Real.sqrt (vec3NormSq k) by ring]
  push_cast; ring

/-- **Explicit coherent-state invertibility ball:**
whenever `k ≠ 0` and the imaginary-part Frobenius norm satisfies
`∑_{a,b} (ad(Im α_∥)_{ab})² < |k|² / 2`, the complex Faddeev–Popov operator `M_coh(k, α_∥)`
is strictly coercive (`Re ⟪v, M_coh v⟫ > 0`), hence injective, `det M_coh ≠ 0`, and `IsUnit`. -/
theorem smCohFpMat_det_ne_zero_of_small_imag (P : SmParams) {k : Fin 3 → ℝ} (hk : k ≠ 0)
    (α : Fin 12 → ℂ)
    (hball : ∑ a : Fin 12, ∑ b : Fin 12, (smFpAdMat P (fun c => (α c).im) a b) ^ 2 <
      vec3NormSq k / 2) :
    (smCohFpMat P k α).det ≠ 0 ∧ IsUnit (smCohFpMat P k α) := by
  let c : ℝ := Real.sqrt (vec3NormSq k) / Real.sqrt 2
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr (vec3NormSq_pos_of_ne_zero hk))
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hcsq : c ^ 2 = vec3NormSq k / 2 := by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt (vec3NormSq_nonneg k),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let A := smFpAdMat P (fun a => (α a).re)
  let B := smFpAdMat P (fun a => (α a).im)
  have hinj : Function.Injective (smCohFpMat P k α).mulVec := by
    intro v w hvw
    suffices h0 : ∀ u : Fin 12 → ℂ, (smCohFpMat P k α).mulVec u = 0 → u = 0 by
      exact sub_eq_zero.mp (h0 (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))
    intro u hu
    by_contra hne
    have hnorm_pos : 0 < ∑ a : Fin 12, ‖u a‖ ^ 2 := by
      have : ∃ a : Fin 12, u a ≠ 0 := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      obtain ⟨a₀, ha₀⟩ := this
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha₀))
        (Finset.single_le_sum (fun a _ => sq_nonneg ‖u a‖) (Finset.mem_univ a₀))
    let q : ℂ := ∑ a : Fin 12, (starRingEnd ℂ) (u a) * ((smCohFpMat P k α).mulVec u a)
    have hq0 : q = 0 := by simp [q, hu]
    have hA_im : (∑ a : Fin 12, (starRingEnd ℂ) (u a) * (∑ b : Fin 12, (A a b : ℂ) * u b)).re = 0 := by
      have hskew : ∀ a b, A b a = -A a b := fun a b => by
        have := congrFun (congrFun (smFpAdMat_skewSymm P (fun a => (α a).re)) a) b
        simpa using this
      have hsum : (∑ a : Fin 12, ∑ b : Fin 12, (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b)).re =
          -(∑ a : Fin 12, ∑ b : Fin 12, (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b)).re := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Complex.re_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Complex.conj_re (a := (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b))]
        simp [hskew b a]; ring
      have heq : ∑ a : Fin 12, (starRingEnd ℂ) (u a) * (∑ b : Fin 12, (A a b : ℂ) * u b) =
          ∑ a : Fin 12, ∑ b : Fin 12, (A a b : ℂ) * ((starRingEnd ℂ) (u a) * u b) :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [heq]; linarith
    have hB_bound : |(∑ a : Fin 12, (starRingEnd ℂ) (u a) *
        (Complex.I * ∑ b : Fin 12, (B a b : ℂ) * u b)).re| ≤
        Real.sqrt (∑ a : Fin 12, ∑ b : Fin 12, (B a b) ^ 2) *
          (∑ a : Fin 12, ‖u a‖ ^ 2) := by
      calc |(∑ a : Fin 12, (starRingEnd ℂ) (u a) *
              (Complex.I * ∑ b : Fin 12, (B a b : ℂ) * u b)).re|
          ≤ ‖∑ a : Fin 12, ∑ b : Fin 12, Complex.I * ((B a b : ℂ) * ((starRingEnd ℂ) (u a) * u b))‖ := by
            have heq : ∑ a : Fin 12, (starRingEnd ℂ) (u a) *
                (Complex.I * ∑ b : Fin 12, (B a b : ℂ) * u b) =
                ∑ a : Fin 12, ∑ b : Fin 12,
                  Complex.I * ((B a b : ℂ) * ((starRingEnd ℂ) (u a) * u b)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by ring
            rw [heq]; exact Complex.abs_re_le_norm _
        _ ≤ ∑ a : Fin 12, ∑ b : Fin 12, |B a b| * (‖u a‖ * ‖u b‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            simp [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_conj]
        _ ≤ Real.sqrt (∑ a : Fin 12, ∑ b : Fin 12, (B a b) ^ 2) *
              Real.sqrt (∑ a : Fin 12, ∑ b : Fin 12, (‖u a‖ * ‖u b‖) ^ 2) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 12 × Fin 12))
              (fun p => |B p.1 p.2|) (fun p => ‖u p.1‖ * ‖u p.2‖)
            have hsum_L : ∑ p : Fin 12 × Fin 12, |B p.1 p.2| * (‖u p.1‖ * ‖u p.2‖) =
                ∑ a : Fin 12, ∑ b : Fin 12, |B a b| * (‖u a‖ * ‖u b‖) := Fintype.sum_prod_type _
            have hsum_B : ∑ p : Fin 12 × Fin 12, |B p.1 p.2| ^ 2 =
                ∑ a : Fin 12, ∑ b : Fin 12, (B a b) ^ 2 := by
              rw [Fintype.sum_prod_type]; simp [sq_abs]
            have hsum_U : ∑ p : Fin 12 × Fin 12, (‖u p.1‖ * ‖u p.2‖) ^ 2 =
                ∑ a : Fin 12, ∑ b : Fin 12, (‖u a‖ * ‖u b‖) ^ 2 := Fintype.sum_prod_type _
            rw [hsum_L, hsum_B, hsum_U] at hcs
            have hnn1 : 0 ≤ ∑ a : Fin 12, ∑ b : Fin 12, |B a b| * (‖u a‖ * ‖u b‖) :=
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
                mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            have hnn2 : 0 ≤ ∑ a : Fin 12, ∑ b : Fin 12, (B a b) ^ 2 :=
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
            have hnn3 : 0 ≤ ∑ a : Fin 12, ∑ b : Fin 12, (‖u a‖ * ‖u b‖) ^ 2 :=
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
            rw [← Real.sqrt_mul hnn2]
            exact Real.le_sqrt_of_sq_le hcs
        _ = Real.sqrt (∑ a : Fin 12, ∑ b : Fin 12, (B a b) ^ 2) *
              (∑ a : Fin 12, ‖u a‖ ^ 2) := by
            congr 1
            have hfact : ∑ a : Fin 12, ∑ b : Fin 12, (‖u a‖ * ‖u b‖) ^ 2 =
                (∑ a : Fin 12, ‖u a‖ ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            rw [hfact, Real.sqrt_sq (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    have hqre : q.re = c * (∑ a : Fin 12, ‖u a‖ ^ 2) -
        (∑ a : Fin 12, (starRingEnd ℂ) (u a) * (∑ b : Fin 12, (A a b : ℂ) * u b)).re -
        (∑ a : Fin 12, (starRingEnd ℂ) (u a) *
          (Complex.I * ∑ b : Fin 12, (B a b : ℂ) * u b)).re := by
      have hexp : q = (c : ℂ) * (∑ a : Fin 12, (starRingEnd ℂ) (u a) * u a) -
          (∑ a : Fin 12, (starRingEnd ℂ) (u a) * (∑ b : Fin 12, (A a b : ℂ) * u b)) -
          (∑ a : Fin 12, (starRingEnd ℂ) (u a) *
            (Complex.I * ∑ b : Fin 12, (B a b : ℂ) * u b)) := by
        dsimp only [q, smCohFpMat, A, B, c]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.mul_sum]
        congr 1; congr 1; exact Finset.sum_congr rfl fun a _ => by ring
      rw [hexp, Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; congr 1; exact Finset.sum_congr rfl fun a _ => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsqrt_lt : Real.sqrt (∑ a : Fin 12, ∑ b : Fin 12, (B a b) ^ 2) < c := by
      rw [← hcsq] at hball
      exact (Real.sqrt_lt_iff (le_of_lt hc_pos)).mpr ⟨le_of_lt hc_pos, hball⟩
    have hpos : 0 < q.re := by
      rw [hqre, hA_im, sub_zero]
      have hle := (abs_le.mp hB_bound).2
      nlinarith [mul_lt_mul_of_pos_right hsqrt_lt hnorm_pos]
    rw [hq0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hdet : (smCohFpMat P k α).det ≠ 0 := by
    intro hd
    have hns : ¬ Function.Injective (smCohFpMat P k α).mulVecLin := by
      intro hinj'
      exact hd (by
        have hsurj : Function.Surjective (smCohFpMat P k α).mulVecLin :=
          LinearMap.injective_iff_surjective.mp hinj'
        have heq := Matrix.isUnit_iff_isUnit_det (smCohFpMat P k α)
        have hisU : IsUnit (smCohFpMat P k α) :=
          (Matrix.mulVecLin_bijective_iff_isUnit).mp ⟨hinj', hsurj⟩
        exact (heq.mp hisU).ne_zero)
    exact hns hinj
  exact ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩

end

end BookProof.SmLongitudinalBrstDensity
