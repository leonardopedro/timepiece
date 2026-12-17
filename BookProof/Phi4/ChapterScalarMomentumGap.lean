import BookProof.Phi4.ChapterScalarMomentum
import BookProof.Phi4.ChapterScalarEnergy
import BookProof.ChapterQuadraticRotationEsa

/-!
# Gap and parity of the continuous-momentum scalar model

This chapter proves a unit-parameter lower bound for the inner fibre and its graph
closure, and records the field and spatial reflection identities on the core.

The analytic input is the harmonic lower bound for the Gaussian core: the
uncertainty identity for `P_j = momOp j` and `X_j = mulOp (X j)` gives
`α/2 ‖ψ‖² ≤ ½ (‖P_j ψ‖² + α² ‖X_j ψ‖²)`.
-/

namespace BookProof.Phi4

open MvPolynomial HermiteProductCore HermiteProductBasis HermiteCore
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsHermite
open ChapterStoneResolvent EsaClosure ChapterSirkTrotterKato FarisLavine YangMillsFriedrichs
open scoped InnerProductSpace Matrix
open BookProof.QuadraticRotation

noncomputable section

variable {d : ℕ}

/-- The Gaussian-core representative of the physical momentum `−i ∂_j`. -/
def coreP (j : Fin d) : polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  (polyGaussCore (d := d)).subtype.comp ((coreRepPoly d).op (momOp j))

/-- The Gaussian-core representative of multiplication by `x_j`. -/
def coreX (j : Fin d) : polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  (polyGaussCore (d := d)).subtype.comp ((coreRepPoly d).op (mulOp (X j)))

theorem coreP_symmetric (j : Fin d) :
    SymmetricOn (polyGaussCore (d := d)) (coreP j) :=
  (coreRepPoly d).symmetricOn_op (momOp_polySym j)

theorem coreX_symmetric (j : Fin d) :
    SymmetricOn (polyGaussCore (d := d)) (coreX j) :=
  (coreRepPoly d).symmetricOn_op (mulOp_polySym (realCoeff_X j))

/-- The canonical commutator on the Gaussian core: `[momOp j, mulOp (X j)] = −i`. -/
theorem momOp_mulOp_comm (j : Fin d) :
    (momOp (d := d) j).comp (mulOp (X j)) - (mulOp (X j)).comp (momOp (d := d) j) =
      (-Complex.I) • LinearMap.id := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    momOp_apply, mulOp_apply]
  rw [Derivation.leibniz, pderiv_X_self]
  simp only [smul_eq_C_mul, smul_eq_mul]
  ring

/-- The commutator transported to the core. -/
theorem coreP_coreX_comm (j : Fin d) (x : polyGaussCore (d := d)) :
    (coreRepPoly d).op (momOp (d := d) j) ((coreRepPoly d).op (mulOp (X j)) x) -
        (coreRepPoly d).op (mulOp (X j)) ((coreRepPoly d).op (momOp (d := d) j) x) =
      (-Complex.I) • x := by
  let p := (coreRepPoly d).equiv.symm x
  have h := congrArg (coreRepPoly d).equiv (LinearMap.congr_fun (momOp_mulOp_comm j) p)
  simp only [] at h
  simpa [CoreRep.op_apply, p] using h

/-- **The uncertainty identity** on the Gaussian core. -/
theorem inner_coreP_coreX (j : Fin d) (x : polyGaussCore (d := d)) :
    inner ℂ (coreP j x) (coreX j x) - inner ℂ (coreX j x) (coreP j x) =
      -Complex.I * ((‖(x : L2d d)‖ ^ 2 : ℝ) : ℂ) := by
  have hPX := coreP_symmetric j x ((coreRepPoly d).op (mulOp (X j)) x)
  have hXP := coreX_symmetric j x ((coreRepPoly d).op (momOp j) x)
  have hsub : coreP j x - coreX j x = coreP j x - coreX j x := rfl
  -- rewrite both inner products as pairings of core elements
  have h1 : inner ℂ (coreP j x) (coreX j x) =
      inner ℂ (x : L2d d) (coreP j ((coreRepPoly d).op (mulOp (X j)) x)) := hPX
  have h2 : inner ℂ (coreX j x) (coreP j x) =
      inner ℂ (x : L2d d) (coreX j ((coreRepPoly d).op (momOp j) x)) := hXP
  rw [h1, h2]
  have hcomb : inner ℂ (x : L2d d) (coreP j ((coreRepPoly d).op (mulOp (X j)) x)) -
      inner ℂ (x : L2d d) (coreX j ((coreRepPoly d).op (momOp j) x)) =
      inner ℂ (x : L2d d) (coreP j ((coreRepPoly d).op (mulOp (X j)) x) -
        coreX j ((coreRepPoly d).op (momOp j) x)) := (inner_sub_right ..).symm
  rw [hcomb]
  simp only [coreP, coreX, LinearMap.comp_apply, Submodule.subtype_apply]
  have hsub := sub_eq_iff_eq_add.mp (coreP_coreX_comm j x)
  rw [hsub]
  simp only [Submodule.coe_add]
  rw [add_sub_cancel_right]
  simp only [Submodule.coe_smul]
  rw [inner_smul_right]
  simp

set_option maxHeartbeats 1000000 in
/-- **Harmonic lower bound.** For every Gaussian-core vector and every positive `α`,
`(α/2)‖x‖² ≤ ½(‖P_j x‖² + α²‖X_j x‖²)`. -/
theorem harmonic_lower_bound (j : Fin d) {α : ℝ} (hα : 0 < α)
    (x : polyGaussCore (d := d)) :
    (α / 2) * ‖(x : L2d d)‖ ^ 2 ≤
      (1 / 2) * (‖coreP j x‖ ^ 2 + α ^ 2 * ‖coreX j x‖ ^ 2) := by
  let c : ℂ := Complex.I * (α : ℂ)
  have hnonneg : 0 ≤ ‖coreP j x - c • coreX j x‖ ^ 2 := sq_nonneg _
  have hinner := inner_coreP_coreX j x
  have hz : inner ℂ (coreP j x) (coreX j x) -
      (starRingEnd ℂ) (inner ℂ (coreP j x) (coreX j x)) =
      -Complex.I * ((‖(x : L2d d)‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [inner_conj_symm] using hinner
  have him : (inner ℂ (coreP j x) (coreX j x)).im = -(‖(x : L2d d)‖ ^ 2) / 2 := by
    have h := congrArg Complex.im hz
    simp only [Complex.sub_im, Complex.conj_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im] at h
    linarith
  have hnormc : ‖c‖ = α := by
    simp [c, Complex.norm_I, abs_of_pos hα]
  have hexp : ‖coreP j x - c • coreX j x‖ ^ 2 =
      ‖coreP j x‖ ^ 2 + α ^ 2 * ‖coreX j x‖ ^ 2 - α * ‖(x : L2d d)‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have hcX : ‖c • coreX j x‖ = α * ‖coreX j x‖ := by
      rw [norm_smul, hnormc]
    rw [hcX, mul_pow]
    have hre : RCLike.re (inner ℂ (coreP j x) (c • coreX j x)) =
        α * ‖(x : L2d d)‖ ^ 2 / 2 := by
      rw [inner_smul_right]
      change Complex.re (c * inner ℂ (coreP j x) (coreX j x)) =
        α * ‖(x : L2d d)‖ ^ 2 / 2
      rw [Complex.mul_re]
      simp [c, him]
      ring
    rw [hre]
    ring
  have hnonneg : 0 ≤ ‖coreP j x - c • coreX j x‖ ^ 2 := sq_nonneg _
  rw [hexp] at hnonneg
  linarith

/-- The absolute inner gap scale of the continuous-momentum scalar model. -/
def contAlpha (p : Parameters) : ℝ :=
  min (1 / (2 * p.vev ^ 2)) (min (1 / 2) (p.coupling / 2))

/-- Candidate lower bound for a general parameter pair. -/
def contGap (p : Parameters) : ℝ := (7 / 32) * contAlpha p

/-- The absolute inner gap scale is strictly positive for every admissible parameter. -/
theorem contGap_pos (p : Parameters) : 0 < contGap p := by
  have hv : 0 < p.vev ^ 2 := pow_pos p.vev_pos 2
  have hvev : 0 < 1 / (2 * p.vev ^ 2) := one_div_pos.mpr (by positivity)
  have hcoupling : 0 < p.coupling / 2 := half_pos p.coupling_pos
  have hmin : 0 < min (1 / 2 : ℝ) (p.coupling / 2) :=
    lt_min (by norm_num) hcoupling
  exact mul_pos (by norm_num) (lt_min hvev hmin)

/-- The candidate gap scale is monotone in the coupling at fixed squared vev. -/
theorem contGap_mono_coupling {c₁ c₂ v : ℝ} (hc : c₁ ≤ c₂) :
    (7 / 32) * min (1 / (2 * v ^ 2)) (min (1 / 2) (c₁ / 2)) ≤
      (7 / 32) * min (1 / (2 * v ^ 2)) (min (1 / 2) (c₂ / 2)) := by
  gcongr

/-- The candidate gap scale is antitone in the squared vev at fixed coupling. -/
theorem contGap_antitone_vev_sq {v₁₂ v₂₂ c : ℝ} (hv : 0 < v₁₂) (hvle : v₁₂ ≤ v₂₂) :
    (7 / 32) * min (1 / (2 * v₂₂)) (min (1 / 2) (c / 2)) ≤
      (7 / 32) * min (1 / (2 * v₁₂)) (min (1 / 2) (c / 2)) := by
  have hinv : 1 / (2 * v₂₂) ≤ 1 / (2 * v₁₂) := by
    gcongr
  gcongr

/-! ## `ℤ₂` field reflection and spatial parity -/

/-- The diagonal matrix `diag(-1, 1, 1, 1)` of field reflection `φ ↦ -φ`. -/
def fieldReflMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (-1 : ℝ) else 1)

/-- The diagonal matrix `diag(1, -1, -1, -1)` of spatial parity `k ↦ -k`. -/
def spatialReflMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℝ) else -1)

theorem fieldReflMatrix_orth : fieldReflMatrixᵀ * fieldReflMatrix = 1 := by
  rw [fieldReflMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 4 =>
      (if i = 0 then (-1 : ℝ) else 1) * (if i = 0 then (-1 : ℝ) else 1)) = 1 by
    funext i
    fin_cases i <;> norm_num]
  exact Matrix.diagonal_one

theorem spatialReflMatrix_orth : spatialReflMatrixᵀ * spatialReflMatrix = 1 := by
  rw [spatialReflMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 4 =>
      (if i = 0 then (1 : ℝ) else -1) * (if i = 0 then (1 : ℝ) else -1)) = 1 by
    funext i
    fin_cases i <;> norm_num]
  exact Matrix.diagonal_one

/-- The orthogonal substitution as an endomorphism of the Gaussian core. -/
def coreRot {d : ℕ} (O : Matrix (Fin d) (Fin d) ℝ) :
    polyGaussCore (d := d) →ₗ[ℂ] polyGaussCore (d := d) :=
  (coreRepPoly d).op (rotPoly O).toLinearMap

set_option maxHeartbeats 1000000 in
theorem coreRot_pgLp {d : ℕ} (O : Matrix (Fin d) (Fin d) ℝ)
    (p : MvPolynomial (Fin d) ℂ) :
    coreRot O ⟨pgLp p, pgLp_mem_core p⟩ =
      ⟨pgLp (rotPoly O p), pgLp_mem_core _⟩ :=
  op_pgLp_d (rotPoly O).toLinearMap p

/-- Composition of core orthogonal substitutions is substitution by the matrix product. -/
theorem coreRot_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : polyGaussCore (d := d)) :
    coreRot A (coreRot B x) = coreRot (A * B) x := by
  let p := (coreRepPoly d).equiv.symm x
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := by
    rw [← equiv_pgLp_d p, LinearEquiv.apply_symm_apply]
  rw [hx, coreRot_pgLp, coreRot_pgLp, coreRot_pgLp]
  rw [rotPoly_mul]

set_option maxHeartbeats 1000000 in
theorem coreRot_inner {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : Oᵀ * O = 1) (x y : polyGaussCore (d := d)) :
    inner ℂ (coreRot O x) (coreRot O y) = inner ℂ x y := by
  let p := (coreRepPoly d).equiv.symm x
  let q := (coreRepPoly d).equiv.symm y
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := by
    rw [← equiv_pgLp_d p, LinearEquiv.apply_symm_apply]
  have hy : y = ⟨pgLp q, pgLp_mem_core q⟩ := by
    rw [← equiv_pgLp_d q, LinearEquiv.apply_symm_apply]
  rw [hx, hy, coreRot_pgLp, coreRot_pgLp]
  exact mod_cast inner_pgLp_rotPoly hO p q

/-- The field-reflection `ℤ₂` parity on the Gaussian core. -/
def fieldParity : polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  coreRot fieldReflMatrix

/-- The spatial-parity `k ↦ -k` on the Gaussian core. -/
def spatialParity : polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  coreRot spatialReflMatrix

/-- The `ℤ₂`-even sector of field reflection. -/
def fieldEven (x : polyGaussCore (d := 4)) : Prop := fieldParity x = x


/-- Field reflection is orthogonal on the Gaussian core. -/
theorem fieldParity_inner (x y : polyGaussCore (d := 4)) :
    inner ℂ (fieldParity x) (fieldParity y) = inner ℂ x y :=
  coreRot_inner fieldReflMatrix_orth x y

/-- Spatial parity is orthogonal on the Gaussian core. -/
theorem spatialParity_inner (x y : polyGaussCore (d := 4)) :
    inner ℂ (spatialParity x) (spatialParity y) = inner ℂ x y :=
  coreRot_inner spatialReflMatrix_orth x y

/-- Any core rotation by an involutive matrix is itself involutive. -/
theorem coreRot_involutive {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O * O = 1) (x : polyGaussCore (d := d)) :
    coreRot O (coreRot O x) = x := by
  rw [coreRot_mul, hO]
  let p := (coreRepPoly d).equiv.symm x
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := by
    rw [← equiv_pgLp_d p, LinearEquiv.apply_symm_apply]
  rw [hx, coreRot_pgLp]
  rw [show rotPoly (1 : Matrix (Fin d) (Fin d) ℝ) p = p from
    congrArg (fun f : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ => f p)
      (rotPoly_one d)]

/-- Field reflection is an involution on the Gaussian core. -/
theorem fieldParity_involutive (x : polyGaussCore (d := 4)) :
    fieldParity (fieldParity x) = x :=
  coreRot_involutive (by
    rw [fieldReflMatrix, Matrix.diagonal_mul_diagonal]
    rw [show (fun i : Fin 4 =>
        (if i = 0 then (-1 : ℝ) else 1) * (if i = 0 then (-1 : ℝ) else 1)) = 1 by
      funext i; fin_cases i <;> norm_num]
    exact Matrix.diagonal_one) x

/-- Spatial parity is an involution on the Gaussian core. -/
theorem spatialParity_involutive (x : polyGaussCore (d := 4)) :
    spatialParity (spatialParity x) = x :=
  coreRot_involutive (by
    rw [spatialReflMatrix, Matrix.diagonal_mul_diagonal]
    rw [show (fun i : Fin 4 =>
        (if i = 0 then (1 : ℝ) else -1) * (if i = 0 then 1 else -1)) = 1 by
      funext i; fin_cases i <;> norm_num]
    exact Matrix.diagonal_one) x

/-- Field reflection and spatial parity commute, since both are diagonal substitutions. -/
theorem fieldParity_spatialParity_comm (x : polyGaussCore (d := 4)) :
    fieldParity (spatialParity x) = spatialParity (fieldParity x) := by
  change coreRot fieldReflMatrix (coreRot spatialReflMatrix x) =
    coreRot spatialReflMatrix (coreRot fieldReflMatrix x)
  rw [coreRot_mul, coreRot_mul]
  have hmat : fieldReflMatrix * spatialReflMatrix = spatialReflMatrix * fieldReflMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fieldReflMatrix, spatialReflMatrix, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hmat]

/-- Field reflection sends the scalar coordinate to its negative. -/
theorem fieldRefl_X_zero :
    rotPoly fieldReflMatrix (X 0 : MvPolynomial (Fin 4) ℂ) = -X 0 := by
  rw [fieldReflMatrix, rotPoly_diagonal_X]
  simp

/-- Field reflection fixes every non-scalar coordinate. -/
theorem fieldRefl_X_ne_zero (i : Fin 4) (hi : i ≠ 0) :
    rotPoly fieldReflMatrix (X i : MvPolynomial (Fin 4) ℂ) = X i := by
  rw [fieldReflMatrix, rotPoly_diagonal_X]
  simp [hi]

/-- The wall form is even under field reflection, each momentum–field form is odd. -/
theorem momContForm_fieldParity (p : Parameters) (j : Fin 4) :
    rotPoly fieldReflMatrix ((momContModel p).form j) =
      if j = 0 then (momContModel p).form j else - (momContModel p).form j := by
  fin_cases j
  · simp [momContModel, wall, fieldRefl_X_zero]
  · change rotPoly fieldReflMatrix (X 1 * X 0 : MvPolynomial (Fin 4) ℂ) = -(X 1 * X 0)
    simp [fieldRefl_X_zero, fieldRefl_X_ne_zero]
  · change rotPoly fieldReflMatrix (X 2 * X 0 : MvPolynomial (Fin 4) ℂ) = -(X 2 * X 0)
    simp [fieldRefl_X_zero, fieldRefl_X_ne_zero]
  · change rotPoly fieldReflMatrix (X 3 * X 0 : MvPolynomial (Fin 4) ℂ) = -(X 3 * X 0)
    simp [fieldRefl_X_zero, fieldRefl_X_ne_zero]

/-- The squared form terms commute with field reflection, since the sign cancels. -/
theorem momContForm_sq_fieldParity (p : Parameters) (j : Fin 4)
    (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly fieldReflMatrix
        ((momContModel p).form j * ((momContModel p).form j * q)) =
      (momContModel p).form j *
        ((momContModel p).form j * rotPoly fieldReflMatrix q) := by
  rw [map_mul, map_mul, momContForm_fieldParity]
  split_ifs <;> simp

/-- Spatial parity fixes the scalar coordinate. -/
theorem spatialRefl_X_zero :
    rotPoly spatialReflMatrix (X 0 : MvPolynomial (Fin 4) ℂ) = X 0 := by
  rw [spatialReflMatrix, rotPoly_diagonal_X]
  simp

/-- Spatial parity negates each non-scalar coordinate. -/
theorem spatialRefl_X_ne_zero (i : Fin 4) (hi : i ≠ 0) :
    rotPoly spatialReflMatrix (X i : MvPolynomial (Fin 4) ℂ) = -X i := by
  rw [spatialReflMatrix, rotPoly_diagonal_X]
  simp [hi]

/-- The wall form is even under spatial parity, each momentum–field form is odd. -/
theorem momContForm_spatialParity (p : Parameters) (j : Fin 4) :
    rotPoly spatialReflMatrix ((momContModel p).form j) =
      if j = 0 then (momContModel p).form j else - (momContModel p).form j := by
  fin_cases j
  · simp [momContModel, wall, spatialRefl_X_zero]
  · change rotPoly spatialReflMatrix (X 1 * X 0 : MvPolynomial (Fin 4) ℂ) = -(X 1 * X 0)
    simp [spatialRefl_X_zero, spatialRefl_X_ne_zero]
  · change rotPoly spatialReflMatrix (X 2 * X 0 : MvPolynomial (Fin 4) ℂ) = -(X 2 * X 0)
    simp [spatialRefl_X_zero, spatialRefl_X_ne_zero]
  · change rotPoly spatialReflMatrix (X 3 * X 0 : MvPolynomial (Fin 4) ℂ) = -(X 3 * X 0)
    simp [spatialRefl_X_zero, spatialRefl_X_ne_zero]

/-- The squared form terms commute with spatial parity. -/
theorem momContForm_sq_spatialParity (p : Parameters) (j : Fin 4)
    (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly spatialReflMatrix
        ((momContModel p).form j * ((momContModel p).form j * q)) =
      (momContModel p).form j *
        ((momContModel p).form j * rotPoly spatialReflMatrix q) := by
  rw [map_mul, map_mul, momContForm_spatialParity]
  split_ifs <;> simp

/-- Under the product of both reflections every Hamiltonian form is even. -/
theorem momContForm_bothParity (p : Parameters) (j : Fin 4) :
    rotPoly (fieldReflMatrix * spatialReflMatrix) ((momContModel p).form j) =
      (momContModel p).form j := by
  rw [← rotPoly_mul]
  rw [momContForm_spatialParity]
  split_ifs with h
  · rw [momContForm_fieldParity]
    simp [h]
  · rw [map_neg, momContForm_fieldParity]
    simp [h]

/-- The full sum of squared form terms is invariant under the product of both reflections. -/
theorem momContFormSumSq_bothParity (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly (fieldReflMatrix * spatialReflMatrix)
        (∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q)) =
      ∑ j : Fin 4, (momContModel p).form j *
        ((momContModel p).form j * rotPoly (fieldReflMatrix * spatialReflMatrix) q) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul, map_mul, momContForm_bothParity]

private theorem momPoly_eq_momOp {d : ℕ} (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    BookProof.NavierStokesFlow.DifferentialL2.momPoly i p = momOp i p := by
  rw [BookProof.NavierStokesFlow.DifferentialL2.momPoly_apply, momOp_apply]
  simp [MvPolynomial.smul_eq_C_mul]

/-- Field reflection sends the scalar momentum to its negative and fixes the others. -/
theorem momOp_fieldRefl (i : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    rotPoly fieldReflMatrix (momOp i p) =
      (if i = 0 then (-1 : ℝ) else 1) • momOp i (rotPoly fieldReflMatrix p) := by
  change rotPoly (Matrix.diagonal (fun j : Fin 4 => if j = 0 then (-1 : ℝ) else 1))
      (momOp i p) = _
  rw [← momPoly_eq_momOp, ← momPoly_eq_momOp]
  rw [rotPoly_diagonal_momPoly]
  · simp [fieldReflMatrix]
  · intro j
    fin_cases j <;> norm_num

/-- The squared scalar momentum term commutes with field reflection. -/
theorem momOp_sq_fieldRefl (p : MvPolynomial (Fin 4) ℂ) :
    rotPoly fieldReflMatrix (momOp 0 (momOp 0 p)) =
      momOp 0 (momOp 0 (rotPoly fieldReflMatrix p)) := by
  rw [momOp_fieldRefl, momOp_fieldRefl]
  simp

/-- The inner Hamiltonian maps the polynomial-Gaussian core into itself: its value is the `pgLp`
    image of another polynomial. -/
theorem momCont_innerHam_mem_core (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ ∈ polyGaussCore := by
  rw [Model.innerHam_pgLp]
  exact pgLp_mem_core _

/-- Operator-level field-reflection equivariance, expressed through `pgLp`: applying the inner
    Hamiltonian after field reflection is the `pgLp` image of reflecting the Hamiltonian's
    polynomial. -/
theorem momCont_innerHam_fieldParity_poly (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    (momContModel p).innerHam (fieldParity ⟨pgLp q, pgLp_mem_core q⟩) =
      pgLp (rotPoly fieldReflMatrix
        ((((1 / 2 : ℝ)) : ℂ) •
          ((∑ _i : Fin 1, momOp 0 (momOp 0 q)) +
            ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q)))) := by
  unfold fieldParity
  rw [coreRot_pgLp, Model.innerHam_pgLp]
  congr 1
  rw [map_smul, map_add, map_sum, map_sum]
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    change momOp 0 (momOp 0 (rotPoly fieldReflMatrix q)) = _
    exact (momOp_sq_fieldRefl q).symm
  · apply Finset.sum_congr rfl
    intro j hj
    rw [momContForm_sq_fieldParity]

/-- Spatial parity fixes the scalar momentum and negates the other three. -/
theorem momOp_spatialRefl (i : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    rotPoly spatialReflMatrix (momOp i p) =
      (if i = 0 then (1 : ℝ) else -1) • momOp i (rotPoly spatialReflMatrix p) := by
  change rotPoly (Matrix.diagonal (fun j : Fin 4 => if j = 0 then (1 : ℝ) else -1))
      (momOp i p) = _
  rw [← momPoly_eq_momOp, ← momPoly_eq_momOp]
  rw [rotPoly_diagonal_momPoly]
  · simp [spatialReflMatrix]
  · intro j
    fin_cases j <;> norm_num

/-- The squared scalar momentum term commutes with spatial parity. -/
theorem momOp_sq_spatialRefl (p : MvPolynomial (Fin 4) ℂ) :
    rotPoly spatialReflMatrix (momOp 0 (momOp 0 p)) =
      momOp 0 (momOp 0 (rotPoly spatialReflMatrix p)) := by
  rw [momOp_spatialRefl, momOp_spatialRefl]
  simp

/-- Spatial-reflection equivariance of the inner Hamiltonian, expressed through `pgLp`. -/
theorem momCont_innerHam_spatialParity_poly (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    (momContModel p).innerHam (spatialParity ⟨pgLp q, pgLp_mem_core q⟩) =
      pgLp (rotPoly spatialReflMatrix
        ((((1 / 2 : ℝ)) : ℂ) •
          ((∑ _i : Fin 1, momOp 0 (momOp 0 q)) +
            ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q)))) := by
  unfold spatialParity
  rw [coreRot_pgLp, Model.innerHam_pgLp]
  congr 1
  rw [map_smul, map_add, map_sum, map_sum]
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    change momOp 0 (momOp 0 (rotPoly spatialReflMatrix q)) = _
    exact (momOp_sq_spatialRefl q).symm
  · apply Finset.sum_congr rfl
    intro j hj
    rw [momContForm_sq_spatialParity]

/-- The squared scalar momentum term commutes with both reflections in sequence. -/
theorem momOp_sq_bothParity (p : MvPolynomial (Fin 4) ℂ) :
    rotPoly fieldReflMatrix (rotPoly spatialReflMatrix (momOp 0 (momOp 0 p))) =
      momOp 0 (momOp 0 (rotPoly fieldReflMatrix (rotPoly spatialReflMatrix p))) := by
  rw [momOp_sq_spatialRefl, momOp_sq_fieldRefl]

/-- Joint field-reflection and spatial-parity equivariance of the inner Hamiltonian, through
    `pgLp`. -/
theorem momCont_innerHam_bothParity_poly (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    (momContModel p).innerHam (fieldParity (spatialParity ⟨pgLp q, pgLp_mem_core q⟩)) =
      pgLp (rotPoly fieldReflMatrix (rotPoly spatialReflMatrix
        ((((1 / 2 : ℝ)) : ℂ) •
          ((∑ _i : Fin 1, momOp 0 (momOp 0 q)) +
            ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q))))) := by
  unfold fieldParity spatialParity
  rw [coreRot_pgLp, coreRot_pgLp, Model.innerHam_pgLp]
  congr 1
  simp_rw [map_smul, map_add, map_sum]
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    change momOp 0 (momOp 0 (rotPoly fieldReflMatrix (rotPoly spatialReflMatrix q))) = _
    exact (momOp_sq_bothParity q).symm
  · apply Finset.sum_congr rfl
    intro j hj
    rw [momContForm_sq_spatialParity, momContForm_sq_fieldParity]


end
end BookProof.Phi4

namespace BookProof.Phi4

open MvPolynomial HermiteProductCore HermiteProductBasis HermiteCore
open BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa BookProof.FarisLavine
open ChapterStoneResolvent EsaClosure ChapterSirkTrotterKato YangMillsFriedrichs
open BookProof.QuadraticRotation

/-! ## Square completion for the double well -/

/-- **General square completion** (`Q1`).  For an arbitrary completion centre `m`, the
half-square of the wall `√(λ/2)(φ² − v²)` is a quadratic piece plus a completed square:
`½ (√(λ/2)(φ² − v²))² = (λ(m − v²)/2) φ² + λ(v⁴ − m²)/4 + (λ/4)(φ² − m)²`.

The identity is algebraic: it holds for every `m`, and the choice `m = 5v²/4` is the one the
coercivity estimate needs (it makes the quadratic coefficient positive). -/
theorem wall_completion (p : Parameters) (m : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    (1 / 2 : ℂ) • (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2) *
        (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2) * q)) =
      C (p.coupling * (m - p.vev ^ 2) / 2 : ℂ) * (X 0 * (X 0 * q)) +
        C (p.coupling * (p.vev ^ 4 - m ^ 2) / 4 : ℂ) * q +
        C (p.coupling / 4 : ℂ) * ((X 0 ^ 2 - C (m : ℂ)) *
          ((X 0 ^ 2 - C (m : ℂ)) * q)) := by
  apply MvPolynomial.funext
  intro x
  simp only [wall, smul_eq_C_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_pow, MvPolynomial.eval_sub]
  push_cast
  ring_nf
  have hs2 : (((Real.sqrt (p.coupling * (1 / 2)) : ℝ)) : ℂ) ^ 2 =
      (p.coupling * (1 / 2) : ℂ) := by
    rw [sq, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt (mul_pos p.coupling_pos (by norm_num)))]
    push_cast
    ring
  rw [hs2]
  ring

/-! ## Square completion for the unit double well -/

/-- The unit wall form is the completed square
`½ V² = ⅛ φ² − 9/64 + ¼ (φ² − 3/2)²` in operator form. -/
theorem unit_wall_completion (p : MvPolynomial (Fin 4) ℂ) :
    (1 / 2 : ℂ) • (unitMomCont.form 0 * (unitMomCont.form 0 * p)) =
      C (1 / 8 : ℂ) * (X 0 * (X 0 * p)) - C (9 / 64 : ℂ) * p +
        C (1 / 4 : ℂ) * ((X 0 ^ 2 - C (5 / 4 : ℂ)) *
          ((X 0 ^ 2 - C (5 / 4 : ℂ)) * p)) := by
  have hw : unitMomCont.form 0 =
      C (Real.sqrt (1 / 2) : ℂ) * (X 0 * X 0 - 1) := by
    change wall 0 _ _ = _
    simp [wall, smul_eq_C_mul]
  rw [hw]
  apply MvPolynomial.funext
  intro x
  have h3 : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) =
      (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, MvPolynomial.eval_pow, MvPolynomial.eval_sub,
    map_one, map_ofNat, Algebra.smul_def, smul_eq_mul]
  have hc : (MvPolynomial.eval x)
      ((algebraMap ℂ (MvPolynomial (Fin 4) ℂ)) (1 / 2)) = (1 / 2 : ℂ) := by simp
  have hs : (((Real.sqrt (1 / 2) : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, h3]
  rw [hc]
  ring_nf
  rw [hs]
  ring_nf


/-! ## The unconditional unit gap -/

private noncomputable def uFactor : Fin 1 ⊕ Fin 4 → polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  Sum.elim (fun i => polyGaussCore.subtype.comp
      ((coreRepPoly 4).op (momOp (unitMomCont.momentum i))))
    (fun j => polyGaussCore.subtype.comp ((coreRepPoly 4).op (mulOp (unitMomCont.form j))))

set_option maxHeartbeats 1000000 in
private theorem unit_inner_pair (x y : polyGaussCore (d := 4)) :
    inner ℂ (x : L2d 4) (Model.innerHam unitMomCont y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (uFactor i x) (uFactor i y) := by
  rw [Model.innerHam, weylPoly, weylOp_apply, inner_smul_right, inner_add_right, inner_sum,
    inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin 1) := (coreRepPoly 4).symmetricOn_op
    (momOp_polySym (unitMomCont.momentum i)) x
    ((coreRepPoly 4).op (momOp (unitMomCont.momentum i)) y)
  have hf (j : Fin 4) := (coreRepPoly 4).symmetricOn_op
    (mulOp_polySym (unitMomCont.real_form j)) x
    ((coreRepPoly 4).op (mulOp (unitMomCont.form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [uFactor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    Submodule.subtype_apply, hpi, hf, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

private noncomputable def uField0c :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (unitMomCont.form 0))

private noncomputable def uField0 : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp uField0c

private noncomputable def uFieldQc :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X 0 * X 0 - C (5 / 4 : ℂ)))

private noncomputable def uFieldQ : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp uFieldQc

private noncomputable def coreXc (j : Fin 4) :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X j))

private theorem uField0_symmetric : SymmetricOn (polyGaussCore (d := 4)) uField0 :=
  (coreRepPoly 4).symmetricOn_op (mulOp_polySym (unitMomCont.real_form 0))

set_option maxHeartbeats 1000000 in
private theorem uFieldQ_symmetric : SymmetricOn (polyGaussCore (d := 4)) uFieldQ := by
  refine (coreRepPoly 4).symmetricOn_op (mulOp_polySym ?_)
  change starP (X 0 * X 0 - C (5 / 4 : ℂ)) = X 0 * X 0 - C (5 / 4 : ℂ)
  simp [starP_mul, map_div₀, map_ofNat]

set_option maxHeartbeats 1000000 in
/-- The completed-square identity transported to the Gaussian core. -/
private theorem unit_wall_completion_core (ψ : polyGaussCore (d := 4)) :
    (1 / 2 : ℂ) • uField0c (uField0c ψ) =
      (1 / 8 : ℂ) • coreXc 0 (coreXc 0 ψ) - (9 / 64 : ℂ) • ψ +
        (1 / 4 : ℂ) • uFieldQc (uFieldQc ψ) := by
  let p := (coreRepPoly 4).equiv.symm ψ
  have hψ : (coreRepPoly 4).equiv p = ψ := LinearEquiv.apply_symm_apply _ _
  have hC (c : ℂ) (q : MvPolynomial (Fin 4) ℂ) :
      (coreRepPoly 4).equiv (C c * q) = c • (coreRepPoly 4).equiv q := by
    apply Subtype.ext
    rw [CoreRep.coe_equiv, Submodule.coe_smul, CoreRep.coe_equiv]
    rw [← smul_eq_C_mul]
    rw [← HermiteProductCore.pgMap_apply, map_smul, HermiteProductCore.pgMap_apply]
  have h := congrArg (fun q => (coreRepPoly 4).equiv q) (unit_wall_completion p)
  simp only [map_smul, map_add, map_sub, hC, hψ] at h
  simpa [p, uField0c, uFieldQc, coreXc, CoreRep.op_apply, mulOp, hψ, mul_assoc, pow_two] using h

set_option maxHeartbeats 1000000 in
/-- The field part of the unit energy is the completed square `½ V²`. -/
private theorem unit_field_norm (ψ : polyGaussCore (d := 4)) :
    ‖uField0 ψ‖ ^ 2 =
      (1 / 4) * ‖coreX 0 ψ‖ ^ 2 - (9 / 32) * ‖(ψ : L2d 4)‖ ^ 2 +
        (1 / 2) * ‖uFieldQ ψ‖ ^ 2 := by
  have hcore := unit_wall_completion_core ψ
  have h0 : inner ℂ (ψ : L2d 4) ((uField0c (uField0c ψ) : L2d 4)) = ‖uField0 ψ‖ ^ 2 := by
    have hs := uField0_symmetric ψ (uField0c ψ)
    change inner ℂ (uField0 ψ) ((uField0c ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((uField0c (uField0c ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (uField0 ψ)
  have hX : inner ℂ (ψ : L2d 4) ((coreXc 0 (coreXc 0 ψ) : L2d 4)) =
      ‖coreX 0 ψ‖ ^ 2 := by
    have hs := coreX_symmetric 0 ψ (coreXc 0 ψ)
    change inner ℂ (coreX 0 ψ) ((coreXc 0 ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((coreXc 0 (coreXc 0 ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (coreX 0 ψ)
  have hQ : inner ℂ (ψ : L2d 4) ((uFieldQc (uFieldQc ψ) : L2d 4)) = ‖uFieldQ ψ‖ ^ 2 := by
    have hs := uFieldQ_symmetric ψ (uFieldQc ψ)
    change inner ℂ (uFieldQ ψ) ((uFieldQc ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((uFieldQc (uFieldQc ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (uFieldQ ψ)
  have hψ : inner ℂ (ψ : L2d 4) (ψ : L2d 4) = ‖(ψ : L2d 4)‖ ^ 2 := by
    exact_mod_cast inner_self_eq_norm_sq_to_K (ψ : L2d 4)
  have h2 := congrArg (fun z : polyGaussCore (d := 4) => inner ℂ (ψ : L2d 4) (z : L2d 4)) hcore
  simp only [Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sub] at h2
  simp only [inner_add_right, inner_sub_right, inner_smul_right] at h2
  rw [h0, hX, hQ, hψ] at h2
  norm_num at h2
  have h2' := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.add_re, Complex.sub_re, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at h2'
  norm_num at h2'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow] at h2'
  simp only [Complex.ofReal_re] at h2'
  ring_nf at h2' ⊢
  linarith

set_option maxHeartbeats 4000000 in
/-- The unit lower bound `7/64` on the Gaussian core. -/
theorem unitMomCont_inner_gap (ψ : polyGaussCore (d := 4)) :
    (7 / 64 : ℝ) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam unitMomCont ψ)).re := by
  have hpair := congrArg Complex.re (unit_inner_pair ψ ψ)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Complex.re_sum] at hpair
  norm_num at hpair
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hpair
  have hnonneg : ∀ i, 0 ≤ (inner ℂ (uFactor i ψ) (uFactor i ψ)).re := fun i => by
    have h := inner_self_nonneg (𝕜 := ℂ) (x := uFactor i ψ)
    exact h
  have hsum : (∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re) =
      (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
        (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re +
        ∑ i : Fin 3, (inner ℂ (uFactor (Sum.inr i.succ) ψ) (uFactor (Sum.inr i.succ) ψ)).re := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_succ]
    abel
  have hdrop : (∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re) ≥
      (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
        (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re := by
    rw [hsum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnonneg _)
  have hP : uFactor (Sum.inl 0) ψ = coreP 0 ψ := rfl
  have hF : uFactor (Sum.inr 0) ψ = uField0 ψ := rfl
  have hnorm_i : ∀ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re = ‖uFactor i ψ‖ ^ 2 := fun i =>
    (by simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (x := uFactor i ψ)))
  have hPnorm : (inner ℂ (coreP 0 ψ) (coreP 0 ψ)).re = ‖coreP 0 ψ‖ ^ 2 := by
    simpa [hP] using hnorm_i (Sum.inl 0)
  have hFnorm : (inner ℂ (uField0 ψ) (uField0 ψ)).re = ‖uField0 ψ‖ ^ 2 := by
    simpa [hF] using hnorm_i (Sum.inr 0)
  have hdrop_norm : (∑ i, ‖uFactor i ψ‖ ^ 2) ≥
      ‖coreP 0 ψ‖ ^ 2 + ‖uField0 ψ‖ ^ 2 := by
    calc
      (∑ i, ‖uFactor i ψ‖ ^ 2) = ∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re :=
        Finset.sum_congr rfl fun i _ => (hnorm_i i).symm
      _ ≥ (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
            (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re := hdrop
      _ = ‖coreP 0 ψ‖ ^ 2 + ‖uField0 ψ‖ ^ 2 := by rw [hP, hF, hPnorm, hFnorm]
  have hsum_norm : (∑ i, ‖uFactor i ψ‖ ^ 2) =
      ‖coreP 0 ψ‖ ^ 2 + ∑ x, ‖uFactor (Sum.inr x) ψ‖ ^ 2 := by
    calc
      (∑ i, ‖uFactor i ψ‖ ^ 2) = ∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re :=
        Finset.sum_congr rfl fun i _ => (hnorm_i i).symm
      _ = (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
            (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re +
            ∑ i : Fin 3, (inner ℂ (uFactor (Sum.inr i.succ) ψ)
              (uFactor (Sum.inr i.succ) ψ)).re := hsum
      _ = ‖coreP 0 ψ‖ ^ 2 + ∑ x, ‖uFactor (Sum.inr x) ψ‖ ^ 2 := by
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [hP, hF, hPnorm, hFnorm]
        rw [show (∑ i : Fin 3, (inner ℂ (uFactor (Sum.inr i.succ) ψ)
              (uFactor (Sum.inr i.succ) ψ)).re) =
            ∑ i : Fin 3, ‖uFactor (Sum.inr i.succ) ψ‖ ^ 2 from
          Finset.sum_congr rfl fun i _ => hnorm_i _]
        abel
  rw [hP] at hpair
  have henergy : (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + ‖uField0 ψ‖ ^ 2) ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam unitMomCont ψ)).re := by
    rw [hpair]
    nlinarith [hdrop_norm, hsum_norm]
  have hfield := unit_field_norm ψ
  have hharm := harmonic_lower_bound (d := 4) 0 (α := (1 / 2 : ℝ)) (by norm_num) ψ
  have hnnQ : 0 ≤ ‖uFieldQ ψ‖ ^ 2 := sq_nonneg _
  nlinarith [henergy, hfield, hharm, hnnQ]


private theorem floor_on_closure {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (hd : Dense (D : Set F)) (hs : SymmetricOn D T)
    (m : ℝ) (hm : ∀ ψ : D, m * ‖(ψ : F)‖ ^ 2 ≤ (inner ℂ (ψ : F) (T ψ)).re)
    (x : clDom T) : m * ‖(x : F)‖ ^ 2 ≤ (inner ℂ (x : F) (clExt T hd hs x)).re := by
  let S : Set (F × F) := {p | m * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re}
  have hl : Continuous (fun p : F × F => m * ‖p.1‖ ^ 2) :=
    continuous_const.mul (continuous_fst.norm.pow 2)
  have hr : Continuous (fun p : F × F => (inner ℂ p.1 p.2).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hclosed : IsClosed S := isClosed_le hl hr
  have hsub : (opGraph T : Set _) ⊆ S := by
    rintro _ ⟨ψ, rfl⟩
    exact hm ψ
  have hgraph : ((x : F), clFun T x) ∈ closure (opGraph T : Set _) := clFun_spec T x
  exact (closure_minimal hsub hclosed) hgraph

/-- The unit core estimate passes to every vector in the closed operator domain. -/
theorem unitMomCont_closure_floor (x : clDom unitMomCont.innerHam) :
    (7 / 64 : ℝ) * ‖(x : L2d 4)‖ ^ 2 ≤ FarisLavine.quadForm
      (clExt unitMomCont.innerHam (polyGaussCore_dense (d := 4)) unitMomCont.symmetric) x :=
  floor_on_closure unitMomCont.innerHam polyGaussCore_dense unitMomCont.symmetric
    (7 / 64) unitMomCont_inner_gap x

/-! ## The shifted-well comparison fails pointwise

The tempting even-sector estimate `V(φ) ≥ (λv²/4)(φ−v)²` cannot hold: at `φ = −v`
the double-well potential vanishes, while the shifted quadratic is `λv⁴ > 0`.
The correct even-sector analysis therefore needs a merged-well (quartic) estimate,
not a one-well quadratic comparison. -/

/-- The scalar double-well potential `(λ/4)(φ² − v²)²`. -/
noncomputable def contPotential (p : Parameters) (φ : ℝ) : ℝ :=
  (p.coupling / 4) * (φ ^ 2 - p.vev ^ 2) ^ 2

/-- The one-well quadratic lower bound around `φ = v` is false on the full line. -/
theorem shifted_well_comparison_false (p : Parameters) :
    ¬ ∀ φ : ℝ, contPotential p φ ≥ (p.coupling * p.vev ^ 2 / 4) * (φ - p.vev) ^ 2 := by
  intro h
  have hneg := h (-p.vev)
  have hpot : contPotential p (-p.vev) = 0 := by
    simp [contPotential]
  have hquad : (p.coupling * p.vev ^ 2 / 4) * (-p.vev - p.vev) ^ 2 =
      p.coupling * p.vev ^ 4 := by ring
  rw [hpot, hquad] at hneg
  have hpos : 0 < p.coupling * p.vev ^ 4 := mul_pos p.coupling_pos (pow_pos p.vev_pos 4)
  linarith


/-! ## General-parameter inner gap

The unit estimate `unitMomCont_inner_gap` extends to every admissible parameter pair, using the
completion centre `contCentre p = v² + α²/λ` (which specialises to the unit centre `5/4`). -/

/-- The completion centre of the general-parameter coercivity estimate. -/
noncomputable def contCentre (p : Parameters) : ℝ :=
  p.vev ^ 2 + contAlpha p ^ 2 / p.coupling

theorem contAlpha_pos (p : Parameters) : 0 < contAlpha p := by
  have hv : 0 < p.vev ^ 2 := pow_pos p.vev_pos 2
  have hvev : 0 < 1 / (2 * p.vev ^ 2) :=
    one_div_pos.mpr (by positivity)
  have hcoupling : 0 < p.coupling / 2 := half_pos p.coupling_pos
  exact lt_min hvev (lt_min (by norm_num) hcoupling)

private noncomputable def pFactor (p : Parameters) : Fin 1 ⊕ Fin 4 →
    polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  Sum.elim (fun i => polyGaussCore.subtype.comp
      ((coreRepPoly 4).op (momOp ((momContModel p).momentum i))))
    (fun j => polyGaussCore.subtype.comp
      ((coreRepPoly 4).op (mulOp ((momContModel p).form j))))

set_option maxHeartbeats 1000000 in
-- the five-summand Weyl decomposition unifies through the core coercions
private theorem pInner_pair (p : Parameters) (x y : polyGaussCore (d := 4)) :
    inner ℂ (x : L2d 4) (Model.innerHam (momContModel p) y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (pFactor p i x) (pFactor p i y) := by
  rw [Model.innerHam, weylPoly, weylOp_apply, inner_smul_right, inner_add_right, inner_sum,
    inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin 1) := (coreRepPoly 4).symmetricOn_op
    (momOp_polySym ((momContModel p).momentum i)) x
    ((coreRepPoly 4).op (momOp ((momContModel p).momentum i)) y)
  have hf (j : Fin 4) := (coreRepPoly 4).symmetricOn_op
    (mulOp_polySym ((momContModel p).real_form j)) x
    ((coreRepPoly 4).op (mulOp ((momContModel p).form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [pFactor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    Submodule.subtype_apply, hpi, hf, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

private noncomputable def pField0c (p : Parameters) :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp ((momContModel p).form 0))

private noncomputable def pField0 (p : Parameters) : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp (pField0c p)

private noncomputable def pFieldQc (p : Parameters) :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X 0 * X 0 - C (contCentre p : ℂ) :
    MvPolynomial (Fin 4) ℂ))

private noncomputable def pFieldQ (p : Parameters) :
    polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp (pFieldQc p)

private noncomputable def pCoreXc : polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X 0))

private theorem pField0_symmetric (p : Parameters) :
    SymmetricOn (polyGaussCore (d := 4)) (pField0 p) :=
  (coreRepPoly 4).symmetricOn_op (mulOp_polySym ((momContModel p).real_form 0))

set_option maxHeartbeats 1000000 in
-- the `starP` unfolding of the centred square exceeds the default budget
private theorem pFieldQ_symmetric (p : Parameters) :
    SymmetricOn (polyGaussCore (d := 4)) (pFieldQ p) := by
  refine (coreRepPoly 4).symmetricOn_op (mulOp_polySym ?_)
  change starP (X 0 * X 0 - C (contCentre p : ℂ) : MvPolynomial (Fin 4) ℂ) =
    X 0 * X 0 - C (contCentre p : ℂ)
  simp [starP_mul, starP_C, Complex.conj_ofReal]

set_option maxHeartbeats 1000000 in
-- the `MvPolynomial`-level completion unifies through the 4-variable core coercions
/-- The completed-square identity transported to the Gaussian core. -/
private theorem pWall_completion_core (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    ((1 / 2 : ℝ) : ℂ) • pField0c p (pField0c p ψ) =
      ((p.coupling * (contCentre p - p.vev ^ 2) / 2 : ℝ) : ℂ) •
          pCoreXc (pCoreXc ψ) +
        ((p.coupling * (p.vev ^ 4 - contCentre p ^ 2) / 4 : ℝ) : ℂ) • ψ +
        ((p.coupling / 4 : ℝ) : ℂ) • pFieldQc p (pFieldQc p ψ) := by
  let q := (coreRepPoly 4).equiv.symm ψ
  have hψ : (coreRepPoly 4).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  have hC (c : ℂ) (r : MvPolynomial (Fin 4) ℂ) :
      (coreRepPoly 4).equiv (C c * r) = c • (coreRepPoly 4).equiv r := by
    apply Subtype.ext
    rw [CoreRep.coe_equiv, Submodule.coe_smul, CoreRep.coe_equiv]
    rw [← smul_eq_C_mul]
    rw [← HermiteProductCore.pgMap_apply, map_smul, HermiteProductCore.pgMap_apply]
  have hform : (momContModel p).form 0 =
      wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2) := rfl
  have h := congrArg (fun r => (coreRepPoly 4).equiv r)
    (wall_completion p (contCentre p) q)
  simp only [map_smul, map_add, hC, hψ] at h
  simpa [q, pField0c, pFieldQc, pCoreXc, CoreRep.op_apply, mulOp, hψ, mul_assoc,
    pow_two, hform] using h

set_option maxHeartbeats 4000000 in
-- the inner-product rewrites over the five `pFactor` summands exceed the default budget
/-- The field part of the general energy is the completed square `½ V²`, with the
completion centre `contCentre p`. -/
private theorem pField_norm (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    ‖pField0 p ψ‖ ^ 2 =
      p.coupling * (contCentre p - p.vev ^ 2) * ‖coreX 0 ψ‖ ^ 2 +
        p.coupling * (p.vev ^ 4 - contCentre p ^ 2) / 2 * ‖(ψ : L2d 4)‖ ^ 2 +
        p.coupling / 2 * ‖pFieldQ p ψ‖ ^ 2 := by
  have hcore := pWall_completion_core p ψ
  have h0 : inner ℂ (ψ : L2d 4) ((pField0c p (pField0c p ψ) : L2d 4)) =
      ‖pField0 p ψ‖ ^ 2 := by
    have hs := pField0_symmetric p ψ (pField0c p ψ)
    change inner ℂ (pField0 p ψ) ((pField0c p ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((pField0c p (pField0c p ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (pField0 p ψ)
  have hX : inner ℂ (ψ : L2d 4) ((pCoreXc (pCoreXc ψ) : L2d 4)) =
      ‖coreX 0 ψ‖ ^ 2 := by
    have hs := coreX_symmetric 0 ψ (pCoreXc ψ)
    change inner ℂ (coreX 0 ψ) ((pCoreXc ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((pCoreXc (pCoreXc ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (coreX 0 ψ)
  have hQ : inner ℂ (ψ : L2d 4) ((pFieldQc p (pFieldQc p ψ) : L2d 4)) =
      ‖pFieldQ p ψ‖ ^ 2 := by
    have hs := pFieldQ_symmetric p ψ (pFieldQc p ψ)
    change inner ℂ (pFieldQ p ψ) ((pFieldQc p ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((pFieldQc p (pFieldQc p ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (pFieldQ p ψ)
  have hψn : inner ℂ (ψ : L2d 4) (ψ : L2d 4) = ‖(ψ : L2d 4)‖ ^ 2 := by
    exact_mod_cast inner_self_eq_norm_sq_to_K (ψ : L2d 4)
  have h2 := congrArg (fun z : polyGaussCore (d := 4) => inner ℂ (ψ : L2d 4) (z : L2d 4))
    hcore
  simp only [Submodule.coe_smul, Submodule.coe_add] at h2
  simp only [inner_add_right, inner_smul_right] at h2
  rw [h0, hX, hQ, hψn] at h2
  have h2r := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im] at h2r
  norm_num at h2r
  linear_combination 2 * h2r

set_option maxHeartbeats 4000000 in
-- the ten-hypothesis arithmetic at the end is nonlinear in `contAlpha p` and `p.vev`
/-- **The general-parameter inner gap.**  For every admissible parameter pair `(λ, v)` and every
Gaussian-core vector, `contGap p ‖ψ‖² ≤ Re ⟨ψ, h_cont ψ⟩`, with
`contGap p = (7/32) contAlpha p`. -/
theorem momCont_inner_gap (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    contGap p * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
  have hpair := congrArg Complex.re (pInner_pair p ψ ψ)
  simp only [Complex.mul_re, Complex.re_sum] at hpair
  norm_num at hpair
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hpair
  have hnonneg : ∀ i, 0 ≤ (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re := fun i => by
    have h := inner_self_nonneg (𝕜 := ℂ) (x := pFactor p i ψ)
    exact h
  have hsum : (∑ i, (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re) =
      (inner ℂ (pFactor p (Sum.inl 0) ψ) (pFactor p (Sum.inl 0) ψ)).re +
        (inner ℂ (pFactor p (Sum.inr 0) ψ) (pFactor p (Sum.inr 0) ψ)).re +
        ∑ i : Fin 3, (inner ℂ (pFactor p (Sum.inr i.succ) ψ)
          (pFactor p (Sum.inr i.succ) ψ)).re := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_succ]
    abel
  have hdrop : (∑ i, (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re) ≥
      (inner ℂ (pFactor p (Sum.inl 0) ψ) (pFactor p (Sum.inl 0) ψ)).re +
        (inner ℂ (pFactor p (Sum.inr 0) ψ) (pFactor p (Sum.inr 0) ψ)).re := by
    rw [hsum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnonneg _)
  have hP : pFactor p (Sum.inl 0) ψ = coreP 0 ψ := rfl
  have hF : pFactor p (Sum.inr 0) ψ = pField0 p ψ := rfl
  have hnorm_i : ∀ i, (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re =
      ‖pFactor p i ψ‖ ^ 2 := fun i =>
    (by simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (x := pFactor p i ψ)))
  have hPnorm : (inner ℂ (coreP 0 ψ) (coreP 0 ψ)).re = ‖coreP 0 ψ‖ ^ 2 := by
    simpa [hP] using hnorm_i (Sum.inl 0)
  have hFnorm : (inner ℂ (pField0 p ψ) (pField0 p ψ)).re = ‖pField0 p ψ‖ ^ 2 := by
    simpa [hF] using hnorm_i (Sum.inr 0)
  have hdrop_norm : (∑ i, ‖pFactor p i ψ‖ ^ 2) ≥
      ‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2 := by
    calc
      (∑ i, ‖pFactor p i ψ‖ ^ 2) =
          ∑ i, (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re :=
        Finset.sum_congr rfl fun i _ => (hnorm_i i).symm
      _ ≥ (inner ℂ (pFactor p (Sum.inl 0) ψ) (pFactor p (Sum.inl 0) ψ)).re +
            (inner ℂ (pFactor p (Sum.inr 0) ψ) (pFactor p (Sum.inr 0) ψ)).re := hdrop
      _ = ‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2 := by rw [hP, hF, hPnorm, hFnorm]
  have hsum_norm : (∑ i, ‖pFactor p i ψ‖ ^ 2) =
      ‖coreP 0 ψ‖ ^ 2 + ∑ x, ‖pFactor p (Sum.inr x) ψ‖ ^ 2 := by
    calc
      (∑ i, ‖pFactor p i ψ‖ ^ 2) =
          ∑ i, (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re :=
        Finset.sum_congr rfl fun i _ => (hnorm_i i).symm
      _ = (inner ℂ (pFactor p (Sum.inl 0) ψ) (pFactor p (Sum.inl 0) ψ)).re +
            (inner ℂ (pFactor p (Sum.inr 0) ψ) (pFactor p (Sum.inr 0) ψ)).re +
            ∑ i : Fin 3, (inner ℂ (pFactor p (Sum.inr i.succ) ψ)
              (pFactor p (Sum.inr i.succ) ψ)).re := hsum
      _ = ‖coreP 0 ψ‖ ^ 2 + ∑ x, ‖pFactor p (Sum.inr x) ψ‖ ^ 2 := by
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [hP, hF, hPnorm, hFnorm]
        rw [show (∑ i : Fin 3, (inner ℂ (pFactor p (Sum.inr i.succ) ψ)
              (pFactor p (Sum.inr i.succ) ψ)).re) =
            ∑ i : Fin 3, ‖pFactor p (Sum.inr i.succ) ψ‖ ^ 2 from
          Finset.sum_congr rfl fun i _ => hnorm_i _]
        abel
  rw [hP] at hpair
  have henergy : (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2) ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
    rw [hpair]
    nlinarith [hdrop_norm, hsum_norm]
  have hc : p.coupling ≠ 0 := ne_of_gt p.coupling_pos
  have hm1 : p.coupling * (contCentre p - p.vev ^ 2) = contAlpha p ^ 2 := by
    rw [contCentre]
    have hsub : p.vev ^ 2 + contAlpha p ^ 2 / p.coupling - p.vev ^ 2 =
        contAlpha p ^ 2 / p.coupling := by ring
    rw [hsub, div_eq_mul_inv]
    field_simp
  have hm2 : p.coupling * (p.vev ^ 4 - contCentre p ^ 2) / 2 =
      -(contAlpha p ^ 2 * p.vev ^ 2 + contAlpha p ^ 4 / (2 * p.coupling)) := by
    rw [contCentre]
    field_simp
    ring
  have hfield := pField_norm p ψ
  rw [hm1, hm2] at hfield
  have hharm := harmonic_lower_bound (d := 4) 0 (α := contAlpha p) (contAlpha_pos p) ψ
  have hnnQ : 0 ≤ ‖pFieldQ p ψ‖ ^ 2 := sq_nonneg _
  have hαv : contAlpha p ≤ 1 / (2 * p.vev ^ 2) := min_le_left _ _
  have hα2 : contAlpha p ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hαc : contAlpha p ≤ p.coupling / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hv : 0 < p.vev ^ 2 := pow_pos p.vev_pos 2
  have hb1 : contAlpha p ^ 2 * p.vev ^ 2 / 2 ≤ contAlpha p / 4 := by
    have hα0 := contAlpha_pos p
    have h1 : contAlpha p * p.vev ^ 2 ≤ 1 / 2 := by
      have h2 : contAlpha p * p.vev ^ 2 ≤ (1 / (2 * p.vev ^ 2)) * p.vev ^ 2 :=
        mul_le_mul_of_nonneg_right hαv (le_of_lt hv)
      have h3 : (1 / (2 * p.vev ^ 2)) * p.vev ^ 2 = 1 / 2 := by
        have hvne : p.vev ≠ 0 := ne_of_gt p.vev_pos
        field_simp
      rw [h3] at h2
      exact h2
    nlinarith [hα0, h1]
  have hb2 : contAlpha p ^ 4 / (4 * p.coupling) ≤ contAlpha p / 32 := by
    have hα0 := contAlpha_pos p
    have h1 : contAlpha p / p.coupling ≤ 1 / 2 := by
      rw [div_le_iff₀ p.coupling_pos]
      linarith [hαc]
    have h3 : contAlpha p ^ 3 / 8 ≤ contAlpha p / 32 := by
      nlinarith [hα0, hα2]
    have h4 : contAlpha p ^ 4 / (4 * p.coupling) ≤ contAlpha p ^ 3 / 8 := by
      calc
        contAlpha p ^ 4 / (4 * p.coupling) =
            (contAlpha p ^ 3 / 4) * (contAlpha p / p.coupling) := by
          field_simp
        _ ≤ (contAlpha p ^ 3 / 4) * (1 / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = contAlpha p ^ 3 / 8 := by ring
    linarith
  have hQ : 0 ≤ p.coupling / 4 * ‖pFieldQ p ψ‖ ^ 2 := by
    have := p.coupling_pos
    positivity
  have hmain : (contAlpha p / 2) * ‖(ψ : L2d 4)‖ ^ 2 +
      (-(contAlpha p ^ 2 * p.vev ^ 2 / 2 + contAlpha p ^ 4 / (4 * p.coupling))) *
        ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
    have he : 1 / 2 * (‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2) =
        1 / 2 * (‖coreP 0 ψ‖ ^ 2 + contAlpha p ^ 2 * ‖(coreX 0) ψ‖ ^ 2) +
          (-(contAlpha p ^ 2 * p.vev ^ 2 / 2 + contAlpha p ^ 4 / (4 * p.coupling))) *
            ‖(ψ : L2d 4)‖ ^ 2 +
          p.coupling / 4 * ‖pFieldQ p ψ‖ ^ 2 := by
      rw [hfield]
      ring
    rw [he] at henergy
    linarith [henergy, hharm, hQ]
  have hcoef : (7 / 32) * contAlpha p ≤
      contAlpha p / 2 - contAlpha p ^ 2 * p.vev ^ 2 / 2 -
        contAlpha p ^ 4 / (4 * p.coupling) := by
    linarith [hb1, hb2]
  have hgap : contGap p = (7 / 32) * contAlpha p := rfl
  rw [hgap]
  nlinarith [hmain, hcoef, sq_nonneg ‖(ψ : L2d 4)‖]

/-- The general core estimate passes to every vector in the closed operator domain. -/
theorem momCont_closure_floor (p : Parameters) (x : clDom (momContModel p).innerHam) :
    contGap p * ‖(x : L2d 4)‖ ^ 2 ≤ FarisLavine.quadForm
      (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric) x :=
  floor_on_closure (momContModel p).innerHam polyGaussCore_dense (momContModel p).symmetric
    (contGap p) (momCont_inner_gap p) x

/-- **The model form in norm shape.**  `momCont_inner_gap` rewritten through the pairing
identity: the column of factor maps dominates `2 contGap` in squared norm. -/
private theorem momCont_factor_norm (p : Parameters) (u : polyGaussCore (d := 4)) :
    2 * contGap p * ‖(u : L2d 4)‖ ^ 2 ≤ ∑ i, ‖(pFactor p i u : L2d 4)‖ ^ 2 := by
  have h := momCont_inner_gap p u
  rw [pInner_pair p u u, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.re_sum] at h
  have h2 : ∑ i, ‖(pFactor p i u : L2d 4)‖ ^ 2 =
      ∑ i, (inner ℂ (pFactor p i u) (pFactor p i u)).re :=
    Finset.sum_congr rfl fun i _ => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h2]
  nlinarith [h]

/-- **The continuous-momentum outer gap.**  On the part of the Fock domain whose vacuum
component vanishes, `contGap p` is a lower bound for the nested Hamiltonian: the sectorwise gap
`Model.sector_gap` supplies the per-sector edge, and `outer_gap_of_sector_gap` glues the sectors.
No gap can hold on the full domain, since the outer vacuum sits in it with energy zero. -/
theorem momCont_outer_gap (p : Parameters)
    (x : FockStatistics.hbosonicFockDom (L2dSpace 4) polyGaussCore)
    (hx0 : (x : FockStatistics.hbosonicFock (L2dSpace 4)) 0 = 0) :
    contGap p * ‖(x : FockStatistics.hbosonicFock (L2dSpace 4))‖ ^ 2 ≤
      quadForm (momContModel p).outerHam x :=
  Model.outer_gap_of_sector_gap (momContModel p) (contGap_pos p).le
    (Model.sector_gap (momContModel p) (momCont_factor_norm p)) x hx0

/-- **The outer form bound off the vacuum.**  The same sectorwise edge bounds the nested
Hamiltonian by `contGap p` times the squared norm of the zero-vacuum part
`‖x‖² − ‖x 0‖²`, with no hypothesis on the vacuum component: the vacuum sector contributes a
nonnegative term.  This is the core-form statement a gap on the zero-vacuum subspace passes
through the graph closure (`momCont_zeroVacuum_closure_gap`). -/
theorem momCont_outer_gap_sub (p : Parameters)
    (x : FockStatistics.hbosonicFockDom (L2dSpace 4) polyGaussCore) :
    contGap p * (‖(x : FockStatistics.hbosonicFock (L2dSpace 4))‖ ^ 2 -
      ‖(x : FockStatistics.hbosonicFock (L2dSpace 4)) 0‖ ^ 2) ≤
      quadForm (momContModel p).outerHam x :=
  Model.outer_gap_of_sector_gap_sub (momContModel p) (contGap_pos p).le
    (Model.sector_gap (momContModel p) (momCont_factor_norm p)) x

/-- The continuous gradient form `X (r+1) · X 0` of the model. -/
noncomputable def momContGrad (r : Fin 3) : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp ((coreRepPoly 4).op (mulOp (X r.succ * X 0)))

private theorem pFactor_inr_succ (p : Parameters) (r : Fin 3) :
    pFactor p (Sum.inr r.succ) = momContGrad r := rfl

set_option maxHeartbeats 2000000 in
-- the five-summand energy and the two sum decompositions exceed the default budget
/-- **The continuous dispersion floor.**  If the continuous gradient energy dominates
`k₀²/2 ‖X₀ψ‖²` — the `‖k‖ ≥ k₀` support condition written on the core — then the inner Hamiltonian
has the gap `k₀/2` on `ψ`.  Only `p_φ` and the gradient rows enter; the wall is nonnegative. -/
theorem momCont_dispersion_floor (p : Parameters) {k₀ : ℝ} (hk : 0 ≤ k₀)
    (ψ : polyGaussCore (d := 4))
    (hgrad : (1 / 2) * k₀ ^ 2 * ‖coreX 0 ψ‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2) :
    (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
  rcases lt_or_eq_of_le hk with hkpos | hk0
  · have hpair := congrArg Complex.re (pInner_pair p ψ ψ)
    simp only [Complex.mul_re, Complex.re_sum] at hpair
    norm_num at hpair
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hpair
    have hP : pFactor p (Sum.inl 0) ψ = coreP 0 ψ := rfl
    have hF : pFactor p (Sum.inr 0) ψ = pField0 p ψ := rfl
    have hsplit : (∑ x : Fin 4, ‖pFactor p (Sum.inr x) ψ‖ ^ 2) =
        ‖pField0 p ψ‖ ^ 2 + ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2 := by
      rw [Fin.sum_univ_succ, hF]
      congr 1
    rw [hP] at hpair
    have henergy : (1 / 2) * (‖coreP 0 ψ‖ ^ 2 +
        ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2) ≤
        (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
      rw [hpair, hsplit]
      nlinarith [sq_nonneg ‖pField0 p ψ‖]
    have hharm := harmonic_lower_bound (d := 4) 0 (α := k₀) hkpos ψ
    linarith [henergy, hgrad, hharm]
  · subst hk0
    rw [zero_div, zero_mul]
    exact Model.nonneg (M := momContModel p) ψ


/-! ## Parity commutation

Field reflection `φ ↦ −φ` and spatial parity `k ↦ −k` commute with the inner Hamiltonian on the
Gaussian core.  Each is a diagonal sign rotation, so every form of the model is carried to `±`
itself and the squared occurrences in the Weyl operator are invariant. -/

open scoped Matrix

private theorem momOp_eq_momPoly (j : Fin 4) (q : MvPolynomial (Fin 4) ℂ) :
    momOp j q = BookProof.NavierStokesFlow.DifferentialL2.momPoly j q := by
  rw [momOp_apply, BookProof.NavierStokesFlow.DifferentialL2.momPoly_apply, smul_eq_C_mul,
    smul_eq_C_mul]
  congr 2
  norm_num

private theorem rotPoly_X_diag {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i j, i ≠ j → O i j = 0) (i : Fin 4) :
    rotPoly O (X i) = C ((O i i : ℝ) : ℂ) * X i := by
  rw [rotPoly_X]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
  intro j _ hj
  rw [hdiag j i hj]
  simp

private theorem rotPoly_mul_self_invariant {O : Matrix (Fin 4) (Fin 4) ℝ}
    {f : MvPolynomial (Fin 4) ℂ} {c : ℂ} (hf : rotPoly O f = C c * f)
    (hc : C c * C c = (1 : MvPolynomial (Fin 4) ℂ)) (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly O (f * (f * q)) = f * (f * rotPoly O q) := by
  rw [map_mul, map_mul, hf]
  calc (C c * f) * ((C c * f) * rotPoly O q) =
      (C c * C c) * (f * (f * rotPoly O q)) := by ring
    _ = f * (f * rotPoly O q) := by rw [hc, one_mul]

private theorem rotPoly_coord_sq {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i j, i ≠ j → O i j = 0) (i : Fin 4)
    (hss : ((O i i : ℝ) : ℂ) * ((O i i : ℝ) : ℂ) = 1) :
    rotPoly O (X i * X i) = X i * X i := by
  have hc : C ((O i i : ℝ) : ℂ) * C ((O i i : ℝ) : ℂ) =
      (1 : MvPolynomial (Fin 4) ℂ) := by
    rw [← map_mul, hss, map_one]
  rw [map_mul, rotPoly_X_diag hdiag]
  calc (C ((O i i : ℝ) : ℂ) * X i) * (C ((O i i : ℝ) : ℂ) * X i) =
      (C ((O i i : ℝ) : ℂ) * C ((O i i : ℝ) : ℂ)) * (X i * X i) := by ring
    _ = X i * X i := by rw [hc, one_mul]

private theorem rotPoly_wall_invariant {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i j, i ≠ j → O i j = 0) (s : Fin 4) (scale offset : ℝ)
    (hss : ((O s s : ℝ) : ℂ) * ((O s s : ℝ) : ℂ) = 1) :
    rotPoly O (wall s scale offset) = wall s scale offset := by
  simp only [wall]
  rw [map_smul, map_sub, rotPoly_coord_sq hdiag s hss, rotPoly_C]

private theorem rotPoly_prod_invariant {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i j, i ≠ j → O i j = 0) (a b : Fin 4)
    (ha : ((O a a : ℝ) : ℂ) * ((O a a : ℝ) : ℂ) = 1)
    (hb : ((O b b : ℝ) : ℂ) * ((O b b : ℝ) : ℂ) = 1) (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly O ((X a * X b) * ((X a * X b) * q)) =
      (X a * X b) * ((X a * X b) * rotPoly O q) := by
  have hf : rotPoly O (X a * X b) =
      C (((O a a : ℝ) : ℂ) * ((O b b : ℝ) : ℂ)) * (X a * X b) := by
    rw [map_mul, rotPoly_X_diag hdiag]
    rw [rotPoly_X_diag hdiag]
    rw [map_mul]
    ring
  have hc : C (((O a a : ℝ) : ℂ) * ((O b b : ℝ) : ℂ)) *
      C (((O a a : ℝ) : ℂ) * ((O b b : ℝ) : ℂ)) = (1 : MvPolynomial (Fin 4) ℂ) := by
    rw [← map_mul]
    have hsplit : (((O a a : ℝ) : ℂ) * ((O b b : ℝ) : ℂ)) *
        (((O a a : ℝ) : ℂ) * ((O b b : ℝ) : ℂ)) =
        (((O a a : ℝ) : ℂ) * ((O a a : ℝ) : ℂ)) *
          (((O b b : ℝ) : ℂ) * ((O b b : ℝ) : ℂ)) := by ring
    rw [hsplit, ha, hb, mul_one, map_one]
  exact rotPoly_mul_self_invariant hf hc q

private theorem rotPoly_momPoly_sq {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : Oᵀ * O = 1) (hdiag : ∀ i j, i ≠ j → O i j = 0)
    (hsign : ∀ i : Fin 4, ((O i i : ℝ) : ℂ) * ((O i i : ℝ) : ℂ) = 1)
    (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly O (BookProof.NavierStokesFlow.DifferentialL2.momPoly (0 : Fin 4)
        (BookProof.NavierStokesFlow.DifferentialL2.momPoly (0 : Fin 4) q)) =
      BookProof.NavierStokesFlow.DifferentialL2.momPoly (0 : Fin 4)
        (BookProof.NavierStokesFlow.DifferentialL2.momPoly (0 : Fin 4) (rotPoly O q)) := by
  rw [rotPoly_momPoly hO 0 (BookProof.NavierStokesFlow.DifferentialL2.momPoly 0 q),
    rotPoly_momPoly hO 0 q]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [map_smul, smul_smul, hsign 0, one_smul]
    · intro l _ hl
      simp [hdiag l 0 hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp [hdiag k 0 hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem rotPoly_momOp_sq {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : Oᵀ * O = 1) (hdiag : ∀ i j, i ≠ j → O i j = 0)
    (hsign : ∀ i : Fin 4, ((O i i : ℝ) : ℂ) * ((O i i : ℝ) : ℂ) = 1)
    (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly O (momOp (0 : Fin 4) (momOp (0 : Fin 4) q)) =
      momOp (0 : Fin 4) (momOp (0 : Fin 4) (rotPoly O q)) := by
  simp only [momOp_eq_momPoly]
  exact rotPoly_momPoly_sq hO hdiag hsign q

/-- The polynomial energy of the continuous-momentum model, before the half. -/
private noncomputable def contEnergyPoly (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  momOp (0 : Fin 4) (momOp (0 : Fin 4) q) +
    ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q)

set_option maxHeartbeats 2000000 in
-- the four form summands and the polynomial rewrite exceed the default budget
private theorem rotPoly_contEnergyPoly (p : Parameters) {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : Oᵀ * O = 1) (hdiag : ∀ i j, i ≠ j → O i j = 0)
    (hsign : ∀ i : Fin 4, ((O i i : ℝ) : ℂ) * ((O i i : ℝ) : ℂ) = 1)
    (q : MvPolynomial (Fin 4) ℂ) :
    rotPoly O (contEnergyPoly p q) = contEnergyPoly p (rotPoly O q) := by
  have hmom := rotPoly_momOp_sq hO hdiag hsign q
  have hterm : ∀ j : Fin 4,
      rotPoly O ((momContModel p).form j * ((momContModel p).form j * q)) =
        (momContModel p).form j * ((momContModel p).form j * rotPoly O q) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [show (momContModel p).form 0 = wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2)
        from rfl]
      refine rotPoly_mul_self_invariant (f := wall 0 (Real.sqrt (p.coupling / 2))
        (p.vev ^ 2)) (c := 1) ?_ ?_ q
      · rw [rotPoly_wall_invariant hdiag 0 _ _ (hsign 0), map_one, one_mul]
      · rw [map_one, one_mul]
    · rw [show (momContModel p).form i.succ = X i.succ * X 0 from rfl]
      exact rotPoly_prod_invariant hdiag i.succ 0 (hsign i.succ) (hsign 0) q
  have hsum : rotPoly O (∑ j : Fin 4, (momContModel p).form j *
      ((momContModel p).form j * q)) =
      ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * rotPoly O q) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  simp only [contEnergyPoly, map_add]
  rw [hmom, hsum]

/-- The core-level inner Hamiltonian of the continuous-momentum model. -/
noncomputable def momContInnerDom (p : Parameters) :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  weylOpDom (fun _ : Fin 1 => (coreRepPoly 4).op (momOp (0 : Fin 4)))
    (fun j : Fin 4 => (coreRepPoly 4).op (mulOp ((momContModel p).form j)))

private theorem innerHam_eq_subtype (p : Parameters) :
    (momContModel p).innerHam = polyGaussCore.subtype.comp (momContInnerDom p) := rfl

set_option maxHeartbeats 2000000 in
-- the substitution `contEnergyPoly` unifies through the core coercions
private theorem momContInnerDom_pgLp (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    momContInnerDom p ⟨pgLp q, pgLp_mem_core q⟩ =
      ⟨pgLp (((1 / 2 : ℝ) : ℂ) • contEnergyPoly p q), pgLp_mem_core _⟩ := by
  refine Subtype.ext ?_
  have h := Model.innerHam_pgLp (M := momContModel p) q
  simpa only [contEnergyPoly, momContModel, Fin.sum_univ_one] using h

set_option maxHeartbeats 2000000 in
-- the polynomial identity is chased through four `coreRot`/`pgLp` rewrites
/-- A diagonal sign rotation commutes with the continuous-momentum inner Hamiltonian. -/
private theorem rotPoly_innerHam_comm (p : Parameters) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) (hdiag : ∀ i j, i ≠ j → O i j = 0)
    (hsign : ∀ i : Fin 4, ((O i i : ℝ) : ℂ) * ((O i i : ℝ) : ℂ) = 1)
    (ψ : polyGaussCore (d := 4)) :
    momContInnerDom p (coreRot O ψ) = coreRot O (momContInnerDom p ψ) := by
  set q := (coreRepPoly 4).equiv.symm ψ with hq
  have hψ : (coreRepPoly 4).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  rw [← hψ, equiv_pgLp_d q, momContInnerDom_pgLp, coreRot_pgLp, momContInnerDom_pgLp,
    coreRot_pgLp, map_smul, rotPoly_contEnergyPoly p hO hdiag hsign]

private theorem fieldReflMatrix_diag : ∀ i j : Fin 4, i ≠ j → fieldReflMatrix i j = 0 := by
  intro i j hij
  simp [fieldReflMatrix, Matrix.diagonal, hij]

private theorem fieldReflMatrix_sign : ∀ i : Fin 4,
    ((fieldReflMatrix i i : ℝ) : ℂ) * ((fieldReflMatrix i i : ℝ) : ℂ) = 1 := by
  intro i
  fin_cases i <;> norm_num [fieldReflMatrix, Matrix.diagonal]

private theorem spatialReflMatrix_diag : ∀ i j : Fin 4, i ≠ j → spatialReflMatrix i j = 0 := by
  intro i j hij
  simp [spatialReflMatrix, Matrix.diagonal, hij]

private theorem spatialReflMatrix_sign : ∀ i : Fin 4,
    ((spatialReflMatrix i i : ℝ) : ℂ) * ((spatialReflMatrix i i : ℝ) : ℂ) = 1 := by
  intro i
  fin_cases i <;> norm_num [spatialReflMatrix, Matrix.diagonal]

/-- Field reflection `φ ↦ −φ` commutes with the continuous-momentum inner Hamiltonian. -/
theorem fieldParity_comm_innerHam (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    momContInnerDom p (fieldParity ψ) = fieldParity (momContInnerDom p ψ) :=
  rotPoly_innerHam_comm p fieldReflMatrix fieldReflMatrix_orth
    fieldReflMatrix_diag fieldReflMatrix_sign ψ

/-- Spatial parity `k ↦ −k` commutes with the continuous-momentum inner Hamiltonian. -/
theorem spatialParity_comm_innerHam (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    momContInnerDom p (spatialParity ψ) = spatialParity (momContInnerDom p ψ) :=
  rotPoly_innerHam_comm p spatialReflMatrix spatialReflMatrix_orth
    spatialReflMatrix_diag spatialReflMatrix_sign ψ

/-! ## Combined momentum and wall completion

With an effective momentum-squared floor `k₂` on the gradient term, completing the
wall square around the shifted centre `v² + (α² − k₂)/λ` gives the combined floor
`μ = α/2 + λv⁴/4 − (λ/4)(v² + (α² − k₂)/λ)²`. -/

private noncomputable def centerQc (p : Parameters) (m : ℝ) :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X 0 * X 0 - C (m : ℂ) : MvPolynomial (Fin 4) ℂ))

private noncomputable def centerQ (p : Parameters) (m : ℝ) :
    polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp (centerQc p m)

set_option maxHeartbeats 1000000 in
private theorem centerQ_symmetric (p : Parameters) (m : ℝ) :
    SymmetricOn (polyGaussCore (d := 4)) (centerQ p m) := by
  refine (coreRepPoly 4).symmetricOn_op (mulOp_polySym ?_)
  change starP (X 0 * X 0 - C (m : ℂ) : MvPolynomial (Fin 4) ℂ) =
    X 0 * X 0 - C (m : ℂ)
  simp [starP_mul, starP_C, Complex.conj_ofReal]

set_option maxHeartbeats 1000000 in
private theorem center_wall_completion_core (p : Parameters) (m : ℝ)
    (ψ : polyGaussCore (d := 4)) :
    ((1 / 2 : ℝ) : ℂ) • pField0c p (pField0c p ψ) =
      ((p.coupling * (m - p.vev ^ 2) / 2 : ℝ) : ℂ) • pCoreXc (pCoreXc ψ) +
        ((p.coupling * (p.vev ^ 4 - m ^ 2) / 4 : ℝ) : ℂ) • ψ +
        ((p.coupling / 4 : ℝ) : ℂ) • centerQc p m (centerQc p m ψ) := by
  let q := (coreRepPoly 4).equiv.symm ψ
  have hψ : (coreRepPoly 4).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  have hC (c : ℂ) (r : MvPolynomial (Fin 4) ℂ) :
      (coreRepPoly 4).equiv (C c * r) = c • (coreRepPoly 4).equiv r := by
    apply Subtype.ext
    rw [CoreRep.coe_equiv, Submodule.coe_smul, CoreRep.coe_equiv]
    rw [← smul_eq_C_mul]
    rw [← HermiteProductCore.pgMap_apply, map_smul, HermiteProductCore.pgMap_apply]
  have hform : (momContModel p).form 0 =
      wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2) := rfl
  have h := congrArg (fun r => (coreRepPoly 4).equiv r) (wall_completion p m q)
  simp only [map_smul, map_add, hC, hψ] at h
  simpa [q, pField0c, centerQc, pCoreXc, CoreRep.op_apply, mulOp, hψ, mul_assoc,
    pow_two, hform] using h

set_option maxHeartbeats 4000000 in
private theorem pField_norm_at (p : Parameters) (m : ℝ) (ψ : polyGaussCore (d := 4)) :
    ‖pField0 p ψ‖ ^ 2 =
      p.coupling * (m - p.vev ^ 2) * ‖coreX 0 ψ‖ ^ 2 +
        p.coupling * (p.vev ^ 4 - m ^ 2) / 2 * ‖(ψ : L2d 4)‖ ^ 2 +
        p.coupling / 2 * ‖centerQ p m ψ‖ ^ 2 := by
  have hcore := center_wall_completion_core p m ψ
  have h0 : inner ℂ (ψ : L2d 4) ((pField0c p (pField0c p ψ) : L2d 4)) =
      ‖pField0 p ψ‖ ^ 2 := by
    have hs := pField0_symmetric p ψ (pField0c p ψ)
    change inner ℂ (pField0 p ψ) ((pField0c p ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((pField0c p (pField0c p ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (pField0 p ψ)
  have hX : inner ℂ (ψ : L2d 4) ((pCoreXc (pCoreXc ψ) : L2d 4)) =
      ‖coreX 0 ψ‖ ^ 2 := by
    have hs := coreX_symmetric 0 ψ (pCoreXc ψ)
    change inner ℂ (coreX 0 ψ) ((pCoreXc ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((pCoreXc (pCoreXc ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (coreX 0 ψ)
  have hQ : inner ℂ (ψ : L2d 4) ((centerQc p m (centerQc p m ψ) : L2d 4)) =
      ‖centerQ p m ψ‖ ^ 2 := by
    have hs := centerQ_symmetric p m ψ (centerQc p m ψ)
    change inner ℂ (centerQ p m ψ) ((centerQc p m ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((centerQc p m (centerQc p m ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (centerQ p m ψ)
  have hψn : inner ℂ (ψ : L2d 4) (ψ : L2d 4) = ‖(ψ : L2d 4)‖ ^ 2 :=
    mod_cast inner_self_eq_norm_sq_to_K (ψ : L2d 4)
  have h2 := congrArg (fun z : polyGaussCore (d := 4) => inner ℂ (ψ : L2d 4) (z : L2d 4))
    hcore
  simp only [Submodule.coe_smul, Submodule.coe_add] at h2
  simp only [inner_add_right, inner_smul_right] at h2
  rw [h0, hX, hQ, hψn] at h2
  have h2r := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im] at h2r
  norm_num at h2r
  linear_combination 2 * h2r

set_option maxHeartbeats 4000000 in
/-- **Combined momentum and wall floor.**  For any `k₂, α ≥ 0` with `0 < α`, if the
continuous gradient energy dominates `k₂/2 ‖X₀ ψ‖²`, then the inner energy dominates
`(α/2 + λv⁴/4 − (λ/4)(v² + (α² − k₂)/λ)²) ‖ψ‖²`. -/
theorem dispersion_wall_combined_floor (p : Parameters) {k₂ α : ℝ} (hk : 0 ≤ k₂)
    (hα : 0 < α) (ψ : polyGaussCore (d := 4))
    (hgrad : (1 / 2) * k₂ * ‖coreX 0 ψ‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2) :
    (α / 2 + p.coupling * p.vev ^ 4 / 4 -
        (p.coupling / 4) * (p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling) ^ 2) *
        ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
  have hpair := congrArg Complex.re (pInner_pair p ψ ψ)
  simp only [Complex.mul_re, Complex.re_sum] at hpair
  norm_num at hpair
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hpair
  have hnorm_i : ∀ i, (inner ℂ (pFactor p i ψ) (pFactor p i ψ)).re =
      ‖pFactor p i ψ‖ ^ 2 :=
    fun i => by simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (x := pFactor p i ψ))
  have hsum2 : ‖pFactor p (Sum.inl 0) ψ‖ ^ 2 +
      ∑ x : Fin 4, ‖pFactor p (Sum.inr x) ψ‖ ^ 2 =
      ‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2 +
        ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2 := by
    have h0 : pFactor p (Sum.inl 0) ψ = coreP 0 ψ := rfl
    have h1 : pFactor p (Sum.inr 0) ψ = pField0 p ψ := rfl
    have h2 : ∀ i : Fin 3, pFactor p (Sum.inr i.succ) ψ = momContGrad i ψ :=
      fun i => congrArg (fun L : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 => L ψ)
        (pFactor_inr_succ p i)
    rw [Fin.sum_univ_succ]
    rw [h0, h1]
    have hs : (∑ i : Fin 3, ‖pFactor p (Sum.inr i.succ) ψ‖ ^ 2) =
        ∑ i : Fin 3, ‖momContGrad i ψ‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [h2 i]
    rw [hs, add_assoc]
  have henergy : (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2 +
      ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2) ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
    rw [hpair, hsum2]
  set m : ℝ := p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling
  have hfield := pField_norm_at p m ψ
  have hc : p.coupling ≠ 0 := ne_of_gt p.coupling_pos
  have hm : m - p.vev ^ 2 = (α ^ 2 - k₂) / p.coupling := by
    dsimp [m]
    ring
  rw [hm] at hfield
  have hmul : p.coupling * ((α ^ 2 - k₂) / p.coupling) = α ^ 2 - k₂ := by
    field_simp
  have hmul2 : p.coupling * (p.vev ^ 4 - m ^ 2) / 2 =
      p.coupling * p.vev ^ 4 / 2 - p.coupling * m ^ 2 / 2 := by ring
  rw [hmul, hmul2] at hfield
  have hharm := harmonic_lower_bound (d := 4) 0 hα ψ
  have hQ : 0 ≤ p.coupling / 4 * ‖centerQ p m ψ‖ ^ 2 := by
    have := p.coupling_pos
    positivity
  have he : ‖pField0 p ψ‖ ^ 2 = (α ^ 2 - k₂) * ‖coreX 0 ψ‖ ^ 2 +
      (p.coupling * p.vev ^ 4 / 2 - p.coupling * m ^ 2 / 2) * ‖(ψ : L2d 4)‖ ^ 2 +
      p.coupling / 2 * ‖centerQ p m ψ‖ ^ 2 := hfield
  have hcomb : (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + ‖pField0 p ψ‖ ^ 2 +
      ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2) ≥
      (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + α ^ 2 * ‖coreX 0 ψ‖ ^ 2) +
        (p.coupling * p.vev ^ 4 / 4 - p.coupling * m ^ 2 / 4) * ‖(ψ : L2d 4)‖ ^ 2 +
        p.coupling / 4 * ‖centerQ p m ψ‖ ^ 2 := by
    rw [he]
    nlinarith [hgrad]
  have hscalar : (α / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + α ^ 2 * ‖coreX 0 ψ‖ ^ 2) := hharm
  have hfinal : (α / 2 + p.coupling * p.vev ^ 4 / 4 -
      (p.coupling / 4) * m ^ 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
    have h := hcomb.trans henergy
    nlinarith [hscalar, hQ, h]
  simpa [m] using hfinal

/-- The combined floor is nondecreasing in the effective momentum-squared floor `k₂`, in
the range where the completion centre `v² + (α² − k₂)/λ` stays nonnegative. -/
theorem combined_floor_mono (p : Parameters) {α k₁ k₂ : ℝ}
    (hm₁ : 0 ≤ p.vev ^ 2 + (α ^ 2 - k₁) / p.coupling)
    (hm₂ : 0 ≤ p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling)
    (hk : k₁ ≤ k₂) :
    α / 2 + p.coupling * p.vev ^ 4 / 4 -
        (p.coupling / 4) * (p.vev ^ 2 + (α ^ 2 - k₁) / p.coupling) ^ 2 ≤
      α / 2 + p.coupling * p.vev ^ 4 / 4 -
        (p.coupling / 4) * (p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling) ^ 2 := by
  set m₁ : ℝ := p.vev ^ 2 + (α ^ 2 - k₁) / p.coupling
  set m₂ : ℝ := p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling
  have hc := p.coupling_pos
  have hm₁0 : 0 ≤ m₁ := by simpa [m₁] using hm₁
  have hm₂0 : 0 ≤ m₂ := by simpa [m₂] using hm₂
  have hmle : m₂ ≤ m₁ := by
    have : (α ^ 2 - k₂) / p.coupling ≤ (α ^ 2 - k₁) / p.coupling := by
      apply div_le_div_of_nonneg_right ?_ (le_of_lt hc)
      linarith
    linarith
  have hsq : m₂ ^ 2 ≤ m₁ ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ p.coupling / 4 by positivity)
  linarith

/-- **Single-well high-momentum closure.**  When `k₂ > λv²`, the combined floor
attained at `α = √(k₂ − λv²)` is `½√(k₂ − λv²) + λv⁴/4`, retaining the
constant `λv⁴/4`. -/
theorem dispersion_wall_single_well (p : Parameters) {k₂ : ℝ}
    (hk : p.coupling * p.vev ^ 2 < k₂) (ψ : polyGaussCore (d := 4))
    (hgrad : (1 / 2) * k₂ * ‖coreX 0 ψ‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2) :
    (Real.sqrt (k₂ - p.coupling * p.vev ^ 2) / 2 + p.coupling * p.vev ^ 4 / 4) *
        ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
  set s : ℝ := k₂ - p.coupling * p.vev ^ 2
  have hs : 0 < s := by linarith
  have hα : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hα2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hk0 : 0 ≤ k₂ := by
    have := p.coupling_pos; have := p.vev_pos
    have hv2 : 0 < p.vev ^ 2 := pow_pos this 2
    have : 0 < p.coupling * p.vev ^ 2 := mul_pos ‹_› hv2
    linarith
  have hfloor := dispersion_wall_combined_floor p hk0 hα ψ hgrad
  have hcentre : p.vev ^ 2 + (Real.sqrt s ^ 2 - k₂) / p.coupling = p.vev ^ 2 + (-p.vev ^ 2) := by
    rw [hα2]
    have h1 : s - k₂ = -(p.coupling * p.vev ^ 2) := by dsimp [s]; ring
    rw [h1]
    have hc : p.coupling ≠ 0 := ne_of_gt p.coupling_pos
    field_simp [hc]
  have hzero : p.vev ^ 2 + (-p.vev ^ 2) = 0 := by ring
  have hcenter0 : p.vev ^ 2 + (Real.sqrt s ^ 2 - k₂) / p.coupling = 0 := hcentre.trans hzero
  have hval : Real.sqrt s / 2 + p.coupling * p.vev ^ 4 / 4 -
      (p.coupling / 4) * (p.vev ^ 2 + (Real.sqrt s ^ 2 - k₂) / p.coupling) ^ 2 =
      Real.sqrt s / 2 + p.coupling * p.vev ^ 4 / 4 := by rw [hcenter0]; ring
  rwa [hval] at hfloor

set_option maxHeartbeats 1000000 in
-- Graph-norm limit passes the combined momentum-and-wall core inequality to `clDom`.
/-- **Combined momentum and wall floor on `clDom`.**  If `x` in the closed operator
domain is the graph-norm limit of core vectors `u n` satisfying the effective
momentum-squared floor `(k₂/2) ‖X₀ (u n)‖² ≤ ½ ∑ᵣ ‖momContGrad r (u n)‖²`, then the
combined gap `α/2 + λv⁴/4 − (λ/4)(v² + (α² − k₂)/λ)²` holds on `x` in the closed form. -/
theorem momCont_closure_dispersion_wall_floor (p : Parameters) {k₂ α : ℝ}
    (hk : 0 ≤ k₂) (hα : 0 < α) (x : clDom (momContModel p).innerHam)
    (u : ℕ → polyGaussCore (d := 4))
    (hu : Filter.Tendsto (fun n => (u n : L2d 4)) Filter.atTop (nhds (x : L2d 4)))
    (hHu : Filter.Tendsto (fun n => (momContModel p).innerHam (u n)) Filter.atTop
      (nhds (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric x)))
    (hgrad : ∀ n, (1 / 2) * k₂ * ‖coreX 0 (u n)‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r (u n)‖ ^ 2) :
    (α / 2 + p.coupling * p.vev ^ 4 / 4 -
        (p.coupling / 4) * (p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling) ^ 2) *
        ‖(x : L2d 4)‖ ^ 2 ≤
      FarisLavine.quadForm
        (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
          (momContModel p).symmetric) x := by
  let c : ℝ := α / 2 + p.coupling * p.vev ^ 4 / 4 -
    (p.coupling / 4) * (p.vev ^ 2 + (α ^ 2 - k₂) / p.coupling) ^ 2
  have hlhs : Filter.Tendsto (fun n => c * ‖(u n : L2d 4)‖ ^ 2) Filter.atTop
      (nhds (c * ‖(x : L2d 4)‖ ^ 2)) :=
    (hu.norm.pow 2).const_mul c
  have hrhs : Filter.Tendsto
      (fun n => (inner ℂ (u n : L2d 4) ((momContModel p).innerHam (u n))).re)
      Filter.atTop
      (nhds (FarisLavine.quadForm
        (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
          (momContModel p).symmetric) x)) :=
    (Complex.continuous_re.tendsto _).comp (hu.inner hHu)
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall fun n =>
      dispersion_wall_combined_floor p hk hα (u n) (hgrad n))

set_option maxHeartbeats 1000000 in
-- Graph-norm limit passes the single-well high-`k` core inequality to `clDom`.
/-- **Single-well momentum and wall floor on `clDom`.**  When `k₂ > λ v²` along a
graph-convergent core sequence `(u n) → x`, the exact closed-form energy dominates
`(√(k₂ − λ v²)/2 + λ v⁴/4) ‖x‖²`. -/
theorem momCont_closure_dispersion_wall_single_well (p : Parameters) {k₂ : ℝ}
    (hk : p.coupling * p.vev ^ 2 < k₂) (x : clDom (momContModel p).innerHam)
    (u : ℕ → polyGaussCore (d := 4))
    (hu : Filter.Tendsto (fun n => (u n : L2d 4)) Filter.atTop (nhds (x : L2d 4)))
    (hHu : Filter.Tendsto (fun n => (momContModel p).innerHam (u n)) Filter.atTop
      (nhds (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric x)))
    (hgrad : ∀ n, (1 / 2) * k₂ * ‖coreX 0 (u n)‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r (u n)‖ ^ 2) :
    (Real.sqrt (k₂ - p.coupling * p.vev ^ 2) / 2 + p.coupling * p.vev ^ 4 / 4) *
        ‖(x : L2d 4)‖ ^ 2 ≤
      FarisLavine.quadForm
        (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
          (momContModel p).symmetric) x := by
  let c : ℝ := Real.sqrt (k₂ - p.coupling * p.vev ^ 2) / 2 + p.coupling * p.vev ^ 4 / 4
  have hlhs : Filter.Tendsto (fun n => c * ‖(u n : L2d 4)‖ ^ 2) Filter.atTop
      (nhds (c * ‖(x : L2d 4)‖ ^ 2)) :=
    (hu.norm.pow 2).const_mul c
  have hrhs : Filter.Tendsto
      (fun n => (inner ℂ (u n : L2d 4) ((momContModel p).innerHam (u n))).re)
      Filter.atTop
      (nhds (FarisLavine.quadForm
        (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
          (momContModel p).symmetric) x)) :=
    (Complex.continuous_re.tendsto _).comp (hu.inner hHu)
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall fun n =>
      dispersion_wall_single_well p hk (u n) (hgrad n))

end BookProof.Phi4
