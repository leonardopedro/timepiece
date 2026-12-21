import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Phi4.ChapterScalarInInFrg
import BookProof.Phi4.ChapterScalarEnergy

/-!
# Regulated continuous-momentum scalar model and `IF3` factorization surface

This module begins `IF3` of `PHI4_ININ_FRG_PLAN.md` without Euclidean
continuation or momentum discretization.

* The CS regulator profile `R_CS(k) = κ²` and the Gaussian profile
  `R_G(k) = κ² exp(-|k|²/κ²)` are defined on continuous momenta `k : Fin 3 → ℝ`.
  Both are nonnegative and invariant under orthogonal `Fin 3` rotations.
  The Gaussian profile is pointwise bounded by the CS profile.
* The CS-regulated model is an exact `Model 4 1 5`: its first four forms are
  those of `momContModel` and its last form is `κ φ`.  Hence the generic Mehler
  ESA/positivity results apply directly, and its inner and outer Stone flows are
  the Friedrichs flows of the regulated one-particle Hamiltonian.
* The outer Stone flow is `Γ` of the inner Stone flow, and pure product states
  factorize their return amplitude.  This gives the exact algebraic
  `n`-particle factorization `Z_n = Z_1^n`, and conditional on the branch choice
  `log(Z_1^n) = n log Z_1`, the connected and Legendre factorizations.
-/

namespace BookProof.Phi4

open MvPolynomial Matrix
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore BookProof.EsaClosure BookProof.FarisLavine
open BookProof.YangMillsNonAbelianEsa BookProof.ChapterSpectralMultiplication
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.SecondQuantizationFriedrichs BookProof.FriedrichsExtension
  YangMillsFriedrichs FriedrichsCanonical
open TensorCore TensorPerm SecondQuantizationCore FockStatistics ReducedEsa
open scoped InnerProductSpace

noncomputable section

/-! ## Continuous-momentum regulator profiles -/

/-- Squared Euclidean norm of the continuous momentum `k : Fin 3 → ℝ`. -/
def sqNorm3 (k : Fin 3 → ℝ) : ℝ := ∑ i, k i ^ 2

theorem sqNorm3_nonneg (k : Fin 3 → ℝ) : 0 ≤ sqNorm3 k :=
  Finset.sum_nonneg fun i _ => sq_nonneg (k i)

theorem sqNorm3_eq_dot (k : Fin 3 → ℝ) : sqNorm3 k = k ⬝ᵥ k := by
  simp [sqNorm3, dotProduct, sq]

/-- Orthogonal `Fin 3` rotations preserve the continuous momentum norm. -/
theorem sqNorm3_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (k : Fin 3 → ℝ) : sqNorm3 (R *ᵥ k) = sqNorm3 k := by
  have hrow : R *ᵥ k = k ᵥ* Rᵀ := by
    simpa using (Matrix.mulVec_transpose Rᵀ k)
  rw [sqNorm3_eq_dot, sqNorm3_eq_dot]
  calc (R *ᵥ k) ⬝ᵥ (R *ᵥ k)
      = (k ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ k) := by rw [hrow]
    _ = (k ᵥ* Rᵀ) ᵥ* R ⬝ᵥ k := by rw [Matrix.dotProduct_mulVec]
    _ = k ᵥ* (Rᵀ * R) ⬝ᵥ k := by rw [Matrix.vecMul_vecMul]
    _ = k ⬝ᵥ k := by rw [hR, Matrix.vecMul_one]

/-- Constant CS regulator `R_CS(k) = κ²`. -/
def momContRegulatorCS (κ : ℝ) (_k : Fin 3 → ℝ) : ℝ := κ ^ 2

/-- Gaussian regulator `R_G(k) = κ² exp(-|k|²/κ²)`.  With Lean's division by
zero convention the value at `κ = 0` is `0`. -/
def momContRegulatorG (κ : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  κ ^ 2 * Real.exp (-(sqNorm3 k) / κ ^ 2)

theorem momContRegulatorCS_nonneg (κ : ℝ) (k : Fin 3 → ℝ) :
    0 ≤ momContRegulatorCS κ k :=
  sq_nonneg κ

theorem momContRegulatorG_nonneg (κ : ℝ) (k : Fin 3 → ℝ) :
    0 ≤ momContRegulatorG κ k :=
  mul_nonneg (sq_nonneg κ) (Real.exp_pos _).le

theorem momContRegulatorCS_zero (k : Fin 3 → ℝ) :
    momContRegulatorCS 0 k = 0 := by
  simp [momContRegulatorCS]

theorem momContRegulatorG_zero (k : Fin 3 → ℝ) :
    momContRegulatorG 0 k = 0 := by
  simp [momContRegulatorG]

/-- The Gaussian regulator is dominated by the constant CS regulator. -/
theorem momContRegulatorG_le_CS (κ : ℝ) (k : Fin 3 → ℝ) :
    momContRegulatorG κ k ≤ momContRegulatorCS κ k := by
  unfold momContRegulatorG momContRegulatorCS
  have hdiv : -(sqNorm3 k) / κ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [sqNorm3_nonneg k]) (sq_nonneg κ)
  have hexp : Real.exp (-(sqNorm3 k) / κ ^ 2) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hdiv
  have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg κ)
  simpa [mul_one] using hmul

theorem momContRegulatorCS_rotation_invariance
    {R : Matrix (Fin 3) (Fin 3) ℝ} (_hR : Rᵀ * R = 1) (κ : ℝ) (k : Fin 3 → ℝ) :
    momContRegulatorCS κ (R *ᵥ k) = momContRegulatorCS κ k := rfl

theorem momContRegulatorG_rotation_invariance
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (κ : ℝ) (k : Fin 3 → ℝ) :
    momContRegulatorG κ (R *ᵥ k) = momContRegulatorG κ k := by
  unfold momContRegulatorG
  rw [sqNorm3_mulVec hR k]

/-! ## Exact CS-regulated scalar model -/

/-- The CS-regulated continuous-momentum scalar model.  Its fifth form is the
quadratic counterterm `κ φ`, so the Mehler form sum contains `κ² φ²`. -/
def momContRegCSModel (p : Parameters) (κ : ℝ) : Model 4 1 5 where
  momentum := fun _ => 0
  distinct := fun _ _ _ => Subsingleton.elim _ _
  form := Fin.cases (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2))
    (fun i => Fin.cases (X 1 * X 0)
      (fun j => Fin.cases (X 2 * X 0)
        (fun l => Fin.cases (X 3 * X 0)
          (fun m => Fin.cases ((κ : ℂ) • X 0)
            (fun z : Fin 0 => Fin.elim0 z) m) l) j) i)
  real_form := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact real_wall ..
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (realCoeff_X 1).mul (realCoeff_X 0)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (realCoeff_X 2).mul (realCoeff_X 0)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (realCoeff_X 3).mul (realCoeff_X 0)
    refine Fin.cases ?_ (fun z : Fin 0 => Fin.elim0 z) i
    · exact RealCoeff.smul (realCoeff_X 0)

/-- The first four forms of the CS-regulated model agree with the unregulated
continuous-momentum model. -/
theorem momContRegCSModel_form_eq_momContModel (p : Parameters) (κ : ℝ) (j : Fin 4) :
    (momContRegCSModel p κ).form (Fin.castSucc j) = (momContModel p).form j := by
  fin_cases j <;> rfl

/-- The added CS form is `κ φ`. -/
theorem momContRegCSModel_form_four (p : Parameters) (κ : ℝ) :
    (momContRegCSModel p κ).form 4 = ((κ : ℂ) • X 0) := rfl

/-! ## Friedrichs flows for the CS-regulated model -/

/-- The positive symmetric one-particle operator of the CS-regulated model. -/
def momContRegCSPosSymOp (p : Parameters) (κ : ℝ) : PosSymOp (L2dSpace 4).carrier where
  dom := polyGaussCore (d := 4)
  op := (momContRegCSModel p κ).innerHam
  sym := (momContRegCSModel p κ).symmetric
  pos := fun x => (momContRegCSModel p κ).nonneg x

/-- The Friedrichs self-adjoint extension of the regulated one-particle Hamiltonian. -/
noncomputable def momContRegCSInnerFriedrichs (p : Parameters) (κ : ℝ) :
    UnboundedSelfAdjoint (L2d 4) :=
  friedrichsUSA (momContRegCSPosSymOp p κ) (polyGaussCore_dense (d := 4))

/-- The Friedrichs self-adjoint extension of the regulated outer Hamiltonian. -/
noncomputable def momContRegCSOuterFriedrichs (p : Parameters) (κ : ℝ) :
    UnboundedSelfAdjoint (hbosonicFock (L2dSpace 4)) :=
  hbosonicFriedrichsUSA (momContRegCSPosSymOp p κ) (polyGaussCore_dense (d := 4))

/-- The regulated inner Stone flow. -/
noncomputable def momContRegCSInnerFlow (p : Parameters) (κ : ℝ) (t : ℝ) :
    L2d 4 →L[ℂ] L2d 4 :=
  (momContRegCSInnerFriedrichs p κ).stoneU t

/-- The regulated outer Stone flow. -/
noncomputable def momContRegCSOuterFlow (p : Parameters) (κ : ℝ) (t : ℝ) :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  (momContRegCSOuterFriedrichs p κ).stoneU t

theorem momContRegCS_innerFlow_isSelfAdjointExtension (p : Parameters) (κ : ℝ) :
    IsSelfAdjointExtension (momContRegCSModel p κ).innerHam
      (momContRegCSInnerFriedrichs p κ).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension (momContRegCSPosSymOp p κ)
      (polyGaussCore_dense (d := 4)))

theorem momContRegCS_outerFlow_isSelfAdjointExtension (p : Parameters) (κ : ℝ) :
    IsSelfAdjointExtension (momContRegCSModel p κ).outerHam
      (momContRegCSOuterFriedrichs p κ).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension
      (hbosonicDGammaPosSymOp (momContRegCSPosSymOp p κ))
      (dense_hbosonicDGammaDom (momContRegCSPosSymOp p κ) (polyGaussCore_dense (d := 4))))

theorem momContRegCS_innerFlow_isStoneFlow (p : Parameters) (κ : ℝ) :
    IsStoneFlow (momContRegCSInnerFriedrichs p κ) (momContRegCSInnerFlow p κ) :=
  isStoneFlow_stoneU _

theorem momContRegCS_outerFlow_isStoneFlow (p : Parameters) (κ : ℝ) :
    IsStoneFlow (momContRegCSOuterFriedrichs p κ) (momContRegCSOuterFlow p κ) :=
  isStoneFlow_stoneU _

/-- **Outer factorization for the regulated CS model**: the outer flow is `Γ`
of the inner flow. -/
theorem momContRegCS_outerFlow_eq_gammaBosonic (p : Parameters) (κ : ℝ) (t : ℝ) :
    momContRegCSOuterFlow p κ t =
      gammaBosonicCompleteCLM (L2dSpace 4) (momContRegCSInnerFlow p κ t)
        (fun x => (momContRegCSInnerFriedrichs p κ).norm_stoneU_apply t x) := by
  unfold momContRegCSOuterFlow momContRegCSInnerFlow momContRegCSOuterFriedrichs
    momContRegCSInnerFriedrichs
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (momContRegCSPosSymOp p κ)
    (polyGaussCore_dense (d := 4)) t).symm

/-- **Exact `n`-particle pure-product return factorization** for the regulated
CS scalar model. -/
theorem momContRegCS_outer_purePow_return_amplitude (p : Parameters) (κ : ℝ) (t : ℝ)
    (n : ℕ) (ψ : L2d 4) :
    ⟪purePowBosonicState n ψ, momContRegCSOuterFlow p κ t (purePowBosonicState n ψ)⟫_ℂ =
      (⟪ψ, momContRegCSInnerFlow p κ t ψ⟫_ℂ) ^ n := by
  rw [momContRegCS_outerFlow_eq_gammaBosonic p κ t,
    gammaBosonicCompleteCLM_purePowBosonicState]
  unfold purePowBosonicState
  rw [lp.inner_single_left, lp.single_apply_self]
  change ⟪sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ)),
      sectorEmb (L2dSpace 4) n
        (purePow (L2dSpace 4) n (fun _ => momContRegCSInnerFlow p κ t ψ))⟫_ℂ =
    (⟪ψ, momContRegCSInnerFlow p κ t ψ⟫_ℂ) ^ n
  rw [(sectorEmb (L2dSpace 4) n).inner_map_map, inner_purePow]
  simp

/-! ## `Z`, `W`, and Legendre factorization from the pure-product amplitude -/

/-- The source-free `n`-particle amplitude `Z_n = ⟪ψ^{⊗ n}, e^{-itH_out} ψ^{⊗ n}⟫`. -/
def ininZPure (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4) : ℂ :=
  ⟪purePowBosonicState n ψ, momContRegCSOuterFlow p κ t (purePowBosonicState n ψ)⟫_ℂ

theorem ininZPure_factorization (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4) :
    ininZPure p κ t n ψ = (ininZPure p κ t 1 ψ) ^ n := by
  have h1 : ininZPure p κ t 1 ψ = ⟪ψ, momContRegCSInnerFlow p κ t ψ⟫_ℂ := by
    unfold ininZPure
    rw [momContRegCS_outer_purePow_return_amplitude p κ t 1 ψ]
    simp
  calc
    ininZPure p κ t n ψ =
        (⟪ψ, momContRegCSInnerFlow p κ t ψ⟫_ℂ) ^ n := by
      unfold ininZPure
      exact momContRegCS_outer_purePow_return_amplitude p κ t n ψ
    _ = (ininZPure p κ t 1 ψ) ^ n := by
      rw [h1]

/-- Connected source-free functional `W_n = -i log Z_n`. -/
def ininWPure (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4) : ℂ :=
  -Complex.I * Complex.log (ininZPure p κ t n ψ)

/-- Exact multiplicative factorization of `W_n` on the chosen logarithm branch. -/
theorem ininWPure_factorization (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4)
    (hlog : Complex.log (ininZPure p κ t 1 ψ ^ n) =
      (n : ℂ) * Complex.log (ininZPure p κ t 1 ψ)) :
    ininWPure p κ t n ψ = (n : ℂ) * ininWPure p κ t 1 ψ := by
  unfold ininWPure
  rw [ininZPure_factorization, hlog]
  ring

/-- Linear Legendre transform on one scalar source value. -/
def ininLinearLegendre (W J φ : ℂ) : ℂ := W - J * φ

theorem ininLinearLegendre_factorization (n : ℕ) (hn : (n : ℂ) ≠ 0)
    (Wn W1 J φ : ℂ) (hW : Wn = (n : ℂ) * W1) :
    ininLinearLegendre Wn J φ =
      (n : ℂ) * ininLinearLegendre W1 J (φ / (n : ℂ)) := by
  unfold ininLinearLegendre
  rw [hW]
  field_simp [hn]

/-- The source-free one-scalar Legendre functional for the regulated model. -/
def ininGammaPure (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4)
    (J φ : ℂ) : ℂ :=
  ininLinearLegendre (ininWPure p κ t n ψ) J φ

/-- Exact `n`-particle Legendre factorization `Γ_n[φ] = n Γ_1[φ/n]`. -/
theorem ininGammaPure_factorization (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d 4) (J φ : ℂ) (hn : n ≠ 0)
    (hlog : Complex.log (ininZPure p κ t 1 ψ ^ n) =
      (n : ℂ) * Complex.log (ininZPure p κ t 1 ψ)) :
    ininGammaPure p κ t n ψ J φ =
      (n : ℂ) * ininGammaPure p κ t 1 ψ J (φ / (n : ℂ)) := by
  unfold ininGammaPure
  exact ininLinearLegendre_factorization n (by exact_mod_cast hn) _ _ J φ
    (ininWPure_factorization p κ t n ψ hlog)

end

end BookProof.Phi4
