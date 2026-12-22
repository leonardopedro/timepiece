import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Phi4.ChapterScalarInInFrg
import BookProof.Phi4.ChapterScalarEnergy
import BookProof.ChapterLinftyMultiplication
import BookProof.Toolbox.ChapterKatoRellichRelative

/-!
# Regulated continuous-momentum scalar model and `IF3` factorization surface

This module begins `IF3` of `PHI4_ININ_FRG_PLAN.md` without Euclidean
continuation or momentum discretization.

* The CS regulator profile `R_CS(k) = κ²` and the Gaussian profile
  `R_G(k) = κ² exp(-|k|²/κ²)` are defined on continuous momenta `k : Fin 3 → ℝ`.
  Both are nonnegative and invariant under orthogonal `Fin 3` rotations.
  The Gaussian profile is pointwise bounded by the CS profile and is realized
  as a bounded self-adjoint nonnegative multiplication operator `gaussRegMul`
  on `L²(ℝ⁴)` with operator norm at most `κ²`.  The Gaussian potential
  `R_G(k) φ²` is a symmetric nonnegative form on the Hermite core, and
  `momContGaussianPosSymOp` packages the Gaussian-regulated Hamiltonian as a
  positive symmetric core operator with Friedrichs inner/outer Stone flows,
  pure-product and `Z`/`W`/Legendre factorization.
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
open MeasureTheory ENNReal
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

/-! ## Gaussian regulator as a bounded multiplication operator -/

open BookProof.ChapterLinftyMultiplication

/-- The Gaussian regulator `R_G(k)` as a multiplication symbol on
`L²(ℝ⁴) = L²(ℝ_φ × ℝ³_k)`. -/
def gaussRegFun (κ : ℝ) : Vd 4 → ℂ :=
  fun x => ((momContRegulatorG κ (fun i : Fin 3 => x i.succ) : ℝ) : ℂ)

theorem continuous_gaussRegFun (κ : ℝ) : Continuous (gaussRegFun κ) := by
  unfold gaussRegFun momContRegulatorG sqNorm3
  fun_prop

theorem memLp_top_gaussRegFun (κ : ℝ) :
    MemLp (gaussRegFun κ) ⊤ (volume : Measure (Vd 4)) := by
  refine ⟨(continuous_gaussRegFun κ).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_exponent_top]
  have hbound : eLpNormEssSup (gaussRegFun κ) (volume : Measure (Vd 4)) ≤
      ENNReal.ofReal (κ ^ 2) := by
    refine eLpNormEssSup_le_of_ae_bound ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [gaussRegFun, Complex.norm_real, Real.norm_eq_abs]
    have hnn := momContRegulatorG_nonneg κ (fun i : Fin 3 => x i.succ)
    have hle := momContRegulatorG_le_CS κ (fun i : Fin 3 => x i.succ)
    rw [abs_of_nonneg hnn]
    exact hle
  exact hbound.trans_lt ENNReal.ofReal_lt_top

/-- The bounded Gaussian-regulator multiplication operator on `L²(ℝ⁴)`. -/
noncomputable def gaussRegMul (κ : ℝ) : L2d 4 →L[ℂ] L2d 4 :=
  multOp (μ := (volume : Measure (Vd 4))) (gaussRegFun κ) (memLp_top_gaussRegFun κ)

theorem gaussRegMul_norm_le (κ : ℝ) : ‖gaussRegMul κ‖ ≤ κ ^ 2 := by
  unfold gaussRegMul
  refine (norm_multOp_le (gaussRegFun κ) (memLp_top_gaussRegFun κ)).trans ?_
  have hbound : eLpNorm (gaussRegFun κ) ⊤ (volume : Measure (Vd 4)) ≤
      ENNReal.ofReal (κ ^ 2) := by
    refine eLpNormEssSup_le_of_ae_bound ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [gaussRegFun, Complex.norm_real, Real.norm_eq_abs]
    have hnn := momContRegulatorG_nonneg κ (fun i : Fin 3 => x i.succ)
    have hle := momContRegulatorG_le_CS κ (fun i : Fin 3 => x i.succ)
    rw [abs_of_nonneg hnn]
    exact hle
  calc (eLpNorm (gaussRegFun κ) ⊤ (volume : Measure (Vd 4))).toReal
      ≤ (ENNReal.ofReal (κ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = κ ^ 2 := ENNReal.toReal_ofReal (sq_nonneg κ)

theorem gaussRegMul_inner_adjoint (κ : ℝ) (f g : L2d 4) :
    inner ℂ (gaussRegMul κ f) g = inner ℂ f (gaussRegMul κ g) := by
  unfold gaussRegMul
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multOp_coeFn (gaussRegFun κ) (memLp_top_gaussRegFun κ) f,
    multOp_coeFn (gaussRegFun κ) (memLp_top_gaussRegFun κ) g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul]
  have hreal : (starRingEnd ℂ) (gaussRegFun κ x) = gaussRegFun κ x := by
    simp [gaussRegFun]
  rw [hreal]
  ring

theorem gaussRegMul_quadForm_nonneg (κ : ℝ) (u : L2d 4) :
    0 ≤ (inner ℂ u (gaussRegMul κ u) : ℂ).re := by
  have hint : Integrable (fun x : Vd 4 =>
      inner ℂ ((u : Vd 4 → ℂ) x) ((gaussRegMul κ u : Vd 4 → ℂ) x)) :=
    L2.integrable_inner u (gaussRegMul κ u)
  rw [L2.inner_def]
  change 0 ≤ RCLike.re (∫ a : Vd 4,
    inner ℂ ((u : Vd 4 → ℂ) a) ((gaussRegMul κ u : Vd 4 → ℂ) a))
  rw [← integral_re hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards [multOp_coeFn (gaussRegFun κ) (memLp_top_gaussRegFun κ) u] with x hx
  change 0 ≤ RCLike.re (inner ℂ ((u : Vd 4 → ℂ) x)
    ((gaussRegMul κ u : Vd 4 → ℂ) x))
  change 0 ≤ RCLike.re (inner ℂ ((u : Vd 4 → ℂ) x)
    ((multOp (μ := (volume : Measure (Vd 4))) (gaussRegFun κ)
      (memLp_top_gaussRegFun κ) u : Vd 4 → ℂ) x))
  rw [hx]
  simp only [RCLike.inner_apply]
  have hval : gaussRegFun κ x * ((u : Vd 4 → ℂ) x) *
      (starRingEnd ℂ) ((u : Vd 4 → ℂ) x) =
      ((momContRegulatorG κ (fun i : Fin 3 => x i.succ) : ℝ) : ℂ) *
        ((starRingEnd ℂ) ((u : Vd 4 → ℂ) x) * (u : Vd 4 → ℂ) x) := by
    rw [show gaussRegFun κ x =
      ((momContRegulatorG κ (fun i : Fin 3 => x i.succ) : ℝ) : ℂ) from rfl]
    ring
  rw [hval]
  change 0 ≤ Complex.re (((momContRegulatorG κ (fun i : Fin 3 => x i.succ) : ℝ) : ℂ) *
    ((starRingEnd ℂ) ((u : Vd 4 → ℂ) x) * (u : Vd 4 → ℂ) x))
  rw [Complex.re_ofReal_mul]
  have hnorm : ((starRingEnd ℂ) ((u : Vd 4 → ℂ) x) *
      (u : Vd 4 → ℂ) x).re = ‖(u : Vd 4 → ℂ) x‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  exact mul_nonneg (momContRegulatorG_nonneg κ (fun i : Fin 3 => x i.succ)) (sq_nonneg _)

/-- Squared inner field `x₀²` on the Hermite core, viewed in `L²`. -/
noncomputable def coreFieldSqOp : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  (polyGaussCore (d := 4)).subtype ∘ₗ
    (coreRepPoly 4).op (mulOp (X 0 * X 0 : MvPolynomial (Fin 4) ℂ))

theorem coreFieldSqOp_pgLp (q : MvPolynomial (Fin 4) ℂ) :
    coreFieldSqOp ⟨pgLp q, pgLp_mem_core q⟩ = pgLp (X 0 * X 0 * q) := by
  let T := mulOp (X 0 * X 0 : MvPolynomial (Fin 4) ℂ)
  have hx : ((coreRepPoly 4).equiv q : polyGaussCore (d := 4)) =
      ⟨pgLp q, pgLp_mem_core q⟩ := by
    apply Subtype.ext
    exact (coreRepPoly 4).coe_equiv q
  have hsymm : (coreRepPoly 4).equiv.symm ⟨pgLp q, pgLp_mem_core q⟩ = q := by
    rw [← hx, LinearEquiv.symm_apply_apply]
  unfold coreFieldSqOp
  change ((coreRepPoly 4).op T ⟨pgLp q, pgLp_mem_core q⟩ : L2d 4) = _
  rw [CoreRep.coe_op, hsymm]
  rfl

/-- The Gaussian potential `R_G(k) φ²` on the Hermite core. -/
noncomputable def gaussPotOp (κ : ℝ) : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  (gaussRegMul κ : L2d 4 →ₗ[ℂ] L2d 4).comp coreFieldSqOp

theorem gaussPotOp_pgLp (κ : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    gaussPotOp κ ⟨pgLp q, pgLp_mem_core q⟩ =
      gaussRegMul κ (pgLp (X 0 * X 0 * q)) := by
  unfold gaussPotOp
  rw [LinearMap.comp_apply, coreFieldSqOp_pgLp]
  rfl

private def gaussTail (z : Vd 4) : Fin 3 → ℝ := fun i => z i.succ

private def gaussPotIntegralFun (κ : ℝ) (p q : MvPolynomial (Fin 4) ℂ) : Vd 4 → ℂ :=
  fun z => ((momContRegulatorG κ (gaussTail z) * (z 0) ^ 2 : ℝ) : ℂ) *
    ((starRingEnd ℂ) (pgFun p z) * pgFun q z)

private theorem pgFun_mul_eval_local (p q : MvPolynomial (Fin 4) ℂ) (z : Vd 4) :
    pgFun (p * q) z =
      MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) p * pgFun q z := by
  simp [pgFun, MvPolynomial.eval_mul, mul_assoc]

private theorem pgFun_X0_sq_mul (q : MvPolynomial (Fin 4) ℂ) (z : Vd 4) :
    pgFun (X 0 * X 0 * q) z =
      ((z 0 : ℂ) * (z 0 : ℂ)) * pgFun q z := by
  rw [pgFun_mul_eval_local]
  simp [MvPolynomial.eval_mul, MvPolynomial.eval_X]

set_option maxHeartbeats 1000000 in
private theorem inner_gaussPot_integrand_eq (κ : ℝ)
    (p q : MvPolynomial (Fin 4) ℂ) :
    (fun z : Vd 4 => inner ℂ ((pgLp p : Vd 4 → ℂ) z)
      ((gaussPotOp κ ⟨pgLp q, pgLp_mem_core q⟩ : Vd 4 → ℂ) z))
      =ᵐ[volume] gaussPotIntegralFun κ p q := by
  filter_upwards [pgLp_coeFn p,
    multOp_coeFn (gaussRegFun κ) (memLp_top_gaussRegFun κ)
      (pgLp (X 0 * X 0 * q)),
    pgLp_coeFn (X 0 * X 0 * q)] with z hp hM hr
  rw [gaussPotOp_pgLp]
  change inner ℂ ((pgLp p : Vd 4 → ℂ) z)
    (((multOp (μ := (volume : Measure (Vd 4))) (gaussRegFun κ)
      (memLp_top_gaussRegFun κ) (pgLp (X 0 * X 0 * q)) : Vd 4 → ℂ) z)) = _
  rw [hM, hp, hr]
  simp only [RCLike.inner_apply]
  unfold gaussPotIntegralFun
  rw [pgFun_X0_sq_mul]
  have hgz : gaussRegFun κ z =
      ((momContRegulatorG κ (gaussTail z) : ℝ) : ℂ) := rfl
  rw [hgz]
  push_cast
  ring

private theorem inner_gaussPot_eq_integral (κ : ℝ)
    (p q : MvPolynomial (Fin 4) ℂ) :
    inner ℂ (pgLp p) (gaussPotOp κ ⟨pgLp q, pgLp_mem_core q⟩) =
      ∫ z : Vd 4, gaussPotIntegralFun κ p q z := by
  rw [L2.inner_def]
  exact integral_congr_ae (inner_gaussPot_integrand_eq κ p q)

set_option maxHeartbeats 1000000 in
/-- The Gaussian potential form `R_G(k) φ²` is symmetric on the Hermite core. -/
theorem gaussPotOp_symmetric (κ : ℝ) :
    SymmetricOn (polyGaussCore (d := 4)) (gaussPotOp κ) := by
  intro x y
  let p := (coreRepPoly 4).equiv.symm x
  let q := (coreRepPoly 4).equiv.symm y
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := by
    apply Subtype.ext
    exact (coreRepPoly 4).coe_symm x
  have hy : y = ⟨pgLp q, pgLp_mem_core q⟩ := by
    apply Subtype.ext
    exact (coreRepPoly 4).coe_symm y
  rw [hx, hy]
  rw [← inner_conj_symm]
  rw [inner_gaussPot_eq_integral κ q p, inner_gaussPot_eq_integral κ p q]
  have hF : ∀ z, (starRingEnd ℂ) (gaussPotIntegralFun κ q p z) =
      gaussPotIntegralFun κ p q z := by
    intro z
    unfold gaussPotIntegralFun
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall hF)

set_option maxHeartbeats 1000000 in
/-- The Gaussian potential form `R_G(k) φ²` is nonnegative on the Hermite core. -/
theorem gaussPotOp_quadForm_nonneg (κ : ℝ) (x : polyGaussCore (d := 4)) :
    0 ≤ quadForm (gaussPotOp κ) x := by
  let p := (coreRepPoly 4).equiv.symm x
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := by
    apply Subtype.ext
    exact (coreRepPoly 4).coe_symm x
  rw [quadForm, hx, inner_gaussPot_eq_integral κ p p]
  have hint : Integrable (gaussPotIntegralFun κ p p) := by
    have h0 : Integrable (fun z : Vd 4 => inner ℂ ((pgLp p : Vd 4 → ℂ) z)
        ((gaussPotOp κ ⟨pgLp p, pgLp_mem_core p⟩ : Vd 4 → ℂ) z)) :=
      L2.integrable_inner (pgLp p) (gaussPotOp κ ⟨pgLp p, pgLp_mem_core p⟩)
    exact h0.congr (inner_gaussPot_integrand_eq κ p p)
  change 0 ≤ RCLike.re (∫ z : Vd 4, gaussPotIntegralFun κ p p z)
  rw [← integral_re hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards with z
  change 0 ≤ Complex.re (gaussPotIntegralFun κ p p z)
  have hre : (gaussPotIntegralFun κ p p z).re =
      (momContRegulatorG κ (gaussTail z) * (z 0) ^ 2) * ‖pgFun p z‖ ^ 2 := by
    unfold gaussPotIntegralFun
    rw [Complex.re_ofReal_mul]
    have hnorm : ((starRingEnd ℂ) (pgFun p z) * pgFun p z).re =
        ‖pgFun p z‖ ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hnorm]
  rw [hre]
  exact mul_nonneg
    (mul_nonneg (momContRegulatorG_nonneg κ (gaussTail z)) (sq_nonneg (z 0)))
    (sq_nonneg _)

/-! ## Gaussian core essential self-adjointness -/

/-- The unregulated core momentum operators of `momContModel`. -/
private def basePi (p : Parameters) :
    Fin 1 → polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  fun m => (coreRepPoly 4).op (momOp ((momContModel p).momentum m))

/-- The unregulated core field forms of `momContModel`. -/
private def baseForm (p : Parameters) :
    Fin 4 → polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  fun j => (coreRepPoly 4).op (mulOp ((momContModel p).form j))

private theorem basePi_symmetric (p : Parameters) (m : Fin 1) :
    SymmetricOn (polyGaussCore (d := 4))
      ((polyGaussCore (d := 4)).subtype.comp (basePi p m)) :=
  (coreRepPoly 4).symmetricOn_op (momOp_polySym _)

private theorem baseForm_symmetric (p : Parameters) (j : Fin 4) :
    SymmetricOn (polyGaussCore (d := 4))
      ((polyGaussCore (d := 4)).subtype.comp (baseForm p j)) :=
  (coreRepPoly 4).symmetricOn_op (mulOp_polySym ((momContModel p).real_form j))

/-- Sum-of-squares quadratic form of the unregulated `momContModel`. -/
private theorem momCont_quadForm_eq (p : Parameters) (x : polyGaussCore (d := 4)) :
    quadForm (momContModel p).innerHam x =
      1 / 2 * (∑ m, ‖((basePi p m x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2) +
      1 / 2 * ∑ j, ‖((baseForm p j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 := by
  change quadForm (weylOp (basePi p) (baseForm p)) x = _
  exact weylOpDom_quadForm (basePi_symmetric p) (baseForm_symmetric p) x

private theorem baseForm_pgLp (p : Parameters) (j : Fin 4)
    (q : MvPolynomial (Fin 4) ℂ) :
    ((baseForm p j ⟨pgLp q, pgLp_mem_core q⟩ : polyGaussCore (d := 4)) : L2d 4) =
      pgLp ((momContModel p).form j * q) := by
  unfold baseForm
  rw [op_pgLp_d]
  simp only [mulOp_apply]

/-- The wall form of `momContModel` is dominated by twice its quadratic form. -/
private theorem momCont_wall_norm_sq_le_quadForm (p : Parameters)
    (x : polyGaussCore (d := 4)) :
    ‖((baseForm p 0 x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 ≤
      2 * quadForm (momContModel p).innerHam x := by
  rw [momCont_quadForm_eq]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ ‖((baseForm p j x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 :=
    fun j _ => sq_nonneg _
  have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin 4))
  have hpi : 0 ≤ ∑ m, ‖((basePi p m x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  linarith

private theorem form0_eval_eq (p : Parameters) (z : Vd 4) :
    MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) ((momContModel p).form 0) =
      ((Real.sqrt (p.coupling / 2) * (z 0 ^ 2 - p.vev ^ 2) : ℝ) : ℂ) := by
  change MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ))
    (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2)) = _
  rw [wall, MvPolynomial.smul_eq_C_mul]
  simp only [map_mul, map_sub, eval_X, eval_C]
  push_cast
  ring

private theorem fieldSq_real_ineq (l a v : ℝ) (hl : 0 < l) :
    a ^ 2 ≤ 4 / l * ((Real.sqrt (l / 2)) * (a - v)) ^ 2 + 2 * v ^ 2 := by
  have hs : (Real.sqrt (l / 2)) ^ 2 = l / 2 := Real.sq_sqrt (by positivity)
  rw [mul_pow, hs]
  have h1 : 4 / l * (l / 2 * (a - v) ^ 2) = 2 * (a - v) ^ 2 := by
    field_simp [ne_of_gt hl]
    ring
  rw [h1]
  nlinarith [sq_nonneg (a - 2 * v)]

private theorem fieldSq_pointwise_le (p : Parameters)
    (q : MvPolynomial (Fin 4) ℂ) (z : Vd 4) :
    ‖pgFun (X 0 * X 0 * q) z‖ ^ 2 ≤
      (4 / p.coupling) * ‖pgFun ((momContModel p).form 0 * q) z‖ ^ 2 +
        2 * (p.vev ^ 2) ^ 2 * ‖pgFun q z‖ ^ 2 := by
  rw [pgFun_X0_sq_mul, pgFun_mul_eval_local, form0_eval_eq]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hreal := fieldSq_real_ineq p.coupling (z 0 ^ 2) (p.vev ^ 2) p.coupling_pos
  nlinarith [mul_le_mul_of_nonneg_right hreal (sq_nonneg ‖pgFun q z‖)]

private theorem norm_coreFieldSq_mul_sq_le (p : Parameters)
    (q : MvPolynomial (Fin 4) ℂ) :
    ‖pgLp (X 0 * X 0 * q)‖ ^ 2 ≤
      (4 / p.coupling) * ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 +
        2 * (p.vev ^ 2) ^ 2 * ‖pgLp q‖ ^ 2 := by
  have h1 : Integrable (fun z : Vd 4 =>
      ‖pgFun ((momContModel p).form 0 * q) z‖ ^ 2) :=
    (memLp_pgFun ((momContModel p).form 0 * q)).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun z : Vd 4 => ‖pgFun q z‖ ^ 2) :=
    (memLp_pgFun q).integrable_norm_pow two_ne_zero
  rw [QgHermiteFriedrichs.norm_sq_pgLp (X 0 * X 0 * q),
    QgHermiteFriedrichs.norm_sq_pgLp ((momContModel p).form 0 * q),
    QgHermiteFriedrichs.norm_sq_pgLp q,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul _) (h2.const_mul _)]
  refine integral_mono ?_ ?_ (fun z => fieldSq_pointwise_le p q z)
  · exact (memLp_pgFun (X 0 * X 0 * q)).integrable_norm_pow two_ne_zero
  · exact (h1.const_mul _).add (h2.const_mul _)

private theorem pgFun_X0_mul (q : MvPolynomial (Fin 4) ℂ) (z : Vd 4) :
    pgFun (X 0 * q) z = (z 0 : ℂ) * pgFun q z := by
  rw [pgFun_mul_eval_local]
  simp [MvPolynomial.eval_X]

private theorem field_norm_pointwise_le (p : Parameters)
    (q : MvPolynomial (Fin 4) ℂ) (z : Vd 4) :
    ‖pgFun (X 0 * q) z‖ ^ 2 ≤
      (4 / p.coupling) * ‖pgFun ((momContModel p).form 0 * q) z‖ ^ 2 +
        (2 * (p.vev ^ 2) ^ 2 + 1 / 4) * ‖pgFun q z‖ ^ 2 := by
  rw [pgFun_X0_mul, pgFun_mul_eval_local, form0_eval_eq]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq : 0 ≤ ‖pgFun q z‖ ^ 2 := sq_nonneg _
  have hreal := fieldSq_real_ineq p.coupling (z 0 ^ 2) (p.vev ^ 2) p.coupling_pos
  have hz0 : z 0 ^ 2 ≤ (z 0 ^ 2) ^ 2 + 1 / 4 := by
    nlinarith [sq_nonneg (z 0 ^ 2 - 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right hreal hq,
    mul_le_mul_of_nonneg_right hz0 hq]

private theorem norm_coreField_mul_sq_le (p : Parameters)
    (q : MvPolynomial (Fin 4) ℂ) :
    ‖pgLp (X 0 * q)‖ ^ 2 ≤
      (4 / p.coupling) * ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 +
        (2 * (p.vev ^ 2) ^ 2 + 1 / 4) * ‖pgLp q‖ ^ 2 := by
  have h1 : Integrable (fun z : Vd 4 =>
      ‖pgFun ((momContModel p).form 0 * q) z‖ ^ 2) :=
    (memLp_pgFun ((momContModel p).form 0 * q)).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun z : Vd 4 => ‖pgFun q z‖ ^ 2) :=
    (memLp_pgFun q).integrable_norm_pow two_ne_zero
  rw [QgHermiteFriedrichs.norm_sq_pgLp (X 0 * q),
    QgHermiteFriedrichs.norm_sq_pgLp ((momContModel p).form 0 * q),
    QgHermiteFriedrichs.norm_sq_pgLp q,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul _) (h2.const_mul _)]
  refine integral_mono ?_ ?_ (fun z => field_norm_pointwise_le p q z)
  · exact (memLp_pgFun (X 0 * q)).integrable_norm_pow two_ne_zero
  · exact (h1.const_mul _).add (h2.const_mul _)

set_option maxHeartbeats 1000000 in
/-- **Unregulated field form bound.**  On the quartic `momContModel`, the field
insertion `φ` is bounded in `L²` by the form norm: the double-well wall form
controls `φ⁴` and hence `φ²`.  Unlike the CS regulator bound `√2/|κ|`, this
constant depends on `λ, v` and remains finite at `κ = 0`. -/
theorem momCont_field_norm_le_formNormSq_pgLp (p : Parameters)
    (q : MvPolynomial (Fin 4) ℂ) :
    ‖pgLp (X 0 * q)‖ ≤
      Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
        Real.sqrt (formNormSq (momContModel p).innerHam
          ⟨pgLp q, pgLp_mem_core q⟩) := by
  have hwall : ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 ≤
      2 * quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ := by
    rw [← baseForm_pgLp p 0 q]
    exact momCont_wall_norm_sq_le_quadForm p ⟨pgLp q, pgLp_mem_core q⟩
  have hcore := norm_coreField_mul_sq_le p q
  have hfn : formNormSq (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ =
      ‖pgLp q‖ ^ 2 + quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ :=
    formNormSq_eq _ ⟨pgLp q, pgLp_mem_core q⟩
  have hquad_nonneg :
      0 ≤ quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ :=
    (momContModel p).nonneg ⟨pgLp q, pgLp_mem_core q⟩
  have hcp : 0 < p.coupling := p.coupling_pos
  have hquad_nonneg :
      0 ≤ quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ :=
    (momContModel p).nonneg ⟨pgLp q, pgLp_mem_core q⟩
  set l : ℝ := p.coupling with hl_def
  set c0 : ℝ := 2 * (p.vev ^ 2) ^ 2 + 1 / 4 with hc0_def
  have hl : 0 < l := by rwa [hl_def]
  have hc0 : 0 ≤ c0 := by rw [hc0_def]; positivity
  have hC2 : (Real.sqrt (8 / l + c0)) ^ 2 = 8 / l + c0 :=
    Real.sq_sqrt (by positivity)
  have hcore' : ‖pgLp (X 0 * q)‖ ^ 2 ≤
      (4 / l) * ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 +
        c0 * ‖pgLp q‖ ^ 2 := by
    rw [hl_def, hc0_def]
    exact hcore
  have hwb : (4 / l) * ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 ≤
      (8 / l) * quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ := by
    have hmul := mul_le_mul_of_nonneg_left hwall (by positivity : (0 : ℝ) ≤ 4 / l)
    calc (4 / l) * ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2
        ≤ (4 / l) * (2 * quadForm (momContModel p).innerHam
            ⟨pgLp q, pgLp_mem_core q⟩) := hmul
      _ = (8 / l) * quadForm (momContModel p).innerHam
            ⟨pgLp q, pgLp_mem_core q⟩ := by ring
  have hsq : ‖pgLp (X 0 * q)‖ ^ 2 ≤
      (Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
        Real.sqrt (formNormSq (momContModel p).innerHam
          ⟨pgLp q, pgLp_mem_core q⟩)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (formNormSq_nonneg (momContModel p).nonneg _)]
    have hCeq : (Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4)) ^ 2 =
        8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4 :=
      Real.sq_sqrt (by positivity)
    rw [hCeq, hfn]
    have h8 : 0 ≤ 8 / l := by positivity
    have hq2 : 0 ≤ ‖pgLp q‖ ^ 2 := sq_nonneg _
    have hsplit : (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
        (‖pgLp q‖ ^ 2 + quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩) =
        (8 / l + c0) * (‖pgLp q‖ ^ 2 +
          quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩) := by
      rw [hl_def, hc0_def]
      ring
    rw [hsplit]
    have hexp : (8 / l + c0) * (‖pgLp q‖ ^ 2 +
          quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩) =
        (8 / l) * quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ +
          c0 * ‖pgLp q‖ ^ 2 + ((8 / l) * ‖pgLp q‖ ^ 2 +
          c0 * quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩) := by ring
    rw [hexp]
    have hrem : 0 ≤ (8 / l) * ‖pgLp q‖ ^ 2 +
        c0 * quadForm (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ :=
      add_nonneg (mul_nonneg h8 hq2) (mul_nonneg hc0 hquad_nonneg)
    linarith [hcore', hwb, hrem]
  calc ‖pgLp (X 0 * q)‖
      = Real.sqrt (‖pgLp (X 0 * q)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
          Real.sqrt (formNormSq (momContModel p).innerHam
            ⟨pgLp q, pgLp_mem_core q⟩)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |(Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
          Real.sqrt (formNormSq (momContModel p).innerHam
            ⟨pgLp q, pgLp_mem_core q⟩))| := Real.sqrt_sq_eq_abs _
    _ = Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
          Real.sqrt (formNormSq (momContModel p).innerHam
            ⟨pgLp q, pgLp_mem_core q⟩) := by rw [abs_of_nonneg (by positivity)]

/-- The same field form bound stated for an arbitrary Hermite-core vector. -/
theorem momCont_coreField_norm_le_formNormSq (p : Parameters)
    (x : polyGaussCore (d := 4)) :
    ‖(((coreRepPoly 4).op (mulOp (X 0 : MvPolynomial (Fin 4) ℂ)) x :
        polyGaussCore (d := 4)) : L2d 4)‖ ≤
      Real.sqrt (8 / p.coupling + 2 * (p.vev ^ 2) ^ 2 + 1 / 4) *
        Real.sqrt (formNormSq (momContModel p).innerHam x) := by
  let q := (coreRepPoly 4).equiv.symm x
  have hx : ((x : polyGaussCore (d := 4)) : L2d 4) = pgLp q :=
    (coreRepPoly 4).coe_symm x
  have hxeq : x = ⟨pgLp q, pgLp_mem_core q⟩ := by
    apply Subtype.ext
    exact hx
  have hop : (((coreRepPoly 4).op (mulOp (X 0 : MvPolynomial (Fin 4) ℂ)) x :
      polyGaussCore (d := 4)) : L2d 4) = pgLp (X 0 * q) := by
    rw [CoreRep.coe_op]
    simp [q, mulOp_apply]
  rw [hop, hxeq]
  exact momCont_field_norm_le_formNormSq_pgLp p q

/-- At `κ = 0` the CS-regulated inner Hamiltonian is the unregulated
continuous-momentum quartic Hamiltonian. -/
theorem momContRegCSModel_zero_innerHam (p : Parameters) :
    (momContRegCSModel p 0).innerHam = (momContModel p).innerHam := by
  apply LinearMap.ext
  intro x
  let q := (coreRepPoly 4).equiv.symm x
  have hx : x = ⟨pgLp q, pgLp_mem_core q⟩ := by
    apply Subtype.ext
    exact (coreRepPoly 4).coe_symm x
  have hsum : (∑ j : Fin 5,
        (momContRegCSModel p 0).form j * ((momContRegCSModel p 0).form j * q)) =
      ∑ j : Fin 4,
        (momContModel p).form j * ((momContModel p).form j * q) := by
    rw [Fin.sum_univ_castSucc]
    simp [momContRegCSModel_form_eq_momContModel p 0, momContRegCSModel_form_four]
  rw [hx, Model.innerHam_pgLp (M := momContRegCSModel p 0) q,
    Model.innerHam_pgLp (M := momContModel p) q, hsum]
  simp only [momContRegCSModel, momContModel]

private theorem gaussB_apply_pgLp (κ : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    (((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) ⟨pgLp q, pgLp_mem_core q⟩ =
      ((1 / 2 : ℝ) : ℂ) • gaussRegMul κ (pgLp (X 0 * X 0 * q)) := by
  simp only [LinearMap.smul_apply, gaussPotOp_pgLp]

private theorem norm_gaussB_apply_sq_le (κ : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    ‖(((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) ⟨pgLp q, pgLp_mem_core q⟩‖ ^ 2 ≤
      (κ ^ 4 / 4) * ‖pgLp (X 0 * X 0 * q)‖ ^ 2 := by
  rw [gaussB_apply_pgLp, norm_smul]
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  have h2 : ‖gaussRegMul κ (pgLp (X 0 * X 0 * q))‖ ≤
      κ ^ 2 * ‖pgLp (X 0 * X 0 * q)‖ :=
    (gaussRegMul κ).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (gaussRegMul_norm_le κ) (norm_nonneg _))
  have hle : (1 / 2 : ℝ) * ‖gaussRegMul κ (pgLp (X 0 * X 0 * q))‖ ≤
      (1 / 2 : ℝ) * (κ ^ 2 * ‖pgLp (X 0 * X 0 * q)‖) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖gaussRegMul κ (pgLp (X 0 * X 0 * q))‖ := by
    positivity
  have hsq := pow_le_pow_left₀ hnonneg hle 2
  calc ((1 / 2 : ℝ) * ‖gaussRegMul κ (pgLp (X 0 * X 0 * q))‖) ^ 2
      ≤ ((1 / 2 : ℝ) * (κ ^ 2 * ‖pgLp (X 0 * X 0 * q)‖)) ^ 2 := hsq
    _ = (κ ^ 4 / 4) * ‖pgLp (X 0 * X 0 * q)‖ ^ 2 := by ring

/-- Symmetry of the Gaussian perturbation `½ R_G(k) φ²` on the core. -/
theorem gaussBSymmetric (κ : ℝ) :
    SymmetricOn (polyGaussCore (d := 4))
      (((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) := by
  intro x y
  have h := gaussPotOp_symmetric κ x y
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  rw [h]

set_option maxHeartbeats 1000000 in
private theorem real_relBound_coeff {φ s h q A c ε : ℝ}
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hε : 0 < ε)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hφ0 : 0 ≤ φ)
    (h1 : φ ^ 2 ≤ A * q + c * s ^ 2) (h3 : q ≤ s * h) :
    φ ≤ ε * h + Real.sqrt (A ^ 2 / (4 * ε ^ 2) + c) * s := by
  set K : ℝ := Real.sqrt (A ^ 2 / (4 * ε ^ 2) + c) with hK
  have hAq : A * q ≤ A * (s * h) := mul_le_mul_of_nonneg_left h3 hA
  have hsq : φ ^ 2 ≤ A * s * h + c * s ^ 2 := by
    have hq' : A * q + c * s ^ 2 ≤ A * (s * h) + c * s ^ 2 :=
      add_le_add hAq le_rfl
    have heq : A * (s * h) + c * s ^ 2 = A * s * h + c * s ^ 2 := by ring
    linarith
  have hamgm : A * s * h ≤ ε ^ 2 * h ^ 2 + A ^ 2 / (4 * ε ^ 2) * s ^ 2 := by
    have key : 0 ≤ (ε * h - A * s / (2 * ε)) ^ 2 := sq_nonneg _
    have e1 : (ε * h - A * s / (2 * ε)) ^ 2
        = ε ^ 2 * h ^ 2 - A * s * h + A ^ 2 / (4 * ε ^ 2) * s ^ 2 := by
      field_simp
      ring
    linarith
  have hK2 : K ^ 2 = A ^ 2 / (4 * ε ^ 2) + c := by
    rw [hK, Real.sq_sqrt (by positivity)]
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hεh : (ε * h) ^ 2 = ε ^ 2 * h ^ 2 := by ring
  have hKsq : (K * s) ^ 2 = (A ^ 2 / (4 * ε ^ 2) + c) * s ^ 2 := by
    rw [mul_pow, hK2]
  have hcross : 0 ≤ 2 * (ε * h) * (K * s) := by positivity
  have hmain : A * s * h + c * s ^ 2 ≤
      ε ^ 2 * h ^ 2 + (A ^ 2 / (4 * ε ^ 2) + c) * s ^ 2 := by
    have hexp : (A ^ 2 / (4 * ε ^ 2) + c) * s ^ 2 =
        A ^ 2 / (4 * ε ^ 2) * s ^ 2 + c * s ^ 2 := by ring
    nlinarith [hamgm, hexp]
  have hsum : φ ^ 2 ≤ (ε * h + K * s) ^ 2 := by
    calc φ ^ 2 ≤ A * s * h + c * s ^ 2 := hsq
      _ ≤ ε ^ 2 * h ^ 2 + (A ^ 2 / (4 * ε ^ 2) + c) * s ^ 2 := hmain
      _ = (ε * h) ^ 2 + (A ^ 2 / (4 * ε ^ 2) + c) * s ^ 2 := by rw [hεh]
      _ ≤ (ε * h) ^ 2 + 2 * (ε * h) * (K * s) +
          (A ^ 2 / (4 * ε ^ 2) + c) * s ^ 2 := by linarith
      _ = (ε * h + K * s) ^ 2 := by rw [add_sq, hKsq]
  have hrhs0 : 0 ≤ ε * h + K * s := by positivity
  have habs : |φ| ≤ |ε * h + K * s| := (sq_le_sq.mp hsum)
  rwa [abs_of_nonneg hφ0, abs_of_nonneg hrhs0] at habs

set_option maxHeartbeats 1000000 in
/-- **Relative bound of the Gaussian potential.**  The Gaussian perturbation
`½ R_G(k) φ²` is bounded relative to the unregulated quartic Hamiltonian with
arbitrarily small relative bound. -/
theorem gaussB_relBound (p : Parameters) (κ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : polyGaussCore (d := 4),
      ‖(((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) u‖ ≤
        ε * ‖(momContModel p).innerHam u‖ + C * ‖(u : L2d 4)‖ := by
  intro ε hε
  have hcp : 0 < p.coupling := p.coupling_pos
  set A : ℝ := 2 * κ ^ 4 / p.coupling with hAdef
  set c : ℝ := κ ^ 4 * (p.vev ^ 2) ^ 2 / 2 with hcdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  refine ⟨Real.sqrt (A ^ 2 / (4 * ε ^ 2) + c), Real.sqrt_nonneg _, fun u => ?_⟩
  let q := (coreRepPoly 4).equiv.symm u
  have hu : u = ⟨pgLp q, pgLp_mem_core q⟩ := by
    apply Subtype.ext
    exact (coreRepPoly 4).coe_symm u
  rw [hu]
  set x : polyGaussCore (d := 4) := ⟨pgLp q, pgLp_mem_core q⟩ with hx
  have hBsq := norm_gaussB_apply_sq_le κ q
  have hcore := norm_coreFieldSq_mul_sq_le p q
  have hwall : ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 ≤
      2 * quadForm (momContModel p).innerHam x := by
    rw [← baseForm_pgLp p 0 q]
    change ‖((baseForm p 0 x : polyGaussCore (d := 4)) : L2d 4)‖ ^ 2 ≤
      2 * quadForm (momContModel p).innerHam x
    exact momCont_wall_norm_sq_le_quadForm p x
  have hsq : ‖(((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) x‖ ^ 2 ≤
      A * quadForm (momContModel p).innerHam x +
        c * ‖(x : L2d 4)‖ ^ 2 := by
    have hxL2 : ‖(x : L2d 4)‖ = ‖pgLp q‖ := rfl
    rw [hxL2]
    have hBsq'' : ‖(((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) x‖ ^ 2 ≤
        (κ ^ 4 / 4) * ‖pgLp (X 0 * X 0 * q)‖ ^ 2 := by
      simpa [x] using hBsq
    calc ‖(((1 / 2 : ℝ) : ℂ) • gaussPotOp κ) x‖ ^ 2
        ≤ (κ ^ 4 / 4) * ‖pgLp (X 0 * X 0 * q)‖ ^ 2 := hBsq''
      _ ≤ (κ ^ 4 / 4) * ((4 / p.coupling) *
            ‖pgLp ((momContModel p).form 0 * q)‖ ^ 2 +
            2 * (p.vev ^ 2) ^ 2 * ‖pgLp q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ ≤ (κ ^ 4 / 4) * ((4 / p.coupling) *
            (2 * quadForm (momContModel p).innerHam x) +
            2 * (p.vev ^ 2) ^ 2 * ‖pgLp q‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hwterm := mul_le_mul_of_nonneg_left hwall
            (by positivity : (0 : ℝ) ≤ 4 / p.coupling)
          linarith
      _ = A * quadForm (momContModel p).innerHam x + c * ‖pgLp q‖ ^ 2 := by
          rw [hAdef, hcdef]
          field_simp [ne_of_gt p.coupling_pos]
          ring
  have hquad_le : quadForm (momContModel p).innerHam x ≤
      ‖(x : L2d 4)‖ * ‖(momContModel p).innerHam x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  exact real_relBound_coeff hA0 hc0 hε (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hsq hquad_le

/-- The Gaussian-regulated inner Hamiltonian on the Hermite core:
the unregulated continuous-momentum Hamiltonian plus `½ R_G(k) φ²`. -/
noncomputable def momContGaussianInnerHam (p : Parameters) (κ : ℝ) :
    polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  (momContModel p).innerHam + ((1 / 2 : ℝ) : ℂ) • gaussPotOp κ

set_option maxHeartbeats 1000000 in
theorem momContGaussianInnerHam_symmetric (p : Parameters) (κ : ℝ) :
    SymmetricOn (polyGaussCore (d := 4)) (momContGaussianInnerHam p κ) := by
  intro x y
  have hbase := (momContModel p).symmetric x y
  have hg := gaussPotOp_symmetric κ x y
  unfold momContGaussianInnerHam
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hbase, hg]

set_option maxHeartbeats 1000000 in
theorem momContGaussianInnerHam_nonneg (p : Parameters) (κ : ℝ)
    (x : polyGaussCore (d := 4)) :
    0 ≤ quadForm (momContGaussianInnerHam p κ) x := by
  have hb : 0 ≤ (inner ℂ (x : L2d 4) ((momContModel p).innerHam x) : ℂ).re := by
    simpa [quadForm] using (momContModel p).nonneg x
  have hg : 0 ≤ (inner ℂ (x : L2d 4) (gaussPotOp κ x) : ℂ).re := by
    simpa [quadForm] using gaussPotOp_quadForm_nonneg κ x
  rw [quadForm]
  unfold momContGaussianInnerHam
  rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right]
  have hre : (((1 / 2 : ℝ) : ℂ) * inner ℂ (x : L2d 4) (gaussPotOp κ x)).re =
      (1 / 2) * (inner ℂ (x : L2d 4) (gaussPotOp κ x) : ℂ).re := by
    change 0 ≤ _ at hb hg
    change Complex.re (((1 / 2 : ℝ) : ℂ) *
      inner ℂ (x : L2d 4) (gaussPotOp κ x)) = _
    rw [Complex.re_ofReal_mul]
  rw [Complex.add_re, hre]
  nlinarith

/-- The Gaussian-regulated continuous-momentum scalar positive symmetric core operator. -/
noncomputable def momContGaussianPosSymOp (p : Parameters) (κ : ℝ) :
    PosSymOp (L2dSpace 4).carrier where
  dom := polyGaussCore (d := 4)
  op := momContGaussianInnerHam p κ
  sym := momContGaussianInnerHam_symmetric p κ
  pos := momContGaussianInnerHam_nonneg p κ

noncomputable def momContGaussianInnerFriedrichs (p : Parameters) (κ : ℝ) :
    UnboundedSelfAdjoint (L2d 4) :=
  friedrichsUSA (momContGaussianPosSymOp p κ) (polyGaussCore_dense (d := 4))

noncomputable def momContGaussianOuterFriedrichs (p : Parameters) (κ : ℝ) :
    UnboundedSelfAdjoint (hbosonicFock (L2dSpace 4)) :=
  hbosonicFriedrichsUSA (momContGaussianPosSymOp p κ) (polyGaussCore_dense (d := 4))

noncomputable def momContGaussianInnerFlow (p : Parameters) (κ : ℝ) (t : ℝ) :
    L2d 4 →L[ℂ] L2d 4 :=
  (momContGaussianInnerFriedrichs p κ).stoneU t

noncomputable def momContGaussianOuterFlow (p : Parameters) (κ : ℝ) (t : ℝ) :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  (momContGaussianOuterFriedrichs p κ).stoneU t

theorem momContGaussian_innerFlow_isStoneFlow (p : Parameters) (κ : ℝ) :
    IsStoneFlow (momContGaussianInnerFriedrichs p κ) (momContGaussianInnerFlow p κ) :=
  isStoneFlow_stoneU _

theorem momContGaussian_outerFlow_isStoneFlow (p : Parameters) (κ : ℝ) :
    IsStoneFlow (momContGaussianOuterFriedrichs p κ) (momContGaussianOuterFlow p κ) :=
  isStoneFlow_stoneU _

theorem momContGaussian_outerFlow_eq_gammaBosonic (p : Parameters) (κ : ℝ) (t : ℝ) :
    momContGaussianOuterFlow p κ t =
      gammaBosonicCompleteCLM (L2dSpace 4) (momContGaussianInnerFlow p κ t)
        (fun x => (momContGaussianInnerFriedrichs p κ).norm_stoneU_apply t x) := by
  unfold momContGaussianOuterFlow momContGaussianInnerFlow momContGaussianOuterFriedrichs
    momContGaussianInnerFriedrichs
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (momContGaussianPosSymOp p κ)
    (polyGaussCore_dense (d := 4)) t).symm

theorem momContGaussian_outer_purePow_return_amplitude (p : Parameters) (κ : ℝ) (t : ℝ)
    (n : ℕ) (ψ : L2d 4) :
    ⟪purePowBosonicState n ψ, momContGaussianOuterFlow p κ t (purePowBosonicState n ψ)⟫_ℂ =
      (⟪ψ, momContGaussianInnerFlow p κ t ψ⟫_ℂ) ^ n := by
  rw [momContGaussian_outerFlow_eq_gammaBosonic p κ t,
    gammaBosonicCompleteCLM_purePowBosonicState]
  unfold purePowBosonicState
  rw [lp.inner_single_left, lp.single_apply_self]
  change ⟪sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ)),
      sectorEmb (L2dSpace 4) n
        (purePow (L2dSpace 4) n (fun _ => momContGaussianInnerFlow p κ t ψ))⟫_ℂ =
    (⟪ψ, momContGaussianInnerFlow p κ t ψ⟫_ℂ) ^ n
  rw [(sectorEmb (L2dSpace 4) n).inner_map_map, inner_purePow]
  simp

/-- Source-free `n`-particle amplitude for the Gaussian-regulated model. -/
def ininZPureGaussian (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4) : ℂ :=
  ⟪purePowBosonicState n ψ, momContGaussianOuterFlow p κ t (purePowBosonicState n ψ)⟫_ℂ

theorem ininZPureGaussian_factorization (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d 4) :
    ininZPureGaussian p κ t n ψ = (ininZPureGaussian p κ t 1 ψ) ^ n := by
  have h1 : ininZPureGaussian p κ t 1 ψ = ⟪ψ, momContGaussianInnerFlow p κ t ψ⟫_ℂ := by
    unfold ininZPureGaussian
    rw [momContGaussian_outer_purePow_return_amplitude p κ t 1 ψ]
    simp
  calc
    ininZPureGaussian p κ t n ψ =
        (⟪ψ, momContGaussianInnerFlow p κ t ψ⟫_ℂ) ^ n := by
      unfold ininZPureGaussian
      exact momContGaussian_outer_purePow_return_amplitude p κ t n ψ
    _ = (ininZPureGaussian p κ t 1 ψ) ^ n := by rw [h1]

/-- Connected source-free functional `W_n = -i log Z_n` for the Gaussian model. -/
def ininWPureGaussian (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4) : ℂ :=
  -Complex.I * Complex.log (ininZPureGaussian p κ t n ψ)

theorem ininWPureGaussian_factorization (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d 4)
    (hlog : Complex.log (ininZPureGaussian p κ t 1 ψ ^ n) =
      (n : ℂ) * Complex.log (ininZPureGaussian p κ t 1 ψ)) :
    ininWPureGaussian p κ t n ψ = (n : ℂ) * ininWPureGaussian p κ t 1 ψ := by
  unfold ininWPureGaussian
  rw [ininZPureGaussian_factorization, hlog]
  ring

/-- The source-free one-scalar Legendre functional for the Gaussian model. -/
def ininGammaPureGaussian (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ) (ψ : L2d 4)
    (J φ : ℂ) : ℂ :=
  ininLinearLegendre (ininWPureGaussian p κ t n ψ) J φ

theorem ininGammaPureGaussian_factorization (p : Parameters) (κ : ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d 4) (J φ : ℂ) (hn : n ≠ 0)
    (hlog : Complex.log (ininZPureGaussian p κ t 1 ψ ^ n) =
      (n : ℂ) * Complex.log (ininZPureGaussian p κ t 1 ψ)) :
    ininGammaPureGaussian p κ t n ψ J φ =
      (n : ℂ) * ininGammaPureGaussian p κ t 1 ψ J (φ / (n : ℂ)) := by
  unfold ininGammaPureGaussian
  exact ininLinearLegendre_factorization n (by exact_mod_cast hn) _ _ J φ
    (ininWPureGaussian_factorization p κ t n ψ hlog)

/-- The Gaussian-regulated outer Hamiltonian on the bosonic Fock space. -/
noncomputable def momContGaussianOuterHam (p : Parameters) (κ : ℝ) :=
  hbosonicFockOp (L2dSpace 4) polyGaussCore (momContGaussianInnerHam p κ)

theorem momContGaussian_innerFlow_isSelfAdjointExtension (p : Parameters) (κ : ℝ) :
    IsSelfAdjointExtension (momContGaussianInnerHam p κ)
      (momContGaussianInnerFriedrichs p κ).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension (momContGaussianPosSymOp p κ)
      (polyGaussCore_dense (d := 4)))

theorem momContGaussian_outerFlow_isSelfAdjointExtension (p : Parameters) (κ : ℝ) :
    IsSelfAdjointExtension (momContGaussianOuterHam p κ)
      (momContGaussianOuterFriedrichs p κ).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension
      (hbosonicDGammaPosSymOp (momContGaussianPosSymOp p κ))
      (dense_hbosonicDGammaDom (momContGaussianPosSymOp p κ) (polyGaussCore_dense (d := 4))))

set_option maxHeartbeats 1000000 in
/-- **Essential self-adjointness of the Gaussian-regulated inner core** by
Kato–Rellich: the base quartic core is essentially self-adjoint and the
Gaussian potential has relative bound `< 1`. -/
theorem momContGaussianInnerHam_esa (p : Parameters) (κ : ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 4)) (momContGaussianInnerHam p κ) := by
  obtain ⟨C, hC0, hC⟩ := gaussB_relBound p κ (1 / 2) (by norm_num)
  have hsymB := gaussBSymmetric κ
  have h := BookProof.KatoRellich.essentiallySelfAdjointOn_add_relBounded
    (H := (momContModel p).innerHam)
    (B := ((1 / 2 : ℝ) : ℂ) • gaussPotOp κ)
    ((momContModel p).symmetric) ((momContModel p).inner_esa) hsymB
    (a := (1 / 2 : ℝ)) (b := C)
    (by norm_num) (by norm_num) hC0 hC
  simpa [momContGaussianInnerHam] using h

/-- Essential self-adjointness of the Gaussian-regulated outer core. -/
theorem momContGaussianOuterHam_esa (p : Parameters) (κ : ℝ) :
    EssentiallySelfAdjointOn _ (momContGaussianOuterHam p κ) :=
  hbosonicFock_esa (Hs := L2dSpace 4)
    (momContGaussianInnerHam p κ) polyGaussCore_dense
    (momContGaussianInnerHam_symmetric p κ) (momContGaussianInnerHam_esa p κ)

end

end BookProof.Phi4
