import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsCoreComparison
import BookProof.Qym.ChapterYangMillsFieldStrengthSplit
import BookProof.Qym.ChapterYangMillsSecondQuantizationSum
import BookProof.Qym.ChapterYangMillsAbelianEsa
import BookProof.ChapterBrstTruncationLeakage

/-!
# Quadratic-in-`g` Yang–Mills Dyson split (`Y10`)

Workstream `Y10` of `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`.  This module proves the
exact polynomial-operator decomposition
`h_QYM(g) = h_0 + g V_3 + g² V_4`, where `h_0` is the free QED dispersion
(kinetic plus derivative magnetic square), `V_3` is the cubic derivative-times-
commutator cross term, and `V_4` is the quartic commutator square.  Nothing is
truncated and no normal-ordering is introduced: both terms come from
`magPoly = magDeriv + magComm`.

The scalar coupling `g` is an explicit real parameter.  At `g = 1` the operator
is the full non-abelian `ymPoly`; the abelian case `fabc = 0` is the `V_3 = V_4 = 0`
slice.  No global-domain unbounded commutator or mass-gap claim is made.
-/

namespace BookProof.YangMillsDysonPerturbation

open scoped BigOperators TensorProduct
open BookProof.YangMillsHermite
open BookProof.YangMillsBandBounds
open BookProof.YangMillsFieldStrengthSplit
open BookProof.TensorPerm
open BookProof.SecondQuantSum
open BookProof.YangMillsAbelianEsa

noncomputable section

/-- The free-QED quadratic polynomial operator: kinetic square plus the
derivative magnetic square. -/
def ymFreePoly : Module.End ℂ (MvPolynomial (Fin 99) ℂ) :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ m : Fin 24, (momOp (ymMomIdx m)).comp (momOp (ymMomIdx m)))
      + ∑ m : Fin 24,
          (mulOp (magDeriv (decodeSpace m) (decodeColor m))).comp
            (mulOp (magDeriv (decodeSpace m) (decodeColor m))))

/-- The cubic interaction operator `V₃`: the symmetric derivative–commutator
cross term of `½ Σ_m (∂A + [A,A])_m²`. -/
def ymCubicPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Module.End ℂ (MvPolynomial (Fin 99) ℂ) :=
  ((1 / 2 : ℝ) : ℂ) •
    ∑ m : Fin 24,
      ((mulOp (magDeriv (decodeSpace m) (decodeColor m))).comp
          (mulOp (magComm fabc (decodeSpace m) (decodeColor m)))
        + (mulOp (magComm fabc (decodeSpace m) (decodeColor m))).comp
          (mulOp (magDeriv (decodeSpace m) (decodeColor m))))

/-- The quartic interaction operator `V₄`: the commutator square. -/
def ymQuarticPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Module.End ℂ (MvPolynomial (Fin 99) ℂ) :=
  ((1 / 2 : ℝ) : ℂ) •
    ∑ m : Fin 24,
      (mulOp (magComm fabc (decodeSpace m) (decodeColor m))).comp
        (mulOp (magComm fabc (decodeSpace m) (decodeColor m)))

/-- The weak-coupling family `h(g) = h₀ + g V₃ + g² V₄`. -/
def ymPolyG (g : ℝ) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Module.End ℂ (MvPolynomial (Fin 99) ℂ) :=
  ymFreePoly + ((g : ℂ) • ymCubicPoly fabc) + (((g : ℂ) ^ 2) • ymQuarticPoly fabc)

/-- The magnetic square of one component splits into derivative, cross, and
commutator pieces. -/
theorem magPoly_op_sq_split (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : Fin 24) :
    (mulOp (magPoly fabc (decodeSpace m) (decodeColor m))).comp
        (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)))
      = (mulOp (magDeriv (decodeSpace m) (decodeColor m))).comp
          (mulOp (magDeriv (decodeSpace m) (decodeColor m)))
        + ((mulOp (magDeriv (decodeSpace m) (decodeColor m))).comp
              (mulOp (magComm fabc (decodeSpace m) (decodeColor m)))
            + (mulOp (magComm fabc (decodeSpace m) (decodeColor m))).comp
              (mulOp (magDeriv (decodeSpace m) (decodeColor m))))
        + (mulOp (magComm fabc (decodeSpace m) (decodeColor m))).comp
            (mulOp (magComm fabc (decodeSpace m) (decodeColor m))) := by
  have hB : mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
      = mulOp (magDeriv (decodeSpace m) (decodeColor m))
        + mulOp (magComm fabc (decodeSpace m) (decodeColor m)) := by
    rw [magPoly_eq_deriv_add, YangMillsFieldStrengthSplit.mulOp_add]
  rw [hB, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
  abel

/-- **Exact quadratic-in-`g` decomposition of the full non-abelian Yang–Mills
polynomial operator**: `ymPoly fabc = h₀ + V₃ + V₄` at `g = 1`, with every
term retained. -/
theorem ymPoly_eq_free_add_cubic_add_quartic
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymPoly fabc = ymFreePoly + ymCubicPoly fabc + ymQuarticPoly fabc := by
  rw [ymPoly, ymFreePoly, ymCubicPoly, ymQuarticPoly]
  simp_rw [magPoly_op_sq_split fabc]
  simp only [Finset.sum_add_distrib, smul_add]
  abel

/-- `mulOp 0 = 0`. -/
private theorem mulOp_zero : mulOp (0 : MvPolynomial (Fin 99) ℂ) = 0 := by
  ext p
  simp [BookProof.YangMillsHermite.mulOp]

@[simp] theorem ymCubicPoly_zero : ymCubicPoly (fun _ _ _ => 0) = 0 := by
  have h : ∀ m : Fin 24,
      mulOp (magComm (fun _ _ _ => (0 : ℝ)) (decodeSpace m) (decodeColor m)) = 0 := by
    intro m
    simp [magComm, magBilin, mulOp_zero]
  simp [ymCubicPoly, h]

@[simp] theorem ymQuarticPoly_zero : ymQuarticPoly (fun _ _ _ => 0) = 0 := by
  have h : ∀ m : Fin 24,
      mulOp (magComm (fun _ _ _ => (0 : ℝ)) (decodeSpace m) (decodeColor m)) = 0 := by
    intro m
    simp [magComm, magBilin, mulOp_zero]
  simp [ymQuarticPoly, h]

/-- At `g = 1`, the weak-coupling operator is the full non-abelian
`ymPoly`. -/
@[simp] theorem ymPolyG_one (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymPolyG 1 fabc = ymPoly fabc := by
  rw [ymPoly_eq_free_add_cubic_add_quartic]
  simp [ymPolyG]

/-- At `g = 0`, only the free QED operator remains. -/
@[simp] theorem ymPolyG_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymPolyG 0 fabc = ymFreePoly := by
  simp [ymPolyG]

/-- In the abelian slice `fabc = 0`, the interaction operators vanish and
`ymPolyG g 0 = ymFreePoly` for every coupling `g`. -/
@[simp] theorem ymPolyG_abelian (g : ℝ) :
    ymPolyG g (fun _ _ _ => 0) = ymFreePoly := by
  simp [ymPolyG]


/-! ## Two-particle first-order factorization -/

/-- The ordered two-particle product sum `A ∨ B + B ∨ A` on
`H ⊗ (H ⊗ ℂ) ≃ H^{⊗2}`. -/
def twoParticleProductSum (Hs : BookProof.TensorCore.IPSpace) (A B : Hs.carrier →ₗ[ℂ] Hs.carrier) :
    (Hs.pow 2).carrier →ₗ[ℂ] (Hs.pow 2).carrier :=
  TensorProduct.map A (TensorProduct.map B (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) +
    TensorProduct.map B (TensorProduct.map A (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

/-- On pure tensors, `A ∨ B + B ∨ A` replaces one slot by `A` and the other
by `B`, in both orders. -/
theorem twoParticleProductSum_apply_purePow (Hs : BookProof.TensorCore.IPSpace)
    (A B : Hs.carrier →ₗ[ℂ] Hs.carrier) (f : Fin 2 → Hs.carrier) :
    twoParticleProductSum Hs A B (purePow Hs 2 f)
      = purePow Hs 2 (Function.update (Function.update f 0 (A (f 0))) 1 (B (f 1)))
        + purePow Hs 2 (Function.update (Function.update f 0 (B (f 0))) 1 (A (f 1))) := by
  change TensorProduct.map A (TensorProduct.map B (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
        (f 0 ⊗ₜ[ℂ] (f 1 ⊗ₜ[ℂ] (1 : ℂ)))
      + TensorProduct.map B (TensorProduct.map A (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
        (f 0 ⊗ₜ[ℂ] (f 1 ⊗ₜ[ℂ] (1 : ℂ)))
      = purePow Hs 2 (Function.update (Function.update f 0 (A (f 0))) 1 (B (f 1)))
        + purePow Hs 2 (Function.update (Function.update f 0 (B (f 0))) 1 (A (f 1)))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  simp [Function.update, Fin.tail, purePow]

/-- **Two-particle first-order Dyson factorization**:
the first-order lift of a one-particle operator `A` to the two-particle
ordered tensor power equals `U₀ ∨ U₁ + U₁ ∨ U₀` with `U₀ = id` and `U₁ = A`.
This is the exact identity behind `U₂^(1) = U₁^(0) ∨ U₁^(1) +
U₁^(1) ∨ U₁^(0)`. -/
theorem twoParticle_first_order_factorization (Hs : BookProof.TensorCore.IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (f : Fin 2 → Hs.carrier) :
    twoParticleProductSum Hs (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) A
        (purePow Hs 2 f)
      = dGammaSum Hs A 2 (purePow Hs 2 f) := by
  rw [twoParticleProductSum_apply_purePow, dGammaSum_purePow, Fin.sum_univ_two]
  simp [Function.update]
  abel

/-! ## Bounded-generator Duhamel remainder -/

section BoundedDysonRemainder

open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

/-- The unitary flow of a bounded generator. -/
noncomputable abbrev dysonFlow (A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  BookProof.BrstLeakage.flow A t

lemma dysonFlow_zero (A : E →L[ℂ] E) : dysonFlow A 0 = 1 :=
  BookProof.BrstLeakage.flow_zero A

lemma dysonFlow_apply_zero (A : E →L[ℂ] E) (x : E) : dysonFlow A 0 x = x := by
  simp [dysonFlow]

lemma dysonFlow_add (A : E →L[ℂ] E) (s t : ℝ) :
    dysonFlow A (s + t) = dysonFlow A s * dysonFlow A t := by
  unfold dysonFlow BookProof.BrstLeakage.flow
  rw [add_smul]
  have hcomm : Commute (s • ((-Complex.I) • A)) (t • ((-Complex.I) • A)) :=
    Commute.smul_left (Commute.smul_right (Commute.refl ((-Complex.I) • A)) t) s
  rw [NormedSpace.exp_add_of_commute hcomm]

lemma dysonFlow_mul_neg (A : E →L[ℂ] E) (t : ℝ) :
    dysonFlow A t * dysonFlow A (-t) = 1 := by
  rw [← dysonFlow_add, add_neg_cancel, dysonFlow_zero]

lemma dysonFlow_hasDerivAt_CLM (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dysonFlow A s)
      (dysonFlow A t * ((-Complex.I) • A)) t := by
  simpa [dysonFlow, BookProof.BrstLeakage.flow] using
    hasDerivAt_exp_smul_const ((-Complex.I) • A) t

omit [CompleteSpace E] in
private lemma hasDerivAt_clm_apply_real {c : ℝ → E →L[ℂ] E} {c' : E →L[ℂ] E}
    {u : ℝ → E} {u' : E} {t : ℝ} (hc : HasDerivAt c c' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ => c s (u s)) (c' (u t) + c t u') t := by
  let rCLM : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hcR : HasDerivAt (fun s : ℝ => rCLM (c s)) (rCLM c') t :=
    rCLM.hasFDerivAt.comp_hasDerivAt t hc
  have h := hcR.clm_apply hu
  simpa [rCLM] using h

lemma dysonFlow_hasDerivAt_apply (A : E →L[ℂ] E) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ => dysonFlow A s x)
      (((-Complex.I) • A) (dysonFlow A t x)) t := by
  have h := hasDerivAt_clm_apply_real (dysonFlow_hasDerivAt_CLM A t)
    (hasDerivAt_const (x := t) x)
  have hcomm : dysonFlow A t * ((-Complex.I) • A)
      = ((-Complex.I) • A) * dysonFlow A t := by
    have hc : Commute (t • ((-Complex.I) • A)) ((-Complex.I) • A) :=
      (Commute.refl ((-Complex.I) • A)).smul_left t
    have := hc.exp_left
    simpa [dysonFlow, BookProof.BrstLeakage.flow] using this.eq
  rw [hcomm] at h
  simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, neg_smul] using h

lemma continuous_dysonFlow_apply (A : E →L[ℂ] E) (x : E) :
    Continuous fun s : ℝ => dysonFlow A s x :=
  continuous_iff_continuousAt.mpr fun t =>
    (dysonFlow_hasDerivAt_apply A t x).continuousAt

lemma continuous_dysonFlow_CLM (A : E →L[ℂ] E) :
    Continuous fun s : ℝ => dysonFlow A s :=
  continuous_iff_continuousAt.mpr fun t =>
    (dysonFlow_hasDerivAt_CLM A t).continuousAt

lemma norm_dysonFlow_apply {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (t : ℝ) (x : E) :
    ‖dysonFlow A t x‖ = ‖x‖ :=
  BookProof.BrstLeakage.norm_flow_apply hA t x

/-- Interaction-picture perturbation `W(s) = e^{is H₀} (-i V) e^{-is H₀}`. -/
noncomputable def dysonW (H0 V : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E :=
  dysonFlow H0 (-s) * ((-Complex.I) • V) * dysonFlow H0 s

lemma continuous_dysonW (H0 V : E →L[ℂ] E) :
    Continuous fun s : ℝ => dysonW H0 V s := by
  have hneg : Continuous fun s : ℝ => dysonFlow H0 (-s) :=
    (continuous_dysonFlow_CLM H0).comp continuous_neg
  have hpos : Continuous fun s : ℝ => dysonFlow H0 s :=
    continuous_dysonFlow_CLM H0
  unfold dysonW
  exact (hneg.mul continuous_const).mul hpos

lemma norm_dysonW_apply_le (H0 V : E →L[ℂ] E) (hH0 : IsSelfAdjoint H0) (s : ℝ) (y : E) :
    ‖dysonW H0 V s y‖ ≤ ‖V‖ * ‖y‖ := by
  unfold dysonW
  have h1 : ‖dysonFlow H0 (-s) (((-Complex.I) • V) (dysonFlow H0 s y))‖
      = ‖(((-Complex.I) • V) (dysonFlow H0 s y))‖ :=
    norm_dysonFlow_apply hH0 (-s) _
  have h2 : ‖(((-Complex.I) • V) (dysonFlow H0 s y))‖ ≤ ‖V‖ * ‖y‖ := by
    calc ‖((-Complex.I) • V) (dysonFlow H0 s y)‖
        ≤ ‖(-Complex.I) • V‖ * ‖dysonFlow H0 s y‖ := (ContinuousLinearMap.le_opNorm _ _)
      _ = ‖V‖ * ‖y‖ := by
          rw [norm_dysonFlow_apply hH0 s y, norm_smul, norm_neg, Complex.norm_I, one_mul]
  simpa [ContinuousLinearMap.mul_apply] using h1.trans_le h2

/-- Picard iterates in the interaction picture. -/
noncomputable def dysonPhi (H0 V : E →L[ℂ] E) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | k + 1, t => x + ∫ s in (0 : ℝ)..t, dysonW H0 V s (dysonPhi H0 V x k s)

lemma continuous_dysonPhi (H0 V : E →L[ℂ] E) (x : E) (k : ℕ) :
    Continuous (dysonPhi H0 V x k) := by
  induction k with
  | zero =>
      simpa [dysonPhi] using continuous_const (y := x)
  | succ k ih =>
      have hf : Continuous fun s : ℝ => dysonW H0 V s (dysonPhi H0 V x k s) :=
        (continuous_dysonW H0 V).clm_apply ih
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u,
              dysonW H0 V s (dysonPhi H0 V x k s)) (dysonW H0 V t (dysonPhi H0 V x k t)) t :=
        fun t => intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
          (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
      have hcont : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t,
          dysonW H0 V s (dysonPhi H0 V x k s) :=
        continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
      simpa [dysonPhi] using continuous_const.add hcont

lemma dysonPhi_hasDerivAt (H0 V : E →L[ℂ] E) (x : E) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dysonPhi H0 V x (k + 1) s)
      (dysonW H0 V t (dysonPhi H0 V x k t)) t := by
  have hf : Continuous fun s : ℝ => dysonW H0 V s (dysonPhi H0 V x k s) :=
    (continuous_dysonW H0 V).clm_apply (continuous_dysonPhi H0 V x k)
  have hderiv : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u,
      dysonW H0 V s (dysonPhi H0 V x k s)) (dysonW H0 V t (dysonPhi H0 V x k t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  simpa [dysonPhi] using hderiv.const_add x

/-- Interaction-picture Picard state mapped back to the Schrödinger picture. -/
noncomputable def dysonPsi (H0 V : E →L[ℂ] E) (x : E) (k : ℕ) (t : ℝ) : E :=
  dysonFlow H0 t (dysonPhi H0 V x k t)

lemma continuous_dysonPsi (H0 V : E →L[ℂ] E) (x : E) (k : ℕ) :
    Continuous (dysonPsi H0 V x k) := by
  have h := (continuous_dysonFlow_CLM H0).clm_apply (continuous_dysonPhi H0 V x k)
  simpa [dysonPsi] using h

lemma dysonPsi_zero_hasDerivAt (H0 : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dysonPsi H0 0 x 0 s)
      (((-Complex.I) • H0) (dysonPsi H0 0 x 0 t)) t := by
  simpa [dysonPsi, dysonPhi, dysonFlow_apply_zero] using
    dysonFlow_hasDerivAt_apply H0 t x

lemma dysonPsi_succ_hasDerivAt (H0 V : E →L[ℂ] E) (x : E) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dysonPsi H0 V x (k + 1) s)
      ((((-Complex.I) • H0) (dysonPsi H0 V x (k + 1) t)) +
        (((-Complex.I) • V) (dysonPsi H0 V x k t))) t := by
  have hflow := dysonFlow_hasDerivAt_CLM H0 t
  have hphi := dysonPhi_hasDerivAt H0 V x k t
  have hprod := hasDerivAt_clm_apply_real hflow hphi
  have hcomm : dysonFlow H0 t * ((-Complex.I) • H0)
      = ((-Complex.I) • H0) * dysonFlow H0 t := by
    have hc : Commute (t • ((-Complex.I) • H0)) ((-Complex.I) • H0) :=
      (Commute.refl ((-Complex.I) • H0)).smul_left t
    have := hc.exp_left
    simpa [dysonFlow, BookProof.BrstLeakage.flow] using this.eq
  have hterm : dysonFlow H0 t (dysonW H0 V t (dysonPhi H0 V x k t))
      = ((-Complex.I) • V) (dysonFlow H0 t (dysonPhi H0 V x k t)) := by
    unfold dysonW
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    have hcancel : dysonFlow H0 t (dysonFlow H0 (-t)
        (((-Complex.I) • V) (dysonFlow H0 t (dysonPhi H0 V x k t))))
        = (((-Complex.I) • V) (dysonFlow H0 t (dysonPhi H0 V x k t))) := by
      rw [← ContinuousLinearMap.mul_apply, dysonFlow_mul_neg]
      simp
    exact hcancel
  rw [hcomm] at hprod
  have hprod' : HasDerivAt (fun s : ℝ => dysonFlow H0 s (dysonPhi H0 V x (k + 1) s))
      (((-Complex.I) • H0) (dysonFlow H0 t (dysonPhi H0 V x (k + 1) t)) +
        dysonFlow H0 t (dysonW H0 V t (dysonPhi H0 V x k t))) t := by
    simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply] using hprod
  rw [hterm] at hprod'
  simpa [dysonPsi, ContinuousLinearMap.add_apply] using hprod'

lemma dysonPhi_diff_bound (H0 V : E →L[ℂ] E) (hH0 : IsSelfAdjoint H0) (x : E) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonPhi H0 V x (k + 1) t - dysonPhi H0 V x k t‖ ≤
      ‖V‖ ^ (k + 1) * ‖x‖ * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction k generalizing t with
  | zero =>
      have hderiv := dysonPhi_hasDerivAt H0 V x 0
      have hcont : Continuous fun s : ℝ => dysonW H0 V s (dysonPhi H0 V x 0 s) :=
        (continuous_dysonW H0 V).clm_apply (continuous_dysonPhi H0 V x 0)
      have hdiff : dysonPhi H0 V x 1 t - dysonPhi H0 V x 0 t
          = ∫ s in (0 : ℝ)..t, dysonW H0 V s (dysonPhi H0 V x 0 s) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)
        simpa [dysonPhi] using h.symm
      rw [hdiff]
      have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
          ‖dysonW H0 V s (dysonPhi H0 V x 0 s)‖ ≤ ‖V‖ * ‖x‖ :=
        fun s _ => by
          simp [dysonPhi]
          exact norm_dysonW_apply_le H0 V hH0 s x
      have hint : ‖∫ s in (0 : ℝ)..t, dysonW H0 V s (dysonPhi H0 V x 0 s)‖
          ≤ ∫ _s in (0 : ℝ)..t, (‖V‖ * ‖x‖ : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
          (Filter.Eventually.of_forall fun s hs => by
            exact hbound s ⟨le_of_lt hs.1, hs.2⟩)
          (intervalIntegral.intervalIntegrable_const (c := ‖V‖ * ‖x‖) (a := (0 : ℝ)) (b := t))
      calc ‖∫ s in (0 : ℝ)..t, dysonW H0 V s (dysonPhi H0 V x 0 s)‖
          ≤ ∫ _s in (0 : ℝ)..t, (‖V‖ * ‖x‖ : ℝ) := hint
        _ = ‖V‖ * ‖x‖ * t := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            ring
        _ = ‖V‖ ^ 1 * ‖x‖ * t ^ 1 / (((1 : ℕ).factorial : ℝ)) := by
            norm_num [pow_one]
  | succ k ih =>
      let f : ℝ → E := fun s =>
        dysonW H0 V s (dysonPhi H0 V x (k + 1) s - dysonPhi H0 V x k s)
      have hcont : Continuous f :=
        (continuous_dysonW H0 V).clm_apply
          ((continuous_dysonPhi H0 V x (k + 1)).sub (continuous_dysonPhi H0 V x k))
      have hdiff : dysonPhi H0 V x (k + 2) t - dysonPhi H0 V x (k + 1) t
          = ∫ s in (0 : ℝ)..t, f s := by
        have h1 : dysonPhi H0 V x (k + 2) t
            = x + ∫ s in (0 : ℝ)..t,
                dysonW H0 V s (dysonPhi H0 V x (k + 1) s) := rfl
        have h2 : dysonPhi H0 V x (k + 1) t
            = x + ∫ s in (0 : ℝ)..t,
                dysonW H0 V s (dysonPhi H0 V x k s) := rfl
        rw [h1, h2]
        have hint1 : IntervalIntegrable
            (fun s : ℝ => dysonW H0 V s (dysonPhi H0 V x (k + 1) s)) MeasureTheory.volume (0) t :=
          ((continuous_dysonW H0 V).clm_apply
            (continuous_dysonPhi H0 V x (k + 1))).intervalIntegrable 0 t
        have hint2 : IntervalIntegrable
            (fun s : ℝ => dysonW H0 V s (dysonPhi H0 V x k s)) MeasureTheory.volume (0) t :=
          ((continuous_dysonW H0 V).clm_apply
            (continuous_dysonPhi H0 V x k)).intervalIntegrable 0 t
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
        congr 1
        funext s
        simp only [f, map_sub]
      rw [hdiff]
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
          ‖f s‖ ≤ ‖V‖ * (‖V‖ ^ (k + 1) * ‖x‖ * s ^ (k + 1) /
            ((k + 1).factorial : ℝ)) :=
        fun s hs => by
          calc ‖f s‖ ≤ ‖V‖ * ‖dysonPhi H0 V x (k + 1) s - dysonPhi H0 V x k s‖ :=
                norm_dysonW_apply_le H0 V hH0 s _
            _ ≤ ‖V‖ * (‖V‖ ^ (k + 1) * ‖x‖ * s ^ (k + 1) /
                  ((k + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left (ih (t := s) hs.1) (norm_nonneg _)
      let g : ℝ → ℝ := fun s =>
        ‖V‖ * (‖V‖ ^ (k + 1) * ‖x‖ * s ^ (k + 1) / ((k + 1).factorial : ℝ))
      have hg_cont : Continuous g := by
        unfold g
        fun_prop
      have hint : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
          (Filter.Eventually.of_forall fun s hs =>
            hpt s ⟨le_of_lt hs.1, hs.2⟩)
          (hg_cont.intervalIntegrable 0 t)
      calc ‖∫ s in (0 : ℝ)..t, f s‖
          ≤ ∫ s in (0 : ℝ)..t, g s := hint
        _ = ‖V‖ ^ (k + 2) * ‖x‖ * t ^ (k + 2) / ((k + 2).factorial : ℝ) := by
            have hfac : ((k + 2).factorial : ℝ) =
                ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
            rw [hfac]
            simp_rw [g]
            have hconst1 : ∫ s in (0 : ℝ)..t,
                ‖V‖ * (‖V‖ ^ (k + 1) * ‖x‖ * s ^ (k + 1) /
                  ((k + 1).factorial : ℝ))
                = (‖V‖ * (‖V‖ ^ (k + 1) * ‖x‖ /
                    ((k + 1).factorial : ℝ))) *
                    ∫ s in (0 : ℝ)..t, s ^ (k + 1) := by
              rw [← intervalIntegral.integral_const_mul]
              congr 1
              funext s
              ring
            rw [hconst1, integral_pow]
            simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
            field_simp
            push_cast
            ring

lemma norm_flow_sub_of_residual (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → E}
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (_ : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • A (w s))
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (x : E) (hw0 : w 0 = x) :
    ‖dysonFlow A t x - w t‖ ≤ ∫ s in (0 : ℝ)..t, ‖r s‖ := by
  let u : ℝ → E := fun s => dysonFlow A (t - s) (w s)
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt u (dysonFlow A (t - s) (r s)) s := by
    intro s hs
    have hlin : HasDerivAt (fun z : ℝ => t - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hflow : HasDerivAt (fun z : ℝ => dysonFlow A (t - z))
        (dysonFlow A (t - s) * (Complex.I • A)) s := by
      have hcomp := (dysonFlow_hasDerivAt_CLM A (t - s)).scomp s hlin
      have hcomp' : HasDerivAt (fun z : ℝ => dysonFlow A (t - z))
          ((-1 : ℝ) • (dysonFlow A (t - s) * ((-Complex.I) • A))) s := by
        simpa [Function.comp_def] using hcomp
      have hZ : -((-Complex.I) • A) = Complex.I • A := by module
      have hneg : (-1 : ℝ) • (dysonFlow A (t - s) * ((-Complex.I) • A))
          = dysonFlow A (t - s) * (Complex.I • A) := by
        rw [neg_one_smul, ← mul_neg, hZ]
      rwa [hneg] at hcomp'
    have hprod := hasDerivAt_clm_apply_real hflow (hw_deriv s hs)
    have hrew : (dysonFlow A (t - s) * (Complex.I • A)) (w s) +
        dysonFlow A (t - s) (w' s) = dysonFlow A (t - s) (r s) := by
      rw [hr_eq s hs]
      simp only [ContinuousLinearMap.mul_apply, map_add, map_smul,
        ContinuousLinearMap.smul_apply]
      rw [add_comm]
    rw [hrew] at hprod
    simpa [u] using hprod
  have hu_cont : ContinuousOn u (Set.uIcc 0 t) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun s : ℝ => dysonFlow A (t - s) (r s)) (Set.uIcc 0 t) := by
    have hflow_cont : ContinuousOn (fun s : ℝ => dysonFlow A (t - s)) (Set.uIcc 0 t) :=
      ((continuous_dysonFlow_CLM A).comp (continuous_const.sub continuous_id)).continuousOn
    exact hflow_cont.clm_apply hr_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hg_cont.intervalIntegrable)
  have hval : ∫ s in (0 : ℝ)..t, dysonFlow A (t - s) (r s)
      = w t - dysonFlow A t x := by
    have hu_t : u t = w t := by simp [u]
    have hu_0 : u 0 = dysonFlow A t x := by simp [u, hw0]
    rw [hftc, hu_t, hu_0]
  have hnorm : ‖dysonFlow A t x - w t‖
      = ‖∫ s in (0 : ℝ)..t, dysonFlow A (t - s) (r s)‖ := by
    rw [hval, norm_sub_rev]
  rw [hnorm]
  refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
    (Filter.Eventually.of_forall fun s hs => ?_) ?_
  · have hs' : s ∈ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le ht]
      exact ⟨le_of_lt hs.1, hs.2⟩
    calc ‖dysonFlow A (t - s) (r s)‖ = ‖r s‖ :=
          norm_dysonFlow_apply hA (t - s) (r s)
      _ ≤ ‖r s‖ := le_rfl
  · have hcont_norm : ContinuousOn (fun s : ℝ => ‖r s‖) (Set.uIcc 0 t) :=
      ContinuousOn.norm hr_cont
    exact hcont_norm.intervalIntegrable

lemma integral_pow_bound (C : ℝ) (hC : 0 ≤ C) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (0 : ℝ) ≤ C * t ^ k / (k.factorial : ℝ) := by positivity

set_option maxHeartbeats 2000000 in
/-- **`O(‖V‖^{K+1})` interaction-picture Duhamel remainder** for the bounded
one-particle generator `H₀ + V`: after `K + 1` Picard terms the error is at
most `(‖V‖ t)^{K+1} ‖x‖ / (K+1)!`. -/
theorem dyson_remainder_bound (H0 V : E →L[ℂ] E) (hH0 : IsSelfAdjoint H0)
    (hV : IsSelfAdjoint V) (x : E) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonFlow (H0 + V) t x - dysonPsi H0 V x K t‖ ≤
      (‖V‖ * t) ^ (K + 1) * ‖x‖ / ((K + 1).factorial : ℝ) := by
  have hA : IsSelfAdjoint (H0 + V) := hH0.add hV
  induction K generalizing t with
  | zero =>
      let w := dysonPsi H0 V x 0
      let w' : ℝ → E := fun s => ((-Complex.I) • H0) (w s)
      let r : ℝ → E := fun s => Complex.I • V (w s)
      have hw_eq : w = fun s => dysonFlow H0 s x := by
        funext s
        simp [w, dysonPsi, dysonPhi]
      have hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s :=
        fun s _ => by
          rw [hw_eq]
          simpa [w'] using dysonFlow_hasDerivAt_apply H0 s x
      have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
          r s = w' s + Complex.I • (H0 + V) (w s) := by
        intro s hs
        simp only [r, w', ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_add]
        module
      have hw_cont : Continuous w := by
        rw [hw_eq]
        exact continuous_dysonFlow_apply H0 x
      have hr_cont : ContinuousOn r (Set.uIcc 0 t) :=
        (continuous_const.smul (V.continuous.comp hw_cont)).continuousOn
      have hstep := norm_flow_sub_of_residual (H0 + V) hA ht hw_deriv hr_eq hr_cont x
        (by simp [w, dysonPsi, dysonPhi])
      refine hstep.trans ?_
      have hr_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖r s‖ ≤ ‖V‖ * ‖x‖ := by
        intro s hs
        calc ‖r s‖ = ‖V (w s)‖ := by
              simp [r, w, norm_smul, Complex.norm_I]
          _ ≤ ‖V‖ * ‖w s‖ := V.le_opNorm _
          _ = ‖V‖ * ‖x‖ := by
            rw [hw_eq]
            exact congrArg (fun z => ‖V‖ * z) (norm_dysonFlow_apply hH0 s x)
      have hint : ∫ s in (0 : ℝ)..t, ‖r s‖ ≤ ∫ _s in (0 : ℝ)..t, (‖V‖ * ‖x‖ : ℝ) :=
        intervalIntegral.integral_mono_on ht
          ((continuous_const.smul (V.continuous.comp hw_cont)).norm.intervalIntegrable 0 t)
          (intervalIntegral.intervalIntegrable_const (c := ‖V‖ * ‖x‖) (a := (0 : ℝ)) (b := t))
          (fun s hs => hr_bound s hs)
      have hval : ∫ _s in (0 : ℝ)..t, (‖V‖ * ‖x‖ : ℝ) =
          (‖V‖ * t) ^ (0 + 1) * ‖x‖ / ((0 + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        norm_num [pow_one]
        ring
      exact hint.trans (le_of_eq hval)
  | succ K ih =>
      let w := dysonPsi H0 V x (K + 1)
      let w' : ℝ → E := fun s =>
        ((-Complex.I) • H0) (dysonPsi H0 V x (K + 1) s) +
          ((-Complex.I) • V) (dysonPsi H0 V x K s)
      let r : ℝ → E := fun s =>
        ((-Complex.I) • V) (dysonPsi H0 V x K s - dysonPsi H0 V x (K + 1) s)
      have hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s :=
        fun s _ => dysonPsi_succ_hasDerivAt H0 V x K s
      have hr_eq : ∀ s (_ : s ∈ Set.uIcc 0 t),
          r s = w' s + Complex.I • (H0 + V) (w s) := by
        intro s _
        simp only [r, w', w, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, map_sub, smul_add]
        module
      have hw_cont : Continuous w :=
        continuous_dysonPsi H0 V x (K + 1)
      have hr_cont : ContinuousOn r (Set.uIcc 0 t) :=
        (continuous_const.smul (V.continuous.comp
          ((continuous_dysonPsi H0 V x K).sub hw_cont))).continuousOn
      have hstep := norm_flow_sub_of_residual (H0 + V) hA ht hw_deriv hr_eq hr_cont x
        (by simp [w, dysonPsi, dysonPhi])
      refine hstep.trans ?_
      have hdiff_norm : ∀ s : ℝ,
          ‖dysonPsi H0 V x K s - dysonPsi H0 V x (K + 1) s‖ =
            ‖dysonPhi H0 V x (K + 1) s - dysonPhi H0 V x K s‖ := by
        intro s
        have hmul : dysonPsi H0 V x K s - dysonPsi H0 V x (K + 1) s =
            dysonFlow H0 s (dysonPhi H0 V x K s - dysonPhi H0 V x (K + 1) s) := by
          simp [dysonPsi, map_sub]
        rw [hmul, norm_dysonFlow_apply hH0]
        rw [norm_sub_rev]
      have hr_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
          ‖r s‖ ≤ ‖V‖ * (‖V‖ ^ (K + 1) * ‖x‖ * s ^ (K + 1) /
            ((K + 1).factorial : ℝ)) :=
        fun s hs => by
          have hphi := dysonPhi_diff_bound H0 V hH0 x K (t := s) hs.1
          calc ‖r s‖ = ‖V (dysonPsi H0 V x K s - dysonPsi H0 V x (K + 1) s)‖ := by
                simp [r, norm_smul, norm_neg, Complex.norm_I]
            _ ≤ ‖V‖ * ‖dysonPsi H0 V x K s - dysonPsi H0 V x (K + 1) s‖ :=
                V.le_opNorm _
            _ = ‖V‖ * ‖dysonPhi H0 V x (K + 1) s - dysonPhi H0 V x K s‖ :=
                by rw [hdiff_norm s]
            _ ≤ ‖V‖ * (‖V‖ ^ (K + 1) * ‖x‖ * s ^ (K + 1) /
                  ((K + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hphi (norm_nonneg _)
      let g : ℝ → ℝ := fun s =>
        ‖V‖ * (‖V‖ ^ (K + 1) * ‖x‖ * s ^ (K + 1) /
          ((K + 1).factorial : ℝ))
      have hg_cont : Continuous g := by
        unfold g
        fun_prop
      have hint : ∫ s in (0 : ℝ)..t, ‖r s‖ ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_mono_on ht
          ((continuous_const.smul (V.continuous.comp
            ((continuous_dysonPsi H0 V x K).sub hw_cont))).norm.intervalIntegrable 0 t)
          (hg_cont.intervalIntegrable 0 t)
          (fun s hs => hr_bound s hs)
      have hgval : ∫ s in (0 : ℝ)..t, g s =
          (‖V‖ * t) ^ (K + 2) * ‖x‖ / ((K + 2).factorial : ℝ) := by
        have hfac : ((K + 2).factorial : ℝ) =
            ((K : ℝ) + 2) * ((K + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [hfac]
        simp_rw [g]
        have hconst1 : ∫ s in (0 : ℝ)..t,
            ‖V‖ * (‖V‖ ^ (K + 1) * ‖x‖ * s ^ (K + 1) /
              ((K + 1).factorial : ℝ))
            = (‖V‖ * (‖V‖ ^ (K + 1) * ‖x‖ /
                ((K + 1).factorial : ℝ))) *
                ∫ s in (0 : ℝ)..t, s ^ (K + 1) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          funext s
          ring
        rw [hconst1, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
        field_simp
        push_cast
        ring
      exact hint.trans (le_of_eq hgval)

end BoundedDysonRemainder

end

end BookProof.YangMillsDysonPerturbation
