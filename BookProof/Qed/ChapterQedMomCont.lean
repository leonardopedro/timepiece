import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.Phi4.ChapterScalarMehler
import BookProof.Qym.ChapterYangMillsNonAbelianEsa
import BookProof.Qym.ChapterYangMillsHermite
import BookProof.Qym.ChapterYangMillsAbelianNoGap

/-!
# The continuous-momentum Maxwell fibre `qedMomContModel`

Workstream `D6` of `PLAN_LEAN_SPECIALIST_QED_FLOW.md`.  `book.tex`'s free
electromagnetic field is the abelian specialization of the Weyl-gauge formalism:
on the decoupled `(k, A)` space `L²(ℝ³_k × ℝ³_A)`, spatial derivatives enter only
through the momentum symbol `k`, so the direct 3D Fourier transform maps them
without convolution to the Maxwell Hamiltonian

`h_QED^cont(k, A) = ½ |π_A|² + ½ |k × A|²`.

This module defines that model on `6` coordinates (`3` continuous momentum
coordinates `k_i` and `3` field coordinates `A_j`) and proves:

* inner and outer essential self-adjointness, symmetry, non-negativity, the
  Friedrichs positive extension, the inner Stone flow, and the outer
  second-quantized ESA (`qedMomCont_inner_esa`, `qedMomCont_outer_esa`, ...);
* the unconditional `Γ`-factorization of the outer Stone flow
  (`qedMomCont_outerStoneFlow_eq_gammaBosonic`);
* the classical transverse dispersion `½ k₀² c²` for the transverse branch
  `k = k₀ e₀`, `A = c e₂` (`qedMomCont_transverse_potential`), its dispersion
  form `½ ω(k)² c²` with `ω(k) = |k|`, and the flat parallel valley;
* the continuous infrared obstruction `qedMomCont_ir_no_gap`: for every `ε > 0`
  there is a positive momentum `k₀` with transverse classical potential below
  `ε`;
* the continuous Gauss commutation `[k · π_A, h_QED^cont] = 0` on the
  Gauss-polynomial core (`qedGauss_comm_innerHam`).

The model is strictly separate from the `99`-coordinate cubic-derivative model:
no declaration below refers to it.  No photon mass gap, continuum limit, or
physical QED existence is claimed.
-/

namespace BookProof.QedMomCont

open MvPolynomial
open BookProof.Phi4
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.YangMillsNonAbelianEsa
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.FriedrichsExtension BookProof.SecondQuantizationFriedrichs
open BookProof.TensorCore BookProof.TensorPerm BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.SqueezedGaussStates BookProof.GaussCoordCombo
open BookProof.YangMillsAbelianNoGap

noncomputable section

/-! ## Coordinates of `L²(ℝ³_k × ℝ³_A)` -/

/-- The continuous momentum coordinate `k_i`. -/
def qedKCoord (i : Fin 3) : Fin 6 :=
  finSumFinEquiv (Sum.inl i : Fin 3 ⊕ Fin 3)

/-- The field coordinate `A_j`. -/
def qedACoord (j : Fin 3) : Fin 6 :=
  finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin 3)

/-- The `(k × A)_i = Σ_{j,l} ε_{i j l} k_j A_l` component. -/
def qedCrossForm (i : Fin 3) : MvPolynomial (Fin 6) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    (X (qedKCoord j) * X (qedACoord l))

theorem qedRealCoeff_crossForm (i : Fin 3) : RealCoeff (qedCrossForm i) := by
  unfold qedCrossForm
  refine RealCoeff.sum (s := Finset.univ) fun j _ =>
    RealCoeff.sum (s := Finset.univ) fun l _ => ?_
  refine RealCoeff.smul ?_
  exact (realCoeff_X _).mul (realCoeff_X _)

theorem qedACoord_injective : Function.Injective qedACoord := by
  intro p q h
  unfold qedACoord at h
  have h1 := finSumFinEquiv.injective h
  exact Sum.inr.inj h1

theorem qedKCoord_ne_qedACoord (l m : Fin 3) : qedKCoord l ≠ qedACoord m := by
  intro h
  unfold qedKCoord qedACoord at h
  exact Sum.inl_ne_inr (finSumFinEquiv.injective h)

/-- **The continuous-momentum Maxwell fibre** on `L²(ℝ³_k × ℝ³_A)`. -/
def qedMomContModel : Model 6 3 3 where
  momentum := qedACoord
  distinct := qedACoord_injective
  form := qedCrossForm
  real_form := qedRealCoeff_crossForm

/-! ## ESA, Friedrichs extension, and Stone flows -/

theorem qedMomCont_inner_esa :
    EssentiallySelfAdjointOn (polyGaussCore (d := 6)) qedMomContModel.innerHam :=
  Model.inner_esa _

theorem qedMomCont_inner_symmetric :
    SymmetricOn (polyGaussCore (d := 6)) qedMomContModel.innerHam :=
  Model.symmetric _

theorem qedMomCont_inner_nonneg (x : polyGaussCore (d := 6)) :
    0 ≤ quadForm qedMomContModel.innerHam x :=
  Model.nonneg _ x

theorem qedMomCont_positive_extension :
    ∃ (D : Submodule ℂ (L2d 6)) (A : D →ₗ[ℂ] L2d 6),
      IsPositiveSelfAdjointExtension qedMomContModel.innerHam A :=
  Model.positive_extension _

theorem qedMomCont_inner_flow :
    ∃ (T : UnboundedSelfAdjoint (L2d 6))
      (U : ℝ → (L2d 6 →L[ℂ] L2d 6)),
      IsSelfAdjointExtension qedMomContModel.innerHam T.op ∧
        IsStoneFlow T U :=
  Model.inner_flow _

theorem qedMomCont_outer_esa :
    EssentiallySelfAdjointOn _ qedMomContModel.outerHam :=
  Model.outer_esa _

/-- The positive symmetric one-particle Maxwell Hamiltonian on the dense
Gauss-polynomial core of `L²(ℝ³_k × ℝ³_A)`. -/
def qedMomContPosSymOp : PosSymOp (L2dSpace 6).carrier where
  dom := polyGaussCore (d := 6)
  op := qedMomContModel.innerHam
  sym := qedMomCont_inner_symmetric
  pos := qedMomCont_inner_nonneg

/-- The Gauss-polynomial core is dense in `L²(ℝ³_k × ℝ³_A)`. -/
theorem qedMomContPosSymOp_dense :
    Dense ((qedMomContPosSymOp).dom : Set (L2dSpace 6).carrier) := by
  simpa [qedMomContPosSymOp] using polyGaussCore_dense (d := 6)

/-- The bundled Friedrichs extension of the inner continuous-momentum Maxwell
Hamiltonian. -/
def qedMomContInnerFriedrichsUSA : UnboundedSelfAdjoint (L2d 6) :=
  friedrichsUSA qedMomContPosSymOp qedMomContPosSymOp_dense

/-- The bundled Friedrichs extension of the outer continuous-momentum Maxwell
Hamiltonian on `hbosonicFock (L²(ℝ³_k × ℝ³_A))`. -/
def qedMomContOuterFriedrichsUSA : UnboundedSelfAdjoint (hbosonicFock (L2dSpace 6)) :=
  hbosonicFriedrichsUSA qedMomContPosSymOp qedMomContPosSymOp_dense

/-- The inner Friedrichs Stone flow `e^{-it h_F}`. -/
def qedMomContInnerStoneFlow (t : ℝ) : L2d 6 →L[ℂ] L2d 6 :=
  qedMomContInnerFriedrichsUSA.stoneU t

/-- The outer Friedrichs Stone flow `e^{-it (dΓ(h))_F}`. -/
def qedMomContOuterStoneFlow (t : ℝ) :
    hbosonicFock (L2dSpace 6) →L[ℂ] hbosonicFock (L2dSpace 6) :=
  qedMomContOuterFriedrichsUSA.stoneU t

/-- **Outer Stone flow as `Γ` of the one-particle flow**:
`Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on the bosonic Fock space of
`L²(ℝ³_k × ℝ³_A)`. -/
theorem qedMomCont_outerStoneFlow_eq_gammaBosonic (t : ℝ) :
    qedMomContOuterStoneFlow t =
      gammaBosonicCompleteCLM (L2dSpace 6) (qedMomContInnerStoneFlow t)
        (qedMomContInnerFriedrichsUSA.norm_stoneU_apply t) := by
  unfold qedMomContOuterStoneFlow qedMomContInnerStoneFlow
    qedMomContOuterFriedrichsUSA qedMomContInnerFriedrichsUSA
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU qedMomContPosSymOp
    qedMomContPosSymOp_dense t).symm

/-! ## Classical potential, dispersion, and the flat valley -/

/-- The sum of the squares of the magnetic forms. -/
def qedFormSum : MvPolynomial (Fin 6) ℂ :=
  ∑ i : Fin 3, qedCrossForm i ^ 2

/-- The potential part `½ Σ_i (k × A)_i²` of the classical symbol. -/
def qedPotentialOf : MvPolynomial (Fin 6) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • qedFormSum

/-- The photon dispersion `ω(k) = |k|` of the continuous momentum `k ∈ ℝ³`. -/
def qedPhotonDispersion (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, k i ^ 2)

/-- Evaluation of a polynomial at a real configuration, in `ℂ`. -/
def qedEvalR {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p

/-- A configuration specified by its momentum `k` and field `A`. -/
def qedPointOf (k A : Fin 3 → ℝ) : Fin 6 → ℝ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl i => k i
    | Sum.inr j => A j

@[simp] theorem qedPointOf_kCoord (k A : Fin 3 → ℝ) (i : Fin 3) :
    qedPointOf k A (qedKCoord i) = k i := by
  simp [qedPointOf, qedKCoord]

@[simp] theorem qedPointOf_aCoord (k A : Fin 3 → ℝ) (j : Fin 3) :
    qedPointOf k A (qedACoord j) = A j := by
  simp [qedPointOf, qedACoord]

/-- The Levi-Civita symbol vanishes when the last two indices coincide. -/
theorem qedLevi_eq_zero_of_snd_thd_eq (i j : Fin 3) : levi i j j = 0 := by
  fin_cases j <;> simp [levi]

theorem qedEvalR_crossForm_point (i : Fin 3) (k A : Fin 3 → ℝ) :
    qedEvalR (qedCrossForm i) (qedPointOf k A) =
      ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) *
        (((k j : ℝ) : ℂ) * ((A l : ℝ) : ℂ)) := by
  simp only [qedEvalR, qedCrossForm, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, qedPointOf_kCoord, qedPointOf_aCoord, smul_eq_C_mul]

theorem qedEvalR_formSum (x : Fin 6 → ℝ) :
    qedEvalR qedFormSum x =
      ∑ i : Fin 3, (qedEvalR (qedCrossForm i) x) ^ 2 := by
  unfold qedFormSum
  simp only [qedEvalR, map_sum, map_pow]

theorem qedEvalR_potential (x : Fin 6 → ℝ) :
    qedEvalR qedPotentialOf x =
      ((1 / 2 : ℝ) : ℂ) * ∑ i : Fin 3, (qedEvalR (qedCrossForm i) x) ^ 2 := by
  unfold qedPotentialOf
  rw [smul_eq_C_mul]
  have h : qedEvalR (C (((1 / 2 : ℝ) : ℂ)) * qedFormSum) x =
      ((1 / 2 : ℝ) : ℂ) * qedEvalR qedFormSum x := by
    simp [qedEvalR, map_mul]
  rw [h, qedEvalR_formSum]

/-- The parallel valley: momentum `k₀ e₀` and field `c e₀`. -/
def qedValleyPoint (k₀ c : ℝ) : Fin 6 → ℝ :=
  qedPointOf (fun i => if i = 0 then k₀ else 0)
    (fun j => if j = 0 then c else 0)

/-- The transverse branch: momentum `k₀ e₀` and field `c e₂`. -/
def qedTransversePoint (k₀ c : ℝ) : Fin 6 → ℝ :=
  qedPointOf (fun i => if i = 0 then k₀ else 0)
    (fun j => if j = 2 then c else 0)

theorem qedEvalR_crossForm_valley (i : Fin 3) (k₀ c : ℝ) :
    qedEvalR (qedCrossForm i) (qedValleyPoint k₀ c) = 0 := by
  rw [qedValleyPoint, qedEvalR_crossForm_point]
  simp [Fin.sum_univ_three, qedLevi_eq_zero_of_snd_thd_eq]

/-- **The continuous valley is flat**: the parallel configuration has zero
classical potential for every momentum scale `k₀` and amplitude `c`. -/
theorem qedMomCont_valley_potential_zero (k₀ c : ℝ) :
    qedEvalR qedPotentialOf (qedValleyPoint k₀ c) = 0 := by
  rw [qedEvalR_potential]
  simp [qedEvalR_crossForm_valley]

theorem qedEvalR_crossForm_transverse (i : Fin 3) (k₀ c : ℝ) :
    qedEvalR (qedCrossForm i) (qedTransversePoint k₀ c) =
      ((levi i 0 2 : ℝ) : ℂ) * (((k₀ * c : ℝ)) : ℂ) := by
  rw [qedTransversePoint, qedEvalR_crossForm_point]
  simp [Fin.sum_univ_three]

/-- **Continuous dispersion along the transverse branch**: the field `c e₂`
with momentum `k₀ e₀` has potential exactly `½ k₀² c²`. -/
theorem qedMomCont_transverse_potential (k₀ c : ℝ) :
    qedEvalR qedPotentialOf (qedTransversePoint k₀ c) =
      (((k₀ ^ 2 * c ^ 2 / 2 : ℝ)) : ℂ) := by
  rw [qedEvalR_potential]
  simp only [qedEvalR_crossForm_transverse]
  rw [Fin.sum_univ_three]
  norm_num [levi]
  ring

/-- The transverse potential is `½ ω(k)² c²` for `ω(k) = |k|`. -/
theorem qedMomCont_transverse_potential_eq_dispersion (k₀ c : ℝ) :
    qedEvalR qedPotentialOf (qedTransversePoint k₀ c) =
      (((1 / 2 : ℝ) * (qedPhotonDispersion (fun i => if i = 0 then k₀ else 0)) ^ 2 *
        c ^ 2 : ℝ) : ℂ) := by
  rw [qedMomCont_transverse_potential]
  have hsum : (∑ i : Fin 3, (if i = 0 then k₀ else (0 : ℝ)) ^ 2) = k₀ ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  have hsq : (qedPhotonDispersion (fun i => if i = 0 then k₀ else 0)) ^ 2 = k₀ ^ 2 := by
    unfold qedPhotonDispersion
    rw [hsum, Real.sq_sqrt (sq_nonneg k₀)]
  rw [hsq]
  push_cast
  ring

/-- **Continuous infrared obstruction**: for every `ε > 0` there is a positive
momentum `k₀` whose transverse classical potential is below `ε`. -/
theorem qedMomCont_ir_no_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      (qedEvalR qedPotentialOf (qedTransversePoint k₀ 1)).re < ε := by
  refine ⟨Real.sqrt (ε / 2), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [qedMomCont_transverse_potential]
  simp only [Complex.ofReal_re]
  have hsq : (Real.sqrt (ε / 2)) ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
  rw [hsq]
  norm_num
  linarith

/-! ## Continuous Gauss commutation

The abelian Gauss constraint is `G = k · π_A = Σ_j k_j π_{A_j}`.  On the polynomial
core it is the first-order operator `qedGaussPoly`; `qedGaussEndo` is its transport
to `polyGaussCore`.  The inner Maxwell Hamiltonian commutes with it on the core.
-/

theorem qed_pderiv_X_eq (i k : Fin 6) :
    MvPolynomial.pderiv i (MvPolynomial.X k : MvPolynomial (Fin 6) ℂ) =
      if i = k then (1 : MvPolynomial (Fin 6) ℂ) else 0 := by
  rw [MvPolynomial.pderiv_X]
  by_cases h : i = k
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]

theorem qed_pderiv_pderiv_comm (i j : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      simp only [qed_pderiv_X_eq]
      rw [map_add, map_add]
      simp only [MvPolynomial.pderiv_mul, qed_pderiv_X_eq, hp]
      split_ifs <;> simp_all

theorem qed_derOp_comm (j k : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    derOp j (derOp k p) = derOp k (derOp j p) := by
  classical
  have hjk : (pderiv j) (X k * p) = X k * pderiv j p + (if k = j then p else 0) := by
    rw [Derivation.leibniz]
    simp [Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hkj : (pderiv k) (X j * p) = X j * pderiv k p + (if j = k then p else 0) := by
    rw [Derivation.leibniz]
    simp [Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hcomm : (pderiv j) (pderiv k p) = (pderiv k) (pderiv j p) :=
    qed_pderiv_pderiv_comm j k p
  simp only [derOp_apply, map_sub, map_smul, hjk, hkj, hcomm]
  simp only [smul_eq_C_mul]
  by_cases h : j = k
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem qed_momOp_comm (j k : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    momOp j (momOp k p) = momOp k (momOp j p) := by
  simp only [momOp, LinearMap.smul_apply, map_smul, smul_smul, qed_derOp_comm j k p]

theorem qed_ccr_poly (j k : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    mulOp (X j) (momOp k p) - momOp k (mulOp (X j) p) =
      (if j = k then Complex.I else 0) • p := by
  by_cases h : j = k
  · subst h
    simpa using commutator_coord_mom j p
  · have hX : (pderiv k) (X j * p) = X j * pderiv k p := by
      rw [Derivation.leibniz]
      simp [Ne.symm h]
    simp only [mulOp_apply, momOp_apply, hX, if_neg h, zero_smul, neg_smul, smul_eq_C_mul]
    ring

theorem qed_coord_mom_comm_distinct {j k : Fin 6} (h : j ≠ k)
    (p : MvPolynomial (Fin 6) ℂ) :
    mulOp (X j) (momOp k p) = momOp k (mulOp (X j) p) := by
  have hccr := qed_ccr_poly j k p
  rw [if_neg h, zero_smul] at hccr
  exact sub_eq_zero.mp hccr

theorem qed_momOp_comp_mulOp_sub (j : Fin 6) (f : MvPolynomial (Fin 6) ℂ) :
    (momOp j).comp (mulOp f) - (mulOp f).comp (momOp j) =
      (-Complex.I) • mulOp (pderiv j f) := by
  refine LinearMap.ext fun p => ?_
  have hleib : pderiv j (f * p) = f * pderiv j p + pderiv j f * p := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, mulOp_apply, momOp_apply,
    LinearMap.smul_apply, hleib, smul_eq_C_mul]
  ring

theorem qed_momOp_mul_left (j : Fin 6) (f p : MvPolynomial (Fin 6) ℂ) :
    momOp j (f * p) = f * momOp j p + (-Complex.I) • (pderiv j f * p) := by
  have h := LinearMap.congr_fun (qed_momOp_comp_mulOp_sub j f) p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    mulOp_apply] at h
  rw [show momOp j (f * p) =
      (momOp j (f * p) - f * momOp j p) + f * momOp j p by abel, h]
  abel

/-! ### Derivative of the magnetic form -/

theorem qed_pderiv_crossForm (l i : Fin 3) :
    pderiv (qedACoord l) (qedCrossForm i) =
      ∑ j : Fin 3, ((levi i j l : ℝ) : ℂ) • X (qedKCoord j) := by
  have hprod : ∀ j l' : Fin 3,
      pderiv (qedACoord l) (X (qedKCoord j) * X (qedACoord l')) =
        if l' = l then (X (qedKCoord j) : MvPolynomial (Fin 6) ℂ) else 0 := by
    intro j l'
    by_cases h : l' = l
    · subst h
      simp [Derivation.leibniz, qedKCoord_ne_qedACoord]
    · have hne : qedACoord l ≠ qedACoord l' :=
        fun hh => h (qedACoord_injective hh).symm
      simp [Derivation.leibniz, qedKCoord_ne_qedACoord, hne, h]
  unfold qedCrossForm
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [hprod j l]
  · intro l' _ hl'
    simp [hprod j l', hl']
  · intro hl
    exact (hl (Finset.mem_univ l)).elim

theorem qed_contraction_zero (i : Fin 3) :
    (∑ l : Fin 3, X (qedKCoord l) * pderiv (qedACoord l) (qedCrossForm i)) = 0 := by
  simp only [qed_pderiv_crossForm]
  fin_cases i <;> simp [Fin.sum_univ_three, levi] <;> norm_num <;> ring

/-! ### The Gauss generator on polynomials and on the core -/

/-- The abelian continuous Gauss operator `k · π_A = Σ_j k_j π_{A_j}` on the
polynomial core. -/
def qedGaussPoly : Module.End ℂ (MvPolynomial (Fin 6) ℂ) :=
  ∑ j : Fin 3, (mulOp (X (qedKCoord j))).comp (momOp (qedACoord j))

@[simp] theorem qedGaussPoly_apply (p : MvPolynomial (Fin 6) ℂ) :
    qedGaussPoly p =
      ∑ j : Fin 3, mulOp (X (qedKCoord j)) (momOp (qedACoord j) p) := by
  simp [qedGaussPoly]

/-- The transported Gauss operator on `polyGaussCore (d := 6)`. -/
def qedGaussEndo : polyGaussCore (d := 6) →ₗ[ℂ] polyGaussCore (d := 6) :=
  (coreRepPoly 6).op qedGaussPoly

/-- The polynomial Maxwell Hamiltonian `H_p = ½(Σ_m π_m² + Σ_i C_i²)`. -/
def qedInnerPoly (p : MvPolynomial (Fin 6) ℂ) : MvPolynomial (Fin 6) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ m : Fin 3, momOp (qedACoord m) (momOp (qedACoord m) p)) +
      ∑ i : Fin 3, qedCrossForm i * (qedCrossForm i * p))

/-- The core-valued Maxwell Hamiltonian. -/
def qedInnerEndo : polyGaussCore (d := 6) →ₗ[ℂ] polyGaussCore (d := 6) :=
  weylOpDom (fun m => (coreRepPoly 6).op (momOp (qedACoord m)))
    (fun i => (coreRepPoly 6).op (mulOp (qedCrossForm i)))

theorem qedInnerEndo_coe_eq_innerHam (x : polyGaussCore (d := 6)) :
    ((qedInnerEndo x : polyGaussCore (d := 6)) : L2d 6) = qedMomContModel.innerHam x := by
  rfl

theorem qedCoreRepPoly_op_pgLp (T : Module.End ℂ (MvPolynomial (Fin 6) ℂ))
    (p : MvPolynomial (Fin 6) ℂ) :
    (coreRepPoly 6).op T ⟨pgLp p, pgLp_mem_core p⟩ =
      ⟨pgLp (T p), pgLp_mem_core _⟩ := by
  apply Subtype.ext
  rw [CoreRep.coe_op]
  have hsymm : (coreRepPoly 6).equiv.symm ⟨pgLp p, pgLp_mem_core p⟩ = p := by
    apply pgMap_injective
    have hc := CoreRep.coe_symm (coreRepPoly 6) ⟨pgLp p, pgLp_mem_core p⟩
    simpa [pgMap_apply] using hc.symm
  rw [hsymm]

theorem qedInnerEndo_pgLp (p : MvPolynomial (Fin 6) ℂ) :
    qedInnerEndo ⟨pgLp p, pgLp_mem_core p⟩ =
      ⟨pgLp (qedInnerPoly p), pgLp_mem_core _⟩ := by
  apply Subtype.ext
  rw [qedInnerEndo_coe_eq_innerHam]
  simpa [qedInnerPoly, qedMomContModel, Model.innerHam, weylPoly] using
    (Model.innerHam_pgLp (M := qedMomContModel) p)

theorem qedGaussEndo_pgLp (p : MvPolynomial (Fin 6) ℂ) :
    qedGaussEndo ⟨pgLp p, pgLp_mem_core p⟩ =
      ⟨pgLp (qedGaussPoly p), pgLp_mem_core _⟩ :=
  qedCoreRepPoly_op_pgLp qedGaussPoly p

/-! ### The polynomial commutation -/

theorem qedGauss_kinetic_term_comm (l m : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    mulOp (X (qedKCoord l)) (momOp (qedACoord l)
      (momOp (qedACoord m) (momOp (qedACoord m) p))) =
    momOp (qedACoord m) (momOp (qedACoord m)
      (mulOp (X (qedKCoord l)) (momOp (qedACoord l) p))) := by
  calc
    mulOp (X (qedKCoord l)) (momOp (qedACoord l)
        (momOp (qedACoord m) (momOp (qedACoord m) p)))
        = mulOp (X (qedKCoord l)) (momOp (qedACoord m)
            (momOp (qedACoord l) (momOp (qedACoord m) p))) := by
          rw [qed_momOp_comm (qedACoord l) (qedACoord m) (momOp (qedACoord m) p)]
    _ = momOp (qedACoord m) (mulOp (X (qedKCoord l))
          (momOp (qedACoord l) (momOp (qedACoord m) p))) :=
        qed_coord_mom_comm_distinct (qedKCoord_ne_qedACoord l m)
          (momOp (qedACoord l) (momOp (qedACoord m) p))
    _ = momOp (qedACoord m) (mulOp (X (qedKCoord l))
          (momOp (qedACoord m) (momOp (qedACoord l) p))) := by
          rw [qed_momOp_comm (qedACoord l) (qedACoord m) p]
    _ = momOp (qedACoord m) (momOp (qedACoord m)
          (mulOp (X (qedKCoord l)) (momOp (qedACoord l) p))) :=
        congrArg (momOp (qedACoord m))
          (qed_coord_mom_comm_distinct (qedKCoord_ne_qedACoord l m)
            (momOp (qedACoord l) p))

theorem qedGauss_kinetic_eq (p : MvPolynomial (Fin 6) ℂ) :
    qedGaussPoly (∑ m : Fin 3, momOp (qedACoord m) (momOp (qedACoord m) p)) =
      ∑ m : Fin 3, momOp (qedACoord m) (momOp (qedACoord m) (qedGaussPoly p)) := by
  calc
    qedGaussPoly (∑ m : Fin 3, momOp (qedACoord m) (momOp (qedACoord m) p))
        = ∑ l : Fin 3, ∑ m : Fin 3,
            mulOp (X (qedKCoord l))
              (momOp (qedACoord l) (momOp (qedACoord m) (momOp (qedACoord m) p))) := by
          rw [qedGaussPoly_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_sum, map_sum]
    _ = ∑ l : Fin 3, ∑ m : Fin 3,
          momOp (qedACoord m) (momOp (qedACoord m)
            (mulOp (X (qedKCoord l)) (momOp (qedACoord l) p))) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
          exact qedGauss_kinetic_term_comm l m p
    _ = ∑ m : Fin 3, ∑ l : Fin 3,
          momOp (qedACoord m) (momOp (qedACoord m)
            (mulOp (X (qedKCoord l)) (momOp (qedACoord l) p))) :=
        Finset.sum_comm
    _ = ∑ m : Fin 3, momOp (qedACoord m) (momOp (qedACoord m)
          (∑ l : Fin 3, mulOp (X (qedKCoord l)) (momOp (qedACoord l) p))) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          conv_rhs => rw [map_sum]
          rw [← map_sum]
    _ = ∑ m : Fin 3, momOp (qedACoord m) (momOp (qedACoord m) (qedGaussPoly p)) := by
          simp only [qedGaussPoly_apply]

theorem qedGauss_mul_term (l : Fin 3) (f p : MvPolynomial (Fin 6) ℂ) :
    mulOp (X (qedKCoord l)) (momOp (qedACoord l) (f * p)) =
      f * mulOp (X (qedKCoord l)) (momOp (qedACoord l) p) +
        (-Complex.I) • (X (qedKCoord l) * (pderiv (qedACoord l) f * p)) := by
  rw [qed_momOp_mul_left (qedACoord l) f p]
  simp only [mulOp_apply]
  rw [mul_add, mul_smul_comm]
  congr 1
  ring

theorem qedGauss_mul_eq_of_contraction_zero (f p : MvPolynomial (Fin 6) ℂ)
    (hf : (∑ l : Fin 3, X (qedKCoord l) * pderiv (qedACoord l) f) = 0) :
    qedGaussPoly (f * p) = f * qedGaussPoly p := by
  have hzero : (∑ l : Fin 3,
      X (qedKCoord l) * (pderiv (qedACoord l) f * p)) = 0 := by
    calc
      ∑ l : Fin 3, X (qedKCoord l) * (pderiv (qedACoord l) f * p)
          = ∑ l : Fin 3, (X (qedKCoord l) * pderiv (qedACoord l) f) * p := by
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
      _ = (∑ l : Fin 3, X (qedKCoord l) * pderiv (qedACoord l) f) * p := by
            rw [Finset.sum_mul]
      _ = 0 := by rw [hf, zero_mul]
  simp only [qedGaussPoly_apply]
  calc
    ∑ l : Fin 3, mulOp (X (qedKCoord l)) (momOp (qedACoord l) (f * p))
        = ∑ l : Fin 3, (f * mulOp (X (qedKCoord l)) (momOp (qedACoord l) p) +
            (-Complex.I) • (X (qedKCoord l) * (pderiv (qedACoord l) f * p))) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          exact qedGauss_mul_term l f p
    _ = f * (∑ l : Fin 3, mulOp (X (qedKCoord l)) (momOp (qedACoord l) p)) +
          ∑ l : Fin 3,
            (-Complex.I) • (X (qedKCoord l) * (pderiv (qedACoord l) f * p)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = f * (∑ l : Fin 3, mulOp (X (qedKCoord l)) (momOp (qedACoord l) p)) := by
          rw [← Finset.smul_sum, hzero, smul_zero, add_zero]

theorem qedGauss_mul_eq (i : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    qedGaussPoly (qedCrossForm i * p) =
      qedCrossForm i * qedGaussPoly p :=
  qedGauss_mul_eq_of_contraction_zero (qedCrossForm i) p (qed_contraction_zero i)

theorem qedGauss_potential_eq (p : MvPolynomial (Fin 6) ℂ) :
    qedGaussPoly (∑ i : Fin 3, qedCrossForm i * (qedCrossForm i * p)) =
      ∑ i : Fin 3, qedCrossForm i * (qedCrossForm i * qedGaussPoly p) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qedGauss_mul_eq i (qedCrossForm i * p), qedGauss_mul_eq i p]

theorem qedGauss_comm_innerPoly (p : MvPolynomial (Fin 6) ℂ) :
    qedGaussPoly (qedInnerPoly p) = qedInnerPoly (qedGaussPoly p) := by
  unfold qedInnerPoly
  rw [map_smul, map_add, qedGauss_kinetic_eq p, qedGauss_potential_eq p]

set_option maxHeartbeats 800000 in
-- the `CoreRep`/`Subtype` coercion chain in the core transport needs extra heartbeats
/-- **The continuous Gauss constraint commutes with the inner Maxwell
Hamiltonian on the Gauss-polynomial core**: `[k · π_A, h_QED^cont] = 0`. -/
theorem qedGauss_comm_innerHam (x : polyGaussCore (d := 6)) :
    qedGaussEndo (qedInnerEndo x) = qedInnerEndo (qedGaussEndo x) := by
  let p : MvPolynomial (Fin 6) ℂ := (coreRepPoly 6).equiv.symm x
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := by
    apply Subtype.ext
    exact CoreRep.coe_symm (coreRepPoly 6) x
  rw [hx, qedInnerEndo_pgLp p, qedGaussEndo_pgLp (qedInnerPoly p),
    qedGaussEndo_pgLp p, qedInnerEndo_pgLp (qedGaussPoly p)]
  apply Subtype.ext
  rw [qedGauss_comm_innerPoly p]

/-! ## Small core energy (no one-particle form gap) -/

set_option maxHeartbeats 2000000 in
-- two-coordinate product-factor calculation with the Gaussian normalisation constant
private theorem qed_norm_X_mul_X_bigP_le (vf : Fin 6 → ℝ) (Mf : Fin 6 → ℕ)
    {c e : Fin 6} (hce : c ≠ e) {rc re : ℝ} (hrc : 0 ≤ rc)
    (hc : coordComboSum
      (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c)
        ≤ rc * BookProof.YangMillsAbelianNoGap.facS vf Mf c)
    (he : coordComboSum
      (opCoef 1 0 (vf e) (Mf e)) 1 (Mf e)
        ≤ re * BookProof.YangMillsAbelianNoGap.facS vf Mf e) :
    ‖pgLp (X c * (X e * BookProof.YangMillsAbelianNoGap.bigP vf Mf))‖ ^ 2
      ≤ (rc * re) *
        ‖pgLp (BookProof.YangMillsAbelianNoGap.bigP vf Mf)‖ ^ 2 := by
  classical
  set uc : MvPolynomial (Fin 6) ℂ :=
    coordCombo c
      (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c)
  set ue : MvPolynomial (Fin 6) ℂ :=
    coordCombo e
      (opCoef 1 0 (vf e) (Mf e)) 1 (Mf e)
  set sc : ℝ := coordComboSum
    (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c)
  set se : ℝ := coordComboSum
    (opCoef 1 0 (vf e) (Mf e)) 1 (Mf e)
  let W : Fin 6 → MvPolynomial (Fin 6) ℂ := fun f =>
    if f = c then uc else if f = e then ue
      else BookProof.YangMillsAbelianNoGap.facW vf Mf f
  let s : Fin 6 → ℝ := fun f =>
    if f = c then sc else if f = e then se
      else BookProof.YangMillsAbelianNoGap.facS vf Mf f
  have hW : ∀ f ∈ (Finset.univ : Finset (Fin 6)), CoordFactor f (W f) (s f) := by
    intro f _
    dsimp only [W, s]
    by_cases hfc : f = c
    · subst hfc
      simp only [if_true]
      exact coordFactor_coordCombo f
        (opCoef 1 0 (vf f) (Mf f)) 1 (Mf f)
    · by_cases hfe : f = e
      · subst hfe
        simp only [if_neg hfc, if_true]
        exact coordFactor_coordCombo f
          (opCoef 1 0 (vf f) (Mf f)) 1 (Mf f)
      · simp only [if_neg hfc, if_neg hfe]
        exact BookProof.YangMillsAbelianNoGap.coordFactor_facW vf Mf f
  have hReal : ∀ f ∈ (Finset.univ : Finset (Fin 6)), RealCoeff (W f) := by
    intro f _
    dsimp only [W]
    by_cases hfc : f = c
    · subst hfc
      simp only [if_true]
      exact realCoeff_coordCombo f (opCoef 1 0 (vf f) (Mf f)) 1 (Mf f)
    · by_cases hfe : f = e
      · subst hfe
        simp only [if_neg hfc, if_true]
        exact realCoeff_coordCombo f (opCoef 1 0 (vf f) (Mf f)) 1 (Mf f)
      · simp only [if_neg hfc, if_neg hfe]
        exact BookProof.YangMillsAbelianNoGap.realCoeff_facW vf Mf f
  set R : MvPolynomial (Fin 6) ℂ :=
    ∏ f ∈ (Finset.univ.erase c).erase e,
      BookProof.YangMillsAbelianNoGap.facW vf Mf f with hRdef
  have he_mem : e ∈ Finset.univ.erase c :=
    Finset.mem_erase.mpr ⟨Ne.symm hce, Finset.mem_univ e⟩
  have hsplitW : (∏ f, W f) = uc * (ue * R) := by
    rw [← Finset.mul_prod_erase Finset.univ W (Finset.mem_univ c)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase c) W he_mem]
    have hrest : (∏ f ∈ (Finset.univ.erase c).erase e, W f) = R := by
      rw [hRdef]
      refine Finset.prod_congr rfl fun f hf => ?_
      have hfc : f ≠ c := (Finset.mem_erase.1 (Finset.mem_erase.1 hf).2).1
      have hfe : f ≠ e := (Finset.mem_erase.1 hf).1
      simp [W, hfc, hfe]
    have hWc : W c = uc := by simp [W]
    have hWe : W e = ue := by simp [W, Ne.symm hce]
    rw [hWc, hWe, hrest]
  have hsplitP : BookProof.YangMillsAbelianNoGap.bigP vf Mf
      = BookProof.YangMillsAbelianNoGap.facW vf Mf c *
        (BookProof.YangMillsAbelianNoGap.facW vf Mf e * R) := by
    rw [BookProof.YangMillsAbelianNoGap.bigP,
      ← Finset.mul_prod_erase Finset.univ
        (fun f => BookProof.YangMillsAbelianNoGap.facW vf Mf f) (Finset.mem_univ c)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase c)
      (fun f => BookProof.YangMillsAbelianNoGap.facW vf Mf f) he_mem]
  have hcX : X c * BookProof.YangMillsAbelianNoGap.facW vf Mf c = uc := by
    have h := op_squeezeState (d := 6) c 1 0 (vf c) (Mf c)
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at h
    simpa [uc, BookProof.YangMillsAbelianNoGap.facW] using h
  have heX : X e * BookProof.YangMillsAbelianNoGap.facW vf Mf e = ue := by
    have h := op_squeezeState (d := 6) e 1 0 (vf e) (Mf e)
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at h
    simpa [ue, BookProof.YangMillsAbelianNoGap.facW] using h
  have hprodW : (∏ f, W f) =
      X c * (X e * BookProof.YangMillsAbelianNoGap.bigP vf Mf) := by
    rw [hsplitW, hsplitP, ← hcX, ← heX]
    ring
  have hsplitS : (∏ f, s f) = sc * (se *
      ∏ f ∈ (Finset.univ.erase c).erase e,
        BookProof.YangMillsAbelianNoGap.facS vf Mf f) := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ c)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase c) s he_mem]
    have hrest : (∏ f ∈ (Finset.univ.erase c).erase e, s f) =
        ∏ f ∈ (Finset.univ.erase c).erase e,
          BookProof.YangMillsAbelianNoGap.facS vf Mf f := by
      refine Finset.prod_congr rfl fun f hf => ?_
      have hfc : f ≠ c := (Finset.mem_erase.1 (Finset.mem_erase.1 hf).2).1
      have hfe : f ≠ e := (Finset.mem_erase.1 hf).1
      simp [s, hfc, hfe]
    have hsc : s c = sc := by simp [s]
    have hse : s e = se := by simp [s, Ne.symm hce]
    rw [hsc, hse, hrest]
  have hprodFacS : (∏ f, BookProof.YangMillsAbelianNoGap.facS vf Mf f) =
      BookProof.YangMillsAbelianNoGap.facS vf Mf c *
        (BookProof.YangMillsAbelianNoGap.facS vf Mf e *
          ∏ f ∈ (Finset.univ.erase c).erase e,
            BookProof.YangMillsAbelianNoGap.facS vf Mf f) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun f => BookProof.YangMillsAbelianNoGap.facS vf Mf f) (Finset.mem_univ c)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase c)
      (fun f => BookProof.YangMillsAbelianNoGap.facS vf Mf f) he_mem]
  have hsc_nn : 0 ≤ sc := coordComboSum_nonneg (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c)
  have hse_nn : 0 ≤ se := coordComboSum_nonneg (opCoef 1 0 (vf e) (Mf e)) 1 (Mf e)
  set T : ℝ := ∏ f ∈ (Finset.univ.erase c).erase e,
    BookProof.YangMillsAbelianNoGap.facS vf Mf f with hT
  have hT_nn : 0 ≤ T :=
    Finset.prod_nonneg fun f _ =>
      (BookProof.YangMillsAbelianNoGap.facS_pos vf Mf f).le
  have hprodS_le : (∏ f, s f) ≤
      (rc * re) * (∏ f, BookProof.YangMillsAbelianNoGap.facS vf Mf f) := by
    rw [hsplitS, hprodFacS, hT]
    have h1 : sc * (se * T) ≤ (rc *
        BookProof.YangMillsAbelianNoGap.facS vf Mf c) * (se * T) := by
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hse_nn hT_nn)
    have h2 : (rc * BookProof.YangMillsAbelianNoGap.facS vf Mf c) * (se * T)
        ≤ (rc * BookProof.YangMillsAbelianNoGap.facS vf Mf c) *
          ((re * BookProof.YangMillsAbelianNoGap.facS vf Mf e) * T) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he hT_nn)
        (mul_nonneg hrc
          (BookProof.YangMillsAbelianNoGap.facS_pos vf Mf c).le)
    calc sc * (se * T)
        ≤ (rc * BookProof.YangMillsAbelianNoGap.facS vf Mf c) * (se * T) := h1
      _ ≤ (rc * BookProof.YangMillsAbelianNoGap.facS vf Mf c) *
          ((re * BookProof.YangMillsAbelianNoGap.facS vf Mf e) * T) := h2
      _ = (rc * re) * (BookProof.YangMillsAbelianNoGap.facS vf Mf c *
          (BookProof.YangMillsAbelianNoGap.facS vf Mf e * T)) := by ring
  have hnormW := norm_pgLp_prod_coordFactor (S := Finset.univ) (W := W) (s := s) hW hReal
  have hC_nn : 0 ≤ ‖pgLp (1 : MvPolynomial (Fin 6) ℂ)‖ ^ 2 := sq_nonneg _
  rw [hprodW] at hnormW
  rw [hnormW, BookProof.YangMillsAbelianNoGap.norm_bigP_sq,
    BookProof.YangMillsAbelianNoGap.norm_pgLp_one_sq (d := 6)]
  have hC : 0 ≤ (Real.sqrt (2 * Real.pi)) ^ 6 :=
    (BookProof.YangMillsAbelianNoGap.gaussConst_pos (d := 6)).le
  have hop := mul_le_mul_of_nonneg_right hprodS_le hC
  simpa [mul_assoc] using hop

private theorem qed_exists_boundary_le (ρ b : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : 0 < b) : ∃ M : ℕ, (2 * (M : ℝ) + 1) * ρ ^ M ≤ b := by
  have hev : ∀ᶠ M : ℕ in Filter.atTop, (2 * (M : ℝ) + 1) * ρ ^ M < b :=
    (tendsto_boundary ρ hρ0 hρ1).eventually (gt_mem_nhds hb)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  exact ⟨N, (hN N le_rfl).le⟩

set_option maxHeartbeats 2000000 in
-- two squeezed-state parameter choices and the three-component potential bound
/-- **The continuous-momentum Maxwell inner form has infimum zero on the
Gauss-polynomial core**: for every `ε > 0` there is a nonzero core state with
`quadForm innerHam x < ε‖x‖²`. -/
theorem qedMomCont_inner_no_form_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ x : polyGaussCore (d := 6), ((x : L2d 6) ≠ 0) ∧
      quadForm qedMomContModel.innerHam x < ε * ‖(x : L2d 6)‖ ^ 2 := by
  classical
  set η : ℝ := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  set δA : ℝ := min (η / 4) (1 / 2) with hδA_def
  have hδA0 : 0 < δA := lt_min (by positivity) (by norm_num)
  have hδAle : δA ≤ η / 4 := min_le_left _ _
  have hδAle2 : δA ≤ 1 / 2 := min_le_right _ _
  set vA : ℝ := (1 - δA) / 2 with hvA_def
  have hdenA : 1 - 4 * vA ^ 2 = δA * (2 - δA) := by
    rw [hvA_def]; ring
  have hvAlt : 4 * vA ^ 2 < 1 := by
    rw [show 4 * vA ^ 2 = 1 - δA * (2 - δA) by linarith [hdenA]]
    nlinarith [mul_pos hδA0 (by linarith : 0 < 2 - δA)]
  have hdenApos : 0 < 1 - 4 * vA ^ 2 := by linarith
  have hratioA_mom : (kappa (-(1 / 2)) 1 vA) ^ 2 / (1 - 4 * vA ^ 2) ≤ δA / 4 := by
    rw [div_le_iff₀ hdenApos]
    have hk : kappa (-(1 / 2)) 1 vA = -(δA / 2) := by rw [kappa, hvA_def]; ring
    rw [hk, hdenA]
    nlinarith [mul_pos hδA0 hδA0, hδAle2]
  have hratioA_pos : (kappa 1 0 vA) ^ 2 / (1 - 4 * vA ^ 2) ≤ 2 / δA := by
    rw [div_le_iff₀ hdenApos]
    have hk : kappa 1 0 vA = 2 - δA := by rw [kappa, hvA_def]; ring
    rw [hk, hdenA]
    have h2 : 0 ≤ 2 - δA := by linarith
    have hposD : 0 < δA := hδA0
    field_simp
    nlinarith [h2, hδAle2]
  set ρA : ℝ := 4 * vA ^ 2 with hρA
  have hρA0 : 0 ≤ ρA := by rw [hρA]; positivity
  have hρA1 : ρA < 1 := by rw [hρA]; exact hvAlt
  obtain ⟨MA, hMA⟩ := qed_exists_boundary_le ρA δA hρA0 hρA1 hδA0
  have hratioA_mom' : (kappa (-(1 / 2)) 1 vA) ^ 2 / (1 - 4 * vA ^ 2) ≤ δA / 4 := by
    simpa [hρA] using hratioA_mom
  have hratioA_pos' : (kappa 1 0 vA) ^ 2 / (1 - 4 * vA ^ 2) ≤ 2 / δA := by
    simpa [hρA] using hratioA_pos
  have hboundA_mom : coordComboSum (opCoef (-(1 / 2)) 1 vA MA) 1 MA
      ≤ (δA / 2) * coordComboSum (sqCoef vA MA) 0 MA := by
    have hmain := coordComboSum_opCoef_le (-(1 / 2)) 1 vA MA hvAlt
    have hfac : (-(1 / 2)) ^ 2 = 1 / 4 := by norm_num
    have hle : (kappa (-(1 / 2)) 1 vA) ^ 2 / (1 - 4 * vA ^ 2)
        + (-(1 / 2)) ^ 2 * (2 * (MA : ℝ) + 1) * ρA ^ MA ≤ δA / 2 := by
      rw [hρA]
      have hMAb : (2 * (MA : ℝ) + 1) * (4 * vA ^ 2) ^ MA ≤ δA := by
        simpa [hρA] using hMA
      have hterm : (-(1 / 2) : ℝ) ^ 2 * (2 * (MA : ℝ) + 1) * (4 * vA ^ 2) ^ MA
          = (1 / 4) * ((2 * (MA : ℝ) + 1) * (4 * vA ^ 2) ^ MA) := by ring
      nlinarith [hMAb, hratioA_mom', hterm]
    have hnn : 0 ≤ coordComboSum (sqCoef vA MA) 0 MA := coordComboSum_nonneg _ _ _
    exact le_trans hmain (mul_le_mul_of_nonneg_right hle hnn)
  have hboundA_pos : coordComboSum (opCoef 1 0 vA MA) 1 MA
      ≤ (4 / δA) * coordComboSum (sqCoef vA MA) 0 MA := by
    have hmain := coordComboSum_opCoef_le 1 0 vA MA hvAlt
    have hle : (kappa 1 0 vA) ^ 2 / (1 - 4 * vA ^ 2)
        + (1 : ℝ) ^ 2 * (2 * (MA : ℝ) + 1) * ρA ^ MA ≤ 4 / δA := by
      rw [one_pow, one_mul, hρA]
      have hMAb : (2 * (MA : ℝ) + 1) * (4 * vA ^ 2) ^ MA ≤ δA := by
        simpa [hρA] using hMA
      have hδAsq : δA ^ 2 ≤ 2 := by nlinarith [hδA0, hδAle2]
      have hδAle2div : δA ≤ 2 / δA := by
        rw [le_div_iff₀ hδA0]
        nlinarith [hδAsq]
      calc (kappa 1 0 vA) ^ 2 / (1 - 4 * vA ^ 2)
            + (2 * (MA : ℝ) + 1) * (4 * vA ^ 2) ^ MA
          ≤ 2 / δA + δA := add_le_add hratioA_pos' hMAb
        _ ≤ 2 / δA + 2 / δA := by linarith [hδAle2div]
        _ = 4 / δA := by ring
    have hnn : 0 ≤ coordComboSum (sqCoef vA MA) 0 MA := coordComboSum_nonneg _ _ _
    exact le_trans hmain (mul_le_mul_of_nonneg_right hle hnn)
  set δk : ℝ := min (δA * η / 4000) (1 / 2) with hδk_def
  have hδk0 : 0 < δk := lt_min (by positivity) (by norm_num)
  have hδkle : δk ≤ δA * η / 4000 := min_le_left _ _
  have hδkle2 : δk ≤ 1 / 2 := min_le_right _ _
  set vk : ℝ := -((1 - δk) / 2) with hvk_def
  have hdenk : 1 - 4 * vk ^ 2 = δk * (2 - δk) := by
    rw [hvk_def]; ring
  have hvklt : 4 * vk ^ 2 < 1 := by
    rw [show 4 * vk ^ 2 = 1 - δk * (2 - δk) by linarith [hdenk]]
    nlinarith [mul_pos hδk0 (by linarith : 0 < 2 - δk)]
  have hdenkpos : 0 < 1 - 4 * vk ^ 2 := by linarith
  have hratiok_pos : (kappa 1 0 vk) ^ 2 / (1 - 4 * vk ^ 2) ≤ δk := by
    rw [div_le_iff₀ hdenkpos]
    have hk : kappa 1 0 vk = δk := by rw [kappa, hvk_def]; ring
    rw [hk, hdenk]
    have h2 : 0 ≤ 2 - δk := by linarith
    nlinarith [mul_pos hδk0 hδk0, hδkle2, h2]
  set ρk : ℝ := 4 * vk ^ 2 with hρk
  have hρk0 : 0 ≤ ρk := by rw [hρk]; positivity
  have hρk1 : ρk < 1 := by rw [hρk]; exact hvklt
  obtain ⟨Mk, hMk⟩ := qed_exists_boundary_le ρk δk hρk0 hρk1 hδk0
  have hboundk_pos : coordComboSum (opCoef 1 0 vk Mk) 1 Mk
      ≤ (2 * δk) * coordComboSum (sqCoef vk Mk) 0 Mk := by
    have hmain := coordComboSum_opCoef_le 1 0 vk Mk hvklt
    have hle : (kappa 1 0 vk) ^ 2 / (1 - 4 * vk ^ 2)
        + (1 : ℝ) ^ 2 * (2 * (Mk : ℝ) + 1) * ρk ^ Mk ≤ 2 * δk := by
      rw [one_pow, one_mul, hρk]
      have hMkb : (2 * (Mk : ℝ) + 1) * (4 * vk ^ 2) ^ Mk ≤ δk := hMk
      nlinarith [hMkb, hratiok_pos, hδk0]
    have hnn : 0 ≤ coordComboSum (sqCoef vk Mk) 0 Mk := coordComboSum_nonneg _ _ _
    exact le_trans hmain (mul_le_mul_of_nonneg_right hle hnn)
  let vf : Fin 6 → ℝ := fun idx =>
    match (finSumFinEquiv (m := 3) (n := 3)).symm idx with
    | Sum.inl _ => vk
    | Sum.inr _ => vA
  let Mf : Fin 6 → ℕ := fun idx =>
    match (finSumFinEquiv (m := 3) (n := 3)).symm idx with
    | Sum.inl _ => Mk
    | Sum.inr _ => MA
  have hvfK : ∀ j : Fin 3, vf (qedKCoord j) = vk := by
    intro j; simp [vf, qedKCoord]
  have hMfK : ∀ j : Fin 3, Mf (qedKCoord j) = Mk := by
    intro j; simp [Mf, qedKCoord]
  have hvfA : ∀ l : Fin 3, vf (qedACoord l) = vA := by
    intro l; simp [vf, qedACoord]
  have hMfA : ∀ l : Fin 3, Mf (qedACoord l) = MA := by
    intro l; simp [Mf, qedACoord]
  let P : MvPolynomial (Fin 6) ℂ := bigP vf Mf
  set S : ℝ := ‖pgLp P‖ ^ 2 with hS
  have hSpos : 0 < S := by rw [hS]; exact norm_bigP_pos vf Mf
  have hSnn : 0 ≤ S := hSpos.le
  let x : polyGaussCore (d := 6) := ⟨pgLp P, pgLp_mem_core P⟩
  have hxc : (x : L2d 6) = pgLp P := rfl
  have hform : quadForm qedMomContModel.innerHam x =
      (1 / 2) * (∑ m : Fin 3, ‖pgLp (momOp (qedACoord m) P)‖ ^ 2)
        + (1 / 2) * (∑ i : Fin 3,
            ‖pgLp (qedCrossForm i * P)‖ ^ 2) := by
    have hpi_sym : ∀ m : Fin 3,
        SymmetricOn (polyGaussCore (d := 6))
          ((polyGaussCore (d := 6)).subtype.comp
            ((coreRepPoly 6).op (momOp (qedACoord m)))) :=
      fun m => (coreRepPoly 6).symmetricOn_op (momOp_polySym _)
    have hB_sym : ∀ i : Fin 3,
        SymmetricOn (polyGaussCore (d := 6))
          ((polyGaussCore (d := 6)).subtype.comp
            ((coreRepPoly 6).op (mulOp (qedCrossForm i)))) :=
      fun i => (coreRepPoly 6).symmetricOn_op (mulOp_polySym (qedRealCoeff_crossForm i))
    have hinner : qedMomContModel.innerHam =
        weylOp (fun m : Fin 3 => (coreRepPoly 6).op (momOp (qedACoord m)))
          (fun i : Fin 3 => (coreRepPoly 6).op (mulOp (qedCrossForm i))) := rfl
    rw [hinner, weylOpDom_quadForm hpi_sym hB_sym]
    simp only [x, qedCoreRepPoly_op_pgLp, mulOp_apply]
  have hpi : ∀ m : Fin 3,
      ‖pgLp (momOp (qedACoord m) P)‖ ^ 2 ≤ (δA / 2) * S := by
    intro m
    set c : Fin 6 := qedACoord m with hc
    have hnorm : ‖pgLp (momOp c P)‖ =
        ‖pgLp ((((-(1 / 2 : ℝ)) : ℂ) • (X c * P))
          + (((1 : ℝ) : ℂ) • pderiv c P))‖ := by
      have heq : pderiv c P - ((1 / 2 : ℝ) : ℂ) • (X c * P)
          = (((-(1 / 2 : ℝ)) : ℂ) • (X c * P))
            + (((1 : ℝ) : ℂ) • pderiv c P) := by
        simp only [Complex.ofReal_one, neg_smul, one_smul]
        abel
      rw [momOp_apply, heq]
      rw [← pgMap_apply, map_smul, pgMap_apply, norm_smul]
      simp
    rw [hnorm]
    have hbound := norm_op_bigP_le vf Mf c (-(1 / 2)) 1 (δA / 2) (by
      have hvc : vf c = vA := by rw [hc]; exact hvfA m
      have hMc : Mf c = MA := by rw [hc]; exact hMfA m
      rw [facS, hvc, hMc]
      exact hboundA_mom)
    simpa [P, S] using hbound
  have hXA : ∀ l : Fin 3,
      ‖pgLp (X (qedACoord l) * P)‖ ^ 2 ≤ (4 / δA) * S := by
    intro l
    set c : Fin 6 := qedACoord l with hc
    have hsimp : (((1 : ℝ) : ℂ) • (X c * P))
        + (((0 : ℝ) : ℂ) • pderiv c P) = X c * P := by
      simp
    have hbound := norm_op_bigP_le vf Mf c 1 0 (4 / δA) (by
      have hvc : vf c = vA := by rw [hc]; exact hvfA l
      have hMc : Mf c = MA := by rw [hc]; exact hMfA l
      rw [facS, hvc, hMc]
      exact hboundA_pos)
    rw [hsimp] at hbound
    simpa [hS, P] using hbound
  set t : ℝ := Real.sqrt (8 * δk / δA) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 8 * δk / δA := Real.sq_sqrt (by positivity)
  have hterm : ∀ (j l : Fin 3),
      ‖pgLp (X (qedKCoord j) * (X (qedACoord l) * P))‖ ≤ t * ‖pgLp P‖ := by
    intro j l
    have hsq := qed_norm_X_mul_X_bigP_le vf Mf
      (c := qedKCoord j) (e := qedACoord l)
      (rc := 2 * δk) (re := 4 / δA)
      (qedKCoord_ne_qedACoord j l) (by positivity : 0 ≤ 2 * δk) ?_ ?_
    · have hsq' : ‖pgLp (X (qedKCoord j) * (X (qedACoord l) * P))‖ ^ 2
          ≤ t ^ 2 * ‖pgLp P‖ ^ 2 := by
        rw [ht2]
        calc ‖pgLp (X (qedKCoord j) * (X (qedACoord l) * P))‖ ^ 2
            ≤ (2 * δk * (4 / δA))
                * ‖pgLp (BookProof.YangMillsAbelianNoGap.bigP vf Mf)‖ ^ 2 := hsq
          _ = (8 * δk / δA) * ‖pgLp P‖ ^ 2 := by field_simp; ring
      exact le_of_sq_le ht0 (norm_nonneg _) hsq'
    · have hvc : vf (qedKCoord j) = vk := hvfK j
      have hMc : Mf (qedKCoord j) = Mk := hMfK j
      rw [facS, hvc, hMc]
      exact hboundk_pos
    · have hvc : vf (qedACoord l) = vA := hvfA l
      have hMc : Mf (qedACoord l) = MA := hMfA l
      rw [facS, hvc, hMc]
      exact hboundA_pos
  have hB : ∀ i : Fin 3,
      ‖pgLp (qedCrossForm i * P)‖ ^ 2 ≤ 648 * (δk / δA) * S := by
    intro i
    have hexp : qedCrossForm i * P =
        ∑ j : Fin 3, ∑ l : Fin 3,
          ((levi i j l : ℝ) : ℂ) •
            (X (qedKCoord j) * (X (qedACoord l) * P)) := by
      rw [qedCrossForm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc]
      congr 1
      ring
    have hsum : pgLp (∑ j : Fin 3, ∑ l : Fin 3,
        ((levi i j l : ℝ) : ℂ) •
          (X (qedKCoord j) * (X (qedACoord l) * P)))
        = ∑ j : Fin 3, ∑ l : Fin 3,
          ((levi i j l : ℝ) : ℂ) •
            pgLp (X (qedKCoord j) * (X (qedACoord l) * P)) := by
      rw [← pgMap_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, pgMap_apply]
    have hnorm : ‖pgLp (qedCrossForm i * P)‖ ≤ 9 * (t * ‖pgLp P‖) := by
      rw [hexp, hsum]
      calc ‖∑ j : Fin 3, ∑ l : Fin 3,
            ((levi i j l : ℝ) : ℂ) •
              pgLp (X (qedKCoord j) * (X (qedACoord l) * P))‖
          ≤ ∑ j : Fin 3, ‖∑ l : Fin 3,
              ((levi i j l : ℝ) : ℂ) •
                pgLp (X (qedKCoord j) * (X (qedACoord l) * P))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin 3, ∑ l : Fin 3,
              ‖((levi i j l : ℝ) : ℂ) •
                pgLp (X (qedKCoord j) * (X (qedACoord l) * P))‖ :=
            Finset.sum_le_sum fun j _ => norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, ∑ _l : Fin 3, t * ‖pgLp P‖ := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
            rw [norm_smul]
            have h1 : ‖((levi i j l : ℝ) : ℂ)‖ ≤ 1 := by
              simpa [Complex.norm_real] using abs_levi_le_one i j l
            have h2 := hterm j l
            have h3 : (0 : ℝ) ≤ ‖pgLp (X (qedKCoord j) *
                (X (qedACoord l) * P))‖ := norm_nonneg _
            nlinarith [norm_nonneg ((((levi i j l : ℝ) : ℂ)))]
        _ = 9 * (t * ‖pgLp P‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            norm_num
            ring
    have hsq : ‖pgLp (qedCrossForm i * P)‖ ^ 2
        ≤ (81 * t ^ 2) * ‖pgLp P‖ ^ 2 := by
      have hnn : 0 ≤ ‖pgLp (qedCrossForm i * P)‖ := norm_nonneg _
      have hrhs : 0 ≤ 9 * (t * ‖pgLp P‖) := by positivity
      calc ‖pgLp (qedCrossForm i * P)‖ ^ 2 ≤ (9 * (t * ‖pgLp P‖)) ^ 2 :=
            sq_le_sq' (by linarith) hnorm
        _ = (81 * t ^ 2) * ‖pgLp P‖ ^ 2 := by ring
    calc ‖pgLp (qedCrossForm i * P)‖ ^ 2
        ≤ (81 * t ^ 2) * ‖pgLp P‖ ^ 2 := hsq
      _ = 648 * (δk / δA) * S := by rw [ht2, hS]; field_simp; ring
  have hs1 : (∑ m : Fin 3, ‖pgLp (momOp (qedACoord m) P)‖ ^ 2)
      ≤ 3 * ((δA / 2) * S) := by
    calc (∑ m : Fin 3, ‖pgLp (momOp (qedACoord m) P)‖ ^ 2)
        ≤ ∑ _m : Fin 3, (δA / 2) * S := Finset.sum_le_sum fun m _ => hpi m
      _ = 3 * ((δA / 2) * S) := by simp
  have hs2 : (∑ i : Fin 3, ‖pgLp (qedCrossForm i * P)‖ ^ 2)
      ≤ 3 * (648 * (δk / δA) * S) := by
    calc (∑ i : Fin 3, ‖pgLp (qedCrossForm i * P)‖ ^ 2)
        ≤ ∑ _i : Fin 3, 648 * (δk / δA) * S := Finset.sum_le_sum fun i _ => hB i
      _ = 3 * (648 * (δk / δA) * S) := by simp
  have hform_le : quadForm qedMomContModel.innerHam x
      ≤ ((1 / 2) * (3 * (δA / 2)) + (1 / 2) * (3 * (648 * (δk / δA)))) * S := by
    rw [hform]
    calc (1 / 2) * (∑ m : Fin 3, ‖pgLp (momOp (qedACoord m) P)‖ ^ 2)
          + (1 / 2) * (∑ i : Fin 3, ‖pgLp (qedCrossForm i * P)‖ ^ 2)
        ≤ (1 / 2) * (3 * ((δA / 2) * S))
          + (1 / 2) * (3 * (648 * (δk / δA) * S)) :=
          add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
            (mul_le_mul_of_nonneg_left hs2 (by norm_num))
      _ = ((1 / 2) * (3 * (δA / 2))
          + (1 / 2) * (3 * (648 * (δk / δA)))) * S := by ring
  have hdiv : δk / δA ≤ η / 4000 := by
    rw [div_le_iff₀ hδA0]
    have h := hδkle
    have : δk ≤ δA * η / 4000 := h
    nlinarith [this]
  have hcoef : (1 / 2) * (3 * (δA / 2))
      + (1 / 2) * (3 * (648 * (δk / δA))) < ε := by
    have hle : (1 / 2) * (3 * (δA / 2))
        + (1 / 2) * (3 * (648 * (δk / δA)))
        ≤ (3 / 16 + 972 / 4000) * η := by
      nlinarith [hδAle, hdiv]
    nlinarith [hle, hη, hε]
  refine ⟨x, ?_, ?_⟩
  · rw [hxc]
    intro hzero
    have hS0 : S = 0 := by rw [hS, hzero]; simp
    linarith [hSpos, hS0]
  · rw [hxc]
    calc quadForm qedMomContModel.innerHam x
        ≤ ((1 / 2) * (3 * (δA / 2))
          + (1 / 2) * (3 * (648 * (δk / δA)))) * S := hform_le
      _ < ε * S := by
        exact mul_lt_mul_of_pos_right hcoef hSpos

end

end BookProof.QedMomCont
