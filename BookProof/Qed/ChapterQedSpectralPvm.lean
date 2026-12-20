import BookProof.Qed.ChapterQedMomCont
import BookProof.ChapterL2TensorPowerUnitary
import BookProof.Phi4.ChapterScalarSpectralPvm
import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Phi4.ChapterScalarAmplitudeDefect

/-!
# Borel PVMs, symmetries, and the antilinear lift for the continuous-momentum Maxwell model

Workstream `D7` of `PLAN_LEAN_SPECIALIST_QED_FLOW.md`.

* `qedInnerPvm` / `qedOuterPvm` — pushforward Borel PVMs on `ℝ` via `Pvm.map`
  of the inner and outer Friedrichs extensions of `qedMomContModel`.
* Borel-calculus identities for the Stone flows and resolvents.
* `qed_pvm_comm_of_comm_stoneFlow` — a unitary commuting with a Stone flow
  commutes with every projection of the energy PVM.
* `qedParityU` — field-space parity on `L²(ℝ⁶)` with the conditional parity PVM
  commutation.
* `qedOuterConj` — the antilinear lift `Γ(conjL2)` on
  `hbosonicFock (L²(ℝ⁶))`, its involution/norm/inner-product laws, its action on
  pure symmetric tensor powers, and the conditional time-reversal identity.

The module also records the longitudinal/transverse distinction at the classical
symbol level.  No photon mass gap, continuum limit, or physical QED existence is
claimed.  The module is `sorry`-free and introduces no axioms.
-/

namespace BookProof.QedSpectralPvm

open MeasureTheory Complex
open scoped InnerProductSpace Topology ENNReal Matrix

open MvPolynomial
open BookProof.QedMomCont
open BookProof.Phi4
open BookProof.QuadraticRotation
open BookProof.YangMillsHermite
open BookProof.YangMillsNonAbelianEsa
open BookProof.ChapterSpectralMultiplication
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical
open BookProof.FriedrichsFormGap
open BookProof.SecondQuantizationFriedrichs
open BookProof.ChapterStoneResolvent
open BookProof.ChapterPvmMeasure
open BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleySpectralModel
open BookProof.StoneBridge
open BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.ReducedEsa
open BookProof.TensorCore
open BookProof.TensorPerm
open BookProof.HermiteProductCore
open Filter
open BookProof.DegSchrodinger
open BookProof.L2TensorPower
open BookProof.YangMillsFriedrichs
open BookProof.FarisLavine
open BookProof.HermiteProductBasis
open BookProof.EsaClosure

noncomputable section

/-! ## Inner and outer Cayley transforms and PVMs -/

/-- The Cayley transform of the one-particle continuous-momentum Maxwell extension. -/
noncomputable def qedInnerCayleyCLM : L2d 6 →L[ℂ] L2d 6 :=
  cayleyCLM qedMomContInnerFriedrichsUSA

theorem qedInnerCayley_isStarNormal : IsStarNormal qedInnerCayleyCLM :=
  isStarNormal_cayleyCLM _

/-- The real energy coordinate of the inner Cayley spectrum. -/
def qedInnerEnergy (z : spectrum ℂ qedInnerCayleyCLM) : ℝ :=
  (cayleyInv (z : ℂ)).re

theorem measurable_qedInnerEnergy : Measurable qedInnerEnergy := by
  unfold qedInnerEnergy cayleyInv
  measurability

/-- **The inner spectral PVM on `ℝ`.** -/
noncomputable def qedInnerPvm : Pvm ℝ (L2d 6) :=
  (spectralPvmGeneral qedInnerCayleyCLM qedInnerCayley_isStarNormal).map
    measurable_qedInnerEnergy

@[simp] theorem qedInnerPvm_p_apply (E : Set ℝ) :
    qedInnerPvm.p E =
      (spectralPvmGeneral qedInnerCayleyCLM qedInnerCayley_isStarNormal).p
        (qedInnerEnergy ⁻¹' E) := rfl

/-- The scalar measure of `qedInnerPvm` is the pushforward of the inner Cayley
spectral measure. -/
theorem pvmMeasure_qedInnerPvm (ξ : L2d 6) :
    pvmMeasure qedInnerPvm ξ =
      (spectralMeasure qedInnerCayleyCLM qedInnerCayley_isStarNormal ξ).map
        qedInnerEnergy := by
  rw [qedInnerPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

/-- The Cayley transform of the outer bosonic Friedrichs extension. -/
noncomputable def qedOuterCayleyCLM :
    hbosonicFock (L2dSpace 6) →L[ℂ] hbosonicFock (L2dSpace 6) :=
  cayleyCLM qedMomContOuterFriedrichsUSA

theorem qedOuterCayley_isStarNormal : IsStarNormal qedOuterCayleyCLM :=
  isStarNormal_cayleyCLM _

/-- The real energy coordinate of the outer Cayley spectrum. -/
def qedOuterEnergy (z : spectrum ℂ qedOuterCayleyCLM) : ℝ :=
  (cayleyInv (z : ℂ)).re

theorem measurable_qedOuterEnergy : Measurable qedOuterEnergy := by
  unfold qedOuterEnergy cayleyInv
  measurability

/-- **The outer spectral PVM on `ℝ`.** -/
noncomputable def qedOuterPvm : Pvm ℝ (hbosonicFock (L2dSpace 6)) :=
  (spectralPvmGeneral qedOuterCayleyCLM qedOuterCayley_isStarNormal).map
    measurable_qedOuterEnergy

@[simp] theorem qedOuterPvm_p_apply (E : Set ℝ) :
    qedOuterPvm.p E =
      (spectralPvmGeneral qedOuterCayleyCLM qedOuterCayley_isStarNormal).p
        (qedOuterEnergy ⁻¹' E) := rfl

/-- The scalar measure of `qedOuterPvm` is the pushforward of the outer Cayley
spectral measure. -/
theorem pvmMeasure_qedOuterPvm (ξ : hbosonicFock (L2dSpace 6)) :
    pvmMeasure qedOuterPvm ξ =
      (spectralMeasure qedOuterCayleyCLM qedOuterCayley_isStarNormal ξ).map
        qedOuterEnergy := by
  rw [qedOuterPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

/-! ## Borel functional calculus identities -/

private theorem meas_qedExpEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) (t : ℝ) :
    Measurable fun z : spectrum ℂ (cayleyCLM T) =>
      Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ)) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_energyOfCayley T)))

private theorem norm_qedExpEnergy_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) (t : ℝ)
    (z : spectrum ℂ (cayleyCLM T)) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ))‖ ≤ 1 := by
  have heq : -Complex.I * (t : ℂ) * (energyOfCayley T z : ℂ) =
      ((-(t * energyOfCayley T z) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- **Inner Stone flow via the Borel functional calculus.** -/
theorem qedInner_borelCalculus_exp_eq_stoneFlow (t : ℝ) :
    borelCalculus qedInnerCayleyCLM qedInnerCayley_isStarNormal
        (meas_qedExpEnergy qedMomContInnerFriedrichsUSA t) 1 zero_le_one
        (norm_qedExpEnergy_le qedMomContInnerFriedrichsUSA t) =
      qedMomContInnerStoneFlow t := by
  simpa only [qedMomContInnerStoneFlow, qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using
    borelCalculus_exp_eq_stoneU qedMomContInnerFriedrichsUSA t

/-- **Outer Stone flow via the Borel functional calculus.** -/
theorem qedOuter_borelCalculus_exp_eq_stoneFlow (t : ℝ) :
    borelCalculus qedOuterCayleyCLM qedOuterCayley_isStarNormal
        (meas_qedExpEnergy qedMomContOuterFriedrichsUSA t) 1 zero_le_one
        (norm_qedExpEnergy_le qedMomContOuterFriedrichsUSA t) =
      qedMomContOuterStoneFlow t := by
  simpa only [qedMomContOuterStoneFlow, qedOuterCayleyCLM, qedOuterCayley_isStarNormal] using
    borelCalculus_exp_eq_stoneU qedMomContOuterFriedrichsUSA t

/-- **Inner resolvent `(H₁ + i)⁻¹` via the Borel calculus.** -/
theorem qedInner_borelCalculus_res_neg_one_eq :
    borelCalculus qedInnerCayleyCLM qedInnerCayley_isStarNormal
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley qedMomContInnerFriedrichsUSA)).add
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_add_I_inv_le qedMomContInnerFriedrichsUSA) =
      qedMomContInnerFriedrichsUSA.resCLM (-1) := by
  simpa only [qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using
    borelCalculus_inv_energy_add_I qedMomContInnerFriedrichsUSA

/-- **Inner resolvent `(H₁ - i)⁻¹` via the Borel calculus.** -/
theorem qedInner_borelCalculus_res_one_eq :
    borelCalculus qedInnerCayleyCLM qedInnerCayley_isStarNormal
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley qedMomContInnerFriedrichsUSA)).sub
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_sub_I_inv_le qedMomContInnerFriedrichsUSA) =
      qedMomContInnerFriedrichsUSA.resCLM 1 := by
  simpa only [qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using
    borelCalculus_inv_energy_sub_I qedMomContInnerFriedrichsUSA

/-- **Outer resolvent `(H_out + i)⁻¹` via the Borel calculus.** -/
theorem qedOuter_borelCalculus_res_neg_one_eq :
    borelCalculus qedOuterCayleyCLM qedOuterCayley_isStarNormal
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley qedMomContOuterFriedrichsUSA)).add
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_add_I_inv_le qedMomContOuterFriedrichsUSA) =
      qedMomContOuterFriedrichsUSA.resCLM (-1) := by
  simpa only [qedOuterCayleyCLM, qedOuterCayley_isStarNormal] using
    borelCalculus_inv_energy_add_I qedMomContOuterFriedrichsUSA

/-- **Outer resolvent `(H_out - i)⁻¹` via the Borel calculus.** -/
theorem qedOuter_borelCalculus_res_one_eq :
    borelCalculus qedOuterCayleyCLM qedOuterCayley_isStarNormal
        (((Complex.continuous_ofReal.measurable.comp
          (measurable_energyOfCayley qedMomContOuterFriedrichsUSA)).sub
            measurable_const).inv)
        1 zero_le_one
        (norm_energyOfCayley_sub_I_inv_le qedMomContOuterFriedrichsUSA) =
      qedMomContOuterFriedrichsUSA.resCLM 1 := by
  simpa only [qedOuterCayleyCLM, qedOuterCayley_isStarNormal] using
    borelCalculus_inv_energy_sub_I qedMomContOuterFriedrichsUSA

/-! ## Symmetry commutation of the spectral PVMs -/

/-- **Generic Stone-flow symmetry criterion.**  If a unitary `U` commutes with every member
of the Stone flow of a self-adjoint operator `T`, then it commutes with every projection of
the energy PVM obtained by pushing forward the Cayley spectral PVM. -/
theorem qed_pvm_comm_of_comm_stoneFlow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedSelfAdjoint H) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp (T.stoneU t) =
        (T.stoneU t).comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp
        (((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).map
          (measurable_energyOfCayley T)).p E) =
      (((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).map
          (measurable_energyOfCayley T)).p E).comp
        U.toLinearIsometry.toContinuousLinearMap := by
  have hcay := unitary_comm_cayley_of_comm_stoneU T U hcomm
  change U.toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).p
        (energyOfCayley T ⁻¹' E)) =
    ((spectralPvmGeneral (cayleyCLM T) (isStarNormal_cayleyCLM T)).p
      (energyOfCayley T ⁻¹' E)).comp U.toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (cayleyCLM T) (isStarNormal_cayleyCLM T) U hcay
    ((measurable_energyOfCayley T) hE)

/-- Inner QED PVM commutation from a symmetry of the one-particle Stone flow. -/
theorem qedInnerPvm_comm_of_comm_stoneFlow
    (U : L2d 6 ≃ₗᵢ[ℂ] L2d 6)
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp
          (qedMomContInnerStoneFlow t) =
        (qedMomContInnerStoneFlow t).comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp (qedInnerPvm.p E) =
      (qedInnerPvm.p E).comp U.toLinearIsometry.toContinuousLinearMap := by
  have h := qed_pvm_comm_of_comm_stoneFlow qedMomContInnerFriedrichsUSA U
    (fun t => by simpa only [qedMomContInnerStoneFlow] using hcomm t) hE
  simpa only [qedInnerPvm, qedInnerCayleyCLM, qedInnerCayley_isStarNormal,
    qedInnerEnergy, energyOfCayley] using h

/-- Outer bosonic QED PVM commutation from a symmetry of the outer Stone flow. -/
theorem qedOuterPvm_comm_of_comm_stoneFlow
    (U : hbosonicFock (L2dSpace 6) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 6))
    (hcomm : ∀ t : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp
          (qedMomContOuterStoneFlow t) =
        (qedMomContOuterStoneFlow t).comp U.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    U.toLinearIsometry.toContinuousLinearMap.comp (qedOuterPvm.p E) =
      (qedOuterPvm.p E).comp U.toLinearIsometry.toContinuousLinearMap := by
  have h := qed_pvm_comm_of_comm_stoneFlow qedMomContOuterFriedrichsUSA U
    (fun t => by simpa only [qedMomContOuterStoneFlow] using hcomm t) hE
  simpa only [qedOuterPvm, qedOuterCayleyCLM, qedOuterCayley_isStarNormal,
    qedOuterEnergy, energyOfCayley] using h

/-! ## Field-space parity on `L²(ℝ⁶)` -/

/-- The field-space sign flip `x ↦ −x` on `ℝ⁶`. -/
def qedNegMap : Vd 6 → Vd 6 := fun x => -x

theorem measurable_qedNegMap : Measurable qedNegMap := measurable_neg

theorem measurePreserving_qedNegMap : MeasurePreserving qedNegMap volume volume :=
  ⟨measurable_qedNegMap, Measure.map_neg_eq_self volume⟩

/-- **Parity on `L²(ℝ⁶)`**: `(qedParityU f) x = f (−x)`.  It is a linear isometry. -/
def qedParityU : L2d 6 →L[ℂ] L2d 6 :=
  (Lp.compMeasurePreservingₗᵢ ℂ qedNegMap measurePreserving_qedNegMap).toContinuousLinearMap

theorem qedParityU_apply (f : L2d 6) :
    qedParityU f = Lp.compMeasurePreserving qedNegMap measurePreserving_qedNegMap f := rfl

theorem norm_qedParityU (f : L2d 6) : ‖qedParityU f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f measurePreserving_qedNegMap

theorem qedParityU_coeFn (f : L2d 6) :
    ((qedParityU f : L2d 6) : Vd 6 → ℂ) =ᵐ[volume] (f : Vd 6 → ℂ) ∘ qedNegMap :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_qedNegMap

private theorem qedParityU_involutive (f : L2d 6) : qedParityU (qedParityU f) = f := by
  refine Lp.ext ?_
  have h2comp := measurePreserving_qedNegMap.quasiMeasurePreserving.ae_eq_comp
    (qedParityU_coeFn f)
  filter_upwards [qedParityU_coeFn (qedParityU f), h2comp] with x h1 h2x
  rw [h1, h2x]
  simp [qedNegMap]

/-- The field-parity isometry as a linear isometry equivalence. -/
noncomputable def qedParityEquiv : L2d 6 ≃ₗᵢ[ℂ] L2d 6 where
  toFun := qedParityU
  invFun := qedParityU
  map_add' := qedParityU.map_add
  map_smul' := qedParityU.map_smul
  norm_map' := norm_qedParityU
  left_inv := qedParityU_involutive
  right_inv := qedParityU_involutive

/-- Conditional field-parity PVM commutation. -/
theorem qedParityEquiv_comm_qedInnerPvm_of_comm_stoneFlow
    (hcomm : ∀ t : ℝ,
      qedParityEquiv.toLinearIsometry.toContinuousLinearMap.comp
          (qedMomContInnerStoneFlow t) =
        (qedMomContInnerStoneFlow t).comp
          qedParityEquiv.toLinearIsometry.toContinuousLinearMap)
    {E : Set ℝ} (hE : MeasurableSet E) :
    qedParityEquiv.toLinearIsometry.toContinuousLinearMap.comp (qedInnerPvm.p E) =
      (qedInnerPvm.p E).comp qedParityEquiv.toLinearIsometry.toContinuousLinearMap :=
  qedInnerPvm_comm_of_comm_stoneFlow qedParityEquiv hcomm hE

/-! ## Charge conjugation and spatial rotation symmetries -/

private theorem qedMomPoly_eq_momOp (i : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    BookProof.NavierStokesFlow.DifferentialL2.momPoly i p = momOp i p := by
  rw [BookProof.NavierStokesFlow.DifferentialL2.momPoly_apply,
    BookProof.YangMillsHermite.momOp_apply]
  simp [MvPolynomial.smul_eq_C_mul]

/-! ### Charge conjugation `A ↦ −A`, `k ↦ k` -/

/-- Diagonal sign matrix of charge conjugation: it fixes `k` and negates `A`. -/
def qedChargeConjSign : Fin 6 → ℝ := fun i => if i.val < 3 then 1 else -1

/-- The charge-conjugation coordinate matrix on `ℝ⁶_k × ℝ⁶_A`. -/
def qedChargeConjMatrix : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal qedChargeConjSign

theorem qedChargeConjSign_sq (i : Fin 6) : qedChargeConjSign i ^ 2 = 1 := by
  unfold qedChargeConjSign
  split_ifs <;> norm_num

theorem qedChargeConjMatrix_orth : qedChargeConjMatrixᵀ * qedChargeConjMatrix = 1 := by
  rw [qedChargeConjMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 => qedChargeConjSign i * qedChargeConjSign i) = 1 by
    funext i
    simpa [pow_two] using qedChargeConjSign_sq i]
  exact Matrix.diagonal_one

theorem qedChargeConjMatrix_mul_self : qedChargeConjMatrix * qedChargeConjMatrix = 1 := by
  rw [qedChargeConjMatrix, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 => qedChargeConjSign i * qedChargeConjSign i) = 1 by
    funext i
    simpa [pow_two] using qedChargeConjSign_sq i]
  exact Matrix.diagonal_one

theorem qedChargeConjSign_k (j : Fin 3) : qedChargeConjSign (qedKCoord j) = 1 := by
  have h : (qedKCoord j).val < 3 := by
    change (Fin.castAdd 3 j).val < 3
    simp
  simp [qedChargeConjSign, h]

theorem qedChargeConjSign_a (j : Fin 3) : qedChargeConjSign (qedACoord j) = -1 := by
  have h : ¬ (qedACoord j).val < 3 := by
    change ¬ (Fin.natAdd 3 j).val < 3
    simp
  simp [qedChargeConjSign, h]

theorem rotPoly_qedCrossForm_chargeConj (i : Fin 3) :
    rotPoly qedChargeConjMatrix (qedCrossForm i) = - qedCrossForm i := by
  unfold qedCrossForm
  have hterm : ∀ j l : Fin 3,
      rotPoly qedChargeConjMatrix
          (((levi i j l : ℝ) : ℂ) • (X (qedKCoord j) * X (qedACoord l))) =
        - (((levi i j l : ℝ) : ℂ) • (X (qedKCoord j) * X (qedACoord l))) := by
    intro j l
    rw [map_smul, map_mul, qedChargeConjMatrix,
      rotPoly_diagonal_X, rotPoly_diagonal_X,
      qedChargeConjSign_k j, qedChargeConjSign_a l]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, map_one, map_neg, one_mul,
      mul_neg, neg_mul]
    rw [smul_neg]
  simp_rw [map_sum, hterm]
  simp only [Finset.sum_neg_distrib]

theorem rotPoly_qedCrossForm_sq_chargeConj (i : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedChargeConjMatrix (qedCrossForm i * (qedCrossForm i * p)) =
      qedCrossForm i * (qedCrossForm i * rotPoly qedChargeConjMatrix p) := by
  rw [map_mul, map_mul, rotPoly_qedCrossForm_chargeConj]
  ring

theorem rotPoly_qedMomentumSq_chargeConj (m : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedChargeConjMatrix
        (momOp (qedACoord m) (momOp (qedACoord m) p)) =
      momOp (qedACoord m) (momOp (qedACoord m)
        (rotPoly qedChargeConjMatrix p)) := by
  rw [← qedMomPoly_eq_momOp (qedACoord m) (momOp (qedACoord m) p),
    ← qedMomPoly_eq_momOp (qedACoord m) p]
  rw [qedChargeConjMatrix,
    rotPoly_diagonal_momPoly qedChargeConjSign qedChargeConjSign_sq (qedACoord m)
      (BookProof.NavierStokesFlow.DifferentialL2.momPoly (qedACoord m) p)]
  rw [rotPoly_diagonal_momPoly qedChargeConjSign qedChargeConjSign_sq (qedACoord m) p]
  rw [qedChargeConjSign_a m]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, smul_neg, neg_neg,
    one_smul, map_neg]
  rw [← qedMomPoly_eq_momOp (qedACoord m) (momOp (qedACoord m)
        (rotPoly (Matrix.diagonal qedChargeConjSign) p)),
    ← qedMomPoly_eq_momOp (qedACoord m) (rotPoly (Matrix.diagonal qedChargeConjSign) p)]

theorem rotPoly_qedInnerPoly_chargeConj (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedChargeConjMatrix (qedInnerPoly p) =
      qedInnerPoly (rotPoly qedChargeConjMatrix p) := by
  unfold qedInnerPoly
  rw [map_smul, map_add, map_sum, map_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun m _ => rotPoly_qedMomentumSq_chargeConj m p)]
  rw [Finset.sum_congr rfl (fun i _ => rotPoly_qedCrossForm_sq_chargeConj i p)]

set_option maxHeartbeats 2000000 in
-- polynomial substitution through the core coercions needs extra beats
theorem qedChargeConjCore_comm_innerEndo (ψ : polyGaussCore (d := 6)) :
    qedInnerEndo (coreRot qedChargeConjMatrix ψ) =
      coreRot qedChargeConjMatrix (qedInnerEndo ψ) := by
  set q := (coreRepPoly 6).equiv.symm ψ with hq
  have hψ : (coreRepPoly 6).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  rw [← hψ, equiv_pgLp_d q, qedInnerEndo_pgLp, coreRot_pgLp, qedInnerEndo_pgLp,
    coreRot_pgLp, rotPoly_qedInnerPoly_chargeConj]

/-- Charge conjugation acting by composition on `L²(ℝ⁶)`. -/
noncomputable def qedChargeConjL2 : L2d 6 →ₗᵢ[ℂ] L2d 6 :=
  parityL2 qedChargeConjMatrix_orth

theorem qedChargeConjL2_extends (ψ : polyGaussCore (d := 6)) :
    qedChargeConjL2 (ψ : L2d 6) = (coreRot qedChargeConjMatrix ψ : L2d 6) :=
  parityL2_coreRot qedChargeConjMatrix_orth ψ

theorem qedChargeConjL2_mem_core (ψ : polyGaussCore (d := 6)) :
    qedChargeConjL2 (ψ : L2d 6) ∈ polyGaussCore (d := 6) := by
  rw [qedChargeConjL2_extends]
  exact (coreRot qedChargeConjMatrix ψ).2

private theorem qedChargeConjL2_intertwines (v : polyGaussCore (d := 6)) :
    qedChargeConjL2 (qedMomContModel.innerHam v) =
      qedMomContModel.innerHam
        ⟨qedChargeConjL2 (v : L2d 6), qedChargeConjL2_mem_core v⟩ := by
  have hw : (⟨qedChargeConjL2 (v : L2d 6), qedChargeConjL2_mem_core v⟩ :
        polyGaussCore (d := 6)) =
      coreRot qedChargeConjMatrix v := Subtype.ext (qedChargeConjL2_extends v)
  rw [hw]
  change qedChargeConjL2 ((qedInnerEndo v : polyGaussCore (d := 6)) : L2d 6) =
    ((qedInnerEndo (coreRot qedChargeConjMatrix v) : polyGaussCore (d := 6)) : L2d 6)
  rw [qedChargeConjL2_extends (qedInnerEndo v)]
  exact congrArg (fun w : polyGaussCore (d := 6) => (w : L2d 6))
    (qedChargeConjCore_comm_innerEndo v).symm

theorem qedChargeConjL2_mem_clDom {x : L2d 6}
    (hx : x ∈ clDom qedMomContModel.innerHam) :
    qedChargeConjL2 x ∈ clDom qedMomContModel.innerHam :=
  mem_clDom_of_bounded_intertwines qedMomContModel.innerHam qedMomContModel.innerHam
    qedChargeConjL2.toContinuousLinearMap qedChargeConjL2_mem_core
    qedChargeConjL2_intertwines hx

theorem qedChargeConjL2_clExt (x : clDom qedMomContModel.innerHam) :
    clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric
        ⟨qedChargeConjL2 (x : L2d 6), qedChargeConjL2_mem_clDom x.2⟩ =
      qedChargeConjL2 (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric x) :=
  clExt_comp_of_bounded_intertwines qedMomContModel.innerHam qedMomContModel.innerHam
    (polyGaussCore_dense (d := 6)) qedMomCont_inner_symmetric qedMomCont_inner_symmetric
    qedChargeConjL2.toContinuousLinearMap qedChargeConjL2_mem_core
    qedChargeConjL2_intertwines x

set_option maxHeartbeats 1000000 in
-- density extension of the involutive coordinate map needs extra beats
theorem qedChargeConjL2_involutive (ψ : L2d 6) :
    qedChargeConjL2 (qedChargeConjL2 ψ) = ψ := by
  have heq : (fun v : L2d 6 => qedChargeConjL2 (qedChargeConjL2 v)) = fun v => v := by
    apply Continuous.ext_on (polyGaussCore_dense (d := 6))
    · fun_prop
    · fun_prop
    · intro v hv
      let w : polyGaussCore (d := 6) := ⟨v, hv⟩
      change qedChargeConjL2 (qedChargeConjL2 (w : L2d 6)) = (w : L2d 6)
      rw [qedChargeConjL2_extends,
        qedChargeConjL2_extends (coreRot qedChargeConjMatrix w)]
      exact congrArg (fun z : polyGaussCore (d := 6) => (z : L2d 6))
        (coreRot_involutive qedChargeConjMatrix_mul_self w)
  exact congrFun heq ψ

/-- Charge conjugation as a linear isometry equivalence of `L²(ℝ⁶)`. -/
noncomputable def qedChargeConjEquiv : L2d 6 ≃ₗᵢ[ℂ] L2d 6 where
  toFun := qedChargeConjL2
  invFun := qedChargeConjL2
  map_add' := qedChargeConjL2.map_add
  map_smul' := qedChargeConjL2.map_smul
  norm_map' := qedChargeConjL2.norm_map
  left_inv := qedChargeConjL2_involutive
  right_inv := qedChargeConjL2_involutive

set_option maxHeartbeats 2000000 in
-- the conjugated Stone-flow uniqueness and closed-domain chase need extra beats
theorem qedChargeConjInnerFlow_comm (t : ℝ) :
    qedChargeConjL2.toContinuousLinearMap.comp (qedMomContInnerStoneFlow t) =
      (qedMomContInnerStoneFlow t).comp qedChargeConjL2.toContinuousLinearMap := by
  let P := qedChargeConjL2.toContinuousLinearMap
  have hPP : P.comp P = 1 :=
    ContinuousLinearMap.ext fun x => qedChargeConjL2_involutive x
  have hflow : IsStoneFlow qedMomContInnerFriedrichsUSA qedMomContInnerStoneFlow := by
    simpa only [qedMomContInnerStoneFlow] using isStoneFlow_stoneU qedMomContInnerFriedrichsUSA
  have hext₁ : IsSelfAdjointExtension qedMomContModel.innerHam
      qedMomContInnerFriedrichsUSA.op := by
    simpa only [qedMomContInnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op,
      qedMomContPosSymOp] using
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
          qedMomContPosSymOp_dense)
  let U : ℝ → L2d 6 →L[ℂ] L2d 6 := fun s => P.comp ((qedMomContInnerStoneFlow s).comp P)
  have hU_eq : ∀ s, U s = qedMomContInnerFriedrichsUSA.stoneU s := by
    refine eq_stoneU_of_dense_core (T := qedMomContInnerFriedrichsUSA)
      (D := polyGaussCore (d := 6)) (polyGaussCore_dense (d := 6)) ?_ ?_
    · change P * (qedMomContInnerStoneFlow 0 * P) = 1
      rw [show qedMomContInnerStoneFlow 0 = 1 from hflow.1]
      simpa [ContinuousLinearMap.mul_def] using hPP
    · intro x s
      let Px : polyGaussCore (d := 6) := coreRot qedChargeConjMatrix x
      have hPx_coe : (Px : L2d 6) = P (x : L2d 6) := by
        change (coreRot qedChargeConjMatrix x : L2d 6) = qedChargeConjL2 (x : L2d 6)
        exact (qedChargeConjL2_extends x).symm
      obtain ⟨hPx_dom, _⟩ := hext₁.1 Px
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Px : L2d 6) hPx_dom s
      have hU_val : U s (x : L2d 6) = P (qedMomContInnerStoneFlow s (Px : L2d 6)) := by
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      let clExtSelf : IsSelfAdjointExtension qedMomContModel.innerHam
          (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric) :=
        ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
          clExt_symmetricOn _ _ _,
          clExt_selfAdjointCriterion _ _ _ qedMomCont_inner_esa⟩
      obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa
        qedMomCont_inner_esa hext₁ clExtSelf
      have hut_cl : qedMomContInnerStoneFlow s (Px : L2d 6) ∈
          clDom qedMomContModel.innerHam := hdom ▸ h_ut
      have hder_cl : clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩ =
          qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩ := by
        have := hval (qedMomContInnerStoneFlow s (Px : L2d 6)) h_ut hut_cl
        simpa using this.symm
      have hPU_cl : P (qedMomContInnerStoneFlow s (Px : L2d 6)) ∈
          clDom qedMomContModel.innerHam :=
        qedChargeConjL2_mem_clDom hut_cl
      have hPU_dom : U s (x : L2d 6) ∈ qedMomContInnerFriedrichsUSA.domain := by
        rw [hdom]
        rw [hU_val]
        exact hPU_cl
      have hval_ut : qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩ =
          clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩ := hder_cl.symm
      have hval_PU : qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩ =
          clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨P (qedMomContInnerStoneFlow s (Px : L2d 6)), hPU_cl⟩ := by
        have hmem : U s (x : L2d 6) ∈ clDom qedMomContModel.innerHam := by
          rw [hU_val]
          exact hPU_cl
        have := hval (U s (x : L2d 6)) hPU_dom hmem
        simpa [hU_val] using this
      have hcomm := qedChargeConjL2_clExt
        ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩
      have hop_P : P ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩) =
          (-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩ := by
        rw [map_smul, hval_ut, hval_PU]
        have hcomm' : P (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
              qedMomCont_inner_symmetric
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩) =
            clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
              qedMomCont_inner_symmetric
              ⟨P (qedMomContInnerStoneFlow s (Px : L2d 6)), hPU_cl⟩ := by
          simpa [P] using hcomm.symm
        exact congrArg ((-Complex.I) • ·) hcomm'
      have hU_der : HasDerivAt (fun r : ℝ => U r (x : L2d 6))
          ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩) s := by
        have h1 : HasDerivAt (fun r : ℝ => qedMomContInnerStoneFlow r (Px : L2d 6))
            ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩) s := hder
        have h2 : HasDerivAt (fun r : ℝ => P (qedMomContInnerStoneFlow r (Px : L2d 6)))
            (P ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩)) s :=
          (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [hop_P] at h2
        simpa [U, hPx_coe, hU_val] using h2
      exact ⟨hPU_dom, hU_der⟩
  have heq : U t = qedMomContInnerStoneFlow t :=
    (hU_eq t).trans (by rfl : qedMomContInnerFriedrichsUSA.stoneU t =
      qedMomContInnerStoneFlow t)
  change P * qedMomContInnerStoneFlow t = qedMomContInnerStoneFlow t * P
  calc P * qedMomContInnerStoneFlow t
      = (P * qedMomContInnerStoneFlow t) * 1 := (mul_one _).symm
    _ = (P * qedMomContInnerStoneFlow t) * (P * P) := by
        rw [show P * P = 1 from hPP]
    _ = U t * P := by
        simp only [U, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = qedMomContInnerStoneFlow t * P := by rw [heq]

/-- **Charge conjugation commutes with the inner QED energy PVM.** -/
theorem qedChargeConjEquiv_comm_qedInnerPvm {E : Set ℝ} (hE : MeasurableSet E) :
    qedChargeConjEquiv.toLinearIsometry.toContinuousLinearMap.comp (qedInnerPvm.p E) =
      (qedInnerPvm.p E).comp
        qedChargeConjEquiv.toLinearIsometry.toContinuousLinearMap :=
  qedInnerPvm_comm_of_comm_stoneFlow qedChargeConjEquiv
    (fun t => qedChargeConjInnerFlow_comm t) hE

/-! ### Spatial rotation by `π` around the third axis -/

/-- Diagonal sign of the spatial rotation `diag(-1,-1,1)` on both `k` and `A`. -/
def qedRotationSign : Fin 6 → ℝ := fun i => if i.val % 3 < 2 then -1 else 1

/-- The spatial rotation matrix on `ℝ⁶_k × ℝ⁶_A`. -/
def qedRotationMatrix : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal qedRotationSign

/-- The spatial sign `diag(-1,-1,1)` on `Fin 3`. -/
def qedRotationAxisSign : Fin 3 → ℝ := fun i => if i.val < 2 then -1 else 1

theorem qedRotationSign_sq (i : Fin 6) : qedRotationSign i ^ 2 = 1 := by
  unfold qedRotationSign
  split_ifs <;> norm_num

theorem qedRotationMatrix_orth : qedRotationMatrixᵀ * qedRotationMatrix = 1 := by
  rw [qedRotationMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 => qedRotationSign i * qedRotationSign i) = 1 by
    funext i
    simpa [pow_two] using qedRotationSign_sq i]
  exact Matrix.diagonal_one

theorem qedRotationMatrix_mul_self : qedRotationMatrix * qedRotationMatrix = 1 := by
  rw [qedRotationMatrix, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 => qedRotationSign i * qedRotationSign i) = 1 by
    funext i
    simpa [pow_two] using qedRotationSign_sq i]
  exact Matrix.diagonal_one

theorem qedRotationSign_k (j : Fin 3) :
    qedRotationSign (qedKCoord j) = qedRotationAxisSign j := by
  fin_cases j <;> norm_num [qedRotationSign, qedRotationAxisSign, qedKCoord,
    finSumFinEquiv_apply_left, Fin.val_castAdd]

theorem qedRotationSign_a (j : Fin 3) :
    qedRotationSign (qedACoord j) = qedRotationAxisSign j := by
  fin_cases j <;> norm_num [qedRotationSign, qedRotationAxisSign, qedACoord,
    finSumFinEquiv_apply_right, Fin.val_natAdd]

theorem rotPoly_qedCrossForm_term (i j l : Fin 3) :
    rotPoly qedRotationMatrix
        (((levi i j l : ℝ) : ℂ) • (X (qedKCoord j) * X (qedACoord l))) =
      ((((levi i j l : ℝ) : ℂ) * (qedRotationAxisSign j : ℂ) *
        (qedRotationAxisSign l : ℂ)) : ℂ) • (X (qedKCoord j) * X (qedACoord l)) := by
  rw [map_smul, map_mul, qedRotationMatrix, rotPoly_diagonal_X, rotPoly_diagonal_X,
    qedRotationSign_k j, qedRotationSign_a l]
  simp only [map_mul, smul_eq_C_mul]
  ring

theorem rotPoly_qedCrossForm_rotation (i : Fin 3) :
    rotPoly qedRotationMatrix (qedCrossForm i) =
      (if i = 2 then (1 : ℂ) else -1) • qedCrossForm i := by
  unfold qedCrossForm
  simp_rw [map_sum, rotPoly_qedCrossForm_term]
  fin_cases i <;> simp [Fin.sum_univ_three, levi, qedRotationAxisSign]

theorem rotPoly_qedCrossForm_sq_rotation (i : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedRotationMatrix (qedCrossForm i * (qedCrossForm i * p)) =
      qedCrossForm i * (qedCrossForm i * rotPoly qedRotationMatrix p) := by
  rw [map_mul, map_mul, rotPoly_qedCrossForm_rotation]
  by_cases hi : i = 2 <;> simp [hi]

theorem rotPoly_qedMomentumSq_rotation (m : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedRotationMatrix
        (momOp (qedACoord m) (momOp (qedACoord m) p)) =
      momOp (qedACoord m) (momOp (qedACoord m)
        (rotPoly qedRotationMatrix p)) := by
  rw [← qedMomPoly_eq_momOp (qedACoord m) (momOp (qedACoord m) p),
    ← qedMomPoly_eq_momOp (qedACoord m) p]
  rw [qedRotationMatrix,
    rotPoly_diagonal_momPoly qedRotationSign qedRotationSign_sq (qedACoord m)
      (BookProof.NavierStokesFlow.DifferentialL2.momPoly (qedACoord m) p)]
  rw [rotPoly_diagonal_momPoly qedRotationSign qedRotationSign_sq (qedACoord m) p]
  rw [qedRotationSign_a m]
  have hs : (qedRotationAxisSign m : ℂ) * (qedRotationAxisSign m : ℂ) = 1 := by
    have h := qedRotationSign_sq (qedACoord m)
    rw [qedRotationSign_a m] at h
    have hcases : qedRotationAxisSign m = -1 ∨ qedRotationAxisSign m = 1 := by
      unfold qedRotationAxisSign
      split_ifs <;> simp
    rcases hcases with h1 | h1 <;> rw [h1] <;> norm_num
  simp only [map_smul, smul_smul, hs, one_smul]
  rw [← qedMomPoly_eq_momOp (qedACoord m) (momOp (qedACoord m)
        (rotPoly (Matrix.diagonal qedRotationSign) p)),
    ← qedMomPoly_eq_momOp (qedACoord m) (rotPoly (Matrix.diagonal qedRotationSign) p)]

theorem rotPoly_qedInnerPoly_rotation (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedRotationMatrix (qedInnerPoly p) =
      qedInnerPoly (rotPoly qedRotationMatrix p) := by
  unfold qedInnerPoly
  rw [map_smul, map_add, map_sum, map_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun m _ => rotPoly_qedMomentumSq_rotation m p)]
  rw [Finset.sum_congr rfl (fun i _ => rotPoly_qedCrossForm_sq_rotation i p)]

set_option maxHeartbeats 2000000 in
-- polynomial substitution through the core coercions needs extra beats
theorem qedRotationCore_comm_innerEndo (ψ : polyGaussCore (d := 6)) :
    qedInnerEndo (coreRot qedRotationMatrix ψ) =
      coreRot qedRotationMatrix (qedInnerEndo ψ) := by
  set q := (coreRepPoly 6).equiv.symm ψ with hq
  have hψ : (coreRepPoly 6).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  rw [← hψ, equiv_pgLp_d q, qedInnerEndo_pgLp, coreRot_pgLp, qedInnerEndo_pgLp,
    coreRot_pgLp, rotPoly_qedInnerPoly_rotation]

/-- Spatial rotation acting by composition on `L²(ℝ⁶)`. -/
noncomputable def qedRotationL2 : L2d 6 →ₗᵢ[ℂ] L2d 6 :=
  parityL2 qedRotationMatrix_orth

theorem qedRotationL2_extends (ψ : polyGaussCore (d := 6)) :
    qedRotationL2 (ψ : L2d 6) = (coreRot qedRotationMatrix ψ : L2d 6) :=
  parityL2_coreRot qedRotationMatrix_orth ψ

theorem qedRotationL2_mem_core (ψ : polyGaussCore (d := 6)) :
    qedRotationL2 (ψ : L2d 6) ∈ polyGaussCore (d := 6) := by
  rw [qedRotationL2_extends]
  exact (coreRot qedRotationMatrix ψ).2

private theorem qedRotationL2_intertwines (v : polyGaussCore (d := 6)) :
    qedRotationL2 (qedMomContModel.innerHam v) =
      qedMomContModel.innerHam
        ⟨qedRotationL2 (v : L2d 6), qedRotationL2_mem_core v⟩ := by
  have hw : (⟨qedRotationL2 (v : L2d 6), qedRotationL2_mem_core v⟩ :
        polyGaussCore (d := 6)) =
      coreRot qedRotationMatrix v := Subtype.ext (qedRotationL2_extends v)
  rw [hw]
  change qedRotationL2 ((qedInnerEndo v : polyGaussCore (d := 6)) : L2d 6) =
    ((qedInnerEndo (coreRot qedRotationMatrix v) : polyGaussCore (d := 6)) : L2d 6)
  rw [qedRotationL2_extends (qedInnerEndo v)]
  exact congrArg (fun w : polyGaussCore (d := 6) => (w : L2d 6))
    (qedRotationCore_comm_innerEndo v).symm

theorem qedRotationL2_mem_clDom {x : L2d 6}
    (hx : x ∈ clDom qedMomContModel.innerHam) :
    qedRotationL2 x ∈ clDom qedMomContModel.innerHam :=
  mem_clDom_of_bounded_intertwines qedMomContModel.innerHam qedMomContModel.innerHam
    qedRotationL2.toContinuousLinearMap qedRotationL2_mem_core
    qedRotationL2_intertwines hx

theorem qedRotationL2_clExt (x : clDom qedMomContModel.innerHam) :
    clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric
        ⟨qedRotationL2 (x : L2d 6), qedRotationL2_mem_clDom x.2⟩ =
      qedRotationL2 (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric x) :=
  clExt_comp_of_bounded_intertwines qedMomContModel.innerHam qedMomContModel.innerHam
    (polyGaussCore_dense (d := 6)) qedMomCont_inner_symmetric qedMomCont_inner_symmetric
    qedRotationL2.toContinuousLinearMap qedRotationL2_mem_core
    qedRotationL2_intertwines x

set_option maxHeartbeats 1000000 in
-- density extension of the involutive coordinate map needs extra beats
theorem qedRotationL2_involutive (ψ : L2d 6) :
    qedRotationL2 (qedRotationL2 ψ) = ψ := by
  have heq : (fun v : L2d 6 => qedRotationL2 (qedRotationL2 v)) = fun v => v := by
    apply Continuous.ext_on (polyGaussCore_dense (d := 6))
    · fun_prop
    · fun_prop
    · intro v hv
      let w : polyGaussCore (d := 6) := ⟨v, hv⟩
      change qedRotationL2 (qedRotationL2 (w : L2d 6)) = (w : L2d 6)
      rw [qedRotationL2_extends, qedRotationL2_extends (coreRot qedRotationMatrix w)]
      exact congrArg (fun z : polyGaussCore (d := 6) => (z : L2d 6))
        (coreRot_involutive qedRotationMatrix_mul_self w)
  exact congrFun heq ψ

/-- Spatial rotation as a linear isometry equivalence of `L²(ℝ⁶)`. -/
noncomputable def qedRotationEquiv : L2d 6 ≃ₗᵢ[ℂ] L2d 6 where
  toFun := qedRotationL2
  invFun := qedRotationL2
  map_add' := qedRotationL2.map_add
  map_smul' := qedRotationL2.map_smul
  norm_map' := qedRotationL2.norm_map
  left_inv := qedRotationL2_involutive
  right_inv := qedRotationL2_involutive

set_option maxHeartbeats 2000000 in
-- the conjugated Stone-flow uniqueness and closed-domain chase need extra beats
theorem qedRotationInnerFlow_comm (t : ℝ) :
    qedRotationL2.toContinuousLinearMap.comp (qedMomContInnerStoneFlow t) =
      (qedMomContInnerStoneFlow t).comp qedRotationL2.toContinuousLinearMap := by
  let P := qedRotationL2.toContinuousLinearMap
  have hPP : P.comp P = 1 :=
    ContinuousLinearMap.ext fun x => qedRotationL2_involutive x
  have hflow : IsStoneFlow qedMomContInnerFriedrichsUSA qedMomContInnerStoneFlow := by
    simpa only [qedMomContInnerStoneFlow] using isStoneFlow_stoneU qedMomContInnerFriedrichsUSA
  have hext₁ : IsSelfAdjointExtension qedMomContModel.innerHam
      qedMomContInnerFriedrichsUSA.op := by
    simpa only [qedMomContInnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op,
      qedMomContPosSymOp] using
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
          qedMomContPosSymOp_dense)
  let U : ℝ → L2d 6 →L[ℂ] L2d 6 := fun s => P.comp ((qedMomContInnerStoneFlow s).comp P)
  have hU_eq : ∀ s, U s = qedMomContInnerFriedrichsUSA.stoneU s := by
    refine eq_stoneU_of_dense_core (T := qedMomContInnerFriedrichsUSA)
      (D := polyGaussCore (d := 6)) (polyGaussCore_dense (d := 6)) ?_ ?_
    · change P * (qedMomContInnerStoneFlow 0 * P) = 1
      rw [show qedMomContInnerStoneFlow 0 = 1 from hflow.1]
      simpa [ContinuousLinearMap.mul_def] using hPP
    · intro x s
      let Px : polyGaussCore (d := 6) := coreRot qedRotationMatrix x
      have hPx_coe : (Px : L2d 6) = P (x : L2d 6) := by
        change (coreRot qedRotationMatrix x : L2d 6) = qedRotationL2 (x : L2d 6)
        exact (qedRotationL2_extends x).symm
      obtain ⟨hPx_dom, _⟩ := hext₁.1 Px
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Px : L2d 6) hPx_dom s
      have hU_val : U s (x : L2d 6) = P (qedMomContInnerStoneFlow s (Px : L2d 6)) := by
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      let clExtSelf : IsSelfAdjointExtension qedMomContModel.innerHam
          (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric) :=
        ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
          clExt_symmetricOn _ _ _,
          clExt_selfAdjointCriterion _ _ _ qedMomCont_inner_esa⟩
      obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa
        qedMomCont_inner_esa hext₁ clExtSelf
      have hut_cl : qedMomContInnerStoneFlow s (Px : L2d 6) ∈
          clDom qedMomContModel.innerHam := hdom ▸ h_ut
      have hder_cl : clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩ =
          qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩ := by
        have := hval (qedMomContInnerStoneFlow s (Px : L2d 6)) h_ut hut_cl
        simpa using this.symm
      have hPU_cl : P (qedMomContInnerStoneFlow s (Px : L2d 6)) ∈
          clDom qedMomContModel.innerHam :=
        qedRotationL2_mem_clDom hut_cl
      have hPU_dom : U s (x : L2d 6) ∈ qedMomContInnerFriedrichsUSA.domain := by
        rw [hdom]
        rw [hU_val]
        exact hPU_cl
      have hval_ut : qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩ =
          clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩ := hder_cl.symm
      have hval_PU : qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩ =
          clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨P (qedMomContInnerStoneFlow s (Px : L2d 6)), hPU_cl⟩ := by
        have hmem : U s (x : L2d 6) ∈ clDom qedMomContModel.innerHam := by
          rw [hU_val]
          exact hPU_cl
        have := hval (U s (x : L2d 6)) hPU_dom hmem
        simpa [hU_val] using this
      have hcomm := qedRotationL2_clExt
        ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩
      have hop_P : P ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩) =
          (-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩ := by
        rw [map_smul, hval_ut, hval_PU]
        have hcomm' : P (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
              qedMomCont_inner_symmetric
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩) =
            clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
              qedMomCont_inner_symmetric
              ⟨P (qedMomContInnerStoneFlow s (Px : L2d 6)), hPU_cl⟩ := by
          simpa [P] using hcomm.symm
        exact congrArg ((-Complex.I) • ·) hcomm'
      have hU_der : HasDerivAt (fun r : ℝ => U r (x : L2d 6))
          ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩) s := by
        have h1 : HasDerivAt (fun r : ℝ => qedMomContInnerStoneFlow r (Px : L2d 6))
            ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩) s := hder
        have h2 : HasDerivAt (fun r : ℝ => P (qedMomContInnerStoneFlow r (Px : L2d 6)))
            (P ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩)) s :=
          (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [hop_P] at h2
        simpa [U, hPx_coe, hU_val] using h2
      exact ⟨hPU_dom, hU_der⟩
  have heq : U t = qedMomContInnerStoneFlow t :=
    (hU_eq t).trans (by rfl : qedMomContInnerFriedrichsUSA.stoneU t =
      qedMomContInnerStoneFlow t)
  change P * qedMomContInnerStoneFlow t = qedMomContInnerStoneFlow t * P
  calc P * qedMomContInnerStoneFlow t
      = (P * qedMomContInnerStoneFlow t) * 1 := (mul_one _).symm
    _ = (P * qedMomContInnerStoneFlow t) * (P * P) := by
        rw [show P * P = 1 from hPP]
    _ = U t * P := by
        simp only [U, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = qedMomContInnerStoneFlow t * P := by rw [heq]

/-- **Spatial rotation commutes with the inner QED energy PVM.** -/
theorem qedRotationEquiv_comm_qedInnerPvm {E : Set ℝ} (hE : MeasurableSet E) :
    qedRotationEquiv.toLinearIsometry.toContinuousLinearMap.comp (qedInnerPvm.p E) =
      (qedInnerPvm.p E).comp
        qedRotationEquiv.toLinearIsometry.toContinuousLinearMap :=
  qedInnerPvm_comm_of_comm_stoneFlow qedRotationEquiv
    (fun t => qedRotationInnerFlow_comm t) hE

/-! ### Outer bosonic lifts of the charge-conjugation and rotation symmetries -/

private theorem qedGammaPowIsometry_comp (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    ∀ (n : ℕ) (y : (Hs.pow n).carrier),
      gammaPowIsometry Hs (U.comp V) hUV n y =
        gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n y)
  | 0, _ => rfl
  | n + 1, y => by
      have ih : ∀ z : (Hs.pow n).carrier,
          gammaPowIsometry Hs (U.comp V) hUV n z =
            gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n z) :=
        fun z => qedGammaPowIsometry_comp Hs U V hU hV hUV n z
      refine TensorProduct.induction_on y (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
      · rw [gammaPowIsometry_tmul, gammaPowIsometry_tmul, gammaPowIsometry_tmul, ih b]
        rfl
      · simp [map_add, hx, hy]

private theorem qedGammaSectorCLM_comp (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) (n : ℕ) :
    gammaSectorCLM Hs (U.comp V) hUV n =
      (gammaSectorCLM Hs U hU n).comp (gammaSectorCLM Hs V hV n) := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (gammaSectorCLM Hs _ _ n).continuous
      ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
    fun y => ?_
  change gammaSectorCLM Hs (U.comp V) hUV n (sectorEmb Hs n y) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (sectorEmb Hs n y))
  rw [gammaSectorCLM_coe, gammaSectorCLM_coe, gammaSectorCLM_coe,
    qedGammaPowIsometry_comp Hs U V hU hV hUV n y]

private theorem qedGammaBosonicCompleteCLM_comp (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  change gammaSectorCLM Hs (U.comp V) hUV n (x n : fockSector Hs n) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (x n : fockSector Hs n))
  rw [qedGammaSectorCLM_comp Hs U V hU hV hUV n]
  rfl

private theorem qedGammaBosonicCompleteCLM_congr {Hs : IPSpace}
    {U₁ U₂ : Hs.carrier →L[ℂ] Hs.carrier}
    {h₁ : ∀ x, ‖U₁ x‖ = ‖x‖} {h₂ : ∀ x, ‖U₂ x‖ = ‖x‖} (h : U₁ = U₂) :
    gammaBosonicCompleteCLM Hs U₁ h₁ = gammaBosonicCompleteCLM Hs U₂ h₂ := by
  subst h
  rfl

private theorem norm_qedGammaBosonicCompleteCLM
    (U : L2d 6 →L[ℂ] L2d 6) (hU : ∀ x, ‖U x‖ = ‖x‖)
    (x : hbosonicFock (L2dSpace 6)) :
    ‖gammaBosonicCompleteCLM (L2dSpace 6) U hU x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact (gammaBosonicCompleteCLM (L2dSpace 6) U hU).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg x)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
          rw [one_mul]
          refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg y) ?_
          have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
          rw [hy]
          exact le_of_eq (tsum_congr fun n => by
            change ‖gammaBosonicSectorCLM (L2dSpace 6) U hU n (y n)‖ ^
                (2 : ℝ≥0∞).toReal = ‖y n‖ ^ (2 : ℝ≥0∞).toReal
            rw [norm_gammaBosonicSectorCLM])))
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
    have hLHS := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (gammaBosonicCompleteCLM (L2dSpace 6) U hU x)
    rw [hLHS]
    exact le_of_eq (tsum_congr fun n => by
      change ‖x n‖ ^ (2 : ℝ≥0∞).toReal =
        ‖gammaBosonicSectorCLM (L2dSpace 6) U hU n (x n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_gammaBosonicSectorCLM])

private noncomputable def qedInvolutiveEquivOfIsom
    (P : hbosonicFock (L2dSpace 6) →L[ℂ] hbosonicFock (L2dSpace 6))
    (hnorm : ∀ x, ‖P x‖ = ‖x‖) (hinv : ∀ x, P (P x) = x) :
    hbosonicFock (L2dSpace 6) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 6) :=
  { toLinearEquiv :=
      { toFun := P
        invFun := P
        left_inv := hinv
        right_inv := hinv
        map_add' := P.map_add
        map_smul' := P.map_smul }
    norm_map' := hnorm }

private theorem qedOuterStoneFlow_comm_of_inner
    (P : L2d 6 →L[ℂ] L2d 6) (hP : ∀ x, ‖P x‖ = ‖x‖)
    (hcomm : ∀ t : ℝ,
      P.comp (qedMomContInnerStoneFlow t) =
        (qedMomContInnerStoneFlow t).comp P) (t : ℝ) :
    (gammaBosonicCompleteCLM (L2dSpace 6) P hP).comp (qedMomContOuterStoneFlow t) =
      (qedMomContOuterStoneFlow t).comp
        (gammaBosonicCompleteCLM (L2dSpace 6) P hP) := by
  rw [qedMomCont_outerStoneFlow_eq_gammaBosonic t]
  have hinner : ∀ x, ‖qedMomContInnerStoneFlow t x‖ = ‖x‖ :=
    qedMomContInnerFriedrichsUSA.norm_stoneU_apply t
  have hPU : ∀ x, ‖(P.comp (qedMomContInnerStoneFlow t)) x‖ = ‖x‖ := by
    intro x
    change ‖P (qedMomContInnerStoneFlow t x)‖ = ‖x‖
    rw [hP, hinner x]
  have hUP : ∀ x, ‖((qedMomContInnerStoneFlow t).comp P) x‖ = ‖x‖ := by
    intro x
    change ‖qedMomContInnerStoneFlow t (P x)‖ = ‖x‖
    rw [hinner (P x), hP x]
  rw [← qedGammaBosonicCompleteCLM_comp (L2dSpace 6) P (qedMomContInnerStoneFlow t)
      hP hinner hPU,
    ← qedGammaBosonicCompleteCLM_comp (L2dSpace 6) (qedMomContInnerStoneFlow t) P
      hinner hP hUP]
  exact qedGammaBosonicCompleteCLM_congr (hcomm t)

/-- The outer bosonic lift `Γ(qedChargeConjL2)`. -/
noncomputable def qedOuterChargeConj :
    hbosonicFock (L2dSpace 6) →L[ℂ] hbosonicFock (L2dSpace 6) :=
  gammaBosonicCompleteCLM (L2dSpace 6) qedChargeConjL2.toContinuousLinearMap
    qedChargeConjL2.norm_map

private theorem qedOuterChargeConj_involutive (x : hbosonicFock (L2dSpace 6)) :
    qedOuterChargeConj (qedOuterChargeConj x) = x := by
  have h1 : ∀ y : L2d 6,
      ‖(qedChargeConjL2.toContinuousLinearMap.comp
        qedChargeConjL2.toContinuousLinearMap) y‖ = ‖y‖ :=
    fun y => by simp [qedChargeConjL2.norm_map]
  have hcomp := (qedGammaBosonicCompleteCLM_comp (L2dSpace 6)
    qedChargeConjL2.toContinuousLinearMap qedChargeConjL2.toContinuousLinearMap
    qedChargeConjL2.norm_map qedChargeConjL2.norm_map h1).symm
  have hid : qedChargeConjL2.toContinuousLinearMap.comp
      qedChargeConjL2.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun y => qedChargeConjL2_involutive y
  have hdone : qedOuterChargeConj.comp qedOuterChargeConj = 1 := by
    rw [qedOuterChargeConj, hcomp]
    exact (qedGammaBosonicCompleteCLM_congr (Hs := L2dSpace 6) hid).trans
      (gammaBosonicCompleteCLM_one (L2dSpace 6))
  exact congrArg (fun L : hbosonicFock (L2dSpace 6) →L[ℂ]
    hbosonicFock (L2dSpace 6) => L x) hdone

/-- The outer charge-conjugation symmetry as an isometry equivalence. -/
noncomputable def qedOuterChargeConjEquiv :
    hbosonicFock (L2dSpace 6) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 6) :=
  qedInvolutiveEquivOfIsom qedOuterChargeConj
    (fun x => norm_qedGammaBosonicCompleteCLM qedChargeConjL2.toContinuousLinearMap
      qedChargeConjL2.norm_map x) qedOuterChargeConj_involutive

/-- Outer charge conjugation commutes with the outer Stone flow. -/
theorem qedOuterChargeConj_comm_qedOuterStoneFlow (t : ℝ) :
    qedOuterChargeConj.comp (qedMomContOuterStoneFlow t) =
      (qedMomContOuterStoneFlow t).comp qedOuterChargeConj :=
  qedOuterStoneFlow_comm_of_inner qedChargeConjL2.toContinuousLinearMap
    qedChargeConjL2.norm_map (fun s => qedChargeConjInnerFlow_comm s) t

/-- **Outer charge conjugation commutes with the outer QED energy PVM.** -/
theorem qedOuterChargeConjEquiv_comm_qedOuterPvm {E : Set ℝ} (hE : MeasurableSet E) :
    qedOuterChargeConjEquiv.toLinearIsometry.toContinuousLinearMap.comp
        (qedOuterPvm.p E) =
      (qedOuterPvm.p E).comp
        qedOuterChargeConjEquiv.toLinearIsometry.toContinuousLinearMap :=
  qedOuterPvm_comm_of_comm_stoneFlow qedOuterChargeConjEquiv
    (fun t => qedOuterChargeConj_comm_qedOuterStoneFlow t) hE

/-- The outer bosonic lift `Γ(qedRotationL2)`. -/
noncomputable def qedOuterRotation :
    hbosonicFock (L2dSpace 6) →L[ℂ] hbosonicFock (L2dSpace 6) :=
  gammaBosonicCompleteCLM (L2dSpace 6) qedRotationL2.toContinuousLinearMap
    qedRotationL2.norm_map

private theorem qedOuterRotation_involutive (x : hbosonicFock (L2dSpace 6)) :
    qedOuterRotation (qedOuterRotation x) = x := by
  have h1 : ∀ y : L2d 6,
      ‖(qedRotationL2.toContinuousLinearMap.comp
        qedRotationL2.toContinuousLinearMap) y‖ = ‖y‖ :=
    fun y => by simp [qedRotationL2.norm_map]
  have hcomp := (qedGammaBosonicCompleteCLM_comp (L2dSpace 6)
    qedRotationL2.toContinuousLinearMap qedRotationL2.toContinuousLinearMap
    qedRotationL2.norm_map qedRotationL2.norm_map h1).symm
  have hid : qedRotationL2.toContinuousLinearMap.comp
      qedRotationL2.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun y => qedRotationL2_involutive y
  have hdone : qedOuterRotation.comp qedOuterRotation = 1 := by
    rw [qedOuterRotation, hcomp]
    exact (qedGammaBosonicCompleteCLM_congr (Hs := L2dSpace 6) hid).trans
      (gammaBosonicCompleteCLM_one (L2dSpace 6))
  exact congrArg (fun L : hbosonicFock (L2dSpace 6) →L[ℂ]
    hbosonicFock (L2dSpace 6) => L x) hdone

/-- The outer spatial-rotation symmetry as an isometry equivalence. -/
noncomputable def qedOuterRotationEquiv :
    hbosonicFock (L2dSpace 6) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 6) :=
  qedInvolutiveEquivOfIsom qedOuterRotation
    (fun x => norm_qedGammaBosonicCompleteCLM qedRotationL2.toContinuousLinearMap
      qedRotationL2.norm_map x) qedOuterRotation_involutive

/-- Outer spatial rotation commutes with the outer Stone flow. -/
theorem qedOuterRotation_comm_qedOuterStoneFlow (t : ℝ) :
    qedOuterRotation.comp (qedMomContOuterStoneFlow t) =
      (qedMomContOuterStoneFlow t).comp qedOuterRotation :=
  qedOuterStoneFlow_comm_of_inner qedRotationL2.toContinuousLinearMap
    qedRotationL2.norm_map (fun s => qedRotationInnerFlow_comm s) t

/-- **Outer spatial rotation commutes with the outer QED energy PVM.** -/
theorem qedOuterRotationEquiv_comm_qedOuterPvm {E : Set ℝ} (hE : MeasurableSet E) :
    qedOuterRotationEquiv.toLinearIsometry.toContinuousLinearMap.comp
        (qedOuterPvm.p E) =
      (qedOuterPvm.p E).comp
        qedOuterRotationEquiv.toLinearIsometry.toContinuousLinearMap :=
  qedOuterPvm_comm_of_comm_stoneFlow qedOuterRotationEquiv
    (fun t => qedOuterRotation_comm_qedOuterStoneFlow t) hE

/-! ### Full field-space parity `x ↦ −x` -/

/-- The full negation sign matrix `−I` on `ℝ⁶`. -/
def qedFullParitySign : Fin 6 → ℝ := fun _ => -1

/-- The full negation matrix `−I` on `ℝ⁶`. -/
def qedFullParityMatrix : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal qedFullParitySign

theorem qedFullParitySign_sq (i : Fin 6) : qedFullParitySign i ^ 2 = 1 := by
  simp [qedFullParitySign]

theorem qedFullParityMatrix_orth : qedFullParityMatrixᵀ * qedFullParityMatrix = 1 := by
  rw [qedFullParityMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 => qedFullParitySign i * qedFullParitySign i) = 1 by
    funext i
    simpa [pow_two] using qedFullParitySign_sq i]
  exact Matrix.diagonal_one

theorem qedFullParityMatrix_mul_self : qedFullParityMatrix * qedFullParityMatrix = 1 := by
  rw [qedFullParityMatrix, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 => qedFullParitySign i * qedFullParitySign i) = 1 by
    funext i
    simpa [pow_two] using qedFullParitySign_sq i]
  exact Matrix.diagonal_one

theorem qedFullParitySign_k (j : Fin 3) : qedFullParitySign (qedKCoord j) = -1 := rfl

theorem qedFullParitySign_a (j : Fin 3) : qedFullParitySign (qedACoord j) = -1 := rfl

theorem rotPoly_qedCrossForm_fullParity_term (i j l : Fin 3) :
    rotPoly qedFullParityMatrix
        (((levi i j l : ℝ) : ℂ) • (X (qedKCoord j) * X (qedACoord l))) =
      (((levi i j l : ℝ) : ℂ) • (X (qedKCoord j) * X (qedACoord l))) := by
  rw [map_smul, map_mul, qedFullParityMatrix,
    rotPoly_diagonal_X, rotPoly_diagonal_X,
    qedFullParitySign_k j, qedFullParitySign_a l]
  simp only [Complex.ofReal_neg, map_neg, neg_mul, mul_neg, neg_neg, smul_eq_C_mul]
  have hC1 : (MvPolynomial.C ((1 : ℝ) : ℂ) : MvPolynomial (Fin 6) ℂ) = 1 := by
    simp
  simp only [hC1]
  ring

theorem rotPoly_qedCrossForm_fullParity (i : Fin 3) :
    rotPoly qedFullParityMatrix (qedCrossForm i) = qedCrossForm i := by
  unfold qedCrossForm
  simp_rw [map_sum, rotPoly_qedCrossForm_fullParity_term]

theorem rotPoly_qedCrossForm_sq_fullParity (i : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedFullParityMatrix (qedCrossForm i * (qedCrossForm i * p)) =
      qedCrossForm i * (qedCrossForm i * rotPoly qedFullParityMatrix p) := by
  rw [map_mul, map_mul, rotPoly_qedCrossForm_fullParity]

theorem rotPoly_qedMomentumSq_fullParity (m : Fin 3) (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedFullParityMatrix
        (momOp (qedACoord m) (momOp (qedACoord m) p)) =
      momOp (qedACoord m) (momOp (qedACoord m)
        (rotPoly qedFullParityMatrix p)) := by
  rw [← qedMomPoly_eq_momOp (qedACoord m) (momOp (qedACoord m) p),
    ← qedMomPoly_eq_momOp (qedACoord m) p]
  rw [qedFullParityMatrix,
    rotPoly_diagonal_momPoly qedFullParitySign qedFullParitySign_sq (qedACoord m)
      (BookProof.NavierStokesFlow.DifferentialL2.momPoly (qedACoord m) p)]
  rw [rotPoly_diagonal_momPoly qedFullParitySign qedFullParitySign_sq (qedACoord m) p]
  rw [qedFullParitySign_a m]
  simp only [Complex.ofReal_neg, neg_smul, smul_neg, neg_neg, map_neg]
  simp only [Complex.ofReal_one, one_smul]
  rw [← qedMomPoly_eq_momOp (qedACoord m) (momOp (qedACoord m)
        (rotPoly (Matrix.diagonal qedFullParitySign) p)),
    ← qedMomPoly_eq_momOp (qedACoord m) (rotPoly (Matrix.diagonal qedFullParitySign) p)]

theorem rotPoly_qedInnerPoly_fullParity (p : MvPolynomial (Fin 6) ℂ) :
    rotPoly qedFullParityMatrix (qedInnerPoly p) =
      qedInnerPoly (rotPoly qedFullParityMatrix p) := by
  unfold qedInnerPoly
  rw [map_smul, map_add, map_sum, map_sum]
  congr 1
  rw [Finset.sum_congr rfl (fun m _ => rotPoly_qedMomentumSq_fullParity m p)]
  rw [Finset.sum_congr rfl (fun i _ => rotPoly_qedCrossForm_sq_fullParity i p)]

set_option maxHeartbeats 2000000 in
-- polynomial substitution through the core coercions needs extra beats
theorem qedFullParityCore_comm_innerEndo (ψ : polyGaussCore (d := 6)) :
    qedInnerEndo (coreRot qedFullParityMatrix ψ) =
      coreRot qedFullParityMatrix (qedInnerEndo ψ) := by
  set q := (coreRepPoly 6).equiv.symm ψ with hq
  have hψ : (coreRepPoly 6).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  rw [← hψ, equiv_pgLp_d q, qedInnerEndo_pgLp, coreRot_pgLp, qedInnerEndo_pgLp,
    coreRot_pgLp, rotPoly_qedInnerPoly_fullParity]

/-- Spatial rotation acting by composition on `L²(ℝ⁶)`. -/
noncomputable def qedFullParityL2 : L2d 6 →ₗᵢ[ℂ] L2d 6 :=
  parityL2 qedFullParityMatrix_orth

theorem qedFullParityL2_extends (ψ : polyGaussCore (d := 6)) :
    qedFullParityL2 (ψ : L2d 6) = (coreRot qedFullParityMatrix ψ : L2d 6) :=
  parityL2_coreRot qedFullParityMatrix_orth ψ

theorem qedFullParityL2_mem_core (ψ : polyGaussCore (d := 6)) :
    qedFullParityL2 (ψ : L2d 6) ∈ polyGaussCore (d := 6) := by
  rw [qedFullParityL2_extends]
  exact (coreRot qedFullParityMatrix ψ).2

private theorem qedFullParityL2_intertwines (v : polyGaussCore (d := 6)) :
    qedFullParityL2 (qedMomContModel.innerHam v) =
      qedMomContModel.innerHam
        ⟨qedFullParityL2 (v : L2d 6), qedFullParityL2_mem_core v⟩ := by
  have hw : (⟨qedFullParityL2 (v : L2d 6), qedFullParityL2_mem_core v⟩ :
        polyGaussCore (d := 6)) =
      coreRot qedFullParityMatrix v := Subtype.ext (qedFullParityL2_extends v)
  rw [hw]
  change qedFullParityL2 ((qedInnerEndo v : polyGaussCore (d := 6)) : L2d 6) =
    ((qedInnerEndo (coreRot qedFullParityMatrix v) : polyGaussCore (d := 6)) : L2d 6)
  rw [qedFullParityL2_extends (qedInnerEndo v)]
  exact congrArg (fun w : polyGaussCore (d := 6) => (w : L2d 6))
    (qedFullParityCore_comm_innerEndo v).symm

theorem qedFullParityL2_mem_clDom {x : L2d 6}
    (hx : x ∈ clDom qedMomContModel.innerHam) :
    qedFullParityL2 x ∈ clDom qedMomContModel.innerHam :=
  mem_clDom_of_bounded_intertwines qedMomContModel.innerHam qedMomContModel.innerHam
    qedFullParityL2.toContinuousLinearMap qedFullParityL2_mem_core
    qedFullParityL2_intertwines hx

theorem qedFullParityL2_clExt (x : clDom qedMomContModel.innerHam) :
    clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric
        ⟨qedFullParityL2 (x : L2d 6), qedFullParityL2_mem_clDom x.2⟩ =
      qedFullParityL2 (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric x) :=
  clExt_comp_of_bounded_intertwines qedMomContModel.innerHam qedMomContModel.innerHam
    (polyGaussCore_dense (d := 6)) qedMomCont_inner_symmetric qedMomCont_inner_symmetric
    qedFullParityL2.toContinuousLinearMap qedFullParityL2_mem_core
    qedFullParityL2_intertwines x

set_option maxHeartbeats 1000000 in
-- density extension of the involutive coordinate map needs extra beats
theorem qedFullParityL2_involutive (ψ : L2d 6) :
    qedFullParityL2 (qedFullParityL2 ψ) = ψ := by
  have heq : (fun v : L2d 6 => qedFullParityL2 (qedFullParityL2 v)) = fun v => v := by
    apply Continuous.ext_on (polyGaussCore_dense (d := 6))
    · fun_prop
    · fun_prop
    · intro v hv
      let w : polyGaussCore (d := 6) := ⟨v, hv⟩
      change qedFullParityL2 (qedFullParityL2 (w : L2d 6)) = (w : L2d 6)
      rw [qedFullParityL2_extends, qedFullParityL2_extends (coreRot qedFullParityMatrix w)]
      exact congrArg (fun z : polyGaussCore (d := 6) => (z : L2d 6))
        (coreRot_involutive qedFullParityMatrix_mul_self w)
  exact congrFun heq ψ

/-- Spatial rotation as a linear isometry equivalence of `L²(ℝ⁶)`. -/
noncomputable def qedFullParityEquiv : L2d 6 ≃ₗᵢ[ℂ] L2d 6 where
  toFun := qedFullParityL2
  invFun := qedFullParityL2
  map_add' := qedFullParityL2.map_add
  map_smul' := qedFullParityL2.map_smul
  norm_map' := qedFullParityL2.norm_map
  left_inv := qedFullParityL2_involutive
  right_inv := qedFullParityL2_involutive

set_option maxHeartbeats 2000000 in
-- the conjugated Stone-flow uniqueness and closed-domain chase need extra beats
theorem qedFullParityInnerFlow_comm (t : ℝ) :
    qedFullParityL2.toContinuousLinearMap.comp (qedMomContInnerStoneFlow t) =
      (qedMomContInnerStoneFlow t).comp qedFullParityL2.toContinuousLinearMap := by
  let P := qedFullParityL2.toContinuousLinearMap
  have hPP : P.comp P = 1 :=
    ContinuousLinearMap.ext fun x => qedFullParityL2_involutive x
  have hflow : IsStoneFlow qedMomContInnerFriedrichsUSA qedMomContInnerStoneFlow := by
    simpa only [qedMomContInnerStoneFlow] using isStoneFlow_stoneU qedMomContInnerFriedrichsUSA
  have hext₁ : IsSelfAdjointExtension qedMomContModel.innerHam
      qedMomContInnerFriedrichsUSA.op := by
    simpa only [qedMomContInnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op,
      qedMomContPosSymOp] using
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
          qedMomContPosSymOp_dense)
  let U : ℝ → L2d 6 →L[ℂ] L2d 6 := fun s => P.comp ((qedMomContInnerStoneFlow s).comp P)
  have hU_eq : ∀ s, U s = qedMomContInnerFriedrichsUSA.stoneU s := by
    refine eq_stoneU_of_dense_core (T := qedMomContInnerFriedrichsUSA)
      (D := polyGaussCore (d := 6)) (polyGaussCore_dense (d := 6)) ?_ ?_
    · change P * (qedMomContInnerStoneFlow 0 * P) = 1
      rw [show qedMomContInnerStoneFlow 0 = 1 from hflow.1]
      simpa [ContinuousLinearMap.mul_def] using hPP
    · intro x s
      let Px : polyGaussCore (d := 6) := coreRot qedFullParityMatrix x
      have hPx_coe : (Px : L2d 6) = P (x : L2d 6) := by
        change (coreRot qedFullParityMatrix x : L2d 6) = qedFullParityL2 (x : L2d 6)
        exact (qedFullParityL2_extends x).symm
      obtain ⟨hPx_dom, _⟩ := hext₁.1 Px
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Px : L2d 6) hPx_dom s
      have hU_val : U s (x : L2d 6) = P (qedMomContInnerStoneFlow s (Px : L2d 6)) := by
        simp only [U, ContinuousLinearMap.comp_apply, hPx_coe]
      let clExtSelf : IsSelfAdjointExtension qedMomContModel.innerHam
          (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric) :=
        ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
          clExt_symmetricOn _ _ _,
          clExt_selfAdjointCriterion _ _ _ qedMomCont_inner_esa⟩
      obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa
        qedMomCont_inner_esa hext₁ clExtSelf
      have hut_cl : qedMomContInnerStoneFlow s (Px : L2d 6) ∈
          clDom qedMomContModel.innerHam := hdom ▸ h_ut
      have hder_cl : clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩ =
          qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩ := by
        have := hval (qedMomContInnerStoneFlow s (Px : L2d 6)) h_ut hut_cl
        simpa using this.symm
      have hPU_cl : P (qedMomContInnerStoneFlow s (Px : L2d 6)) ∈
          clDom qedMomContModel.innerHam :=
        qedFullParityL2_mem_clDom hut_cl
      have hPU_dom : U s (x : L2d 6) ∈ qedMomContInnerFriedrichsUSA.domain := by
        rw [hdom]
        rw [hU_val]
        exact hPU_cl
      have hval_ut : qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩ =
          clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩ := hder_cl.symm
      have hval_PU : qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩ =
          clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
            qedMomCont_inner_symmetric
            ⟨P (qedMomContInnerStoneFlow s (Px : L2d 6)), hPU_cl⟩ := by
        have hmem : U s (x : L2d 6) ∈ clDom qedMomContModel.innerHam := by
          rw [hU_val]
          exact hPU_cl
        have := hval (U s (x : L2d 6)) hPU_dom hmem
        simpa [hU_val] using this
      have hcomm := qedFullParityL2_clExt
        ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩
      have hop_P : P ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩) =
          (-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩ := by
        rw [map_smul, hval_ut, hval_PU]
        have hcomm' : P (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
              qedMomCont_inner_symmetric
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), hut_cl⟩) =
            clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
              qedMomCont_inner_symmetric
              ⟨P (qedMomContInnerStoneFlow s (Px : L2d 6)), hPU_cl⟩ := by
          simpa [P] using hcomm.symm
        exact congrArg ((-Complex.I) • ·) hcomm'
      have hU_der : HasDerivAt (fun r : ℝ => U r (x : L2d 6))
          ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
            ⟨U s (x : L2d 6), hPU_dom⟩) s := by
        have h1 : HasDerivAt (fun r : ℝ => qedMomContInnerStoneFlow r (Px : L2d 6))
            ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩) s := hder
        have h2 : HasDerivAt (fun r : ℝ => P (qedMomContInnerStoneFlow r (Px : L2d 6)))
            (P ((-Complex.I) • qedMomContInnerFriedrichsUSA.op
              ⟨qedMomContInnerStoneFlow s (Px : L2d 6), h_ut⟩)) s :=
          (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [hop_P] at h2
        simpa [U, hPx_coe, hU_val] using h2
      exact ⟨hPU_dom, hU_der⟩
  have heq : U t = qedMomContInnerStoneFlow t :=
    (hU_eq t).trans (by rfl : qedMomContInnerFriedrichsUSA.stoneU t =
      qedMomContInnerStoneFlow t)
  change P * qedMomContInnerStoneFlow t = qedMomContInnerStoneFlow t * P
  calc P * qedMomContInnerStoneFlow t
      = (P * qedMomContInnerStoneFlow t) * 1 := (mul_one _).symm
    _ = (P * qedMomContInnerStoneFlow t) * (P * P) := by
        rw [show P * P = 1 from hPP]
    _ = U t * P := by
        simp only [U, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = qedMomContInnerStoneFlow t * P := by rw [heq]


theorem qedFullParityL2_eq_qedParityU :
    qedFullParityL2.toContinuousLinearMap = qedParityU := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hrot : ∀ x : Vd 6, (rotIso qedFullParityMatrix_orth x : Vd 6) = qedNegMap x := by
    intro x
    refine PiLp.ext fun i => ?_
    change rotLin qedFullParityMatrix x i = -x.ofLp i
    rw [rotLin_apply]
    simp only [qedFullParityMatrix, Matrix.diagonal_apply, qedFullParitySign]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  filter_upwards [qedParityU_coeFn f,
    Lp.coeFn_compMeasurePreserving f (rotIso qedFullParityMatrix_orth).measurePreserving]
    with x h1 h2
  have hcoeff : ((qedFullParityL2.toContinuousLinearMap f : L2d 6) : Vd 6 → ℂ) x =
      (f : Vd 6 → ℂ) (rotIso qedFullParityMatrix_orth x) := h2
  rw [hcoeff, h1]
  exact congrArg (f : Vd 6 → ℂ) (hrot x)

private theorem qedParityU_innerFlow_comm (t : ℝ) :
    qedParityU.comp (qedMomContInnerStoneFlow t) =
      (qedMomContInnerStoneFlow t).comp qedParityU := by
  rw [← qedFullParityL2_eq_qedParityU]
  exact qedFullParityInnerFlow_comm t

/-- **Field-space parity commutes with the inner QED energy PVM.** -/
theorem qedParityEquiv_comm_qedInnerPvm {E : Set ℝ} (hE : MeasurableSet E) :
    qedParityEquiv.toLinearIsometry.toContinuousLinearMap.comp (qedInnerPvm.p E) =
      (qedInnerPvm.p E).comp qedParityEquiv.toLinearIsometry.toContinuousLinearMap := by
  refine qedInnerPvm_comm_of_comm_stoneFlow qedParityEquiv ?_ hE
  intro t
  change qedParityU.comp (qedMomContInnerStoneFlow t) =
    (qedMomContInnerStoneFlow t).comp qedParityU
  exact qedParityU_innerFlow_comm t

/-- The outer bosonic lift `Γ(qedParityU)`. -/
noncomputable def qedOuterParity :
    hbosonicFock (L2dSpace 6) →L[ℂ] hbosonicFock (L2dSpace 6) :=
  gammaBosonicCompleteCLM (L2dSpace 6) qedParityU norm_qedParityU

private theorem qedOuterParity_involutive (x : hbosonicFock (L2dSpace 6)) :
    qedOuterParity (qedOuterParity x) = x := by
  have h1 : ∀ y : L2d 6, ‖(qedParityU.comp qedParityU) y‖ = ‖y‖ :=
    fun y => by simp [qedParityU_involutive]
  have hcomp := (qedGammaBosonicCompleteCLM_comp (L2dSpace 6)
    qedParityU qedParityU norm_qedParityU norm_qedParityU h1).symm
  have hid : qedParityU.comp qedParityU = 1 :=
    ContinuousLinearMap.ext fun y => qedParityU_involutive y
  have hdone : qedOuterParity.comp qedOuterParity = 1 := by
    rw [qedOuterParity, hcomp]
    exact (qedGammaBosonicCompleteCLM_congr (Hs := L2dSpace 6) hid).trans
      (gammaBosonicCompleteCLM_one (L2dSpace 6))
  exact congrArg (fun L : hbosonicFock (L2dSpace 6) →L[ℂ]
    hbosonicFock (L2dSpace 6) => L x) hdone

/-- The outer full field parity as an isometry equivalence. -/
noncomputable def qedOuterParityEquiv :
    hbosonicFock (L2dSpace 6) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 6) :=
  qedInvolutiveEquivOfIsom qedOuterParity
    (fun x => norm_qedGammaBosonicCompleteCLM qedParityU norm_qedParityU x)
    qedOuterParity_involutive

/-- Outer field parity commutes with the outer Stone flow. -/
theorem qedOuterParity_comm_qedOuterStoneFlow (t : ℝ) :
    qedOuterParity.comp (qedMomContOuterStoneFlow t) =
      (qedMomContOuterStoneFlow t).comp qedOuterParity :=
  qedOuterStoneFlow_comm_of_inner qedParityU norm_qedParityU
    (fun s => qedParityU_innerFlow_comm s) t

/-- **Outer field parity commutes with the outer QED energy PVM.** -/
theorem qedOuterParityEquiv_comm_qedOuterPvm {E : Set ℝ} (hE : MeasurableSet E) :
    qedOuterParityEquiv.toLinearIsometry.toContinuousLinearMap.comp
        (qedOuterPvm.p E) =
      (qedOuterPvm.p E).comp
        qedOuterParityEquiv.toLinearIsometry.toContinuousLinearMap :=
  qedOuterPvm_comm_of_comm_stoneFlow qedOuterParityEquiv
    (fun t => qedOuterParity_comm_qedOuterStoneFlow t) hE

/-! ## Longitudinal and transverse field configurations -/

/-- The longitudinal (parallel-to-momentum) field configuration `A = t • k`. -/
def qedLongitudinalPoint (k : Fin 3 → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  qedPointOf k (fun j => t * k j)

theorem qedEvalR_potential_eq_zero_of_longitudinal (k : Fin 3 → ℝ) (t : ℝ) :
    qedEvalR qedPotentialOf (qedLongitudinalPoint k t) = 0 := by
  rw [qedEvalR_potential]
  unfold qedLongitudinalPoint
  have hzero : ∀ i : Fin 3,
      qedEvalR (qedCrossForm i) (qedPointOf k (fun j => t * k j)) = 0 := by
    intro i
    fin_cases i <;>
      simp only [qedEvalR_crossForm_point, Fin.sum_univ_three, levi] <;> norm_num <;> ring
  simp [hzero]

/-- A longitudinal configuration has zero magnetic potential; this is the
classical gauge zero-mode direction. -/
theorem qedLongitudinal_zero_mode (k : Fin 3 → ℝ) (t : ℝ) :
    qedEvalR qedPotentialOf (qedLongitudinalPoint k t) = 0 :=
  qedEvalR_potential_eq_zero_of_longitudinal k t


private lemma qed_coord_hyperplane_volume_zero :
    (volume : Measure (Vd 3)) {k : Vd 3 | k 1 = 0} = 0 := by
  let f : Vd 3 →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 1
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  have hker : LinearMap.ker f = {k : Vd 3 | k 1 = 0} := by
    ext k; rfl
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro hf
    have h0 : f = 0 := LinearMap.ker_eq_top.mp hf
    have hv := LinearMap.ext_iff.mp h0 (EuclideanSpace.single 1 (1 : ℝ))
    simp [f] at hv
  rw [← hker]
  exact Measure.addHaar_submodule volume _ hne

private lemma qed_slice_volume_zero {k : Vd 3} (hk1 : k 1 ≠ 0 ∨ k 2 ≠ 0) :
    (volume : Measure (Vd 3)) {A : Vd 3 | k 1 * A 2 - k 2 * A 1 = 0} = 0 := by
  let f : Vd 3 →ₗ[ℝ] ℝ :=
    { toFun := fun A => k 1 * A 2 - k 2 * A 1
      map_add' := by intro A B; simp; ring
      map_smul' := by intro c A; simp; ring }
  have hker : LinearMap.ker f = {A : Vd 3 | k 1 * A 2 - k 2 * A 1 = 0} := by
    ext A; simp [f]
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro hf
    have h0 : f = 0 := LinearMap.ker_eq_top.mp hf
    rcases hk1 with hk1 | hk2
    · have hv := congrArg (fun g : Vd 3 →ₗ[ℝ] ℝ => g (EuclideanSpace.single 2 (1 : ℝ))) h0
      simp [f] at hv
      exact hk1 hv
    · have hv := congrArg (fun g : Vd 3 →ₗ[ℝ] ℝ => g (EuclideanSpace.single 1 (1 : ℝ))) h0
      simp [f] at hv
      exact hk2 (by linarith)
  rw [← hker]
  exact Measure.addHaar_submodule volume _ hne

private lemma qed_cross_zero_prod_volume_zero :
    ((volume : Measure (Vd 3)).prod volume)
      {p : Vd 3 × Vd 3 | p.1 1 * p.2 2 - p.1 2 * p.2 1 = 0} = 0 := by
  let S : Set (Vd 3 × Vd 3) := {p | p.1 1 * p.2 2 - p.1 2 * p.2 1 = 0}
  have hS : MeasurableSet S := by
    have h1 : Continuous fun p : Vd 3 × Vd 3 => p.1 1 := by
      change Continuous fun p : Vd 3 × Vd 3 => (p.1 : Fin 3 → ℝ) 1; fun_prop
    have h2 : Continuous fun p : Vd 3 × Vd 3 => p.2 2 := by
      change Continuous fun p : Vd 3 × Vd 3 => (p.2 : Fin 3 → ℝ) 2; fun_prop
    have h3 : Continuous fun p : Vd 3 × Vd 3 => p.1 2 := by
      change Continuous fun p : Vd 3 × Vd 3 => (p.1 : Fin 3 → ℝ) 2; fun_prop
    have h4 : Continuous fun p : Vd 3 × Vd 3 => p.2 1 := by
      change Continuous fun p : Vd 3 × Vd 3 => (p.2 : Fin 3 → ℝ) 1; fun_prop
    exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  refine Measure.measure_prod_null_of_ae_null hS ?_
  have hN : (volume : Measure (Vd 3)) {k : Vd 3 | ¬ (k 1 ≠ 0 ∨ k 2 ≠ 0)} = 0 := by
    have hsub : {k : Vd 3 | ¬ (k 1 ≠ 0 ∨ k 2 ≠ 0)}
        ⊆ {k : Vd 3 | k 1 = 0} := by
      intro k hk; push_neg at hk; exact hk.1
    exact measure_mono_null hsub qed_coord_hyperplane_volume_zero
  have hae : ∀ᵐ k ∂(volume : Measure (Vd 3)), k 1 ≠ 0 ∨ k 2 ≠ 0 := by
    apply ae_iff.mpr
    simpa using hN
  filter_upwards [hae] with k hk
  change (volume : Measure (Vd 3)) {A : Vd 3 | k 1 * A 2 - k 2 * A 1 = 0} = 0
  exact qed_slice_volume_zero hk

private def qedBlockMap (y : Vd 6) : Vd 3 × Vd 3 :=
  MeasurableEquiv.finTwoArrow (blockSplit 2 3 y)

private def qedBlockJoin (p : Vd 3 × Vd 3) : Vd 6 :=
  blockJoin 2 3 (MeasurableEquiv.finTwoArrow.symm p)

private lemma qedBlockJoin_qedBlockMap (y : Vd 6) :
    qedBlockJoin (qedBlockMap y) = y := by
  unfold qedBlockMap qedBlockJoin
  rw [MeasurableEquiv.symm_apply_apply, blockJoin_blockSplit]

private lemma qedBlockMap_measurePreserving :
    MeasurePreserving qedBlockMap (volume : Measure (Vd 6))
      ((volume : Measure (Vd 3)).prod (volume : Measure (Vd 3))) := by
  have h := (measurePreserving_finTwoArrow (volume : Measure (Vd 3))).comp
    (measurePreserving_blockSplit 2 3)
  simpa [qedBlockMap] using h

private lemma qed_crossForm_zero_join_formula (p : Vd 3 × Vd 3) :
    polyW (qedCrossForm 0) (qedBlockJoin p)
      = p.1 1 * p.2 2 - p.1 2 * p.2 1 := by
  unfold polyW qedCrossForm qedBlockJoin
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_C_mul,
    qedKCoord, qedACoord, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  simp [Fin.sum_univ_three, levi, blockJoin, finProdFinEquiv, MeasurableEquiv.finTwoArrow,
    Fin.divNat, Fin.modNat]
  norm_num
  ring

private lemma qedCrossForm_zero_volume :
    (volume : Measure (Vd 6)) {y : Vd 6 | polyW (qedCrossForm 0) y = 0} = 0 := by
  let S : Set (Vd 3 × Vd 3) := {p | p.1 1 * p.2 2 - p.1 2 * p.2 1 = 0}
  have hpre : qedBlockMap ⁻¹' S = {y : Vd 6 | polyW (qedCrossForm 0) y = 0} := by
    ext y
    constructor
    · intro hy
      change (qedBlockMap y) ∈ S at hy
      change polyW (qedCrossForm 0) y = 0
      rw [← qedBlockJoin_qedBlockMap y, qed_crossForm_zero_join_formula]
      exact hy
    · intro hy
      change (qedBlockMap y) ∈ S
      have hf := qed_crossForm_zero_join_formula (qedBlockMap y)
      rw [qedBlockJoin_qedBlockMap y] at hf
      change polyW (qedCrossForm 0) y = 0 at hy
      exact hf.symm.trans hy
  rw [← hpre]
  exact qedBlockMap_measurePreserving.preimage_null qed_cross_zero_prod_volume_zero

set_option maxHeartbeats 2000000 in
-- graph closure sequence extraction needs extra elaboration beats
private lemma qedB0_norm_sq_tendsto_zero_of_quadForm_tendsto_zero
    (v : ℕ → polyGaussCore (d := 6))
    (hq : Tendsto (fun n => quadForm qedMomContModel.innerHam (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n) : L2d 6)‖ ^ 2)
      atTop (𝓝 0) := by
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
  have hform_n : ∀ n, quadForm qedMomContModel.innerHam (v n) =
      (1 / 2) * (∑ m : Fin 3,
          ‖(((coreRepPoly 6).op (momOp (qedACoord m)) (v n)) : L2d 6)‖ ^ 2)
        + (1 / 2) * (∑ i : Fin 3,
          ‖(((coreRepPoly 6).op (mulOp (qedCrossForm i)) (v n)) : L2d 6)‖ ^ 2) := by
    intro n
    rw [hinner, weylOpDom_quadForm hpi_sym hB_sym]
  let B0 : ℕ → L2d 6 := fun n =>
    ((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n) : L2d 6)
  have hle : ∀ n, (1 / 2 : ℝ) * ‖B0 n‖ ^ 2 ≤
      quadForm qedMomContModel.innerHam (v n) := by
    intro n
    have hterm : ‖B0 n‖ ^ 2 ≤
        (∑ i : Fin 3,
          ‖(((coreRepPoly 6).op (mulOp (qedCrossForm i)) (v n)) : L2d 6)‖ ^ 2) :=
      Finset.single_le_sum
        (fun i _ => sq_nonneg ‖(((coreRepPoly 6).op (mulOp (qedCrossForm i)) (v n)) : L2d 6)‖)
        (Finset.mem_univ (0 : Fin 3))
    rw [hform_n]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (∑ m : Fin 3,
        ‖(((coreRepPoly 6).op (momOp (qedACoord m)) (v n)) : L2d 6)‖ ^ 2) := by positivity
    nlinarith
  have hhalf : Tendsto (fun n => (1 / 2 : ℝ) * ‖B0 n‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq ?_ ?_
    · intro n; positivity
    · intro n; exact hle n
  have hfull : Tendsto (fun n => (2 : ℝ) * ((1 / 2 : ℝ) * ‖B0 n‖ ^ 2)) atTop (𝓝 ((2 : ℝ) * 0)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul hhalf
  simpa [B0] using hfull

set_option maxHeartbeats 2000000 in
-- graph closure and a.e. subsequence extraction need extra elaboration beats
private theorem qedMomContInner_kernel_trivial
    (η : qedMomContInnerFriedrichsUSA.domain)
    (hηT : qedMomContInnerFriedrichsUSA.op η = 0) :
    ((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) = 0 := by
  let T := qedMomContInnerFriedrichsUSA
  have hpos := friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
    qedMomContPosSymOp_dense
  have hext : IsSelfAdjointExtension qedMomContModel.innerHam T.op := by
    simpa only [T, qedMomContInnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op,
      qedMomContPosSymOp] using isSelfAdjointExtension_of_positive hpos
  let clSelf : IsSelfAdjointExtension qedMomContModel.innerHam
      (clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
        qedMomCont_inner_symmetric) :=
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ qedMomCont_inner_esa⟩
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa qedMomCont_inner_esa hext clSelf
  have hηcl : ((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) ∈
      clDom qedMomContModel.innerHam := hdom ▸ η.2
  have hηclExt : clExt qedMomContModel.innerHam (polyGaussCore_dense (d := 6))
      qedMomCont_inner_symmetric
      ⟨((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), hηcl⟩ = 0 := by
    have h := hval ((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) η.2 hηcl
    have hηT' : T.op ⟨((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), η.2⟩ = 0 := hηT
    rw [hηT'] at h
    exact h.symm
  have hmem : (((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), (0 : L2d 6)) ∈
      clGraph qedMomContModel.innerHam := by
    have hspec := clFun_spec qedMomContModel.innerHam
      ⟨((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), hηcl⟩
    have hfun : clFun qedMomContModel.innerHam
        ⟨((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), hηcl⟩ = 0 := by
      simpa [clExt] using hηclExt
    simpa [hfun] using hspec
  obtain ⟨z, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.1 hmem
  have hz_op : ∀ n, z n ∈ opGraph qedMomContModel.innerHam := hz_mem
  choose v hv using fun n => LinearMap.mem_range.mp (hz_op n)
  have hz_pair : Tendsto (fun n => (((v n : polyGaussCore (d := 6)) : L2d 6),
      qedMomContModel.innerHam (v n))) atTop
      (𝓝 (((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), (0 : L2d 6))) := by
    refine hz_tend.congr' ?_
    filter_upwards with n
    exact (hv n).symm
  have hlim_v : Tendsto (fun n => ((v n : polyGaussCore (d := 6)) : L2d 6)) atTop
      (𝓝 ((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6)) :=
    (continuous_fst.tendsto
      (((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), (0 : L2d 6))).comp hz_pair
  have hlim_H : Tendsto (fun n => qedMomContModel.innerHam (v n)) atTop (𝓝 (0 : L2d 6)) :=
    (continuous_snd.tendsto
      (((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6), (0 : L2d 6))).comp hz_pair
  have hinner_tend : Tendsto
      (fun n => inner ℂ (((v n : polyGaussCore (d := 6)) : L2d 6))
        (qedMomContModel.innerHam (v n))) atTop
      (𝓝 (inner ℂ (((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6)) (0 : L2d 6))) :=
    hlim_v.inner hlim_H
  have hquad_tend : Tendsto (fun n => quadForm qedMomContModel.innerHam (v n))
      atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.continuousAt.tendsto.comp hinner_tend)
    simpa [quadForm] using hre
  have hBnorm := qedB0_norm_sq_tendsto_zero_of_quadForm_tendsto_zero v hquad_tend
  have hBnorm_sqrt : Tendsto
      (fun n => ‖(((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n)) : L2d 6)‖)
      atTop (𝓝 0) := by
    have hsqrt : Tendsto
        (fun n => Real.sqrt (‖(((coreRepPoly 6).op (mulOp (qedCrossForm 0))
          (v n)) : L2d 6)‖ ^ 2)) atTop (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hBnorm
      simpa [Function.comp_def, Real.sqrt_zero] using h
    refine hsqrt.congr' (Eventually.of_forall fun n => ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hlim_B : Tendsto
      (fun n => (((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n)) : L2d 6))
      atTop (𝓝 (0 : L2d 6)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hBnorm_sqrt
  have htin_v : TendstoInMeasure (volume : Measure (Vd 6))
      (fun n => (((v n : polyGaussCore (d := 6)) : L2d 6) : Vd 6 → ℂ)) atTop
      ((((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) : Vd 6 → ℂ)) :=
    tendstoInMeasure_of_tendsto_Lp hlim_v
  have htin_B : TendstoInMeasure (volume : Measure (Vd 6))
      (fun n => ((((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n)) : L2d 6) :
        Vd 6 → ℂ)) atTop
      (((0 : L2d 6) : Vd 6 → ℂ)) :=
    tendstoInMeasure_of_tendsto_Lp hlim_B
  obtain ⟨ns_v, hns_v_mono, hns_v_ae⟩ := htin_v.exists_seq_tendsto_ae
  have htin_B_sub : TendstoInMeasure (volume : Measure (Vd 6))
      (fun i => ((((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v (ns_v i))) : L2d 6) :
        Vd 6 → ℂ)) atTop
      (((0 : L2d 6) : Vd 6 → ℂ)) :=
    htin_B.comp hns_v_mono.tendsto_atTop
  obtain ⟨ns_B, hns_B_mono, hns_B_ae⟩ := htin_B_sub.exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun i => ns_v (ns_B i)
  have hns_mono : StrictMono ns := hns_v_mono.comp hns_B_mono
  have hns_v_ae' : ∀ᵐ x ∂(volume : Measure (Vd 6)),
      Tendsto (fun i => (((v (ns i) : polyGaussCore (d := 6)) : L2d 6) : Vd 6 → ℂ) x)
        atTop (𝓝 ((((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) : Vd 6 → ℂ) x)) := by
    filter_upwards [hns_v_ae] with x hx
    simpa [ns] using hx.comp hns_B_mono.tendsto_atTop
  have hB0_zero_ae : ∀ᵐ x ∂(volume : Measure (Vd 6)),
      Tendsto (fun i => (((((coreRepPoly 6).op (mulOp (qedCrossForm 0))
        (v (ns i))) : L2d 6) : Vd 6 → ℂ) x)) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards [hns_B_ae] with x hx
    simpa [ns] using hx
  have hrel_all : ∀ᵐ y ∂(volume : Measure (Vd 6)), ∀ n,
      (((((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n)) : L2d 6) : Vd 6 → ℂ) y)
        = ((polyW (qedCrossForm 0) y : ℝ) : ℂ) *
          ((((v n : polyGaussCore (d := 6)) : L2d 6) : Vd 6 → ℂ) y) := by
    rw [ae_all_iff]
    intro n
    let p : MvPolynomial (Fin 6) ℂ := (coreRepPoly 6).equiv.symm (v n)
    have hvp : (((v n : polyGaussCore (d := 6)) : L2d 6)) = pgLp p :=
      CoreRep.coe_symm (coreRepPoly 6) (v n)
    have hBp : (((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n)) : L2d 6)
        = pgLp (qedCrossForm 0 * p) := by
      rw [CoreRep.coe_op, mulOp_apply]
    filter_upwards [pgLp_coeFn (qedCrossForm 0 * p), pgLp_coeFn p] with y hB hV
    have hB' : ((((coreRepPoly 6).op (mulOp (qedCrossForm 0)) (v n)) : L2d 6) :
        Vd 6 → ℂ) y = pgFun (qedCrossForm 0 * p) y := by
      rw [hBp]
      exact hB
    have hV' : ((((v n : polyGaussCore (d := 6)) : L2d 6) : Vd 6 → ℂ) y)
        = pgFun p y := by
      rw [hvp]
      exact hV
    rw [hB', pgFun_mul_polyW (qedRealCoeff_crossForm 0), hV']
  have hq_nz_ae : ∀ᵐ y ∂(volume : Measure (Vd 6)),
      polyW (qedCrossForm 0) y ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using qedCrossForm_zero_volume
  have hη_zero_ae : ((((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) : Vd 6 → ℂ))
      =ᵐ[volume] (0 : Vd 6 → ℂ) := by
    filter_upwards [hns_v_ae', hB0_zero_ae, hrel_all, hq_nz_ae] with y hv hB hrel hq
    have hmul : Tendsto
        (fun i => ((polyW (qedCrossForm 0) y : ℝ) : ℂ) *
          ((((v (ns i) : polyGaussCore (d := 6)) : L2d 6) : Vd 6 → ℂ) y))
        atTop (𝓝 (((polyW (qedCrossForm 0) y : ℝ) : ℂ) *
          ((((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) : Vd 6 → ℂ) y))) :=
      (tendsto_const_nhds (x := ((polyW (qedCrossForm 0) y : ℝ) : ℂ))).mul hv
    have hB' : Tendsto
        (fun i => ((polyW (qedCrossForm 0) y : ℝ) : ℂ) *
          ((((v (ns i) : polyGaussCore (d := 6)) : L2d 6) : Vd 6 → ℂ) y))
        atTop (𝓝 (0 : ℂ)) := by
      refine hB.congr' ?_
      filter_upwards with i
      exact hrel (ns i)
    have hprod0 : ((polyW (qedCrossForm 0) y : ℝ) : ℂ) *
        ((((η : qedMomContInnerFriedrichsUSA.domain) : L2d 6) : Vd 6 → ℂ) y) = 0 :=
      tendsto_nhds_unique hmul hB'
    rcases mul_eq_zero.mp hprod0 with hc | hηy
    · have hcq : ((polyW (qedCrossForm 0) y : ℝ) : ℂ) = 0 := hc
      exact absurd (Complex.ofReal_eq_zero.mp hcq) hq
    · exact hηy
  exact Lp.ext (hη_zero_ae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Vd 6))).symm)

private lemma qedInnerCayley_add_one_eq_zero {z : L2d 6}
    (hz : qedInnerCayleyCLM z + z = 0) : z = 0 := by
  let T := qedMomContInnerFriedrichsUSA
  have hsym : cfcHom qedInnerCayley_isStarNormal (opSymbol T) z
      = T.op (T.res (-1) z) := by
    simpa only [qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using
      cfcHom_opSymbol T z
  have hsym2 : cfcHom qedInnerCayley_isStarNormal (opSymbol T) z
      = (2 : ℂ)⁻¹ • (z + qedInnerCayleyCLM z) := by
    have h := congrArg (fun L : L2d 6 →L[ℂ] L2d 6 => L z) (cfcHom_opSymbol_eq T)
    simpa only [qedInnerCayleyCLM, qedInnerCayley_isStarNormal,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply] using h
  have hzero : z + qedInnerCayleyCLM z = 0 := by
    simpa [add_comm] using hz
  have hop0 : T.op (T.res (-1) z) = 0 := by
    have hc : cfcHom qedInnerCayley_isStarNormal (opSymbol T) z = 0 := by
      rw [hsym2, hzero, smul_zero]
    rw [hsym] at hc
    exact hc
  have hy0 : ((T.res (-1) z : T.domain) : L2d 6) = 0 :=
    qedMomContInner_kernel_trivial (T.res (-1) z) hop0
  have hshift : T.shift (-1) (T.res (-1) z) = z :=
    T.shift_res (by norm_num : (-1 : ℝ) ≠ 0) z
  have hy0' : T.res (-1) z = 0 := Subtype.ext hy0
  rw [hy0', map_zero] at hshift
  exact hshift.symm

private lemma qedInnerCayley_add_one_injective :
    Function.Injective (fun x : L2d 6 => qedInnerCayleyCLM x + x) := by
  intro x y hxy
  have hzero : qedInnerCayleyCLM (x - y) + (x - y) = 0 := by
    have hsub : (qedInnerCayleyCLM x + x) - (qedInnerCayleyCLM y + y) = 0 :=
      sub_eq_zero.mpr hxy
    calc qedInnerCayleyCLM (x - y) + (x - y)
        = (qedInnerCayleyCLM x + x) - (qedInnerCayleyCLM y + y) := by
          rw [map_sub]
          abel
      _ = 0 := hsub
  exact sub_eq_zero.mp (qedInnerCayley_add_one_eq_zero hzero)

private theorem qedCayleyInv_eq_of_norm_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz1 : z ≠ 1) :
    z = (((cayleyInv z).re : ℂ) - Complex.I) / (((cayleyInv z).re : ℂ) + Complex.I) := by
  have hz_im : (cayleyInv z).im = 0 := cayleyInv_im_eq_zero hnorm hz1
  have hz_eq : z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    unfold cayleyInv at hne ⊢
    field_simp [hne]
    ring
  have hc : cayleyInv z = ((cayleyInv z).re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  calc z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := hz_eq
    _ = (((cayleyInv z).re : ℂ) - Complex.I) /
        (((cayleyInv z).re : ℂ) + Complex.I) := by conv_lhs => rw [hc]

private lemma qedMomContInner_quadForm_nonneg
    (y : qedMomContInnerFriedrichsUSA.domain) :
    0 ≤ quadForm qedMomContInnerFriedrichsUSA.op y := by
  have hpos := friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
    qedMomContPosSymOp_dense
  simpa only [qedMomContInnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op,
    qedMomContPosSymOp] using hpos.2.2.1 y

set_option maxHeartbeats 1000000 in
-- coercivity estimate unfolds the one-particle quadratic form
private lemma qedMomContInner_coercive_neg {lam : ℝ} (hlam : lam < 0) :
    ∀ y : qedMomContInnerFriedrichsUSA.domain,
      (-lam) * ‖(y : L2d 6)‖ ≤
        ‖qedMomContInnerFriedrichsUSA.op y - (lam : ℂ) • (y : L2d 6)‖ := by
  intro y
  have hfloor := qedMomContInner_quadForm_nonneg y
  have hquad : quadForm qedMomContInnerFriedrichsUSA.op y =
      (⟪(y : L2d 6), qedMomContInnerFriedrichsUSA.op y⟫_ℂ).re := rfl
  rw [hquad] at hfloor
  have hre_sub : (-lam) * ‖(y : L2d 6)‖ ^ 2 ≤
      (⟪(y : L2d 6), qedMomContInnerFriedrichsUSA.op y -
        (lam : ℂ) • (y : L2d 6)⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (⟪(y : L2d 6), (y : L2d 6)⟫_ℂ).re = ‖(y : L2d 6)‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) _]
    nlinarith
  have hcs : (⟪(y : L2d 6), qedMomContInnerFriedrichsUSA.op y -
        (lam : ℂ) • (y : L2d 6)⟫_ℂ).re ≤
      ‖(y : L2d 6)‖ *
        ‖qedMomContInnerFriedrichsUSA.op y - (lam : ℂ) • (y : L2d 6)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy0 : ‖(y : L2d 6)‖ = 0
  · simp [hy0]
  · have hypos : 0 < ‖(y : L2d 6)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have hnegpos : 0 < -lam := neg_pos.mpr hlam
    nlinarith


private lemma qedInnerPvm_preimage_measure_zero
    {E : Set ℝ} (hE : MeasurableSet E)
    (hP : qedInnerPvm.p E = 0) (ξ : L2d 6) :
    spectralMeasure qedInnerCayleyCLM qedInnerCayley_isStarNormal ξ
      (qedInnerEnergy ⁻¹' E) = 0 := by
  have hm : pvmMeasure qedInnerPvm ξ E = 0 := by
    rw [pvmMeasure_eq_zero_iff qedInnerPvm ξ hE]
    exact congrArg (fun L : L2d 6 →L[ℂ] L2d 6 => L ξ) hP
  rw [pvmMeasure_qedInnerPvm,
    Measure.map_apply measurable_qedInnerEnergy hE] at hm
  exact hm

set_option maxHeartbeats 1000000 in
-- the Cayley spectral measure singleton estimate unfolds coercivity and functions
private theorem qedInnerPvm_Iio_zero_eq_zero :
    qedInnerPvm.p (Set.Iio 0) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (qedInnerPvm.p (Set.Iio 0)) ξ = 0
  rw [← pvmMeasure_eq_zero_iff qedInnerPvm ξ measurableSet_Iio,
    pvmMeasure_qedInnerPvm, Measure.map_apply measurable_qedInnerEnergy measurableSet_Iio]
  have hsub : qedInnerEnergy ⁻¹' Set.Iio 0 ⊆
      {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hz1' : (z : ℂ) ≠ 1 := by simpa using hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [qedInnerCayleyCLM] using
        cayley_spectrum_norm qedMomContInnerFriedrichsUSA z
    have hlam0 : qedInnerEnergy z < 0 := hz
    have hcoer := qedMomContInner_coercive_neg (lam := qedInnerEnergy z) hlam0
    have hc : 0 < -qedInnerEnergy z := neg_pos.mpr hlam0
    have hnot := not_mem_spectrum_cayley_of_coercive qedMomContInnerFriedrichsUSA
      (qedInnerEnergy z) (-qedInnerEnergy z) hc (fun x => by
        simpa using hcoer x)
    have hz_eq := qedCayleyInv_eq_of_norm_one hnorm (by simpa using hz1')
    have hz_eq' : (z : ℂ) = (((qedInnerEnergy z : ℂ) - Complex.I) /
        ((qedInnerEnergy z : ℂ) + Complex.I)) := by
      simpa only [qedInnerEnergy] using hz_eq
    exact hnot (by simpa only [qedInnerCayleyCLM] using hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  simpa only [qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using
    cayley_spectralMeasure_singleton_one_eq_zero qedMomContInnerFriedrichsUSA ξ

set_option maxHeartbeats 1000000 in
-- the Cayley spectral measure singleton estimate unfolds inner products and union nullity
private theorem qedInnerPvm_singleton_zero_eq_zero :
    qedInnerPvm.p ({0} : Set ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (qedInnerPvm.p ({0} : Set ℝ)) ξ = 0
  rw [← pvmMeasure_eq_zero_iff qedInnerPvm ξ (measurableSet_singleton (0 : ℝ)),
    pvmMeasure_qedInnerPvm,
    Measure.map_apply measurable_qedInnerEnergy (measurableSet_singleton (0 : ℝ))]
  have hsub : qedInnerEnergy ⁻¹' ({0} : Set ℝ) ⊆
      {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = 1} ∪
        {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = -1} := by
    intro z hz
    by_cases hz1 : (z : ℂ) = 1
    · exact Or.inl (by simpa using hz1)
    · refine Or.inr ?_
      have hnorm : ‖(z : ℂ)‖ = 1 := by
        simpa only [qedInnerCayleyCLM] using
          cayley_spectrum_norm qedMomContInnerFriedrichsUSA z
      have hz_eq := qedCayleyInv_eq_of_norm_one hnorm hz1
      have hE : qedInnerEnergy z = 0 := by simpa using hz
      have hE' : (cayleyInv (z : ℂ)).re = 0 := by
        simpa only [qedInnerEnergy] using hE
      have hz_eq' : (z : ℂ) = ((0 : ℂ) - Complex.I) / ((0 : ℂ) + Complex.I) := by
        rw [hE'] at hz_eq
        simpa using hz_eq
      have hval : ((0 : ℂ) - Complex.I) / ((0 : ℂ) + Complex.I) = -1 := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        ring
      change (z : ℂ) = -1
      rw [hz_eq', hval]
  refine measure_mono_null hsub ?_
  have hnull1 : spectralMeasure qedInnerCayleyCLM qedInnerCayley_isStarNormal ξ
      {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = 1} = 0 := by
    simpa only [qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using
      cayley_spectralMeasure_singleton_one_eq_zero qedMomContInnerFriedrichsUSA ξ
  have hnullm : spectralMeasure qedInnerCayleyCLM qedInnerCayley_isStarNormal ξ
      {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = -1} = 0 := by
    by_cases hminus : (-1 : ℂ) ∈ spectrum ℂ qedInnerCayleyCLM
    · have hInj : Function.Injective fun x : L2d 6 =>
          qedInnerCayleyCLM x - (-1 : ℂ) • x := by
        have hfun : (fun x : L2d 6 => qedInnerCayleyCLM x - (-1 : ℂ) • x)
            = fun x : L2d 6 => qedInnerCayleyCLM x + x := by
          funext x
          rw [neg_one_smul, sub_neg_eq_add]
        rw [hfun]
        exact qedInnerCayley_add_one_injective
      exact spectralMeasure_singleton_eq_zero_of_injective
        qedInnerCayleyCLM qedInnerCayley_isStarNormal ξ hminus hInj
    · have hEq : {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = -1} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        apply hminus
        rw [← hz]
        exact z.2
      rw [hEq, measure_empty]
  exact measure_union_null hnull1 hnullm

set_option maxHeartbeats 1000000 in
-- continuous symbols on the Cayley spectrum need extra elaboration beats
private lemma qedSymbol_real_nonneg {T : UnboundedSelfAdjoint (L2d 6)}
    {z : spectrum ℂ (cayleyCLM T)} (hz1 : (z : ℂ) ≠ 1) {ε : ℝ}
    (hlam : ε ≤ energyOfCayley T z) :
    0 ≤ ((star (resSymbol T) * opSymbol T
      - (ε : ℂ) • (star (resSymbol T) * resSymbol T)) z).re := by
  let lam : ℝ := energyOfCayley T z
  let gz : ℂ := resSymbol T z
  have hop_z : opSymbol T z = (lam : ℂ) * gz := by
    dsimp only [lam, gz]
    rw [opSymbol_apply, resSymbol_apply, energyOfCayley_coe T hz1]
    have h1z : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    unfold cayleyInv
    field_simp [h1z, h2I]
  have hg_norm : ((starRingEnd ℂ) gz) * gz = ((‖gz‖ ^ 2 : ℝ) : ℂ) := by
    simpa using Complex.conj_mul' gz
  have hval : ((star (resSymbol T) * opSymbol T
      - (ε : ℂ) • (star (resSymbol T) * resSymbol T)) z)
      = (((lam - ε : ℝ) * ‖gz‖ ^ 2 : ℝ) : ℂ) := by
    change (starRingEnd ℂ) gz * opSymbol T z -
      (ε : ℂ) * ((starRingEnd ℂ) gz * gz) = (((lam - ε : ℝ) * ‖gz‖ ^ 2 : ℝ) : ℂ)
    rw [hop_z]
    have hmul : (starRingEnd ℂ) gz * ((lam : ℂ) * gz)
        = (lam : ℂ) * ((starRingEnd ℂ) gz * gz) := by ring
    rw [hmul, hg_norm]
    push_cast
    ring
  rw [hval, Complex.ofReal_re]
  exact mul_nonneg (sub_nonneg.mpr (by simpa [lam] using hlam)) (sq_nonneg _)

set_option maxHeartbeats 2000000 in
private theorem qedInner_cfc_quad_identities
    (x : polyGaussCore (d := 6))
    (xT : qedMomContInnerFriedrichsUSA.domain)
    (hxT_coe : (xT : L2d 6) = (x : L2d 6))
    (y : L2d 6)
    (hres_y : qedMomContInnerFriedrichsUSA.res (-1) y = xT) :
    (inner ℂ (x : L2d 6) (qedMomContInnerFriedrichsUSA.op xT)
      = inner ℂ y (cfcHom qedInnerCayley_isStarNormal
          (star (resSymbol qedMomContInnerFriedrichsUSA) *
            opSymbol qedMomContInnerFriedrichsUSA) y)) ∧
    (inner ℂ (x : L2d 6) (x : L2d 6)
      = inner ℂ y (cfcHom qedInnerCayley_isStarNormal
          (star (resSymbol qedMomContInnerFriedrichsUSA) *
            resSymbol qedMomContInnerFriedrichsUSA) y)) := by
  let T := qedMomContInnerFriedrichsUSA
  let g : C(spectrum ℂ qedInnerCayleyCLM, ℂ) := resSymbol T
  let h : C(spectrum ℂ qedInnerCayleyCLM, ℂ) := opSymbol T
  change (inner ℂ (x : L2d 6) (T.op xT)
      = inner ℂ y (cfcHom qedInnerCayley_isStarNormal (star g * h) y)) ∧
    (inner ℂ (x : L2d 6) (x : L2d 6)
      = inner ℂ y (cfcHom qedInnerCayley_isStarNormal (star g * g) y))
  have hg_y : cfcHom qedInnerCayley_isStarNormal g y = (x : L2d 6) := by
    have hres := cfcHom_resSymbol T y
    have hres' : ((T.res (-1) y : T.domain) : L2d 6) = (x : L2d 6) := by
      rw [hres_y]
      exact hxT_coe
    calc cfcHom qedInnerCayley_isStarNormal g y
        = ((T.res (-1) y : T.domain) : L2d 6) := by
          simpa only [g, qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using hres
      _ = (x : L2d 6) := hres'
  have hh_y : cfcHom qedInnerCayley_isStarNormal h y = T.op xT := by
    have hop := cfcHom_opSymbol T y
    calc cfcHom qedInnerCayley_isStarNormal h y
        = T.op (T.res (-1) y) := by
          simpa only [h, qedInnerCayleyCLM, qedInnerCayley_isStarNormal] using hop
      _ = T.op xT := by rw [hres_y]
  have hstar_adj : ∀ (f : C(spectrum ℂ qedInnerCayleyCLM, ℂ)) (u v : L2d 6),
      inner ℂ (cfcHom qedInnerCayley_isStarNormal f u) v
        = inner ℂ u (cfcHom qedInnerCayley_isStarNormal (star f) v) := by
    intro f u v
    have hstar : star (cfcHom qedInnerCayley_isStarNormal f)
        = cfcHom qedInnerCayley_isStarNormal (star f) :=
      (map_star (cfcHom qedInnerCayley_isStarNormal) f).symm
    have hh := ContinuousLinearMap.adjoint_inner_right
      (cfcHom qedInnerCayley_isStarNormal f) u v
    rw [← ContinuousLinearMap.star_eq_adjoint, hstar] at hh
    exact hh.symm
  constructor
  · have hquad_eq : inner ℂ (x : L2d 6) (T.op xT)
        = inner ℂ y (cfcHom qedInnerCayley_isStarNormal (star g * h) y) := by
      rw [← hh_y, ← hg_y]
      rw [hstar_adj g y (cfcHom qedInnerCayley_isStarNormal h y)]
      congr 1
      have hmul := congrArg (fun L : L2d 6 →L[ℂ] L2d 6 => L y)
        (map_mul (cfcHom qedInnerCayley_isStarNormal) (star g) h)
      simpa only [ContinuousLinearMap.mul_apply] using hmul.symm
    exact hquad_eq
  · have hnorm_eq : inner ℂ (x : L2d 6) (x : L2d 6)
        = inner ℂ y (cfcHom qedInnerCayley_isStarNormal (star g * g) y) := by
      have hxx : inner ℂ (x : L2d 6) (x : L2d 6)
          = inner ℂ (cfcHom qedInnerCayley_isStarNormal g y)
              (cfcHom qedInnerCayley_isStarNormal g y) :=
        congrArg (fun z : L2d 6 => inner ℂ z z) hg_y.symm
      calc inner ℂ (x : L2d 6) (x : L2d 6)
          = inner ℂ (cfcHom qedInnerCayley_isStarNormal g y)
              (cfcHom qedInnerCayley_isStarNormal g y) := hxx
        _ = inner ℂ y (cfcHom qedInnerCayley_isStarNormal (star g)
              (cfcHom qedInnerCayley_isStarNormal g y)) :=
            hstar_adj g y (cfcHom qedInnerCayley_isStarNormal g y)
        _ = inner ℂ y (cfcHom qedInnerCayley_isStarNormal (star g * g) y) := by
            congr 1
            have hmul := congrArg (fun L : L2d 6 →L[ℂ] L2d 6 => L y)
              (map_mul (cfcHom qedInnerCayley_isStarNormal) (star g) g)
            simpa only [ContinuousLinearMap.mul_apply] using hmul.symm
    exact hnorm_eq

set_option maxHeartbeats 2000000 in
-- the spectral integral contradiction combines continuous functional calculus,
-- subsequence-free measure absolute continuity, and the core no-gap state
private theorem qedInnerPvm_Ioo_ne_zero {ε : ℝ} (hε : 0 < ε) :
    qedInnerPvm.p (Set.Ioo 0 ε) ≠ 0 := by
  intro hP
  obtain ⟨x, hxne, hxlt⟩ := qedMomCont_inner_no_form_gap hε
  let T := qedMomContInnerFriedrichsUSA
  have hpos := friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
    qedMomContPosSymOp_dense
  have hext : IsSelfAdjointExtension qedMomContModel.innerHam T.op := by
    simpa only [T, qedMomContInnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op,
      qedMomContPosSymOp] using isSelfAdjointExtension_of_positive hpos
  have hx_ext := hext.1 x
  let xT : T.domain := ⟨(x : L2d 6), hx_ext.choose⟩
  have hxTop : T.op xT = qedMomContModel.innerHam x := hx_ext.choose_spec
  let y : L2d 6 := T.shift (-1) xT
  have hres_y : T.res (-1) y = xT := T.res_shift (by norm_num : (-1 : ℝ) ≠ 0) xT
  let g : C(spectrum ℂ qedInnerCayleyCLM, ℂ) := resSymbol T
  let h : C(spectrum ℂ qedInnerCayleyCLM, ℂ) := opSymbol T
  let w : C(spectrum ℂ qedInnerCayleyCLM, ℂ) :=
    star g * h - (ε : ℂ) • (star g * g)
  obtain ⟨hquad_eq, hnorm_eq⟩ :=
    qedInner_cfc_quad_identities x xT (by rfl) y hres_y
  let μ : Measure (spectrum ℂ qedInnerCayleyCLM) :=
    spectralMeasure qedInnerCayleyCLM qedInnerCayley_isStarNormal y
  have h_quad_int0 : inner ℂ (x : L2d 6) (T.op xT)
      = ∫ z, (star g * h) z ∂μ :=
    hquad_eq.trans (integral_spectralMeasure (T := qedInnerCayleyCLM)
      (hT := qedInnerCayley_isStarNormal) (xi := y) (star g * h))
  have h_norm_int0 : inner ℂ (x : L2d 6) (x : L2d 6)
      = ∫ z, (star g * g) z ∂μ :=
    hnorm_eq.trans (integral_spectralMeasure (T := qedInnerCayleyCLM)
      (hT := qedInnerCayley_isStarNormal) (xi := y) (star g * g))
  have hpoint : ∀ z : spectrum ℂ qedInnerCayleyCLM,
      w z = (star g * h) z - (ε : ℂ) * (star g * g) z := by
    intro z
    change ((star g) * h) z - (ε : ℂ) • ((star g) * g) z
      = ((star g) * h) z - (ε : ℂ) * ((star g) * g) z
    exact congrArg (fun c : ℂ => ((star g) * h) z - c)
      (smul_eq_mul (ε : ℂ) (((star g) * g) z))
  have hIntA : Integrable (fun z : spectrum ℂ qedInnerCayleyCLM =>
      (star g * h) z) μ := by
    refine Integrable.of_bound (star g * h).continuous.aestronglyMeasurable
      ‖star g * h‖ ?_
    filter_upwards with z
    exact (star g * h).norm_coe_le_norm z
  have hIntB : Integrable (fun z : spectrum ℂ qedInnerCayleyCLM =>
      (star g * g) z) μ := by
    refine Integrable.of_bound (star g * g).continuous.aestronglyMeasurable
      ‖star g * g‖ ?_
    filter_upwards with z
    exact (star g * g).norm_coe_le_norm z
  have hlin : (∫ z, w z ∂μ)
      = (∫ z, (star g * h) z ∂μ)
        - (ε : ℂ) * (∫ z, (star g * g) z ∂μ) := by
    calc ∫ z, w z ∂μ
        = ∫ z, ((star g * h) z - (ε : ℂ) * (star g * g) z) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards with z
            exact hpoint z
      _ = (∫ z, (star g * h) z ∂μ)
            - ∫ z, (ε : ℂ) * (star g * g) z ∂μ :=
            integral_sub hIntA (hIntB.const_mul (ε : ℂ))
      _ = (∫ z, (star g * h) z ∂μ)
            - (ε : ℂ) * (∫ z, (star g * g) z ∂μ) :=
            congrArg (fun c : ℂ => (∫ z, (star g * h) z ∂μ) - c)
              (integral_const_mul (ε : ℂ) (fun z => (star g * g) z))
  have hcomplex_int : inner ℂ (x : L2d 6) (T.op xT)
        - (ε : ℂ) * inner ℂ (x : L2d 6) (x : L2d 6)
      = ∫ z, w z ∂μ := by
    calc inner ℂ (x : L2d 6) (T.op xT)
          - (ε : ℂ) * inner ℂ (x : L2d 6) (x : L2d 6)
        = (∫ z, (star g * h) z ∂μ)
          - (ε : ℂ) * (∫ z, (star g * g) z ∂μ) :=
            congrArg₂ (fun a b : ℂ => a - (ε : ℂ) * b) h_quad_int0 h_norm_int0
      _ = ∫ z, w z ∂μ := hlin.symm
  have hdiff_int := hcomplex_int
  have hw_cont : Continuous (fun z : spectrum ℂ qedInnerCayleyCLM => w z) :=
    (w : C(spectrum ℂ qedInnerCayleyCLM, ℂ)).continuous
  have hw_int : Integrable w μ := by
    refine Integrable.of_bound hw_cont.aestronglyMeasurable ‖w‖ ?_
    filter_upwards with z
    exact w.norm_coe_le_norm z
  have hquad_int : quadForm T.op xT - ε * ‖(x : L2d 6)‖ ^ 2
      = ∫ z, (w z).re ∂μ := by
    have hnorm : (inner ℂ (x : L2d 6) (x : L2d 6)).re = ‖(x : L2d 6)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hre : (inner ℂ (x : L2d 6) (T.op xT)).re - ε * ‖(x : L2d 6)‖ ^ 2
        = (∫ z, w z ∂μ).re := by
      have hre0 := congrArg Complex.re hdiff_int
      simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hnorm] using hre0
    calc quadForm T.op xT - ε * ‖(x : L2d 6)‖ ^ 2
        = (inner ℂ (x : L2d 6) (T.op xT)).re - ε * ‖(x : L2d 6)‖ ^ 2 := rfl
      _ = (∫ z, w z ∂μ).re := hre
      _ = ∫ z, (w z).re ∂μ := (integral_re hw_int).symm
  have hnullIio : μ (qedInnerEnergy ⁻¹' Set.Iio 0) = 0 :=
    qedInnerPvm_preimage_measure_zero measurableSet_Iio qedInnerPvm_Iio_zero_eq_zero y
  have hnull0 : μ (qedInnerEnergy ⁻¹' ({0} : Set ℝ)) = 0 :=
    qedInnerPvm_preimage_measure_zero (measurableSet_singleton (0 : ℝ))
      qedInnerPvm_singleton_zero_eq_zero y
  have hnullIoo : μ (qedInnerEnergy ⁻¹' Set.Ioo 0 ε) = 0 :=
    qedInnerPvm_preimage_measure_zero measurableSet_Ioo hP y
  have hnull1 : μ {z : spectrum ℂ qedInnerCayleyCLM | (z : ℂ) = 1} = 0 := by
    have hh := cayley_spectralMeasure_singleton_one_eq_zero T y
    exact hh
  have hnonneg_ae : ∀ᵐ z ∂μ, 0 ≤ (w z).re := by
    have hgood : ∀ᵐ z ∂μ, ε ≤ qedInnerEnergy z ∧ (z : ℂ) ≠ 1 := by
      filter_upwards [compl_mem_ae_iff.mpr hnullIio,
        compl_mem_ae_iff.mpr hnull0,
        compl_mem_ae_iff.mpr hnullIoo,
        compl_mem_ae_iff.mpr hnull1] with z h1 h0 h2 h3
      have hz1 : (z : ℂ) ≠ 1 := by simpa using h3
      have hnonneg : 0 ≤ qedInnerEnergy z := le_of_not_gt (by simpa using h1)
      have hne0 : qedInnerEnergy z ≠ 0 := by simpa using h0
      have hpos : 0 < qedInnerEnergy z := lt_of_le_of_ne hnonneg (Ne.symm hne0)
      have hge : ε ≤ qedInnerEnergy z := by
        refine le_of_not_gt fun hlt => ?_
        apply h2
        simpa [Set.mem_Ioo] using And.intro hpos hlt
      exact ⟨hge, hz1⟩
    filter_upwards [hgood] with z hz
    exact qedSymbol_real_nonneg (T := T) (z := z) hz.2 (by
      simpa only [qedInnerEnergy, energyOfCayley] using hz.1)
  have hint_nonneg : 0 ≤ ∫ z, (w z).re ∂μ := integral_nonneg_of_ae hnonneg_ae
  have hquadT : quadForm T.op xT = quadForm qedMomContModel.innerHam x := by
    change (inner ℂ ((xT : T.domain) : L2d 6) (T.op xT)).re
      = (inner ℂ (x : L2d 6) (qedMomContModel.innerHam x)).re
    exact congrArg Complex.re (congrArg (fun v : L2d 6 =>
      inner ℂ (x : L2d 6) v) hxTop)
  have hlt_T : quadForm T.op xT < ε * ‖(x : L2d 6)‖ ^ 2 := by
    calc quadForm T.op xT = quadForm qedMomContModel.innerHam x := hquadT
      _ < ε * ‖(x : L2d 6)‖ ^ 2 := hxlt
  linarith

/-- **The continuous infrared support target of `D7`**: every energy
interval `(0, ε)` carries a nonzero spectral projection of `qedInnerPvm`. -/
theorem QedInnerPvmContinuousIRSupport :
    ∀ ε : ℝ, 0 < ε → qedInnerPvm.p (Set.Ioo 0 ε) ≠ 0 := by
  intro ε hε
  exact qedInnerPvm_Ioo_ne_zero hε


private theorem qedMem_cbosonic_purePow (n : ℕ) (ψ : L2d 6) :
    sectorEmb (L2dSpace 6) n (purePow (L2dSpace 6) n (fun _ => ψ)) ∈
      sector (cbosonicProj (L2dSpace 6) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 6) n]
  intro σ
  rw [show (cpermRep (L2dSpace 6) n).act σ
        (sectorEmb (L2dSpace 6) n (purePow (L2dSpace 6) n (fun _ => ψ))) =
      sectorEmb (L2dSpace 6) n
        ((permRep (L2dSpace 6) n).act σ (purePow (L2dSpace 6) n (fun _ => ψ))) from
      (permRep (L2dSpace 6) n).completionRep_act_coe σ _,
    permRep_act, permOp_purePow]
  rfl

/-- Sqedmetric `n`-particle pure product state `ψ^{⊗ n}` in sector `n` of
`hbosonicFock (L2dSpace 6)`. -/
def qedPurePowBosonicState (n : ℕ) (ψ : L2d 6) : hbosonicFock (L2dSpace 6) :=
  lp.single (E := fun k => ↥(sector (cbosonicProj (L2dSpace 6) k))) 2 n
    ⟨sectorEmb (L2dSpace 6) n (purePow (L2dSpace 6) n (fun _ => ψ)),
      qedMem_cbosonic_purePow n ψ⟩

section QedOuterConjSection

open scoped TensorProduct

private structure QedConjMod (M : Type*) where
  val : M

private instance (M : Type*) [AddCommGroup M] : AddCommGroup (QedConjMod M) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg QedConjMod.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg QedConjMod.mk (zero_add a.val)
  add_zero a := congrArg QedConjMod.mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg QedConjMod.mk (zero_smul ℕ a.val)
  nsmul_succ n a := congrArg QedConjMod.mk (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := congrArg QedConjMod.mk (zero_smul ℤ a.val)
  zsmul_succ' n a := congrArg QedConjMod.mk (by simp [Nat.cast_succ, add_zsmul])
  zsmul_neg' n a := congrArg QedConjMod.mk (by
    simp [Int.negSucc_eq, Nat.cast_succ, add_zsmul])
  neg_add_cancel a := congrArg QedConjMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg QedConjMod.mk (add_comm a.val b.val)

private instance (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℂ (QedConjMod M) where
  smul c a := ⟨starRingEnd ℂ c • a.val⟩
  one_smul a := congrArg QedConjMod.mk (by simp)
  mul_smul c d a := congrArg QedConjMod.mk (by
    change starRingEnd ℂ (c * d) • a.val = starRingEnd ℂ c • (starRingEnd ℂ d • a.val)
    rw [map_mul, mul_smul])
  smul_zero c := congrArg QedConjMod.mk (smul_zero _)
  smul_add c a b := congrArg QedConjMod.mk (smul_add _ a.val b.val)
  add_smul c d a := congrArg QedConjMod.mk (by
    change starRingEnd ℂ (c + d) • a.val = starRingEnd ℂ c • a.val + starRingEnd ℂ d • a.val
    rw [map_add, add_smul])
  zero_smul a := congrArg QedConjMod.mk (by simp)

private theorem qed_sl_map_add {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) (x y : E) : f (x + y) = f x + f y := f.map_add' x y

private theorem qed_sl_map_smul {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) (c : ℂ) (x : E) :
    f (c • x) = starRingEnd ℂ c • f x := f.map_smul' c x

private def qed_toConjLinear {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (f : E →ₗ⋆[ℂ] F) : E →ₗ[ℂ] QedConjMod F where
  toFun x := ⟨f x⟩
  map_add' x y := congrArg QedConjMod.mk (qed_sl_map_add f x y)
  map_smul' c x := congrArg QedConjMod.mk (qed_sl_map_smul f c x)

private def qed_antilinearTensorLift {E₁ E₂ F₁ F₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup F₁] [Module ℂ F₁]
    [AddCommGroup F₂] [Module ℂ F₂] (f₁ : E₁ →ₗ⋆[ℂ] F₁) (f₂ : E₂ →ₗ⋆[ℂ] F₂) :
    E₁ ⊗[ℂ] E₂ →ₗ⋆[ℂ] F₁ ⊗[ℂ] F₂ :=
  let b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] QedConjMod (F₁ ⊗[ℂ] F₂) :=
    { toFun := fun a =>
        { toFun := fun b => ⟨f₁ a ⊗ₜ[ℂ] f₂ b⟩
          map_add' := fun b₁ b₂ => congrArg QedConjMod.mk (by
            change f₁ a ⊗ₜ[ℂ] f₂ (b₁ + b₂) = f₁ a ⊗ₜ[ℂ] f₂ b₁ + f₁ a ⊗ₜ[ℂ] f₂ b₂
            rw [qed_sl_map_add f₂, TensorProduct.tmul_add])
          map_smul' := fun c b => congrArg QedConjMod.mk (by
            change f₁ a ⊗ₜ[ℂ] f₂ (c • b) = starRingEnd ℂ c • (f₁ a ⊗ₜ[ℂ] f₂ b)
            rw [qed_sl_map_smul f₂, TensorProduct.tmul_smul]) }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => congrArg QedConjMod.mk (by
        change f₁ (a₁ + a₂) ⊗ₜ[ℂ] f₂ b = f₁ a₁ ⊗ₜ[ℂ] f₂ b + f₁ a₂ ⊗ₜ[ℂ] f₂ b
        rw [qed_sl_map_add f₁, TensorProduct.add_tmul])
      map_smul' := fun c a => LinearMap.ext fun b => congrArg QedConjMod.mk (by
        change f₁ (c • a) ⊗ₜ[ℂ] f₂ b = starRingEnd ℂ c • (f₁ a ⊗ₜ[ℂ] f₂ b)
        rw [qed_sl_map_smul f₁, TensorProduct.smul_tmul, TensorProduct.tmul_smul]) }
  { toFun := fun z => (TensorProduct.lift b z).val
    map_add' := fun z₁ z₂ => by
      change ((TensorProduct.lift b (z₁ + z₂)).val) = _
      rw [map_add]; rfl
    map_smul' := fun c z => by
      change ((TensorProduct.lift b (c • z)).val) = _
      rw [map_smul]; rfl }

private noncomputable def qedPowConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier) :
    ∀ n : ℕ, (Hs.pow n).carrier →ₗ⋆[ℂ] (Hs.pow n).carrier
  | 0 =>
      { toFun := starRingEnd ℂ
        map_add' := map_add _
        map_smul' := fun c z => by simp [smul_eq_mul, map_mul] }
  | n + 1 => qed_antilinearTensorLift J (qedPowConj Hs J n)

private theorem qedPowConj_succ_tmul (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (n : ℕ) (a : Hs.carrier) (b : (Hs.pow n).carrier) :
    qedPowConj Hs J (n + 1) (a ⊗ₜ[ℂ] b) = J a ⊗ₜ[ℂ] qedPowConj Hs J n b := rfl

private theorem qedPowConj_purePow (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      qedPowConj Hs J n (purePow Hs n f) = purePow Hs n (fun i => J (f i))
  | 0, _ => by simp [qedPowConj, purePow]
  | n + 1, f => by
      rw [purePow_succ, purePow_succ, qedPowConj_succ_tmul, qedPowConj_purePow Hs J n (Fin.tail f)]
      rfl

private theorem qedInnerPowConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ) :
    ∀ (n : ℕ) (u v : (Hs.pow n).carrier),
      ⟪qedPowConj Hs J n u, qedPowConj Hs J n v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ
  | 0, u, v => by
      simp [qedPowConj, mul_comm]
  | n + 1, u, v => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul c d =>
              rw [qedPowConj_succ_tmul, qedPowConj_succ_tmul,
                inner_tmul_pow, inner_tmul_pow, hJ a c, qedInnerPowConj Hs J hJ n b d, map_mul]
          | add x y hx hy =>
              simp only [map_add, inner_add_right, hx, hy]
      | add x y hx hy =>
          simp only [map_add, inner_add_left, hx, hy]

private theorem qedNormPowConj (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (u : (Hs.pow n).carrier) : ‖qedPowConj Hs J n u‖ = ‖u‖ := by
  have hsq : ‖qedPowConj Hs J n u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      qedInnerPowConj Hs J hJ n u u]
    simp
  nlinarith [norm_nonneg (qedPowConj Hs J n u), norm_nonneg u]

private theorem qedPowConj_comm_permOp (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (y : (Hs.pow n).carrier) :
    qedPowConj Hs J n (permOp Hs n σ y) = permOp Hs n σ (qedPowConj Hs J n y) := by
  let f₁ : (Hs.pow n).carrier →ₗ[ℂ] QedConjMod ((Hs.pow n).carrier) :=
    (qed_toConjLinear (qedPowConj Hs J n)).comp (permOp Hs n σ).toLinearEquiv.toLinearMap
  let f₂ : (Hs.pow n).carrier →ₗ[ℂ] QedConjMod ((Hs.pow n).carrier) :=
    { toFun := fun z => ⟨permOp Hs n σ (qedPowConj Hs J n z)⟩
      map_add' := fun a b => congrArg QedConjMod.mk (by simp [map_add])
      map_smul' := fun c a => congrArg QedConjMod.mk (by
        change (permOp Hs n σ) ((qedPowConj Hs J n) (c • a)) =
          starRingEnd ℂ c • (permOp Hs n σ) ((qedPowConj Hs J n) a)
        rw [qed_sl_map_smul (qedPowConj Hs J n)]
        exact (permOp Hs n σ).map_smul (starRingEnd ℂ c) (qedPowConj Hs J n a) ) }
  have heq : f₁ = f₂ := linearMap_ext_purePow Hs fun f => by
    change QedConjMod.mk (qedPowConj Hs J n (permOp Hs n σ (purePow Hs n f))) =
      QedConjMod.mk (permOp Hs n σ (qedPowConj Hs J n (purePow Hs n f)))
    rw [permOp_purePow, qedPowConj_purePow, qedPowConj_purePow, permOp_purePow]
    rfl
  exact congrArg QedConjMod.val (congrArg (fun L : _ →ₗ[ℂ] _ => L y) heq)

private theorem qedPowConj_involutive (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hinv : ∀ x, J (J x) = x) (n : ℕ) (y : (Hs.pow n).carrier) :
    qedPowConj Hs J n (qedPowConj Hs J n y) = y := by
  have heq :
      ((qedPowConj Hs J n).comp (qedPowConj Hs J n) : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier) =
        LinearMap.id := by
    refine linearMap_ext_purePow Hs fun f => ?_
    simp [qedPowConj_purePow, hinv]
  exact congrArg (fun L : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier => L y) heq

private theorem qedGammaPowIsometry_purePow' (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      gammaPowIsometry Hs U hU n (purePow Hs n f) = purePow Hs n (fun i => U (f i))
  | 0, _ => rfl
  | n + 1, f => by
      rw [purePow_succ, gammaPowIsometry_tmul, qedGammaPowIsometry_purePow' Hs U hU n (Fin.tail f)]
      symm
      rw [purePow_succ]
      rfl

private theorem qedPowConj_gammaPowIsometry (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hJV : ∀ x, J (U x) = V (J x)) (n : ℕ) (y : (Hs.pow n).carrier) :
    qedPowConj Hs J n (gammaPowIsometry Hs U hU n y) =
      gammaPowIsometry Hs V hV n (qedPowConj Hs J n y) := by
  let f₁ : (Hs.pow n).carrier →ₗ[ℂ] QedConjMod ((Hs.pow n).carrier) :=
    (qed_toConjLinear (qedPowConj Hs J n)).comp (gammaPowIsometry Hs U hU n).toLinearMap
  let f₂ : (Hs.pow n).carrier →ₗ[ℂ] QedConjMod ((Hs.pow n).carrier) :=
    qed_toConjLinear (LinearMap.comp (gammaPowIsometry Hs V hV n).toLinearMap (qedPowConj Hs J n))
  have heq : f₁ = f₂ := linearMap_ext_purePow Hs fun f => by
    dsimp only [f₁, f₂, qed_toConjLinear, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
    rw [qedGammaPowIsometry_purePow']
    change QedConjMod.mk (qedPowConj Hs J n (purePow Hs n fun i => U (f i))) =
      QedConjMod.mk (gammaPowIsometry Hs V hV n (qedPowConj Hs J n (purePow Hs n f)))
    rw [qedPowConj_purePow, qedPowConj_purePow, qedGammaPowIsometry_purePow']
    simp [hJV]
  exact congrArg QedConjMod.val (congrArg (fun L : _ →ₗ[ℂ] _ => L y) heq)

private noncomputable def qedSectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ) (n : ℕ) :
    fockSector Hs n →L[ℝ] fockSector Hs n :=
  let fRLin : (Hs.pow n).carrier →ₗ[ℝ] (Hs.pow n).carrier :=
    { toFun := qedPowConj Hs J n
      map_add' := qed_sl_map_add (qedPowConj Hs J n)
      map_smul' := fun c y => by
        change qedPowConj Hs J n ((c : ℂ) • y) = (c : ℂ) • qedPowConj Hs J n y
        rw [qed_sl_map_smul (qedPowConj Hs J n), Complex.conj_ofReal] }
  let fR : (Hs.pow n).carrier →L[ℝ] (Hs.pow n).carrier :=
    fRLin.mkContinuous 1 fun y => by
      change ‖qedPowConj Hs J n y‖ ≤ 1 * ‖y‖
      rw [qedNormPowConj Hs J hJ n y, one_mul]
  fR.completion

private theorem qedSectorConjRealCLM_coe (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (y : (Hs.pow n).carrier) :
    qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y) = sectorEmb Hs n (qedPowConj Hs J n y) := by
  simp only [qedSectorConjRealCLM, sectorEmb_apply]
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

private theorem qedSectorConjRealCLM_smul (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (c : ℂ) (x : fockSector Hs n) :
    qedSectorConjRealCLM Hs J hJ n (c • x) =
      starRingEnd ℂ c • qedSectorConjRealCLM Hs J hJ n x := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((qedSectorConjRealCLM Hs J hJ n).continuous.comp (continuous_const_smul c))
      ((continuous_const_smul (starRingEnd ℂ c)).comp (qedSectorConjRealCLM Hs J hJ n).continuous)
  · rw [← sectorEmb_apply, ← (sectorEmb Hs n).map_smul, qedSectorConjRealCLM_coe,
      qedSectorConjRealCLM_coe, ← (sectorEmb Hs n).map_smul]
    exact congrArg (sectorEmb Hs n) ((qedPowConj Hs J n).map_smul' c y)

private theorem norm_qedSectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (x : fockSector Hs n) :
    ‖qedSectorConjRealCLM Hs J hJ n x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((qedSectorConjRealCLM Hs J hJ n).continuous.norm) continuous_norm
  · change ‖qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y)‖ = ‖sectorEmb Hs n y‖
    rw [qedSectorConjRealCLM_coe, (sectorEmb Hs n).norm_map, (sectorEmb Hs n).norm_map,
      qedNormPowConj Hs J hJ n y]

private theorem inner_qedSectorConjRealCLM (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (x y : fockSector Hs n) :
    ⟪qedSectorConjRealCLM Hs J hJ n x,
      qedSectorConjRealCLM Hs J hJ n y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  refine UniformSpace.Completion.induction_on x ?_ fun a => ?_
  · exact isClosed_eq
      (Continuous.inner (qedSectorConjRealCLM Hs J hJ n).continuous continuous_const)
      (Complex.continuous_conj.comp (Continuous.inner continuous_id continuous_const))
  · refine UniformSpace.Completion.induction_on y ?_ fun b => ?_
    · exact isClosed_eq
        (Continuous.inner continuous_const (qedSectorConjRealCLM Hs J hJ n).continuous)
        (Complex.continuous_conj.comp (Continuous.inner continuous_const continuous_id))
    · change ⟪qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n a),
          qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n b)⟫_ℂ =
        starRingEnd ℂ ⟪sectorEmb Hs n a, sectorEmb Hs n b⟫_ℂ
      rw [qedSectorConjRealCLM_coe, qedSectorConjRealCLM_coe, (sectorEmb Hs n).inner_map_map,
        (sectorEmb Hs n).inner_map_map, qedInnerPowConj Hs J hJ n a b]

private theorem qedSectorConjRealCLM_involutive (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (hinv : ∀ x, J (J x) = x) (n : ℕ) (x : fockSector Hs n) :
    qedSectorConjRealCLM Hs J hJ n (qedSectorConjRealCLM Hs J hJ n x) = x := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((qedSectorConjRealCLM Hs J hJ n).continuous.comp (qedSectorConjRealCLM Hs J hJ n).continuous)
      continuous_id
  · change qedSectorConjRealCLM Hs J hJ n (qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y)) =
      sectorEmb Hs n y
    rw [qedSectorConjRealCLM_coe, qedSectorConjRealCLM_coe, qedPowConj_involutive Hs J hinv n y]

private theorem qedSectorConjRealCLM_cpermRep (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : fockSector Hs n) :
    qedSectorConjRealCLM Hs J hJ n ((cpermRep Hs n).act σ x) =
      (cpermRep Hs n).act σ (qedSectorConjRealCLM Hs J hJ n x) := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((qedSectorConjRealCLM Hs J hJ n).continuous.comp
        (ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion))
      ((ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion).comp
        (qedSectorConjRealCLM Hs J hJ n).continuous)
  · change qedSectorConjRealCLM Hs J hJ n ((cpermRep Hs n).act σ (sectorEmb Hs n y)) =
      (cpermRep Hs n).act σ (qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y))
    rw [show (cpermRep Hs n).act σ (sectorEmb Hs n y) =
        sectorEmb Hs n ((permRep Hs n).act σ y) from
        (permRep Hs n).completionRep_act_coe σ y,
      qedSectorConjRealCLM_coe, qedSectorConjRealCLM_coe,
      show (cpermRep Hs n).act σ (sectorEmb Hs n (qedPowConj Hs J n y)) =
        sectorEmb Hs n ((permRep Hs n).act σ (qedPowConj Hs J n y)) from
        (permRep Hs n).completionRep_act_coe σ _,
      permRep_act, permRep_act, qedPowConj_comm_permOp]

private theorem qedSectorConjRealCLM_gammaSectorCLM
    (Hs : IPSpace) (J : Hs.carrier →ₗ⋆[ℂ] Hs.carrier)
    (hJ : ∀ x y : Hs.carrier, ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hJV : ∀ x, J (U x) = V (J x)) (n : ℕ) (x : fockSector Hs n) :
    qedSectorConjRealCLM Hs J hJ n (gammaSectorCLM Hs U hU n x) =
      gammaSectorCLM Hs V hV n (qedSectorConjRealCLM Hs J hJ n x) := by
  refine UniformSpace.Completion.induction_on x ?_ fun y => ?_
  · exact isClosed_eq
      ((qedSectorConjRealCLM Hs J hJ n).continuous.comp (gammaSectorCLM Hs U hU n).continuous)
      ((gammaSectorCLM Hs V hV n).continuous.comp (qedSectorConjRealCLM Hs J hJ n).continuous)
  · change qedSectorConjRealCLM Hs J hJ n (gammaSectorCLM Hs U hU n (sectorEmb Hs n y)) =
      gammaSectorCLM Hs V hV n (qedSectorConjRealCLM Hs J hJ n (sectorEmb Hs n y))
    rw [gammaSectorCLM_coe, qedSectorConjRealCLM_coe, qedSectorConjRealCLM_coe, gammaSectorCLM_coe,
      qedPowConj_gammaPowIsometry Hs J U V hU hV hJV n y]

private theorem qedInnerConjL2 (d : ℕ) (x y : L2d d) :
    ⟪conjL2 d x, conjL2 d y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  change (∫ a : Vd d, inner ℂ ((conjL2 d x : Vd d → ℂ) a) ((conjL2 d y : Vd d → ℂ) a)) =
    starRingEnd ℂ (∫ a : Vd d, inner ℂ ((x : Vd d → ℂ) a) ((y : Vd d → ℂ) a))
  rw [← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star x, Lp.coeFn_star y] with z hx hy
  simp only [conjL2_def]
  rw [hx, hy, RCLike.inner_apply', RCLike.inner_apply']
  simp only [starRingEnd_apply, star_mul', Pi.star_apply, star_star]

private noncomputable def qedConjL2SL (d : ℕ) : L2d d →ₗ⋆[ℂ] L2d d where
  toFun := conjL2 d
  map_add' := conjL2_add d
  map_smul' := conjL2_smul d

private theorem qedMem_cbosonic_sectorConj (n : ℕ) {v : fockSector (L2dSpace 6) n}
    (hv : v ∈ sector (cbosonicProj (L2dSpace 6) n)) :
    qedSectorConjRealCLM (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n v ∈
      sector (cbosonicProj (L2dSpace 6) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 6) n] at hv ⊢
  intro σ
  rw [← qedSectorConjRealCLM_cpermRep, hv σ]

/-- **Outer antilinear time reversal `Γ(conjL2)`** lifting `conjL2 6` from `L²(ℝ⁴)` to
the symmetric bosonic Fock space `hbosonicFock (L2dSpace 6)`. -/
noncomputable def qedOuterConj : hbosonicFock (L2dSpace 6) →L⋆[ℂ] hbosonicFock (L2dSpace 6) :=
  let toFun : hbosonicFock (L2dSpace 6) → hbosonicFock (L2dSpace 6) := fun x =>
    ⟨fun n => ⟨qedSectorConjRealCLM (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n (x n),
        qedMem_cbosonic_sectorConj n (x n).2⟩, by
      refine memℓp_gen ?_
      have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      exact hx.congr fun n => by
        change ‖(x n : fockSector (L2dSpace 6) n)‖ ^ (2 : ℝ≥0∞).toReal =
          ‖qedSectorConjRealCLM (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n (x n)‖ ^
            (2 : ℝ≥0∞).toReal
        rw [norm_qedSectorConjRealCLM]⟩
  let map_add : ∀ x y, toFun (x + y) = toFun x + toFun y := fun x y => by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    exact (qedSectorConjRealCLM (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n).map_add _ _
  let map_smul : ∀ (c : ℂ) x, toFun (c • x) = starRingEnd ℂ c • toFun x := fun c x => by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    exact qedSectorConjRealCLM_smul (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n c (x n : _)
  { toFun := toFun
    map_add' := map_add
    map_smul' := map_smul
    cont := by
      refine AddMonoidHomClass.continuous_of_bound
        ({ toFun := toFun
           map_zero' := by refine lp.ext (funext fun n => Subtype.ext ?_); simp [toFun]
           map_add' := map_add } :
          hbosonicFock (L2dSpace 6) →+ hbosonicFock (L2dSpace 6)) 1 fun x => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
        have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
        rw [hx]
        exact le_of_eq (tsum_congr fun n => by
          change ‖qedSectorConjRealCLM (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n (x n)‖ ^
              (2 : ℝ≥0∞).toReal = ‖(x n : fockSector (L2dSpace 6) n)‖ ^ (2 : ℝ≥0∞).toReal
          rw [norm_qedSectorConjRealCLM]) }

@[simp] theorem qedOuterConj_apply (x : hbosonicFock (L2dSpace 6)) (n : ℕ) :
    ((qedOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 6) n))) : fockSector (L2dSpace 6) n) =
      qedSectorConjRealCLM (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) n (x n) := rfl

/-- `qedOuterConj` is an involution: `qedOuterConj (qedOuterConj x) = x`. -/
@[simp] theorem qedOuterConj_involutive (x : hbosonicFock (L2dSpace 6)) :
    qedOuterConj (qedOuterConj x) = x := by
  refine lp.ext (funext fun n => Subtype.ext ?_)
  exact qedSectorConjRealCLM_involutive (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6)
    (fun z => by simpa only [qedConjL2SL] using conjL2_involutive 6 z) n (x n)

/-- `qedOuterConj` preserves norm. -/
theorem norm_qedOuterConj (x : hbosonicFock (L2dSpace 6)) : ‖qedOuterConj x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    rw [hx]
    exact le_of_eq (tsum_congr fun n => by
      change ‖((qedOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 6) n))) :
          fockSector (L2dSpace 6) n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖(x n : fockSector (L2dSpace 6) n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [qedOuterConj_apply, norm_qedSectorConjRealCLM])
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
    have hL := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (qedOuterConj x)
    rw [hL]
    exact le_of_eq (tsum_congr fun n => by
      change ‖(x n : fockSector (L2dSpace 6) n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖((qedOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 6) n))) :
          fockSector (L2dSpace 6) n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [qedOuterConj_apply, norm_qedSectorConjRealCLM])

/-- `qedOuterConj` conjugates complex inner products. -/
theorem inner_qedOuterConj (x y : hbosonicFock (L2dSpace 6)) :
    ⟪qedOuterConj x, qedOuterConj y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : (∑' n : ℕ, ⟪qedOuterConj x n, qedOuterConj y n⟫_ℂ) =
      starRingEnd ℂ (∑' n : ℕ, ⟪x n, y n⟫_ℂ) := by
    have hfg : ∀ n : ℕ,
        ⟪qedOuterConj x n, qedOuterConj y n⟫_ℂ = starRingEnd ℂ ⟪x n, y n⟫_ℂ := fun n => by
      change ⟪((qedOuterConj x n : ↥(sector (cbosonicProj (L2dSpace 6) n))) :
            fockSector (L2dSpace 6) n),
          ((qedOuterConj y n : ↥(sector (cbosonicProj (L2dSpace 6) n))) :
            fockSector (L2dSpace 6) n)⟫_ℂ =
        starRingEnd ℂ ⟪(x n : fockSector (L2dSpace 6) n), (y n : fockSector (L2dSpace 6) n)⟫_ℂ
      rw [qedOuterConj_apply, qedOuterConj_apply, inner_qedSectorConjRealCLM]
    simp_rw [hfg]
    exact (Complex.conj_tsum _).symm
  exact hsum

/-- Action of `qedOuterConj` on pure `n`-particle bosonic tensor powers. -/
theorem qedOuterConj_purePowBosonicState (n : ℕ) (ψ : L2d 6) :
    qedOuterConj (qedPurePowBosonicState n ψ) = qedPurePowBosonicState n (conjL2 6 ψ) := by
  refine lp.ext (funext fun k => Subtype.ext ?_)
  rw [qedOuterConj_apply]
  by_cases hk : k = n
  · subst hk
    simp only [qedPurePowBosonicState, lp.single_apply_self]
    exact (qedSectorConjRealCLM_coe (L2dSpace 6) (qedConjL2SL 6) (qedInnerConjL2 6) k _).trans
      (congrArg (sectorEmb (L2dSpace 6) k) (qedPowConj_purePow (L2dSpace 6) (qedConjL2SL 6) k _))
  · simp only [qedPurePowBosonicState]
    rw [lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    simp only [ZeroMemClass.coe_zero, map_zero]

end QedOuterConjSection

set_option maxHeartbeats 1500000 in
-- unifying the outer Stone flow and gammaBosonicCompleteCLM needs extra beats
/-- **Conditional outer time reversal.**  If the one-particle continuous-momentum
Maxwell flow is intertwined with complex conjugation by `conjL2`, then the bosonic
lift `Γ(conjL2)` reverses the outer Stone flow.  The one-particle hypothesis is
explicit here. -/
theorem qedOuterConj_outerStoneFlow_of_oneParticle (t : ℝ)
    (hrev : ∀ ψ : L2d 6,
      conjL2 6 (qedMomContInnerStoneFlow t ψ) =
        qedMomContInnerStoneFlow (-t) (conjL2 6 ψ))
    (x : hbosonicFock (L2dSpace 6)) :
    qedOuterConj (qedMomContOuterStoneFlow t x) =
      qedMomContOuterStoneFlow (-t) (qedOuterConj x) := by
  rw [qedMomCont_outerStoneFlow_eq_gammaBosonic t,
    qedMomCont_outerStoneFlow_eq_gammaBosonic (-t)]
  refine lp.ext (funext fun n => Subtype.ext ?_)
  have hU : ∀ ψ : L2d 6, ‖qedMomContInnerStoneFlow t ψ‖ = ‖ψ‖ := fun ψ =>
    qedMomContInnerFriedrichsUSA.norm_stoneU_apply t ψ
  have hV : ∀ ψ : L2d 6, ‖qedMomContInnerStoneFlow (-t) ψ‖ = ‖ψ‖ := fun ψ =>
    qedMomContInnerFriedrichsUSA.norm_stoneU_apply (-t) ψ
  have hlhs := qedSectorConjRealCLM_gammaSectorCLM (L2dSpace 6) (qedConjL2SL 6)
    (qedInnerConjL2 6) (qedMomContInnerStoneFlow t) (qedMomContInnerStoneFlow (-t))
    hU hV hrev n (x n)
  simpa only [qedOuterConj_apply, gammaBosonicCompleteCLM_apply,
    gammaBosonicSectorCLM_coe] using hlhs

end

end BookProof.QedSpectralPvm
