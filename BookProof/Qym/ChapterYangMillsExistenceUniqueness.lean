import BookProof.Qym.ChapterYangMillsK0ExcitationGap
import BookProof.Phi4.ChapterScalarMomentumConstraint

/-!
# Existence and uniqueness of continuous-momentum Yang–Mills (`book.tex` formalism)

This chapter bundles and closes the remaining **existence and uniqueness** items for
`book.tex`'s continuous-momentum Weyl-gauge Yang–Mills model `ymMomContModel Nc g fabc` on
`L²(ℝ³_k × ℝ^{3 Nc}_A)` and its bosonic nested Fock space `hbosonicFock (L2dSpace (3 + 3 * Nc))`
for arbitrary `SU(N)` (`N ≥ 2`, including concrete `SU(2)` and `SU(3)`):

1. **Spatial-translation unitary group `U(a) = exp(i a · k)` and outer lift `Γ(U(a))`**
   (`ymMomContTranslationU`, `ymMomContOuterTranslationU`), preserving the closed domain,
   intertwining `clExt`, and commuting unconditionally with the inner/outer Friedrichs Stone
   flows and global `SU(N)` colour rotations (`ymMomContTranslationU_comm_innerStoneFlow`,
   `ymMomContOuterTranslationU_comm_outerStoneFlow`, `ymMomContTranslationU_comm_colorFlow`,
   `ymMomContOuterTranslationU_comm_outerColorFlow`).
2. **Dirac momentum-constraint obstructions & center-of-mass `DensityMix` invariance**
   (`ymMomCont_no_translation_invariant_nonzero_vector`,
   `ymMomCont_pure_projector_not_translation_invariant`,
   `ymMomCont_const_k_not_square_integrable`, `ymTranslationMix_return_amplitude_eq`,
   `ymOuterTranslationMix_return_amplitude_eq`).
3. **General bounded continuous-in-`k` observable limit (`Y15a`)**
   (`ymMomMulCLM`, `ymMomCont_k0_bounded_continuous_observable_limit`,
   `ymMomCont_k0_translation_phase_limit`), upgrading the polynomial-in-`k` observable limits of
   `ChapterYangMillsK0ExcitationGap` to all bounded measurable `k`-multipliers continuous at `0`.
4. **Uniqueness of QYM dynamics & multi-Universe (`n ≥ 2`) outer factorization**
   (`ymMomCont_inner_unique_selfAdjointExtension`, `ymMomCont_outer_unique_selfAdjointExtension`,
   `ymMomCont_outerStoneFlow_eq_gammaBosonic`, `ymMomCont_innerStoneFlow_unique`,
   `ymMomCont_outerStoneFlow_unique`, `ymMomCont_outer_purePow_return_amplitude`).
5. **Closed global-`SU(N)` colour-singlet subspaces & BRST cohomology descent (`ker Ω / im Ω`)**
   (`ymMomContInnerSinglet`, `ymMomContOuterSinglet`, restricted unitary flows
   `ymMomContInnerSingletFlow` / `ymMomContOuterSingletFlow`, `YmMomContBrstCohomology`,
   unique descended Hamiltonian `ymMomContBrstHam`, and ghost-vacuum equivalence
   `ymMomCont_brst_ghostVac_iff_gauss_zero`).
6. **Master bundled theorems** (`suN_ymMomCont_existence_and_uniqueness`,
   `su2_ymMomCont_existence_and_uniqueness`, `su3_ymMomCont_existence_and_uniqueness`).

## Honest boundary

This establishes existence and uniqueness of the quantum theory, its dynamics, momentum-constraint
observable limits, closed global-colour-singlet subspaces, and algebraic BRST cohomology descent
inside `book.tex`'s continuous-momentum nested-Fock/Mehler formalism. It does **not** prove the
physical 1-Universe excitation mass gap `λ₁(h(0)) - λ₀(h(0)) > 0` (tracked under `SM8`/`Y14` and
`SM7`/`Y15b`), and it makes **no** claim on the formally distinct Clay/Osterwalder–Schrader 4D
continuum Yang–Mills statement.
-/

namespace BookProof.YangMillsExistenceUniqueness

open MeasureTheory Complex MvPolynomial Filter Topology Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsHermite
open BookProof.YangMillsMomCont BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsK0ExcitationGap
open BookProof.QuadraticRotation BookProof.Phi4
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.SecondQuantizationFriedrichs BookProof.TensorCore
open BookProof.QuantumGravityBrstCharge BookProof.BookBrstYangMills BookProof.BRSTNilpotent
open BookProof.FarisLavine BookProof.FriedrichsCanonical BookProof.FriedrichsExtension
open FockStatistics SecondQuantizationCore ReducedEsa TensorPerm
open scoped BigOperators InnerProductSpace ComplexOrder ENNReal Matrix

noncomputable section

/-! ## Shared helper: uniqueness of QYM self-adjoint extensions & Stone flows -/

/-- Any two self-adjoint extensions of the continuous-momentum Yang–Mills inner Hamiltonian
coincide in domain and action. -/
theorem ymMomCont_inner_unique_selfAdjointExtension (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {D₁ D₂ : Submodule ℂ (L2d (3 + 3 * Nc))}
    {A₁ : D₁ →ₗ[ℂ] L2d (3 + 3 * Nc)}
    {A₂ : D₂ →ₗ[ℂ] L2d (3 + 3 * Nc)}
    (h₁ : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A₁)
    (h₂ : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A₂) :
    D₁ = D₂ ∧
      ∀ (x : L2d (3 + 3 * Nc)) (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂),
        A₁ ⟨x, hx₁⟩ = A₂ ⟨x, hx₂⟩ :=
  isSelfAdjointExtension_unique_of_esa (ymMomCont_inner_esa Nc g fabc) h₁ h₂

/-- Any two self-adjoint extensions of the continuous-momentum Yang–Mills outer Hamiltonian
`dΓ(h_QYM^cont)` coincide in domain and action. -/
theorem ymMomCont_outer_unique_selfAdjointExtension (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {D₁ D₂ : Submodule ℂ (hbosonicFock (L2dSpace (3 + 3 * Nc)))}
    {A₁ : D₁ →ₗ[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc))}
    {A₂ : D₂ →ₗ[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc))}
    (h₁ : IsSelfAdjointExtension (ymMomContModel Nc g fabc).outerHam A₁)
    (h₂ : IsSelfAdjointExtension (ymMomContModel Nc g fabc).outerHam A₂) :
    D₁ = D₂ ∧
      ∀ (x : hbosonicFock (L2dSpace (3 + 3 * Nc))) (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂),
        A₁ ⟨x, hx₁⟩ = A₂ ⟨x, hx₂⟩ :=
  isSelfAdjointExtension_unique_of_esa (ymMomCont_outer_esa Nc g fabc) h₁ h₂

private theorem ymMomContInnerFriedrichs_isSelfAdjointExtension (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam
      (ymMomContInnerFriedrichsUSA Nc g fabc).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension
      (ymMomContPosSymOp Nc g fabc) polyGaussCore_dense)

private theorem ymMomContOuterFriedrichs_isSelfAdjointExtension (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    IsSelfAdjointExtension (ymMomContModel Nc g fabc).outerHam
      (ymMomContOuterFriedrichsUSA Nc g fabc).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension
      (hbosonicDGammaPosSymOp (ymMomContPosSymOp Nc g fabc))
      (dense_hbosonicDGammaDom (ymMomContPosSymOp Nc g fabc) polyGaussCore_dense))

private theorem gammaBosonicCompleteCLM_congr_ym {Hs : IPSpace}
    {U₁ U₂ : Hs.carrier →L[ℂ] Hs.carrier}
    {h₁ : ∀ x, ‖U₁ x‖ = ‖x‖} {h₂ : ∀ x, ‖U₂ x‖ = ‖x‖} (h : U₁ = U₂) :
    gammaBosonicCompleteCLM Hs U₁ h₁ = gammaBosonicCompleteCLM Hs U₂ h₂ := by
  subst h
  rfl

set_option maxHeartbeats 800000 in
-- CompleteSpace unification on `hbosonicFock (L2dSpace (3 + 3 * Nc))` needs extra heartbeats.
/-- **Unconditional second-quantization Stone identity `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}`**
for continuous-momentum Yang–Mills `ymMomContModel Nc g fabc`. -/
theorem ymMomCont_outerStoneFlow_eq_gammaBosonic (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ) :
    (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t =
      gammaBosonicCompleteCLM (L2dSpace (3 + 3 * Nc))
        ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t)
        ((ymMomContInnerFriedrichsUSA Nc g fabc).norm_stoneU_apply t) := by
  have h := (gammaBosonic_stoneU_eq_friedrichs_stoneU
    (ymMomContPosSymOp Nc g fabc) polyGaussCore_dense t).symm
  exact h

set_option maxHeartbeats 800000 in
-- Unifying `T.stoneU` against `ymMomContInnerFriedrichsUSA` needs extra heartbeats.
/-- Any `UnboundedSelfAdjoint` whose operator extends `ymMomContModel.innerHam` generates the
exact same inner unitary Stone group as `ymMomContInnerFriedrichsUSA`. -/
theorem ymMomCont_innerStoneFlow_unique (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op) (t : ℝ) :
    T.stoneU t = (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t := by
  obtain ⟨hdom, hval⟩ := ymMomCont_inner_unique_selfAdjointExtension Nc g fabc hext
    (ymMomContInnerFriedrichs_isSelfAdjointExtension Nc g fabc)
  refine eq_stoneU_of_dense_core
    (T := ymMomContInnerFriedrichsUSA Nc g fabc)
    (D := T.domain) T.denseDomain T.stoneU_zero ?_ t
  intro x s
  have hmem := T.stoneU_mem_domain s x
  have hder := T.hasDerivAt_stoneU x s
  have hmem' : T.stoneU s (x : L2d (3 + 3 * Nc)) ∈
      (ymMomContInnerFriedrichsUSA Nc g fabc).domain := by
    rw [← hdom]; exact hmem
  refine ⟨hmem', ?_⟩
  rw [map_smul, ← T.stoneU_op s x, hval _ hmem hmem'] at hder
  exact hder

set_option maxHeartbeats 800000 in
-- Unifying `T.stoneU` against `ymMomContOuterFriedrichsUSA` needs extra heartbeats.
/-- Any `UnboundedSelfAdjoint` whose operator extends `ymMomContModel.outerHam` generates the
exact same outer unitary Stone group as `ymMomContOuterFriedrichsUSA`. -/
theorem ymMomCont_outerStoneFlow_unique (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (hbosonicFock (L2dSpace (3 + 3 * Nc))))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).outerHam T.op) (t : ℝ) :
    T.stoneU t = (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t := by
  obtain ⟨hdom, hval⟩ := ymMomCont_outer_unique_selfAdjointExtension Nc g fabc hext
    (ymMomContOuterFriedrichs_isSelfAdjointExtension Nc g fabc)
  refine eq_stoneU_of_dense_core
    (T := ymMomContOuterFriedrichsUSA Nc g fabc)
    (D := T.domain) T.denseDomain T.stoneU_zero ?_ t
  intro x s
  have hmem := T.stoneU_mem_domain s x
  have hder := T.hasDerivAt_stoneU x s
  have hmem' : T.stoneU s (x : hbosonicFock (L2dSpace (3 + 3 * Nc))) ∈
      (ymMomContOuterFriedrichsUSA Nc g fabc).domain := by
    rw [← hdom]; exact hmem
  refine ⟨hmem', ?_⟩
  rw [map_smul, ← T.stoneU_op s x, hval _ hmem hmem'] at hder
  exact hder

/-! ## Part 1 — Spatial-translation unitary group `U(a) = exp(i a · k)` & outer lift `Γ(U(a))` -/

/-- The spatial-translation phase `exp(i a · k)` on `ℝ³_k × ℝ^{3 Nc}_A`. -/
def ymTranslationPhase (Nc : ℕ) (a : Fin 3 → ℝ) (x : Vd (3 + 3 * Nc)) : ℂ :=
  Complex.exp (Complex.I * ((∑ i : Fin 3, a i * x (kCoord Nc i) : ℝ) : ℂ))

theorem continuous_ymTranslationPhase (Nc : ℕ) (a : Fin 3 → ℝ) :
    Continuous (ymTranslationPhase Nc a) := by
  unfold ymTranslationPhase
  fun_prop

theorem norm_ymTranslationPhase (Nc : ℕ) (a : Fin 3 → ℝ) (x : Vd (3 + 3 * Nc)) :
    ‖ymTranslationPhase Nc a x‖ = 1 := by
  unfold ymTranslationPhase
  rw [mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ymTranslationPhase_zero (Nc : ℕ) (x : Vd (3 + 3 * Nc)) :
    ymTranslationPhase Nc 0 x = 1 := by
  simp [ymTranslationPhase]

theorem ymTranslationPhase_add (Nc : ℕ) (a b : Fin 3 → ℝ) (x : Vd (3 + 3 * Nc)) :
    ymTranslationPhase Nc (a + b) x =
      ymTranslationPhase Nc a x * ymTranslationPhase Nc b x := by
  unfold ymTranslationPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem ymTranslationPhase_neg (Nc : ℕ) (a : Fin 3 → ℝ) (x : Vd (3 + 3 * Nc)) :
    ymTranslationPhase Nc (-a) x = (ymTranslationPhase Nc a x)⁻¹ := by
  unfold ymTranslationPhase
  rw [← Complex.exp_neg]
  congr 1
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg]
  ring

private theorem memLp_ymTranslationPhase_mul (Nc : ℕ) (a : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) :
    MemLp (fun x : Vd (3 + 3 * Nc) =>
      ymTranslationPhase Nc a x * (u : Vd (3 + 3 * Nc) → ℂ) x) 2
      (volume : Measure (Vd (3 + 3 * Nc))) := by
  refine (Lp.memLp u).mono
    ((continuous_ymTranslationPhase Nc a).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  rw [norm_mul, norm_ymTranslationPhase Nc a x, one_mul]

private def ymTranslationMulFun (Nc : ℕ) (a : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) : L2d (3 + 3 * Nc) :=
  (memLp_ymTranslationPhase_mul Nc a u).toLp _

private theorem ymTranslationMulFun_coeFn (Nc : ℕ) (a : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) :
    (ymTranslationMulFun Nc a u : Vd (3 + 3 * Nc) → ℂ) =ᵐ[volume]
      fun x : Vd (3 + 3 * Nc) =>
        ymTranslationPhase Nc a x * (u : Vd (3 + 3 * Nc) → ℂ) x :=
  (memLp_ymTranslationPhase_mul Nc a u).coeFn_toLp

private theorem ymTranslationMulFun_add (Nc : ℕ) (a : Fin 3 → ℝ)
    (u v : L2d (3 + 3 * Nc)) :
    ymTranslationMulFun Nc a (u + v) =
      ymTranslationMulFun Nc a u + ymTranslationMulFun Nc a v := by
  apply MeasureTheory.Lp.ext
  filter_upwards [ymTranslationMulFun_coeFn Nc a (u + v),
    ymTranslationMulFun_coeFn Nc a u, ymTranslationMulFun_coeFn Nc a v,
    Lp.coeFn_add u v,
    Lp.coeFn_add (ymTranslationMulFun Nc a u) (ymTranslationMulFun Nc a v)]
    with x huv hu hv hadd1 hadd2
  rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply, mul_add]

private theorem ymTranslationMulFun_smul (Nc : ℕ) (a : Fin 3 → ℝ) (c : ℂ)
    (u : L2d (3 + 3 * Nc)) :
    ymTranslationMulFun Nc a (c • u) = c • ymTranslationMulFun Nc a u := by
  apply MeasureTheory.Lp.ext
  filter_upwards [ymTranslationMulFun_coeFn Nc a (c • u),
    ymTranslationMulFun_coeFn Nc a u, Lp.coeFn_smul c u,
    Lp.coeFn_smul c (ymTranslationMulFun Nc a u)] with x hcu hu hsm1 hsm2
  rw [hcu, hsm2, Pi.smul_apply, hu, hsm1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem ymTranslationMulFun_norm (Nc : ℕ) (a : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) :
    ‖ymTranslationMulFun Nc a u‖ = ‖u‖ := by
  have h1 : ‖ymTranslationMulFun Nc a u‖ ^ 2 =
      RCLike.re ⟪ymTranslationMulFun Nc a u, ymTranslationMulFun Nc a u⟫_ℂ :=
    @norm_sq_eq_re_inner ℂ _ _ _ _ (ymTranslationMulFun Nc a u)
  have h2 : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ u
  have hin : ⟪ymTranslationMulFun Nc a u, ymTranslationMulFun Nc a u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ymTranslationMulFun_coeFn Nc a u] with x hx
    rw [hx, RCLike.inner_apply', RCLike.inner_apply']
    have hnorm : starRingEnd ℂ (ymTranslationPhase Nc a x) *
        ymTranslationPhase Nc a x = 1 := by
      rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj',
        norm_ymTranslationPhase Nc a x, Complex.ofReal_one, one_pow]
    calc starRingEnd ℂ (ymTranslationPhase Nc a x * (u : Vd (3 + 3 * Nc) → ℂ) x) *
          (ymTranslationPhase Nc a x * (u : Vd (3 + 3 * Nc) → ℂ) x)
        = (starRingEnd ℂ (ymTranslationPhase Nc a x) * ymTranslationPhase Nc a x) *
            (starRingEnd ℂ ((u : Vd (3 + 3 * Nc) → ℂ) x) *
              (u : Vd (3 + 3 * Nc) → ℂ) x) := by simp only [map_mul]; ring
      _ = starRingEnd ℂ ((u : Vd (3 + 3 * Nc) → ℂ) x) *
            (u : Vd (3 + 3 * Nc) → ℂ) x := by rw [hnorm, one_mul]
  have hsq : ‖ymTranslationMulFun Nc a u‖ ^ 2 = ‖u‖ ^ 2 := by rw [h1, hin, ← h2]
  nlinarith [norm_nonneg (ymTranslationMulFun Nc a u), norm_nonneg u]

private theorem ymTranslationMulFun_zero (Nc : ℕ) (u : L2d (3 + 3 * Nc)) :
    ymTranslationMulFun Nc 0 u = u := by
  apply MeasureTheory.Lp.ext
  filter_upwards [ymTranslationMulFun_coeFn Nc 0 u] with x hx
  rw [hx, ymTranslationPhase_zero, one_mul]

private theorem ymTranslationMulFun_comp (Nc : ℕ) (a b : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) :
    ymTranslationMulFun Nc (a + b) u =
      ymTranslationMulFun Nc a (ymTranslationMulFun Nc b u) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [ymTranslationMulFun_coeFn Nc (a + b) u,
    ymTranslationMulFun_coeFn Nc a (ymTranslationMulFun Nc b u),
    ymTranslationMulFun_coeFn Nc b u] with x hab ha hb
  rw [hab, ha, hb, ymTranslationPhase_add, mul_assoc]

/-- **Unitary spatial-translation operator `U(a) = exp(i a · k)` on `L²(ℝ³_k × ℝ^{3 Nc}_A)`.** -/
def ymMomContTranslationU (Nc : ℕ) (a : Fin 3 → ℝ) :
    L2d (3 + 3 * Nc) ≃ₗᵢ[ℂ] L2d (3 + 3 * Nc) where
  toFun := ymTranslationMulFun Nc a
  map_add' := ymTranslationMulFun_add Nc a
  map_smul' := ymTranslationMulFun_smul Nc a
  invFun := ymTranslationMulFun Nc (-a)
  left_inv u := by
    rw [← ymTranslationMulFun_comp, neg_add_cancel, ymTranslationMulFun_zero]
  right_inv u := by
    rw [← ymTranslationMulFun_comp, add_neg_cancel, ymTranslationMulFun_zero]
  norm_map' := ymTranslationMulFun_norm Nc a

/-- Bounded continuous linear map underlying `ymMomContTranslationU Nc a`. -/
abbrev ymMomContTranslationCLM (Nc : ℕ) (a : Fin 3 → ℝ) :
    L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) :=
  (ymMomContTranslationU Nc a).toLinearIsometry.toContinuousLinearMap

theorem ymMomContTranslationU_coeFn (Nc : ℕ) (a : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) :
    ((ymMomContTranslationU Nc a u : L2d (3 + 3 * Nc)) : Vd (3 + 3 * Nc) → ℂ) =ᵐ[volume]
      fun x : Vd (3 + 3 * Nc) =>
        ymTranslationPhase Nc a x * (u : Vd (3 + 3 * Nc) → ℂ) x :=
  ymTranslationMulFun_coeFn Nc a u

theorem ymMomContTranslationU_zero (Nc : ℕ) (u : L2d (3 + 3 * Nc)) :
    ymMomContTranslationU Nc 0 u = u :=
  ymTranslationMulFun_zero Nc u

theorem ymMomContTranslationU_add (Nc : ℕ) (a b : Fin 3 → ℝ)
    (u : L2d (3 + 3 * Nc)) :
    ymMomContTranslationU Nc (a + b) u =
      ymMomContTranslationU Nc a (ymMomContTranslationU Nc b u) :=
  ymTranslationMulFun_comp Nc a b u

theorem ymMomContTranslationU_symm (Nc : ℕ) (a : Fin 3 → ℝ) :
    (ymMomContTranslationU Nc a).symm = ymMomContTranslationU Nc (-a) := by
  ext u; rfl

/-- Linear combination of the spatial momentum coordinates `∑ i : Fin 3, aᵢ kᵢ`. -/
private def ymMomLinPoly (Nc : ℕ) (a : Fin 3 → ℝ) : YmMomContPoly Nc :=
  ∑ i : Fin 3, ((a i : ℝ) : ℂ) • X (kCoord Nc i)

/-- Truncated Taylor polynomial `∑_{n < N} (i a · k)^n / n!` in `k₀, k₁, k₂` only. -/
private def ymTaylorPhasePoly (Nc : ℕ) (a : Fin 3 → ℝ) (N : ℕ) : YmMomContPoly Nc :=
  ∑ n ∈ Finset.range N,
    ((1 / (n.factorial : ℝ) : ℝ) : ℂ) • (Complex.I • ymMomLinPoly Nc a) ^ n

private theorem aCoord_ne_kCoord (Nc : ℕ) (j : Fin 3) (c : Fin Nc) (i : Fin 3) :
    aCoord Nc j c ≠ kCoord Nc i := by
  intro h
  unfold aCoord kCoord at h
  have := finSumFinEquiv.injective h
  exact nomatch this

private theorem pderiv_aCoord_ymMomLinPoly (Nc : ℕ) (a : Fin 3 → ℝ)
    (j : Fin 3) (c : Fin Nc) :
    pderiv (aCoord Nc j c) (ymMomLinPoly Nc a) = 0 := by
  unfold ymMomLinPoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul,
    pderiv_X_of_ne (Ne.symm (aCoord_ne_kCoord Nc j c i)), mul_zero]

private theorem pderiv_aCoord_ymMomLinPoly_pow (Nc : ℕ) (a : Fin 3 → ℝ)
    (j : Fin 3) (c : Fin Nc) :
    ∀ n : ℕ, pderiv (aCoord Nc j c) ((Complex.I • ymMomLinPoly Nc a) ^ n) = 0
  | 0 => by
      rw [pow_zero, show (1 : YmMomContPoly Nc) = C 1 from (map_one C).symm, pderiv_C]
  | k + 1 => by
      rw [pow_succ, pderiv_mul, pderiv_aCoord_ymMomLinPoly_pow Nc a j c k, zero_mul, zero_add]
      have hlin : pderiv (aCoord Nc j c) (Complex.I • ymMomLinPoly Nc a) = 0 := by
        rw [smul_eq_C_mul, pderiv_C_mul, pderiv_aCoord_ymMomLinPoly Nc a j c, mul_zero]
      rw [hlin, mul_zero]

private theorem pderiv_aCoord_ymTaylorPhasePoly (Nc : ℕ) (a : Fin 3 → ℝ) (N : ℕ)
    (j : Fin 3) (c : Fin Nc) :
    pderiv (aCoord Nc j c) (ymTaylorPhasePoly Nc a N) = 0 := by
  unfold ymTaylorPhasePoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_aCoord_ymMomLinPoly_pow Nc a j c n, mul_zero]

private theorem momOp_mul_left_of_pderiv_zero {d : ℕ} (m : Fin d)
    (r q : MvPolynomial (Fin d) ℂ) (hr : pderiv m r = 0) :
    YangMillsHermite.momOp m (r * q) = r * YangMillsHermite.momOp m q := by
  have hApply : ∀ s : MvPolynomial (Fin d) ℂ,
      YangMillsHermite.momOp m s =
        (-Complex.I) • (pderiv m s - ((1 / 2 : ℝ) : ℂ) • (X m * s)) :=
    fun _ => rfl
  simp only [hApply, pderiv_mul, hr, zero_mul, zero_add, smul_eq_C_mul]
  ring

private def ymMomContEnergyPoly (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : YmMomContPoly Nc) : YmMomContPoly Nc :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ i : Fin (3 * Nc),
        YangMillsHermite.momOp ((ymMomContModel Nc g fabc).momentum i)
          (YangMillsHermite.momOp ((ymMomContModel Nc g fabc).momentum i) q)) +
      ∑ j : Fin (3 * Nc + 3 * Nc),
        (ymMomContModel Nc g fabc).form j * ((ymMomContModel Nc g fabc).form j * q))

private theorem ymMomCont_innerHam_pgLp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : YmMomContPoly Nc) :
    (ymMomContModel Nc g fabc).innerHam ⟨pgLp q, pgLp_mem_core q⟩ =
      pgLp (ymMomContEnergyPoly Nc g fabc q) :=
  Model.innerHam_pgLp (M := ymMomContModel Nc g fabc) q

private theorem ymMomCont_innerHam_mul_taylorPhasePoly (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ) (N : ℕ)
    (q : YmMomContPoly Nc) :
    (ymMomContModel Nc g fabc).innerHam
        ⟨pgLp (ymTaylorPhasePoly Nc a N * q), pgLp_mem_core _⟩ =
      pgLp (ymTaylorPhasePoly Nc a N * ymMomContEnergyPoly Nc g fabc q) := by
  rw [ymMomCont_innerHam_pgLp]
  congr 1
  unfold ymMomContEnergyPoly
  have hmom : ∀ i : Fin (3 * Nc),
      YangMillsHermite.momOp ((ymMomContModel Nc g fabc).momentum i)
          (YangMillsHermite.momOp ((ymMomContModel Nc g fabc).momentum i)
            (ymTaylorPhasePoly Nc a N * q)) =
        ymTaylorPhasePoly Nc a N *
          YangMillsHermite.momOp ((ymMomContModel Nc g fabc).momentum i)
            (YangMillsHermite.momOp ((ymMomContModel Nc g fabc).momentum i) q) := by
    intro i
    let pair := finProdFinEquiv.symm i
    have hm : (ymMomContModel Nc g fabc).momentum i = aCoord Nc pair.1 pair.2 := rfl
    have hr := pderiv_aCoord_ymTaylorPhasePoly Nc a N pair.1 pair.2
    rw [hm, momOp_mul_left_of_pderiv_zero _ _ _ hr, momOp_mul_left_of_pderiv_zero _ _ _ hr]
  have hform : ∀ j : Fin (3 * Nc + 3 * Nc),
      (ymMomContModel Nc g fabc).form j *
          ((ymMomContModel Nc g fabc).form j * (ymTaylorPhasePoly Nc a N * q)) =
        ymTaylorPhasePoly Nc a N *
          ((ymMomContModel Nc g fabc).form j * ((ymMomContModel Nc g fabc).form j * q)) := by
    intro j; ring
  simp_rw [hmom, hform, ← Finset.mul_sum, ← mul_add, mul_smul_comm]

private theorem eval_ymTaylorPhasePoly (Nc : ℕ) (a : Fin 3 → ℝ) (N : ℕ)
    (x : Vd (3 + 3 * Nc)) :
    MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
        (ymTaylorPhasePoly Nc a N) =
      ∑ n ∈ Finset.range N,
        (Complex.I * ((∑ i : Fin 3, a i * x (kCoord Nc i) : ℝ) : ℂ)) ^ n /
          (n.factorial : ℂ) := by
  unfold ymTaylorPhasePoly ymMomLinPoly
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_pow, eval_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hs : (∑ i : Fin 3, ((a i : ℝ) : ℂ) * ((x (kCoord Nc i) : ℝ) : ℂ)) =
      ((∑ i : Fin 3, a i * x (kCoord Nc i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hs]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  ring

private theorem norm_eval_ymTaylorPhasePoly_le (Nc : ℕ) (a : Fin 3 → ℝ) (N : ℕ)
    (x : Vd (3 + 3 * Nc)) :
    ‖MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
        (ymTaylorPhasePoly Nc a N)‖ ≤
      Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) := by
  rw [eval_ymTaylorPhasePoly]
  let z : ℂ := Complex.I * ((∑ i : Fin 3, a i * x (kCoord Nc i) : ℝ) : ℂ)
  have hz : ‖z‖ ≤ (∑ i : Fin 3, |a i|) * ‖x‖ := by
    calc ‖Complex.I * ((∑ i : Fin 3, a i * x (kCoord Nc i) : ℝ) : ℂ)‖
        = |∑ i : Fin 3, a i * x (kCoord Nc i)| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 3, |a i * x (kCoord Nc i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, |a i| * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (coord_abs_le_norm x (kCoord Nc i)) (abs_nonneg _)
      _ = (∑ i : Fin 3, |a i|) * ‖x‖ := by rw [← Finset.sum_mul]
  calc ‖∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖
      ≤ ∑ n ∈ Finset.range N, ‖z ^ n / (n.factorial : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, ‖z‖ ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ n ∈ Finset.range N, ((∑ i : Fin 3, |a i|) * ‖x‖) ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
    _ ≤ Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) := by
        exact Real.sum_le_exp_of_nonneg
          (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (norm_nonneg _)) N

private theorem tendsto_eval_ymTaylorPhasePoly (Nc : ℕ) (a : Fin 3 → ℝ)
    (x : Vd (3 + 3 * Nc)) :
    Tendsto (fun N => MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
        (ymTaylorPhasePoly Nc a N))
      atTop (nhds (ymTranslationPhase Nc a x)) := by
  simp_rw [eval_ymTaylorPhasePoly]
  unfold ymTranslationPhase
  have hsum := Complex.exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp
    (Complex.I * ((∑ i : Fin 3, a i * x (kCoord Nc i) : ℝ) : ℂ))).tendsto_sum_nat
  simpa [div_eq_mul_inv, mul_comm] using hsum

private theorem pow_mul_exp_bound_16_ym (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-t ^ 2 / 16) ≤
      (Real.sqrt 2) ^ k * (1 + 8 ^ k * (Nat.factorial k)) := by
  have hb := pow_mul_exp_bound k (show 0 ≤ t / Real.sqrt 2 by positivity)
  have hsq : -(t / Real.sqrt 2) ^ 2 / 8 = -t ^ 2 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hsq, div_pow] at hb
  have hs_pos : 0 < (Real.sqrt 2) ^ k := pow_pos (Real.sqrt_pos.mpr (by norm_num)) k
  have hmul := mul_le_mul_of_nonneg_left hb hs_pos.le
  have hcancel : (Real.sqrt 2) ^ k * (t ^ k / (Real.sqrt 2) ^ k * Real.exp (-t ^ 2 / 16)) =
      t ^ k * Real.exp (-t ^ 2 / 16) := by
    field_simp [hs_pos.ne']
  rwa [hcancel] at hmul

private theorem integrable_exp_mul_pgFun_sq_d {d : ℕ} (C : ℝ)
    (q : MvPolynomial (Fin d) ℂ) :
    Integrable (fun x : Vd d => ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2)
      (volume : Measure (Vd d)) := by
  have hdom_mem : MemLp (fun x : Vd d => (Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) 2
      (volume : Measure (Vd d)) := by
    have hpoly : ∀ v : Fin d →₀ ℕ,
        MemLp (fun x : Vd d => (Real.exp (C * ‖x‖) + 1) *
          ‖pgFun (monomial v (MvPolynomial.coeff v q)) x‖) 2 volume := by
      intro v
      set k : ℕ := ∑ b ∈ v.support, v b
      let Mv : ℝ := 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
        ((Real.sqrt 2) ^ k * (1 + 8 ^ k * (Nat.factorial k)))
      have he1 : Integrable (fun x : Vd d => (Mv * Real.exp (-‖x‖ ^ 2 / 16)) ^ 2) volume := by
        have hsq_eq : (fun x : Vd d => (Mv * Real.exp (-‖x‖ ^ 2 / 16)) ^ 2) =
            fun x : Vd d => Mv ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by
          funext x
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2
          ring_nf
        rw [hsq_eq]
        exact (integrable_gauss (d := d) (c := 1 / 8) (by norm_num)).const_mul (Mv ^ 2)
      have hm1 : MemLp (fun x : Vd d => Mv * Real.exp (-‖x‖ ^ 2 / 16)) 2 volume := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        simpa [Real.norm_eq_abs, sq_abs] using he1
      refine hm1.mono
        (((Continuous.add (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
          continuous_const).mul (continuous_pgFun _).norm).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      have hgauss : (0 : ℝ) < gaussD x := gaussD_pos x
      have hprod : ∏ b ∈ v.support, ‖((x b : ℝ) : ℂ) ^ v b‖ ≤ ‖x‖ ^ k := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using coord_abs_le_norm x i) _
      have hval : ‖pgFun (monomial v (coeff v q)) x‖ ≤
          ‖coeff v q‖ * (‖x‖ ^ k * gaussD x) := by
        rw [pgFun, MvPolynomial.eval_monomial, norm_mul, norm_mul, Finsupp.prod, norm_prod,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgauss, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprod hgauss.le) (norm_nonneg _)
      have hexp : (Real.exp (C * ‖x‖) + 1) * gaussD x ≤
          2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8) := by
        have hcs : C * ‖x‖ ≤ ‖x‖ ^ 2 / 8 + 8 * C ^ 2 := by
          have hsq0 : 0 ≤ (‖x‖ / (2 * Real.sqrt 2) - 2 * Real.sqrt 2 * C) ^ 2 := sq_nonneg _
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hle1 : Real.exp (C * ‖x‖) ≤ Real.exp (‖x‖ ^ 2 / 8 + 8 * C ^ 2) :=
          Real.exp_le_exp.mpr hcs
        have hle2 : (1 : ℝ) ≤ Real.exp (‖x‖ ^ 2 / 8 + 8 * C ^ 2) :=
          Real.one_le_exp (add_nonneg (by positivity) (by positivity))
        have hsum : Real.exp (C * ‖x‖) + 1 ≤
            2 * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (8 * C ^ 2)) := by
          rw [← Real.exp_add]; linarith
        unfold gaussD
        calc (Real.exp (C * ‖x‖) + 1) * Real.exp (-‖x‖ ^ 2 / 4)
            ≤ (2 * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (8 * C ^ 2))) *
                Real.exp (-‖x‖ ^ 2 / 4) :=
              mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
          _ = 2 * Real.exp (8 * C ^ 2) *
                (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (-‖x‖ ^ 2 / 4)) := by ring
          _ = 2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8) := by
              rw [← Real.exp_add]; congr 2; ring
      have hsplit : Real.exp (-‖x‖ ^ 2 / 8) =
          Real.exp (-‖x‖ ^ 2 / 16) * Real.exp (-‖x‖ ^ 2 / 16) := by
        rw [← Real.exp_add]; ring_nf
      have hpow_bd := pow_mul_exp_bound_16_ym k (norm_nonneg x)
      have hnn : 0 ≤ (Real.exp (C * ‖x‖) + 1) *
          ‖pgFun (monomial v (coeff v q)) x‖ := by positivity
      have hMnn : 0 ≤ Mv := by positivity
      rw [Real.norm_of_nonneg hnn,
        Real.norm_of_nonneg (mul_nonneg hMnn (Real.exp_pos _).le)]
      calc (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖
          ≤ (Real.exp (C * ‖x‖) + 1) * (‖coeff v q‖ * (‖x‖ ^ k * gaussD x)) :=
            mul_le_mul_of_nonneg_left hval (by positivity)
        _ = ‖coeff v q‖ * (‖x‖ ^ k * ((Real.exp (C * ‖x‖) + 1) * gaussD x)) := by ring
        _ ≤ ‖coeff v q‖ * (‖x‖ ^ k *
              (2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)
        _ = 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
              (‖x‖ ^ k * Real.exp (-‖x‖ ^ 2 / 16)) * Real.exp (-‖x‖ ^ 2 / 16) := by
            rw [hsplit]; ring
        _ ≤ 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
              ((Real.sqrt 2) ^ k * (1 + 8 ^ k * (Nat.factorial k))) *
              Real.exp (-‖x‖ ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_bd (by positivity)) (Real.exp_pos _).le
        _ = Mv * Real.exp (-‖x‖ ^ 2 / 16) := rfl
    have hsum : q = ∑ v ∈ q.support, monomial v (coeff v q) :=
      (MvPolynomial.support_sum_monomial_coeff q).symm
    have hmem_sum : MemLp (fun x : Vd d => ∑ v ∈ q.support,
        (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖) 2 volume :=
      memLp_finset_sum _ fun v _ => hpoly v
    refine hmem_sum.mono
      (((Continuous.add (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
        continuous_const).mul (continuous_pgFun q).norm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have hq_eq : pgFun q x = ∑ v ∈ q.support, pgFun (monomial v (coeff v q)) x := by
      unfold pgFun
      nth_rewrite 1 [hsum]
      simp only [map_sum, Finset.sum_mul]
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      hq_eq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  exact (memLp_two_iff_integrable_sq hdom_mem.aestronglyMeasurable).mp hdom_mem

private theorem tendsto_pgLp_ymTaylorPhase_mul (Nc : ℕ) (a : Fin 3 → ℝ)
    (q : YmMomContPoly Nc) :
    Tendsto (fun N => pgLp (ymTaylorPhasePoly Nc a N * q)) atTop
      (nhds (ymMomContTranslationU Nc a (pgLp q))) := by
  let C : ℝ := ∑ i : Fin 3, |a i|
  have hint : Integrable (fun x : Vd (3 + 3 * Nc) =>
      ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2)
      (volume : Measure (Vd (3 + 3 * Nc))) :=
    integrable_exp_mul_pgFun_sq_d C q
  let F : ℕ → Vd (3 + 3 * Nc) → ℝ := fun N x =>
    ‖pgFun (ymTaylorPhasePoly Nc a N * q) x -
      ymTranslationPhase Nc a x * pgFun q x‖ ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) volume := fun N =>
    (((continuous_pgFun _).sub ((continuous_ymTranslationPhase Nc a).mul
      (continuous_pgFun q))).norm.pow 2).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ x ∂volume, ‖F N x‖ ≤
      ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2 := by
    intro N
    filter_upwards with x
    have hpg : pgFun (ymTaylorPhasePoly Nc a N * q) x =
        MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
          (ymTaylorPhasePoly Nc a N) * pgFun q x := by
      simp [pgFun, map_mul, mul_assoc]
    have hdiff : ‖pgFun (ymTaylorPhasePoly Nc a N * q) x -
        ymTranslationPhase Nc a x * pgFun q x‖ ≤
        (Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖ := by
      rw [hpg, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
              (ymTaylorPhasePoly Nc a N) - ymTranslationPhase Nc a x‖
          ≤ ‖MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
              (ymTaylorPhasePoly Nc a N)‖ + ‖ymTranslationPhase Nc a x‖ := norm_sub_le _ _
        _ ≤ Real.exp (C * ‖x‖) + 1 := by
            rw [norm_ymTranslationPhase Nc a x]
            linarith [norm_eval_ymTaylorPhasePoly_le Nc a N x]
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun N => F N x) atTop (nhds 0) := by
    filter_upwards with x
    have heq : (fun N => F N x) = fun N =>
        ‖(MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
          (ymTaylorPhasePoly Nc a N) - ymTranslationPhase Nc a x) * pgFun q x‖ ^ 2 := by
      funext N
      dsimp only [F]
      have hpg : pgFun (ymTaylorPhasePoly Nc a N * q) x =
          MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
            (ymTaylorPhasePoly Nc a N) * pgFun q x := by
        simp [pgFun, map_mul, mul_assoc]
      rw [hpg, ← sub_mul]
    rw [heq]
    have hsub : Tendsto (fun N =>
        MvPolynomial.eval (fun j : Fin (3 + 3 * Nc) => ((x j : ℝ) : ℂ))
          (ymTaylorPhasePoly Nc a N) - ymTranslationPhase Nc a x) atTop (nhds 0) := by
      simpa using (tendsto_eval_ymTaylorPhasePoly Nc a x).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ymTranslationPhase Nc a x) atTop _)
    have hnorm := ((hsub.mul_const (pgFun q x)).norm).pow 2
    simpa using hnorm
  have hInt := MeasureTheory.tendsto_integral_of_dominated_convergence _
    hF_meas hint hF_bound hF_lim
  simp only [integral_zero] at hInt
  have hsq_norm : ∀ N,
      ‖pgLp (ymTaylorPhasePoly Nc a N * q) - ymMomContTranslationU Nc a (pgLp q)‖ ^ 2 =
        ∫ x : Vd (3 + 3 * Nc), F N x := by
    intro N
    let dLp : L2d (3 + 3 * Nc) :=
      pgLp (ymTaylorPhasePoly Nc a N * q) - ymMomContTranslationU Nc a (pgLp q)
    have hcoe : (dLp : Vd (3 + 3 * Nc) → ℂ) =ᵐ[volume]
        fun x => pgFun (ymTaylorPhasePoly Nc a N * q) x -
          ymTranslationPhase Nc a x * pgFun q x := by
      filter_upwards [Lp.coeFn_sub (pgLp (ymTaylorPhasePoly Nc a N * q))
          (ymMomContTranslationU Nc a (pgLp q)),
        pgLp_coeFn (ymTaylorPhasePoly Nc a N * q),
        ymMomContTranslationU_coeFn Nc a (pgLp q), pgLp_coeFn q] with x hsub hp hm hq
      rw [hsub, Pi.sub_apply, hp, hm, hq]
    have hre : ‖dLp‖ ^ 2 = RCLike.re ⟪dLp, dLp⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ dLp
    have hin : ⟪dLp, dLp⟫_ℂ = ∫ x : Vd (3 + 3 * Nc), ((F N x : ℝ) : ℂ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, RCLike.inner_apply', Complex.conj_mul']
      simp [F]
    rw [hre, hin, integral_complex_ofReal]
    simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tend : Tendsto
      (fun N => Real.sqrt
        (‖pgLp (ymTaylorPhasePoly Nc a N * q) - ymMomContTranslationU Nc a (pgLp q)‖ ^ 2))
      atTop (nhds (Real.sqrt 0)) := by
    refine Continuous.tendsto Real.continuous_sqrt 0 |>.comp ?_
    simpa only [hsq_norm] using hInt
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_tend

set_option maxHeartbeats 800000 in
-- Polynomial-Gaussian graph closure for `ymMomContModel` needs extra heartbeats.
private theorem ymMomContTranslationU_core_mem_clGraph (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ)
    (v : polyGaussCore (d := 3 + 3 * Nc)) :
    ((ymMomContTranslationU Nc a (v : L2d (3 + 3 * Nc)),
        ymMomContTranslationU Nc a ((ymMomContModel Nc g fabc).innerHam v)) :
      L2d (3 + 3 * Nc) × L2d (3 + 3 * Nc)) ∈
      clGraph (ymMomContModel Nc g fabc).innerHam := by
  set q := (coreRepPoly (3 + 3 * Nc)).equiv.symm v with hq
  have hv : (coreRepPoly (3 + 3 * Nc)).equiv q = v := LinearEquiv.apply_symm_apply _ _
  have hv_coe : (v : L2d (3 + 3 * Nc)) = pgLp q := by
    rw [← hv]; exact congrArg Subtype.val (equiv_pgLp_d q)
  have hH_coe : (ymMomContModel Nc g fabc).innerHam v =
      pgLp (ymMomContEnergyPoly Nc g fabc q) := by
    have hv' : v = ⟨pgLp q, pgLp_mem_core q⟩ := Subtype.ext hv_coe
    rw [hv']
    exact ymMomCont_innerHam_pgLp Nc g fabc q
  have hx := tendsto_pgLp_ymTaylorPhase_mul Nc a q
  have hy := tendsto_pgLp_ymTaylorPhase_mul Nc a (ymMomContEnergyPoly Nc g fabc q)
  rw [hv_coe, hH_coe]
  refine (clGraph_isClosed (ymMomContModel Nc g fabc).innerHam).mem_of_tendsto
    (hx.prodMk_nhds hy) (Filter.Eventually.of_forall fun N => mem_clGraph_of_mem_opGraph ?_)
  have hmem := mem_opGraph (ymMomContModel Nc g fabc).innerHam
    ⟨pgLp (ymTaylorPhasePoly Nc a N * q), pgLp_mem_core _⟩
  rwa [ymMomCont_innerHam_mul_taylorPhasePoly Nc g fabc a N q] at hmem

private theorem ymMomContTranslationU_clGraph (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ)
    {x y : L2d (3 + 3 * Nc)}
    (hxy : (x, y) ∈ clGraph (ymMomContModel Nc g fabc).innerHam) :
    ((ymMomContTranslationU Nc a x, ymMomContTranslationU Nc a y) :
      L2d (3 + 3 * Nc) × L2d (3 + 3 * Nc)) ∈
      clGraph (ymMomContModel Nc g fabc).innerHam := by
  let M : L2d (3 + 3 * Nc) × L2d (3 + 3 * Nc) →
      L2d (3 + 3 * Nc) × L2d (3 + 3 * Nc) :=
    Prod.map (ymMomContTranslationU Nc a) (ymMomContTranslationU Nc a)
  have hcont : Continuous M :=
    (ymMomContTranslationU Nc a).continuous.prodMap (ymMomContTranslationU Nc a).continuous
  let S : Set (L2d (3 + 3 * Nc) × L2d (3 + 3 * Nc)) :=
    M ⁻¹' ((clGraph (ymMomContModel Nc g fabc).innerHam : Submodule ℂ _) : Set _)
  have hS : IsClosed S :=
    (clGraph_isClosed (ymMomContModel Nc g fabc).innerHam).preimage hcont
  have hsub : ∀ v : polyGaussCore (d := 3 + 3 * Nc),
      ((v : L2d (3 + 3 * Nc)), (ymMomContModel Nc g fabc).innerHam v) ∈ S :=
    fun v => ymMomContTranslationU_core_mem_clGraph Nc g fabc a v
  exact clGraph_subset_of_isClosed hS hsub hxy

/-- Spatial translation preserves the closed domain of `ymMomContModel.innerHam`. -/
theorem ymMomContTranslationU_mem_clDom (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ)
    {x : L2d (3 + 3 * Nc)} (hx : x ∈ clDom (ymMomContModel Nc g fabc).innerHam) :
    ymMomContTranslationU Nc a x ∈ clDom (ymMomContModel Nc g fabc).innerHam := by
  obtain ⟨y, hy⟩ := mem_clDom_iff.1 hx
  exact mem_clDom_iff.2
    ⟨ymMomContTranslationU Nc a y, ymMomContTranslationU_clGraph Nc g fabc a hy⟩

/-- Spatial translation intertwines the closed inner Hamiltonian `clExt` of `ymMomContModel`. -/
theorem ymMomContTranslationU_clExt (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ)
    (x : clDom (ymMomContModel Nc g fabc).innerHam) :
    clExt (ymMomContModel Nc g fabc).innerHam (polyGaussCore_dense (d := 3 + 3 * Nc))
        (ymMomCont_inner_symmetric Nc g fabc)
        ⟨ymMomContTranslationU Nc a (x : L2d (3 + 3 * Nc)),
          ymMomContTranslationU_mem_clDom Nc g fabc a x.2⟩ =
      ymMomContTranslationU Nc a
        (clExt (ymMomContModel Nc g fabc).innerHam (polyGaussCore_dense (d := 3 + 3 * Nc))
          (ymMomCont_inner_symmetric Nc g fabc) x) := by
  have hmem : ((x : L2d (3 + 3 * Nc)),
      clFun (ymMomContModel Nc g fabc).innerHam x) ∈
      clGraph (ymMomContModel Nc g fabc).innerHam :=
    clFun_spec (ymMomContModel Nc g fabc).innerHam x
  have hmemU := ymMomContTranslationU_clGraph Nc g fabc a hmem
  exact clFun_unique (polyGaussCore_dense (d := 3 + 3 * Nc))
    (ymMomCont_inner_symmetric Nc g fabc) hmemU

set_option maxHeartbeats 2000000 in
-- Unifying `ymMomContInnerFriedrichsUSA` and `ymMomContTranslationU` closure domains.
/-- **Spatial translation `U(a) = exp(i a · k)` commutes unconditionally with the inner
Friedrichs Stone flow of `ymMomContModel Nc g fabc`.** -/
theorem ymMomContTranslationU_comm_innerStoneFlow (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ) (t : ℝ) :
    (ymMomContTranslationCLM Nc a).comp
        ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t) =
      ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t).comp
        (ymMomContTranslationCLM Nc a) := by
  let T := ymMomContInnerFriedrichsUSA Nc g fabc
  let Ua := ymMomContTranslationCLM Nc a
  let UaInv := ymMomContTranslationCLM Nc (-a)
  have hL : Ua.comp UaInv = 1 := ContinuousLinearMap.ext fun x => by
    change ymMomContTranslationU Nc a (ymMomContTranslationU Nc (-a) x) = x
    rw [← ymMomContTranslationU_add, add_neg_cancel, ymMomContTranslationU_zero]
  have hR : UaInv.comp Ua = 1 := ContinuousLinearMap.ext fun x => by
    change ymMomContTranslationU Nc (-a) (ymMomContTranslationU Nc a x) = x
    rw [← ymMomContTranslationU_add, neg_add_cancel, ymMomContTranslationU_zero]
  obtain ⟨hdom, hval⟩ := ymMomCont_inner_unique_selfAdjointExtension Nc g fabc
    (ymMomContInnerFriedrichs_isSelfAdjointExtension Nc g fabc)
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ (ymMomCont_inner_esa Nc g fabc)⟩
  let V : ℝ → L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) :=
    fun s => Ua.comp ((T.stoneU s).comp UaInv)
  have hV_eq : ∀ s, V s = T.stoneU s := by
    refine eq_stoneU_of_dense_core (T := T)
      (D := clDom (ymMomContModel Nc g fabc).innerHam)
      (polyGaussCore_dense (d := 3 + 3 * Nc) |>.mono fun v hv => coe_mem_clDom _ ⟨v, hv⟩)
      ?_ ?_
    · change Ua * (T.stoneU 0 * UaInv) = 1
      rw [T.stoneU_zero, one_mul]
      exact hL
    · intro x s
      have hdom_iff : ∀ z : L2d (3 + 3 * Nc),
          z ∈ T.domain ↔ z ∈ clDom (ymMomContModel Nc g fabc).innerHam :=
        fun z => by rw [hdom]
      have hxInv_cl : UaInv (x : L2d (3 + 3 * Nc)) ∈
          clDom (ymMomContModel Nc g fabc).innerHam :=
        ymMomContTranslationU_mem_clDom Nc g fabc (-a) x.2
      have hxInv_dom : UaInv (x : L2d (3 + 3 * Nc)) ∈ T.domain :=
        (hdom_iff _).mpr hxInv_cl
      have h_ut : T.stoneU s (UaInv (x : L2d (3 + 3 * Nc))) ∈ T.domain :=
        T.stoneU_mem_domain s ⟨UaInv (x : L2d (3 + 3 * Nc)), hxInv_dom⟩
      have hder := T.hasDerivAt_stoneU ⟨UaInv (x : L2d (3 + 3 * Nc)), hxInv_dom⟩ s
      have hut_cl : T.stoneU s (UaInv (x : L2d (3 + 3 * Nc))) ∈
          clDom (ymMomContModel Nc g fabc).innerHam :=
        (hdom_iff _).mp h_ut
      have hV_cl : Ua (T.stoneU s (UaInv (x : L2d (3 + 3 * Nc)))) ∈
          clDom (ymMomContModel Nc g fabc).innerHam :=
        ymMomContTranslationU_mem_clDom Nc g fabc a hut_cl
      have hV_dom : V s (x : L2d (3 + 3 * Nc)) ∈ T.domain := by
        change Ua (T.stoneU s (UaInv (x : L2d (3 + 3 * Nc)))) ∈ T.domain
        exact (hdom_iff _).mpr hV_cl
      refine ⟨hV_dom, ?_⟩
      have hder' : HasDerivAt
          (fun r => T.stoneU r (UaInv (x : L2d (3 + 3 * Nc))))
          ((-Complex.I) • T.op ⟨T.stoneU s (UaInv (x : L2d (3 + 3 * Nc))), h_ut⟩) s := by
        rw [map_smul, ← T.stoneU_op s ⟨UaInv (x : L2d (3 + 3 * Nc)), hxInv_dom⟩] at hder
        exact hder
      have hderiv_V : HasDerivAt
          (fun r => Ua (T.stoneU r (UaInv (x : L2d (3 + 3 * Nc)))))
          (Ua ((-Complex.I) •
            T.op ⟨T.stoneU s (UaInv (x : L2d (3 + 3 * Nc))), h_ut⟩)) s :=
        (Ua.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder'
      have hval_ut := hval _ h_ut hut_cl
      have hval_V := hval _ hV_dom hV_cl
      have hcomm := ymMomContTranslationU_clExt Nc g fabc a
        ⟨T.stoneU s (UaInv (x : L2d (3 + 3 * Nc))), hut_cl⟩
      have hop_V : Ua ((-Complex.I) •
            T.op ⟨T.stoneU s (UaInv (x : L2d (3 + 3 * Nc))), h_ut⟩) =
          (-Complex.I) • T.op ⟨V s (x : L2d (3 + 3 * Nc)), hV_dom⟩ := by
        rw [map_smul, hval_ut, hval_V]
        exact congrArg ((-Complex.I) • ·) hcomm.symm
      change HasDerivAt (fun r => Ua (T.stoneU r (UaInv (x : L2d (3 + 3 * Nc))))) _ s
      rwa [← hop_V]
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := congrArg
    (fun L : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) => L (Ua x)) (hV_eq t)
  have hinv : UaInv (Ua x) = x := by
    change ymMomContTranslationU Nc (-a) (ymMomContTranslationU Nc a x) = x
    rw [← ymMomContTranslationU_add, neg_add_cancel, ymMomContTranslationU_zero]
  simpa only [V, ContinuousLinearMap.comp_apply, hinv] using hx

/-- **Outer spatial-translation unitary `Γ(U(a))` on `hbosonicFock (L2dSpace (3 + 3 * Nc))`.** -/
def ymMomContOuterTranslationU (Nc : ℕ) (a : Fin 3 → ℝ) :
    hbosonicFock (L2dSpace (3 + 3 * Nc)) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc)) :=
  gammaBosonicEquiv (L2dSpace (3 + 3 * Nc)) (ymMomContTranslationU Nc a)

/-- Bounded continuous linear map underlying `ymMomContOuterTranslationU Nc a`. -/
abbrev ymMomContOuterTranslationCLM (Nc : ℕ) (a : Fin 3 → ℝ) :
    hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc)) :=
  (ymMomContOuterTranslationU Nc a).toLinearIsometry.toContinuousLinearMap

private theorem ymMomContOuterTranslationCLM_eq_gamma (Nc : ℕ) (a : Fin 3 → ℝ) :
    ymMomContOuterTranslationCLM Nc a =
      gammaBosonicCompleteCLM (L2dSpace (3 + 3 * Nc))
        (ymMomContTranslationCLM Nc a) (ymMomContTranslationU Nc a).norm_map := by
  ext x; rfl

theorem ymMomContOuterTranslationU_zero (Nc : ℕ)
    (Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))) :
    ymMomContOuterTranslationU Nc 0 Ψ = Ψ := by
  have hid : ymMomContTranslationCLM Nc 0 = 1 :=
    ContinuousLinearMap.ext (ymMomContTranslationU_zero Nc)
  have hdone : ymMomContOuterTranslationCLM Nc 0 = 1 := by
    rw [ymMomContOuterTranslationCLM_eq_gamma]
    exact (gammaBosonicCompleteCLM_congr_ym hid).trans
      (gammaBosonicCompleteCLM_one (L2dSpace (3 + 3 * Nc)))
  exact congrArg (fun L => L Ψ) hdone

theorem ymMomContOuterTranslationU_add (Nc : ℕ) (a b : Fin 3 → ℝ)
    (Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))) :
    ymMomContOuterTranslationU Nc (a + b) Ψ =
      ymMomContOuterTranslationU Nc a (ymMomContOuterTranslationU Nc b Ψ) := by
  have h1 : ∀ y : L2d (3 + 3 * Nc),
      ‖((ymMomContTranslationCLM Nc a).comp (ymMomContTranslationCLM Nc b)) y‖ = ‖y‖ :=
    fun y => by simp [(ymMomContTranslationU Nc a).norm_map,
      (ymMomContTranslationU Nc b).norm_map]
  have hcomp := (gammaBosonicCompleteCLM_comp' (L2dSpace (3 + 3 * Nc))
    (ymMomContTranslationCLM Nc a) (ymMomContTranslationCLM Nc b)
    (ymMomContTranslationU Nc a).norm_map (ymMomContTranslationU Nc b).norm_map h1).symm
  have heq : (ymMomContTranslationCLM Nc a).comp (ymMomContTranslationCLM Nc b) =
      ymMomContTranslationCLM Nc (a + b) :=
    ContinuousLinearMap.ext fun y => (ymMomContTranslationU_add Nc a b y).symm
  have hdone : (ymMomContOuterTranslationCLM Nc a).comp (ymMomContOuterTranslationCLM Nc b) =
      ymMomContOuterTranslationCLM Nc (a + b) := by
    rw [ymMomContOuterTranslationCLM_eq_gamma, ymMomContOuterTranslationCLM_eq_gamma,
      ymMomContOuterTranslationCLM_eq_gamma, hcomp]
    exact gammaBosonicCompleteCLM_congr_ym heq
  exact (congrArg (fun L => L Ψ) hdone).symm

theorem ymMomContOuterTranslationU_symm (Nc : ℕ) (a : Fin 3 → ℝ) :
    (ymMomContOuterTranslationU Nc a).symm = ymMomContOuterTranslationU Nc (-a) := by
  refine LinearIsometryEquiv.ext fun Ψ => ?_
  apply (ymMomContOuterTranslationU Nc a).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h2 := ymMomContOuterTranslationU_add Nc a (-a) Ψ
  rw [add_neg_cancel, ymMomContOuterTranslationU_zero] at h2
  exact h2

set_option maxHeartbeats 1000000 in
-- Composition of second-quantized maps on `hbosonicFock` uses extra heartbeats.
/-- **Outer spatial translation `Γ(U(a))` commutes unconditionally with the outer Friedrichs
Stone flow of `ymMomContModel Nc g fabc`.** -/
theorem ymMomContOuterTranslationU_comm_outerStoneFlow (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (a : Fin 3 → ℝ) (t : ℝ) :
    (ymMomContOuterTranslationCLM Nc a).comp
        ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t) =
      ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t).comp
        (ymMomContOuterTranslationCLM Nc a) := by
  let T := ymMomContInnerFriedrichsUSA Nc g fabc
  rw [ymMomCont_outerStoneFlow_eq_gammaBosonic Nc g fabc t,
    ymMomContOuterTranslationCLM_eq_gamma]
  have hPU : ∀ x, ‖((ymMomContTranslationCLM Nc a).comp (T.stoneU t)) x‖ = ‖x‖ :=
    fun x => by
      change ‖ymMomContTranslationU Nc a (T.stoneU t x)‖ = ‖x‖
      rw [(ymMomContTranslationU Nc a).norm_map, T.norm_stoneU_apply t x]
  have hUP : ∀ x, ‖((T.stoneU t).comp (ymMomContTranslationCLM Nc a)) x‖ = ‖x‖ :=
    fun x => by
      change ‖T.stoneU t (ymMomContTranslationU Nc a x)‖ = ‖x‖
      rw [T.norm_stoneU_apply t _, (ymMomContTranslationU Nc a).norm_map]
  rw [← gammaBosonicCompleteCLM_comp' (L2dSpace (3 + 3 * Nc))
      (ymMomContTranslationCLM Nc a) (T.stoneU t)
      (ymMomContTranslationU Nc a).norm_map (T.norm_stoneU_apply t) hPU,
    ← gammaBosonicCompleteCLM_comp' (L2dSpace (3 + 3 * Nc))
      (T.stoneU t) (ymMomContTranslationCLM Nc a)
      (T.norm_stoneU_apply t) (ymMomContTranslationU Nc a).norm_map hUP]
  exact gammaBosonicCompleteCLM_congr_ym
    (ymMomContTranslationU_comm_innerStoneFlow Nc g fabc a t)

private theorem rotPoly_ymMomContColor_X_k {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (t : ℝ) (i : Fin 3) :
    rotPoly (ymMomContColorMat G d t) (X (kCoord Nc i)) = X (kCoord Nc i) := by
  unfold rotPoly
  rw [MvPolynomial.aeval_X]
  rw [Finset.sum_eq_single (kCoord Nc i)]
  · simp [ymMomContColorMat_kk]
  · intro m _ hm
    obtain ⟨s, hs⟩ := finSumFinEquiv.surjective m
    cases s with
    | inl j =>
        have hji : j ≠ i := fun h => hm (by rw [← hs, h]; rfl)
        rw [← hs]
        change C ((ymMomContColorMat G d t (kCoord Nc j) (kCoord Nc i) : ℝ) : ℂ) *
          X (kCoord Nc j) = (0 : YmMomContPoly Nc)
        rw [ymMomContColorMat_kk, if_neg hji]
        simp only [Complex.ofReal_zero, map_zero, zero_mul]
    | inr p =>
        let q := finProdFinEquiv.symm p
        have hmq : m = aCoord Nc q.1 q.2 := by
          rw [← hs]; unfold aCoord
          have hqp : finProdFinEquiv q = p := finProdFinEquiv.apply_symm_apply p
          rw [hqp]
        rw [hmq, ymMomContColorMat_ak]
        simp only [Complex.ofReal_zero, map_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private theorem rotPoly_ymMomContColor_taylorPhase {Nc : ℕ} (G : GaugeAlgebra Nc)
    (d : Fin Nc) (t : ℝ) (a : Fin 3 → ℝ) (N : ℕ) :
    rotPoly (ymMomContColorMat G d t) (ymTaylorPhasePoly Nc a N) =
      ymTaylorPhasePoly Nc a N := by
  have hlin : rotPoly (ymMomContColorMat G d t) (ymMomLinPoly Nc a) =
      ymMomLinPoly Nc a := by
    unfold ymMomLinPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, rotPoly_ymMomContColor_X_k]
  unfold ymTaylorPhasePoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_pow, map_smul, hlin]

/-- **Spatial translations commute unconditionally with global `SU(N)` colour rotations** on
`L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
theorem ymMomContTranslationU_comm_colorFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (t : ℝ) (a : Fin 3 → ℝ) :
    (ymMomContTranslationCLM Nc a).comp
        (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap =
      (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        (ymMomContTranslationCLM Nc a) := by
  have hcont₁ : Continuous fun x : L2d (3 + 3 * Nc) =>
      ymMomContTranslationU Nc a (ymMomContColorFlowOp G d t x) :=
    (ymMomContTranslationU Nc a).continuous.comp (ymMomContColorFlowOp G d t).continuous
  have hcont₂ : Continuous fun x : L2d (3 + 3 * Nc) =>
      ymMomContColorFlowOp G d t (ymMomContTranslationU Nc a x) :=
    (ymMomContColorFlowOp G d t).continuous.comp (ymMomContTranslationU Nc a).continuous
  have hcore : Set.EqOn
      (fun x : L2d (3 + 3 * Nc) =>
        ymMomContTranslationU Nc a (ymMomContColorFlowOp G d t x))
      (fun x : L2d (3 + 3 * Nc) =>
        ymMomContColorFlowOp G d t (ymMomContTranslationU Nc a x))
      (polyGaussCore (d := 3 + 3 * Nc)) := by
    intro x ⟨q, hq⟩
    rw [← hq]
    have hL : Tendsto
        (fun N => pgLp (ymTaylorPhasePoly Nc a N *
          rotPoly (ymMomContColorMat G d t) q))
        atTop
        (nhds (ymMomContTranslationU Nc a (ymMomContColorFlowOp G d t (pgLp q)))) := by
      rw [ymMomContColorFlowOp_pgLp]
      exact tendsto_pgLp_ymTaylorPhase_mul Nc a (rotPoly (ymMomContColorMat G d t) q)
    have hR : Tendsto
        (fun N => ymMomContColorFlowOp G d t (pgLp (ymTaylorPhasePoly Nc a N * q)))
        atTop
        (nhds (ymMomContColorFlowOp G d t (ymMomContTranslationU Nc a (pgLp q)))) :=
      ((ymMomContColorFlowOp G d t).continuous.tendsto _).comp
        (tendsto_pgLp_ymTaylorPhase_mul Nc a q)
    have hEq : ∀ N,
        pgLp (ymTaylorPhasePoly Nc a N * rotPoly (ymMomContColorMat G d t) q) =
          ymMomContColorFlowOp G d t (pgLp (ymTaylorPhasePoly Nc a N * q)) := by
      intro N
      rw [ymMomContColorFlowOp_pgLp, map_mul, rotPoly_ymMomContColor_taylorPhase]
    exact tendsto_nhds_unique hL (by simpa only [← hEq] using hR)
  refine ContinuousLinearMap.ext fun x => ?_
  exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ hcont₂ hcore) x

/-- **Outer spatial translations `Γ(U(a))` commute unconditionally with outer global `SU(N)`
colour rotations.** -/
theorem ymMomContOuterTranslationU_comm_outerColorFlow {Nc : ℕ} (G : GaugeAlgebra Nc)
    (d : Fin Nc) (t : ℝ) (a : Fin 3 → ℝ) :
    (ymMomContOuterTranslationCLM Nc a).comp
        (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap =
      (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        (ymMomContOuterTranslationCLM Nc a) := by
  let Ua := ymMomContTranslationCLM Nc a
  let Rc := (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap
  have h1 : ∀ x, ‖(Ua.comp Rc) x‖ = ‖x‖ :=
    fun x => by simp [Ua, Rc, (ymMomContTranslationU Nc a).norm_map,
      (ymMomContColorFlowOp G d t).norm_map]
  have h2 : ∀ x, ‖(Rc.comp Ua) x‖ = ‖x‖ :=
    fun x => by simp [Ua, Rc, (ymMomContTranslationU Nc a).norm_map,
      (ymMomContColorFlowOp G d t).norm_map]
  have hA : ymMomContOuterTranslationCLM Nc a =
      gammaBosonicCompleteCLM (L2dSpace (3 + 3 * Nc)) Ua
        (ymMomContTranslationU Nc a).norm_map := rfl
  have hB : (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap =
      gammaBosonicCompleteCLM (L2dSpace (3 + 3 * Nc)) Rc
        (ymMomContColorFlowOp G d t).norm_map := rfl
  rw [hA, hB,
    ← gammaBosonicCompleteCLM_comp' (L2dSpace (3 + 3 * Nc)) Ua Rc
      (ymMomContTranslationU Nc a).norm_map (ymMomContColorFlowOp G d t).norm_map h1,
    ← gammaBosonicCompleteCLM_comp' (L2dSpace (3 + 3 * Nc)) Rc Ua
      (ymMomContColorFlowOp G d t).norm_map (ymMomContTranslationU Nc a).norm_map h2]
  exact gammaBosonicCompleteCLM_congr_ym (ymMomContTranslationU_comm_colorFlow G d t a)

/-! ## Part 2 — Dirac momentum-constraint obstructions & `DensityMix` invariance for QYM -/

private theorem volume_coord_slice_zero_d {d : ℕ} (j : Fin d) (r : ℝ) :
    (volume : Measure (Vd d)) {x : Vd d | x j = r} = 0 := by
  let B : Set (Fin d → ℝ) :=
    Set.univ.pi fun i : Fin d => if i = j then ({r} : Set ℝ) else Set.univ
  have hpre : MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' {x : Vd d | x j = r} = B := by
    ext f
    simp only [Set.mem_preimage, Set.mem_setOf_eq, B, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi; change f i = r at h; simp [h]
      · simp [hi]
    · intro h
      have hj := h j
      simp only [ite_true, Set.mem_singleton_iff] at hj
      exact hj
  have hmp := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (s := {x : Vd d | x j = r})
    (measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
      measurable_const).nullMeasurableSet
  have hvB : (volume : Measure (Fin d → ℝ)) B = 0 := by
    rw [volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hpre' : (WithLp.toLp 2) ⁻¹' {x : Vd d | x j = r} = B := hpre
  rw [← hmp, hpre', hvB]

private theorem measure_phase_eq_const_zero_ym (Nc : ℕ) (c : ℂ) :
    (volume : Measure (Vd (3 + 3 * Nc)))
      {x : Vd (3 + 3 * Nc) |
        Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) = c} = 0 := by
  by_cases hne : ({x : Vd (3 + 3 * Nc) |
      Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) = c}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : {x : Vd (3 + 3 * Nc) |
        Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) = c} ⊆
        ⋃ m : ℤ, {x : Vd (3 + 3 * Nc) |
          x (kCoord Nc 0) = x₀ (kCoord Nc 0) + 2 * Real.pi * (m : ℝ)} := by
      intro x hx
      have hratio :
          Complex.exp (Complex.I * (((x (kCoord Nc 0) - x₀ (kCoord Nc 0) : ℝ) : ℂ))) = 1 := by
        have h1 : Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) = c := hx
        have h0 : Complex.exp (Complex.I * ((x₀ (kCoord Nc 0) : ℝ) : ℂ)) = c := hx₀
        rw [show Complex.I * (((x (kCoord Nc 0) - x₀ (kCoord Nc 0) : ℝ) : ℂ)) =
            Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ) -
              Complex.I * ((x₀ (kCoord Nc 0) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_sub, h1, h0, div_self]
        rw [← h0]
        exact Complex.exp_ne_zero _
      have hexp :
          Complex.exp (((x (kCoord Nc 0) - x₀ (kCoord Nc 0) : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm Complex.I] using hratio
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨m, hm⟩ := hexp
      have hmul := congrArg (· / Complex.I) hm
      have hC : ((x (kCoord Nc 0) - x₀ (kCoord Nc 0) : ℝ) : ℂ) =
          ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
        calc ((x (kCoord Nc 0) - x₀ (kCoord Nc 0) : ℝ) : ℂ)
            = (((x (kCoord Nc 0) - x₀ (kCoord Nc 0) : ℝ) : ℂ) * Complex.I) / Complex.I := by
              rw [mul_div_cancel_right₀ _ Complex.I_ne_zero]
          _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) / Complex.I := hmul
          _ = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
              push_cast
              rw [show (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
                  (2 * ↑Real.pi * (m : ℂ)) * Complex.I by ring,
                mul_div_cancel_right₀ _ Complex.I_ne_zero]
      have hR : x (kCoord Nc 0) - x₀ (kCoord Nc 0) = 2 * Real.pi * (m : ℝ) :=
        Complex.ofReal_injective hC
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      change x (kCoord Nc 0) = x₀ (kCoord Nc 0) + 2 * Real.pi * (m : ℝ)
      linarith
    exact measure_mono_null hsub
      (measure_iUnion_null fun m =>
        volume_coord_slice_zero_d (kCoord Nc 0) (x₀ (kCoord Nc 0) + 2 * Real.pi * (m : ℝ)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private theorem eq_zero_of_mul_ymPhase_sub_const_ae (Nc : ℕ) (c : ℂ)
    (ψ : L2d (3 + 3 * Nc))
    (hae : ∀ᵐ x ∂(volume : Measure (Vd (3 + 3 * Nc))),
      (Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) - c) *
        (ψ : Vd (3 + 3 * Nc) → ℂ) x = 0) :
    ψ = 0 := by
  have hnull := measure_phase_eq_const_zero_ym Nc c
  have hnot : ∀ᵐ x ∂(volume : Measure (Vd (3 + 3 * Nc))),
      Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) ≠ c := by
    rw [ae_iff]
    simpa [not_not] using hnull
  have hψ : ∀ᵐ x ∂(volume : Measure (Vd (3 + 3 * Nc))),
      (ψ : Vd (3 + 3 * Nc) → ℂ) x = 0 := by
    filter_upwards [hae, hnot] with x hx hne
    rcases mul_eq_zero.mp hx with h0 | hψ0
    · exact absurd (sub_eq_zero.mp h0) hne
    · exact hψ0
  exact MeasureTheory.Lp.ext
    (Filter.EventuallyEq.trans hψ (Lp.coeFn_zero ℂ 2 volume).symm)

/-- **Dirac momentum-constraint obstruction (vector form) for QYM**: no nonzero vector in
`L²(ℝ³_k × ℝ^{3 Nc}_A)` is invariant under all spatial translations `U(a)`. -/
theorem ymMomCont_no_translation_invariant_nonzero_vector (Nc : ℕ)
    (ψ : L2d (3 + 3 * Nc))
    (hinv : ∀ a : Fin 3 → ℝ, ymMomContTranslationU Nc a ψ = ψ) : ψ = 0 := by
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hae : ∀ᵐ x ∂(volume : Measure (Vd (3 + 3 * Nc))),
      (Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) - 1) *
        (ψ : Vd (3 + 3 * Nc) → ℂ) x = 0 := by
    have hcoe : ((ymMomContTranslationU Nc e₀ ψ : L2d (3 + 3 * Nc)) :
        Vd (3 + 3 * Nc) → ℂ) =ᵐ[volume] (ψ : Vd (3 + 3 * Nc) → ℂ) :=
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : L2d (3 + 3 * Nc) => (f : Vd (3 + 3 * Nc) → ℂ)) (hinv e₀))
    filter_upwards [ymMomContTranslationU_coeFn Nc e₀ ψ, hcoe] with x hx1 hx2
    have hphase : ymTranslationPhase Nc e₀ x =
        Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) := by
      simp [ymTranslationPhase, e₀, Fin.sum_univ_three]
    rw [hx1, hphase] at hx2
    linear_combination hx2
  exact eq_zero_of_mul_ymPhase_sub_const_ae Nc 1 ψ hae

set_option maxHeartbeats 800000 in
-- `L2d (3 + 3 * Nc)` inner-product rewriting uses extra heartbeats.
/-- **Dirac momentum-constraint obstruction (pure-state projector form) for QYM**: for `ψ ≠ 0`,
no pure projector `|ψ⟩⟨ψ|` commutes with all spatial translations `U(a)`. -/
theorem ymMomCont_pure_projector_not_translation_invariant (Nc : ℕ)
    {ψ : L2d (3 + 3 * Nc)} (hψ : ψ ≠ 0) :
    ¬ (∀ a : Fin 3 → ℝ,
      (ymMomContTranslationCLM Nc a).comp (rankOneProj ψ) =
        (rankOneProj ψ).comp (ymMomContTranslationCLM Nc a)) := by
  intro hcomm
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have heq := congrArg
    (fun L : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) => L ψ) (hcomm e₀)
  simp only [ContinuousLinearMap.comp_apply, rankOneProj_apply] at heq
  rw [map_smul] at heq
  have hnorm_sq : ((‖ψ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
    exact_mod_cast pow_ne_zero 2 hn
  have hinner_self : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ ψ
  rw [hinner_self] at heq
  let c : ℂ := ⟪ψ, ymMomContTranslationU Nc e₀ ψ⟫_ℂ / ((‖ψ‖ ^ 2 : ℝ) : ℂ)
  have hU_eigen : ymMomContTranslationU Nc e₀ ψ = c • ψ := by
    have hmul := congrArg (((‖ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ • ·) heq
    have h1 : ((‖ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        (((‖ψ‖ ^ 2 : ℝ) : ℂ) • ymMomContTranslationU Nc e₀ ψ) =
        ymMomContTranslationU Nc e₀ ψ := by
      rw [smul_smul, inv_mul_cancel₀ hnorm_sq, one_smul]
    have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ • (⟪ψ, ymMomContTranslationU Nc e₀ ψ⟫_ℂ • ψ) =
        c • ψ := by
      rw [smul_smul]
      congr 1
      dsimp only [c]
      ring
    exact h1.symm.trans (hmul.trans h2)
  have hae : ∀ᵐ x ∂(volume : Measure (Vd (3 + 3 * Nc))),
      (Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) - c) *
        (ψ : Vd (3 + 3 * Nc) → ℂ) x = 0 := by
    filter_upwards [ymMomContTranslationU_coeFn Nc e₀ ψ,
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : L2d (3 + 3 * Nc) => (f : Vd (3 + 3 * Nc) → ℂ)) hU_eigen),
      Lp.coeFn_smul c ψ] with x hx1 hx2 hxsm
    have hphase : ymTranslationPhase Nc e₀ x =
        Complex.exp (Complex.I * ((x (kCoord Nc 0) : ℝ) : ℂ)) := by
      simp [ymTranslationPhase, e₀, Fin.sum_univ_three]
    rw [hx1, hphase] at hx2
    rw [hxsm, Pi.smul_apply, smul_eq_mul] at hx2
    linear_combination hx2
  exact hψ (eq_zero_of_mul_ymPhase_sub_const_ae Nc c ψ hae)

/-- **Plane-wave / constant-in-`k` states leave `L²(ℝ³_k × ℝ^{3 Nc}_A)`**: any square-integrable
function depending only on the gauge-field coordinates `A_{j,a}` must vanish a.e. -/
theorem ymMomCont_const_k_not_square_integrable (Nc : ℕ)
    (f : Vd (3 + 3 * Nc) → ℂ)
    (hdep : ∀ x y : Vd (3 + 3 * Nc),
      (∀ (j : Fin 3) (a : Fin Nc), x (aCoord Nc j a) = y (aCoord Nc j a)) → f x = f y)
    (hmem : MemLp f 2 (volume : Measure (Vd (3 + 3 * Nc)))) :
    f =ᵐ[volume] 0 := by
  let Q : ℤ → ℤ → ℤ → Set (Vd (3 + 3 * Nc)) := fun n₁ n₂ n₃ =>
    {x : Vd (3 + 3 * Nc) |
      (x (kCoord Nc 0) ∈ Set.Ico (n₁ : ℝ) (n₁ + 1) ∧
        x (kCoord Nc 1) ∈ Set.Ico (n₂ : ℝ) (n₂ + 1)) ∧
      x (kCoord Nc 2) ∈ Set.Ico (n₃ : ℝ) (n₃ + 1)}
  have hQ_meas : ∀ n₁ n₂ n₃ : ℤ, MeasurableSet (Q n₁ n₂ n₃) := fun n₁ n₂ n₃ =>
    ((measurableSet_Ico.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin (3 + 3 * Nc) => ℝ)
          (kCoord Nc 0)).measurable).inter
      (measurableSet_Ico.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin (3 + 3 * Nc) => ℝ)
          (kCoord Nc 1)).measurable)).inter
      (measurableSet_Ico.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin (3 + 3 * Nc) => ℝ)
          (kCoord Nc 2)).measurable)
  have hint : Integrable (fun x : Vd (3 + 3 * Nc) => ‖f x‖ ^ 2)
      (volume : Measure (Vd (3 + 3 * Nc))) :=
    (memLp_two_iff_integrable_sq hmem.norm.aestronglyMeasurable).mp hmem.norm
  have hshift_int : ∀ n₁ n₂ n₃ : ℤ,
      ∫ x in Q n₁ n₂ n₃, ‖f x‖ ^ 2 = ∫ x in Q 0 0 0, ‖f x‖ ^ 2 := by
    intro n₁ n₂ n₃
    let vFun : Fin (3 + 3 * Nc) → ℝ := fun r =>
      match finSumFinEquiv.symm r with
      | Sum.inl 0 => (n₁ : ℝ)
      | Sum.inl 1 => (n₂ : ℝ)
      | Sum.inl 2 => (n₃ : ℝ)
      | Sum.inr _ => 0
    let v : Vd (3 + 3 * Nc) := MeasurableEquiv.toLp 2 (Fin (3 + 3 * Nc) → ℝ) vFun
    have hvk0 : v (kCoord Nc 0) = (n₁ : ℝ) := by
      change vFun (kCoord Nc 0) = _; simp [vFun, kCoord]
    have hvk1 : v (kCoord Nc 1) = (n₂ : ℝ) := by
      change vFun (kCoord Nc 1) = _; simp [vFun, kCoord]
    have hvk2 : v (kCoord Nc 2) = (n₃ : ℝ) := by
      change vFun (kCoord Nc 2) = _; simp [vFun, kCoord]
    have hva : ∀ j a, v (aCoord Nc j a) = 0 := by
      intro j a; change vFun (aCoord Nc j a) = _; simp [vFun, aCoord]
    have hmp : MeasurePreserving (fun x : Vd (3 + 3 * Nc) => x + v) volume volume :=
      measurePreserving_add_right volume v
    have hpre : (fun x : Vd (3 + 3 * Nc) => x + v) ⁻¹' Q n₁ n₂ n₃ = Q 0 0 0 := by
      ext x
      simp only [Set.mem_preimage, Q, Set.mem_setOf_eq, Int.cast_zero, zero_add]
      change (((x (kCoord Nc 0) + v (kCoord Nc 0)) ∈ _ ∧
          (x (kCoord Nc 1) + v (kCoord Nc 1)) ∈ _) ∧
        (x (kCoord Nc 2) + v (kCoord Nc 2)) ∈ _) ↔ _
      rw [hvk0, hvk1, hvk2]
      refine and_congr (and_congr ?_ ?_) ?_ <;>
        exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight v).measurableEmbedding
      (fun x => ‖f x‖ ^ 2) (Q n₁ n₂ n₃), hpre]
    refine setIntegral_congr_fun (hQ_meas 0 0 0) fun x _ => ?_
    have hxa : ∀ j a, (x + v) (aCoord Nc j a) = x (aCoord Nc j a) := by
      intro j a
      change x (aCoord Nc j a) + v (aCoord Nc j a) = x (aCoord Nc j a)
      rw [hva j a, add_zero]
    rw [hdep (x + v) x hxa]
  have hN : ∀ N : ℕ,
      (N : ℝ) * (∫ x in Q 0 0 0, ‖f x‖ ^ 2) ≤ ∫ x : Vd (3 + 3 * Nc), ‖f x‖ ^ 2 := by
    intro N
    have hdisj : Pairwise (Function.onFun Disjoint fun n : Fin N => Q (n : ℤ) 0 0) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have h1 : (i : ℝ) ≤ x (kCoord Nc 0) ∧ x (kCoord Nc 0) < (i : ℝ) + 1 := by
        simpa using hxi.1.1
      have h2 : (j : ℝ) ≤ x (kCoord Nc 0) ∧ x (kCoord Nc 0) < (j : ℝ) + 1 := by
        simpa using hxj.1.1
      have hne : (i : ℤ) ≠ (j : ℤ) := fun h => hij (Fin.ext (by exact_mod_cast h))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
    have hsum : ∫ x in (⋃ n : Fin N, Q (n : ℤ) 0 0), ‖f x‖ ^ 2 =
        ∑ n : Fin N, ∫ x in Q (n : ℤ) 0 0, ‖f x‖ ^ 2 :=
      (integral_iUnion (ι := Fin N) (fun n : Fin N => hQ_meas (n : ℤ) 0 0) hdisj
        hint.integrableOn).trans (tsum_fintype _)
    calc (N : ℝ) * (∫ x in Q 0 0 0, ‖f x‖ ^ 2)
        = ∑ _ : Fin N, ∫ x in Q 0 0 0, ‖f x‖ ^ 2 := by simp
      _ = ∑ n : Fin N, ∫ x in Q (n : ℤ) 0 0, ‖f x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => (hshift_int (n : ℤ) 0 0).symm
      _ = ∫ x in (⋃ n : Fin N, Q (n : ℤ) 0 0), ‖f x‖ ^ 2 := hsum.symm
      _ ≤ ∫ x : Vd (3 + 3 * Nc), ‖f x‖ ^ 2 :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hzero0 : ∫ x in Q 0 0 0, ‖f x‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ x in Q 0 0 0, ‖f x‖ ^ 2 :=
      setIntegral_nonneg (hQ_meas 0 0 0) fun x _ => sq_nonneg _
    by_contra hpos
    have hpos' : 0 < ∫ x in Q 0 0 0, ‖f x‖ ^ 2 := lt_of_le_of_ne hnn (Ne.symm hpos)
    obtain ⟨N, hgt⟩ :=
      exists_nat_gt ((∫ x : Vd (3 + 3 * Nc), ‖f x‖ ^ 2) / (∫ x in Q 0 0 0, ‖f x‖ ^ 2))
    have hmul : ∫ x : Vd (3 + 3 * Nc), ‖f x‖ ^ 2 <
        (N : ℝ) * (∫ x in Q 0 0 0, ‖f x‖ ^ 2) := (div_lt_iff₀ hpos').mp hgt
    linarith [hN N]
  have hzeroQ : ∀ n₁ n₂ n₃ : ℤ, ∀ᵐ x ∂(volume.restrict (Q n₁ n₂ n₃)), f x = 0 := by
    intro n₁ n₂ n₃
    have hint0 : ∫ x in Q n₁ n₂ n₃, ‖f x‖ ^ 2 = 0 := (hshift_int n₁ n₂ n₃).trans hzero0
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg (‖f x‖)) hint.integrableOn).mp hint0
    filter_upwards [hae] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have huniv : (⋃ n : ℤ × ℤ × ℤ, Q n.1 n.2.1 n.2.2) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, Set.mem_setOf_eq]
    refine ⟨(⌊x (kCoord Nc 0)⌋, ⌊x (kCoord Nc 1)⌋, ⌊x (kCoord Nc 2)⌋), ?_⟩
    exact ⟨⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩,
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hnull : (volume : Measure (Vd (3 + 3 * Nc)))
      {x : Vd (3 + 3 * Nc) | ¬ f x = (0 : Vd (3 + 3 * Nc) → ℂ) x} =
      (volume : Measure (Vd (3 + 3 * Nc)))
        (⋃ n : ℤ × ℤ × ℤ,
          Q n.1 n.2.1 n.2.2 ∩
            {x : Vd (3 + 3 * Nc) | ¬ f x = (0 : Vd (3 + 3 * Nc) → ℂ) x}) := by
    congr 1
    rw [← Set.iUnion_inter, huniv, Set.univ_inter]
  rw [hnull]
  refine measure_iUnion_null fun n => ?_
  have hae' := hzeroQ n.1 n.2.1 n.2.2
  rw [ae_restrict_iff' (hQ_meas n.1 n.2.1 n.2.2)] at hae'
  rw [ae_iff] at hae'
  convert hae' using 2
  ext x
  simp [Set.mem_inter_iff]

/-- Translation-averaged (position-diagonal proxy) density operator on
`L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
def ymTranslationMix (Nc : ℕ) (n : ℕ) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (ψ : L2d (3 + 3 * Nc)) :
    DensityMix (L2d (3 + 3 * Nc)) where
  size := n
  weight := w
  state := fun j => ymMomContTranslationU Nc (a j) ψ
  weight_nonneg := hw0
  weight_sum := hw1

/-- Outer Fock translation-averaged density operator on `hbosonicFock (L2dSpace (3 + 3 * Nc))`. -/
def ymOuterTranslationMix (Nc : ℕ) (n : ℕ) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))) :
    DensityMix (hbosonicFock (L2dSpace (3 + 3 * Nc))) where
  size := n
  weight := w
  state := fun j => ymMomContOuterTranslationU Nc (a j) Ψ
  weight_nonneg := hw0
  weight_sum := hw1

theorem ymTranslationMix_exp_eq_of_comm (Nc : ℕ) (n : ℕ) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (a : Fin n → (Fin 3 → ℝ))
    (ψ : L2d (3 + 3 * Nc)) (A : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc))
    (hcomm : ∀ v : Fin 3 → ℝ,
      (ymMomContTranslationCLM Nc v).comp A = A.comp (ymMomContTranslationCLM Nc v)) :
    (ymTranslationMix Nc n w hw0 hw1 a ψ).exp A = ⟪ψ, A ψ⟫_ℂ := by
  unfold DensityMix.exp ymTranslationMix
  dsimp only
  have hterm : ∀ j : Fin n,
      ⟪ymMomContTranslationU Nc (a j) ψ,
        A (ymMomContTranslationU Nc (a j) ψ)⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
    intro j
    have hc := congrArg
      (fun L : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) => L ψ) (hcomm (a j)).symm
    change A (ymMomContTranslationU Nc (a j) ψ) =
      ymMomContTranslationU Nc (a j) (A ψ) at hc
    rw [hc]
    exact (ymMomContTranslationU Nc (a j)).inner_map_map ψ (A ψ)
  simp_rw [hterm, ← Finset.sum_mul]
  have hwC : (∑ j : Fin n, (w j : ℂ)) = 1 := by exact_mod_cast hw1
  exact (congrArg (· * ⟪ψ, A ψ⟫_ℂ) hwC).trans (one_mul _)

theorem ymOuterTranslationMix_exp_eq_of_comm (Nc : ℕ) (n : ℕ) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (a : Fin n → (Fin 3 → ℝ))
    (Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc)))
    (A : hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc)))
    (hcomm : ∀ v : Fin 3 → ℝ,
      (ymMomContOuterTranslationCLM Nc v).comp A =
        A.comp (ymMomContOuterTranslationCLM Nc v)) :
    (ymOuterTranslationMix Nc n w hw0 hw1 a Ψ).exp A = ⟪Ψ, A Ψ⟫_ℂ := by
  unfold DensityMix.exp ymOuterTranslationMix
  dsimp only
  have hterm : ∀ j : Fin n,
      ⟪ymMomContOuterTranslationU Nc (a j) Ψ,
        A (ymMomContOuterTranslationU Nc (a j) Ψ)⟫_ℂ = ⟪Ψ, A Ψ⟫_ℂ := by
    intro j
    have hc := congrArg
      (fun L : hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ]
        hbosonicFock (L2dSpace (3 + 3 * Nc)) => L Ψ) (hcomm (a j)).symm
    change A (ymMomContOuterTranslationU Nc (a j) Ψ) =
      ymMomContOuterTranslationU Nc (a j) (A Ψ) at hc
    rw [hc]
    exact (ymMomContOuterTranslationU Nc (a j)).inner_map_map Ψ (A Ψ)
  simp_rw [hterm, ← Finset.sum_mul]
  have hwC : (∑ j : Fin n, (w j : ℂ)) = 1 := by exact_mod_cast hw1
  exact (congrArg (· * ⟪Ψ, A Ψ⟫_ℂ) hwC).trans (one_mul _)

theorem ym_heisenberg_preserves_translation_invariant (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ)
    (A : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc))
    (hcomm : ∀ v : Fin 3 → ℝ,
      (ymMomContTranslationCLM Nc v).comp A = A.comp (ymMomContTranslationCLM Nc v)) :
    ∀ v : Fin 3 → ℝ,
      (ymMomContTranslationCLM Nc v).comp
          (((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t)).comp
            (A.comp ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t))) =
        (((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t)).comp
            (A.comp ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t))).comp
          (ymMomContTranslationCLM Nc v) := by
  intro v
  have h1 := ymMomContTranslationU_comm_innerStoneFlow Nc g fabc v (-t)
  have h2 := ymMomContTranslationU_comm_innerStoneFlow Nc g fabc v t
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  have h1x := congrArg
    (fun L : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) =>
      L (A ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t x))) h1
  have hAx := congrArg
    (fun L : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) =>
      L ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t x)) (hcomm v)
  have h2x := congrArg
    (fun L : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) => L x) h2
  simp only [ContinuousLinearMap.comp_apply] at h1x hAx h2x
  calc ymMomContTranslationCLM Nc v
        ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t)
          (A ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t x)))
      = (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t)
          (ymMomContTranslationCLM Nc v
            (A ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t x))) := h1x
    _ = (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t)
          (A (ymMomContTranslationCLM Nc v
            ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t x))) :=
        congrArg _ hAx
    _ = (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t)
          (A ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t
            (ymMomContTranslationCLM Nc v x))) :=
        congrArg (fun z => (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU (-t) (A z)) h2x

theorem ym_outer_heisenberg_preserves_translation_invariant (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ)
    (A : hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc)))
    (hcomm : ∀ v : Fin 3 → ℝ,
      (ymMomContOuterTranslationCLM Nc v).comp A =
        A.comp (ymMomContOuterTranslationCLM Nc v)) :
    ∀ v : Fin 3 → ℝ,
      (ymMomContOuterTranslationCLM Nc v).comp
          (((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t)).comp
            (A.comp ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t))) =
        (((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t)).comp
            (A.comp ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t))).comp
          (ymMomContOuterTranslationCLM Nc v) := by
  intro v
  have h1 := ymMomContOuterTranslationU_comm_outerStoneFlow Nc g fabc v (-t)
  have h2 := ymMomContOuterTranslationU_comm_outerStoneFlow Nc g fabc v t
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  have h1x := congrArg
    (fun L : hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ]
      hbosonicFock (L2dSpace (3 + 3 * Nc)) =>
      L (A ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t x))) h1
  have hAx := congrArg
    (fun L : hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ]
      hbosonicFock (L2dSpace (3 + 3 * Nc)) =>
      L ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t x)) (hcomm v)
  have h2x := congrArg
    (fun L : hbosonicFock (L2dSpace (3 + 3 * Nc)) →L[ℂ]
      hbosonicFock (L2dSpace (3 + 3 * Nc)) => L x) h2
  simp only [ContinuousLinearMap.comp_apply] at h1x hAx h2x
  calc ymMomContOuterTranslationCLM Nc v
        ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t)
          (A ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t x)))
      = (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t)
          (ymMomContOuterTranslationCLM Nc v
            (A ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t x))) := h1x
    _ = (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t)
          (A (ymMomContOuterTranslationCLM Nc v
            ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t x))) :=
        congrArg _ hAx
    _ = (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t)
          (A ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t
            (ymMomContOuterTranslationCLM Nc v x))) :=
        congrArg (fun z => (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU (-t) (A z)) h2x

theorem ymTranslationMix_return_amplitude_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (ψ : L2d (3 + 3 * Nc)) :
    (ymTranslationMix Nc n w hw0 hw1 a ψ).exp
        ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t) =
      ⟪ψ, (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ⟫_ℂ :=
  ymTranslationMix_exp_eq_of_comm Nc n w hw0 hw1 a ψ _
    (fun v => ymMomContTranslationU_comm_innerStoneFlow Nc g fabc v t)

theorem ymOuterTranslationMix_return_amplitude_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))) :
    (ymOuterTranslationMix Nc n w hw0 hw1 a Ψ).exp
        ((ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t) =
      ⟪Ψ, (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t Ψ⟫_ℂ :=
  ymOuterTranslationMix_exp_eq_of_comm Nc n w hw0 hw1 a Ψ _
    (fun v => ymMomContOuterTranslationU_comm_outerStoneFlow Nc g fabc v t)

/-! ## Part 3 — General bounded continuous-in-`k` observable limit (`Y15a`) -/

private def kProj (Nc : ℕ) (x : Vd (3 + 3 * Nc)) : Fin 3 → ℝ :=
  fun i => x (kCoord Nc i)

private theorem continuous_kProj (Nc : ℕ) : Continuous (kProj Nc) := by
  refine continuous_pi fun i => ?_
  exact PiLp.continuous_apply 2 (fun _ : Fin (3 + 3 * Nc) => ℝ) (kCoord Nc i)

private theorem memLp_ymMomMul (Nc : ℕ) (f : (Fin 3 → ℝ) → ℂ)
    (hf_meas : StronglyMeasurable f) (M : ℝ) (hM : ∀ k, ‖f k‖ ≤ M)
    (u : L2d (3 + 3 * Nc)) :
    MemLp (fun x : Vd (3 + 3 * Nc) =>
      f (kProj Nc x) * (u : Vd (3 + 3 * Nc) → ℂ) x) 2
      (volume : Measure (Vd (3 + 3 * Nc))) := by
  have hcomp : AEStronglyMeasurable (fun x : Vd (3 + 3 * Nc) => f (kProj Nc x)) volume :=
    (hf_meas.comp_measurable (continuous_kProj Nc).measurable).aestronglyMeasurable
  refine ((Lp.memLp u).const_mul (max M 0 : ℝ)).mono
    (hcomp.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  have hfx : ‖f (kProj Nc x)‖ ≤ max M 0 := le_trans (hM (kProj Nc x)) (le_max_left M 0)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right M 0)]
  exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

/-- **Bounded multiplication operator `u(k, A) ↦ f(k) u(k, A)`** on `L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
def ymMomMulCLM (Nc : ℕ) (f : (Fin 3 → ℝ) → ℂ)
    (hf_meas : StronglyMeasurable f) (M : ℝ) (hM : ∀ k, ‖f k‖ ≤ M) :
    L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) :=
  ({ toFun := fun u => (memLp_ymMomMul Nc f hf_meas M hM u).toLp _
     map_add' := fun u v => by
       apply MeasureTheory.Lp.ext
       filter_upwards [(memLp_ymMomMul Nc f hf_meas M hM (u + v)).coeFn_toLp,
         (memLp_ymMomMul Nc f hf_meas M hM u).coeFn_toLp,
         (memLp_ymMomMul Nc f hf_meas M hM v).coeFn_toLp,
         Lp.coeFn_add u v,
         Lp.coeFn_add ((memLp_ymMomMul Nc f hf_meas M hM u).toLp _)
           ((memLp_ymMomMul Nc f hf_meas M hM v).toLp _)] with x huv hu hv ha1 ha2
       rw [huv, ha2, Pi.add_apply, hu, hv, ha1, Pi.add_apply, mul_add]
     map_smul' := fun c u => by
       apply MeasureTheory.Lp.ext
       filter_upwards [(memLp_ymMomMul Nc f hf_meas M hM (c • u)).coeFn_toLp,
         (memLp_ymMomMul Nc f hf_meas M hM u).coeFn_toLp,
         Lp.coeFn_smul c u,
         Lp.coeFn_smul c ((memLp_ymMomMul Nc f hf_meas M hM u).toLp _)]
         with x hcu hu hs1 hs2
       dsimp only [RingHom.id_apply] at *
       rw [hcu, hs2, Pi.smul_apply, hu, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
       ring } : L2d (3 + 3 * Nc) →ₗ[ℂ] L2d (3 + 3 * Nc)).mkContinuous (max M 0) fun u => by
    have hcomp : AEStronglyMeasurable (fun x : Vd (3 + 3 * Nc) => f (kProj Nc x)) volume :=
      (hf_meas.comp_measurable (continuous_kProj Nc).measurable).aestronglyMeasurable
    have hbd : ∀ᵐ x ∂volume,
        ‖f (kProj Nc x) * (u : Vd (3 + 3 * Nc) → ℂ) x‖ ≤
          max M 0 * ‖(u : Vd (3 + 3 * Nc) → ℂ) x‖ := by
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (le_trans (hM (kProj Nc x)) (le_max_left M 0)) (norm_nonneg _)
    have h1 : ‖(memLp_ymMomMul Nc f hf_meas M hM u).toLp _‖ ^ 2 ≤
        (max M 0 * ‖u‖) ^ 2 := by
      have hre1 : ‖(memLp_ymMomMul Nc f hf_meas M hM u).toLp _‖ ^ 2 =
          ∫ x : Vd (3 + 3 * Nc),
            ‖f (kProj Nc x) * (u : Vd (3 + 3 * Nc) → ℂ) x‖ ^ 2 := by
        have h := @norm_sq_eq_re_inner ℂ _ _ _ _
          ((memLp_ymMomMul Nc f hf_meas M hM u).toLp _)
        rw [h, L2.inner_def]
        have heq : (∫ x : Vd (3 + 3 * Nc),
            ⟪((memLp_ymMomMul Nc f hf_meas M hM u).toLp _ : Vd (3 + 3 * Nc) → ℂ) x,
              ((memLp_ymMomMul Nc f hf_meas M hM u).toLp _ : Vd (3 + 3 * Nc) → ℂ) x⟫_ℂ) =
            ∫ x : Vd (3 + 3 * Nc),
              ((‖f (kProj Nc x) * (u : Vd (3 + 3 * Nc) → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_ymMomMul Nc f hf_meas M hM u).coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply', Complex.conj_mul']
          simp
        rw [heq, integral_complex_ofReal]
        simp
      have hre2 : (max M 0 * ‖u‖) ^ 2 =
          ∫ x : Vd (3 + 3 * Nc), (max M 0 * ‖(u : Vd (3 + 3 * Nc) → ℂ) x‖) ^ 2 := by
        have h := @norm_sq_eq_re_inner ℂ _ _ _ _ u
        have hu2 : ‖u‖ ^ 2 =
            ∫ x : Vd (3 + 3 * Nc), ‖(u : Vd (3 + 3 * Nc) → ℂ) x‖ ^ 2 := by
          rw [h, L2.inner_def]
          have heq : (∫ x : Vd (3 + 3 * Nc),
              ⟪(u : Vd (3 + 3 * Nc) → ℂ) x, (u : Vd (3 + 3 * Nc) → ℂ) x⟫_ℂ) =
              ∫ x : Vd (3 + 3 * Nc),
                ((‖(u : Vd (3 + 3 * Nc) → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
            refine integral_congr_ae ?_
            filter_upwards with x
            rw [RCLike.inner_apply', Complex.conj_mul']
            simp
          rw [heq, integral_complex_ofReal]
          simp
        rw [mul_pow, hu2, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      rw [hre1, hre2]
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq
          (memLp_ymMomMul Nc f hf_meas M hM u).norm.aestronglyMeasurable).mp
          (memLp_ymMomMul Nc f hf_meas M hM u).norm)
        (((memLp_two_iff_integrable_sq (Lp.memLp u).norm.aestronglyMeasurable).mp
          (Lp.memLp u).norm).const_mul ((max M 0) ^ 2) |>.congr
            (Filter.Eventually.of_forall fun x => by ring)) ?_
      filter_upwards [hbd] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    change ‖(memLp_ymMomMul Nc f hf_meas M hM u).toLp _‖ ≤ max M 0 * ‖u‖
    nlinarith [norm_nonneg ((memLp_ymMomMul Nc f hf_meas M hM u).toLp _),
      mul_nonneg (le_max_right M 0) (norm_nonneg u)]

theorem ymMomMulCLM_coeFn (Nc : ℕ) (f : (Fin 3 → ℝ) → ℂ)
    (hf_meas : StronglyMeasurable f) (M : ℝ) (hM : ∀ k, ‖f k‖ ≤ M)
    (u : L2d (3 + 3 * Nc)) :
    ((ymMomMulCLM Nc f hf_meas M hM u : L2d (3 + 3 * Nc)) : Vd (3 + 3 * Nc) → ℂ) =ᵐ[volume]
      fun x : Vd (3 + 3 * Nc) => f (kProj Nc x) * (u : Vd (3 + 3 * Nc) → ℂ) x :=
  (memLp_ymMomMul Nc f hf_meas M hM u).coeFn_toLp

private def ymIsKPred (Nc : ℕ) (r : Fin (3 + 3 * Nc)) : Prop := r.val < 3

private instance (Nc : ℕ) : DecidablePred (ymIsKPred Nc) :=
  fun r => inferInstanceAs (Decidable (r.val < 3))

private def ymSubKEquiv (Nc : ℕ) : Fin 3 ≃ {r : Fin (3 + 3 * Nc) // ymIsKPred Nc r} where
  toFun i := ⟨kCoord Nc i, by simp [ymIsKPred, kCoord]⟩
  invFun r := ⟨r.1.val, r.2⟩
  left_inv i := by ext; simp [kCoord]
  right_inv r := by ext; simp [kCoord]

private def ymSubAEquiv (Nc : ℕ) :
    Fin (3 * Nc) ≃ {r : Fin (3 + 3 * Nc) // ¬ ymIsKPred Nc r} where
  toFun p := ⟨finSumFinEquiv (Sum.inr p), by simp [ymIsKPred]⟩
  invFun r := ⟨r.1.val - 3, by
    have hr := r.1.isLt
    have hn : ¬ r.1.val < 3 := r.2
    omega⟩
  left_inv p := by ext; simp
  right_inv r := by
    ext
    have hn : ¬ r.1.val < 3 := r.2
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega

private def ymSplitKAEquiv (Nc : ℕ) :
    (Fin (3 + 3 * Nc) → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (ymIsKPred Nc)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (ymSubKEquiv Nc).symm)
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (ymSubAEquiv Nc).symm))

private theorem ym_volume_preserving_splitKA (Nc : ℕ) :
    MeasurePreserving (ymSplitKAEquiv Nc) volume (volume.prod volume) := by
  have h1 := volume_preserving_piEquivPiSubtypeProd
    (fun _ : Fin (3 + 3 * Nc) => ℝ) (ymIsKPred Nc)
  have h2 := volume_measurePreserving_piCongrLeft
    (fun _ : Fin 3 => ℝ) (ymSubKEquiv Nc).symm
  have h3 := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (3 * Nc) => ℝ) (ymSubAEquiv Nc).symm
  exact (h2.prod h3).comp h1

private theorem ymSplitKAEquiv_symm_kCoord (Nc : ℕ)
    (k : Fin 3 → ℝ) (q : Fin (3 * Nc) → ℝ) (i : Fin 3) :
    (ymSplitKAEquiv Nc).symm (k, q) (kCoord Nc i) = k i := by
  change (Equiv.piEquivPiSubtypeProd (ymIsKPred Nc) (fun _ => ℝ)).symm
      ((Equiv.piCongrLeft (fun _ => ℝ) (ymSubKEquiv Nc).symm).symm k,
       (Equiv.piCongrLeft (fun _ => ℝ) (ymSubAEquiv Nc).symm).symm q) (kCoord Nc i) = k i
  have hpred : ymIsKPred Nc (kCoord Nc i) := by simp [ymIsKPred, kCoord]
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hpred,
    Equiv.piCongrLeft_symm_apply]
  simp [ymSubKEquiv, kCoord]

private theorem ymSplitKAEquiv_symm_inr (Nc : ℕ)
    (k : Fin 3 → ℝ) (q : Fin (3 * Nc) → ℝ) (p : Fin (3 * Nc)) :
    (ymSplitKAEquiv Nc).symm (k, q) (finSumFinEquiv (Sum.inr p)) = q p := by
  change (Equiv.piEquivPiSubtypeProd (ymIsKPred Nc) (fun _ => ℝ)).symm
      ((Equiv.piCongrLeft (fun _ => ℝ) (ymSubKEquiv Nc).symm).symm k,
       (Equiv.piCongrLeft (fun _ => ℝ) (ymSubAEquiv Nc).symm).symm q)
      (finSumFinEquiv (Sum.inr p)) = q p
  have hpred : ¬ ymIsKPred Nc (finSumFinEquiv (Sum.inr p)) := by simp [ymIsKPred]
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg hpred,
    Equiv.piCongrLeft_symm_apply]
  congr 1
  change (ymSubAEquiv Nc).symm ⟨finSumFinEquiv (Sum.inr p), hpred⟩ = p
  simp [ymSubAEquiv]

private theorem ym_gaussD_splitKA (Nc : ℕ)
    (k : Fin 3 → ℝ) (q : Fin (3 * Nc) → ℝ) :
    gaussD (WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q))) =
      gaussD (WithLp.toLp 2 k) * gaussD (WithLp.toLp 2 q) := by
  unfold gaussD
  rw [← Real.exp_add]
  congr 1
  have hsq : ∀ {d : ℕ} (v : Fin d → ℝ),
      ‖WithLp.toLp 2 v‖ ^ 2 = ∑ r : Fin d, v r ^ 2 := by
    intro d v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, hsq, hsq]
  have hsum : (∑ r : Fin (3 + 3 * Nc), ((ymSplitKAEquiv Nc).symm (k, q) r) ^ 2) =
      (∑ i : Fin 3, k i ^ 2) + ∑ p : Fin (3 * Nc), q p ^ 2 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ((ymSplitKAEquiv Nc).symm (k, q) (kCoord Nc i)) ^ 2 = k i ^ 2
      rw [ymSplitKAEquiv_symm_kCoord]
    · refine Finset.sum_congr rfl fun p _ => ?_
      change ((ymSplitKAEquiv Nc).symm (k, q) (finSumFinEquiv (Sum.inr p))) ^ 2 = q p ^ 2
      rw [ymSplitKAEquiv_symm_inr]
  rw [hsum]
  ring

private theorem ym_pgFun_liftK_mul_liftA (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ)
    (k : Fin 3 → ℝ) (q : Fin (3 * Nc) → ℝ) :
    pgFun (liftK Nc K * liftA Nc P)
        (WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q))) =
      pgFun K (WithLp.toLp 2 k) * pgFun P (WithLp.toLp 2 q) := by
  unfold pgFun
  rw [map_mul, liftK, liftA, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
    ym_gaussD_splitKA]
  have hk : (fun i : Fin 3 =>
      (((WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q))) (kCoord Nc i) : ℝ) : ℂ)) =
      fun i : Fin 3 => ((k i : ℝ) : ℂ) := by
    funext i
    change ((((ymSplitKAEquiv Nc).symm (k, q)) (kCoord Nc i) : ℝ) : ℂ) = _
    rw [ymSplitKAEquiv_symm_kCoord]
  have hq : (fun p : Fin (3 * Nc) =>
      (((WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q)))
        (finSumFinEquiv (Sum.inr p)) : ℝ) : ℂ)) =
      fun p : Fin (3 * Nc) => ((q p : ℝ) : ℂ) := by
    funext p
    change ((((ymSplitKAEquiv Nc).symm (k, q)) (finSumFinEquiv (Sum.inr p)) : ℝ) : ℂ) = _
    rw [ymSplitKAEquiv_symm_inr]
  rw [show ((fun i => ((WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q)) i : ℝ) : ℂ)) ∘
        kCoord Nc) = fun i : Fin 3 => ((k i : ℝ) : ℂ) from hk,
    show ((fun i => ((WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q)) i : ℝ) : ℂ)) ∘
        fun p => finSumFinEquiv (Sum.inr p)) = fun p : Fin (3 * Nc) => ((q p : ℝ) : ℂ) from hq]
  push_cast
  ring

private theorem inner_ymMomMul_liftK_mul_liftA (Nc : ℕ)
    (f : (Fin 3 → ℝ) → ℂ) (hf_meas : StronglyMeasurable f) (M : ℝ)
    (hM : ∀ k, ‖f k‖ ≤ M)
    (K : MvPolynomial (Fin 3) ℂ) (P O : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ⟪pgLp (liftK Nc K * liftA Nc P),
      ymMomMulCLM Nc f hf_meas M hM
        (pgLp (mulOp (liftA Nc O) (liftK Nc K * liftA Nc P)))⟫_ℂ =
      (∫ k : Fin 3 → ℝ, f k * ((‖pgFun K (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) *
        ⟪pgLp P, pgLp (mulOp O P)⟫_ℂ := by
  have hlift : mulOp (liftA Nc O) (liftK Nc K * liftA Nc P) =
      liftK Nc K * liftA Nc (mulOp O P) := by
    rw [mulOp_apply, mulOp_apply, map_mul]; ring
  rw [hlift, L2.inner_def]
  have hcongr : (∫ x : Vd (3 + 3 * Nc),
      ⟪(pgLp (liftK Nc K * liftA Nc P) : Vd (3 + 3 * Nc) → ℂ) x,
        (ymMomMulCLM Nc f hf_meas M hM
          (pgLp (liftK Nc K * liftA Nc (mulOp O P))) : Vd (3 + 3 * Nc) → ℂ) x⟫_ℂ) =
      ∫ x : Vd (3 + 3 * Nc),
        f (kProj Nc x) * (starRingEnd ℂ (pgFun (liftK Nc K * liftA Nc P) x) *
          pgFun (liftK Nc K * liftA Nc (mulOp O P)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [pgLp_coeFn (liftK Nc K * liftA Nc P),
      ymMomMulCLM_coeFn Nc f hf_meas M hM (pgLp (liftK Nc K * liftA Nc (mulOp O P))),
      pgLp_coeFn (liftK Nc K * liftA Nc (mulOp O P))] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply']
    ring
  rw [hcongr]
  have htoLp := ((PiLp.volume_preserving_toLp (Fin (3 + 3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 + 3 * Nc) → ℝ)).measurableEmbedding
    (fun x : Vd (3 + 3 * Nc) =>
      f (kProj Nc x) * (starRingEnd ℂ (pgFun (liftK Nc K * liftA Nc P) x) *
        pgFun (liftK Nc K * liftA Nc (mulOp O P)) x))).symm
  rw [htoLp]
  have hsplit := (((ym_volume_preserving_splitKA Nc).symm (ymSplitKAEquiv Nc)).integral_comp
    (ymSplitKAEquiv Nc).symm.measurableEmbedding
    (fun x : Fin (3 + 3 * Nc) → ℝ =>
      f (kProj Nc (WithLp.toLp 2 x)) *
        (starRingEnd ℂ (pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 x)) *
          pgFun (liftK Nc K * liftA Nc (mulOp O P)) (WithLp.toLp 2 x)))).symm
  rw [hsplit]
  have hpt : (fun pq : (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) =>
      f (kProj Nc (WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm pq))) *
        (starRingEnd ℂ
            (pgFun (liftK Nc K * liftA Nc P)
              (WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm pq))) *
          pgFun (liftK Nc K * liftA Nc (mulOp O P))
            (WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm pq)))) =
      fun pq : (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) =>
        (f pq.1 * ((‖pgFun K (WithLp.toLp 2 pq.1)‖ ^ 2 : ℝ) : ℂ)) *
        (starRingEnd ℂ (pgFun P (WithLp.toLp 2 pq.2)) *
          pgFun (mulOp O P) (WithLp.toLp 2 pq.2)) := by
    funext ⟨k, q⟩
    have hkp : kProj Nc (WithLp.toLp 2 ((ymSplitKAEquiv Nc).symm (k, q))) = k := by
      funext i
      change (ymSplitKAEquiv Nc).symm (k, q) (kCoord Nc i) = k i
      exact ymSplitKAEquiv_symm_kCoord Nc k q i
    rw [hkp, ym_pgFun_liftK_mul_liftA, ym_pgFun_liftK_mul_liftA]
    have hconj : starRingEnd ℂ (pgFun K (WithLp.toLp 2 k)) *
        pgFun K (WithLp.toLp 2 k) = ((‖pgFun K (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; simp
    calc f k * (starRingEnd ℂ (pgFun K (WithLp.toLp 2 k) * pgFun P (WithLp.toLp 2 q)) *
            (pgFun K (WithLp.toLp 2 k) * pgFun (mulOp O P) (WithLp.toLp 2 q)))
        = f k * (starRingEnd ℂ (pgFun K (WithLp.toLp 2 k)) * pgFun K (WithLp.toLp 2 k)) *
            (starRingEnd ℂ (pgFun P (WithLp.toLp 2 q)) *
              pgFun (mulOp O P) (WithLp.toLp 2 q)) := by simp only [map_mul]; ring
      _ = (f k * ((‖pgFun K (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) *
            (starRingEnd ℂ (pgFun P (WithLp.toLp 2 q)) *
              pgFun (mulOp O P) (WithLp.toLp 2 q)) := by rw [hconj]
  rw [hpt]
  have hprod_mul := integral_prod_mul (μ := (volume : Measure (Fin 3 → ℝ)))
    (ν := (volume : Measure (Fin (3 * Nc) → ℝ)))
    (fun k : Fin 3 → ℝ => f k * ((‖pgFun K (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ))
    (fun q : Fin (3 * Nc) → ℝ =>
      starRingEnd ℂ (pgFun P (WithLp.toLp 2 q)) *
        pgFun (mulOp O P) (WithLp.toLp 2 q))
  rw [hprod_mul]
  congr 1
  rw [L2.inner_def]
  have hPtoLp := ((PiLp.volume_preserving_toLp (Fin (3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 * Nc) → ℝ)).measurableEmbedding
    (fun y : Vd (3 * Nc) =>
      starRingEnd ℂ (pgFun P y) * pgFun (mulOp O P) y)).symm
  rw [← hPtoLp]
  refine integral_congr_ae ?_
  filter_upwards [pgLp_coeFn P, pgLp_coeFn (mulOp O P)] with y h1 h2
  rw [h1, h2, RCLike.inner_apply']

/-- **3D Chebyshev concentration lemma**: if `K n` are normalized momentum profiles whose
second-moment sum `∑_j ‖k_j K_n‖²` tends to `0`, then for every bounded strongly measurable
`f : (Fin 3 → ℝ) → ℂ` continuous at `0`, `∫ f(k) |K_n(k)|² dk → f(0)`. -/
theorem tendsto_integral_mul_pgLp_sq_of_secondMoment_zero
    (K : ℕ → MvPolynomial (Fin 3) ℂ) (hK : ∀ n, ‖pgLp (K n)‖ = 1)
    (hS : Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0))
    (f : (Fin 3 → ℝ) → ℂ) (hf_meas : StronglyMeasurable f) (M : ℝ)
    (hM : ∀ k, ‖f k‖ ≤ M) (hf_cont : ContinuousAt f 0) :
    Tendsto (fun n => ∫ k : Fin 3 → ℝ,
        f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 (f 0)) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hnorm_int : ∀ n,
      Integrable (fun k : Fin 3 → ℝ => ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) volume := by
    intro n
    have h1 := (memLp_two_iff_integrable_sq
      (memLp_pgFun (K n)).norm.aestronglyMeasurable).mp (memLp_pgFun (K n)).norm
    exact (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable h1
  have hnorm_one : ∀ n,
      ∫ k : Fin 3 → ℝ, ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 = 1 := by
    intro n
    have hto := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (fun y : Vd 3 => ‖pgFun (K n) y‖ ^ 2)
    rw [hto]
    have h := @norm_sq_eq_re_inner ℂ _ _ _ _ (pgLp (K n))
    rw [hK n, one_pow, L2.inner_def] at h
    have heq : (∫ y : Vd 3, ⟪(pgLp (K n) : Vd 3 → ℂ) y, (pgLp (K n) : Vd 3 → ℂ) y⟫_ℂ) =
        ∫ y : Vd 3, ((‖pgFun (K n) y‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [pgLp_coeFn (K n)] with y hy
      rw [hy, RCLike.inner_apply', Complex.conj_mul']; simp
    rw [heq, integral_complex_ofReal] at h
    simpa using h.symm
  have hmom_int : ∀ n (j : Fin 3),
      Integrable (fun k : Fin 3 → ℝ => (k j) ^ 2 * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2)
        volume := by
    intro n j
    have h1 := (memLp_two_iff_integrable_sq
      (memLp_pgFun (X j * K n)).norm.aestronglyMeasurable).mp
      (memLp_pgFun (X j * K n)).norm
    have h2 := (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable h1
    refine h2.congr (Filter.Eventually.of_forall fun k => ?_)
    have hpg : pgFun (X j * K n) (WithLp.toLp 2 k) =
        ((k j : ℝ) : ℂ) * pgFun (K n) (WithLp.toLp 2 k) := by
      simp [pgFun, map_mul, mul_assoc]
    change ‖pgFun (X j * K n) (WithLp.toLp 2 k)‖ ^ 2 = _
    rw [hpg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmom_val : ∀ n,
      ∫ k : Fin 3 → ℝ,
          (∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 =
        ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2 := by
    intro n
    have hsum_fn : (fun k : Fin 3 → ℝ =>
        (∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) =
        fun k : Fin 3 → ℝ =>
          ∑ j : Fin 3, (k j) ^ 2 * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 := by
      funext k; rw [Finset.sum_mul]
    rw [hsum_fn, integral_finset_sum _ fun j _ => hmom_int n j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpg_eq : (fun k : Fin 3 → ℝ =>
        (k j) ^ 2 * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) =
        fun k : Fin 3 → ℝ => ‖pgFun (X j * K n) (WithLp.toLp 2 k)‖ ^ 2 := by
      funext k
      have hpg : pgFun (X j * K n) (WithLp.toLp 2 k) =
          ((k j : ℝ) : ℂ) * pgFun (K n) (WithLp.toLp 2 k) := by
        simp [pgFun, map_mul, mul_assoc]
      rw [hpg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hpg_eq]
    have hto := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (fun y : Vd 3 => ‖pgFun (X j * K n) y‖ ^ 2)
    rw [hto]
    have h := @norm_sq_eq_re_inner ℂ _ _ _ _ (pgLp (X j * K n))
    rw [L2.inner_def] at h
    have heq : (∫ y : Vd 3,
        ⟪(pgLp (X j * K n) : Vd 3 → ℂ) y, (pgLp (X j * K n) : Vd 3 → ℂ) y⟫_ℂ) =
        ∫ y : Vd 3, ((‖pgFun (X j * K n) y‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [pgLp_coeFn (X j * K n)] with y hy
      rw [hy, RCLike.inner_apply', Complex.conj_mul']; simp
    rw [heq, integral_complex_ofReal] at h
    simpa using h.symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  let C : ℝ := 2 * M / δ ^ 2
  have hC0 : 0 ≤ C := by positivity
  have hlim_C : Tendsto (fun n => C * ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using hS.const_mul C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_C (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  have hfn_int : Integrable (fun k : Fin 3 → ℝ =>
      f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) volume := by
    refine ((hnorm_int n).const_mul M).mono'
      (hf_meas.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          (((continuous_pgFun (K n)).comp
            (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))).norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hM k) (sq_nonneg _)
  have hf0_int : Integrable (fun k : Fin 3 → ℝ =>
      f 0 * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) volume :=
    (hnorm_int n).ofReal.const_mul (f 0)
  have hf0_eq : ∫ k : Fin 3 → ℝ,
      f 0 * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ) = f 0 := by
    rw [integral_const_mul, integral_complex_ofReal, hnorm_one n, Complex.ofReal_one, mul_one]
  have hdist : dist
      (∫ k : Fin 3 → ℝ, f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) (f 0) =
      ‖∫ k : Fin 3 → ℝ,
        (f k - f 0) * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [dist_eq_norm]
    have hsub : (∫ k : Fin 3 → ℝ, f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) -
        f 0 =
        ∫ k : Fin 3 → ℝ,
          (f k - f 0) * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ) := by
      calc (∫ k : Fin 3 → ℝ, f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) - f 0
          = (∫ k : Fin 3 → ℝ, f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) -
              ∫ k : Fin 3 → ℝ, f 0 * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ) := by
            rw [hf0_eq]
        _ = ∫ k : Fin 3 → ℝ,
              (f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ) -
                f 0 * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)) :=
            (integral_sub hfn_int hf0_int).symm
        _ = ∫ k : Fin 3 → ℝ,
              (f k - f 0) * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
    rw [hsub]
  rw [hdist]
  have hpt_bd : ∀ k : Fin 3 → ℝ,
      ‖(f k - f 0) * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (ε / 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 +
          C * ((∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hfdiff : ‖f k - f 0‖ ≤ ε / 2 + C * ∑ j : Fin 3, (k j) ^ 2 := by
      by_cases hk : ‖k‖ < δ
      · have hlt := hδ (by simpa [dist_zero_right] using hk)
        rw [dist_eq_norm] at hlt
        have hsum_nn : 0 ≤ C * ∑ j : Fin 3, (k j) ^ 2 :=
          mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · have hle : δ ≤ ‖k‖ := not_lt.mp hk
        have hksq : ‖k‖ ^ 2 ≤ ∑ j : Fin 3, (k j) ^ 2 := by
          have hall : ∀ j : Fin 3, (k j) ^ 2 ≤ ∑ l : Fin 3, (k l) ^ 2 := fun j =>
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have hnorm_le : ‖k‖ ≤ Real.sqrt (∑ l : Fin 3, (k l) ^ 2) := by
            rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
            intro j
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (hall j)
          calc ‖k‖ ^ 2
              ≤ (Real.sqrt (∑ l : Fin 3, (k l) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = ∑ l : Fin 3, (k l) ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hδsq : δ ^ 2 ≤ ∑ j : Fin 3, (k j) ^ 2 :=
          le_trans (pow_le_pow_left₀ hδ_pos.le hle 2) hksq
        have h2M : 2 * M ≤ C * ∑ j : Fin 3, (k j) ^ 2 := by
          have hpos : 0 < δ ^ 2 := pow_pos hδ_pos 2
          calc 2 * M = C * δ ^ 2 := by dsimp only [C]; field_simp [hpos.ne']
            _ ≤ C * ∑ j : Fin 3, (k j) ^ 2 := mul_le_mul_of_nonneg_left hδsq hC0
        have htri : ‖f k - f 0‖ ≤ 2 * M := by
          calc ‖f k - f 0‖ ≤ ‖f k‖ + ‖f 0‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hM k) (hM 0)
            _ = 2 * M := by ring
        linarith
    calc ‖f k - f 0‖ * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2
        ≤ (ε / 2 + C * ∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfdiff (sq_nonneg _)
      _ = (ε / 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 +
            C * ((∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) := by ring
  have hsum_int : Integrable (fun k : Fin 3 → ℝ =>
      (∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) volume := by
    have heq : (fun k : Fin 3 → ℝ =>
        (∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2) =
        fun k : Fin 3 → ℝ =>
          ∑ j : Fin 3, (k j) ^ 2 * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 := by
      funext k; rw [Finset.sum_mul]
    rw [heq]
    exact integrable_finset_sum _ fun j _ => hmom_int n j
  have hbd_int := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (((hnorm_int n).const_mul (ε / 2)).add (hsum_int.const_mul C))
    (Filter.Eventually.of_forall hpt_bd)
  have hnorm_le := le_trans (norm_integral_le_integral_norm _) hbd_int
  have hnorm_le' : ‖∫ k : Fin 3 → ℝ,
      (f k - f 0) * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ∫ k : Fin 3 → ℝ,
        ((ε / 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 +
          C * ((∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2)) :=
    hnorm_le
  have hrhs : ∫ k : Fin 3 → ℝ,
      ((ε / 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 +
        C * ((∑ j : Fin 3, (k j) ^ 2) * ‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2)) =
      ε / 2 + C * ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2 := by
    rw [integral_add ((hnorm_int n).const_mul (ε / 2)) (hsum_int.const_mul C),
      integral_const_mul, integral_const_mul, hnorm_one n, mul_one, hmom_val n]
  rw [hrhs] at hnorm_le'
  have htail := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at htail
  linarith

/-- **General bounded continuous-in-`k` observable limit (`Y15a`)**: for every gauge-field
polynomial `P`, every gauge-field polynomial observable `O`, and every bounded strongly
measurable `f : (Fin 3 → ℝ) → ℂ` continuous at `0`, there exists a normalized constrained
sequence `K n` whose energies converge to the `k = 0` core energy, whose momentum second-moment
sum vanishes, and whose expectations of `f(k) · O(A)` converge to `f(0) · ⟪P, O P⟫`. -/
theorem ymMomCont_k0_bounded_continuous_observable_limit (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P O : MvPolynomial (Fin (3 * Nc)) ℂ)
    (f : (Fin 3 → ℝ) → ℂ) (hf_meas : StronglyMeasurable f) (M : ℝ)
    (hM : ∀ k, ‖f k‖ ≤ M) (hf_cont : ContinuousAt f 0) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n =>
        ⟪pgLp (liftK Nc (K n) * liftA Nc P),
          ymMomMulCLM Nc f hf_meas M hM
            (pgLp (mulOp (liftA Nc O) (liftK Nc (K n) * liftA Nc P)))⟫_ℂ)
        atTop (𝓝 (f 0 * ⟪pgLp P, pgLp (mulOp O P)⟫_ℂ)) := by
  obtain ⟨K, hK, -, -, hS⟩ := ymMomCont_k0_constrained_sequence Nc g fabc P
  refine ⟨K, hK, hS, ?_⟩
  have hmul := (tendsto_integral_mul_pgLp_sq_of_secondMoment_zero K hK hS f hf_meas M hM
    hf_cont).mul_const ⟪pgLp P, pgLp (mulOp O P)⟫_ℂ
  refine hmul.congr fun n => ?_
  exact (inner_ymMomMul_liftK_mul_liftA Nc f hf_meas M hM (K n) P O).symm

set_option maxHeartbeats 800000 in
-- `ymMomMulCLM` and `ymMomContTranslationU` `Lp.ext` unification needs extra heartbeats.
/-- **Translation-phase expectation limit along a constrained momentum sequence**:
`⟪Ψ_n, U(a) Ψ_n⟫ → ‖P‖²` for every spatial translation `a ∈ ℝ³`. -/
theorem ymMomCont_k0_translation_phase_limit (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ) (a : Fin 3 → ℝ) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n =>
        ⟪pgLp (liftK Nc (K n) * liftA Nc P),
          ymMomContTranslationU Nc a (pgLp (liftK Nc (K n) * liftA Nc P))⟫_ℂ)
        atTop (𝓝 ⟪pgLp P, pgLp P⟫_ℂ) := by
  let f : (Fin 3 → ℝ) → ℂ := fun k =>
    Complex.exp (Complex.I * ((∑ i : Fin 3, a i * k i : ℝ) : ℂ))
  have hf_cont_all : Continuous f := by unfold f; fun_prop
  have hf_meas : StronglyMeasurable f := hf_cont_all.stronglyMeasurable
  have hM : ∀ k : Fin 3 → ℝ, ‖f k‖ ≤ 1 := fun k => by
    unfold f; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨K, hK, hS, hlim⟩ := ymMomCont_k0_bounded_continuous_observable_limit
    Nc g fabc P 1 f hf_meas 1 hM hf_cont_all.continuousAt
  refine ⟨K, hK, hS, ?_⟩
  have hf0 : f 0 = 1 := by simp [f]
  have hmul1 : mulOp (1 : MvPolynomial (Fin (3 * Nc)) ℂ) P = P := by
    simp [mulOp_apply]
  rw [hf0, one_mul, hmul1] at hlim
  refine hlim.congr fun n => ?_
  have hl : mulOp (liftA Nc (1 : MvPolynomial (Fin (3 * Nc)) ℂ))
      (liftK Nc (K n) * liftA Nc P) = liftK Nc (K n) * liftA Nc P := by
    rw [mulOp_apply, map_one, one_mul]
  rw [hl]
  refine congrArg (inner ℂ (pgLp (liftK Nc (K n) * liftA Nc P))) ?_
  apply MeasureTheory.Lp.ext
  filter_upwards [ymMomMulCLM_coeFn Nc f hf_meas 1 hM (pgLp (liftK Nc (K n) * liftA Nc P)),
    ymMomContTranslationU_coeFn Nc a (pgLp (liftK Nc (K n) * liftA Nc P))] with x h1 h2
  rw [h1, h2]
  dsimp only [f, ymTranslationPhase, kProj]

/-! ## Part 4 — Multi-Universe (`n ≥ 2`) outer Fock factorization -/

private theorem ym_mem_cbosonic_purePow {d : ℕ} (n : ℕ) (ψ : L2d d) :
    sectorEmb (L2dSpace d) n (purePow (L2dSpace d) n (fun _ => ψ)) ∈
      sector (cbosonicProj (L2dSpace d) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace d) n]
  intro σ
  rw [show (cpermRep (L2dSpace d) n).act σ
        (sectorEmb (L2dSpace d) n (purePow (L2dSpace d) n (fun _ => ψ))) =
      sectorEmb (L2dSpace d) n
        ((permRep (L2dSpace d) n).act σ (purePow (L2dSpace d) n (fun _ => ψ))) from
      (permRep (L2dSpace d) n).completionRep_act_coe σ _,
    permRep_act, permOp_purePow]
  rfl

/-- Polymorphic pure-power bosonic Fock state `ψ^{⊗n}` on `hbosonicFock (L2dSpace d)`. -/
def ymPurePowBosonicState {d : ℕ} (n : ℕ) (ψ : L2d d) : hbosonicFock (L2dSpace d) :=
  lp.single (E := fun k => ↥(sector (cbosonicProj (L2dSpace d) k))) 2 n
    ⟨sectorEmb (L2dSpace d) n (purePow (L2dSpace d) n (fun _ => ψ)),
      ym_mem_cbosonic_purePow n ψ⟩

theorem ymMomCont_outerTranslationU_purePow (Nc : ℕ) (a : Fin 3 → ℝ) (n : ℕ)
    (ψ : L2d (3 + 3 * Nc)) :
    ymMomContOuterTranslationU Nc a (ymPurePowBosonicState n ψ) =
      ymPurePowBosonicState n (ymMomContTranslationU Nc a ψ) := by
  change ymMomContOuterTranslationCLM Nc a (ymPurePowBosonicState n ψ) = _
  rw [ymMomContOuterTranslationCLM_eq_gamma]
  unfold ymPurePowBosonicState
  rw [gammaBosonicCompleteCLM_single]
  congr 1
  apply Subtype.ext
  change gammaSectorCLM (L2dSpace (3 + 3 * Nc))
      (ymMomContTranslationCLM Nc a) (ymMomContTranslationU Nc a).norm_map n
      (sectorEmb (L2dSpace (3 + 3 * Nc)) n
        (purePow (L2dSpace (3 + 3 * Nc)) n (fun _ => ψ))) =
    sectorEmb (L2dSpace (3 + 3 * Nc)) n
      (purePow (L2dSpace (3 + 3 * Nc)) n (fun _ => ymMomContTranslationU Nc a ψ))
  rw [gammaSectorCLM_coe]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [purePow_succ, purePow_succ, gammaPowIsometry_tmul]
      exact congrArg (ymMomContTranslationCLM Nc a ψ ⊗ₜ[ℂ] ·) ih

/-- **Multi-Universe pure-power evolution factorization**: `e^{-it (dΓ(h))_F} ψ^{⊗n} =
(e^{-it h_F} ψ)^{⊗n}` for every `n : ℕ`. -/
theorem ymMomCont_outerStoneFlow_purePow (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d (3 + 3 * Nc)) :
    (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t (ymPurePowBosonicState n ψ) =
      ymPurePowBosonicState n ((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ) := by
  let T := ymMomContInnerFriedrichsUSA Nc g fabc
  rw [ymMomCont_outerStoneFlow_eq_gammaBosonic Nc g fabc t]
  unfold ymPurePowBosonicState
  rw [gammaBosonicCompleteCLM_single]
  congr 1
  apply Subtype.ext
  change gammaSectorCLM (L2dSpace (3 + 3 * Nc))
      (T.stoneU t) (T.norm_stoneU_apply t) n
      (sectorEmb (L2dSpace (3 + 3 * Nc)) n
        (purePow (L2dSpace (3 + 3 * Nc)) n (fun _ => ψ))) =
    sectorEmb (L2dSpace (3 + 3 * Nc)) n
      (purePow (L2dSpace (3 + 3 * Nc)) n (fun _ => T.stoneU t ψ))
  rw [gammaSectorCLM_coe]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [purePow_succ, purePow_succ, gammaPowIsometry_tmul]
      exact congrArg (T.stoneU t ψ ⊗ₜ[ℂ] ·) ih

/-- **Multi-Universe return-amplitude factorization**:
`⟪ψ^{⊗n}, e^{-it (dΓ(h))_F} ψ^{⊗n}⟫ = ⟪ψ, e^{-it h_F} ψ⟫^n`. -/
theorem ymMomCont_outer_purePow_return_amplitude (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d (3 + 3 * Nc)) :
    ⟪ymPurePowBosonicState n ψ,
      (ymMomContOuterFriedrichsUSA Nc g fabc).stoneU t (ymPurePowBosonicState n ψ)⟫_ℂ =
      ⟪ψ, (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ⟫_ℂ ^ n := by
  rw [ymMomCont_outerStoneFlow_purePow Nc g fabc t n ψ]
  unfold ymPurePowBosonicState
  rw [lp.inner_single_left, lp.single_apply_self]
  change ⟪sectorEmb (L2dSpace (3 + 3 * Nc)) n
      (purePow (L2dSpace (3 + 3 * Nc)) n (fun _ => ψ)),
    sectorEmb (L2dSpace (3 + 3 * Nc)) n
      (purePow (L2dSpace (3 + 3 * Nc)) n
        (fun _ => (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ))⟫_ℂ = _
  rw [(sectorEmb (L2dSpace (3 + 3 * Nc)) n).inner_map_map]
  induction n with
  | zero =>
      change ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1
      simp
  | succ m ih =>
      rw [purePow_succ, purePow_succ]
      have htmul :
          ⟪(ψ ⊗ₜ[ℂ] purePow (L2dSpace (3 + 3 * Nc)) m (fun _ => ψ) :
              ((L2dSpace (3 + 3 * Nc)).pow (m + 1)).carrier),
            (((ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ) ⊗ₜ[ℂ]
              purePow (L2dSpace (3 + 3 * Nc)) m
                (fun _ => (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ))⟫_ℂ =
          ⟪ψ, (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ⟫_ℂ *
            ⟪purePow (L2dSpace (3 + 3 * Nc)) m (fun _ => ψ),
              purePow (L2dSpace (3 + 3 * Nc)) m
                (fun _ => (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ)⟫_ℂ :=
        inner_tmul_pow (Hs := L2dSpace (3 + 3 * Nc)) m _ _ _ _
      exact htmul.trans ((congrArg
        (⟪ψ, (ymMomContInnerFriedrichsUSA Nc g fabc).stoneU t ψ⟫_ℂ * ·) ih).trans
          (pow_succ' _ m).symm)

/-! ## Part 5 — Closed global-`SU(N)` colour-singlet subspaces & BRST cohomology descent -/

/-- The closed global-`SU(N)` colour-singlet Hilbert subspace of `L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
def ymMomContInnerSinglet {Nc : ℕ} (G : GaugeAlgebra Nc) :
    Submodule ℂ (L2d (3 + 3 * Nc)) :=
  ⨅ d : Fin Nc, ⨅ t : ℝ,
    LinearMap.ker
      (((ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (L2d (3 + 3 * Nc))).toLinearMap)

/-- The closed global-`SU(N)` colour-singlet Hilbert subspace of
`hbosonicFock (L2dSpace (3 + 3 * Nc))`. -/
def ymMomContOuterSinglet {Nc : ℕ} (G : GaugeAlgebra Nc) :
    Submodule ℂ (hbosonicFock (L2dSpace (3 + 3 * Nc))) :=
  ⨅ d : Fin Nc, ⨅ t : ℝ,
    LinearMap.ker
      (((ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ (hbosonicFock (L2dSpace (3 + 3 * Nc)))).toLinearMap)

theorem mem_ymMomContInnerSinglet_iff {Nc : ℕ} (G : GaugeAlgebra Nc)
    (ψ : L2d (3 + 3 * Nc)) :
    ψ ∈ ymMomContInnerSinglet G ↔
      ∀ (d : Fin Nc) (t : ℝ), ymMomContColorFlowOp G d t ψ = ψ := by
  simp only [ymMomContInnerSinglet, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]
  rfl

theorem mem_ymMomContOuterSinglet_iff {Nc : ℕ} (G : GaugeAlgebra Nc)
    (Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))) :
    Ψ ∈ ymMomContOuterSinglet G ↔
      ∀ (d : Fin Nc) (t : ℝ), ymMomContOuterColorFlowOp G d t Ψ = Ψ := by
  simp only [ymMomContOuterSinglet, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]
  rfl

theorem ymMomContInnerSinglet_isClosed {Nc : ℕ} (G : GaugeAlgebra Nc) :
    IsClosed (ymMomContInnerSinglet G : Set (L2d (3 + 3 * Nc))) := by
  have heq : (ymMomContInnerSinglet G : Set (L2d (3 + 3 * Nc))) =
      ⋂ d : Fin Nc, ⋂ t : ℝ,
        {ψ : L2d (3 + 3 * Nc) | ymMomContColorFlowOp G d t ψ = ψ} := by
    ext ψ; simp [mem_ymMomContInnerSinglet_iff]
  rw [heq]
  exact isClosed_iInter fun d => isClosed_iInter fun t =>
    isClosed_eq (ymMomContColorFlowOp G d t).continuous continuous_id

theorem ymMomContOuterSinglet_isClosed {Nc : ℕ} (G : GaugeAlgebra Nc) :
    IsClosed (ymMomContOuterSinglet G : Set (hbosonicFock (L2dSpace (3 + 3 * Nc)))) := by
  have heq : (ymMomContOuterSinglet G : Set (hbosonicFock (L2dSpace (3 + 3 * Nc)))) =
      ⋂ d : Fin Nc, ⋂ t : ℝ,
        {Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc)) |
          ymMomContOuterColorFlowOp G d t Ψ = Ψ} := by
    ext Ψ; simp [mem_ymMomContOuterSinglet_iff]
  rw [heq]
  exact isClosed_iInter fun d => isClosed_iInter fun t =>
    isClosed_eq (ymMomContOuterColorFlowOp G d t).continuous continuous_id

theorem ymMomCont_pgLp_one_mem_innerSinglet {Nc : ℕ} (G : GaugeAlgebra Nc) :
    pgLp (1 : YmMomContPoly Nc) ∈ ymMomContInnerSinglet G :=
  (mem_ymMomContInnerSinglet_iff G _).mpr fun d t => ymMomCont_pgLp_one_invariant G d t

theorem ymMomCont_outerVac_mem_outerSinglet {Nc : ℕ} (G : GaugeAlgebra Nc) :
    ymMomContOuterVacuum Nc ∈ ymMomContOuterSinglet G :=
  (mem_ymMomContOuterSinglet_iff G _).mpr fun d t => ymMomCont_outerVac_invariant G d t

theorem ymMomContInnerSinglet_stoneU_mem {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (s : ℝ) {ψ : L2d (3 + 3 * Nc)} (hψ : ψ ∈ ymMomContInnerSinglet G) :
    (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s ψ ∈ ymMomContInnerSinglet G := by
  rw [mem_ymMomContInnerSinglet_iff] at hψ ⊢
  intro d t
  have hcomm := congrArg (fun L => L ψ)
    (ymMomContColorFlowOp_comm_innerStoneFlow G g d t s)
  change ymMomContColorFlowOp G d t
      ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s ψ) =
    (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s
      (ymMomContColorFlowOp G d t ψ) at hcomm
  rw [hcomm, hψ d t]

theorem ymMomContOuterSinglet_stoneU_mem {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (s : ℝ) {Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))}
    (hΨ : Ψ ∈ ymMomContOuterSinglet G) :
    (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s Ψ ∈ ymMomContOuterSinglet G := by
  rw [mem_ymMomContOuterSinglet_iff] at hΨ ⊢
  intro d t
  have hcomm := congrArg (fun L => L Ψ)
    (ymMomContOuterColorFlowOp_comm_outerStoneFlow G g d t s)
  change ymMomContOuterColorFlowOp G d t
      ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s Ψ) =
    (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s
      (ymMomContOuterColorFlowOp G d t Ψ) at hcomm
  rw [hcomm, hΨ d t]

theorem ymMomContInnerSinglet_translationU_mem {Nc : ℕ} (G : GaugeAlgebra Nc)
    (a : Fin 3 → ℝ) {ψ : L2d (3 + 3 * Nc)} (hψ : ψ ∈ ymMomContInnerSinglet G) :
    ymMomContTranslationU Nc a ψ ∈ ymMomContInnerSinglet G := by
  rw [mem_ymMomContInnerSinglet_iff] at hψ ⊢
  intro d t
  have hcomm := congrArg (fun L => L ψ)
    (ymMomContTranslationU_comm_colorFlow G d t a).symm
  change ymMomContColorFlowOp G d t (ymMomContTranslationU Nc a ψ) =
    ymMomContTranslationU Nc a (ymMomContColorFlowOp G d t ψ) at hcomm
  rw [hcomm, hψ d t]

theorem ymMomContOuterSinglet_translationU_mem {Nc : ℕ} (G : GaugeAlgebra Nc)
    (a : Fin 3 → ℝ) {Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))}
    (hΨ : Ψ ∈ ymMomContOuterSinglet G) :
    ymMomContOuterTranslationU Nc a Ψ ∈ ymMomContOuterSinglet G := by
  rw [mem_ymMomContOuterSinglet_iff] at hΨ ⊢
  intro d t
  have hcomm := congrArg (fun L => L Ψ)
    (ymMomContOuterTranslationU_comm_outerColorFlow G d t a).symm
  change ymMomContOuterColorFlowOp G d t (ymMomContOuterTranslationU Nc a Ψ) =
    ymMomContOuterTranslationU Nc a (ymMomContOuterColorFlowOp G d t Ψ) at hcomm
  rw [hcomm, hΨ d t]

/-- Restricted inner unitary Stone flow on the closed global-`SU(N)` colour-singlet subspace. -/
def ymMomContInnerSingletFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (s : ℝ) :
    ymMomContInnerSinglet G →ₗᵢ[ℂ] ymMomContInnerSinglet G where
  toFun ψ := ⟨(ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s ψ.1,
    ymMomContInnerSinglet_stoneU_mem G g s ψ.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)
  norm_map' x := (ymMomContInnerFriedrichsUSA Nc g G.f).norm_stoneU_apply s x.1

/-- Restricted outer unitary Stone flow on the closed global-`SU(N)` colour-singlet subspace. -/
def ymMomContOuterSingletFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (s : ℝ) :
    ymMomContOuterSinglet G →ₗᵢ[ℂ] ymMomContOuterSinglet G where
  toFun Ψ := ⟨(ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s Ψ.1,
    ymMomContOuterSinglet_stoneU_mem G g s Ψ.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)
  norm_map' x := (ymMomContOuterFriedrichsUSA Nc g G.f).norm_stoneU_apply s x.1

theorem ymMomContInnerSingletFlow_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (ψ : ymMomContInnerSinglet G) :
    ymMomContInnerSingletFlow G g 0 ψ = ψ := by
  apply Subtype.ext
  change (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU 0 ψ.1 = ψ.1
  rw [(ymMomContInnerFriedrichsUSA Nc g G.f).stoneU_zero]
  rfl

theorem ymMomContInnerSingletFlow_add {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (s t : ℝ) (ψ : ymMomContInnerSinglet G) :
    ymMomContInnerSingletFlow G g (s + t) ψ =
      ymMomContInnerSingletFlow G g s (ymMomContInnerSingletFlow G g t ψ) := by
  apply Subtype.ext
  change (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU (s + t) ψ.1 =
    (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s
      ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU t ψ.1)
  rw [(ymMomContInnerFriedrichsUSA Nc g G.f).stoneU_add]
  rfl

theorem ymMomContOuterSingletFlow_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (Ψ : ymMomContOuterSinglet G) :
    ymMomContOuterSingletFlow G g 0 Ψ = Ψ := by
  apply Subtype.ext
  change (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU 0 Ψ.1 = Ψ.1
  rw [(ymMomContOuterFriedrichsUSA Nc g G.f).stoneU_zero]
  rfl

theorem ymMomContOuterSingletFlow_add {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (s t : ℝ) (Ψ : ymMomContOuterSinglet G) :
    ymMomContOuterSingletFlow G g (s + t) Ψ =
      ymMomContOuterSingletFlow G g s (ymMomContOuterSingletFlow G g t Ψ) := by
  apply Subtype.ext
  change (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU (s + t) Ψ.1 =
    (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s
      ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU t Ψ.1)
  rw [(ymMomContOuterFriedrichsUSA Nc g G.f).stoneU_add]
  rfl

/-! ### Algebraic BRST cohomology quotient `ker Ω / im Ω` -/

theorem ymMomContOmega_range_le_ker {Nc : ℕ} (G : GaugeAlgebra Nc) :
    LinearMap.range (ymMomContOmega G) ≤ LinearMap.ker (ymMomContOmega G) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  have h := congrArg (fun T : Module.End ℂ (YmMomContState Nc) => T x)
    (ymMomContOmega_nilpotent G)
  simpa [Module.End.mul_apply] using h

/-- The exact BRST states `im Ω` viewed inside `ker Ω`. -/
def ymMomContBrstExact {Nc : ℕ} (G : GaugeAlgebra Nc) :
    Submodule ℂ (LinearMap.ker (ymMomContOmega G)) :=
  Submodule.comap (LinearMap.ker (ymMomContOmega G)).subtype
    (LinearMap.range (ymMomContOmega G))

/-- The algebraic BRST cohomology quotient `H_BRST = ker Ω / im Ω` on `YmMomContState Nc`. -/
abbrev YmMomContBrstCohomology {Nc : ℕ} (G : GaugeAlgebra Nc) : Type :=
  (LinearMap.ker (ymMomContOmega G)) ⧸ (ymMomContBrstExact G)

private theorem ymMomContH_maps_ker {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    {x : YmMomContState Nc} (hx : x ∈ LinearMap.ker (ymMomContOmega G)) :
    ymMomContH G g x ∈ LinearMap.ker (ymMomContOmega G) := by
  rw [LinearMap.mem_ker] at hx ⊢
  have h := congrArg (fun T : Module.End ℂ (YmMomContState Nc) => T x)
    (ymMomContOmega_comm_H G g)
  change ymMomContOmega G (ymMomContH G g x) =
    ymMomContH G g (ymMomContOmega G x) at h
  rw [h, hx, map_zero]

private theorem ymMomContH_maps_exact {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    {x : LinearMap.ker (ymMomContOmega G)} (hx : x ∈ ymMomContBrstExact G) :
    (⟨ymMomContH G g x.1, ymMomContH_maps_ker G g x.2⟩ :
      LinearMap.ker (ymMomContOmega G)) ∈ ymMomContBrstExact G := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨ymMomContH G g y, ?_⟩
  have h := congrArg (fun T : Module.End ℂ (YmMomContState Nc) => T y)
    (ymMomContOmega_comm_H G g)
  change ymMomContOmega G (ymMomContH G g y) =
    ymMomContH G g (ymMomContOmega G y) at h
  rw [h, hy]
  rfl

/-- The restriction of `ymMomContH G g` to `ker Ω`. -/
private def ymMomContHOnKer {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) :
    Module.End ℂ (LinearMap.ker (ymMomContOmega G)) where
  toFun x := ⟨ymMomContH G g x.1, ymMomContH_maps_ker G g x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- **Descended BRST cohomology Hamiltonian** on `ker Ω / im Ω`. -/
def ymMomContBrstHam {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) :
    Module.End ℂ (YmMomContBrstCohomology G) :=
  Submodule.mapQ (ymMomContBrstExact G) (ymMomContBrstExact G) (ymMomContHOnKer G g)
    fun _ hx => ymMomContH_maps_exact G g hx

theorem ymMomContBrstHam_mkQ {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (x : LinearMap.ker (ymMomContOmega G)) :
    ymMomContBrstHam G g (Submodule.mkQ (ymMomContBrstExact G) x) =
      Submodule.mkQ (ymMomContBrstExact G)
        ⟨ymMomContH G g x.1, ymMomContH_maps_ker G g x.2⟩ := rfl

/-- **Uniqueness of the descended BRST cohomology Hamiltonian**: any linear endomorphism of
`ker Ω / im Ω` intertwining the quotient projection with `ymMomContH G g` equals
`ymMomContBrstHam G g`. -/
theorem ymMomContBrstHam_unique {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (L : Module.End ℂ (YmMomContBrstCohomology G))
    (hL : ∀ x : LinearMap.ker (ymMomContOmega G),
      L (Submodule.mkQ (ymMomContBrstExact G) x) =
        Submodule.mkQ (ymMomContBrstExact G)
          ⟨ymMomContH G g x.1, ymMomContH_maps_ker G g x.2⟩) :
    L = ymMomContBrstHam G g := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (ymMomContBrstExact G) q
  exact (hL x).trans (ymMomContBrstHam_mkQ G g x).symm

/-- Scalar counit on `GhostSpace Nc = Λ(ℂ^Nc)` sending the ghost vacuum `1 ↦ 1` and all
generators `ι v ↦ 0`. -/
private def ghostScalarCounit (Nc : ℕ) : GhostSpace Nc →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨(0 : (Fin Nc → ℂ) →ₗ[ℂ] ℂ), fun _ => by simp⟩

private theorem ghostScalarCounit_one (Nc : ℕ) : ghostScalarCounit Nc 1 = 1 :=
  map_one _

private theorem ghostScalarCounit_ι (Nc : ℕ) (v : Fin Nc → ℂ) :
    ghostScalarCounit Nc (ExteriorAlgebra.ι ℂ v) = 0 := by
  unfold ghostScalarCounit
  exact ExteriorAlgebra.lift_ι_apply ℂ (0 : (Fin Nc → ℂ) →ₗ[ℂ] ℂ) (fun _ => by simp) v

private def ghostVacExtract {Nc : ℕ} : YmMomContState Nc →ₗ[ℂ] YmMomContPoly Nc :=
  TensorProduct.lift
    { toFun := fun p => (ghostScalarCounit Nc).toLinearMap.smulRight p
      map_add' := fun p q => LinearMap.ext fun ω => by
        simp only [LinearMap.smulRight_apply, LinearMap.add_apply, smul_add]
      map_smul' := fun c p => LinearMap.ext fun ω => by
        change (ghostScalarCounit Nc ω) • (c • p) = c • ((ghostScalarCounit Nc ω) • p)
        exact smul_comm _ _ _ }

@[simp] private theorem ghostVacExtract_tmul {Nc : ℕ}
    (p : YmMomContPoly Nc) (ω : GhostSpace Nc) :
    ghostVacExtract (p ⊗ₜ[ℂ] ω) = ghostScalarCounit Nc ω • p := rfl

private theorem ghostAnnN_one (Nc : ℕ) (a : Fin Nc) :
    ghostAnnN a (1 : GhostSpace Nc) = 0 := by
  unfold ghostAnnN
  exact CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℂ (Fin Nc → ℂ)))
    (LinearMap.proj a)

private theorem ghostAnnN_ghostCreN_one (Nc : ℕ) (a b : Fin Nc) :
    ghostAnnN b (ghostCreN a (1 : GhostSpace Nc)) =
      if b = a then (1 : GhostSpace Nc) else 0 := by
  have h := congrArg (fun T : Module.End ℂ (GhostSpace Nc) => T (1 : GhostSpace Nc))
    ((ghostN_car (N := Nc)).betachi b a)
  simp only [LinearMap.add_apply, Module.End.mul_apply, ghostAnnN_one, map_zero, add_zero] at h
  by_cases hba : b = a
  · rw [if_pos hba] at h ⊢; simpa using h
  · rw [if_neg hba] at h ⊢; simpa using h

/-- **Ghost-vacuum BRST-to-singlet equivalence**: a ghost-vacuum state `p ⊗ 1` is BRST-closed
(`Ω(p ⊗ 1) = 0`) if and only if `p` is annihilated by every global `SU(N)` generator `𝒢_d`. -/
theorem ymMomCont_brst_ghostVac_iff_gauss_zero {Nc : ℕ} (G : GaugeAlgebra Nc)
    (p : YmMomContPoly Nc) :
    ymMomContOmega G (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 ↔
      ∀ d : Fin Nc, ymMomContGaussPoly G d p = 0 := by
  have hQ_zero : Q G.f (ymMomContChi (Nc := Nc)) (ymMomContBeta (Nc := Nc))
      (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 := by
    unfold Q
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    refine Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun e _ => ?_
    change (G.f a b e : ℝ) • _ = 0
    have hβ : ymMomContBeta e (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 := by
      change p ⊗ₜ[ℂ] (ghostAnnN e (1 : GhostSpace Nc)) = 0
      rw [ghostAnnN_one, TensorProduct.tmul_zero]
    rw [hβ, map_zero, map_zero, smul_zero]
  have hOmega : ymMomContOmega G (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) =
      Complex.I • ∑ a : Fin Nc,
        ymMomContGaussPoly G a p ⊗ₜ[ℂ] (ghostCreN a (1 : GhostSpace Nc)) := by
    rw [ymMomContOmega, LinearMap.smul_apply]
    congr 1
    rw [brstCharge, LinearMap.sub_apply, LinearMap.smul_apply, hQ_zero, smul_zero, sub_zero]
    unfold glin
    simp only [LinearMap.sum_apply, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change mcBos (ymMomContGaussPoly G a) (p ⊗ₜ[ℂ] ghostCreN a (1 : GhostSpace Nc)) = _
    rfl
  rw [hOmega]
  constructor
  · intro h d
    have hsum0 : (∑ a : Fin Nc,
        ymMomContGaussPoly G a p ⊗ₜ[ℂ] (ghostCreN a (1 : GhostSpace Nc))) = 0 :=
      (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
    have happ := congrArg (fun z => ghostVacExtract (ymMomContBeta d z)) hsum0
    simp only [map_zero, map_sum] at happ
    have hterm : ∀ a : Fin Nc,
        ghostVacExtract (ymMomContBeta d
          (ymMomContGaussPoly G a p ⊗ₜ[ℂ] ghostCreN a (1 : GhostSpace Nc))) =
        if d = a then ymMomContGaussPoly G a p else 0 := by
      intro a
      change ghostVacExtract
        (ymMomContGaussPoly G a p ⊗ₜ[ℂ] ghostAnnN d (ghostCreN a (1 : GhostSpace Nc))) = _
      rw [ghostAnnN_ghostCreN_one]
      by_cases hda : d = a
      · rw [if_pos hda, if_pos hda, ghostVacExtract_tmul, ghostScalarCounit_one, one_smul]
      · rw [if_neg hda, if_neg hda, TensorProduct.tmul_zero, map_zero]
    simp_rw [hterm] at happ
    simpa using happ
  · intro hall
    have hsum0 : (∑ a : Fin Nc,
        ymMomContGaussPoly G a p ⊗ₜ[ℂ] (ghostCreN a (1 : GhostSpace Nc))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hall a, TensorProduct.zero_tmul]
    rw [hsum0, smul_zero]

/-! ## Part 6 — Master bundled existence & uniqueness theorems -/

/-- **Master existence & uniqueness theorem for arbitrary `SU(N)` (`N ≥ 2`) continuous-momentum
Yang–Mills in `book.tex`'s nested-Fock/Mehler formalism.**

Bundles:
1. Essential self-adjointness and uniqueness of self-adjoint extensions of both inner `h_QYM^cont`
   and outer `dΓ(h_QYM^cont)`;
2. Unconditional second-quantization Stone identity `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` and
   `n`-Universe pure-power return-amplitude factorization;
3. Unconditional inner and outer spatial-translation commutation with Stone evolution and global
   `SU(N)` colour rotations;
4. Dirac momentum-constraint obstructions (`no_translation_invariant_nonzero_vector`,
   `pure_projector_not_translation_invariant`, `const_k_not_square_integrable`);
5. Closed physical global-`SU(N)` colour-singlet Hilbert subspaces invariant under both time
   evolution and spatial translations;
6. Nilpotent BRST charge `Ω² = 0`, unique descended Hamiltonian on `ker Ω / im Ω`, and the
   ghost-vacuum BRST-to-singlet equivalence `Ω(p ⊗ 1) = 0 ↔ ∀ d, 𝒢_d p = 0`.

Does **not** claim the physical 1-Universe excitation mass gap or the Clay/OS 4D continuum
Yang–Mills statement. -/
theorem suN_ymMomCont_existence_and_uniqueness (N : ℕ) (hN : 2 ≤ N) (g : ℝ) :
    let Nc := N ^ 2 - 1
    let G := suNGaugeAlgebra N hN
    EssentiallySelfAdjointOn (polyGaussCore (d := 3 + 3 * Nc))
      (ymMomContModel Nc g G.f).innerHam ∧
    EssentiallySelfAdjointOn _ (ymMomContModel Nc g G.f).outerHam ∧
    (∀ t : ℝ,
      (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU t =
        gammaBosonicCompleteCLM (L2dSpace (3 + 3 * Nc))
          ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU t)
          (fun x => (ymMomContInnerFriedrichsUSA Nc g G.f).norm_stoneU_apply t x)) ∧
    (∀ (t : ℝ) (n : ℕ) (ψ : L2d (3 + 3 * Nc)),
      ⟪ymPurePowBosonicState n ψ,
        (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU t (ymPurePowBosonicState n ψ)⟫_ℂ =
        ⟪ψ, (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU t ψ⟫_ℂ ^ n) ∧
    (∀ (a : Fin 3 → ℝ) (t : ℝ),
      (ymMomContTranslationCLM Nc a).comp
          ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU t) =
        ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU t).comp
          (ymMomContTranslationCLM Nc a) ∧
      (ymMomContOuterTranslationCLM Nc a).comp
          ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU t) =
        ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU t).comp
          (ymMomContOuterTranslationCLM Nc a)) ∧
    (∀ (d : Fin Nc) (t : ℝ) (a : Fin 3 → ℝ),
      (ymMomContTranslationCLM Nc a).comp
          (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap =
        (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          (ymMomContTranslationCLM Nc a) ∧
      (ymMomContOuterTranslationCLM Nc a).comp
          (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap =
        (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          (ymMomContOuterTranslationCLM Nc a)) ∧
    (∀ ψ : L2d (3 + 3 * Nc),
      (∀ a : Fin 3 → ℝ, ymMomContTranslationU Nc a ψ = ψ) → ψ = 0) ∧
    IsClosed (ymMomContInnerSinglet G : Set (L2d (3 + 3 * Nc))) ∧
    IsClosed (ymMomContOuterSinglet G : Set (hbosonicFock (L2dSpace (3 + 3 * Nc)))) ∧
    (∀ (s : ℝ) {ψ : L2d (3 + 3 * Nc)}, ψ ∈ ymMomContInnerSinglet G →
      (ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s ψ ∈ ymMomContInnerSinglet G) ∧
    (∀ (s : ℝ) {Ψ : hbosonicFock (L2dSpace (3 + 3 * Nc))}, Ψ ∈ ymMomContOuterSinglet G →
      (ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s Ψ ∈ ymMomContOuterSinglet G) ∧
    ymMomContOmega G * ymMomContOmega G = 0 ∧
    (∀ p : YmMomContPoly Nc,
      ymMomContOmega G (p ⊗ₜ[ℂ] (1 : GhostSpace Nc)) = 0 ↔
        ∀ d : Fin Nc, ymMomContGaussPoly G d p = 0) := by
  dsimp only
  let Nc := N ^ 2 - 1
  let G := suNGaugeAlgebra N hN
  refine ⟨ymMomCont_inner_esa Nc g G.f,
    ymMomCont_outer_esa Nc g G.f,
    ymMomCont_outerStoneFlow_eq_gammaBosonic Nc g G.f,
    ymMomCont_outer_purePow_return_amplitude Nc g G.f,
    fun a t => ⟨ymMomContTranslationU_comm_innerStoneFlow Nc g G.f a t,
      ymMomContOuterTranslationU_comm_outerStoneFlow Nc g G.f a t⟩,
    fun d t a => ⟨ymMomContTranslationU_comm_colorFlow G d t a,
      ymMomContOuterTranslationU_comm_outerColorFlow G d t a⟩,
    ymMomCont_no_translation_invariant_nonzero_vector Nc,
    ymMomContInnerSinglet_isClosed G,
    ymMomContOuterSinglet_isClosed G,
    fun s _ hψ => ymMomContInnerSinglet_stoneU_mem G g s hψ,
    fun s _ hΨ => ymMomContOuterSinglet_stoneU_mem G g s hΨ,
    ymMomContOmega_nilpotent G,
    ymMomCont_brst_ghostVac_iff_gauss_zero G⟩

/-- Concrete `SU(2)` (`Nc = 3`, `12` continuous coordinates) specialization of
`suN_ymMomCont_existence_and_uniqueness`. -/
def su2_ymMomCont_existence_and_uniqueness (g : ℝ) :=
  suN_ymMomCont_existence_and_uniqueness 2 (by norm_num) g

/-- Concrete `SU(3)` (`Nc = 8`, `27` continuous coordinates) specialization of
`suN_ymMomCont_existence_and_uniqueness`. -/
def su3_ymMomCont_existence_and_uniqueness (g : ℝ) :=
  suN_ymMomCont_existence_and_uniqueness 3 (by norm_num) g

end
end BookProof.YangMillsExistenceUniqueness
