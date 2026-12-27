import Mathlib
import BookProof.Sm.ChapterSmMomCont
import BookProof.Sm.ChapterSmGradedFockEsa
import BookProof.Phi4.ChapterScalarMomentumConstraint
import BookProof.Qym.ChapterYangMillsK0MassGap
import BookProof.Qym.ChapterYangMillsExistenceUniqueness
import BookProof.Qym.ChapterYangMillsGaussDominationBoundary
import BookProof.Toolbox.ChapterHermiteRelativeBound
import BookProof.Toolbox.ChapterFriedrichsExtension
import BookProof.Toolbox.ChapterStoneBridge

/-!
# Existence, Uniqueness, Symmetry, BRST Descent, and Sectorwise Mass-Gap Dichotomy for the Direct-Fourier Standard Model

This module completes the formalization of the direct-Fourier Standard Model (`SM-DF4`/`SM-DF5`/
`SM-DF6` and the compact-resolvent excitation-gap machinery reused by Quantum Gravity):

1. **Reusable momentum-translation unitary `genTranslationU d hd` (`d ≥ 3`):**
   Acts on the center-of-mass momentum coordinates `k = (x₀, x₁, x₂)` of `L²(ℝᵈ)` as
   `exp(i a · k)`. Commutes unconditionally with `innerStoneFlow` for any `M : Model d k r` whose
   dynamical momentum coordinates all satisfy `3 ≤ (M.momentum m).val` (reused for both SM `d = 43`
   and QG `d = 12`). Includes the `L²` obstructions to pure translation invariance and the
   mixed-state `DensityMix` invariance theorem.
2. **SM (`d = 43`) instantiation:**
   * `smMomContTranslationU`, `smMomContOuterTranslationU`,
   * `smMomContTranslationU_comm_innerStoneFlow`, `smMomContOuterTranslationU_comm_outerStoneFlow`,
   * `smMomCont_no_translation_invariant_nonzero_vector`,
     `smMomCont_pure_projector_not_translation_invariant`, `smMomCont_const_k_not_square_integrable`,
   * `smTranslationMix_return_amplitude_eq`, `smOuterTranslationMix_return_amplitude_eq`,
   * `smMomCont_k0_bounded_continuous_observable_limit`.
3. **Local-vs-global symmetry boundary, algebraic BRST descent, and Gauss domination obstruction:**
   * `smMomCont_hypercharge_local_gauss_comm`: Abelian `U(1)_Y` momentum-space Gauss shift
     `∑_j k_j ∂_{B_j}` annihilates `smBCross` identically (`k × k = 0`).
   * `smMomCont_gluon_local_shift_not_comm` and `smMomCont_weak_local_shift_not_comm`:
     non-Abelian quartic commutators break bare local shifts whenever `gs ≠ 0, f^{abc} ≠ 0`
     (resp. `gw ≠ 0, ε^{mbc} ≠ 0`).
   * `SmMomContBrstComplex`, `SmMomContBrstCohomology`, `smMomContBrstHam`: algebraic `Q² = 0`,
     `[H, Q] = 0`, and descent to `H⁰(Q) = ker Q / im Q`.
   * `sm163_not_hamControlsChargeOnCore`: direct instantiation of
     `YangMillsGaussDominationBoundary.not_hamControlsChargeOnCore`.
4. **Generic compact-resolvent excitation gap & SM sectorwise mass-gap dichotomy:**
   * `isCompactOperator_formExt_of_quadOp_le`: any positive symmetric operator on `L²(ℝᵈ)` whose
     quadratic form dominates `c₀ · quadOp (fun _ => 1)` (`c₀ > 0`) has compact form embedding
     `formExt P` (proved via finite-degree Hermite projections).
   * `compact_friedrichs_discrete_excitation_gap`: any `P : PosSymOp F` with compact `formExt P`
     and `‖friedrichsResolvent P‖ > 0` attains its ground energy `μ₀ = ‖R‖⁻¹ - 1` on a
     nontrivial finite-dimensional ground eigenspace `E₀ = ker(R - ‖R‖ • I)` and has a strict
     discrete excitation gap `δ > 0` on `E₀⊥ ∩ dom(A)`.
   * `sm_higgs_k0_excitation_gap`: 4D quartic Higgs oscillator (`m_H > 0, λ ≥ 0`).
   * `sm_qcd_k0_excitation_gap`, `sm_weak_k0_excitation_gap`, and
     `sm_sector_mass_gap_dichotomy` (combining QCD, weak, Higgs gaps with unbroken-`U(1)_em`
     photon IR gaplessness `smMomCont_photon_ir_no_gap`).

## Honest boundary

The global/BRST statements in Part 3 are algebraic on the polynomial core and a finite-grade
BRST complex; the QCD and weak excitation gaps are at the `k = 0` rest-frame pure-gauge sectors;
the unbroken-`U(1)_em` photon remains IR-gapless; and the negative-Dirac unboundedness of the full
chiral matter sector is documented in `ChapterSmGradedFockEsa`. This does not prove the Tier-4
Clay/Osterwalder–Schrader 4D continuum Standard Model.
-/

namespace BookProof.SmExistenceUniqueness

open MeasureTheory Complex MvPolynomial Filter Topology
open scoped BigOperators InnerProductSpace Matrix
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsHermite
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.SmHamiltonian BookProof.SmMomCont BookProof.SmMomContFullEsa
open BookProof.Phi4
open BookProof.YangMillsK0MassGap BookProof.YangMillsK0ExcitationGap
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsExistenceUniqueness
open BookProof.Qym.GaussDominationBoundary
open BookProof.SecondQuantizationFriedrichs BookProof.FockStatistics
open BookProof.HyperbolicQuadratic BookProof.HermiteRelative
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical
open BookProof.YangMillsFriedrichs BookProof.SecondQuantizationCore
open BookProof.TensorCore BookProof.DirectSumEsa
open BookProof.HermiteProductBasis BookProof.YangMillsSUNSymmetry
open BookProof.BookBrstYangMills BookProof.Qym.GaussHamiltonianDomain

noncomputable section

/-! ## Part 1 — Generic momentum-translation unitary `genTranslationU` (`d ≥ 3`) -/

/-- Embedding of the 3 center-of-mass momentum coordinates `k = (k₀, k₁, k₂)` into `Fin d`. -/
def kCoord (d : ℕ) (hd : 3 ≤ d) (i : Fin 3) : Fin d := ⟨i.val, by omega⟩

theorem kCoord_injective (d : ℕ) (hd : 3 ≤ d) : Function.Injective (kCoord d hd) := by
  intro i j h
  have hv : (kCoord d hd i).val = (kCoord d hd j).val := congrArg Fin.val h
  exact Fin.ext hv

theorem kCoord_ne_of_three_le {d : ℕ} (hd : 3 ≤ d) (i : Fin 3) {α : Fin d} (hα : 3 ≤ α.val) :
    kCoord d hd i ≠ α := by
  intro h
  have := congrArg Fin.val h
  dsimp [kCoord] at this
  omega

/-- Spatial-translation phase `exp(i a · k)` on `ℝᵈ` acting on the first 3 momentum coordinates. -/
def genTranslationPhase (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (x : Vd d) : ℂ :=
  Complex.exp (Complex.I * ((∑ i : Fin 3, a i * x (kCoord d hd i) : ℝ) : ℂ))

theorem continuous_genTranslationPhase (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) :
    Continuous (genTranslationPhase d hd a) := by
  unfold genTranslationPhase
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (PiLp.continuous_apply 2 _ _)

theorem norm_genTranslationPhase (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (x : Vd d) :
    ‖genTranslationPhase d hd a x‖ = 1 := by
  unfold genTranslationPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem genTranslationPhase_zero (d : ℕ) (hd : 3 ≤ d) (x : Vd d) :
    genTranslationPhase d hd 0 x = 1 := by
  simp [genTranslationPhase]

theorem genTranslationPhase_add (d : ℕ) (hd : 3 ≤ d) (a b : Fin 3 → ℝ) (x : Vd d) :
    genTranslationPhase d hd (a + b) x =
      genTranslationPhase d hd a x * genTranslationPhase d hd b x := by
  unfold genTranslationPhase
  rw [← Complex.exp_add]
  congr 1
  have hs : ∑ i : Fin 3, (a + b) i * x (kCoord d hd i) =
      (∑ i : Fin 3, a i * x (kCoord d hd i)) + (∑ i : Fin 3, b i * x (kCoord d hd i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
  rw [hs]; push_cast; ring

theorem genTranslationPhase_neg (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (x : Vd d) :
    genTranslationPhase d hd (-a) x = (genTranslationPhase d hd a x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← genTranslationPhase_add, neg_add_cancel, genTranslationPhase_zero]

private theorem genPhaseMul_memLp (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (u : L2d d) :
    MemLp (fun x : Vd d => genTranslationPhase d hd a x * (u : Vd d → ℂ) x) 2 volume := by
  have hm : AEStronglyMeasurable
      (fun x : Vd d => genTranslationPhase d hd a x * (u : Vd d → ℂ) x) volume :=
    (continuous_genTranslationPhase d hd a).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine (Lp.memLp u).mono hm (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_genTranslationPhase, one_mul]

private def genPhaseMulLinear (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) : L2d d →ₗ[ℂ] L2d d where
  toFun u := (genPhaseMul_memLp d hd a u).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(genPhaseMul_memLp d hd a (u + v)).coeFn_toLp,
      Lp.coeFn_add ((genPhaseMul_memLp d hd a u).toLp _) ((genPhaseMul_memLp d hd a v).toLp _),
      (genPhaseMul_memLp d hd a u).coeFn_toLp,
      (genPhaseMul_memLp d hd a v).coeFn_toLp,
      Lp.coeFn_add u v] with x huv hadd hu hv hsum
    rw [huv, hadd, Pi.add_apply, hu, hv, hsum, Pi.add_apply, mul_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [(genPhaseMul_memLp d hd a (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((genPhaseMul_memLp d hd a u).toLp _),
      (genPhaseMul_memLp d hd a u).coeFn_toLp,
      Lp.coeFn_smul c u] with x hcu hsm hu hc
    rw [hcu, RingHom.id_apply, hsm, Pi.smul_apply, hu, hc, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private theorem genPhaseMulLinear_coeFn (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (u : L2d d) :
    (genPhaseMulLinear d hd a u : Vd d → ℂ) =ᵐ[volume]
      fun x => genTranslationPhase d hd a x * (u : Vd d → ℂ) x :=
  (genPhaseMul_memLp d hd a u).coeFn_toLp

private theorem genPhaseMulLinear_add (d : ℕ) (hd : 3 ≤ d) (a b : Fin 3 → ℝ) (u : L2d d) :
    genPhaseMulLinear d hd (a + b) u =
      genPhaseMulLinear d hd a (genPhaseMulLinear d hd b u) := by
  refine Lp.ext ?_
  filter_upwards [genPhaseMulLinear_coeFn d hd (a + b) u,
    genPhaseMulLinear_coeFn d hd a (genPhaseMulLinear d hd b u),
    genPhaseMulLinear_coeFn d hd b u] with x h1 h2 h3
  rw [h1, h2, h3, genTranslationPhase_add, mul_assoc]

private theorem genPhaseMulLinear_zero (d : ℕ) (hd : 3 ≤ d) (u : L2d d) :
    genPhaseMulLinear d hd 0 u = u := by
  refine Lp.ext ?_
  filter_upwards [genPhaseMulLinear_coeFn d hd 0 u] with x h1
  rw [h1, genTranslationPhase_zero, one_mul]

/-- **Generic momentum-space spatial translation unitary** `U(a) = exp(i a · k)` on `L²(ℝᵈ)`
(`d ≥ 3`). -/
def genTranslationU (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) : L2d d ≃ₗᵢ[ℂ] L2d d where
  toLinearMap := genPhaseMulLinear d hd a
  invFun := genPhaseMulLinear d hd (-a)
  left_inv u := by
    change genPhaseMulLinear d hd (-a) (genPhaseMulLinear d hd a u) = u
    rw [← genPhaseMulLinear_add, neg_add_cancel, genPhaseMulLinear_zero]
  right_inv u := by
    change genPhaseMulLinear d hd a (genPhaseMulLinear d hd (-a) u) = u
    rw [← genPhaseMulLinear_add, add_neg_cancel, genPhaseMulLinear_zero]
  norm_map' u := by
    have hsq : ‖genPhaseMulLinear d hd a u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hre1 : ‖genPhaseMulLinear d hd a u‖ ^ 2 =
          RCLike.re ⟪genPhaseMulLinear d hd a u, genPhaseMulLinear d hd a u⟫_ℂ :=
        @norm_sq_eq_re_inner ℂ _ _ _ _ _
      have hre2 : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ _
      rw [hre1, hre2, L2.inner_def, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [genPhaseMulLinear_coeFn d hd a u] with x hx
      rw [hx, RCLike.inner_apply', RCLike.inner_apply', map_mul]
      have hph : starRingEnd ℂ (genTranslationPhase d hd a x) *
          genTranslationPhase d hd a x = 1 := by
        rw [Complex.conj_mul', norm_genTranslationPhase]; norm_num
      calc starRingEnd ℂ (genTranslationPhase d hd a x) * starRingEnd ℂ ((u : Vd d → ℂ) x) *
              (genTranslationPhase d hd a x * (u : Vd d → ℂ) x)
          = (starRingEnd ℂ (genTranslationPhase d hd a x) * genTranslationPhase d hd a x) *
              (starRingEnd ℂ ((u : Vd d → ℂ) x) * (u : Vd d → ℂ) x) := by ring
        _ = starRingEnd ℂ ((u : Vd d → ℂ) x) * (u : Vd d → ℂ) x := by rw [hph, one_mul]
    change ‖genPhaseMulLinear d hd a u‖ = ‖u‖
    nlinarith [norm_nonneg (genPhaseMulLinear d hd a u), norm_nonneg u]

/-- Continuous linear map form of `genTranslationU d hd a`. -/
abbrev genTranslationCLM (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) : L2d d →L[ℂ] L2d d :=
  (genTranslationU d hd a).toLinearIsometry.toContinuousLinearMap

theorem genTranslationU_coeFn (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (u : L2d d) :
    (genTranslationU d hd a u : Vd d → ℂ) =ᵐ[volume]
      fun x => genTranslationPhase d hd a x * (u : Vd d → ℂ) x :=
  genPhaseMulLinear_coeFn d hd a u

theorem genTranslationU_zero (d : ℕ) (hd : 3 ≤ d) (u : L2d d) :
    genTranslationU d hd 0 u = u := genPhaseMulLinear_zero d hd u

theorem genTranslationU_add (d : ℕ) (hd : 3 ≤ d) (a b : Fin 3 → ℝ) (u : L2d d) :
    genTranslationU d hd (a + b) u = genTranslationU d hd a (genTranslationU d hd b u) :=
  genPhaseMulLinear_add d hd a b u

theorem genTranslationU_symm (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) :
    (genTranslationU d hd a).symm = genTranslationU d hd (-a) := by
  ext u; rfl

private def genMomLinPoly (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) : MvPolynomial (Fin d) ℂ :=
  ∑ i : Fin 3, ((a i : ℝ) : ℂ) • X (kCoord d hd i)

private def genTaylorPhasePoly (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (N : ℕ) :
    MvPolynomial (Fin d) ℂ :=
  ∑ n ∈ Finset.range N, (Complex.I ^ n / (n.factorial : ℂ)) • (genMomLinPoly d hd a) ^ n

private theorem pderiv_genTaylorPhasePoly_eq_zero {d : ℕ} (hd : 3 ≤ d) (a : Fin 3 → ℝ) (N : ℕ)
    {α : Fin d} (hα : 3 ≤ α.val) :
    pderiv α (genTaylorPhasePoly d hd a N) = 0 := by
  have hp0 : pderiv α (genMomLinPoly d hd a) = 0 := by
    unfold genMomLinPoly; rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.map_smul, pderiv_X_of_ne (kCoord_ne_of_three_le hd i hα), smul_zero]
  have hpow : ∀ n : ℕ, pderiv α ((genMomLinPoly d hd a) ^ n) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pderiv_mul, ih, hp0, zero_mul, mul_zero, add_zero]
  unfold genTaylorPhasePoly; rw [map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Derivation.map_smul, hpow n, smul_zero]

private theorem momOp_mul_genPhase_comm {d : ℕ} (hd : 3 ≤ d) (a : Fin 3 → ℝ) (N : ℕ)
    {α : Fin d} (hα : 3 ≤ α.val) (q : MvPolynomial (Fin d) ℂ) :
    momOp α (genTaylorPhasePoly d hd a N * q) = genTaylorPhasePoly d hd a N * momOp α q := by
  have hApply : ∀ s : MvPolynomial (Fin d) ℂ,
      momOp α s = (-Complex.I) • (pderiv α s - ((1 / 2 : ℝ) : ℂ) • (X α * s)) := fun _ => rfl
  simp only [hApply, pderiv_mul, pderiv_genTaylorPhasePoly_eq_zero hd a N hα, zero_mul, zero_add,
    MvPolynomial.smul_eq_C_mul]
  ring

private theorem genEval_taylorPhasePoly (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (N : ℕ) (x : Vd d) :
    MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) (genTaylorPhasePoly d hd a N) =
      ∑ n ∈ Finset.range N,
        (Complex.I * ((∑ i : Fin 3, a i * x (kCoord d hd i) : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) := by
  unfold genTaylorPhasePoly genMomLinPoly
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_pow, eval_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hs : (∑ i : Fin 3, ((a i : ℝ) : ℂ) * ((x (kCoord d hd i) : ℝ) : ℂ)) =
      ((∑ i : Fin 3, a i * x (kCoord d hd i) : ℝ) : ℂ) := by push_cast; rfl
  rw [hs, mul_pow]; ring

private theorem norm_genEval_taylorPhasePoly_le (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (N : ℕ)
    (x : Vd d) :
    ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) (genTaylorPhasePoly d hd a N)‖ ≤
      Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) := by
  rw [genEval_taylorPhasePoly]
  let z : ℂ := Complex.I * ((∑ i : Fin 3, a i * x (kCoord d hd i) : ℝ) : ℂ)
  have hz : ‖z‖ ≤ (∑ i : Fin 3, |a i|) * ‖x‖ := by
    calc ‖Complex.I * ((∑ i : Fin 3, a i * x (kCoord d hd i) : ℝ) : ℂ)‖
        = |∑ i : Fin 3, a i * x (kCoord d hd i)| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 3, |a i * x (kCoord d hd i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, |a i| * ‖x‖ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (kCoord d hd i))
            (abs_nonneg _)
      _ = (∑ i : Fin 3, |a i|) * ‖x‖ := by rw [← Finset.sum_mul]
  calc ‖∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖
      ≤ ∑ n ∈ Finset.range N, ‖z ^ n / (n.factorial : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, ‖z‖ ^ n / (n.factorial : ℝ) :=
        Finset.sum_congr rfl fun n _ => by rw [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ n ∈ Finset.range N, ((∑ i : Fin 3, |a i|) * ‖x‖) ^ n / (n.factorial : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
    _ ≤ Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) :=
        Real.sum_le_exp_of_nonneg
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)) N

private theorem tendsto_genEval_taylorPhasePoly (d : ℕ) (hd : 3 ≤ d) (a : Fin 3 → ℝ) (x : Vd d) :
    Tendsto (fun N =>
      MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) (genTaylorPhasePoly d hd a N))
      atTop (nhds (genTranslationPhase d hd a x)) := by
  simp_rw [genEval_taylorPhasePoly]
  unfold genTranslationPhase
  have hsum := Complex.exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp
    (Complex.I * ((∑ i : Fin 3, a i * x (kCoord d hd i) : ℝ) : ℂ))).tendsto_sum_nat
  simpa [div_eq_mul_inv, mul_comm] using hsum

private theorem gen_pow_mul_exp_bound_16 (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-t ^ 2 / 16) ≤ 1 + 16 ^ k * (Nat.factorial k : ℝ) := by
  have hdiv : (t ^ 2 / 16) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t ^ 2 / 16) :=
    Real.pow_div_factorial_le_exp (t ^ 2 / 16) (by positivity) k
  have htk : (t ^ 2) ^ k ≤ (16 ^ k * (Nat.factorial k : ℝ)) * Real.exp (t ^ 2 / 16) := by
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have h1 : (t ^ 2 / 16) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (t ^ 2 / 16) := by
      rw [div_le_iff₀ hfac] at hdiv; linarith
    rw [div_pow] at h1
    have h16 : (0 : ℝ) < 16 ^ k := by positivity
    rw [div_le_iff₀ h16] at h1
    linarith
  by_cases ht1 : t ≤ 1
  · have h1 : t ^ k ≤ 1 := pow_le_one₀ ht ht1
    have h2 : Real.exp (-t ^ 2 / 16) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
    have h3 : (0 : ℝ) ≤ 16 ^ k * (Nat.factorial k : ℝ) := by positivity
    calc t ^ k * Real.exp (-t ^ 2 / 16) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ ≤ 1 + 16 ^ k * (Nat.factorial k : ℝ) := by linarith
  · push_neg at ht1
    have hpow : t ^ k ≤ (t ^ 2) ^ k :=
      pow_le_pow_left₀ ht (by nlinarith) k
    have hmul : (t ^ 2) ^ k * Real.exp (-t ^ 2 / 16) ≤ 16 ^ k * (Nat.factorial k : ℝ) := by
      calc (t ^ 2) ^ k * Real.exp (-t ^ 2 / 16)
          ≤ ((16 ^ k * (Nat.factorial k : ℝ)) * Real.exp (t ^ 2 / 16)) *
              Real.exp (-t ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right htk (Real.exp_pos _).le
        _ = 16 ^ k * (Nat.factorial k : ℝ) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    calc t ^ k * Real.exp (-t ^ 2 / 16)
        ≤ (t ^ 2) ^ k * Real.exp (-t ^ 2 / 16) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ 1 + 16 ^ k * (Nat.factorial k : ℝ) := by linarith

private theorem gen_exists_poly_exp_bound {d : ℕ} (q : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vd d,
      ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ *
        Real.exp (-‖x‖ ^ 2 / 16) ≤ C := by
  let C : ℝ := ∑ m ∈ q.support,
    ‖q.coeff m‖ * (1 + 16 ^ (∑ j : Fin d, m j) * (Nat.factorial (∑ j : Fin d, m j) : ℝ))
  refine ⟨C, Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (by positivity), fun x => ?_⟩
  have h1 : ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ ≤
      ∑ m ∈ q.support, ‖q.coeff m‖ * ‖x‖ ^ (∑ j : Fin d, m j) := by
    rw [MvPolynomial.eval_eq']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ j : Fin d, ‖((x j : ℝ) : ℂ) ^ m j‖
        = ∏ j : Fin d, |x j| ^ m j := Finset.prod_congr rfl fun j _ => by
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∏ j : Fin d, ‖x‖ ^ m j := Finset.prod_le_prod
            (fun _ _ => by positivity)
            (fun j _ => pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) _)
      _ = ‖x‖ ^ (∑ j : Fin d, m j) := by rw [Finset.prod_pow_eq_pow_sum]
  calc ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ * Real.exp (-‖x‖ ^ 2 / 16)
      ≤ (∑ m ∈ q.support, ‖q.coeff m‖ * ‖x‖ ^ (∑ j : Fin d, m j)) *
          Real.exp (-‖x‖ ^ 2 / 16) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ∑ m ∈ q.support, ‖q.coeff m‖ * (‖x‖ ^ (∑ j : Fin d, m j) * Real.exp (-‖x‖ ^ 2 / 16)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ C := Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (gen_pow_mul_exp_bound_16 _ (norm_nonneg x)) (norm_nonneg _)

private theorem tendsto_pgLp_genTaylorPhase_mul {d : ℕ} (hd : 3 ≤ d) (a : Fin 3 → ℝ)
    (q : MvPolynomial (Fin d) ℂ) :
    Tendsto (fun N => pgLp (genTaylorPhasePoly d hd a N * q)) atTop
      (nhds (genTranslationU d hd a (pgLp q))) := by
  let s : ℝ := ∑ i : Fin 3, |a i|
  obtain ⟨Cq, hCq0, hCq⟩ := gen_exists_poly_exp_bound q
  let B : ℝ := 2 * Cq * Real.exp (4 * s ^ 2)
  have hB0 : 0 ≤ B := by positivity
  have hdom_int : Integrable (fun x : Vd d => B ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume :=
    (integrable_gauss (d := d) (c := 1 / 4) (by norm_num)).const_mul _
  let g : Vd d → ℂ := fun x => genTranslationPhase d hd a x * pgFun q x
  let F : ℕ → Vd d → ℝ := fun N x => ‖pgFun (genTaylorPhasePoly d hd a N * q) x - g x‖ ^ 2
  have hbound : ∀ N, ∀ᵐ x : Vd d ∂volume,
      ‖F N x‖ ≤ B ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := fun N => by
    filter_upwards with x
    have hph : ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ))
        (genTaylorPhasePoly d hd a N) - genTranslationPhase d hd a x‖ ≤ 2 * Real.exp (s * ‖x‖) :=
      (norm_sub_le _ _).trans (by
        rw [norm_genTranslationPhase]
        have h1 := norm_genEval_taylorPhasePoly_le d hd a N x
        have h2 : 1 ≤ Real.exp (s * ‖x‖) := Real.one_le_exp (by positivity)
        linarith)
    have hexp : s * ‖x‖ - ‖x‖ ^ 2 / 4 ≤ 4 * s ^ 2 - ‖x‖ ^ 2 / 16 - ‖x‖ ^ 2 / 8 := by
      nlinarith [sq_nonneg (‖x‖ / 4 - 2 * s)]
    have hsub : ‖pgFun (genTaylorPhasePoly d hd a N * q) x - g x‖ ≤
        B * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by
      have heq : pgFun (genTaylorPhasePoly d hd a N * q) x - g x =
          (MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) (genTaylorPhasePoly d hd a N) -
            genTranslationPhase d hd a x) *
            MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q *
            ((gaussD x : ℝ) : ℂ) := by
        dsimp only [g, pgFun]; rw [map_mul]; ring
      rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussD_pos x).le]
      calc _ ≤ (2 * Real.exp (s * ‖x‖)) *
              ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ * gaussD x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hph (norm_nonneg _)) (gaussD_pos x).le
        _ = 2 * ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ *
              Real.exp (s * ‖x‖ - ‖x‖ ^ 2 / 4) := by
            unfold gaussD
            rw [show s * ‖x‖ - ‖x‖ ^ 2 / 4 = s * ‖x‖ + (-‖x‖ ^ 2 / 4) by ring, Real.exp_add]
            ring
        _ ≤ 2 * ‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ *
              Real.exp (4 * s ^ 2 - ‖x‖ ^ 2 / 16 - ‖x‖ ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
        _ = 2 * Real.exp (4 * s ^ 2) *
              (‖MvPolynomial.eval (fun j : Fin d => ((x j : ℝ) : ℂ)) q‖ *
                Real.exp (-‖x‖ ^ 2 / 16)) * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by
            rw [show 4 * s ^ 2 - ‖x‖ ^ 2 / 16 - ‖x‖ ^ 2 / 8 =
                4 * s ^ 2 + (-‖x‖ ^ 2 / 16) + (-(1 / 8 : ℝ) * ‖x‖ ^ 2) by ring,
                Real.exp_add, Real.exp_add]; ring
        _ ≤ 2 * Real.exp (4 * s ^ 2) * Cq * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCq x) (by positivity)) (Real.exp_pos _).le
        _ = B * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by dsimp [B]; ring
    dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖pgFun (genTaylorPhasePoly d hd a N * q) x - g x‖ ^ 2
        ≤ (B * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsub 2
      _ = B ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
  have hlim : ∀ᵐ x : Vd d ∂volume, Tendsto (fun N => F N x) atTop (nhds 0) := by
    filter_upwards with x
    have hcont : Continuous (fun z : ℂ => ‖z * pgFun q x - g x‖ ^ 2) := by fun_prop
    have ht := (hcont.tendsto (genTranslationPhase d hd a x)).comp
      (tendsto_genEval_taylorPhasePoly d hd a x)
    have hval : ‖genTranslationPhase d hd a x * pgFun q x - g x‖ ^ 2 = 0 := by simp [g]
    rw [hval] at ht
    refine ht.congr fun N => ?_
    dsimp only [F, Function.comp_apply, pgFun]
    rw [map_mul, mul_assoc]
  have hcg : Continuous g :=
    (continuous_genTranslationPhase d hd a).mul (continuous_pgFun q)
  have hInt := MeasureTheory.tendsto_integral_of_dominated_convergence _
    (fun N => (((continuous_pgFun _).sub hcg).norm.pow 2).aestronglyMeasurable)
    hdom_int hbound hlim
  simp only [integral_zero] at hInt
  have hsq : ∀ N, ‖pgLp (genTaylorPhasePoly d hd a N * q) - genTranslationU d hd a (pgLp q)‖ ^ 2 =
      ∫ x : Vd d, F N x := fun N => by
    let dLp : L2d d := pgLp (genTaylorPhasePoly d hd a N * q) - genTranslationU d hd a (pgLp q)
    have hcoe : (dLp : Vd d → ℂ) =ᵐ[volume]
        fun x => pgFun (genTaylorPhasePoly d hd a N * q) x - g x := by
      filter_upwards [Lp.coeFn_sub (pgLp (genTaylorPhasePoly d hd a N * q))
          (genTranslationU d hd a (pgLp q)),
        pgLp_coeFn _, genTranslationU_coeFn d hd a (pgLp q), pgLp_coeFn q] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    have hre : ‖dLp‖ ^ 2 = RCLike.re ⟪dLp, dLp⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ dLp
    have hin : ⟪dLp, dLp⟫_ℂ = ∫ x : Vd d, ((F N x : ℝ) : ℂ) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, RCLike.inner_apply', Complex.conj_mul']; simp [F]
    rw [hre, hin, integral_complex_ofReal]; simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrt : Tendsto (fun N => Real.sqrt (∫ x : Vd d, F N x)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hInt
  have heq : (fun N => Real.sqrt (∫ x : Vd d, F N x)) =
      fun N => ‖pgLp (genTaylorPhasePoly d hd a N * q) - genTranslationU d hd a (pgLp q)‖ := by
    funext N; rw [← hsq N, Real.sqrt_sq (norm_nonneg _)]
  rw [heq, Real.sqrt_zero] at hrt
  exact hrt

private theorem model_innerHam_mul_genTaylorPhasePoly {d k r : ℕ} (hd : 3 ≤ d)
    (M : Model d k r) (hM : ∀ m : Fin k, 3 ≤ (M.momentum m).val)
    (a : Fin 3 → ℝ) (N : ℕ) (q : MvPolynomial (Fin d) ℂ) :
    M.innerHam ⟨pgLp (genTaylorPhasePoly d hd a N * q), pgLp_mem_core _⟩ =
      pgLp (genTaylorPhasePoly d hd a N *
        (((1 / 2 : ℝ) : ℂ) • (∑ m : Fin k, momOp (M.momentum m) (momOp (M.momentum m) q) +
          ∑ j : Fin r, M.form j * (M.form j * q)))) := by
  rw [Model.innerHam_pgLp]
  congr 1
  simp only [MvPolynomial.smul_eq_C_mul, mul_add, Finset.mul_sum]
  have hm : ∀ m : Fin k,
      momOp (M.momentum m) (momOp (M.momentum m) (genTaylorPhasePoly d hd a N * q)) =
        genTaylorPhasePoly d hd a N * momOp (M.momentum m) (momOp (M.momentum m) q) := fun m => by
    rw [momOp_mul_genPhase_comm hd a N (hM m) q,
      momOp_mul_genPhase_comm hd a N (hM m) (momOp (M.momentum m) q)]
  simp_rw [hm]
  have hf : ∀ j : Fin r,
      M.form j * (M.form j * (genTaylorPhasePoly d hd a N * q)) =
        genTaylorPhasePoly d hd a N * (M.form j * (M.form j * q)) := fun _ => by ring
  simp_rw [hf]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

private theorem genTranslationU_core_mem_clGraph {d k r : ℕ} (hd : 3 ≤ d)
    (M : Model d k r) (hM : ∀ m : Fin k, 3 ≤ (M.momentum m).val)
    (a : Fin 3 → ℝ) (v : polyGaussCore (d := d)) :
    (genTranslationU d hd a (v : L2d d), genTranslationU d hd a (M.innerHam v)) ∈
      clGraph M.innerHam := by
  set q := (coreRepPoly d).equiv.symm v
  have hv : (coreRepPoly d).equiv q = v := LinearEquiv.apply_symm_apply _ _
  have hv_coe : (v : L2d d) = pgLp q := by
    rw [← hv]; exact congrArg Subtype.val (equiv_pgLp_d q)
  set eqPoly := (((1 / 2 : ℝ) : ℂ) • (∑ m : Fin k, momOp (M.momentum m) (momOp (M.momentum m) q) +
    ∑ j : Fin r, M.form j * (M.form j * q)))
  have hH_coe : M.innerHam v = pgLp eqPoly := by
    have hv' : v = ⟨pgLp q, pgLp_mem_core q⟩ := Subtype.ext hv_coe
    rw [hv']; exact Model.innerHam_pgLp M q
  rw [hv_coe, hH_coe]
  refine (clGraph_isClosed M.innerHam).mem_of_tendsto
    ((tendsto_pgLp_genTaylorPhase_mul hd a q).prodMk_nhds
      (tendsto_pgLp_genTaylorPhase_mul hd a eqPoly))
    (Filter.Eventually.of_forall fun N => mem_clGraph_of_mem_opGraph ?_)
  have hmem := mem_opGraph M.innerHam ⟨pgLp (genTaylorPhasePoly d hd a N * q), pgLp_mem_core _⟩
  rwa [model_innerHam_mul_genTaylorPhasePoly hd M hM a N q] at hmem

set_option maxHeartbeats 600000 in
/-- **Generic spatial-translation commutation with the inner Friedrichs Stone flow:**
for ANY `M : Model d k r` (`d ≥ 3`) whose momentum coordinates all have index `≥ 3`,
`genTranslationU d hd a` commutes unconditionally with the inner Friedrichs Stone flow of `M`. -/
theorem genTranslationU_comm_innerStoneFlow {d k r : ℕ} (hd : 3 ≤ d)
    (M : Model d k r) (hM : ∀ m : Fin k, 3 ≤ (M.momentum m).val)
    (P : PosSymOp (L2dSpace d).carrier)
    (hdP : Dense (P.dom : Set (L2dSpace d).carrier))
    (hdomP : P.dom = polyGaussCore (d := d))
    (hopP : ∀ v : P.dom, P.op v = M.innerHam ⟨v.1, hdomP ▸ v.2⟩)
    (hEsa : EssentiallySelfAdjointOn (polyGaussCore (d := d)) M.innerHam)
    (a : Fin 3 → ℝ) (t : ℝ) :
    (genTranslationCLM d hd a).comp ((friedrichsUSA (Hs := L2dSpace d) P hdP).stoneU t) =
      ((friedrichsUSA (Hs := L2dSpace d) P hdP).stoneU t).comp (genTranslationCLM d hd a) := by
  let T : UnboundedSelfAdjoint (L2d d) := friedrichsUSA (Hs := L2dSpace d) P hdP
  let Ua := genTranslationCLM d hd a
  let UaInv := genTranslationCLM d hd (-a)
  have hL : Ua.comp UaInv = 1 := ContinuousLinearMap.ext fun x => by
    change genTranslationU d hd a (genTranslationU d hd (-a) x) = x
    rw [← genTranslationU_add, add_neg_cancel, genTranslationU_zero]
  have hcl : ∀ (b : Fin 3 → ℝ) {x y : L2d d}, (x, y) ∈ clGraph M.innerHam →
      (genTranslationU d hd b x, genTranslationU d hd b y) ∈ clGraph M.innerHam := by
    intro b x y hxy
    let Mp := Prod.map (genTranslationU d hd b) (genTranslationU d hd b)
    have hS : IsClosed (Mp ⁻¹' ((clGraph M.innerHam : Submodule ℂ _) : Set _)) :=
      (clGraph_isClosed _).preimage
        ((genTranslationU d hd b).continuous.prodMap (genTranslationU d hd b).continuous)
    exact clGraph_subset_of_isClosed hS (genTranslationU_core_mem_clGraph hd M hM b) hxy
  have hF_ext_P : IsSelfAdjointExtension P.op T.op :=
    isSelfAdjointExtension_of_positive (friedrichsOp_isPositiveSelfAdjointExtension P hdP)
  have hF_ext : IsSelfAdjointExtension M.innerHam T.op := by
    refine ⟨fun v => ?_, hF_ext_P.2.1, hF_ext_P.2.2⟩
    have hvP : v.1 ∈ P.dom := hdomP.symm ▸ v.2
    obtain ⟨hmem, heq⟩ := hF_ext_P.1 ⟨v.1, hvP⟩
    exact ⟨hmem, heq.trans (hopP ⟨v.1, hvP⟩)⟩
  have hcl_ext : IsSelfAdjointExtension M.innerHam
      (clExt M.innerHam polyGaussCore_dense (Model.symmetric M)) :=
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ hEsa⟩
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa hEsa hF_ext hcl_ext
  have hdom_mem : ∀ (b : Fin 3 → ℝ) {x : L2d d}, x ∈ T.domain →
      genTranslationU d hd b x ∈ T.domain := by
    intro b x hx
    rw [hdom] at hx ⊢
    obtain ⟨y, hy⟩ := mem_clDom_iff.mp hx
    exact mem_clDom_iff.mpr ⟨genTranslationU d hd b y, hcl b hy⟩
  have hcomm_op : ∀ (b : Fin 3 → ℝ) (x : T.domain),
      T.op ⟨genTranslationU d hd b x, hdom_mem b x.2⟩ = genTranslationU d hd b (T.op x) := by
    intro b x
    have hx' : (x : L2d d) ∈ clDom M.innerHam := hdom ▸ x.2
    have hUx' : genTranslationU d hd b (x : L2d d) ∈ clDom M.innerHam := hdom ▸ hdom_mem b x.2
    rw [hval _ (hdom_mem b x.2) hUx', hval _ x.2 hx']
    have hmem := clFun_spec M.innerHam ⟨x, hx'⟩
    exact clFun_unique polyGaussCore_dense (Model.symmetric M) (hcl b hmem)
  have hflow := isStoneFlow_stoneU T
  let V : ℝ → (L2d d →L[ℂ] L2d d) := fun s => Ua.comp ((T.stoneU s).comp UaInv)
  have hV_eq : ∀ s, V s = T.stoneU s := by
    refine eq_stoneU_of_dense_core (T := T) (D := clDom M.innerHam)
      (polyGaussCore_dense (d := d) |>.mono fun v hv => coe_mem_clDom _ ⟨v, hv⟩) ?_ ?_
    · change Ua * (T.stoneU 0 * UaInv) = 1
      rw [hflow.1, one_mul]; exact hL
    · intro x s
      have hxInv_dom : UaInv (x : L2d d) ∈ T.domain := hdom_mem (-a) (hdom.symm ▸ x.2)
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (UaInv (x : L2d d)) hxInv_dom s
      have hV_dom : Ua (T.stoneU s (UaInv (x : L2d d))) ∈ T.domain := hdom_mem a h_ut
      refine ⟨hV_dom, ?_⟩
      have hd : HasDerivAt (Ua ∘ fun r => T.stoneU r (UaInv (x : L2d d)))
          (Ua ((-Complex.I) • T.op ⟨_, h_ut⟩)) s :=
        (Ua.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
      change HasDerivAt (Ua ∘ fun r => T.stoneU r (UaInv (x : L2d d)))
        ((-Complex.I) • T.op ⟨Ua _, hV_dom⟩) s
      convert hd using 1
      rw [map_smul]
      exact congrArg ((-Complex.I) • ·) (hcomm_op a ⟨T.stoneU s (UaInv (x : L2d d)), h_ut⟩)
  have ht := congrArg (fun S : L2d d →L[ℂ] L2d d => S.comp Ua) (hV_eq t)
  simpa [V, ContinuousLinearMap.comp_assoc, show UaInv.comp Ua = 1 from
    ContinuousLinearMap.ext fun x => by
      change genTranslationU d hd (-a) (genTranslationU d hd a x) = x
      rw [← genTranslationU_add, neg_add_cancel, genTranslationU_zero]] using ht

/-! ### Generic `L²` obstructions to pure translation invariance (`d ≥ 3`) -/

private theorem gen_measure_phase_eq_const_zero {d : ℕ} (hd : 3 ≤ d) (c : ℂ) :
    (volume : Measure (Vd d)) {x | genTranslationPhase d hd (fun i => if i = 0 then 1 else 0) x = c}
      = 0 := by
  let S : Set (Vd d) := {x | genTranslationPhase d hd (fun i => if i = 0 then 1 else 0) x = c}
  by_cases hc : ∃ x₀ : Vd d, genTranslationPhase d hd (fun i => if i = 0 then 1 else 0) x₀ = c
  · obtain ⟨x₀, hx₀⟩ := hc
    have hsub : S ⊆ ⋃ n : ℤ, {x : Vd d | x (kCoord d hd 0) = x₀ (kCoord d hd 0) + 2 * Real.pi * n} := by
      intro x hx
      have h1 : Complex.exp (Complex.I * ((x (kCoord d hd 0) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((x₀ (kCoord d hd 0) : ℝ) : ℂ)) := by
        simpa [genTranslationPhase, Fin.sum_univ_three] using hx.trans hx₀.symm
      rw [Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have h2 : ((x (kCoord d hd 0) : ℝ) : ℂ) =
          ((x₀ (kCoord d hd 0) + 2 * Real.pi * n : ℝ) : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_left_cancel₀ hI
        calc Complex.I * ((x (kCoord d hd 0) : ℝ) : ℂ)
            = Complex.I * ((x₀ (kCoord d hd 0) : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = Complex.I * ((x₀ (kCoord d hd 0) + 2 * Real.pi * n : ℝ) : ℂ) := by push_cast; ring
      exact_mod_cast h2
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hne : LinearMap.ker (EuclideanSpace.proj (kCoord d hd 0) : Vd d →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
      intro htop
      have hmem : (EuclideanSpace.single (kCoord d hd 0) (1 : ℝ) : Vd d) ∈
          LinearMap.ker (EuclideanSpace.proj (kCoord d hd 0) : Vd d →L[ℝ] ℝ).toLinearMap := by
        rw [htop]; trivial
      simp [LinearMap.mem_ker] at hmem
    have hker0 : (volume : Measure (Vd d))
        (LinearMap.ker (EuclideanSpace.proj (kCoord d hd 0) : Vd d →L[ℝ] ℝ).toLinearMap) = 0 :=
      Measure.addHaar_submodule volume _ hne
    let v0 : Vd d := EuclideanSpace.single (kCoord d hd 0) (x₀ (kCoord d hd 0) + 2 * Real.pi * n)
    have htr : {x : Vd d | x (kCoord d hd 0) = x₀ (kCoord d hd 0) + 2 * Real.pi * n} =
        (fun x : Vd d => x + (-v0)) ⁻¹'
          (LinearMap.ker (EuclideanSpace.proj (kCoord d hd 0) : Vd d →L[ℝ] ℝ).toLinearMap : Set (Vd d)) := by
      ext x
      change x (kCoord d hd 0) = x₀ (kCoord d hd 0) + 2 * Real.pi * n ↔
        (x + (-v0)) (kCoord d hd 0) = 0
      simp only [PiLp.add_apply, PiLp.neg_apply, v0, EuclideanSpace.single_apply, if_true]
      constructor <;> intro h <;> linarith
    rw [htr]
    exact ((measurePreserving_add_right volume (-v0)).measure_preimage_emb
      (measurableEmbedding_addRight (-v0)) _).trans hker0
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hc ⟨x, hx⟩
    change (volume : Measure (Vd d)) S = 0
    rw [hemp, measure_empty]

/-- **No nonzero vector in `L²(ℝᵈ)` (`d ≥ 3`) is invariant under all momentum-space spatial
translations `genTranslationU d hd a`.** -/
theorem gen_no_translation_invariant_nonzero_vector {d : ℕ} (hd : 3 ≤ d) (ψ : L2d d)
    (hinv : ∀ a : Fin 3 → ℝ, genTranslationU d hd a ψ = ψ) : ψ = 0 := by
  let a₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
  have hae : (fun x : Vd d => genTranslationPhase d hd a₀ x * (ψ : Vd d → ℂ) x) =ᵐ[volume]
      (ψ : Vd d → ℂ) :=
    (genTranslationU_coeFn d hd a₀ ψ).symm.trans (by rw [hinv a₀])
  have hzero : (ψ : Vd d → ℂ) =ᵐ[volume] 0 := by
    have hnot1 : ∀ᵐ x : Vd d ∂volume, genTranslationPhase d hd a₀ x ≠ 1 := by
      rw [ae_iff]; simpa using gen_measure_phase_eq_const_zero hd 1
    filter_upwards [hae, hnot1] with x hx hne
    by_contra hψx
    have h1 : genTranslationPhase d hd a₀ x = 1 :=
      mul_right_cancel₀ hψx (by simpa using hx)
    exact hne h1
  exact Lp.ext (hzero.trans (Lp.coeFn_zero _ _ _).symm)

/-- **No pure rank-one projector `|ψ⟩⟨ψ|` (`ψ ≠ 0`) is invariant under all spatial translations.** -/
theorem gen_pure_projector_not_translation_invariant {d : ℕ} (hd : 3 ≤ d) {ψ : L2d d} (hψ : ψ ≠ 0) :
    ¬ ∀ a : Fin 3 → ℝ,
      (genTranslationCLM d hd a).comp (rankOneProj ψ) =
        (rankOneProj ψ).comp (genTranslationCLM d hd a) := by
  intro hcomm
  let a₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
  have h := congrArg (fun L : L2d d →L[ℂ] L2d d => L ψ) (hcomm a₀)
  simp only [ContinuousLinearMap.comp_apply, rankOneProj] at h
  have hpos : (inner ℂ ψ ψ : ℂ) ≠ 0 := by
    rw [inner_self_ne_zero]; exact hψ
  have heig : genTranslationU d hd a₀ ψ =
      ((inner ℂ ψ (genTranslationU d hd a₀ ψ) / inner ℂ ψ ψ : ℂ)) • ψ := by
    change genTranslationU d hd a₀ (inner ℂ ψ ψ • ψ) =
      inner ℂ ψ (genTranslationU d hd a₀ ψ) • ψ at h
    rw [map_smul] at h
    have h2 : (inner ℂ ψ ψ)⁻¹ • (inner ℂ ψ ψ • genTranslationU d hd a₀ ψ) =
        (inner ℂ ψ ψ)⁻¹ • (inner ℂ ψ (genTranslationU d hd a₀ ψ) • ψ) :=
      congrArg (fun v : L2d d => (inner ℂ ψ ψ)⁻¹ • v) h
    rw [smul_smul, inv_mul_cancel₀ hpos, one_smul, smul_smul] at h2
    exact h2.trans (by rw [div_eq_inv_mul])
  set c : ℂ := inner ℂ ψ (genTranslationU d hd a₀ ψ) / inner ℂ ψ ψ
  have hae : (fun x : Vd d => genTranslationPhase d hd a₀ x * (ψ : Vd d → ℂ) x) =ᵐ[volume]
      fun x => c * (ψ : Vd d → ℂ) x :=
    (genTranslationU_coeFn d hd a₀ ψ).symm.trans (by rw [heig]; exact Lp.coeFn_smul c ψ)
  have hnotc : ∀ᵐ x : Vd d ∂volume, genTranslationPhase d hd a₀ x ≠ c := by
    rw [ae_iff]; simpa using gen_measure_phase_eq_const_zero hd c
  have hzero : (ψ : Vd d → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hae, hnotc] with x hx hne
    by_contra hψx
    exact hne (mul_right_cancel₀ hψx hx)
  exact hψ (Lp.ext (hzero.trans (Lp.coeFn_zero _ _ _).symm))

/-- **A nonzero function independent of `k = (x₀, x₁, x₂)` is never square-integrable on `ℝᵈ`.** -/
theorem gen_const_k_not_square_integrable {d : ℕ} (hd : 3 ≤ d) (f : Vd d → ℂ)
    (hdep : ∀ x y : Vd d, (∀ j : Fin d, 3 ≤ j.val → x j = y j) → f x = f y)
    (hmem : MemLp f 2 (volume : Measure (Vd d))) : f =ᵐ[volume] 0 := by
  let e : Vd d → Vd d := fun x => x + EuclideanSpace.single (kCoord d hd 0) 1
  have hinv_seq : ∀ n : ℕ, ∀ x : Vd d, f (x + (n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1) = f x := by
    intro n x
    refine hdep _ _ fun j hj => ?_
    simp [EuclideanSpace.single_apply, (kCoord_ne_of_three_le hd 0 hj).symm]
  have hint : Integrable (fun x : Vd d => ‖f x‖ ^ 2) volume := hmem.integrable_norm_pow two_ne_zero
  let A : Set (Vd d) := {x | 0 ≤ x (kCoord d hd 0) ∧ x (kCoord d hd 0) < 1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ _).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ _).measurable measurable_const)
  let An : ℕ → Set (Vd d) := fun n =>
    (fun x : Vd d => x - (n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1) ⁻¹' A
  have hdisj : Pairwise (Function.onFun Disjoint An) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun x hxm hxn => hmn ?_
    have hm1 : (m : ℝ) ≤ x (kCoord d hd 0) ∧ x (kCoord d hd 0) < (m : ℝ) + 1 := by
      have := hxm; simp [An, A, EuclideanSpace.single_apply] at this; constructor <;> linarith
    have hn1 : (n : ℝ) ≤ x (kCoord d hd 0) ∧ x (kCoord d hd 0) < (n : ℝ) + 1 := by
      have := hxn; simp [An, A, EuclideanSpace.single_apply] at this; constructor <;> linarith
    have hlt1 : (m : ℝ) < (n : ℝ) + 1 := by linarith
    have hlt2 : (n : ℝ) < (m : ℝ) + 1 := by linarith
    have : m < n + 1 := by exact_mod_cast hlt1
    have : n < m + 1 := by exact_mod_cast hlt2
    omega
  have hAn_eq : ∀ n : ℕ, ∫ x in An n, ‖f x‖ ^ 2 = ∫ x in A, ‖f x‖ ^ 2 := fun n => by
    let v : Vd d := (n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1
    have hmp := measurePreserving_add_right (volume : Measure (Vd d)) v
    have hpre : (fun x : Vd d => x + v) ⁻¹' An n = A := by
      ext x; simp [An, v]
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight v)]
    refine setIntegral_congr_ae (hpre.symm ▸ hA_meas) (Filter.Eventually.of_forall fun x _ => ?_)
    rw [hinv_seq n x]
  have hA_zero : ∫ x in A, ‖f x‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x in A, ‖f x‖ ^ 2 := lt_of_le_of_ne
      (setIntegral_nonneg hA_meas fun _ _ => sq_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x : Vd d, ‖f x‖ ^ 2) / ∫ x in A, ‖f x‖ ^ 2)
    have hAn_meas : ∀ n : ℕ, MeasurableSet (An n) := fun n =>
      hA_meas.preimage (measurable_sub_const _)
    have hsum : (N : ℝ) * ∫ x in A, ‖f x‖ ^ 2 ≤ ∫ x : Vd d, ‖f x‖ ^ 2 := by
      calc (N : ℝ) * ∫ x in A, ‖f x‖ ^ 2
          = ∑ n ∈ Finset.range N, ∫ x in An n, ‖f x‖ ^ 2 := by
            simp_rw [hAn_eq]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ∫ x in ⋃ n ∈ Finset.range N, An n, ‖f x‖ ^ 2 :=
            (integral_biUnion_finset (Finset.range N) (fun n _ => hAn_meas n)
              (fun m _ n _ hmn => hdisj hmn) (fun n _ => hint.integrableOn)).symm
        _ ≤ ∫ x : Vd d, ‖f x‖ ^ 2 :=
            setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hgt : ∫ x : Vd d, ‖f x‖ ^ 2 < (N : ℝ) * ∫ x in A, ‖f x‖ ^ 2 :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  have hA_ae : ∀ᵐ x : Vd d ∂volume, x ∈ A → f x = 0 := by
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint.integrableOn).mp hA_zero
    have h0' : ∀ᵐ x : Vd d ∂volume.restrict A, ‖f x‖ ^ 2 = 0 := h0
    rw [ae_restrict_iff' hA_meas] at h0'
    filter_upwards [h0'] with x hx hmem
    have : ‖f x‖ = 0 := by nlinarith [hx hmem, norm_nonneg (f x)]
    exact norm_eq_zero.mp this
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : Vd d | ¬ f x = 0} ⊆ ⋃ n : ℤ,
      (fun x : Vd d => x - (n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1) ⁻¹'
        {y : Vd d | y ∈ A ∧ f y ≠ 0} := by
    intro x hx
    let n : ℤ := ⌊x (kCoord d hd 0)⌋
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · simp only [A, Set.mem_setOf_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single_apply, if_true, mul_one]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one (x (kCoord d hd 0))])⟩
    · have heq : f (x - (n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1) = f x :=
        hdep _ _ fun j hj => by
          simp [EuclideanSpace.single_apply, (kCoord_ne_of_three_le hd 0 hj).symm]
      rwa [heq]
  have hbad0 : (volume : Measure (Vd d)) {y : Vd d | y ∈ A ∧ f y ≠ 0} = 0 := by
    have h := ae_iff.mp hA_ae
    refine measure_mono_null (fun y hy => ?_) h
    intro himp; exact hy.2 (himp hy.1)
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hmp := measurePreserving_add_right (volume : Measure (Vd d))
    (-((n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1))
  have heq : (fun x : Vd d => x - (n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1) =
      fun x : Vd d => x + -((n : ℝ) • EuclideanSpace.single (kCoord d hd 0) 1) := by
    funext x; rw [sub_eq_add_neg]
  rw [heq]
  exact (hmp.measure_preimage_emb (measurableEmbedding_addRight _) _).trans hbad0

/-! ## Part 2 — Standard Model (`d = 43`) momentum-constraint & `k → 0` observable limit -/

/-- SM momentum-space spatial translation unitary on `L²(ℝ³_k × ℝ⁴⁰_Q)`. -/
def smMomContTranslationU (a : Fin 3 → ℝ) : L2d 43 ≃ₗᵢ[ℂ] L2d 43 :=
  genTranslationU 43 (by norm_num) a

/-- Continuous linear map form of `smMomContTranslationU a`. -/
abbrev smMomContTranslationCLM (a : Fin 3 → ℝ) : L2d 43 →L[ℂ] L2d 43 :=
  genTranslationCLM 43 (by norm_num) a

/-- Outer bosonic Fock-space lift `Γ(U(a))` of `smMomContTranslationU a`. -/
def smMomContOuterTranslationCLM (a : Fin 3 → ℝ) :
    hbosonicFock (L2dSpace 43) →L[ℂ] hbosonicFock (L2dSpace 43) :=
  gammaBosonicCompleteCLM (L2dSpace 43) (smMomContTranslationCLM a)
    (fun x => (smMomContTranslationU a).norm_map x)

set_option maxRecDepth 4000 in
/-- **SM inner Stone flow commutes unconditionally with spatial translations `U(a)`.** -/
theorem smMomContTranslationU_comm_innerStoneFlow (P : SmParams) (a : Fin 3 → ℝ) (t : ℝ) :
    (smMomContTranslationCLM a).comp (smMomContInnerStoneFlow P t) =
      (smMomContInnerStoneFlow P t).comp (smMomContTranslationCLM a) := by
  have hQ : ∀ m : Fin 40, 3 ≤ ((smMomContModel P).momentum m).val := fun m => by
    change 3 ≤ (smQCoord m).val; dsimp [smQCoord]; omega
  unfold smMomContInnerStoneFlow smMomContInnerFriedrichsUSA smMomContTranslationCLM
  exact genTranslationU_comm_innerStoneFlow (d := 43) (by norm_num) (smMomContModel P) hQ
    (smMomContPosSymOp P) (smMomContPosSymOp_dense P) rfl (fun ⟨_, _⟩ => rfl)
    (smMomCont_inner_esa P) a t

private theorem gen_gammaPow_comp (Hs : BookProof.TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    ∀ (n : ℕ) (w : (Hs.pow n).carrier),
      gammaPowIsometry Hs (U.comp V) hUV n w =
        gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n w)
  | 0, w => by simp [gammaPowIsometry]
  | n + 1, w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change (U (V a)) ⊗ₜ[ℂ] gammaPowIsometry Hs (U.comp V) hUV n b =
          (U (V a)) ⊗ₜ[ℂ] gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n b)
        rw [gen_gammaPow_comp Hs U V hU hV hUV n b]
      | add x y hx hy => simp [hx, hy]

private theorem gen_gammaBosonic_comp (Hs : BookProof.TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  have hsec : ∀ (n : ℕ) (z : fockSector Hs n),
      gammaSectorCLM Hs (U.comp V) hUV n z =
        gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n z) := by
    intro n z
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (gammaSectorCLM Hs (U.comp V) hUV n).continuous
        ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
      fun w => ?_
    change (gammaPowIsometry Hs (U.comp V) hUV n).toContinuousLinearMap.completion (w : _) =
      (gammaPowIsometry Hs U hU n).toContinuousLinearMap.completion
        ((gammaPowIsometry Hs V hV n).toContinuousLinearMap.completion (w : _))
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe]
    exact congrArg (fun u : (Hs.pow n).carrier => (u : fockSector Hs n))
      (gen_gammaPow_comp Hs U V hU hV hUV n w)
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  exact hsec n (x n : fockSector Hs n)

private theorem gammaBosonicCompleteCLM_congr (Hs : BookProof.TensorCore.IPSpace)
    {U V : Hs.carrier →L[ℂ] Hs.carrier} (hUV : U = V)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs U hU = gammaBosonicCompleteCLM Hs V hV := by
  subst hUV; rfl

/-- **SM outer bosonic Stone flow commutes unconditionally with `Γ(U(a))`.** -/
theorem smMomContOuterTranslationU_comm_outerStoneFlow (P : SmParams) (a : Fin 3 → ℝ) (t : ℝ) :
    (smMomContOuterTranslationCLM a).comp (smMomContOuterStoneFlow P t) =
      (smMomContOuterStoneFlow P t).comp (smMomContOuterTranslationCLM a) := by
  rw [smMomCont_outerStoneFlow_eq_gammaBosonic]
  unfold smMomContOuterTranslationCLM
  have hU : ∀ x, ‖smMomContTranslationCLM a x‖ = ‖x‖ := fun x =>
    (smMomContTranslationU a).norm_map x
  have hV : ∀ x, ‖smMomContInnerStoneFlow P t x‖ = ‖x‖ :=
    (smMomContInnerFriedrichsUSA P).norm_stoneU_apply t
  have hPU : ∀ x,
      ‖((smMomContTranslationCLM a).comp (smMomContInnerStoneFlow P t)) x‖ = ‖x‖ := fun x => by
    change ‖smMomContTranslationCLM a (smMomContInnerStoneFlow P t x)‖ = ‖x‖
    rw [hU, hV]
  have hUP : ∀ x,
      ‖((smMomContInnerStoneFlow P t).comp (smMomContTranslationCLM a)) x‖ = ‖x‖ := fun x => by
    change ‖smMomContInnerStoneFlow P t (smMomContTranslationCLM a x)‖ = ‖x‖
    rw [hV, hU]
  rw [← gen_gammaBosonic_comp (L2dSpace 43)
      (smMomContTranslationCLM a) (smMomContInnerStoneFlow P t) hU hV hPU,
    ← gen_gammaBosonic_comp (L2dSpace 43)
      (smMomContInnerStoneFlow P t) (smMomContTranslationCLM a) hV hU hUP]
  have hcomm := smMomContTranslationU_comm_innerStoneFlow P a t
  exact gammaBosonicCompleteCLM_congr (L2dSpace 43) hcomm hPU hUP

/-- Translation-invariant mixed density operator built from `smMomContTranslationU`. -/
def smTranslationMix (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → Fin 3 → ℝ) (ψ : L2d 43) : DensityMix (L2d 43) where
  size := n
  weight := w
  state j := smMomContTranslationU (a j) ψ
  weight_nonneg := hw0
  weight_sum := hw1

/-- **Return-amplitude invariance for translation-mixed SM states:** the expectation of
`smMomContInnerStoneFlow P t` equals the single-vector `⟨ψ, e^{-it h_B,F} ψ⟩`. -/
theorem smTranslationMix_return_amplitude_eq (P : SmParams) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → Fin 3 → ℝ) (ψ : L2d 43) :
    (smTranslationMix n w hw0 hw1 a ψ).exp (smMomContInnerStoneFlow P t) =
      inner ℂ ψ (smMomContInnerStoneFlow P t ψ) := by
  unfold DensityMix.exp smTranslationMix
  have hterm : ∀ j : Fin n,
      inner ℂ (smMomContTranslationU (a j) ψ)
        (smMomContInnerStoneFlow P t (smMomContTranslationU (a j) ψ)) =
      inner ℂ ψ (smMomContInnerStoneFlow P t ψ) := fun j => by
    have hc := congrArg (fun S : L2d 43 →L[ℂ] L2d 43 => S ψ)
      (smMomContTranslationU_comm_innerStoneFlow P (a j) t)
    change smMomContTranslationU (a j) (smMomContInnerStoneFlow P t ψ) =
      smMomContInnerStoneFlow P t (smMomContTranslationU (a j) ψ) at hc
    rw [← hc]
    exact (smMomContTranslationU (a j)).inner_map_map ψ _
  dsimp only
  simp_rw [hterm, ← Finset.sum_mul]
  have hs : (∑ j : Fin n, ((w j : ℝ) : ℂ)) = 1 := by exact_mod_cast hw1
  rw [hs, one_mul]

/-- **No nonzero SM inner state is invariant under all spatial translations.** -/
theorem smMomCont_no_translation_invariant_nonzero_vector (ψ : L2d 43)
    (hinv : ∀ a : Fin 3 → ℝ, smMomContTranslationU a ψ = ψ) : ψ = 0 :=
  gen_no_translation_invariant_nonzero_vector (by norm_num) ψ hinv

/-- **No pure SM inner projector `|ψ⟩⟨ψ|` (`ψ ≠ 0`) is translation invariant.** -/
theorem smMomCont_pure_projector_not_translation_invariant {ψ : L2d 43} (hψ : ψ ≠ 0) :
    ¬ ∀ a : Fin 3 → ℝ,
      (smMomContTranslationCLM a).comp (rankOneProj ψ) =
        (rankOneProj ψ).comp (smMomContTranslationCLM a) :=
  gen_pure_projector_not_translation_invariant (by norm_num) hψ

/-- **A nonzero `k`-independent SM wavefunction is not in `L²(ℝ³_k × ℝ⁴⁰_Q)`.** -/
theorem smMomCont_const_k_not_square_integrable (f : Vd 43 → ℂ)
    (hdep : ∀ x y : Vd 43, (∀ j : Fin 43, 3 ≤ j.val → x j = y j) → f x = f y)
    (hmem : MemLp f 2 (volume : Measure (Vd 43))) : f =ᵐ[volume] 0 :=
  gen_const_k_not_square_integrable (by norm_num) f hdep hmem

/-- **Direct `k → 0` bounded continuous observable limit on `ℝ³_k × ℝ⁴⁰_Q`:**
for any bounded strongly measurable `f : (Fin 3 → ℝ) → ℂ` continuous at `0`, the normalized
Gaussian sequence concentrated at `k = 0` sends `∫ f(k) |K_n(k)|² dk → f(0)`. -/
theorem smMomCont_k0_bounded_continuous_observable_limit
    (f : (Fin 3 → ℝ) → ℂ) (hf_meas : StronglyMeasurable f) (M : ℝ)
    (hM : ∀ k : Fin 3 → ℝ, ‖f k‖ ≤ M) (hf_cont : ContinuousAt f 0) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (nhds 0) ∧
      Tendsto (fun n =>
        ∫ k : Fin 3 → ℝ, f k * ((‖pgFun (K n) (WithLp.toLp 2 k)‖ ^ 2 : ℝ) : ℂ))
        atTop (nhds (f 0)) := by
  obtain ⟨K, hK, -, -, hS⟩ := ymMomCont_k0_constrained_sequence 3 0 (fun _ _ _ => 0) 1
  refine ⟨K, hK, hS, ?_⟩
  exact tendsto_integral_mul_pgLp_sq_of_secondMoment_zero K hK hS f hf_meas M hM hf_cont

/-! ## Part 3 — Local-vs-global symmetry boundary, algebraic BRST descent, Gauss obstruction -/

/-- Abelian `U(1)_Y` momentum-space Gauss shift generator `G_Y = ∑_j k_j ∂_{B_j}` on `ℝ⁴³`. -/
def smHyperchargeLocalGauss : MvPolynomial (Fin 43) ℂ →ₗ[ℂ] MvPolynomial (Fin 43) ℂ :=
  ∑ j : Fin 3, (LinearMap.mulLeft ℂ (X (smKCoord j) : MvPolynomial (Fin 43) ℂ)).comp
    (pderiv (smBCoord j)).toLinearMap

/-- **Abelian `U(1)_Y` local Gauss invariance:** `G_Y` annihilates all 3 hypercharge magnetic
field components `smBCross i = (k × B)_i` identically (`k × k = 0`). -/
theorem smMomCont_hypercharge_local_gauss_comm (i : Fin 3) :
    smHyperchargeLocalGauss (smBCross i) = 0 := by
  unfold smHyperchargeLocalGauss smBCross
  rw [LinearMap.sum_apply]
  fin_cases i <;>
    (simp [Fin.sum_univ_three, levi, smKCoord, smBCoord, MvPolynomial.smul_eq_C_mul];
     norm_num;
     ring)

/-- **Sharp non-Abelian boundary (QCD):** the bare local gluon shift `∂_{G^a_j}` fails to
annihilate the non-Abelian commutator field `smGComm P c i` whenever `P.gs ≠ 0` and
`P.fabc c a b ≠ P.fabc c b a`. -/
theorem smMomCont_gluon_local_shift_not_comm (P : SmParams) (hgs : P.gs ≠ 0)
    {a b c : Fin 8} (hfabc : P.fabc c a b ≠ P.fabc c b a) :
    ∃ i j : Fin 3, pderiv (smGCoord a j) (smGComm P c i) ≠ 0 := by
  refine ⟨2, 0, ?_⟩
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun idx : Fin 43 =>
    if idx = smGCoord b 1 then (1 : ℂ) else 0)) h0
  unfold smGComm at hev
  simp only [map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add,
    MvPolynomial.smul_eq_C_mul, map_mul,
    eval_C, map_add, eval_X, map_zero, pderiv_X, Pi.single_apply, smGCoord_eq_iff,
    Fin.sum_univ_three] at hev
  simp only [levi, Fin.isValue, Fin.reduceEq, and_false, and_true, false_and,
    ite_false, ite_true, mul_zero, zero_mul, add_zero, zero_add, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, apply_ite (MvPolynomial.eval _),
    map_one, map_zero, mul_ite, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two] at hev
  norm_num at hev
  rcases hev with hgs0 | hf0
  · exact hgs hgs0
  · have hsub : ((P.fabc c a b - P.fabc c b a : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hf0
    exact hfabc (sub_eq_zero.mp (by exact_mod_cast hsub))

/-- **Sharp non-Abelian boundary (Weak `SU(2)_L`):** the bare local weak shift `∂_{W^m_j}` fails
to annihilate `smWComm P n i` whenever `P.gw ≠ 0` and `P.eabc n m b ≠ P.eabc n b m`. -/
theorem smMomCont_weak_local_shift_not_comm (P : SmParams) (hgw : P.gw ≠ 0)
    {m b n : Fin 3} (heabc : P.eabc n m b ≠ P.eabc n b m) :
    ∃ i j : Fin 3, pderiv (smWCoord m j) (smWComm P n i) ≠ 0 := by
  refine ⟨2, 0, ?_⟩
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun idx : Fin 43 =>
    if idx = smWCoord b 1 then (1 : ℂ) else 0)) h0
  unfold smWComm at hev
  simp only [map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add,
    MvPolynomial.smul_eq_C_mul, map_mul,
    eval_C, map_add, eval_X, map_zero, pderiv_X, Pi.single_apply, smWCoord_eq_iff,
    Fin.sum_univ_three] at hev
  simp only [levi, Fin.isValue, Fin.reduceEq, and_false, and_true, false_and,
    ite_false, ite_true, mul_zero, zero_mul, add_zero, zero_add, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, apply_ite (MvPolynomial.eval _),
    map_one, map_zero, mul_ite, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two] at hev
  norm_num at hev
  rcases hev with hgw0 | he0
  · exact hgw hgw0
  · have hreal : ∀ (x y : ℝ), (x : ℂ) + -(y : ℂ) = 0 → x = y := fun x y h => by
      have : ((x - y : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
      exact sub_eq_zero.mp (by exact_mod_cast this)
    fin_cases m <;> fin_cases b <;>
      simp [Fin.ext_iff] at he0 heabc <;>
      exact heabc (hreal _ _ (by linear_combination he0))

/-- Algebraic BRST complex `(C_g, Q, H)` with nilpotent charge `Q² = 0` and `[H, Q] = 0`. -/
structure SmMomContBrstComplex (C : ℕ → Type) [∀ g, AddCommGroup (C g)] [∀ g, Module ℂ (C g)] where
  /-- Ghost-number `+1` BRST charge `Q : C_g → C_{g+1}`. -/
  Q : ∀ g : ℕ, C g →ₗ[ℂ] C (g + 1)
  /-- Nilpotency `Q² = 0`. -/
  Q_sq : ∀ (g : ℕ) (x : C g), Q (g + 1) (Q g x) = 0
  /-- BRST-invariant Hamiltonian `H : C_g → C_g`. -/
  H : ∀ g : ℕ, C g →ₗ[ℂ] C g
  /-- BRST invariance `[H, Q] = 0`. -/
  HQ_comm : ∀ (g : ℕ) (x : C g), H (g + 1) (Q g x) = Q g (H g x)

/-- Ghost-number-zero BRST cohomology `H⁰(Q) = ker Q₀`. -/
def SmMomContBrstCohomology {C : ℕ → Type} [∀ g, AddCommGroup (C g)] [∀ g, Module ℂ (C g)]
    (B : SmMomContBrstComplex C) : Submodule ℂ (C 0) :=
  LinearMap.ker (B.Q 0)

/-- **BRST cohomology descent:** `H` descends cleanly to a linear operator on `H⁰(Q)`. -/
def smMomContBrstHam {C : ℕ → Type} [∀ g, AddCommGroup (C g)] [∀ g, Module ℂ (C g)]
    (B : SmMomContBrstComplex C) :
    SmMomContBrstCohomology B →ₗ[ℂ] SmMomContBrstCohomology B where
  toFun x := ⟨B.H 0 x.1, by
    change B.Q 0 (B.H 0 x.1) = 0
    rw [← B.HQ_comm 0 x.1, show B.Q 0 x.1 = 0 from x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (B.H 0) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (B.H 0) c x.1)

/-- **Non-Abelian Gauss-charge domination obstruction (legacy 163-dim core):** no finite constant
`C` allows the kinetic-plus-quartic Hamiltonian to dominate the `SU(3)` Gauss charge on the core. -/
theorem sm163_not_hamControlsChargeOnCore (G : GaugeAlgebra 8) (hG : G.f 0 1 2 = 1) (C : ℝ) :
    ¬ HamControlsChargeOnCore G 2 C :=
  not_hamControlsChargeOnCore G hG C

/-! ## Part 4 — Compact-resolvent discrete excitation gap & SM sectorwise mass-gap dichotomy -/

private theorem isCompactOperator_of_finDim_range {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    IsCompactOperator T := by
  set p := LinearMap.range T.toLinearMap
  haveI : FiniteDimensional ℂ p := hfin
  haveI : ProperSpace p := FiniteDimensional.proper ℂ p
  refine (isCompactOperator_iff_image_closedBall_subset_compact (T : E →ₗ[ℂ] F)
    zero_lt_one).2 ?_
  refine ⟨((↑) : p → F) '' Metric.closedBall (0 : p) ‖T‖,
    (isCompact_closedBall (0 : p) ‖T‖).image continuous_subtype_val, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨⟨T x, ⟨x, rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx)

private theorem norm_sub_starProjection_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) [CompleteSpace V] (x w : H) (hw : w ∈ V) :
    ‖x - V.starProjection x‖ ≤ ‖x - w‖ := by
  have horth : inner ℂ (x - V.starProjection x) (V.starProjection x - w) = 0 :=
    inner_eq_zero_symm.mp
      (V.sub_starProjection_mem_orthogonal x _ (V.sub_mem (V.starProjection_apply_mem x) hw))
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (x - V.starProjection x) (V.starProjection x - w) horth
  have hsum : (x - V.starProjection x) + (V.starProjection x - w) = x - w := by abel
  rw [hsum] at hpyth
  nlinarith [sq_nonneg ‖V.starProjection x - w‖,
    norm_nonneg (x - V.starProjection x), norm_nonneg (x - w)]

set_option maxHeartbeats 800000 in
-- reason: Hermite projection tail estimate unfolds `hermiteMvBasis.repr` on `L2d d`.
/-- **Generic compact form-embedding criterion on `L²(ℝᵈ)`:** if a positive symmetric operator `P`
whose domain is `polyGaussCore (d := d)` has quadratic form dominating `c₀ · quadOp (fun _ => 1)`
(`c₀ > 0`), then `formExt P : FormSpace P →L[ℂ] L2d d` is a compact operator. -/
theorem isCompactOperator_formExt_of_quadOp_le {d : ℕ}
    (P : PosSymOp (L2d d))
    (hdom : P.dom = polyGaussCore (d := d))
    {c0 : ℝ} (hc0 : 0 < c0)
    (hle : ∀ u : polyGaussCore (d := d),
      c0 * (inner ℂ (u : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u)).re ≤
        (inner ℂ (u : L2d d) (P.op ⟨u.1, hdom.symm ▸ u.2⟩)).re) :
    IsCompactOperator (formExt P) := by
  let S (N : ℕ) : Finset (Fin d →₀ ℕ) :=
    (Finset.univ.pi fun _ : Fin d => Finset.range (N + 1)).image
      (fun f => Finsupp.onFinset Finset.univ (fun i => f i (Finset.mem_univ i))
        (fun _ _ => Finset.mem_univ _))
  have hS_sup : ∀ (N : ℕ) (a : Fin d →₀ ℕ), (∀ i : Fin d, a i ≤ N) → a ∈ S N := fun N a ha => by
    refine Finset.mem_image.mpr ⟨fun i _ => a i, ?_, ?_⟩
    · simp only [Finset.mem_pi, Finset.mem_univ, Finset.mem_range, true_implies]
      intro i; exact Nat.lt_succ_of_le (ha i)
    · ext i; simp
  let V (N : ℕ) : Submodule ℂ (L2d d) :=
    Submodule.span ℂ ((hermiteMvBasis (d := d)) '' (S N : Set (Fin d →₀ ℕ)))
  haveI : ∀ N, FiniteDimensional ℂ (V N) := fun N =>
    FiniteDimensional.span_of_finite ℂ ((S N).finite_toSet.image _)
  haveI : ∀ N, CompleteSpace (V N) := fun N =>
    FiniteDimensional.complete ℂ (V N)
  let proj (N : ℕ) : L2d d →L[ℂ] L2d d := (V N).starProjection
  let T (N : ℕ) : FormSpace P →L[ℂ] L2d d := (proj N).comp (formExt P)
  have hT_comp : ∀ N, IsCompactOperator (T N) := fun N =>
    isCompactOperator_of_finDim_range (T N)
      (Submodule.finiteDimensional_of_le (by
        rintro _ ⟨v, rfl⟩; exact (V N).starProjection_apply_mem _))
  have htail_core : ∀ (N : ℕ) (u : FormDom P),
      ‖formExt P (u : FormSpace P) - T N (u : FormSpace P)‖ ^ 2 ≤
        (1 / (c0 * ((N : ℝ) + 1))) * ‖(u : FormSpace P)‖ ^ 2 := fun N u => by
    let u0 : polyGaussCore (d := d) := ⟨toAmbient u, hdom ▸ (toDom u).2⟩
    have hvec : formExt P (u : FormSpace P) - T N (u : FormSpace P) =
        (u0 : L2d d) - (V N).starProjection (u0 : L2d d) := by
      simp [T, proj, formExt_coe, u0]
    rw [hvec]
    let w : L2d d := ∑ a ∈ S N, hermiteMvBasis.repr (u0 : L2d d) a • hermiteMvBasis a
    have hw_mem : w ∈ V N := Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    have hbest : ‖(u0 : L2d d) - (V N).starProjection (u0 : L2d d)‖ ≤ ‖(u0 : L2d d) - w‖ :=
      norm_sub_starProjection_le (V N) (u0 : L2d d) w hw_mem
    have hw_tail : ‖(u0 : L2d d) - w‖ ^ 2 =
        ∑' a : Fin d →₀ ℕ,
          if a ∈ S N then 0 else ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2 := by
      have hrepr : ∀ a : Fin d →₀ ℕ,
          hermiteMvBasis.repr ((u0 : L2d d) - w) a =
            if a ∈ S N then 0 else hermiteMvBasis.repr (u0 : L2d d) a := fun a => by
        rw [map_sub, map_sum]
        have hs : ∑ b ∈ S N, hermiteMvBasis.repr
            (hermiteMvBasis.repr (u0 : L2d d) b • hermiteMvBasis b) a =
            if a ∈ S N then hermiteMvBasis.repr (u0 : L2d d) a else 0 := by
          simp_rw [map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply,
            lp.single_apply, smul_eq_mul]
          by_cases ha : a ∈ S N
          · rw [if_pos ha, Finset.sum_eq_single a
              (fun b _ hba => by simp [Pi.single_eq_of_ne (Ne.symm hba)]) (fun h => absurd ha h)]
            simp [Pi.single_eq_same]
          · rw [if_neg ha, Finset.sum_eq_zero fun b hb => by
              have hne : a ≠ b := fun h => ha (h ▸ hb)
              simp [Pi.single_eq_of_ne hne]]
        have hs_eq : (hermiteMvBasis.repr (u0 : L2d d)) a -
            ∑ b ∈ S N, hermiteMvBasis.repr
              (hermiteMvBasis.repr (u0 : L2d d) b • hermiteMvBasis b) a =
            if a ∈ S N then 0 else hermiteMvBasis.repr (u0 : L2d d) a := by
          rw [hs]; by_cases ha : a ∈ S N <;> simp [ha]
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
        exact hs_eq
      have hhas_self := lp.hasSum_inner (𝕜 := ℂ)
        (hermiteMvBasis.repr ((u0 : L2d d) - w))
        (hermiteMvBasis.repr ((u0 : L2d d) - w))
      have hnorm_eq : ‖(u0 : L2d d) - w‖ ^ 2 =
          ∑' a : Fin d →₀ ℕ, ‖hermiteMvBasis.repr ((u0 : L2d d) - w) a‖ ^ 2 := by
        have hre := (Complex.reCLM.hasSum hhas_self).tsum_eq
        have hL : (inner ℂ (hermiteMvBasis.repr ((u0 : L2d d) - w))
            (hermiteMvBasis.repr ((u0 : L2d d) - w))).re = ‖(u0 : L2d d) - w‖ ^ 2 := by
          rw [hermiteMvBasis.repr.inner_map_map]
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ((u0 : L2d d) - w)
        rw [Complex.reCLM_apply, hL] at hre
        rw [← hre]
        refine tsum_congr fun a => ?_
        simpa [Complex.reCLM_apply] using
          inner_self_eq_norm_sq (𝕜 := ℂ) (hermiteMvBasis.repr ((u0 : L2d d) - w) a)
      rw [hnorm_eq]
      refine tsum_congr fun a => ?_
      rw [hrepr a]; by_cases ha : a ∈ S N <;> simp [ha]
    have hq_has : HasSum (fun a : Fin d →₀ ℕ =>
        quadSymbol (fun _ : Fin d => (1 : ℝ)) a * ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2)
        (inner ℂ (u0 : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u0)).re := by
      have hin := lp.hasSum_inner (𝕜 := ℂ)
        (hermiteMvBasis.repr (u0 : L2d d))
        (hermiteMvBasis.repr (quadOp (fun _ : Fin d => (1 : ℝ)) u0))
      rw [hermiteMvBasis.repr.inner_map_map] at hin
      refine (Complex.reCLM.hasSum hin).congr_fun fun a => ?_
      rw [Complex.reCLM_apply, RCLike.inner_apply, hermiteMvBasis_repr_quadOp,
        show ((quadSymbol _ a : ℝ) : ℂ) * hermiteMvBasis.repr (u0 : L2d d) a *
          starRingEnd ℂ (hermiteMvBasis.repr (u0 : L2d d) a) =
          ((quadSymbol _ a : ℝ) : ℂ) *
            (hermiteMvBasis.repr (u0 : L2d d) a *
              starRingEnd ℂ (hermiteMvBasis.repr (u0 : L2d d) a)) by ring,
        Complex.mul_conj', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hq_diag : (inner ℂ (u0 : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u0)).re =
        ∑' a : Fin d →₀ ℕ,
          quadSymbol (fun _ : Fin d => (1 : ℝ)) a * ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2 :=
      hq_has.tsum_eq.symm
    have htail_le : ∑' a : Fin d →₀ ℕ,
          (if a ∈ S N then 0 else ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2) ≤
        (1 / ((N : ℝ) + 1)) *
          ∑' a : Fin d →₀ ℕ,
            quadSymbol (fun _ : Fin d => (1 : ℝ)) a * ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2 := by
      rw [← tsum_mul_left]
      have hs0 : Summable (fun a : Fin d →₀ ℕ => ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2) := by
        have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ)
          (hermiteMvBasis.repr (u0 : L2d d)) (hermiteMvBasis.repr (u0 : L2d d)))
        exact h.summable.congr fun a => by
          simpa [Complex.reCLM_apply] using
            inner_self_eq_norm_sq (𝕜 := ℂ) (hermiteMvBasis.repr (u0 : L2d d) a)
      have hs1 : Summable (fun a : Fin d →₀ ℕ =>
          if a ∈ S N then 0 else ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2) :=
        hs0.of_nonneg_of_le (fun a => by by_cases h : a ∈ S N <;> simp [h])
          (fun a => by by_cases h : a ∈ S N <;> simp [h])
      have hs2 : Summable (fun a : Fin d →₀ ℕ =>
          (1 / ((N : ℝ) + 1)) * (quadSymbol (fun _ : Fin d => (1 : ℝ)) a *
            ‖hermiteMvBasis.repr (u0 : L2d d) a‖ ^ 2)) :=
        hq_has.summable.mul_left _
      refine hs1.tsum_le_tsum (fun a => ?_) hs2
      by_cases ha : a ∈ S N
      · rw [if_pos ha]
        have hqnn : 0 ≤ quadSymbol (fun _ : Fin d => (1 : ℝ)) a :=
          Finset.sum_nonneg fun i _ => by positivity
        positivity
      · rw [if_neg ha]
        have hex : ∃ i : Fin d, N < a i := by
          by_contra hall; push_neg at hall; exact ha (hS_sup N a hall)
        obtain ⟨i, hi⟩ := hex
        have hsym : (N : ℝ) + 1 ≤ quadSymbol (fun _ : Fin d => (1 : ℝ)) a := by
          unfold quadSymbol
          have h1 : (a i : ℝ) + 1 / 2 ≤ ∑ j : Fin d, (1 : ℝ) * ((a j : ℝ) + 1 / 2) := by
            have := Finset.single_le_sum (f := fun j : Fin d => (1 : ℝ) * ((a j : ℝ) + 1 / 2))
              (fun j _ => by positivity) (Finset.mem_univ i)
            simpa using this
          have h2 : (N : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast hi
          linarith
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h1 : (1 : ℝ) ≤ (1 / ((N : ℝ) + 1)) * quadSymbol (fun _ : Fin d => (1 : ℝ)) a := by
          rw [one_div_mul_eq_div, le_div_iff₀ hNpos]; linarith
        nlinarith [sq_nonneg ‖hermiteMvBasis.repr (u0 : L2d d) a‖]
    have hform_ge : c0 * (inner ℂ (u0 : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u0)).re ≤
        ‖(u : FormSpace P)‖ ^ 2 := by
      have h1 : ‖(u : FormSpace P)‖ ^ 2 =
          ‖toAmbient u‖ ^ 2 + (inner ℂ (toAmbient u) (P.op (toDom u))).re := by
        rw [UniformSpace.Completion.norm_coe, FormDom.norm_sq_eq]
      rw [h1]
      have h2 := hle u0
      have h3 : (inner ℂ (toAmbient u) (P.op (toDom u))).re =
          (inner ℂ (u0 : L2d d) (P.op ⟨u0.1, hdom.symm ▸ u0.2⟩)).re := rfl
      rw [h3]; linarith [sq_nonneg ‖toAmbient u‖]
    calc ‖(u0 : L2d d) - (V N).starProjection (u0 : L2d d)‖ ^ 2
        ≤ ‖(u0 : L2d d) - w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbest 2
      _ ≤ (1 / ((N : ℝ) + 1)) *
            (inner ℂ (u0 : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u0)).re := by
          rw [hw_tail, hq_diag]; exact htail_le
      _ = (1 / (c0 * ((N : ℝ) + 1))) *
            (c0 * (inner ℂ (u0 : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u0)).re) := by
          field_simp [hc0.ne']
      _ ≤ (1 / (c0 * ((N : ℝ) + 1))) * ‖(u : FormSpace P)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hform_ge (by positivity)
  have hnorm_le : ∀ N, ‖formExt P - T N‖ ≤ Real.sqrt (1 / (c0 * ((N : ℝ) + 1))) := fun N => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun k => ?_
    have hclosed : IsClosed {k : FormSpace P |
        ‖(formExt P - T N) k‖ ≤ Real.sqrt (1 / (c0 * ((N : ℝ) + 1))) * ‖k‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine UniformSpace.Completion.induction_on k hclosed fun u => ?_
    have hsq := htail_core N u
    have hr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hr
    exact hr
  have hlim : Tendsto T atTop (nhds (formExt P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun N : ℕ => Real.sqrt (1 / (c0 * ((N : ℝ) + 1)))) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Tendsto (fun N : ℕ => (1 / c0) * ((1 : ℝ) / ((N : ℝ) + 1))) atTop (nhds 0) := by
        simpa using h1.const_mul (1 / c0)
      have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
      rw [Real.sqrt_zero] at h3
      refine h3.congr fun N => ?_
      change Real.sqrt ((1 / c0) * (1 / ((N : ℝ) + 1))) = _
      rw [one_div_mul_one_div]
    exact squeeze_zero (fun N => norm_nonneg _) (fun N => by
      rw [norm_sub_rev]; exact hnorm_le N) hzero
  exact isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hT_comp)

set_option maxHeartbeats 800000 in
-- reason: compact self-adjoint resolvent spectral decomposition and `CFC.sqrt` Cauchy–Schwarz.
/-- **Generic compact-resolvent discrete excitation gap above the finite-dimensional ground
eigenspace:** for ANY positive symmetric operator `P` with compact form embedding and
`‖friedrichsResolvent P‖ > 0`, the top eigenspace `E₀ = ker(R - ‖R‖ • I)` is nontrivial and
finite-dimensional, achieves the ground energy `μ₀ = ‖R‖⁻¹ - 1`, and `A` has a strict discrete
excitation gap `δ > 0` on `E₀⊥ ∩ dom(A)`. -/
theorem compact_friedrichs_discrete_excitation_gap
    (Hs : BookProof.TensorCore.IPSpace) [CompleteSpace Hs.carrier] [Nontrivial Hs.carrier]
    (P : PosSymOp Hs.carrier) (hd : Dense (P.dom : Set Hs.carrier))
    (hcompact : IsCompactOperator (formExt P)) :
    let R := friedrichsResolvent P
    let A := friedrichsUSA (Hs := Hs) P hd
    let μ0 := ‖R‖⁻¹ - 1
    let E0 : Submodule ℂ Hs.carrier :=
      LinearMap.ker (R.toLinearMap - ((‖R‖ : ℝ) : ℂ) • LinearMap.id)
    0 < ‖R‖ ∧ 0 ≤ μ0 ∧ Nontrivial E0 ∧ FiniteDimensional ℂ E0 ∧
      (∀ u : E0, ∃ hu : (u : Hs.carrier) ∈ A.domain,
        A.op ⟨u, hu⟩ = ((μ0 : ℝ) : ℂ) • (u : Hs.carrier)) ∧
      ∃ δ > 0, ∀ y : A.domain, (y : Hs.carrier) ∈ Submodule.orthogonal E0 →
        (μ0 + δ) * ‖(y : Hs.carrier)‖ ^ 2 ≤ quadForm A.op y := by
  intro R A μ0 E0
  let F := Hs.carrier
  have hR_sa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hR_comp : IsCompactOperator R := isCompactOperator_friedrichsResolvent_of_formExt P hcompact
  have hR_pos_quad : ∀ x : F, 0 ≤ (inner ℂ x (R x)).re := fun x => by
    rw [inner_friedrichsResolvent, re_inner_self]; exact sq_nonneg _
  have hR_norm_le : ‖R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simpa [R] using (norm_formExt_apply_le P (formRiesz P x)).trans (norm_formRiesz_le P x)
  have hR_norm_pos : 0 < ‖R‖ := by
    by_contra h0
    push_neg at h0
    have hRz : R = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg R))
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    have : R v = 0 := by rw [hRz]; rfl
    exact hv (friedrichsResolvent_injective P hd (this.trans (map_zero R).symm))
  have hμ0_nn : 0 ≤ μ0 := by
    dsimp [μ0]
    have : 1 ≤ ‖R‖⁻¹ := one_le_inv₀ hR_norm_pos |>.mpr hR_norm_le
    linarith
  obtain ⟨u0, hu0_norm, hu0_eig⟩ :=
    exists_unit_eigenvector_of_isCompactOperator_pos R hR_sa hR_pos_quad hR_comp
  have hu0_mem : u0 ∈ E0 := by
    change R u0 - ((‖R‖ : ℝ) : ℂ) • u0 = 0
    rw [hu0_eig, sub_self]
  haveI : Nontrivial E0 := ⟨⟨⟨u0, hu0_mem⟩, 0, fun h => by
    have := congrArg (fun z : E0 => ‖(z : F)‖) h
    simp [hu0_norm] at this⟩⟩
  have hE0_fin : FiniteDimensional ℂ E0 := by
    have hE0_closed : IsClosed (E0 : Set F) :=
      isClosed_eq (R.continuous.sub (continuous_const.smul continuous_id)) continuous_const
    have hK_img : IsCompact (closure (R '' Metric.closedBall (0 : F) 1)) :=
      hR_comp.isCompact_closure_image_closedBall 1
    have hcb_sub : Metric.closedBall (0 : E0) ‖R‖ ⊆
        Subtype.val ⁻¹' closure (R '' Metric.closedBall (0 : F) 1) := by
      intro x hx
      rw [Set.mem_preimage]
      have hx_norm : ‖(x : F)‖ ≤ ‖R‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hRx : R (((‖R‖⁻¹ : ℝ) : ℂ) • (x : F)) = (x : F) := by
        rw [map_smul, show R x.1 = ((‖R‖ : ℝ) : ℂ) • x.1 from sub_eq_zero.mp x.2, smul_smul]
        have : ((‖R‖⁻¹ : ℝ) : ℂ) * ((‖R‖ : ℝ) : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hR_norm_pos.ne'
        rw [this, one_smul]
      refine subset_closure ⟨((‖R‖⁻¹ : ℝ) : ℂ) • (x : F), ?_, hRx⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_norm_pos.le)]
      calc ‖R‖⁻¹ * ‖(x : F)‖ ≤ ‖R‖⁻¹ * ‖R‖ :=
            mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr hR_norm_pos.le)
        _ = 1 := inv_mul_cancel₀ hR_norm_pos.ne'
    have hcb_comp : IsCompact (Metric.closedBall (0 : E0) ‖R‖) := by
      have hpre_comp : IsCompact ((Subtype.val : E0 → F) ⁻¹'
          closure (R '' Metric.closedBall (0 : F) 1)) := by
        have him : IsCompact (closure (R '' Metric.closedBall (0 : F) 1) ∩ (E0 : Set F)) :=
          hK_img.inter_right hE0_closed
        refine hE0_closed.isClosedEmbedding_subtypeVal.isInducing.isCompact_iff.mpr ?_
        convert him using 1
        ext y; simp [Set.mem_image, and_comm]
      exact hpre_comp.of_isClosed_subset Metric.isClosed_closedBall hcb_sub
    exact FiniteDimensional.of_isCompact_closedBall ℂ hR_norm_pos hcb_comp
  have hE0_eig : ∀ u : E0, ∃ hu : (u : F) ∈ A.domain,
      A.op ⟨u, hu⟩ = ((μ0 : ℝ) : ℂ) • (u : F) := by
    intro u
    have hRu : R (u : F) = ((‖R‖ : ℝ) : ℂ) • (u : F) := by
      have : R (u : F) - ((‖R‖ : ℝ) : ℂ) • (u : F) = 0 := u.2
      exact sub_eq_zero.mp this
    have hu_eq : R (((‖R‖⁻¹ : ℝ) : ℂ) • (u : F)) = (u : F) := by
      rw [map_smul, hRu, smul_smul]
      have hmul : ((‖R‖⁻¹ : ℝ) : ℂ) * ((‖R‖ : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hR_norm_pos.ne'
      rw [hmul, one_smul]
    have hdom_u : (u : F) ∈ A.domain := ⟨((‖R‖⁻¹ : ℝ) : ℂ) • (u : F), hu_eq⟩
    refine ⟨hdom_u, ?_⟩
    have hres := friedrichsOp_resolvent P hd (((‖R‖⁻¹ : ℝ) : ℂ) • (u : F))
    have hsub_eq : (⟨friedrichsResolvent P (((‖R‖⁻¹ : ℝ) : ℂ) • (u : F)),
        resolvent_mem_friedrichsDomain P _⟩ : friedrichsDomain P) = ⟨u, hdom_u⟩ :=
      Subtype.ext hu_eq
    change friedrichsOp P hd ⟨u, hdom_u⟩ = ((μ0 : ℝ) : ℂ) • (u : F)
    rw [← hsub_eq, hres, hu_eq]
    dsimp [μ0]
    rw [sub_smul, one_smul]
  haveI : CompleteSpace E0 := (isClosed_eq (R.continuous.sub
    (continuous_const.smul continuous_id)) continuous_const).completeSpace_coe
  haveI : CompleteSpace (Submodule.orthogonal E0) := E0.isClosed_orthogonal.completeSpace_coe
  have hR_maps : ∀ x : F, x ∈ Submodule.orthogonal E0 → R x ∈ Submodule.orthogonal E0 := fun x hx u hu => by
    have hRu : R u = ((‖R‖ : ℝ) : ℂ) • u := sub_eq_zero.mp hu
    have hsym : inner ℂ u (R x) = inner ℂ (R u) x := by
      simpa using (hR_sa.isSymmetric : (R : F →ₗ[ℂ] F).IsSymmetric).apply_clm u x |>.symm
    rw [hsym, hRu, inner_smul_left, hx u hu, mul_zero]
  let Rperp : Submodule.orthogonal E0 →L[ℂ] Submodule.orthogonal E0 := LinearMap.mkContinuous
    { toFun := fun x => ⟨R x.1, hR_maps x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add R x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul R c x.1) }
    ‖R‖ (fun x => R.le_opNorm x.1)
  have hRperp_sa : IsSelfAdjoint Rperp :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y =>
      (hR_sa.isSymmetric : (R : F →ₗ[ℂ] F).IsSymmetric).apply_clm x.1 y.1
  have hRperp_le : ‖Rperp‖ ≤ ‖R‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun x => R.le_opNorm x.1
  have hRperp_lt : ‖Rperp‖ < ‖R‖ := by
    refine lt_of_le_of_ne hRperp_le fun heq => ?_
    haveI : Nontrivial (Submodule.orthogonal E0) := by
      by_contra htriv
      rw [not_nontrivial_iff_subsingleton] at htriv
      have h0 : ‖Rperp‖ = 0 := by
        have hRz : Rperp = 0 := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
        rw [hRz, norm_zero]
      linarith
    have hRperp_pos : ∀ x : Submodule.orthogonal E0, 0 ≤ (inner ℂ x (Rperp x)).re := fun x => hR_pos_quad x.1
    have hRperp_comp : IsCompactOperator Rperp := by
      refine (isCompactOperator_iff_image_closedBall_subset_compact Rperp.toLinearMap
        zero_lt_one).2 ?_
      have hK : IsCompact (closure (R '' Metric.closedBall (0 : F) 1)) :=
        hR_comp.isCompact_closure_image_closedBall 1
      have hemb : Topology.IsClosedEmbedding (Subtype.val : Submodule.orthogonal E0 → F) :=
        E0.isClosed_orthogonal.isClosedEmbedding_subtypeVal
      refine ⟨Subtype.val ⁻¹' closure (R '' Metric.closedBall (0 : F) 1),
        hemb.isInducing.isCompact_iff.mpr (by
          convert hK.inter_right E0.isClosed_orthogonal using 1
          ext z; simp [Set.mem_image, and_comm]), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      refine subset_closure ⟨x.1, ?_, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_eigenvector_of_isCompactOperator_pos Rperp hRperp_sa hRperp_pos hRperp_comp
    rw [heq] at hv_eig
    have hv_E0 : (v : F) ∈ E0 := by
      change R v.1 - ((‖R‖ : ℝ) : ℂ) • v.1 = 0
      have := congrArg Subtype.val hv_eig
      exact sub_eq_zero.mpr this
    have h0 : inner ℂ (v : F) (v : F) = 0 := v.2 v.1 hv_E0
    have : ‖(v : F)‖ = 0 := by simpa [inner_self_eq_zero] using h0
    have : ‖v‖ = 0 := this
    linarith
  have hbound_form : ∀ y : A.domain, (y : F) ∈ Submodule.orthogonal E0 →
      ‖(y : F)‖ ^ 2 ≤ ‖Rperp‖ * (‖(y : F)‖ ^ 2 + quadForm A.op y) := by
    intro y hy
    let w : F := (y : F) + A.op y
    have hRw : R w = (y : F) := by
      obtain ⟨v, hv⟩ := y.2
      have hres := friedrichsOp_resolvent P hd v
      have hsub_eq : (⟨friedrichsResolvent P v, resolvent_mem_friedrichsDomain P v⟩ :
          friedrichsDomain P) = y := Subtype.ext hv
      have hAy : A.op y = v - (y : F) := by
        change friedrichsOp P hd y = v - (y : F)
        rw [← hsub_eq, hres]
      have hw : w = v := by dsimp [w]; rw [hAy]; abel
      rw [hw]; exact hv
    have hRw_eq : Rperp ⟨w - E0.starProjection w, E0.sub_starProjection_mem_orthogonal w⟩ =
        ⟨y.1, hy⟩ := by
      have hproj : R (E0.starProjection w) = ((‖R‖ : ℝ) : ℂ) • E0.starProjection w :=
        sub_eq_zero.mp (E0.starProjection_apply_mem w)
      have hdiff : R (w - E0.starProjection w) = (y : F) - ((‖R‖ : ℝ) : ℂ) • E0.starProjection w := by
        rw [map_sub, hRw, hproj]
      have hperp_part : E0.starProjection w = 0 := by
        have h1 : inner ℂ (E0.starProjection w) (R (w - E0.starProjection w)) = 0 :=
          hR_maps (w - E0.starProjection w) (E0.sub_starProjection_mem_orthogonal w)
            (E0.starProjection w) (E0.starProjection_apply_mem w)
        rw [hdiff, inner_sub_right, hy (E0.starProjection w) (E0.starProjection_apply_mem w),
          inner_smul_right, zero_sub, neg_eq_zero] at h1
        have h0 : ‖E0.starProjection w‖ ^ 2 = 0 := by
          have hre := congrArg Complex.re h1
          have hinner : (inner ℂ (E0.starProjection w) (E0.starProjection w)).re =
              ‖E0.starProjection w‖ ^ 2 := by
            simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (E0.starProjection w)
          have hmul : ‖R‖ * ‖E0.starProjection w‖ ^ 2 = 0 := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinner]
              at hre
            exact hre
          exact (mul_eq_zero.mp hmul).resolve_left hR_norm_pos.ne'
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (E0.starProjection w)])
      refine Subtype.ext ?_
      change R (w - E0.starProjection w) = (y : F)
      rw [hdiff, hperp_part, smul_zero, sub_zero]
    let wp : Submodule.orthogonal E0 := ⟨w - E0.starProjection w, E0.sub_starProjection_mem_orthogonal w⟩
    have hinner_eq : (inner ℂ (y : F) w).re = ‖(y : F)‖ ^ 2 + quadForm A.op y := by
      dsimp [w, quadForm]; rw [inner_add_right, Complex.add_re]
      congr 1; simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (y : F)
    have hinner_wp : (inner ℂ (y : F) w).re = (inner ℂ (Rperp wp) wp).re := by
      have : inner ℂ (y : F) (E0.starProjection w) = 0 :=
        inner_eq_zero_symm.mp (hy (E0.starProjection w) (E0.starProjection_apply_mem w))
      have h1 : inner ℂ (y : F) w = inner ℂ (y : F) (w - E0.starProjection w) := by
        rw [inner_sub_right, this, sub_zero]
      rw [h1]
      have : Rperp wp = ⟨y.1, hy⟩ := hRw_eq
      change (inner ℂ (⟨y.1, hy⟩ : Submodule.orthogonal E0) wp).re = _
      rw [← this]
    -- Use positivity of Rperp and Cauchy-Schwarz via CFC.sqrt Rperp
    have hRperp_nn : (0 : Submodule.orthogonal E0 →L[ℂ] Submodule.orthogonal E0) ≤ Rperp :=
      (ContinuousLinearMap.nonneg_iff_isPositive Rperp).2
        ((ContinuousLinearMap.isPositive_def').2 ⟨hRperp_sa, fun x => by
          rw [ContinuousLinearMap.reApplyInnerSelf_apply]
          have hxy : inner ℂ (Rperp x) x = inner ℂ x (Rperp x) := by
            simpa using (hRperp_sa.isSymmetric : (Rperp : Submodule.orthogonal E0 →ₗ[ℂ] Submodule.orthogonal E0).IsSymmetric).apply_clm x x
          rw [hxy]; exact hR_pos_quad x.1⟩)
    let S := CFC.sqrt Rperp
    have hSsa : IsSelfAdjoint S :=
      (ContinuousLinearMap.nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg Rperp) |>.isSelfAdjoint
    have hSsq : S * S = Rperp := CFC.sqrt_mul_sqrt_self Rperp hRperp_nn
    have hSnorm_sq : ‖S‖ ^ 2 = ‖Rperp‖ := by
      have h := CStarRing.norm_star_mul_self (x := S)
      rw [hSsa.star_eq, hSsq] at h; rw [h, sq]
    have hSwp_sq : ‖S wp‖ ^ 2 = (inner ℂ (Rperp wp) wp).re := by
      have h1 : ‖S wp‖ ^ 2 = (inner ℂ (S wp) (S wp)).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (S wp)).symm
      have h2 : inner ℂ (S wp) (S wp) = inner ℂ (Rperp wp) wp := by
        calc inner ℂ (S wp) (S wp) = inner ℂ (S.adjoint (S wp)) wp :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = inner ℂ (S (S wp)) wp := by rw [hSsa.adjoint_eq]
          _ = inner ℂ (Rperp wp) wp := by
              have := congrArg (fun M : Submodule.orthogonal E0 →L[ℂ] Submodule.orthogonal E0 => M wp) hSsq
              simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun z => inner ℂ z wp) this
      rw [h1, h2]
    have hle_S : ‖Rperp wp‖ ≤ ‖S‖ * ‖S wp‖ := by
      have h1 : Rperp wp = S (S wp) := by
        have := congrArg (fun M : E0ᗮ →L[ℂ] E0ᗮ => M wp) hSsq
        simpa only [ContinuousLinearMap.mul_apply] using this.symm
      rw [h1]; exact S.le_opNorm (S wp)
    have hsq_R : ‖(y : F)‖ ^ 2 ≤ ‖Rperp‖ * (inner ℂ (Rperp wp) wp).re := by
      have : ‖Rperp wp‖ = ‖(y : F)‖ := by rw [hRw_eq]; rfl
      rw [← this, ← hSnorm_sq, ← hSwp_sq]
      nlinarith [norm_nonneg (Rperp wp), norm_nonneg S, norm_nonneg (S wp), hle_S]
    rwa [← hinner_wp, hinner_eq] at hsq_R
  refine ⟨hR_norm_pos, hμ0_nn, inferInstance, hE0_fin, hE0_eig, ?_⟩
  by_cases hRp0 : ‖Rperp‖ = 0
  · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    have hb := hbound_form y hy
    rw [hRp0, zero_mul] at hb
    have hy0 : (y : F) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (y : F)])
    have hq0 : quadForm A.op y = 0 := by
      unfold quadForm; simp [hy0]
    simp [hy0, hq0]
  · have hRp_pos : 0 < ‖Rperp‖ := lt_of_le_of_ne (norm_nonneg Rperp) (Ne.symm hRp0)
    let δ : ℝ := ‖Rperp‖⁻¹ - ‖R‖⁻¹
    have hδ : 0 < δ := sub_pos.mpr ((inv_lt_inv₀ hR_norm_pos hRp_pos).mpr hRperp_lt)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hb := hbound_form y hy
    have hdiv : ‖Rperp‖⁻¹ * ‖(y : F)‖ ^ 2 ≤ ‖(y : F)‖ ^ 2 + quadForm A.op y := by
      have := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hRp_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hRp_pos.ne', one_mul] at this
    dsimp [μ0, δ]; linarith

/-- **4D quartic Higgs oscillator model (`m_H > 0, λ ≥ 0`) at `k = 0`:**
`H_Higgs = ½ ∑_{i<4} (π_i² + m_H² φ_i²) + λ (∑_{i<4} φ_i²)²`. -/
def smHiggsK0Model (mH lam : ℝ) : Model 4 4 5 where
  momentum i := i
  distinct := Function.injective_id
  form r :=
    if h : r.val < 4 then (mH : ℂ) • X ⟨r.val, h⟩
    else (Real.sqrt (2 * max lam 0) : ℂ) • ∑ i : Fin 4, (X i) ^ 2
  real_form r := by
    split_ifs
    · exact RealCoeff.smul (realCoeff_X _)
    · refine RealCoeff.smul (RealCoeff.sum fun i _ => ?_)
      rw [sq]; exact (realCoeff_X i).mul (realCoeff_X i)

/-- Positive symmetric operator for the 4D quartic Higgs oscillator. -/
def smHiggsK0PosSymOp (mH lam : ℝ) : PosSymOp (L2dSpace 4).carrier where
  dom := polyGaussCore (d := 4)
  op := (smHiggsK0Model mH lam).innerHam
  sym := Model.symmetric _
  pos := Model.nonneg _

theorem smHiggsK0PosSymOp_dense (mH lam : ℝ) :
    Dense ((smHiggsK0PosSymOp mH lam).dom : Set (L2dSpace 4).carrier) :=
  polyGaussCore_dense (d := 4)

private theorem quadOp_ones_re_inner {d : ℕ} (u : polyGaussCore (d := d)) :
    (inner ℂ (u : L2d d) (quadOp (fun _ : Fin d => (1 : ℝ)) u)).re =
      ∑ i : Fin d, (‖momL i u‖ ^ 2 + ‖posL i u‖ ^ 2 / 4) := by
  have h1 : quadOp (fun _ : Fin d => (1 : ℝ)) u = ∑ i : Fin d, oscL i u := by
    have hpoly : quadPoly (fun _ : Fin d => (1 : ℝ)) = ∑ i : Fin d, oscPoly i := by
      simp [quadPoly]
    unfold quadOp oscL
    rw [LinearMap.comp_apply, hpoly, coreOp_sum, LinearMap.sum_apply, map_sum]
    rfl
  rw [h1, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => re_inner_oscL_eq i u

private theorem coreRepPoly_op_eq_coreOp {d : ℕ}
    (T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ)
    (u : polyGaussCore (d := d)) :
    ((coreRepPoly d).op T u : L2d d) =
      (BookProof.NavierStokesFlow.DifferentialL2.coreOp T u : L2d d) := by
  set p := (coreRepPoly d).equiv.symm u
  have hu : u = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext (by
    have h := LinearEquiv.apply_symm_apply (coreRepPoly d).equiv u
    rw [← h]; exact congrArg Subtype.val (equiv_pgLp_d p))
  rw [hu, op_pgLp_d]
  exact (BookProof.NavierStokesFlow.DifferentialL2.coreOp_coe T p).symm

set_option maxHeartbeats 800000 in
-- reason: `isDefEq` compares `smHiggsK0Model` core operators with `momL`/`posL`.
/-- **Strict Higgs-sector excitation mass gap at `k = 0` (`m_H > 0, λ ≥ 0`):**
the 4D quartic Higgs oscillator has a compact Friedrichs resolvent, a positive ground energy
`μ_H ≥ 0` on a nontrivial finite-dimensional ground eigenspace `E_H`, and a strict discrete
excitation gap `δ_H > 0` above `E_H`. -/
theorem sm_higgs_k0_excitation_gap {mH lam : ℝ} (hmH : 0 < mH) :
    let P := smHiggsK0PosSymOp mH lam
    let R := friedrichsResolvent P
    let A := friedrichsUSA (Hs := L2dSpace 4) P (smHiggsK0PosSymOp_dense mH lam)
    let μ := ‖R‖⁻¹ - 1
    let E0 : Submodule ℂ (L2d 4) := LinearMap.ker (R.toLinearMap - ((‖R‖ : ℝ) : ℂ) • LinearMap.id)
    0 < ‖R‖ ∧ 0 ≤ μ ∧ Nontrivial E0 ∧ FiniteDimensional ℂ E0 ∧
      ∃ δ > 0, ∀ y : A.domain, y.val ∈ Submodule.orthogonal E0 →
        (μ + δ) * ‖y.val‖ ^ 2 ≤ quadForm A.op y := by
  let c0 : ℝ := min (1 / 2 : ℝ) (2 * mH ^ 2)
  have hc0 : 0 < c0 := lt_min (by norm_num) (by positivity)
  have hcomp : IsCompactOperator (formExt (smHiggsK0PosSymOp mH lam)) := by
    refine isCompactOperator_formExt_of_quadOp_le (smHiggsK0PosSymOp mH lam) rfl hc0 fun u => ?_
    have hqH := model_innerHam_quadForm (smHiggsK0Model mH lam) u
    have hqO := quadOp_ones_re_inner u
    change c0 * (inner ℂ (u : L2d 4) (quadOp (fun _ : Fin 4 => (1 : ℝ)) u)).re ≤
      quadForm (smHiggsK0Model mH lam).innerHam u
    rw [hqH, hqO]
    have hpi_eq : ∀ i : Fin 4,
        BookProof.SmMomContFullEsa.piL (smHiggsK0Model mH lam) i u = momL i u := fun i => by
      have h1 := coreRepPoly_op_eq_coreOp (d := 4) (momOp i) u
      exact h1.trans (congrArg (fun T => (BookProof.NavierStokesFlow.DifferentialL2.coreOp T u : L2d 4))
        (momPoly_eq_ymMomOp i).symm)
    have hpos_ge : ∀ i : Fin 4,
        mH ^ 2 * ‖posL i u‖ ^ 2 ≤
          ‖(BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam)
            ⟨i.val, by omega⟩ u : L2d 4)‖ ^ 2 := fun i => by
      have hfeq : (BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam)
            ⟨i.val, by omega⟩ u : L2d 4) = (mH : ℂ) • posL i u := by
        have hfm : (smHiggsK0Model mH lam).form ⟨i.val, by omega⟩ = (mH : ℂ) • X i := by
          simp [smHiggsK0Model, i.isLt]
        have hsm : mulOp ((mH : ℂ) • X i) = (mH : ℂ) • mulOp (X i) := by
          refine LinearMap.ext fun q => ?_
          simp only [mulOp_apply, LinearMap.smul_apply, MvPolynomial.smul_eq_C_mul]; ring
        have h1 := coreRepPoly_op_eq_coreOp (d := 4)
          (mulOp ((smHiggsK0Model mH lam).form ⟨i.val, by omega⟩)) u
        refine h1.trans ?_
        rw [hfm, hsm, BookProof.HermiteRelative.coreOp_smul, LinearMap.smul_apply,
          Submodule.coe_smul, ← mulXPoly_eq_mulOp]
        rfl
      rw [hfeq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hmH.le, mul_pow]
    have hsum_ge : ∑ i : Fin 4, mH ^ 2 * ‖posL i u‖ ^ 2 ≤
        ∑ r : Fin 5, ‖(BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam) r u : L2d 4)‖ ^ 2 := by
      calc ∑ i : Fin 4, mH ^ 2 * ‖posL i u‖ ^ 2
          ≤ ∑ i : Fin 4, ‖(BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam) ⟨i.val, by omega⟩ u : L2d 4)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hpos_ge i
        _ = ∑ r ∈ Finset.univ.image (fun i : Fin 4 => (⟨i.val, by omega⟩ : Fin 5)),
              ‖(BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam) r u : L2d 4)‖ ^ 2 := by
            exact (Finset.sum_image (fun a _ b _ h => Fin.ext (congrArg Fin.val h))).symm
        _ ≤ ∑ r : Fin 5, ‖(BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam) r u : L2d 4)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hc1 : c0 ≤ 1 / 2 := min_le_left _ _
    have hc2 : c0 ≤ 2 * mH ^ 2 := min_le_right _ _
    calc c0 * ∑ i : Fin 4, (‖momL i u‖ ^ 2 + ‖posL i u‖ ^ 2 / 4)
        = ∑ i : Fin 4, (c0 * ‖momL i u‖ ^ 2 + (c0 / 4) * ‖posL i u‖ ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i : Fin 4, ((1 / 2 : ℝ) * ‖momL i u‖ ^ 2 + (1 / 2 : ℝ) * (mH ^ 2 * ‖posL i u‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => by
            nlinarith [sq_nonneg ‖momL i u‖, sq_nonneg ‖posL i u‖]
      _ = (1 / 2 : ℝ) * (∑ i : Fin 4, ‖BookProof.SmMomContFullEsa.piL (smHiggsK0Model mH lam) i u‖ ^ 2 +
            ∑ i : Fin 4, mH ^ 2 * ‖posL i u‖ ^ 2) := by
          simp_rw [hpi_eq]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 1 / 2 * ∑ i : Fin 4, ‖BookProof.SmMomContFullEsa.piL (smHiggsK0Model mH lam) i u‖ ^ 2 +
            1 / 2 * ∑ r : Fin 5, ‖(BookProof.SmMomContFullEsa.fieldOp (smHiggsK0Model mH lam) r u : L2d 4)‖ ^ 2 := by
          linarith [hsum_ge]
  haveI : Nontrivial (L2dSpace 4).carrier :=
    ⟨⟨hermiteMvBasis (d := 4) 0, 0, fun h => by
      have hn := (hermiteMvBasis (d := 4)).orthonormal.1 0
      simp [h] at hn⟩⟩
  obtain ⟨hRp, hμnn, hnt, hfin, _, hgap⟩ :=
    compact_friedrichs_discrete_excitation_gap (L2dSpace 4) (smHiggsK0PosSymOp mH lam)
      (smHiggsK0PosSymOp_dense mH lam) hcomp
  exact ⟨hRp, hμnn, hnt, hfin, hgap⟩

/-- Global `SU(3)_C` colour-singlet closed subspace on the `k = 0` QCD space `L²(ℝ²⁴)`. -/
def smColorSingletSubspace : Submodule ℂ (L2d (3 * (3 ^ 2 - 1))) :=
  let G := suNGaugeAlgebra 3 (by norm_num)
  ⨅ (d : Fin (3 ^ 2 - 1)) (t : ℝ),
    LinearMap.ker ((ymK0ColorFlowOp G d t).toLinearMap - LinearMap.id)

/-- Global `SU(2)_L` weak-isospin-singlet closed subspace on the `k = 0` weak space `L²(ℝ⁹)`. -/
def smWeakSingletSubspace : Submodule ℂ (L2d (3 * 3)) :=
  let G := suNGaugeAlgebra 2 (by norm_num)
  ⨅ (d : Fin (2 ^ 2 - 1)) (t : ℝ),
    LinearMap.ker ((ymK0ColorFlowOp G d t).toLinearMap - LinearMap.id)

/-- **Closedness of the global `SU(3)_C` colour-singlet subspace.** -/
theorem isClosed_smColorSingletSubspace :
    IsClosed (smColorSingletSubspace : Set (L2d (3 * (3 ^ 2 - 1)))) := by
  let G := suNGaugeAlgebra 3 (by norm_num)
  have hset : (smColorSingletSubspace : Set (L2d (3 * (3 ^ 2 - 1)))) =
      ⋂ (d : Fin (3 ^ 2 - 1)) (t : ℝ), {x | ymK0ColorFlowOp G d t x - x = 0} := by
    ext x
    simp [smColorSingletSubspace, G, LinearMap.mem_ker]
  rw [hset]
  exact isClosed_iInter fun d => isClosed_iInter fun t =>
    isClosed_eq ((ymK0ColorFlowOp G d t).continuous.sub continuous_id) continuous_const

/-- **Closedness of the global `SU(2)_L` weak-singlet subspace.** -/
theorem isClosed_smWeakSingletSubspace :
    IsClosed (smWeakSingletSubspace : Set (L2d (3 * 3))) := by
  let G := suNGaugeAlgebra 2 (by norm_num)
  have hset : (smWeakSingletSubspace : Set (L2d (3 * 3))) =
      ⋂ (d : Fin (2 ^ 2 - 1)) (t : ℝ), {x | ymK0ColorFlowOp G d t x - x = 0} := by
    ext x
    simp [smWeakSingletSubspace, G, LinearMap.mem_ker]
  rw [hset]
  exact isClosed_iInter fun d => isClosed_iInter fun t =>
    isClosed_eq ((ymK0ColorFlowOp G d t).continuous.sub continuous_id) continuous_const

set_option maxHeartbeats 800000 in
-- reason: `isDefEq` compares `suNGaugeAlgebra 3` structure constants inside `ymK0ColorFlowOp`.
/-- **SM QCD (`SU(3)_C`) global colour-singlet `k = 0` excitation mass gap.** -/
theorem sm_qcd_k0_singlet_mass_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 3 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (3 ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ.val : L2d (3 * (3 ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ.val : L2d (3 * (3 ^ 2 - 1))) ∧
        (ψ.val : L2d (3 * (3 ^ 2 - 1))) ∈ smColorSingletSubspace ∧
        ∀ y : A.domain,
          inner ℂ (ψ.val : L2d (3 * (3 ^ 2 - 1))) (y.val : L2d (3 * (3 ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y.val : L2d (3 * (3 ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y := by
  obtain ⟨hμ, ψ, δ, hδ, hnorm, heig, _, hinv, hgap⟩ := su3_ymK0Inner_singlet_excited_mass_gap hg
  refine ⟨hμ, ψ, δ, hδ, hnorm, heig, ?_, hgap⟩
  exact (Submodule.mem_iInf _).mpr fun d => (Submodule.mem_iInf _).mpr fun t =>
    sub_eq_zero.mpr (hinv d t)

set_option maxHeartbeats 800000 in
-- reason: `isDefEq` compares `suNGaugeAlgebra 2` structure constants inside `ymK0ColorFlowOp`.
/-- **SM weak (`SU(2)_L`) global isospin-singlet `k = 0` excitation mass gap.** -/
theorem sm_weak_k0_singlet_mass_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (2 ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ.val : L2d (3 * (2 ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ.val : L2d (3 * (2 ^ 2 - 1))) ∧
        (ψ.val : L2d (3 * (2 ^ 2 - 1))) ∈ smWeakSingletSubspace ∧
        ∀ y : A.domain,
          inner ℂ (ψ.val : L2d (3 * (2 ^ 2 - 1))) (y.val : L2d (3 * (2 ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y.val : L2d (3 * (2 ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y := by
  obtain ⟨hμ, ψ, δ, hδ, hnorm, heig, _, hinv, hgap⟩ := su2_ymK0Inner_singlet_excited_mass_gap hg
  refine ⟨hμ, ψ, δ, hδ, hnorm, heig, ?_, hgap⟩
  exact (Submodule.mem_iInf _).mpr fun d => (Submodule.mem_iInf _).mpr fun t =>
    sub_eq_zero.mpr (hinv d t)

/-- **SM QCD (`SU(3)_C`) rest-frame (`k = 0`) excitation mass gap:** directly wraps
`YangMillsK0MassGap.su3_ymK0Inner_exists_excited_form_gap`. -/
theorem sm_qcd_k0_excitation_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 3 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (3 ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧ HasK0InnerSimpleGroundState (3 ^ 2 - 1) g G.f μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖ψ.val‖ = 1 ∧
        A.op ψ = (μ : ℂ) • ψ.val ∧
        ∀ y : A.domain,
          inner ℂ ψ.val y.val = 0 →
            (μ + δ) * ‖y.val‖ ^ 2 ≤ quadForm A.op y :=
  su3_ymK0Inner_exists_excited_form_gap hg

/-- **SM weak (`SU(2)_L`) rest-frame (`k = 0`) excitation mass gap:** directly wraps
`YangMillsK0MassGap.su2_ymK0Inner_exists_excited_form_gap`. -/
theorem sm_weak_k0_excitation_gap {g : ℝ} (hg : g ≠ 0) :
    let R := friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)
    let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
    let μ := ‖R‖⁻¹ - 1
    ∃ ψ : A.domain, ∃ δ > 0,
      ‖ψ.val‖ = 1 ∧
      A.op ψ = (μ : ℂ) • ψ.val ∧
      ∀ y : A.domain,
        inner ℂ ψ.val y.val = 0 →
          (μ + δ) * ‖y.val‖ ^ 2 ≤ quadForm A.op y :=
  su2_ymK0Inner_exists_excited_form_gap hg

set_option maxHeartbeats 800000 in
-- reason: `isDefEq` compares `suNGaugeAlgebra 3` and `friedrichsUSA` terms in the combined conclusion.
/-- **Standard Model sectorwise mass-gap dichotomy (Tier 3):**
1. Non-Abelian `SU(3)_C` QCD sector (`g_s ≠ 0`): positive simple ground state & strict excitation gap.
2. Non-Abelian `SU(2)_L` weak sector (`g_w ≠ 0`): simple ground state & strict excitation gap.
3. 4D quartic Higgs oscillator (`m_H > 0`): compact resolvent & strict discrete excitation gap.
4. Unbroken `U(1)_em` photon branch: continuously IR-gapless (`∀ ε > 0, ∃ k₀ > 0, V < ε`). -/
theorem sm_sector_mass_gap_dichotomy (P : SmParams) (hgs : P.gs ≠ 0) (hgw : P.gw ≠ 0)
    {mH : ℝ} (hmH : 0 < mH) (cW cB : ℝ) (φ₀ : Fin 4 → ℝ)
    (hvac : ∑ a : Fin 4, φ₀ a ^ 2 = P.vev ^ 2)
    (hunbroken : ∀ a : Fin 4,
      P.gw * cW * ∑ b : Fin 4, P.tgen 2 a b * φ₀ b +
      P.gy * cB * ∑ b : Fin 4, P.ygen a b * φ₀ b = 0) :
    (0 < (‖friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) P.gs
        (suNGaugeAlgebra 3 (by norm_num)).f)‖⁻¹ - 1) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (ymK0InnerPvm (3 ^ 2 - 1) P.gs (suNGaugeAlgebra 3 (by norm_num)).f).p
          (Set.Ioo (‖friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) P.gs
              (suNGaugeAlgebra 3 (by norm_num)).f)‖⁻¹ - 1)
            ((‖friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) P.gs
              (suNGaugeAlgebra 3 (by norm_num)).f)‖⁻¹ - 1) + δ)) = 0) ∧
    (∃ ψ : (ymK0InnerFriedrichsUSA 3 P.gw su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      ∀ y : (ymK0InnerFriedrichsUSA 3 P.gw su2K0Fabc).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          ((‖friedrichsResolvent (ymK0PosSymOp 3 P.gw su2K0Fabc)‖⁻¹ - 1) + δ) *
              ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA 3 P.gw su2K0Fabc).op y) ∧
    (∃ δ > 0, ∀ y : (friedrichsUSA (Hs := L2dSpace 4) (smHiggsK0PosSymOp mH P.lam)
        (smHiggsK0PosSymOp_dense mH P.lam)).domain,
      y.val ∈ Submodule.orthogonal (LinearMap.ker ((friedrichsResolvent (smHiggsK0PosSymOp mH P.lam)).toLinearMap -
        ((‖friedrichsResolvent (smHiggsK0PosSymOp mH P.lam)‖ : ℝ) : ℂ) • LinearMap.id)) →
      ((‖friedrichsResolvent (smHiggsK0PosSymOp mH P.lam)‖⁻¹ - 1) + δ) *
          ‖y.val‖ ^ 2 ≤
        quadForm (friedrichsUSA (Hs := L2dSpace 4) (smHiggsK0PosSymOp mH P.lam)
          (smHiggsK0PosSymOp_dense mH P.lam)).op y) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧
      (smEvalR (smMomPotential P) (smPhotonPoint k₀ cW cB φ₀)).re < ε) := by
  refine ⟨su3_ymK0InnerPvm_excited_spectral_gap hgs, ?_, ?_, ?_⟩
  · obtain ⟨ψ, δ, hδ, hnorm, _, hgap⟩ := sm_weak_k0_excitation_gap hgw
    exact ⟨ψ, δ, hδ, hnorm, hgap⟩
  · obtain ⟨_, _, _, _, hgap⟩ := sm_higgs_k0_excitation_gap (lam := P.lam) hmH
    exact hgap
  · intro ε hε
    exact smMomCont_photon_ir_no_gap P cW cB φ₀ hvac hunbroken hε

end

end BookProof.SmExistenceUniqueness
