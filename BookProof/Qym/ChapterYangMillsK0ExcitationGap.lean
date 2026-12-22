import Mathlib
import BookProof.Qym.ChapterYangMillsMomContGap
import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.Qym.ChapterYangMillsAbelianNoGap
import BookProof.Toolbox.ChapterHermiteGalerkinFriedrichs

/-!
# The `k = 0` Lüscher core, `book.tex` 1-Universe constraint reduction, and `SU(N)` coercivity

Workstream `SM8` / `Y13` (`softmodes.md`, `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`):

On the **1-Universe (`n = 1`)** sector of `book.tex`'s nested Fock space, the spatial-translation
momentum generator is `P_tot|_{n=1} = k`.  Because a literal `δ(k)` state is not in `L²(ℝ³_k)`,
`book.tex` implements `P_tot = 0` via the constrained pushforward / concentration limit on
translation-invariant observables.  This module formalizes:

1. **`ymK0Model`** — the `k = 0` Lüscher / 1-Universe center-of-mass inner Hamiltonian
   `h(0, A) = ½ |π_A|² + (g² / 8) Σ_{i,a} (ε_{ijk} f_{abc} A_{j,b} A_{k,c})²`
   on `L²(ℝ^{3 Nc}_A)`, with inner/outer ESA, symmetry, and non-negativity.
2. **`ymMomCont_k0_concentration`** — for every gauge-field core polynomial `P_A` and every
   `ε > 0`, there is a normalized-in-`k` core state `Ψ ∈ polyGaussCore (d := 3 + 3 Nc)` with
   `‖Ψ‖ = ‖pgLp P_A‖` and
   `0 ≤ quadForm (ymMomContModel Nc g fabc).innerHam Ψ - quadForm (ymK0Model ...).innerHam φ ≤ ε`.
3. **Semisimplicity of `suNGaugeAlgebra N hN` (`N ≥ 2`)** — `suNFabc_ad_injective` and the
   compact-sphere `ℓ¹` lower bound `suNFabc_ad_l1_lower_bound`.
4. **Simon's confining `‖A‖₂` operator lower bound (`suN_ymK0_confining_bound`)** — for every
   `N ≥ 2` and every `g ≠ 0`, there exist `c₁, c₂ > 0` such that
   `c₁ ∑ m ‖coreP m ψ‖² + c₂ ∫ ‖x‖ ‖pgFun p x‖² ≤ quadForm (ymK0Model ...).innerHam ψ`.
5. **Unconditional positive `k = 0` inner form gap (`ymK0_inner_gap`, `suN_ymK0_inner_gap`)**
   — the concentration enclosure of `ymMomCont_k0_concentration` transfers the positive
   `ymMomContModel` gap down to `ymK0Model`, with its closed-domain form
   `ymK0_closure_floor` / `suN_ymK0_closure_floor` and the outer nested-Fock sectors
   `ymK0_outer_gap` / `ymK0_outer_gap_sub` / `suN_ymK0_outer_gap`.
6. **Closed-operator spectral consequences (`ymK0_closure_norm_gap`,
   `ymK0_clExt_eq_zero_iff`, `ymK0_no_low_eigenvalues`, and their `suN_` versions)** —
   `μ ‖x‖ ≤ ‖A x‖` on `clDom`, trivial energy-zero kernel, and no eigenvalues below the gap.
   The bundled `ymK0PosSymOp` / `ymK0InnerFriedrichsUSA` then transfer the gap to the
   Friedrichs self-adjoint realization (`ymK0_friedrichs_form_gap`,
   `ymK0_friedrichs_coercive`, `ymK0_formSpace_norm_bound`, and `suN_` versions).
7. **QED (`g = 0`) negative control (`ymK0_abelian_no_gap`)** — at `g = 0`, `h(0, A)` has
   form infimum `0` on `polyGaussCore (d := 3 * Nc)`.
8. **Inner spectral PVM and gap projection (`ymK0InnerPvm`, `ymK0InnerPvm_Ioo_zero_gap_eq_zero`,
   `ymK0InnerPvm_Iio_zero_eq_zero`, `ymK0InnerPvm_singleton_zero_eq_zero`,
   `ymK0InnerPvm_Iio_gap_eq_zero`, `ymK0InnerPvm_Iio_zero_gap_eq_zero_of_gap`,
   `suN_ymK0InnerPvm_Iio_gap_eq_zero`, and `Ioo` versions)** — conditional Borel PVM on `ℝ`
   for the `k = 0` inner Friedrichs extension, with no spectral mass on `(-∞, μ)` under a form
   gap `μ`; the closed form gap makes this unconditional.
9. **Variational minimizer eigenvector (`ground_state_eigenvector_of_formGap`,
   `ymK0Inner_ground_state_of_minimizer`)** — any unit vector attaining the form-gap floor
   is a ground-state eigenvector with that eigenvalue.
10. **Ground-state spectral projection (`ymK0InnerPvm_singleton_ground_eq_self`,
    `ymK0InnerPvm_ground_minimizer_eq_self`, `ymK0InnerPvm_ground_minimizer_ne_zero`)** — the
    PVM projection at the bottom energy `{μ}` fixes each `μ`-eigenvector, fixes every unit
    minimizer of the form gap, and is nonzero when such a minimizer exists.
11. **Ground-energy projection characterization and rank-one simplicity
    (`ymK0InnerPvm_singleton_eq_self_iff_eigen`, `ymK0InnerPvm_singleton_range_eigen`,
    `HasK0InnerSimpleGroundState`, `ymK0InnerPvm_eq_inner_smul_of_simple_ground`,
    `ymK0InnerPvm_rank_one_of_simple`, `ymK0InnerPvm_simple_ground_range_eq_span`,
    `ymK0InnerPvm_simple_ground_apply_eq_zero_iff`,
    `ymK0InnerPvm_simple_ground_excited_support`,
    `ymK0Inner_simple_ground_strict_gap_off_ground`,
    `ymK0Inner_minimizer_unique_up_to_phase`,
    `ymK0Inner_simple_ground_of_rank_one`,
    `ymK0InnerPvm_simple_ground_excited_projection_eq_sub`,
    `ymK0Inner_quadForm_inf_eq`)** — `p {μ} ψ = ψ` holds for a domain
    vector exactly when it is a `μ`-eigenvector; every fixed vector of `p {μ}` lies in the
    domain and is a `μ`-eigenvector; and a simple unit ground eigenvector makes `p {μ}` the
    rank-one projection `φ ↦ ⟪ψ, φ⟫ ψ`, with range `ℂ • ψ`, kernel `ψ⊥`, and excited
    orthogonal-complement vectors fixed by the spectral projection onto `(μ, ∞)`. Moreover
    under a form gap `μ` and a simple ground state at `μ`, nonzero vectors orthogonal to
    `ψ` have quadratic form strictly above `μ ‖φ‖²`, any two unit minimizers at `μ` are
    proportional, the rank-one projection condition conversely implies a simple ground
    state, the projection onto `(μ, ∞)` equals `φ ↦ φ - ⟪ψ, φ⟫ ψ`, and `μ` is the infimum
    of the quadratic form over unit Friedrichs-domain vectors.
12. **`SU(2)` specialization (`N = 2`, `N_c = 3`, `L²(ℝ⁹)`)** — `su2_ymK0_confining_bound`,
    `su2_ymK0_inner_gap`, `su2_ymK0_outer_gap`, `su2_ymK0_closure_floor`,
    `su2_ymK0_friedrichs_form_gap`, and `su2_ymK0_friedrichs_coercive` state the confining
    lower bound and positive `k = 0` gap consequences directly for the `SU(2)` core, whose
    gauge-field components have spatial indices `i = 0, 1, 2` (`x, y, z`) and colour index
    `a ∈ Fin 3`.
13. **Positivity ingredient for the ground-state simplicity route (`L2Nonnegative`,
    `L2StrictlyPositive`, `K0SemigroupPositivityImproving`)** — the `L²` cone lemmas give
    positive inner products for strictly positive vectors; a positivity-improving semigroup
    sends a nonnegative nonzero ground eigenvector to a strictly positive one, and two
    nonnegative nonzero ground eigenvector candidates at the same energy are not orthogonal.
    Positivity improving itself and the full bridge to `HasK0InnerSimpleGroundState` remain
    open. The real-eigenvector decomposition `L2Real`, `l2Real_eq_posReal_sub_negReal`
    (with disjoint positive/negative parts) and the Perron–Frobenius uniqueness theorem
    `l2_eigenvector_proportional_of_positivityImproving` add the cone-level uniqueness
    step for an operator that is positivity improving at the top of its numerical range;
    `l2_eigenvector_proportional_of_positivityImproving_semigroup` and
    `l2_eigenvector_proportional_of_positivityImproving_nonnegative` specialize this to a
    positivity-improving semigroup at `e^{-t μ}`, while `l2RealPart` / `l2ImagPart` and
    `l2_eigenvector_proportional_of_positivityImproving_conjInvariant` extend the
    uniqueness from real-valued to every complex eigenvector of a conjugation-invariant
    operator.
14. **Resolvent bridge and concrete conjugation invariance** —
    `friedrichsResolvent_numericalRange_bound`, `friedrichsOp_eigen_to_resolvent_eigen`
    and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving` connect
    the top-of-numerical-range bound and the Perron–Frobenius uniqueness theorem to
    `HasK0InnerSimpleGroundState`. The concrete `k = 0` inner conjugation law
    `conjL2_friedrichsResolvent_ymK0PosSymOp` shows that pointwise complex conjugation
    commutes with `friedrichsResolvent (ymK0PosSymOp ...)`; hence the conjugation-invariance
    hypothesis is discharged in
    `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`.
    Positivity improving of the concrete resolvent and existence of a nonnegative unit
    ground eigenvector remain open.

## Honest boundary

Steps 2b (strong-resolvent continuity `k → 0`), 3b (Rellich compact resolvent on `L²(ℝ^{3 Nc})`),
and 3c (Perron–Frobenius ground-state simplicity yielding `λ₁(h(0)) - λ₀(h(0)) > 0`) are **not**
proved here and remain open.  No Clay/OS 4D continuum Yang–Mills mass gap is claimed.
-/

namespace BookProof.YangMillsK0ExcitationGap

open MeasureTheory Complex MvPolynomial Filter Topology
open scoped InnerProductSpace BigOperators

open BookProof.Phi4
open BookProof.YangMillsMomCont
open BookProof.YangMillsMomContGap
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsHermite
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsAbelianNoGap
open BookProof.SqueezedGaussStates
open BookProof.HermiteProductCore
open BookProof.FarisLavine
open BookProof.EsaClosure
open BookProof.BookBrstYangMills
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical
open BookProof.HashimotoShiftInvert
open BookProof.FriedrichsFormGap
open BookProof.SecondQuantizationFriedrichs
open BookProof.ChapterStoneResolvent
open BookProof.HermiteGalerkin
open BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterPvmMeasure
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleySpectralModel
open BookProof.StoneBridge

noncomputable section

/-! ## 1. The `k = 0` Lüscher / 1-Universe center-of-mass model `ymK0Model` -/

/-- Gauge-field coordinate index `A_{j,a}` inside `Fin (3 * Nc)`. -/
def ymK0Coord (Nc : ℕ) (j : Fin 3) (a : Fin Nc) : Fin (3 * Nc) :=
  finProdFinEquiv (j, a)

/-- Non-abelian magnetic component at `k = 0`:
`(g/2) Σ_{j,l} ε_{ijl} Σ_{b,c} f_{abc} A_{j,b} A_{l,c}`. -/
def ymK0CommForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3)
    (a : Fin Nc) : MvPolynomial (Fin (3 * Nc)) ℂ :=
  (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    (∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a b c : ℝ) : ℂ) •
      (X (ymK0Coord Nc j b) * X (ymK0Coord Nc l c))))

theorem realCoeff_ymK0CommForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (i : Fin 3) (a : Fin Nc) : RealCoeff (ymK0CommForm Nc g fabc i a) := by
  unfold ymK0CommForm
  refine RealCoeff.smul ?_
  refine RealCoeff.sum (s := Finset.univ) fun j _ =>
    RealCoeff.sum (s := Finset.univ) fun l _ => ?_
  refine RealCoeff.smul ?_
  refine RealCoeff.sum (s := Finset.univ) fun b _ =>
    RealCoeff.sum (s := Finset.univ) fun c _ => ?_
  refine RealCoeff.smul ?_
  exact (realCoeff_X _).mul (realCoeff_X _)

/-- The `k = 0` Lüscher / 1-Universe center-of-mass inner Yang–Mills model on `L²(ℝ^{3 Nc})`. -/
def ymK0Model (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Model (3 * Nc) (3 * Nc) (3 * Nc) where
  momentum := id
  distinct := Function.injective_id
  form r := ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  real_form _ := realCoeff_ymK0CommForm Nc g fabc _ _

theorem ymK0_inner_esa (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 3 * Nc))
      (ymK0Model Nc g fabc).innerHam :=
  Model.inner_esa _

theorem ymK0_inner_symmetric (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    SymmetricOn (polyGaussCore (d := 3 * Nc)) (ymK0Model Nc g fabc).innerHam :=
  Model.symmetric _

theorem ymK0_inner_nonneg (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∀ x : polyGaussCore (d := 3 * Nc),
      0 ≤ quadForm (ymK0Model Nc g fabc).innerHam x :=
  Model.nonneg _

theorem ymK0_outer_esa (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn
      (FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore)
      (ymK0Model Nc g fabc).outerHam :=
  Model.outer_esa _

private theorem model_quadForm_eq {d n r : ℕ} (M : Model d n r) (x : polyGaussCore (d := d)) :
    quadForm M.innerHam x =
      (1 / 2 : ℝ) * (∑ m : Fin n,
          ‖((coreRepPoly d).op (momOp (M.momentum m)) x : L2d d)‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin r,
          ‖((coreRepPoly d).op (mulOp (M.form j)) x : L2d d)‖ ^ 2) := by
  have hpi : ∀ m : Fin n,
      SymmetricOn polyGaussCore (polyGaussCore.subtype.comp
        ((coreRepPoly d).op (momOp (M.momentum m)))) :=
    fun m => (coreRepPoly d).symmetricOn_op (momOp_polySym (M.momentum m))
  have hB : ∀ j : Fin r,
      SymmetricOn polyGaussCore (polyGaussCore.subtype.comp
        ((coreRepPoly d).op (mulOp (M.form j)))) :=
    fun j => (coreRepPoly d).symmetricOn_op (mulOp_polySym (M.real_form j))
  exact weylOpDom_quadForm hpi hB x

private lemma coreRepPoly_equiv_symm_pgLp {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    (coreRepPoly d).equiv.symm ⟨pgLp p, pgLp_mem_core p⟩ = p := by
  apply pgMap_injective
  rw [pgMap_apply, pgMap_apply]
  exact ((coreRepPoly d).coe_symm ⟨pgLp p, pgLp_mem_core p⟩).symm

private lemma coreRepPoly_coe_op_pgLp {d : ℕ}
    (T : Module.End ℂ (MvPolynomial (Fin d) ℂ)) (p : MvPolynomial (Fin d) ℂ) :
    (((coreRepPoly d).op T ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := d)) : L2d d) =
      pgLp (T p) := by
  rw [(coreRepPoly d).coe_op, coreRepPoly_equiv_symm_pgLp]

theorem ymK0_quadForm_eq (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      (1 / 2 : ℝ) * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) p)‖ ^ 2) := by
  rw [model_quadForm_eq (ymK0Model Nc g fabc) ⟨pgLp p, pgLp_mem_core p⟩]
  refine congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) ?_) (congrArg ((1 / 2 : ℝ) * ·) ?_)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (ymK0Model Nc g fabc).momentum m = m from rfl, coreRepPoly_coe_op_pgLp]
  · rw [← Fintype.sum_prod_type' (fun i a => ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) p)‖ ^ 2)]
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun r => ?_
    dsimp only [ymK0Model]
    rw [coreRepPoly_coe_op_pgLp]

/-! ## 2. `book.tex` 1-Universe `P₁ = k = 0` constraint concentration reduction -/

/-- Embed momentum-only polynomials `ℂ[k₁,k₂,k₃]` into `ℂ[k, A]`. -/
def liftK (Nc : ℕ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  MvPolynomial.rename (kCoord Nc)

/-- Embed field-only polynomials `ℂ[A]` into `ℂ[k, A]`. -/
def liftA (Nc : ℕ) : MvPolynomial (Fin (3 * Nc)) ℂ →ₐ[ℂ] MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  MvPolynomial.rename (fun p => finSumFinEquiv (Sum.inr p))

private def isKPred (Nc : ℕ) (r : Fin (3 + 3 * Nc)) : Prop := r.val < 3

private instance (Nc : ℕ) : DecidablePred (isKPred Nc) :=
  fun r => inferInstanceAs (Decidable (r.val < 3))

private def subK_equiv (Nc : ℕ) : Fin 3 ≃ {r : Fin (3 + 3 * Nc) // isKPred Nc r} where
  toFun i := ⟨kCoord Nc i, by simp [isKPred, kCoord]⟩
  invFun r := ⟨r.1.val, r.2⟩
  left_inv i := by ext; simp [kCoord]
  right_inv r := by ext; simp [kCoord]

private def subA_equiv (Nc : ℕ) : Fin (3 * Nc) ≃ {r : Fin (3 + 3 * Nc) // ¬ isKPred Nc r} where
  toFun p := ⟨finSumFinEquiv (Sum.inr p), by simp [isKPred]⟩
  invFun r := ⟨r.1.val - 3, by have := r.2; simp [isKPred] at this; omega⟩
  left_inv p := by ext; simp
  right_inv r := by
    ext; have := r.2; simp [isKPred] at this; simp [Nat.add_sub_of_le this]

/-- Measure-preserving split of `Fin (3 + 3 * Nc) → ℝ` into `(Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ)`. -/
private def splitKAEquiv (Nc : ℕ) :
    (Fin (3 + 3 * Nc) → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (isKPred Nc)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subK_equiv Nc).symm)
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subA_equiv Nc).symm))

private lemma volume_preserving_splitKA (Nc : ℕ) :
    MeasurePreserving (splitKAEquiv Nc) volume (volume.prod volume) := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (3 + 3 * Nc) => ℝ) (isKPred Nc)
  have h2 := volume_measurePreserving_piCongrLeft
    (fun _ : Fin 3 => ℝ) (subK_equiv Nc).symm
  have h3 := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (3 * Nc) => ℝ) (subA_equiv Nc).symm
  exact (h2.prod h3).comp h1

private lemma splitKAEquiv_symm_kCoord (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ)
    (i : Fin 3) :
    (splitKAEquiv Nc).symm (k, a) (kCoord Nc i) = k i := by
  have hp : isKPred Nc (kCoord Nc i) := by simp [isKPred, kCoord]
  have h1 : (splitKAEquiv Nc).symm (k, a) (kCoord Nc i) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (isKPred Nc)).symm
        (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subK_equiv Nc).symm).symm k),
         ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subA_equiv Nc).symm).symm a))
        (kCoord Nc i) := rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  rw [dif_pos hp]
  rfl

private lemma splitKAEquiv_symm_inr (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ)
    (p : Fin (3 * Nc)) :
    (splitKAEquiv Nc).symm (k, a) (finSumFinEquiv (Sum.inr p)) = a p := by
  have hp : ¬ isKPred Nc (finSumFinEquiv (Sum.inr p)) := by simp [isKPred]
  have h1 : (splitKAEquiv Nc).symm (k, a) (finSumFinEquiv (Sum.inr p)) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (isKPred Nc)).symm
        (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subK_equiv Nc).symm).symm k),
         ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subA_equiv Nc).symm).symm a))
        (finSumFinEquiv (Sum.inr p)) := rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  rw [dif_neg hp]
  simp [MeasurableEquiv.piCongrLeft, subA_equiv]

private lemma norm_toLp_sq {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ r : Fin d, x r ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun r _ => by simp [sq_abs]

private lemma gaussD_splitKA (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ) :
    gaussD (WithLp.toLp 2 ((splitKAEquiv Nc).symm (k, a))) =
      gaussD (WithLp.toLp 2 k) * gaussD (WithLp.toLp 2 a) := by
  unfold gaussD
  rw [← Real.exp_add]
  congr 1
  rw [norm_toLp_sq, norm_toLp_sq, norm_toLp_sq]
  have hsum : (∑ r : Fin (3 + 3 * Nc), ((splitKAEquiv Nc).symm (k, a) r) ^ 2) =
      (∑ i : Fin 3, k i ^ 2) + ∑ p : Fin (3 * Nc), a p ^ 2 := by
    let e := finSumFinEquiv (m := 3) (n := 3 * Nc)
    have hk : ∀ i : Fin 3, e (Sum.inl i) = kCoord Nc i := fun i => by ext; simp [e, kCoord]
    rw [← Fintype.sum_equiv e
      (fun s => ((splitKAEquiv Nc).symm (k, a) (e s)) ^ 2)
      (fun r => ((splitKAEquiv Nc).symm (k, a) r) ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hk i, splitKAEquiv_symm_kCoord]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [show e (Sum.inr p) = finSumFinEquiv (Sum.inr p) from rfl, splitKAEquiv_symm_inr]
  rw [hsum]; ring

private lemma pgFun_liftK_mul_liftA (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ)
    (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ) :
    pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 ((splitKAEquiv Nc).symm (k, a))) =
      pgFun K (WithLp.toLp 2 k) * pgFun P (WithLp.toLp 2 a) := by
  have hK : MvPolynomial.eval (fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) (liftK Nc K) =
      MvPolynomial.eval (fun i => ((k i : ℝ) : ℂ)) K := by
    simp only [liftK, MvPolynomial.eval_rename]
    have hfun : ((fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) ∘ kCoord Nc) =
        fun i => ((k i : ℝ) : ℂ) := by
      funext i
      exact congrArg (fun r : ℝ => (r : ℂ)) (splitKAEquiv_symm_kCoord Nc k a i)
    rw [hfun]
  have hP : MvPolynomial.eval (fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) (liftA Nc P) =
      MvPolynomial.eval (fun p => ((a p : ℝ) : ℂ)) P := by
    simp only [liftA, MvPolynomial.eval_rename]
    have hfun :
        ((fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) ∘
          fun p => finSumFinEquiv (Sum.inr p)) = fun p => ((a p : ℝ) : ℂ) := by
      funext p
      exact congrArg (fun r : ℝ => (r : ℂ)) (splitKAEquiv_symm_inr Nc k a p)
    rw [hfun]
  simp only [pgFun, map_mul]
  rw [hK, hP, gaussD_splitKA]
  push_cast; ring

private lemma norm_pgLp_sq_eq_int {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ‖pgLp p‖ ^ 2 = ∫ x : Vd d, ‖pgFun p x‖ ^ 2 := by
  rw [← Complex.ofReal_inj]
  have h1 : ((‖pgLp p‖ ^ 2 : ℝ) : ℂ) = inner ℂ (pgLp p) (pgLp p) := by
    exact_mod_cast (inner_self_eq_norm_sq_to_K (pgLp p)).symm
  rw [h1, L2.inner_def]
  have h2 : (fun x : Vd d => inner ℂ ((pgLp p : Vd d → ℂ) x) ((pgLp p : Vd d → ℂ) x)) =ᵐ[volume]
      fun x : Vd d => ((‖pgFun p x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [pgLp_coeFn p] with x hx
    rw [hx]
    exact_mod_cast inner_self_eq_norm_sq_to_K (pgFun p x)
  rw [integral_congr_ae h2]
  exact integral_ofReal

private lemma integrable_pgFun_sq' {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    Integrable (fun x : Vd d => ‖pgFun p x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (continuous_pgFun p).aestronglyMeasurable).mp (memLp_pgFun p)

theorem norm_pgLp_liftK_mul_liftA_sq (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ‖pgLp (liftK Nc K * liftA Nc P)‖ ^ 2 = ‖pgLp K‖ ^ 2 * ‖pgLp P‖ ^ 2 := by
  rw [norm_pgLp_sq_eq_int, norm_pgLp_sq_eq_int, norm_pgLp_sq_eq_int]
  have htoLp := ((PiLp.volume_preserving_toLp (Fin (3 + 3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 + 3 * Nc) → ℝ)).measurableEmbedding
    (fun x => ‖pgFun (liftK Nc K * liftA Nc P) x‖ ^ 2)).symm
  have hKtoLp := ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun x => ‖pgFun K x‖ ^ 2)).symm
  have hPtoLp := ((PiLp.volume_preserving_toLp (Fin (3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 * Nc) → ℝ)).measurableEmbedding
    (fun x => ‖pgFun P x‖ ^ 2)).symm
  rw [htoLp, hKtoLp, hPtoLp]
  have hsplit := (((volume_preserving_splitKA Nc).symm (splitKAEquiv Nc)).integral_comp
    (splitKAEquiv Nc).symm.measurableEmbedding
    (fun x => ‖pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 x)‖ ^ 2)).symm
  rw [hsplit]
  have hpt : (fun q : (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) =>
      ‖pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 ((splitKAEquiv Nc).symm q))‖ ^ 2) =
      fun q => ‖pgFun K (WithLp.toLp 2 q.1)‖ ^ 2 * ‖pgFun P (WithLp.toLp 2 q.2)‖ ^ 2 := by
    funext ⟨k, a⟩
    rw [pgFun_liftK_mul_liftA, norm_mul, mul_pow]
  rw [hpt]
  exact integral_prod_mul (μ := (volume : Measure (Fin 3 → ℝ)))
    (ν := (volume : Measure (Fin (3 * Nc) → ℝ)))
    (fun k => ‖pgFun K (WithLp.toLp 2 k)‖ ^ 2)
    (fun a => ‖pgFun P (WithLp.toLp 2 a)‖ ^ 2)

private lemma pderiv_liftK_inr (Nc : ℕ) (p : Fin (3 * Nc)) (K : MvPolynomial (Fin 3) ℂ) :
    pderiv (finSumFinEquiv (Sum.inr p)) (liftK Nc K) = 0 := by
  induction K using MvPolynomial.induction_on with
  | C c => simp [liftK]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f i hf =>
      have hne : kCoord Nc i ≠ finSumFinEquiv (Sum.inr p) := by
        intro he
        exact Sum.inl_ne_inr (finSumFinEquiv.injective he)
      rw [map_mul, liftK, MvPolynomial.rename_X, Derivation.leibniz, pderiv_X_of_ne hne,
        smul_zero, zero_add]
      change X (kCoord Nc i) • pderiv (finSumFinEquiv (Sum.inr p)) (liftK Nc f) = 0
      rw [hf, smul_zero]

private lemma pderiv_liftA_inr (Nc : ℕ) (p : Fin (3 * Nc)) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    pderiv (finSumFinEquiv (Sum.inr p)) (liftA Nc P) = liftA Nc (pderiv p P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [liftA]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f q hf =>
      have hXq : liftA Nc (X q) = X (finSumFinEquiv (Sum.inr q)) := by simp [liftA]
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hf, hXq]
      by_cases hpq : q = p
      · subst hpq
        simp only [pderiv_X_self, map_one]
      · have hne : finSumFinEquiv (m := 3) (n := 3 * Nc) (Sum.inr q) ≠
            finSumFinEquiv (m := 3) (n := 3 * Nc) (Sum.inr p) := by
          intro he
          exact hpq (Sum.inr.inj (finSumFinEquiv.injective he))
        simp only [pderiv_X_of_ne hne, pderiv_X_of_ne hpq, map_zero]

private lemma momOp_aCoord_lift (Nc : ℕ) (p : Fin (3 * Nc))
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    momOp (finSumFinEquiv (Sum.inr p)) (liftK Nc K * liftA Nc P) =
      liftK Nc K * liftA Nc (momOp p P) := by
  have hX : (X (finSumFinEquiv (Sum.inr p)) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) =
      liftA Nc (X p) := by simp [liftA]
  simp only [momOp_apply, Derivation.leibniz, smul_eq_C_mul, smul_eq_mul]
  rw [pderiv_liftK_inr, pderiv_liftA_inr]
  simp only [mul_zero, add_zero, hX, map_sub, map_mul, liftA, MvPolynomial.rename_C]
  ring

private lemma commForm_eq_liftA (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (i : Fin 3) (a : Fin Nc) :
    BookProof.YangMillsMomCont.commForm Nc g fabc i a = liftA Nc (ymK0CommForm Nc g fabc i a) := by
  unfold BookProof.YangMillsMomCont.commForm ymK0CommForm
  simp only [liftA, map_smul, map_sum, map_mul, MvPolynomial.rename_X, aCoord, ymK0Coord]

private lemma abs_levi_le_one (i j l : Fin 3) : |levi i j l| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [levi]

private lemma eq_mul_of_sq_eq {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u ^ 2 = v ^ 2 * w ^ 2) : u = v * w :=
  (sq_eq_sq₀ hu (mul_nonneg hv hw)).mp (by rw [mul_pow]; exact h)

private lemma norm_sum_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ι → κ → ℝ) (v : ι → κ → E) (a : ι → ℝ) (b : κ → ℝ)
    (hc : ∀ j l, |c j l| ≤ 1) (hv : ∀ j l, ‖v j l‖ = a j * b l)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ l, 0 ≤ b l) :
    ‖∑ j : ι, ∑ l : κ, ((c j l : ℝ) : ℂ) • v j l‖ ≤ ∑ j : ι, ∑ l : κ, a j * b l := by
  calc ‖∑ j : ι, ∑ l : κ, ((c j l : ℝ) : ℂ) • v j l‖
      ≤ ∑ j : ι, ‖∑ l : κ, ((c j l : ℝ) : ℂ) • v j l‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, ∑ l : κ, ‖((c j l : ℝ) : ℂ) • v j l‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ j : ι, ∑ l : κ, a j * b l := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv j l]
        calc |c j l| * (a j * b l) ≤ 1 * (a j * b l) :=
              mul_le_mul_of_nonneg_right (hc j l) (mul_nonneg (ha j) (hb l))
          _ = a j * b l := one_mul _

set_option maxHeartbeats 400000 in
-- `pgLp` coercions across `liftK`/`liftA` and `Fin 3` Cauchy–Schwarz sums.
private lemma crossForm_norm_sq_le (Nc : ℕ) (i : Fin 3) (a : Fin Nc)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2 ≤
      36 * (∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
        (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) := by
  have hexp : mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P) =
      ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        (liftK Nc (X j * K) * liftA Nc (X (ymK0Coord Nc l a) * P)) := by
    rw [mulOp_apply, crossForm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, map_mul, map_mul]
    have hXk : liftK Nc (X j) = X (kCoord Nc j) := by simp [liftK]
    have hXa : liftA Nc (X (ymK0Coord Nc l a)) = X (aCoord Nc l a) := by
      simp [liftA, aCoord, ymK0Coord]
    rw [hXk, hXa]
    congr 1; ring
  have hpg : pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P)) =
      ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        pgLp (liftK Nc (X j * K) * liftA Nc (X (ymK0Coord Nc l a) * P)) := by
    rw [hexp, ← pgMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, pgMap_apply]
  have htri : ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ≤
      ∑ j : Fin 3, ∑ l : Fin 3, ‖pgLp (X j * K)‖ * ‖pgLp (X (ymK0Coord Nc l a) * P)‖ := by
    rw [hpg]
    exact norm_sum_sum_smul_le (fun j l => levi i j l)
      (fun j l => pgLp (liftK Nc (X j * K) * liftA Nc (X (ymK0Coord Nc l a) * P)))
      (fun j => ‖pgLp (X j * K)‖) (fun l => ‖pgLp (X (ymK0Coord Nc l a) * P)‖)
      (fun j l => abs_levi_le_one i j l)
      (fun j l => eq_mul_of_sq_eq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_pgLp_liftK_mul_liftA_sq Nc (X j * K) (X (ymK0Coord Nc l a) * P)))
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : (∑ j : Fin 3, ∑ l : Fin 3,
      ‖pgLp (X j * K)‖ * ‖pgLp (X (ymK0Coord Nc l a) * P)‖) =
      (∑ j : Fin 3, ‖pgLp (X j * K)‖) * (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hcs3 : ∀ f : Fin 3 → ℝ, (∑ j : Fin 3, f j) ^ 2 ≤ 3 * ∑ j : Fin 3, f j ^ 2 := fun f => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := f)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using this
  have hsq1 : ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2 ≤
      (∑ j : Fin 3, ‖pgLp (X j * K)‖) ^ 2 *
        (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖) ^ 2 := by
    have hnn := norm_nonneg (pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P)))
    rw [← mul_pow]
    exact pow_le_pow_left₀ hnn (by rwa [hprod] at htri) 2
  have hb1 := hcs3 (fun j => ‖pgLp (X j * K)‖)
  have hb2 := hcs3 (fun l => ‖pgLp (X (ymK0Coord Nc l a) * P)‖)
  have hA0 : 0 ≤ ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2
      ≤ (∑ j : Fin 3, ‖pgLp (X j * K)‖) ^ 2 *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖) ^ 2 := hsq1
    _ ≤ (3 * ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (3 * ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) :=
        mul_le_mul hb1 hb2 (sq_nonneg _) (mul_nonneg (by norm_num) hA0)
    _ = 9 * ((∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2)) := by ring
    _ ≤ 36 * ((∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hA0 hB0)
    _ = 36 * (∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) := by ring

set_option maxHeartbeats 800000 in
-- Unifying `coreRepPoly (3 + 3 * Nc)` coercions across `crossForm` and `commForm` sums.
/-- **`book.tex` 1-Universe `P₁ = k = 0` constraint concentration reduction**:
for any gauge-field polynomial state `P_A` and any `ε > 0`, there is a core state `Ψ` on
`L²(ℝ³_k × ℝ^{3 Nc}_A)` normalized to `‖Ψ‖ = ‖pgLp P_A‖` whose `ymMomContModel` energy
encloses the `k = 0` Lüscher core energy within `[0, ε]`. -/
theorem ymMomCont_k0_concentration (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : polyGaussCore (d := 3 + 3 * Nc),
      ‖(Ψ : L2d (3 + 3 * Nc))‖ = ‖pgLp P‖ ∧
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ ≤
        quadForm (ymMomContModel Nc g fabc).innerHam Ψ ∧
      quadForm (ymMomContModel Nc g fabc).innerHam Ψ ≤
        quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ + ε := by
  let S : ℝ := ∑ i : Fin 3, ∑ a : Fin Nc, ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  let δ : ℝ := ε / (54 * (S + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨v, M, -, hvM⟩ := exists_position_small (ε := δ) hδ
  let K : MvPolynomial (Fin 3) ℂ := bigP (fun _ : Fin 3 => v) (fun _ : Fin 3 => M)
  have hKpos : 0 < ‖pgLp K‖ ^ 2 := norm_bigP_pos (fun _ => v) (fun _ => M)
  have hKnpos : 0 < ‖pgLp K‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h => by
      rw [← h, zero_pow two_ne_zero] at hKpos
      exact lt_irrefl _ hKpos
  let Kn : MvPolynomial (Fin 3) ℂ := ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • K
  have hKn_norm : ‖pgLp Kn‖ ^ 2 = 1 := by
    have hsm : pgLp Kn = ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • pgLp K := by
      simp only [Kn, ← pgMap_apply, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKnpos),
      mul_pow, inv_pow, inv_mul_cancel₀ (ne_of_gt hKpos)]
  have hKn_X : ∀ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ δ := by
    intro j
    have hbound : ‖pgLp ((((1 : ℝ)) : ℂ) • (X j * K) + (((0 : ℝ)) : ℂ) • pderiv j K)‖ ^ 2 ≤
        δ * ‖pgLp K‖ ^ 2 := by
      refine norm_op_bigP_le (d := 3) (fun _ => v) (fun _ => M) j 1 0 δ ?_
      rw [facS]
      exact hvM
    have hsimp : (((1 : ℝ)) : ℂ) • (X j * K) + (((0 : ℝ)) : ℂ) • pderiv j K = X j * K := by
      push_cast; module
    rw [hsimp] at hbound
    have hsm : pgLp (X j * Kn) = ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • pgLp (X j * K) := by
      simp only [Kn, mul_smul_comm, ← pgMap_apply, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKnpos),
      mul_pow, inv_pow]
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hKpos))
    simpa [mul_left_comm, ne_of_gt hKpos] using hmul
  let Ψp : MvPolynomial (Fin (3 + 3 * Nc)) ℂ := liftK Nc Kn * liftA Nc P
  have hkin : (∑ m : Fin (3 * Nc),
      ‖((coreRepPoly (3 + 3 * Nc)).op (momOp ((ymMomContModel Nc g fabc).momentum m))
        ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2) =
      ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : (ymMomContModel Nc g fabc).momentum m = finSumFinEquiv (Sum.inr m) := by
      change aCoord Nc (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 = _
      unfold aCoord
      rw [Equiv.apply_symm_apply]
    rw [hm, coreRepPoly_coe_op_pgLp]
    dsimp only [Ψp]
    rw [momOp_aCoord_lift, norm_pgLp_liftK_mul_liftA_sq, hKn_norm, one_mul]
  have hforms : (∑ r : Fin (3 * Nc + 3 * Nc),
        ‖((coreRepPoly (3 + 3 * Nc)).op (mulOp ((ymMomContModel Nc g fabc).form r))
          ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2) =
      (∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2) +
        ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) P)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (finSumFinEquiv (m := 3 * Nc) (n := 3 * Nc))
      (fun s => ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv s)) Ψp)‖ ^ 2)
      (fun r => ‖((coreRepPoly (3 + 3 * Nc)).op (mulOp ((ymMomContModel Nc g fabc).form r))
        ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2)
      (fun s => by dsimp only [ymMomContModel]; rw [coreRepPoly_coe_op_pgLp])]
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [← Fintype.sum_prod_type' (fun i a => ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2)]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q => ?_
      change ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv (Sum.inl q))) Ψp)‖ ^ 2 = _
      unfold formOf
      rw [Equiv.symm_apply_apply]
    · rw [← Fintype.sum_prod_type' (fun i a =>
        ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) P)‖ ^ 2)]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q => ?_
      change ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv (Sum.inr q))) Ψp)‖ ^ 2 = _
      unfold formOf
      rw [Equiv.symm_apply_apply, mulOp_apply]
      dsimp only
      rw [commForm_eq_liftA]
      have he : liftA Nc (ymK0CommForm Nc g fabc
            (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) * Ψp =
          liftK Nc Kn * liftA Nc (ymK0CommForm Nc g fabc
            (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 * P) := by
        simp only [Ψp, map_mul]; ring
      rw [he, norm_pgLp_liftK_mul_liftA_sq, hKn_norm, one_mul, ← mulOp_apply]
  have hQ_eq : quadForm (ymMomContModel Nc g fabc).innerHam ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ =
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2 := by
    have hL := model_quadForm_eq (ymMomContModel Nc g fabc) ⟨pgLp Ψp, pgLp_mem_core Ψp⟩
    have hK := ymK0_quadForm_eq Nc g fabc P
    linarith only [hL, hK, hkin, hforms]
  refine ⟨⟨pgLp Ψp, pgLp_mem_core Ψp⟩, ?_, ?_, ?_⟩
  · have hsq := norm_pgLp_liftK_mul_liftA_sq Nc Kn P
    rw [hKn_norm, one_mul] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [hQ_eq]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rw [hQ_eq]
    have hKsum : ∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ 3 * δ := by
      calc ∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ ∑ _j : Fin 3, δ :=
            Finset.sum_le_sum fun j _ => hKn_X j
        _ = 3 * δ := by simp
    have hbd : ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2 ≤
        108 * δ * S := by
      calc ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2
          ≤ ∑ i : Fin 3, ∑ a : Fin Nc,
              36 * (∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2) *
                (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
              crossForm_norm_sq_le Nc i a Kn P
        _ ≤ ∑ i : Fin 3, ∑ a : Fin Nc,
              36 * (3 * δ) * (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKsum (by norm_num))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = 108 * δ * S := by
            simp only [S, ← Finset.mul_sum]; ring
    have h54 : 54 * δ * S ≤ ε := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < S + 1 := by linarith
      calc 54 * (ε / (54 * (S + 1))) * S = ε * (S / (S + 1)) := by field_simp [ne_of_gt hpos]
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (by linarith) (le_of_lt hpos)) (le_of_lt hε)
        _ = ε := mul_one ε
    linarith

/-! ## 3. Semisimplicity of `suNGaugeAlgebra N hN` (`N ≥ 2`) -/

private def matUnitK (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

private lemma comm_matUnitK_of_sym_antisym {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (h : i < j)
    (hsym : M * suNGenRaw N (.sym i j h) = suNGenRaw N (.sym i j h) * M)
    (hanti : M * suNGenRaw N (.antisym i j h) = suNGenRaw N (.antisym i j h) * M) :
    M * matUnitK N i j = matUnitK N i j * M ∧ M * matUnitK N j i = matUnitK N j i * M := by
  have hS_eq : (2 : ℂ) • suNGenRaw N (.sym i j h) = matUnitK N i j + matUnitK N j i := by
    ext r s
    change (2 : ℂ) * ((1 / 2 : ℂ) *
        ((if r = i ∧ s = j then (1 : ℂ) else 0) + (if r = j ∧ s = i then 1 else 0))) =
      (if r = i ∧ s = j then 1 else 0) + (if r = j ∧ s = i then 1 else 0)
    ring
  have hA_eq : ((-2 : ℂ) * Complex.I) • suNGenRaw N (.antisym i j h) =
      matUnitK N j i - matUnitK N i j := by
    ext r s
    change ((-2 : ℂ) * Complex.I) * ((1 / 2 : ℂ) *
        ((-Complex.I) * (if r = i ∧ s = j then (1 : ℂ) else 0) +
          Complex.I * (if r = j ∧ s = i then 1 else 0))) =
      (if r = j ∧ s = i then 1 else 0) - (if r = i ∧ s = j then 1 else 0)
    linear_combination
      (if r = i ∧ s = j then (1 : ℂ) else 0) * Complex.I_mul_I -
      (if r = j ∧ s = i then (1 : ℂ) else 0) * Complex.I_mul_I
  have h1 : M * (matUnitK N i j + matUnitK N j i) = (matUnitK N i j + matUnitK N j i) * M := by
    rw [← hS_eq, mul_smul_comm, smul_mul_assoc, hsym]
  have h2 : M * (matUnitK N j i - matUnitK N i j) = (matUnitK N j i - matUnitK N i j) * M := by
    rw [← hA_eq, mul_smul_comm, smul_mul_assoc, hanti]
  constructor
  · have hsub : M * (matUnitK N i j + matUnitK N j i) - M * (matUnitK N j i - matUnitK N i j) =
        (matUnitK N i j + matUnitK N j i) * M - (matUnitK N j i - matUnitK N i j) * M :=
      congrArg₂ (· - ·) h1 h2
    have hhalf := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (1 / 2 : ℂ) • A) hsub
    dsimp only at hhalf
    rw [← mul_sub, ← mul_smul_comm, ← sub_mul, ← smul_mul_assoc] at hhalf
    have hmat : (1 / 2 : ℂ) • ((matUnitK N i j + matUnitK N j i) -
        (matUnitK N j i - matUnitK N i j)) = matUnitK N i j := by
      ext r s; simp; ring
    rwa [hmat] at hhalf
  · have hadd : M * (matUnitK N i j + matUnitK N j i) + M * (matUnitK N j i - matUnitK N i j) =
        (matUnitK N i j + matUnitK N j i) * M + (matUnitK N j i - matUnitK N i j) * M :=
      congrArg₂ (· + ·) h1 h2
    have hhalf := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (1 / 2 : ℂ) • A) hadd
    dsimp only at hhalf
    rw [← mul_add, ← mul_smul_comm, ← add_mul, ← smul_mul_assoc] at hhalf
    have hmat : (1 / 2 : ℂ) • ((matUnitK N i j + matUnitK N j i) +
        (matUnitK N j i - matUnitK N i j)) = matUnitK N j i := by
      ext r s; simp; ring
    rwa [hmat] at hhalf

/-- **Trivial center of `su(N)` (`N ≥ 2`)**: if `∑_b f_{abc} v_b = 0` for all `a, c`, then
`v = 0`. -/
theorem suNFabc_ad_injective (N : ℕ) (hN : 2 ≤ N) (v : Fin (N ^ 2 - 1) → ℝ)
    (hv : ∀ a c : Fin (N ^ 2 - 1), ∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b = 0) :
    v = 0 := by
  let M : Matrix (Fin N) (Fin N) ℂ := ∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) • suNGen N hN b
  have hcomm : ∀ c : Fin (N ^ 2 - 1), M * suNGen N hN c = suNGen N hN c * M := by
    intro c
    apply sub_eq_zero.mp
    have hsub : M * suNGen N hN c - suNGen N hN c * M =
        ∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          (suNGen N hN b * suNGen N hN c - suNGen N hN c * suNGen N hN b) := by
      simp only [M, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        ← Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    have hcl : ∀ b : Fin (N ^ 2 - 1),
        suNGen N hN b * suNGen N hN c - suNGen N hN c * suNGen N hN b =
          Complex.I • ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a :=
      fun b => suNGen_closes N hN b c
    simp_rw [hcl]
    have hpull : (∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          (Complex.I • ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a)) =
        Complex.I • ∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => smul_comm ((v b : ℝ) : ℂ) Complex.I _
    rw [hpull]
    have hswap : (∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a) =
        ∑ a : Fin (N ^ 2 - 1),
          ((∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b : ℝ) : ℂ) • suNGen N hN a := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcyc : suNFabc N hN b c a = suNFabc N hN a b c :=
        ((suNGaugeAlgebra N hN).cyclic a b c).symm
      rw [hcyc]; ring
    rw [hswap]
    have hz : ∀ a : Fin (N ^ 2 - 1),
        ((∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b : ℝ) : ℂ) • suNGen N hN a = 0 := by
      intro a; rw [hv a c]; simp
    rw [Finset.sum_eq_zero fun a _ => hz a, smul_zero]
  have hE : ∀ i j : Fin N, i ≠ j → M * matUnitK N i j = matUnitK N i j * M := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hs := hcomm ((sunIdxEquiv N (by omega)).symm (.sym i j hlt))
      have ha := hcomm ((sunIdxEquiv N (by omega)).symm (.antisym i j hlt))
      simp only [suNGen, Equiv.apply_symm_apply] at hs ha
      exact (comm_matUnitK_of_sym_antisym M i j hlt hs ha).1
    · have hs := hcomm ((sunIdxEquiv N (by omega)).symm (.sym j i hgt))
      have ha := hcomm ((sunIdxEquiv N (by omega)).symm (.antisym j i hgt))
      simp only [suNGen, Equiv.apply_symm_apply] at hs ha
      exact (comm_matUnitK_of_sym_antisym M j i hgt hs ha).2
  have hdiag : ∀ r s : Fin N, r ≠ s → M r s = 0 := by
    intro r s hrs
    have he2 := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A s s) (hE s r hrs.symm)
    simp only [Matrix.mul_apply, matUnitK, Matrix.of_apply, true_and] at he2
    have hL2 : (∑ k : Fin N, M s k * if k = s ∧ s = r then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hrs.symm]
    have hR2 : (∑ k : Fin N, (if k = r then (1 : ℂ) else 0) * M k s) = M r s := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have heq : (0 : ℂ) = M r s := by rwa [hL2, hR2] at he2
    exact heq.symm
  have hconst : ∀ i j : Fin N, M i i = M j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have he := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) (hE i j hij)
      simp only [Matrix.mul_apply, matUnitK, Matrix.of_apply, true_and, and_true] at he
      have hL : (∑ k : Fin N, M i k * if k = i then (1 : ℂ) else 0) = M i i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hR : (∑ k : Fin N, (if k = j then (1 : ℂ) else 0) * M k j) = M j j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rwa [hL, hR] at he
  let i0 : Fin N := ⟨0, by omega⟩
  have hMtr : M.trace = 0 := by
    simp only [M, Matrix.trace_sum, Matrix.trace_smul, suNGen_trace_zero, smul_zero,
      Finset.sum_const_zero]
  have hMtr2 : M.trace = (N : ℂ) * M i0 i0 := by
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ r : Fin N, M r r = ∑ _r : Fin N, M i0 i0 :=
          Finset.sum_congr rfl fun r _ => hconst r i0
      _ = (N : ℂ) * M i0 i0 := by simp
  have hM00 : M i0 i0 = 0 := by
    rw [hMtr2] at hMtr
    exact (mul_eq_zero.mp hMtr).resolve_left (by exact_mod_cast (by omega : N ≠ 0))
  have hM0 : M = 0 := by
    ext r s
    by_cases hrs : r = s
    · subst hrs; rw [hconst r i0, hM00]; rfl
    · rw [hdiag r s hrs]; rfl
  funext d
  have htrd : (suNGen N hN d * M).trace = 0 := by rw [hM0, mul_zero, Matrix.trace_zero]
  have htrd2 : (suNGen N hN d * M).trace = ((v d : ℝ) : ℂ) * (1 / 2 : ℂ) := by
    simp only [M, Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul]
    rw [Finset.sum_eq_single d]
    · rw [suNGen_traceOrthonormal N hN d d]; simp [smul_eq_mul]
    · intro b _ hb
      rw [suNGen_traceOrthonormal N hN d b, if_neg (Ne.symm hb)]; simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [htrd2] at htrd
  have hvdC : ((v d : ℝ) : ℂ) = 0 := (mul_eq_zero.mp htrd).resolve_right (by norm_num)
  exact Complex.ofReal_injective hvdC

/-- **Compact-sphere `ℓ¹` adjoint lower bound for arbitrary `SU(N)` (`N ≥ 2`)**. -/
theorem suNFabc_ad_l1_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ v : Fin (N ^ 2 - 1) → ℝ,
        κ * Real.sqrt (∑ b : Fin (N ^ 2 - 1), v b ^ 2) ≤
          ∑ a : Fin (N ^ 2 - 1), ∑ c : Fin (N ^ 2 - 1),
            |∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b| := by
  let Nc := N ^ 2 - 1
  have hNc_pos : 0 < Nc := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  let f : EuclideanSpace ℝ (Fin Nc) → ℝ := fun v =>
    ∑ a : Fin Nc, ∑ c : Fin Nc, |∑ b : Fin Nc, suNFabc N hN a b c * v b|
  have hcont : Continuous f := by
    refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun c _ => ?_
    refine continuous_abs.comp (continuous_finset_sum _ fun b _ => ?_)
    exact continuous_const.mul ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin Nc)) 1).Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin Nc) := WithLp.toLp 2 (fun b => if b.val = 0 then (1 : ℝ) else 0)
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hs : (∑ b : Fin Nc, ‖e0 b‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hNc_pos⟩]
      · simp [e0]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [e0, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hs, Real.sqrt_one]
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin Nc)) 1).exists_isMinOn hS_ne hcont.continuousOn
  have hv₀_pos : 0 < f v₀ := by
    have hnn : 0 ≤ f v₀ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_contra hle
    have h0 : f v₀ = 0 := le_antisymm (not_lt.mp hle) hnn
    have hall : ∀ a c : Fin Nc, ∑ b : Fin Nc, suNFabc N hN a b c * v₀ b = 0 := by
      intro a c
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp h0 a (Finset.mem_univ a)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
        h1 c (Finset.mem_univ c)
      exact abs_eq_zero.mp h2
    have hv0 : (v₀ : Fin Nc → ℝ) = 0 := suNFabc_ad_injective N hN v₀ hall
    have hnorm1 : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hnorm0 : ‖v₀‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [show ∀ b, v₀ b = 0 from fun b => congrFun hv0 b]
    linarith
  refine ⟨f v₀, hv₀_pos, fun v => ?_⟩
  let u : EuclideanSpace ℝ (Fin Nc) := WithLp.toLp 2 v
  have hnorm_u : ‖u‖ = Real.sqrt (∑ b : Fin Nc, v b ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    simp [u, sq_abs]
  by_cases hu : ‖u‖ = 0
  · rw [← hnorm_u, hu, mul_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    let w : EuclideanSpace ℝ (Fin Nc) := ‖u‖⁻¹ • u
    have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin Nc)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hu]
    have hmin : f v₀ ≤ f w := hv₀_min hw_mem
    have hhom : f w = ‖u‖⁻¹ * f u := by
      simp only [f, w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : (∑ b : Fin Nc, suNFabc N hN a b c * (‖u‖⁻¹ • u) b) =
          ‖u‖⁻¹ * ∑ b : Fin Nc, suNFabc N hN a b c * u b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        change suNFabc N hN a b c * (‖u‖⁻¹ * u b) = _
        ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hhom] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt hpos)
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, mul_comm] at hmul
    simpa only [hnorm_u, f, u, WithLp.ofLp_toLp] using hmul

/-! ## 4. Simon's confining `‖A‖₂` operator lower bound for arbitrary `SU(N)` (`N ≥ 2`, `g ≠ 0`) -/

private lemma ymK0CommForm_cyclic_split (Nc : ℕ) (g : ℝ) (G : GaugeAlgebra Nc)
    (j : Fin 3) (a c : Fin Nc) :
    let l : Fin 3 := j + 1
    let i : Fin 3 := j + 2
    let L : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ((g * G.f a b c : ℝ) : ℂ) • X (ymK0Coord Nc j b)
    let R : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ∑ c' ∈ Finset.univ.erase c,
        ((g * G.f a b c' : ℝ) : ℂ) • (X (ymK0Coord Nc j b) * X (ymK0Coord Nc l c'))
    ymK0CommForm Nc g G.f i a = L * X (ymK0Coord Nc l c) + R ∧
      RealCoeff L ∧ RealCoeff R ∧
      pderiv (ymK0Coord Nc l c) L = 0 ∧ pderiv (ymK0Coord Nc l c) R = 0 := by
  intro l i L R
  have hlevi_sum : ∀ F : Fin 3 → Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ,
      (∑ j' : Fin 3, ∑ l' : Fin 3, ((levi i j' l' : ℝ) : ℂ) • F j' l') = F j l - F l j := by
    intro F
    have hadd : (j = 0 ∧ j + 1 = 1 ∧ j + 2 = 2) ∨ (j = 1 ∧ j + 1 = 2 ∧ j + 2 = 0) ∨
        (j = 2 ∧ j + 1 = 0 ∧ j + 2 = 1) := by revert j; decide
    rcases hadd with ⟨rfl, hl, hi⟩ | ⟨rfl, hl, hi⟩ | ⟨rfl, hl, hi⟩ <;>
      (dsimp only [l, i]; rw [hl, hi]; simp only [Fin.sum_univ_three, levi]; norm_num;
        simp [sub_eq_add_neg]; try abel)
  have hswap : (∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((G.f a b c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c'))) -
      (∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((G.f a b c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc l b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc j c'))) =
      ∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((2 * G.f a b c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c')) := by
    have hr : (∑ x : Fin Nc, ∑ y : Fin Nc,
          ((G.f a x y : ℝ) : ℂ) •
            ((X (ymK0Coord Nc l x) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc j y))) =
        ∑ b : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a c' b : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_comm (X (ymK0Coord Nc l c'))]
    rw [hr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hant : G.f a b c' - G.f a c' b = 2 * G.f a b c' := by
      have h1 := G.cyclic a c' b
      have h2 := G.antisymm c' b a
      have h3 := G.cyclic a b c'
      linarith
    rw [← sub_smul]; congr 1; exact_mod_cast hant
  have hform : ymK0CommForm Nc g G.f i a =
      ∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((g * G.f a b c' : ℝ) : ℂ) • (X (ymK0Coord Nc j b) * X (ymK0Coord Nc l c')) := by
    unfold ymK0CommForm
    rw [hlevi_sum, hswap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_smul]; congr 1; push_cast; ring
  have hdec : ymK0CommForm Nc g G.f i a = L * X (ymK0Coord Nc l c) + R := by
    rw [hform]
    have hsplit : ∀ b : Fin Nc,
        (∑ c' : Fin Nc,
          ((g * G.f a b c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c'))) =
        ((g * G.f a b c : ℝ) : ℂ) •
            (X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c) +
          ∑ c' ∈ Finset.univ.erase c,
            ((g * G.f a b c' : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c')) := by
      intro b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      congr 1; simp [smul_mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    simp [L, Finset.sum_mul]
  have hLreal : RealCoeff L :=
    RealCoeff.sum (s := Finset.univ) fun b _ => RealCoeff.smul (realCoeff_X _)
  have hRreal : RealCoeff R :=
    RealCoeff.sum (s := Finset.univ) fun b _ => RealCoeff.sum (s := Finset.univ.erase c) fun c' _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))
  have hjl : j ≠ l := by fin_cases j <;> decide
  have hLl : pderiv (ymK0Coord Nc l c) L = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ymK0Coord Nc j b ≠ ymK0Coord Nc l c := by
      intro he; exact hjl (Prod.mk.inj (finProdFinEquiv.injective he)).1
    simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hne]
  have hRl : pderiv (ymK0Coord Nc l c) R = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun c' hc' => ?_
    have hne1 : ymK0Coord Nc j b ≠ ymK0Coord Nc l c := by
      intro he; exact hjl (Prod.mk.inj (finProdFinEquiv.injective he)).1
    have hne2 : ymK0Coord Nc l c' ≠ ymK0Coord Nc l c := by
      intro he
      exact (Finset.mem_erase.mp hc').1 (Prod.mk.inj (finProdFinEquiv.injective he)).2
    simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
  exact ⟨hdec, hLreal, hRreal, hLl, hRl⟩

private lemma linear_slice_osc_bound_dim {d : ℕ} (hd : 0 < d) (l : Fin d)
    {L R B : MvPolynomial (Fin d) ℂ}
    (hdecomp : B = L * X l + R)
    (hL_real : RealCoeff L) (hR_real : RealCoeff R)
    (hL_l : pderiv l L = 0) (hR_l : pderiv l R = 0)
    (p : MvPolynomial (Fin d) ℂ) :
    (1 / 2 : ℝ) * ∫ x : Vd d, |(evalR L x).re| * ‖pgFun p x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖pgLp (momOp l p)‖ ^ 2 + (1 / 2 : ℝ) * ‖pgLp (mulOp B p)‖ ^ 2 := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n => exact linear_slice_osc_bound l hdecomp hL_real hR_real hL_l hR_l p

/-- **Simon's confining `‖A‖₂` operator lower bound for arbitrary `SU(N)` (`N ≥ 2`, `g ≠ 0`)**
on the `k = 0` Lüscher / 1-Universe center-of-mass core `L²(ℝ^{3 (N² - 1)})`. -/
theorem suN_ymK0_confining_bound (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : MvPolynomial (Fin (3 * (N ^ 2 - 1))) ℂ,
        c₁ * (∑ m : Fin (3 * (N ^ 2 - 1)), ‖pgLp (momOp m p)‖ ^ 2) +
          c₂ * ∫ x : Vd (3 * (N ^ 2 - 1)), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
            quadForm (ymK0Model (N ^ 2 - 1) g (suNFabc N hN)).innerHam
              ⟨pgLp p, pgLp_mem_core p⟩ := by
  let Nc := N ^ 2 - 1
  let G := suNGaugeAlgebra N hN
  have hNc_pos : 0 < Nc := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  obtain ⟨κ, hκ_pos, hκ⟩ := suNFabc_ad_l1_lower_bound N hN
  refine ⟨1 / 4, |g| * κ / (4 * (Nc : ℝ)), by norm_num, by positivity, fun p => ?_⟩
  let Q := quadForm (ymK0Model Nc g (suNFabc N hN)).innerHam ⟨pgLp p, pgLp_mem_core p⟩
  have hkin_le : (1 / 2 : ℝ) * ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2 ≤ Q := by
    rw [show Q = _ from ymK0_quadForm_eq Nc g (suNFabc N hN) p]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Slice inequality summed over `(j, a, c)`.
  have hslice : ∀ (j : Fin 3) (a c : Fin Nc),
      (|g| / 2) * ∫ x : Vd (3 * Nc),
          |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖pgLp (mulOp (ymK0CommForm Nc g G.f (j + 2) a) p)‖ ^ 2 := by
    intro j a c
    have ⟨hdec, hLr, hRr, hLl, hRl⟩ := ymK0CommForm_cyclic_split Nc g G j a c
    let L : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ((g * G.f a b c : ℝ) : ℂ) • X (ymK0Coord Nc j b)
    have hosc := linear_slice_osc_bound_dim (by omega : 0 < 3 * Nc) (ymK0Coord Nc (j + 1) c)
      hdec hLr hRr hLl hRl p
    have hLev : ∀ x : Vd (3 * Nc),
        |(evalR L x).re| = |g| * |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| := by
      intro x
      have hev : (evalR L x).re = g * ∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) := by
        simp only [L, evalR, map_sum, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        have hcast : (∑ b : Fin Nc, ((g * G.f a b c : ℝ) : ℂ) * ((x (ymK0Coord Nc j b) : ℝ) : ℂ)) =
            ((g * ∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hcast, Complex.ofReal_re]
      rw [hev, abs_mul]
    have hlhs : (1 / 2 : ℝ) * ∫ x : Vd (3 * Nc), |(evalR L x).re| * ‖pgFun p x‖ ^ 2 =
        (|g| / 2) * ∫ x : Vd (3 * Nc),
          |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 := by
      simp_rw [hLev, mul_assoc, integral_const_mul]; ring
    linarith
  -- Integrability of each summand on the LHS.
  have hint_term : ∀ (j : Fin 3) (a c : Fin Nc),
      Integrable (fun x : Vd (3 * Nc) =>
        |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) := by
    intro j a c
    let L : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ((G.f a b c : ℝ) : ℂ) • X (ymK0Coord Nc j b)
    have hcont : Continuous (fun x : Vd (3 * Nc) =>
        |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) :=
      (continuous_abs.comp (continuous_finset_sum _ fun b _ =>
        continuous_const.mul
          ((continuous_apply (ymK0Coord Nc j b)).comp (PiLp.continuous_ofLp 2 _)))).mul
        ((continuous_pgFun p).norm.pow 2)
    refine ((integrable_pgFun_sq' p).add (integrable_pgFun_sq' (L * p))).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hLev : ‖pgFun (L * p) x‖ ^ 2 =
        (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)) ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hev : evalR L x = ((∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) : ℝ) : ℂ) := by
        simp only [L, evalR, map_sum, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        push_cast; rfl
      have hpt : pgFun (L * p) x =
          ((∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) : ℝ) : ℂ) * pgFun p x := by
        simp only [pgFun, map_mul]
        rw [show MvPolynomial.eval (fun r => ((x r : ℝ) : ℂ)) L = evalR L x from rfl, hev]
        ring
      rw [hpt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), hLev]
    have hab : |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| ≤
        1 + (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)) ^ 2 := by
      have : |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| ^ 2 =
          (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| - 1),
        abs_nonneg (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b))]
    nlinarith [sq_nonneg ‖pgFun p x‖]
  have hint_norm : Integrable (fun x : Vd (3 * Nc) => ‖x‖ * ‖pgFun p x‖ ^ 2) := by
    have hcont : Continuous (fun x : Vd (3 * Nc) => ‖x‖ * ‖pgFun p x‖ ^ 2) :=
      continuous_norm.mul ((continuous_pgFun p).norm.pow 2)
    refine ((integrable_pgFun_sq' p).add
      (integrable_finset_sum (Finset.univ : Finset (Fin (3 * Nc)))
        fun m _ => integrable_pgFun_sq' (X m * p))).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (sq_nonneg _))]
    have hsum_x : ∑ m : Fin (3 * Nc), ‖pgFun (X m * p) x‖ ^ 2 = ‖x‖ ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hm : ∀ m : Fin (3 * Nc), ‖pgFun (X m * p) x‖ ^ 2 = x m ^ 2 * ‖pgFun p x‖ ^ 2 := by
        intro m
        simp only [pgFun, map_mul, MvPolynomial.eval_X, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hm, ← Finset.sum_mul]
      congr 1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun m _ => by simp [sq_abs]
    rw [hsum_x]
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x, sq_nonneg ‖pgFun p x‖]
  have hsum_ineq :
      (|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ (Nc : ℝ) * Q := by
    have hpt : ∀ x : Vd (3 * Nc),
        κ * ‖x‖ ≤ ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
          |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| := by
      intro x
      have hnorm_le : ‖x‖ ≤ ∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) := by
        have hsq : ‖x‖ ^ 2 = ∑ j : Fin 3, ∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rw [← Fintype.sum_prod_type' (fun j b => x (ymK0Coord Nc j b) ^ 2)]
          refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun m => ?_
          rw [Real.norm_eq_abs, sq_abs]
          unfold ymK0Coord
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        have hnn : 0 ≤ ∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) :=
          Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        have hsq_le : ‖x‖ ^ 2 ≤
            (∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2)) ^ 2 := by
          rw [hsq, Fin.sum_univ_three, Fin.sum_univ_three]
          have hr : ∀ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) ^ 2 =
              ∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2 := fun j =>
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have ha := Real.sqrt_nonneg (∑ b : Fin Nc, x (ymK0Coord Nc 0 b) ^ 2)
          have hb := Real.sqrt_nonneg (∑ b : Fin Nc, x (ymK0Coord Nc 1 b) ^ 2)
          have hc := Real.sqrt_nonneg (∑ b : Fin Nc, x (ymK0Coord Nc 2 b) ^ 2)
          nlinarith [hr 0, hr 1, hr 2]
        exact le_of_sq_le_sq hsq_le hnn
      calc κ * ‖x‖ ≤ κ * ∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hκ_pos)
        _ = ∑ j : Fin 3, κ * Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
              |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| :=
            Finset.sum_le_sum fun j _ => hκ (fun b => x (ymK0Coord Nc j b))
    have hL : (|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
        (|g| / 2) * ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
          ∫ x : Vd (3 * Nc),
            |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 := by
      rw [show (|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 =
          (|g| / 2) * ∫ x : Vd (3 * Nc), (κ * ‖x‖) * ‖pgFun p x‖ ^ 2 by
        simp_rw [mul_assoc, integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum_eq :
          (∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
            ∫ x : Vd (3 * Nc), |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) =
          ∫ x : Vd (3 * Nc), (∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
            |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) := by
        rw [integral_finset_sum _ fun j _ =>
          integrable_finset_sum _ fun a _ =>
            integrable_finset_sum _ fun c _ => hint_term j a c]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun a _ =>
          integrable_finset_sum _ fun c _ => hint_term j a c]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finset_sum _ fun c _ => hint_term j a c]
      rw [hsum_eq]
      refine integral_mono (by simpa [mul_assoc] using hint_norm.const_mul κ)
        (integrable_finset_sum _ fun j _ =>
          integrable_finset_sum _ fun a _ =>
            integrable_finset_sum _ fun c _ => hint_term j a c) ?_
      intro x
      dsimp only
      simp only [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)
    have hR : (|g| / 2) * ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
          ∫ x : Vd (3 * Nc), |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 ≤
        (Nc : ℝ) * Q := by
      calc (|g| / 2) * ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
            ∫ x : Vd (3 * Nc), |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2
          = ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
              (|g| / 2) * ∫ x : Vd (3 * Nc),
                |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
              ((1 / 2 : ℝ) * ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2 +
                (1 / 2 : ℝ) * ‖pgLp (mulOp (ymK0CommForm Nc g G.f (j + 2) a) p)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun c _ => hslice j a c
        _ = (Nc : ℝ) * Q := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            have h1 : (∑ j : Fin 3, ∑ c : Fin Nc, ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2) =
                ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2 := by
              rw [← Fintype.sum_prod_type' (fun j c =>
                ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2)]
              let e : Fin 3 × Fin Nc ≃ Fin (3 * Nc) :=
                (Equiv.prodCongr (Equiv.addRight (1 : Fin 3)) (Equiv.refl _)).trans finProdFinEquiv
              exact Fintype.sum_equiv e _ _ fun ⟨j, c⟩ => rfl
            have h2 : (∑ j : Fin 3, ∑ a : Fin Nc,
                  ‖pgLp (mulOp (ymK0CommForm Nc g G.f (j + 2) a) p)‖ ^ 2) =
                ∑ i : Fin 3, ∑ a : Fin Nc,
                  ‖pgLp (mulOp (ymK0CommForm Nc g G.f i a) p)‖ ^ 2 := by
              exact Fintype.sum_equiv (Equiv.addRight (2 : Fin 3)) _ _ fun j => rfl
            have hG : G.f = suNFabc N hN := rfl
            rw [h1, h2, hG]
            rw [show Q = _ from ymK0_quadForm_eq Nc g (suNFabc N hN) p]
            ring
    exact le_trans hL hR
  have hdiv : (|g| * κ / (2 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ Q := by
    have hpos : (0 : ℝ) < (Nc : ℝ) := by exact_mod_cast hNc_pos
    have h := mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.mpr (le_of_lt hpos))
    have hL_eq : (Nc : ℝ)⁻¹ * ((|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2) =
        (|g| * κ / (2 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 := by
      field_simp [ne_of_gt hpos]
    have hR_eq : (Nc : ℝ)⁻¹ * ((Nc : ℝ) * Q) = Q := by field_simp [ne_of_gt hpos]
    rwa [hL_eq, hR_eq] at h
  change (1 / 4 : ℝ) * ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2 +
      (|g| * κ / (4 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ Q
  have hhalf_eq : (|g| * κ / (4 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 =
      (1 / 2 : ℝ) * ((|g| * κ / (2 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2) := by
    ring
  rw [hhalf_eq]
  linarith

/-! ## 5. Unconditional positive `k = 0` inner form gap (from `k → 0` concentration) -/

/-- **Unconditional positive `k = 0` inner form gap** on the `k = 0` Lüscher core
`L²(ℝ^{3 Nc}_A)`: the concentration enclosure of `ymMomCont_k0_concentration` transfers
the positive gap of `ymMomContModel` down to `ymK0Model`.  For every core state the
`k = 0` energy dominates `ymMomContGap` times its squared norm. -/
theorem ymK0_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 3 * Nc)) :
    ymMomContGap g fabc a b c * ‖(ψ : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0Model Nc g fabc).innerHam ψ := by
  let p := (coreRepPoly (3 * Nc)).equiv.symm ψ
  have hp : (ψ : L2d (3 * Nc)) = pgLp p := by
    simpa [p] using (coreRepPoly (3 * Nc)).coe_symm ψ
  have heq : (⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) = ψ :=
    Subtype.ext hp.symm
  by_contra hlt
  push_neg at hlt
  let δ : ℝ := ymMomContGap g fabc a b c * ‖(ψ : L2d (3 * Nc))‖ ^ 2 -
    quadForm (ymK0Model Nc g fabc).innerHam ψ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : (0 : ℝ) < δ / 2 := by positivity
  obtain ⟨Ψ, hnorm, -, hhi⟩ := ymMomCont_k0_concentration Nc g fabc p hε
  have hgap := ymMomCont_inner_gap Nc hg fabc hfabc Ψ
  rw [hnorm, ← hp] at hgap
  rw [heq] at hhi
  linarith

/-- **Unconditional positive `k = 0` inner form gap for arbitrary `SU(N)`** (`N ≥ 2`,
`g ≠ 0`) on `L²(ℝ^{3 (N² - 1)}_A)`. -/
theorem suN_ymK0_inner_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ ψ : polyGaussCore (d := 3 * (N ^ 2 - 1)),
        ymMomContGap g G.f a b c * ‖ψ.1‖ ^ 2 ≤
          quadForm (ymK0Model (N ^ 2 - 1) g G.f).innerHam ψ := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun ψ => ymK0_inner_gap (N ^ 2 - 1) hg G.f hne' ψ⟩

private noncomputable def ymK0Factor {d k r : ℕ} (M : Model d k r) :
    Fin k ⊕ Fin r → polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  Sum.elim (fun i => polyGaussCore.subtype.comp ((coreRepPoly d).op (momOp (M.momentum i))))
    (fun j => polyGaussCore.subtype.comp ((coreRepPoly d).op (mulOp (M.form j))))

private theorem ymK0Inner_pair {d k r : ℕ} (M : Model d k r)
    (x y : polyGaussCore (d := d)) :
    inner ℂ (x : L2d d) (Model.innerHam M y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (ymK0Factor M i x) (ymK0Factor M i y) := by
  rw [Model.innerHam, YangMillsNonAbelianEsa.weylPoly, weylOp_apply, inner_smul_right,
    inner_add_right, inner_sum, inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin k) := (coreRepPoly d).symmetricOn_op
    (momOp_polySym (M.momentum i)) x ((coreRepPoly d).op (momOp (M.momentum i)) y)
  have hf (j : Fin r) := (coreRepPoly d).symmetricOn_op
    (mulOp_polySym (M.real_form j)) x ((coreRepPoly d).op (mulOp (M.form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [ymK0Factor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    Submodule.subtype_apply, hpi, hf, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

set_option maxHeartbeats 800000 in
-- Unifying the `(3 * Nc)` factor sum over `Fin ⊕ Fin` needs extra heartbeats.
private lemma ymK0_factor_norm (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 3 * Nc)) :
    2 * ymMomContGap g fabc a b c * ‖(ψ : L2d (3 * Nc))‖ ^ 2 ≤
      ∑ i, ‖ymK0Factor (ymK0Model Nc g fabc) i ψ‖ ^ 2 := by
  have hgap := ymK0_inner_gap Nc hg fabc hfabc ψ
  have hpair := ymK0Inner_pair (ymK0Model Nc g fabc) ψ ψ
  have hre : quadForm (ymK0Model Nc g fabc).innerHam ψ =
      (1 / 2 : ℝ) * ∑ i, ‖ymK0Factor (ymK0Model Nc g fabc) i ψ‖ ^ 2 := by
    unfold quadForm
    rw [hpair, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hre] at hgap
  linarith

/-- **Unconditional `k = 0` outer bosonic Fock gap above `Ω_out`** on
`L²(ℝ^{3 Nc}_A)`. -/
theorem ymK0_outer_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore)
    (hx0 : (x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc))) 0 = 0) :
    ymMomContGap g fabc a b c *
        ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc)))‖ ^ 2 ≤
      quadForm (ymK0Model Nc g fabc).outerHam x :=
  Model.outer_gap_of_sector_gap (ymK0Model Nc g fabc)
    (ymMomContGap_pos hg hfabc).le
    (Model.sector_gap (ymK0Model Nc g fabc)
      (ymK0_factor_norm Nc hg fabc hfabc)) x hx0

/-- **Unconditional `k = 0` outer form bound off the vacuum sector**. -/
theorem ymK0_outer_gap_sub (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore) :
    ymMomContGap g fabc a b c *
        (‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc)))‖ ^ 2 -
          ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc))) 0‖ ^ 2) ≤
      quadForm (ymK0Model Nc g fabc).outerHam x :=
  Model.outer_gap_of_sector_gap_sub (ymK0Model Nc g fabc)
    (ymMomContGap_pos hg hfabc).le
    (Model.sector_gap (ymK0Model Nc g fabc)
      (ymK0_factor_norm Nc hg fabc hfabc)) x

/-- **Arbitrary-`SU(N)` `k = 0` outer nested-Fock gap above `Ω_out`** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_outer_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : FockStatistics.hbosonicFockDom (L2dSpace (3 * (N ^ 2 - 1))) polyGaussCore,
        (x : FockStatistics.hbosonicFock (L2dSpace (3 * (N ^ 2 - 1)))) 0 = 0 →
        ymMomContGap g G.f a b c *
            ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * (N ^ 2 - 1))))‖ ^ 2 ≤
          quadForm (ymK0Model (N ^ 2 - 1) g G.f).outerHam x := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x hx0 => ymK0_outer_gap (N ^ 2 - 1) hg G.f hne' x hx0⟩

private theorem ymK0_floor_on_closure {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (hd : Dense (D : Set F))
    (hs : SymmetricOn D T) (m : ℝ)
    (hm : ∀ ψ : D, m * ‖(ψ : F)‖ ^ 2 ≤ (inner ℂ (ψ : F) (T ψ)).re) (x : clDom T) :
    m * ‖(x : F)‖ ^ 2 ≤ (inner ℂ (x : F) (clExt T hd hs x)).re := by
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

/-- **The continuous-momentum form gap passes to the closed `k = 0` operator domain.** -/
theorem ymK0_closure_floor (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric) x :=
  ymK0_floor_on_closure (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
    (ymK0Model Nc g fabc).symmetric (ymMomContGap g fabc a b c)
    (fun ψ => by simpa [quadForm] using ymK0_inner_gap Nc hg fabc hfabc ψ) x

/-- **Closed-domain `k = 0` floor for arbitrary `SU(N)`** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_closure_floor (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0Model (N ^ 2 - 1) g G.f).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * (N ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (clExt (ymK0Model (N ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (N ^ 2 - 1) g G.f).symmetric) x := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x => ymK0_closure_floor (N ^ 2 - 1) hg G.f hne' x⟩

/-! ## 5b. Closed-operator spectral consequences (`norm gap`, `no low eigenvalues`) -/

set_option maxHeartbeats 800000 in
-- Unfolding `ymK0Model` inside the `clExt` norm estimate uses extra heartbeats.
/-- **The `k = 0` closure floor in norm form**: the closed operator satisfies
`μ ‖x‖ ≤ ‖A x‖` on its whole domain. -/
theorem ymK0_closure_norm_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ≤
      ‖clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x‖ := by
  have hbound : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      ‖(x : L2d (3 * Nc))‖ * ‖clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x‖ := by
    refine le_trans (ymK0_closure_floor Nc hg fabc hfabc x) ?_
    calc quadForm (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
          (ymK0Model Nc g fabc).symmetric) x
        = ((inner ℂ (x : L2d (3 * Nc))
            (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
              (ymK0Model Nc g fabc).symmetric x)).re : ℝ) := rfl
      _ ≤ ‖inner ℂ (x : L2d (3 * Nc))
            (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
              (ymK0Model Nc g fabc).symmetric x)‖ := Complex.re_le_norm _
      _ ≤ ‖(x : L2d (3 * Nc))‖ * ‖clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
            (ymK0Model Nc g fabc).symmetric x‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (x : L2d (3 * Nc))) with hzero | hpos
  · rw [← hzero]
    simp
  · have h2 : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 =
        ‖(x : L2d (3 * Nc))‖ * (ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖) := by
      ring
    rw [h2] at hbound
    exact le_of_mul_le_mul_left hbound hpos

/-- **The closed `k = 0` operator has no zero-energy state.** -/
theorem ymK0_clExt_eq_zero_iff (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) :
    clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hgap := ymK0_closure_norm_gap Nc hg fabc hfabc x
    rw [hx, norm_zero] at hgap
    have hnorm : ‖(x : L2d (3 * Nc))‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(x : L2d (3 * Nc))‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ :=
        mul_pos (ymMomContGap_pos hg hfabc) hpos
      linarith
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · intro hx
    rw [hx, map_zero]

/-- **No `k = 0` eigenvalues below the gap.** -/
theorem ymK0_no_low_eigenvalues (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) (z : ℂ)
    (hz : ‖z‖ < ymMomContGap g fabc a b c)
    (hx : clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x = z • (x : L2d (3 * Nc))) :
    x = 0 := by
  have hgap := ymK0_closure_norm_gap Nc hg fabc hfabc x
  rw [hx, norm_smul] at hgap
  by_contra hne
  have hpos : 0 < ‖(x : L2d (3 * Nc))‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero =>
      hne (Subtype.ext (norm_eq_zero.mp hzero)))
  have hle : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ≤
      ‖z‖ * ‖(x : L2d (3 * Nc))‖ := hgap
  have : ymMomContGap g fabc a b c ≤ ‖z‖ := le_of_mul_le_mul_right hle hpos
  linarith

/-- **Arbitrary-`SU(N)` closed-domain norm gap** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_closure_norm_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0Model (N ^ 2 - 1) g G.f).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * (N ^ 2 - 1)))‖ ≤
          ‖clExt (ymK0Model (N ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (N ^ 2 - 1) g G.f).symmetric x‖ := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x => ymK0_closure_norm_gap (N ^ 2 - 1) hg G.f hne' x⟩

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the low-eigenvalue statement uses extra heartbeats.
/-- **Arbitrary-`SU(N)` exclusion of low eigenvalues of the closed `k = 0` operator.** -/
theorem suN_ymK0_no_low_eigenvalues (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ (x : clDom (ymK0Model (N ^ 2 - 1) g G.f).innerHam) (z : ℂ),
        ‖z‖ < ymMomContGap g G.f a b c →
        clExt (ymK0Model (N ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (N ^ 2 - 1) g G.f).symmetric x = z • (x : L2d (3 * (N ^ 2 - 1))) →
          x = 0 := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x z hz hx => ymK0_no_low_eigenvalues (N ^ 2 - 1) hg G.f hne' x z hz hx⟩

/-! ## 5c. Friedrichs self-adjoint realization of the `k = 0` core -/

/-- Positive symmetric operator of `ymK0Model Nc g fabc` on `L²(ℝ^{3 Nc}_A)`. -/
def ymK0PosSymOp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    PosSymOp (L2d (3 * Nc)) where
  dom := polyGaussCore (d := 3 * Nc)
  op := (ymK0Model Nc g fabc).innerHam
  sym := ymK0_inner_symmetric Nc g fabc
  pos := ymK0_inner_nonneg Nc g fabc

/-- The Gauss–polynomial core is dense for the `k = 0` positive operator. -/
theorem ymK0PosSymOp_dense (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Dense ((ymK0PosSymOp Nc g fabc).dom : Set (L2d (3 * Nc))) := by
  simpa [ymK0PosSymOp] using polyGaussCore_dense (d := 3 * Nc)

/-- The bundled Friedrichs self-adjoint realization of `ymK0Model Nc g fabc`. -/
def ymK0InnerFriedrichsUSA (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    UnboundedSelfAdjoint (L2d (3 * Nc)) :=
  friedrichsUSA (Hs := L2dSpace (3 * Nc)) (ymK0PosSymOp Nc g fabc)
    (ymK0PosSymOp_dense Nc g fabc)

private lemma ymK0PosSymOp_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (x : (ymK0PosSymOp Nc g fabc).dom) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0PosSymOp Nc g fabc).op x := by
  have h := ymK0_inner_gap Nc hg fabc hfabc x
  simpa [ymK0PosSymOp] using h

/-- **The `k = 0` form-completion norm bound** from the inner gap. -/
theorem ymK0_formSpace_norm_bound (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (k : FormSpace (ymK0PosSymOp Nc g fabc)) :
    (1 + ymMomContGap g fabc a b c) *
        ‖formExt (ymK0PosSymOp Nc g fabc) k‖ ^ 2 ≤ ‖k‖ ^ 2 :=
  formSpace_norm_bound (ymK0PosSymOp Nc g fabc)
    (ymK0PosSymOp_inner_gap Nc hg fabc hfabc) k

set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs extension inside `form_gap` uses extra heartbeats.
/-- **The Friedrichs realization of the `k = 0` core inherits the inner gap.** -/
theorem ymK0_friedrichs_form_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ymMomContGap g fabc a b c * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
  intro y
  have hgap' : ∀ x : (ymK0PosSymOp Nc g fabc).dom,
      ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0PosSymOp Nc g fabc).op x :=
    ymK0PosSymOp_inner_gap Nc hg fabc hfabc
  have hinj : Function.Injective
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc) :
        (L2d (3 * Nc)) →ₗ[ℂ] (L2d (3 * Nc))) :=
    friedrichsResolvent_injective (ymK0PosSymOp Nc g fabc)
      (ymK0PosSymOp_dense Nc g fabc)
  have hy : (y : L2d (3 * Nc)) ∈ LinearMap.range
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc) :
        (L2d (3 * Nc)) →ₗ[ℂ] (L2d (3 * Nc))) := by
    simpa only [ymK0InnerFriedrichsUSA, friedrichsUSA_domain,
      friedrichsDomain] using y.2
  have hbound := friedrichs_quadForm_lower_bound (ymK0PosSymOp Nc g fabc) hinj hgap'
    ⟨(y : L2d (3 * Nc)), hy⟩
  simpa only [ymK0InnerFriedrichsUSA, friedrichsUSA_op, friedrichsUSA_domain,
    friedrichsOp, ymK0PosSymOp] using hbound

private theorem coercive_of_form_gap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {dom : Submodule ℂ F} (op : dom →ₗ[ℂ] F) {mu lam : ℝ}
    (hfloor : ∀ y : dom, mu * ‖(y : F)‖ ^ 2 ≤ quadForm op y)
    (hlam : lam < mu) :
    ∀ y : dom, (mu - lam) * ‖(y : F)‖ ≤ ‖op y - (lam : ℂ) • (y : F)‖ := by
  intro y
  have hpos : 0 < mu - lam := sub_pos.mpr hlam
  have hfloor' := hfloor y
  have hquad : quadForm op y = (⟪(y : F), op y⟫_ℂ).re := rfl
  rw [hquad] at hfloor'
  have hre_sub : (mu - lam) * ‖(y : F)‖ ^ 2 ≤
      (⟪(y : F), op y - (lam : ℂ) • (y : F)⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (⟪(y : F), (y : F)⟫_ℂ).re =
        ‖(y : F)‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith
  have hcs : (⟪(y : F), op y - (lam : ℂ) • (y : F)⟫_ℂ).re ≤
      ‖(y : F)‖ * ‖op y - (lam : ℂ) • (y : F)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy0 : ‖(y : F)‖ = 0
  · simp [hy0]
  · have hypos : 0 < ‖(y : F)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    nlinarith

set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs extension inside `coercive` uses extra heartbeats.
/-- **Coercivity of the `k = 0` Friedrichs realization** below the form gap. -/
theorem ymK0_friedrichs_coercive (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) {lam : ℝ}
    (hlam : lam < ymMomContGap g fabc a b c) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ymMomContGap g fabc a b c - lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0InnerFriedrichsUSA Nc g fabc).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ :=
  coercive_of_form_gap (ymK0InnerFriedrichsUSA Nc g fabc).op
    (ymK0_friedrichs_form_gap Nc hg fabc hfabc) hlam

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the Friedrichs gap statement uses extra heartbeats.
/-- **Arbitrary-`SU(N)` Friedrichs realization gap** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_friedrichs_form_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ y : (ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).domain,
        ymMomContGap g G.f a b c * ‖(y : L2d (3 * (N ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).op y := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun y => ymK0_friedrichs_form_gap (N ^ 2 - 1) hg G.f hne' y⟩

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the Friedrichs coercivity uses extra heartbeats.
/-- **Arbitrary-`SU(N)` coercivity of the `k = 0` Friedrichs realization.** -/
theorem suN_ymK0_friedrichs_coercive (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ lam : ℝ, lam < ymMomContGap g G.f a b c →
        ∀ y : (ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).domain,
          (ymMomContGap g G.f a b c - lam) * ‖(y : L2d (3 * (N ^ 2 - 1)))‖ ≤
            ‖(ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).op y -
              (lam : ℂ) • (y : L2d (3 * (N ^ 2 - 1)))‖ := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun lam hlam y => ymK0_friedrichs_coercive (N ^ 2 - 1) hg G.f hne' hlam y⟩

/-! ## 5d. Compact-resolvent interface for Step 3b -/

/-- The Riesz map `F → FormSpace P` as a continuous linear map. -/
noncomputable def formRieszCLM {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F) :
    F →L[ℂ] FormSpace P :=
  LinearMap.mkContinuous
    { toFun := formRiesz P
      map_add' := formRiesz_add P
      map_smul' := formRiesz_smul P } 1
    (fun u => by simpa using norm_formRiesz_le P u)

/-- The Friedrichs resolvent factors through the form-space embedding. -/
theorem friedrichsResolvent_eq_formExt_comp_formRiesz {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) :
    friedrichsResolvent P = (formExt P).comp (formRieszCLM P) := by
  ext u
  simp [friedrichsResolvent_apply, formRieszCLM]

/-- **Compact form-space embedding implies compact Friedrichs resolvent.** -/
theorem isCompactOperator_friedrichsResolvent_of_formExt {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (hcompact : IsCompactOperator (formExt P)) :
    IsCompactOperator (friedrichsResolvent P) := by
  rw [friedrichsResolvent_eq_formExt_comp_formRiesz P]
  exact hcompact.comp_clm (formRieszCLM P)

/-- The Galerkin-projected form embedding at truncation level `m`. -/
noncomputable def galerkinFormExt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (b : HilbertBasis ℕ ℂ F) (m : ℕ) : FormSpace P →L[ℂ] F :=
  ((galerkinSpan b m).starProjection : F →L[ℂ] F).comp (formExt P)

/-- The Galerkin-projected form embedding has range in the finite-dimensional
Galerkin span. -/
theorem galerkinFormExt_range_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (b : HilbertBasis ℕ ℂ F) (m : ℕ) :
    LinearMap.range (galerkinFormExt P b m).toLinearMap ≤ galerkinSpan b m := by
  rintro _ ⟨v, rfl⟩
  exact (galerkinSpan b m).starProjection_apply_mem (formExt P v)

/-- A continuous linear map with finite-dimensional range is compact. -/
private theorem isCompactOperator_of_finiteDimensional_range' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    IsCompactOperator T := by
  set p := LinearMap.range T.toLinearMap with hp
  haveI : FiniteDimensional ℂ p := hfin
  haveI : ProperSpace p := FiniteDimensional.proper ℂ p
  refine (isCompactOperator_iff_image_closedBall_subset_compact (T : E →ₗ[ℂ] F)
    zero_lt_one).2 ?_
  refine ⟨((↑) : p → F) '' Metric.closedBall (0 : p) ‖T‖,
    (isCompact_closedBall (0 : p) ‖T‖).image continuous_subtype_val, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨⟨T x, (LinearMap.mem_range).2 ⟨x, rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx)

/-- Each Galerkin-projected form embedding is a compact operator. -/
theorem isCompactOperator_galerkinFormExt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (b : HilbertBasis ℕ ℂ F) (m : ℕ) :
    IsCompactOperator (galerkinFormExt P b m) :=
  isCompactOperator_of_finiteDimensional_range' (galerkinFormExt P b m)
    (Submodule.finiteDimensional_of_le (galerkinFormExt_range_le P b m))

/-- **Galerkin-tail criterion for compactness of the form embedding.** -/
theorem isCompactOperator_formExt_of_tail_tendsto {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (b : HilbertBasis ℕ ℂ F)
    (htail : Tendsto (fun m : ℕ => formExt P - galerkinFormExt P b m)
      atTop (nhds 0)) :
    IsCompactOperator (formExt P) := by
  have hlim : Tendsto (fun m : ℕ => galerkinFormExt P b m) atTop (nhds (formExt P)) := by
    have h1 : Tendsto (fun m : ℕ => formExt P - (formExt P - galerkinFormExt P b m))
        atTop (nhds (formExt P - 0)) :=
      (tendsto_const_nhds.sub htail)
    simpa [sub_sub_cancel_left] using h1
  exact isCompactOperator_of_tendsto hlim
    (Filter.Eventually.of_forall fun m => isCompactOperator_galerkinFormExt P b m)

/-- **Step 3b Rellich compactness input**: compact embedding of the `k = 0` form
space into `L²(ℝ^{3 Nc}_A)`. -/
def ymK0CompactFormEmbedding (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) : Prop :=
  IsCompactOperator (formExt (ymK0PosSymOp Nc g fabc))

/-- **The Galerkin-tail criterion gives the Step 3b compact embedding input.** -/
theorem ymK0_compactFormEmbedding_of_tail_tendsto (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (b : HilbertBasis ℕ ℂ (L2d (3 * Nc)))
    (htail : Tendsto (fun m : ℕ => formExt (ymK0PosSymOp Nc g fabc) -
      galerkinFormExt (ymK0PosSymOp Nc g fabc) b m) atTop (nhds 0)) :
    ymK0CompactFormEmbedding Nc g fabc :=
  isCompactOperator_formExt_of_tail_tendsto (ymK0PosSymOp Nc g fabc) b htail

/-- **Step 3b compact-resolvent transfer**: the `k = 0` Friedrichs resolvent is
compact whenever the form embedding is compact. -/
theorem ymK0_compact_resolvent_of_compact_formExt (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : ymK0CompactFormEmbedding Nc g fabc) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) :=
  isCompactOperator_friedrichsResolvent_of_formExt (ymK0PosSymOp Nc g fabc) hcompact

/-- **The Galerkin-tail criterion directly gives compactness of the `k = 0`
Friedrichs resolvent.** -/
theorem ymK0_compact_resolvent_of_tail_tendsto (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (b : HilbertBasis ℕ ℂ (L2d (3 * Nc)))
    (htail : Tendsto (fun m : ℕ => formExt (ymK0PosSymOp Nc g fabc) -
      galerkinFormExt (ymK0PosSymOp Nc g fabc) b m) atTop (nhds 0)) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) :=
  ymK0_compact_resolvent_of_compact_formExt Nc g fabc
    (ymK0_compactFormEmbedding_of_tail_tendsto Nc g fabc b htail)

/-! ## 5e. Inner spectral PVM and conditional gap projection for `k = 0` -/

/-- The Cayley transform of the `k = 0` inner Friedrichs extension. -/
noncomputable def ymK0InnerCayleyCLM (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) :=
  cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc)

/-- The `k = 0` inner Cayley transform is normal. -/
theorem ymK0InnerCayley_isStarNormal (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    IsStarNormal (ymK0InnerCayleyCLM Nc g fabc) :=
  isStarNormal_cayleyCLM _

/-- The real energy coordinate of the `k = 0` Cayley spectrum. -/
def ymK0InnerEnergy {Nc : ℕ} {g : ℝ} {fabc : Fin Nc → Fin Nc → Fin Nc → ℝ}
    (z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)) : ℝ :=
  (cayleyInv (z : ℂ)).re

/-- The `k = 0` inner energy coordinate is Borel. -/
theorem measurable_ymK0InnerEnergy (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Measurable (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc)) := by
  unfold ymK0InnerEnergy cayleyInv
  measurability

/-- **The `k = 0` inner spectral PVM on `ℝ`.** -/
noncomputable def ymK0InnerPvm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Pvm ℝ (L2d (3 * Nc)) :=
  (spectralPvmGeneral (ymK0InnerCayleyCLM Nc g fabc)
    (ymK0InnerCayley_isStarNormal Nc g fabc)).map
    (measurable_ymK0InnerEnergy Nc g fabc)

@[simp] theorem ymK0InnerPvm_p_apply (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (E : Set ℝ) :
    (ymK0InnerPvm Nc g fabc).p E =
      (spectralPvmGeneral (ymK0InnerCayleyCLM Nc g fabc)
        (ymK0InnerCayley_isStarNormal Nc g fabc)).p
        (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' E) := rfl

/-- The scalar measure of `ymK0InnerPvm` is the pushforward of the inner Cayley
spectral measure. -/
theorem pvmMeasure_ymK0InnerPvm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (ξ : L2d (3 * Nc)) :
    pvmMeasure (ymK0InnerPvm Nc g fabc) ξ =
      (spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
        (ymK0InnerCayley_isStarNormal Nc g fabc) ξ).map
        (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc)) := by
  rw [ymK0InnerPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

/-- **The `k = 0` inner Friedrichs form gap hypothesis** on the whole Friedrichs domain. -/
def HasK0InnerFriedrichsFormGap (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (μ : ℝ) : Prop :=
  ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
    μ * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y

/-- Coercivity of the `k = 0` inner Friedrichs realization from its form gap. -/
theorem ymK0Inner_coercive_of_formGap (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) {lam : ℝ} (hlam : lam < μ) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (μ - lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0InnerFriedrichsUSA Nc g fabc).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ :=
  coercive_of_form_gap (ymK0InnerFriedrichsUSA Nc g fabc).op hgap hlam

private theorem cayleyInv_eq_of_norm_one_k0 {z : ℂ} (hnorm : ‖z‖ = 1) (hz1 : z ≠ 1) :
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

/-- The `k = 0` inner Friedrichs realization is nonnegative on its domain. -/
private lemma ymK0Inner_quadForm_nonneg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      0 ≤ quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
  intro y
  have hpos := friedrichsOp_isPositiveSelfAdjointExtension (ymK0PosSymOp Nc g fabc)
    (ymK0PosSymOp_dense Nc g fabc)
  simpa only [ymK0InnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using
    hpos.2.2.1 y

/-- Coercivity of the `k = 0` inner Friedrichs realization below zero. -/
private lemma ymK0Inner_coercive_neg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {lam : ℝ} (hlam : lam < 0) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (-lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0InnerFriedrichsUSA Nc g fabc).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ := by
  have hfloor : ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (0 : ℝ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
    intro y
    simpa using ymK0Inner_quadForm_nonneg Nc g fabc y
  intro y
  simpa using coercive_of_form_gap (ymK0InnerFriedrichsUSA Nc g fabc).op hfloor hlam y

set_option maxHeartbeats 800000 in
-- the projection estimate instantiates the Cayley spectral model on the k = 0 space
/-- **No negative spectral mass** for the `k = 0` inner PVM. -/
theorem ymK0InnerPvm_Iio_zero_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymK0InnerPvm Nc g fabc).p (Set.Iio 0) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Iio 0) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Iio,
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) measurableSet_Iio]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' Set.Iio 0 ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hz1' : (z : ℂ) ≠ 1 := by simpa using hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymK0InnerCayleyCLM] using
        cayley_spectrum_norm (ymK0InnerFriedrichsUSA Nc g fabc) z
    have hlam0 : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z < 0 := hz
    have hcoer := ymK0Inner_coercive_neg Nc g fabc (lam := ymK0InnerEnergy
      (Nc := Nc) (g := g) (fabc := fabc) z) hlam0
    have hc : 0 < -ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z :=
      neg_pos.mpr hlam0
    have hnot := not_mem_spectrum_cayley_of_coercive (ymK0InnerFriedrichsUSA Nc g fabc)
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      (-ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      hc (fun x => by simpa using hcoer x)
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm (by simpa using hz1')
    have hz_eq' : (z : ℂ) =
        (((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymK0InnerEnergy] using hz_eq
    exact hnot (by simpa only [ymK0InnerCayleyCLM] using hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
    cayley_spectralMeasure_singleton_one_eq_zero (ymK0InnerFriedrichsUSA Nc g fabc) ξ

/-- Trivial kernel of the `k = 0` inner Friedrichs realization under a positive form gap. -/
private lemma ymK0Inner_kernel_trivial_of_formGap (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (y : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hy : (ymK0InnerFriedrichsUSA Nc g fabc).op y = 0) : y = 0 := by
  have hcoer := ymK0Inner_coercive_of_formGap Nc g fabc hgap hμ (y := y)
  have hcoer0 : μ * ‖(y : L2d (3 * Nc))‖ ≤ 0 := by simpa [hy] using hcoer
  have hnorm : ‖(y : L2d (3 * Nc))‖ = 0 := by
    nlinarith [norm_nonneg (y : L2d (3 * Nc))]
  exact Subtype.ext (norm_eq_zero.mp hnorm)

private lemma ymK0InnerCayley_add_one_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    {x : L2d (3 * Nc)} (hx : ymK0InnerCayleyCLM Nc g fabc x + x = 0) : x = 0 := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hsym : cfcHom (ymK0InnerCayley_isStarNormal Nc g fabc) (opSymbol T) x
      = T.op (T.res (-1) x) := by
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      cfcHom_opSymbol T x
  have hsym2 : cfcHom (ymK0InnerCayley_isStarNormal Nc g fabc) (opSymbol T) x
      = (2 : ℂ)⁻¹ • (x + ymK0InnerCayleyCLM Nc g fabc x) := by
    have h := congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L x)
      (cfcHom_opSymbol_eq T)
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply] using h
  have hzero : x + ymK0InnerCayleyCLM Nc g fabc x = 0 := by
    simpa [add_comm] using hx
  have hop0 : T.op (T.res (-1) x) = 0 := by
    have hc : cfcHom (ymK0InnerCayley_isStarNormal Nc g fabc) (opSymbol T) x = 0 := by
      rw [hsym2, hzero, smul_zero]
    rw [hsym] at hc
    exact hc
  have hy0 : T.res (-1) x = 0 :=
    ymK0Inner_kernel_trivial_of_formGap Nc g fabc hμ hgap (T.res (-1) x) hop0
  have hshift : T.shift (-1) (T.res (-1) x) = x :=
    T.shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
  rw [hy0, map_zero] at hshift
  exact hshift.symm

private lemma ymK0InnerCayley_add_one_injective (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    Function.Injective (fun x : L2d (3 * Nc) => ymK0InnerCayleyCLM Nc g fabc x + x) := by
  intro x y hxy
  have hzero : ymK0InnerCayleyCLM Nc g fabc (x - y) + (x - y) = 0 := by
    have hsub : (ymK0InnerCayleyCLM Nc g fabc x + x) -
        (ymK0InnerCayleyCLM Nc g fabc y + y) = 0 := sub_eq_zero.mpr hxy
    calc ymK0InnerCayleyCLM Nc g fabc (x - y) + (x - y)
        = (ymK0InnerCayleyCLM Nc g fabc x + x) -
            (ymK0InnerCayleyCLM Nc g fabc y + y) := by
          rw [map_sub]
          abel
      _ = 0 := hsub
  exact sub_eq_zero.mp (ymK0InnerCayley_add_one_eq_zero Nc g fabc hμ hgap hzero)

set_option maxHeartbeats 800000 in
-- the singleton estimate instantiates the Cayley spectral model on the k = 0 space
/-- **No spectral mass at energy zero** for the `k = 0` inner PVM under a positive form gap. -/
theorem ymK0InnerPvm_singleton_zero_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    (ymK0InnerPvm Nc g fabc).p ({0} : Set ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p ({0} : Set ℝ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ
      (measurableSet_singleton (0 : ℝ)),
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc)
      (measurableSet_singleton (0 : ℝ))]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({0} : Set ℝ) ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} ∪
        {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = -1} := by
    intro z hz
    by_cases hz1 : (z : ℂ) = 1
    · exact Or.inl (by simpa using hz1)
    · refine Or.inr ?_
      have hnorm : ‖(z : ℂ)‖ = 1 := by
        simpa only [ymK0InnerCayleyCLM] using
          cayley_spectrum_norm (ymK0InnerFriedrichsUSA Nc g fabc) z
      have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm hz1
      have hE : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z = 0 := by
        simpa using hz
      have hE' : (cayleyInv (z : ℂ)).re = 0 := by
        simpa only [ymK0InnerEnergy] using hE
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
  have hnull1 : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) ξ
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = 0 := by
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      cayley_spectralMeasure_singleton_one_eq_zero (ymK0InnerFriedrichsUSA Nc g fabc) ξ
  have hnullm : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) ξ
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = -1} = 0 := by
    by_cases hminus : (-1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)
    · have hInj : Function.Injective fun x : L2d (3 * Nc) =>
          ymK0InnerCayleyCLM Nc g fabc x - (-1 : ℂ) • x := by
        have hfun : (fun x : L2d (3 * Nc) =>
            ymK0InnerCayleyCLM Nc g fabc x - (-1 : ℂ) • x) =
            fun x : L2d (3 * Nc) => ymK0InnerCayleyCLM Nc g fabc x + x := by
          funext x
          rw [neg_one_smul, sub_neg_eq_add]
        rw [hfun]
        exact ymK0InnerCayley_add_one_injective Nc g fabc hμ hgap
      exact spectralMeasure_singleton_eq_zero_of_injective
        (ymK0InnerCayleyCLM Nc g fabc) (ymK0InnerCayley_isStarNormal Nc g fabc)
        ξ hminus hInj
    · have hEq : {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = -1} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        apply hminus
        rw [← hz]
        exact z.2
      rw [hEq, measure_empty]
  exact measure_union_null hnull1 hnullm

set_option maxHeartbeats 800000 in
-- the projection estimate instantiates the Cayley spectral model on the k = 0 space
/-- **Conditional inner gap projection for the `k = 0` core.**  If the `k = 0` inner
Friedrichs realization has form gap `μ`, then `ymK0InnerPvm` has no spectral mass on
`(0, μ)`. -/
theorem ymK0InnerPvm_Ioo_zero_gap_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (_hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    (ymK0InnerPvm Nc g fabc).p (Set.Ioo 0 μ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Ioo 0 μ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Ioo,
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) measurableSet_Ioo]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' Set.Ioo 0 μ ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymK0InnerCayleyCLM] using
        cayley_spectrum_norm (ymK0InnerFriedrichsUSA Nc g fabc) z
    have hlam0 : 0 < ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z := hz.1
    have hlam1 : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z < μ := hz.2
    let c : ℝ := min (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      (μ - ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
    have hc : 0 < c := lt_min hlam0 (sub_pos.mpr hlam1)
    have hcoer := ymK0Inner_coercive_of_formGap Nc g fabc hgap hlam1
    have hnot := not_mem_spectrum_cayley_of_coercive (ymK0InnerFriedrichsUSA Nc g fabc)
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      (min (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
        (μ - ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z))
      hc (fun x => by
        refine le_trans ?_ (hcoer x)
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm (by simpa using hz1)
    have hz_eq' : (z : ℂ) =
        (((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymK0InnerEnergy] using hz_eq
    exact hnot (hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  have hker : ∀ x : L2d (3 * Nc),
      cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx0
    have hx' : x - cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x = 0 := by
      have h := sub_eq_zero.mp hx0
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : (((ymK0InnerFriedrichsUSA Nc g fabc).res (-1)) x : L2d (3 * Nc)) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley (ymK0InnerFriedrichsUSA Nc g fabc) x = 0 := by
        simpa only [cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : (ymK0InnerFriedrichsUSA Nc g fabc).shift (-1)
        ((ymK0InnerFriedrichsUSA Nc g fabc).res (-1) x) = x :=
      (ymK0InnerFriedrichsUSA Nc g fabc).shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : (ymK0InnerFriedrichsUSA Nc g fabc).res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  have hinj : Function.Injective fun x : L2d (3 * Nc) =>
      cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x - (1 : ℂ) • x := by
    intro x y hxy
    have hdiff : cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) (x - y) -
        (1 : ℂ) • (x - y) = 0 := by
      rw [map_sub, smul_sub, sub_sub_sub_comm]
      rw [show cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x - (1 : ℂ) • x -
          (cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) y - (1 : ℂ) • y) = 0 from
        sub_eq_zero.mpr hxy]
    exact sub_eq_zero.mp (hker (x - y) hdiff)
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)
  · have h1' : (1 : ℂ) ∈ spectrum ℂ
        (cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc)) := by
      simpa only [ymK0InnerCayleyCLM] using h1
    have hnull : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
        (ymK0InnerCayley_isStarNormal Nc g fabc)
        ξ {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = 0 := by
      simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
        spectralMeasure_singleton_eq_zero_of_injective
          (cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc))
          (isStarNormal_cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc)) ξ h1' hinj
    exact hnull
  · have hEq : {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      have hzmem : (1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) := by
        rw [← hz]
        exact z.2
      exact h1 hzmem
    rw [hEq, measure_empty]

/-- **Unconditional `k = 0` inner spectral gap projection** from the closed form gap. -/
theorem ymK0InnerPvm_Ioo_zero_gap_eq_zero_of_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) :
    (ymK0InnerPvm Nc g fabc).p (Set.Ioo 0 (ymMomContGap g fabc a b c)) = 0 :=
  ymK0InnerPvm_Ioo_zero_gap_eq_zero Nc g fabc (ymMomContGap_pos hg hfabc)
    (ymK0_friedrichs_form_gap Nc hg fabc hfabc)

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` inside the k = 0 PVM gap statement uses extra heartbeats
/-- **Arbitrary-`SU(N)` `k = 0` inner spectral gap projection** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0InnerPvm_Ioo_zero_gap_eq_zero (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      (ymK0InnerPvm (N ^ 2 - 1) g G.f).p (Set.Ioo 0 (ymMomContGap g G.f a b c)) = 0 := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hμ, hgap⟩ := suN_ymK0_friedrichs_form_gap N hN hg
  exact ⟨a, b, c, hμ,
    ymK0InnerPvm_Ioo_zero_gap_eq_zero (N ^ 2 - 1) g G.f hμ (fun y => hgap y)⟩

/-- **No spectral mass below the form gap** for the `k = 0` inner PVM. -/
theorem ymK0InnerPvm_Iio_gap_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    (ymK0InnerPvm Nc g fabc).p (Set.Iio μ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Iio μ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Iio]
  have h1m : pvmMeasure (ymK0InnerPvm Nc g fabc) ξ (Set.Iio 0) = 0 := by
    rw [pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Iio]
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L ξ)
      (ymK0InnerPvm_Iio_zero_eq_zero Nc g fabc)
  have h2m : pvmMeasure (ymK0InnerPvm Nc g fabc) ξ ({0} : Set ℝ) = 0 := by
    rw [pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ
      (measurableSet_singleton (0 : ℝ))]
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L ξ)
      (ymK0InnerPvm_singleton_zero_eq_zero Nc g fabc hμ hgap)
  have h3m : pvmMeasure (ymK0InnerPvm Nc g fabc) ξ (Set.Ioo 0 μ) = 0 := by
    rw [pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Ioo]
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L ξ)
      (ymK0InnerPvm_Ioo_zero_gap_eq_zero Nc g fabc hμ hgap)
  have hEq : Set.Iio μ = Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) ∪ Set.Ioo 0 μ := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (by simpa using h))
      · exact Or.inr ⟨h, hx⟩
    · intro hx
      rcases hx with (h | h) | h
      · exact h.trans hμ
      · rw [Set.mem_singleton_iff.mp h]
        exact hμ
      · exact h.2
  rw [hEq]
  exact measure_union_null (measure_union_null h1m h2m) h3m

/-- **Unconditional `k = 0` no-mass-below-gap projection** from the closed form gap. -/
theorem ymK0InnerPvm_Iio_zero_gap_eq_zero_of_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) :
    (ymK0InnerPvm Nc g fabc).p (Set.Iio (ymMomContGap g fabc a b c)) = 0 :=
  ymK0InnerPvm_Iio_gap_eq_zero Nc g fabc (ymMomContGap_pos hg hfabc)
    (ymK0_friedrichs_form_gap Nc hg fabc hfabc)

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` inside the k = 0 PVM gap statement uses extra heartbeats
/-- **Arbitrary-`SU(N)` `k = 0` no-mass-below-gap projection** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0InnerPvm_Iio_gap_eq_zero (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      (ymK0InnerPvm (N ^ 2 - 1) g G.f).p (Set.Iio (ymMomContGap g G.f a b c)) = 0 := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hμ, hgap⟩ := suN_ymK0_friedrichs_form_gap N hN hg
  exact ⟨a, b, c, hμ,
    ymK0InnerPvm_Iio_gap_eq_zero (N ^ 2 - 1) g G.f hμ (fun y => hgap y)⟩

/-! ## 5f. Variational minimizer is a ground-state eigenvector -/

private lemma quadForm_add_of_symmetricOn' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F)
    (hsym : SymmetricOn D H) (x w : D) :
    quadForm H (x + w) = quadForm H x + quadForm H w +
      2 * (inner ℂ (x : F) (H w) : ℂ).re := by
  have hcross : (inner ℂ (w : F) (H x) : ℂ).re = (inner ℂ (x : F) (H w) : ℂ).re := by
    have h1 : (inner ℂ (H x) (w : F) : ℂ) = inner ℂ (x : F) (H w) := hsym x w
    have h2 : (inner ℂ (w : F) (H x) : ℂ) =
        starRingEnd ℂ (inner ℂ (H x) (w : F) : ℂ) :=
      (inner_conj_symm (𝕜 := ℂ) (w : F) (H x)).symm
    rw [h2, h1, Complex.conj_re]
  simp only [quadForm, Submodule.coe_add, map_add, inner_add_left, inner_add_right,
    Complex.add_re]
  rw [hcross]
  ring

private lemma quadForm_real_smul' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F) (c : ℝ) (x : D) :
    quadForm H ((c : ℂ) • x) = c ^ 2 * quadForm H x := by
  have h : (inner ℂ (((c : ℂ) • x : D) : F) (H ((c : ℂ) • x)) : ℂ)
      = ((c ^ 2 : ℝ) : ℂ) * inner ℂ (x : F) (H x) := by
    rw [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  rw [quadForm, quadForm, h, Complex.re_ofReal_mul]

private lemma quadForm_sub_mu_norm_sq' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F) (μ : ℝ) (x : D) :
    quadForm H x - μ * ‖(x : F)‖ ^ 2 =
      (inner ℂ (x : F) (H x - (μ : ℂ) • (x : F)) : ℂ).re := by
  have hx : (inner ℂ (x : F) (x : F) : ℂ).re = ‖(x : F)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (x : F)
  rw [quadForm, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hx]

private lemma linear_coeff_eq_zero_of_quadratic_nonneg {B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * C) : B = 0 := by
  by_contra hB
  let D : ℝ := 2 * (|C| + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  let t : ℝ := -B / D
  have ht := h t
  have hval : 2 * t * B + t ^ 2 * C = -(B ^ 2 * (2 * D - C)) / D ^ 2 := by
    dsimp only [t]
    field_simp [ne_of_gt hD]
    ring
  have hpos : 0 < -(2 * t * B + t ^ 2 * C) := by
    rw [hval]
    have hnum : 0 < B ^ 2 * (2 * D - C) := by
      refine mul_pos (sq_pos_of_ne_zero hB) ?_
      dsimp only [D]
      nlinarith [abs_nonneg C, le_abs_self C, neg_abs_le C]
    have hden : 0 < D ^ 2 := pow_pos hD 2
    have hdiv : 0 < B ^ 2 * (2 * D - C) / D ^ 2 := div_pos hnum hden
    convert hdiv using 1
    ring
  linarith

set_option maxHeartbeats 800000 in
-- the minimizer argument expands the energy form and uses density of the domain
/-- **A minimizer of a positive form gap is a ground-state eigenvector.** -/
theorem ground_state_eigenvector_of_formGap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F)
    (hsym : SymmetricOn D H) (hdense : Dense (D : Set F)) {μ : ℝ}
    (hgap : ∀ x : D, μ * ‖(x : F)‖ ^ 2 ≤ quadForm H x)
    (ψ : D) (hψnorm : ‖(ψ : F)‖ = 1) (hψgap : quadForm H ψ = μ) :
    H ψ = (μ : ℂ) • (ψ : F) := by
  let H' : D →ₗ[ℂ] F := H - (μ : ℂ) • D.subtype
  have hH'apply : ∀ x : D, H' x = H x - (μ : ℂ) • (x : F) := by
    intro x
    rfl
  have hsym' : SymmetricOn D H' := by
    intro x y
    have hxy := hsym x y
    simp only [H', hH'apply, inner_sub_left, inner_smul_left, inner_sub_right,
      inner_smul_right, Complex.conj_ofReal]
    rw [hxy]
  have hquad : ∀ x : D, quadForm H' x = quadForm H x - μ * ‖(x : F)‖ ^ 2 := by
    intro x
    rw [quadForm_sub_mu_norm_sq' H μ x]
    rfl
  have hgap' : ∀ x : D, 0 ≤ quadForm H' x := by
    intro x
    rw [hquad x]
    linarith [hgap x]
  have hpsi' : quadForm H' ψ = 0 := by
    rw [hquad ψ, hψgap, hψnorm]
    norm_num
  set w : F := H ψ - (μ : ℂ) • (ψ : F) with hw
  have hinner : ∀ h : D, (inner ℂ (h : F) w : ℂ) = 0 := by
    intro h
    set B : ℝ := (inner ℂ (h : F) w : ℂ).re with hB
    set C : ℝ := quadForm H' h with hC
    have hineq : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * C := by
      intro t
      have hx := hgap' (ψ + (t : ℂ) • h)
      have hexp : quadForm H' (ψ + (t : ℂ) • h) = 2 * t * B + t ^ 2 * C := by
        rw [quadForm_add_of_symmetricOn' H' hsym' ψ ((t : ℂ) • h)]
        rw [quadForm_real_smul' H' t h]
        have hcross : (inner ℂ (ψ : F) (H' ((t : ℂ) • h)) : ℂ).re = t * B := by
          have hinner_eq : (inner ℂ (ψ : F) (H' ((t : ℂ) • h)) : ℂ) =
              (t : ℂ) * inner ℂ (ψ : F) (H' h) := by
            rw [map_smul, inner_smul_right]
          rw [hinner_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero]
          congr 1
          have hsymψh : (inner ℂ (H' ψ) (h : F) : ℂ) = inner ℂ (ψ : F) (H' h) := hsym' ψ h
          have hreal : (inner ℂ (ψ : F) (H' h) : ℂ).re = B := by
            rw [← hsymψh, show H' ψ = w from rfl]
            rw [show (inner ℂ w (h : F) : ℂ) =
                starRingEnd ℂ (inner ℂ (h : F) w) from
              (inner_conj_symm (𝕜 := ℂ) w (h : F)).symm]
            exact Complex.conj_re _
          rw [hreal]
        rw [hpsi', hcross]
        ring
      linarith
    have hBzero : B = 0 := linear_coeff_eq_zero_of_quadratic_nonneg hineq
    have hBzero' : (inner ℂ (h : F) w : ℂ).re = 0 := hBzero
    let hI : D := (Complex.I : ℂ) • h
    have hBI : (inner ℂ (hI : F) w : ℂ).re = 0 :=
      linear_coeff_eq_zero_of_quadratic_nonneg (B := (inner ℂ (hI : F) w : ℂ).re)
        (C := quadForm H' hI) (by
          intro t
          have hineqI := hgap' (ψ + (t : ℂ) • hI)
          have hexpI : quadForm H' (ψ + (t : ℂ) • hI) =
              2 * t * (inner ℂ (hI : F) w : ℂ).re + t ^ 2 * quadForm H' hI := by
            rw [quadForm_add_of_symmetricOn' H' hsym' ψ ((t : ℂ) • hI)]
            rw [quadForm_real_smul' H' t hI]
            have hcrossI :
                (inner ℂ (ψ : F) (H' ((t : ℂ) • hI)) : ℂ).re =
                  t * (inner ℂ (hI : F) w : ℂ).re := by
              have hinner_eq : (inner ℂ (ψ : F) (H' ((t : ℂ) • hI)) : ℂ) =
                  (t : ℂ) * inner ℂ (ψ : F) (H' hI) := by
                rw [map_smul, inner_smul_right]
              rw [hinner_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
              congr 1
              have hsymψh : (inner ℂ (H' ψ) (hI : F) : ℂ) =
                  inner ℂ (ψ : F) (H' hI) := hsym' ψ hI
              have hreal : (inner ℂ (ψ : F) (H' hI) : ℂ).re =
                  (inner ℂ (hI : F) w : ℂ).re := by
                rw [← hsymψh, show H' ψ = w from rfl]
                rw [show (inner ℂ w (hI : F) : ℂ) =
                    starRingEnd ℂ (inner ℂ (hI : F) w) from
                  (inner_conj_symm (𝕜 := ℂ) w (hI : F)).symm]
                exact Complex.conj_re _
              rw [hreal]
            rw [hpsi', hcrossI]
            ring
          linarith)
    have himag : (inner ℂ (h : F) w : ℂ).im = 0 := by
      have hIeq : (inner ℂ (hI : F) w : ℂ) =
          (-Complex.I) * inner ℂ (h : F) w := by
        dsimp only [hI]
        rw [Submodule.coe_smul, inner_smul_left]
        simp
      rw [hIeq] at hBI
      simpa [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
        using hBI
    apply Complex.ext
    · simpa using hBzero'
    · simpa using himag
  have horth : ∀ v : F, (inner ℂ v w : ℂ) = 0 := by
    intro v
    have hzero_swapped : ∀ x : D, (inner ℂ w (x : F) : ℂ) = 0 := by
      intro x
      rw [show (inner ℂ w (x : F) : ℂ) =
          starRingEnd ℂ (inner ℂ (x : F) w) from
        (inner_conj_symm (𝕜 := ℂ) w (x : F)).symm]
      rw [hinner x]
      simp
    have hc : Continuous fun x : F => (inner ℂ w x : ℂ) := (innerSL ℂ w).continuous
    have heq : Set.EqOn (fun x : F => (inner ℂ w x : ℂ)) (fun _ => (0 : ℂ)) (D : Set F) :=
      fun x hx => hzero_swapped ⟨x, hx⟩
    have hwv : (inner ℂ w v : ℂ) = 0 :=
      congrFun (Continuous.ext_on hdense hc continuous_const heq) v
    rw [show (inner ℂ v w : ℂ) = starRingEnd ℂ (inner ℂ w v) from
      (inner_conj_symm (𝕜 := ℂ) v w).symm]
    rw [hwv]
    simp
  have hw0 : w = 0 := by
    have hself : (inner ℂ w w : ℂ) = 0 := horth w
    exact inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp hw0

/-- **`k = 0` inner minimizer**: any unit vector attaining the inner form gap `μ`
of `ymK0InnerFriedrichsUSA` is an eigenvector with eigenvalue `μ`. -/
theorem ymK0Inner_ground_state_of_minimizer (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ) :
    (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)) :=
  ground_state_eigenvector_of_formGap (ymK0InnerFriedrichsUSA Nc g fabc).op
    (fun x y => (ymK0InnerFriedrichsUSA Nc g fabc).symmetric x y)
    (ymK0InnerFriedrichsUSA Nc g fabc).denseDomain hgap ψ hψnorm hψgap

/-! ## 5g. Ground-state spectral projection at the bottom energy -/

/-- `cayleyInv` inverts the Cayley map at every real energy. -/
private lemma cayleyInv_zmu_k0 (μ : ℝ) :
    cayleyInv (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) = (μ : ℂ) := by
  have hden : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hnum : ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) ≠ 1 := by
    intro h
    have h' : (μ : ℂ) - Complex.I = (μ : ℂ) + Complex.I := by
      have hm := congrArg (fun w => w * ((μ : ℂ) + Complex.I)) h
      dsimp at hm
      rw [div_mul_cancel₀ _ hden, one_mul] at hm
      exact hm
    have him := congrArg Complex.im h'
    simp at him
    norm_num at him
  have hplus : (1 : ℂ) + ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) =
      (2 * (μ : ℂ)) / ((μ : ℂ) + Complex.I) := by
    field_simp [hden]
    ring
  have hminus : (1 : ℂ) - ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) =
      (2 * Complex.I) / ((μ : ℂ) + Complex.I) := by
    field_simp [hden]
    ring
  unfold cayleyInv
  rw [hplus, hminus]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hden, h2I]

set_option maxHeartbeats 1600000 in
-- the eigenvector estimate instantiates the Cayley model on the k = 0 space
/-- An eigenvector of the `k = 0` inner Friedrichs realization at energy `μ` is an
eigenvector of its Cayley transform at the Cayley image of `μ`. -/
private lemma ymK0InnerCayley_eigen_of_ground (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψ : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc))) :
    ymK0InnerCayleyCLM Nc g fabc (ψ : L2d (3 * Nc)) =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • (ψ : L2d (3 * Nc)) := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hden : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hshiftm : T.shift (-1) ψ = ((μ : ℂ) + Complex.I) • (ψ : L2d (3 * Nc)) := by
    rw [T.shift_apply, hψ]
    module
  have hshiftp : T.shift 1 ψ = ((μ : ℂ) - Complex.I) • (ψ : L2d (3 * Nc)) := by
    rw [T.shift_apply, hψ]
    module
  have hx_eq : (ψ : L2d (3 * Nc)) =
      (((μ : ℂ) + Complex.I)⁻¹) • T.shift (-1) ψ := by
    rw [hshiftm, smul_smul, inv_mul_cancel₀ hden, one_smul]
  calc ymK0InnerCayleyCLM Nc g fabc (ψ : L2d (3 * Nc))
      = cayley T (ψ : L2d (3 * Nc)) := rfl
    _ = cayley T ((((μ : ℂ) + Complex.I)⁻¹) • T.shift (-1) ψ) := by rw [hx_eq]
    _ = (((μ : ℂ) + Complex.I)⁻¹) • cayley T (T.shift (-1) ψ) := by rw [map_smul]
    _ = (((μ : ℂ) + Complex.I)⁻¹) • T.shift 1 ψ := by rw [cayley_shift T ψ]
    _ = (((μ : ℂ) + Complex.I)⁻¹) •
        (((μ : ℂ) - Complex.I) • (ψ : L2d (3 * Nc))) := by rw [hshiftp]
    _ = (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) •
        (ψ : L2d (3 * Nc)) := by
      rw [smul_smul]
      congr 1
      rw [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 10000000 in
-- the projection estimate instantiates the Cayley spectral model on the k = 0 space
/-- **A fixed vector of the ground-energy PVM projection is a Cayley eigenvalue.** -/
private lemma ymK0Inner_cayley_eigen_of_pvm_fix (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (φ : L2d (3 * Nc))
    (hfix : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = φ) :
    ymK0InnerCayleyCLM Nc g fabc φ =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • φ := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hmeas0 : MeasurableSet ({μ} : Set ℝ) := measurableSet_singleton μ
  have hmeasC : MeasurableSet ({μ} : Set ℝ)ᶜ := hmeas0.compl
  have hsplit : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ +
      (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ φ = φ := by
    rw [← Pvm.add_of_disjoint (ymK0InnerPvm Nc g fabc) hmeas0 hmeasC disjoint_compl_right,
      Set.union_compl_self, (ymK0InnerPvm Nc g fabc).univ]
  rw [hfix] at hsplit
  have hcompl : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ φ = 0 := by
    have h := congrArg (fun v : L2d (3 * Nc) => v - φ) hsplit
    simpa using h
  have hpvm : pvmMeasure (ymK0InnerPvm Nc g fabc) φ ({μ} : Set ℝ)ᶜ = 0 :=
    (pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) φ hmeasC).mpr hcompl
  have hnull_raw : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) φ
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    rw [pvmMeasure_ymK0InnerPvm,
      Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) hmeasC] at hpvm
    exact hpvm
  set C : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) := ymK0InnerCayleyCLM Nc g fabc with hCdef
  have hC : IsStarNormal C := by
    rw [hCdef]
    exact ymK0InnerCayley_isStarNormal Nc g fabc
  let zμ : ℂ := ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)
  let gg : C(spectrum ℂ C, ℂ) := coordFn C - ContinuousMap.const (spectrum ℂ C) zμ
  have hgg_apply : ∀ z : spectrum ℂ C, gg z = (z : ℂ) - zμ := by
    intro z
    simp [gg, coordFn]
  have hnullE : spectralMeasure C hC φ
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    change spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) φ
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0
    exact hnull_raw
  have hnull1 : spectralMeasure C hC φ {z : spectrum ℂ C | (z : ℂ) = 1} = 0 := by
    change spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) φ
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = 0
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      cayley_spectralMeasure_singleton_one_eq_zero T φ
  have hE_ae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hC φ),
      ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z = μ := by
    filter_upwards [compl_mem_ae_iff.mpr hnullE] with z hz
    simpa using hz
  have h1_ae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hC φ), (z : ℂ) ≠ 1 := by
    filter_upwards [compl_mem_ae_iff.mpr hnull1] with z hz
    exact hz
  have hgg_ae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hC φ), gg z = 0 := by
    filter_upwards [hE_ae, h1_ae] with z hzE hz1
    have hCunit : C ∈ unitary (L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) := by
      rw [hCdef]
      exact cayley_mem_unitary T
    have hnorm : ‖(z : ℂ)‖ = 1 := spectrum.norm_eq_one_of_unitary hCunit z.2
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm hz1
    have hz_eq' : (z : ℂ) = zμ := by
      have hzE' : (cayleyInv (z : ℂ)).re = μ := hzE
      rw [hzE'] at hz_eq
      exact hz_eq
    simp [gg, coordFn, hz_eq']
  have hnorm_cfc : ‖cfcHom hC gg φ‖ =
      ‖ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg‖ :=
    norm_cfcHom_apply C hC φ gg
  have hsq : ‖cfcHom hC gg φ‖ ^ 2 =
      ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2 ∂(spectralMeasure C hC φ) := by
    rw [hnorm_cfc]
    calc ‖ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg‖ ^ 2
        = ∫ x, ‖((ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg :
            spectrum ℂ C → ℂ) x)‖ ^ 2
            ∂(spectralMeasure C hC φ) :=
          BookProof.ChapterPvmCyclicUnitary.lp2_norm_sq_eq_integral
            (spectralMeasure C hC φ)
            (ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg)
      _ = ∫ z, ‖gg z‖ ^ 2 ∂(spectralMeasure C hC φ) := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
            (spectralMeasure C hC φ) (𝕜 := ℂ) gg] with z hz
          rw [hz]
  have hint : Integrable (fun z : spectrum ℂ C => ‖gg z‖ ^ 2)
      (spectralMeasure C hC φ) := by
    refine MeasureTheory.Integrable.of_bound
      (gg.continuous.measurable.norm.pow_const 2).aestronglyMeasurable (‖gg‖ ^ 2)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖gg z‖ ≤ ‖gg‖ := gg.norm_coe_le_norm z
    nlinarith [norm_nonneg (gg z), norm_nonneg ‖gg‖]
  have hzero_int : ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2
      ∂(spectralMeasure C hC φ) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mpr ?_
    filter_upwards [hgg_ae] with z hz
    simp [hz]
  have hnorm_zero : ‖cfcHom hC gg φ‖ = 0 := by
    have hsq0 : ‖cfcHom hC gg φ‖ ^ 2 = 0 := by rw [hsq, hzero_int]
    exact eq_zero_of_pow_eq_zero hsq0
  have hcfc_apply : cfcHom hC gg φ = 0 := norm_eq_zero.mp hnorm_zero
  have hconst_apply : cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) =
      zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) := by
    rw [show ContinuousMap.const (spectrum ℂ C) zμ =
        zμ • (1 : C(spectrum ℂ C, ℂ)) by ext z; simp, map_smul, map_one]
  have hcoord : cfcHom hC (coordFn C) = C :=
    cfcHom_coordFn (T := C) (hT := hC)
  have hsubmap : cfcHom hC (coordFn C - ContinuousMap.const (spectrum ℂ C) zμ) =
      cfcHom hC (coordFn C) - cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) :=
    map_sub (cfcHom hC) _ _
  have hcoordinate : cfcHom hC gg =
      C - zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) :=
    hsubmap.trans (by rw [hcoord, hconst_apply])
  have hCφ : C φ = zμ • φ := by
    have h0 := hcfc_apply
    rw [hcoordinate] at h0
    have hsub := sub_eq_zero.mp h0
    simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply] using hsub
  have hCφ' : ymK0InnerCayleyCLM Nc g fabc φ = zμ • φ := by
    rw [← hCdef]
    exact hCφ
  simpa [zμ] using hCφ'

set_option maxHeartbeats 800000 in
-- the resolvent reconstruction inverts the Cayley eigenvalue at the real energy μ
/-- **A Cayley eigenvector at the image of `μ` is a Friedrichs eigenvector at `μ`.** -/
private lemma ymK0Inner_res_eigen_of_cayley (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (φ : L2d (3 * Nc))
    (hφ : ymK0InnerCayleyCLM Nc g fabc φ =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • φ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ψ : L2d (3 * Nc)) = φ ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = (μ : ℂ) • φ := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  let zμ : ℂ := ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)
  have hden : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hz1 : zμ ≠ 1 := by
    intro h
    have h1 : (μ : ℂ) - Complex.I = (μ : ℂ) + Complex.I := by
      have hm := congrArg (fun w => w * ((μ : ℂ) + Complex.I)) h
      dsimp [zμ] at hm
      rw [div_mul_cancel₀ _ hden, one_mul] at hm
      exact hm
    have him := congrArg Complex.im h1
    simp at him
    norm_num at him
  have hV : cayley T φ = zμ • φ := by
    simpa [T, zμ, ymK0InnerCayleyCLM, cayleyCLM_apply] using hφ
  let w : T.domain := T.res (-1) φ
  let c : ℂ := (2 * Complex.I)⁻¹ * (1 - zμ)
  have hc_eq : c = ((μ : ℂ) + Complex.I)⁻¹ := by
    dsimp only [c, zμ]
    field_simp [hden, h2I]
    ring
  have hc : c ≠ 0 := by
    rw [hc_eq]
    exact inv_ne_zero hden
  have hw : (w : L2d (3 * Nc)) = c • φ := by
    have hres := res_neg_one_eq_cayley T φ
    have hdiff : φ - cayley T φ = (1 - zμ) • φ := by
      rw [hV, sub_smul, one_smul]
    calc (w : L2d (3 * Nc))
        = (2 * Complex.I)⁻¹ • (φ - cayley T φ) := hres
      _ = (2 * Complex.I)⁻¹ • ((1 - zμ) • φ) := by rw [hdiff]
      _ = c • φ := by rw [smul_smul]
  let x : T.domain := c⁻¹ • w
  have hx : (x : L2d (3 * Nc)) = φ := by
    dsimp only [x]
    rw [Submodule.coe_smul, hw, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hop_w : T.op w = φ + (((-1 : ℝ) : ℂ) * Complex.I) • (w : L2d (3 * Nc)) :=
    T.op_res (by norm_num : (-1 : ℝ) ≠ 0) φ
  have hscalar : c⁻¹ * (1 + (((-1 : ℝ) : ℂ) * Complex.I) * c) = (μ : ℂ) := by
    rw [hc_eq, inv_inv]
    push_cast
    field_simp [hden]
    ring
  have hop_x : T.op x = (μ : ℂ) • φ := by
    calc T.op x = c⁻¹ • T.op w := by
          dsimp only [x]
          rw [map_smul]
      _ = c⁻¹ • (φ + (((-1 : ℝ) : ℂ) * Complex.I) • (w : L2d (3 * Nc))) := by
          rw [hop_w]
      _ = c⁻¹ • (φ + (((-1 : ℝ) : ℂ) * Complex.I) • (c • φ)) := by rw [hw]
      _ = (μ : ℂ) • φ := by
          rw [← hscalar]
          module
  exact ⟨x, hx, hop_x⟩

private lemma ymK0Inner_op_eigen_of_cayley (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψ : ymK0InnerCayleyCLM Nc g fabc (ψ : L2d (3 * Nc)) =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • (ψ : L2d (3 * Nc))) :
    (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)) := by
  obtain ⟨x, hxcoe, hopx⟩ :=
    ymK0Inner_res_eigen_of_cayley Nc g fabc (ψ : L2d (3 * Nc)) hψ
  have hxeq : x = ψ := Subtype.ext hxcoe
  rw [hxeq] at hopx
  exact hopx

set_option maxHeartbeats 10000000 in
-- the singleton estimate instantiates the Cayley spectral model on the k = 0 space
/-- **The `k = 0` inner PVM ground-energy projection fixes its eigenvector**: if
`ψ` is an eigenvector of the inner Friedrichs realization at energy `μ`, then the
spectral projection `p {μ}` fixes `ψ`. -/
theorem ymK0InnerPvm_singleton_ground_eq_self (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain) {μ : ℝ}
    (hψ : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc))) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) =
      (ψ : L2d (3 * Nc)) := by
  set C : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) := ymK0InnerCayleyCLM Nc g fabc with hCdef
  have hC : IsStarNormal C := by
    rw [hCdef]
    exact ymK0InnerCayley_isStarNormal Nc g fabc
  let zμ : ℂ := ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)
  have hcay : C (ψ : L2d (3 * Nc)) = zμ • (ψ : L2d (3 * Nc)) := by
    rw [hCdef]
    exact ymK0InnerCayley_eigen_of_ground Nc g fabc ψ hψ
  let gg : C(spectrum ℂ C, ℂ) := coordFn C - ContinuousMap.const (spectrum ℂ C) zμ
  have hgg_apply : ∀ z : spectrum ℂ C, gg z = (z : ℂ) - zμ := by
    intro z
    simp [gg, coordFn]
  have hconst_apply : cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) =
      zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) := by
    rw [show ContinuousMap.const (spectrum ℂ C) zμ =
        zμ • (1 : C(spectrum ℂ C, ℂ)) by ext z; simp, map_smul, map_one]
  have hcoord : cfcHom hC (coordFn C) = C :=
    cfcHom_coordFn (T := C) (hT := hC)
  have hsubmap : cfcHom hC (coordFn C - ContinuousMap.const (spectrum ℂ C) zμ) =
      cfcHom hC (coordFn C) - cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) :=
    map_sub (cfcHom hC) _ _
  have hcoordinate : cfcHom hC (coordFn C - ContinuousMap.const (spectrum ℂ C) zμ) =
      C - zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) :=
    hsubmap.trans (by rw [hcoord, hconst_apply])
  have hcfc_apply : cfcHom hC gg (ψ : L2d (3 * Nc)) = 0 := by
    have hgg_eq : gg = coordFn C - ContinuousMap.const (spectrum ℂ C) zμ := rfl
    rw [hgg_eq, hcoordinate, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hcay, sub_self]
  have hnorm_cfc : ‖cfcHom hC gg (ψ : L2d (3 * Nc))‖ =
      ‖ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg‖ :=
    norm_cfcHom_apply C hC (ψ : L2d (3 * Nc)) gg
  have hsq : ‖cfcHom hC gg (ψ : L2d (3 * Nc))‖ ^ 2 =
      ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2
        ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) := by
    rw [hnorm_cfc]
    calc ‖ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg‖ ^ 2
        = ∫ x, ‖((ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg :
            spectrum ℂ C → ℂ) x)‖ ^ 2
            ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) :=
          BookProof.ChapterPvmCyclicUnitary.lp2_norm_sq_eq_integral
            (spectralMeasure C hC (ψ : L2d (3 * Nc)))
            (ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg)
      _ = ∫ z, ‖gg z‖ ^ 2
            ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
            (spectralMeasure C hC (ψ : L2d (3 * Nc))) (𝕜 := ℂ) gg] with z hz
          rw [hz]
  have hint : Integrable (fun z : spectrum ℂ C => ‖gg z‖ ^ 2)
      (spectralMeasure C hC (ψ : L2d (3 * Nc))) := by
    refine MeasureTheory.Integrable.of_bound
      (gg.continuous.measurable.norm.pow_const 2).aestronglyMeasurable (‖gg‖ ^ 2)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖gg z‖ ≤ ‖gg‖ := gg.norm_coe_le_norm z
    nlinarith [norm_nonneg (gg z), norm_nonneg ‖gg‖]
  have hzero_int : ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2
      ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) = 0 := by
    rw [← hsq, hcfc_apply, norm_zero, zero_pow two_ne_zero]
  have hgg_ae : ∀ᵐ z : spectrum ℂ C
      ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))), gg z = 0 := by
    have h0ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mp hzero_int
    filter_upwards [h0ae] with z hz
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hnullC : spectralMeasure C hC (ψ : L2d (3 * Nc)) {z : spectrum ℂ C | gg z ≠ 0} = 0 :=
    ae_iff.mp hgg_ae
  let eC : spectrum ℂ C → ℝ := fun z => (cayleyInv (z : ℂ)).re
  have hnullE : spectralMeasure C hC (ψ : L2d (3 * Nc))
      (eC ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    refine measure_mono_null ?_ hnullC
    intro z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    simp only [Set.mem_setOf_eq]
    intro hg0
    apply hz
    have hzeq : (z : ℂ) = zμ := by
      have hsub : (z : ℂ) - zμ = 0 := by
        rw [← hgg_apply z]
        exact hg0
      exact sub_eq_zero.mp hsub
    change (cayleyInv (z : ℂ)).re = μ
    rw [hzeq, cayleyInv_zmu_k0]
    simp
  have hnullE' : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) (ψ : L2d (3 * Nc))
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    subst C
    simpa [ymK0InnerEnergy, eC] using hnullE
  have hpvm : pvmMeasure (ymK0InnerPvm Nc g fabc) (ψ : L2d (3 * Nc))
      ({μ} : Set ℝ)ᶜ = 0 := by
    rw [pvmMeasure_ymK0InnerPvm,
      Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc)
        (measurableSet_singleton μ).compl]
    exact hnullE'
  have hmeas0 : MeasurableSet ({μ} : Set ℝ) := measurableSet_singleton μ
  have hmeasC : MeasurableSet ({μ} : Set ℝ)ᶜ := hmeas0.compl
  have hcompl : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ (ψ : L2d (3 * Nc)) = 0 :=
    (pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) (ψ : L2d (3 * Nc)) hmeasC).mp hpvm
  have hsplit : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) +
      (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ (ψ : L2d (3 * Nc)) =
      (ψ : L2d (3 * Nc)) := by
    rw [← Pvm.add_of_disjoint (ymK0InnerPvm Nc g fabc) hmeas0 hmeasC disjoint_compl_right,
      Set.union_compl_self, (ymK0InnerPvm Nc g fabc).univ]
  rw [hcompl, add_zero] at hsplit
  exact hsplit

/-- **A minimizer of the `k = 0` inner form gap is fixed by the ground-energy
spectral projection.** -/
theorem ymK0InnerPvm_ground_minimizer_eq_self (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) =
      (ψ : L2d (3 * Nc)) :=
  ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ
    (ymK0Inner_ground_state_of_minimizer Nc g fabc hgap ψ hψnorm hψgap)

/-- **A minimizer makes the `k = 0` inner ground-energy spectral projection nonzero.** -/
theorem ymK0InnerPvm_ground_minimizer_ne_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) ≠ 0 := by
  have hfix := ymK0InnerPvm_ground_minimizer_eq_self Nc g fabc hgap ψ hψnorm hψgap
  intro hzero
  have hψzero : (ψ : L2d (3 * Nc)) = 0 := by
    rw [← hfix, hzero, ContinuousLinearMap.zero_apply]
  have hnorm0 : ‖(ψ : L2d (3 * Nc))‖ = 0 := by rw [hψzero, norm_zero]
  linarith

/-- **The ground-energy projection characterizes eigenvectors**: for `ψ` in the
`k = 0` inner Friedrichs domain, `p {μ} ψ = ψ` holds exactly when `ψ` is an
eigenvector at energy `μ`. -/
theorem ymK0InnerPvm_singleton_eq_self_iff_eigen (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) =
        (ψ : L2d (3 * Nc)) ↔
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) := by
  constructor
  · intro hfix
    exact ymK0Inner_op_eigen_of_cayley Nc g fabc ψ
      (ymK0Inner_cayley_eigen_of_pvm_fix Nc g fabc (ψ : L2d (3 * Nc)) hfix)
  · intro hop
    exact ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ hop

/-- **Every fixed vector of the ground-energy PVM projection is an eigenvector**:
if `p {μ} φ = φ`, then `φ` lies in the inner Friedrichs domain and is an
eigenvector at energy `μ`. -/
theorem ymK0InnerPvm_singleton_range_eigen (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (φ : L2d (3 * Nc))
    (hφ : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = φ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ψ : L2d (3 * Nc)) = φ ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = (μ : ℂ) • φ :=
  ymK0Inner_res_eigen_of_cayley Nc g fabc φ
    (ymK0Inner_cayley_eigen_of_pvm_fix Nc g fabc φ hφ)

/-- The `k = 0` inner Friedrichs realization has a **simple** ground eigenstate at
energy `μ`: the eigenvalue `μ` has a unit eigenvector, and every `μ`-eigenvector is
a scalar multiple of it. -/
def HasK0InnerSimpleGroundState (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (μ : ℝ) : Prop :=
  ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
    ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
    (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
    ∀ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ymK0InnerFriedrichsUSA Nc g fabc).op φ =
        (μ : ℂ) • (φ : L2d (3 * Nc)) →
      ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψ : L2d (3 * Nc))

set_option maxHeartbeats 10000000 in
-- the rank-one statement instantiates the inner product on the k = 0 space
/-- **Rank-one ground-energy projection under a simple ground state**: if the
`k = 0` inner realization has a simple unit ground eigenvector `ψ` at energy `μ`,
then `p {μ}` is the rank-one projection `φ ↦ ⟪ψ, φ⟫ ψ`. -/
theorem ymK0InnerPvm_eq_inner_smul_of_simple_ground (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψeig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)))
    (hsimple : ∀ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ymK0InnerFriedrichsUSA Nc g fabc).op φ =
        (μ : ℂ) • (φ : L2d (3 * Nc)) →
      ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψ : L2d (3 * Nc)))
    (φ : L2d (3 * Nc)) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ =
      (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
  let P := ymK0InnerPvm Nc g fabc
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hmeas : MeasurableSet ({μ} : Set ℝ) := measurableSet_singleton μ
  have hψfix : P.p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) = (ψ : L2d (3 * Nc)) :=
    ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ hψeig
  have hidem : P.p ({μ} : Set ℝ) (P.p ({μ} : Set ℝ) φ) = P.p ({μ} : Set ℝ) φ :=
    P.idem hmeas φ
  obtain ⟨x, hxcoe, hxop⟩ :=
    ymK0InnerPvm_singleton_range_eigen Nc g fabc (P.p ({μ} : Set ℝ) φ) hidem
  have hxop' : T.op x = (μ : ℂ) • (x : L2d (3 * Nc)) := by
    simpa [hxcoe] using hxop
  obtain ⟨c, hc⟩ := hsimple x hxop'
  have hpsmul : P.p ({μ} : Set ℝ) φ = c • (ψ : L2d (3 * Nc)) := by
    rw [← hxcoe]
    exact hc
  have hc_eq : c = (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) := by
    have hs := P.symm hmeas (ψ : L2d (3 * Nc)) φ
    rw [hψfix] at hs
    have hinner : (inner ℂ (ψ : L2d (3 * Nc)) (P.p ({μ} : Set ℝ) φ) : ℂ) = c := by
      rw [hpsmul, inner_smul_right, inner_self_eq_norm_sq_to_K, hψnorm]
      norm_num
    exact (hs.trans hinner).symm
  rw [hpsmul, hc_eq]

set_option maxHeartbeats 2000000 in
-- the rank-one existence statement unfolds the simple-ground-state predicate
/-- **Rank-one ground-energy projection from a simple ground state predicate.** -/
theorem ymK0InnerPvm_rank_one_of_simple (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ =
          (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  exact ⟨ψ, hψnorm, hψeig, fun φ =>
    ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc ψ hψnorm hψeig
      (fun φ' hφ' => huniq φ' hφ') φ⟩

set_option maxHeartbeats 2000000 in
-- the range characterization unfolds the k = 0 singleton-energy PVM projection
/-- **The range of the ground-energy projection under a simple ground state** is
exactly the one-dimensional span of the simple ground eigenvector. -/
theorem ymK0InnerPvm_simple_ground_range_eq_span (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = φ ↔
          ∃ c : ℂ, φ = c • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ => ?_⟩
  have hformula := ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
    ψ hψnorm hψeig huniq φ
  have hψfix := ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ hψeig
  constructor
  · intro hfix
    refine ⟨inner ℂ (ψ : L2d (3 * Nc)) φ, ?_⟩
    calc φ = (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ := hfix.symm
      _ = (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := hformula
  · rintro ⟨c, rfl⟩
    rw [map_smul, hψfix]

set_option maxHeartbeats 2000000 in
-- the zero characterization unfolds the k = 0 singleton-energy PVM projection
/-- **Orthogonal complement of the simple ground state is killed by the
ground-energy projection.** -/
theorem ymK0InnerPvm_simple_ground_apply_eq_zero_iff (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = 0 ↔
          inner ℂ (ψ : L2d (3 * Nc)) φ = 0 := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    have hzero' : ‖(ψ : L2d (3 * Nc))‖ = 0 := by rw [hzero, norm_zero]
    linarith
  refine ⟨ψ, hψnorm, hψeig, fun φ => ?_⟩
  have hformula := ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
    ψ hψnorm hψeig huniq φ
  constructor
  · intro hzero
    rw [hformula] at hzero
    rcases smul_eq_zero.mp hzero with hc | hψ
    · exact hc
    · exact absurd hψ hψne
  · intro hinner
    rw [hformula, hinner]
    simp

set_option maxHeartbeats 2000000 in
-- the excited-support statement combines the PVM gap projection and simple ground state
/-- **Excited states orthogonal to a simple ground state sit above the ground
energy.**  If the `k = 0` inner realization has form gap `μ > 0` and a simple
ground eigenstate at `μ`, then every vector orthogonal to that eigenstate is
fixed by the spectral projection onto `(μ, ∞)`. -/
theorem ymK0InnerPvm_simple_ground_excited_support (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        inner ℂ (ψ : L2d (3 * Nc)) φ = 0 →
          (ymK0InnerPvm Nc g fabc).p (Set.Ioi μ) φ = φ := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ horth => ?_⟩
  let P := ymK0InnerPvm Nc g fabc
  have hsing : P.p ({μ} : Set ℝ) φ = 0 := by
    have hformula := ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
      ψ hψnorm hψeig huniq φ
    rw [hformula, horth]
    simp
  have hIio : P.p (Set.Iio μ) φ = 0 := by
    have h := ymK0InnerPvm_Iio_gap_eq_zero Nc g fabc hμ hgap
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L φ) h
  have hunion1 : Set.Iic μ = Set.Iio μ ∪ ({μ} : Set ℝ) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    · rintro (hlt | heq)
      · exact le_of_lt hlt
      · rw [heq]
  have hdisj1 : Disjoint (Set.Iio μ) ({μ} : Set ℝ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hIic : P.p (Set.Iic μ) φ = 0 := by
    have hadd := P.add_of_disjoint measurableSet_Iio (measurableSet_singleton μ) hdisj1 φ
    rw [← hunion1, hIio, hsing, zero_add] at hadd
    exact hadd
  have hunion2 : Set.Iic μ ∪ Set.Ioi μ = (Set.univ : Set ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x μ
  have hdisj2 : Disjoint (Set.Iic μ) (Set.Ioi μ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hadd := P.add_of_disjoint measurableSet_Iic measurableSet_Ioi hdisj2 φ
  rw [hunion2, P.univ, hIic, zero_add] at hadd
  exact hadd.symm

set_option maxHeartbeats 2000000 in
-- the strict-gap statement combines the form gap with the simple ground state
/-- **Strict energy separation off a simple ground state.** If the `k = 0` inner
realization has form gap `μ` and a simple unit ground eigenvector `ψ` at `μ`, then
every nonzero Friedrichs-domain vector orthogonal to `ψ` has quadratic form strictly
above `μ ‖φ‖²`. -/
theorem ymK0Inner_simple_ground_strict_gap_off_ground (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
        inner ℂ (ψ : L2d (3 * Nc)) (φ : L2d (3 * Nc)) = 0 →
          (φ : L2d (3 * Nc)) ≠ 0 →
          μ * ‖(φ : L2d (3 * Nc))‖ ^ 2 <
            quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op φ := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ horth hφne => ?_⟩
  refine lt_of_le_of_ne (hgap φ) (Ne.symm ?_)
  intro hφeq
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  let n : ℝ := ‖(φ : L2d (3 * Nc))‖
  have hnpos : 0 < n := by
    rw [norm_pos_iff]
    exact hφne
  let η : T.domain := ((n⁻¹ : ℝ) : ℂ) • φ
  have hηcoe : (η : L2d (3 * Nc)) = ((n⁻¹ : ℝ) : ℂ) • (φ : L2d (3 * Nc)) := rfl
  have hηnorm : ‖(η : L2d (3 * Nc))‖ = 1 := by
    rw [hηcoe, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnpos)]
    simp only [n]
    exact inv_mul_cancel₀ (ne_of_gt hnpos)
  have hηgap : quadForm T.op η = μ := by
    change quadForm T.op (((n⁻¹ : ℝ) : ℂ) • φ) = μ
    rw [quadForm_real_smul', hφeq]
    change n⁻¹ ^ 2 * (μ * n ^ 2) = μ
    have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hnpos)
    field_simp [hn2]
  have hηeig : T.op η = (μ : ℂ) • (η : L2d (3 * Nc)) :=
    ymK0Inner_ground_state_of_minimizer Nc g fabc hgap η hηnorm hηgap
  obtain ⟨c, hc⟩ := huniq η hηeig
  have hinner0 : inner ℂ (ψ : L2d (3 * Nc)) (η : L2d (3 * Nc)) = 0 := by
    rw [hηcoe, inner_smul_right, horth, mul_zero]
  have hinnerc : inner ℂ (ψ : L2d (3 * Nc)) (η : L2d (3 * Nc)) = c := by
    rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hψnorm]
    norm_num
  have hc0 : c = 0 := by
    rw [← hinnerc, hinner0]
  have hηzero : (η : L2d (3 * Nc)) = 0 := by
    rw [hc, hc0, zero_smul]
  have hnorm0 : ‖(η : L2d (3 * Nc))‖ = 0 := by rw [hηzero, norm_zero]
  linarith

set_option maxHeartbeats 2000000 in
-- the uniqueness statement applies the simple ground state to two minimizers
/-- **Minimizer uniqueness up to phase.** Under a form gap `μ` and a simple ground
eigenstate at `μ`, any two unit minimizers of the `k = 0` inner quadratic form at
energy `μ` are proportional. -/
theorem ymK0Inner_minimizer_unique_up_to_phase (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ)
    (ψ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hφnorm : ‖(φ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ)
    (hφgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op φ = μ) :
    ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ₀, _, _, huniq₀⟩ := hsimple
  have hψeig := ymK0Inner_ground_state_of_minimizer Nc g fabc hgap ψ hψnorm hψgap
  have hφeig := ymK0Inner_ground_state_of_minimizer Nc g fabc hgap φ hφnorm hφgap
  obtain ⟨a, ha⟩ := huniq₀ ψ hψeig
  obtain ⟨b, hb⟩ := huniq₀ φ hφeig
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hψ0 : (ψ : L2d (3 * Nc)) = 0 := by rw [ha, ha0, zero_smul]
    have hnorm0 : ‖(ψ : L2d (3 * Nc))‖ = 0 := by rw [hψ0, norm_zero]
    linarith
  refine ⟨b / a, ?_⟩
  rw [hb, ha, smul_smul]
  congr 1
  field_simp [ha_ne]

set_option maxHeartbeats 2000000 in
-- the converse characterization unwraps the rank-one projection formula
/-- **Rank-one ground projection iff simple ground state.** A unit `μ`-eigenvector
whose ground-energy projection is the rank-one map `φ ↦ ⟪ψ, φ⟫ ψ` gives a simple
ground state. -/
theorem ymK0Inner_simple_ground_of_rank_one (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψeig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)))
    (hrank : ∀ φ : L2d (3 * Nc),
      (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ =
        (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc μ := by
  refine ⟨ψ, hψnorm, hψeig, fun φ hφeig => ?_⟩
  have hfix := ymK0InnerPvm_singleton_ground_eq_self Nc g fabc φ hφeig
  refine ⟨inner ℂ (ψ : L2d (3 * Nc)) (φ : L2d (3 * Nc)), ?_⟩
  calc (φ : L2d (3 * Nc))
      = (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (φ : L2d (3 * Nc)) := hfix.symm
    _ = (inner ℂ (ψ : L2d (3 * Nc)) (φ : L2d (3 * Nc)) : ℂ) •
        (ψ : L2d (3 * Nc)) := hrank (φ : L2d (3 * Nc))

private lemma quadForm_eigen_eq_k0 (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψeig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc))) :
    quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ := by
  have hinner : inner ℂ (ψ : L2d (3 * Nc)) (ψ : L2d (3 * Nc)) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψnorm]
    norm_num
  rw [quadForm, hψeig, inner_smul_right, hinner]
  simp

set_option maxHeartbeats 2000000 in
-- the excited-projection identity combines the gap projection with the rank-one formula
/-- **Excited spectral projection is the complement of the rank-one ground projection.**
If the `k = 0` inner realization has form gap `μ > 0` and a simple unit ground eigenvector
`ψ` at `μ`, then the spectral projection onto `(μ, ∞)` is
`φ ↦ φ - ⟪ψ, φ⟫ ψ`. -/
theorem ymK0InnerPvm_simple_ground_excited_projection_eq_sub (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p (Set.Ioi μ) φ =
          φ - (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ => ?_⟩
  let P := ymK0InnerPvm Nc g fabc
  have hsing : P.p ({μ} : Set ℝ) φ =
      (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) :=
    ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
      ψ hψnorm hψeig huniq φ
  have hIio : P.p (Set.Iio μ) φ = 0 := by
    have h := ymK0InnerPvm_Iio_gap_eq_zero Nc g fabc hμ hgap
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L φ) h
  have hunion1 : Set.Iic μ = Set.Iio μ ∪ ({μ} : Set ℝ) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    · rintro (hlt | heq)
      · exact le_of_lt hlt
      · rw [heq]
  have hdisj1 : Disjoint (Set.Iio μ) ({μ} : Set ℝ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hIic : P.p (Set.Iic μ) φ =
      (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
    have hadd := P.add_of_disjoint measurableSet_Iio (measurableSet_singleton μ) hdisj1 φ
    rw [← hunion1, hIio, hsing, zero_add] at hadd
    exact hadd
  have hunion2 : Set.Iic μ ∪ Set.Ioi μ = (Set.univ : Set ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x μ
  have hdisj2 : Disjoint (Set.Iic μ) (Set.Ioi μ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hadd := P.add_of_disjoint measurableSet_Iic measurableSet_Ioi hdisj2 φ
  rw [hunion2, P.univ, hIic] at hadd
  rw [eq_sub_iff_add_eq, add_comm]
  exact hadd.symm

set_option maxHeartbeats 2000000 in
-- the variational infimum statement reads the form gap and the simple ground eigenvector
/-- **Variational infimum at a simple ground state.** Under a form gap `μ` and a simple
unit ground eigenvector at `μ`, the infimum of the `k = 0` inner quadratic form over unit
Friedrichs-domain vectors equals `μ`. -/
theorem ymK0Inner_quadForm_inf_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    sInf {t : ℝ | ∃ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(y : L2d (3 * Nc))‖ = 1 ∧
        quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y = t} = μ := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  obtain ⟨ψ, hψnorm, hψeig, _⟩ := hsimple
  have hψgap : quadForm T.op ψ = μ := quadForm_eigen_eq_k0 Nc g fabc ψ hψnorm hψeig
  have hbdd : BddBelow {t : ℝ | ∃ y : T.domain,
      ‖(y : L2d (3 * Nc))‖ = 1 ∧ quadForm T.op y = t} :=
    ⟨μ, by
      rintro t ⟨y, hy, rfl⟩
      simpa [hy] using hgap y⟩
  refine le_antisymm ?_ ?_
  · have hle : sInf {t : ℝ | ∃ y : T.domain,
        ‖(y : L2d (3 * Nc))‖ = 1 ∧ quadForm T.op y = t} ≤ quadForm T.op ψ :=
      csInf_le hbdd ⟨ψ, hψnorm, rfl⟩
    rwa [hψgap] at hle
  · refine le_csInf ⟨quadForm T.op ψ, ψ, hψnorm, rfl⟩ ?_
    rintro t ⟨y, hy, rfl⟩
    simpa [hy] using hgap y

/-! ## 6. QED (`g = 0`) negative control at `k = 0` -/

set_option maxHeartbeats 400000 in
-- `norm_op_bigP_le` instantiates `d = 3 * Nc` with symbolic `Nc`.
/-- **QED (`g = 0`) negative control at `k = 0`**: when the non-abelian coupling vanishes,
`h(0, A) = ½ |π_A|²` has quadratic-form infimum `0` on `polyGaussCore (d := 3 * Nc)`. -/
theorem ymK0_abelian_no_gap (Nc : ℕ) (hNc : 0 < Nc)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : polyGaussCore (d := 3 * Nc),
      (ψ : L2d (3 * Nc)) ≠ 0 ∧
      quadForm (ymK0Model Nc 0 fabc).innerHam ψ ≤ ε * ‖(ψ : L2d (3 * Nc))‖ ^ 2 := by
  have hden : (0 : ℝ) < 3 * (Nc : ℝ) := by positivity
  obtain ⟨v, M, -, hvM⟩ := exists_momentum_small (ε := ε / (3 * (Nc : ℝ))) (by positivity)
  let P : MvPolynomial (Fin (3 * Nc)) ℂ := bigP (fun _ => v) (fun _ => M)
  have hPpos : 0 < ‖pgLp P‖ ^ 2 := norm_bigP_pos (fun _ => v) (fun _ => M)
  refine ⟨⟨pgLp P, pgLp_mem_core P⟩, ?_, ?_⟩
  · intro h0
    have h0' : pgLp P = 0 := h0
    rw [h0', norm_zero, zero_pow two_ne_zero] at hPpos
    linarith
  · rw [ymK0_quadForm_eq]
    have hmag0 : ∑ i : Fin 3, ∑ a : Fin Nc,
        ‖pgLp (mulOp (ymK0CommForm Nc 0 fabc i a) P)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
      have hz : ymK0CommForm Nc 0 fabc i a = 0 := by simp [ymK0CommForm]
      simp [hz, mulOp_apply, ← pgMap_apply]
    have hkin : ∀ m : Fin (3 * Nc),
        ‖pgLp (momOp m P)‖ ^ 2 ≤ (ε / (3 * (Nc : ℝ))) * ‖pgLp P‖ ^ 2 := by
      intro m
      have hmom : momOp m P =
          (-Complex.I) • ((((-(1 / 2) : ℝ)) : ℂ) • (X m * P) + (((1 : ℝ)) : ℂ) • pderiv m P) := by
        rw [momOp_apply]; push_cast; module
      have hnorm : ‖pgLp (momOp m P)‖ =
          ‖pgLp ((((-(1 / 2) : ℝ)) : ℂ) • (X m * P) + (((1 : ℝ)) : ℂ) • pderiv m P)‖ := by
        rw [hmom, ← pgMap_apply, map_smul, pgMap_apply, norm_smul]; simp
      rw [hnorm]
      refine norm_op_bigP_le (d := 3 * Nc) (fun _ => v) (fun _ => M) m (-(1 / 2)) 1
        (ε / (3 * (Nc : ℝ))) ?_
      rw [facS]
      exact hvM
    rw [hmag0, mul_zero, add_zero]
    have hsum : ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2 ≤ ε * ‖pgLp P‖ ^ 2 := by
      calc ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2
          ≤ ∑ _m : Fin (3 * Nc), (ε / (3 * (Nc : ℝ))) * ‖pgLp P‖ ^ 2 :=
            Finset.sum_le_sum fun m _ => hkin m
        _ = (3 * (Nc : ℝ)) * ((ε / (3 * (Nc : ℝ))) * ‖pgLp P‖ ^ 2) := by
            simp [Nat.cast_mul]
        _ = ε * ‖pgLp P‖ ^ 2 := by field_simp [ne_of_gt hden]
    linarith [mul_nonneg (le_of_lt hε) (le_of_lt hPpos)]

/-! ## 7. `SU(2)` specialization (`N = 2`, `N_c = 3`)

The `k = 0` core on `L²(ℝ⁹)` has gauge-field coordinates `A_{i,a}` with spatial
index `i ∈ {0, 1, 2}` (the `x, y, z` directions) and colour index `a ∈ Fin 3`. -/

/-- **`SU(2)` confining bound** on the `k = 0` core: Simon's `‖A‖` lower bound at
`N = 2` (`N_c = 3`, `L²(ℝ⁹)`). -/
theorem su2_ymK0_confining_bound {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : MvPolynomial (Fin (3 * (2 ^ 2 - 1))) ℂ,
        c₁ * (∑ m : Fin (3 * (2 ^ 2 - 1)), ‖pgLp (momOp m p)‖ ^ 2) +
          c₂ * ∫ x : Vd (3 * (2 ^ 2 - 1)), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
            quadForm (ymK0Model (2 ^ 2 - 1) g G.f).innerHam
              ⟨pgLp p, pgLp_mem_core p⟩ := by
  exact suN_ymK0_confining_bound 2 (by norm_num) (g := g) hg

/-- **`SU(2)` positive `k = 0` inner form gap** on `L²(ℝ⁹)`. -/
theorem su2_ymK0_inner_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ ψ : polyGaussCore (d := 3 * (2 ^ 2 - 1)),
        ymMomContGap g G.f a b c * ‖ψ.1‖ ^ 2 ≤
          quadForm (ymK0Model (2 ^ 2 - 1) g G.f).innerHam ψ := by
  exact suN_ymK0_inner_gap 2 (by norm_num) (g := g) hg

/-- **`SU(2)` outer nested-Fock gap** transferred from the `k = 0` inner gap. -/
theorem su2_ymK0_outer_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : FockStatistics.hbosonicFockDom (L2dSpace (3 * (2 ^ 2 - 1))) polyGaussCore,
        (x : FockStatistics.hbosonicFock (L2dSpace (3 * (2 ^ 2 - 1)))) 0 = 0 →
        ymMomContGap g G.f a b c *
            ‖(x : FockStatistics.hbosonicFock
              (L2dSpace (3 * (2 ^ 2 - 1))))‖ ^ 2 ≤
          quadForm (ymK0Model (2 ^ 2 - 1) g G.f).outerHam x := by
  exact suN_ymK0_outer_gap 2 (by norm_num) (g := g) hg

/-- **`SU(2)` closed-domain `k = 0` floor** on `L²(ℝ⁹)`. -/
theorem su2_ymK0_closure_floor {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0Model (2 ^ 2 - 1) g G.f).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * (2 ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (clExt (ymK0Model (2 ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (2 ^ 2 - 1) g G.f).symmetric) x := by
  exact suN_ymK0_closure_floor 2 (by norm_num) (g := g) hg

/-- **`SU(2)` Friedrichs realization gap** on the `k = 0` core. -/
theorem su2_ymK0_friedrichs_form_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ y : (ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).domain,
        ymMomContGap g G.f a b c * ‖(y : L2d (3 * (2 ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).op y := by
  exact suN_ymK0_friedrichs_form_gap 2 (by norm_num) (g := g) hg

/-- **`SU(2)` Friedrichs coercivity** below the `k = 0` ground-energy floor. -/
theorem su2_ymK0_friedrichs_coercive {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ lam : ℝ, lam < ymMomContGap g G.f a b c →
        ∀ y : (ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).domain,
          (ymMomContGap g G.f a b c - lam) * ‖(y : L2d (3 * (2 ^ 2 - 1)))‖ ≤
            ‖(ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).op y -
              (lam : ℂ) • (y : L2d (3 * (2 ^ 2 - 1)))‖ := by
  exact suN_ymK0_friedrichs_coercive 2 (by norm_num) (g := g) hg

/-- The `SU(2)` structure constants used by the `k = 0` specializations. -/
def su2K0Fabc : Fin 3 → Fin 3 → Fin 3 → ℝ := suNFabc 2 (by norm_num)

/-- **`SU(2)` Step 3b Rellich compactness input** for the `k = 0` form embedding. -/
def su2_ymK0CompactFormEmbedding (g : ℝ) : Prop :=
  ymK0CompactFormEmbedding 3 g su2K0Fabc

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Galerkin-tail criterion gives the Step 3b compact embedding input. -/
theorem su2_ymK0_compactFormEmbedding_of_tail_tendsto {g : ℝ}
    (b : HilbertBasis ℕ ℂ (L2d (3 * 3)))
    (htail : Tendsto (fun m : ℕ =>
      formExt (ymK0PosSymOp 3 g su2K0Fabc) -
        galerkinFormExt (ymK0PosSymOp 3 g su2K0Fabc) b m)
      atTop (nhds 0)) :
    su2_ymK0CompactFormEmbedding g :=
  ymK0_compactFormEmbedding_of_tail_tendsto 3 g su2K0Fabc b htail

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Step 3b compact-resolvent transfer** from a compact form embedding. -/
theorem su2_ymK0_compact_resolvent_of_compact_formExt {g : ℝ}
    (hcompact : su2_ymK0CompactFormEmbedding g) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) :=
  ymK0_compact_resolvent_of_compact_formExt 3 g su2K0Fabc hcompact

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Step 3b compact-resolvent transfer directly from the Galerkin tail. -/
theorem su2_ymK0_compact_resolvent_of_tail_tendsto {g : ℝ}
    (b : HilbertBasis ℕ ℂ (L2d (3 * 3)))
    (htail : Tendsto (fun m : ℕ =>
      formExt (ymK0PosSymOp 3 g su2K0Fabc) -
        galerkinFormExt (ymK0PosSymOp 3 g su2K0Fabc) b m)
      atTop (nhds 0)) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) :=
  ymK0_compact_resolvent_of_tail_tendsto 3 g su2K0Fabc b htail

/-! ## 8. Positivity ingredient for the `k = 0` ground-state simplicity route

These lemmas are the elementary `L²(ℝ^d)` cone step behind the Trotter /
positivity-improving argument in `softmodes.md`.  If the `k = 0` semigroup is positivity
improving, every ground state is (up to sign) strictly positive; two strictly positive
states can then not be orthogonal.  Positivity improving itself is still open. -/

/-- A real-valued, almost-everywhere nonnegative vector in `L²(ℝ^d)`. -/
def L2Nonnegative {d : ℕ} (f : L2d d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vd d)), (f x).im = 0 ∧ 0 ≤ (f x).re

/-- A real-valued, almost-everywhere strictly positive vector in `L²(ℝ^d)`. -/
def L2StrictlyPositive {d : ℕ} (f : L2d d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vd d)), (f x).im = 0 ∧ 0 < (f x).re

/-- A strictly positive `L²` vector is nonzero. -/
theorem ne_zero_of_l2StrictlyPositive {d : ℕ} {f : L2d d}
    (hf : L2StrictlyPositive f) : f ≠ 0 := by
  intro h0
  have hf0 : f =ᵐ[volume] 0 := Lp.eq_zero_iff_ae_eq_zero.mp h0
  have hcontra : ∀ᵐ x ∂(volume : Measure (Vd d)), False := by
    filter_upwards [hf, hf0] with x hx hx0
    have hpos : 0 < (f x).re := hx.2
    rw [hx0] at hpos
    simp at hpos
  obtain ⟨_, hfalse⟩ := hcontra.exists
  exact hfalse

/-- **Inner product positivity on the `L²` cone.**  The complex inner product of a
strictly positive vector and a nonzero nonnegative vector has positive real part. -/
theorem inner_re_pos_of_strict_positive_nonnegative {d : ℕ} {f g : L2d d}
    (hf : L2StrictlyPositive f) (hg : L2Nonnegative g) (hg_ne : g ≠ 0) :
    0 < (inner ℂ f g).re := by
  let μ : Measure (Vd d) := volume
  have hf' : ∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 < (f x).re := hf
  have hg' : ∀ᵐ x ∂μ, (g x).im = 0 ∧ 0 ≤ (g x).re := hg
  have hin : Integrable (fun x : Vd d => inner ℂ (f x) (g x)) μ :=
    L2.integrable_inner f g
  have hreal : (fun x : Vd d => (inner ℂ (f x) (g x)).re) =ᵐ[μ]
      (fun x : Vd d => (f x).re * (g x).re) := by
    filter_upwards [hf', hg'] with x hfx hgx
    have hinner : inner ℂ (f x) (g x) = (((f x).re * (g x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hfx.1, hgx.1, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      · simp [hfx.1, hgx.1, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [hinner, Complex.ofReal_re]
  have hint : Integrable (fun x : Vd d => (inner ℂ (f x) (g x)).re) μ :=
    Complex.reCLM.integrable_comp hin
  have hint_prod : Integrable (fun x : Vd d => (f x).re * (g x).re) μ :=
    hint.congr hreal
  have hnonneg : 0 ≤ᵐ[μ] (fun x : Vd d => (f x).re * (g x).re) := by
    filter_upwards [hf', hg'] with x hfx hgx
    exact mul_nonneg (le_of_lt hfx.2) hgx.2
  have hEq : (inner ℂ f g).re = ∫ x : Vd d, (inner ℂ (f x) (g x)).re ∂μ := by
    rw [L2.inner_def]
    exact (Complex.reCLM.integral_comp_comm hin).symm
  have hEq' : (inner ℂ f g).re = ∫ x : Vd d, (f x).re * (g x).re ∂μ := by
    rw [hEq, integral_congr_ae hreal]
  rw [hEq']
  have h_nonneg_int : 0 ≤ ∫ x : Vd d, (f x).re * (g x).re ∂μ :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne h_nonneg_int (Ne.symm fun hzero_int => ?_)
  have hzero_ae : (fun x : Vd d => (f x).re * (g x).re) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_prod).mp hzero_int
  have hg_ae_zero : g =ᵐ[μ] 0 := by
    filter_upwards [hzero_ae, hf', hg'] with x hx hfx hgx
    have hprod0 : (f x).re * (g x).re = 0 := hx
    have hg_re0 : (g x).re = 0 := by
      rcases mul_eq_zero.mp hprod0 with h | h
      · exact absurd h (ne_of_gt hfx.2)
      · exact h
    exact Complex.ext hg_re0 hgx.1
  exact hg_ne (Lp.eq_zero_iff_ae_eq_zero.mpr hg_ae_zero)

/-- The nonnegative cone contains every strictly positive vector. -/
theorem l2Nonnegative_of_l2StrictlyPositive {d : ℕ} {f : L2d d}
    (hf : L2StrictlyPositive f) : L2Nonnegative f :=
  hf.mono fun _ hx => ⟨hx.1, le_of_lt hx.2⟩

/-- **Two strictly positive `L²` vectors have positive real inner product.** -/
theorem inner_re_pos_of_l2StrictlyPositive {d : ℕ} {f g : L2d d}
    (hf : L2StrictlyPositive f) (hg : L2StrictlyPositive g) :
    0 < (inner ℂ f g).re :=
  inner_re_pos_of_strict_positive_nonnegative hf
    (l2Nonnegative_of_l2StrictlyPositive hg) (ne_zero_of_l2StrictlyPositive hg)

/-- **Two strictly positive `L²` vectors are not orthogonal.** -/
theorem inner_ne_zero_of_l2StrictlyPositive {d : ℕ} {f g : L2d d}
    (hf : L2StrictlyPositive f) (hg : L2StrictlyPositive g) :
    inner ℂ f g ≠ 0 := by
  have h := inner_re_pos_of_l2StrictlyPositive hf hg
  intro hzero
  rw [hzero, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-- Multiplying a nonnegative `L²` vector by a positive real scalar preserves nonnegativity. -/
theorem l2Nonnegative_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) {f : L2d d}
    (hf : L2Nonnegative f) : L2Nonnegative ((c : ℂ) • f) := by
  filter_upwards [Lp.coeFn_smul (c : ℂ) f, hf] with x hx hfx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  constructor
  · simp [Complex.mul_im, hfx.1]
  · rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (le_of_lt hc) hfx.2

/-- Multiplying a strictly positive `L²` vector by a positive real scalar preserves strict
positivity. -/
theorem l2StrictlyPositive_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) {f : L2d d}
    (hf : L2StrictlyPositive f) : L2StrictlyPositive ((c : ℂ) • f) := by
  filter_upwards [Lp.coeFn_smul (c : ℂ) f, hf] with x hx hfx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  constructor
  · simp [Complex.mul_im, hfx.1]
  · simp [Complex.mul_re, hfx.1, hfx.2, hc]

/-- A family of bounded operators `S t` on `L²(ℝ^d)` is **positivity improving** if every
positive time sends each nonzero nonnegative vector to a strictly positive vector. -/
def K0SemigroupPositivityImproving {d : ℕ}
    (S : ℝ → L2d d →L[ℂ] L2d d) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ f : L2d d,
    L2Nonnegative f → f ≠ 0 → L2StrictlyPositive (S t f)

/-- A positivity-improving semigroup sends a nonnegative nonzero vector that is a positive
scalar multiple of its image to a strictly positive vector. -/
theorem l2StrictlyPositive_of_positivityImproving_scale {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 0 < c) {ψ : L2d d}
    (hnonneg : L2Nonnegative ψ) (hne : ψ ≠ 0)
    (hscale : S t ψ = (c : ℂ) • ψ) : L2StrictlyPositive ψ := by
  have hpos : L2StrictlyPositive (S t ψ) := himp ht ψ hnonneg hne
  have h := l2StrictlyPositive_smul_of_pos (inv_pos.mpr hc) (f := S t ψ) hpos
  have hcoe : (((c⁻¹ : ℝ) : ℂ) • S t ψ) = ψ := by
    rw [hscale, smul_smul]
    have hmul : (((c⁻¹ : ℝ) : ℂ) * (c : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc), Complex.ofReal_one]
    rw [hmul, one_smul]
  rwa [hcoe] at h

/-- A positivity-improving heat semigroup makes any nonnegative nonzero eigenvector with
exponential decay factor `e^{-t μ}` strictly positive. -/
theorem l2StrictlyPositive_of_positivityImproving_ground_eigenvector {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t) {ψ : L2d d}
    (hnonneg : L2Nonnegative ψ) (hne : ψ ≠ 0)
    (heig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ) :
    L2StrictlyPositive ψ :=
  l2StrictlyPositive_of_positivityImproving_scale himp ht (Real.exp_pos _)
    hnonneg hne heig

/-- Under a positivity-improving semigroup, two nonnegative nonzero `e^{-t μ}`-eigenvectors
have positive real inner product. -/
theorem inner_re_pos_of_positivityImproving_ground_eigenvectors {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t) {ψ φ : L2d d}
    (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφnonneg : L2Nonnegative φ) (hφne : φ ≠ 0) :
    0 < (inner ℂ ψ φ).re :=
  inner_re_pos_of_strict_positive_nonnegative
    (l2StrictlyPositive_of_positivityImproving_ground_eigenvector himp ht hψnonneg hψne hψeig)
    hφnonneg hφne

/-- Under a positivity-improving semigroup, two nonnegative nonzero `e^{-t μ}`-eigenvectors
are not orthogonal. -/
theorem inner_ne_zero_of_positivityImproving_ground_eigenvectors {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t) {ψ φ : L2d d}
    (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφnonneg : L2Nonnegative φ) (hφne : φ ≠ 0) :
    inner ℂ ψ φ ≠ 0 := by
  have h := inner_re_pos_of_positivityImproving_ground_eigenvectors himp ht
    hψnonneg hψne hψeig hφnonneg hφne
  intro hzero
  rw [hzero, Complex.zero_re] at h
  exact lt_irrefl 0 h


/-! ## 9. Positivity-cone Perron–Frobenius uniqueness interface

These results complete the elementary cone step toward Step 3c of `softmodes.md`:
a real-eigenvector decomposition with positive and negative parts, and the
Perron–Frobenius uniqueness theorem saying a positivity-improving operator has at most
one real-valued eigenvector at the top of its numerical range.  Positivity improving of
the concrete `k = 0` inner semigroup itself is still open. -/

/-- Almost-everywhere real-valued vector in `L²(ℝ^d)`. -/
def L2Real {d : ℕ} (f : L2d d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vd d)), (f x).im = 0

theorem l2Real_of_l2StrictlyPositive {d : ℕ} {f : L2d d}
    (hf : L2StrictlyPositive f) : L2Real f :=
  hf.mono fun _ hx => hx.1

theorem l2Real_of_l2Nonnegative {d : ℕ} {f : L2d d}
    (hf : L2Nonnegative f) : L2Real f :=
  hf.mono fun _ hx => hx.1

theorem l2Real_sub {d : ℕ} {f g : L2d d} (hf : L2Real f) (hg : L2Real g) :
    L2Real (f - g) := by
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with x hx hfx hgx
  rw [hx, Pi.sub_apply]
  simp [Complex.sub_im, hfx, hgx]

theorem l2Real_smul_of_im_eq_zero {d : ℕ} {c : ℂ} (hc : c.im = 0) {f : L2d d}
    (hf : L2Real f) : L2Real (c • f) := by
  filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx
  rw [hx, Pi.smul_apply]
  simp [Complex.mul_im, hc, hfx]

/-- Two almost-everywhere real-valued `L²` vectors have real inner product. -/
theorem inner_im_eq_zero_of_l2Real {d : ℕ} {f g : L2d d}
    (hf : L2Real f) (hg : L2Real g) : (inner ℂ f g).im = 0 := by
  let μ : Measure (Vd d) := volume
  have hin : Integrable (fun x : Vd d => inner ℂ (f x) (g x)) μ :=
    L2.integrable_inner f g
  have hzero : (fun x : Vd d => (inner ℂ (f x) (g x)).im) =ᵐ[μ] 0 := by
    filter_upwards [hf, hg] with x hfx hgx
    have hinner : inner ℂ (f x) (g x) = (((f x).re * (g x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hfx, hgx, Complex.mul_re]; ring
      · simp [hfx, hgx, Complex.mul_im]
    rw [hinner]
    simp
  calc (inner ℂ f g).im
      = (∫ x : Vd d, inner ℂ (f x) (g x) ∂μ).im := by rw [L2.inner_def]
    _ = ∫ x : Vd d, (inner ℂ (f x) (g x)).im ∂μ := by
        simpa using (integral_im hin).symm
    _ = 0 := by rw [integral_congr_ae hzero]; simp

private lemma continuous_realPos : Continuous (fun a : ℝ => max a 0) :=
  continuous_id.max continuous_const

private lemma abs_realPos_le (a : ℝ) : |max a 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right a 0)]
  exact max_le (le_abs_self a) (abs_nonneg a)

private lemma continuous_realNeg : Continuous (fun a : ℝ => max (-a) 0) :=
  continuous_neg.max continuous_const

private lemma abs_realNeg_le (a : ℝ) : |max (-a) 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right _ 0)]
  refine max_le ?_ (abs_nonneg a)
  have h := le_abs_self (-a)
  rwa [abs_neg] at h

private lemma memLp_realFun {d : ℕ} (f : L2d d) (Φ : ℝ → ℝ) (hcont : Continuous Φ)
    (hbound : ∀ a : ℝ, |Φ a| ≤ |a|) :
    MemLp (fun x : Vd d => ((Φ (f x).re : ℝ) : ℂ)) 2 (volume : Measure (Vd d)) := by
  have hc : Continuous (fun z : ℂ => ((Φ z.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (hcont.comp Complex.reCLM.continuous)
  have hmeas : AEStronglyMeasurable
      (fun x : Vd d => ((Φ (f x).re : ℝ) : ℂ)) (volume : Measure (Vd d)) :=
    hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).of_le hmeas ?_
  filter_upwards with x
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (hbound (f x).re) (Complex.abs_re_le_norm (f x))

/-- Positive part of a real-valued `L²` vector (as a complex-valued vector). -/
noncomputable def l2PosReal {d : ℕ} (f : L2d d) : L2d d :=
  (memLp_realFun f (fun a => max a 0) continuous_realPos abs_realPos_le).toLp
    (fun x : Vd d => ((max (f x).re 0 : ℝ) : ℂ))

/-- Negative part of a real-valued `L²` vector (as a complex-valued vector). -/
noncomputable def l2NegReal {d : ℕ} (f : L2d d) : L2d d :=
  (memLp_realFun f (fun a => max (-a) 0) continuous_realNeg abs_realNeg_le).toLp
    (fun x : Vd d => ((max (-(f x).re) 0 : ℝ) : ℂ))

theorem l2PosReal_nonnegative {d : ℕ} (f : L2d d) : L2Nonnegative (l2PosReal f) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_realFun f (fun a => max a 0)
      continuous_realPos abs_realPos_le)] with x hx
  have hx' : (l2PosReal f x) = ((max (f x).re 0 : ℝ) : ℂ) := by
    simpa [l2PosReal] using hx
  rw [hx']
  exact ⟨by simp, by simp⟩

theorem l2NegReal_nonnegative {d : ℕ} (f : L2d d) : L2Nonnegative (l2NegReal f) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_realFun f (fun a => max (-a) 0)
      continuous_realNeg abs_realNeg_le)] with x hx
  have hx' : (l2NegReal f x) = ((max (-(f x).re) 0 : ℝ) : ℂ) := by
    simpa [l2NegReal] using hx
  rw [hx']
  exact ⟨by simp, by simp⟩

theorem inner_l2PosReal_l2NegReal_eq_zero {d : ℕ} (f : L2d d) :
    inner ℂ (l2PosReal f) (l2NegReal f) = 0 := by
  let μ : Measure (Vd d) := volume
  have hpos : (l2PosReal f : Vd d → ℂ) =ᵐ[μ]
      fun x => ((max (f x).re 0 : ℝ) : ℂ) := by
    simpa [μ] using (MemLp.coeFn_toLp (memLp_realFun f (fun a => max a 0)
      continuous_realPos abs_realPos_le))
  have hneg : (l2NegReal f : Vd d → ℂ) =ᵐ[μ]
      fun x => ((max (-(f x).re) 0 : ℝ) : ℂ) := by
    simpa [μ] using (MemLp.coeFn_toLp (memLp_realFun f (fun a => max (-a) 0)
      continuous_realNeg abs_realNeg_le))
  have hzero : (fun x : Vd d => inner ℂ (l2PosReal f x) (l2NegReal f x)) =ᵐ[μ] 0 := by
    filter_upwards [hpos, hneg] with x hxpos hxneg
    rw [hxpos, hxneg]
    set p : ℝ := max (f x).re 0
    set n : ℝ := max (-(f x).re) 0
    have hpn : p * n = 0 := by
      rcases le_or_gt 0 (f x).re with h | h
      · rw [show p = (f x).re from max_eq_left h,
          show n = 0 from max_eq_right (by linarith)]
        simp
      · rw [show p = 0 from max_eq_right (le_of_not_ge (not_le.mpr h))]
        simp
    have hinner : inner ℂ (p : ℂ) (n : ℂ) = ((p * n : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re]; ring
      · simp [Complex.mul_im]
    rw [hinner, hpn]
    simp
  rw [L2.inner_def, integral_congr_ae hzero]
  simp

theorem l2Real_eq_posReal_sub_negReal {d : ℕ} {f : L2d d} (hf : L2Real f) :
    f = l2PosReal f - l2NegReal f := by
  apply Lp.ext
  have hpos : (l2PosReal f : Vd d → ℂ) =ᵐ[volume]
      fun x => ((max (f x).re 0 : ℝ) : ℂ) :=
    MemLp.coeFn_toLp (memLp_realFun f (fun a => max a 0)
      continuous_realPos abs_realPos_le)
  have hneg : (l2NegReal f : Vd d → ℂ) =ᵐ[volume]
      fun x => ((max (-(f x).re) 0 : ℝ) : ℂ) :=
    MemLp.coeFn_toLp (memLp_realFun f (fun a => max (-a) 0)
      continuous_realNeg abs_realNeg_le)
  filter_upwards [hf, hpos, hneg, Lp.coeFn_sub (l2PosReal f) (l2NegReal f)]
    with x hfx hpx hnx hsub
  rw [hsub, Pi.sub_apply, hpx, hnx]
  have hfx' : f x = ((f x).re : ℂ) := Complex.ext rfl (by simpa using hfx)
  rw [hfx']
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re]
    set a : ℝ := (f x).re
    set p : ℝ := max a 0
    set n : ℝ := max (-a) 0
    rcases le_or_gt 0 a with h | h
    · rw [show p = a from max_eq_left h, show n = 0 from max_eq_right (by linarith)]
      simp
    · rw [show p = 0 from max_eq_right (le_of_not_ge (not_le.mpr h)),
        show n = -a from max_eq_left (by linarith)]
      ring
  · simp

/-- **Perron–Frobenius uniqueness of a top eigenvector.**  If a bounded operator maps
every nonzero nonnegative `L²` vector to a strictly positive one, and `lam` bounds its
numerical range from above, then every real-valued eigenvector at `lam` is proportional to
any strictly positive eigenvector at `lam`. -/
theorem l2_eigenvector_proportional_of_positivityImproving {d : ℕ}
    {R : L2d d →L[ℂ] L2d d} {lam : ℝ}
    (hRpos : ∀ g : L2d d, L2Nonnegative g → g ≠ 0 → L2StrictlyPositive (R g))
    {ψ φ : L2d d} (hψpos : L2StrictlyPositive ψ) (hφreal : L2Real φ)
    (hψeig : R ψ = (lam : ℂ) • ψ) (hφeig : R φ = (lam : ℂ) • φ)
    (hmax : ∀ x : L2d d, (inner ℂ x (R x)).re ≤ lam * ‖x‖ ^ 2) :
    ∃ c : ℂ, φ = c • ψ := by
  have hψreal : L2Real ψ := l2Real_of_l2StrictlyPositive hψpos
  have hψne : ψ ≠ 0 := ne_zero_of_l2StrictlyPositive hψpos
  have hnum_im : (inner ℂ ψ φ).im = 0 := inner_im_eq_zero_of_l2Real hψreal hφreal
  have hden_im : (inner ℂ ψ ψ).im = 0 := inner_im_eq_zero_of_l2Real hψreal hψreal
  let a : ℝ := (inner ℂ ψ φ).re
  let b : ℝ := (inner ℂ ψ ψ).re
  let c : ℂ := ((a / b : ℝ) : ℂ)
  have hb_eq : b = ‖ψ‖ ^ 2 := by
    change (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2
    exact BookProof.FriedrichsExtension.re_inner_self ψ
  have hbpos : 0 < b := by
    rw [hb_eq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψne)
  have hnum : inner ℂ ψ φ = (a : ℂ) := Complex.ext rfl (by simpa using hnum_im)
  have hden : inner ℂ ψ ψ = (b : ℂ) := Complex.ext rfl (by simpa using hden_im)
  have hmul : c * inner ℂ ψ ψ = inner ℂ ψ φ := by
    rw [hden, hnum, ← Complex.ofReal_mul]
    congr 1
    field_simp
  refine ⟨c, ?_⟩
  let w : L2d d := φ - c • ψ
  have hwreal : L2Real w :=
    l2Real_sub hφreal (l2Real_smul_of_im_eq_zero (by simp [c]) hψreal)
  have hword : inner ℂ ψ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hmul, sub_self]
  have hweig : R w = (lam : ℂ) • w := by
    simp only [w, map_sub, map_smul, hφeig, hψeig, smul_sub, smul_smul]
    rw [mul_comm c (lam : ℂ)]
  have hwzero : w = 0 := by
    by_contra hwne
    by_cases hnonneg : L2Nonnegative w
    · have hpos := inner_re_pos_of_strict_positive_nonnegative hψpos hnonneg hwne
      have hre : (inner ℂ ψ w).re = 0 := by rw [hword]; simp
      rw [hre] at hpos
      exact lt_irrefl 0 hpos
    · by_cases hneg : L2Nonnegative (-w)
      · have hne_neg : (-w) ≠ 0 := by simpa using hwne
        have hpos :=
          inner_re_pos_of_strict_positive_nonnegative hψpos hneg hne_neg
        have hw2 : inner ℂ ψ (-w) = 0 := by rw [inner_neg_right, hword, neg_zero]
        have hre : (inner ℂ ψ (-w)).re = 0 := by rw [hw2]; simp
        rw [hre] at hpos
        exact lt_irrefl 0 hpos
      · set wp : L2d d := l2PosReal w with hwp_def
        set wm : L2d d := l2NegReal w with hwm_def
        have hwp_nonneg : L2Nonnegative wp := l2PosReal_nonnegative w
        have hwm_nonneg : L2Nonnegative wm := l2NegReal_nonnegative w
        have hwd : w = wp - wm := l2Real_eq_posReal_sub_negReal hwreal
        have hwp_ne : wp ≠ 0 := by
          intro hzero
          apply hneg
          have hnegw : -w = wm := by rw [hwd, hzero]; simp
          rw [hnegw]
          exact hwm_nonneg
        have hwm_ne : wm ≠ 0 := by
          intro hzero
          apply hnonneg
          have hw' : w = wp := by rw [hwd, hzero]; simp
          rw [hw']
          exact hwp_nonneg
        have horth : inner ℂ wp wm = 0 := inner_l2PosReal_l2NegReal_eq_zero w
        have horth_re : (inner ℂ wp wm).re = 0 := by rw [horth]; simp
        have hRwp_pos : L2StrictlyPositive (R wp) := hRpos wp hwp_nonneg hwp_ne
        have hRwm_pos : L2StrictlyPositive (R wm) := hRpos wm hwm_nonneg hwm_ne
        have hcross1 : 0 < (inner ℂ (R wp) wm).re :=
          inner_re_pos_of_strict_positive_nonnegative hRwp_pos hwm_nonneg hwm_ne
        have hcross2 : 0 < (inner ℂ (R wm) wp).re :=
          inner_re_pos_of_strict_positive_nonnegative hRwm_pos hwp_nonneg hwp_ne
        have hdiff : (inner ℂ (wp + wm) (R (wp + wm))).re
            - (inner ℂ w (R w)).re
            = 2 * ((inner ℂ wp (R wm)).re + (inner ℂ wm (R wp)).re) := by
          have hRadd : R (wp + wm) = R wp + R wm := map_add R wp wm
          have hwR : R w = R wp - R wm := by
            rw [hwd]; exact map_sub R wp wm
          rw [hRadd, hwR, hwd]
          simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
            Complex.sub_re, Complex.add_re]
          ring
        have hcross2' : 0 < (inner ℂ wp (R wm)).re := by
          have hre : (inner ℂ wp (R wm)).re = (inner ℂ (R wm) wp).re := by
            have h := congrArg Complex.re (inner_conj_symm wp (R wm))
            simp only [Complex.conj_re] at h
            exact h.symm
          rw [hre]
          exact hcross2
        have hcross1' : 0 < (inner ℂ wm (R wp)).re := by
          have hre : (inner ℂ wm (R wp)).re = (inner ℂ (R wp) wm).re := by
            have h := congrArg Complex.re (inner_conj_symm wm (R wp))
            simp only [Complex.conj_re] at h
            exact h.symm
          rw [hre]
          exact hcross1
        have hdiff_pos : 0 < (inner ℂ (wp + wm) (R (wp + wm))).re
            - (inner ℂ w (R w)).re := by
          rw [hdiff]
          have hsum : 0 < (inner ℂ wp (R wm)).re + (inner ℂ wm (R wp)).re :=
            add_pos hcross2' hcross1'
          linarith
        have hgt : (inner ℂ w (R w)).re <
            (inner ℂ (wp + wm) (R (wp + wm))).re := by
          linarith
        have hnorm_add : ‖wp + wm‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [hwd, norm_add_sq (𝕜 := ℂ) wp wm, norm_sub_sq (𝕜 := ℂ) wp wm]
          rw [show RCLike.re (K := ℂ) (inner ℂ wp wm) = 0 from by
            simpa using horth_re]
          ring
        have hself : (inner ℂ w w).re = ‖w‖ ^ 2 :=
          BookProof.FriedrichsExtension.re_inner_self w
        have hinner_w : (inner ℂ w (R w)).re = lam * ‖w‖ ^ 2 := by
          rw [hweig, inner_smul_right, Complex.re_ofReal_mul, hself]
        have hle := hmax (wp + wm)
        rw [hnorm_add, ← hinner_w] at hle
        linarith
  have hw' : φ - c • ψ = 0 := hwzero
  exact sub_eq_zero.mp hw'

/-- Positivity-improving semigroup form of Perron–Frobenius uniqueness: at the top of the
numerical range of `S t`, a nonnegative nonzero `e^{-t μ}`-eigenvector is a ground-state
candidate, and any real-valued `e^{-t μ}`-eigenvector is proportional to it. -/
theorem l2_eigenvector_proportional_of_positivityImproving_semigroup {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t)
    {ψ φ : L2d d} (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφreal : L2Real φ)
    (hφeig : S t φ = (Real.exp (-t * μ) : ℂ) • φ)
    (hmax : ∀ x : L2d d,
      (inner ℂ x (S t x)).re ≤ Real.exp (-t * μ) * ‖x‖ ^ 2) :
    ∃ a : ℂ, φ = a • ψ :=
  l2_eigenvector_proportional_of_positivityImproving
    (fun g hg hgne => himp ht g hg hgne)
    (l2StrictlyPositive_of_positivityImproving_ground_eigenvector
      himp ht hψnonneg hψne hψeig)
    hφreal hψeig hφeig hmax

/-- Two nonnegative nonzero `e^{-t μ}`-eigenvectors of a positivity-improving semigroup at
the top of the numerical range of `S t` are proportional. -/
theorem l2_eigenvector_proportional_of_positivityImproving_nonnegative {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t)
    {ψ φ : L2d d} (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφnonneg : L2Nonnegative φ)
    (hφeig : S t φ = (Real.exp (-t * μ) : ℂ) • φ)
    (hmax : ∀ x : L2d d,
      (inner ℂ x (S t x)).re ≤ Real.exp (-t * μ) * ‖x‖ ^ 2) :
    ∃ a : ℂ, φ = a • ψ :=
  l2_eigenvector_proportional_of_positivityImproving_semigroup himp ht
    hψnonneg hψne hψeig (l2Real_of_l2Nonnegative hφnonneg) hφeig hmax

/-! ### Complex eigenvector uniqueness for conjugation-invariant operators

The preceding uniqueness theorem is stated for real-valued eigenvectors.  Here
pointwise complex conjugation on `L²(ℝ^d)` (`star`) gives the real and imaginary
parts of any vector, and a conjugation-invariant operator preserves those parts.
The Perron–Frobenius uniqueness therefore extends to every complex eigenvector at
the top of the numerical range. -/

/-- Pointwise complex conjugation on `L²(ℝ^d)` has coefficient `star`. -/
theorem coeFn_star_l2 {d : ℕ} (f : L2d d) :
    ((star f : L2d d) : Vd d → ℂ) =ᵐ[volume] fun x => star (f x) := by
  filter_upwards [Lp.coeFn_star f] with x hx
  simpa [Pi.star_apply] using hx

/-- Complex conjugation is additive on `L²(ℝ^d)`. -/
theorem star_add_l2 {d : ℕ} (f g : L2d d) : star (f + g) = star f + star g := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (f + g), Lp.coeFn_add f g, coeFn_star_l2 f,
    coeFn_star_l2 g, Lp.coeFn_add (star f) (star g)] with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.add_apply, star_add]

/-- Complex conjugation is additive on differences in `L²(ℝ^d)`. -/
theorem star_sub_l2 {d : ℕ} (f g : L2d d) : star (f - g) = star f - star g := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (f - g), Lp.coeFn_sub f g, coeFn_star_l2 f,
    coeFn_star_l2 g, Lp.coeFn_sub (star f) (star g)] with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.sub_apply, star_sub]

/-- Complex conjugation is conjugate-linear on `L²(ℝ^d)`. -/
theorem star_smul_l2 {d : ℕ} (c : ℂ) (f : L2d d) :
    star (c • f) = star c • star f := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (c • f), Lp.coeFn_smul c f, coeFn_star_l2 f,
    Lp.coeFn_smul (star c) (star f)] with x h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, star_mul']

/-- Complex conjugation is an involution on `L²(ℝ^d)`. -/
theorem star_star_l2 {d : ℕ} (f : L2d d) : star (star f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (star f), coeFn_star_l2 f] with x _ _
  simp only [star_star]

/-- A conjugation-fixed `L²` vector is almost-everywhere real-valued. -/
theorem l2Real_of_star_eq_self {d : ℕ} {f : L2d d} (hf : star f = f) : L2Real f := by
  filter_upwards [coeFn_star_l2 f] with x hstar
  have hfix : star (f x) = f x := by
    have h : ((star f : L2d d) : Vd d → ℂ) x = f x := by rw [hf]
    rw [hstar] at h
    exact h
  have him := congrArg Complex.im hfix
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Real part of an `L²(ℝ^d)` vector: `(f + conj f) / 2`. -/
noncomputable def l2RealPart {d : ℕ} (f : L2d d) : L2d d :=
  ((1 / 2 : ℂ)) • (f + star f)

/-- Imaginary part of an `L²(ℝ^d)` vector: `(f - conj f) / (2 i)`. -/
noncomputable def l2ImagPart {d : ℕ} (f : L2d d) : L2d d :=
  ((1 / (2 * Complex.I) : ℂ)) • (f - star f)

theorem star_l2RealPart {d : ℕ} (f : L2d d) : star (l2RealPart f) = l2RealPart f := by
  simp only [l2RealPart]
  rw [star_smul_l2, star_add_l2, star_star_l2]
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by simp
  rw [hhalf, add_comm]

theorem star_l2ImagPart {d : ℕ} (f : L2d d) : star (l2ImagPart f) = l2ImagPart f := by
  simp only [l2ImagPart]
  rw [star_smul_l2, star_sub_l2, star_star_l2]
  have hc : star ((1 / (2 * Complex.I) : ℂ)) = -(1 / (2 * Complex.I) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hc, neg_smul]
  have hneg : star f - f = -(f - star f) := by abel
  rw [hneg, smul_neg, neg_neg]

/-- The real part is almost-everywhere real-valued. -/
theorem l2RealPart_real {d : ℕ} (f : L2d d) : L2Real (l2RealPart f) :=
  l2Real_of_star_eq_self (star_l2RealPart f)

/-- The imaginary part is almost-everywhere real-valued. -/
theorem l2ImagPart_real {d : ℕ} (f : L2d d) : L2Real (l2ImagPart f) :=
  l2Real_of_star_eq_self (star_l2ImagPart f)

/-- Real and imaginary parts reconstruct every `L²(ℝ^d)` vector. -/
theorem eq_l2RealPart_add_smul_l2ImagPart {d : ℕ} (f : L2d d) :
    f = l2RealPart f + Complex.I • l2ImagPart f := by
  simp only [l2RealPart, l2ImagPart, smul_add, smul_sub, smul_smul]
  have hI : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by
    field_simp [Complex.I_ne_zero]
  rw [hI]
  module

/-- **Perron–Frobenius uniqueness for every complex eigenvector.**  If a bounded
conjugation-invariant operator `R` maps every nonzero nonnegative `L²` vector to a
strictly positive one, `lam` bounds its numerical range from above, and `ψ` is a
strictly positive `lam`-eigenvector, then every `lam`-eigenvector of `R` is a complex
scalar multiple of `ψ`. -/
theorem l2_eigenvector_proportional_of_positivityImproving_conjInvariant {d : ℕ}
    {R : L2d d →L[ℂ] L2d d} {lam : ℝ}
    (hRpos : ∀ g : L2d d, L2Nonnegative g → g ≠ 0 → L2StrictlyPositive (R g))
    (hconj : ∀ f : L2d d, R (star f) = star (R f))
    {ψ φ : L2d d} (hψpos : L2StrictlyPositive ψ)
    (hψeig : R ψ = (lam : ℂ) • ψ) (hφeig : R φ = (lam : ℂ) • φ)
    (hmax : ∀ x : L2d d, (inner ℂ x (R x)).re ≤ lam * ‖x‖ ^ 2) :
    ∃ c : ℂ, φ = c • ψ := by
  have hstar_lam : star (lam : ℂ) = (lam : ℂ) := by simp
  have hRstar : R (star φ) = (lam : ℂ) • star φ := by
    rw [hconj φ, hφeig, star_smul_l2, hstar_lam]
  have hφr_eig : R (l2RealPart φ) = (lam : ℂ) • l2RealPart φ := by
    simp only [l2RealPart]
    rw [map_smul, map_add, hφeig, hRstar]
    simp only [smul_add, smul_smul]
    module
  have hφi_eig : R (l2ImagPart φ) = (lam : ℂ) • l2ImagPart φ := by
    simp only [l2ImagPart]
    rw [map_smul, map_sub, hφeig, hRstar]
    simp only [smul_sub, smul_smul]
    module
  obtain ⟨cr, hcr⟩ := l2_eigenvector_proportional_of_positivityImproving hRpos hψpos
    (l2RealPart_real φ) hψeig hφr_eig hmax
  obtain ⟨ci, hci⟩ := l2_eigenvector_proportional_of_positivityImproving hRpos hψpos
    (l2ImagPart_real φ) hψeig hφi_eig hmax
  refine ⟨cr + Complex.I * ci, ?_⟩
  calc φ = l2RealPart φ + Complex.I • l2ImagPart φ :=
        eq_l2RealPart_add_smul_l2ImagPart φ
    _ = cr • ψ + Complex.I • (ci • ψ) := by rw [hcr, hci]
    _ = (cr + Complex.I * ci) • ψ := by rw [smul_smul, add_smul]

/-- The Friedrichs resolvent `(P + 1)^{-1}` inherits a top-of-numerical-range bound from a
core form gap `mu`: `Re⟪u, (P+1)^{-1}u⟫ ≤ (1+mu)^{-1}‖u‖²`. -/
theorem friedrichsResolvent_numericalRange_bound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F) {mu : ℝ} (hmu : 0 ≤ mu)
    (hcore : ∀ x : P.dom, mu * ‖(x : F)‖ ^ 2 ≤ quadForm P.op x) :
    ∀ u : F,
      (inner ℂ u (friedrichsResolvent P u)).re ≤
        (1 / (mu + 1)) * ‖u‖ ^ 2 := by
  intro u
  let R := friedrichsResolvent P
  have hq : (inner ℂ u (R u)).re = ‖formRiesz P u‖ ^ 2 := by
    rw [inner_friedrichsResolvent]
    exact BookProof.FriedrichsExtension.re_inner_self (F := FormSpace P) (formRiesz P u)
  have hspec := formSpace_norm_bound P hcore (formRiesz P u)
  rw [← friedrichsResolvent_apply P u] at hspec
  have hlower : (mu + 1) * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
    rw [hq]
    have hrew : (mu + 1) * ‖R u‖ ^ 2 = (1 + mu) * ‖R u‖ ^ 2 := by ring
    rw [hrew]
    exact hspec
  have hupper : (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := by
    calc (inner ℂ u (R u)).re ≤ ‖inner ℂ u (R u)‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖R u‖ := norm_inner_le_norm _ _
  have h1mu : 0 < mu + 1 := by linarith
  have hnormR : ‖R u‖ ≤ ‖u‖ / (mu + 1) := by
    by_cases ht : ‖R u‖ = 0
    · rw [ht]
      positivity
    · have htpos : 0 < ‖R u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
      have hle : (mu + 1) * ‖R u‖ ≤ ‖u‖ := by
        have hmul : ((mu + 1) * ‖R u‖ - ‖u‖) * ‖R u‖ ≤ 0 := by
          nlinarith [hlower.trans hupper, norm_nonneg (R u), norm_nonneg u]
        have hnonpos : (mu + 1) * ‖R u‖ - ‖u‖ ≤ 0 := by
          by_contra hpos
          push_neg at hpos
          have := mul_pos hpos htpos
          linarith
        linarith
      rw [le_div_iff₀ h1mu]
      linarith
  calc (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := hupper
    _ ≤ ‖u‖ * (‖u‖ / (mu + 1)) :=
        mul_le_mul_of_nonneg_left hnormR (norm_nonneg u)
    _ = (1 / (mu + 1)) * ‖u‖ ^ 2 := by
        field_simp

/-- An eigenvector of the Friedrichs operator at `mu` is an eigenvector of `(P + 1)^{-1}`
at `1 / (mu + 1)`. -/
theorem friedrichsOp_eigen_to_resolvent_eigen {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F))
    {y : friedrichsDomain P} {mu : ℝ} (hmu1 : mu + 1 ≠ 0)
    (heig : friedrichsOp P hdense y = (mu : ℂ) • (y : F)) :
    friedrichsResolvent P (y : F) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (y : F) := by
  have hpre : preim (friedrichsResolvent P) y =
      ((mu + 1 : ℝ) : ℂ) • (y : F) := by
    rw [friedrichsOp_apply] at heig
    have h1 : preim (friedrichsResolvent P) y =
        (mu : ℂ) • (y : F) + ((1 : ℝ) : ℂ) • (y : F) := by
      rw [sub_eq_iff_eq_add] at heig
      exact heig
    rw [h1, ← add_smul]
    congr 1
    push_cast
    ring
  have hRpre : friedrichsResolvent P (preim (friedrichsResolvent P) y) = (y : F) :=
    preim_spec _ y
  rw [hpre, map_smul] at hRpre
  have hne : ((mu + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu1
  have hscale : friedrichsResolvent P (y : F) =
      (((mu + 1 : ℝ) : ℂ)⁻¹) • (y : F) := by
    calc friedrichsResolvent P (y : F)
        = ((((mu + 1 : ℝ) : ℂ)⁻¹) * ((mu + 1 : ℝ) : ℂ)) •
            friedrichsResolvent P (y : F) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (((mu + 1 : ℝ) : ℂ)⁻¹) •
            (((mu + 1 : ℝ) : ℂ) • friedrichsResolvent P (y : F)) := by
          rw [smul_smul]
      _ = (((mu + 1 : ℝ) : ℂ)⁻¹) • (y : F) := by rw [hRpre]
  have hcoef : ((1 / (mu + 1) : ℝ) : ℂ) = (((mu + 1 : ℝ) : ℂ))⁻¹ := by
    rw [one_div, Complex.ofReal_inv]
  rw [hcoef]
  exact hscale

set_option maxHeartbeats 2000000 in
-- the resolvent bridge unfolds the concrete Friedrichs domain and resolvent in several places
/-- **Conditional ground-state simplicity from positivity improving of the Friedrichs
resolvent.**  If the `k = 0` inner realization has form gap `mu > 0`, its Friedrichs
resolvent `(H + 1)^{-1}` is positivity improving and conjugation invariant, and a
nonnegative unit `mu`-eigenvector exists, then the ground eigenspace at `mu` is
one-dimensional (`HasK0InnerSimpleGroundState`). -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hconj : ∀ f : L2d (3 * Nc),
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) (star f) =
        star ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Nonnegative (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  let P := ymK0PosSymOp Nc g fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hcore : ∀ x : P.dom, mu * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P.op x := by
    intro x
    obtain ⟨hdom, hop⟩ :=
      (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 x
    have hx : (x : L2d (3 * Nc)) ∈ A.domain := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hdom
    have hb := hgap ⟨(x : L2d (3 * Nc)), hx⟩
    have hquad : quadForm A.op ⟨(x : L2d (3 * Nc)), hx⟩ = quadForm P.op x := by
      simp only [quadForm]
      have hop' : A.op ⟨(x : L2d (3 * Nc)), hx⟩ = P.op x := by
        simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hop
      rw [hop']
    rwa [hquad] at hb
  have hmax : ∀ u : L2d (3 * Nc),
      (inner ℂ u (R u)).re ≤ (1 / (mu + 1)) * ‖u‖ ^ 2 :=
    friedrichsResolvent_numericalRange_bound P hmu.le hcore
  have heigR : ∀ y : A.domain, A.op y = (mu : ℂ) • (y : L2d (3 * Nc)) →
      R (y : L2d (3 * Nc)) =
        ((1 / (mu + 1) : ℝ) : ℂ) • (y : L2d (3 * Nc)) := by
    intro y hy
    have hyeig : friedrichsOp P hdense y = (mu : ℂ) • (y : L2d (3 * Nc)) := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hy
    have h := friedrichsOp_eigen_to_resolvent_eigen P hdense
      (by linarith : mu + 1 ≠ 0) hyeig
    simpa only [R] using h
  obtain ⟨ψ, hψnorm, hψeig, hψnonneg⟩ := hex
  have hψeigR : R (ψ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) :=
    heigR ψ hψeig
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψnorm
    simp at hψnorm
  have hψpos : L2StrictlyPositive (ψ : L2d (3 * Nc)) := by
    have hRψpos : L2StrictlyPositive (R (ψ : L2d (3 * Nc))) :=
      hRpos (ψ : L2d (3 * Nc)) hψnonneg hψne
    have hsc := l2StrictlyPositive_smul_of_pos (by linarith : (0 : ℝ) < 1 + mu) hRψpos
    have hscale : (((1 + mu : ℝ) : ℂ) • R (ψ : L2d (3 * Nc))) =
        (ψ : L2d (3 * Nc)) := by
      rw [hψeigR, smul_smul]
      have hmul : ((1 + mu : ℝ) : ℂ) * ((1 / (mu + 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hreal : (1 + mu : ℝ) * (1 / (mu + 1)) = 1 := by
          field_simp
          ring
        rw [hreal, Complex.ofReal_one]
      rw [hmul, one_smul]
    rwa [hscale] at hsc
  refine ⟨ψ, hψnorm, hψeig, fun φ hφeig => ?_⟩
  have hφeigR : R (φ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (φ : L2d (3 * Nc)) :=
    heigR φ hφeig
  exact l2_eigenvector_proportional_of_positivityImproving_conjInvariant
    hRpos hconj hψpos hψeigR hφeigR hmax

/-! ## 10. Concrete conjugation invariance of the `k = 0` inner Friedrichs resolvent

The Gauss-polynomial core of `ymK0Model` has real coefficients
(`realCoeff_ymK0CommForm`), so pointwise complex conjugation `conjL2` commutes
with its inner Hamiltonian on the core
(`BookProof.Phi4.conjL2_extension_intertwines`) and therefore with every
self-adjoint extension, in particular the Friedrichs extension. The shifted
resolvent `(H + 1)^{-1}` inherits this conjugation law. -/

/-- For a vector `y` in the Friedrichs domain, the shifted resolvent inverts
`1 + H` on `y`. -/
theorem friedrichsResolvent_friedrichsOp_add {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F)) (y : friedrichsDomain P) :
    friedrichsResolvent P ((y : F) + friedrichsOp P hdense y) = (y : F) := by
  obtain ⟨u, hu⟩ := y.2
  have hcongr : (⟨friedrichsResolvent P u, resolvent_mem_friedrichsDomain P u⟩ :
      friedrichsDomain P) = y := Subtype.ext hu
  have hfop : friedrichsOp P hdense y = u - (y : F) := by
    rw [← hcongr]
    exact friedrichsOp_resolvent P hdense u
  have hsum : (y : F) + friedrichsOp P hdense y = u := by
    rw [hfop, ← hu]
    abel
  rw [hsum]
  exact hu

/-- **Concrete conjugation invariance of the `k = 0` inner Friedrichs resolvent.**
Pointwise complex conjugation `conjL2` commutes with
`friedrichsResolvent (ymK0PosSymOp Nc g fabc)` for every `Nc`, `g` and structure
constants `fabc`. -/
theorem conjL2_friedrichsResolvent_ymK0PosSymOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (u : L2d (3 * Nc)) :
    conjL2 (3 * Nc) (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u) =
      friedrichsResolvent (ymK0PosSymOp Nc g fabc) (conjL2 (3 * Nc) u) := by
  let P := ymK0PosSymOp Nc g fabc
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hT : IsSelfAdjointExtension (ymK0Model Nc g fabc).innerHam T.op := by
    have hext : IsSelfAdjointExtension P.op (friedrichsOp P hdense) :=
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension P hdense)
    simpa only [T, P, ymK0InnerFriedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using hext
  obtain ⟨hdomC, hopC⟩ :=
    BookProof.Phi4.conjL2_extension_intertwines (ymK0Model Nc g fabc) hT
  have hvdom : friedrichsResolvent P u ∈ T.domain :=
    resolvent_mem_friedrichsDomain P u
  let yT : T.domain := ⟨friedrichsResolvent P u, hvdom⟩
  have hyop : T.op yT = u - friedrichsResolvent P u :=
    friedrichsOp_resolvent P hdense u
  have hCvdom : conjL2 (3 * Nc) (friedrichsResolvent P u) ∈ T.domain :=
    hdomC yT
  have hwop : T.op ⟨conjL2 (3 * Nc) (friedrichsResolvent P u), hCvdom⟩ =
      conjL2 (3 * Nc) u - conjL2 (3 * Nc) (friedrichsResolvent P u) := by
    rw [(hopC yT hCvdom).symm, hyop]
    exact conjL2_sub (3 * Nc) u (friedrichsResolvent P u)
  have hCvD : conjL2 (3 * Nc) (friedrichsResolvent P u) ∈ friedrichsDomain P :=
    hCvdom
  let wD : friedrichsDomain P :=
    ⟨conjL2 (3 * Nc) (friedrichsResolvent P u), hCvD⟩
  have hsum : (wD : L2d (3 * Nc)) + friedrichsOp P hdense wD = conjL2 (3 * Nc) u := by
    have hwopD : friedrichsOp P hdense wD =
        conjL2 (3 * Nc) u - conjL2 (3 * Nc) (friedrichsResolvent P u) := hwop
    rw [hwopD]
    abel
  have hres := friedrichsResolvent_friedrichsOp_add P hdense wD
  rw [hsum] at hres
  exact hres.symm

/-- The Step 3c bridge with the conjugation-invariance hypothesis discharged by the
concrete resolvent law `conjL2_friedrichsResolvent_ymK0PosSymOp`. -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Nonnegative (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu :=
  hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving Nc g fabc hmu hgap
    hRpos (fun f => by
      have h := conjL2_friedrichsResolvent_ymK0PosSymOp Nc g fabc f
      simpa only [conjL2_def] using h.symm) hex

end
end BookProof.YangMillsK0ExcitationGap
