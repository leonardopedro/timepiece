import Mathlib
import BookProof.Qym.ChapterYangMillsMomContGap
import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.Qym.ChapterYangMillsAbelianNoGap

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
6. **QED (`g = 0`) negative control (`ymK0_abelian_no_gap`)** — at `g = 0`, `h(0, A)` has
   form infimum `0` on `polyGaussCore (d := 3 * Nc)`.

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

end
end BookProof.YangMillsK0ExcitationGap
