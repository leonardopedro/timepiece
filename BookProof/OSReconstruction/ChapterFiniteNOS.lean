import Mathlib
import BookProof.OSReconstruction.ChapterStrangTransfer
import BookProof.OSReconstruction.ChapterStrangWeightedSliceRP

/-!
# Chapter FiniteNOS — finite-`N` weighted reflection positivity (H3 / CF1 P3)

`cftproof.md` H3 / CF1 P3 asks first for the finite-`N` weighted OS inequality with the exact
fixed schedule.  This module builds the finite-`N` **slab** measure with a uniform schedule and
proves the inequality by the Dyson–Lieb–Simon factorization already available in
`ChapterStrangWeightedSliceRP`.

The finite-`N` slab has `N = 2(M+1)` uniform steps around a middle boundary slice.  Splitting the
path at the middle slice gives a boundary value `z` and two independent half-chains, each of
`M + 1` steps, with the same half density

  `halfDensity ρ z u = K_ρ(z, u 0) * ∏ j, K_ρ(u j, u (j+1))`.

The half Strang weight `halfStrangWeight ε V z u` is the Strang weight of the half path
`z, u 0, …, u M`, and `strangWeight_slabSeq` proves that the full `2(M+1)`-step Strang weight of
the assembled path is the product of the two half weights.  Thus the weighted slab measure is a
`fkWeightedMeasure` with the factorized half weight, and `finiteN_weighted_OS` is an immediate
instance of `fkWeighted_reflectionPositive`.

## Boundary

The slab measure is the two-sided Dyson–Lieb–Simon measure with a free boundary law `μ`.  The
passage to the continuum interacting measure `mu_T^V` and to the `Fields.Slabs` bound is not
proved here.  The integrability of the observable is assumed as in
`fkWeighted_reflectionPositive`.
-/

noncomputable section

namespace BookProof.FiniteNOS

open MeasureTheory
open scoped NNReal ENNReal
open BookProof.StrangPotentialWeight
open BookProof.StrangTransfer
open BookProof.StrangWeightedSliceRP
open BookProof.MehlerTransitionDensity
open BookProof.ReflectionPositivity

/-! ## Half paths and the assembled slab path -/

/-- The half-path sequence `z, u 0, …, u M`; zero outside its first `M + 1` slices. -/
def halfSeq {M : ℕ} (z : ℝ) (u : Fin (M + 1) → ℝ) : ℕ → ℝ :=
  fun j =>
    if h : j = 0 then z
    else if hj : j ≤ M + 1 then u ⟨j - 1, by omega⟩
    else 0

/-- The assembled `2(M+1)`-step slab path from `(z, u, v)`: the past half is `u` read from the
far past toward the boundary, the future half is `v` read away from the boundary. -/
def slabSeq {M : ℕ} (z : ℝ) (u v : Fin (M + 1) → ℝ) : ℕ → ℝ :=
  fun j =>
    if hj : j < M + 1 then u ⟨M - j, by omega⟩
    else if hz : j = M + 1 then z
    else if hj2 : j ≤ 2 * (M + 1) then v ⟨j - (M + 1) - 1, by omega⟩
    else 0

lemma slabSeq_of_lt {M : ℕ} (z : ℝ) (u v : Fin (M + 1) → ℝ) {j : ℕ} (hj : j < M + 1) :
    slabSeq z u v j = u ⟨M - j, by omega⟩ := by
  simp [slabSeq, hj]

lemma slabSeq_mid {M : ℕ} (z : ℝ) (u v : Fin (M + 1) → ℝ) :
    slabSeq z u v (M + 1) = z := by
  simp [slabSeq]

lemma slabSeq_of_right {M : ℕ} (z : ℝ) (u v : Fin (M + 1) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ M + 1) :
    slabSeq z u v (M + 1 + k) = v ⟨k - 1, by omega⟩ := by
  have hnotlt : ¬ (M + 1 + k < M + 1) := by omega
  have hnotmid : ¬ (M + 1 + k = M + 1) := by omega
  have hle : M + 1 + k ≤ 2 * (M + 1) := by omega
  simp only [slabSeq, dif_neg hnotlt, dif_neg hnotmid, dif_pos hle]
  rw [show (⟨M + 1 + k - (M + 1) - 1, by omega⟩ : Fin (M + 1)) =
      ⟨k - 1, by omega⟩ by ext; simp]

/-- Half-chain density for `M + 1` steps from the boundary `z`. -/
def halfDensity (ρ : ℝ) {M : ℕ} (z : ℝ) (u : Fin (M + 1) → ℝ) : ℝ :=
  mehlerKernel ρ z (u 0) *
    ∏ j : Fin M, mehlerKernel ρ (u j.castSucc) (u j.succ)

/-- Half Strang weight of the half path `z, u 0, …, u M`. -/
def halfStrangWeight (ε : ℝ) (V : ℝ → ℝ) {M : ℕ} (z : ℝ) (u : Fin (M + 1) → ℝ) : ℝ :=
  strangWeight ε V (M + 1) (halfSeq z u)

/-- Product of the half-chain density and the half Strang weight. -/
def halfWeightDensity (ρ : ℝ) (ε : ℝ) (V : ℝ → ℝ) {M : ℕ}
    (z : ℝ) (u : Fin (M + 1) → ℝ) : ℝ :=
  halfDensity ρ z u * halfStrangWeight ε V z u

lemma halfDensity_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) {M : ℕ} (z : ℝ)
    (u : Fin (M + 1) → ℝ) : 0 < halfDensity ρ z u := by
  unfold halfDensity
  apply mul_pos
  · exact mehlerKernel_pos hρ z (u 0)
  · apply Finset.prod_pos
    intro j hj
    exact mehlerKernel_pos hρ _ _

lemma halfStrangWeight_pos (ε : ℝ) (V : ℝ → ℝ) {M : ℕ} (z : ℝ)
    (u : Fin (M + 1) → ℝ) : 0 < halfStrangWeight ε V z u :=
  strangWeight_pos ε V (M + 1) (halfSeq z u)

lemma halfWeightDensity_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) (ε : ℝ) (V : ℝ → ℝ) {M : ℕ} (z : ℝ)
    (u : Fin (M + 1) → ℝ) : 0 < halfWeightDensity ρ ε V z u :=
  mul_pos (halfDensity_pos hρ z u) (halfStrangWeight_pos ε V z u)

/-! ## Normalizing the half-chain density -/

/-- Splitting off the first coordinate of a half path. -/
lemma halfDensity_cons (ρ : ℝ) {M : ℕ} (z : ℝ) (a : ℝ) (v : Fin (M + 1) → ℝ) :
    halfDensity ρ z (Fin.cons a v) =
      mehlerKernel ρ z a * halfDensity ρ a v := by
  unfold halfDensity
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, Fin.castSucc_zero]

/-- The half-chain density integrates to one, and is integrable, over the half-path
coordinates. -/
theorem halfDensity_integral_and_integrable {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    ∀ (M : ℕ) (z : ℝ),
      Integrable (fun u : Fin (M + 1) → ℝ => halfDensity ρ z u) volume ∧
        (∫ u : Fin (M + 1) → ℝ, halfDensity ρ z u) = 1 := by
  intro M
  induction M with
  | zero =>
      intro z
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
      have hmp : MeasurePreserving e
          (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
        volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
      have hcomp : (fun y : ℝ => mehlerKernel ρ z y) ∘ e =
          fun u : Fin 1 → ℝ => halfDensity ρ z u := by
        funext u
        simp [e, halfDensity, MeasurableEquiv.piUnique]
      have hint : Integrable (fun u : Fin 1 → ℝ => halfDensity ρ z u) volume := by
        rw [← hcomp]
        exact hmp.integrable_comp_of_integrable (integrable_mehlerKernel hρ z)
      refine ⟨hint, ?_⟩
      rw [← hcomp]
      change (∫ u : Fin 1 → ℝ, mehlerKernel ρ z (e u)) = 1
      exact (hmp.integral_comp' (g := fun y : ℝ => mehlerKernel ρ z y)).trans
        (mehlerKernel_integral hρ z)
  | succ M ih =>
      intro z
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 2) => ℝ) 0
      have hmp : MeasurePreserving e
          (volume : Measure (Fin (M + 2) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin (M + 1) → ℝ))) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (M + 2) => ℝ) 0
      let F : ℝ × (Fin (M + 1) → ℝ) → ℝ :=
        fun q => mehlerKernel ρ z q.1 * halfDensity ρ q.1 q.2
      have hcomp : F ∘ e = fun u : Fin (M + 2) → ℝ => halfDensity ρ z u := by
        funext u
        dsimp [F, e]
        rw [Fin.removeNth_zero]
        conv_rhs => rw [← Fin.cons_self_tail u]
        rw [halfDensity_cons]
      have hF_cont : Continuous F := by
        have hK : Continuous fun q : ℝ × (Fin (M + 1) → ℝ) => mehlerKernel ρ z q.1 := by
          unfold mehlerKernel
          fun_prop
        have hD : Continuous fun q : ℝ × (Fin (M + 1) → ℝ) => halfDensity ρ q.1 q.2 := by
          unfold halfDensity
          refine Continuous.mul ?_ ?_
          · have hc : Continuous (fun q : ℝ × ℝ => mehlerKernel ρ q.1 q.2) := by
              unfold mehlerKernel
              fun_prop
            exact hc.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
          · refine continuous_finset_prod _ (fun j hj => ?_)
            have hc : Continuous (fun q : ℝ × ℝ => mehlerKernel ρ q.1 q.2) := by
              unfold mehlerKernel
              fun_prop
            exact hc.comp (by fun_prop : Continuous fun q : ℝ × (Fin (M + 1) → ℝ) =>
              (q.2 j.castSucc, q.2 j.succ))
        exact hK.mul hD
      have hF_int : Integrable F (volume.prod volume) := by
        refine (integrable_prod_iff hF_cont.aestronglyMeasurable).2 ⟨?_, ?_⟩
        · refine Filter.Eventually.of_forall fun a => ?_
          have hda : Integrable (fun v : Fin (M + 1) → ℝ => halfDensity ρ a v) volume :=
            (ih a).1
          exact hda.const_mul (mehlerKernel ρ z a)
        · have hnorm : (fun a : ℝ => ∫ v : Fin (M + 1) → ℝ, ‖F (a, v)‖ ∂volume) =
              fun a => mehlerKernel ρ z a := by
            funext a
            have hnn : ∀ v : Fin (M + 1) → ℝ,
                ‖F (a, v)‖ = mehlerKernel ρ z a * halfDensity ρ a v := by
              intro v
              dsimp [F]
              rw [abs_of_nonneg (mul_nonneg (le_of_lt (mehlerKernel_pos hρ z a))
                (le_of_lt (halfDensity_pos hρ a v)))]
            simp_rw [hnn]
            rw [integral_const_mul, (ih a).2]
            ring
          rw [hnorm]
          exact integrable_mehlerKernel hρ z
      have hint : Integrable (fun u : Fin (M + 2) → ℝ => halfDensity ρ z u) volume := by
        rw [← hcomp]
        exact hmp.integrable_comp_of_integrable hF_int
      refine ⟨hint, ?_⟩
      have hprod_int : (∫ q : ℝ × (Fin (M + 1) → ℝ), F q ∂(volume.prod volume)) = 1 := by
        rw [integral_prod F hF_int]
        have hinner : ∀ a : ℝ,
            (∫ v : Fin (M + 1) → ℝ, F (a, v) ∂volume) = mehlerKernel ρ z a := by
          intro a
          dsimp [F]
          rw [integral_const_mul, (ih a).2]
          ring
        simp_rw [hinner]
        exact mehlerKernel_integral hρ z
      rw [← hcomp]
      change (∫ u : Fin (M + 2) → ℝ, F (e u)) = 1
      exact (hmp.integral_comp' (g := F)).trans hprod_int

theorem halfDensity_integral {ρ : ℝ} (hρ : ρ ^ 2 < 1) {M : ℕ} (z : ℝ) :
    (∫ u : Fin (M + 1) → ℝ, halfDensity ρ z u) = 1 :=
  (halfDensity_integral_and_integrable hρ M z).2

theorem integrable_halfDensity {ρ : ℝ} (hρ : ρ ^ 2 < 1) {M : ℕ} (z : ℝ) :
    Integrable (fun u : Fin (M + 1) → ℝ => halfDensity ρ z u) volume :=
  (halfDensity_integral_and_integrable hρ M z).1

/-! ## Measurability -/

lemma measurable_halfSeq_apply {M : ℕ} (j : ℕ) :
    Measurable (fun p : ℝ × (Fin (M + 1) → ℝ) => halfSeq p.1 p.2 j) := by
  by_cases h0 : j = 0
  · simp only [halfSeq, dif_pos h0]
    exact measurable_fst
  · by_cases hj : j ≤ M + 1
    · simp only [halfSeq, dif_neg h0, dif_pos hj]
      have hcomp : Measurable (fun u : Fin (M + 1) → ℝ => u ⟨j - 1, by omega⟩) :=
        measurable_pi_apply _
      exact hcomp.comp measurable_snd
    · simp only [halfSeq, dif_neg h0, dif_neg hj]
      exact measurable_const

set_option maxHeartbeats 800000 in
-- The finite product over `Fin M` and the pair-map measurability elaborate slowly.
lemma measurable_halfDensity (ρ : ℝ) (hρ : ρ ^ 2 < 1) {M : ℕ} :
    Measurable (fun p : ℝ × (Fin (M + 1) → ℝ) => halfDensity ρ p.1 p.2) := by
  have hK : Measurable (fun q : ℝ × ℝ => mehlerKernel ρ q.1 q.2) := by
    unfold mehlerKernel
    have hden : 1 - ρ ^ 2 ≠ 0 := by linarith
    fun_prop
  unfold halfDensity
  exact (hK.comp (by fun_prop : Measurable fun p : ℝ × (Fin (M + 1) → ℝ) =>
      (p.1, p.2 0))).mul
    (Finset.measurable_prod _ (fun j hj =>
      hK.comp (by fun_prop : Measurable fun p : ℝ × (Fin (M + 1) → ℝ) =>
        (p.2 j.castSucc, p.2 j.succ))))

lemma measurable_halfStrangWeight (ε : ℝ) (V : ℝ → ℝ) (hV : Measurable V) {M : ℕ} :
    Measurable (fun p : ℝ × (Fin (M + 1) → ℝ) => halfStrangWeight ε V p.1 p.2) := by
  unfold halfStrangWeight strangWeight
  refine Real.continuous_exp.measurable.comp ?_
  have hcoord : ∀ k : ℕ, Measurable (fun p : ℝ × (Fin (M + 1) → ℝ) =>
      V (halfSeq p.1 p.2 k)) :=
    fun k => hV.comp (measurable_halfSeq_apply k)
  have hsum : Measurable (fun p : ℝ × (Fin (M + 1) → ℝ) =>
      (Finset.Icc 1 (M + 1 - 1)).sum (fun j => ε * V (halfSeq p.1 p.2 j))) :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul (hcoord j))
  exact (((measurable_const.mul (hcoord 0)).add hsum).add
    (measurable_const.mul (hcoord (M + 1)))).neg

lemma measurable_halfWeightDensity (ρ : ℝ) (hρ : ρ ^ 2 < 1) (ε : ℝ) (V : ℝ → ℝ)
    (hV : Measurable V) {M : ℕ} :
    Measurable (fun p : ℝ × (Fin (M + 1) → ℝ) => halfWeightDensity ρ ε V p.1 p.2) :=
  (measurable_halfDensity ρ hρ).mul (measurable_halfStrangWeight ε V hV)

lemma halfStrangWeight_le_floor {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {M : ℕ}
    (hfloor : ∀ x, m ≤ V x) (z : ℝ) (u : Fin (M + 1) → ℝ) :
    halfStrangWeight ε V z u ≤ Real.exp (-(ε * ((M + 1 : ℕ) : ℝ) * m)) := by
  unfold halfStrangWeight
  exact BookProof.WeightedPathMeasure.strangWeight_le_of_floor (N := M + 1)
    hε V (by omega) hfloor (halfSeq z u)

lemma halfWeightDensity_le_floor {ρ : ℝ} (hρ : ρ ^ 2 < 1) {ε m : ℝ} (hε : 0 ≤ ε)
    (V : ℝ → ℝ) {M : ℕ} (hfloor : ∀ x, m ≤ V x) (z : ℝ) (u : Fin (M + 1) → ℝ) :
    halfWeightDensity ρ ε V z u ≤
      Real.exp (-(ε * ((M + 1 : ℕ) : ℝ) * m)) * halfDensity ρ z u := by
  unfold halfWeightDensity
  calc halfDensity ρ z u * halfStrangWeight ε V z u
      = halfStrangWeight ε V z u * halfDensity ρ z u := by ring
    _ ≤ Real.exp (-(ε * ((M + 1 : ℕ) : ℝ) * m)) * halfDensity ρ z u :=
        mul_le_mul_of_nonneg_right (halfStrangWeight_le_floor hε V hfloor z u)
          (le_of_lt (halfDensity_pos hρ z u))

lemma integrable_halfDensity_prod (μ : Measure ℝ) [IsFiniteMeasure μ] {ρ : ℝ}
    (hρ : ρ ^ 2 < 1) {M : ℕ} :
    Integrable (fun p : ℝ × (Fin (M + 1) → ℝ) => halfDensity ρ p.1 p.2)
      (μ.prod volume) := by
  refine (integrable_prod_iff (measurable_halfDensity ρ hρ).aestronglyMeasurable).2
    ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z => integrable_halfDensity hρ z
  · have hnorm : (fun z : ℝ =>
        ∫ u : Fin (M + 1) → ℝ, ‖halfDensity ρ z u‖ ∂volume) = fun _ => (1 : ℝ) := by
      funext z
      have hfun : (fun u : Fin (M + 1) → ℝ => ‖halfDensity ρ z u‖) =
          fun u => halfDensity ρ z u := by
        funext u
        rw [Real.norm_eq_abs, abs_of_pos (halfDensity_pos hρ z u)]
      rw [hfun, halfDensity_integral hρ z]
    rw [hnorm]
    exact integrable_const 1

lemma integrable_halfWeightDensity_prod (μ : Measure ℝ) [IsFiniteMeasure μ] {ρ : ℝ}
    (hρ : ρ ^ 2 < 1) {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) (hV : Measurable V)
    {M : ℕ} (hfloor : ∀ x, m ≤ V x) :
    Integrable (fun p : ℝ × (Fin (M + 1) → ℝ) => halfWeightDensity ρ ε V p.1 p.2)
      (μ.prod volume) := by
  have hdom := (integrable_halfDensity_prod μ hρ (M := M)).const_mul
    (Real.exp (-(ε * ((M + 1 : ℕ) : ℝ) * m)))
  refine Integrable.mono' hdom (measurable_halfWeightDensity ρ hρ ε V hV).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_of_pos (halfWeightDensity_pos hρ ε V p.1 p.2)]
  exact halfWeightDensity_le_floor hρ hε V hfloor p.1 p.2

set_option maxHeartbeats 800000 in
-- The pair-map measurability unfolds the finite product; use a higher heartbeat limit.
lemma integrable_halfDensity_pair (μ : Measure ℝ) [IsFiniteMeasure μ] {ρ : ℝ}
    (hρ : ρ ^ 2 < 1) {M : ℕ} :
    Integrable (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
      halfDensity ρ p.1 p.2.1 * halfDensity ρ p.1 p.2.2)
      (μ.prod (volume.prod volume)) := by
  let Y := Fin (M + 1) → ℝ
  have hmeas : Measurable (fun p : ℝ × (Y × Y) =>
      halfDensity ρ p.1 p.2.1 * halfDensity ρ p.1 p.2.2) := by
    let g1 : ℝ × (Y × Y) → ℝ × Y := fun p => (p.1, p.2.1)
    let g2 : ℝ × (Y × Y) → ℝ × Y := fun p => (p.1, p.2.2)
    have hg1 : Measurable g1 := by fun_prop
    have hg2 : Measurable g2 := by fun_prop
    have h1 : Measurable (fun p : ℝ × (Y × Y) => halfDensity ρ p.1 p.2.1) :=
      Measurable.comp (f := g1) (g := fun q : ℝ × Y => halfDensity ρ q.1 q.2)
        (measurable_halfDensity ρ hρ (M := M)) hg1
    have h2 : Measurable (fun p : ℝ × (Y × Y) => halfDensity ρ p.1 p.2.2) :=
      Measurable.comp (f := g2) (g := fun q : ℝ × Y => halfDensity ρ q.1 q.2)
        (measurable_halfDensity ρ hρ (M := M)) hg2
    exact h1.mul h2
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z =>
      (integrable_halfDensity hρ z).mul_prod (integrable_halfDensity hρ z)
  · have hnorm : (fun z : ℝ => ∫ w : Y × Y,
        ‖halfDensity ρ z w.1 * halfDensity ρ z w.2‖ ∂(volume.prod volume)) =
        fun _ => (1 : ℝ) := by
      funext z
      have hfun : (fun w : Y × Y =>
          ‖halfDensity ρ z w.1 * halfDensity ρ z w.2‖) =
          fun w => halfDensity ρ z w.1 * halfDensity ρ z w.2 := by
        funext w
        rw [Real.norm_eq_abs,
          abs_of_pos (mul_pos (halfDensity_pos hρ z w.1) (halfDensity_pos hρ z w.2))]
      rw [hfun]
      rw [integral_prod_mul (fun u : Y => halfDensity ρ z u)
        (fun v : Y => halfDensity ρ z v)]
      rw [halfDensity_integral hρ z]
      norm_num
    rw [hnorm]
    exact integrable_const 1

set_option maxHeartbeats 800000 in
-- The pair-map measurability unfolds the finite product; use a higher heartbeat limit.
lemma integrable_halfWeightDensity_pair (μ : Measure ℝ) [IsFiniteMeasure μ] {ρ : ℝ}
    (hρ : ρ ^ 2 < 1) {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) (hV : Measurable V)
    {M : ℕ} (hfloor : ∀ x, m ≤ V x) :
    Integrable (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
      halfWeightDensity ρ ε V p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.2)
      (μ.prod (volume.prod volume)) := by
  let Y := Fin (M + 1) → ℝ
  let K := Real.exp (-(ε * ((M + 1 : ℕ) : ℝ) * m))
  have hmeas : Measurable (fun p : ℝ × (Y × Y) =>
      halfWeightDensity ρ ε V p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.2) := by
    let g1 : ℝ × (Y × Y) → ℝ × Y := fun p => (p.1, p.2.1)
    let g2 : ℝ × (Y × Y) → ℝ × Y := fun p => (p.1, p.2.2)
    have hg1 : Measurable g1 := by fun_prop
    have hg2 : Measurable g2 := by fun_prop
    have h1 : Measurable (fun p : ℝ × (Y × Y) => halfWeightDensity ρ ε V p.1 p.2.1) :=
      Measurable.comp (f := g1)
        (g := fun q : ℝ × Y => halfWeightDensity ρ ε V q.1 q.2)
        (measurable_halfWeightDensity ρ hρ ε V hV (M := M)) hg1
    have h2 : Measurable (fun p : ℝ × (Y × Y) => halfWeightDensity ρ ε V p.1 p.2.2) :=
      Measurable.comp (f := g2)
        (g := fun q : ℝ × Y => halfWeightDensity ρ ε V q.1 q.2)
        (measurable_halfWeightDensity ρ hρ ε V hV (M := M)) hg2
    exact h1.mul h2
  have hdom := (integrable_halfDensity_pair μ hρ (M := M)).const_mul (K * K)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  have hp1 := le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.1)
  have hp2 := le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1 hp2)]
  have hb1 := halfWeightDensity_le_floor hρ hε V hfloor p.1 p.2.1
  have hb2 := halfWeightDensity_le_floor hρ hε V hfloor p.1 p.2.2
  calc halfWeightDensity ρ ε V p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.2
      ≤ (K * halfDensity ρ p.1 p.2.1) * (K * halfDensity ρ p.1 p.2.2) :=
        mul_le_mul hb1 hb2 hp2 (mul_nonneg (le_of_lt (Real.exp_pos _))
          (le_of_lt (halfDensity_pos hρ p.1 p.2.1)))
    _ = K * K * (halfDensity ρ p.1 p.2.1 * halfDensity ρ p.1 p.2.2) := by ring

/-! ## Factorization of the full Strang weight -/

private lemma slab_left_eq_reverse_halfSeq {M : ℕ} (z : ℝ) (u v : Fin (M + 1) → ℝ) :
    ∀ j ∈ ({0} : Finset ℕ) ∪ Finset.Icc 1 (M + 1 - 1),
      slabSeq z u v j = halfSeq z u (M + 1 - j) := by
  intro j hj
  rcases Finset.mem_union.mp hj with h0 | hmid
  · have hj0 : j = 0 := Finset.mem_singleton.mp h0
    subst hj0
    simp [slabSeq, halfSeq]
  · simp only [Finset.mem_Icc] at hmid
    have h1 : 1 ≤ j := hmid.1
    have h2 : j ≤ M + 1 - 1 := hmid.2
    have hlt : j < M + 1 := by omega
    rw [slabSeq_of_lt z u v hlt]
    unfold halfSeq
    have hjne : M + 1 - j ≠ 0 := by omega
    have hle : M + 1 - j ≤ M + 1 := by omega
    simp only [dif_neg hjne, dif_pos hle]
    congr 1
    ext
    simp
    omega

private lemma slab_right_eq_reverse_halfSeq {M : ℕ} (z : ℝ) (u v : Fin (M + 1) → ℝ) :
    ∀ j ∈ ({0} : Finset ℕ) ∪ Finset.Icc 1 (M + 1 - 1),
      slabSeq z u v (M + 1 + (M + 1 - j)) = halfSeq z v (M + 1 - j) := by
  intro j hj
  rcases Finset.mem_union.mp hj with h0 | hmid
  · have hj0 : j = 0 := Finset.mem_singleton.mp h0
    subst hj0
    have harg : M + 1 + (M + 1 - 0) = 2 * (M + 1) := by omega
    rw [harg]
    have hnotlt : ¬ (2 * (M + 1) < M + 1) := by omega
    have hnotmid : ¬ (2 * (M + 1) = M + 1) := by omega
    have hle : 2 * (M + 1) ≤ 2 * (M + 1) := le_refl _
    simp only [slabSeq, dif_neg hnotlt, dif_neg hnotmid, dif_pos hle]
    have hne : M + 1 - 0 ≠ 0 := by omega
    have hle' : M + 1 - 0 ≤ M + 1 := by omega
    simp only [halfSeq, dif_neg hne, dif_pos hle']
    congr 1
    ext
    simp
    omega
  · simp only [Finset.mem_Icc] at hmid
    have h1 : 1 ≤ j := hmid.1
    have h2 : j ≤ M + 1 - 1 := hmid.2
    have hk1 : 1 ≤ M + 1 - j := by omega
    have hk2 : M + 1 - j ≤ M + 1 := by omega
    rw [slabSeq_of_right z u v hk1 hk2]
    unfold halfSeq
    have hjne : M + 1 - j ≠ 0 := by omega
    have hle : M + 1 - j ≤ M + 1 := by omega
    simp only [dif_neg hjne, dif_pos hle]

/-- **Strang weight factorizes across the middle slice of the slab path.** -/
theorem strangWeight_slabSeq (ε : ℝ) (V : ℝ → ℝ) {M : ℕ}
    (z : ℝ) (u v : Fin (M + 1) → ℝ) :
    strangWeight ε V (2 * (M + 1)) (slabSeq z u v) =
      halfStrangWeight ε V z u * halfStrangWeight ε V z v := by
  have hL : 1 ≤ M + 1 := by omega
  rw [strangWeight_reflection_factor ε V hL (slabSeq z u v)]
  have hleft : strangWeight ε V (M + 1) (slabSeq z u v) = halfStrangWeight ε V z u := by
    have hrev : halfStrangWeight ε V z u =
        strangWeight ε V (M + 1) (fun j => halfSeq z u (M + 1 - j)) := by
      unfold halfStrangWeight
      exact (strangWeight_reverse ε V (halfSeq z u)).symm
    rw [hrev]
    refine strangWeight_congr ε V (M + 1) ?_ ?_ ?_
    · exact slab_left_eq_reverse_halfSeq z u v 0
        (Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl))
    · simp [slabSeq, halfSeq]
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact slab_left_eq_reverse_halfSeq z u v j (Finset.mem_union_right _ (Finset.mem_Icc.mpr hj))
  have hright : strangWeight ε V (M + 1)
      (fun j => slabSeq z u v (M + 1 + (M + 1 - j))) = halfStrangWeight ε V z v := by
    have hrev : halfStrangWeight ε V z v =
        strangWeight ε V (M + 1) (fun j => halfSeq z v (M + 1 - j)) := by
      unfold halfStrangWeight
      exact (strangWeight_reverse ε V (halfSeq z v)).symm
    rw [hrev]
    refine strangWeight_congr ε V (M + 1) ?_ ?_ ?_
    · exact slab_right_eq_reverse_halfSeq z u v 0
        (Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl))
    · simp [slabSeq, halfSeq]
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact slab_right_eq_reverse_halfSeq z u v j (Finset.mem_union_right _ (Finset.mem_Icc.mpr hj))
  rw [hleft, hright]

/-! ## The weighted slab measure -/

/-- The NNReal-valued half weight used as the DLS factor `g` in `fkWeightedMeasure`. -/
def halfWeightNN (ρ : ℝ) (ε : ℝ) (V : ℝ → ℝ) {M : ℕ}
    (z : ℝ) (u : Fin (M + 1) → ℝ) : ℝ≥0 :=
  Real.toNNReal (halfWeightDensity ρ ε V z u)

lemma measurable_halfWeightNN (ρ : ℝ) (hρ : ρ ^ 2 < 1) (ε : ℝ) (V : ℝ → ℝ)
    (hV : Measurable V) {M : ℕ} :
    Measurable (Function.uncurry (fun (z : ℝ) (u : Fin (M + 1) → ℝ) =>
      halfWeightNN ρ ε V z u)) := by
  have hreal := measurable_halfWeightDensity (M := M) ρ hρ ε V hV
  have hnn : Measurable (Real.toNNReal : ℝ → ℝ≥0) := by fun_prop
  exact hnn.comp hreal

/-- The finite-`N` weighted slab measure on boundary × (past half × future half). -/
def weightedSlabMeasure (μ : Measure ℝ) (ρ : ℝ) (_hρ : ρ ^ 2 < 1) (ε : ℝ)
    (V : ℝ → ℝ) (M : ℕ) :
    Measure (ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ))) :=
  fkWeightedMeasure μ volume (fun (z : ℝ) (u : Fin (M + 1) → ℝ) => halfWeightNN ρ ε V z u)

/-- The weighted slab measure is `withDensity` of the free slab base by the Strang weight of the
assembled `2(M+1)`-step path. -/
theorem weightedSlabMeasure_eq_withDensity_strangWeight
    (μ : Measure ℝ) (ρ : ℝ) (hρ : ρ ^ 2 < 1) (ε : ℝ) (V : ℝ → ℝ) {M : ℕ} :
    weightedSlabMeasure μ ρ hρ ε V M =
      (μ.prod (volume.prod volume)).withDensity
        (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
          ENNReal.ofReal ((halfDensity ρ p.1 p.2.1 * halfDensity ρ p.1 p.2.2) *
            strangWeight ε V (2 * (M + 1)) (slabSeq p.1 p.2.1 p.2.2))) := by
  unfold weightedSlabMeasure fkWeightedMeasure fkMeasure
  have hfun : (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
      ((halfWeightNN ρ ε V p.1 p.2.1 * halfWeightNN ρ ε V p.1 p.2.2 : ℝ≥0) : ENNReal)) =
      (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
        ENNReal.ofReal ((halfDensity ρ p.1 p.2.1 * halfDensity ρ p.1 p.2.2) *
          strangWeight ε V (2 * (M + 1)) (slabSeq p.1 p.2.1 p.2.2))) := by
    funext p
    rw [ENNReal.coe_nnreal_eq]
    congr 1
    have h1 : (halfWeightNN ρ ε V p.1 p.2.1 : ℝ) = halfWeightDensity ρ ε V p.1 p.2.1 :=
      Real.coe_toNNReal _ (le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.1))
    have h2 : (halfWeightNN ρ ε V p.1 p.2.2 : ℝ) = halfWeightDensity ρ ε V p.1 p.2.2 :=
      Real.coe_toNNReal _ (le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.2))
    rw [NNReal.coe_mul, h1, h2]
    dsimp [halfWeightDensity]
    rw [strangWeight_slabSeq ε V p.1 p.2.1 p.2.2]
    ring
  rw [hfun]

/-- **Finite-`N` weighted OS inequality with the exact uniform schedule.**  For an observable `F`
of one half-space (`boundary × Fin (M+1) → ℝ`), the reflected OS form against the Strang-weighted
slab measure is nonnegative. -/
theorem finiteN_weighted_OS
    (μ : Measure ℝ) [SFinite μ]
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) (ε : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    {M : ℕ}
    (F : ℝ → (Fin (M + 1) → ℝ) → ℝ)
    (hF : Integrable (Function.uncurry (fun (z : ℝ) (y : Fin (M + 1) → ℝ) =>
      F z y * halfWeightDensity ρ ε V z y)) (μ.prod volume))
    (h2 : Integrable (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
      (F p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.1) *
        (F p.1 p.2.2 * halfWeightDensity ρ ε V p.1 p.2.2))
      (μ.prod (volume.prod volume))) :
    0 ≤ ∫ p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)),
      F p.1 p.2.1 * F p.1 p.2.2 ∂(weightedSlabMeasure μ ρ hρ ε V M) := by
  unfold weightedSlabMeasure
  refine fkWeighted_reflectionPositive μ volume
    (fun (z : ℝ) (u : Fin (M + 1) → ℝ) => halfWeightNN ρ ε V z u)
    (measurable_halfWeightNN ρ hρ ε V hV) F ?_ ?_
  · have hEq : Function.uncurry (fun (z : ℝ) (y : Fin (M + 1) → ℝ) =>
        F z y * (halfWeightNN ρ ε V z y : ℝ)) =
        Function.uncurry (fun (z : ℝ) (y : Fin (M + 1) → ℝ) =>
          F z y * halfWeightDensity ρ ε V z y) := by
      funext p
      dsimp [Function.uncurry]
      have hv : (halfWeightNN ρ ε V p.1 p.2 : ℝ) = halfWeightDensity ρ ε V p.1 p.2 :=
        Real.coe_toNNReal _ (le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2))
      rw [hv]
    rw [hEq]
    exact hF
  · have hEq : (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
        (F p.1 p.2.1 * (halfWeightNN ρ ε V p.1 p.2.1 : ℝ)) *
          (F p.1 p.2.2 * (halfWeightNN ρ ε V p.1 p.2.2 : ℝ))) =
        (fun p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)) =>
          (F p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.1) *
            (F p.1 p.2.2 * halfWeightDensity ρ ε V p.1 p.2.2)) := by
      funext p
      have hv1 : (halfWeightNN ρ ε V p.1 p.2.1 : ℝ) =
          halfWeightDensity ρ ε V p.1 p.2.1 :=
        Real.coe_toNNReal _ (le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.1))
      have hv2 : (halfWeightNN ρ ε V p.1 p.2.2 : ℝ) =
          halfWeightDensity ρ ε V p.1 p.2.2 :=
        Real.coe_toNNReal _ (le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.2))
      rw [hv1, hv2]
    rw [hEq]
    exact h2

/-- **Bounded-observable finite-`N` weighted OS inequality.**  If `V` is bounded below by `m`
and `F` is measurable and bounded by `C`, both integrability hypotheses of
`finiteN_weighted_OS` follow from the Gaussian half-density normalization. -/
theorem finiteN_weighted_OS_of_bounded
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) {ε m : ℝ} (hε : 0 ≤ ε)
    (V : ℝ → ℝ) (hV : Measurable V) {M : ℕ} (hfloor : ∀ x, m ≤ V x)
    (F : ℝ → (Fin (M + 1) → ℝ) → ℝ)
    (hFmeas : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0 ≤ C) (hFbound : ∀ z y, |F z y| ≤ C) :
    0 ≤ ∫ p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)),
      F p.1 p.2.1 * F p.1 p.2.2 ∂(weightedSlabMeasure μ ρ hρ ε V M) := by
  haveI : SFinite μ := inferInstance
  let Y := Fin (M + 1) → ℝ
  have hH : Integrable (fun q : ℝ × Y => halfWeightDensity ρ ε V q.1 q.2)
      (μ.prod volume) :=
    integrable_halfWeightDensity_prod μ hρ hε V hV hfloor
  have hFH : Integrable (fun q : ℝ × Y =>
      F q.1 q.2 * halfWeightDensity ρ ε V q.1 q.2) (μ.prod volume) := by
    have hmeas : Measurable (fun q : ℝ × Y =>
        F q.1 q.2 * halfWeightDensity ρ ε V q.1 q.2) :=
      (show Measurable (fun q : ℝ × Y => F q.1 q.2) from hFmeas).mul
        (measurable_halfWeightDensity ρ hρ ε V hV (M := M))
    refine Integrable.mono' (hH.const_mul C) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun q => ?_
    have hpos := le_of_lt (halfWeightDensity_pos hρ ε V q.1 q.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hFbound q.1 q.2) hpos
  have hHH : Integrable (fun p : ℝ × (Y × Y) =>
      halfWeightDensity ρ ε V p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.2)
      (μ.prod (volume.prod volume)) :=
    integrable_halfWeightDensity_pair μ hρ hε V hV hfloor
  have h2 : Integrable (fun p : ℝ × (Y × Y) =>
      (F p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.1) *
        (F p.1 p.2.2 * halfWeightDensity ρ ε V p.1 p.2.2))
      (μ.prod (volume.prod volume)) := by
    have hmeas1 : Measurable (fun p : ℝ × (Y × Y) =>
        F p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.1) := by
      have hFu : Measurable (fun p : ℝ × (Y × Y) => F p.1 p.2.1) :=
        hFmeas.comp (f := fun p : ℝ × (Y × Y) => (p.1, p.2.1)) (by fun_prop)
      have hHu : Measurable (fun p : ℝ × (Y × Y) =>
          halfWeightDensity ρ ε V p.1 p.2.1) :=
        Measurable.comp (f := fun p : ℝ × (Y × Y) => (p.1, p.2.1))
          (g := fun q : ℝ × Y => halfWeightDensity ρ ε V q.1 q.2)
          (measurable_halfWeightDensity ρ hρ ε V hV (M := M)) (by fun_prop)
      exact hFu.mul hHu
    have hmeas2 : Measurable (fun p : ℝ × (Y × Y) =>
        F p.1 p.2.2 * halfWeightDensity ρ ε V p.1 p.2.2) := by
      have hFv : Measurable (fun p : ℝ × (Y × Y) => F p.1 p.2.2) :=
        hFmeas.comp (f := fun p : ℝ × (Y × Y) => (p.1, p.2.2)) (by fun_prop)
      have hHv : Measurable (fun p : ℝ × (Y × Y) =>
          halfWeightDensity ρ ε V p.1 p.2.2) :=
        Measurable.comp (f := fun p : ℝ × (Y × Y) => (p.1, p.2.2))
          (g := fun q : ℝ × Y => halfWeightDensity ρ ε V q.1 q.2)
          (measurable_halfWeightDensity ρ hρ ε V hV (M := M)) (by fun_prop)
      exact hFv.mul hHv
    refine Integrable.mono' (hHH.const_mul (C * C)) (hmeas1.mul hmeas2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    have hp1 := le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.1)
    have hp2 := le_of_lt (halfWeightDensity_pos hρ ε V p.1 p.2.2)
    rw [Real.norm_eq_abs]
    have hprod : |(F p.1 p.2.1 * halfWeightDensity ρ ε V p.1 p.2.1) *
        (F p.1 p.2.2 * halfWeightDensity ρ ε V p.1 p.2.2)| =
        |F p.1 p.2.1| * halfWeightDensity ρ ε V p.1 p.2.1 *
          (|F p.1 p.2.2| * halfWeightDensity ρ ε V p.1 p.2.2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
    rw [hprod]
    have hle1 : |F p.1 p.2.1| * halfWeightDensity ρ ε V p.1 p.2.1 ≤
        C * halfWeightDensity ρ ε V p.1 p.2.1 :=
      mul_le_mul_of_nonneg_right (hFbound p.1 p.2.1) hp1
    have hle2 : |F p.1 p.2.2| * halfWeightDensity ρ ε V p.1 p.2.2 ≤
        C * halfWeightDensity ρ ε V p.1 p.2.2 :=
      mul_le_mul_of_nonneg_right (hFbound p.1 p.2.2) hp2
    have hright : 0 ≤ |F p.1 p.2.2| * halfWeightDensity ρ ε V p.1 p.2.2 :=
      mul_nonneg (abs_nonneg _) hp2
    have hleft : 0 ≤ C * halfWeightDensity ρ ε V p.1 p.2.1 :=
      mul_nonneg hC hp1
    have hstep := mul_le_mul hle1 hle2 hright hleft
    calc |F p.1 p.2.1| * halfWeightDensity ρ ε V p.1 p.2.1 *
          (|F p.1 p.2.2| * halfWeightDensity ρ ε V p.1 p.2.2)
        ≤ (C * halfWeightDensity ρ ε V p.1 p.2.1) *
          (C * halfWeightDensity ρ ε V p.1 p.2.2) := hstep
      _ = C * C * (halfWeightDensity ρ ε V p.1 p.2.1 *
          halfWeightDensity ρ ε V p.1 p.2.2) := by ring
  exact finiteN_weighted_OS μ ρ hρ ε V hV F hFH h2

/-- **Finite-`N` weighted OS quadratic form for finite linear combinations.**  A finite
combination of bounded measurable observables again obeys the weighted OS inequality. -/
theorem finiteN_weighted_OS_bounded_combination
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) {ε m : ℝ} (hε : 0 ≤ ε)
    (V : ℝ → ℝ) (hV : Measurable V) {M : ℕ} (hfloor : ∀ x, m ≤ V x)
    {ι : Type*} [Fintype ι]
    (F : ι → ℝ → (Fin (M + 1) → ℝ) → ℝ)
    (hFmeas : ∀ i, Measurable (Function.uncurry (F i)))
    {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i) (hFbound : ∀ i z y, |F i z y| ≤ C i)
    (c : ι → ℝ) :
    0 ≤ ∫ p : ℝ × ((Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)),
      (∑ i, c i * F i p.1 p.2.1) * (∑ j, c j * F j p.1 p.2.2)
      ∂(weightedSlabMeasure μ ρ hρ ε V M) := by
  let G : ℝ → (Fin (M + 1) → ℝ) → ℝ := fun z y => ∑ i, c i * F i z y
  have hGmeas : Measurable (Function.uncurry G) := by
    have hfun : Function.uncurry G =
        fun p : ℝ × (Fin (M + 1) → ℝ) => ∑ i, c i * F i p.1 p.2 := by
      funext p
      rfl
    rw [hfun]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (hFmeas i))
  have hGbound : ∀ z y, |G z y| ≤ ∑ i, |c i| * C i := by
    intro z y
    unfold G
    calc |∑ i, c i * F i z y| ≤ ∑ i, |c i * F i z y| :=
          Finset.abs_sum_le_sum_abs (fun i => c i * F i z y) Finset.univ
      _ ≤ ∑ i, |c i| * C i := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hFbound i z y) (abs_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ i, |c i| * C i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC i)
  have h := finiteN_weighted_OS_of_bounded μ ρ hρ hε V hV hfloor G hGmeas
    hsum_nonneg hGbound
  simpa [G] using h

/-! ## Uniform schedule `ρ = exp(-T / N)` -/

/-- The fixed uniform schedule on `N = 2(M+1)` steps with step `T / N`. -/
def uniformSlabRho (T : ℝ) (M : ℕ) : ℝ :=
  Real.exp (-(T / ((2 * (M + 1) : ℕ) : ℝ)))

lemma uniformSlabRho_sq_lt_one {T : ℝ} (hT : 0 < T) (M : ℕ) :
    (uniformSlabRho T M) ^ 2 < 1 := by
  have hNpos : (0 : ℝ) < ((2 * (M + 1) : ℕ) : ℝ) := by positivity
  have hx : 0 < T / ((2 * (M + 1) : ℕ) : ℝ) := div_pos hT hNpos
  have hsum : -(T / ((2 * (M + 1) : ℕ) : ℝ)) + -(T / ((2 * (M + 1) : ℕ) : ℝ)) < 0 := by
    linarith
  have hsq : (uniformSlabRho T M) ^ 2 =
      Real.exp (-(T / ((2 * (M + 1) : ℕ) : ℝ)) + -(T / ((2 * (M + 1) : ℕ) : ℝ))) := by
    dsimp [uniformSlabRho]
    rw [sq, Real.exp_add]
  rw [hsq, Real.exp_lt_one_iff]
  exact hsum

end BookProof.FiniteNOS
