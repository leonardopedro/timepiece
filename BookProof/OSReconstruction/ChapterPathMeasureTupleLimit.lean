import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureMarginal

/-!
# ChapterPathMeasureTupleLimit — fixed-time limits of finite bridge laws

This module passes from the exact finite-tuple marginal identity for the uniform schedule
(`pathMeasure_uniform_tuple_marginal`) to the measure-level limit at fixed continuum times.
The main statement `tendsto_uniform_tuple_integral` integrates every bounded measurable
compactly supported test function against a selected finite tuple of uniform-schedule
coordinates and takes the limit to `contBridgeLaw` at the limiting ordered times.

The proof uses joint continuity of the Mehler density in its parameter and coordinates,
a uniform product bound on compact boxes, and dominated convergence.
-/

set_option maxHeartbeats 1200000

noncomputable section

namespace BookProof.PathMeasureTupleLimit

open MeasureTheory Filter Topology
open BookProof.PathMeasureMarginal
open BookProof.MehlerTransitionDensity
open BookProof.FinitePathMeasure

/-- Joint continuity of the Mehler kernel in the parameter and both coordinates on the
    domain `ρ² < 1`. -/
lemma continuousOn_mehlerKernel_joint :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => mehlerKernel p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 < 1} := by
  intro p hp
  change p.1 ^ 2 < 1 at hp
  unfold mehlerKernel
  have hden : 0 < Real.pi * (1 - p.1 ^ 2) := mul_pos Real.pi_pos (by linarith [hp])
  have hne : 1 - p.1 ^ 2 ≠ 0 := by linarith [hp]
  have hpi : Real.pi * (1 - p.1 ^ 2) ≠ 0 := ne_of_gt hden
  have hsqrt : Real.sqrt (Real.pi * (1 - p.1 ^ 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      (Real.sqrt (Real.pi * (1 - q.1 ^ 2)))⁻¹ *
        Real.exp (-(q.2.2 - q.1 * q.2.1) ^ 2 / (1 - q.1 ^ 2))) p := by
    fun_prop (disch := assumption)
  exact hcont.continuousWithinAt

/-- Continuity of the bridge parameters in the time vector. -/
lemma continuous_contBridgeParams {r : ℕ} :
    Continuous (fun t : Fin (r + 1) → ℝ => contBridgeParams t) := by
  refine continuous_pi ?_
  intro i
  refine Fin.cases ?_ ?_ i
  · simp only [contBridgeParams, Fin.cons_zero]
    exact Real.continuous_exp.comp (continuous_apply 0).neg
  · intro j
    simp only [contBridgeParams, Fin.cons_succ]
    exact Real.continuous_exp.comp
      (((continuous_apply j.succ).sub (continuous_apply j.castSucc)).neg)

/-- Joint continuity of the tuple Mehler density in its parameter vector and coordinates. -/
lemma continuousOn_mehlerTupleDensity (x : ℝ) {r : ℕ} :
    ContinuousOn (fun p : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) =>
      mehlerTupleDensity x p.1 p.2)
      {p : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (p.1 i) ^ 2 < 1} := by
  intro p hp
  unfold mehlerTupleDensity
  have hfirst : ContinuousWithinAt (fun q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) =>
      mehlerKernel (q.1 0) x (q.2 0))
      {q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (q.1 i) ^ 2 < 1} p := by
    have hmap : Continuous (fun q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) =>
        (q.1 0, x, q.2 0)) := by fun_prop
    exact continuousOn_mehlerKernel_joint.comp hmap.continuousOn
      (by intro q hq; exact hq 0) |>.continuousWithinAt hp
  have hprod : ContinuousWithinAt (fun q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) =>
      ∏ i : Fin r, mehlerKernel (q.1 i.succ) (q.2 i.castSucc) (q.2 i.succ))
      {q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (q.1 i) ^ 2 < 1} p := by
    have hcont_on : ContinuousOn (fun q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) =>
        ∏ i : Fin r, mehlerKernel (q.1 i.succ) (q.2 i.castSucc) (q.2 i.succ))
        {q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (q.1 i) ^ 2 < 1} := by
      apply continuousOn_finset_prod
      intro i _
      have hmap : Continuous (fun q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) =>
          (q.1 i.succ, q.2 i.castSucc, q.2 i.succ)) := by fun_prop
      exact continuousOn_mehlerKernel_joint.comp hmap.continuousOn
        (by intro q hq; exact hq i.succ)
    exact hcont_on.continuousWithinAt hp
  exact hfirst.mul hprod

/-- Uniform product bound for the tuple density when each parameter is bounded by `c i`. -/
lemma mehlerTupleDensity_le_of_bound (x : ℝ) {r : ℕ} {a c : Fin (r + 1) → ℝ}
    (ha0 : ∀ i, 0 < a i) (hac : ∀ i, a i ≤ c i) (hc1 : ∀ i, c i < 1)
    (y : Fin (r + 1) → ℝ) :
    mehlerTupleDensity x a y ≤
      ∏ i : Fin (r + 1), (Real.sqrt (Real.pi * (1 - c i ^ 2)))⁻¹ := by
  let B : Fin (r + 1) → ℝ := fun i => (Real.sqrt (Real.pi * (1 - c i ^ 2)))⁻¹
  have hρ2 : ∀ i, (a i) ^ 2 < 1 := by
    intro i
    have hi0 := ha0 i
    have hic := hac i
    have hci := hc1 i
    nlinarith [sq_nonneg (a i)]
  have hB0 : ∀ i, 0 ≤ B i := fun i =>
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h0 : mehlerKernel (a 0) x (y 0) ≤ B 0 :=
    mehlerKernel_le_of_exp_bound (ha0 0) (hac 0) (hc1 0)
  have hprod : (∏ i : Fin r, mehlerKernel (a i.succ) (y i.castSucc) (y i.succ)) ≤
      ∏ i : Fin r, B i.succ := by
    apply Finset.prod_le_prod
    · intro i _
      exact le_of_lt (mehlerKernel_pos (hρ2 i.succ) _ _)
    · intro i _
      exact mehlerKernel_le_of_exp_bound (ha0 i.succ) (hac i.succ) (hc1 i.succ)
  have hnonneg : 0 ≤ ∏ i : Fin r, mehlerKernel (a i.succ) (y i.castSucc) (y i.succ) :=
    Finset.prod_nonneg (fun i _ => le_of_lt (mehlerKernel_pos (hρ2 i.succ) _ _))
  have hmul : mehlerKernel (a 0) x (y 0) *
      (∏ i : Fin r, mehlerKernel (a i.succ) (y i.castSucc) (y i.succ)) ≤ B 0 * ∏ i : Fin r, B i.succ :=
    mul_le_mul h0 hprod hnonneg (hB0 0)
  have hsplit : (∏ i : Fin (r + 1), B i) = B 0 * ∏ i : Fin r, B i.succ :=
    Fin.prod_univ_succ (fun i => B i)
  calc mehlerTupleDensity x a y
      = mehlerKernel (a 0) x (y 0) *
          ∏ i : Fin r, mehlerKernel (a i.succ) (y i.castSucc) (y i.succ) := rfl
    _ ≤ B 0 * ∏ i : Fin r, B i.succ := hmul
    _ = ∏ i : Fin (r + 1), B i := hsplit.symm

/-- The gap vector whose exponentials are the bridge parameters. -/
def bridgeGap {r : ℕ} (t : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cases (t 0) (fun j : Fin r => t j.succ - t j.castSucc)

lemma contBridgeParams_eq_exp_neg_gap {r : ℕ} (t : Fin (r + 1) → ℝ) :
    contBridgeParams t = fun i => Real.exp (-(bridgeGap t i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [contBridgeParams, bridgeGap]
  · intro j
    simp [contBridgeParams, bridgeGap]

lemma bridgeGap_pos {r : ℕ} {t : Fin (r + 1) → ℝ} (ht0 : 0 < t 0) (ht : StrictMono t) :
    ∀ i, 0 < bridgeGap t i := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa [bridgeGap] using ht0
  · intro j
    exact sub_pos.mpr (ht j.castSucc_lt_succ)

/-- Integrals against the finite-time bridge law converge along any sequence of ordered time
    vectors converging coordinatewise to an ordered time vector. -/
theorem tendsto_contBridgeLaw_integral {r : ℕ} (x : ℝ)
    (s : ℕ → Fin (r + 1) → ℝ) (t : Fin (r + 1) → ℝ) (ht0 : 0 < t 0)
    (ht : StrictMono t) (hs0 : ∀ n, 0 < s n 0) (hsmono : ∀ n, StrictMono (s n))
    (hlim : ∀ i, Tendsto (fun n : ℕ => s n i) atTop (𝓝 (t i)))
    (F : (Fin (r + 1) → ℝ) → ℝ) (hFmeas : Measurable F)
    {C R : ℝ} (hFb : ∀ y, |F y| ≤ C)
    (hFsupp : ∀ y, (∃ i, R < |y i|) → F y = 0) :
    Tendsto (fun n : ℕ => ∫ y : Fin (r + 1) → ℝ, F y ∂(contBridgeLaw x (s n)))
      atTop
      (𝓝 (∫ y : Fin (r + 1) → ℝ, F y ∂(contBridgeLaw x t))) := by
  classical
  let gap : Fin (r + 1) → ℝ := bridgeGap t
  have hgappos : ∀ i, 0 < gap i := bridgeGap_pos ht0 ht
  let c : Fin (r + 1) → ℝ := fun i => Real.exp (-(gap i / 2))
  have hc1 : ∀ i, c i < 1 := by
    intro i
    exact Real.exp_lt_one_iff.mpr (by linarith [hgappos i])
  let B : Fin (r + 1) → ℝ := fun i => (Real.sqrt (Real.pi * (1 - c i ^ 2)))⁻¹
  let Btot : ℝ := ∏ i : Fin (r + 1), B i
  have hBnnonneg : ∀ i, 0 ≤ B i := fun i => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBtot0 : 0 ≤ Btot := Finset.prod_nonneg (fun i _ => hBnnonneg i)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (F 0)) (hFb 0)
  -- Eventually each sequence parameter lies below the half-gap ceiling.
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i,
      0 < contBridgeParams (s n) i ∧ contBridgeParams (s n) i ≤ c i := by
    have hgap_lim : ∀ i, Tendsto (fun n : ℕ => bridgeGap (s n) i) atTop (𝓝 (gap i)) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [bridgeGap, gap] using hlim 0
      · intro j
        have h1 := hlim j.succ
        have h2 := hlim j.castSucc
        have hsub := h1.sub h2
        simpa [bridgeGap, gap] using hsub
    have hgt : ∀ᶠ n : ℕ in atTop, ∀ i, gap i / 2 < bridgeGap (s n) i := by
      rw [Filter.eventually_all]
      intro i
      exact (hgap_lim i).eventually (eventually_gt_nhds (half_lt_self (hgappos i)))
    filter_upwards [hgt] with n hn
    intro i
    constructor
    · rw [contBridgeParams_eq_exp_neg_gap]
      exact Real.exp_pos _
    · rw [contBridgeParams_eq_exp_neg_gap]
      dsimp [c]
      exact le_of_lt (Real.exp_lt_exp.mpr (by linarith [hn i]))
  -- Integrability of the dominating box function.
  let cube : Set (Fin (r + 1) → ℝ) := Set.univ.pi fun _ => Set.Icc (-R) R
  have hcube_meas : MeasurableSet cube :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  have hvol : (volume : Measure (Fin (r + 1) → ℝ)) cube ≠ ⊤ := by
    rw [show cube = Set.univ.pi (fun _ : Fin (r + 1) => Set.Icc (-R) R) from rfl,
      MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_ne_top (fun i _ => by simp [Real.volume_Icc])
  let bound : (Fin (r + 1) → ℝ) → ℝ :=
    Set.indicator cube (fun _ => C * Btot)
  have hbound_int : Integrable bound volume := by
    dsimp [bound]
    rw [integrable_indicator_iff hcube_meas]
    exact integrableOn_const hvol enorm_ne_top
  -- Pointwise density convergence.
  let a : Fin (r + 1) → ℝ := contBridgeParams t
  have ha_sq : ∀ i, (a i) ^ 2 < 1 := contBridgeParams_sq_lt_one ht0 ht
  have hmeas_ev : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun y : Fin (r + 1) → ℝ =>
        mehlerTupleDensity x (contBridgeParams (s n)) y * F y) volume := by
    apply Filter.Eventually.of_forall
    intro n
    have hn_sq := contBridgeParams_sq_lt_one (hs0 n) (hsmono n)
    exact ((measurable_mehlerTupleDensity x hn_sq).mul hFmeas).aestronglyMeasurable
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ y : Fin (r + 1) → ℝ ∂volume,
      ‖mehlerTupleDensity x (contBridgeParams (s n)) y * F y‖ ≤ bound y := by
    filter_upwards [hev] with n hn
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : y ∈ cube
    · have hdens := mehlerTupleDensity_le_of_bound x
        (fun i => (hn i).1) (fun i => (hn i).2) hc1 y
      have hnorm : |mehlerTupleDensity x (contBridgeParams (s n)) y| =
          mehlerTupleDensity x (contBridgeParams (s n)) y := by
        rw [abs_of_nonneg]
        exact mehlerTupleDensity_nonneg x
          (contBridgeParams_sq_lt_one (hs0 n) (hsmono n)) y
      rw [Real.norm_eq_abs, abs_mul, hnorm]
      have hboundy : bound y = C * Btot := by
        dsimp [bound]
        exact Set.indicator_of_mem hy _
      rw [hboundy, mul_comm C Btot]
      exact mul_le_mul hdens (hFb y) (abs_nonneg _) hBtot0
    · have hsupp : F y = 0 := by
        apply hFsupp
        have hnot : ¬ (∀ i, y i ∈ Set.Icc (-R) R) := by
          intro h
          apply hy
          simp only [cube, Set.mem_univ_pi]
          exact h
        push_neg at hnot
        obtain ⟨i, hi⟩ := hnot
        rcases not_and_or.mp hi with hlt | hgt
        · refine ⟨i, ?_⟩
          have hlt' : y i < -R := lt_of_not_ge hlt
          rcases le_total 0 (y i) with hpos | hneg
          · rw [abs_of_nonneg hpos]
            linarith
          · rw [abs_of_nonpos hneg]
            linarith
        · refine ⟨i, ?_⟩
          have hgt' : y i > R := lt_of_not_ge hgt
          rcases le_total 0 (y i) with hpos | hneg
          · rw [abs_of_nonneg hpos]
            linarith
          · rw [abs_of_nonpos hneg]
            linarith
      have hbound0 : bound y = 0 := by
        dsimp [bound]
        exact Set.indicator_of_notMem hy _
      rw [hsupp, mul_zero, norm_zero, hbound0]
  have hlim_ae : ∀ᵐ y : Fin (r + 1) → ℝ ∂volume, Tendsto (fun n : ℕ =>
      mehlerTupleDensity x (contBridgeParams (s n)) y * F y) atTop
      (𝓝 (mehlerTupleDensity x (contBridgeParams t) y * F y)) := by
    apply Filter.Eventually.of_forall
    intro y
    have hparam : Tendsto (fun n : ℕ => contBridgeParams (s n)) atTop
        (𝓝 (contBridgeParams t)) :=
      continuous_contBridgeParams.tendsto t |>.comp (tendsto_pi_nhds.mpr hlim)
    have hpair : Tendsto (fun n : ℕ => (contBridgeParams (s n), y)) atTop
        (𝓝[{p : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (p.1 i) ^ 2 < 1}]
          ((contBridgeParams t), y)) := by
      have hp : Tendsto (fun n : ℕ => (contBridgeParams (s n), y)) atTop
          (𝓝 ((contBridgeParams t), y)) := hparam.prodMk_nhds tendsto_const_nhds
      have hmem : ∀ᶠ n : ℕ in atTop,
          (contBridgeParams (s n), y) ∈
            {p : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (p.1 i) ^ 2 < 1} := by
        apply Filter.Eventually.of_forall
        intro n
        exact contBridgeParams_sq_lt_one (hs0 n) (hsmono n)
      exact tendsto_nhdsWithin_iff.mpr ⟨hp, hmem⟩
    have hcont := (continuousOn_mehlerTupleDensity x).continuousWithinAt
      (show ((contBridgeParams t), y) ∈
        {p : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) | ∀ i, (p.1 i) ^ 2 < 1} from ha_sq)
    have hdens := hcont.tendsto.comp hpair
    exact hdens.mul_const (F y)
  -- Rewrite both integrals as density integrals.
  have hint : ∀ n : ℕ,
      (∫ y : Fin (r + 1) → ℝ, F y ∂(contBridgeLaw x (s n))) =
        ∫ y : Fin (r + 1) → ℝ,
          mehlerTupleDensity x (contBridgeParams (s n)) y * F y
            ∂(Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))) := by
    intro n
    rw [contBridgeLaw_eq_mehlerTupleLaw x (s n)]
    exact integral_withDensity_mehlerTuple x
      (contBridgeParams_sq_lt_one (hs0 n) (hsmono n)) F
  have hint_t : (∫ y : Fin (r + 1) → ℝ, F y ∂(contBridgeLaw x t)) =
        ∫ y : Fin (r + 1) → ℝ,
          mehlerTupleDensity x (contBridgeParams t) y * F y
            ∂(Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))) := by
    rw [contBridgeLaw_eq_mehlerTupleLaw x t]
    exact integral_withDensity_mehlerTuple x ha_sq F
  rw [hint_t]
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))))
    (F := fun n y => mehlerTupleDensity x (contBridgeParams (s n)) y * F y)
    (f := fun y => mehlerTupleDensity x (contBridgeParams t) y * F y)
    (bound := bound) hmeas_ev hdom hbound_int hlim_ae
  refine hconv.congr (fun n => (hint n).symm)

/-- **Fixed-time limit of finite uniform-schedule tuples.**  For a sequence of uniform-schedule
    paths with `N n → ∞` and selected indices whose scaled times `T * idx n i / N n` converge to
    ordered times `t i`, the law of the selected tuple converges, against every bounded
    measurable compactly supported test function, to `contBridgeLaw x t`. -/
theorem tendsto_uniform_tuple_integral {T : ℝ} (hT : 0 < T)
    {r : ℕ} {t : Fin (r + 1) → ℝ} (ht0 : 0 < t 0) (ht : StrictMono t)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (idx : ℕ → Fin (r + 1) → ℕ) (hidx0 : ∀ n, 0 < idx n 0)
    (hmono : ∀ n, StrictMono (idx n)) (hle : ∀ n i, idx n i ≤ N n)
    (hlim : ∀ i, Tendsto (fun n : ℕ => T * (idx n i : ℝ) / (N n : ℝ)) atTop (𝓝 (t i)))
    (x : ℝ) (F : (Fin (r + 1) → ℝ) → ℝ) (hFmeas : Measurable F)
    {C R : ℝ} (hFb : ∀ y, |F y| ≤ C)
    (hFsupp : ∀ y, (∃ i, R < |y i|) → F y = 0) :
    Tendsto (fun n : ℕ =>
      ∫ y : Fin (r + 1) → ℝ, F y
        ∂((pathMeasure x (fun _ : Fin (N n) =>
          Real.exp (-T / (N n : ℝ)))).map
          (fun z : Fin (N n + 1) → ℝ => fun i : Fin (r + 1) =>
            z ⟨idx n i, Nat.lt_succ_of_le (hle n i)⟩)))
      atTop
      (𝓝 (∫ y : Fin (r + 1) → ℝ, F y ∂(contBridgeLaw x t))) := by
  let s : ℕ → Fin (r + 1) → ℝ := fun n i => T * (idx n i : ℝ) / (N n : ℝ)
  have hs0 : ∀ n, 0 < s n 0 := by
    intro n
    dsimp [s]
    exact div_pos (mul_pos hT (by exact_mod_cast hidx0 n))
      (by exact_mod_cast hN n)
  have hsmono : ∀ n, StrictMono (s n) := by
    intro n i j hij
    dsimp [s]
    apply div_lt_div_of_pos_right _ (by exact_mod_cast hN n)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hmono n hij) hT
  have hslim : ∀ i, Tendsto (fun n : ℕ => s n i) atTop (𝓝 (t i)) := fun i => hlim i
  have hrewrite : ∀ n : ℕ,
      (∫ y : Fin (r + 1) → ℝ, F y
        ∂((pathMeasure x (fun _ : Fin (N n) =>
          Real.exp (-T / (N n : ℝ)))).map
          (fun z : Fin (N n + 1) → ℝ => fun i : Fin (r + 1) =>
            z ⟨idx n i, Nat.lt_succ_of_le (hle n i)⟩))) =
        ∫ y : Fin (r + 1) → ℝ, F y ∂(contBridgeLaw x (s n)) := by
    intro n
    have hc : 0 < T / (N n : ℝ) := div_pos hT (by exact_mod_cast hN n)
    have hexp : (fun _ : Fin (N n) => Real.exp (-T / (N n : ℝ))) =
        fun _ : Fin (N n) => Real.exp (-(T / (N n : ℝ))) := by
      funext _
      congr 1
      ring
    rw [hexp, pathMeasure_uniform_tuple_marginal (T / (N n : ℝ)) hc x (N n) r
      (idx n) (hidx0 n) (hmono n) (hle n)]
    have htimes : (fun i : Fin (r + 1) => (T / (N n : ℝ)) * (idx n i : ℝ)) = s n := by
      funext i
      dsimp [s]
      rw [div_mul_eq_mul_div]
    rw [htimes]
  exact (tendsto_contBridgeLaw_integral x s t ht0 ht hs0 hsmono hslim
    F hFmeas hFb hFsupp).congr (fun n => (hrewrite n).symm)

end BookProof.PathMeasureTupleLimit
