import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureInduction
import BookProof.OSReconstruction.ChapterMehlerTrajMeasure
import BookProof.OSReconstruction.ChapterStrangPotentialWeight

/-!
# Chapter WeightedPathMeasure — H3's Strang-weighted path measure

Attaches the interacting potential weight of `ChapterStrangPotentialWeight` to the finite-slice
path measure of `ChapterPathMeasureInduction` and proves the elementary bounds H3 needs:

* for a potential bounded below by `m`, the weight is at most `exp(−(ε N m))`;
* hence the weighted path measure has total mass at most `exp(−(ε N m))` when `ε ≥ 0`;
* for a potential bounded above by `M`, the weight is at least `exp(−(ε N M))`;
* for a bounded measurable potential between `m` and `M`, the finite-slice partition mass
  is at least `exp(−(ε N M)) > 0`;
* for a measurable potential bounded below everywhere and bounded above on the cube
  `[−R, R]`, the box event has positive path-measure mass and gives an event-based positive
  partition lower bound even when the potential is unbounded outside the cube;
* for a constant potential `c` the mass is exactly `exp(−(ε N c))`.

It also attaches a finite-time Strang weight to the infinite Mehler trajectory measure:
`weightedMehlerPathMeasure` defines the weighted trajectory law, its finite coordinate marginal
is the weighted finite-slice path measure, and its total mass is positive for a bounded
measurable potential.

This is the measure-integrated form of the Strang bound.  The `N → ∞` transfer with the
potential and the interacting-sector reflection positivity remain open.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace BookProof.WeightedPathMeasure

open MeasureTheory Filter Topology
open BookProof.FinitePathMeasure
open BookProof.PathMeasureInduction
open BookProof.StrangPotentialWeight
open BookProof.MehlerTransitionDensity
open BookProof.MehlerTrajMeasure

/-- The Strang weight of a potential bounded below by `m` is at most `exp(−ε N m)`. -/
theorem strangWeight_le_of_floor {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (hV : ∀ q, m ≤ V q) (z : ℕ → ℝ) :
    strangWeight ε V N z ≤ Real.exp (-(ε * N * m)) := by
  rw [strangWeight]
  apply Real.exp_le_exp.mpr
  have hmid : ∀ j ∈ Finset.Icc 1 (N - 1), m ≤ V (z j) := by
    intro j hj
    exact hV (z j)
  have hsum : (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (z j)) ≥
      (Finset.Icc 1 (N - 1)).sum (fun _ => ε * m) := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hV (z j)) hε
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hcast] at hsum
  have hmiddle : ε / 2 * V (z 0) + (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (z j)) +
      ε / 2 * V (z N) ≥ ε * N * m := by
    have h0 := hV (z 0)
    have hNv := hV (z N)
    nlinarith
  linarith

/-- The Strang weight of a potential with ceiling `M` is at least `exp(−ε N M)`. -/
theorem strangWeight_ge_of_ceiling {ε M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {N : ℕ}
    (hN : 0 < N) (hV : ∀ q, V q ≤ M) (z : ℕ → ℝ) :
    Real.exp (-(ε * N * M)) ≤ strangWeight ε V N z := by
  rw [strangWeight]
  apply Real.exp_le_exp.mpr
  have hsum : (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (z j)) ≤
      (Finset.Icc 1 (N - 1)).sum (fun _ => ε * M) := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hV (z j)) hε
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hcast] at hsum
  have hε2 : 0 ≤ ε / 2 := by linarith
  have h0le : ε / 2 * V (z 0) ≤ ε / 2 * M :=
    mul_le_mul_of_nonneg_left (hV (z 0)) hε2
  have hNle : ε / 2 * V (z N) ≤ ε / 2 * M :=
    mul_le_mul_of_nonneg_left (hV (z N)) hε2
  have hmiddle : ε / 2 * V (z 0) + (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (z j)) +
      ε / 2 * V (z N) ≤ ε * N * M := by
    nlinarith
  linarith

/-- A path on `Fin (N+1)` as a sequence indexed by `ℕ` (zero outside the path). -/
def pathToSeq {N : ℕ} (z : Fin (N + 1) → ℝ) : ℕ → ℝ :=
  fun k => if h : k < N + 1 then z ⟨k, h⟩ else 0

lemma measurable_pathToSeq_apply {N : ℕ} (k : ℕ) :
    Measurable (fun z : Fin (N + 1) → ℝ => pathToSeq z k) := by
  by_cases h : k < N + 1
  · simp only [pathToSeq, dif_pos h]
    exact measurable_pi_apply (⟨k, h⟩ : Fin (N + 1))
  · simp only [pathToSeq, dif_neg h]
    exact measurable_const

lemma measurable_strangWeight_pathToSeq (ε : ℝ) {N : ℕ} {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (fun z : Fin (N + 1) → ℝ => strangWeight ε V N (pathToSeq z)) := by
  unfold strangWeight
  refine Real.continuous_exp.measurable.comp ?_
  have hcoord : ∀ k : ℕ, Measurable (fun z : Fin (N + 1) → ℝ => V (pathToSeq z k)) :=
    fun k => hV.comp (measurable_pathToSeq_apply k)
  have hsum : Measurable (fun z : Fin (N + 1) → ℝ =>
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (pathToSeq z j))) :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul (hcoord j))
  exact (((measurable_const.mul (hcoord 0)).add hsum).add
    (measurable_const.mul (hcoord N))).neg

/-- The real-valued path density, the product of the transition kernels. -/
def pathDensityReal {N : ℕ} (ρ : Fin N → ℝ) (z : Fin (N + 1) → ℝ) : ℝ :=
  ∏ j : Fin N, mehlerKernel (ρ j) (z j.castSucc) (z j.succ)

lemma pathDensity_eq_ofReal {N : ℕ} (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (z : Fin (N + 1) → ℝ) :
    pathDensity ρ z = ENNReal.ofReal (pathDensityReal ρ z) := by
  dsimp [pathDensity, pathDensityReal]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro j hj
  exact le_of_lt (mehlerKernel_pos (hρ j) (z j.castSucc) (z j.succ))

/-- The cube of paths staying in `[−R, R]` at every slice. -/
def pathBox (R : ℝ) (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-R) R

lemma measurableSet_pathBox (R : ℝ) (N : ℕ) : MeasurableSet (pathBox R N) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma pathBase_box (x R : ℝ) {N : ℕ} (hx : x ∈ Set.Icc (-R) R) :
    pathBase x N (pathBox R N) = ENNReal.ofReal ((2 * R) ^ N) := by
  dsimp [pathBase, pathBox]
  haveI : ∀ i : Fin (N + 1), SigmaFinite (if i = 0 then Measure.dirac x else volume) := by
    intro i
    by_cases h : i = 0
    · rw [if_pos h]
      infer_instance
    · rw [if_neg h]
      infer_instance
  rw [Measure.pi_pi]
  rw [Fin.prod_univ_succ]
  have hR : 0 ≤ R := by linarith [hx.1, hx.2]
  have h0 : (if (0 : Fin (N + 1)) = 0 then Measure.dirac x else (volume : Measure ℝ))
      (Set.Icc (-R) R) = 1 := by
    rw [if_pos rfl, Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem hx]
    simp
  rw [h0, one_mul]
  have hsucc : ∀ j : Fin N,
      (if j.succ = (0 : Fin (N + 1)) then Measure.dirac x else (volume : Measure ℝ))
        (Set.Icc (-R) R) = ENNReal.ofReal (2 * R) := by
    intro j
    have hne : j.succ ≠ (0 : Fin (N + 1)) := Fin.succ_ne_zero j
    rw [if_neg hne, Real.volume_Icc]
    congr 1
    ring
  simp_rw [hsucc]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * R)]

lemma continuous_pathDensityReal {N : ℕ} (ρ : Fin N → ℝ) :
    Continuous (pathDensityReal ρ) := by
  unfold pathDensityReal
  refine continuous_finset_prod _ ?_
  intro j hj
  have hc : Continuous (fun z : Fin (N + 1) → ℝ =>
      mehlerKernel (ρ j) (z j.castSucc) (z j.succ)) := by
    unfold mehlerKernel
    fun_prop
  exact hc

theorem exists_pathDensityReal_floor {N : ℕ} (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ F : ℝ, 0 < F ∧ ∀ z ∈ pathBox R N, F ≤ pathDensityReal ρ z := by
  have hne : (pathBox R N).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    intro i _
    exact ⟨by linarith, hR⟩
  have hK : IsCompact (pathBox R N) := by
    dsimp [pathBox]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (pathDensityReal ρ) := continuous_pathDensityReal ρ
  obtain ⟨z0, _, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine ⟨pathDensityReal ρ z0, ?_, ?_⟩
  · unfold pathDensityReal
    exact Finset.prod_pos fun j _ =>
      mehlerKernel_pos (hρ j) (z0 j.castSucc) (z0 j.succ)
  · intro z hz
    exact hmin hz

theorem pathMeasure_box_ge {N : ℕ} (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (x R F : ℝ) (hx : x ∈ Set.Icc (-R) R) (hF : 0 ≤ F)
    (hfloor : ∀ z ∈ pathBox R N, F ≤ pathDensityReal ρ z) :
    ENNReal.ofReal (F * (2 * R) ^ N) ≤ pathMeasure x ρ (pathBox R N) := by
  have hbox := measurableSet_pathBox R N
  dsimp [pathMeasure]
  rw [withDensity_apply _ hbox]
  calc
    ENNReal.ofReal (F * (2 * R) ^ N)
        = ENNReal.ofReal F * ENNReal.ofReal ((2 * R) ^ N) := by
            rw [ENNReal.ofReal_mul hF]
    _ = ENNReal.ofReal F * pathBase x N (pathBox R N) := by
            rw [pathBase_box x R hx]
    _ = ∫⁻ z in pathBox R N, ENNReal.ofReal F ∂pathBase x N := by
            rw [setLIntegral_const]
    _ ≤ ∫⁻ z in pathBox R N, pathDensity ρ z ∂pathBase x N := by
          apply setLIntegral_mono' hbox
          intro z hz
          rw [pathDensity_eq_ofReal ρ hρ z]
          exact ENNReal.ofReal_le_ofReal (hfloor z hz)

theorem pathMeasure_box_pos {N : ℕ} (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (x R : ℝ) (hR : 0 < R) (hx : x ∈ Set.Icc (-R) R) :
    0 < pathMeasure x ρ (pathBox R N) := by
  obtain ⟨F, hFpos, hFfloor⟩ := exists_pathDensityReal_floor ρ hρ hR.le
  have h := pathMeasure_box_ge ρ hρ x R F hx hFpos.le hFfloor
  have hpos : 0 < ENNReal.ofReal (F * (2 * R) ^ N) := by
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos hFpos (pow_pos (by linarith) N)
  exact lt_of_lt_of_le hpos h

/-- The total mass of the weighted path measure is at most `exp(−ε N m)` when the potential is
    bounded below by `m`.  This is the measure-integrated Strang bound. -/
theorem weighted_pathMeasure_le {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (hV : ∀ q, m ≤ V q) (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (∫⁻ z : Fin (N + 1) → ℝ, ENNReal.ofReal (strangWeight ε V N (pathToSeq z))
      ∂pathMeasure x ρ) ≤ ENNReal.ofReal (Real.exp (-(ε * N * m))) := by
  calc
    (∫⁻ z : Fin (N + 1) → ℝ, ENNReal.ofReal (strangWeight ε V N (pathToSeq z))
        ∂pathMeasure x ρ) ≤
        ∫⁻ _z : Fin (N + 1) → ℝ, ENNReal.ofReal (Real.exp (-(ε * N * m)))
          ∂pathMeasure x ρ := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal (strangWeight_le_of_floor hε V hN hV (pathToSeq z))
    _ = ENNReal.ofReal (Real.exp (-(ε * N * m))) *
        (pathMeasure x ρ) Set.univ := by rw [lintegral_const]
    _ = ENNReal.ofReal (Real.exp (-(ε * N * m))) := by
      rw [pathMeasure_univ N ρ hρ x]
      simp

/-- The total mass of the weighted path measure is at least `exp(−ε N M)` when the potential
    is bounded above by `M`. -/
theorem weighted_pathMeasure_ge_of_ceiling {ε M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {N : ℕ}
    (hN : 0 < N) (hV : ∀ q, V q ≤ M) (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1)
    (x : ℝ) :
    ENNReal.ofReal (Real.exp (-(ε * N * M))) ≤
      ∫⁻ z : Fin (N + 1) → ℝ, ENNReal.ofReal (strangWeight ε V N (pathToSeq z))
        ∂pathMeasure x ρ := by
  calc
    ENNReal.ofReal (Real.exp (-(ε * N * M))) =
        ∫⁻ _z : Fin (N + 1) → ℝ, ENNReal.ofReal (Real.exp (-(ε * N * M)))
          ∂pathMeasure x ρ := by
      rw [lintegral_const, pathMeasure_univ N ρ hρ x]
      simp
    _ ≤ ∫⁻ z : Fin (N + 1) → ℝ, ENNReal.ofReal (strangWeight ε V N (pathToSeq z))
        ∂pathMeasure x ρ := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal (strangWeight_ge_of_ceiling hε V hN hV (pathToSeq z))

/-- The Strang weight is integrable against the finite-slice path measure when the potential
    is bounded below. -/
theorem strangWeight_integrable_of_floor {ε m : ℝ} (hε : 0 ≤ ε) {V : ℝ → ℝ}
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hV : ∀ q, m ≤ V q)
    (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    Integrable (fun z : Fin (N + 1) → ℝ => strangWeight ε V N (pathToSeq z))
      (pathMeasure x ρ) := by
  haveI : IsProbabilityMeasure (pathMeasure x ρ) :=
    ⟨by rw [pathMeasure_univ N ρ hρ x]⟩
  refine Integrable.of_bound ?_ (Real.exp (-(ε * N * m)))
    (Filter.Eventually.of_forall fun z => ?_)
  · exact (measurable_strangWeight_pathToSeq ε hVmeas).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (strangWeight_pos ε V N (pathToSeq z)))]
    exact strangWeight_le_of_floor hε V hN hV (pathToSeq z)

/-- **Finite-slice partition lower bound.**  A Strang potential bounded between `m` and `M`
    gives `Z = ∫ w d(pathMeasure)` at least `exp(−ε N M) > 0`. -/
theorem weighted_pathMeasure_real_ge {ε m M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (hceil : ∀ q, V q ≤ M) (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    Real.exp (-(ε * N * M)) ≤
      ∫ z : Fin (N + 1) → ℝ, strangWeight ε V N (pathToSeq z) ∂pathMeasure x ρ := by
  haveI : IsProbabilityMeasure (pathMeasure x ρ) :=
    ⟨by rw [pathMeasure_univ N ρ hρ x]⟩
  have hI := strangWeight_integrable_of_floor (ε := ε) (m := m) hε hVmeas hN hfloor ρ hρ x
  have hconst : Integrable (fun _ : Fin (N + 1) → ℝ => Real.exp (-(ε * N * M)))
      (pathMeasure x ρ) := integrable_const _
  have h := integral_mono hconst hI (fun z =>
    strangWeight_ge_of_ceiling hε V hN hceil (pathToSeq z))
  have hconstInt : (∫ _ : Fin (N + 1) → ℝ, Real.exp (-(ε * N * M))
      ∂pathMeasure x ρ) = Real.exp (-(ε * N * M)) := by
    rw [integral_const]
    simp [Measure.real]
  rwa [hconstInt] at h

/-- The finite-slice weighted partition mass is strictly positive for any bounded measurable
    Strang potential. -/
theorem weightedPathMeasure_partition_pos {ε m M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (hceil : ∀ q, V q ≤ M) (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    0 < ∫ z : Fin (N + 1) → ℝ, strangWeight ε V N (pathToSeq z) ∂pathMeasure x ρ :=
  lt_of_lt_of_le (Real.exp_pos _)
    (weighted_pathMeasure_real_ge hε V hVmeas hN hfloor hceil ρ hρ x)

/-- A measured event on which the action is bounded gives an explicit lower
bound on the partition mass. Both inputs can depend on the regulator. -/
theorem partition_mass_of_action_event {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : α → ℝ) (K : ℝ) (E : Set α)
    (hE : MeasurableSet E) (hS : ∀ x ∈ E, S x ≤ K)
    (hw : Integrable (fun x => Real.exp (-S x)) μ) :
    μ.real E * Real.exp (-K) ≤ ∫ x, Real.exp (-S x) ∂μ := by
  have hi := (integrable_const (μ := μ) (Real.exp (-K))).indicator hE
  have h := integral_mono hi hw (fun x => show E.indicator (fun _ => Real.exp (-K)) x ≤ _ by
    by_cases hx : x ∈ E
    · simpa [hx] using Real.exp_le_exp.mpr (neg_le_neg (hS x hx))
    · simp [hx, Real.exp_nonneg])
  simpa only [integral_indicator_const _ hE, smul_eq_mul] using h

/-- The Strang action, the negative exponent of `strangWeight`. -/
def strangAction (ε : ℝ) (V : ℝ → ℝ) (N : ℕ) (q : ℕ → ℝ) : ℝ :=
  ε / 2 * V (q 0) + (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (q j)) +
    ε / 2 * V (q N)

lemma strangWeight_eq_exp_neg_strangAction (ε : ℝ) (V : ℝ → ℝ) (N : ℕ)
    (q : ℕ → ℝ) :
    strangWeight ε V N q = Real.exp (-(strangAction ε V N q)) := rfl

/-- For the uniform schedule `ε = T / N` sampled along a path `q`, the Strang action is the
trapezoidal approximation of `∫₀ᵀ V(q t) dt` with `N` trapezoids. -/
lemma strangAction_uniform_schedule
    (T : ℝ) (V : ℝ → ℝ) (q : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ))) =
      trapezoidal_integral (fun t => V (q t)) N 0 T := by
  unfold strangAction trapezoidal_integral
  have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only
  have hsum :
      (∑ k ∈ Finset.range (N - 1),
        T / (N : ℝ) * V (q (T * ((1 + k : ℕ) : ℝ) / (N : ℝ)))) =
      T / (N : ℝ) *
        (∑ k ∈ Finset.range (N - 1),
          V (q (0 + (((k : ℝ) + 1) * (T - 0) / (N : ℝ))))) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    push_cast
    ring
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hend : V (q (T * (N : ℝ) / (N : ℝ))) = V (q T) := by
    congr 2
    field_simp [hNne]
  have hzero : V (q (T * ((0 : ℕ) : ℝ) / (N : ℝ))) = V (q 0) := by
    norm_num
  change T / (N : ℝ) / 2 * V (q (T * ((0 : ℕ) : ℝ) / (N : ℝ))) +
      (∑ k ∈ Finset.range (N - 1),
        T / (N : ℝ) * V (q (T * ((1 + k : ℕ) : ℝ) / (N : ℝ)))) +
      T / (N : ℝ) / 2 * V (q (T * (N : ℝ) / (N : ℝ))) =
    (T - 0) / (N : ℝ) * ((V (q 0) + V (q T)) / 2 +
      ∑ k ∈ Finset.range (N - 1),
        V (q (0 + (((k : ℝ) + 1) * (T - 0) / (N : ℝ)))))
  rw [hsum, hzero, hend]
  ring

/-- **Uniform-schedule Strang action convergence.**  For a `C²` potential along a path, the
sampled Strang action converges to the continuum action integral. -/
theorem tendsto_strangAction_uniform_schedule
    (T : ℝ) (V : ℝ → ℝ) (q : ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 (fun t => V (q t)) (Set.uIcc 0 T))
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hfpp : ∀ x, |iteratedDerivWithin 2 (fun t => V (q t)) (Set.uIcc 0 T) x| ≤ ζ) :
    Tendsto (fun N : ℕ => strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, V (q t))) := by
  let f : ℝ → ℝ := fun t => V (q t)
  have herr : ∀ᶠ N : ℕ in atTop,
      |strangAction (T / (N : ℝ)) V N
            (fun j => q (T * (j : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..T, f t)| ≤
        (|T| ^ 3 * ζ) / (12 * (N : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < N := hN
    rw [strangAction_uniform_schedule T V q hNpos]
    have h := trapezoidal_error_le_of_c2 (f := f) (a := 0) (b := T) (ζ := ζ)
      (N := N) (by simpa [f] using hf) (by simpa [f] using hfpp) hNpos
    simpa [f, trapezoidal_error] using h
  have hC0 : 0 ≤ |T| ^ 3 * ζ / 12 := by positivity
  have h1 : Tendsto (fun N : ℕ => (|T| ^ 3 * ζ / 12) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hupper : Tendsto (fun N : ℕ => |T| ^ 3 * ζ / (12 * (N : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => ?_)
      (by filter_upwards [eventually_ge_atTop 1] with N hN;
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hNge (le_of_lt hNpos)
            simpa [pow_two] using hm
          rw [show |T| ^ 3 * ζ / (12 * (N : ℝ) ^ 2) =
            (|T| ^ 3 * ζ / 12) / (N : ℝ) ^ 2 by ring,
            show (|T| ^ 3 * ζ / 12) / (N : ℝ) =
              (|T| ^ 3 * ζ / 12) / (N : ℝ) by rfl]
          gcongr) h1
    rw [show |T| ^ 3 * ζ / (12 * (N : ℝ) ^ 2) =
      (|T| ^ 3 * ζ / 12) / (N : ℝ) ^ 2 by ring]
    by_cases hN : N = 0
    · simp [hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      exact div_nonneg hC0 (sq_nonneg _)
  have hdist : Tendsto (fun N : ℕ => |strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..T, f t)|)
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) herr hupper
  have hnorm : Tendsto (fun N : ℕ => ‖strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..T, f t)‖)
      atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hdist
  have hsub : Tendsto (fun N : ℕ => strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..T, f t))
      atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).mpr hnorm
  have := hsub.const_add (∫ t in (0 : ℝ)..T, f t)
  simpa [f, sub_add_cancel] using this

/-- **Uniform-schedule Strang weight convergence.**  The finite-slice Strang weight sampled along
  a `C²` path converges to the continuum weight `exp(−∫₀ᵀ V(q t) dt)`. -/
theorem tendsto_strangWeight_uniform_schedule
    (T : ℝ) (V : ℝ → ℝ) (q : ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 (fun t => V (q t)) (Set.uIcc 0 T))
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hfpp : ∀ x, |iteratedDerivWithin 2 (fun t => V (q t)) (Set.uIcc 0 T) x| ≤ ζ) :
    Tendsto (fun N : ℕ => strangWeight (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ)))) atTop
      (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, V (q t))))) := by
  have hact := tendsto_strangAction_uniform_schedule T V q hf hζ hfpp
  have hneg := hact.neg
  have hexp := (Real.continuous_exp.tendsto _).comp hneg
  simpa [strangWeight_eq_exp_neg_strangAction] using hexp

/-- If the potential is bounded above by `M` on the finite range `0, …, N`, the Strang action
    is at most `ε N M`. -/
theorem strangAction_le_of_range {ε M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {N : ℕ}
    (hN : 0 < N) (z : ℕ → ℝ) (hV : ∀ k ≤ N, V (z k) ≤ M) :
    strangAction ε V N z ≤ ε * N * M := by
  unfold strangAction
  have hsum : (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (z j)) ≤
      (Finset.Icc 1 (N - 1)).sum (fun _ => ε * M) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjN : j ≤ N := by
      simp only [Finset.mem_Icc] at hj
      omega
    exact mul_le_mul_of_nonneg_left (hV j hjN) hε
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hcast] at hsum
  have hε2 : 0 ≤ ε / 2 := by linarith
  have h0le : ε / 2 * V (z 0) ≤ ε / 2 * M :=
    mul_le_mul_of_nonneg_left (hV 0 (Nat.zero_le N)) hε2
  have hNle : ε / 2 * V (z N) ≤ ε / 2 * M :=
    mul_le_mul_of_nonneg_left (hV N le_rfl) hε2
  nlinarith

/-- If the potential is bounded below by `m` on the finite range `0, …, N`, the Strang action
    is at least `ε N m`. -/
theorem strangAction_ge_of_range {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ) {N : ℕ}
    (hN : 0 < N) (z : ℕ → ℝ) (hV : ∀ k ≤ N, m ≤ V (z k)) :
    ε * N * m ≤ strangAction ε V N z := by
  unfold strangAction
  have hsum : (Finset.Icc 1 (N - 1)).sum (fun _ => ε * m) ≤
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (z j)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjN : j ≤ N := by
      simp only [Finset.mem_Icc] at hj
      omega
    exact mul_le_mul_of_nonneg_left (hV j hjN) hε
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hcast] at hsum
  have hε2 : 0 ≤ ε / 2 := by linarith
  have h0le : ε / 2 * m ≤ ε / 2 * V (z 0) :=
    mul_le_mul_of_nonneg_left (hV 0 (Nat.zero_le N)) hε2
  have hNle : ε / 2 * m ≤ ε / 2 * V (z N) :=
    mul_le_mul_of_nonneg_left (hV N le_rfl) hε2
  nlinarith

/-- A uniform-schedule sample point lies in the interval `[0, T]`. -/
lemma sampled_mem_Icc {T : ℝ} (hT : 0 ≤ T) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    T * (j : ℝ) / (N : ℝ) ∈ Set.Icc 0 T := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · exact div_nonneg (mul_nonneg hT (Nat.cast_nonneg j)) hNpos.le
  · rw [div_le_iff₀ hNpos]
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.zero_le j
    nlinarith

/-- **Uniform-in-`N` upper action bound along a sampled path.**  At fixed total time `T` and
    a potential bounded above by `M` on `[0, T]`, the uniform-schedule Strang action is at
    most `T M`, independently of `N`. -/
theorem strangAction_uniform_schedule_le {T M : ℝ} (hT : 0 ≤ T) (V : ℝ → ℝ)
    (q : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (hV : ∀ t ∈ Set.Icc 0 T, V (q t) ≤ M) :
    strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ))) ≤ T * M := by
  have hε : 0 ≤ T / (N : ℝ) :=
    div_nonneg hT (by exact_mod_cast hN.le)
  have hrange : ∀ k ≤ N, V (q (T * (k : ℝ) / (N : ℝ))) ≤ M :=
    fun k hk => hV _ (sampled_mem_Icc hT hN hk)
  have h := strangAction_le_of_range (ε := T / (N : ℝ)) (M := M) hε V hN
    (fun j => q (T * (j : ℝ) / (N : ℝ))) hrange
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    strangAction (T / (N : ℝ)) V N (fun j => q (T * (j : ℝ) / (N : ℝ)))
        ≤ (T / (N : ℝ)) * (N : ℝ) * M := h
    _ = T * M := by field_simp [hNne]

/-- **Uniform-in-`N` lower action bound along a sampled path.**  At fixed total time `T` and
    a potential bounded below by `m` on `[0, T]`, the uniform-schedule Strang action is at
    least `T m`, independently of `N`. -/
theorem strangAction_uniform_schedule_ge {T m : ℝ} (hT : 0 ≤ T) (V : ℝ → ℝ)
    (q : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (hV : ∀ t ∈ Set.Icc 0 T, m ≤ V (q t)) :
    T * m ≤ strangAction (T / (N : ℝ)) V N
        (fun j => q (T * (j : ℝ) / (N : ℝ))) := by
  have hε : 0 ≤ T / (N : ℝ) :=
    div_nonneg hT (by exact_mod_cast hN.le)
  have hrange : ∀ k ≤ N, m ≤ V (q (T * (k : ℝ) / (N : ℝ))) :=
    fun k hk => hV _ (sampled_mem_Icc hT hN hk)
  have h := strangAction_ge_of_range (ε := T / (N : ℝ)) (m := m) hε V hN
    (fun j => q (T * (j : ℝ) / (N : ℝ))) hrange
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    T * m = (T / (N : ℝ)) * (N : ℝ) * m := by field_simp [hNne]
    _ ≤ strangAction (T / (N : ℝ)) V N (fun j => q (T * (j : ℝ) / (N : ℝ))) := h

/-- **Uniform-in-`N` weight domination from a floor.**  If the potential along the path is at
    least `m` on `[0, T]`, the sampled Strang weight is at most `exp(−T m)` for every `N`.
    This is the domination bound a dominated-convergence step needs for the `N → ∞` transfer. -/
theorem strangWeight_uniform_schedule_le_of_floor {T m : ℝ} (hT : 0 ≤ T) (V : ℝ → ℝ)
    (q : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (hV : ∀ t ∈ Set.Icc 0 T, m ≤ V (q t)) :
    strangWeight (T / (N : ℝ)) V N (fun j => q (T * (j : ℝ) / (N : ℝ))) ≤
      Real.exp (-(T * m)) := by
  rw [strangWeight_eq_exp_neg_strangAction]
  apply Real.exp_le_exp.mpr
  have h := strangAction_uniform_schedule_ge hT V q hN hV
  linarith

/-- **Uniform-in-`N` weight lower bound from a ceiling.**  If the potential along the path is
    at most `M` on `[0, T]`, the sampled Strang weight is at least `exp(−T M)` for every `N`.
    Together with the floor bound this gives a two-sided `N`-independent weight enclosure. -/
theorem strangWeight_uniform_schedule_ge_of_ceiling {T M : ℝ} (hT : 0 ≤ T) (V : ℝ → ℝ)
    (q : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (hV : ∀ t ∈ Set.Icc 0 T, V (q t) ≤ M) :
    Real.exp (-(T * M)) ≤
      strangWeight (T / (N : ℝ)) V N (fun j => q (T * (j : ℝ) / (N : ℝ))) := by
  rw [strangWeight_eq_exp_neg_strangAction]
  apply Real.exp_le_exp.mpr
  have h := strangAction_uniform_schedule_le hT V q hN hV
  linarith

/-- The uniform-schedule Strang weight sampled along a continuous path. -/
def sampledStrangWeight (T : ℝ) (V : ℝ → ℝ) (N : ℕ) (q : ℝ → ℝ) : ℝ :=
  strangWeight (T / (N : ℝ)) V N (fun j => q (T * (j : ℝ) / (N : ℝ)))

lemma measurable_sampledStrangWeight {α : Type*} [MeasurableSpace α]
    (T : ℝ) (V : ℝ → ℝ) (path : α → ℝ → ℝ)
    (hV : ∀ t : ℝ, Measurable (fun ω : α => V (path ω t))) (N : ℕ) :
    Measurable (fun ω : α => sampledStrangWeight T V N (path ω)) := by
  unfold sampledStrangWeight strangWeight
  refine Real.continuous_exp.measurable.comp ?_
  have hcoord : ∀ k : ℕ, Measurable (fun ω : α =>
      V (path ω (T * (k : ℝ) / (N : ℝ)))) :=
    fun k => hV (T * (k : ℝ) / (N : ℝ))
  have hsum : Measurable (fun ω : α =>
      (Finset.Icc 1 (N - 1)).sum (fun j =>
        T / (N : ℝ) * V (path ω (T * (j : ℝ) / (N : ℝ))))) :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul (hcoord j))
  have h0 : Measurable (fun ω : α => T / (N : ℝ) / 2 *
      V (path ω (T * ((0 : ℕ) : ℝ) / (N : ℝ)))) :=
    measurable_const.mul (hcoord 0)
  have hN : Measurable (fun ω : α => T / (N : ℝ) / 2 *
      V (path ω (T * (N : ℝ) / (N : ℝ)))) :=
    measurable_const.mul (hcoord N)
  exact ((h0.add hsum).add hN).neg

/-- **Integrated uniform-schedule weight convergence on a fixed finite path space.**
    On a fixed finite measure space of paths, pointwise convergence of the sampled Strang
    weight and the pathwise domination bounds let dominated convergence pass the `N → ∞`
    limit through the integral. -/
theorem tendsto_integral_sampledStrangWeight {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (V : ℝ → ℝ) (path : α → ℝ → ℝ) (F : α → ℝ)
    (hV : ∀ t : ℝ, Measurable (fun ω : α => V (path ω t)))
    (hF : Measurable F) {C : ℝ} (hFb : ∀ ω, |F ω| ≤ C)
    (hconv : ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun t => V (path ω t)) (Set.uIcc 0 T))
    (hb2 : ∀ᵐ ω ∂μ, ∃ ζ : ℝ, 0 ≤ ζ ∧ ∀ x,
      |iteratedDerivWithin 2 (fun t => V (path ω t)) (Set.uIcc 0 T) x| ≤ ζ)
    (hfloor : ∃ m : ℝ, ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc 0 T, m ≤ V (path ω t)) :
    Tendsto (fun N : ℕ => ∫ ω, sampledStrangWeight T V N (path ω) * F ω ∂μ) atTop
      (𝓝 (∫ ω, Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * F ω ∂μ)) := by
  obtain ⟨m, hm⟩ := hfloor
  have hbound_int : Integrable (fun _ : α => C * Real.exp (-(T * m))) μ :=
    integrable_const _
  have hmeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable
      (fun ω : α => sampledStrangWeight T V N (path ω) * F ω) μ :=
    Filter.Eventually.of_forall fun N =>
      ((measurable_sampledStrangWeight T V path hV N).mul hF).aestronglyMeasurable
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂μ,
      ‖sampledStrangWeight T V N (path ω) * F ω‖ ≤ C * Real.exp (-(T * m)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < N := hN
    filter_upwards [hm] with ω hω
    have hwpos : 0 ≤ sampledStrangWeight T V N (path ω) := by
      dsimp [sampledStrangWeight]
      exact le_of_lt (strangWeight_pos (T / (N : ℝ)) V N _)
    have hle : sampledStrangWeight T V N (path ω) ≤ Real.exp (-(T * m)) := by
      dsimp [sampledStrangWeight]
      exact strangWeight_uniform_schedule_le_of_floor (T := T) (m := m) hT V (path ω)
        hNpos hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwpos]
    calc sampledStrangWeight T V N (path ω) * |F ω|
        ≤ Real.exp (-(T * m)) * C :=
          mul_le_mul hle (hFb ω) (abs_nonneg _) (Real.exp_pos _).le
      _ = C * Real.exp (-(T * m)) := by ring
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ =>
      sampledStrangWeight T V N (path ω) * F ω) atTop
      (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * F ω)) := by
    filter_upwards [hconv, hb2] with ω hω hω2
    obtain ⟨ζ, hζ0, hζ⟩ := hω2
    have hw := tendsto_strangWeight_uniform_schedule T V (path ω) hω hζ0 hζ
    simpa [sampledStrangWeight] using hw.mul_const (F ω)
  exact tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := μ)
    (F := fun N ω => sampledStrangWeight T V N (path ω) * F ω)
    (f := fun ω => Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * F ω)
    (bound := fun _ : α => C * Real.exp (-(T * m)))
    hmeas hdom hbound_int hlim

/-- **Integrated convergence with an `N`-dependent bounded observable.**  The observable
    `F N` may depend on the mesh, provided it stays in a common bound and converges pointwise
    almost everywhere.  This covers a cylinder observable evaluated at a moving time slice. -/
theorem tendsto_integral_sampledStrangWeight_of_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (V : ℝ → ℝ) (path : α → ℝ → ℝ)
    (F : ℕ → α → ℝ) (f : α → ℝ)
    (hV : ∀ t : ℝ, Measurable (fun ω : α => V (path ω t)))
    (hF : ∀ N : ℕ, Measurable (F N)) {C : ℝ} (hFb : ∀ N ω, |F N ω| ≤ C)
    (hconv : ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun t => V (path ω t)) (Set.uIcc 0 T))
    (hb2 : ∀ᵐ ω ∂μ, ∃ ζ : ℝ, 0 ≤ ζ ∧ ∀ x,
      |iteratedDerivWithin 2 (fun t => V (path ω t)) (Set.uIcc 0 T) x| ≤ ζ)
    (hfloor : ∃ m : ℝ, ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc 0 T, m ≤ V (path ω t))
    (hFlim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => F N ω) atTop (𝓝 (f ω))) :
    Tendsto (fun N : ℕ => ∫ ω, sampledStrangWeight T V N (path ω) * F N ω ∂μ) atTop
      (𝓝 (∫ ω, Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * f ω ∂μ)) := by
  obtain ⟨m, hm⟩ := hfloor
  have hbound_int : Integrable (fun _ : α => C * Real.exp (-(T * m))) μ :=
    integrable_const _
  have hmeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable
      (fun ω : α => sampledStrangWeight T V N (path ω) * F N ω) μ :=
    Filter.Eventually.of_forall fun N =>
      ((measurable_sampledStrangWeight T V path hV N).mul (hF N)).aestronglyMeasurable
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂μ,
      ‖sampledStrangWeight T V N (path ω) * F N ω‖ ≤ C * Real.exp (-(T * m)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < N := hN
    filter_upwards [hm] with ω hω
    have hwpos : 0 ≤ sampledStrangWeight T V N (path ω) := by
      dsimp [sampledStrangWeight]
      exact le_of_lt (strangWeight_pos (T / (N : ℝ)) V N _)
    have hle : sampledStrangWeight T V N (path ω) ≤ Real.exp (-(T * m)) := by
      dsimp [sampledStrangWeight]
      exact strangWeight_uniform_schedule_le_of_floor (T := T) (m := m) hT V (path ω)
        hNpos hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwpos]
    calc sampledStrangWeight T V N (path ω) * |F N ω|
        ≤ Real.exp (-(T * m)) * C :=
          mul_le_mul hle (hFb N ω) (abs_nonneg _) (Real.exp_pos _).le
      _ = C * Real.exp (-(T * m)) := by ring
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ =>
      sampledStrangWeight T V N (path ω) * F N ω) atTop
      (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * f ω)) := by
    filter_upwards [hconv, hb2, hFlim] with ω hω hω2 hω3
    obtain ⟨ζ, hζ0, hζ⟩ := hω2
    have hw := tendsto_strangWeight_uniform_schedule T V (path ω) hω hζ0 hζ
    have hw' : Tendsto (fun N : ℕ => sampledStrangWeight T V N (path ω)) atTop
        (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))))) := by
      simpa [sampledStrangWeight] using hw
    exact hw'.mul hω3
  exact tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := μ)
    (F := fun N ω => sampledStrangWeight T V N (path ω) * F N ω)
    (f := fun ω => Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * f ω)
    (bound := fun _ : α => C * Real.exp (-(T * m)))
    hmeas hdom hbound_int hlim

/-- **Normalized expectation convergence on a fixed finite path space.**  When the limiting
    continuum weight has positive total mass, the ratio of the sampled-weight integrals
    converges to the ratio of the continuum-weight integrals. -/
theorem tendsto_normalized_integral_sampledStrangWeight {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (V : ℝ → ℝ) (path : α → ℝ → ℝ) (F : α → ℝ)
    (hV : ∀ t : ℝ, Measurable (fun ω : α => V (path ω t)))
    (hF : Measurable F) {C : ℝ} (hFb : ∀ ω, |F ω| ≤ C)
    (hconv : ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun t => V (path ω t)) (Set.uIcc 0 T))
    (hb2 : ∀ᵐ ω ∂μ, ∃ ζ : ℝ, 0 ≤ ζ ∧ ∀ x,
      |iteratedDerivWithin 2 (fun t => V (path ω t)) (Set.uIcc 0 T) x| ≤ ζ)
    (hfloor : ∃ m : ℝ, ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc 0 T, m ≤ V (path ω t))
    (hZ : 0 < ∫ ω, Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) ∂μ) :
    Tendsto (fun N : ℕ =>
      (∫ ω, sampledStrangWeight T V N (path ω) * F ω ∂μ) /
        (∫ ω, sampledStrangWeight T V N (path ω) ∂μ)) atTop
      (𝓝 ((∫ ω, Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) * F ω ∂μ) /
        (∫ ω, Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) ∂μ))) := by
  have hnum := tendsto_integral_sampledStrangWeight μ T hT V path F hV hF hFb
    hconv hb2 hfloor
  have hden0 := tendsto_integral_sampledStrangWeight (C := 1) μ T hT V path
    (fun _ => (1 : ℝ)) hV measurable_const (fun _ => by simp) hconv hb2 hfloor
  have hden : Tendsto (fun N : ℕ => ∫ ω, sampledStrangWeight T V N (path ω) ∂μ) atTop
      (𝓝 (∫ ω, Real.exp (-(∫ t in (0 : ℝ)..T, V (path ω t))) ∂μ)) := by
    simpa using hden0
  exact hnum.div hden hZ.ne'

/-- On the box event where all slices stay in `[−R, R]` and the potential is at most `M`,
    the unnormalized partition mass is at least `μ(box) exp(−ε N M)`. -/
theorem weighted_pathMeasure_box_lower {ε m M R : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloorV : ∀ q, m ≤ V q)
    (hboxV : ∀ q ∈ Set.Icc (-R) R, V q ≤ M)
    (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (pathMeasure x ρ).real (pathBox R N) * Real.exp (-(ε * N * M)) ≤
      ∫ z : Fin (N + 1) → ℝ, strangWeight ε V N (pathToSeq z) ∂pathMeasure x ρ := by
  classical
  haveI : IsProbabilityMeasure (pathMeasure x ρ) :=
    ⟨by rw [pathMeasure_univ N ρ hρ x]⟩
  let S : (Fin (N + 1) → ℝ) → ℝ := fun z => strangAction ε V N (pathToSeq z)
  have hbox : MeasurableSet (pathBox R N) := measurableSet_pathBox R N
  have hS : ∀ z ∈ pathBox R N, S z ≤ ε * N * M := by
    intro z hz
    apply strangAction_le_of_range hε V hN
    intro k hk
    have hk' : k < N + 1 := Nat.lt_succ_of_le hk
    have hcoord : pathToSeq z k = z ⟨k, hk'⟩ := by
      dsimp [pathToSeq]
      rw [dif_pos hk']
    rw [hcoord]
    exact hboxV _ (hz ⟨k, hk'⟩ (Set.mem_univ _))
  have hw : Integrable (fun z : Fin (N + 1) → ℝ => Real.exp (-S z))
      (pathMeasure x ρ) := by
    have hI := strangWeight_integrable_of_floor (ε := ε) (m := m) hε hVmeas hN
      hfloorV ρ hρ x
    simpa [S, strangAction, strangWeight] using hI
  have hpart := partition_mass_of_action_event (pathMeasure x ρ) S (ε * N * M)
    (pathBox R N) hbox hS hw
  simpa [S, strangAction, strangWeight] using hpart

/-- **Event-based partition positivity.**  A measurable potential bounded below everywhere and
    above on the box `[−R, R]`, with the path starting inside the box, gives a strictly positive
    finite-slice partition mass. -/
theorem weighted_pathMeasure_box_pos {ε m M R : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloorV : ∀ q, m ≤ V q)
    (hboxV : ∀ q ∈ Set.Icc (-R) R, V q ≤ M) (hR : 0 < R)
    (ρ : Fin N → ℝ) (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ)
    (hx : x ∈ Set.Icc (-R) R) :
    0 < ∫ z : Fin (N + 1) → ℝ, strangWeight ε V N (pathToSeq z) ∂pathMeasure x ρ := by
  haveI : IsProbabilityMeasure (pathMeasure x ρ) :=
    ⟨by rw [pathMeasure_univ N ρ hρ x]⟩
  have hlow := weighted_pathMeasure_box_lower hε V hVmeas hN hfloorV hboxV ρ hρ x
  have hmeaspos : 0 < pathMeasure x ρ (pathBox R N) :=
    pathMeasure_box_pos ρ hρ x R hR hx
  have hrealpos : 0 < (pathMeasure x ρ).real (pathBox R N) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt hmeaspos) (measure_ne_top _ _)
  have hlowpos : 0 < (pathMeasure x ρ).real (pathBox R N) * Real.exp (-(ε * N * M)) :=
    mul_pos hrealpos (Real.exp_pos _)
  exact lt_of_lt_of_le hlowpos hlow

/-- If the unnormalized insertion and partition mass converge on the same regulator
filter, a strictly positive limiting mass gives the normalized insertion limit. -/
theorem normalized_insertion_limit {ι α : Type*} [MeasurableSpace α] {l : Filter ι}
    (μ : ι → Measure α) (w F : ι → α → ℝ) {a Z : ℝ}
    (hnum : Tendsto (fun i => ∫ x, w i x * F i x ∂μ i) l (𝓝 a))
    (hmass : Tendsto (fun i => ∫ x, w i x ∂μ i) l (𝓝 Z)) (hZ : 0 < Z) :
    Tendsto (fun i => (∫ x, w i x * F i x ∂μ i) / ∫ x, w i x ∂μ i) l (𝓝 (a / Z)) :=
  hnum.div hmass hZ.ne'

/-- A lower bound on the measured mass converts the unnormalized centered residual
into an error bar for a real insertion at this regulator. -/
theorem normalized_insertion_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w F : α → ℝ) (target ε z : ℝ) (hz : 0 < z) (hmass : z ≤ ∫ x, w x ∂μ)
    (hw : Integrable w μ) (hF : Integrable (fun x => w x * F x) μ)
    (herr : |∫ x, w x * (F x - target) ∂μ| ≤ ε) :
    |(∫ x, w x * F x ∂μ) / (∫ x, w x ∂μ) - target| ≤ ε / z := by
  have hZ := lt_of_lt_of_le hz hmass
  simp_rw [mul_sub] at herr
  rw [integral_sub hF (hw.mul_const target), integral_mul_const] at herr
  rw [div_sub', abs_div, abs_of_pos hZ] <;> try exact hZ.ne'
  exact (div_le_div_of_nonneg_right herr hZ.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans herr) hz hmass)

private lemma abs_sub_sub_le (A B C : ℝ) : |A - B - C| ≤ |A| + |B| + |C| := by
  have heq : A - B - C = A + (-B) + (-C) := by ring
  rw [heq]
  calc |A + (-B) + (-C)| ≤ |A + (-B)| + |-C| := abs_add_le _ _
    _ ≤ (|A| + |-B|) + |-C| := by gcongr; exact abs_add_le _ _
    _ = |A| + |B| + |C| := by simp

/-- The centered two-point insertion of `cftproof.md`'s first nested comparison.  Apply
    `normalized_insertion_error` to the product and to both one-point insertions on the **same**
    weighted state, then center: the error of `⟨(F−cF)(G−cG)⟩_w` against `cFG − cF·cG` is
    `(εFG + |cF| εG + |cG| εF)/z`.  No spectral or positivity hypothesis is used, and the mass
    `∫w` cancels exactly in the centering. -/
theorem centered_insertion_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w F G : α → ℝ) (cFG cF cG εFG εF εG z : ℝ) (hz : 0 < z)
    (hmass : z ≤ ∫ x, w x ∂μ) (hw : Integrable w μ)
    (hF : Integrable (fun x => w x * F x) μ)
    (hG : Integrable (fun x => w x * G x) μ)
    (hFG : Integrable (fun x => w x * (F x * G x)) μ)
    (herrFG : |∫ x, w x * (F x * G x - cFG) ∂μ| ≤ εFG)
    (herrF : |∫ x, w x * (F x - cF) ∂μ| ≤ εF)
    (herrG : |∫ x, w x * (G x - cG) ∂μ| ≤ εG) :
    |(∫ x, w x * ((F x - cF) * (G x - cG)) ∂μ) / (∫ x, w x ∂μ) -
        (cFG - cF * cG)| ≤ (εFG + |cF| * εG + |cG| * εF) / z := by
  have hZpos : 0 < ∫ x, w x ∂μ := lt_of_lt_of_le hz hmass
  have h1 := normalized_insertion_error μ w (fun x => F x * G x) cFG εFG z hz hmass hw hFG
    herrFG
  have h2 := normalized_insertion_error μ w F cF εF z hz hmass hw hF herrF
  have h3 := normalized_insertion_error μ w G cG εG z hz hmass hw hG herrG
  have hint : Integrable (fun x => w x * ((F x - cF) * (G x - cG))) μ := by
    have hmain : Integrable (fun x => w x * (F x * G x) - cG * (w x * F x) -
        cF * (w x * G x) + (cF * cG) * w x) μ :=
      ((hFG.sub (hF.const_mul cG)).sub (hG.const_mul cF)).add (hw.const_mul (cF * cG))
    convert hmain using 1
    ext x
    ring
  have hid : (∫ x, w x * ((F x - cF) * (G x - cG)) ∂μ) =
      (∫ x, w x * (F x * G x) ∂μ) - cG * (∫ x, w x * F x ∂μ) -
        cF * (∫ x, w x * G x ∂μ) + (cF * cG) * (∫ x, w x ∂μ) := by
    let A : α → ℝ := fun x => w x * (F x * G x) - cG * (w x * F x) - cF * (w x * G x)
    let B : α → ℝ := fun x => (cF * cG) * w x
    let C : α → ℝ := fun x => w x * (F x * G x) - cG * (w x * F x)
    let D : α → ℝ := fun x => cF * (w x * G x)
    have hC : Integrable C μ := hFG.sub (hF.const_mul cG)
    have hD : Integrable D μ := hG.const_mul cF
    have hAeq : A = fun x => C x - D x := by funext x; dsimp [A, C, D]
    have hfun : (fun x => w x * ((F x - cF) * (G x - cG))) = fun x => A x + B x := by
      funext x
      dsimp [A, B]
      ring
    rw [hfun, integral_add (hAeq ▸ hC.sub hD) (hw.const_mul (cF * cG))]
    rw [hAeq]
    rw [integral_sub hC hD]
    dsimp [C, D]
    rw [integral_sub hFG (hF.const_mul cG)]
    simp only [integral_const_mul]
  rw [hid]
  have hrewrite :
      ((∫ x, w x * (F x * G x) ∂μ) - cG * (∫ x, w x * F x ∂μ) -
          cF * (∫ x, w x * G x ∂μ) + (cF * cG) * (∫ x, w x ∂μ)) /
          (∫ x, w x ∂μ) - (cFG - cF * cG) =
        ((∫ x, w x * (F x * G x) ∂μ) / (∫ x, w x ∂μ) - cFG) -
          cG * ((∫ x, w x * F x ∂μ) / (∫ x, w x ∂μ) - cF) -
          cF * ((∫ x, w x * G x ∂μ) / (∫ x, w x ∂μ) - cG) := by
    field_simp [hZpos.ne']
    ring
  rw [hrewrite]
  calc
    |_ - _ - _| ≤ |(∫ x, w x * (F x * G x) ∂μ) / (∫ x, w x ∂μ) - cFG| +
        |cG * ((∫ x, w x * F x ∂μ) / (∫ x, w x ∂μ) - cF)| +
        |cF * ((∫ x, w x * G x ∂μ) / (∫ x, w x ∂μ) - cG)| := abs_sub_sub_le _ _ _
    _ ≤ εFG / z + |cG| * (εF / z) + |cF| * (εG / z) := by
      gcongr
      · simpa [abs_mul] using mul_le_mul_of_nonneg_left h2 (abs_nonneg cG)
      · simpa [abs_mul] using mul_le_mul_of_nonneg_left h3 (abs_nonneg cF)
    _ = (εFG + |cF| * εG + |cG| * εF) / z := by ring

/-- Comparing two normalized insertions on two possibly different weighted states: their
    difference is bounded by the separation of the targets plus the two normalized error bars.
    This is the arithmetic behind `cftproof.md`'s "compare an observable before identifying two
    theories" — a trace insertion on the nested side and its archive counterpart — with no
    identification or positivity hypothesis beyond the two mass lower bounds. -/
theorem normalized_insertion_diff_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (w₁ F₁ : α → ℝ) (c₁ ε₁ z₁ : ℝ)
    (hz₁ : 0 < z₁) (hmass₁ : z₁ ≤ ∫ x, w₁ x ∂μ₁) (hw₁ : Integrable w₁ μ₁)
    (hF₁ : Integrable (fun x => w₁ x * F₁ x) μ₁)
    (herr₁ : |∫ x, w₁ x * (F₁ x - c₁) ∂μ₁| ≤ ε₁)
    (μ₂ : Measure β) (w₂ F₂ : β → ℝ) (c₂ ε₂ z₂ : ℝ)
    (hz₂ : 0 < z₂) (hmass₂ : z₂ ≤ ∫ x, w₂ x ∂μ₂) (hw₂ : Integrable w₂ μ₂)
    (hF₂ : Integrable (fun x => w₂ x * F₂ x) μ₂)
    (herr₂ : |∫ x, w₂ x * (F₂ x - c₂) ∂μ₂| ≤ ε₂) :
    |(∫ x, w₁ x * F₁ x ∂μ₁) / (∫ x, w₁ x ∂μ₁) -
        (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)| ≤
      |c₁ - c₂| + ε₁ / z₁ + ε₂ / z₂ := by
  have h1 := normalized_insertion_error μ₁ w₁ F₁ c₁ ε₁ z₁ hz₁ hmass₁ hw₁ hF₁ herr₁
  have h2 := normalized_insertion_error μ₂ w₂ F₂ c₂ ε₂ z₂ hz₂ hmass₂ hw₂ hF₂ herr₂
  have h2' : |c₂ - (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)| ≤ ε₂ / z₂ := by
    rw [abs_sub_comm]
    exact h2
  calc
    |(∫ x, w₁ x * F₁ x ∂μ₁) / (∫ x, w₁ x ∂μ₁) -
        (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)|
        ≤ |(∫ x, w₁ x * F₁ x ∂μ₁) / (∫ x, w₁ x ∂μ₁) - c₁| +
          |c₁ - c₂| +
          |c₂ - (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)| := by
            calc
              |(∫ x, w₁ x * F₁ x ∂μ₁) / (∫ x, w₁ x ∂μ₁) -
                  (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)|
                  ≤ |(∫ x, w₁ x * F₁ x ∂μ₁) / (∫ x, w₁ x ∂μ₁) - c₁| +
                    |c₁ - (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)| := abs_sub_le _ _ _
              _ ≤ |(∫ x, w₁ x * F₁ x ∂μ₁) / (∫ x, w₁ x ∂μ₁) - c₁| +
                    (|c₁ - c₂| + |c₂ - (∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂)|) := by
                    have htri2 := abs_sub_le c₁ c₂
                      ((∫ x, w₂ x * F₂ x ∂μ₂) / (∫ x, w₂ x ∂μ₂))
                    linarith
              _ = _ := by ring
    _ ≤ ε₁ / z₁ + |c₁ - c₂| + ε₂ / z₂ := by
          exact add_le_add (add_le_add h1 (le_refl _)) h2'
    _ = |c₁ - c₂| + ε₁ / z₁ + ε₂ / z₂ := by ring

/-- The insertion error bar is monotone in the residual bound. -/
theorem insertion_error_mono_eps {ε₁ ε₂ z : ℝ} (hε : ε₁ ≤ ε₂) (hz : 0 < z) :
    ε₁ / z ≤ ε₂ / z := by
  exact div_le_div_of_nonneg_right hε hz.le

/-- The insertion error bar is antitone in the mass lower bound. -/
theorem insertion_error_antitone_z {ε z₁ z₂ : ℝ} (hε : 0 ≤ ε) (hz₁ : 0 < z₁)
    (hz : z₁ ≤ z₂) :
    ε / z₂ ≤ ε / z₁ := by
  exact div_le_div_of_nonneg_left hε hz₁ hz

/-- A density that factors through a measurable map pushes forward to the density map. -/
lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {g : β → ENNReal} (hg : Measurable g) :
    Measure.map f (μ.withDensity (fun x => g (f x))) =
      (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hf hs) (fun x => g (f x))]
  rw [← lintegral_indicator hs g, lintegral_map (hg.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s
  · have hx' : x ∈ f ⁻¹' s := hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
  · have hx' : x ∉ f ⁻¹' s := hx
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

lemma pathToSeq_firstFin_apply (N : ℕ) (ω : ℕ → ℝ) {k : ℕ} (hk : k < N + 1) :
    pathToSeq (firstFin N ω) k = ω k := by
  simp [pathToSeq, firstFin, hk]

lemma strangWeight_firstFin (ε : ℝ) (V : ℝ → ℝ) (N : ℕ) (ω : ℕ → ℝ) :
    strangWeight ε V N (pathToSeq (firstFin N ω)) = strangWeight ε V N ω := by
  unfold strangWeight
  have h0 : pathToSeq (firstFin N ω) 0 = ω 0 :=
    pathToSeq_firstFin_apply N ω (by omega)
  have hN : pathToSeq (firstFin N ω) N = ω N :=
    pathToSeq_firstFin_apply N ω (by omega)
  have hsum : (Finset.Icc 1 (N - 1)).sum
      (fun j => ε * V (pathToSeq (firstFin N ω) j)) =
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (ω j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < N + 1 := by
      have := (Finset.mem_Icc.mp hj).2
      omega
    rw [pathToSeq_firstFin_apply N ω hjlt]
  rw [h0, hsum, hN]

/-- The finite-time Strang-weighted Mehler trajectory measure. -/
noncomputable def weightedMehlerPathMeasure
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    (ε : ℝ) (V : ℝ → ℝ) (N : ℕ) : Measure (ℕ → ℝ) :=
  (mehlerPathMeasure ρ hρ x).withDensity
    (fun ω => ENNReal.ofReal (strangWeight ε V N ω))

/-- **Finite-marginal identification of the weighted trajectory measure.**  Pushing the
    weighted trajectory measure to its first `N + 1` coordinates gives the finite-slice measure
    weighted by the same Strang weight. -/
theorem weightedMehlerPathMeasure_firstFin
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    (ε : ℝ) (V : ℝ → ℝ) (hV : Measurable V) (N : ℕ) :
    (weightedMehlerPathMeasure ρ hρ x ε V N).map (firstFin N) =
      (pathMeasure x (fun j : Fin N => ρ j)).withDensity
        (fun z : Fin (N + 1) → ℝ =>
          ENNReal.ofReal (strangWeight ε V N (pathToSeq z))) := by
  let g : (Fin (N + 1) → ℝ) → ENNReal := fun z =>
    ENNReal.ofReal (strangWeight ε V N (pathToSeq z))
  have hg : Measurable g :=
    (measurable_strangWeight_pathToSeq ε hV).ennreal_ofReal
  have hcomp : (fun ω : ℕ → ℝ => ENNReal.ofReal (strangWeight ε V N ω)) =
      fun ω => g (firstFin N ω) := by
    funext ω
    dsimp [g]
    rw [strangWeight_firstFin]
  dsimp [weightedMehlerPathMeasure]
  rw [hcomp, map_withDensity_comp (f := firstFin N) (measurable_firstFin N) hg]
  rw [mehlerPathMeasure_firstFin]

/-- **Positive weighted trajectory partition mass.**  For a bounded measurable Strang
    potential, the total mass of the weighted trajectory measure is strictly positive. -/
theorem weightedMehlerPathMeasure_univ_pos {ε m M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (hceil : ∀ q, V q ≤ M) (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    0 < weightedMehlerPathMeasure ρ hρ x ε V N Set.univ := by
  have hmap := congrArg (fun μ : Measure (Fin (N + 1) → ℝ) => μ Set.univ)
    (weightedMehlerPathMeasure_firstFin ρ hρ x ε V hVmeas N)
  dsimp only at hmap
  rw [Measure.map_apply (measurable_firstFin N) MeasurableSet.univ] at hmap
  simp only [Set.preimage_univ] at hmap
  rw [hmap, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hwint : Integrable (fun z : Fin (N + 1) → ℝ =>
      strangWeight ε V N (pathToSeq z))
      (pathMeasure x (fun j : Fin N => ρ j)) :=
    strangWeight_integrable_of_floor (ε := ε) (m := m) hε hVmeas hN hfloor
      (fun j : Fin N => ρ j) (fun i => hρ i) x
  have hwnn : 0 ≤ᵐ[pathMeasure x (fun j : Fin N => ρ j)]
      fun z : Fin (N + 1) → ℝ => strangWeight ε V N (pathToSeq z) :=
    Filter.Eventually.of_forall fun z =>
      le_of_lt (strangWeight_pos ε V N (pathToSeq z))
  have heq : ENNReal.ofReal (∫ z : Fin (N + 1) → ℝ,
      strangWeight ε V N (pathToSeq z) ∂pathMeasure x (fun j : Fin N => ρ j)) =
      ∫⁻ z : Fin (N + 1) → ℝ,
        ENNReal.ofReal (strangWeight ε V N (pathToSeq z))
        ∂pathMeasure x (fun j : Fin N => ρ j) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwint hwnn
  rw [← heq]
  apply ENNReal.ofReal_pos.mpr
  exact lt_of_lt_of_le (Real.exp_pos _)
    (weighted_pathMeasure_real_ge hε V hVmeas hN hfloor hceil
      (fun j : Fin N => ρ j) (fun i => hρ i) x)

/-- **Exact mass of the weighted trajectory measure.**  Its total mass is the finite-slice
    Strang partition integral against `pathMeasure`. -/
theorem weightedMehlerPathMeasure_univ_eq {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    weightedMehlerPathMeasure ρ hρ x ε V N Set.univ =
      ENNReal.ofReal (∫ z : Fin (N + 1) → ℝ,
        strangWeight ε V N (pathToSeq z) ∂pathMeasure x (fun j : Fin N => ρ j)) := by
  have hmap := congrArg (fun μ : Measure (Fin (N + 1) → ℝ) => μ Set.univ)
    (weightedMehlerPathMeasure_firstFin ρ hρ x ε V hVmeas N)
  dsimp only at hmap
  rw [Measure.map_apply (measurable_firstFin N) MeasurableSet.univ] at hmap
  simp only [Set.preimage_univ] at hmap
  rw [hmap, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hwint : Integrable (fun z : Fin (N + 1) → ℝ =>
      strangWeight ε V N (pathToSeq z))
      (pathMeasure x (fun j : Fin N => ρ j)) :=
    strangWeight_integrable_of_floor (ε := ε) (m := m) hε hVmeas hN hfloor
      (fun j : Fin N => ρ j) (fun i => hρ i) x
  have hwnn : 0 ≤ᵐ[pathMeasure x (fun j : Fin N => ρ j)]
      fun z : Fin (N + 1) → ℝ => strangWeight ε V N (pathToSeq z) :=
    Filter.Eventually.of_forall fun z =>
      le_of_lt (strangWeight_pos ε V N (pathToSeq z))
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwint hwnn).symm

/-- **Mass bound of the weighted trajectory measure.**  A potential bounded below by `m`
    bounds the total trajectory mass by `exp(−ε N m)`. -/
theorem weightedMehlerPathMeasure_univ_le {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    weightedMehlerPathMeasure ρ hρ x ε V N Set.univ ≤
      ENNReal.ofReal (Real.exp (-(ε * N * m))) := by
  rw [weightedMehlerPathMeasure_univ_eq hε V hVmeas hN hfloor ρ hρ x]
  have hle := weighted_pathMeasure_le (ε := ε) (m := m) hε V hN hfloor
    (fun j : Fin N => ρ j) (fun i => hρ i) x
  have hwint : Integrable (fun z : Fin (N + 1) → ℝ =>
      strangWeight ε V N (pathToSeq z))
      (pathMeasure x (fun j : Fin N => ρ j)) :=
    strangWeight_integrable_of_floor (ε := ε) (m := m) hε hVmeas hN hfloor
      (fun j : Fin N => ρ j) (fun i => hρ i) x
  have hwnn : 0 ≤ᵐ[pathMeasure x (fun j : Fin N => ρ j)]
      fun z : Fin (N + 1) → ℝ => strangWeight ε V N (pathToSeq z) :=
    Filter.Eventually.of_forall fun z =>
      le_of_lt (strangWeight_pos ε V N (pathToSeq z))
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwint hwnn]
  exact hle

/-- The weighted trajectory measure has finite total mass when the potential is bounded
    below. -/
theorem weightedMehlerPathMeasure_isFiniteMeasure {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    IsFiniteMeasure (weightedMehlerPathMeasure ρ hρ x ε V N) := by
  constructor
  exact lt_of_le_of_lt (weightedMehlerPathMeasure_univ_le hε V hVmeas hN hfloor ρ hρ x)
    ENNReal.ofReal_lt_top

/-- **Cylinder integral identity of the weighted trajectory measure.**  Integrating any
    bounded measurable function of the first `N + 1` coordinates against the weighted
    trajectory measure gives its integral against the weighted finite-slice path measure. -/
theorem weightedMehlerPathMeasure_integral_cyl
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (ε : ℝ) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : ℕ → ℝ, F (firstFin N ω) ∂weightedMehlerPathMeasure ρ hρ x ε V N) =
      ∫ z : Fin (N + 1) → ℝ, F z ∂
        (pathMeasure x (fun j : Fin N => ρ j)).withDensity
          (fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq z))) := by
  set ν := (pathMeasure x (fun j : Fin N => ρ j)).withDensity
    (fun z : Fin (N + 1) → ℝ =>
      ENNReal.ofReal (strangWeight ε V N (pathToSeq z))) with hν
  have hmap : ν = (weightedMehlerPathMeasure ρ hρ x ε V N).map (firstFin N) := by
    rw [hν]
    exact (weightedMehlerPathMeasure_firstFin ρ hρ x ε V hVmeas N).symm
  rw [hmap]
  exact (integral_map (measurable_firstFin N).aemeasurable hF.aestronglyMeasurable).symm

/-- **Normalized cylinder expectation of the weighted trajectory measure.**  The ratio of
    the cylinder integral by the total mass equals the normalized finite-slice weighted
    expectation. -/
theorem weightedMehlerPathMeasure_normalized_cyl
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (ε : ℝ) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : ℕ → ℝ, F (firstFin N ω) ∂weightedMehlerPathMeasure ρ hρ x ε V N) /
        (weightedMehlerPathMeasure ρ hρ x ε V N).real Set.univ =
      (∫ z : Fin (N + 1) → ℝ, F z ∂
        (pathMeasure x (fun j : Fin N => ρ j)).withDensity
          (fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq z)))) /
        ((pathMeasure x (fun j : Fin N => ρ j)).withDensity
          (fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq z)))).real Set.univ := by
  rw [weightedMehlerPathMeasure_integral_cyl ρ hρ x ε V hVmeas F hF]
  have hmap := congrArg (fun μ : Measure (Fin (N + 1) → ℝ) => μ Set.univ)
    (weightedMehlerPathMeasure_firstFin ρ hρ x ε V hVmeas N)
  dsimp only at hmap
  rw [Measure.map_apply (measurable_firstFin N) MeasurableSet.univ] at hmap
  simp only [Set.preimage_univ] at hmap
  rw [measureReal_def, hmap]
  rfl

/-- **Real integral against the weighted finite-slice measure.**  Integrating against
    `pathMeasure.withDensity (ofReal ∘ strangWeight)` equals integrating the Strang weight
    times the integrand against `pathMeasure`. -/
theorem weighted_pathMeasure_integral_eq {N : ℕ} (ρ : Fin N → ℝ) (x : ℝ) (ε : ℝ)
    (V : ℝ → ℝ) (hVmeas : Measurable V) (F : (Fin (N + 1) → ℝ) → ℝ) :
    (∫ z : Fin (N + 1) → ℝ, F z ∂
      (pathMeasure x ρ).withDensity
        (fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq z)))) =
      ∫ z : Fin (N + 1) → ℝ,
        strangWeight ε V N (pathToSeq z) * F z ∂pathMeasure x ρ := by
  set w : (Fin (N + 1) → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq z)) with hw
  have hwmeas : Measurable w :=
    (measurable_strangWeight_pathToSeq ε hVmeas).ennreal_ofReal
  have hwtop : ∀ᵐ z ∂pathMeasure x ρ, w z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hwmeas hwtop]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [show (w z).toReal = strangWeight ε V N (pathToSeq z) from
    ENNReal.toReal_ofReal (le_of_lt (strangWeight_pos ε V N (pathToSeq z)))]

/-- **Cylinder integral against `pathMeasure`.**  A cylinder observable of the weighted
    trajectory measure equals the Strang-weighted `pathMeasure` integral of the observable. -/
theorem weightedMehlerPathMeasure_integral_cyl_pathMeasure
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (ε : ℝ) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : ℕ → ℝ, F (firstFin N ω) ∂weightedMehlerPathMeasure ρ hρ x ε V N) =
      ∫ z : Fin (N + 1) → ℝ,
        strangWeight ε V N (pathToSeq z) * F z ∂pathMeasure x (fun j : Fin N => ρ j) := by
  rw [weightedMehlerPathMeasure_integral_cyl ρ hρ x ε V hVmeas F hF]
  exact weighted_pathMeasure_integral_eq (fun j : Fin N => ρ j) x ε V hVmeas F

/-- **Real total mass of the weighted trajectory measure.**  Under a lower bound on the
    potential, the real total mass equals the finite-slice Strang partition integral. -/
theorem weightedMehlerPathMeasure_real_univ_eq {ε m : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    (weightedMehlerPathMeasure ρ hρ x ε V N).real Set.univ =
      ∫ z : Fin (N + 1) → ℝ,
        strangWeight ε V N (pathToSeq z) ∂pathMeasure x (fun j : Fin N => ρ j) := by
  rw [measureReal_def, weightedMehlerPathMeasure_univ_eq hε V hVmeas hN hfloor ρ hρ x]
  have hnn : 0 ≤ ∫ z : Fin (N + 1) → ℝ,
      strangWeight ε V N (pathToSeq z) ∂pathMeasure x (fun j : Fin N => ρ j) :=
    integral_nonneg fun z => le_of_lt (strangWeight_pos ε V N (pathToSeq z))
  exact ENNReal.toReal_ofReal hnn

/-- **Normalized cylinder expectation in path-integral form.**  The normalized weighted
    trajectory expectation of a cylinder observable is the ratio of Strang-weighted
    `pathMeasure` integrals. -/
theorem weightedMehlerPathMeasure_normalized_cyl_pathMeasure {ε m : ℝ} (hε : 0 ≤ ε)
    (V : ℝ → ℝ) (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N)
    (hfloor : ∀ q, m ≤ V q) (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : ℕ → ℝ, F (firstFin N ω) ∂weightedMehlerPathMeasure ρ hρ x ε V N) /
        (weightedMehlerPathMeasure ρ hρ x ε V N).real Set.univ =
      (∫ z : Fin (N + 1) → ℝ,
          strangWeight ε V N (pathToSeq z) * F z ∂pathMeasure x (fun j : Fin N => ρ j)) /
        (∫ z : Fin (N + 1) → ℝ,
          strangWeight ε V N (pathToSeq z) ∂pathMeasure x (fun j : Fin N => ρ j)) := by
  rw [weightedMehlerPathMeasure_integral_cyl_pathMeasure ρ hρ x ε V hVmeas F hF,
    weightedMehlerPathMeasure_real_univ_eq hε V hVmeas hN hfloor ρ hρ x]

/-- **Real mass lower bound of the weighted trajectory measure.**  For a bounded measurable
    Strang potential, the real total mass is at least `exp(−ε N M)`. -/
theorem weightedMehlerPathMeasure_real_univ_ge {ε m M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (hceil : ∀ q, V q ≤ M) (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    Real.exp (-(ε * N * M)) ≤
      (weightedMehlerPathMeasure ρ hρ x ε V N).real Set.univ := by
  rw [weightedMehlerPathMeasure_real_univ_eq hε V hVmeas hN hfloor ρ hρ x]
  exact weighted_pathMeasure_real_ge hε V hVmeas hN hfloor hceil
    (fun j : Fin N => ρ j) (fun i => hρ i) x

/-- **Positive real mass of the weighted trajectory measure.** -/
theorem weightedMehlerPathMeasure_real_univ_pos {ε m M : ℝ} (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N) (hfloor : ∀ q, m ≤ V q)
    (hceil : ∀ q, V q ≤ M) (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    0 < (weightedMehlerPathMeasure ρ hρ x ε V N).real Set.univ :=
  lt_of_lt_of_le (Real.exp_pos _)
    (weightedMehlerPathMeasure_real_univ_ge hε V hVmeas hN hfloor hceil ρ hρ x)

/-- **Normalized cylinder insertion error.**  A finite-slice residual bound for a measurable
    cylinder observable gives an error bar `δ / exp(−ε N M)` for its normalized expectation
    under the weighted trajectory measure. -/
theorem weightedMehlerPathMeasure_normalized_cyl_error {ε m M : ℝ} (hε : 0 ≤ ε)
    (V : ℝ → ℝ) (hVmeas : Measurable V) {N : ℕ} (hN : 0 < N)
    (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M)
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) (c δ : ℝ)
    (hFint : Integrable (fun z : Fin (N + 1) → ℝ =>
      strangWeight ε V N (pathToSeq z) * F z) (pathMeasure x (fun j : Fin N => ρ j)))
    (herr : |∫ z : Fin (N + 1) → ℝ,
      strangWeight ε V N (pathToSeq z) * (F z - c) ∂pathMeasure x (fun j : Fin N => ρ j)| ≤ δ) :
    |(∫ ω : ℕ → ℝ, F (firstFin N ω) ∂weightedMehlerPathMeasure ρ hρ x ε V N) /
        (weightedMehlerPathMeasure ρ hρ x ε V N).real Set.univ - c| ≤
      δ / Real.exp (-(ε * N * M)) := by
  rw [weightedMehlerPathMeasure_normalized_cyl_pathMeasure hε V hVmeas hN hfloor ρ hρ x F hF]
  exact normalized_insertion_error (pathMeasure x (fun j : Fin N => ρ j))
    (fun z => strangWeight ε V N (pathToSeq z)) F c δ (Real.exp (-(ε * N * M)))
    (Real.exp_pos _) (weighted_pathMeasure_real_ge hε V hVmeas hN hfloor hceil
      (fun j : Fin N => ρ j) (fun i => hρ i) x)
    (strangWeight_integrable_of_floor (ε := ε) (m := m) hε hVmeas hN hfloor
      (fun j : Fin N => ρ j) (fun i => hρ i) x) hFint herr

/-- **One-slice-beyond-horizon marginal.**  The Strang weight of horizon `N` depends only on
    the first `N + 1` coordinates, so the finite marginal on the next slice extends the weighted
    finite-slice law by one free Mehler transition. -/
theorem weightedMehlerPathMeasure_firstFin_succ
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    (ε : ℝ) (V : ℝ → ℝ) (hV : Measurable V) (N : ℕ) :
    (weightedMehlerPathMeasure ρ hρ x ε V N).map (firstFin (N + 1)) =
      (pathMeasure x (fun j : Fin (N + 1) => ρ j)).withDensity
        (fun z : Fin (N + 2) → ℝ =>
          ENNReal.ofReal (strangWeight ε V N
            (pathToSeq (fun j : Fin (N + 1) =>
              z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))) := by
  let trunc : (Fin (N + 2) → ℝ) → (Fin (N + 1) → ℝ) :=
    fun z j => z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let g : (Fin (N + 2) → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq (trunc z)))
  have htrunc_meas : Measurable trunc :=
    measurable_pi_lambda trunc (fun j : Fin (N + 1) =>
      measurable_pi_apply (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (N + 2)))
  have hg : Measurable g :=
    ((measurable_strangWeight_pathToSeq ε hV).comp htrunc_meas).ennreal_ofReal
  have hcomp : (fun ω : ℕ → ℝ => ENNReal.ofReal (strangWeight ε V N ω)) =
      fun ω => g (firstFin (N + 1) ω) := by
    funext ω
    dsimp [g, trunc]
    congr 1
    have hfirst : (fun j : Fin (N + 1) =>
        firstFin (N + 1) ω ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = firstFin N ω := by
      funext j
      simp [firstFin]
    rw [hfirst, strangWeight_firstFin]
  dsimp [weightedMehlerPathMeasure]
  rw [hcomp, map_withDensity_comp (f := firstFin (N + 1)) (measurable_firstFin (N + 1)) hg]
  rw [mehlerPathMeasure_firstFin]

/-- Truncate a path on `Fin (N + k + 1)` to its first `N + 1` coordinates. -/
def truncFin (N k : ℕ) (z : Fin (N + k + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun j => z ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩

lemma measurable_truncFin (N k : ℕ) : Measurable (truncFin N k) :=
  measurable_pi_lambda (truncFin N k) (fun j : Fin (N + 1) =>
    measurable_pi_apply
      (⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩ : Fin (N + k + 1)))

lemma truncFin_firstFin (N k : ℕ) (ω : ℕ → ℝ) :
    truncFin N k (firstFin (N + k) ω) = firstFin N ω := by
  funext j
  simp [truncFin, firstFin]

lemma strangWeight_truncFin_firstFin (ε : ℝ) (V : ℝ → ℝ) (N k : ℕ) (ω : ℕ → ℝ) :
    strangWeight ε V N (pathToSeq (truncFin N k (firstFin (N + k) ω))) =
      strangWeight ε V N ω := by
  rw [truncFin_firstFin, strangWeight_firstFin]

/-- **Weighted trajectory marginal at any horizon past the weight horizon.**  The Strang
    weight of horizon `N` depends only on the first `N + 1` coordinates, so for every `k` the
    marginal on `Fin (N + k + 1)` is the finite-slice path measure on `N + k` steps weighted
    by that same horizon-`N` weight after truncating the extra coordinates. -/
theorem weightedMehlerPathMeasure_firstFin_add
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    (ε : ℝ) (V : ℝ → ℝ) (hV : Measurable V) (N k : ℕ) :
    (weightedMehlerPathMeasure ρ hρ x ε V N).map (firstFin (N + k)) =
      (pathMeasure x (fun j : Fin (N + k) => ρ j)).withDensity
        (fun z : Fin (N + k + 1) → ℝ =>
          ENNReal.ofReal (strangWeight ε V N
            (pathToSeq (truncFin N k z)))) := by
  let g : (Fin (N + k + 1) → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal (strangWeight ε V N (pathToSeq (truncFin N k z)))
  have hg : Measurable g :=
    ((measurable_strangWeight_pathToSeq ε hV).comp
      (measurable_truncFin N k)).ennreal_ofReal
  have hcomp : (fun ω : ℕ → ℝ => ENNReal.ofReal (strangWeight ε V N ω)) =
      fun ω => g (firstFin (N + k) ω) := by
    funext ω
    dsimp [g]
    rw [strangWeight_truncFin_firstFin]
  dsimp [weightedMehlerPathMeasure]
  rw [hcomp, map_withDensity_comp (f := firstFin (N + k))
    (measurable_firstFin (N + k)) hg]
  rw [mehlerPathMeasure_firstFin]

/-- Integrating a density of the form `ofReal ∘ w` against `pathMeasure` equals the
    `w`-weighted path-measure integral. -/
theorem pathMeasure_integral_withDensity {N : ℕ} (ρ : Fin N → ℝ) (x : ℝ)
    (w : (Fin (N + 1) → ℝ) → ℝ) (hwmeas : Measurable w) (hwpos : ∀ z, 0 ≤ w z)
    (F : (Fin (N + 1) → ℝ) → ℝ) :
    (∫ z : Fin (N + 1) → ℝ, F z ∂
      (pathMeasure x ρ).withDensity (fun z => ENNReal.ofReal (w z))) =
      ∫ z : Fin (N + 1) → ℝ, w z * F z ∂pathMeasure x ρ := by
  have hw : Measurable (fun z : Fin (N + 1) → ℝ => ENNReal.ofReal (w z)) :=
    hwmeas.ennreal_ofReal
  have hwtop : ∀ᵐ z ∂pathMeasure x ρ,
      (fun z : Fin (N + 1) → ℝ => ENNReal.ofReal (w z)) z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw hwtop]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hwpos z)]

/-- **Cylinder integral at any horizon past the weight horizon.**  A measurable cylinder
    observable of the first `N + k + 1` coordinates has a Strang-weighted `pathMeasure`
    integral on `N + k` steps, with the horizon-`N` weight truncated to the first `N + 1`
    coordinates. -/
theorem weightedMehlerPathMeasure_integral_cyl_firstFin_add
    (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (ε : ℝ) (V : ℝ → ℝ)
    (hVmeas : Measurable V) (N k : ℕ) (F : (Fin (N + k + 1) → ℝ) → ℝ)
    (hF : Measurable F) :
    (∫ ω : ℕ → ℝ, F (firstFin (N + k) ω) ∂
        weightedMehlerPathMeasure ρ hρ x ε V N) =
      ∫ z : Fin (N + k + 1) → ℝ,
        strangWeight ε V N (pathToSeq (truncFin N k z)) * F z ∂
          pathMeasure x (fun j : Fin (N + k) => ρ j) := by
  let w : (Fin (N + k + 1) → ℝ) → ℝ :=
    fun z => strangWeight ε V N (pathToSeq (truncFin N k z))
  have hwmeas : Measurable w :=
    (measurable_strangWeight_pathToSeq ε hVmeas).comp (measurable_truncFin N k)
  have hwpos : ∀ z, 0 ≤ w z := fun z => le_of_lt (strangWeight_pos ε V N _)
  have hstep : (∫ z : Fin (N + k + 1) → ℝ,
        strangWeight ε V N (pathToSeq (truncFin N k z)) * F z ∂
          pathMeasure x (fun j : Fin (N + k) => ρ j)) =
      ∫ z : Fin (N + k + 1) → ℝ, F z ∂
        (pathMeasure x (fun j : Fin (N + k) => ρ j)).withDensity
          (fun z => ENNReal.ofReal (strangWeight ε V N
            (pathToSeq (truncFin N k z)))) := by
    dsimp only [w] at hwmeas hwpos ⊢
    exact (pathMeasure_integral_withDensity (fun j : Fin (N + k) => ρ j) x
      (fun z => strangWeight ε V N (pathToSeq (truncFin N k z))) hwmeas hwpos F).symm
  rw [hstep, ← weightedMehlerPathMeasure_firstFin_add ρ hρ x ε V hVmeas N k]
  exact (integral_map (measurable_firstFin (N + k)).aemeasurable
    hF.aestronglyMeasurable).symm

end BookProof.WeightedPathMeasure
