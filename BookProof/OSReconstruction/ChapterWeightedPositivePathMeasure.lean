import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureDyadic
import BookProof.OSReconstruction.ChapterWeightedPathMeasure

/-!
# Chapter WeightedPositivePathMeasure — H3 / P1 weighted positive-time path measures

Attaches the uniform-schedule Strang weight to the free continuum bridge measure
`positivePathMeasure x` on positive times.  The weight factors through the finite grid tuple
`(x, ω(T/N), …, ω(T))`, and the grid pushforward is the uniform finite-slice `pathMeasure`.
-/

noncomputable section

namespace BookProof.WeightedPositivePathMeasure

open MeasureTheory Filter Topology
open BookProof.PathMeasureDyadic
open BookProof.PathMeasureMarginal
open BookProof.PathMeasureInduction
open BookProof.WeightedPathMeasure
open BookProof.StrangPotentialWeight
open BookProof.FinitePathMeasure

/-- The `k`-th positive grid time `T * (k + 1) / N`.  The definition is total; the stated
value is proved under `0 < T` and `0 < N`. -/
def gridTime (T : ℝ) (N : ℕ) (k : Fin N) : PositiveTime :=
  if h : 0 < T * ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) then ⟨_, h⟩ else ⟨1, by norm_num⟩

lemma gridTime_val {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (k : Fin N) :
    (gridTime T N k).val = T * ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hpos : 0 < T * ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
    apply div_pos (mul_pos hT (by positivity))
    exact_mod_cast hN
  unfold gridTime
  rw [dif_pos hpos]

lemma gridTime_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    StrictMono (gridTime T N) := by
  intro i j hij
  apply Subtype.mk_lt_mk.mpr
  change (gridTime T N i).val < (gridTime T N j).val
  rw [gridTime_val hT hN, gridTime_val hT hN]
  have hij' : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show i.val + 1 < j.val + 1 by omega)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' hT) (by exact_mod_cast hN)

/-- The finite set of positive grid times. -/
def gridSet (T : ℝ) (N : ℕ) : Finset PositiveTime :=
  Finset.univ.image (gridTime T N)

lemma gridSet_card {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (gridSet T N).card = N := by
  rw [gridSet, Finset.card_image_of_injective _ (gridTime_strictMono hT hN).injective]
  simp

lemma gridTime_mem_gridSet (T : ℝ) (N : ℕ) (k : Fin N) :
    gridTime T N k ∈ gridSet T N := by
  simp [gridSet]

/-- The increasing enumeration of the positive grid set. -/
def gridOrderEmbOfFin {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    Fin N ↪o PositiveTime :=
  (gridSet T N).orderEmbOfFin (gridSet_card hT hN)

/-- The tuple `(x, ω(T/N), …, ω(T))` of the starting value and the positive grid values. -/
def gridTuple (x T : ℝ) (N : ℕ) (ω : PositiveTime → ℝ) : Fin (N + 1) → ℝ :=
  fun i => if h : i.val = 0 then x else
    ω (gridTime T N ⟨i.val - 1, by omega⟩)

lemma gridTuple_zero (x T : ℝ) (N : ℕ) (ω : PositiveTime → ℝ) :
    gridTuple x T N ω 0 = x := by
  simp [gridTuple]

lemma gridTuple_succ (x T : ℝ) (N : ℕ) (ω : PositiveTime → ℝ) (i : Fin N) :
    gridTuple x T N ω i.succ = ω (gridTime T N i) := by
  simp only [gridTuple]
  have hne : (i.succ : Fin (N + 1)).val ≠ 0 := by simp
  rw [dif_neg hne]
  congr 1

lemma measurable_gridTuple_apply (x T : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    Measurable (fun ω : PositiveTime → ℝ => gridTuple x T N ω i) := by
  by_cases hi : i.val = 0
  · simp only [gridTuple, dif_pos hi]
    exact measurable_const
  · simp only [gridTuple, dif_neg hi]
    exact measurable_pi_apply _

lemma measurable_gridTuple (x T : ℝ) (N : ℕ) :
    Measurable (gridTuple x T N : (PositiveTime → ℝ) → (Fin (N + 1) → ℝ)) :=
  measurable_pi_lambda _ (fun i => measurable_gridTuple_apply x T N i)

/-- The grid path as a sequence: `0` outside the finite tuple. -/
def gridPath (x T : ℝ) (N : ℕ) (ω : PositiveTime → ℝ) : ℕ → ℝ :=
  pathToSeq (gridTuple x T N ω)

lemma gridPath_eq_pathToSeq_gridTuple (x T : ℝ) (N : ℕ) (ω : PositiveTime → ℝ) :
    gridPath x T N ω = pathToSeq (gridTuple x T N ω) := rfl

lemma measurable_gridPath_apply (x T : ℝ) (N : ℕ) (k : ℕ) :
    Measurable (fun ω : PositiveTime → ℝ => gridPath x T N ω k) := by
  by_cases hk : k < N + 1
  · simp only [gridPath, pathToSeq, dif_pos hk]
    exact measurable_gridTuple_apply x T N ⟨k, hk⟩
  · simp only [gridPath, pathToSeq, dif_neg hk]
    exact measurable_const

/-- The sampled Strang weight on the positive grid. -/
def sampledGridWeight (x T : ℝ) (V : ℝ → ℝ) (N : ℕ) (ω : PositiveTime → ℝ) : ℝ :=
  strangWeight (T / (N : ℝ)) V N (gridPath x T N ω)

lemma measurable_sampledGridWeight {x T : ℝ} {V : ℝ → ℝ} (hV : Measurable V) (N : ℕ) :
    Measurable (fun ω : PositiveTime → ℝ => sampledGridWeight x T V N ω) := by
  have hcoord : Measurable (fun ω : PositiveTime → ℝ => V (gridPath x T N ω 0)) :=
    hV.comp (measurable_gridPath_apply x T N 0)
  have hsum : Measurable (fun ω : PositiveTime → ℝ =>
      (Finset.Icc 1 (N - 1)).sum (fun j => T / (N : ℝ) * V (gridPath x T N ω j))) :=
    Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (hV.comp (measurable_gridPath_apply x T N j)))
  have hNmeas : Measurable (fun ω : PositiveTime → ℝ => V (gridPath x T N ω N)) :=
    hV.comp (measurable_gridPath_apply x T N N)
  unfold sampledGridWeight strangWeight
  refine Real.continuous_exp.measurable.comp ?_
  have h0 : Measurable (fun ω : PositiveTime → ℝ =>
      T / (N : ℝ) / 2 * V (gridPath x T N ω 0)) :=
    measurable_const.mul hcoord
  have hlast : Measurable (fun ω : PositiveTime → ℝ =>
      T / (N : ℝ) / 2 * V (gridPath x T N ω N)) :=
    measurable_const.mul hNmeas
  exact ((h0.add hsum).add hlast).neg

/-- The Strang weight on a finite grid tuple. -/
def gridWeight (T : ℝ) (V : ℝ → ℝ) (N : ℕ) (z : Fin (N + 1) → ℝ) : ℝ :=
  strangWeight (T / (N : ℝ)) V N (pathToSeq z)

lemma sampledGridWeight_eq_gridWeight_comp (x T : ℝ) (V : ℝ → ℝ) (N : ℕ)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T V N ω = gridWeight T V N (gridTuple x T N ω) := rfl

lemma measurable_gridWeight {T : ℝ} {V : ℝ → ℝ} (hV : Measurable V) (N : ℕ) :
    Measurable (fun z : Fin (N + 1) → ℝ => gridWeight T V N z) :=
  measurable_strangWeight_pathToSeq (T / (N : ℝ)) hV

/-- The weighted positive-time measure. -/
def weightedPositivePathMeasure (x T : ℝ) (V : ℝ → ℝ) (N : ℕ) :
    Measure (PositiveTime → ℝ) :=
  (positivePathMeasure x).withDensity
    (fun ω => ENNReal.ofReal (sampledGridWeight x T V N ω))

/-- The positive-time path extended by the initial value `x` at nonpositive times. -/
def pathValue (x : ℝ) (ω : PositiveTime → ℝ) (t : ℝ) : ℝ :=
  if h : 0 < t then ω ⟨t, h⟩ else x

lemma pathValue_of_pos (x : ℝ) (ω : PositiveTime → ℝ) {t : ℝ} (ht : 0 < t) :
    pathValue x ω t = ω ⟨t, ht⟩ := by
  simp [pathValue, dif_pos ht]

lemma pathValue_nonpos (x : ℝ) (ω : PositiveTime → ℝ) {t : ℝ} (ht : ¬ 0 < t) :
    pathValue x ω t = x := by
  simp [pathValue, dif_neg ht]

/-- The continuum grid action `∫₀ᵀ V(ω(t)) dt`. -/
def continuumGridAction (x T : ℝ) (V : ℝ → ℝ) (ω : PositiveTime → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, V (pathValue x ω t)

/-- The continuum grid weight `exp(-∫₀ᵀ V(ω(t)) dt)`. -/
def continuumGridWeight (x T : ℝ) (V : ℝ → ℝ) (ω : PositiveTime → ℝ) : ℝ :=
  Real.exp (-(continuumGridAction x T V ω))

/-- A finite-time cylinder observable. -/
def cylinderObservable (I : Finset PositiveTime) (f : (I → ℝ) → ℝ)
    (ω : PositiveTime → ℝ) : ℝ :=
  f (fun i : I => ω i)

/-- Splitting a finite path into its starting coordinate and its tail. -/
def splitZeroEquiv (N : ℕ) :
    (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) where
  toFun z := (z 0, fun i : Fin N => z i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv z := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext i
    · simp
    · simp
  measurable_toFun :=
    (measurable_pi_apply (0 : Fin (N + 1))).prodMk
      (measurable_pi_lambda _ (fun i : Fin N => measurable_pi_apply i.succ))
  measurable_invFun := by
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using measurable_fst
    · intro j
      simpa using (measurable_pi_apply j).comp measurable_snd

lemma sampledGridWeight_nonneg (x T : ℝ) (V : ℝ → ℝ) (N : ℕ) (ω : PositiveTime → ℝ) :
    0 ≤ sampledGridWeight x T V N ω :=
  le_of_lt (strangWeight_pos _ _ _ _)

lemma sampledGridWeight_le_exp_floor {x T : ℝ} {V : ℝ → ℝ} {m : ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hV : ∀ q, m ≤ V q) (ω : PositiveTime → ℝ) :
    sampledGridWeight x T V N ω ≤ Real.exp (-(T * m)) := by
  have hε : 0 ≤ T / (N : ℝ) := div_nonneg hT (by exact_mod_cast hN.le)
  have h := strangWeight_le_of_floor (ε := T / (N : ℝ)) (m := m) hε V hN hV
    (gridPath x T N ω)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprod : T / (N : ℝ) * (N : ℝ) = T := by field_simp [hNne]
  simpa [sampledGridWeight, hprod] using h

lemma sampledGridWeight_ge_exp_ceil {x T : ℝ} {V : ℝ → ℝ} {M : ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hV : ∀ q, V q ≤ M) (ω : PositiveTime → ℝ) :
    Real.exp (-(T * M)) ≤ sampledGridWeight x T V N ω := by
  have hε : 0 ≤ T / (N : ℝ) := div_nonneg hT (by exact_mod_cast hN.le)
  have h := strangWeight_ge_of_ceiling (ε := T / (N : ℝ)) (M := M) hε V hN hV
    (gridPath x T N ω)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprod : T / (N : ℝ) * (N : ℝ) = T := by field_simp [hNne]
  simpa [sampledGridWeight, hprod] using h

lemma weightedPositivePathMeasure_univ_le {x T m : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hV : ∀ q, m ≤ V q) :
    weightedPositivePathMeasure x T V N Set.univ ≤ ENNReal.ofReal (Real.exp (-(T * m))) := by
  haveI : IsProbabilityMeasure (positivePathMeasure x) := positivePathMeasure_isProbability x
  rw [weightedPositivePathMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc
    ∫⁻ ω, ENNReal.ofReal (sampledGridWeight x T V N ω) ∂positivePathMeasure x
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(T * m))) ∂positivePathMeasure x := by
          apply lintegral_mono
          intro ω
          exact ENNReal.ofReal_le_ofReal (sampledGridWeight_le_exp_floor hT hN hV ω)
    _ = ENNReal.ofReal (Real.exp (-(T * m))) * (positivePathMeasure x) Set.univ := by
          rw [lintegral_const]
    _ = ENNReal.ofReal (Real.exp (-(T * m))) := by rw [measure_univ, mul_one]

lemma weightedPositivePathMeasure_univ_ge {x T M : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hV : ∀ q, V q ≤ M) :
    ENNReal.ofReal (Real.exp (-(T * M))) ≤ weightedPositivePathMeasure x T V N Set.univ := by
  haveI : IsProbabilityMeasure (positivePathMeasure x) := positivePathMeasure_isProbability x
  rw [weightedPositivePathMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc
    ENNReal.ofReal (Real.exp (-(T * M)))
        = ENNReal.ofReal (Real.exp (-(T * M))) * (positivePathMeasure x) Set.univ := by
          rw [measure_univ, mul_one]
    _ = ∫⁻ _, ENNReal.ofReal (Real.exp (-(T * M))) ∂positivePathMeasure x := by
          rw [lintegral_const]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (sampledGridWeight x T V N ω) ∂positivePathMeasure x := by
          apply lintegral_mono
          intro ω
          exact ENNReal.ofReal_le_ofReal (sampledGridWeight_ge_exp_ceil hT hN hV ω)

lemma weightedPositivePathMeasure_isFiniteMeasure {x T m : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hV : ∀ q, m ≤ V q) :
    IsFiniteMeasure (weightedPositivePathMeasure x T V N) := by
  refine ⟨?_⟩
  exact lt_of_le_of_lt (weightedPositivePathMeasure_univ_le hT hN hV) (by simp)

lemma weightedPositivePathMeasure_univ_pos {x T m M : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M) :
    0 < weightedPositivePathMeasure x T V N Set.univ :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    (weightedPositivePathMeasure_univ_ge hT hN hM)

lemma sampledGridWeight_zero {x T : ℝ} {N : ℕ} (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T (fun _ => 0) N ω = 1 := by
  unfold sampledGridWeight
  rw [strangWeight_const _ 0 hN]
  simp

lemma weightedPositivePathMeasure_zero {x T : ℝ} {N : ℕ} (hN : 0 < N) :
    weightedPositivePathMeasure x T (fun _ => 0) N = positivePathMeasure x := by
  unfold weightedPositivePathMeasure
  have hfun : (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T (fun _ => 0) N ω)) = fun _ => 1 := by
    funext ω
    rw [sampledGridWeight_zero hN ω]
    simp
  rw [hfun]
  simpa using (withDensity_one (μ := positivePathMeasure x))

lemma strangWeight_antitone {ε : ℝ} (hε : 0 ≤ ε) {V W : ℝ → ℝ}
    (hVW : ∀ q, V q ≤ W q) (N : ℕ) (q : ℕ → ℝ) :
    strangWeight ε W N q ≤ strangWeight ε V N q := by
  unfold strangWeight
  apply Real.exp_le_exp.mpr
  have hε2 : 0 ≤ ε / 2 := by linarith
  have h0 : ε / 2 * V (q 0) ≤ ε / 2 * W (q 0) :=
    mul_le_mul_of_nonneg_left (hVW (q 0)) hε2
  have hlast : ε / 2 * V (q N) ≤ ε / 2 * W (q N) :=
    mul_le_mul_of_nonneg_left (hVW (q N)) hε2
  have hsum : (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (q j)) ≤
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * W (q j)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVW (q j)) hε
  linarith

lemma weightedPositivePathMeasure_antitone {x T : ℝ} {V W : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hVW : ∀ q, V q ≤ W q) :
    weightedPositivePathMeasure x T W N ≤ weightedPositivePathMeasure x T V N := by
  unfold weightedPositivePathMeasure
  apply withDensity_mono
  filter_upwards with ω
  exact ENNReal.ofReal_le_ofReal
    (strangWeight_antitone (ε := T / (N : ℝ)) (div_nonneg hT (by positivity)) hVW N (gridPath x T N ω))

lemma sampledGridWeight_const {x T c : ℝ} {N : ℕ} (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T (fun _ => c) N ω = Real.exp (-(T * c)) := by
  unfold sampledGridWeight
  rw [strangWeight_const _ c hN]
  have hNe : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprod : T / (N : ℝ) * (N : ℝ) = T := by field_simp [hNe]
  rw [hprod]

lemma weightedPositivePathMeasure_const {x T c : ℝ} {N : ℕ} (hN : 0 < N) :
    weightedPositivePathMeasure x T (fun _ => c) N =
      ENNReal.ofReal (Real.exp (-(T * c))) • positivePathMeasure x := by
  unfold weightedPositivePathMeasure
  have hfun : (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T (fun _ => c) N ω)) =
      fun _ => ENNReal.ofReal (Real.exp (-(T * c))) := by
    funext ω
    rw [sampledGridWeight_const hN ω]
  rw [hfun, withDensity_const]

lemma weightedPositivePathMeasure_const_univ {x T c : ℝ} {N : ℕ} (hN : 0 < N) :
    weightedPositivePathMeasure x T (fun _ => c) N Set.univ =
      ENNReal.ofReal (Real.exp (-(T * c))) := by
  haveI : IsProbabilityMeasure (positivePathMeasure x) := positivePathMeasure_isProbability x
  rw [weightedPositivePathMeasure_const hN, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]

lemma weightedPositivePathMeasure_integral_eq {x T : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hV : Measurable V) (F : (PositiveTime → ℝ) → ℝ) :
    ∫ ω, F ω ∂weightedPositivePathMeasure x T V N =
      ∫ ω, sampledGridWeight x T V N ω * F ω ∂positivePathMeasure x := by
  rw [weightedPositivePathMeasure]
  have hf : Measurable (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T V N ω)) :=
    (measurable_sampledGridWeight hV N).ennreal_ofReal
  have htop : ∀ᵐ ω ∂positivePathMeasure x,
      ENNReal.ofReal (sampledGridWeight x T V N ω) < ⊤ := by
    filter_upwards with ω
    exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf htop F]
  apply integral_congr_ae
  filter_upwards with ω
  rw [ENNReal.toReal_ofReal (sampledGridWeight_nonneg x T V N ω)]
  simp [smul_eq_mul]

lemma gridPath_eq_pathValue {x T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (ω : PositiveTime → ℝ) {j : ℕ} (hj : j ≤ N) :
    gridPath x T N ω j = pathValue x ω (T * (j : ℝ) / (N : ℝ)) := by
  by_cases hj0 : j = 0
  · subst j
    simp [gridPath, pathToSeq, gridTuple, pathValue]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    have hjlt : j < N + 1 := Nat.lt_succ_of_le hj
    have hk : j - 1 < N := by omega
    have hgrid : gridPath x T N ω j = ω (gridTime T N ⟨j - 1, hk⟩) := by
      simp only [gridPath, pathToSeq, dif_pos hjlt, gridTuple]
      rw [dif_neg (by simpa using hj0)]
    have htimepos : 0 < T * (j : ℝ) / (N : ℝ) := by
      apply div_pos (mul_pos hT (by positivity))
      exact_mod_cast hN
    have hval : (gridTime T N ⟨j - 1, hk⟩).val = T * (j : ℝ) / (N : ℝ) := by
      rw [gridTime_val hT hN]
      have hcast : (((j - 1) + 1 : ℕ) : ℝ) = (j : ℝ) := by
        have : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
        exact_mod_cast this
      rw [hcast]
    rw [hgrid, pathValue_of_pos x ω htimepos]
    congr 1
    apply Subtype.ext
    exact hval

lemma sampledGridWeight_eq_strangWeight_pathValue {x T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) (V : ℝ → ℝ) (ω : PositiveTime → ℝ) :
    sampledGridWeight x T V N ω = sampledStrangWeight T V N (pathValue x ω) := by
  unfold sampledGridWeight sampledStrangWeight strangWeight
  have h0 : gridPath x T N ω 0 = pathValue x ω (T * ((0 : ℕ) : ℝ) / (N : ℝ)) := by
    rw [gridPath_eq_pathValue hT hN ω (Nat.zero_le N)]
  have hNv : gridPath x T N ω N = pathValue x ω (T * (N : ℝ) / (N : ℝ)) :=
    gridPath_eq_pathValue hT hN ω (le_refl N)
  have hmid : ∀ j ∈ Finset.Icc 1 (N - 1),
      gridPath x T N ω j = pathValue x ω (T * (j : ℝ) / (N : ℝ)) := by
    intro j hj
    apply gridPath_eq_pathValue hT hN ω
    have := (Finset.mem_Icc.mp hj).2
    omega
  have hsum : (Finset.Icc 1 (N - 1)).sum
        (fun j => T / (N : ℝ) * V (gridPath x T N ω j)) =
      (Finset.Icc 1 (N - 1)).sum
        (fun j => T / (N : ℝ) * V (pathValue x ω (T * (j : ℝ) / (N : ℝ)))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hmid j hj]
  rw [h0, hNv, hsum]

lemma measurable_cylinderObservable {I : Finset PositiveTime} {f : (I → ℝ) → ℝ}
    (hf : Measurable f) :
    Measurable (cylinderObservable I f) := by
  have hm : Measurable (fun ω : PositiveTime → ℝ => fun i : I => ω (i : PositiveTime)) :=
    measurable_pi_lambda _ (fun i : I => measurable_pi_apply (i : PositiveTime))
  exact hf.comp hm

lemma cylinderObservable_bounded {I : Finset PositiveTime} {f : (I → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ y, |f y| ≤ C) (ω : PositiveTime → ℝ) :
    |cylinderObservable I f ω| ≤ C :=
  hf (fun i : I => ω i)

lemma integral_cylinderObservable_positivePathMeasure {x : ℝ} (I : Finset PositiveTime)
    {f : (I → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, cylinderObservable I f ω ∂positivePathMeasure x =
      ∫ y, f y ∂positiveProjMeasure x I := by
  have hmap : (positivePathMeasure x).map (Finset.restrict I) = positiveProjMeasure x I :=
    positivePathMeasure_isProjectiveLimit x I
  have hmeasR : Measurable (Finset.restrict I : (PositiveTime → ℝ) → (I → ℝ)) :=
    measurable_pi_lambda _ (fun i : I => measurable_pi_apply (i : PositiveTime))
  have hcomp : cylinderObservable I f = f ∘ (Finset.restrict I) := rfl
  rw [hcomp]
  change ∫ ω, f (Finset.restrict I ω) ∂positivePathMeasure x =
    ∫ y, f y ∂positiveProjMeasure x I
  rw [← integral_map (μ := positivePathMeasure x) hmeasR.aemeasurable hf.aestronglyMeasurable,
    hmap]

lemma measure_compl_eq_zero_of_measure_eq_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A)
    (h : μ A = 1) : μ Aᶜ = 0 := by
  rw [measure_compl hA (by simp), measure_univ, h, tsub_self]

lemma map_splitZeroEquiv_of_zero_eq {N : ℕ} (μ : Measure (Fin (N + 1) → ℝ))
    [IsProbabilityMeasure μ] {x : ℝ}
    (hμ0 : μ {z : Fin (N + 1) → ℝ | z 0 = x} = 1) :
    μ.map (splitZeroEquiv N) =
      (Measure.dirac x).prod
        (μ.map (fun z : Fin (N + 1) → ℝ => fun i : Fin N => z i.succ)) := by
  let tail : (Fin (N + 1) → ℝ) → (Fin N → ℝ) := fun z i => z i.succ
  have htail : Measurable tail :=
    measurable_pi_lambda _ (fun i : Fin N => measurable_pi_apply i.succ)
  have hA : MeasurableSet {z : Fin (N + 1) → ℝ | z 0 = x} := by
    show MeasurableSet ((fun z : Fin (N + 1) → ℝ => z 0) ⁻¹' {x})
    exact (measurable_pi_apply (0 : Fin (N + 1))) (measurableSet_singleton x)
  have hAzero : μ {z : Fin (N + 1) → ℝ | z 0 = x}ᶜ = 0 :=
    measure_compl_eq_zero_of_measure_eq_one μ hA hμ0
  rw [Measure.dirac_prod]
  change μ.map (splitZeroEquiv N) = (μ.map tail).map (fun y => (x, y))
  have hf : Measurable (fun y : Fin N → ℝ => (x, y)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map (g := fun y => (x, y)) (f := tail) hf htail]
  ext s hs
  rw [Measure.map_apply (splitZeroEquiv N).measurable hs,
    Measure.map_apply (hf.comp htail) hs]
  change μ (splitZeroEquiv N ⁻¹' s) =
    μ ((fun z : Fin (N + 1) → ℝ => (x, tail z)) ⁻¹' s)
  let A := {z : Fin (N + 1) → ℝ | z 0 = x}
  let S1 := (splitZeroEquiv N) ⁻¹' s
  let S2 := (fun z : Fin (N + 1) → ℝ => (x, tail z)) ⁻¹' s
  have hInter : S1 ∩ A = S2 ∩ A := by
    ext z
    constructor
    · intro hz
      rcases hz with ⟨hz1, hzA⟩
      refine ⟨?_, hzA⟩
      have hz0 : z 0 = x := hzA
      have hfun : splitZeroEquiv N z = (x, tail z) := by
        simp [splitZeroEquiv, tail, hz0]
      show (x, tail z) ∈ s
      rwa [← hfun]
    · intro hz
      rcases hz with ⟨hz2, hzA⟩
      refine ⟨?_, hzA⟩
      have hz0 : z 0 = x := hzA
      have hfun : splitZeroEquiv N z = (x, tail z) := by
        simp [splitZeroEquiv, tail, hz0]
      show splitZeroEquiv N z ∈ s
      rwa [hfun]
  have hnull1 : μ (S1 \ A) = 0 :=
    measure_mono_null (fun z hz => hz.2) hAzero
  have hnull2 : μ (S2 \ A) = 0 :=
    measure_mono_null (fun z hz => hz.2) hAzero
  have hsplit1 : μ S1 = μ (S1 ∩ A) := by
    have h := measure_inter_add_diff (μ := μ) S1 hA
    rw [hnull1, add_zero] at h
    exact h.symm
  have hsplit2 : μ S2 = μ (S2 ∩ A) := by
    have h := measure_inter_add_diff (μ := μ) S2 hA
    rw [hnull2, add_zero] at h
    exact h.symm
  rw [hsplit1, hsplit2, hInter]

lemma measure_eq_of_zero_eq_and_tail_eq {N : ℕ} {μ ν : Measure (Fin (N + 1) → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {x : ℝ}
    (hμ0 : μ {z : Fin (N + 1) → ℝ | z 0 = x} = 1)
    (hν0 : ν {z : Fin (N + 1) → ℝ | z 0 = x} = 1)
    (htail : μ.map (fun z : Fin (N + 1) → ℝ => fun i : Fin N => z i.succ) =
      ν.map (fun z : Fin (N + 1) → ℝ => fun i : Fin N => z i.succ)) :
    μ = ν := by
  have hmap : μ.map (splitZeroEquiv N) = ν.map (splitZeroEquiv N) := by
    rw [map_splitZeroEquiv_of_zero_eq μ hμ0, map_splitZeroEquiv_of_zero_eq ν hν0, htail]
  exact (MeasurableEquiv.map_measurableEquiv_injective (splitZeroEquiv N)) hmap


lemma contBridgeLaw_map_finCongr (x : ℝ) {r r' : ℕ} (h : r = r')
    (t : Fin (r + 1) → ℝ) :
    (contBridgeLaw x t).map
        (fun y : Fin (r + 1) → ℝ => fun j : Fin (r' + 1) =>
          y (Fin.cast (congrArg Nat.succ h).symm j)) =
      contBridgeLaw x (fun j : Fin (r' + 1) =>
        t (Fin.cast (congrArg Nat.succ h).symm j)) := by
  subst h
  simp

lemma positiveProjMeasure_gridSet_map (x T : ℝ) (hT : 0 < T) (n : ℕ) :
    (positiveProjMeasure x (gridSet T (n + 1))).map
        (fun y : gridSet T (n + 1) → ℝ => fun k : Fin (n + 1) =>
          y ⟨gridTime T (n + 1) k, gridTime_mem_gridSet T (n + 1) k⟩) =
      contBridgeLaw x (fun k : Fin (n + 1) =>
        T * ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  let I := gridSet T (n + 1)
  have hN : 0 < n + 1 := Nat.succ_pos n
  have hcard : (gridSet T (n + 1)).card = n + 1 := gridSet_card hT hN
  have hcardI : I.card = n + 1 := hcard
  have hNonempty : I.Nonempty := by
    refine ⟨gridTime T (n + 1) ⟨0, hN⟩, gridTime_mem_gridSet T (n + 1) ⟨0, hN⟩⟩
  let S : (I → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y k => y ⟨gridTime T (n + 1) k, gridTime_mem_gridSet T (n + 1) k⟩
  have hS : Measurable S :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  have hcardInt : I.card = (I.card - 1) + 1 := by
    have := Finset.card_pos.mpr hNonempty
    omega
  let Gv : Fin (I.card - 1 + 1) → PositiveTime := fun k =>
    gridTime T (n + 1) ⟨k.val, by have := k.isLt; omega⟩
  have hGvmem : ∀ k, Gv k ∈ I := fun k => gridTime_mem_gridSet T (n + 1) _
  have hGmono : StrictMono Gv := by
    intro a b hab
    have hab' : (⟨a.val, by have := a.isLt; omega⟩ : Fin (n + 1)) <
        ⟨b.val, by have := b.isLt; omega⟩ := hab
    simpa [Gv] using gridTime_strictMono hT hN hab'
  have hkun : Gv = I.orderEmbOfFin hcardInt :=
    Finset.orderEmbOfFin_unique hcardInt (s := I) hGvmem hGmono
  let eI := I.orderIsoOfFin hcardInt
  let t1 : Fin (I.card - 1 + 1) → ℝ :=
    fun i => (I.orderEmbOfFin hcardInt i).val
  have hval1 : ∀ i : Fin (I.card - 1 + 1), t1 i = (Gv i).val := by
    intro i
    exact congrArg Subtype.val (congrFun hkun i).symm
  change (positiveProjMeasure x I).map S =
    contBridgeLaw x (fun k : Fin (n + 1) =>
      T * ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
  rw [positiveProjMeasure, dif_pos hNonempty]
  dsimp only
  change (Measure.map S
    (Measure.map (fun y : Fin (I.card - 1 + 1) → ℝ => fun j : I => y (eI.symm j))
      (contBridgeLaw x t1))) = _
  let R1 : (Fin (I.card - 1 + 1) → ℝ) → (I → ℝ) := fun y j => y (eI.symm j)
  have hR1 : Measurable R1 :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (eI.symm j))
  rw [Measure.map_map hS hR1]
  have hsub : I.card - 1 = n := by omega
  let Tmap : (Fin (I.card - 1 + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y k => y (Fin.cast (congrArg Nat.succ hsub).symm k)
  have hcomp : S ∘ R1 = Tmap := by
    funext y k
    dsimp [S, R1, Tmap]
    have hcast_val : (Fin.cast (congrArg Nat.succ hsub).symm k).val = k.val := rfl
    have hGval : Gv (Fin.cast (congrArg Nat.succ hsub).symm k) =
        gridTime T (n + 1) k := by
      dsimp [Gv]
    have hek : eI (Fin.cast (congrArg Nat.succ hsub).symm k) =
        ⟨gridTime T (n + 1) k, gridTime_mem_gridSet T (n + 1) k⟩ := by
      apply Subtype.ext
      dsimp [eI]
      rw [← congrFun hkun (Fin.cast (congrArg Nat.succ hsub).symm k)]
      exact hGval
    have hsymm : eI.symm ⟨gridTime T (n + 1) k,
        gridTime_mem_gridSet T (n + 1) k⟩ =
        Fin.cast (congrArg Nat.succ hsub).symm k := by
      rw [← hek]
      exact eI.symm_apply_apply _
    rw [hsymm]
  rw [hcomp]
  rw [contBridgeLaw_map_finCongr x hsub t1]
  congr 1
  funext k
  have hcast_eq' : Fin.cast (congrArg Nat.succ hsub).symm k =
      (⟨k.val, by have := k.isLt; omega⟩ : Fin (I.card - 1 + 1)) := by
    apply Fin.ext
    simp
  rw [hcast_eq']
  rw [hval1 (⟨k.val, by have := k.isLt; omega⟩ : Fin (I.card - 1 + 1))]
  dsimp [Gv]
  exact gridTime_val hT hN k

lemma map_gridTimes_positivePathMeasure (x T : ℝ) (hT : 0 < T) (n : ℕ) :
    (positivePathMeasure x).map
        (fun ω : PositiveTime → ℝ => fun k : Fin (n + 1) =>
          ω (gridTime T (n + 1) k)) =
      contBridgeLaw x (fun k : Fin (n + 1) =>
        T * ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  let I := gridSet T (n + 1)
  let S : (I → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y k => y ⟨gridTime T (n + 1) k, gridTime_mem_gridSet T (n + 1) k⟩
  have hS : Measurable S :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  have hR : Measurable (Finset.restrict I : (PositiveTime → ℝ) → (I → ℝ)) :=
    measurable_pi_lambda _ (fun i : I => measurable_pi_apply (i : PositiveTime))
  have hcomp : (fun ω : PositiveTime → ℝ => fun k : Fin (n + 1) =>
      ω (gridTime T (n + 1) k)) = S ∘ (Finset.restrict I) := by
    funext ω k
    rfl
  rw [hcomp, ← Measure.map_map hS hR]
  rw [positivePathMeasure_isProjectiveLimit x I]
  exact positiveProjMeasure_gridSet_map x T hT n

lemma measurableSet_coord_zero_eq {N : ℕ} (x : ℝ) :
    MeasurableSet {z : Fin (N + 1) → ℝ | z 0 = x} := by
  show MeasurableSet ((fun z : Fin (N + 1) → ℝ => z 0) ⁻¹' {x})
  exact (measurable_pi_apply (0 : Fin (N + 1))) (measurableSet_singleton x)

lemma pathMeasure_coord_zero (x : ℝ) {N : ℕ} (ρ : Fin N → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) :
    pathMeasure x ρ {z : Fin (N + 1) → ℝ | z 0 = x} = 1 := by
  haveI : IsProbabilityMeasure (pathMeasure x ρ) :=
    ⟨by rw [pathMeasure_univ N ρ hρ x]⟩
  have hA : MeasurableSet {z : Fin (N + 1) → ℝ | z 0 = x} :=
    measurableSet_coord_zero_eq x
  have hbase : pathBase x N {z : Fin (N + 1) → ℝ | z 0 = x}ᶜ = 0 := by
    have hset : {z : Fin (N + 1) → ℝ | z 0 = x}ᶜ =
        (fun z : Fin (N + 1) → ℝ => z 0) ⁻¹' {x}ᶜ := by
      ext z
      simp
    rw [hset]
    have hμ : (fun i : Fin (N + 1) =>
        if i = 0 then Measure.dirac x else (volume : Measure ℝ)) (0 : Fin (N + 1))
        {x}ᶜ = 0 := by
      simp
    haveI : ∀ i : Fin (N + 1), SigmaFinite
        ((fun i : Fin (N + 1) => if i = 0 then Measure.dirac x else (volume : Measure ℝ)) i) := by
      intro i
      by_cases hi : i = 0 <;> simp [hi] <;> infer_instance
    have h := Measure.pi_eval_preimage_null
      (μ := fun i : Fin (N + 1) =>
        if i = 0 then Measure.dirac x else (volume : Measure ℝ))
      (i := (0 : Fin (N + 1))) (s := {x}ᶜ) hμ
    simpa [pathBase] using h
  have hcomp : pathMeasure x ρ {z : Fin (N + 1) → ℝ | z 0 = x}ᶜ = 0 := by
    dsimp [pathMeasure]
    rw [withDensity_apply _ hA.compl]
    have hzero : (pathBase x N).restrict {z : Fin (N + 1) → ℝ | z 0 = x}ᶜ = 0 :=
      Measure.restrict_eq_zero.mpr hbase
    rw [hzero, lintegral_zero_measure]
  have hsum := measure_add_measure_compl (μ := pathMeasure x ρ) hA
  rw [hcomp, add_zero, pathMeasure_univ N ρ hρ x] at hsum
  exact hsum

lemma map_gridTuple_positivePathMeasure (x T : ℝ) (hT : 0 < T) (n : ℕ) :
    (positivePathMeasure x).map (gridTuple x T (n + 1)) =
      pathMeasure x (fun _ : Fin (n + 1) =>
        Real.exp (-(T / ((n + 1 : ℕ) : ℝ)))) := by
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  let ρ : Fin N → ℝ := fun _ => Real.exp (-(T / (N : ℝ)))
  have hcpos : 0 < T / (N : ℝ) := div_pos hT (by exact_mod_cast hN)
  have hρ : ∀ i, (ρ i) ^ 2 < 1 := by
    intro i
    dsimp [ρ]
    have hpos : 0 < Real.exp (-(T / (N : ℝ))) := Real.exp_pos _
    have hlt : Real.exp (-(T / (N : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  let μ : Measure (Fin (N + 1) → ℝ) := (positivePathMeasure x).map (gridTuple x T N)
  let ν : Measure (Fin (N + 1) → ℝ) := pathMeasure x ρ
  haveI : IsProbabilityMeasure (positivePathMeasure x) := positivePathMeasure_isProbability x
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_gridTuple x T N).aemeasurable
  haveI : IsProbabilityMeasure ν :=
    ⟨by dsimp [ν]; rw [pathMeasure_univ N ρ hρ x]⟩
  let tail : (Fin (N + 1) → ℝ) → (Fin N → ℝ) := fun z i => z i.succ
  have hμ0 : μ {z : Fin (N + 1) → ℝ | z 0 = x} = 1 := by
    have hpre : (gridTuple x T N) ⁻¹' {z : Fin (N + 1) → ℝ | z 0 = x} = Set.univ := by
      ext ω
      simp [gridTuple_zero]
    rw [Measure.map_apply (measurable_gridTuple x T N)
      (measurableSet_coord_zero_eq x), hpre, measure_univ]
  have hν0 : ν {z : Fin (N + 1) → ℝ | z 0 = x} = 1 := by
    dsimp [ν]
    exact pathMeasure_coord_zero x ρ hρ
  have htail : μ.map tail = ν.map tail := by
    have hμtail : μ.map tail =
        (positivePathMeasure x).map
          (fun ω : PositiveTime → ℝ => fun k : Fin (n + 1) =>
            ω (gridTime T (n + 1) k)) := by
      dsimp [μ]
      rw [Measure.map_map (measurable_pi_lambda _ (fun i : Fin N =>
        measurable_pi_apply i.succ)) (measurable_gridTuple x T N)]
      rfl
    have hνtail : (pathMeasure x ρ).map tail =
        contBridgeLaw x (fun k : Fin (n + 1) =>
          T * ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      let idx : Fin (n + 1) → ℕ := fun i => i.val + 1
      have hidx0 : 0 < idx 0 := by simp [idx]
      have hmono : StrictMono idx := by
        intro a b hab
        dsimp [idx]
        omega
      have hle : ∀ i, idx i ≤ N := by
        intro i
        dsimp [idx, N]
        omega
      have h := pathMeasure_uniform_tuple_marginal (c := T / (N : ℝ)) hcpos x
        N n idx hidx0 hmono hle
      have hmap_eq : (fun z : Fin (N + 1) → ℝ => fun i : Fin (n + 1) =>
          z ⟨idx i, Nat.lt_succ_of_le (hle i)⟩) = tail := by
        funext z i
        apply congrArg z
        apply Fin.ext
        rfl
      have hfun_eq : (fun i : Fin (n + 1) => T / (N : ℝ) * (idx i : ℝ)) =
          fun i : Fin (n + 1) =>
            T * ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        funext i
        dsimp [idx, N]
        push_cast
        ring
      rw [hmap_eq, hfun_eq] at h
      exact h
    rw [hμtail, hνtail]
    exact map_gridTimes_positivePathMeasure x T hT n
  exact measure_eq_of_zero_eq_and_tail_eq hμ0 hν0 htail

lemma weightedPositivePathMeasure_map_gridTuple (x T : ℝ) (V : ℝ → ℝ) (N : ℕ)
    (hV : Measurable V) :
    (weightedPositivePathMeasure x T V N).map (gridTuple x T N) =
      ((positivePathMeasure x).map (gridTuple x T N)).withDensity
        (fun z : Fin (N + 1) → ℝ => ENNReal.ofReal (gridWeight T V N z)) := by
  unfold weightedPositivePathMeasure
  let g : (Fin (N + 1) → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal (gridWeight T V N z)
  have hg : Measurable g := (measurable_gridWeight hV N).ennreal_ofReal
  have hfun : (fun ω : PositiveTime → ℝ => ENNReal.ofReal (sampledGridWeight x T V N ω)) =
      fun ω => g (gridTuple x T N ω) := by
    funext ω
    simp only [g, sampledGridWeight_eq_gridWeight_comp]
  calc
    Measure.map (gridTuple x T N) ((positivePathMeasure x).withDensity
        (fun ω => ENNReal.ofReal (sampledGridWeight x T V N ω)))
        = Measure.map (gridTuple x T N) ((positivePathMeasure x).withDensity
            (fun ω => g (gridTuple x T N ω))) := by rw [hfun]
    _ = ((positivePathMeasure x).map (gridTuple x T N)).withDensity g :=
          map_withDensity_comp (measurable_gridTuple x T N) hg

lemma weightedPositivePathMeasure_integral_gridTuple (x T : ℝ) (V : ℝ → ℝ) (N : ℕ)
    (hV : Measurable V) (F : (Fin (N + 1) → ℝ) → ℝ)
    (hF : AEStronglyMeasurable F
      ((weightedPositivePathMeasure x T V N).map (gridTuple x T N))) :
    ∫ ω, F (gridTuple x T N ω) ∂weightedPositivePathMeasure x T V N =
      ∫ z, F z ∂(weightedPositivePathMeasure x T V N).map (gridTuple x T N) := by
  exact (integral_map (measurable_gridTuple x T N).aemeasurable hF).symm

lemma weightedPositivePathMeasure_integral_gridTuple_pathMeasure (x T : ℝ) (hT : 0 < T) (n : ℕ)
    (V : ℝ → ℝ) (hV : Measurable V) (F : (Fin (n + 2) → ℝ) → ℝ)
    (hF : AEStronglyMeasurable F
      ((weightedPositivePathMeasure x T V (n + 1)).map (gridTuple x T (n + 1)))) :
    ∫ ω, F (gridTuple x T (n + 1) ω) ∂weightedPositivePathMeasure x T V (n + 1) =
      ∫ z, gridWeight T V (n + 1) z * F z ∂
        pathMeasure x (fun _ : Fin (n + 1) =>
          Real.exp (-(T / ((n + 1 : ℕ) : ℝ)))) := by
  rw [weightedPositivePathMeasure_integral_gridTuple x T V (n + 1) hV F hF]
  rw [weightedPositivePathMeasure_map_gridTuple x T V (n + 1) hV]
  rw [map_gridTuple_positivePathMeasure x T hT n]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gridWeight hV (n + 1)).ennreal_ofReal)
    (by
      filter_upwards with z
      exact ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  have hnn : 0 ≤ gridWeight T V (n + 1) z := by
    unfold gridWeight
    exact (strangWeight_pos _ V (n + 1) _).le
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]

lemma weightedPositivePathMeasure_map_gridTuple_pathMeasure (x T : ℝ) (hT : 0 < T) (n : ℕ)
    (V : ℝ → ℝ) (hV : Measurable V) :
    (weightedPositivePathMeasure x T V (n + 1)).map (gridTuple x T (n + 1)) =
      (pathMeasure x (fun _ : Fin (n + 1) =>
        Real.exp (-(T / ((n + 1 : ℕ) : ℝ))))).withDensity
          (fun z : Fin (n + 2) → ℝ => ENNReal.ofReal (gridWeight T V (n + 1) z)) := by
  rw [weightedPositivePathMeasure_map_gridTuple x T V (n + 1) hV]
  rw [map_gridTuple_positivePathMeasure x T hT n]

lemma weightedPositivePathMeasure_univ_eq_pathMeasure (x T : ℝ) (hT : 0 < T) (n : ℕ)
    (V : ℝ → ℝ) (hV : Measurable V) :
    weightedPositivePathMeasure x T V (n + 1) Set.univ =
      ∫⁻ z, ENNReal.ofReal (gridWeight T V (n + 1) z) ∂
        pathMeasure x (fun _ : Fin (n + 1) =>
          Real.exp (-(T / ((n + 1 : ℕ) : ℝ)))) := by
  have huniv : (weightedPositivePathMeasure x T V (n + 1)).map (gridTuple x T (n + 1)) Set.univ =
      weightedPositivePathMeasure x T V (n + 1) Set.univ := by
    rw [Measure.map_apply (measurable_gridTuple x T (n + 1)) MeasurableSet.univ]
    simp
  rw [← huniv]
  rw [weightedPositivePathMeasure_map_gridTuple_pathMeasure x T hT n V hV]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

lemma weightedPositivePathMeasure_real_univ_eq_pathMeasure (x T : ℝ) (hT : 0 < T) (n : ℕ)
    (V : ℝ → ℝ) (hV : Measurable V) :
    (weightedPositivePathMeasure x T V (n + 1)).real Set.univ =
      ∫ z, gridWeight T V (n + 1) z ∂
        pathMeasure x (fun _ : Fin (n + 1) =>
          Real.exp (-(T / ((n + 1 : ℕ) : ℝ)))) := by
  have hF : AEStronglyMeasurable (fun _ : Fin (n + 2) → ℝ => (1 : ℝ))
      ((weightedPositivePathMeasure x T V (n + 1)).map (gridTuple x T (n + 1))) :=
    aestronglyMeasurable_const
  have h1 := weightedPositivePathMeasure_integral_gridTuple_pathMeasure x T hT n V hV
    (fun _ => (1 : ℝ)) hF
  have hreal : (weightedPositivePathMeasure x T V (n + 1)).real Set.univ =
      ∫ ω, (1 : ℝ) ∂weightedPositivePathMeasure x T V (n + 1) := by
    rw [measureReal_def]
    rw [integral_const]
    simp [measureReal_def]
  rw [hreal, h1]
  simp

lemma weightedPositivePathMeasure_normalized_gridTuple_pathMeasure (x T : ℝ) (hT : 0 < T)
    (n : ℕ) (V : ℝ → ℝ) (hV : Measurable V) (F : (Fin (n + 2) → ℝ) → ℝ)
    (hF : AEStronglyMeasurable F
      ((weightedPositivePathMeasure x T V (n + 1)).map (gridTuple x T (n + 1)))) :
    (∫ ω, F (gridTuple x T (n + 1) ω) ∂weightedPositivePathMeasure x T V (n + 1)) /
        (weightedPositivePathMeasure x T V (n + 1)).real Set.univ =
      (∫ z, gridWeight T V (n + 1) z * F z ∂
          pathMeasure x (fun _ : Fin (n + 1) =>
            Real.exp (-(T / ((n + 1 : ℕ) : ℝ))))) /
        (∫ z, gridWeight T V (n + 1) z ∂
          pathMeasure x (fun _ : Fin (n + 1) =>
            Real.exp (-(T / ((n + 1 : ℕ) : ℝ))))) := by
  rw [weightedPositivePathMeasure_integral_gridTuple_pathMeasure x T hT n V hV F hF,
    weightedPositivePathMeasure_real_univ_eq_pathMeasure x T hT n V hV]

lemma pathMeasure_exp_neg_isProbability (x T : ℝ) (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (pathMeasure x (fun _ : Fin N =>
      Real.exp (-(T / (N : ℝ))))) := by
  have hc : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (by exact_mod_cast hN.le)
  have hρ : ∀ i : Fin N, (Real.exp (-(T / (N : ℝ)))) ^ 2 < 1 := by
    intro i
    have hpos : 0 < Real.exp (-(T / (N : ℝ))) := Real.exp_pos _
    have hle : Real.exp (-(T / (N : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hgt : 0 < T / (N : ℝ) := div_pos hT (by exact_mod_cast hN)
    have hlt : Real.exp (-(T / (N : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  exact ⟨by rw [pathMeasure_univ N (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) hρ x]⟩

lemma gridWeight_partition_pos (x T m M : ℝ) (hT : 0 < T) {V : ℝ → ℝ} {N : ℕ}
    (hN : 0 < N) (hVmeas : Measurable V) (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M) :
    0 < ∫ z, gridWeight T V N z ∂
      pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) := by
  let ν : Measure (Fin (N + 1) → ℝ) :=
    pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))
  haveI : IsProbabilityMeasure ν := pathMeasure_exp_neg_isProbability x T hT hN
  have hlow : ∀ z : Fin (N + 1) → ℝ, Real.exp (-(T * M)) ≤ gridWeight T V N z := by
    intro z
    unfold gridWeight
    have hε : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (by exact_mod_cast hN.le)
    have h := strangWeight_ge_of_ceiling (ε := T / (N : ℝ)) hε V hN hM (pathToSeq z)
    have hprod : T / (N : ℝ) * (N : ℝ) * M = T * M := by
      field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
    rwa [hprod] at h
  have hup : ∀ z : Fin (N + 1) → ℝ, gridWeight T V N z ≤ Real.exp (-(T * m)) := by
    intro z
    unfold gridWeight
    have hε : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (by exact_mod_cast hN.le)
    have h := strangWeight_le_of_floor (ε := T / (N : ℝ)) hε V hN hm (pathToSeq z)
    have hprod : T / (N : ℝ) * (N : ℝ) * m = T * m := by
      field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
    rwa [hprod] at h
  have hmeas : Measurable (gridWeight T V N) := measurable_gridWeight hVmeas N
  have hconst_int : Integrable (fun _ : Fin (N + 1) → ℝ => Real.exp (-(T * M))) ν :=
    integrable_const _
  have hw_int : Integrable (gridWeight T V N) ν := by
    refine Integrable.mono' (g := fun _ : Fin (N + 1) → ℝ => Real.exp (-(T * m)))
      (integrable_const _) hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ gridWeight T V N z := by
      unfold gridWeight
      exact (strangWeight_pos (T / (N : ℝ)) V N (pathToSeq z)).le
    rw [abs_of_nonneg hnn]
    exact hup z
  have hmono : ∫ _, Real.exp (-(T * M)) ∂ν ≤ ∫ z, gridWeight T V N z ∂ν :=
    integral_mono hconst_int hw_int hlow
  have hleft : ∫ _, Real.exp (-(T * M)) ∂ν = Real.exp (-(T * M)) := by
    rw [integral_const]
    simp [Measure.real]
  rw [hleft] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

lemma weightedPositivePathMeasure_real_univ_le {x T m : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hV : ∀ q, m ≤ V q) :
    (weightedPositivePathMeasure x T V N).real Set.univ ≤ Real.exp (-(T * m)) := by
  rw [measureReal_def]
  have h := weightedPositivePathMeasure_univ_le (x := x) (T := T) (m := m) (V := V) (N := N)
    hT hN hV
  calc
    (weightedPositivePathMeasure x T V N Set.univ).toReal
        ≤ (ENNReal.ofReal (Real.exp (-(T * m)))).toReal :=
          ENNReal.toReal_mono (by simp) h
    _ = Real.exp (-(T * m)) := by rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma weightedPositivePathMeasure_real_univ_ge {x T m M : ℝ} {V : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hm : ∀ q, m ≤ V q) (hV : ∀ q, V q ≤ M) :
    Real.exp (-(T * M)) ≤ (weightedPositivePathMeasure x T V N).real Set.univ := by
  rw [measureReal_def]
  have h := weightedPositivePathMeasure_univ_ge (x := x) (T := T) (M := M) (V := V) (N := N)
    hT hN hV
  have hfin : IsFiniteMeasure (weightedPositivePathMeasure x T V N) :=
    weightedPositivePathMeasure_isFiniteMeasure hT hN hm
  haveI := hfin
  calc
    Real.exp (-(T * M)) = (ENNReal.ofReal (Real.exp (-(T * M)))).toReal :=
      (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm
    _ ≤ (weightedPositivePathMeasure x T V N Set.univ).toReal :=
          ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) h

lemma abs_trapezoidal_error_one_le {a b η : ℝ} (hab : a ≤ b) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Set.Icc a b))
    (hη : ∀ t ∈ Set.Icc a b, |V t - V a| ≤ η) :
    |(b - a) / 2 * (V a + V b) - (∫ t in a..b, V t)| ≤ 2 * (b - a) * η := by
  have h_b : |V b - V a| ≤ η := hη b ⟨hab, le_rfl⟩
  have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg _) h_b
  have hVint : IntervalIntegrable V volume a b := hV.intervalIntegrable_of_Icc hab
  have hsub_int : (∫ t in a..b, (V t - V a)) = (∫ t in a..b, V t) - (b - a) * V a := by
    rw [intervalIntegral.integral_sub hVint intervalIntegrable_const]
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hbound_int : ‖∫ t in a..b, (V t - V a)‖ ≤ (b - a) * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => V t - V a) (C := η) (a := a) (b := b) ?_
    · simpa [mul_comm, abs_of_nonneg (sub_nonneg.mpr hab)] using h
    · intro t ht
      have ht' : a < t ∧ t ≤ b := by
        simpa [Set.uIoc_of_le hab] using ht
      rw [Real.norm_eq_abs]
      exact hη t ⟨le_of_lt ht'.1, ht'.2⟩
  have hint_abs : |(∫ t in a..b, V t) - (b - a) * V a| ≤ (b - a) * η := by
    rw [← hsub_int]
    simpa [Real.norm_eq_abs] using hbound_int
  have hleft : |(b - a) / 2 * (V a + V b) - (b - a) * V a| ≤ (b - a) * η := by
    have heq : (b - a) / 2 * (V a + V b) - (b - a) * V a =
        (b - a) / 2 * (V b - V a) := by ring
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hhalf : 0 ≤ (b - a) / 2 := by linarith
    rw [heq, abs_mul, abs_of_nonneg hhalf]
    have h1 : (b - a) / 2 * |V b - V a| ≤ (b - a) / 2 * η :=
      mul_le_mul_of_nonneg_left h_b hhalf
    have h2 : (b - a) / 2 * η ≤ (b - a) * η := by
      nlinarith
    linarith
  have htri : |(b - a) / 2 * (V a + V b) - (∫ t in a..b, V t)| ≤
      |(b - a) / 2 * (V a + V b) - (b - a) * V a| +
        |(b - a) * V a - (∫ t in a..b, V t)| := by
    have := abs_add_le ((b - a) / 2 * (V a + V b) - (b - a) * V a)
      ((b - a) * V a - ∫ t in a..b, V t)
    have heq : ((b - a) / 2 * (V a + V b) - (b - a) * V a) +
        ((b - a) * V a - ∫ t in a..b, V t) =
        (b - a) / 2 * (V a + V b) - ∫ t in a..b, V t := by ring
    rwa [heq] at this
  have hright : |(b - a) * V a - (∫ t in a..b, V t)| ≤ (b - a) * η := by
    have heq : (b - a) * V a - (∫ t in a..b, V t) =
        -((∫ t in a..b, V t) - (b - a) * V a) := by ring
    rw [heq, abs_neg]
    exact hint_abs
  linarith

lemma tendsto_trapezoidal_integral_of_continuousOn {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => trapezoidal_integral f N 0 T) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc 0 T) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hf
  have huc' := Metric.uniformContinuousOn_iff.mp huc
  let η := ε / (4 * (T + 1))
  have hηpos : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδpos, hδ⟩ := huc' η hηpos
  let N0 : ℕ := Nat.ceil (T / δ) + 1
  refine ⟨max 1 N0, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N0) hN
  have hNge : N0 ≤ N := le_trans (le_max_right 1 N0) hN
  have hNpos : 0 < N := hN1
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNgt : T / δ < (N : ℝ) := by
    have hceil : T / δ ≤ (Nat.ceil (T / δ) : ℝ) := Nat.le_ceil _
    have hN0R : (Nat.ceil (T / δ) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hNge
    linarith
  have hhδ : T / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNposR]
    have := (div_lt_iff₀ hδpos).mp hNgt
    linarith
  let h : ℝ := T / (N : ℝ)
  have hh_nonneg : 0 ≤ h := div_nonneg hT hNposR.le
  have hNh : (N : ℝ) * h = T := by
    dsimp [h]
    field_simp [hNposR.ne']
  have hint : IntervalIntegrable f volume 0 T := hf.intervalIntegrable_of_Icc hT
  have hint' : IntervalIntegrable f volume 0 (0 + (N : ℝ) * h) := by
    have h0Nh : (0 : ℝ) + (N : ℝ) * h = T := by simpa using hNh
    rwa [h0Nh]
  have hsplit := sum_trapezoidal_error_adjacent_intervals (f := f) (N := N) (a := 0) (h := h)
    hNpos hint'
  have h0Nh : (0 : ℝ) + (N : ℝ) * h = T := by simpa using hNh
  have hsplit' : trapezoidal_error f N 0 T =
      ∑ i ∈ Finset.range N, trapezoidal_error f 1 (0 + i * h) (0 + (i + 1) * h) := by
    rw [hsplit, ← h0Nh]
  have hstep : ∀ i ∈ Finset.range N,
      |trapezoidal_error f 1 (0 + i * h) (0 + (i + 1) * h)| ≤ 2 * h * η := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hiR : (i : ℝ) < (N : ℝ) := by exact_mod_cast hiN
    have hi1R : (i : ℝ) + 1 ≤ (N : ℝ) := by
      have : (i + 1 : ℕ) ≤ N := Nat.succ_le_of_lt hiN
      exact_mod_cast this
    have ha0 : 0 ≤ (0 : ℝ) + i * h := by positivity
    have hab : (0 : ℝ) + i * h ≤ 0 + (i + 1) * h := by nlinarith
    have hbT : 0 + (i + 1) * h ≤ T := by
      have hmul : ((i : ℝ) + 1) * h ≤ (N : ℝ) * h := by
        exact mul_le_mul_of_nonneg_right hi1R hh_nonneg
      have hrew : (0 : ℝ) + (i + 1) * h = ((i : ℝ) + 1) * h := by push_cast; ring
      rw [hrew]
      linarith
    have hsub : Set.Icc (0 + i * h) (0 + (i + 1) * h) ⊆ Set.Icc 0 T := by
      intro t ht
      exact ⟨le_trans ha0 ht.1, le_trans ht.2 hbT⟩
    have hstep_le : ∀ t ∈ Set.Icc (0 + i * h) (0 + (i + 1) * h),
        |f t - f (0 + i * h)| ≤ η := by
      intro t ht
      have htI : t ∈ Set.Icc 0 T := hsub ht
      have hai : (0 : ℝ) + i * h ∈ Set.Icc 0 T := ⟨ha0, le_trans hab hbT⟩
      have hdist : dist t (0 + i * h) < δ := by
        rw [Real.dist_eq]
        have hnonneg : 0 ≤ t - (0 + i * h) := sub_nonneg.mpr ht.1
        rw [abs_of_nonneg hnonneg]
        have hle : t - (0 + i * h) ≤ h := by
          have : t ≤ 0 + (i + 1) * h := ht.2
          linarith
        linarith
      have hd := hδ t htI (0 + i * h) hai hdist
      rw [Real.dist_eq] at hd
      exact le_of_lt hd
    have hcont_step : ContinuousOn f (Set.Icc (0 + i * h) (0 + (i + 1) * h)) :=
      hf.mono hsub
    have hbound := abs_trapezoidal_error_one_le hab hcont_step hstep_le
    have htrap1 : trapezoidal_error f 1 (0 + i * h) (0 + (i + 1) * h) =
        (0 + (i + 1) * h - (0 + i * h)) / 2 *
            (f (0 + i * h) + f (0 + (i + 1) * h)) -
          ∫ t in (0 + i * h)..(0 + (i + 1) * h), f t := by
      unfold trapezoidal_error
      rw [trapezoidal_integral_one]
    rw [htrap1]
    have hdiff : ((↑i + 1) * h - ↑i * h) = h := by ring
    simpa [hdiff] using hbound
  have hsum_bound : |trapezoidal_error f N 0 T| ≤
      ∑ i ∈ Finset.range N, 2 * h * η := by
    rw [hsplit']
    calc
      |∑ i ∈ Finset.range N, trapezoidal_error f 1 (0 + i * h) (0 + (i + 1) * h)|
          ≤ ∑ i ∈ Finset.range N,
              |trapezoidal_error f 1 (0 + i * h) (0 + (i + 1) * h)| :=
            Finset.abs_sum_le_sum_abs
              (fun i : ℕ => trapezoidal_error f 1 (0 + i * h) (0 + (i + 1) * h))
              (Finset.range N)
      _ ≤ ∑ i ∈ Finset.range N, 2 * h * η := Finset.sum_le_sum hstep
  have hsum_eq : ∑ i ∈ Finset.range N, 2 * h * η = 2 * T * η := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNcast : ((N : ℕ) : ℝ) = (N : ℝ) := rfl
    rw [← hNcast]
    calc
      (N : ℝ) * (2 * h * η) = (2 * η) * ((N : ℝ) * h) := by ring
      _ = (2 * η) * T := by rw [hNh]
      _ = 2 * T * η := by ring
  have herr_bound : |trapezoidal_error f N 0 T| ≤ 2 * T * η := by
    rw [← hsum_eq]
    exact hsum_bound
  have hη_small : 2 * T * η < ε := by
    dsimp [η]
    have hT1 : 0 < T + 1 := by linarith
    have hratio : 2 * T / (4 * (T + 1)) < 1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (T + 1))]
      nlinarith
    have hmul : 2 * T * (ε / (4 * (T + 1))) = (2 * T / (4 * (T + 1))) * ε := by
      field_simp [show (T + 1) ≠ 0 by linarith]
    rw [hmul]
    simpa using mul_lt_mul_of_pos_right hratio hε
  rw [Real.dist_eq]
  have herr_le : |trapezoidal_error f N 0 T - 0| < ε := by
    rw [sub_zero]
    exact lt_of_le_of_lt herr_bound hη_small
  simpa [trapezoidal_error] using herr_le

lemma tendsto_sampledGridWeight_of_continuousOn (x T : ℝ) (hT : 0 < T) {V : ℝ → ℝ}
    (ω : PositiveTime → ℝ)
    (hcont : ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => sampledGridWeight x T V N ω) atTop
      (𝓝 (continuumGridWeight x T V ω)) := by
  let f : ℝ → ℝ := fun t => V (pathValue x ω t)
  have hcont_f : ContinuousOn f (Set.Icc 0 T) := hcont
  have hact : Tendsto (fun N : ℕ => strangAction (T / (N : ℝ)) V N
        (fun j => pathValue x ω (T * (j : ℝ) / (N : ℝ)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, f t)) := by
    have htr := tendsto_trapezoidal_integral_of_continuousOn hT.le hcont_f
    refine htr.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h := strangAction_uniform_schedule T V (pathValue x ω) hN
    dsimp [f]
    exact h.symm
  let g : ℕ → ℝ := fun N => strangAction (T / (N : ℝ)) V N
    (fun j => pathValue x ω (T * (j : ℝ) / (N : ℝ)))
  have hneg : Tendsto (fun N : ℕ => -(g N)) atTop
      (𝓝 (-(∫ t in (0 : ℝ)..T, f t))) := by
    simpa [g] using hact.neg
  have hexp : Tendsto (fun N : ℕ => Real.exp (-(g N))) atTop
      (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, f t)))) :=
    (Real.continuous_exp.tendsto _).comp hneg
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [sampledGridWeight_eq_strangWeight_pathValue hT hN V ω]
  rfl

lemma ae_tendsto_sampledGridWeight_of_continuousOn (x T : ℝ) (hT : 0 < T) {V : ℝ → ℝ}
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    ∀ᵐ ω ∂positivePathMeasure x, Tendsto (fun N : ℕ => sampledGridWeight x T V N ω) atTop
      (𝓝 (continuumGridWeight x T V ω)) :=
  hcont.mono fun ω hω => tendsto_sampledGridWeight_of_continuousOn x T hT ω hω

lemma continuumGridWeight_bounds_of_continuousOn (x T m M : ℝ) (hT : 0 ≤ T)
    {V : ℝ → ℝ} (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M)
    (ω : PositiveTime → ℝ)
    (hcont : ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Real.exp (-(T * M)) ≤ continuumGridWeight x T V ω ∧
      continuumGridWeight x T V ω ≤ Real.exp (-(T * m)) := by
  let f : ℝ → ℝ := fun t => V (pathValue x ω t)
  have hfcont : ContinuousOn f (Set.Icc 0 T) := hcont
  have hint_f : IntervalIntegrable f volume 0 T := hfcont.intervalIntegrable_of_Icc hT
  have hlow : T * m ≤ ∫ t in (0 : ℝ)..T, f t := by
    have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ => m) (g := f)
      (hab := hT) (hf := intervalIntegrable_const) (hg := hint_f)
      (fun t _ => hm (pathValue x ω t))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  have hup : (∫ t in (0 : ℝ)..T, f t) ≤ T * M := by
    have h := intervalIntegral.integral_mono_on (f := f) (g := fun _ : ℝ => M)
      (hab := hT) (hf := hint_f) (hg := intervalIntegrable_const)
      (fun t _ => hM (pathValue x ω t))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  constructor
  · unfold continuumGridWeight continuumGridAction
    apply Real.exp_le_exp.mpr
    linarith
  · unfold continuumGridWeight continuumGridAction
    apply Real.exp_le_exp.mpr
    linarith

lemma weightedPositivePathMeasure_integral_tendsto (x T m : ℝ) (hT : 0 ≤ T)
    {V : ℝ → ℝ} (hVmeas : Measurable V) (hVfloor : ∀ q, m ≤ V q)
    (F : (PositiveTime → ℝ) → ℝ) (hFmeas : AEStronglyMeasurable F (positivePathMeasure x))
    {B : ℝ} (hFB : ∀ ω, |F ω| ≤ B)
    (W : (PositiveTime → ℝ) → ℝ)
    (hWbound : ∀ᵐ ω ∂positivePathMeasure x, |W ω| ≤ Real.exp (-(T * m)))
    (hW : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω) atTop (𝓝 (W ω))) :
    Tendsto (fun N : ℕ => ∫ ω, F ω ∂weightedPositivePathMeasure x T V (N + 1)) atTop
      (𝓝 (∫ ω, W ω * F ω ∂positivePathMeasure x)) := by
  let μ := positivePathMeasure x
  haveI : IsProbabilityMeasure μ := positivePathMeasure_isProbability x
  have hmeasN : ∀ N : ℕ, AEStronglyMeasurable
      (fun ω => sampledGridWeight x T V (N + 1) ω * F ω) μ := by
    intro N
    exact (measurable_sampledGridWeight hVmeas (N + 1)).aestronglyMeasurable.mul hFmeas
  have hbound : ∀ N : ℕ, ∀ᵐ ω ∂μ,
      ‖sampledGridWeight x T V (N + 1) ω * F ω‖ ≤
        B * Real.exp (-(T * m)) := by
    intro N
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hs0 : 0 ≤ sampledGridWeight x T V (N + 1) ω :=
      sampledGridWeight_nonneg x T V (N + 1) ω
    have hsle : sampledGridWeight x T V (N + 1) ω ≤ Real.exp (-(T * m)) :=
      sampledGridWeight_le_exp_floor hT (Nat.succ_pos N) hVfloor ω
    have hFabs := hFB ω
    have hBnn : 0 ≤ B := le_trans (abs_nonneg (F ω)) hFabs
    rw [abs_of_nonneg hs0]
    calc
      sampledGridWeight x T V (N + 1) ω * |F ω|
          ≤ Real.exp (-(T * m)) * |F ω| :=
            mul_le_mul_of_nonneg_right hsle (abs_nonneg _)
      _ ≤ Real.exp (-(T * m)) * B :=
            mul_le_mul_of_nonneg_left hFabs (Real.exp_pos _).le
      _ = B * Real.exp (-(T * m)) := by ring
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω * F ω) atTop
        (𝓝 (W ω * F ω)) := by
    filter_upwards [hW] with ω hω
    exact hω.mul_const (F ω)
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun N : ℕ => fun ω => sampledGridWeight x T V (N + 1) ω * F ω)
    (f := fun ω => W ω * F ω) (bound := fun _ => B * Real.exp (-(T * m)))
    hmeasN (integrable_const _) hbound hlim
  refine hInt.congr' ?_
  filter_upwards with N
  exact (weightedPositivePathMeasure_integral_eq hVmeas F).symm

lemma weightedPositivePathMeasure_real_univ_tendsto (x T m : ℝ) (hT : 0 ≤ T)
    {V : ℝ → ℝ} (hVmeas : Measurable V) (hVfloor : ∀ q, m ≤ V q)
    (W : (PositiveTime → ℝ) → ℝ)
    (hWbound : ∀ᵐ ω ∂positivePathMeasure x, |W ω| ≤ Real.exp (-(T * m)))
    (hW : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω) atTop (𝓝 (W ω))) :
    Tendsto (fun N : ℕ => (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 (∫ ω, W ω ∂positivePathMeasure x)) := by
  have h := weightedPositivePathMeasure_integral_tendsto x T m hT hVmeas hVfloor
    (fun _ => (1 : ℝ)) aestronglyMeasurable_const (B := 1) (fun _ => by norm_num)
    W hWbound hW
  have hreal : ∀ N : ℕ, (weightedPositivePathMeasure x T V (N + 1)).real Set.univ =
      ∫ ω, (1 : ℝ) ∂weightedPositivePathMeasure x T V (N + 1) := by
    intro N
    rw [measureReal_def, integral_const]
    simp [measureReal_def]
  have h' : Tendsto (fun N : ℕ => ∫ ω, (1 : ℝ) ∂weightedPositivePathMeasure x T V (N + 1))
      atTop (𝓝 (∫ ω, W ω ∂positivePathMeasure x)) := by
    simpa using h
  refine h'.congr' ?_
  filter_upwards with N
  exact (hreal N).symm

lemma weightedPositivePathMeasure_normalized_integral_tendsto (x T m : ℝ) (hT : 0 ≤ T)
    {V : ℝ → ℝ} (hVmeas : Measurable V) (hVfloor : ∀ q, m ≤ V q)
    (F : (PositiveTime → ℝ) → ℝ) (hFmeas : AEStronglyMeasurable F (positivePathMeasure x))
    {B : ℝ} (hFB : ∀ ω, |F ω| ≤ B)
    (W : (PositiveTime → ℝ) → ℝ)
    (hWbound : ∀ᵐ ω ∂positivePathMeasure x, |W ω| ≤ Real.exp (-(T * m)))
    (hW : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω) atTop (𝓝 (W ω)))
    (hZ : 0 < ∫ ω, W ω ∂positivePathMeasure x) :
    Tendsto (fun N : ℕ =>
        (∫ ω, F ω ∂weightedPositivePathMeasure x T V (N + 1)) /
          (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 ((∫ ω, W ω * F ω ∂positivePathMeasure x) /
        (∫ ω, W ω ∂positivePathMeasure x))) := by
  have hnum := weightedPositivePathMeasure_integral_tendsto x T m hT hVmeas hVfloor
    F hFmeas hFB W hWbound hW
  have hden := weightedPositivePathMeasure_real_univ_tendsto x T m hT hVmeas hVfloor
    W hWbound hW
  exact hnum.div hden (ne_of_gt hZ)

lemma weightedPositivePathMeasure_integral_tendsto_of_continuousOn (x T m : ℝ) (hT : 0 < T)
    {V : ℝ → ℝ} (hVmeas : Measurable V) (hVfloor : ∀ q, m ≤ V q)
    (F : (PositiveTime → ℝ) → ℝ) (hFmeas : AEStronglyMeasurable F (positivePathMeasure x))
    {B : ℝ} (hFB : ∀ ω, |F ω| ≤ B)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => ∫ ω, F ω ∂weightedPositivePathMeasure x T V (N + 1)) atTop
      (𝓝 (∫ ω, continuumGridWeight x T V ω * F ω ∂positivePathMeasure x)) := by
  have hWconv : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω) atTop
        (𝓝 (continuumGridWeight x T V ω)) := by
    filter_upwards [ae_tendsto_sampledGridWeight_of_continuousOn x T hT hcont] with ω hω
    exact (tendsto_add_atTop_iff_nat 1).mpr hω
  have hWbound : ∀ᵐ ω ∂positivePathMeasure x,
      |continuumGridWeight x T V ω| ≤ Real.exp (-(T * m)) := by
    filter_upwards [hcont] with ω hω
    have hfcont : ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T) := hω
    have hint_f : IntervalIntegrable (fun t => V (pathValue x ω t)) volume 0 T :=
      hfcont.intervalIntegrable_of_Icc hT.le
    have hlow : T * m ≤ ∫ t in (0 : ℝ)..T, V (pathValue x ω t) := by
      have h := intervalIntegral.integral_mono_on
        (f := fun _ : ℝ => m) (g := fun t => V (pathValue x ω t))
        (hab := hT.le) (hf := intervalIntegrable_const) (hg := hint_f)
        (fun t _ => hVfloor (pathValue x ω t))
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h
    have hnn : 0 ≤ continuumGridWeight x T V ω := Real.exp_pos _ |>.le
    rw [abs_of_nonneg hnn]
    unfold continuumGridWeight continuumGridAction
    apply Real.exp_le_exp.mpr
    linarith
  exact weightedPositivePathMeasure_integral_tendsto x T m hT.le hVmeas hVfloor
    F hFmeas hFB (continuumGridWeight x T V) hWbound hWconv

lemma weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn (x T m : ℝ) (hT : 0 < T)
    {V : ℝ → ℝ} (hVmeas : Measurable V) (hVfloor : ∀ q, m ≤ V q)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 (∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x)) := by
  have hWconv : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω) atTop
        (𝓝 (continuumGridWeight x T V ω)) := by
    filter_upwards [ae_tendsto_sampledGridWeight_of_continuousOn x T hT hcont] with ω hω
    exact (tendsto_add_atTop_iff_nat 1).mpr hω
  have hWbound : ∀ᵐ ω ∂positivePathMeasure x,
      |continuumGridWeight x T V ω| ≤ Real.exp (-(T * m)) := by
    filter_upwards [hcont] with ω hω
    have hint_f : IntervalIntegrable (fun t => V (pathValue x ω t)) volume 0 T :=
      hω.intervalIntegrable_of_Icc hT.le
    have hlow : T * m ≤ ∫ t in (0 : ℝ)..T, V (pathValue x ω t) := by
      have h := intervalIntegral.integral_mono_on
        (f := fun _ : ℝ => m) (g := fun t => V (pathValue x ω t))
        (hab := hT.le) (hf := intervalIntegrable_const) (hg := hint_f)
        (fun t _ => hVfloor (pathValue x ω t))
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h
    have hnn : 0 ≤ continuumGridWeight x T V ω := (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    unfold continuumGridWeight continuumGridAction
    apply Real.exp_le_exp.mpr
    linarith
  exact weightedPositivePathMeasure_real_univ_tendsto x T m hT.le hVmeas hVfloor
    (continuumGridWeight x T V) hWbound hWconv

lemma weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn
    (x T m : ℝ) (hT : 0 < T) {V : ℝ → ℝ} (hVmeas : Measurable V)
    (hVfloor : ∀ q, m ≤ V q)
    (F : (PositiveTime → ℝ) → ℝ) (hFmeas : AEStronglyMeasurable F (positivePathMeasure x))
    {B : ℝ} (hFB : ∀ ω, |F ω| ≤ B)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    (hZ : 0 < ∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x) :
    Tendsto (fun N : ℕ =>
        (∫ ω, F ω ∂weightedPositivePathMeasure x T V (N + 1)) /
          (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 ((∫ ω, continuumGridWeight x T V ω * F ω ∂positivePathMeasure x) /
        (∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x))) := by
  have hWconv : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => sampledGridWeight x T V (N + 1) ω) atTop
        (𝓝 (continuumGridWeight x T V ω)) := by
    filter_upwards [ae_tendsto_sampledGridWeight_of_continuousOn x T hT hcont] with ω hω
    exact (tendsto_add_atTop_iff_nat 1).mpr hω
  have hWbound : ∀ᵐ ω ∂positivePathMeasure x,
      |continuumGridWeight x T V ω| ≤ Real.exp (-(T * m)) := by
    filter_upwards [hcont] with ω hω
    have hint_f : IntervalIntegrable (fun t => V (pathValue x ω t)) volume 0 T :=
      hω.intervalIntegrable_of_Icc hT.le
    have hlow : T * m ≤ ∫ t in (0 : ℝ)..T, V (pathValue x ω t) := by
      have h := intervalIntegral.integral_mono_on
        (f := fun _ : ℝ => m) (g := fun t => V (pathValue x ω t))
        (hab := hT.le) (hf := intervalIntegrable_const) (hg := hint_f)
        (fun t _ => hVfloor (pathValue x ω t))
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h
    have hnn : 0 ≤ continuumGridWeight x T V ω := (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    unfold continuumGridWeight continuumGridAction
    apply Real.exp_le_exp.mpr
    linarith
  exact weightedPositivePathMeasure_normalized_integral_tendsto x T m hT.le hVmeas hVfloor
    F hFmeas hFB (continuumGridWeight x T V) hWbound hWconv hZ

lemma weightedPositivePathMeasure_cylinder_integral_tendsto_of_continuousOn
    (x T m : ℝ) (hT : 0 < T) {V : ℝ → ℝ} (hVmeas : Measurable V)
    (hVfloor : ∀ q, m ≤ V q) (I : Finset PositiveTime) (f : (I → ℝ) → ℝ)
    (hfmeas : Measurable f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
        ∫ ω, cylinderObservable I f ω ∂weightedPositivePathMeasure x T V (N + 1)) atTop
      (𝓝 (∫ ω, continuumGridWeight x T V ω * cylinderObservable I f ω ∂
        positivePathMeasure x)) := by
  exact weightedPositivePathMeasure_integral_tendsto_of_continuousOn x T m hT hVmeas hVfloor
    (cylinderObservable I f) (measurable_cylinderObservable hfmeas).aestronglyMeasurable
    (cylinderObservable_bounded hfB) hcont

lemma weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn
    (x T m : ℝ) (hT : 0 < T) {V : ℝ → ℝ} (hVmeas : Measurable V)
    (hVfloor : ∀ q, m ≤ V q) (I : Finset PositiveTime) (f : (I → ℝ) → ℝ)
    (hfmeas : Measurable f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    (hZ : 0 < ∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x) :
    Tendsto (fun N : ℕ =>
        (∫ ω, cylinderObservable I f ω ∂weightedPositivePathMeasure x T V (N + 1)) /
          (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 ((∫ ω, continuumGridWeight x T V ω * cylinderObservable I f ω ∂
          positivePathMeasure x) / (∫ ω, continuumGridWeight x T V ω ∂
            positivePathMeasure x))) := by
  exact weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn x T m hT
    hVmeas hVfloor (cylinderObservable I f)
    (measurable_cylinderObservable hfmeas).aestronglyMeasurable
    (cylinderObservable_bounded hfB) hcont hZ

lemma integral_continuumGridWeight_bounds_of_continuousOn (x T m M : ℝ) (hT : 0 ≤ T)
    {V : ℝ → ℝ} (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M)
    (hWmeas : Measurable (continuumGridWeight x T V))
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Real.exp (-(T * M)) ≤ ∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x ∧
      (∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x) ≤
        Real.exp (-(T * m)) := by
  haveI : IsProbabilityMeasure (positivePathMeasure x) := positivePathMeasure_isProbability x
  have hbounds_ae : ∀ᵐ ω ∂positivePathMeasure x,
      Real.exp (-(T * M)) ≤ continuumGridWeight x T V ω ∧
        continuumGridWeight x T V ω ≤ Real.exp (-(T * m)) :=
    hcont.mono fun ω hω => continuumGridWeight_bounds_of_continuousOn x T m M hT hm hM ω hω
  have hWint : Integrable (continuumGridWeight x T V) (positivePathMeasure x) := by
    refine Integrable.mono' (g := fun _ : PositiveTime → ℝ => Real.exp (-(T * m)))
      (integrable_const _) hWmeas.aestronglyMeasurable ?_
    filter_upwards [hbounds_ae] with ω hω
    have hnn : 0 ≤ continuumGridWeight x T V ω := by
      unfold continuumGridWeight
      exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hω.2
  have hlow_int : ∫ _ : PositiveTime → ℝ, Real.exp (-(T * M)) ∂positivePathMeasure x ≤
      ∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x :=
    integral_mono_ae (integrable_const _) hWint (hbounds_ae.mono fun ω hω => hω.1)
  have hup_int : (∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x) ≤
      ∫ _ : PositiveTime → ℝ, Real.exp (-(T * m)) ∂positivePathMeasure x :=
    integral_mono_ae hWint (integrable_const _) (hbounds_ae.mono fun ω hω => hω.2)
  have hconst : ∀ c : ℝ, ∫ _ : PositiveTime → ℝ, c ∂positivePathMeasure x = c := by
    intro c
    rw [integral_const]
    simp [Measure.real]
  constructor
  · simpa [hconst] using hlow_int
  · simpa [hconst] using hup_int

lemma integral_continuumGridWeight_pos_of_continuousOn (x T m M : ℝ) (hT : 0 ≤ T)
    {V : ℝ → ℝ} (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M)
    (hWmeas : Measurable (continuumGridWeight x T V))
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    0 < ∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x := by
  have hb := integral_continuumGridWeight_bounds_of_continuousOn x T m M hT hm hM hWmeas hcont
  exact lt_of_lt_of_le (Real.exp_pos _) hb.1

lemma weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn_bounded
    (x T m M : ℝ) (hT : 0 < T) {V : ℝ → ℝ} (hVmeas : Measurable V)
    (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M)
    (F : (PositiveTime → ℝ) → ℝ) (hFmeas : AEStronglyMeasurable F (positivePathMeasure x))
    {B : ℝ} (hFB : ∀ ω, |F ω| ≤ B)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    (hWmeas : Measurable (continuumGridWeight x T V)) :
    Tendsto (fun N : ℕ =>
        (∫ ω, F ω ∂weightedPositivePathMeasure x T V (N + 1)) /
          (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 ((∫ ω, continuumGridWeight x T V ω * F ω ∂positivePathMeasure x) /
        (∫ ω, continuumGridWeight x T V ω ∂positivePathMeasure x))) := by
  have hZ := integral_continuumGridWeight_pos_of_continuousOn x T m M hT.le hm hM hWmeas hcont
  exact weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn x T m hT
    hVmeas hm F hFmeas hFB hcont hZ

lemma weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded
    (x T m M : ℝ) (hT : 0 < T) {V : ℝ → ℝ} (hVmeas : Measurable V)
    (hm : ∀ q, m ≤ V q) (hM : ∀ q, V q ≤ M)
    (I : Finset PositiveTime) (f : (I → ℝ) → ℝ)
    (hfmeas : Measurable f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    (hWmeas : Measurable (continuumGridWeight x T V)) :
    Tendsto (fun N : ℕ =>
        (∫ ω, cylinderObservable I f ω ∂weightedPositivePathMeasure x T V (N + 1)) /
          (weightedPositivePathMeasure x T V (N + 1)).real Set.univ) atTop
      (𝓝 ((∫ ω, continuumGridWeight x T V ω * cylinderObservable I f ω ∂
          positivePathMeasure x) / (∫ ω, continuumGridWeight x T V ω ∂
            positivePathMeasure x))) := by
  have hZ := integral_continuumGridWeight_pos_of_continuousOn x T m M hT.le hm hM hWmeas hcont
  exact weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn x T m hT
    hVmeas hm I f hfmeas hfB hcont hZ

lemma continuumGridWeight_const (x T c : ℝ) :
    continuumGridWeight x T (fun _ => c) = fun _ => Real.exp (-(T * c)) := by
  funext ω
  unfold continuumGridWeight continuumGridAction
  have h : (∫ t in (0 : ℝ)..T, c) = T * c := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  simp [h]

lemma tendsto_sampledGridWeight_const (x T c : ℝ) (ω : PositiveTime → ℝ) :
    Tendsto (fun N : ℕ => sampledGridWeight x T (fun _ => c) N ω) atTop
      (𝓝 (Real.exp (-(T * c)))) := by
  refine (tendsto_const_nhds (x := Real.exp (-(T * c)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [sampledGridWeight_const hN ω]

lemma weightedPositivePathMeasure_const_real_univ_tendsto (x T c : ℝ) :
    Tendsto (fun N : ℕ =>
        (weightedPositivePathMeasure x T (fun _ => c) (N + 1)).real Set.univ) atTop
      (𝓝 (Real.exp (-(T * c)))) := by
  haveI : IsProbabilityMeasure (positivePathMeasure x) := positivePathMeasure_isProbability x
  have h : ∀ N : ℕ,
      (weightedPositivePathMeasure x T (fun _ => c) (N + 1)).real Set.univ =
        Real.exp (-(T * c)) := by
    intro N
    have hreal : (weightedPositivePathMeasure x T (fun _ => c) (N + 1)).real Set.univ =
        ∫ ω, (1 : ℝ) ∂weightedPositivePathMeasure x T (fun _ => c) (N + 1) := by
      rw [measureReal_def, integral_const]
      simp [measureReal_def]
    rw [hreal, weightedPositivePathMeasure_integral_eq measurable_const (fun _ => (1 : ℝ))]
    have hfun : (fun ω : PositiveTime → ℝ =>
        sampledGridWeight x T (fun _ => c) (N + 1) ω * (1 : ℝ)) =
        fun _ => Real.exp (-(T * c)) := by
      funext ω
      rw [sampledGridWeight_const (Nat.succ_pos N) ω]
      simp
    rw [hfun, integral_const]
    simp [Measure.real]
  simpa [h] using (tendsto_const_nhds (x := Real.exp (-(T * c))))

lemma weightedPositivePathMeasure_const_integral_tendsto (x T c : ℝ)
    (F : (PositiveTime → ℝ) → ℝ) :
    Tendsto (fun N : ℕ =>
        ∫ ω, F ω ∂weightedPositivePathMeasure x T (fun _ => c) (N + 1)) atTop
      (𝓝 (Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x)) := by
  have h : ∀ N : ℕ,
      (∫ ω, F ω ∂weightedPositivePathMeasure x T (fun _ => c) (N + 1)) =
        Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x := by
    intro N
    rw [weightedPositivePathMeasure_integral_eq measurable_const F]
    have hfun : (fun ω : PositiveTime → ℝ =>
        sampledGridWeight x T (fun _ => c) (N + 1) ω * F ω) =
        fun ω => Real.exp (-(T * c)) * F ω := by
      funext ω
      rw [sampledGridWeight_const (Nat.succ_pos N) ω]
    rw [hfun, integral_const_mul]
  simpa [h] using (tendsto_const_nhds
    (x := Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x))

lemma weightedPositivePathMeasure_const_normalized_tendsto (x T c : ℝ)
    (F : (PositiveTime → ℝ) → ℝ) :
    Tendsto (fun N : ℕ =>
        (∫ ω, F ω ∂weightedPositivePathMeasure x T (fun _ => c) (N + 1)) /
          (weightedPositivePathMeasure x T (fun _ => c) (N + 1)).real Set.univ) atTop
      (𝓝 (∫ ω, F ω ∂positivePathMeasure x)) := by
  have hnum := weightedPositivePathMeasure_const_integral_tendsto x T c F
  have hden := weightedPositivePathMeasure_const_real_univ_tendsto x T c
  have hexp : Real.exp (-(T * c)) ≠ 0 := (Real.exp_pos _).ne'
  have hdiv := hnum.div hden hexp
  have hsimp : (Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x) /
      Real.exp (-(T * c)) = ∫ ω, F ω ∂positivePathMeasure x := by
    field_simp [hexp]
  simpa [hsimp] using hdiv

end BookProof.WeightedPositivePathMeasure

