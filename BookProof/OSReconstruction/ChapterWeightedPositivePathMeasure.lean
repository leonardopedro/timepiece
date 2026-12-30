import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureDyadic
import BookProof.OSReconstruction.ChapterWeightedPathMeasure

/-!
# ChapterWeightedPositivePathMeasure — Strang-weighted positive-time path measures (H3 / CF1 P1)

Attaches the finite-slice uniform-schedule Strang weight to the free continuum bridge measure
`positivePathMeasure x` on all positive times.  For horizon `T > 0` and `N > 0` slices, the
weight uses the fixed initial value `x` at time `0` and the path values at the grid times
`T * k / N` for `k = 1, ..., N`.  We prove measurability of the weight and uniform mass
bounds for potentials bounded between `m` and `M`: the weighted positive-time measure is
finite, with total mass between `exp(-T*M)` and `exp(-T*m)`.

The `N → ∞` convergence of the total mass and cylinder integrals and the interacting transfer
identity remain open (P1 / P2).
-/

noncomputable section

namespace BookProof.WeightedPositivePathMeasure

open MeasureTheory Filter Topology
open BookProof.PathMeasureDyadic
open BookProof.StrangPotentialWeight
open BookProof.WeightedPathMeasure
open BookProof.FinitePathMeasure
open BookProof.PathMeasureMarginal

/-- The `k`-th positive grid time `T * (k + 1) / N` in `(0, T]`, for `k : Fin N`. -/
def gridTime (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (k : Fin N) : PositiveTime :=
  ⟨T * ((k.val + 1 : ℕ) : ℝ) / (N : ℝ), by
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hk : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (mul_pos hT hk) hNr⟩

/-- The grid path sequence: `x` at time `0`, the path value at `T * k / N` for `k = 1, ..., N`,
    and zero outside the horizon. -/
def gridPath (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) : ℕ → ℝ :=
  fun k =>
    if hk0 : k = 0 then x
    else if hk : k ≤ N then
      ω (gridTime T hT N hN ⟨k - 1, by omega⟩)
    else 0

lemma measurable_gridPath_apply (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    Measurable (fun ω : PositiveTime → ℝ => gridPath x T hT N hN ω k) := by
  by_cases hk0 : k = 0
  · simp only [gridPath, dif_pos hk0]
    exact measurable_const
  · by_cases hk : k ≤ N
    · simp only [gridPath, dif_neg hk0, dif_pos hk]
      exact measurable_pi_apply _
    · simp only [gridPath, dif_neg hk0, dif_neg hk]
      exact measurable_const

/-- The uniform-schedule Strang weight sampled at the positive-time grid. -/
def sampledGridWeight (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) : ℝ :=
  strangWeight (T / (N : ℝ)) V N (gridPath x T hT N hN ω)

lemma measurable_sampledGridWeight (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ)
    (hV : Measurable V) (N : ℕ) (hN : 0 < N) :
    Measurable (fun ω : PositiveTime → ℝ => sampledGridWeight x T hT V N hN ω) := by
  unfold sampledGridWeight strangWeight
  refine Real.continuous_exp.measurable.comp ?_
  have hcoord : ∀ k : ℕ, Measurable (fun ω : PositiveTime → ℝ =>
      V (gridPath x T hT N hN ω k)) :=
    fun k => hV.comp (measurable_gridPath_apply x T hT N hN k)
  have hsum : Measurable (fun ω : PositiveTime → ℝ =>
      (Finset.Icc 1 (N - 1)).sum (fun j =>
        (T / (N : ℝ)) * V (gridPath x T hT N hN ω j))) :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul (hcoord j))
  exact (((measurable_const.mul (hcoord 0)).add hsum).add
    (measurable_const.mul (hcoord N))).neg

/-- The unnormalized Strang-weighted positive-time path measure at horizon `T` and `N`
    uniform slices. -/
def weightedPositivePathMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N) :
    Measure (PositiveTime → ℝ) :=
  (positivePathMeasure x).withDensity
    (fun ω => ENNReal.ofReal (sampledGridWeight x T hT V N hN ω))

/-- **Mass upper bound.**  A potential bounded below by `m` bounds the total mass of the
    weighted positive-time path measure by `exp(-T * m)`. -/
theorem weightedPositivePathMeasure_univ_le
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q) :
    weightedPositivePathMeasure x T hT V N hN Set.univ ≤
      ENNReal.ofReal (Real.exp (-(T * m))) := by
  rw [weightedPositivePathMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hNcast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε : 0 ≤ T / (N : ℝ) := le_of_lt (div_pos hT hNcast)
  have hle : ∀ ω : PositiveTime → ℝ,
      ENNReal.ofReal (sampledGridWeight x T hT V N hN ω) ≤
        ENNReal.ofReal (Real.exp (-(T * m))) := by
    intro ω
    apply ENNReal.ofReal_le_ofReal
    have h := strangWeight_le_of_floor (ε := T / (N : ℝ)) (m := m) hε V hN hfloor
      (gridPath x T hT N hN ω)
    have hTmul : (T / (N : ℝ)) * (N : ℝ) * m = T * m := by
      field_simp [ne_of_gt hNcast]
    rwa [hTmul] at h
  calc ∫⁻ ω, ENNReal.ofReal (sampledGridWeight x T hT V N hN ω)
        ∂positivePathMeasure x
      ≤ ∫⁻ _ : PositiveTime → ℝ, ENNReal.ofReal (Real.exp (-(T * m)))
          ∂positivePathMeasure x := lintegral_mono hle
    _ = ENNReal.ofReal (Real.exp (-(T * m))) * (positivePathMeasure x) Set.univ := by
        rw [lintegral_const]
    _ = ENNReal.ofReal (Real.exp (-(T * m))) := by
        haveI : IsProbabilityMeasure (positivePathMeasure x) :=
          positivePathMeasure_isProbability x
        simp

/-- **Mass lower bound.**  A potential bounded above by `M` bounds the total mass of the
    weighted positive-time path measure from below by `exp(-T * M)`. -/
theorem weightedPositivePathMeasure_univ_ge
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {M : ℝ} (hceil : ∀ q, V q ≤ M) :
    ENNReal.ofReal (Real.exp (-(T * M))) ≤
      weightedPositivePathMeasure x T hT V N hN Set.univ := by
  rw [weightedPositivePathMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hNcast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε : 0 ≤ T / (N : ℝ) := le_of_lt (div_pos hT hNcast)
  have hge : ∀ ω : PositiveTime → ℝ,
      ENNReal.ofReal (Real.exp (-(T * M))) ≤
        ENNReal.ofReal (sampledGridWeight x T hT V N hN ω) := by
    intro ω
    apply ENNReal.ofReal_le_ofReal
    have h := strangWeight_ge_of_ceiling (ε := T / (N : ℝ)) (M := M) hε V hN hceil
      (gridPath x T hT N hN ω)
    have hTmul : (T / (N : ℝ)) * (N : ℝ) * M = T * M := by
      field_simp [ne_of_gt hNcast]
    rwa [hTmul] at h
  calc ENNReal.ofReal (Real.exp (-(T * M)))
      = ENNReal.ofReal (Real.exp (-(T * M))) * (positivePathMeasure x) Set.univ := by
        haveI : IsProbabilityMeasure (positivePathMeasure x) :=
          positivePathMeasure_isProbability x
        simp
    _ = ∫⁻ _ : PositiveTime → ℝ, ENNReal.ofReal (Real.exp (-(T * M)))
          ∂positivePathMeasure x := by
        rw [lintegral_const]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (sampledGridWeight x T hT V N hN ω)
          ∂positivePathMeasure x := lintegral_mono hge

/-- The weighted positive-time path measure is finite for a potential bounded below. -/
theorem weightedPositivePathMeasure_isFiniteMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q) :
    IsFiniteMeasure (weightedPositivePathMeasure x T hT V N hN) := by
  constructor
  exact lt_of_le_of_lt (weightedPositivePathMeasure_univ_le x T hT V N hN hfloor)
    ENNReal.ofReal_lt_top

/-- **Positive total mass.**  For a bounded potential, the weighted positive-time path measure
    has strictly positive total mass. -/
theorem weightedPositivePathMeasure_univ_pos
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M) :
    0 < (weightedPositivePathMeasure x T hT V N hN).real Set.univ := by
  have hle_top := weightedPositivePathMeasure_univ_le x T hT V N hN hfloor
  have hne_top : weightedPositivePathMeasure x T hT V N hN Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_top
  have hge := weightedPositivePathMeasure_univ_ge x T hT V N hN hceil
  have hnonzero : weightedPositivePathMeasure x T hT V N hN Set.univ ≠ 0 := by
    intro h0
    rw [h0] at hge
    have hpos : (0 : ENNReal) < ENNReal.ofReal (Real.exp (-(T * M))) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact (not_lt_of_ge hge) hpos
  rw [measureReal_def]
  exact ENNReal.toReal_pos hnonzero hne_top

/-- For the zero potential the sampled grid weight is one. -/
lemma sampledGridWeight_zero (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T hT (fun _ => 0) N hN ω = 1 := by
  unfold sampledGridWeight
  rw [strangWeight_const (T / (N : ℝ)) 0 hN]
  simp

/-- For the zero potential the weighted positive-time path measure is the free bridge measure. -/
theorem weightedPositivePathMeasure_zero (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    weightedPositivePathMeasure x T hT (fun _ => 0) N hN = positivePathMeasure x := by
  rw [weightedPositivePathMeasure]
  have hfun : (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T hT (fun _ => 0) N hN ω)) = fun _ => 1 := by
    funext ω
    rw [sampledGridWeight_zero]
    simp
  have hone : (fun _ : PositiveTime → ℝ => (1 : ENNReal)) = 1 := rfl
  rw [hfun, hone, withDensity_one]

/-- The grid tuple: the fixed initial value `x` at time `0` followed by the path values at the
    grid times `T * k / N` for `k = 1, ..., N`. -/
def gridTuple (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons x (fun k : Fin N => ω (gridTime T hT N hN k))

@[simp] lemma gridTuple_zero (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    gridTuple x T hT N hN ω 0 = x := by
  simp [gridTuple]

@[simp] lemma gridTuple_succ (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) (k : Fin N) :
    gridTuple x T hT N hN ω k.succ = ω (gridTime T hT N hN k) := by
  simp [gridTuple]

lemma measurable_gridTuple (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    Measurable (gridTuple x T hT N hN) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  refine Fin.cases ?_ ?_ j
  · simpa using (measurable_const : Measurable fun _ : PositiveTime → ℝ => x)
  · intro k
    simpa using (measurable_pi_apply (gridTime T hT N hN k) :
      Measurable fun ω : PositiveTime → ℝ => ω (gridTime T hT N hN k))

/-- The grid sequence of a grid tuple. -/
lemma gridPath_eq_pathToSeq_gridTuple (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    gridPath x T hT N hN ω = pathToSeq (gridTuple x T hT N hN ω) := by
  funext k
  unfold gridPath pathToSeq
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    simp [h0, gridTuple]
  · by_cases hk : k ≤ N
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hklt : k < N + 1 := Nat.lt_succ_of_le hk
      have hsucc : (⟨k, hklt⟩ : Fin (N + 1)) =
          (⟨k - 1, by omega⟩ : Fin N).succ := by
        ext
        simp [Fin.val_succ]
        omega
      simp only [dif_neg hk0, dif_pos hk, dif_pos hklt]
      rw [hsucc, gridTuple_succ]
    · have hklt : ¬ k < N + 1 := by omega
      simp only [dif_neg hk0, dif_neg hk, dif_neg hklt]

/-- The Strang weight as a function of the grid tuple `z : Fin (N + 1) → ℝ`. -/
def gridWeight (T : ℝ) (V : ℝ → ℝ) (N : ℕ) (z : Fin (N + 1) → ℝ) : ℝ :=
  strangWeight (T / (N : ℝ)) V N (pathToSeq z)

lemma sampledGridWeight_eq_gridWeight_comp (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) (ω : PositiveTime → ℝ) :
    sampledGridWeight x T hT V N hN ω = gridWeight T V N (gridTuple x T hT N hN ω) := by
  unfold sampledGridWeight gridWeight
  rw [gridPath_eq_pathToSeq_gridTuple]

lemma measurable_gridWeight (T : ℝ) (V : ℝ → ℝ) (hV : Measurable V) (N : ℕ) :
    Measurable (gridWeight T V N) := by
  unfold gridWeight
  exact measurable_strangWeight_pathToSeq (T / (N : ℝ)) hV

set_option maxHeartbeats 800000 in
-- The grid pushforward requires unfolding the positive-time measure and its density.
/-- **Grid factorization of the weighted positive-time path measure.**  Pushing the weighted
    measure to the grid tuple equals the pushforward of the free bridge measure reweighted by
    the Strang weight on the grid tuple. -/
theorem weightedPositivePathMeasure_map_gridTuple
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) :
    (weightedPositivePathMeasure x T hT V N hN).map (gridTuple x T hT N hN) =
      ((positivePathMeasure x).map (gridTuple x T hT N hN)).withDensity
        (fun z => ENNReal.ofReal (gridWeight T V N z)) := by
  have hg : Measurable (fun z : Fin (N + 1) → ℝ =>
      ENNReal.ofReal (gridWeight T V N z)) :=
    (measurable_gridWeight T V hV N).ennreal_ofReal
  have hcomp : (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T hT V N hN ω)) =
      fun ω => ENNReal.ofReal (gridWeight T V N (gridTuple x T hT N hN ω)) := by
    funext ω
    rw [sampledGridWeight_eq_gridWeight_comp]
  rw [weightedPositivePathMeasure, hcomp]
  exact BookProof.WeightedPathMeasure.map_withDensity_comp (μ := positivePathMeasure x)
    (f := gridTuple x T hT N hN)
    (g := fun z : Fin (N + 1) → ℝ => ENNReal.ofReal (gridWeight T V N z))
    (measurable_gridTuple x T hT N hN) hg

/-- **Grid-observable integral identity.**  The integral of a measurable function of the grid
    tuple against the weighted positive-time path measure is its integral against the weighted
    pushforward measure on grid tuples. -/
theorem weightedPositivePathMeasure_integral_gridTuple
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : PositiveTime → ℝ, F (gridTuple x T hT N hN ω)
        ∂weightedPositivePathMeasure x T hT V N hN) =
      ∫ z : Fin (N + 1) → ℝ, F z
        ∂(((positivePathMeasure x).map (gridTuple x T hT N hN)).withDensity
          (fun z => ENNReal.ofReal (gridWeight T V N z))) := by
  rw [← weightedPositivePathMeasure_map_gridTuple x T hT V hV N hN]
  exact (integral_map (measurable_gridTuple x T hT N hN).aemeasurable
    hF.aestronglyMeasurable).symm

/-- Antitonicity of the Strang weight in the potential. -/
theorem strangWeight_antitone {ε : ℝ} (hε : 0 ≤ ε) {V W : ℝ → ℝ}
    (hVW : ∀ q, V q ≤ W q) (N : ℕ) (q : ℕ → ℝ) :
    strangWeight ε W N q ≤ strangWeight ε V N q := by
  unfold strangWeight
  apply Real.exp_le_exp.mpr
  have hhalf : 0 ≤ ε / 2 := by positivity
  have h0 : ε / 2 * V (q 0) ≤ ε / 2 * W (q 0) :=
    mul_le_mul_of_nonneg_left (hVW _) hhalf
  have hN : ε / 2 * V (q N) ≤ ε / 2 * W (q N) :=
    mul_le_mul_of_nonneg_left (hVW _) hhalf
  have hsum : (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (q j)) <=
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * W (q j)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVW _) hε
  have htotal : ε / 2 * V (q 0) +
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (q j)) + ε / 2 * V (q N) <=
      ε / 2 * W (q 0) +
        (Finset.Icc 1 (N - 1)).sum (fun j => ε * W (q j)) + ε / 2 * W (q N) :=
    add_le_add (add_le_add h0 hsum) hN
  exact neg_le_neg htotal

/-- **Antitonicity of the weighted positive-time path measure in the potential.** -/
theorem weightedPositivePathMeasure_antitone
    (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    {V W : ℝ → ℝ} (hVW : ∀ q, V q ≤ W q) :
    weightedPositivePathMeasure x T hT W N hN ≤
      weightedPositivePathMeasure x T hT V N hN := by
  unfold weightedPositivePathMeasure
  apply withDensity_mono
  filter_upwards with ω
  apply ENNReal.ofReal_le_ofReal
  unfold sampledGridWeight
  have hε : 0 ≤ T / (N : ℝ) :=
    le_of_lt (div_pos hT (by exact_mod_cast hN))
  exact strangWeight_antitone hε hVW N _

/-- For a constant potential the sampled grid weight is `exp(-(T * c))`. -/
lemma sampledGridWeight_const (x T : ℝ) (hT : 0 < T) (c : ℝ) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T hT (fun _ => c) N hN ω = Real.exp (-(T * c)) := by
  unfold sampledGridWeight
  rw [strangWeight_const (T / (N : ℝ)) c hN]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := by positivity
  field_simp [hNne]

/-- **Exact constant-potential law.**  For a constant potential `c` the weighted positive-time
    path measure is the free bridge measure scaled by `exp(-(T * c))`. -/
theorem weightedPositivePathMeasure_const
    (x T : ℝ) (hT : 0 < T) (c : ℝ) (N : ℕ) (hN : 0 < N) :
    weightedPositivePathMeasure x T hT (fun _ => c) N hN =
      ENNReal.ofReal (Real.exp (-(T * c))) • positivePathMeasure x := by
  rw [weightedPositivePathMeasure]
  have hfun : (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T hT (fun _ => c) N hN ω)) =
      fun _ => ENNReal.ofReal (Real.exp (-(T * c))) := by
    funext ω
    rw [sampledGridWeight_const]
  rw [hfun, withDensity_const]

/-- **Exact constant-potential total mass.**  For a constant potential `c` the total mass is
    `exp(-(T * c))`. -/
theorem weightedPositivePathMeasure_const_univ
    (x T : ℝ) (hT : 0 < T) (c : ℝ) (N : ℕ) (hN : 0 < N) :
    weightedPositivePathMeasure x T hT (fun _ => c) N hN Set.univ =
      ENNReal.ofReal (Real.exp (-(T * c))) := by
  rw [weightedPositivePathMeasure_const]
  haveI : IsProbabilityMeasure (positivePathMeasure x) :=
    positivePathMeasure_isProbability x
  simp

/-- The finite set of positive grid times `T * k / N`, `k = 1, ..., N`. -/
def gridSet (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) : Finset PositiveTime :=
  Finset.univ.image (gridTime T hT N hN)

lemma gridTime_val (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (k : Fin N) :
    (gridTime T hT N hN k).val = T * ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := rfl

lemma gridTime_strictMono (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    StrictMono (gridTime T hT N hN) := by
  intro a b hab
  change (gridTime T hT N hN a).val < (gridTime T hT N hN b).val
  unfold gridTime
  simp only
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hab' : ((a.val + 1 : ℕ) : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_lt_succ hab
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab' hT) hNr

lemma gridSet_card (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (gridSet T hT N hN).card = N := by
  unfold gridSet
  rw [Finset.card_image_of_injective]
  · simp
  · exact (gridTime_strictMono T hT N hN).injective

lemma gridTime_mem_gridSet (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (k : Fin N) :
    gridTime T hT N hN k ∈ gridSet T hT N hN := by
  unfold gridSet
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

lemma gridOrderEmbOfFin (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (gridSet T hT N hN).orderEmbOfFin (gridSet_card T hT N hN) =
      gridTime T hT N hN := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro k
    exact gridTime_mem_gridSet T hT N hN k
  · exact gridTime_strictMono T hT N hN

set_option maxHeartbeats 800000 in
-- The grid marginal needs the finite-set reindexing and the bridge marginal embedding.
/-- **Grid-time marginal of the free continuous bridge measure.**  The coordinates of
    `positivePathMeasure x` at the `N + 1` positive grid times `T * k / (N + 1)` have the
    continuum bridge law on the uniform grid. -/
theorem map_gridTimes_positivePathMeasure
    (x T : ℝ) (hT : 0 < T) (N : ℕ) :
    (positivePathMeasure x).map
        (fun ω : PositiveTime → ℝ => fun k : Fin (N + 1) =>
          ω (gridTime T hT (N + 1) (Nat.succ_pos N) k)) =
      contBridgeLaw x (fun k : Fin (N + 1) =>
        T * ((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
  let hNpos : 0 < N + 1 := Nat.succ_pos N
  let J := gridSet T hT (N + 1) hNpos
  have hJcard : J.card = N + 1 := gridSet_card T hT (N + 1) hNpos
  have hJne : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [hJcard]
    exact Nat.succ_pos N
  let n := J.card - 1
  have hcard : J.card = n + 1 := by
    dsimp [n]
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr hJne))).symm
  let e := J.orderIsoOfFin hcard
  let t : Fin (n + 1) → ℝ := fun i => (J.orderEmbOfFin hcard i).val
  have horder : J.orderEmbOfFin hJcard = gridTime T hT (N + 1) hNpos := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro k
      exact gridTime_mem_gridSet T hT (N + 1) hNpos k
    · exact gridTime_strictMono T hT (N + 1) hNpos
  let f : Fin (N + 1) → Fin (n + 1) := fun k =>
    e.symm ⟨gridTime T hT (N + 1) hNpos k,
      gridTime_mem_gridSet T hT (N + 1) hNpos k⟩
  have hf_eq : ∀ k : Fin (N + 1), J.orderEmbOfFin hcard (f k) =
      gridTime T hT (N + 1) hNpos k := by
    intro k
    dsimp [f, e]
    exact orderEmbOfFin_orderIsoOfFin_symm J hcard
      ⟨gridTime T hT (N + 1) hNpos k,
        gridTime_mem_gridSet T hT (N + 1) hNpos k⟩
  have hfval : ∀ k : Fin (N + 1), (f k).val = k.val := by
    intro k
    have h3 : J.orderEmbOfFin hcard (f k) = J.orderEmbOfFin hJcard k := by
      rw [hf_eq k, horder]
    exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J)
      (i := f k) (j := k) (h := hcard) (h' := hJcard)).mp h3
  have hfmono : StrictMono f := by
    intro a b hab
    change (f a).val < (f b).val
    rw [hfval a, hfval b]
    exact hab
  have ht_match : ∀ k : Fin (N + 1), t (f k) =
      T * ((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    intro k
    dsimp [t]
    rw [hf_eq k]
    rfl
  have htmono : StrictMono t := by
    intro i j hij
    dsimp [t]
    exact (J.orderEmbOfFin hcard).strictMono hij
  have ht0 : 0 < t 0 := by
    have heq : J.orderEmbOfFin hcard 0 =
        J.orderEmbOfFin hJcard ⟨0, Nat.succ_pos N⟩ := by
      rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      simp
    dsimp [t]
    rw [heq, horder]
    unfold gridTime
    simp only [Fin.val_mk]
    have hNr : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (mul_pos hT (by norm_num)) hNr
  let gridCoordMap : (J → ℝ) → (Fin (N + 1) → ℝ) :=
    fun y k => y ⟨gridTime T hT (N + 1) hNpos k,
      gridTime_mem_gridSet T hT (N + 1) hNpos k⟩
  have hmeasCoord : Measurable gridCoordMap :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  have hmeasProj : Measurable
      (fun y : Fin (n + 1) → ℝ => fun j : J => y (e.symm j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (e.symm j))
  have hrestrictMeas : Measurable
      (Finset.restrict (π := fun _ : PositiveTime => ℝ) J) :=
    Finset.measurable_restrict J
  have hrestrict : (positivePathMeasure x).map
      (Finset.restrict (π := fun _ : PositiveTime => ℝ) J) =
      positiveProjMeasure x J :=
    positivePathMeasure_isProjectiveLimit x J
  have hstep1 : (positivePathMeasure x).map
        (fun ω : PositiveTime → ℝ => fun k : Fin (N + 1) =>
          ω (gridTime T hT (N + 1) hNpos k)) =
      (positiveProjMeasure x J).map gridCoordMap := by
    have hcomp : (fun ω : PositiveTime → ℝ => fun k : Fin (N + 1) =>
        ω (gridTime T hT (N + 1) hNpos k)) =
        gridCoordMap ∘ Finset.restrict (π := fun _ : PositiveTime => ℝ) J := by
      funext ω k
      rfl
    rw [hcomp, ← Measure.map_map hmeasCoord hrestrictMeas, hrestrict]
  have hstep2 : (positiveProjMeasure x J).map gridCoordMap =
      contBridgeLaw x (fun k : Fin (N + 1) =>
        T * ((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
    rw [positiveProjMeasure, dif_pos hJne]
    change ((contBridgeLaw x t).map
      (fun y : Fin (n + 1) → ℝ => fun j : J => y (e.symm j))).map gridCoordMap =
      contBridgeLaw x (fun k : Fin (N + 1) =>
        T * ((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
    rw [Measure.map_map hmeasCoord hmeasProj]
    have hcomp2 : gridCoordMap ∘ (fun y : Fin (n + 1) → ℝ =>
        fun j : J => y (e.symm j)) =
        fun y : Fin (n + 1) → ℝ => fun k : Fin (N + 1) => y (f k) := by
      funext y k
      rfl
    rw [hcomp2]
    have h := contBridgeLaw_marginal_embed (x := x) (n := n) (N) t ht0 htmono
      f hfmono
    rw [h]
    congr 1
    funext k
    exact ht_match k
  exact hstep1.trans hstep2

/-- Splitting a finite path into its starting coordinate and its tail. -/
noncomputable def splitZeroEquiv (N : ℕ) :
    (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) where
  toFun z := (z 0, fun k : Fin N => z k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv z := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      simp
  right_inv p := by
    rcases p with ⟨a, y⟩
    ext
    · simp
    · simp
  measurable_toFun := by
    apply Measurable.prod
    · exact measurable_pi_apply 0
    · exact measurable_pi_lambda _ (fun k => measurable_pi_apply k.succ)
  measurable_invFun := by
    refine measurable_pi_lambda _ (fun j => ?_)
    refine Fin.cases ?_ ?_ j
    · simpa using (measurable_fst : Measurable fun p : ℝ × (Fin N → ℝ) => p.1)
    · intro k
      have h : Measurable fun p : ℝ × (Fin N → ℝ) => p.2 k :=
        (measurable_pi_apply k).comp measurable_snd
      simpa using h

/-- Two measures on `Fin (N + 1) → ℝ` that are supported on `z 0 = x` and have the same tail
    marginal are equal. -/
lemma measure_eq_of_zero_eq_and_tail_eq {N : ℕ} {x : ℝ}
    {μ ν : Measure (Fin (N + 1) → ℝ)}
    (hμ0 : μ {z | z 0 ≠ x} = 0) (hν0 : ν {z | z 0 ≠ x} = 0)
    (htail : μ.map (fun z : Fin (N + 1) → ℝ => fun k : Fin N => z k.succ) =
      ν.map (fun z : Fin (N + 1) → ℝ => fun k : Fin N => z k.succ)) :
    μ = ν := by
  let e := splitZeroEquiv N
  let A : Set (ℝ × (Fin N → ℝ)) := {x} ×ˢ (Set.univ : Set (Fin N → ℝ))
  have hAmeas : MeasurableSet A :=
    (measurableSet_singleton x).prod MeasurableSet.univ
  have hmeasure_one : ∀ (ρ : Measure (Fin (N + 1) → ℝ)),
      ρ {z | z 0 ≠ x} = 0 →
      ∀ (S : Set (ℝ × (Fin N → ℝ))), MeasurableSet S →
      (Measure.map e ρ) S =
        (ρ.map (fun z : Fin (N + 1) → ℝ => fun k : Fin N => z k.succ))
          {y | (x, y) ∈ S} := by
    intro ρ hρ0 S hS
    have hAsupp : (Measure.map e ρ) Aᶜ = 0 := by
      rw [Measure.map_apply e.measurable hAmeas.compl]
      have hpre : e ⁻¹' Aᶜ = {z | z 0 ≠ x} := by
        ext z
        simp [e, A, splitZeroEquiv]
      rw [hpre]
      exact hρ0
    have hBmeas : MeasurableSet {y : Fin N → ℝ | (x, y) ∈ S} :=
      hS.preimage (Measurable.prod measurable_const measurable_id)
    have hdiff : (Measure.map e ρ) (S \ A) = 0 :=
      measure_mono_null (fun p hp => hp.2) hAsupp
    have hS_inter : (Measure.map e ρ) S =
        (Measure.map e ρ) (S ∩ A) := by
      have h := measure_inter_add_diff (μ := Measure.map e ρ) S hAmeas
      rw [hdiff, add_zero] at h
      exact h.symm
    have hInter_eq : S ∩ A =
        (fun p : ℝ × (Fin N → ℝ) => p.2) ⁻¹' {y | (x, y) ∈ S} ∩ A := by
      ext ⟨a, b⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, A,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · rintro ⟨hpS, ha⟩
        subst a
        exact ⟨hpS, rfl⟩
      · rintro ⟨hpB, ha⟩
        subst a
        exact ⟨hpB, rfl⟩
    have hsnd : Measurable (fun p : ℝ × (Fin N → ℝ) => p.2) := measurable_snd
    have hdiff2 : (Measure.map e ρ)
        ((fun p : ℝ × (Fin N → ℝ) => p.2) ⁻¹' {y | (x, y) ∈ S} \ A) = 0 :=
      measure_mono_null (fun p hp => hp.2) hAsupp
    have h_eq_snd : (Measure.map e ρ)
          ((fun p : ℝ × (Fin N → ℝ) => p.2) ⁻¹' {y | (x, y) ∈ S}) =
        (Measure.map e ρ)
          ((fun p : ℝ × (Fin N → ℝ) => p.2) ⁻¹' {y | (x, y) ∈ S} ∩ A) := by
      have h := measure_inter_add_diff (μ := Measure.map e ρ)
        ((fun p : ℝ × (Fin N → ℝ) => p.2) ⁻¹' {y | (x, y) ∈ S}) hAmeas
      rw [hdiff2, add_zero] at h
      exact h.symm
    rw [hS_inter, hInter_eq, ← h_eq_snd]
    rw [← Measure.map_apply hsnd hBmeas]
    rw [Measure.map_map hsnd e.measurable]
    have hcomp : (fun p : ℝ × (Fin N → ℝ) => p.2) ∘ e =
        fun z : Fin (N + 1) → ℝ => fun k : Fin N => z k.succ := by
      funext z
      rfl
    rw [hcomp]
  have hmap : Measure.map e μ = Measure.map e ν := by
    ext S hS
    rw [hmeasure_one μ hμ0 S hS, hmeasure_one ν hν0 S hS]
    rw [htail]
  have hleft : Measure.map e.symm (Measure.map e μ) = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    have hfun : e.symm ∘ e = id := by
      funext z
      exact e.symm_apply_apply z
    rw [hfun, Measure.map_id]
  have hright : Measure.map e.symm (Measure.map e ν) = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    have hfun : e.symm ∘ e = id := by
      funext z
      exact e.symm_apply_apply z
    rw [hfun, Measure.map_id]
  calc μ = Measure.map e.symm (Measure.map e μ) := hleft.symm
    _ = Measure.map e.symm (Measure.map e ν) := by rw [hmap]
    _ = ν := hright

set_option maxHeartbeats 800000 in
-- The identification combines the projective limit, the uniform tuple marginal, and support
-- uniqueness on the split coordinate.
/-- **Grid pushforward equals the finite-slice uniform path measure.**  Pushing
    `positivePathMeasure x` to the grid tuple `(x, ω(T/N), ..., ω(T))` gives the finite-slice
    `pathMeasure` with `N` equal Mehler steps `exp(-(T/N))`. -/
theorem map_gridTuple_positivePathMeasure
    (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (positivePathMeasure x).map (gridTuple x T hT N hN) =
      pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  let μ := (positivePathMeasure x).map (gridTuple x T hT (M + 1) hN)
  let ν := pathMeasure x
    (fun _ : Fin (M + 1) => Real.exp (-(T / ((M + 1 : ℕ) : ℝ))))
  have hset : MeasurableSet {z : Fin ((M + 1) + 1) → ℝ | z 0 ≠ x} := by
    measurability
  have hμ0 : μ {z | z 0 ≠ x} = 0 := by
    dsimp [μ]
    rw [Measure.map_apply (measurable_gridTuple x T hT (M + 1) hN) hset]
    have hempty : gridTuple x T hT (M + 1) hN ⁻¹' {z | z 0 ≠ x} = ∅ := by
      ext ω
      simp [gridTuple]
    rw [hempty, measure_empty]
  have hρ : ∀ i : Fin (M + 1),
      (Real.exp (-(T / ((M + 1 : ℕ) : ℝ)))) ^ 2 < 1 :=
    fun _ => BookProof.MehlerKernelSemigroup.exp_neg_sq_lt_one
      (div_pos hT (by positivity))
  have hν0 : ν {z | z 0 ≠ x} = 0 := by
    dsimp [ν]
    have h0 := pathMeasure_eval_zero x
      (fun _ : Fin (M + 1) => Real.exp (-(T / ((M + 1 : ℕ) : ℝ)))) hρ
    change (pathMeasure x (fun _ : Fin (M + 1) =>
      Real.exp (-(T / ((M + 1 : ℕ) : ℝ)))))
      ((fun z : Fin ((M + 1) + 1) → ℝ => z 0) ⁻¹'
        ({x}ᶜ)) = 0
    rw [← Measure.map_apply (measurable_pi_apply (0 : Fin ((M + 1) + 1)))
      (measurableSet_singleton x).compl]
    rw [h0]
    rw [Measure.dirac_apply' _ (measurableSet_singleton x).compl]
    simp
  have htail : μ.map
      (fun z : Fin ((M + 1) + 1) → ℝ => fun k : Fin (M + 1) => z k.succ) =
      ν.map (fun z : Fin ((M + 1) + 1) → ℝ => fun k : Fin (M + 1) => z k.succ) := by
    have hmeasTail : Measurable
        (fun z : Fin ((M + 1) + 1) → ℝ => fun k : Fin (M + 1) => z k.succ) :=
      measurable_pi_lambda _ (fun k => measurable_pi_apply k.succ)
    have hμmap : μ.map
        (fun z : Fin ((M + 1) + 1) → ℝ => fun k : Fin (M + 1) => z k.succ) =
        (positivePathMeasure x).map
          (fun ω : PositiveTime → ℝ => fun k : Fin (M + 1) =>
            ω (gridTime T hT (M + 1) hN k)) := by
      dsimp [μ]
      rw [Measure.map_map hmeasTail (measurable_gridTuple x T hT (M + 1) hN)]
      congr 1
    have hνmap : ν.map
        (fun z : Fin ((M + 1) + 1) → ℝ => fun k : Fin (M + 1) => z k.succ) =
        contBridgeLaw x (fun k : Fin (M + 1) =>
          T * ((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
      let idx : Fin (M + 1) → ℕ := fun i => i.val + 1
      have hidx0 : 0 < idx 0 := by
        simp [idx]
      have hmono : StrictMono idx := by
        intro a b hab
        dsimp [idx]
        omega
      have hle : ∀ i, idx i ≤ M + 1 := by
        intro i
        dsimp [idx]
        have hi := i.isLt
        omega
      have hpath := pathMeasure_uniform_tuple_marginal
        (c := T / ((M + 1 : ℕ) : ℝ))
        (div_pos hT (by positivity)) x (M + 1) M idx hidx0 hmono hle
      have hmap_eq : (fun z : Fin (M + 1 + 1) → ℝ => fun i : Fin (M + 1) =>
          z ⟨idx i, Nat.lt_succ_of_le (hle i)⟩) =
          (fun z : Fin ((M + 1) + 1) → ℝ => fun k : Fin (M + 1) => z k.succ) := by
        funext z i
        dsimp [idx]
        congr 1
      dsimp [ν]
      rw [← hmap_eq, hpath]
      congr 1
      funext i
      dsimp [idx]
      have hNr : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hNr]
    rw [hμmap, hνmap, map_gridTimes_positivePathMeasure x T hT M]
  exact measure_eq_of_zero_eq_and_tail_eq hμ0 hν0 htail

/-- **Weighted grid pushforward as a density over the uniform finite-slice measure.**
    Pushing `weightedPositivePathMeasure` to the grid tuple equals the uniform
    `pathMeasure` weighted by `gridWeight`. -/
theorem weightedPositivePathMeasure_map_gridTuple_pathMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) :
    (weightedPositivePathMeasure x T hT V N hN).map (gridTuple x T hT N hN) =
      (pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))).withDensity
        (fun z => ENNReal.ofReal (gridWeight T V N z)) := by
  rw [weightedPositivePathMeasure_map_gridTuple x T hT V hV N hN,
    map_gridTuple_positivePathMeasure x T hT N hN]

/-- **Grid-observable integral against the uniform finite-slice measure.**  The integral of
    a grid observable against `weightedPositivePathMeasure` equals the `gridWeight`-weighted
    integral against `pathMeasure` with `N` equal Mehler steps. -/
theorem weightedPositivePathMeasure_integral_gridTuple_pathMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : PositiveTime → ℝ, F (gridTuple x T hT N hN ω)
        ∂weightedPositivePathMeasure x T hT V N hN) =
      ∫ z : Fin (N + 1) → ℝ, gridWeight T V N z * F z
        ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) := by
  rw [weightedPositivePathMeasure_integral_gridTuple x T hT V hV N hN F hF,
    map_gridTuple_positivePathMeasure x T hT N hN]
  exact pathMeasure_integral_withDensity
    (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) x (gridWeight T V N)
    (measurable_gridWeight T V hV N)
    (fun z => le_of_lt (show 0 < gridWeight T V N z from
      strangWeight_pos (T / (N : ℝ)) V N (pathToSeq z))) F

/-- **Total mass as the finite-slice Strang partition integral.**  Under a lower bound on
    the potential, the total mass of `weightedPositivePathMeasure` is the `ENNReal` image of
    the `gridWeight` integral against the uniform finite-slice `pathMeasure`. -/
theorem weightedPositivePathMeasure_univ_eq_pathMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) {m : ℝ} (hfloor : ∀ q, m ≤ V q) :
    weightedPositivePathMeasure x T hT V N hN Set.univ =
      ENNReal.ofReal (∫ z : Fin (N + 1) → ℝ, gridWeight T V N z
        ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))) := by
  have hmap := congrArg (fun μ : Measure (Fin (N + 1) → ℝ) => μ Set.univ)
    (weightedPositivePathMeasure_map_gridTuple_pathMeasure x T hT V hV N hN)
  dsimp only at hmap
  rw [Measure.map_apply (measurable_gridTuple x T hT N hN) MeasurableSet.univ] at hmap
  simp only [Set.preimage_univ] at hmap
  rw [hmap, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hρ : ∀ i : Fin N, (Real.exp (-(T / (N : ℝ)))) ^ 2 < 1 :=
    fun _ => BookProof.MehlerKernelSemigroup.exp_neg_sq_lt_one
      (div_pos hT (by positivity))
  have hσ : 0 ≤ T / (N : ℝ) := le_of_lt (div_pos hT (by positivity))
  have hwint : Integrable (fun z : Fin (N + 1) → ℝ => gridWeight T V N z)
      (pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))) :=
    strangWeight_integrable_of_floor (ε := T / (N : ℝ)) (m := m) hσ hV hN hfloor
      (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) hρ x
  have hwnn : 0 ≤ᵐ[pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))]
      fun z : Fin (N + 1) → ℝ => gridWeight T V N z :=
    Filter.Eventually.of_forall fun z =>
      le_of_lt (show 0 < gridWeight T V N z from
        strangWeight_pos (T / (N : ℝ)) V N (pathToSeq z))
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwint hwnn).symm

/-- **Real total mass as the finite-slice Strang partition integral.** -/
theorem weightedPositivePathMeasure_real_univ_eq_pathMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) {m : ℝ} (hfloor : ∀ q, m ≤ V q) :
    (weightedPositivePathMeasure x T hT V N hN).real Set.univ =
      ∫ z : Fin (N + 1) → ℝ, gridWeight T V N z
        ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) := by
  rw [measureReal_def,
    weightedPositivePathMeasure_univ_eq_pathMeasure x T hT V hV N hN hfloor]
  have hnn : 0 ≤ ∫ z : Fin (N + 1) → ℝ, gridWeight T V N z
      ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) :=
    integral_nonneg fun z => le_of_lt (show 0 < gridWeight T V N z from
      strangWeight_pos (T / (N : ℝ)) V N (pathToSeq z))
  exact ENNReal.toReal_ofReal hnn

/-- **Normalized grid-observable expectation as a ratio of finite-slice integrals.** -/
theorem weightedPositivePathMeasure_normalized_gridTuple_pathMeasure
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (F : (Fin (N + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω : PositiveTime → ℝ, F (gridTuple x T hT N hN ω)
        ∂weightedPositivePathMeasure x T hT V N hN) /
      (weightedPositivePathMeasure x T hT V N hN).real Set.univ =
    (∫ z : Fin (N + 1) → ℝ, gridWeight T V N z * F z
        ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))) /
      (∫ z : Fin (N + 1) → ℝ, gridWeight T V N z
        ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ))))) := by
  rw [weightedPositivePathMeasure_integral_gridTuple_pathMeasure x T hT V hV N hN F hF,
    weightedPositivePathMeasure_real_univ_eq_pathMeasure x T hT V hV N hN hfloor]

/-- **Positive finite-slice partition integral.**  For a potential bounded between `m` and
    `M`, the `gridWeight` integral against the uniform finite-slice `pathMeasure` is strictly
    positive. -/
theorem gridWeight_partition_pos
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) {m M : ℝ} (hfloor : ∀ q, m ≤ V q)
    (hceil : ∀ q, V q ≤ M) :
    0 < ∫ z : Fin (N + 1) → ℝ, gridWeight T V N z
        ∂pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) := by
  rw [← weightedPositivePathMeasure_real_univ_eq_pathMeasure
    x T hT V hV N hN hfloor]
  exact weightedPositivePathMeasure_univ_pos x T hT V N hN hfloor hceil

/-- **Density integral identity.**  The integral of a measurable observable against
    `weightedPositivePathMeasure` equals its `sampledGridWeight`-weighted integral against
    `positivePathMeasure`. -/
theorem weightedPositivePathMeasure_integral_eq
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (hN : 0 < N) (F : (PositiveTime → ℝ) → ℝ) (_hF : Measurable F) :
    (∫ ω : PositiveTime → ℝ, F ω ∂weightedPositivePathMeasure x T hT V N hN) =
      ∫ ω : PositiveTime → ℝ,
        sampledGridWeight x T hT V N hN ω * F ω ∂positivePathMeasure x := by
  unfold weightedPositivePathMeasure
  have hwmeas : Measurable (fun ω : PositiveTime → ℝ =>
      ENNReal.ofReal (sampledGridWeight x T hT V N hN ω)) :=
    (measurable_sampledGridWeight x T hT V hV N hN).ennreal_ofReal
  have hwtop : ∀ᵐ ω ∂positivePathMeasure x,
      ENNReal.ofReal (sampledGridWeight x T hT V N hN ω) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hwmeas hwtop]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  have hpos : 0 < sampledGridWeight x T hT V N hN ω :=
    strangWeight_pos (T / (N : ℝ)) V N (gridPath x T hT N hN ω)
  rw [ENNReal.toReal_ofReal (le_of_lt hpos)]

/-- The sampled grid weight is nonnegative. -/
lemma sampledGridWeight_nonneg (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) (ω : PositiveTime → ℝ) :
    0 ≤ sampledGridWeight x T hT V N hN ω :=
  le_of_lt (strangWeight_pos (T / (N : ℝ)) V N (gridPath x T hT N hN ω))

/-- Uniform domination of the sampled grid weight by `exp(-(T * m))` from a floor `m`. -/
lemma sampledGridWeight_le_exp_floor (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T hT V N hN ω ≤ Real.exp (-(T * m)) := by
  unfold sampledGridWeight
  have hε : 0 ≤ T / (N : ℝ) := le_of_lt (div_pos hT (by positivity))
  have h := strangWeight_le_of_floor (ε := T / (N : ℝ)) (m := m) hε V hN hfloor
    (gridPath x T hT N hN ω)
  have hTmul : (T / (N : ℝ)) * (N : ℝ) * m = T * m := by
    have hNr : (N : ℝ) ≠ 0 := by positivity
    field_simp [hNr]
  rwa [hTmul] at h

/-- **Conditional `N → ∞` convergence of bounded observables.**  For a potential bounded
    below, a uniformly bounded measurable observable `F N` that converges almost surely,
    and an almost-sure limit `W` of the sampled grid weights, the integrals against
    `weightedPositivePathMeasure` converge to the `W`-weighted `positivePathMeasure`
    integral. -/
theorem weightedPositivePathMeasure_integral_tendsto
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (F : ℕ → (PositiveTime → ℝ) → ℝ) (Flim : (PositiveTime → ℝ) → ℝ)
    (hF : ∀ N : ℕ, Measurable (F N)) {C : ℝ} (hFb : ∀ N ω, |F N ω| ≤ C)
    (hFlim : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => F N ω) atTop (𝓝 (Flim ω)))
    (W : (PositiveTime → ℝ) → ℝ)
    (hW : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ =>
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω) atTop (𝓝 (W ω))) :
    Tendsto (fun N : ℕ =>
      ∫ ω : PositiveTime → ℝ, F N ω
        ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) atTop
      (𝓝 (∫ ω : PositiveTime → ℝ, W ω * Flim ω ∂positivePathMeasure x)) := by
  haveI : IsProbabilityMeasure (positivePathMeasure x) :=
    positivePathMeasure_isProbability x
  have hterm : ∀ N : ℕ,
      (∫ ω : PositiveTime → ℝ, F N ω
        ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) =
      ∫ ω : PositiveTime → ℝ,
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω * F N ω
        ∂positivePathMeasure x :=
    fun N => weightedPositivePathMeasure_integral_eq x T hT V hV (N + 1)
      (Nat.succ_pos N) (F N) (hF N)
  simp_rw [hterm]
  have hmeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable
      (fun ω : PositiveTime → ℝ =>
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω * F N ω)
      (positivePathMeasure x) :=
    Filter.Eventually.of_forall fun N =>
      ((measurable_sampledGridWeight x T hT V hV (N + 1)
        (Nat.succ_pos N)).mul (hF N)).aestronglyMeasurable
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂positivePathMeasure x,
      ‖sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω * F N ω‖ ≤
        C * Real.exp (-(T * m)) := by
    apply Filter.Eventually.of_forall
    intro N
    apply Filter.Eventually.of_forall
    intro ω
    have hwpos : 0 ≤ sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω :=
      sampledGridWeight_nonneg x T hT V (N + 1) (Nat.succ_pos N) ω
    have hle := sampledGridWeight_le_exp_floor x T hT V (N + 1) (Nat.succ_pos N)
      hfloor ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwpos]
    calc sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω * |F N ω|
        ≤ Real.exp (-(T * m)) * C :=
          mul_le_mul hle (hFb N ω) (abs_nonneg _) (Real.exp_pos _).le
      _ = C * Real.exp (-(T * m)) := by ring
  have hlim : ∀ᵐ ω ∂positivePathMeasure x, Tendsto
      (fun N : ℕ =>
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω * F N ω) atTop
      (𝓝 (W ω * Flim ω)) := by
    filter_upwards [hW, hFlim] with ω hw hf
    exact hw.mul hf
  exact tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := positivePathMeasure x)
    (F := fun N ω =>
      sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω * F N ω)
    (f := fun ω => W ω * Flim ω)
    (bound := fun _ : PositiveTime → ℝ => C * Real.exp (-(T * m)))
    hmeas hdom (integrable_const _) hlim

/-- **Conditional `N → ∞` convergence of the total mass.**  Under the same almost-sure
    convergence of sampled grid weights, the real total mass of `weightedPositivePathMeasure`
    converges to the integral of the limiting weight against `positivePathMeasure`. -/
theorem weightedPositivePathMeasure_real_univ_tendsto
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (W : (PositiveTime → ℝ) → ℝ)
    (hW : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ =>
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω) atTop (𝓝 (W ω))) :
    Tendsto (fun N : ℕ =>
      (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop (𝓝 (∫ ω : PositiveTime → ℝ, W ω ∂positivePathMeasure x)) := by
  have h := weightedPositivePathMeasure_integral_tendsto x T hT V hV hfloor
    (F := fun _ _ => (1 : ℝ)) (Flim := fun _ => (1 : ℝ))
    (fun _ => measurable_const) (C := 1) (fun _ _ => by simp)
    (Filter.Eventually.of_forall fun _ => tendsto_const_nhds) W hW
  simpa using h

/-- **Conditional `N → ∞` convergence of normalized expectations.**  When the limiting
    weight has positive total mass, the ratio of a bounded observable integral to the total
    mass converges to the ratio of the limiting integrals. -/
theorem weightedPositivePathMeasure_normalized_integral_tendsto
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (F : ℕ → (PositiveTime → ℝ) → ℝ) (Flim : (PositiveTime → ℝ) → ℝ)
    (hF : ∀ N : ℕ, Measurable (F N)) {C : ℝ} (hFb : ∀ N ω, |F N ω| ≤ C)
    (hFlim : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => F N ω) atTop (𝓝 (Flim ω)))
    (W : (PositiveTime → ℝ) → ℝ)
    (hW : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ =>
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω) atTop (𝓝 (W ω)))
    (hZ : 0 < ∫ ω : PositiveTime → ℝ, W ω ∂positivePathMeasure x) :
    Tendsto (fun N : ℕ =>
      (∫ ω : PositiveTime → ℝ, F N ω
          ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) /
        (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop
      (𝓝 ((∫ ω : PositiveTime → ℝ, W ω * Flim ω ∂positivePathMeasure x) /
        (∫ ω : PositiveTime → ℝ, W ω ∂positivePathMeasure x))) := by
  have hnum := weightedPositivePathMeasure_integral_tendsto x T hT V hV hfloor
    F Flim hF hFb hFlim W hW
  have hden := weightedPositivePathMeasure_real_univ_tendsto x T hT V hV hfloor W hW
  exact hnum.div hden hZ.ne'

/-- Extend a positive-time path to all real times by the initial value `x` at `t ≤ 0`. -/
def pathValue (x : ℝ) (ω : PositiveTime → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 < t then ω ⟨t, ht⟩ else x

@[simp] lemma pathValue_of_pos (x : ℝ) (ω : PositiveTime → ℝ) {t : ℝ} (ht : 0 < t) :
    pathValue x ω t = ω ⟨t, ht⟩ := by
  simp [pathValue, ht]

@[simp] lemma pathValue_nonpos (x : ℝ) (ω : PositiveTime → ℝ) {t : ℝ} (ht : ¬ 0 < t) :
    pathValue x ω t = x := by
  simp [pathValue, ht]

lemma gridPath_eq_pathValue (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) {k : ℕ} (hk : k ≤ N) :
    gridPath x T hT N hN ω k = pathValue x ω (T * (k : ℝ) / (N : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [gridPath, pathValue]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hpos : 0 < T * (k : ℝ) / (N : ℝ) := div_pos (mul_pos hT hkR) hNr
    have hidx : k - 1 < N := by omega
    simp only [gridPath, dif_neg hk0, dif_pos hk]
    rw [pathValue_of_pos _ _ hpos]
    congr 1
    apply Subtype.ext
    simp only [gridTime]
    have hcast : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.sub_add_cancel hkpos]
    rw [hcast]

lemma sampledGridWeight_eq_strangWeight_pathValue
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    sampledGridWeight x T hT V N hN ω =
      strangWeight (T / (N : ℝ)) V N
        (fun k => pathValue x ω (T * (k : ℝ) / (N : ℝ))) := by
  have h0 : gridPath x T hT N hN ω 0 =
      pathValue x ω (T * ((0 : ℕ) : ℝ) / (N : ℝ)) :=
    gridPath_eq_pathValue x T hT N hN ω (Nat.zero_le N)
  have hN' : gridPath x T hT N hN ω N =
      pathValue x ω (T * (N : ℝ) / (N : ℝ)) :=
    gridPath_eq_pathValue x T hT N hN ω le_rfl
  have hsum : (Finset.Icc 1 (N - 1)).sum
        (fun j => (T / (N : ℝ)) * V (gridPath x T hT N hN ω j)) =
      (Finset.Icc 1 (N - 1)).sum
        (fun j => (T / (N : ℝ)) * V (pathValue x ω (T * (j : ℝ) / (N : ℝ)))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j ≤ N := by
      simp only [Finset.mem_Icc] at hj
      omega
    rw [gridPath_eq_pathValue x T hT N hN ω hjN]
  simp only [sampledGridWeight, strangWeight_eq_exp_neg_strangAction, strangAction]
  rw [h0, hN', hsum]

/-- One-step trapezoidal error bound on a subinterval where `f` stays within `η` of its left
    endpoint. -/
lemma abs_trapezoidal_error_one_le {f : ℝ → ℝ} {a b η : ℝ} (hab : a ≤ b)
    (hfint : IntervalIntegrable f volume a b)
    (hfη : ∀ x ∈ Set.Icc a b, |f x - f a| ≤ η) :
    |trapezoidal_error f 1 a b| ≤ 2 * (b - a) * η := by
  have hsub : ∫ x in a..b, (f x - f a) = (∫ x in a..b, f x) - (b - a) * f a := by
    rw [intervalIntegral.integral_sub hfint intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hbnorm : |∫ x in a..b, (f x - f a)| ≤ (b - a) * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := η)
      (f := fun x => f x - f a) (by
        intro x hx
        rw [Set.uIoc_of_le hab] at hx
        rw [Real.norm_eq_abs]
        exact hfη x ⟨le_of_lt hx.1, hx.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at h
    exact h
  have hA : |(b - a) / 2 * (f a + f b) - (b - a) * f a| ≤ (b - a) * η := by
    have heq : (b - a) / 2 * (f a + f b) - (b - a) * f a =
        (b - a) / 2 * (f b - f a) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (b - a) / 2)]
    have hfb : |f b - f a| ≤ η := hfη b ⟨hab, le_rfl⟩
    have hη : 0 ≤ η := le_trans (abs_nonneg _) hfb
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    calc (b - a) / 2 * |f b - f a| ≤ (b - a) / 2 * η :=
          mul_le_mul_of_nonneg_left hfb (by linarith)
      _ ≤ (b - a) * η := by nlinarith [hba, hη]
  have hAeq : trapezoidal_integral f 1 a b = (b - a) / 2 * (f a + f b) := by
    simp [trapezoidal_integral]
    ring
  have hsplit : trapezoidal_error f 1 a b =
      ((b - a) / 2 * (f a + f b) - (b - a) * f a) -
        ∫ x in a..b, (f x - f a) := by
    unfold trapezoidal_error
    rw [hAeq, hsub]
    ring
  rw [hsplit]
  calc |((b - a) / 2 * (f a + f b) - (b - a) * f a) -
          ∫ x in a..b, (f x - f a)|
      ≤ |(b - a) / 2 * (f a + f b) - (b - a) * f a| +
          |∫ x in a..b, (f x - f a)| := abs_sub _ _
    _ ≤ (b - a) * η + (b - a) * η := add_le_add hA hbnorm
    _ = 2 * (b - a) * η := by ring

/-- The trapezoidal rule converges to the interval integral for continuous functions. -/
theorem tendsto_trapezoidal_integral_of_continuousOn
    (T : ℝ) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => trapezoidal_integral f N 0 T) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, f t)) := by
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · subst hT0
    simp
  have hT0le : 0 ≤ T := le_of_lt hTpos
  have hf_u : ContinuousOn f (Set.uIcc 0 T) := by
    rwa [Set.uIcc_of_le hT0le]
  have hfint : IntervalIntegrable f volume 0 T := hf_u.intervalIntegrable
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (4 * (T + 1)) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]
    positivity
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc).uniformContinuousOn_of_continuous hf) η hηpos
  obtain ⟨M, hM⟩ := exists_nat_gt (T / δ)
  refine ⟨max 1 M, fun N hN => ?_⟩
  have hNge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNgeM : M ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := hNge1
  have hNrpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  set h : ℝ := T / (N : ℝ) with hhdef
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hNrpos]
    have hM' : T / δ < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNgeM)
    simpa [mul_comm] using (div_lt_iff₀ hδpos).mp hM'
  have hNmulh : (N : ℝ) * h = T := by
    rw [hhdef]
    field_simp [ne_of_gt hNrpos]
  have hzero_add : (0 : ℝ) + (N : ℝ) * h = T := by
    simp [hNmulh]
  have hfint' : IntervalIntegrable f volume 0 (0 + (N : ℝ) * h) := by
    simpa [hzero_add] using hfint
  have hstep : ∀ i ∈ Finset.range N,
      |trapezoidal_error f 1 ((i : ℝ) * h) (((i : ℝ) + 1) * h)| ≤ 2 * h * η := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hi1Nle : ((i : ℝ) + 1) ≤ (N : ℝ) := by
      have : (i + 1 : ℕ) ≤ N := Nat.succ_le_of_lt hiN
      exact_mod_cast this
    have ha0 : 0 ≤ (i : ℝ) * h := mul_nonneg i.cast_nonneg (le_of_lt hhpos)
    have hbT : ((i : ℝ) + 1) * h ≤ T := by
      calc ((i : ℝ) + 1) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right hi1Nle (le_of_lt hhpos)
        _ = T := hNmulh
    have hile : (i : ℝ) * h ≤ ((i : ℝ) + 1) * h := by
      nlinarith [le_of_lt hhpos]
    have hη_bound : ∀ x ∈ Set.Icc ((i : ℝ) * h) (((i : ℝ) + 1) * h),
        |f x - f ((i : ℝ) * h)| ≤ η := by
      intro x hx
      have hx0T : x ∈ Set.Icc 0 T :=
        ⟨le_trans ha0 hx.1, le_trans hx.2 hbT⟩
      have ha0T : (i : ℝ) * h ∈ Set.Icc 0 T := ⟨ha0, le_trans hile hbT⟩
      have hxδ : dist x ((i : ℝ) * h) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hsub : (((i : ℝ) + 1) * h) - (i : ℝ) * h = h := by ring
        linarith [hx.2, hhδ]
      have hdist := hδ x hx0T ((i : ℝ) * h) ha0T hxδ
      rw [Real.dist_eq] at hdist
      exact le_of_lt hdist
    have hfint_i : IntervalIntegrable f volume ((i : ℝ) * h) (((i : ℝ) + 1) * h) :=
      hfint.mono_set (by
        rw [Set.uIcc_of_le hile, Set.uIcc_of_le hT0le]
        exact Set.Icc_subset_Icc ha0 hbT)
    have hbound_i := abs_trapezoidal_error_one_le (f := f) (a := (i : ℝ) * h)
      (b := ((i : ℝ) + 1) * h) (η := η) hile hfint_i hη_bound
    have hsub : (((i : ℝ) + 1) * h) - (i : ℝ) * h = h := by ring
    rw [hsub] at hbound_i
    exact hbound_i
  have hsum := sum_trapezoidal_error_adjacent_intervals (f := f) (N := N)
    (a := 0) (h := h) hNpos hfint'
  have herr_eq : trapezoidal_error f N 0 T =
      ∑ i ∈ Finset.range N, trapezoidal_error f 1 ((i : ℝ) * h) (((i : ℝ) + 1) * h) := by
    rw [← hzero_add, ← hsum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [zero_add]
  have hbound : |trapezoidal_error f N 0 T| ≤ 2 * T * η := by
    rw [herr_eq]
    calc |∑ i ∈ Finset.range N, trapezoidal_error f 1 ((i : ℝ) * h) (((i : ℝ) + 1) * h)|
        ≤ ∑ i ∈ Finset.range N,
            |trapezoidal_error f 1 ((i : ℝ) * h) (((i : ℝ) + 1) * h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, 2 * h * η := Finset.sum_le_sum hstep
      _ = (N : ℝ) * (2 * h * η) := by simp
      _ = 2 * T * η := by
          rw [← hNmulh]
          ring
  have hηT : 2 * T * η < ε := by
    rw [hηdef]
    have hden : (0 : ℝ) < 2 * (T + 1) := by positivity
    calc 2 * T * (ε / (4 * (T + 1))) = T * ε / (2 * (T + 1)) := by
          field_simp
          ring
      _ < ε := by
          rw [div_lt_iff₀ hden]
          nlinarith [hTpos, hε]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbound hηT

/-- **Sampled grid weight convergence along a continuous path.**  If the potential along the
    extended path is continuous on `[0, T]`, the sampled grid weight converges to the
    continuum weight `exp(-∫₀ᵀ V(ω(t)) dt)`. -/
theorem tendsto_sampledGridWeight_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (ω : PositiveTime → ℝ)
    (hcont : ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
        sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω) atTop
      (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, V (pathValue x ω t))))) := by
  have htrap := tendsto_trapezoidal_integral_of_continuousOn T (le_of_lt hT) hcont
  have hshift : Tendsto (fun N : ℕ =>
      trapezoidal_integral (fun t => V (pathValue x ω t)) (N + 1) 0 T) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, V (pathValue x ω t))) :=
    htrap.comp (tendsto_add_atTop_nat 1)
  have hexp : Tendsto (fun N : ℕ => Real.exp
        (-(trapezoidal_integral (fun t => V (pathValue x ω t)) (N + 1) 0 T))) atTop
      (𝓝 (Real.exp (-(∫ t in (0 : ℝ)..T, V (pathValue x ω t))))) :=
    (Real.continuous_exp.tendsto _).comp hshift.neg
  refine hexp.congr' (Filter.Eventually.of_forall fun N => ?_)
  change Real.exp (-(trapezoidal_integral (fun t => V (pathValue x ω t)) (N + 1) 0 T)) =
    sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω
  rw [sampledGridWeight_eq_strangWeight_pathValue x T hT V (N + 1) (Nat.succ_pos N) ω,
    strangWeight_eq_exp_neg_strangAction]
  congr 1
  rw [strangAction_uniform_schedule T V (pathValue x ω) (N := N + 1)
    (Nat.succ_pos N)]

/-- The continuum action integrand along the extended positive-time path. -/
def continuumGridAction (x T : ℝ) (V : ℝ → ℝ) (ω : PositiveTime → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, V (pathValue x ω t)

/-- The continuum limit weight `exp(-∫₀ᵀ V(ω(t)) dt)`. -/
def continuumGridWeight (x T : ℝ) (V : ℝ → ℝ) (ω : PositiveTime → ℝ) : ℝ :=
  Real.exp (-(continuumGridAction x T V ω))

lemma ae_tendsto_sampledGridWeight_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    ∀ᵐ ω ∂positivePathMeasure x, Tendsto
      (fun N : ℕ => sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω) atTop
      (𝓝 (continuumGridWeight x T V ω)) :=
  hcont.mono fun ω hω => tendsto_sampledGridWeight_of_continuousOn x T hT V ω hω

/-- **Continuity-conditional convergence of bounded observables.** -/
theorem weightedPositivePathMeasure_integral_tendsto_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (F : ℕ → (PositiveTime → ℝ) → ℝ) (Flim : (PositiveTime → ℝ) → ℝ)
    (hF : ∀ N : ℕ, Measurable (F N)) {C : ℝ} (hFb : ∀ N ω, |F N ω| ≤ C)
    (hFlim : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => F N ω) atTop (𝓝 (Flim ω)))
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      ∫ ω : PositiveTime → ℝ, F N ω
        ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) atTop
      (𝓝 (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω * Flim ω
        ∂positivePathMeasure x)) :=
  weightedPositivePathMeasure_integral_tendsto x T hT V hV hfloor F Flim hF hFb
    hFlim (continuumGridWeight x T V)
    (ae_tendsto_sampledGridWeight_of_continuousOn x T hT V hcont)

/-- **Continuity-conditional convergence of the total mass.** -/
theorem weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop
      (𝓝 (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
        ∂positivePathMeasure x)) :=
  weightedPositivePathMeasure_real_univ_tendsto x T hT V hV hfloor
    (continuumGridWeight x T V)
    (ae_tendsto_sampledGridWeight_of_continuousOn x T hT V hcont)

/-- **Continuity-conditional convergence of normalized expectations.** -/
theorem weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (F : ℕ → (PositiveTime → ℝ) → ℝ) (Flim : (PositiveTime → ℝ) → ℝ)
    (hF : ∀ N : ℕ, Measurable (F N)) {C : ℝ} (hFb : ∀ N ω, |F N ω| ≤ C)
    (hFlim : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => F N ω) atTop (𝓝 (Flim ω)))
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    (hZ : 0 < ∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
      ∂positivePathMeasure x) :
    Tendsto (fun N : ℕ =>
      (∫ ω : PositiveTime → ℝ, F N ω
          ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) /
        (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop
      (𝓝 ((∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω * Flim ω
          ∂positivePathMeasure x) /
        (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
          ∂positivePathMeasure x))) :=
  weightedPositivePathMeasure_normalized_integral_tendsto x T hT V hV hfloor F Flim hF
    hFb hFlim (continuumGridWeight x T V)
    (ae_tendsto_sampledGridWeight_of_continuousOn x T hT V hcont) hZ

/-- A cylinder observable depending only on the path values at the finite positive-time set `I`. -/
def cylinderObservable (I : Finset PositiveTime) (f : (I → ℝ) → ℝ)
    (ω : PositiveTime → ℝ) : ℝ :=
  f (Finset.restrict (π := fun _ : PositiveTime => ℝ) I ω)

lemma measurable_cylinderObservable (I : Finset PositiveTime) {f : (I → ℝ) → ℝ}
    (hf : Measurable f) : Measurable (cylinderObservable I f) :=
  hf.comp (Finset.measurable_restrict (X := fun _ : PositiveTime => ℝ) I)

lemma cylinderObservable_bounded (I : Finset PositiveTime) {f : (I → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ y, |f y| ≤ C) : ∀ ω : PositiveTime → ℝ, |cylinderObservable I f ω| ≤ C :=
  fun ω => hf (Finset.restrict (π := fun _ : PositiveTime => ℝ) I ω)

lemma integral_cylinderObservable_positivePathMeasure (x : ℝ) (I : Finset PositiveTime)
    {f : (I → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω : PositiveTime → ℝ, cylinderObservable I f ω ∂positivePathMeasure x =
      ∫ y : I → ℝ, f y ∂positiveProjMeasure x I := by
  unfold cylinderObservable
  have hmap : (positivePathMeasure x).map
      (Finset.restrict (π := fun _ : PositiveTime => ℝ) I) = positiveProjMeasure x I :=
    positivePathMeasure_isProjectiveLimit x I
  rw [← hmap, integral_map (μ := positivePathMeasure x)
    (Finset.measurable_restrict (X := fun _ : PositiveTime => ℝ) I).aemeasurable
    hf.aestronglyMeasurable]

/-- **Continuity-conditional convergence of cylinder integrals.**  A bounded measurable cylinder
    observable on a finite set of positive times has convergent weighted integrals. -/
theorem weightedPositivePathMeasure_cylinder_integral_tendsto_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (I : Finset PositiveTime) {f : (I → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ y, |f y| ≤ C)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      ∫ ω : PositiveTime → ℝ, cylinderObservable I f ω
        ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) atTop
      (𝓝 (∫ ω : PositiveTime → ℝ,
        continuumGridWeight x T V ω * cylinderObservable I f ω
          ∂positivePathMeasure x)) :=
  weightedPositivePathMeasure_integral_tendsto_of_continuousOn x T hT V hV hfloor
    (fun _ => cylinderObservable I f) (cylinderObservable I f)
    (fun _ => measurable_cylinderObservable I hf)
    (fun _ ω => cylinderObservable_bounded I hfb ω)
    (Filter.Eventually.of_forall fun _ => tendsto_const_nhds) hcont

/-- **Continuity-conditional convergence of normalized cylinder expectations.** -/
theorem weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    (I : Finset PositiveTime) {f : (I → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ y, |f y| ≤ C)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    (hZ : 0 < ∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
      ∂positivePathMeasure x) :
    Tendsto (fun N : ℕ =>
      (∫ ω : PositiveTime → ℝ, cylinderObservable I f ω
          ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) /
        (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop
      (𝓝 ((∫ ω : PositiveTime → ℝ,
          continuumGridWeight x T V ω * cylinderObservable I f ω
          ∂positivePathMeasure x) /
        (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
          ∂positivePathMeasure x))) :=
  weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn x T hT V hV hfloor
    (fun _ => cylinderObservable I f) (cylinderObservable I f)
    (fun _ => measurable_cylinderObservable I hf)
    (fun _ ω => cylinderObservable_bounded I hfb ω)
    (Filter.Eventually.of_forall fun _ => tendsto_const_nhds) hcont hZ

/-- Real total-mass upper bound from a floor on the potential. -/
lemma weightedPositivePathMeasure_real_univ_le
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q) :
    (weightedPositivePathMeasure x T hT V N hN).real Set.univ ≤
      Real.exp (-(T * m)) := by
  have hle := weightedPositivePathMeasure_univ_le x T hT V N hN hfloor
  rw [measureReal_def, ← ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Real total-mass lower bound from a ceiling on the potential. -/
lemma weightedPositivePathMeasure_real_univ_ge
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M) :
    Real.exp (-(T * M)) ≤
      (weightedPositivePathMeasure x T hT V N hN).real Set.univ := by
  have hle := weightedPositivePathMeasure_univ_le x T hT V N hN hfloor
  have hne : weightedPositivePathMeasure x T hT V N hN Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hge := weightedPositivePathMeasure_univ_ge x T hT V N hN hceil
  rw [measureReal_def]
  have h := ENNReal.toReal_mono hne hge
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

/-- Uniform domination of the sampled grid weight from below by `exp(-(T * M))` from a
    ceiling `M`. -/
lemma sampledGridWeight_ge_exp_ceil (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) {M : ℝ} (hceil : ∀ q, V q ≤ M)
    (ω : PositiveTime → ℝ) :
    Real.exp (-(T * M)) ≤ sampledGridWeight x T hT V N hN ω := by
  unfold sampledGridWeight
  have hε : 0 ≤ T / (N : ℝ) := le_of_lt (div_pos hT (by positivity))
  have h := strangWeight_ge_of_ceiling (ε := T / (N : ℝ)) (M := M) hε V hN hceil
    (gridPath x T hT N hN ω)
  have hTmul : (T / (N : ℝ)) * (N : ℝ) * M = T * M := by
    have hNr : (N : ℝ) ≠ 0 := by positivity
    field_simp [hNr]
  rwa [hTmul] at h

/-- **Continuum weight bounds.**  Along a path with continuous extended potential and a
    bounded potential `m ≤ V ≤ M`, the continuum weight lies between `exp(-T * M)` and
    `exp(-T * m)`. -/
lemma continuumGridWeight_bounds_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (ω : PositiveTime → ℝ)
    (hcont : ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T))
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M) :
    Real.exp (-(T * M)) ≤ continuumGridWeight x T V ω ∧
      continuumGridWeight x T V ω ≤ Real.exp (-(T * m)) := by
  have htend : Tendsto (fun N : ℕ =>
      sampledGridWeight x T hT V (N + 1) (Nat.succ_pos N) ω) atTop
      (𝓝 (continuumGridWeight x T V ω)) := by
    simpa [continuumGridWeight, continuumGridAction] using
      tendsto_sampledGridWeight_of_continuousOn x T hT V ω hcont
  constructor
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun N => ?_)
    exact sampledGridWeight_ge_exp_ceil x T hT V (N + 1) (Nat.succ_pos N) hceil ω
  · refine le_of_tendsto_of_tendsto htend tendsto_const_nhds
      (Filter.Eventually.of_forall fun N => ?_)
    exact sampledGridWeight_le_exp_floor x T hT V (N + 1) (Nat.succ_pos N) hfloor ω

/-- **Bounds on the continuum total mass.**  Under almost-sure continuity and a bounded
    potential `m ≤ V ≤ M`, the limiting total mass lies in `[exp(-T * M), exp(-T * m)]`. -/
theorem integral_continuumGridWeight_bounds_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Real.exp (-(T * M)) ≤
        ∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
          ∂positivePathMeasure x ∧
      (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
          ∂positivePathMeasure x) ≤ Real.exp (-(T * m)) := by
  have hmass := weightedPositivePathMeasure_real_univ_tendsto_of_continuousOn x T hT V hV
    hfloor hcont
  constructor
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds hmass
      (Filter.Eventually.of_forall fun N => ?_)
    exact weightedPositivePathMeasure_real_univ_ge x T hT V (N + 1) (Nat.succ_pos N)
      hfloor hceil
  · refine le_of_tendsto_of_tendsto hmass tendsto_const_nhds
      (Filter.Eventually.of_forall fun N => ?_)
    exact weightedPositivePathMeasure_real_univ_le x T hT V (N + 1) (Nat.succ_pos N)
      hfloor

/-- **Positive continuum mass.**  For a bounded potential `m ≤ V ≤ M` and almost-sure
    continuity, the limiting total mass is strictly positive. -/
theorem integral_continuumGridWeight_pos_of_continuousOn
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    0 < ∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω ∂positivePathMeasure x := by
  have h := (integral_continuumGridWeight_bounds_of_continuousOn x T hT V hV hfloor
    hceil hcont).1
  exact lt_of_lt_of_le (Real.exp_pos _) h

/-- **Normalized convergence for a bounded potential.**  Under almost-sure continuity and
    `m ≤ V ≤ M`, normalized expectations converge without an extra positivity hypothesis. -/
theorem weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn_bounded
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M)
    (F : ℕ → (PositiveTime → ℝ) → ℝ) (Flim : (PositiveTime → ℝ) → ℝ)
    (hF : ∀ N : ℕ, Measurable (F N)) {C : ℝ} (hFb : ∀ N ω, |F N ω| ≤ C)
    (hFlim : ∀ᵐ ω ∂positivePathMeasure x,
      Tendsto (fun N : ℕ => F N ω) atTop (𝓝 (Flim ω)))
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      (∫ ω : PositiveTime → ℝ, F N ω
          ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) /
        (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop
      (𝓝 ((∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω * Flim ω
          ∂positivePathMeasure x) /
        (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
          ∂positivePathMeasure x))) :=
  weightedPositivePathMeasure_normalized_integral_tendsto_of_continuousOn x T hT V hV
    hfloor F Flim hF hFb hFlim hcont
    (integral_continuumGridWeight_pos_of_continuousOn x T hT V hV hfloor hceil hcont)

/-- **Normalized convergence of cylinder expectations for a bounded potential.** -/
theorem weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn_bounded
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m M : ℝ} (hfloor : ∀ q, m ≤ V q) (hceil : ∀ q, V q ≤ M)
    (I : Finset PositiveTime) {f : (I → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ y, |f y| ≤ C)
    (hcont : ∀ᵐ ω ∂positivePathMeasure x,
      ContinuousOn (fun t => V (pathValue x ω t)) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      (∫ ω : PositiveTime → ℝ, cylinderObservable I f ω
          ∂weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)) /
        (weightedPositivePathMeasure x T hT V (N + 1) (Nat.succ_pos N)).real Set.univ)
      atTop
      (𝓝 ((∫ ω : PositiveTime → ℝ,
          continuumGridWeight x T V ω * cylinderObservable I f ω
          ∂positivePathMeasure x) /
        (∫ ω : PositiveTime → ℝ, continuumGridWeight x T V ω
          ∂positivePathMeasure x))) :=
  weightedPositivePathMeasure_cylinder_normalized_tendsto_of_continuousOn x T hT V hV
    hfloor I hf hfb hcont
    (integral_continuumGridWeight_pos_of_continuousOn x T hT V hV hfloor hceil hcont)

/-! ## Constant-potential continuum limits (P1, unconditional) -/

/-- The continuum action weight for a constant potential is `exp(-(T * c))`. -/
lemma continuumGridWeight_const (x T c : ℝ) :
    continuumGridWeight x T (fun _ => c) = fun _ => Real.exp (-(T * c)) := by
  funext ω
  unfold continuumGridWeight continuumGridAction
  have h : (∫ t in (0 : ℝ)..T, c) = T * c := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  simp [h]

/-- The sampled grid weight for a constant potential converges exactly to `exp(-(T * c))`. -/
lemma tendsto_sampledGridWeight_const (x T : ℝ) (hT : 0 < T) (c : ℝ)
    (ω : PositiveTime → ℝ) :
    Tendsto (fun N : ℕ =>
        sampledGridWeight x T hT (fun _ => c) (N + 1) (Nat.succ_pos N) ω) atTop
      (𝓝 (Real.exp (-(T * c)))) := by
  refine (tendsto_const_nhds (x := Real.exp (-(T * c)))).congr' ?_
  refine Filter.Eventually.of_forall fun N => ?_
  change Real.exp (-(T * c)) =
    sampledGridWeight x T hT (fun _ => c) (N + 1) (Nat.succ_pos N) ω
  rw [sampledGridWeight_const x T hT c (N + 1) (Nat.succ_pos N) ω]

/-- The total mass of the constant-potential weighted measure converges to `exp(-(T * c))`. -/
theorem weightedPositivePathMeasure_const_real_univ_tendsto
    (x T : ℝ) (hT : 0 < T) (c : ℝ) :
    Tendsto (fun N : ℕ =>
        (weightedPositivePathMeasure x T hT (fun _ => c) (N + 1)
          (Nat.succ_pos N)).real Set.univ) atTop
      (𝓝 (Real.exp (-(T * c)))) := by
  have h : ∀ N : ℕ,
      (weightedPositivePathMeasure x T hT (fun _ => c) (N + 1)
          (Nat.succ_pos N)).real Set.univ = Real.exp (-(T * c)) := by
    intro N
    rw [measureReal_def,
      weightedPositivePathMeasure_const_univ x T hT c (N + 1) (Nat.succ_pos N)]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa [h] using (tendsto_const_nhds (x := Real.exp (-(T * c))))

/-- Weighted integrals of every measurable observable under a constant potential converge
    unconditionally. -/
theorem weightedPositivePathMeasure_const_integral_tendsto
    (x T : ℝ) (hT : 0 < T) (c : ℝ)
    (F : (PositiveTime → ℝ) → ℝ) (hF : Measurable F) :
    Tendsto (fun N : ℕ =>
        ∫ ω, F ω ∂weightedPositivePathMeasure x T hT (fun _ => c) (N + 1)
          (Nat.succ_pos N)) atTop
      (𝓝 (Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x)) := by
  have h : ∀ N : ℕ,
      (∫ ω, F ω ∂weightedPositivePathMeasure x T hT (fun _ => c) (N + 1)
          (Nat.succ_pos N)) =
        Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x := by
    intro N
    rw [weightedPositivePathMeasure_integral_eq x T hT (fun _ => c) measurable_const
      (N + 1) (Nat.succ_pos N) F hF]
    have hfun : (fun ω : PositiveTime → ℝ =>
        sampledGridWeight x T hT (fun _ => c) (N + 1) (Nat.succ_pos N) ω * F ω) =
        fun ω => Real.exp (-(T * c)) * F ω := by
      funext ω
      rw [sampledGridWeight_const x T hT c (N + 1) (Nat.succ_pos N) ω]
    rw [hfun, integral_const_mul]
  simpa [h] using (tendsto_const_nhds
    (x := Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x))

/-- Normalized expectations under a constant potential converge unconditionally to the free
    bridge expectation. -/
theorem weightedPositivePathMeasure_const_normalized_tendsto
    (x T : ℝ) (hT : 0 < T) (c : ℝ)
    (F : (PositiveTime → ℝ) → ℝ) (hF : Measurable F) :
    Tendsto (fun N : ℕ =>
        (∫ ω, F ω ∂weightedPositivePathMeasure x T hT (fun _ => c) (N + 1)
            (Nat.succ_pos N)) /
          (weightedPositivePathMeasure x T hT (fun _ => c) (N + 1)
            (Nat.succ_pos N)).real Set.univ) atTop
      (𝓝 (∫ ω, F ω ∂positivePathMeasure x)) := by
  have hnum := weightedPositivePathMeasure_const_integral_tendsto x T hT c F hF
  have hden := weightedPositivePathMeasure_const_real_univ_tendsto x T hT c
  have hexp : Real.exp (-(T * c)) ≠ 0 := (Real.exp_pos _).ne'
  have hdiv := hnum.div hden hexp
  have hsimp : (Real.exp (-(T * c)) * ∫ ω, F ω ∂positivePathMeasure x) /
      Real.exp (-(T * c)) = ∫ ω, F ω ∂positivePathMeasure x := by
    field_simp [hexp]
  simpa [hsimp] using hdiv

end BookProof.WeightedPositivePathMeasure
