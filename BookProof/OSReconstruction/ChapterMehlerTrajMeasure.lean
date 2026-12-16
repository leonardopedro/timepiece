import Mathlib
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import BookProof.OSReconstruction.ChapterTwoSlicePathMeasure
import BookProof.OSReconstruction.ChapterPathMeasureInduction
import BookProof.OSReconstruction.ChapterPathMeasureMarginal

/-!
# Chapter MehlerTrajMeasure — H3's infinite Mehler path measure

`ChapterPathMeasureInduction` normalizes the finite `N`-slice path measures and
`ChapterPathMeasureMarginal` proves they are projective at the last slice.  This chapter goes
one step further and constructs an actual measure on infinite discrete-time paths `ℕ → ℝ`
whose one-step transition law is the Mehler kernel, using Mathlib's Ionescu–Tulcea theorem
(`ProbabilityTheory.Kernel.trajMeasure`).

The input is a Markov kernel `mehlerStep ρ hρ n` taking the history up to time `n` and
returning the density `mehlerKernel (ρ n) (last history) · volume` for the next position.  Its
Markov property is exactly `mehlerKernel_lintegral`.  `mehlerPathMeasure ρ hρ x` starts at the
Dirac mass `x` and iterates these kernels; it is a probability measure by the Ionescu–Tulcea
construction, and `mehlerPathMeasure_step` identifies the joint law of the history up to `n`
and the next position as the history law composed with the kernel.

The finite marginals are identified in `mehlerPathMeasure_firstFin`: pushing
`mehlerPathMeasure ρ hρ x` to its first `n + 1` coordinates gives the finite-slice
`pathMeasure x (fun j : Fin n => ρ j)`.  `mehlerPathMeasure_endpoint_succ` applies the
arbitrary-schedule endpoint theorem to this marginal, so the law of `ω (N + 1)` has density
`mehlerKernel (∏ j : Fin (N + 1), ρ j) x`.  The module still does not take the continuum limit
`ε = T/N → 0` and does not add the interacting Strang weight, so H3's Feynman–Kac convergence to
continuous time remains open.
-/

set_option maxHeartbeats 1000000

noncomputable section

namespace BookProof.MehlerTrajMeasure

open MeasureTheory ProbabilityTheory Kernel Filter Topology Preorder Finset Function
open BookProof.MehlerTransitionDensity
open BookProof.TwoSlicePathMeasure
open BookProof.FinitePathMeasure BookProof.PathMeasureInduction
open BookProof.PathMeasureMarginal

/-- The Mehler one-step Markov kernel: given the history up to time `n`, the next position has
    density `mehlerKernel (ρ n) (last coordinate)` against Lebesgue measure. -/
def mehlerStep (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, ℝ) ℝ :=
  (Kernel.const (Π i : Finset.Iic n, ℝ) volume).withDensity
    (fun hist y => ENNReal.ofReal (mehlerKernel (ρ n) (hist ⟨n, by simp⟩) y))

/-- Measurability of the uncurried Mehler step density. -/
lemma mehlerStep_meas (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (n : ℕ) :
    Measurable (Function.uncurry
      (fun hist : Π i : Finset.Iic n, ℝ => fun y : ℝ =>
        ENNReal.ofReal (mehlerKernel (ρ n) (hist ⟨n, by simp⟩) y))) := by
  have hc : Continuous (fun p : (Π i : Finset.Iic n, ℝ) × ℝ =>
      mehlerKernel (ρ n) (p.1 ⟨n, by simp⟩) p.2) := by
    unfold mehlerKernel
    have hden : 1 - (ρ n) ^ 2 ≠ 0 := by linarith [hρ n]
    fun_prop (disch := aesop)
  exact hc.measurable.ennreal_ofReal

/-- The Mehler step is a Markov kernel because the density integrates to one. -/
instance mehlerStep_isMarkov (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (n : ℕ) :
    IsMarkovKernel (mehlerStep ρ hρ n) := by
  classical
  constructor
  intro hist
  constructor
  dsimp [mehlerStep]
  rw [Kernel.withDensity_apply _ (mehlerStep_meas ρ hρ n)]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact mehlerKernel_lintegral (hρ n) (hist ⟨n, by simp⟩)

/-- The infinite discrete-time path measure with Mehler transitions, started at `x`. -/
def mehlerPathMeasure (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) : Measure (ℕ → ℝ) :=
  trajMeasure (X := fun _ : ℕ => ℝ) (Measure.dirac x) (mehlerStep ρ hρ)

/-- The path measure is a probability measure (Ionescu–Tulcea). -/
instance mehlerPathMeasure_isProbability (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    IsProbabilityMeasure (mehlerPathMeasure ρ hρ x) := by
  dsimp [mehlerPathMeasure]
  infer_instance

/-- A cylinder function of the first coordinate is unchanged by replacing the path before time
    `0` with the given initial history.  This is the `a = 0` case of `lintegral_traj`. -/
lemma traj_eval_zero_key (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, ℝ) ℝ)
    [∀ n, IsMarkovKernel (κ' n)]
    (y : Π i : Finset.Iic 0, ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ ω : ℕ → ℝ, s.indicator (fun _ : ℝ => (1 : ENNReal)) (ω 0) ∂traj κ' 0 y) =
      s.indicator (fun _ : ℝ => (1 : ENNReal)) (y ⟨0, by simp⟩) := by
  rw [lintegral_traj (X := fun _ : ℕ => ℝ) (κ := κ') y]
  · have hupd : (fun ω : ℕ → ℝ => s.indicator (fun _ : ℝ => (1 : ENNReal))
        ((updateFinset ω (Finset.Iic 0) y) 0)) =
        fun _ => s.indicator (fun _ : ℝ => (1 : ENNReal)) (y ⟨0, by simp⟩) := by
      funext ω
      simp [updateFinset]
    rw [hupd]
    simp
  · exact (measurable_const.indicator hs).comp (measurable_pi_apply 0)

/-- The initial coordinate of an Ionescu–Tulcea path measure has law `μ₀`.  This is the
    anchor of the finite-marginal identification with the `pathMeasure` family. -/
lemma trajMeasure_eval_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, ℝ) ℝ)
    [∀ n, IsMarkovKernel (κ' n)] :
    (trajMeasure (X := fun _ : ℕ => ℝ) μ₀ κ').map (fun ω => ω 0) = μ₀ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  rw [← lintegral_indicator_one hs]
  dsimp [trajMeasure]
  rw [Measure.bind_apply
    (f := traj (X := fun _ : ℕ => ℝ) κ' 0)
    (s := (fun ω : ℕ → ℝ => ω 0) ⁻¹' s)
    (hs.preimage (measurable_pi_apply 0)) (Kernel.aemeasurable _)]
  have hsetint (a : Π i : Finset.Iic 0, ℝ) :
      ((traj (X := fun _ : ℕ => ℝ) κ' 0) a) ((fun ω : ℕ → ℝ => ω 0) ⁻¹' s) =
        s.indicator (fun _ : ℝ => (1 : ENNReal)) (a ⟨0, by simp⟩) := by
    rw [← lintegral_indicator_one (hs.preimage (measurable_pi_apply 0))]
    calc
      (∫⁻ ω : ℕ → ℝ, ((fun ω : ℕ → ℝ => ω 0) ⁻¹' s).indicator
          (1 : (ℕ → ℝ) → ENNReal) ω ∂traj κ' 0 a) =
          ∫⁻ ω : ℕ → ℝ, s.indicator (fun _ : ℝ => (1 : ENNReal)) (ω 0) ∂traj κ' 0 a := by
        apply lintegral_congr_ae
        filter_upwards with ω
        by_cases hω : ω 0 ∈ s <;> simp [hω]
      _ = s.indicator (fun _ : ℝ => (1 : ENNReal)) (a ⟨0, by simp⟩) :=
        traj_eval_zero_key κ' a s hs
  simp_rw [hsetint]
  rw [MeasureTheory.lintegral_map]
  · apply lintegral_congr_ae
    filter_upwards with a
    rfl
  · exact (measurable_const.indicator hs).comp
      (measurable_pi_apply (⟨0, by simp⟩ : Finset.Iic 0))
  · exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm.measurable

/-- A cylinder function of the history up to time `0` is unchanged by `updateFinset`. -/
lemma traj_eval_zero_history_key (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, ℝ) ℝ)
    [∀ n, IsMarkovKernel (κ' n)]
    (y : Π i : Finset.Iic 0, ℝ) (T : Set (Π i : Finset.Iic 0, ℝ))
    (hT : MeasurableSet T) :
    (∫⁻ ω : ℕ → ℝ, T.indicator (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal))
      (frestrictLe 0 ω) ∂traj κ' 0 y) =
      T.indicator (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal)) y := by
  rw [lintegral_traj (X := fun _ : ℕ => ℝ) (κ := κ') y]
  · have hupd : (fun ω : ℕ → ℝ => T.indicator
        (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal))
        (frestrictLe 0 (updateFinset ω (Finset.Iic 0) y))) =
        fun _ => T.indicator (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal)) y := by
      funext ω
      apply congrArg (fun h : (Π i : Finset.Iic 0, ℝ) =>
        T.indicator (fun _ => (1 : ENNReal)) h)
      funext i
      simp [frestrictLe, updateFinset]
    rw [hupd]
    simp
  · exact (measurable_const.indicator hT).comp (measurable_frestrictLe 0)

/-- The law of the history up to time `0` is the initial measure pushed through `piUnique`. -/
lemma trajMeasure_eval_zero_history {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, ℝ) ℝ)
    [∀ n, IsMarkovKernel (κ' n)] :
    (trajMeasure (X := fun _ : ℕ => ℝ) μ₀ κ').map (frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm := by
  ext T hT
  rw [Measure.map_apply (measurable_frestrictLe 0) hT]
  rw [← lintegral_indicator_one hT]
  dsimp [trajMeasure]
  rw [Measure.bind_apply
    (f := traj (X := fun _ : ℕ => ℝ) κ' 0)
    (s := frestrictLe 0 ⁻¹' T)
    (hT.preimage (measurable_frestrictLe 0)) (Kernel.aemeasurable _)]
  have hsetint (a : Π i : Finset.Iic 0, ℝ) :
      ((traj (X := fun _ : ℕ => ℝ) κ' 0) a) (frestrictLe 0 ⁻¹' T) =
        T.indicator (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal)) a := by
    rw [← lintegral_indicator_one (hT.preimage (measurable_frestrictLe 0))]
    calc
      (∫⁻ ω : ℕ → ℝ, (frestrictLe 0 ⁻¹' T).indicator
          (1 : (ℕ → ℝ) → ENNReal) ω ∂traj κ' 0 a) =
          ∫⁻ ω : ℕ → ℝ, T.indicator (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal))
            (frestrictLe 0 ω) ∂traj κ' 0 a := by
        apply lintegral_congr_ae
        filter_upwards with ω
        by_cases hω : frestrictLe 0 ω ∈ T <;> simp [hω]
      _ = T.indicator (fun _ : (Π i : Finset.Iic 0, ℝ) => (1 : ENNReal)) a :=
        traj_eval_zero_history_key κ' a T hT
  simp_rw [hsetint]
  rw [lintegral_map']
  · rw [lintegral_map']
    · rfl
    · exact (measurable_const.indicator hT).aemeasurable
    · exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm.measurable.aemeasurable
  · exact (measurable_const.indicator hT).aemeasurable
  · exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm.measurable.aemeasurable

/-- The Mehler path measure is pinned at the starting point `x`. -/
theorem mehlerPathMeasure_eval_zero (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    (mehlerPathMeasure ρ hρ x).map (fun ω => ω 0) = Measure.dirac x := by
  dsimp [mehlerPathMeasure]
  exact trajMeasure_eval_zero (μ₀ := Measure.dirac x) (mehlerStep ρ hρ)

/-- The joint law of the history up to `n` and the next position is the history law composed
    with the Mehler step kernel.  This is the Markov property of the constructed measure. -/
theorem mehlerPathMeasure_step (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (n : ℕ) :
    (mehlerPathMeasure ρ hρ x).map (fun ω => (frestrictLe n ω, ω (n + 1))) =
      ((mehlerPathMeasure ρ hρ x).map (frestrictLe n)) ⊗ₘ (mehlerStep ρ hρ n) := by
  simpa only [mehlerPathMeasure] using
    (map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => ℝ) (μ₀ := Measure.dirac x) (κ := mehlerStep ρ hρ) (a := n)).symm

/-- The one-step law of the Mehler path measure is the first Mehler kernel: the position at
    time `1` has density `mehlerKernel (ρ 0) x` against Lebesgue measure. -/
lemma kernel_comp_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (κ : Kernel α β) (a : α) : (κ ∘ₘ Measure.dirac a) = κ a := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable κ)]
  exact lintegral_dirac a _

theorem mehlerPathMeasure_eval_one (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    (mehlerPathMeasure ρ hρ x).map (fun ω => ω 1) =
      volume.withDensity (fun y : ℝ => ENNReal.ofReal (mehlerKernel (ρ 0) x y)) := by
  let P := mehlerPathMeasure ρ hρ x
  have hstep := mehlerPathMeasure_step ρ hρ x 0
  have hsnd := congrArg (fun μ : Measure ((Π i : Finset.Iic 0, ℝ) × ℝ) => μ.snd) hstep
  change (P.map (fun ω => (frestrictLe 0 ω, ω 1))).snd =
    ((P.map (frestrictLe 0)) ⊗ₘ (mehlerStep ρ hρ 0)).snd at hsnd
  have hsnd_rhs : (P.map (fun ω => (frestrictLe 0 ω, ω 1))).snd = P.map (fun ω => ω 1) := by
    change Measure.map Prod.snd (Measure.map (fun ω => (frestrictLe 0 ω, ω 1)) P) = _
    rw [Measure.map_map measurable_snd (by fun_prop)]
    rfl
  rw [hsnd_rhs] at hsnd
  rw [Measure.snd_compProd] at hsnd
  have hhist : P.map (frestrictLe 0) =
      (Measure.dirac x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm := by
    dsimp [P, mehlerPathMeasure]
    exact trajMeasure_eval_zero_history (μ₀ := Measure.dirac x) (mehlerStep ρ hρ)
  rw [hhist] at hsnd
  have hdirac : (Measure.dirac x).map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm =
      Measure.dirac (fun _ : Finset.Iic 0 => x) := by
    rw [Measure.map_dirac (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm.measurable]
    congr
  rw [hdirac, kernel_comp_dirac] at hsnd
  have happly : (mehlerStep ρ hρ 0) (fun _ : Finset.Iic 0 => x) =
      volume.withDensity (fun y : ℝ => ENNReal.ofReal (mehlerKernel (ρ 0) x y)) := by
    dsimp [mehlerStep]
    rw [Kernel.withDensity_apply _ (mehlerStep_meas ρ hρ 0)]
    simp
  rw [happly] at hsnd
  simpa [P, mehlerPathMeasure] using hsnd

/-- The law of the history up to time `n` under any Ionescu–Tulcea path measure is the initial
    measure composed with `partialTraj κ 0 n`.  This is the general finite-marginal formula:
    every finite-dimensional distribution of the path process is determined by the kernel
    family, with no assumption on the initial measure. -/
lemma trajMeasure_map_history {μ₀ : Measure ℝ}
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, ℝ) ℝ) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) :
    (trajMeasure (X := fun _ : ℕ => ℝ) μ₀ κ).map (frestrictLe n) =
      (partialTraj (X := fun _ : ℕ => ℝ) κ 0 n) ∘ₘ
        (μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm) := by
  unfold trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop)]
  rw [traj_map_frestrictLe]

/-- The finite marginals of the Mehler path measure: the history up to `n` is `partialTraj`
    applied to the Mehler kernels, started from the Dirac history at `x`.  This covers every
    finite set of coordinates of the form `Iic n`, not just times `0` and `1`. -/
theorem mehlerPathMeasure_history (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (n : ℕ) :
    (mehlerPathMeasure ρ hρ x).map (frestrictLe n) =
      (partialTraj (X := fun _ : ℕ => ℝ) (mehlerStep ρ hρ) 0 n) ∘ₘ
        (Measure.dirac (fun _ : Finset.Iic 0 => x)) := by
  dsimp [mehlerPathMeasure]
  rw [trajMeasure_map_history]
  congr 1
  rw [Measure.map_dirac (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm.measurable]
  congr

/-- The finite marginals are projective: restricting the history law at `n` to times `≤ m`
    gives exactly the history law at `m`.  This is the compatibility the `pathMeasure` family
    must satisfy for the nested finite-slice measures to define one process. -/
theorem mehlerPathMeasure_history_projective (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ)
    {m n : ℕ} (hmn : m ≤ n) :
    ((mehlerPathMeasure ρ hρ x).map (frestrictLe (π := fun _ : ℕ => ℝ) n)).map
        (frestrictLe₂ (π := fun _ : ℕ => ℝ) hmn) =
      (mehlerPathMeasure ρ hρ x).map (frestrictLe (π := fun _ : ℕ => ℝ) m) := by
  rw [← frestrictLe₂_comp_frestrictLe (π := fun _ : ℕ => ℝ) hmn]
  rw [Measure.map_map (measurable_frestrictLe₂ hmn) (by fun_prop)]

/-- The first two coordinates of the Ionescu–Tulcea Mehler path measure are the same
    Dirac-start times first-kernel law proved for the finite-slice family.  This uses the `n = 0`
    step theorem, the pinned initial history law, and Fubini over the Dirac–kernel product. -/
theorem mehlerPathMeasure_first_pair (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) :
    (mehlerPathMeasure ρ hρ x).map (fun ω => (ω 0, ω 1)) =
      (Measure.dirac x).prod (volume.withDensity
        (fun y : ℝ => ENNReal.ofReal (mehlerKernel (ρ 0) x y))) := by
  classical
  let P := mehlerPathMeasure ρ hρ x
  let g : ((Π i : Finset.Iic 0, ℝ) × ℝ) → ℝ × ℝ :=
    fun p => (p.1 ⟨0, by simp⟩, p.2)
  have hg_meas : Measurable g := by fun_prop
  have hstep0 : P.map (fun ω => (frestrictLe 0 ω, ω 1)) =
      (P.map (frestrictLe 0)).compProd (mehlerStep ρ hρ 0) := by
    simpa using mehlerPathMeasure_step ρ hρ x 0
  have hmapped := congrArg (fun μ : Measure ((Π i : Finset.Iic 0, ℝ) × ℝ) => μ.map g) hstep0
  change Measure.map g (P.map (fun ω => (frestrictLe 0 ω, ω 1))) =
    Measure.map g ((P.map (frestrictLe 0)).compProd (mehlerStep ρ hρ 0)) at hmapped
  have hfirst : Measurable (fun ω : ℕ → ℝ => frestrictLe 0 ω) := measurable_frestrictLe 0
  have hsecond : Measurable (fun ω : ℕ → ℝ => ω 1) := measurable_pi_apply 1
  have hpair : Measurable (fun ω : ℕ → ℝ => (frestrictLe 0 ω, ω 1)) := hfirst.prod hsecond
  have hlhs : (P.map (fun ω => (frestrictLe 0 ω, ω 1))).map g =
      P.map (fun ω => (ω 0, ω 1)) := by
    rw [Measure.map_map hg_meas hpair]
    rfl
  rw [hlhs] at hmapped
  have hhist : P.map (frestrictLe 0) = Measure.dirac (fun _ : Finset.Iic 0 => x) := by
    dsimp [P, mehlerPathMeasure]
    rw [trajMeasure_eval_zero_history]
    rw [Measure.map_dirac (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm.measurable]
    congr
  rw [hhist] at hmapped
  have hright :
      (Measure.compProd (Measure.dirac (fun _ : Finset.Iic 0 => x)) (mehlerStep ρ hρ 0)).map g =
      (Measure.dirac x).prod (volume.withDensity
        (fun y : ℝ => ENNReal.ofReal (mehlerKernel (ρ 0) x y))) := by
    ext s hs
    rw [Measure.map_apply hg_meas hs]
    rw [Measure.compProd_apply (hs.preimage hg_meas)]
    rw [lintegral_dirac]
    have hsec : MeasurableSet {y : ℝ | (x, y) ∈ s} := by
      exact hs.preimage (by fun_prop : Measurable (Prod.mk x : ℝ → ℝ × ℝ))
    have hset : (Prod.mk (fun _ : Finset.Iic 0 => x)) ⁻¹' (g ⁻¹' s) =
        {y : ℝ | (x, y) ∈ s} := by
      ext y
      simp [g]
    rw [hset]
    rw [Measure.prod_apply hs]
    dsimp [mehlerStep]
    rw [lintegral_dirac]
    rw [Kernel.withDensity_apply _ (mehlerStep_meas ρ hρ 0)]
    rw [Kernel.const_apply]
    rw [show Prod.mk x ⁻¹' s = {y : ℝ | (x, y) ∈ s} by rfl]
  rw [hright] at hmapped
  exact hmapped

/-- Reindex `Finset.Iic n` by `Fin (n + 1)`. -/
def iicEquivFin (n : ℕ) : Finset.Iic n ≃ Fin (n + 1) where
  toFun i := ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
  invFun j := ⟨j.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.isLt)⟩
  left_inv := fun _ => by ext; rfl
  right_inv := fun _ => by ext; rfl

/-- Reindex the finite history space `Finset.Iic n → ℝ` by `Fin (n + 1) → ℝ`. -/
noncomputable def histEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ (Finset.Iic n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic n => ℝ) (iicEquivFin n).symm

@[simp] lemma histEquiv_apply {n : ℕ} (h : Fin (n + 1) → ℝ) (i : Finset.Iic n) :
    histEquiv n h i = h (iicEquivFin n i) := by
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Finset.Iic n => ℝ)
    (e := (iicEquivFin n).symm) h ((iicEquivFin n) i)
  simpa [histEquiv, iicEquivFin] using this

/-- Restrict an infinite path to its first `n + 1` coordinates. -/
def firstFin (n : ℕ) (ω : ℕ → ℝ) : Fin (n + 1) → ℝ := fun j => ω j.val

lemma measurable_firstFin (n : ℕ) : Measurable (firstFin n) := by
  exact measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)

lemma frestrictLe_eq_histEquiv (n : ℕ) (ω : ℕ → ℝ) :
    frestrictLe n ω = histEquiv n (firstFin n ω) := by
  funext i
  simp [firstFin, histEquiv_apply, iicEquivFin]

lemma histEquiv_symm_frestrictLe (n : ℕ) (ω : ℕ → ℝ) :
    (histEquiv n).symm (frestrictLe n ω) = firstFin n ω := by
  rw [frestrictLe_eq_histEquiv]
  exact (histEquiv n).symm_apply_apply (firstFin n ω)

lemma histEquiv_symm_last {n : ℕ} (hist : Finset.Iic n → ℝ) :
    ((histEquiv n).symm hist) (Fin.last n) = hist ⟨n, by simp⟩ := by
  have h : histEquiv n ((histEquiv n).symm hist) = hist :=
    (histEquiv n).apply_symm_apply hist
  have := congrFun h ⟨n, by simp⟩
  simpa [histEquiv_apply] using this

/-- Swapping the history coordinate with the new time and reindexing gives the density form of
the finite path measure. -/
lemma map_swap_compProd_mehlerStep {N : ℕ} (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1)
    (ν : Measure (Fin (N + 1) → ℝ)) [IsFiniteMeasure ν] :
    Measure.map (fun p : (Finset.Iic N → ℝ) × ℝ =>
        (p.2, (histEquiv N).symm p.1))
      (Measure.compProd (Measure.map (histEquiv N) ν) (mehlerStep ρ hρ N)) =
    (volume.prod ν).withDensity
      (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel (ρ N) (p.2 (Fin.last N)) p.1)) := by
  classical
  set g : (Finset.Iic N → ℝ) × ℝ → ℝ × (Fin (N + 1) → ℝ) :=
    fun p => (p.2, (histEquiv N).symm p.1) with hg_def
  have hg : Measurable g := by
    refine Measurable.prod measurable_snd ?_
    exact (histEquiv N).symm.measurable.comp measurable_fst
  set K : ℝ × (Fin (N + 1) → ℝ) → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel (ρ N) (p.2 (Fin.last N)) p.1) with hK_def
  have hK_meas : Measurable K := by
    have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel (ρ N) (p.2 (Fin.last N)) p.1) := by
      unfold mehlerKernel
      fun_prop
    simpa [hK_def] using hc.measurable.ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hg hs]
  rw [Measure.compProd_apply (hs.preimage hg)]
  rw [withDensity_apply _ hs]
  have hright : ∫⁻ p in s, K p ∂(volume.prod ν) =
      ∫⁻ h : Fin (N + 1) → ℝ,
        (∫⁻ y : ℝ, (s.indicator K) (y, h) ∂volume) ∂ν := by
    rw [← lintegral_indicator hs K]
    rw [MeasureTheory.lintegral_prod_symm (s.indicator K) (hK_meas.indicator hs).aemeasurable]
  rw [hright]
  have hset : ∀ (hist : Finset.Iic N → ℝ) (y : ℝ),
      ((hist, y) ∈ g ⁻¹' s) ↔ (y, (histEquiv N).symm hist) ∈ s := by
    intro hist y
    simp [hg_def]
  have hinner : ∀ hist : Finset.Iic N → ℝ,
      (mehlerStep ρ hρ N) hist (Prod.mk hist ⁻¹' (g ⁻¹' s)) =
        ∫⁻ y : ℝ, (s.indicator K) (y, (histEquiv N).symm hist) ∂volume := by
    intro hist
    rw [show Prod.mk hist ⁻¹' (g ⁻¹' s) =
        {y : ℝ | (y, (histEquiv N).symm hist) ∈ s} by
      ext y
      exact hset hist y]
    dsimp [mehlerStep]
    rw [Kernel.withDensity_apply _ (mehlerStep_meas ρ hρ N)]
    rw [Kernel.const_apply]
    have hsetmeas : MeasurableSet {y : ℝ | (y, (histEquiv N).symm hist) ∈ s} :=
      hs.preimage (Measurable.prod measurable_id
        (measurable_const : Measurable (fun _ : ℝ => (histEquiv N).symm hist)))
    rw [withDensity_apply _ hsetmeas, ← lintegral_indicator hsetmeas]
    apply lintegral_congr
    intro y
    by_cases hy : (y, (histEquiv N).symm hist) ∈ s
    · rw [Set.indicator_of_mem
        (show y ∈ {y : ℝ | (y, (histEquiv N).symm hist) ∈ s} from hy)]
      rw [Set.indicator_of_mem hy]
      have hk : (histEquiv N).symm hist (Fin.last N) = hist ⟨N, by simp⟩ :=
        histEquiv_symm_last hist
      rw [hK_def]
      simp [hk]
    · rw [Set.indicator_of_notMem
        (show y ∉ {y : ℝ | (y, (histEquiv N).symm hist) ∈ s} from hy)]
      rw [Set.indicator_of_notMem hy]
  simp_rw [hinner]
  have hf : Measurable (fun h : Fin (N + 1) → ℝ =>
      ∫⁻ y : ℝ, (s.indicator K) (y, h) ∂volume) :=
    (hK_meas.indicator hs).lintegral_prod_left'
  have hf' : Measurable (fun hist : Finset.Iic N → ℝ =>
      ∫⁻ y : ℝ, (s.indicator K) (y, (histEquiv N).symm hist) ∂volume) :=
    hf.comp (histEquiv N).symm.measurable
  rw [lintegral_map hf' (histEquiv N).measurable]
  apply lintegral_congr
  intro h
  rw [(histEquiv N).symm_apply_apply]

/-- **The finite marginals of the Mehler path measure are the finite-slice `pathMeasure`
family.**  Pushing `mehlerPathMeasure ρ hρ x` to its first `n + 1` coordinates gives exactly
`pathMeasure x (fun j : Fin n => ρ j)`. -/
theorem mehlerPathMeasure_firstFin (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1) (x : ℝ) (n : ℕ) :
    (mehlerPathMeasure ρ hρ x).map (firstFin n) =
      pathMeasure x (fun j : Fin n => ρ j) := by
  classical
  induction n with
  | zero =>
      have hfirst : firstFin 0 =
          (fun y : ℝ => fun _ : Fin 1 => y) ∘ (fun ω : ℕ → ℝ => ω 0) := by
        funext ω j
        fin_cases j
        rfl
      set g0 : ℝ → (Fin 1 → ℝ) := fun y => fun _ : Fin 1 => y with hg0
      have hg0_meas : Measurable g0 := measurable_pi_lambda _ (fun _ : Fin 1 => measurable_id)
      have hf0_meas : Measurable (fun ω : ℕ → ℝ => ω 0) := by fun_prop
      rw [hfirst, ← Measure.map_map hg0_meas hf0_meas]
      rw [mehlerPathMeasure_eval_zero]
      rw [Measure.map_dirac hg0_meas]
      rw [← pathMeasure_zero_eq_dirac x]
      rfl
  | succ N ih =>
      let P := mehlerPathMeasure ρ hρ x
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
        (Fin.last (N + 1)) with he
      have he_comp : ∀ ω : ℕ → ℝ, e (firstFin (N + 1) ω) = (ω (N + 1), firstFin N ω) := by
        intro ω
        rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
        congr 1
        funext j
        simp [firstFin, Fin.init]
      have hpair_meas : Measurable (fun ω : ℕ → ℝ => (frestrictLe N ω, ω (N + 1))) :=
        Measurable.prod (measurable_frestrictLe N) (measurable_pi_apply (N + 1))
      have hg_meas : Measurable (fun p : (Finset.Iic N → ℝ) × ℝ =>
          (p.2, (histEquiv N).symm p.1)) :=
        Measurable.prod measurable_snd
          ((histEquiv N).symm.measurable.comp measurable_fst)
      have h1 : Measure.map e (P.map (firstFin (N + 1))) =
          P.map (fun ω => (ω (N + 1), firstFin N ω)) := by
        rw [Measure.map_map e.measurable (measurable_firstFin (N + 1))]
        congr 1
        funext ω
        exact he_comp ω
      have h2 : P.map (fun ω => (ω (N + 1), firstFin N ω)) =
          Measure.map (fun p : (Finset.Iic N → ℝ) × ℝ => (p.2, (histEquiv N).symm p.1))
            (P.map (fun ω => (frestrictLe N ω, ω (N + 1)))) := by
        have hfun : (fun ω : ℕ → ℝ => (ω (N + 1), firstFin N ω)) =
            (fun p : (Finset.Iic N → ℝ) × ℝ => (p.2, (histEquiv N).symm p.1)) ∘
              (fun ω : ℕ → ℝ => (frestrictLe N ω, ω (N + 1))) := by
          funext ω
          simp [histEquiv_symm_frestrictLe]
        rw [hfun, Measure.map_map hg_meas hpair_meas]
      have hstep := mehlerPathMeasure_step ρ hρ x N
      rw [hstep] at h2
      have hhist : P.map (frestrictLe N) =
          Measure.map (histEquiv N) (P.map (firstFin N)) := by
        have hfun : (frestrictLe N : (ℕ → ℝ) → (Finset.Iic N → ℝ)) =
            (histEquiv N) ∘ firstFin N := by
          funext ω
          exact frestrictLe_eq_histEquiv N ω
        rw [hfun, ← Measure.map_map (histEquiv N).measurable (measurable_firstFin N)]
      rw [hhist, ih] at h2
      haveI : IsProbabilityMeasure (pathMeasure x (fun j : Fin N => ρ j)) :=
        ⟨by rw [pathMeasure_univ N (fun j : Fin N => ρ j) (fun i => hρ i) x]⟩
      have hswap := map_swap_compProd_mehlerStep ρ hρ
        (pathMeasure x (fun j : Fin N => ρ j))
      rw [hswap] at h2
      have hsplit := pathMeasure_split_last (ρ := fun j : Fin (N + 1) => ρ j)
        (fun i => hρ i) x
      have hgoal_e : Measure.map e (P.map (firstFin (N + 1))) =
          Measure.map e (pathMeasure x (fun j : Fin (N + 1) => ρ j)) := by
        rw [h1, h2, hsplit]
        congr 1
      have hinj : ∀ μ : Measure (Fin (N + 2) → ℝ),
          Measure.map e.symm (Measure.map e μ) = μ := by
        intro μ
        rw [Measure.map_map e.symm.measurable e.measurable]
        have hcomp : e.symm ∘ e = id := by
          funext z
          exact e.symm_apply_apply z
        rw [hcomp, Measure.map_id]
      have hfinal := congrArg (fun μ => Measure.map e.symm μ) hgoal_e
      dsimp only at hfinal
      rw [hinj (P.map (firstFin (N + 1))),
        hinj (pathMeasure x (fun j : Fin (N + 1) => ρ j))] at hfinal
      exact hfinal

/-- **Positive-time endpoint law of the Mehler trajectory measure.**  At time `N + 1`, the
    endpoint marginal of `mehlerPathMeasure` has the closed Mehler density at the product of the
    schedule parameters. -/
theorem mehlerPathMeasure_endpoint_succ (ρ : ℕ → ℝ) (hρ : ∀ n, (ρ n) ^ 2 < 1)
    (x : ℝ) (N : ℕ) :
    (mehlerPathMeasure ρ hρ x).map (fun ω : ℕ → ℝ => ω (N + 1)) =
      volume.withDensity (fun y : ℝ =>
        ENNReal.ofReal (mehlerKernel (∏ j : Fin (N + 1), ρ j) x y)) := by
  have hfirst := mehlerPathMeasure_firstFin ρ hρ x (N + 1)
  have hfun : (fun ω : ℕ → ℝ => ω (N + 1)) =
      (fun z : Fin (N + 2) → ℝ => z (Fin.last (N + 1))) ∘ firstFin (N + 1) := by
    funext ω
    rfl
  rw [hfun, ← Measure.map_map (measurable_pi_apply (Fin.last (N + 1)))
    (measurable_firstFin (N + 1)), hfirst]
  exact pathMeasure_last_schedule N (fun j : Fin (N + 1) => ρ j) (fun j => hρ j) x

end BookProof.MehlerTrajMeasure
