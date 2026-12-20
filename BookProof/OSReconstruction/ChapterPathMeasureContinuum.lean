import Mathlib
import BookProof.OSReconstruction.ChapterMehlerTrajMeasure
import BookProof.OSReconstruction.ChapterPathMeasureMarginal

/-!
# ChapterPathMeasureContinuum — countable-time free continuum bridge

This module constructs a free continuum-time Mehler bridge on a fixed strictly increasing
sequence of positive times `t : ℕ → ℝ`, using Mathlib's Ionescu–Tulcea theorem.  The
transition kernel at step `n` is the Mehler kernel at parameter `exp (-(t (n + 1) - t n))`,
and the initial law at time `t 0` is the heat kernel from `x`.

The main theorem `contBridgeSeqMeasure_firstFin` identifies every finite prefix marginal
with the finite-time continuum bridge law `contBridgeLaw` at the corresponding times.  The
full continuum path measure on all positive times and the interacting weight remain open.
-/

set_option maxHeartbeats 1200000

noncomputable section

namespace BookProof.PathMeasureContinuum

open MeasureTheory ProbabilityTheory Kernel Filter Topology Preorder Finset Function
open BookProof.MehlerTransitionDensity
open BookProof.MehlerKernelSemigroup
open BookProof.PathMeasureMarginal
open BookProof.MehlerTrajMeasure

/-- `contBridgeLaw` on ordered positive times is a probability measure. -/
lemma contBridgeLaw_isProbability (x : ℝ) {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht0 : 0 < t 0) (ht : StrictMono t) :
    IsProbabilityMeasure (contBridgeLaw x t) :=
  ⟨contBridgeLaw_univ x r t ht0 ht⟩

/-- The initial law of the countable-time continuum bridge: the heat kernel at time `t0`
    started at `x`. -/
def contBridgeStartLaw (x : ℝ) (t0 : ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (mehlerHeatKernel t0 x y))

/-- The initial law is a probability measure. -/
lemma contBridgeStartLaw_isProbability (x : ℝ) {t0 : ℝ} (ht0 : 0 < t0) :
    IsProbabilityMeasure (contBridgeStartLaw x t0) := by
  classical
  refine ⟨?_⟩
  have hsingle : StrictMono (fun _ : Fin 1 => t0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
  have huniv := contBridgeLaw_univ x 0 (fun _ : Fin 1 => t0) ht0 hsingle
  have hmap := contBridgeLaw_one_eq (x := x) (s := t0) ht0
  have hg : Measurable (fun y : ℝ => fun _ : Fin 1 => y) := by fun_prop
  rw [hmap, Measure.map_apply hg MeasurableSet.univ] at huniv
  have hpre : (fun y : ℝ => fun _ : Fin 1 => y) ⁻¹' (Set.univ : Set (Fin 1 → ℝ)) = Set.univ := by
    ext y
    simp
  rw [hpre, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  dsimp [contBridgeStartLaw]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact huniv

/-- The transition parameters of the continuum bridge along the time sequence `t`. -/
def contBridgeRho (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(t (n + 1) - t n))

lemma contBridgeRho_sq_lt_one {t : ℕ → ℝ} (ht : StrictMono t) :
    ∀ n, (contBridgeRho t n) ^ 2 < 1 := by
  intro n
  exact exp_neg_sq_lt_one (sub_pos.mpr (ht (Nat.lt_succ_self n)))

/-- One continuum bridge step along the sequence `t`. -/
def contBridgeStep (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, ℝ) ℝ :=
  mehlerStep (contBridgeRho t) (contBridgeRho_sq_lt_one ht) n

instance contBridgeStep_isMarkov (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) :
    IsMarkovKernel (contBridgeStep t ht n) := by
  dsimp [contBridgeStep]
  infer_instance

/-- The countable-time continuum bridge measure on `ℕ → ℝ`, started at `x`. -/
def contBridgeSeqMeasure (x : ℝ) (t : ℕ → ℝ) (ht0 : 0 < t 0)
    (ht : StrictMono t) : Measure (ℕ → ℝ) :=
  trajMeasure (X := fun _ : ℕ => ℝ) (contBridgeStartLaw x (t 0))
    (contBridgeStep t ht)

/-- The countable-time bridge is a probability measure. -/
instance contBridgeSeqMeasure_isProbability (x : ℝ) (t : ℕ → ℝ) (ht0 : 0 < t 0)
    (ht : StrictMono t) : IsProbabilityMeasure (contBridgeSeqMeasure x t ht0 ht) := by
  haveI := contBridgeStartLaw_isProbability x ht0
  dsimp [contBridgeSeqMeasure, contBridgeStep]
  infer_instance

/-- The Markov step identity for the countable-time bridge. -/
lemma contBridgeSeqMeasure_step (x : ℝ) {t : ℕ → ℝ} (ht0 : 0 < t 0)
    (ht : StrictMono t) (n : ℕ) :
    (contBridgeSeqMeasure x t ht0 ht).map (fun ω => (frestrictLe n ω, ω (n + 1))) =
      ((contBridgeSeqMeasure x t ht0 ht).map (frestrictLe n)) ⊗ₘ
        (contBridgeStep t ht n) := by
  haveI := contBridgeStartLaw_isProbability x ht0
  simpa only [contBridgeSeqMeasure, contBridgeStep] using
    (map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => ℝ) (μ₀ := contBridgeStartLaw x (t 0))
      (κ := mehlerStep (contBridgeRho t) (contBridgeRho_sq_lt_one ht)) (a := n)).symm

/-- Splitting off the last coordinate of a finite-time continuum bridge law. -/
lemma contBridgeLaw_split_last (x : ℝ) {N : ℕ} (t : ℕ → ℝ)
    (ht0 : 0 < t 0) (ht : StrictMono t) :
    Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
        (Fin.last (N + 1)))
      (contBridgeLaw x (fun j : Fin (N + 2) => t j.val)) =
    (volume.prod (contBridgeLaw x (fun j : Fin (N + 1) => t j.val))).withDensity
      (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel (contBridgeRho t N)
          (p.2 (Fin.last N)) p.1)) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
    (Fin.last (N + 1))
  let tpre : Fin (N + 1) → ℝ := fun j => t j.val
  let tall : Fin (N + 2) → ℝ := fun j => t j.val
  let δ : ℝ := t (N + 1) - t N
  have hδ : 0 < δ := sub_pos.mpr (ht (Nat.lt_succ_self N))
  have htpre0 : 0 < tpre 0 := ht0
  have htpremono : StrictMono tpre := by
    intro i j hij
    exact ht (by simpa using hij)
  have htime : Fin.snoc tpre (tpre (Fin.last N) + δ) = tall := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [tall, tpre, δ]
    · intro k
      simp [tpre, tall]
  haveI : IsProbabilityMeasure (contBridgeLaw x tpre) :=
    contBridgeLaw_isProbability x htpre0 htpremono
  let Kold : (Fin (N + 1) → ℝ) × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (mehlerHeatKernel δ (p.1 (Fin.last N)) p.2)
  have hKold_meas : Measurable Kold := by
    have hmap : Continuous (fun p : (Fin (N + 1) → ℝ) × ℝ =>
        (p.1 (Fin.last N), p.2)) :=
      ((continuous_apply (Fin.last N)).comp continuous_fst).prodMk continuous_snd
    have hc : Continuous (fun p : (Fin (N + 1) → ℝ) × ℝ =>
        mehlerHeatKernel δ (p.1 (Fin.last N)) p.2) :=
      (continuous_mehlerHeatKernel_pair hδ).comp hmap
    exact hc.measurable.ennreal_ofReal
  have happend := contBridgeLaw_append x tpre δ htpre0 htpremono hδ
  rw [htime] at happend
  have hswap := map_swap_withDensity_prod (μ := (volume : Measure ℝ))
    (ν := contBridgeLaw x tpre) (f := Kold) hKold_meas
  have hfin : (⇑(finSnocEquiv (N + 1))) = e.symm ∘ Prod.swap := by
    funext p
    ext i
    simp [finSnocEquiv_apply, e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
  have hcomp : e ∘ (finSnocEquiv (N + 1)) = Prod.swap := by
    rw [hfin]
    funext p
    simp
  have hKswap_eq : (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel (contBridgeRho t N) (p.2 (Fin.last N)) p.1)) =
      fun p => Kold p.swap := by
    funext p
    dsimp [Kold, contBridgeRho, mehlerHeatKernel, δ]
  calc
    Measure.map e (contBridgeLaw x tall)
        = Measure.map e (Measure.map (finSnocEquiv (N + 1))
            (((contBridgeLaw x tpre).prod (volume : Measure ℝ)).withDensity Kold)) := by
              dsimp [Kold]
              rw [happend]
    _ = Measure.map (e ∘ (finSnocEquiv (N + 1)))
          (((contBridgeLaw x tpre).prod (volume : Measure ℝ)).withDensity Kold) := by
              rw [Measure.map_map e.measurable (finSnocEquiv (N + 1)).measurable]
    _ = Measure.map Prod.swap
          (((contBridgeLaw x tpre).prod (volume : Measure ℝ)).withDensity Kold) := by
              rw [hcomp]
    _ = (volume.prod (contBridgeLaw x tpre)).withDensity (fun p => Kold p.swap) := hswap
    _ = (volume.prod (contBridgeLaw x tpre)).withDensity
          (fun p : ℝ × (Fin (N + 1) → ℝ) =>
            ENNReal.ofReal (mehlerKernel (contBridgeRho t N)
              (p.2 (Fin.last N)) p.1)) := by
              rw [hKswap_eq]

/-- **Finite marginals of the countable-time continuum bridge.**  The first `n + 1`
    coordinates have the finite-time continuum bridge law at the times `t 0, ..., t n`. -/
theorem contBridgeSeqMeasure_firstFin (x : ℝ) {t : ℕ → ℝ} (ht0 : 0 < t 0)
    (ht : StrictMono t) (n : ℕ) :
    (contBridgeSeqMeasure x t ht0 ht).map (firstFin n) =
      contBridgeLaw x (fun j : Fin (n + 1) => t j.val) := by
  classical
  haveI := contBridgeStartLaw_isProbability x ht0
  induction n with
  | zero =>
      let P := contBridgeSeqMeasure x t ht0 ht
      let μ0 := contBridgeStartLaw x (t 0)
      have heval : P.map (fun ω : ℕ → ℝ => ω 0) = μ0 := by
        dsimp [P, contBridgeSeqMeasure]
        exact trajMeasure_eval_zero (μ₀ := μ0) (κ' := contBridgeStep t ht)
      have hfirst : firstFin 0 =
          (fun y : ℝ => fun _ : Fin 1 => y) ∘ (fun ω : ℕ → ℝ => ω 0) := by
        funext ω j
        fin_cases j
        rfl
      rw [hfirst, ← Measure.map_map (by fun_prop) (by fun_prop), heval]
      have htime : (fun j : Fin (0 + 1) => t j.val) = fun _ : Fin 1 => t 0 := by
        funext j
        fin_cases j
        rfl
      rw [htime]
      simpa [μ0, contBridgeStartLaw] using
        (contBridgeLaw_one_eq (x := x) (s := t 0) ht0).symm
  | succ N ih =>
      let P := contBridgeSeqMeasure x t ht0 ht
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
        (Fin.last (N + 1)) with he
      have he_comp : ∀ ω : ℕ → ℝ, e (firstFin (N + 1) ω) =
          (ω (N + 1), firstFin N ω) := by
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
      have hstep := contBridgeSeqMeasure_step x ht0 ht N
      rw [hstep] at h2
      have hhist : P.map (frestrictLe N) =
          Measure.map (histEquiv N) (P.map (firstFin N)) := by
        have hfun : (frestrictLe N : (ℕ → ℝ) → (Finset.Iic N → ℝ)) =
            (histEquiv N) ∘ firstFin N := by
          funext ω
          exact frestrictLe_eq_histEquiv N ω
        rw [hfun, ← Measure.map_map (histEquiv N).measurable (measurable_firstFin N)]
      rw [hhist, ih] at h2
      haveI : IsProbabilityMeasure (contBridgeLaw x (fun j : Fin (N + 1) => t j.val)) :=
        contBridgeLaw_isProbability x ht0 (by
          intro i j hij
          exact ht (by simpa using hij))
      have hswap := map_swap_compProd_mehlerStep (contBridgeRho t)
        (contBridgeRho_sq_lt_one ht)
        (ν := contBridgeLaw x (fun j : Fin (N + 1) => t j.val))
      dsimp [contBridgeStep] at h2
      rw [hswap] at h2
      have hsplit := contBridgeLaw_split_last x (N := N) t ht0 ht
      have hgoal_e : Measure.map e (P.map (firstFin (N + 1))) =
          Measure.map e (contBridgeLaw x (fun j : Fin (N + 2) => t j.val)) := by
        rw [h1, h2, hsplit]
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
        hinj (contBridgeLaw x (fun j : Fin (N + 2) => t j.val))] at hfinal
      exact hfinal

/-- **Arbitrary finite-coordinate marginals of the countable-time bridge.**  Selecting any
    strictly increasing tuple of indices gives the continuum bridge law at those times. -/
theorem contBridgeSeqMeasure_coord (x : ℝ) {t : ℕ → ℝ} (ht0 : 0 < t 0)
    (ht : StrictMono t) {r : ℕ} (idx : Fin (r + 1) → ℕ)
    (hmono : StrictMono idx) :
    (contBridgeSeqMeasure x t ht0 ht).map
      (fun ω : ℕ → ℝ => fun i : Fin (r + 1) => ω (idx i)) =
    contBridgeLaw x (fun i : Fin (r + 1) => t (idx i)) := by
  classical
  let N : ℕ := idx (Fin.last r)
  have hle : ∀ i : Fin (r + 1), idx i ≤ N := by
    intro i
    exact hmono.monotone (Fin.le_last i)
  let f : Fin (r + 1) → Fin (N + 1) := fun i =>
    ⟨idx i, Nat.lt_succ_of_le (hle i)⟩
  have hf : StrictMono f := by
    intro i j hij
    exact hmono hij
  let s : Fin (N + 1) → ℝ := fun j => t j.val
  have hs0 : 0 < s 0 := ht0
  have hsmono : StrictMono s := by
    intro i j hij
    exact ht (by simpa [s] using hij)
  let h : (Fin (N + 1) → ℝ) → (Fin (r + 1) → ℝ) :=
    fun y i => y (f i)
  have hh : Measurable h :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (f i))
  have hcomp : (fun ω : ℕ → ℝ => fun i : Fin (r + 1) => ω (idx i)) =
      h ∘ firstFin N := by
    funext ω i
    simp [h, f, firstFin]
  rw [hcomp, ← Measure.map_map hh (measurable_firstFin N),
    contBridgeSeqMeasure_firstFin x ht0 ht N]
  simpa [s, f, h] using contBridgeLaw_marginal_embed x r s hs0 hsmono f hf

end BookProof.PathMeasureContinuum
