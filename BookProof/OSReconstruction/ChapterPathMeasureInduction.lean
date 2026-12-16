import Mathlib
import BookProof.OSReconstruction.ChapterFinitePathMeasure
import BookProof.ReflectionPositivity.ChapterMehlerTransitionDensity
import BookProof.OSReconstruction.ChapterTwoSlicePathMeasure

/-!
# Chapter PathMeasureInduction — the Tonelli induction for the finite path measure

Uses `pathBase_split` and `pathDensity_last` to prove by induction that the `N`-slice path
measure of `ChapterFinitePathMeasure` has total mass one: the integral over the path base is
mapped to `volume.prod (pathBase x N)`, Tonelli integrates the final kernel in the final
configuration (value one), and the induction hypothesis handles the retained path.

This completes the normalization half of H3's finite-slice path measure.  The interacting
Strang weight and the `N → ∞` transfer remain open.  Axioms are `propext`,
`Classical.choice`, `Quot.sound` only.
-/

set_option maxHeartbeats 800000

noncomputable section

namespace BookProof.PathMeasureInduction

open MeasureTheory Filter Topology
open BookProof.FinitePathMeasure
open BookProof.MehlerTransitionDensity
open BookProof.TwoSlicePathMeasure

/-- The density under the inverse last-coordinate splitting. -/
theorem density_symm_last {N : ℕ} (ρ : Fin (N + 1) → ℝ)
    (p : ℝ × (Fin (N + 1) → ℝ)) :
    pathDensity ρ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
      (Fin.last (N + 1))).symm p) =
      pathDensity (fun j : Fin N => ρ j.castSucc) p.2 *
        ENNReal.ofReal (mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1) := by
  rw [pathDensity_last]
  congr 2
  · funext j
    simp
  · simp

/-- Normalization of the path measure, by induction on the slice count. -/
theorem pathMeasure_univ : ∀ (N : ℕ) (ρ : Fin N → ℝ), (∀ i, (ρ i) ^ 2 < 1) → ∀ x : ℝ,
    pathMeasure x ρ Set.univ = 1 := by
  intro N
  induction N with
  | zero =>
      intro ρ hρ x
      exact pathMeasure_zero x
  | succ N ih =>
      intro ρ hρ x
      dsimp [pathMeasure]
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
        (Fin.last (N + 1)))
      let f : ℝ × (Fin (N + 1) → ℝ) → ENNReal := fun p => pathDensity ρ (e.symm p)
      have hf : Measurable f := by
        dsimp [f]
        exact (pathDensity_measurable ρ hρ).comp e.symm.measurable
      have hsplit := pathBase_split x N
      calc
        (∫⁻ z : Fin (N + 2) → ℝ, pathDensity ρ z ∂pathBase x (N + 1)) =
            ∫⁻ p : ℝ × (Fin (N + 1) → ℝ), f p ∂(volume.prod (pathBase x N)) := by
          symm
          rw [← hsplit]
          rw [lintegral_map hf e.measurable]
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall (fun a => by simp [f])
        _ = 1 := by
          change (∫⁻ p : ℝ × (Fin (N + 1) → ℝ), pathDensity ρ (e.symm p)
            ∂(volume.prod (pathBase x N))) = 1
          conv_lhs =>
            enter [2, p]
            rw [density_symm_last]
          have htail_all : ∀ i : Fin N, (ρ i.castSucc) ^ 2 < 1 := by
            intro i
            exact hρ (i.castSucc)
          rw [lintegral_prod_symm]
          · simp_rw [mul_comm]
            have hinner : ∀ rest : Fin (N + 1) → ℝ,
                (∫⁻ y : ℝ, ENNReal.ofReal (mehlerKernel (ρ (Fin.last N))
                    (rest (Fin.last N)) y) *
                  pathDensity (fun j : Fin N => ρ j.castSucc) rest ∂volume) =
                pathDensity (fun j : Fin N => ρ j.castSucc) rest := by
              intro rest
              have hpd_ne : pathDensity (fun j : Fin N => ρ j.castSucc) rest ≠ ⊤ := by
                apply ENNReal.prod_ne_top
                intro j hj
                exact ENNReal.ofReal_ne_top
              rw [lintegral_mul_const' _ _ hpd_ne]
              rw [mehlerKernel_lintegral (hρ (Fin.last N)) (rest (Fin.last N))]
              simp
            simp_rw [hinner]
            have htail : ∀ i : Fin N, (ρ i.castSucc) ^ 2 < 1 := by
              intro i
              exact hρ (i.castSucc)
            have hi := ih (fun i : Fin N => ρ i.castSucc) htail x
            dsimp [pathMeasure] at hi
            rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hi
            exact hi
          · have htail_meas : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
                pathDensity (fun j : Fin N => ρ j.castSucc) p.2) :=
              (pathDensity_measurable (fun j : Fin N => ρ j.castSucc) htail_all).comp
                measurable_snd
            have hk_meas : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
                ENNReal.ofReal (mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1)) := by
              have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
                  mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1) := by
                unfold mehlerKernel
                fun_prop
              exact hc.measurable.ennreal_ofReal
            exact (htail_meas.mul hk_meas).aemeasurable

/-- Splitting the finite path measure at its last coordinate: pushing through
`MeasurableEquiv.piFinSuccAbove` at the last coordinate writes it as the product of Lebesgue
measure on the last coordinate and the smaller path measure, weighted by the final Mehler
kernel density. -/
theorem pathMeasure_split_last {N : ℕ} (ρ : Fin (N + 1) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
        (Fin.last (N + 1))) (pathMeasure x ρ) =
      (volume.prod (pathMeasure x (fun j : Fin N => ρ j.castSucc))).withDensity
        (fun p : ℝ × (Fin (N + 1) → ℝ) =>
          ENNReal.ofReal (mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1)) := by
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
    (Fin.last (N + 1)) with he
  set ρ' : Fin N → ℝ := fun j => ρ j.castSucc with hρ'e
  set K : ℝ × (Fin (N + 1) → ℝ) → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1) with hKe
  have hK_meas : Measurable K := by
    have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1) := by
      unfold mehlerKernel
      fun_prop
    simpa [hKe] using hc.measurable.ennreal_ofReal
  have hρ' : ∀ i : Fin N, (ρ' i) ^ 2 < 1 := fun i => hρ i.castSucc
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ hs]
  simp only [pathMeasure]
  have hLHS : ((pathBase x (N + 1)).withDensity (pathDensity ρ)) (e ⁻¹' s) =
      ∫⁻ p in s, pathDensity ρ (e.symm p) ∂(Measure.map e (pathBase x (N + 1))) := by
    rw [withDensity_apply _ (hs.preimage e.measurable)]
    rw [← lintegral_indicator (hs.preimage e.measurable)]
    rw [← lintegral_indicator hs]
    have hmap := lintegral_map (μ := pathBase x (N + 1))
      (f := s.indicator (fun p : ℝ × (Fin (N + 1) → ℝ) => pathDensity ρ (e.symm p)))
      (((pathDensity_measurable ρ hρ).comp e.symm.measurable).indicator hs) e.measurable
    rw [hmap]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ e ⁻¹' s
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show e z ∈ s from hz)]
      rw [e.symm_apply_apply]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show e z ∉ s from hz)]
  rw [hLHS, pathBase_split]
  have hdens : ∀ p : ℝ × (Fin (N + 1) → ℝ), pathDensity ρ (e.symm p) =
      pathDensity ρ' p.2 * K p := by
    intro p
    have := density_symm_last ρ p
    simpa [hρ'e, hKe, e] using this
  simp_rw [hdens]
  rw [prod_withDensity_right (pathDensity_measurable ρ' hρ')]
  rw [← lintegral_indicator hs, ← lintegral_indicator hs]
  have hg : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) => pathDensity ρ' p.2) :=
    (pathDensity_measurable ρ' hρ').comp measurable_snd
  rw [lintegral_withDensity_eq_lintegral_mul _ hg (hK_meas.indicator hs)]
  apply lintegral_congr
  intro p
  rw [Pi.mul_apply]
  by_cases hp : p ∈ s
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]

end BookProof.PathMeasureInduction
