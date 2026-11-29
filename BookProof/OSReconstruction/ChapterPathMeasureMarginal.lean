import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureInduction

/-!
# Chapter PathMeasureMarginal — H3's projective consistency at the last slice

The finite path measures `pathMeasure x ρ` of `ChapterFinitePathMeasure` form a projective
family: marginalizing away the final time slice recovers the path measure with the final
transition kernel removed.  This is the consistency input for an Ionescu–Tulcea / Kolmogorov
extension of the Mehler path measures to continuous time, and completes the structure half of
H3's `N → ∞` limit.  No continuum limit or interacting measure is claimed here.

The proof splits the path at its last coordinate via `MeasurableEquiv.piFinSuccAbove`, rewrites
the set integral as a pushforward integral (`lintegral_map`), applies Tonelli and the kernel
normalization `mehlerKernel_lintegral`, then identifies the remaining density integral with the
smaller path measure.
-/

set_option maxHeartbeats 1200000

noncomputable section

namespace BookProof.PathMeasureMarginal

open MeasureTheory Filter Topology
open BookProof.FinitePathMeasure
open BookProof.PathMeasureInduction
open BookProof.TwoSlicePathMeasure
open BookProof.MehlerTransitionDensity

/-- The projection dropping the last time slice. -/
def dropLast {N : ℕ} (z : Fin (N + 2) → ℝ) : Fin (N + 1) → ℝ := fun i => z i.castSucc

/-- Measurability of the last-slice projection. -/
theorem measurable_dropLast {N : ℕ} : Measurable (@dropLast N) := by
  exact measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)

/-- The projection is the second component of the last-coordinate splitting. -/
theorem dropLast_eq_snd {N : ℕ} :
    dropLast = fun z : Fin (N + 2) → ℝ =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1)) z).2 := by
  funext z i
  simp [dropLast, MeasurableEquiv.piFinSuccAbove, Fin.init]

/-- Marginalizing away the last time slice of the path measure gives the smaller path measure. -/
theorem pathMeasure_marginal {N : ℕ} (ρ : Fin (N + 1) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    Measure.map (@dropLast N) (pathMeasure x ρ) =
      pathMeasure x (fun j : Fin N => ρ j.castSucc) := by
  ext s hs
  rw [Measure.map_apply measurable_dropLast hs]
  dsimp [pathMeasure]
  rw [withDensity_apply _ (measurable_dropLast hs)]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))
  let ρ' : Fin N → ℝ := fun j => ρ j.castSucc
  have hpre : dropLast ⁻¹' s = e ⁻¹' (Set.univ ×ˢ s) := by
    rw [dropLast_eq_snd]
    ext z
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [hpre]
  have hpre_meas : MeasurableSet (e ⁻¹' (Set.univ ×ˢ s)) :=
    (MeasurableSet.univ.prod hs).preimage e.measurable
  have hmap :
      (∫⁻ z in e ⁻¹' (Set.univ ×ˢ s), pathDensity ρ z ∂pathBase x (N + 1)) =
        ∫⁻ p, (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) p
          ∂(Measure.map e (pathBase x (N + 1))) := by
    rw [← lintegral_indicator hpre_meas (pathDensity ρ)]
    rw [lintegral_map]
    · apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change (e ⁻¹' (Set.univ ×ˢ s)).indicator (pathDensity ρ) z =
          (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) (e z)
        by_cases hz : z ∈ e ⁻¹' (Set.univ ×ˢ s)
        · rw [Set.indicator_of_mem hz]
          have hez : e z ∈ Set.univ ×ˢ s := hz
          rw [Set.indicator_of_mem hez]
          simp
        · rw [Set.indicator_of_notMem hz]
          have hez : e z ∉ Set.univ ×ˢ s := hz
          rw [Set.indicator_of_notMem hez])
    · exact ((pathDensity_measurable ρ hρ).comp e.symm.measurable).indicator
        (MeasurableSet.univ.prod hs)
    · exact e.measurable
  rw [hmap, pathBase_split]
  have hf_meas : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
      (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) p) :=
    ((pathDensity_measurable ρ hρ).comp e.symm.measurable).indicator
      (MeasurableSet.univ.prod hs)
  rw [lintegral_prod_symm (f := fun p : ℝ × (Fin (N + 1) → ℝ) =>
      (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) p) hf_meas.aemeasurable]
  change (∫⁻ y : Fin (N + 1) → ℝ,
      (∫⁻ t : ℝ, (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) (t, y) ∂volume)
      ∂pathBase x N) = _
  have hinner : ∀ y : Fin (N + 1) → ℝ,
      (∫⁻ t : ℝ, (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) (t, y) ∂volume) =
        s.indicator (pathDensity ρ') y := by
    intro y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      have hf_eq : (fun t : ℝ =>
          (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) (t, y)) =
          fun t : ℝ => pathDensity ρ (e.symm (t, y)) := by
        funext t
        rw [Set.indicator_of_mem (show (t, y) ∈ Set.univ ×ˢ s by simp [hy])]
      rw [hf_eq]
      rw [show (fun t : ℝ => pathDensity ρ (e.symm (t, y))) =
          (fun t : ℝ => pathDensity ρ' y *
            ENNReal.ofReal (mehlerKernel (ρ (Fin.last N)) (y (Fin.last N)) t)) by
        funext t
        exact density_symm_last ρ (t, y)]
      have hpd_ne : pathDensity ρ' y ≠ ⊤ := by
        apply ENNReal.prod_ne_top
        intro j hj
        exact ENNReal.ofReal_ne_top
      simp_rw [mul_comm]
      rw [lintegral_mul_const' _ _ hpd_ne]
      rw [mehlerKernel_lintegral (hρ (Fin.last N)) (y (Fin.last N))]
      simp
    · rw [Set.indicator_of_notMem hy]
      have hf_eq : (fun t : ℝ =>
          (Set.univ ×ˢ s).indicator (fun p => pathDensity ρ (e.symm p)) (t, y)) =
          fun _ : ℝ => 0 := by
        funext t
        rw [Set.indicator_of_notMem (show (t, y) ∉ Set.univ ×ˢ s by simp [hy])]
      rw [hf_eq]
      simp
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  dsimp [pathMeasure, ρ']
  rw [withDensity_apply _ hs]

/-- The marginal at the first time slice is the starting Dirac mass.  Together with
    `pathMeasure_marginal` at the last slice, this pins both ends of the projective family:
    all finite-slice path measures start at `x`, and marginalizing the final time removes its
    transition kernel. -/
theorem pathMeasure_eval_zero (x : ℝ) {N : ℕ} (ρ : Fin N → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) :
    (pathMeasure x ρ).map (fun z => z 0) = Measure.dirac x := by
  classical
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  dsimp [pathMeasure]
  change ((pathBase x N).withDensity (pathDensity ρ)) {z : Fin (N + 1) → ℝ | z 0 ∈ s} = _
  have hpre : MeasurableSet {z : Fin (N + 1) → ℝ | z 0 ∈ s} :=
    hs.preimage (by fun_prop)
  rw [withDensity_apply _ hpre]
  letI : ∀ i : Fin (N + 1), SigmaFinite (if i = 0 then Measure.dirac x else volume) := by
    intro i
    by_cases hi : i = 0 <;> simp [hi] <;> infer_instance
  have hae0 : ∀ᵐ z : Fin (N + 1) → ℝ ∂pathBase x N, z 0 = x := by
    dsimp [pathBase]
    have hdirac : (fun z : ℝ => z) =ᵐ[Measure.dirac x] (fun _ : ℝ => x) := by
      rw [ae_dirac_eq]
      change ∀ᶠ z : ℝ in pure x, z = x
      rw [Filter.eventually_pure]
    have h : ∀ i : Fin (N + 1), (fun z : ℝ => z) =ᵐ[(if i = 0 then Measure.dirac x else volume)]
        (if i = 0 then (fun _ : ℝ => x) else (fun z : ℝ => z)) := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simpa using hdirac
      · simp [hi]
    have hae := MeasureTheory.Measure.ae_eq_pi h
    filter_upwards [hae] with z hz
    exact congrFun hz 0
  have hmass : (∫⁻ z : Fin (N + 1) → ℝ, pathDensity ρ z ∂pathBase x N) = 1 := by
    have h := pathMeasure_univ N ρ hρ x
    dsimp [pathMeasure] at h
    rw [withDensity_apply _ MeasurableSet.univ] at h
    simpa using h
  by_cases hxs : x ∈ s
  · have haeS : ∀ᵐ z : Fin (N + 1) → ℝ ∂pathBase x N, z 0 ∈ s := by
      filter_upwards [hae0] with z hz
      simpa [hz] using hxs
    have hind : {z : Fin (N + 1) → ℝ | z 0 ∈ s}.indicator (pathDensity ρ)
        =ᵐ[pathBase x N] pathDensity ρ := by
      filter_upwards [haeS] with z hz
      change (if z ∈ {z : Fin (N + 1) → ℝ | z 0 ∈ s} then pathDensity ρ z else 0) =
        pathDensity ρ z
      simp [hz]
    rw [← lintegral_indicator hpre (pathDensity ρ)]
    rw [lintegral_congr_ae hind]
    rw [hmass]
    rw [Measure.dirac_apply' x hs]
    simp [hxs]
  · have haeS : ∀ᵐ z : Fin (N + 1) → ℝ ∂pathBase x N, z 0 ∉ s := by
      filter_upwards [hae0] with z hz
      simpa [hz] using hxs
    have hind : {z : Fin (N + 1) → ℝ | z 0 ∈ s}.indicator (pathDensity ρ)
        =ᵐ[pathBase x N] 0 := by
      filter_upwards [haeS] with z hz
      change (if z ∈ {z : Fin (N + 1) → ℝ | z 0 ∈ s} then pathDensity ρ z else 0) = 0
      simp [hz]
    rw [← lintegral_indicator hpre (pathDensity ρ)]
    rw [lintegral_congr_ae hind]
    rw [Measure.dirac_apply' x hs]
    simp [hxs]

/-- Marginalizing away the last two time slices gives the path measure with both final
    transition kernels removed.  This is the two-step instance of projectivity, obtained by
    composing `pathMeasure_marginal` with itself. -/
theorem pathMeasure_marginal_two {N : ℕ} (ρ : Fin (N + 2) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (pathMeasure x ρ).map (fun z : Fin (N + 3) → ℝ =>
      fun i : Fin (N + 1) => z i.castSucc.castSucc) =
      pathMeasure x (fun j : Fin N => ρ j.castSucc.castSucc) := by
  have hfun : (fun z : Fin (N + 3) → ℝ => fun i : Fin (N + 1) =>
      z i.castSucc.castSucc) =
      (fun z => dropLast (N := N) (dropLast (N := N + 1) z)) := by
    funext z i
    rfl
  rw [hfun]
  change Measure.map (dropLast (N := N) ∘ dropLast (N := N + 1)) (pathMeasure x ρ) = _
  rw [← Measure.map_map (measurable_dropLast (N := N)) (measurable_dropLast (N := N + 1))]
  rw [pathMeasure_marginal (hρ := hρ)]
  rw [pathMeasure_marginal (hρ := fun i => hρ i.castSucc)]

/-- Dropping the last `d` time slices of a path: recursion on `d`, using `dropLast` at the
    appropriate index at each step. -/
def dropLastIter {N : ℕ} : (d : ℕ) → (Fin (N + d + 1) → ℝ) → (Fin (N + 1) → ℝ)
  | 0, z => z
  | d + 1, z => dropLastIter (N := N) d (dropLast (N := N + d) z)

/-- The iterated drop is measurable, by induction on the number of dropped slices. -/
lemma measurable_dropLastIter {N : ℕ} (d : ℕ) : Measurable (dropLastIter (N := N) d) := by
  induction d with
  | zero =>
      simpa [dropLastIter] using
        (measurable_id : Measurable (fun z : Fin (N + 1) → ℝ => z))
  | succ d ih =>
      change Measurable (fun z => dropLastIter (N := N) d (dropLast (N := N + d) z))
      exact ih.comp (measurable_dropLast (N := N + d))

/-- Iterated last-slice dropping preserves every retained coordinate. -/
lemma dropLastIter_apply {N d : ℕ} (z : Fin (N + d + 1) → ℝ) (j : Fin (N + 1)) :
    dropLastIter (N := N) d z j =
      z (Fin.castLE (by omega : N + 1 ≤ N + d + 1) j) := by
  induction d with
  | zero =>
      simp [dropLastIter]
  | succ d ih =>
      change dropLastIter (N := N) d (dropLast (N := N + d) z) j =
        z (Fin.castLE (by omega : N + 1 ≤ N + (d + 1) + 1) j)
      rw [ih]
      simp [dropLast]

/-- General projectivity: marginalizing away the last `d` time slices removes the last `d`
    Mehler kernels.  This is the `N`-step version of `pathMeasure_marginal` and
    `pathMeasure_marginal_two`, obtained by induction with `Measure.map_map`. -/
theorem pathMeasure_marginal_iter {N d : ℕ} (ρ : Fin (N + d) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (pathMeasure x ρ).map (dropLastIter (N := N) d) =
      pathMeasure x (fun j : Fin N => ρ (Fin.castLE (by omega : N ≤ N + d) j)) := by
  induction d with
  | zero =>
      change Measure.map id (pathMeasure x ρ) = _
      rw [Measure.map_id]
      congr 1
  | succ d ih =>
      change Measure.map (dropLastIter (N := N) d ∘ dropLast (N := N + d)) (pathMeasure x ρ) = _
      rw [← Measure.map_map (measurable_dropLastIter (N := N) d)
        (measurable_dropLast (N := N + d))]
      rw [pathMeasure_marginal (hρ := hρ)]
      have hρ' : ∀ i : Fin (N + d), (ρ i.castSucc) ^ 2 < 1 := fun i => hρ i.castSucc
      have hid := ih (ρ := fun i : Fin (N + d) => ρ i.castSucc) hρ'
      simpa using hid

/-! ## The first two coordinates at arbitrary horizon

Dropping the last `M` slices of a path with `M + 1` transitions leaves the first two coordinates.
Together with the one-step product identification, this gives the marginal of any finite path
measure on its first pair of coordinates as the Dirac start times the first Mehler kernel. -/

/-- Repeated last-slice dropping preserves coordinate `0`. -/
lemma dropLastIter_zero_apply {M : ℕ} (z : Fin (1 + M + 1) → ℝ) :
    dropLastIter (N := 1) M z 0 = z 0 := by
  induction M with
  | zero => rfl
  | succ M ih =>
      change dropLastIter (N := 1) M (dropLast (N := 1 + M) z) 0 = z 0
      rw [ih]
      rfl

/-- Repeated last-slice dropping preserves coordinate `1`. -/
lemma dropLastIter_one_apply {M : ℕ} (z : Fin (1 + M + 1) → ℝ) :
    dropLastIter (N := 1) M z 1 = z 1 := by
  induction M with
  | zero => rfl
  | succ M ih =>
      change dropLastIter (N := 1) M (dropLast (N := 1 + M) z) 1 = z 1
      rw [ih]
      dsimp [dropLast]
      congr 1
      apply Fin.ext
      simp

/-- The first two coordinates of any finite path measure are pinned at the start and have the
    first Mehler kernel density, independent of the later transitions. -/
theorem pathMeasure_first_pair {M : ℕ} (x : ℝ) (ρ : Fin (1 + M) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) :
    (pathMeasure x ρ).map (fun z : Fin (1 + M + 1) → ℝ => (z 0, z 1)) =
      (Measure.dirac x).prod (volume.withDensity
        (fun y : ℝ => ENNReal.ofReal (mehlerKernel (ρ 0) x y))) := by
  classical
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hcomp : (fun z : Fin (1 + M + 1) → ℝ => (z 0, z 1)) =
      (fun z => e (dropLastIter (N := 1) M z)) := by
    funext z
    ext <;> simp [e, dropLastIter_zero_apply, dropLastIter_one_apply, MeasurableEquiv.piFinTwo]
  rw [hcomp]
  change Measure.map (e ∘ dropLastIter (N := 1) M) (pathMeasure x ρ) = _
  rw [← Measure.map_map e.measurable (measurable_dropLastIter (N := 1) M)]
  have hm := pathMeasure_marginal_iter (N := 1) (d := M) ρ hρ x
  rw [hm]
  have hr : (fun j : Fin 1 => ρ (Fin.castLE (by omega : 1 ≤ 1 + M) j)) =
      (fun _ : Fin 1 => ρ 0) := by
    funext j
    congr 1
    apply Fin.ext
    simp
  rw [hr]
  have hσ : ∀ i : Fin 1, ((fun _ : Fin 1 => ρ 0) i) ^ 2 < 1 := by
    intro i
    exact hρ 0
  simpa using (pathMeasure_one_eq_prod x (fun _ : Fin 1 => ρ 0) hσ)

end BookProof.PathMeasureMarginal
