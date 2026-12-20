import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureInduction
import BookProof.ReflectionPositivity.ChapterMehlerKernelSemigroup

/-!
# Chapter PathMeasureMarginal — H3's projective consistency at the last slice

The finite path measures `pathMeasure x ρ` of `ChapterFinitePathMeasure` form a projective
family: marginalizing away the final time slice recovers the path measure with the final
transition kernel removed.  This is the consistency input for an Ionescu–Tulcea / Kolmogorov
extension of the Mehler path measures to continuous time, and completes the structure half of
H3's `N → ∞` limit.  The endpoint marginal is also identified: for an arbitrary schedule
`ρ : Fin (N + 1) → ℝ`, `pathMeasure_last_schedule` proves that the final slice has the closed
Mehler density at parameter `∏ i, ρ i`.  `pathMeasure_last_const` is its constant-schedule
case, and `pathMeasure_last_exp_schedule` with `ρ = exp(−T/(N+1))` gives the exact
continuous-time kernel at parameter `exp(−T)`.  No interacting measure is claimed here.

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
open BookProof.MehlerKernelSemigroup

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

lemma integrable_mehlerKernel_mul {ρ σ x y : ℝ}
    (hρ : ρ ^ 2 < 1) (hσ : σ ^ 2 < 1) :
    Integrable (fun z : ℝ => mehlerKernel ρ x z * mehlerKernel σ z y) volume := by
  have ha : 0 < 1 - ρ ^ 2 := by linarith
  have hb : 0 < 1 - σ ^ 2 := by linarith
  let a : ℝ := 1 - ρ ^ 2
  let b : ℝ := 1 - σ ^ 2
  let A : ℝ := 1 / a + σ ^ 2 / b
  let B : ℝ := ρ * x / a + σ * y / b
  let C : ℝ := ρ ^ 2 * x ^ 2 / a + y ^ 2 / b
  have ha0 : a ≠ 0 := by dsimp [a]; linarith
  have hb0 : b ≠ 0 := by dsimp [b]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hbap : 0 < b + a * σ ^ 2 := by
    have hpos : 0 < A * (a * b) := mul_pos hA (mul_pos ha hb)
    have heq : A * (a * b) = b + a * σ ^ 2 := by
      dsimp [A]
      field_simp [ha0, hb0]
    rwa [heq] at hpos
  have hbap0 : b + a * σ ^ 2 ≠ 0 := ne_of_gt hbap
  have hdecomp : ∀ z : ℝ,
      -(z - ρ * x) ^ 2 / a - (y - σ * z) ^ 2 / b =
        -A * (z - B / A) ^ 2 + (B ^ 2 / A - C) := by
    intro z
    dsimp [A, B, C]
    field_simp [ha0, hb0, hA0, hbap0]
    ring_nf
  have hexp : ∀ z : ℝ, Real.exp (-(z - ρ * x) ^ 2 / a) *
      Real.exp (-(y - σ * z) ^ 2 / b) =
        Real.exp (B ^ 2 / A - C) * Real.exp (-A * (z - B / A) ^ 2) := by
    intro z
    have hz := hdecomp z
    calc
      Real.exp (-(z - ρ * x) ^ 2 / a) * Real.exp (-(y - σ * z) ^ 2 / b)
          = Real.exp (-(z - ρ * x) ^ 2 / a + -(y - σ * z) ^ 2 / b) := by
              rw [Real.exp_add]
      _ = Real.exp (-(z - ρ * x) ^ 2 / a - (y - σ * z) ^ 2 / b) := by ring_nf
      _ = Real.exp (-A * (z - B / A) ^ 2 + (B ^ 2 / A - C)) := by rw [hz]
      _ = Real.exp (B ^ 2 / A - C) * Real.exp (-A * (z - B / A) ^ 2) := by
              rw [Real.exp_add]; ring_nf
  have hEq : (fun z : ℝ => mehlerKernel ρ x z * mehlerKernel σ z y) =
      fun z : ℝ => ((Real.sqrt (Real.pi * a))⁻¹ * (Real.sqrt (Real.pi * b))⁻¹ *
        Real.exp (B ^ 2 / A - C)) * Real.exp (-A * (z - B / A) ^ 2) := by
    funext z
    dsimp [mehlerKernel]
    change (Real.sqrt (Real.pi * a))⁻¹ * Real.exp (-(z - ρ * x) ^ 2 / a) *
        ((Real.sqrt (Real.pi * b))⁻¹ * Real.exp (-(y - σ * z) ^ 2 / b)) = _
    calc
      (Real.sqrt (Real.pi * a))⁻¹ * Real.exp (-(z - ρ * x) ^ 2 / a) *
          ((Real.sqrt (Real.pi * b))⁻¹ * Real.exp (-(y - σ * z) ^ 2 / b))
          = ((Real.sqrt (Real.pi * a))⁻¹ * (Real.sqrt (Real.pi * b))⁻¹) *
              (Real.exp (-(z - ρ * x) ^ 2 / a) *
                Real.exp (-(y - σ * z) ^ 2 / b)) := by ring
      _ = ((Real.sqrt (Real.pi * a))⁻¹ * (Real.sqrt (Real.pi * b))⁻¹) *
            (Real.exp (B ^ 2 / A - C) * Real.exp (-A * (z - B / A) ^ 2)) := by
            rw [hexp z]
      _ = ((Real.sqrt (Real.pi * a))⁻¹ * (Real.sqrt (Real.pi * b))⁻¹ *
            Real.exp (B ^ 2 / A - C)) * Real.exp (-A * (z - B / A) ^ 2) := by ring
  rw [hEq]
  have hbase : Integrable (fun z : ℝ => Real.exp (-A * (z - B / A) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hA).comp_sub_right (B / A)
  exact hbase.const_mul _

lemma lintegral_mehlerKernel_mul {ρ σ x y : ℝ} (hρ : ρ ^ 2 < 1) (hσ : σ ^ 2 < 1) :
    (∫⁻ z : ℝ, ENNReal.ofReal (mehlerKernel ρ x z * mehlerKernel σ z y) ∂volume) =
      ENNReal.ofReal (mehlerKernel (ρ * σ) x y) := by
  have hInt := integrable_mehlerKernel_mul (x := x) (y := y) hρ hσ
  have hnn : 0 ≤ᵐ[volume] fun z : ℝ => mehlerKernel ρ x z * mehlerKernel σ z y :=
    Filter.Eventually.of_forall fun z =>
      mul_nonneg (le_of_lt (mehlerKernel_pos hρ x z))
        (le_of_lt (mehlerKernel_pos hσ z y))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn]
  rw [mehlerKernel_integral_mul hρ hσ]

lemma lintegral_mehler_withDensity {ρ σ x y : ℝ} (hρ : ρ ^ 2 < 1) (hσ : σ ^ 2 < 1) :
    (∫⁻ t : ℝ, ENNReal.ofReal (mehlerKernel σ t y)
      ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal (mehlerKernel ρ x t)))) =
      ENNReal.ofReal (mehlerKernel (ρ * σ) x y) := by
  have hKmeas : Measurable (fun t : ℝ => ENNReal.ofReal (mehlerKernel ρ x t)) := by
    have hc : Continuous (fun t : ℝ => mehlerKernel ρ x t) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have hfmeas : Measurable (fun t : ℝ => ENNReal.ofReal (mehlerKernel σ t y)) := by
    have hc : Continuous (fun t : ℝ => mehlerKernel σ t y) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hKmeas hfmeas]
  change (∫⁻ t : ℝ, ENNReal.ofReal (mehlerKernel ρ x t) *
      ENNReal.ofReal (mehlerKernel σ t y) ∂volume) =
    ENNReal.ofReal (mehlerKernel (ρ * σ) x y)
  have hprod : (fun t : ℝ => ENNReal.ofReal (mehlerKernel ρ x t) *
      ENNReal.ofReal (mehlerKernel σ t y)) =
      fun t : ℝ => ENNReal.ofReal (mehlerKernel ρ x t * mehlerKernel σ t y) := by
    funext t
    rw [ENNReal.ofReal_mul (le_of_lt (mehlerKernel_pos hρ x t))]
  rw [hprod, lintegral_mehlerKernel_mul hρ hσ]

lemma endpoint_density_step {N : ℕ} (ν : Measure (Fin (N + 1) → ℝ)) [IsFiniteMeasure ν]
    {ρ : ℝ} :
    Measure.map Prod.fst
      ((volume.prod ν).withDensity (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1))) =
      volume.withDensity (fun y : ℝ =>
        ∫⁻ t : ℝ, ENNReal.ofReal (mehlerKernel ρ t y)
          ∂(ν.map (fun z : Fin (N + 1) → ℝ => z (Fin.last N)))) := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hset : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Fin (N + 1) → ℝ)) := by
    ext p
    simp
  rw [hset, withDensity_apply _ (hs.prod MeasurableSet.univ)]
  let K : ℝ × (Fin (N + 1) → ℝ) → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1)
  have hKmeas : Measurable K := by
    have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel ρ (p.2 (Fin.last N)) p.1) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have hinner : ∀ y : ℝ,
      (∫⁻ b : Fin (N + 1) → ℝ,
          ENNReal.ofReal (mehlerKernel ρ (b (Fin.last N)) y) ∂ν) =
        ∫⁻ t : ℝ, ENNReal.ofReal (mehlerKernel ρ t y)
          ∂(ν.map (fun z : Fin (N + 1) → ℝ => z (Fin.last N))) := by
    intro y
    have hfun_meas : Measurable (fun t : ℝ => ENNReal.ofReal (mehlerKernel ρ t y)) := by
      have hc : Continuous (fun t : ℝ => mehlerKernel ρ t y) := by
        unfold mehlerKernel
        fun_prop
      exact hc.measurable.ennreal_ofReal
    exact (MeasureTheory.lintegral_map hfun_meas (measurable_pi_apply (Fin.last N))).symm
  rw [show (∫⁻ p in s ×ˢ Set.univ, K p ∂(volume.prod ν)) =
      ∫⁻ y in s, ∫⁻ b : Fin (N + 1) → ℝ in Set.univ, K (y, b) ∂ν ∂volume from
    MeasureTheory.setLIntegral_prod (μ := volume) (ν := ν) (s := s) (t := Set.univ)
      K hKmeas.aemeasurable]
  simp_rw [setLIntegral_univ]
  change (∫⁻ y in s, (∫⁻ b : Fin (N + 1) → ℝ,
      ENNReal.ofReal (mehlerKernel ρ (b (Fin.last N)) y) ∂ν) ∂volume) = _
  simp_rw [hinner]
  rw [withDensity_apply _ hs]

/-- **Joint law of the old endpoint and the new endpoint after appending one transition.**
    An arbitrary finite endpoint law `ν` on paths is extended by one Mehler step.  The joint
    law of the last coordinate of `ν` and the new endpoint is the product of the endpoint law
    of `ν` with the appended kernel. -/
lemma joint_endpoint_step {N : ℕ} (ν : Measure (Fin (N + 1) → ℝ)) [IsFiniteMeasure ν]
    {ρ : ℝ} :
    Measure.map (fun p : ℝ × (Fin (N + 1) → ℝ) => (p.2 (Fin.last N), p.1))
      ((volume.prod ν).withDensity (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1))) =
      ((ν.map (fun z : Fin (N + 1) → ℝ => z (Fin.last N))).prod volume).withDensity
        (fun q : ℝ × ℝ => ENNReal.ofReal (mehlerKernel ρ q.1 q.2)) := by
  classical
  let g : ℝ × (Fin (N + 1) → ℝ) → ℝ × ℝ :=
    fun p => (p.2 (Fin.last N), p.1)
  have hg : Measurable g :=
    ((measurable_pi_apply (Fin.last N)).comp measurable_snd).prodMk measurable_fst
  let K : ℝ × (Fin (N + 1) → ℝ) → ENNReal :=
    fun p => ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1)
  have hK : Measurable K := by
    have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel ρ (p.2 (Fin.last N)) p.1) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  let G : ℝ × ℝ → ENNReal := fun q => ENNReal.ofReal (mehlerKernel ρ q.1 q.2)
  have hG : Measurable G := by
    have hc : Continuous (fun q : ℝ × ℝ => mehlerKernel ρ q.1 q.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hg hs) K]
  rw [lintegral_prod_symm (f := (g ⁻¹' s).indicator K)
    (hK.indicator (hg hs)).aemeasurable]
  let H : ℝ × ℝ → ENNReal := s.indicator G
  have hH : Measurable H := hG.indicator hs
  have hfun : ∀ b : Fin (N + 1) → ℝ,
      (∫⁻ y : ℝ, (g ⁻¹' s).indicator K (y, b) ∂volume) =
        ∫⁻ y : ℝ, H (b (Fin.last N), y) ∂volume := by
    intro b
    apply lintegral_congr
    intro y
    dsimp [g, K, H]
    by_cases hmem : (b (Fin.last N), y) ∈ s
    · have hpre : (y, b) ∈ g ⁻¹' s := hmem
      rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem]
    · have hpre : (y, b) ∉ g ⁻¹' s := hmem
      rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem]
  simp_rw [hfun]
  let h : ℝ → ENNReal := fun t => ∫⁻ y : ℝ, H (t, y) ∂volume
  have hh : Measurable h := hH.lintegral_prod_right'
  have hmap : (∫⁻ b : Fin (N + 1) → ℝ, h (b (Fin.last N)) ∂ν) =
      ∫⁻ t : ℝ, h t ∂(ν.map (fun z : Fin (N + 1) → ℝ => z (Fin.last N))) := by
    exact (MeasureTheory.lintegral_map hh (measurable_pi_apply (Fin.last N))).symm
  rw [hmap]
  rw [← lintegral_indicator hs G]
  rw [lintegral_prod H hH.aemeasurable]

/-- **Joint law of any tracked measurable state and the new endpoint after appending one
    transition.**  This generalizes `joint_endpoint_step` from the last coordinate to any
    measurable tracked state `f` of the old path. -/
lemma joint_tracked_endpoint_step {N : ℕ} (ν : Measure (Fin (N + 1) → ℝ)) [IsFiniteMeasure ν]
    {ρ : ℝ} {β : Type*} [MeasurableSpace β]
    (f : (Fin (N + 1) → ℝ) → β) (hf : Measurable f) :
    Measure.map (fun p : ℝ × (Fin (N + 1) → ℝ) => (f p.2, p.1))
      ((volume.prod ν).withDensity (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1))) =
      Measure.map (fun q : (β × ℝ) × ℝ => (q.1.1, q.2))
        (((ν.map (fun b : Fin (N + 1) → ℝ => (f b, b (Fin.last N)))).prod volume).withDensity
          (fun q : (β × ℝ) × ℝ =>
            ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2))) := by
  classical
  let Lmap : (β × ℝ) × ℝ → β × ℝ := fun q => (q.1.1, q.2)
  have hLmap : Measurable Lmap :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  -- We cannot name `s` inside the lets above, so work with the actual set `s` now.
  let Ls : (β × ℝ) × ℝ → ENNReal := fun q =>
    (Lmap ⁻¹' s).indicator (fun q => ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2)) q
  let Hs : β × ℝ → ENNReal := fun r => ∫⁻ y : ℝ, Ls (r, y) ∂volume
  have hLs : Measurable Ls := by
    have hK : Measurable (fun q : (β × ℝ) × ℝ =>
        ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2)) := by
      have hkern : Measurable (fun r : ℝ × ℝ =>
          ENNReal.ofReal (mehlerKernel ρ r.1 r.2)) := by
        have hc : Continuous (fun r : ℝ × ℝ => mehlerKernel ρ r.1 r.2) := by
          unfold mehlerKernel
          fun_prop
        exact hc.measurable.ennreal_ofReal
      let proj : (β × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.2, q.2)
      have hproj : Measurable proj :=
        (measurable_snd.comp measurable_fst).prodMk measurable_snd
      simpa [proj, Function.comp_def] using hkern.comp hproj
    exact hK.indicator (hLmap hs)
  have hHs : Measurable Hs := hLs.lintegral_prod_right'
  have hpair : Measurable (fun b : Fin (N + 1) → ℝ => (f b, b (Fin.last N))) :=
    hf.prodMk (measurable_pi_apply (Fin.last N))
  -- Compute the left side.
  let g : ℝ × (Fin (N + 1) → ℝ) → β × ℝ := fun p => (f p.2, p.1)
  have hg : Measurable g := (hf.comp measurable_snd).prodMk measurable_fst
  have hleft : Measure.map g
      ((volume.prod ν).withDensity (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1))) s =
      ∫⁻ b : Fin (N + 1) → ℝ, Hs (f b, b (Fin.last N)) ∂ν := by
    rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs)]
    let K : ℝ × (Fin (N + 1) → ℝ) → ENNReal :=
      (g ⁻¹' s).indicator (fun p =>
        ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1))
    have hK : Measurable K := by
      have hK0 : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
          ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1)) := by
        have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
            mehlerKernel ρ (p.2 (Fin.last N)) p.1) := by
          unfold mehlerKernel
          fun_prop
        exact hc.measurable.ennreal_ofReal
      exact hK0.indicator (hg hs)
    rw [← lintegral_indicator (hg hs)]
    rw [lintegral_prod_symm (f := K) hK.aemeasurable]
    apply lintegral_congr
    intro b
    dsimp [K, Hs, Ls, Lmap, g]
    apply lintegral_congr
    intro y
    by_cases hmem : (f b, y) ∈ s
    · have hpre : (y, b) ∈ (fun p : ℝ × (Fin (N + 1) → ℝ) => (f p.2, p.1)) ⁻¹' s := hmem
      rw [Set.indicator_of_mem hpre]
      have hpre2 : ((f b, b (Fin.last N)), y) ∈ Lmap ⁻¹' s := hmem
      rw [Set.indicator_of_mem hpre2]
    · have hpre : (y, b) ∉ (fun p : ℝ × (Fin (N + 1) → ℝ) => (f p.2, p.1)) ⁻¹' s := hmem
      rw [Set.indicator_of_notMem hpre]
      have hpre2 : ((f b, b (Fin.last N)), y) ∉ Lmap ⁻¹' s := hmem
      rw [Set.indicator_of_notMem hpre2]
  -- Compute the right side.
  let μ : Measure (β × ℝ) :=
    ν.map (fun b : Fin (N + 1) → ℝ => (f b, b (Fin.last N)))
  have hright : Measure.map Lmap
      ((μ.prod volume).withDensity (fun q : (β × ℝ) × ℝ =>
        ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2))) s =
      ∫⁻ r : β × ℝ, Hs r ∂μ := by
    rw [Measure.map_apply hLmap hs, withDensity_apply _ (hLmap hs)]
    let K : (β × ℝ) × ℝ → ENNReal :=
      (Lmap ⁻¹' s).indicator (fun q => ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2))
    have hK : Measurable K := by
      have hK0 : Measurable (fun q : (β × ℝ) × ℝ =>
          ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2)) := by
        have hkern : Measurable (fun r : ℝ × ℝ =>
            ENNReal.ofReal (mehlerKernel ρ r.1 r.2)) := by
          have hc : Continuous (fun r : ℝ × ℝ => mehlerKernel ρ r.1 r.2) := by
            unfold mehlerKernel
            fun_prop
          exact hc.measurable.ennreal_ofReal
        let proj : (β × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.2, q.2)
        have hproj : Measurable proj :=
          (measurable_snd.comp measurable_fst).prodMk measurable_snd
        simpa [proj, Function.comp_def] using hkern.comp hproj
      exact hK0.indicator (hLmap hs)
    rw [← lintegral_indicator (hLmap hs)]
    rw [lintegral_prod K hK.aemeasurable]
  -- Compare the two integrals over the path measure.
  have hRHS : Measure.map Lmap
      ((μ.prod volume).withDensity (fun q : (β × ℝ) × ℝ =>
        ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2))) s =
      ∫⁻ b : Fin (N + 1) → ℝ, Hs (f b, b (Fin.last N)) ∂ν := by
    rw [hright]
    dsimp [μ]
    exact MeasureTheory.lintegral_map hHs hpair
  change Measure.map g
    ((volume.prod ν).withDensity (fun p : ℝ × (Fin (N + 1) → ℝ) =>
      ENNReal.ofReal (mehlerKernel ρ (p.2 (Fin.last N)) p.1))) s = _
  rw [hleft, hRHS]

/-- **Convolving a joint pair density with one more Mehler kernel.**  Appending a Mehler
    transition `c` to a pair law with density `K_a(x, y) K_b(y, t)` integrates out `t` by the
    semigroup law and gives density `K_a(x, y) K_{b c}(y, z)` on the new pair `(y, z)`. -/
lemma pair_density_step {a b c x : ℝ}
    (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 < 1) :
    Measure.map (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
      ((((volume.prod volume).withDensity (fun q : ℝ × ℝ =>
          ENNReal.ofReal (mehlerKernel a x q.1 * mehlerKernel b q.1 q.2))).prod volume).withDensity
        (fun p : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (mehlerKernel c p.1.2 p.2))) =
      (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
        ENNReal.ofReal (mehlerKernel a x q.1 * mehlerKernel (b * c) q.1 q.2)) := by
  classical
  let A : ℝ × ℝ → ENNReal := fun q =>
    ENNReal.ofReal (mehlerKernel a x q.1 * mehlerKernel b q.1 q.2)
  let B : (ℝ × ℝ) × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel c p.1.2 p.2)
  let C : ℝ × ℝ → ENNReal := fun q =>
    ENNReal.ofReal (mehlerKernel a x q.1 * mehlerKernel (b * c) q.1 q.2)
  let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p => (p.1.1, p.2)
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := by
    have hc : Continuous (fun q : ℝ × ℝ =>
        mehlerKernel a x q.1 * mehlerKernel b q.1 q.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have hB : Measurable B := by
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        mehlerKernel c p.1.2 p.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have hC : Measurable C := by
    have hc : Continuous (fun q : ℝ × ℝ =>
        mehlerKernel a x q.1 * mehlerKernel (b * c) q.1 q.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have hbc : (b * c) ^ 2 < 1 := by
    have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
    have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
    have hmul : b ^ 2 * c ^ 2 < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hc) hb0,
        mul_le_mul_of_nonneg_left (le_of_lt hb) hc0]
    nlinarith [hmul, sq_nonneg (b * c)]
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs]
  let K : (ℝ × ℝ) × ℝ → ENNReal :=
    (g ⁻¹' s).indicator B
  have hK : Measurable K := hB.indicator (hg hs)
  change (∫⁻ p in g ⁻¹' s, B p ∂
      (((volume.prod volume).withDensity A).prod volume)) =
    ∫⁻ q in s, C q ∂(volume.prod volume)
  rw [← lintegral_indicator (hg hs) B]
  rw [lintegral_prod K hK.aemeasurable]
  let J : ℝ × ℝ → ENNReal := fun q => ∫⁻ z : ℝ, K (q, z) ∂volume
  have hJ : Measurable J := hK.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hA hJ]
  change (∫⁻ q : ℝ × ℝ, A q * J q ∂(volume.prod volume)) =
    ∫⁻ q in s, C q ∂(volume.prod volume)
  have hstep1 : (∫⁻ q : ℝ × ℝ, A q * J q ∂(volume.prod volume)) =
      ∫⁻ q : ℝ × ℝ, ∫⁻ z : ℝ, A q * K (q, z) ∂volume ∂(volume.prod volume) := by
    apply lintegral_congr
    intro q
    have hm : Measurable (fun z : ℝ => K (q, z)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_const_mul (A q) hm).symm
  rw [hstep1]
  let H : (ℝ × ℝ) × ℝ → ENNReal := fun p => A p.1 * K p
  have hH : Measurable H := (hA.comp measurable_fst).mul hK
  have hswap1 : (∫⁻ q : ℝ × ℝ, ∫⁻ z : ℝ, H (q, z) ∂volume ∂(volume.prod volume)) =
      ∫⁻ z : ℝ, ∫⁻ q : ℝ × ℝ, H (q, z) ∂(volume.prod volume) ∂volume := by
    exact lintegral_lintegral_swap hH.aemeasurable
  rw [hswap1]
  have hsplit : (∫⁻ z : ℝ, ∫⁻ q : ℝ × ℝ, H (q, z) ∂(volume.prod volume) ∂volume) =
      ∫⁻ z : ℝ, ∫⁻ y : ℝ, ∫⁻ t : ℝ, H ((y, t), z) ∂volume ∂volume ∂volume := by
    apply lintegral_congr
    intro z
    have hm : Measurable (fun q : ℝ × ℝ => H (q, z)) :=
      hH.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod (fun q : ℝ × ℝ => H (q, z)) hm.aemeasurable]
  rw [hsplit]
  -- swap the outer `z` with `y`
  let G : ℝ → ℝ → ENNReal := fun z y =>
    ∫⁻ t : ℝ, H ((y, t), z) ∂volume
  have hG : Measurable (Function.uncurry G) := by
    have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ => H ((p.1.2, p.2), p.1.1)) := by
      exact hH.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
    exact hmeas.lintegral_prod_right'
  have hswap2 : (∫⁻ z : ℝ, ∫⁻ y : ℝ, G z y ∂volume ∂volume) =
      ∫⁻ y : ℝ, ∫⁻ z : ℝ, G z y ∂volume ∂volume := by
    exact lintegral_lintegral_swap hG.aemeasurable
  change (∫⁻ z : ℝ, ∫⁻ y : ℝ, G z y ∂volume ∂volume) = _ at *
  rw [hswap2]
  -- evaluate the inner `t` integral
  have hinner : ∀ y z : ℝ, G z y =
      s.indicator C (y, z) := by
    intro y z
    dsimp [G, H]
    by_cases hmem : (y, z) ∈ s
    · -- `g` acts on ((y, t), z); reduce the indicator directly
      have hIndicator : ∀ t : ℝ, K ((y, t), z) =
          ENNReal.ofReal (mehlerKernel c t z) := by
        intro t
        dsimp [K]
        have hmem' : ((y, t), z) ∈ g ⁻¹' s := hmem
        rw [Set.indicator_of_mem hmem']
      simp_rw [hIndicator]
      have hAfun : ∀ t : ℝ, A (y, t) =
          ENNReal.ofReal (mehlerKernel a x y) *
            ENNReal.ofReal (mehlerKernel b y t) := by
        intro t
        dsimp [A]
        rw [ENNReal.ofReal_mul (le_of_lt (mehlerKernel_pos ha x y))]
      simp_rw [hAfun]
      have hconst : ∀ t : ℝ,
          ENNReal.ofReal (mehlerKernel a x y) *
            ENNReal.ofReal (mehlerKernel b y t) *
              ENNReal.ofReal (mehlerKernel c t z) =
            ENNReal.ofReal (mehlerKernel a x y) *
              (ENNReal.ofReal (mehlerKernel b y t) *
                ENNReal.ofReal (mehlerKernel c t z)) := by
        intro t
        ring
      simp_rw [hconst]
      rw [lintegral_const_mul _ (by
        have h1 : Measurable (fun t : ℝ =>
            ENNReal.ofReal (mehlerKernel b y t)) := by
          have hc : Continuous (fun t : ℝ => mehlerKernel b y t) := by
            unfold mehlerKernel
            fun_prop
          exact hc.measurable.ennreal_ofReal
        have h2 : Measurable (fun t : ℝ =>
            ENNReal.ofReal (mehlerKernel c t z)) := by
          have hc : Continuous (fun t : ℝ => mehlerKernel c t z) := by
            unfold mehlerKernel
            fun_prop
          exact hc.measurable.ennreal_ofReal
        exact h1.mul h2)]
      have hprod : (fun t : ℝ =>
          ENNReal.ofReal (mehlerKernel b y t) *
            ENNReal.ofReal (mehlerKernel c t z)) =
          fun t : ℝ => ENNReal.ofReal
            (mehlerKernel b y t * mehlerKernel c t z) := by
        funext t
        exact (ENNReal.ofReal_mul (le_of_lt (mehlerKernel_pos hb y t))).symm
      rw [hprod, lintegral_mehlerKernel_mul hb hc]
      simp only [Set.indicator_of_mem hmem]
      rw [← ENNReal.ofReal_mul (le_of_lt (mehlerKernel_pos ha x y))]
    · have hIndicator : ∀ t : ℝ, K ((y, t), z) = 0 := by
        intro t
        dsimp [K]
        have hmem' : ¬ (((y, t), z) ∈ g ⁻¹' s) := by
          intro hh
          exact hmem hh
        rw [Set.indicator_of_notMem hmem']
      simp only [hIndicator, mul_zero, lintegral_zero, Set.indicator_of_notMem hmem]
  simp_rw [hinner]
  rw [← lintegral_indicator hs C]
  rw [lintegral_prod (s.indicator C) (hC.indicator hs).aemeasurable]

lemma prod_sq_lt_one {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, (a i) ^ 2 < 1) :
    (∏ i, a i) ^ 2 < 1 := by
  have ha_abs : ∀ i, |a i| < 1 := by
    intro i
    rw [abs_lt]
    constructor <;> nlinarith [ha i]
  have hprod_abs : ∏ i, |a i| < 1 := by
    have haux : ∀ s : Finset (Fin (n + 1)), s.Nonempty →
        (∀ i ∈ s, |a i| < 1) → ∏ i ∈ s, |a i| < 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert x s hx ih =>
          intro hbounds
          rw [Finset.prod_insert hx]
          have hxlt : |a x| < 1 := hbounds x (Finset.mem_insert_self _ _)
          have hsbound : ∀ i ∈ s, |a i| < 1 := fun i hi =>
            hbounds i (Finset.mem_insert_of_mem hi)
          by_cases hs' : s = ∅
          · subst hs'
            simp [hxlt]
          · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs'
            have hsp : ∏ i ∈ s, |a i| < 1 := ih hsne hsbound
            have hsnonneg : 0 ≤ ∏ i ∈ s, |a i| :=
              Finset.prod_nonneg (fun _ _ => abs_nonneg _)
            have hxle : |a x| ≤ 1 := le_of_lt hxlt
            calc
              |a x| * ∏ i ∈ s, |a i| ≤ 1 * ∏ i ∈ s, |a i| :=
                mul_le_mul_of_nonneg_right hxle hsnonneg
              _ = ∏ i ∈ s, |a i| := one_mul _
              _ < 1 := hsp
    exact haux Finset.univ Finset.univ_nonempty (fun i _ => ha_abs i)
  have h : |∏ i, a i| < 1 := by
    rw [Finset.abs_prod]
    exact hprod_abs
  rw [← sq_abs]
  nlinarith [abs_nonneg (∏ i, a i)]

/-- **Endpoint marginal for an arbitrary schedule.**  For any schedule `ρ : Fin (N + 1) → ℝ`
    of Mehler parameters, the endpoint marginal of `pathMeasure x ρ` has density
    `mehlerKernel (∏ i, ρ i) x`.  This is the measure-level composition law for non-constant
    time steps, and specializes to `pathMeasure_last_const`. -/
theorem pathMeasure_last_schedule (N : ℕ) (ρ : Fin (N + 1) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (pathMeasure x ρ).map (fun z : Fin (N + 2) → ℝ => z (Fin.last (N + 1))) =
    volume.withDensity (fun y : ℝ =>
      ENNReal.ofReal (mehlerKernel (∏ i, ρ i) x y)) := by
  classical
  induction N with
  | zero =>
      let ρ0 := ρ (Fin.last 0)
      have hρ0 : ρ0 ^ 2 < 1 := hρ (Fin.last 0)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (Fin.last 1)
      have hfst : (fun z : Fin 2 → ℝ => z (Fin.last 1)) = Prod.fst ∘ e := by
        funext z
        simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv_symm_apply]
      have hmap := pathMeasure_split_last ρ hρ x
      rw [hfst, ← Measure.map_map measurable_fst e.measurable, hmap]
      let ν : Measure (Fin 1 → ℝ) :=
        pathMeasure x (fun j : Fin 0 => ρ j.castSucc)
      haveI : IsProbabilityMeasure ν := by
        refine ⟨?_⟩
        dsimp [ν]
        rw [pathMeasure_univ 0 (fun j : Fin 0 => ρ j.castSucc)
          (fun j => hρ j.castSucc) x]
      change Measure.map Prod.fst
        ((volume.prod ν).withDensity (fun p : ℝ × (Fin 1 → ℝ) =>
          ENNReal.ofReal (mehlerKernel (ρ (Fin.last 0)) (p.2 (Fin.last 0)) p.1))) = _
      have hstep := endpoint_density_step (N := 0) ν (ρ := ρ0)
      change Measure.map Prod.fst
        ((volume.prod ν).withDensity (fun p : ℝ × (Fin 1 → ℝ) =>
          ENNReal.ofReal (mehlerKernel ρ0 (p.2 (Fin.last 0)) p.1))) = _ at hstep
      rw [show ρ (Fin.last 0) = ρ0 by rfl, hstep]
      have htail : ν.map (fun z : Fin 1 → ℝ => z (Fin.last 0)) = Measure.dirac x := by
        dsimp [ν]
        have hsch : (fun j : Fin 0 => ρ j.castSucc) = (fun i : Fin 0 => i.elim0) := by
          funext j
          exact j.elim0
        rw [hsch, pathMeasure_zero_eq_dirac x]
        rw [Measure.map_dirac (by fun_prop)]
      have hprod1 : (∏ i : Fin 1, ρ i) = ρ0 := by
        rw [Fin.prod_univ_one]
        rfl
      have hfun : (fun y : ℝ => ∫⁻ t : ℝ, ENNReal.ofReal (mehlerKernel ρ0 t y)
          ∂(ν.map (fun z : Fin 1 → ℝ => z (Fin.last 0)))) =
          fun y : ℝ => ENNReal.ofReal (mehlerKernel (∏ i : Fin 1, ρ i) x y) := by
        funext y
        rw [htail, lintegral_dirac, hprod1]
      rw [hfun]
  | succ N ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 3) => ℝ) (Fin.last (N + 2))
      have hfst : (fun z : Fin (N + 3) → ℝ => z (Fin.last (N + 2))) = Prod.fst ∘ e := by
        funext z
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hmap := pathMeasure_split_last ρ hρ x
      rw [hfst, ← Measure.map_map measurable_fst e.measurable, hmap]
      let ρ' : Fin (N + 1) → ℝ := fun j => ρ j.castSucc
      have hρ' : ∀ j, (ρ' j) ^ 2 < 1 := fun j => hρ j.castSucc
      let ν : Measure (Fin (N + 2) → ℝ) := pathMeasure x ρ'
      haveI : IsProbabilityMeasure ν := by
        refine ⟨?_⟩
        dsimp [ν]
        rw [pathMeasure_univ (N + 1) ρ' hρ' x]
      have hstep := endpoint_density_step (N := N + 1) ν (ρ := ρ (Fin.last (N + 1)))
      change Measure.map Prod.fst
        ((volume.prod ν).withDensity (fun p : ℝ × (Fin (N + 2) → ℝ) =>
          ENNReal.ofReal (mehlerKernel (ρ (Fin.last (N + 1)))
            (p.2 (Fin.last (N + 1))) p.1))) = _
      rw [hstep]
      have hprodprev : (∏ i : Fin (N + 1), ρ' i) ^ 2 < 1 := prod_sq_lt_one ρ' hρ'
      have hprod : ((∏ i : Fin (N + 1), ρ' i) * ρ (Fin.last (N + 1))) ^ 2 < 1 := by
        rw [mul_pow]
        set a : ℝ := (∏ i : Fin (N + 1), ρ' i) ^ 2
        set b : ℝ := (ρ (Fin.last (N + 1))) ^ 2
        have ha0 : 0 ≤ a := sq_nonneg _
        have hb0 : 0 ≤ b := sq_nonneg _
        have hb1 : b < 1 := hρ _
        have ha1 : a < 1 := hprodprev
        have hmul : a * b ≤ a := by
          simpa using mul_le_mul_of_nonneg_left (le_of_lt hb1) ha0
        change a * b < 1
        linarith
      have hinner : (fun y : ℝ => ∫⁻ t : ℝ,
          ENNReal.ofReal (mehlerKernel (ρ (Fin.last (N + 1))) t y)
          ∂(ν.map (fun z : Fin (N + 2) → ℝ => z (Fin.last (N + 1))))) =
          fun y : ℝ => ENNReal.ofReal (mehlerKernel (∏ i : Fin (N + 2), ρ i) x y) := by
        funext y
        have hν : ν.map (fun z : Fin (N + 2) → ℝ => z (Fin.last (N + 1))) =
            volume.withDensity (fun t : ℝ =>
              ENNReal.ofReal (mehlerKernel (∏ i : Fin (N + 1), ρ' i) x t)) := by
          dsimp [ν]
          exact ih ρ' hρ'
        rw [hν]
        have hprodid : (∏ i : Fin (N + 2), ρ i) =
            (∏ i : Fin (N + 1), ρ' i) * ρ (Fin.last (N + 1)) := by
          rw [Fin.prod_univ_castSucc]
        rw [lintegral_mehler_withDensity (ρ := ∏ i : Fin (N + 1), ρ' i)
          (σ := ρ (Fin.last (N + 1))) (x := x) (y := y) hprodprev (hρ _), hprodid]
      rw [hinner]

/-- **Joint law of the last two coordinates of a finite path measure.**  For any schedule of
    `M + 2` Mehler parameters, the last two coordinates have the product density of the
    composed prefix kernel and the final step kernel. -/
theorem pathMeasure_last_two_schedule (M : ℕ) (ρ : Fin (M + 2) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (pathMeasure x ρ).map (fun z : Fin (M + 3) → ℝ =>
      (z ⟨M + 1, by omega⟩, z (Fin.last (M + 2)))) =
      (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
        ENNReal.ofReal (mehlerKernel (∏ i : Fin (M + 1), ρ i.castSucc) x q.1 *
          mehlerKernel (ρ (Fin.last (M + 1))) q.1 q.2)) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 3) => ℝ) (Fin.last (M + 2))
  let g : ℝ × (Fin (M + 2) → ℝ) → ℝ × ℝ :=
    fun p => (p.2 (Fin.last (M + 1)), p.1)
  have hg : Measurable g :=
    ((measurable_pi_apply (Fin.last (M + 1))).comp measurable_snd).prodMk measurable_fst
  have hpair : (fun z : Fin (M + 3) → ℝ =>
      (z ⟨M + 1, by omega⟩, z (Fin.last (M + 2)))) =
      fun z => g (e z) := by
    funext z
    dsimp [g]
    apply Prod.ext
    · dsimp [e, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.removeNth_apply]
      simp only [Fin.succAbove_last]
      rfl
    · dsimp [e, MeasurableEquiv.piFinSuccAbove]
  let ρ' : Fin (M + 1) → ℝ := fun j => ρ j.castSucc
  have hρ' : ∀ i, (ρ' i) ^ 2 < 1 := fun i => hρ i.castSucc
  let ν : Measure (Fin (M + 2) → ℝ) := pathMeasure x ρ'
  haveI : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν]
    rw [pathMeasure_univ (M + 1) ρ' hρ' x]
  rw [hpair]
  change Measure.map (g ∘ e) (pathMeasure x ρ) = _
  rw [← Measure.map_map hg e.measurable]
  rw [pathMeasure_split_last (N := M + 1) ρ hρ x]
  rw [joint_endpoint_step (N := M + 1) ν (ρ := ρ (Fin.last (M + 1)))]
  have hνlast : ν.map (fun z : Fin (M + 2) → ℝ => z (Fin.last (M + 1))) =
      volume.withDensity (fun y : ℝ =>
        ENNReal.ofReal (mehlerKernel (∏ i : Fin (M + 1), ρ' i) x y)) := by
    dsimp [ν]
    exact pathMeasure_last_schedule M ρ' hρ' x
  rw [hνlast]
  let F0 : ℝ → ENNReal := fun y =>
    ENNReal.ofReal (mehlerKernel (∏ i : Fin (M + 1), ρ' i) x y)
  let K0 : ℝ × ℝ → ENNReal := fun q =>
    ENNReal.ofReal (mehlerKernel (ρ (Fin.last (M + 1))) q.1 q.2)
  have hF0 : Measurable F0 := by
    have hc : Continuous (fun y : ℝ =>
        mehlerKernel (∏ i : Fin (M + 1), ρ' i) x y) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have hK0 : Measurable K0 := by
    have hc : Continuous (fun q : ℝ × ℝ =>
        mehlerKernel (ρ (Fin.last (M + 1))) q.1 q.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  change (((volume.withDensity F0).prod volume).withDensity K0) = _
  rw [prod_withDensity_left (μ := volume) (ν := volume) hF0]
  rw [← withDensity_mul (volume.prod volume) (f := fun z : ℝ × ℝ => F0 z.1) (g := K0)
    (hF0.comp measurable_fst) hK0]
  congr 1
  funext q
  dsimp [F0, K0]
  have hprod : (∏ i : Fin (M + 1), ρ' i) ^ 2 < 1 :=
    prod_sq_lt_one (fun i : Fin (M + 1) => ρ' i) hρ'
  exact (ENNReal.ofReal_mul
    (le_of_lt (mehlerKernel_pos hprod x q.1))).symm

/-- A power of an exponential step is the exponential of the accumulated time. -/
lemma exp_neg_div_pow (T : ℝ) (m N : ℕ) (hN : (N : ℝ) ≠ 0) :
    (Real.exp (-T / (N : ℝ))) ^ m =
      Real.exp (-(T * (m : ℝ) / (N : ℝ))) := by
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp [hN]

/-- A positive power of a number with square below one still has square below one. -/
lemma sq_pow_lt_one {ρ : ℝ} (hρ : ρ ^ 2 < 1) {m : ℕ} (hm : 1 ≤ m) :
    (ρ ^ m) ^ 2 < 1 := by
  have h0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hpow : (ρ ^ m) ^ 2 = (ρ ^ 2) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hpow]
  exact pow_lt_one₀ h0 hρ (by omega)

/-- **Joint law of a coordinate and the final coordinate for a constant schedule.**  For the
    uniform schedule with `k + 1 + (d + 1)` transitions, the joint law of coordinate `k + 1`
    and the final coordinate is the two-slice Mehler density with prefix parameter `ρ^(k+1)`
    and suffix parameter `ρ^(d+1)`. -/
theorem pathMeasure_pair_const (k d : ℕ) (x ρ : ℝ) (hρ : ρ ^ 2 < 1) :
    (pathMeasure x (fun _ : Fin (k + 1 + (d + 1)) => ρ)).map
      (fun z : Fin (k + 1 + (d + 1) + 1) → ℝ =>
        (z ⟨k + 1, by omega⟩, z (Fin.last (k + 1 + (d + 1))))) =
      (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
        ENNReal.ofReal (mehlerKernel (ρ ^ (k + 1)) x q.1 *
          mehlerKernel (ρ ^ (d + 1)) q.1 q.2)) := by
  induction d with
  | zero =>
      -- The base case is the joint law of the last two coordinates.
      have h := pathMeasure_last_two_schedule k (fun _ : Fin (k + 2) => ρ)
        (fun _ => hρ) x
      have hprod : (∏ i : Fin (k + 1),
          (fun _ : Fin (k + 2) => ρ) i.castSucc) = ρ ^ (k + 1) := by
        simp
      have hlast : (fun _ : Fin (k + 2) => ρ) (Fin.last (k + 1)) = ρ := rfl
      simpa [hprod, hlast] using h
  | succ d ih =>
      let N : ℕ := k + 1 + (d + 1)
      have hN : k + 1 < N + 1 := by omega
      -- Split off the final coordinate.
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))
      let f : (Fin (N + 1) → ℝ) → ℝ := fun b => b ⟨k + 1, by omega⟩
      have hf : Measurable f := measurable_pi_apply _
      let g : ℝ × (Fin (N + 1) → ℝ) → ℝ × ℝ := fun p => (f p.2, p.1)
      have hg : Measurable g := (hf.comp measurable_snd).prodMk measurable_fst
      have hpair : (fun z : Fin (N + 2) → ℝ =>
          (z ⟨k + 1, by omega⟩, z (Fin.last (N + 1)))) =
          fun z => g (e z) := by
        funext z
        dsimp [g, f]
        apply Prod.ext
        · dsimp [e, MeasurableEquiv.piFinSuccAbove]
          rw [Fin.removeNth_apply]
          have hidx : (Fin.last (N + 1)).succAbove ⟨k + 1, by omega⟩ =
              (⟨k + 1, by omega⟩ : Fin (N + 1)).castSucc := by
            rw [Fin.succAbove_last]
          rw [hidx]
          rfl
        · dsimp [e, MeasurableEquiv.piFinSuccAbove]
      let ν : Measure (Fin (N + 1) → ℝ) :=
        pathMeasure x (fun _ : Fin N => ρ)
      haveI : IsProbabilityMeasure ν := by
        refine ⟨?_⟩
        dsimp [ν]
        rw [pathMeasure_univ N (fun _ : Fin N => ρ) (fun _ => hρ) x]
      change Measure.map (fun z : Fin (N + 2) → ℝ =>
        (z ⟨k + 1, by omega⟩, z (Fin.last (N + 1))))
        (pathMeasure x (fun _ : Fin (N + 1) => ρ)) = _
      rw [hpair]
      change Measure.map (g ∘ e) (pathMeasure x (fun _ : Fin (N + 1) => ρ)) = _
      rw [← Measure.map_map hg e.measurable]
      rw [pathMeasure_split_last (N := N) (fun _ : Fin (N + 1) => ρ)
        (fun _ => hρ) x]
      rw [joint_tracked_endpoint_step (N := N) ν (ρ := ρ) f hf]
      -- Apply the induction hypothesis to the tail law.
      have htail : ν.map (fun b : Fin (N + 1) → ℝ =>
          (f b, b (Fin.last N))) =
          (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
            ENNReal.ofReal (mehlerKernel (ρ ^ (k + 1)) x q.1 *
              mehlerKernel (ρ ^ (d + 1)) q.1 q.2)) := by
        dsimp [ν, f, N]
        exact ih
      rw [htail]
      have ha : (ρ ^ (k + 1)) ^ 2 < 1 := sq_pow_lt_one hρ (by omega)
      have hb : (ρ ^ (d + 1)) ^ 2 < 1 := sq_pow_lt_one hρ (by omega)
      have hstep := pair_density_step (a := ρ ^ (k + 1)) (b := ρ ^ (d + 1))
        (c := ρ) (x := x) ha hb hρ
      -- Rewrite the exponent `ρ^(d+1) * ρ` as `ρ^(d+2)`.
      have hpow : ρ ^ (d + 1) * ρ = ρ ^ (d + 2) := by
        rw [← pow_succ, show (d + 1) + 1 = d + 2 by omega]
      rw [hpow] at hstep
      exact hstep

/-- **Joint law of two coordinates of the uniform-schedule path measure.**  The coordinates
    `k + 1` and `k + 1 + (d + 1)` of the uniform schedule on `k + 1 + (d + 1) + e` steps
    have the two-slice Mehler density with exponent parameters `exp(−T (k+1) / N)` and
    `exp(−T (d+1) / N)`. -/
theorem pathMeasure_uniform_pair {T : ℝ} (hT : 0 < T) (k d e : ℕ) (x : ℝ) :
    (pathMeasure x (fun _ : Fin (k + 1 + (d + 1) + e) =>
        Real.exp (-T / ((k + 1 + (d + 1) + e : ℕ) : ℝ)))).map
      (fun z : Fin (k + 1 + (d + 1) + e + 1) → ℝ =>
        (z ⟨k + 1, by omega⟩, z ⟨k + 1 + (d + 1), by omega⟩)) =
      (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
        ENNReal.ofReal (mehlerKernel
          (Real.exp (-(T * ((k + 1 : ℕ) : ℝ) /
            ((k + 1 + (d + 1) + e : ℕ) : ℝ)))) x q.1 *
        mehlerKernel
          (Real.exp (-(T * ((d + 1 : ℕ) : ℝ) /
            ((k + 1 + (d + 1) + e : ℕ) : ℝ)))) q.1 q.2)) := by
  classical
  let M : ℕ := k + 1 + (d + 1)
  let N : ℕ := k + 1 + (d + 1) + e
  let ρ : ℝ := Real.exp (-T / (N : ℝ))
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
  have hρ : ρ ^ 2 < 1 := by
    dsimp [ρ]
    have hq : 0 < T / (N : ℝ) := div_pos hT (by exact_mod_cast hNpos)
    simpa [neg_div] using exp_neg_sq_lt_one hq
  change (pathMeasure x (fun _ : Fin N => ρ)).map
    (fun z : Fin (N + 1) → ℝ =>
      (z ⟨k + 1, by omega⟩, z ⟨k + 1 + (d + 1), by omega⟩)) =
    (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
      ENNReal.ofReal (mehlerKernel
        (Real.exp (-(T * ((k + 1 : ℕ) : ℝ) / ((k + 1 + (d + 1) + e : ℕ) : ℝ)))) x q.1 *
      mehlerKernel
        (Real.exp (-(T * ((d + 1 : ℕ) : ℝ) /
          ((k + 1 + (d + 1) + e : ℕ) : ℝ)))) q.1 q.2))
  let pairPrefix : (Fin (M + 1) → ℝ) → ℝ × ℝ :=
    fun w => (w ⟨k + 1, by omega⟩, w ⟨k + 1 + (d + 1), by omega⟩)
  have hpairPrefix : Measurable pairPrefix :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hcomp : (fun z : Fin (N + 1) → ℝ =>
      (z ⟨k + 1, by omega⟩, z ⟨k + 1 + (d + 1), by omega⟩)) =
      pairPrefix ∘ dropLastIter (N := M) e := by
    funext z
    apply Prod.ext
    · dsimp [pairPrefix]
      rw [dropLastIter_apply]
      congr 1
    · dsimp [pairPrefix]
      rw [dropLastIter_apply]
      congr 1
  -- substitute `N = M + e` in the map domain through `change` where needed
  rw [hcomp]
  change Measure.map (pairPrefix ∘ dropLastIter (N := M) e)
    (pathMeasure x (fun _ : Fin (M + e) => ρ)) = _
  rw [← Measure.map_map hpairPrefix (measurable_dropLastIter (N := M) e)]
  have hρfin : ∀ i : Fin (M + e), (ρ) ^ 2 < 1 := fun _ => hρ
  have hmarg := pathMeasure_marginal_iter (N := M) (d := e)
    (ρ := fun _ : Fin (M + e) => ρ) hρfin x
  have hschedule : (fun j : Fin M =>
      (fun _ : Fin (M + e) => ρ) (Fin.castLE (by omega : M ≤ M + e) j)) =
      (fun _ : Fin M => ρ) := by
    funext j
    rfl
  rw [hschedule] at hmarg
  rw [hmarg]
  have hp := pathMeasure_pair_const k d x ρ hρ
  have hpairEq : pairPrefix =
      fun w : Fin (M + 1) → ℝ =>
        (w ⟨k + 1, by omega⟩, w (Fin.last M)) := by
    funext w
    congr 1
  rw [hpairEq]
  have hMdef : M = k + 1 + (d + 1) := rfl
  have hp' : Measure.map (fun w : Fin (M + 1) → ℝ =>
      (w ⟨k + 1, by omega⟩, w (Fin.last M)))
      (pathMeasure x (fun _ : Fin M => ρ)) =
      (volume.prod volume).withDensity (fun q : ℝ × ℝ =>
        ENNReal.ofReal (mehlerKernel (ρ ^ (k + 1)) x q.1 *
          mehlerKernel (ρ ^ (d + 1)) q.1 q.2)) := by
    dsimp [M]
    exact hp
  rw [hp']
  have hkpow : ρ ^ (k + 1) =
      Real.exp (-(T * ((k + 1 : ℕ) : ℝ) /
        ((k + 1 + (d + 1) + e : ℕ) : ℝ))) := by
    dsimp [ρ, N]
    exact exp_neg_div_pow T (k + 1) (k + 1 + (d + 1) + e) hNne
  have hdpow : ρ ^ (d + 1) =
      Real.exp (-(T * ((d + 1 : ℕ) : ℝ) /
        ((k + 1 + (d + 1) + e : ℕ) : ℝ))) := by
    dsimp [ρ, N]
    exact exp_neg_div_pow T (d + 1) (k + 1 + (d + 1) + e) hNne
  simp only [hkpow, hdpow]

/-- **Endpoint marginal of the constant-schedule path measure.**  After `N + 1` identical
    Mehler steps the final slice has the closed Mehler density at the product parameter.
    This identifies the finite-slice path measure's endpoint with the kernel of
    `ChapterMehlerKernelSemigroup`, not only the nested path integral. -/
theorem pathMeasure_last_const (N : ℕ) {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x : ℝ) :
    (pathMeasure x (fun _ : Fin (N + 1) => ρ)).map
      (fun z : Fin (N + 2) → ℝ => z (Fin.last (N + 1))) =
    volume.withDensity (fun y : ℝ =>
      ENNReal.ofReal (mehlerKernel (ρ ^ (N + 1)) x y)) := by
  have h := pathMeasure_last_schedule N (fun _ : Fin (N + 1) => ρ) (fun _ => hρ) x
  have hprod : (∏ _ : Fin (N + 1), ρ) = ρ ^ (N + 1) := by simp
  rw [hprod] at h
  exact h

/-- **Continuous-time endpoint law from `N + 1` slices.**  With the exponential schedule
    `ρ = exp(−T/(N+1))`, the endpoint marginal of the finite-slice path measure is exactly
    the continuous-time Mehler kernel at parameter `exp(−T)`. -/
theorem pathMeasure_last_exp_schedule {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ) :
    (pathMeasure x (fun _ : Fin (N + 1) => Real.exp (-T / ((N : ℝ) + 1)))).map
        (fun z : Fin (N + 2) → ℝ => z (Fin.last (N + 1))) =
      volume.withDensity (fun y : ℝ =>
        ENNReal.ofReal (mehlerKernel (Real.exp (-T)) x y)) := by
  let ρ : ℝ := Real.exp (-T / ((N : ℝ) + 1))
  have hρ : ρ ^ 2 < 1 := by
    dsimp [ρ]
    have hNr : 0 < ((N : ℝ) + 1) := by positivity
    have hneg : -T / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hNr
    have hlt : Real.exp (-T / ((N : ℝ) + 1)) < 1 := Real.exp_lt_one_iff.mpr hneg
    have hpos : 0 < Real.exp (-T / ((N : ℝ) + 1)) := Real.exp_pos _
    nlinarith
  have h := pathMeasure_last_const N hρ x
  have hpow : (ρ ^ (N + 1)) = Real.exp (-T) := by
    dsimp [ρ]
    rw [← Real.exp_nat_mul]
    congr 1
    rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by norm_num]
    have hN0 : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hN0]
  rw [h, hpow]

/-- **Marginal at an arbitrary positive coordinate.**  For a schedule on `k + 1 + d` moves, the
    law of coordinate `k + 1` depends only on the first `k + 1` schedule entries and has the
    closed Mehler density at their product.  Later transitions drop out by iterated last-slice
    marginalization. -/
theorem pathMeasure_eval_succ_coord (k d : ℕ) (ρ : Fin (k + 1 + d) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ) :
    (pathMeasure x ρ).map (fun z : Fin (k + 1 + d + 1) → ℝ =>
      z ⟨k + 1, by omega⟩) =
      volume.withDensity (fun y : ℝ =>
        ENNReal.ofReal (mehlerKernel
          (∏ j : Fin (k + 1), ρ (Fin.castLE (by omega : k + 1 ≤ k + 1 + d) j)) x y)) := by
  let e : (Fin (k + 1 + 1) → ℝ) → ℝ := fun w => w (Fin.last (k + 1))
  have he : Measurable e := measurable_pi_apply _
  have hcomp : (fun z : Fin (k + 1 + d + 1) → ℝ => z ⟨k + 1, by omega⟩) =
      e ∘ dropLastIter (N := k + 1) d := by
    funext z
    dsimp [e]
    rw [dropLastIter_apply]
    congr 1
  rw [hcomp, ← Measure.map_map he (measurable_dropLastIter (N := k + 1) d)]
  rw [pathMeasure_marginal_iter (N := k + 1) (d := d) ρ hρ x]
  let ρ' : Fin (k + 1) → ℝ := fun j => ρ (Fin.castLE (by omega : k + 1 ≤ k + 1 + d) j)
  have hρ' : ∀ i, (ρ' i) ^ 2 < 1 := fun i => hρ _
  have hlast := pathMeasure_last_schedule (N := k) ρ' hρ' x
  change Measure.map e (pathMeasure x ρ') = _
  exact hlast

/-- The product of a constant exponential step over `m` coordinates. -/
lemma prod_fin_const_exp_neg (T : ℝ) (m N : ℕ) :
    (∏ _j : Fin m, Real.exp (-T / (N : ℝ))) =
      Real.exp (-(T * (m : ℝ) / (N : ℝ))) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- **Uniform-schedule marginal at coordinate `k + 1`.**  With `N = k + 1 + d` equal steps
    `exp(−T/N)`, the law of coordinate `k + 1` has the closed Mehler density at parameter
    `exp(−T(k+1)/N)`. -/
theorem pathMeasure_uniform_eval_succ {T : ℝ} (hT : 0 < T) (k d : ℕ) (x : ℝ) :
    (pathMeasure x (fun _ : Fin (k + 1 + d) =>
      Real.exp (-T / ((k + 1 + d : ℕ) : ℝ)))).map
        (fun z : Fin (k + 1 + d + 1) → ℝ => z ⟨k + 1, by omega⟩) =
      volume.withDensity (fun y : ℝ =>
        ENNReal.ofReal (mehlerKernel
          (Real.exp (-(T * ((k + 1 : ℕ) : ℝ) /
            ((k + 1 + d : ℕ) : ℝ)))) x y)) := by
  have hN : 0 < k + 1 + d := by omega
  have hρ : ∀ i : Fin (k + 1 + d),
      (Real.exp (-T / ((k + 1 + d : ℕ) : ℝ))) ^ 2 < 1 := by
    intro i
    have ht : 0 < T / ((k + 1 + d : ℕ) : ℝ) :=
      div_pos hT (by exact_mod_cast hN)
    simpa [neg_div] using exp_neg_sq_lt_one ht
  have h := pathMeasure_eval_succ_coord k d
    (fun _ : Fin (k + 1 + d) => Real.exp (-T / ((k + 1 + d : ℕ) : ℝ))) hρ x
  have hprod : (∏ j : Fin (k + 1),
      (fun _ : Fin (k + 1 + d) =>
        Real.exp (-T / ((k + 1 + d : ℕ) : ℝ)))
          (Fin.castLE (by omega : k + 1 ≤ k + 1 + d) j)) =
      Real.exp (-(T * ((k + 1 : ℕ) : ℝ) /
        ((k + 1 + d : ℕ) : ℝ))) := by
    simpa using prod_fin_const_exp_neg T (k + 1) (k + 1 + d)
  rw [hprod] at h
  exact h

/-- **Pointwise continuum limit of the uniform-schedule coordinate density.**  If the sampled
    time `T(k+1)/(k+1+d)` tends to `s > 0`, the closed Mehler density of the coordinate law
    converges pointwise to the continuum Mehler heat kernel at time `s`. -/
theorem tendsto_uniform_eval_succ_kernel {T s : ℝ} (hs : 0 < s)
    (k d : ℕ → ℕ)
    (hlim : Tendsto (fun n : ℕ =>
      T * ((k n + 1 : ℕ) : ℝ) / ((k n + 1 + d n : ℕ) : ℝ)) atTop (𝓝 s))
    (x y : ℝ) :
    Tendsto (fun n : ℕ => mehlerKernel
      (Real.exp (-(T * ((k n + 1 : ℕ) : ℝ) /
        ((k n + 1 + d n : ℕ) : ℝ)))) x y) atTop
      (𝓝 (mehlerKernel (Real.exp (-s)) x y)) := by
  have harg : Tendsto (fun n : ℕ =>
      -(T * ((k n + 1 : ℕ) : ℝ) / ((k n + 1 + d n : ℕ) : ℝ))) atTop (𝓝 (-s)) :=
    hlim.neg
  have hexp : Tendsto (fun n : ℕ =>
      Real.exp (-(T * ((k n + 1 : ℕ) : ℝ) /
        ((k n + 1 + d n : ℕ) : ℝ)))) atTop (𝓝 (Real.exp (-s))) :=
    (Real.continuous_exp.tendsto (-s)).comp harg
  exact (continuousAt_mehlerKernel (Real.exp (-s)) x y
    (exp_neg_sq_lt_one hs)).tendsto.comp hexp

/-- Measurability of the Mehler kernel in its second argument. -/
lemma measurable_mehlerKernel_y {ρ x : ℝ} (hρ : ρ ^ 2 < 1) :
    Measurable (fun y : ℝ => mehlerKernel ρ x y) := by
  unfold mehlerKernel
  have hden : 0 < Real.pi * (1 - ρ ^ 2) := mul_pos Real.pi_pos (by linarith)
  have hsqrt : Real.sqrt (Real.pi * (1 - ρ ^ 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  fun_prop (disch := assumption)

/-- Rewrite an integral against the Mehler density as a Lebesgue integral. -/
lemma integral_withDensity_mehlerKernel {ρ x : ℝ} (hρ : ρ ^ 2 < 1) (F : ℝ → ℝ) :
    (∫ y : ℝ, F y ∂(volume.withDensity
      (fun y : ℝ => ENNReal.ofReal (mehlerKernel ρ x y)))) =
      ∫ y : ℝ, mehlerKernel ρ x y * F y := by
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (mehlerKernel ρ x y)) :=
    (measurable_mehlerKernel_y hρ).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (ENNReal.ofReal (mehlerKernel ρ x y)).toReal • F y =
    mehlerKernel ρ x y * F y
  rw [ENNReal.toReal_ofReal (le_of_lt (mehlerKernel_pos hρ x y))]
  simp [smul_eq_mul]

/-- Two-dimensional density rewrite for the joint Mehler law. -/
lemma integral_withDensity_mehlerKernel_pair {ρ σ x : ℝ} (hρ : ρ ^ 2 < 1) (hσ : σ ^ 2 < 1)
    (F : ℝ × ℝ → ℝ) :
    (∫ q : ℝ × ℝ, F q ∂((volume.prod volume).withDensity
      (fun q : ℝ × ℝ => ENNReal.ofReal
        (mehlerKernel ρ x q.1 * mehlerKernel σ q.1 q.2)))) =
      ∫ q : ℝ × ℝ,
        mehlerKernel ρ x q.1 * mehlerKernel σ q.1 q.2 * F q ∂(volume.prod volume) := by
  have hmeas : Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (mehlerKernel ρ x q.1 * mehlerKernel σ q.1 q.2)) := by
    have hc : Continuous (fun q : ℝ × ℝ =>
        mehlerKernel ρ x q.1 * mehlerKernel σ q.1 q.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change (ENNReal.ofReal (mehlerKernel ρ x q.1 * mehlerKernel σ q.1 q.2)).toReal • F q =
    mehlerKernel ρ x q.1 * mehlerKernel σ q.1 q.2 * F q
  rw [ENNReal.toReal_ofReal (le_of_lt (mul_pos
    (mehlerKernel_pos hρ x q.1) (mehlerKernel_pos hσ q.1 q.2)))]
  simp [smul_eq_mul]

/-- A uniform ceiling for Mehler kernels whose parameter stays in `(0, c]` with `c < 1`.
    The Gaussian exponent is at most `0`, so the kernel is bounded by the prefactor at `c`.
-/
lemma mehlerKernel_le_of_exp_bound {ρ c x y : ℝ} (hρ0 : 0 < ρ) (hρc : ρ ≤ c)
    (hc1 : c < 1) :
    mehlerKernel ρ x y ≤
      (Real.sqrt (Real.pi * (1 - c ^ 2)))⁻¹ := by
  have hρ2pos : 0 < 1 - ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  have hc2pos : 0 < 1 - c ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg (c - 1)]
  have hden_le : Real.pi * (1 - c ^ 2) ≤ Real.pi * (1 - ρ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
    nlinarith [sq_nonneg ρ, sq_nonneg c, hρc]
  have hsqrt_le : Real.sqrt (Real.pi * (1 - c ^ 2)) ≤
      Real.sqrt (Real.pi * (1 - ρ ^ 2)) := Real.sqrt_le_sqrt hden_le
  have hposc : 0 < Real.sqrt (Real.pi * (1 - c ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hc2pos)
  have hposρ : 0 < Real.sqrt (Real.pi * (1 - ρ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hρ2pos)
  have hinv : (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ ≤
      (Real.sqrt (Real.pi * (1 - c ^ 2)))⁻¹ :=
    inv_anti₀ hposc hsqrt_le
  unfold mehlerKernel
  have hexp_le : Real.exp (-(y - ρ * x) ^ 2 / (1 - ρ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ (y - ρ * x) ^ 2 := sq_nonneg _
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hρ2pos)
  calc (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ * Real.exp (-(y - ρ * x) ^ 2 / (1 - ρ ^ 2))
      ≤ (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ * 1 := by
        exact mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (le_of_lt hposρ))
    _ ≤ (Real.sqrt (Real.pi * (1 - c ^ 2)))⁻¹ := by
        rw [mul_one]
        exact hinv

/-- **Measure-level continuum limit of a single uniform-schedule coordinate.**  Along the
    uniform schedule the coordinate law at `k + 1` converges to the continuum Mehler law at
    time `s > 0` in the sense of integrals of every bounded measurable compactly supported
    test function.  The uniform-schedule density limit `tendsto_uniform_eval_succ_kernel`
    supplies the pointwise kernel limit; on the eventual parameter range `ρ ≤ exp(−s/2) < 1`
    the kernel is uniformly bounded, so dominated convergence passes the limit through the
    density integral.  This is the one-coordinate measure convergence input to the P0 free
    continuum bridge. -/
theorem tendsto_uniform_eval_succ_integral {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (k d : ℕ → ℕ)
    (hlim : Tendsto (fun n : ℕ =>
      T * ((k n + 1 : ℕ) : ℝ) / ((k n + 1 + d n : ℕ) : ℝ)) atTop (𝓝 s))
    (x : ℝ) (F : ℝ → ℝ) (hFmeas : Measurable F)
    {C : ℝ} (hFb : ∀ y, |F y| ≤ C)
    {R : ℝ} (hFsupp : ∀ y, R < |y| → F y = 0) :
    Tendsto (fun n : ℕ =>
      ∫ y : ℝ, F y ∂((pathMeasure x (fun _ : Fin (k n + 1 + d n) =>
        Real.exp (-T / ((k n + 1 + d n : ℕ) : ℝ)))).map
          (fun z : Fin (k n + 1 + d n + 1) → ℝ => z ⟨k n + 1, by omega⟩)))
      atTop
      (𝓝 (∫ y : ℝ, F y ∂(volume.withDensity
        (fun y : ℝ => ENNReal.ofReal (mehlerHeatKernel s x y))))) := by
  let t : ℕ → ℝ := fun n => T * ((k n + 1 : ℕ) : ℝ) / ((k n + 1 + d n : ℕ) : ℝ)
  let r : ℕ → ℝ := fun n => Real.exp (-(t n))
  let c : ℝ := Real.exp (-(s / 2))
  have hcpos : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc2 : c ^ 2 < 1 := exp_neg_sq_lt_one (half_pos hs)
  let B : ℝ := (Real.sqrt (Real.pi * (1 - c ^ 2)))⁻¹
  have hB0 : 0 ≤ B := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have htpos : ∀ n, 0 < t n := by
    intro n
    dsimp [t]
    exact div_pos (mul_pos hT (by positivity)) (by positivity)
  have hr2 : ∀ n, (r n) ^ 2 < 1 := fun n => exp_neg_sq_lt_one (htpos n)
  have hev : ∀ᶠ n : ℕ in atTop, 0 < r n ∧ r n ≤ c := by
    have hgt : ∀ᶠ n : ℕ in atTop, s / 2 < t n :=
      hlim.eventually (eventually_gt_nhds (half_lt_self hs))
    filter_upwards [hgt] with n hn
    refine ⟨Real.exp_pos _, ?_⟩
    dsimp [r, c]
    exact le_of_lt (Real.exp_lt_exp.mpr (by linarith))
  have hint : ∀ n : ℕ,
      (∫ y : ℝ, F y ∂((pathMeasure x (fun _ : Fin (k n + 1 + d n) =>
        Real.exp (-T / ((k n + 1 + d n : ℕ) : ℝ)))).map
          (fun z : Fin (k n + 1 + d n + 1) → ℝ => z ⟨k n + 1, by omega⟩))) =
        ∫ y : ℝ, mehlerKernel (r n) x y * F y := by
    intro n
    rw [pathMeasure_uniform_eval_succ hT (k n) (d n) x]
    exact integral_withDensity_mehlerKernel (hr2 n) F
  have hlimIntegral :
      (∫ y : ℝ, F y ∂(volume.withDensity
        (fun y : ℝ => ENNReal.ofReal (mehlerHeatKernel s x y)))) =
        ∫ y : ℝ, mehlerKernel (Real.exp (-s)) x y * F y := by
    unfold mehlerHeatKernel
    exact integral_withDensity_mehlerKernel (exp_neg_sq_lt_one hs) F
  let bound : ℝ → ℝ :=
    Set.indicator (Set.Icc (-R) R) (fun _ : ℝ => C * B)
  have hvol : volume (Set.Icc (-R) R) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hbound_int : Integrable bound volume := by
    rw [show bound = Set.indicator (Set.Icc (-R) R) (fun _ : ℝ => C * B) from rfl,
      integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const hvol enorm_ne_top
  have hmeas_ev : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun y : ℝ => mehlerKernel (r n) x y * F y) volume :=
    Filter.Eventually.of_forall fun n =>
      ((measurable_mehlerKernel_y (hr2 n)).mul hFmeas).aestronglyMeasurable
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ y : ℝ ∂volume,
      ‖mehlerKernel (r n) x y * F y‖ ≤ bound y := by
    filter_upwards [hev] with n hn
    apply Filter.Eventually.of_forall
    intro y
    have hkern : mehlerKernel (r n) x y ≤ B :=
      mehlerKernel_le_of_exp_bound hn.1 hn.2 hc1
    have hknorm : |mehlerKernel (r n) x y| = mehlerKernel (r n) x y :=
      abs_of_nonneg (le_of_lt (mehlerKernel_pos (hr2 n) x y))
    rw [Real.norm_eq_abs, abs_mul, hknorm]
    by_cases hy : y ∈ Set.Icc (-R) R
    · have hboundy : bound y = C * B := by
        dsimp [bound]
        exact Set.indicator_of_mem hy _
      rw [hboundy, mul_comm C B]
      exact mul_le_mul hkern (hFb y) (abs_nonneg _) hB0
    · have hsupp : F y = 0 := by
        apply hFsupp
        have hnot : ¬ |y| ≤ R := by
          intro h
          exact hy (abs_le.mp h)
        exact lt_of_not_ge hnot
      have hbound0 : bound y = 0 := by
        dsimp [bound]
        exact Set.indicator_of_notMem hy _
      rw [hsupp, abs_zero, mul_zero, hbound0]
  have hlim_ae : ∀ᵐ y : ℝ ∂volume, Tendsto (fun n : ℕ =>
      mehlerKernel (r n) x y * F y) atTop
      (𝓝 (mehlerKernel (Real.exp (-s)) x y * F y)) := by
    apply Filter.Eventually.of_forall
    intro y
    have hw := tendsto_uniform_eval_succ_kernel hs k d hlim x y
    simpa [r, t] using hw.mul_const (F y)
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume)
    (F := fun n y => mehlerKernel (r n) x y * F y)
    (f := fun y => mehlerKernel (Real.exp (-s)) x y * F y)
    (bound := bound) hmeas_ev hdom hbound_int hlim_ae
  rw [hlimIntegral]
  exact hconv.congr (fun n => (hint n).symm)

/-- **Measure-level continuum limit of two uniform-schedule coordinates.**  Along the uniform
    schedule, the pair of coordinates `k + 1` and `k + 1 + (d + 1)` converges to the
    two-point continuum Mehler bridge law with times `s₁ < s₂`.  The proof uses the
    two-coordinate finite law `pathMeasure_uniform_pair`, the two kernel ceilings, and
    dominated convergence on the compact support of the test function. -/
theorem tendsto_uniform_pair_integral {T s₁ s₂ : ℝ} (hT : 0 < T)
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂)
    (k d e : ℕ → ℕ)
    (hlim1 : Tendsto (fun n : ℕ =>
      T * ((k n + 1 : ℕ) : ℝ) /
        ((k n + 1 + (d n + 1) + e n : ℕ) : ℝ)) atTop (𝓝 s₁))
    (hlim2 : Tendsto (fun n : ℕ =>
      T * ((k n + 1 + (d n + 1) : ℕ) : ℝ) /
        ((k n + 1 + (d n + 1) + e n : ℕ) : ℝ)) atTop (𝓝 s₂))
    (x : ℝ) (F : ℝ × ℝ → ℝ) (hFmeas : Measurable F)
    {C R : ℝ} (hFb : ∀ q, |F q| ≤ C)
    (hFsupp : ∀ q : ℝ × ℝ, R < |q.1| ∨ R < |q.2| → F q = 0) :
    Tendsto (fun n : ℕ =>
      ∫ q : ℝ × ℝ, F q ∂((pathMeasure x (fun _ : Fin (k n + 1 + (d n + 1) + e n) =>
        Real.exp (-T / ((k n + 1 + (d n + 1) + e n : ℕ) : ℝ)))).map
          (fun z : Fin (k n + 1 + (d n + 1) + e n + 1) → ℝ =>
            (z ⟨k n + 1, by omega⟩, z ⟨k n + 1 + (d n + 1), by omega⟩))))
      atTop
      (𝓝 (∫ q : ℝ × ℝ, F q ∂((volume.prod volume).withDensity
        (fun q : ℝ × ℝ => ENNReal.ofReal
          (mehlerHeatKernel s₁ x q.1 * mehlerHeatKernel (s₂ - s₁) q.1 q.2))))) := by
  classical
  have hs21 : 0 < s₂ - s₁ := sub_pos.mpr hs12
  let N : ℕ → ℕ := fun n => k n + 1 + (d n + 1) + e n
  let a1 : ℕ → ℝ := fun n => T * ((k n + 1 : ℕ) : ℝ) / (N n : ℝ)
  let a2 : ℕ → ℝ := fun n => T * ((d n + 1 : ℕ) : ℝ) / (N n : ℝ)
  let r1 : ℕ → ℝ := fun n => Real.exp (-(a1 n))
  let r2 : ℕ → ℝ := fun n => Real.exp (-(a2 n))
  have hNpos : ∀ n, 0 < N n := by
    intro n
    dsimp [N]
    omega
  have ha1lim : Tendsto a1 atTop (𝓝 s₁) := by
    simpa [a1, N] using hlim1
  have hb2eq : ∀ n : ℕ, T * ((k n + 1 + (d n + 1) : ℕ) : ℝ) /
      ((k n + 1 + (d n + 1) + e n : ℕ) : ℝ) = a1 n + a2 n := by
    intro n
    dsimp [a1, a2, N]
    rw [← add_div]
    congr 1
    push_cast
    ring
  have hsum : Tendsto (fun n : ℕ =>
      T * ((k n + 1 + (d n + 1) : ℕ) : ℝ) /
        ((k n + 1 + (d n + 1) + e n : ℕ) : ℝ)) atTop (𝓝 s₂) := hlim2
  have ha2lim : Tendsto a2 atTop (𝓝 (s₂ - s₁)) := by
    have hsum' : Tendsto (fun n : ℕ => a1 n + a2 n) atTop (𝓝 s₂) :=
      hsum.congr (fun n => hb2eq n)
    have hsub := hsum'.sub ha1lim
    refine hsub.congr (fun n => ?_)
    ring
  have hr1lim : Tendsto r1 atTop (𝓝 (Real.exp (-s₁))) :=
    (Real.continuous_exp.tendsto (-s₁)).comp ha1lim.neg
  have hr2lim : Tendsto r2 atTop (𝓝 (Real.exp (-(s₂ - s₁)))) :=
    (Real.continuous_exp.tendsto (-(s₂ - s₁))).comp ha2lim.neg
  have hrpos : ∀ n, 0 < r1 n ∧ 0 < r2 n := by
    intro n
    constructor <;> exact Real.exp_pos _
  have hr2sq : ∀ n, (r1 n) ^ 2 < 1 ∧ (r2 n) ^ 2 < 1 := by
    intro n
    constructor
    · apply exp_neg_sq_lt_one
      dsimp [a1]
      exact div_pos (mul_pos hT (by positivity)) (by exact_mod_cast hNpos n)
    · apply exp_neg_sq_lt_one
      dsimp [a2]
      exact div_pos (mul_pos hT (by positivity)) (by exact_mod_cast hNpos n)
  let c1 : ℝ := Real.exp (-(s₁ / 2))
  let c2 : ℝ := Real.exp (-((s₂ - s₁) / 2))
  have hc1pos : 0 < c1 := Real.exp_pos _
  have hc2pos : 0 < c2 := Real.exp_pos _
  have hc11 : c1 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc21 : c2 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let B1 : ℝ := (Real.sqrt (Real.pi * (1 - c1 ^ 2)))⁻¹
  let B2 : ℝ := (Real.sqrt (Real.pi * (1 - c2 ^ 2)))⁻¹
  have hB1nonneg : 0 ≤ B1 := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hB2nonneg : 0 ≤ B2 := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hev : ∀ᶠ n : ℕ in atTop, 0 < r1 n ∧ r1 n ≤ c1 ∧ 0 < r2 n ∧ r2 n ≤ c2 := by
    have h1 : ∀ᶠ n : ℕ in atTop, s₁ / 2 < a1 n :=
      ha1lim.eventually (eventually_gt_nhds (half_lt_self hs1))
    have h2 : ∀ᶠ n : ℕ in atTop, (s₂ - s₁) / 2 < a2 n :=
      ha2lim.eventually (eventually_gt_nhds (half_lt_self hs21))
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hrpos n |>.1, ?_, hrpos n |>.2, ?_⟩
    · dsimp [r1, c1]
      exact le_of_lt (Real.exp_lt_exp.mpr (by linarith))
    · dsimp [r2, c2]
      exact le_of_lt (Real.exp_lt_exp.mpr (by linarith))
  have hint : ∀ n : ℕ,
      (∫ q : ℝ × ℝ, F q ∂((pathMeasure x (fun _ : Fin (k n + 1 + (d n + 1) + e n) =>
        Real.exp (-T / ((k n + 1 + (d n + 1) + e n : ℕ) : ℝ)))).map
          (fun z : Fin (k n + 1 + (d n + 1) + e n + 1) → ℝ =>
            (z ⟨k n + 1, by omega⟩, z ⟨k n + 1 + (d n + 1), by omega⟩)))) =
        ∫ q : ℝ × ℝ,
          mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * F q
            ∂(volume.prod volume) := by
    intro n
    have hlaw := pathMeasure_uniform_pair hT (k n) (d n) (e n) x
    rw [hlaw]
    have hr1sq : (r1 n) ^ 2 < 1 := (hr2sq n).1
    have hr2sq' : (r2 n) ^ 2 < 1 := (hr2sq n).2
    exact integral_withDensity_mehlerKernel_pair hr1sq hr2sq' F
  have htarget :
      (∫ q : ℝ × ℝ, F q ∂((volume.prod volume).withDensity
        (fun q : ℝ × ℝ => ENNReal.ofReal
          (mehlerHeatKernel s₁ x q.1 * mehlerHeatKernel (s₂ - s₁) q.1 q.2)))) =
        ∫ q : ℝ × ℝ,
          mehlerKernel (Real.exp (-s₁)) x q.1 *
            mehlerKernel (Real.exp (-(s₂ - s₁))) q.1 q.2 * F q
            ∂(volume.prod volume) := by
    unfold mehlerHeatKernel
    exact integral_withDensity_mehlerKernel_pair (exp_neg_sq_lt_one hs1)
      (exp_neg_sq_lt_one hs21) F
  let bound : ℝ × ℝ → ℝ :=
    Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) (fun _ => C * (B1 * B2))
  have hrect : MeasurableSet (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hvol : (volume.prod volume) (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ≠ ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hbound_int : Integrable bound (volume.prod volume) := by
    rw [show bound = Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
      (fun _ => C * (B1 * B2)) from rfl, integrable_indicator_iff hrect]
    exact integrableOn_const hvol enorm_ne_top
  have hmeas_ev : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun q : ℝ × ℝ =>
        mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * F q)
      (volume.prod volume) := by
    apply Filter.Eventually.of_forall
    intro n
    have hK1 : Measurable (fun q : ℝ × ℝ => mehlerKernel (r1 n) x q.1) := by
      have hc : Continuous (fun q : ℝ × ℝ => mehlerKernel (r1 n) x q.1) := by
        unfold mehlerKernel
        fun_prop
      exact hc.measurable
    have hK2 : Measurable (fun q : ℝ × ℝ => mehlerKernel (r2 n) q.1 q.2) := by
      have hc : Continuous (fun q : ℝ × ℝ => mehlerKernel (r2 n) q.1 q.2) := by
        unfold mehlerKernel
        fun_prop
      exact hc.measurable
    exact ((hK1.mul hK2).mul hFmeas).aestronglyMeasurable
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume),
      ‖mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * F q‖ ≤ bound q := by
    filter_upwards [hev] with n hn
    apply Filter.Eventually.of_forall
    intro q
    have hk1 : mehlerKernel (r1 n) x q.1 ≤ B1 :=
      mehlerKernel_le_of_exp_bound hn.1 hn.2.1 hc11
    have hk2 : mehlerKernel (r2 n) q.1 q.2 ≤ B2 :=
      mehlerKernel_le_of_exp_bound hn.2.2.1 hn.2.2.2 hc21
    have hk1pos : 0 ≤ mehlerKernel (r1 n) x q.1 :=
      le_of_lt (mehlerKernel_pos (hr2sq n).1 x q.1)
    have hk2pos : 0 ≤ mehlerKernel (r2 n) q.1 q.2 :=
      le_of_lt (mehlerKernel_pos (hr2sq n).2 q.1 q.2)
    have hk12 : mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 ≤ B1 * B2 :=
      mul_le_mul hk1 hk2 hk2pos hB1nonneg
    have hk12pos : 0 ≤ mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 :=
      mul_nonneg hk1pos hk2pos
    have hnorm : ‖mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * F q‖ =
        mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * |F q| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk12pos]
    by_cases hq : q ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    · have hboundq : bound q = C * (B1 * B2) := by
        dsimp [bound]
        exact Set.indicator_of_mem hq _
      rw [hboundq, hnorm]
      calc mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * |F q|
          ≤ (B1 * B2) * C :=
            mul_le_mul hk12 (hFb q) (abs_nonneg _) (mul_nonneg hB1nonneg hB2nonneg)
        _ = C * (B1 * B2) := by ring
    · have hsupp : F q = 0 := by
        apply hFsupp
        have hnotmem : ¬ (q.1 ∈ Set.Icc (-R) R ∧ q.2 ∈ Set.Icc (-R) R) := by
          intro hq2
          exact hq (Set.mem_prod.mpr hq2)
        by_cases h1 : q.1 ∈ Set.Icc (-R) R
        · have h2 : q.2 ∉ Set.Icc (-R) R := fun h2 => hnotmem ⟨h1, h2⟩
          right
          have hnot : ¬ |q.2| ≤ R := by
            intro hle
            exact h2 (abs_le.mp hle)
          exact lt_of_not_ge hnot
        · left
          have hnot : ¬ |q.1| ≤ R := by
            intro hle
            exact h1 (abs_le.mp hle)
          exact lt_of_not_ge hnot
      have hbound0 : bound q = 0 := by
        dsimp [bound]
        exact Set.indicator_of_notMem hq _
      rw [hsupp, mul_zero, Real.norm_eq_abs, abs_zero, hbound0]
  have hlim_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), Tendsto (fun n : ℕ =>
      mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * F q) atTop
      (𝓝 (mehlerKernel (Real.exp (-s₁)) x q.1 *
        mehlerKernel (Real.exp (-(s₂ - s₁))) q.1 q.2 * F q)) := by
    apply Filter.Eventually.of_forall
    intro q
    have hk1 : Tendsto (fun n : ℕ => mehlerKernel (r1 n) x q.1) atTop
        (𝓝 (mehlerKernel (Real.exp (-s₁)) x q.1)) :=
      (continuousAt_mehlerKernel (Real.exp (-s₁)) x q.1
        (exp_neg_sq_lt_one hs1)).tendsto.comp hr1lim
    have hk2 : Tendsto (fun n : ℕ => mehlerKernel (r2 n) q.1 q.2) atTop
        (𝓝 (mehlerKernel (Real.exp (-(s₂ - s₁))) q.1 q.2)) :=
      (continuousAt_mehlerKernel (Real.exp (-(s₂ - s₁))) q.1 q.2
        (exp_neg_sq_lt_one hs21)).tendsto.comp hr2lim
    simpa using (hk1.mul hk2).mul_const (F q)
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume.prod volume)
    (F := fun n q =>
      mehlerKernel (r1 n) x q.1 * mehlerKernel (r2 n) q.1 q.2 * F q)
    (f := fun q =>
      mehlerKernel (Real.exp (-s₁)) x q.1 *
        mehlerKernel (Real.exp (-(s₂ - s₁))) q.1 q.2 * F q)
    (bound := bound) hmeas_ev hdom hbound_int hlim_ae
  rw [htarget]
  refine hconv.congr (fun n => ?_)
  rw [hint n]

/-- Density of the finite-time continuum Mehler bridge law.  For strictly increasing times
    `t 0 < ... < t r`, the joint density of the positions at those times is the product of the
    first Mehler heat kernel from `x` and the consecutive bridge kernels. -/
def contBridgeDensity (x : ℝ) {r : ℕ} (t : Fin (r + 1) → ℝ)
    (y : Fin (r + 1) → ℝ) : ℝ :=
  mehlerHeatKernel (t 0) x (y 0) *
    ∏ i : Fin r, mehlerHeatKernel (t i.succ - t i.castSucc) (y i.castSucc) (y i.succ)

/-- The finite-time continuum Mehler bridge law on `r + 1` ordered time slices. -/
noncomputable def contBridgeLaw (x : ℝ) {r : ℕ} (t : Fin (r + 1) → ℝ) :
    Measure (Fin (r + 1) → ℝ) :=
  (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))).withDensity
    (fun y => ENNReal.ofReal (contBridgeDensity x t y))

/-- Continuity of the Mehler heat kernel in both spatial arguments at fixed positive time. -/
lemma continuous_mehlerHeatKernel_pair {s : ℝ} (hs : 0 < s) :
    Continuous (fun p : ℝ × ℝ => mehlerHeatKernel s p.1 p.2) := by
  unfold mehlerHeatKernel mehlerKernel
  have hden : 0 < Real.pi * (1 - (Real.exp (-s)) ^ 2) := by
    apply mul_pos Real.pi_pos
    linarith [exp_neg_sq_lt_one hs]
  have hsqrt : Real.sqrt (Real.pi * (1 - (Real.exp (-s)) ^ 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  fun_prop (disch := assumption)

/-- Nonnegativity of the finite-time bridge density on strictly increasing positive times. -/
lemma contBridgeDensity_nonneg (x : ℝ) {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht0 : 0 < t 0) (ht : StrictMono t) (y : Fin (r + 1) → ℝ) :
    0 ≤ contBridgeDensity x t y := by
  unfold contBridgeDensity
  apply mul_nonneg (le_of_lt (mehlerHeatKernel_pos ht0 x (y 0)))
  apply Finset.prod_nonneg
  intro i _
  apply le_of_lt
  apply mehlerHeatKernel_pos
  exact sub_pos.mpr (ht (by simp))

/-- Measurability of the finite-time bridge density. -/
lemma measurable_contBridgeDensity (x : ℝ) {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht0 : 0 < t 0) (ht : StrictMono t) :
    Measurable (contBridgeDensity x t) := by
  unfold contBridgeDensity
  have hg0 : Measurable (fun y : Fin (r + 1) → ℝ => (x, y 0)) :=
    measurable_const.prodMk (measurable_pi_apply 0)
  have hfirst : Measurable (fun y : Fin (r + 1) → ℝ =>
      mehlerHeatKernel (t 0) x (y 0)) :=
    (continuous_mehlerHeatKernel_pair ht0).measurable.comp hg0
  have hprod : Measurable (fun y : Fin (r + 1) → ℝ =>
      ∏ i : Fin r, mehlerHeatKernel (t i.succ - t i.castSucc) (y i.castSucc) (y i.succ)) := by
    apply Finset.measurable_fun_prod
    intro i _
    have hΔ : 0 < t i.succ - t i.castSucc :=
      sub_pos.mpr (ht (by simp))
    have hgi : Measurable (fun y : Fin (r + 1) → ℝ =>
        (y i.castSucc, y i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    exact (continuous_mehlerHeatKernel_pair hΔ).measurable.comp hgi
  exact hfirst.mul hprod

/-- Splitting the last coordinate of the bridge density.  The last bridge factor separates
    from the density of the earlier time slices. -/
lemma contBridgeDensity_split_last {r : ℕ} (x : ℝ) (t : Fin (r + 2) → ℝ)
    (b : Fin (r + 1) → ℝ) (z : ℝ) :
    contBridgeDensity x t (Fin.snoc b z) =
      contBridgeDensity x (fun i : Fin (r + 1) => t i.castSucc) b *
        mehlerHeatKernel (t (Fin.last (r + 1)) - t (Fin.last r).castSucc)
          (b (Fin.last r)) z := by
  unfold contBridgeDensity
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc b z : Fin (r + 2) → ℝ) 0 = b 0 := by
    have hcast : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  have hprod : (∏ i : Fin r,
      mehlerHeatKernel
        (t i.castSucc.succ - t i.castSucc.castSucc)
        ((Fin.snoc b z : Fin (r + 2) → ℝ) i.castSucc.castSucc)
        ((Fin.snoc b z : Fin (r + 2) → ℝ) i.castSucc.succ)) =
      ∏ i : Fin r,
        mehlerHeatKernel (t i.succ.castSucc - t i.castSucc.castSucc)
          (b i.castSucc) (b i.succ) := by
    apply Finset.prod_congr rfl
    intro i _
    have h1 : (Fin.snoc b z : Fin (r + 2) → ℝ) i.castSucc.castSucc = b i.castSucc :=
      Fin.snoc_castSucc (α := fun _ : Fin (r + 2) => ℝ) (x := z) (p := b) (i := i.castSucc)
    have h2 : (Fin.snoc b z : Fin (r + 2) → ℝ) i.castSucc.succ = b i.succ := by
      have hidx : i.castSucc.succ = (i.succ).castSucc := rfl
      rw [hidx]
      exact Fin.snoc_castSucc (α := fun _ : Fin (r + 2) => ℝ) (x := z) (p := b)
        (i := i.succ)
    have htime : i.castSucc.succ = i.succ.castSucc := rfl
    rw [h1, h2, htime]
  have hlast : mehlerHeatKernel
      (t (Fin.last r).succ - t (Fin.last r).castSucc)
      ((Fin.snoc b z : Fin (r + 2) → ℝ) (Fin.last r).castSucc)
      ((Fin.snoc b z : Fin (r + 2) → ℝ) (Fin.last r).succ) =
      mehlerHeatKernel (t (Fin.last (r + 1)) - t (Fin.last r).castSucc)
        (b (Fin.last r)) z := by
    have h1 : (Fin.snoc b z : Fin (r + 2) → ℝ) (Fin.last r).castSucc = b (Fin.last r) :=
      Fin.snoc_castSucc (α := fun _ : Fin (r + 2) => ℝ) (x := z) (p := b)
        (i := Fin.last r)
    have h2 : (Fin.snoc b z : Fin (r + 2) → ℝ) (Fin.last r).succ = z := by
      have hidx : (Fin.last r).succ = Fin.last (r + 1) := rfl
      rw [hidx, Fin.snoc_last]
    have h3 : (Fin.last r).succ = Fin.last (r + 1) := rfl
    rw [h1, h2, h3]
  rw [h0]
  simp only [hprod, hlast]
  have h0t : t (Fin.castSucc (0 : Fin (r + 1))) = t 0 := rfl
  rw [h0t]
  ring

/-- The inverse last-coordinate splitting agrees with `Fin.snoc`. -/
lemma piFinSuccAbove_symm_last_eq_snoc {r : ℕ} (b : Fin (r + 1) → ℝ) (z : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
      (Fin.last (r + 1))).symm (z, b) = Fin.snoc b z := by
  ext j
  simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc]

/-- **Last-coordinate consistency of the finite-time continuum bridge laws.**  Marginalizing
    away the final time slice of `contBridgeLaw x t` gives the bridge law on the earlier
    slices.  The proof splits on the last coordinate, applies the kernel normalization, and
    rewrites the remaining density with `contBridgeDensity_split_last`. -/
theorem contBridgeLaw_marginal (x : ℝ) {r : ℕ} (t : Fin (r + 2) → ℝ)
    (ht0 : 0 < t 0) (ht : StrictMono t) :
    (contBridgeLaw x t).map (dropLast (N := r)) =
      contBridgeLaw x (fun i : Fin (r + 1) => t i.castSucc) := by
  classical
  let t' : Fin (r + 1) → ℝ := fun i => t i.castSucc
  have ht'0 : 0 < t' 0 := by dsimp [t']; exact ht0
  have ht'mono : StrictMono t' := by
    intro i j hij
    dsimp [t']
    apply ht
    simpa using hij
  let μbase : Measure (Fin (r + 2) → ℝ) :=
    Measure.pi (fun _ : Fin (r + 2) => (volume : Measure ℝ))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ) (Fin.last (r + 1))
  ext s hs
  rw [Measure.map_apply measurable_dropLast hs]
  dsimp [contBridgeLaw]
  rw [withDensity_apply _ (measurable_dropLast hs)]
  have hpre : dropLast ⁻¹' s = e ⁻¹' (Set.univ ×ˢ s) := by
    rw [dropLast_eq_snd]
    ext z
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [hpre]
  have hpre_meas : MeasurableSet (e ⁻¹' (Set.univ ×ˢ s)) :=
    (MeasurableSet.univ.prod hs).preimage e.measurable
  have hmap :
      (∫⁻ z in e ⁻¹' (Set.univ ×ˢ s), ENNReal.ofReal (contBridgeDensity x t z) ∂μbase) =
        ∫⁻ p, (Set.univ ×ˢ s).indicator
          (fun p => ENNReal.ofReal (contBridgeDensity x t (e.symm p))) p
          ∂(Measure.map e μbase) := by
    rw [← lintegral_indicator hpre_meas (fun z => ENNReal.ofReal (contBridgeDensity x t z))]
    rw [lintegral_map]
    · apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change (e ⁻¹' (Set.univ ×ˢ s)).indicator
            (fun z => ENNReal.ofReal (contBridgeDensity x t z)) z =
          (Set.univ ×ˢ s).indicator
            (fun p => ENNReal.ofReal (contBridgeDensity x t (e.symm p))) (e z)
        by_cases hz : z ∈ e ⁻¹' (Set.univ ×ˢ s)
        · rw [Set.indicator_of_mem hz]
          have hez : e z ∈ Set.univ ×ˢ s := hz
          rw [Set.indicator_of_mem hez]
          simp
        · rw [Set.indicator_of_notMem hz]
          have hez : e z ∉ Set.univ ×ˢ s := hz
          rw [Set.indicator_of_notMem hez])
    · exact (((measurable_contBridgeDensity x ht0 ht).ennreal_ofReal.comp
          e.symm.measurable).indicator (MeasurableSet.univ.prod hs))
    · exact e.measurable
  have hmp : Measure.map e μbase =
      (volume : Measure ℝ).prod
        (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))) := by
    dsimp [μbase, e]
    simpa using (measurePreserving_piFinSuccAbove
      (fun _ : Fin (r + 2) => (volume : Measure ℝ)) (Fin.last (r + 1))).map_eq
  rw [hmap, hmp]
  let F : ℝ × (Fin (r + 1) → ℝ) → ENNReal := fun p =>
    (Set.univ ×ˢ s).indicator
      (fun p => ENNReal.ofReal (contBridgeDensity x t (e.symm p))) p
  have hF_meas : Measurable F :=
    ((measurable_contBridgeDensity x ht0 ht).ennreal_ofReal.comp e.symm.measurable).indicator
      (MeasurableSet.univ.prod hs)
  change (∫⁻ p : ℝ × (Fin (r + 1) → ℝ), F p
    ∂((volume : Measure ℝ).prod
      (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))))) = _
  rw [lintegral_prod_symm (f := F) hF_meas.aemeasurable]
  change (∫⁻ b : Fin (r + 1) → ℝ,
      (∫⁻ z : ℝ, F (z, b) ∂volume)
      ∂(Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ)))) = _
  have hinner : ∀ b : Fin (r + 1) → ℝ,
      (∫⁻ z : ℝ, F (z, b) ∂volume) =
        s.indicator (fun b => ENNReal.ofReal (contBridgeDensity x t' b)) b := by
    intro b
    by_cases hb : b ∈ s
    · rw [Set.indicator_of_mem hb]
      have hF_eq : (fun z : ℝ => F (z, b)) =
          fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t (e.symm (z, b))) := by
        funext z
        dsimp [F]
        rw [Set.indicator_of_mem (show (z, b) ∈ Set.univ ×ˢ s by simp [hb])]
      rw [hF_eq]
      have hsplit : (fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t (e.symm (z, b)))) =
          fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t' b *
            mehlerHeatKernel (t (Fin.last (r + 1)) - t (Fin.last r).castSucc)
              (b (Fin.last r)) z) := by
        funext z
        rw [piFinSuccAbove_symm_last_eq_snoc]
        exact congrArg ENNReal.ofReal (contBridgeDensity_split_last x t b z)
      rw [hsplit]
      have hdensity_nonneg : 0 ≤ contBridgeDensity x t' b :=
        contBridgeDensity_nonneg x ht'0 ht'mono b
      have hmul : (fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t' b *
            mehlerHeatKernel (t (Fin.last (r + 1)) - t (Fin.last r).castSucc)
              (b (Fin.last r)) z)) =
          fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t' b) *
            ENNReal.ofReal (mehlerHeatKernel
              (t (Fin.last (r + 1)) - t (Fin.last r).castSucc) (b (Fin.last r)) z) := by
        funext z
        exact ENNReal.ofReal_mul hdensity_nonneg
      rw [hmul]
      have hKmeas : Measurable (fun z : ℝ =>
          ENNReal.ofReal (mehlerHeatKernel
            (t (Fin.last (r + 1)) - t (Fin.last r).castSucc) (b (Fin.last r)) z)) := by
        have hpos : 0 < t (Fin.last (r + 1)) - t (Fin.last r).castSucc :=
          sub_pos.mpr (ht (by simp))
        have hg : Measurable (fun z : ℝ => (b (Fin.last r), z)) :=
          measurable_const.prodMk measurable_id
        exact ((continuous_mehlerHeatKernel_pair hpos).measurable.comp hg).ennreal_ofReal
      rw [lintegral_const_mul _ hKmeas]
      have hKint : (∫⁻ z : ℝ, ENNReal.ofReal (mehlerHeatKernel
          (t (Fin.last (r + 1)) - t (Fin.last r).castSucc) (b (Fin.last r)) z) ∂volume) = 1 := by
        have hpos : 0 < t (Fin.last (r + 1)) - t (Fin.last r).castSucc :=
          sub_pos.mpr (ht (by simp))
        unfold mehlerHeatKernel
        exact mehlerKernel_lintegral (exp_neg_sq_lt_one hpos) (b (Fin.last r))
      rw [hKint, mul_one]
    · rw [Set.indicator_of_notMem hb]
      have hF_eq : (fun z : ℝ => F (z, b)) = fun _ : ℝ => 0 := by
        funext z
        dsimp [F]
        rw [Set.indicator_of_notMem (show (z, b) ∉ Set.univ ×ˢ s by simp [hb])]
      rw [hF_eq]
      simp
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  rw [withDensity_apply _ hs]

/-- **Total mass of the finite-time continuum bridge law.**  For positive strictly increasing
    times, `contBridgeLaw x t` is a probability measure. -/
theorem contBridgeLaw_univ (x : ℝ) : ∀ (r : ℕ) (t : Fin (r + 1) → ℝ),
    0 < t 0 → StrictMono t → contBridgeLaw x t Set.univ = 1 := by
  intro r
  induction r with
  | zero =>
      intro t ht0 ht
      dsimp [contBridgeLaw, contBridgeDensity]
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      simp only [Fin.prod_univ_zero, mul_one]
      let f : (Fin 1 → ℝ) → ENNReal := fun y =>
        ENNReal.ofReal (mehlerHeatKernel (t 0) x (y 0))
      have hf : Measurable f := by
        have hcont : Continuous (fun y : Fin 1 → ℝ =>
            mehlerHeatKernel (t 0) x (y 0)) :=
          (continuous_mehlerHeatKernel_pair ht0).comp
            (continuous_const.prodMk (continuous_apply 0))
        exact hcont.measurable.ennreal_ofReal
      have hp := measurePreserving_piUnique
        (fun _ : Fin 1 => (volume : Measure ℝ))
      rw [← hp.symm.lintegral_comp (f := f) hf]
      have hcomp : (fun y : ℝ => f ((MeasurableEquiv.piUnique
          (fun _ : Fin 1 => ℝ)).symm y)) =
          fun y : ℝ => ENNReal.ofReal (mehlerHeatKernel (t 0) x y) := by
        funext y
        simp [f]
      rw [hcomp]
      unfold mehlerHeatKernel
      exact mehlerKernel_lintegral (exp_neg_sq_lt_one ht0) x
  | succ r ih =>
      intro t ht0 ht
      let t' : Fin (r + 1) → ℝ := fun i => t i.castSucc
      have ht'0 : 0 < t' 0 := ht0
      have ht'mono : StrictMono t' := by
        intro i j hij
        exact ht (by simpa using hij)
      have hmap := contBridgeLaw_marginal x t ht0 ht
      calc
        (contBridgeLaw x t) Set.univ
            = (Measure.map (dropLast (N := r)) (contBridgeLaw x t)) Set.univ := by
                rw [Measure.map_apply measurable_dropLast MeasurableSet.univ]
                simp
          _ = (contBridgeLaw x t') Set.univ := by rw [hmap]
          _ = 1 := ih t' ht'0 ht'mono

/-- **Iterated last-coordinate consistency.**  Dropping any number `d` of final time slices
    leaves the continuum bridge law on the earlier slices. -/
theorem contBridgeLaw_marginal_iter (x : ℝ) {r : ℕ} :
    ∀ (d : ℕ) (t : Fin (r + d + 1) → ℝ),
      0 < t 0 → StrictMono t →
      (contBridgeLaw x t).map (dropLastIter (N := r) d) =
        contBridgeLaw x (fun j : Fin (r + 1) =>
          t (Fin.castLE (by omega : r + 1 ≤ r + d + 1) j)) := by
  intro d
  induction d with
  | zero =>
      intro t ht0 ht
      change Measure.map id (contBridgeLaw x t) = _
      rw [Measure.map_id]
      congr 1
  | succ d ih =>
      intro t ht0 ht
      let t' : Fin (r + d + 1) → ℝ := fun i => t i.castSucc
      have ht'0 : 0 < t' 0 := ht0
      have ht'mono : StrictMono t' := by
        intro i j hij
        exact ht (by simpa using hij)
      change Measure.map (dropLastIter (N := r) d ∘ dropLast (N := r + d))
        (contBridgeLaw x t) = _
      rw [← Measure.map_map (measurable_dropLastIter (N := r) d)
        (measurable_dropLast (N := r + d))]
      rw [contBridgeLaw_marginal x t ht0 ht]
      change Measure.map (dropLastIter (N := r) d) (contBridgeLaw x t') = _
      exact ih t' ht'0 ht'mono


/-- The projection deleting coordinate `j`. -/
def dropCoord {n : ℕ} (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) → (Fin n → ℝ) :=
  fun y i => y (j.succAbove i)

lemma measurable_dropCoord {n : ℕ} (j : Fin (n + 1)) : Measurable (dropCoord j) := by
  exact measurable_pi_lambda _ (fun i => measurable_pi_apply (j.succAbove i))

lemma dropCoord_eq_snd {n : ℕ} (j : Fin (n + 1)) :
    dropCoord (n := n) j = fun z : Fin (n + 1) → ℝ =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j z).2 := by
  funext z i
  simp [dropCoord, MeasurableEquiv.piFinSuccAbove, Fin.removeNth]

lemma piFinSuccAbove_symm_apply_succAbove {n : ℕ} (j : Fin (n + 1))
    (b : Fin n → ℝ) (z : ℝ) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm
        (z, b) (j.succAbove k) = b k := by
  simp [MeasurableEquiv.piFinSuccAbove]

lemma piFinSuccAbove_symm_apply_self {n : ℕ} (j : Fin (n + 1))
    (b : Fin n → ℝ) (z : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm (z, b) j = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

lemma strictMono_succAbove {n : ℕ} (j : Fin (n + 1)) : StrictMono j.succAbove := by
  intro a b hab
  unfold Fin.succAbove
  by_cases ha : Fin.castSucc a < j <;> by_cases hb : Fin.castSucc b < j
  · rw [if_pos ha, if_pos hb]
    exact Fin.castSucc_lt_castSucc_iff.mpr hab
  · rw [if_pos ha, if_neg hb]
    exact Fin.lt_def.mpr (by
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [Fin.lt_def] at hab
      omega)
  · exact absurd (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hab) hb) ha
  · rw [if_neg ha, if_neg hb]
    exact Fin.succ_lt_succ_iff.mpr hab

lemma lintegral_mehlerHeatKernel_mul {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫⁻ z : ℝ, ENNReal.ofReal (mehlerHeatKernel s x z * mehlerHeatKernel t z y)
      ∂volume) = ENNReal.ofReal (mehlerHeatKernel (s + t) x y) := by
  unfold mehlerHeatKernel
  have h := lintegral_mehlerKernel_mul (ρ := Real.exp (-s)) (σ := Real.exp (-t))
    (x := x) (y := y) (exp_neg_sq_lt_one hs) (exp_neg_sq_lt_one ht)
  rw [h]
  have hparam : Real.exp (-s) * Real.exp (-t) = Real.exp (-(s + t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hparam]

lemma contBridgeDensity_piFinSuccAbove_interior {r : ℕ} (x : ℝ)
    (t : Fin (r + 3) → ℝ) (ht : StrictMono t) (i : Fin (r + 1))
    (b : Fin (r + 2) → ℝ) (z : ℝ) :
    contBridgeDensity x t
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 3) => ℝ)
          (i.succ.castSucc)).symm (z, b)) =
      contBridgeDensity x (fun k : Fin (r + 2) => t ((i.succ.castSucc).succAbove k)) b *
        ((mehlerHeatKernel (t (i.succ.castSucc) - t (i.castSucc.castSucc))
            (b i.castSucc) z *
          mehlerHeatKernel (t (i.succ.succ) - t (i.succ.castSucc)) z (b i.succ)) /
          mehlerHeatKernel (t (i.succ.succ) - t (i.castSucc.castSucc))
            (b i.castSucc) (b i.succ)) := by
  classical
  set j : Fin (r + 3) := i.succ.castSucc
  set a : Fin (r + 3) := i.castSucc.castSucc
  set s : Fin (r + 3) := i.succ.succ
  set t' : Fin (r + 2) → ℝ := fun k => t (j.succAbove k)
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 3) => ℝ) j
  let y : Fin (r + 3) → ℝ := eqv.symm (z, b)
  have hsucc0 : j.succAbove (0 : Fin (r + 2)) = 0 := by
    have hlt : (Fin.castSucc (0 : Fin (r + 2))) < j := by
      rw [Fin.lt_def]
      simp [j]
    rw [Fin.succAbove_of_castSucc_lt j 0 hlt]
    ext
    simp
  have hfirst : mehlerHeatKernel (t 0) x (y 0) =
      mehlerHeatKernel (t' 0) x (b 0) := by
    have ht0' : t' 0 = t 0 := by
      dsimp [t']
      rw [hsucc0]
    have hy0 : y 0 = b 0 := by
      dsimp [y]
      rw [← hsucc0]
      exact piFinSuccAbove_symm_apply_succAbove j b z 0
    rw [ht0', hy0]
  -- the left and right edges of the split product
  have hleft_eq : mehlerHeatKernel (t (i.castSucc : Fin (r + 2)).succ -
        t (i.castSucc : Fin (r + 2)).castSucc)
        (y (i.castSucc : Fin (r + 2)).castSucc) (y (i.castSucc : Fin (r + 2)).succ) =
      mehlerHeatKernel (t j - t a) (b i.castSucc) z := by
    have hjc : (i.castSucc : Fin (r + 2)).succ = j := by
      apply Fin.ext
      simp [j, Fin.val_succ, Fin.val_castSucc]
    have hjcc : (i.castSucc : Fin (r + 2)).castSucc = a := rfl
    have hja : j.succAbove (i.castSucc : Fin (r + 2)) = a := by
      rw [show j = (i.succ).castSucc from rfl]
      rw [Fin.succAbove_castSucc_of_lt i.succ i.castSucc
        (by exact Fin.castSucc_lt_succ)]
    have hya : y a = b i.castSucc := by
      dsimp [y]
      rw [← hja]
      exact piFinSuccAbove_symm_apply_succAbove j b z i.castSucc
    have hyj : y j = z := by
      dsimp [y]
      exact piFinSuccAbove_symm_apply_self j b z
    rw [hjc, hjcc, hya, hyj]
  have hright_eq : mehlerHeatKernel (t (i.succ : Fin (r + 2)).succ -
        t (i.succ : Fin (r + 2)).castSucc)
        (y (i.succ : Fin (r + 2)).castSucc) (y (i.succ : Fin (r + 2)).succ) =
      mehlerHeatKernel (t s - t j) z (b i.succ) := by
    have hsc : (i.succ : Fin (r + 2)).castSucc = j := rfl
    have hss : (i.succ : Fin (r + 2)).succ = s := by
      apply Fin.ext
      simp [s, Fin.val_succ]
    have hjs : j.succAbove (i.succ : Fin (r + 2)) = s := by
      rw [show j = (i.succ).castSucc from rfl]
      rw [Fin.succAbove_castSucc_of_le i.succ i.succ le_rfl]
    have hys : y s = b i.succ := by
      dsimp [y]
      rw [← hjs]
      exact piFinSuccAbove_symm_apply_succAbove j b z i.succ
    have hyj : y j = z := by
      dsimp [y]
      exact piFinSuccAbove_symm_apply_self j b z
    rw [hss, hsc, hyj, hys]
  -- tail edges agree
  have htail_edge : ∀ m : Fin r,
      mehlerHeatKernel
          (t ((i.castSucc).succAbove (i.succAbove m)).succ -
            t ((i.castSucc).succAbove (i.succAbove m)).castSucc)
          (y ((i.castSucc).succAbove (i.succAbove m)).castSucc)
          (y ((i.castSucc).succAbove (i.succAbove m)).succ) =
      mehlerHeatKernel
          (t' (i.succAbove m).succ - t' (i.succAbove m).castSucc)
          (b (i.succAbove m).castSucc) (b (i.succAbove m).succ) := by
    intro m
    set k : Fin (r + 1) := i.succAbove m
    set e : Fin (r + 2) := (i.castSucc).succAbove k
    have hne : k ≠ i := Fin.succAbove_ne i m
    have hcast : e.castSucc = j.succAbove k.castSucc := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : e = k.castSucc := by
          dsimp [e]
          exact Fin.succAbove_castSucc_of_lt i k hlt
        rw [he]
        have hlt' : k.castSucc < i.succ := by
          rw [Fin.lt_def]
          simp only [Fin.val_castSucc, Fin.val_succ]
          have := hlt
          rw [Fin.lt_def] at this
          omega
        rw [show j = (i.succ).castSucc from rfl,
          Fin.succAbove_castSucc_of_lt i.succ k.castSucc hlt']
      · have he : e = k.succ := by
          dsimp [e]
          exact Fin.succAbove_castSucc_of_le i k (le_of_lt hgt)
        rw [he]
        have hle' : (i.succ).castSucc ≤ (k.castSucc).castSucc := by
          rw [Fin.le_def]
          simp only [Fin.val_castSucc, Fin.val_succ]
          have := hgt
          rw [Fin.lt_def] at this
          omega
        rw [show j = (i.succ).castSucc from rfl,
          Fin.succAbove_of_le_castSucc j k.castSucc hle']
        apply Fin.ext
        simp
    have hsucc_eq : e.succ = j.succAbove k.succ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : e = k.castSucc := by
          dsimp [e]
          exact Fin.succAbove_castSucc_of_lt i k hlt
        rw [he]
        have hlt' : (k.succ : Fin (r + 2)).castSucc < j := by
          rw [Fin.lt_def]
          dsimp [j]
          have := hlt
          rw [Fin.lt_def] at this
          omega
        rw [Fin.succAbove_of_castSucc_lt j k.succ hlt']
        apply Fin.ext
        simp
      · have he : e = k.succ := by
          dsimp [e]
          exact Fin.succAbove_castSucc_of_le i k (le_of_lt hgt)
        rw [he]
        have hle' : j ≤ (k.succ : Fin (r + 2)).castSucc := by
          rw [Fin.le_def]
          dsimp [j]
          have := hgt
          rw [Fin.lt_def] at this
          omega
        rw [show j = (i.succ).castSucc from rfl,
          Fin.succAbove_castSucc_of_le i.succ (k.succ) (by
            rw [Fin.le_def]
            simp only [Fin.val_succ]
            have := hgt
            rw [Fin.lt_def] at this
            omega)]
    have htc : t' k.castSucc = t e.castSucc := by
      dsimp [t', e, k]
      rw [hcast]
    have hts : t' k.succ = t e.succ := by
      dsimp [t', e, k]
      rw [hsucc_eq]
    have hyc : y e.castSucc = b k.castSucc := by
      dsimp [y]
      rw [hcast]
      exact piFinSuccAbove_symm_apply_succAbove j b z k.castSucc
    have hys : y e.succ = b k.succ := by
      dsimp [y]
      rw [hsucc_eq]
      exact piFinSuccAbove_symm_apply_succAbove j b z k.succ
    dsimp [k, e] at *
    rw [htc, hts, hyc, hys]
  have hmerged_pos : 0 < mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ) := by
    have has : a < s := by
      rw [Fin.lt_def]
      simp only [a, s, Fin.val_castSucc, Fin.val_succ]
      omega
    exact mehlerHeatKernel_pos (sub_pos.mpr (ht has)) (b i.castSucc) (b i.succ)
  have hmerged_ne : mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ) ≠ 0 :=
    ne_of_gt hmerged_pos
  -- unfold and rewrite both products
  unfold contBridgeDensity
  change mehlerHeatKernel (t 0) x (y 0) *
      (∏ e : Fin (r + 2),
        mehlerHeatKernel (t e.succ - t e.castSucc) (y e.castSucc) (y e.succ)) =
    mehlerHeatKernel (t' 0) x (b 0) *
      (∏ k : Fin (r + 1),
        mehlerHeatKernel (t' k.succ - t' k.castSucc) (b k.castSucc) (b k.succ)) *
      ((mehlerHeatKernel (t j - t a) (b i.castSucc) z *
        mehlerHeatKernel (t s - t j) z (b i.succ)) /
        mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ))
  rw [hfirst]
  let f : Fin (r + 2) → ℝ := fun e =>
    mehlerHeatKernel (t e.succ - t e.castSucc) (y e.castSucc) (y e.succ)
  let g : Fin (r + 1) → ℝ := fun k =>
    mehlerHeatKernel (t' k.succ - t' k.castSucc) (b k.castSucc) (b k.succ)
  change mehlerHeatKernel (t' 0) x (b 0) * (∏ e : Fin (r + 2), f e) =
    mehlerHeatKernel (t' 0) x (b 0) * (∏ k : Fin (r + 1), g k) *
      ((mehlerHeatKernel (t j - t a) (b i.castSucc) z *
        mehlerHeatKernel (t s - t j) z (b i.succ)) /
        mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ))
  have hf_left : f (i.castSucc) =
      mehlerHeatKernel (t j - t a) (b i.castSucc) z := by
    dsimp [f]
    exact hleft_eq
  have hf_right : f ((i.castSucc).succAbove i) =
      mehlerHeatKernel (t s - t j) z (b i.succ) := by
    rw [Fin.succAbove_castSucc_self]
    dsimp [f]
    exact hright_eq
  have hg_i : g i =
      mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ) := by
    dsimp [g]
    have ht1 : t' i.castSucc = t a := by
      dsimp [t']
      have hja : j.succAbove (i.castSucc : Fin (r + 2)) = a := by
        rw [show j = (i.succ).castSucc from rfl,
          Fin.succAbove_castSucc_of_lt i.succ i.castSucc (Fin.castSucc_lt_succ)]
      rw [hja]
    have ht2 : t' i.succ = t s := by
      dsimp [t']
      have hjs : j.succAbove (i.succ : Fin (r + 2)) = s := by
        rw [show j = (i.succ).castSucc from rfl,
          Fin.succAbove_castSucc_of_le i.succ i.succ le_rfl]
      rw [hjs]
    rw [ht1, ht2]
  have hf_split : (∏ e : Fin (r + 2), f e) =
      f (i.castSucc) *
        ∏ k : Fin (r + 1), f ((i.castSucc).succAbove k) := by
    rw [Fin.prod_univ_succAbove]
  have hf_split2 : (∏ k : Fin (r + 1), f ((i.castSucc).succAbove k)) =
      f ((i.castSucc).succAbove i) *
        ∏ m : Fin r, f ((i.castSucc).succAbove (i.succAbove m)) := by
    rw [Fin.prod_univ_succAbove]
  have hg_split : (∏ k : Fin (r + 1), g k) =
      g i * ∏ m : Fin r, g (i.succAbove m) := by
    rw [Fin.prod_univ_succAbove]
  have htail : (∏ m : Fin r, f ((i.castSucc).succAbove (i.succAbove m))) =
      ∏ m : Fin r, g (i.succAbove m) := by
    apply Finset.prod_congr rfl
    intro m hm
    dsimp [f, g]
    exact htail_edge m
  rw [hf_split, hf_split2, hg_split, htail, hf_left, hf_right, hg_i]
  field_simp [hmerged_ne]


/-- **Interior-coordinate consistency of the finite-time continuum bridge laws.**  Deleting an
    interior time slice merges the two adjacent Mehler heat kernels by the heat-kernel semigroup
    law. -/
theorem contBridgeLaw_marginal_interior (x : ℝ) {r : ℕ} (t : Fin (r + 3) → ℝ)
    (ht0 : 0 < t 0) (ht : StrictMono t) (i : Fin (r + 1)) :
    (contBridgeLaw x t).map (dropCoord (n := r + 2) (i.succ.castSucc)) =
      contBridgeLaw x (fun k : Fin (r + 2) => t ((i.succ.castSucc).succAbove k)) := by
  classical
  set j : Fin (r + 3) := i.succ.castSucc
  set a : Fin (r + 3) := i.castSucc.castSucc
  set s : Fin (r + 3) := i.succ.succ
  set t' : Fin (r + 2) → ℝ := fun k => t (j.succAbove k)
  have ht'0 : 0 < t' 0 := by
    have hsucc0 : j.succAbove (0 : Fin (r + 2)) = 0 := by
      have hlt : (Fin.castSucc (0 : Fin (r + 2))) < j := by
        rw [Fin.lt_def]
        simp [j]
      rw [Fin.succAbove_of_castSucc_lt j 0 hlt]
      ext
      simp
    dsimp [t']
    rw [hsucc0]
    exact ht0
  have ht'mono : StrictMono t' := by
    intro u v huv
    dsimp [t']
    exact ht (strictMono_succAbove j huv)
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 3) => ℝ) j
  let μbase : Measure (Fin (r + 3) → ℝ) :=
    Measure.pi (fun _ : Fin (r + 3) => (volume : Measure ℝ))
  ext set hs
  rw [Measure.map_apply (measurable_dropCoord j) hs]
  dsimp [contBridgeLaw]
  rw [withDensity_apply _ ((measurable_dropCoord j) hs)]
  have hpre : dropCoord j ⁻¹' set = eqv ⁻¹' (Set.univ ×ˢ set) := by
    rw [dropCoord_eq_snd j]
    ext z
    simp [eqv, MeasurableEquiv.piFinSuccAbove]
  rw [hpre]
  have hpre_meas : MeasurableSet (eqv ⁻¹' (Set.univ ×ˢ set)) :=
    (MeasurableSet.univ.prod hs).preimage eqv.measurable
  have hmap :
      (∫⁻ z in eqv ⁻¹' (Set.univ ×ˢ set),
          ENNReal.ofReal (contBridgeDensity x t z) ∂μbase) =
        ∫⁻ p, (Set.univ ×ˢ set).indicator
          (fun p => ENNReal.ofReal (contBridgeDensity x t (eqv.symm p))) p
          ∂(Measure.map eqv μbase) := by
    rw [← lintegral_indicator hpre_meas
      (fun z => ENNReal.ofReal (contBridgeDensity x t z))]
    rw [lintegral_map]
    · apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change (eqv ⁻¹' (Set.univ ×ˢ set)).indicator
            (fun z => ENNReal.ofReal (contBridgeDensity x t z)) z =
          (Set.univ ×ˢ set).indicator
            (fun p => ENNReal.ofReal (contBridgeDensity x t (eqv.symm p))) (eqv z)
        by_cases hz : z ∈ eqv ⁻¹' (Set.univ ×ˢ set)
        · rw [Set.indicator_of_mem hz]
          have hez : eqv z ∈ Set.univ ×ˢ set := hz
          rw [Set.indicator_of_mem hez]
          simp
        · rw [Set.indicator_of_notMem hz]
          have hez : eqv z ∉ Set.univ ×ˢ set := hz
          rw [Set.indicator_of_notMem hez])
    · exact (((measurable_contBridgeDensity x ht0 ht).ennreal_ofReal.comp
          eqv.symm.measurable).indicator (MeasurableSet.univ.prod hs))
    · exact eqv.measurable
  have hmp : Measure.map eqv μbase =
      (volume : Measure ℝ).prod
        (Measure.pi (fun _ : Fin (r + 2) => (volume : Measure ℝ))) := by
    dsimp [μbase, eqv]
    simpa using (measurePreserving_piFinSuccAbove
      (fun _ : Fin (r + 3) => (volume : Measure ℝ)) j).map_eq
  rw [hmap, hmp]
  let F : ℝ × (Fin (r + 2) → ℝ) → ENNReal := fun p =>
    (Set.univ ×ˢ set).indicator
      (fun p => ENNReal.ofReal (contBridgeDensity x t (eqv.symm p))) p
  have hF_meas : Measurable F :=
    ((measurable_contBridgeDensity x ht0 ht).ennreal_ofReal.comp
      eqv.symm.measurable).indicator (MeasurableSet.univ.prod hs)
  change (∫⁻ p : ℝ × (Fin (r + 2) → ℝ), F p
    ∂((volume : Measure ℝ).prod
      (Measure.pi (fun _ : Fin (r + 2) => (volume : Measure ℝ))))) = _
  rw [lintegral_prod_symm (f := F) hF_meas.aemeasurable]
  change (∫⁻ b : Fin (r + 2) → ℝ,
      (∫⁻ z : ℝ, F (z, b) ∂volume)
      ∂(Measure.pi (fun _ : Fin (r + 2) => (volume : Measure ℝ)))) = _
  have hleft_pos : 0 < t j - t a := by
    apply sub_pos.mpr
    apply ht
    rw [Fin.lt_def]
    simp only [a, j, Fin.val_castSucc, Fin.val_succ]
    omega
  have hright_pos : 0 < t s - t j := by
    apply sub_pos.mpr
    apply ht
    rw [Fin.lt_def]
    simp only [s, j, Fin.val_castSucc, Fin.val_succ]
    omega
  have hmerged_pos_t : 0 < t s - t a := by
    apply sub_pos.mpr
    apply ht
    rw [Fin.lt_def]
    simp only [s, a, Fin.val_castSucc, Fin.val_succ]
    omega
  have hinner : ∀ b : Fin (r + 2) → ℝ,
      (∫⁻ z : ℝ, F (z, b) ∂volume) =
        set.indicator (fun b => ENNReal.ofReal (contBridgeDensity x t' b)) b := by
    intro b
    by_cases hb : b ∈ set
    · rw [Set.indicator_of_mem hb]
      have hF_eq : (fun z : ℝ => F (z, b)) =
          fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t (eqv.symm (z, b))) := by
        funext z
        dsimp [F]
        rw [Set.indicator_of_mem (show (z, b) ∈ Set.univ ×ˢ set by simp [hb])]
      rw [hF_eq]
      have hdens_split :
          (fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t (eqv.symm (z, b)))) =
            fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t' b) *
              ENNReal.ofReal
                ((mehlerHeatKernel (t j - t a) (b i.castSucc) z *
                  mehlerHeatKernel (t s - t j) z (b i.succ)) /
                  mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ)) := by
        funext z
        have hd := contBridgeDensity_piFinSuccAbove_interior x t ht i b z
        have hdens_nonneg : 0 ≤ contBridgeDensity x t' b :=
          contBridgeDensity_nonneg x ht'0 ht'mono b
        rw [show eqv.symm (z, b) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 3) => ℝ)
              (i.succ.castSucc)).symm (z, b) from rfl]
        rw [show t' = fun k : Fin (r + 2) =>
            t ((i.succ.castSucc).succAbove k) from rfl]
        rw [hd]
        exact ENNReal.ofReal_mul hdens_nonneg
      rw [hdens_split]
      have hnum_meas : Measurable (fun z : ℝ =>
          ENNReal.ofReal
            (mehlerHeatKernel (t j - t a) (b i.castSucc) z *
              mehlerHeatKernel (t s - t j) z (b i.succ))) := by
        have hc1 : Continuous (fun z : ℝ => mehlerHeatKernel (t j - t a)
            (b i.castSucc) z) :=
          (continuous_mehlerHeatKernel_pair hleft_pos).comp
            (continuous_const.prodMk continuous_id)
        have hc2 : Continuous (fun z : ℝ => mehlerHeatKernel (t s - t j)
            z (b i.succ)) :=
          (continuous_mehlerHeatKernel_pair hright_pos).comp
            (continuous_id.prodMk continuous_const)
        exact (hc1.mul hc2).measurable.ennreal_ofReal
      have hratio_meas : Measurable (fun z : ℝ =>
          ENNReal.ofReal
            ((mehlerHeatKernel (t j - t a) (b i.castSucc) z *
              mehlerHeatKernel (t s - t j) z (b i.succ)) /
              mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ))) := by
        have hc1 : Continuous (fun z : ℝ => mehlerHeatKernel (t j - t a)
            (b i.castSucc) z) :=
          (continuous_mehlerHeatKernel_pair hleft_pos).comp
            (continuous_const.prodMk continuous_id)
        have hc2 : Continuous (fun z : ℝ => mehlerHeatKernel (t s - t j)
            z (b i.succ)) :=
          (continuous_mehlerHeatKernel_pair hright_pos).comp
            (continuous_id.prodMk continuous_const)
        have hcont : Continuous (fun z : ℝ =>
            (mehlerHeatKernel (t j - t a) (b i.castSucc) z *
              mehlerHeatKernel (t s - t j) z (b i.succ)) /
              mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ)) :=
          (hc1.mul hc2).div_const _
        exact hcont.measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hratio_meas]
      have hIntegral : (∫⁻ z : ℝ, ENNReal.ofReal
          ((mehlerHeatKernel (t j - t a) (b i.castSucc) z *
            mehlerHeatKernel (t s - t j) z (b i.succ)) /
            mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ)) ∂volume) = 1 := by
        have hMpos : 0 < mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ) :=
          mehlerHeatKernel_pos hmerged_pos_t _ _
        have hMne : mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ) ≠ 0 :=
          ne_of_gt hMpos
        have hfun : (fun z : ℝ => ENNReal.ofReal
            ((mehlerHeatKernel (t j - t a) (b i.castSucc) z *
              mehlerHeatKernel (t s - t j) z (b i.succ)) /
              mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ))) =
            fun z : ℝ => ENNReal.ofReal
              (mehlerHeatKernel (t s - t a) (b i.castSucc) (b i.succ))⁻¹ *
              ENNReal.ofReal
                (mehlerHeatKernel (t j - t a) (b i.castSucc) z *
                  mehlerHeatKernel (t s - t j) z (b i.succ)) := by
          funext z
          rw [div_eq_mul_inv]
          rw [ENNReal.ofReal_mul (mul_nonneg
            (le_of_lt (mehlerHeatKernel_pos hleft_pos _ _))
            (le_of_lt (mehlerHeatKernel_pos hright_pos _ _)))]
          rw [mul_comm]
        rw [hfun, lintegral_const_mul _ hnum_meas]
        have hsum : (t j - t a) + (t s - t j) = t s - t a := by ring
        have hInt := lintegral_mehlerHeatKernel_mul (x := b i.castSucc) (y := b i.succ)
          hleft_pos hright_pos
        rw [hsum] at hInt
        rw [hInt]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hMpos))]
        rw [inv_mul_cancel₀ hMne]
        simp
      rw [hIntegral, mul_one]
    · rw [Set.indicator_of_notMem hb]
      have hF_eq : (fun z : ℝ => F (z, b)) = fun _ : ℝ => 0 := by
        funext z
        dsimp [F]
        rw [Set.indicator_of_notMem (show (z, b) ∉ Set.univ ×ˢ set by simp [hb])]
      rw [hF_eq]
      simp
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  rw [withDensity_apply _ hs]

/-- Splitting the bridge density at coordinate `0`. -/
lemma contBridgeDensity_piFinSuccAbove_zero {r : ℕ} (x : ℝ)
    (t : Fin (r + 2) → ℝ) (ht : StrictMono t) (ht0 : 0 < t 0)
    (b : Fin (r + 1) → ℝ) (z : ℝ) :
    contBridgeDensity x t
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
          (0 : Fin (r + 2))).symm (z, b)) =
      contBridgeDensity x (fun k : Fin (r + 1) => t (k.succ)) b *
        ((mehlerHeatKernel (t 0) x z *
          mehlerHeatKernel (t 1 - t 0) z (b 0)) /
          mehlerHeatKernel (t 1) x (b 0)) := by
  classical
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
    (0 : Fin (r + 2))
  let y : Fin (r + 2) → ℝ := eqv.symm (z, b)
  have hy0 : y 0 = z := by
    dsimp [y]
    exact piFinSuccAbove_symm_apply_self 0 b z
  have hysucc : ∀ k : Fin (r + 1), y k.succ = b k := by
    intro k
    dsimp [y]
    have h := piFinSuccAbove_symm_apply_succAbove (n := r + 1) (0 : Fin (r + 2)) b z k
    rw [show (0 : Fin (r + 2)).succAbove k = k.succ from rfl] at h
    exact h
  have hfirst : mehlerHeatKernel (t 0) x (y 0) =
      mehlerHeatKernel (t 0) x z := by rw [hy0]
  have hmerged_pos : 0 < mehlerHeatKernel (t 1) x (b 0) := by
    have h01 : (0 : Fin (r + 2)) < 1 := by
      rw [Fin.lt_def]
      exact Fin.zero_lt_one
    have ht1 : 0 < t 1 := lt_of_lt_of_le ht0 (le_of_lt (ht h01))
    exact mehlerHeatKernel_pos ht1 x (b 0)
  have hmerged_ne : mehlerHeatKernel (t 1) x (b 0) ≠ 0 := ne_of_gt hmerged_pos
  unfold contBridgeDensity
  change mehlerHeatKernel (t 0) x (y 0) *
      (∏ e : Fin (r + 1),
        mehlerHeatKernel (t e.succ - t e.castSucc) (y e.castSucc) (y e.succ)) =
    mehlerHeatKernel (t ((0 : Fin (r + 1)).succ : Fin (r + 2))) x (b 0) *
      (∏ k : Fin r,
        mehlerHeatKernel (t k.succ.succ - t k.castSucc.succ)
          (b k.castSucc) (b k.succ)) *
      ((mehlerHeatKernel (t 0) x z *
        mehlerHeatKernel (t 1 - t 0) z (b 0)) /
        mehlerHeatKernel (t 1) x (b 0))
  rw [hfirst]
  have hfirst' : mehlerHeatKernel (t ((0 : Fin (r + 1)).succ : Fin (r + 2))) x (b 0) =
      mehlerHeatKernel (t 1) x (b 0) := by
    congr 2
  rw [hfirst']
  let f : Fin (r + 1) → ℝ := fun e =>
    mehlerHeatKernel (t e.succ - t e.castSucc) (y e.castSucc) (y e.succ)
  let g : Fin r → ℝ := fun k =>
    mehlerHeatKernel (t k.succ.succ - t k.castSucc.succ)
      (b k.castSucc) (b k.succ)
  change mehlerHeatKernel (t 0) x z * (∏ e : Fin (r + 1), f e) =
    mehlerHeatKernel (t 1) x (b 0) * (∏ k : Fin r, g k) *
      ((mehlerHeatKernel (t 0) x z *
        mehlerHeatKernel (t 1 - t 0) z (b 0)) /
        mehlerHeatKernel (t 1) x (b 0))
  have hf_zero : f 0 =
      mehlerHeatKernel (t 1 - t 0) z (b 0) := by
    dsimp [f]
    have h1 : (1 : Fin (r + 2)) = (0 : Fin (r + 1)).succ := by
      apply Fin.ext
      simp
    rw [hy0, h1, hysucc 0]
  have hf_tail : ∀ k : Fin r, f k.succ = g k := by
    intro k
    dsimp [f, g]
    rw [hysucc k.castSucc, hysucc k.succ]
  have hf_split : (∏ e : Fin (r + 1), f e) =
      f 0 * ∏ k : Fin r, f k.succ := by
    rw [Fin.prod_univ_succ]
  rw [hf_split]
  have htail : (∏ k : Fin r, f k.succ) = ∏ k : Fin r, g k := by
    apply Finset.prod_congr rfl
    intro k hk
    exact hf_tail k
  rw [htail, hf_zero]
  field_simp [hmerged_ne]

/-- **First-coordinate consistency of the finite-time continuum bridge laws.**  Deleting the
    first time slice merges the starting kernel with the first bridge kernel by the heat-kernel
    semigroup law. -/
theorem contBridgeLaw_marginal_zero (x : ℝ) {r : ℕ} (t : Fin (r + 2) → ℝ)
    (ht0 : 0 < t 0) (ht : StrictMono t) :
    (contBridgeLaw x t).map (dropCoord (n := r + 1) (0 : Fin (r + 2))) =
      contBridgeLaw x (fun k : Fin (r + 1) => t k.succ) := by
  classical
  set t' : Fin (r + 1) → ℝ := fun k => t k.succ
  have h01 : (0 : Fin (r + 2)) < 1 := by
    rw [Fin.lt_def]
    exact Fin.zero_lt_one
  have ht'0 : 0 < t' 0 := by
    dsimp [t']
    have h : (1 : Fin (r + 2)) = (0 : Fin (r + 1)).succ := by
      apply Fin.ext
      simp
    rw [h]
    exact lt_of_lt_of_le ht0 (le_of_lt (ht h01))
  have ht'mono : StrictMono t' := by
    intro u v huv
    dsimp [t']
    apply ht
    rw [Fin.lt_def] at huv ⊢
    simp only [Fin.val_succ]
    omega
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
    (0 : Fin (r + 2))
  let μbase : Measure (Fin (r + 2) → ℝ) :=
    Measure.pi (fun _ : Fin (r + 2) => (volume : Measure ℝ))
  ext set hs
  rw [Measure.map_apply (measurable_dropCoord (0 : Fin (r + 2))) hs]
  dsimp [contBridgeLaw]
  rw [withDensity_apply _ ((measurable_dropCoord (0 : Fin (r + 2))) hs)]
  have hpre : dropCoord (0 : Fin (r + 2)) ⁻¹' set =
      eqv ⁻¹' (Set.univ ×ˢ set) := by
    rw [dropCoord_eq_snd (0 : Fin (r + 2))]
    ext z
    simp [eqv, MeasurableEquiv.piFinSuccAbove]
  rw [hpre]
  have hpre_meas : MeasurableSet (eqv ⁻¹' (Set.univ ×ˢ set)) :=
    (MeasurableSet.univ.prod hs).preimage eqv.measurable
  have hmap :
      (∫⁻ z in eqv ⁻¹' (Set.univ ×ˢ set),
          ENNReal.ofReal (contBridgeDensity x t z) ∂μbase) =
        ∫⁻ p, (Set.univ ×ˢ set).indicator
          (fun p => ENNReal.ofReal (contBridgeDensity x t (eqv.symm p))) p
          ∂(Measure.map eqv μbase) := by
    rw [← lintegral_indicator hpre_meas
      (fun z => ENNReal.ofReal (contBridgeDensity x t z))]
    rw [lintegral_map]
    · apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change (eqv ⁻¹' (Set.univ ×ˢ set)).indicator
            (fun z => ENNReal.ofReal (contBridgeDensity x t z)) z =
          (Set.univ ×ˢ set).indicator
            (fun p => ENNReal.ofReal (contBridgeDensity x t (eqv.symm p))) (eqv z)
        by_cases hz : z ∈ eqv ⁻¹' (Set.univ ×ˢ set)
        · rw [Set.indicator_of_mem hz]
          have hez : eqv z ∈ Set.univ ×ˢ set := hz
          rw [Set.indicator_of_mem hez]
          simp
        · rw [Set.indicator_of_notMem hz]
          have hez : eqv z ∉ Set.univ ×ˢ set := hz
          rw [Set.indicator_of_notMem hez])
    · exact (((measurable_contBridgeDensity x ht0 ht).ennreal_ofReal.comp
          eqv.symm.measurable).indicator (MeasurableSet.univ.prod hs))
    · exact eqv.measurable
  have hmp : Measure.map eqv μbase =
      (volume : Measure ℝ).prod
        (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))) := by
    dsimp [μbase, eqv]
    simpa using (measurePreserving_piFinSuccAbove
      (fun _ : Fin (r + 2) => (volume : Measure ℝ)) (0 : Fin (r + 2))).map_eq
  rw [hmap, hmp]
  let F : ℝ × (Fin (r + 1) → ℝ) → ENNReal := fun p =>
    (Set.univ ×ˢ set).indicator
      (fun p => ENNReal.ofReal (contBridgeDensity x t (eqv.symm p))) p
  have hF_meas : Measurable F :=
    ((measurable_contBridgeDensity x ht0 ht).ennreal_ofReal.comp
      eqv.symm.measurable).indicator (MeasurableSet.univ.prod hs)
  change (∫⁻ p : ℝ × (Fin (r + 1) → ℝ), F p
    ∂((volume : Measure ℝ).prod
      (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))))) = _
  rw [lintegral_prod_symm (f := F) hF_meas.aemeasurable]
  change (∫⁻ b : Fin (r + 1) → ℝ,
      (∫⁻ z : ℝ, F (z, b) ∂volume)
      ∂(Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ)))) = _
  have hright_pos : 0 < t 1 - t 0 := by
    apply sub_pos.mpr
    apply ht
    rw [Fin.lt_def]
    exact Fin.zero_lt_one
  have ht1pos : 0 < t 1 := lt_of_lt_of_le ht0 (le_of_lt (ht h01))
  have hinner : ∀ b : Fin (r + 1) → ℝ,
      (∫⁻ z : ℝ, F (z, b) ∂volume) =
        set.indicator (fun b => ENNReal.ofReal (contBridgeDensity x t' b)) b := by
    intro b
    by_cases hb : b ∈ set
    · rw [Set.indicator_of_mem hb]
      have hF_eq : (fun z : ℝ => F (z, b)) =
          fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t (eqv.symm (z, b))) := by
        funext z
        dsimp [F]
        rw [Set.indicator_of_mem (show (z, b) ∈ Set.univ ×ˢ set by simp [hb])]
      rw [hF_eq]
      have hdens_split :
          (fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t (eqv.symm (z, b)))) =
            fun z : ℝ => ENNReal.ofReal (contBridgeDensity x t' b) *
              ENNReal.ofReal
                ((mehlerHeatKernel (t 0) x z *
                  mehlerHeatKernel (t 1 - t 0) z (b 0)) /
                  mehlerHeatKernel (t 1) x (b 0)) := by
        funext z
        have hd := contBridgeDensity_piFinSuccAbove_zero x t ht ht0 b z
        have hdens_nonneg : 0 ≤ contBridgeDensity x t' b :=
          contBridgeDensity_nonneg x ht'0 ht'mono b
        rw [show eqv.symm (z, b) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
              (0 : Fin (r + 2))).symm (z, b) from rfl]
        rw [show t' = fun k : Fin (r + 1) => t k.succ from rfl]
        rw [hd]
        exact ENNReal.ofReal_mul hdens_nonneg
      rw [hdens_split]
      have hnum_meas : Measurable (fun z : ℝ =>
          ENNReal.ofReal
            (mehlerHeatKernel (t 0) x z *
              mehlerHeatKernel (t 1 - t 0) z (b 0))) := by
        have hc1 : Continuous (fun z : ℝ => mehlerHeatKernel (t 0) x z) :=
          (continuous_mehlerHeatKernel_pair ht0).comp
            (continuous_const.prodMk continuous_id)
        have hc2 : Continuous (fun z : ℝ => mehlerHeatKernel (t 1 - t 0) z (b 0)) :=
          (continuous_mehlerHeatKernel_pair hright_pos).comp
            (continuous_id.prodMk continuous_const)
        exact (hc1.mul hc2).measurable.ennreal_ofReal
      have hratio_meas : Measurable (fun z : ℝ =>
          ENNReal.ofReal
            ((mehlerHeatKernel (t 0) x z *
              mehlerHeatKernel (t 1 - t 0) z (b 0)) /
              mehlerHeatKernel (t 1) x (b 0))) := by
        have hc1 : Continuous (fun z : ℝ => mehlerHeatKernel (t 0) x z) :=
          (continuous_mehlerHeatKernel_pair ht0).comp
            (continuous_const.prodMk continuous_id)
        have hc2 : Continuous (fun z : ℝ => mehlerHeatKernel (t 1 - t 0) z (b 0)) :=
          (continuous_mehlerHeatKernel_pair hright_pos).comp
            (continuous_id.prodMk continuous_const)
        have hcont : Continuous (fun z : ℝ =>
            (mehlerHeatKernel (t 0) x z *
              mehlerHeatKernel (t 1 - t 0) z (b 0)) /
              mehlerHeatKernel (t 1) x (b 0)) :=
          (hc1.mul hc2).div_const _
        exact hcont.measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hratio_meas]
      have hIntegral : (∫⁻ z : ℝ, ENNReal.ofReal
          ((mehlerHeatKernel (t 0) x z *
            mehlerHeatKernel (t 1 - t 0) z (b 0)) /
            mehlerHeatKernel (t 1) x (b 0)) ∂volume) = 1 := by
        have hMpos : 0 < mehlerHeatKernel (t 1) x (b 0) :=
          mehlerHeatKernel_pos ht1pos x (b 0)
        have hMne : mehlerHeatKernel (t 1) x (b 0) ≠ 0 := ne_of_gt hMpos
        have hfun : (fun z : ℝ => ENNReal.ofReal
            ((mehlerHeatKernel (t 0) x z *
              mehlerHeatKernel (t 1 - t 0) z (b 0)) /
              mehlerHeatKernel (t 1) x (b 0))) =
            fun z : ℝ => ENNReal.ofReal (mehlerHeatKernel (t 1) x (b 0))⁻¹ *
              ENNReal.ofReal
                (mehlerHeatKernel (t 0) x z *
                  mehlerHeatKernel (t 1 - t 0) z (b 0)) := by
          funext z
          rw [div_eq_mul_inv]
          rw [ENNReal.ofReal_mul (mul_nonneg
            (le_of_lt (mehlerHeatKernel_pos ht0 x z))
            (le_of_lt (mehlerHeatKernel_pos hright_pos z (b 0))))]
          rw [mul_comm]
        rw [hfun, lintegral_const_mul _ hnum_meas]
        have hsum : t 0 + (t 1 - t 0) = t 1 := by ring
        have hInt := lintegral_mehlerHeatKernel_mul (s := t 0) (t := t 1 - t 0)
          (x := x) (y := b 0) ht0 hright_pos
        rw [hsum] at hInt
        rw [hInt]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hMpos))]
        rw [inv_mul_cancel₀ hMne]
        simp
      rw [hIntegral, mul_one]
    · rw [Set.indicator_of_notMem hb]
      have hF_eq : (fun z : ℝ => F (z, b)) = fun _ : ℝ => 0 := by
        funext z
        dsimp [F]
        rw [Set.indicator_of_notMem (show (z, b) ∉ Set.univ ×ˢ set by simp [hb])]
      rw [hF_eq]
      simp
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  rw [withDensity_apply _ hs]

lemma strictMono_fin_val_ge {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ i : Fin n, i.val ≤ (f i).val := by
  intro i
  have step : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_lt hk
        have hlt : (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ := by
          rw [Fin.lt_def]
          simp
        have hfk := hf hlt
        rw [Fin.lt_def] at hfk
        have hkge := ih hk'
        omega
  exact step i.val i.isLt

lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    f = id := by
  funext i
  apply Fin.ext
  have hge : i.val ≤ (f i).val := strictMono_fin_val_ge hf i
  let g : Fin n → Fin n := fun j => Fin.rev (f (Fin.rev j))
  have hg : StrictMono g := by
    intro a b hab
    have hba : Fin.rev b < Fin.rev a := Fin.rev_strictAnti hab
    have hfba : f (Fin.rev b) < f (Fin.rev a) := hf hba
    exact Fin.rev_strictAnti hfba
  have hg_rev := strictMono_fin_val_ge hg (Fin.rev i)
  have hle : (f i).val ≤ i.val := by
    simp only [g, Fin.rev_rev, Fin.val_rev] at hg_rev
    omega
  exact Nat.le_antisymm hle hge

lemma contBridgeLaw_marginal_embed (x : ℝ) {n : ℕ} :
    ∀ (m : ℕ) (t : Fin (n + 1) → ℝ), 0 < t 0 → StrictMono t →
      (f : Fin (m + 1) → Fin (n + 1)) → StrictMono f →
      (contBridgeLaw x t).map (fun y i => y (f i)) =
        contBridgeLaw x (fun i => t (f i)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro m t ht0 ht f hf
      cases n with
      | zero =>
          have hm : m = 0 := by
            have hcard : m + 1 ≤ 1 := by
              simpa using Fintype.card_le_of_injective f hf.injective
            omega
          subst hm
          have hid : f = id := strictMono_fin_eq_id hf
          simp only [hid, id_eq]
          change Measure.map id (contBridgeLaw x t) = contBridgeLaw x t
          rw [Measure.map_id]
      | succ n1 =>
          cases n1 with
          | zero =>
              by_cases hm : m = 1
              · subst hm
                have hid : f = id := strictMono_fin_eq_id hf
                simp only [hid, id_eq]
                change Measure.map id (contBridgeLaw x t) = contBridgeLaw x t
                rw [Measure.map_id]
              · have hm0 : m = 0 := by
                  have hcard : m + 1 ≤ 2 := by
                    simpa using Fintype.card_le_of_injective f hf.injective
                  omega
                subst hm0
                have hfval : f 0 = 0 ∨ f 0 = 1 := by
                  have hval : (f 0).val = 0 ∨ (f 0).val = 1 := by
                    have hlt := (f 0).isLt
                    omega
                  rcases hval with h | h
                  · left
                    exact Fin.ext (by simpa using h)
                  · right
                    exact Fin.ext (by simpa using h)
                have hfunf : (fun y : Fin 2 → ℝ => fun i : Fin 1 => y (f i)) =
                    fun y : Fin 2 → ℝ => fun _ : Fin 1 => y (f 0) := by
                  funext y i
                  fin_cases i
                  rfl
                rw [hfunf]
                rcases hfval with hf0 | hf0
                · have hdrop : (fun y : Fin 2 → ℝ => fun _ : Fin 1 => y (f 0)) =
                      dropLast (N := 0) := by
                    funext y i
                    fin_cases i
                    simp [hf0, dropLast]
                  rw [hdrop]
                  have h := contBridgeLaw_marginal x t ht0 ht (r := 0)
                  rw [h]
                  congr 1
                  funext i
                  fin_cases i
                  simp [hf0]
                · have hdrop : (fun y : Fin 2 → ℝ => fun _ : Fin 1 => y (f 0)) =
                      dropCoord (n := 1) (0 : Fin 2) := by
                    funext y i
                    fin_cases i
                    simp [hf0, dropCoord, Fin.succAbove_zero]
                  rw [hdrop]
                  have h := contBridgeLaw_marginal_zero x t ht0 ht (r := 0)
                  rw [h]
                  congr 1
                  funext i
                  fin_cases i
                  simp [hf0]
          | succ r =>
              by_cases hm : m = r + 2
              · subst hm
                have hid : f = id := strictMono_fin_eq_id hf
                simp only [hid, id_eq]
                change Measure.map id (contBridgeLaw x t) = contBridgeLaw x t
                rw [Measure.map_id]
              · have hmle : m ≤ r + 1 := by
                  have hcard : m + 1 ≤ r + 3 := by
                    simpa using Fintype.card_le_of_injective f hf.injective
                  omega
                let img : Finset (Fin (r + 3)) := Finset.univ.image f
                have hcard_img : img.card = m + 1 := by
                  dsimp [img]
                  rw [Finset.card_image_of_injective]
                  · simp
                  · exact hf.injective
                have hproper : img ⊂ Finset.univ := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.subset_univ _, ?_⟩
                  intro hEq
                  have hcard_univ : img.card = r + 3 := by
                    rw [hEq]
                    simp
                  omega
                obtain ⟨j, hjmem, hjnot⟩ := Finset.exists_of_ssubset hproper
                have hfj_ne : ∀ i, f i ≠ j := by
                  intro i hi
                  apply hjnot
                  dsimp [img]
                  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
                have hmarg : ∀ j : Fin (r + 3),
                    (contBridgeLaw x t).map (dropCoord (n := r + 2) j) =
                      contBridgeLaw x (fun k : Fin (r + 2) => t (j.succAbove k)) := by
                  intro j'
                  by_cases hj0 : j' = 0
                  · rw [hj0]
                    simpa using contBridgeLaw_marginal_zero x t ht0 ht (r := r + 1)
                  · by_cases hjl : j' = Fin.last (r + 2)
                    · rw [hjl]
                      have hdropLast : dropCoord (n := r + 2) (Fin.last (r + 2)) =
                          dropLast (N := r + 1) := by
                        funext z i
                        simp [dropCoord, dropLast]
                      rw [hdropLast]
                      simpa [Fin.succAbove_last] using
                        contBridgeLaw_marginal x t ht0 ht (r := r + 1)
                    · have hj0val : j'.val ≠ 0 := by
                        intro hjv
                        apply hj0
                        apply Fin.ext
                        simpa using hjv
                      have hjlval : j'.val ≠ r + 2 := by
                        intro hjv
                        apply hjl
                        apply Fin.ext
                        simpa using hjv
                      let i : Fin (r + 1) := ⟨j'.val - 1, by omega⟩
                      have hji : (i.succ.castSucc : Fin (r + 3)) = j' := by
                        apply Fin.ext
                        simp [i]
                        omega
                      rw [← hji]
                      simpa using contBridgeLaw_marginal_interior x t ht0 ht i
                let e := finSuccAboveOrderIso j
                let f' : Fin (m + 1) → Fin (r + 2) := fun i =>
                  e.symm ⟨f i, hfj_ne i⟩
                have hf'_mono : StrictMono f' := by
                  intro a b hab
                  change e.symm ⟨f a, hfj_ne a⟩ < e.symm ⟨f b, hfj_ne b⟩
                  exact e.symm.strictMono (hf hab)
                have hf_eq : ∀ i, j.succAbove (f' i) = f i := by
                  intro i
                  have hval : (finSuccAboveOrderIso j (f' i)).val = f i := by
                    have h := congrArg Subtype.val (e.apply_symm_apply ⟨f i, hfj_ne i⟩)
                    simpa [e, f'] using h
                  simpa [finSuccAboveOrderIso_apply] using hval
                let t' : Fin (r + 2) → ℝ := fun k => t (j.succAbove k)
                have ht'0 : 0 < t' 0 := by
                  dsimp [t']
                  apply lt_of_lt_of_le ht0
                  exact ht.monotone (Fin.zero_le _)
                have ht'_mono : StrictMono t' := by
                  intro a b hab
                  dsimp [t']
                  exact ht (strictMono_succAbove j hab)
                have ih' := ih (r + 1) (by omega) m t' ht'0 ht'_mono f' hf'_mono
                have hfun : (fun y : Fin (r + 3) → ℝ => fun i => y (f i)) =
                    (fun z : Fin (r + 2) → ℝ => fun i => z (f' i)) ∘ dropCoord j := by
                  funext y i
                  simp only [Function.comp_apply, dropCoord]
                  exact congrArg y (hf_eq i).symm
                rw [hfun]
                rw [← Measure.map_map
                  (measurable_pi_lambda _ (fun i => measurable_pi_apply (f' i)))
                  (measurable_dropCoord j)]
                rw [hmarg j, ih']
                congr 1
                funext i
                dsimp [t']
                rw [hf_eq i]

/-! ## Finite tuple laws for the uniform schedule

The pair construction extends to any finite ordered tuple.  First we record the general
measure identities for pushing a weighted measure along a measurable map, and then define
the finite tuple Mehler density and its append law. -/

/-- Pushing a measure with density that is pulled back from the target. -/
lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure α) {g : β → ENNReal}
    (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  calc
    (∫⁻ x in f ⁻¹' s, g (f x) ∂μ)
        = ∫⁻ x, (f ⁻¹' s).indicator (fun x => g (f x)) x ∂μ := by
            rw [lintegral_indicator (hf hs)]
    _ = ∫⁻ x, (s.indicator g) (f x) ∂μ := by
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ f ⁻¹' s
          · have hxs : f x ∈ s := hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxs]
          · have hxs : f x ∉ s := hx
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxs]
    _ = ∫⁻ y, (s.indicator g) y ∂(Measure.map f μ) := by
          rw [lintegral_map (hg.indicator hs) hf]
    _ = ∫⁻ y in s, g y ∂(Measure.map f μ) := by
          rw [lintegral_indicator hs]

/-- Pushing a weighted measure along a left inverse recovers the original weighted measure. -/
lemma map_withDensity_leftInverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α → β} {H : β → α} (hF : Measurable F) (hH : Measurable H)
    (hHF : ∀ x, H (F x) = x) (μ : Measure α)
    {k : β → ENNReal} (hk : Measurable k)
    {g : α → ENNReal} (hg : Measurable g) (hkg : ∀ x, k (F x) = g x) :
    Measure.map H ((Measure.map F μ).withDensity k) = μ.withDensity g := by
  ext s hs
  rw [Measure.map_apply hH hs, withDensity_apply _ (hH hs), withDensity_apply _ hs]
  let kk : β → ENNReal := (H ⁻¹' s).indicator k
  have hkk : Measurable kk := hk.indicator (hH hs)
  calc
    (∫⁻ y in H ⁻¹' s, k y ∂(Measure.map F μ))
        = ∫⁻ y, kk y ∂(Measure.map F μ) := by
            rw [lintegral_indicator (hH hs)]
    _ = ∫⁻ x, kk (F x) ∂μ := MeasureTheory.lintegral_map hkk hF
    _ = ∫⁻ x, s.indicator g x ∂μ := by
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ s
          · have hpre : F x ∈ H ⁻¹' s := by
              change H (F x) ∈ s
              rw [hHF x]
              exact hx
            dsimp [kk]
            rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hx, hkg x]
          · have hpre : F x ∉ H ⁻¹' s := by
              intro hh
              apply hx
              rw [← hHF x]
              exact hh
            dsimp [kk]
            rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hx]
    _ = ∫⁻ x in s, g x ∂μ := by
          rw [lintegral_indicator hs]

/-- Pushing a weighted measure through a measurable equivalence transports the density. -/
lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) {f : α → ENNReal} (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  have h := map_withDensity_comp e.measurable μ (g := fun y : β => f (e.symm y))
    (hf.comp e.symm.measurable)
  have hcomp : (fun y : β => f (e.symm y)) ∘ e = f := by
    funext x
    simp
  rwa [hcomp] at h

/-- Swapping the factors of a product measure and its density. -/
lemma map_swap_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : β × α → ENNReal} (hf : Measurable f) :
    Measure.map Prod.swap ((ν.prod μ).withDensity f) =
      (μ.prod ν).withDensity (fun p => f p.swap) := by
  let e : β × α ≃ᵐ α × β := MeasurableEquiv.prodComm
  have h := map_withDensity_measurableEquiv e (ν.prod μ) hf
  change Measure.map (⇑e) ((ν.prod μ).withDensity f) =
    (Measure.map (⇑e) (ν.prod μ)).withDensity (fun y => f (e.symm y)) at h
  change Measure.map (⇑e) ((ν.prod μ).withDensity f) =
    (μ.prod ν).withDensity (fun p => f p.swap)
  rw [h]
  congr 1
  exact Measure.prod_swap

/-- The density of a finite tuple of Mehler coordinates with parameters
    `a 0` (from `x` to the first coordinate) and `a (i+1)` (transition parameters). -/
def mehlerTupleDensity (x : ℝ) {r : ℕ} (a : Fin (r + 1) → ℝ)
    (y : Fin (r + 1) → ℝ) : ℝ :=
  mehlerKernel (a 0) x (y 0) *
    ∏ i : Fin r, mehlerKernel (a i.succ) (y i.castSucc) (y i.succ)

/-- The finite tuple Mehler law on `r + 1` coordinates. -/
noncomputable def mehlerTupleLaw (x : ℝ) {r : ℕ} (a : Fin (r + 1) → ℝ) :
    Measure (Fin (r + 1) → ℝ) :=
  (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))).withDensity
    (fun y => ENNReal.ofReal (mehlerTupleDensity x a y))

/-- Continuity of a Mehler kernel in both spatial arguments at fixed parameter. -/
lemma continuous_mehlerKernel_param {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    Continuous (fun q : ℝ × ℝ => mehlerKernel ρ q.1 q.2) := by
  unfold mehlerKernel
  have hden : 0 < Real.pi * (1 - ρ ^ 2) := mul_pos Real.pi_pos (by linarith)
  have hsqrt : Real.sqrt (Real.pi * (1 - ρ ^ 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hden)
  fun_prop (disch := assumption)

/-- Positivity of the tuple density when every parameter has square below one. -/
lemma mehlerTupleDensity_pos (x : ℝ) {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : ∀ i, (a i) ^ 2 < 1) (y : Fin (r + 1) → ℝ) :
    0 < mehlerTupleDensity x a y := by
  unfold mehlerTupleDensity
  apply mul_pos
  · exact mehlerKernel_pos (ha 0) x (y 0)
  · apply Finset.prod_pos
    intro i _
    exact mehlerKernel_pos (ha i.succ) (y i.castSucc) (y i.succ)

/-- Nonnegativity of the tuple density. -/
lemma mehlerTupleDensity_nonneg (x : ℝ) {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : ∀ i, (a i) ^ 2 < 1) (y : Fin (r + 1) → ℝ) :
    0 ≤ mehlerTupleDensity x a y :=
  le_of_lt (mehlerTupleDensity_pos x ha y)

/-- Measurability of the tuple Mehler density. -/
lemma measurable_mehlerTupleDensity (x : ℝ) {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : ∀ i, (a i) ^ 2 < 1) :
    Measurable (mehlerTupleDensity x a) := by
  unfold mehlerTupleDensity
  have h0 : Measurable (fun y : Fin (r + 1) → ℝ => mehlerKernel (a 0) x (y 0)) :=
    (continuous_mehlerKernel_param (ha 0)).measurable.comp
      (measurable_const.prodMk (measurable_pi_apply 0))
  have hprod : Measurable (fun y : Fin (r + 1) → ℝ =>
      ∏ i : Fin r, mehlerKernel (a i.succ) (y i.castSucc) (y i.succ)) := by
    apply Finset.measurable_fun_prod
    intro i _
    have hpair : Measurable (fun y : Fin (r + 1) → ℝ =>
        (y i.castSucc, y i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    exact (continuous_mehlerKernel_param (ha i.succ)).measurable.comp hpair
  exact h0.mul hprod

/-- Integral rewrite for the tuple Mehler law. -/
lemma integral_withDensity_mehlerTuple (x : ℝ) {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : ∀ i, (a i) ^ 2 < 1) (F : (Fin (r + 1) → ℝ) → ℝ) :
    (∫ y : Fin (r + 1) → ℝ, F y ∂(mehlerTupleLaw x a)) =
      ∫ y : Fin (r + 1) → ℝ, mehlerTupleDensity x a y * F y
        ∂(Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))) := by
  have hmeas : Measurable (fun y : Fin (r + 1) → ℝ =>
      ENNReal.ofReal (mehlerTupleDensity x a y)) :=
    (measurable_mehlerTupleDensity x ha).ennreal_ofReal
  rw [mehlerTupleLaw, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (ENNReal.ofReal (mehlerTupleDensity x a y)).toReal • F y =
    mehlerTupleDensity x a y * F y
  rw [ENNReal.toReal_ofReal (le_of_lt (mehlerTupleDensity_pos x ha y))]
  simp [smul_eq_mul]

/-- Splitting the tuple density at its last coordinate. -/
lemma mehlerTupleDensity_last (x : ℝ) {r : ℕ} (a : Fin (r + 2) → ℝ)
    (y : Fin (r + 2) → ℝ) :
    mehlerTupleDensity x a y =
      mehlerTupleDensity x (fun j : Fin (r + 1) => a j.castSucc)
        (fun j : Fin (r + 1) => y j.castSucc) *
        mehlerKernel (a (Fin.last (r + 1)))
          (y ((Fin.last r).castSucc)) (y (Fin.last (r + 1))) := by
  unfold mehlerTupleDensity
  rw [Fin.prod_univ_castSucc]
  simp
  ring

/-- The tuple density after inverse last-coordinate splitting. -/
lemma mehlerTupleDensity_piFinSuccAbove_last (x : ℝ) {r : ℕ}
    (a : Fin (r + 2) → ℝ) (p : ℝ × (Fin (r + 1) → ℝ)) :
    mehlerTupleDensity x a
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
          (Fin.last (r + 1))).symm p) =
      mehlerTupleDensity x (fun j : Fin (r + 1) => a j.castSucc) p.2 *
        mehlerKernel (a (Fin.last (r + 1))) (p.2 (Fin.last r)) p.1 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
    (Fin.last (r + 1))
  rw [mehlerTupleDensity_last]
  have hfun : (fun j : Fin (r + 1) => (e.symm p) j.castSucc) = p.2 := by
    funext j
    have h := piFinSuccAbove_symm_apply_succAbove (n := r + 1)
      (j := Fin.last (r + 1)) p.2 p.1 j
    simpa [e, Fin.succAbove_last] using h
  have hlast : (e.symm p) (Fin.last (r + 1)) = p.1 :=
    piFinSuccAbove_symm_apply_self (n := r + 1) (Fin.last (r + 1)) p.2 p.1
  have hpred : (e.symm p) ((Fin.last r).castSucc) = p.2 (Fin.last r) := by
    have := congrFun hfun (Fin.last r)
    simpa using this
  rw [hfun, hpred, hlast]

/-- Snoc equivalence from `(Fin r → ℝ) × ℝ` to `Fin (r + 1) → ℝ`. -/
noncomputable def finSnocEquiv (r : ℕ) :
    ((Fin r → ℝ) × ℝ) ≃ᵐ (Fin (r + 1) → ℝ) :=
  (MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)).symm

/-- `finSnocEquiv` appends the last coordinate. -/
lemma finSnocEquiv_apply {r : ℕ} (p : (Fin r → ℝ) × ℝ) :
    finSnocEquiv r p = Fin.snoc p.1 p.2 := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [finSnocEquiv, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    rfl
  · intro j
    simp [finSnocEquiv, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    rfl

/-- The first component of the inverse snoc equivalence is the prefix. -/
lemma finSnocEquiv_symm_fst {r : ℕ} (q : Fin (r + 1) → ℝ) (i : Fin r) :
    ((finSnocEquiv r).symm q).1 i = q i.castSucc := by
  have h : Fin.snoc ((finSnocEquiv r).symm q).1 ((finSnocEquiv r).symm q).2 = q := by
    rw [← finSnocEquiv_apply ((finSnocEquiv r).symm q)]
    exact (finSnocEquiv r).apply_symm_apply q
  have hi := congrFun h i.castSucc
  simpa using hi

/-- The second component of the inverse snoc equivalence is the last coordinate. -/
lemma finSnocEquiv_symm_snd {r : ℕ} (q : Fin (r + 1) → ℝ) :
    ((finSnocEquiv r).symm q).2 = q (Fin.last r) := by
  have h : Fin.snoc ((finSnocEquiv r).symm q).1 ((finSnocEquiv r).symm q).2 = q := by
    rw [← finSnocEquiv_apply ((finSnocEquiv r).symm q)]
    exact (finSnocEquiv r).apply_symm_apply q
  have hi := congrFun h (Fin.last r)
  simpa using hi

/-- **Appending one Mehler transition to a finite tuple law.**  Pushing the product of the old
    tuple law and Lebesgue measure, weighted by the next Mehler kernel from the last old
    coordinate, gives the tuple law with parameter vector `Fin.snoc a c`. -/
lemma mehlerTupleLaw_append (x : ℝ) {r : ℕ} (a : Fin (r + 1) → ℝ) (c : ℝ)
    (ha : ∀ i, (a i) ^ 2 < 1) (hc : c ^ 2 < 1) :
    Measure.map (finSnocEquiv (r + 1))
      (((mehlerTupleLaw x a).prod volume).withDensity
        (fun p : (Fin (r + 1) → ℝ) × ℝ =>
          ENNReal.ofReal (mehlerKernel c (p.1 (Fin.last r)) p.2))) =
      mehlerTupleLaw x (Fin.snoc a c) := by
  classical
  -- First express the target by the inverse last-coordinate split with orientation
  -- `(new endpoint, old tuple)`.
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
    (Fin.last (r + 1))
  let a' : Fin (r + 2) → ℝ := Fin.snoc a c
  have ha' : ∀ i : Fin (r + 2), (a' i) ^ 2 < 1 := by
    intro i
    refine Fin.lastCases (motive := fun i => (a' i) ^ 2 < 1) ?_ ?_ i
    · simpa [a'] using hc
    · intro j
      simpa [a'] using ha j
  let μbase : Measure (Fin (r + 2) → ℝ) :=
    Measure.pi (fun _ : Fin (r + 2) => (volume : Measure ℝ))
  let D : (Fin (r + 2) → ℝ) → ℝ := mehlerTupleDensity x a'
  let Dold : (Fin (r + 1) → ℝ) → ℝ := mehlerTupleDensity x a
  let Kswap : ℝ × (Fin (r + 1) → ℝ) → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel c (p.2 (Fin.last r)) p.1)
  have hD : Measurable (fun z : Fin (r + 2) → ℝ => ENNReal.ofReal (D z)) :=
    (measurable_mehlerTupleDensity x ha').ennreal_ofReal
  have hDold : Measurable (fun y : Fin (r + 1) → ℝ => ENNReal.ofReal (Dold y)) :=
    (measurable_mehlerTupleDensity x ha).ennreal_ofReal
  have hKswap : Measurable Kswap := by
    have hc' : Continuous (fun p : ℝ × (Fin (r + 1) → ℝ) =>
        mehlerKernel c (p.2 (Fin.last r)) p.1) := by
      unfold mehlerKernel
      fun_prop
    exact hc'.measurable.ennreal_ofReal
  -- Compute the pushforward of the target tuple law under the split equivalence.
  have hsplit : Measure.map e (mehlerTupleLaw x a') =
      (volume.prod (mehlerTupleLaw x a)).withDensity Kswap := by
    calc
      Measure.map e (mehlerTupleLaw x a')
          = Measure.map e (μbase.withDensity (fun z => ENNReal.ofReal (D z))) := rfl
      _ = (Measure.map e μbase).withDensity
            (fun p : ℝ × (Fin (r + 1) → ℝ) => ENNReal.ofReal (D (e.symm p))) := by
            exact map_withDensity_measurableEquiv e μbase hD
      _ = ((volume : Measure ℝ).prod
            (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ)))).withDensity
              (fun p : ℝ × (Fin (r + 1) → ℝ) => ENNReal.ofReal (D (e.symm p))) := by
            have hmp : Measure.map e μbase =
                (volume : Measure ℝ).prod
                  (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))) := by
              dsimp [μbase, e]
              simpa using (measurePreserving_piFinSuccAbove
                (fun _ : Fin (r + 2) => (volume : Measure ℝ))
                (Fin.last (r + 1))).map_eq
            rw [hmp]
      _ = ((volume : Measure ℝ).prod
            (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ)))).withDensity
              (fun p : ℝ × (Fin (r + 1) → ℝ) =>
                ENNReal.ofReal (Dold p.2) * Kswap p) := by
            congr 1
            funext p
            have hdens := mehlerTupleDensity_piFinSuccAbove_last x a' p
            have hcast : (fun j : Fin (r + 1) => a' j.castSucc) = a := by
              funext j
              simp [a']
            rw [show D (e.symm p) = mehlerTupleDensity x a'
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ)
                  (Fin.last (r + 1))).symm p) from rfl, hdens, hcast]
            have hlast : a' (Fin.last (r + 1)) = c := by simp [a']
            rw [hlast]
            dsimp [Dold, Kswap]
            exact ENNReal.ofReal_mul (le_of_lt (mehlerTupleDensity_pos x ha p.2))
      _ = (volume.prod (mehlerTupleLaw x a)).withDensity Kswap := by
            rw [show mehlerTupleLaw x a =
                (Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℝ))).withDensity
                  (fun y => ENNReal.ofReal (Dold y)) from rfl]
            rw [prod_withDensity_right hDold]
            rw [← withDensity_mul _
              (f := fun p : ℝ × (Fin (r + 1) → ℝ) => ENNReal.ofReal (Dold p.2))
              (g := Kswap) (hDold.comp measurable_snd) hKswap]
            congr 1
  -- The desired map is `e.symm ∘ Prod.swap`; move the swap inside by the product swap law.
  let Kold : (Fin (r + 1) → ℝ) × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel c (p.1 (Fin.last r)) p.2)
  have hKold : Measurable Kold := by
    have hc' : Continuous (fun p : (Fin (r + 1) → ℝ) × ℝ =>
        mehlerKernel c (p.1 (Fin.last r)) p.2) := by
      unfold mehlerKernel
      fun_prop
    exact hc'.measurable.ennreal_ofReal
  have hswap' : Measure.map Prod.swap
      (((mehlerTupleLaw x a).prod volume).withDensity Kold) =
        (volume.prod (mehlerTupleLaw x a)).withDensity Kswap := by
    haveI : SFinite (mehlerTupleLaw x a) := by
      rw [mehlerTupleLaw]
      infer_instance
    have hsw := map_swap_withDensity_prod (μ := (volume : Measure ℝ))
      (ν := mehlerTupleLaw x a) (f := Kold) hKold
    simpa [Kold, Kswap] using hsw
  have hcomp : (⇑(finSnocEquiv (r + 1))) = e.symm ∘ Prod.swap := by
    funext p
    ext i
    simp [finSnocEquiv_apply, e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
  change Measure.map (finSnocEquiv (r + 1))
      (((mehlerTupleLaw x a).prod volume).withDensity Kold) =
    mehlerTupleLaw x (Fin.snoc a c)
  rw [hcomp]
  rw [← Measure.map_map e.symm.measurable measurable_swap]
  rw [hswap']
  rw [← hsplit]
  rw [Measure.map_map e.symm.measurable e.measurable]
  have hcomp_id : (⇑e.symm) ∘ e = id := by
    funext z
    exact e.symm_apply_apply z
  rw [hcomp_id, Measure.map_id]

/-- Parameters of the finite-time continuum bridge density. -/
def contBridgeParams {r : ℕ} (t : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons (Real.exp (-(t 0)))
    (fun i : Fin r => Real.exp (-(t i.succ - t i.castSucc)))

lemma contBridgeDensity_eq_mehlerTupleDensity (x : ℝ) {r : ℕ}
    (t : Fin (r + 1) → ℝ) :
    contBridgeDensity x t = mehlerTupleDensity x (contBridgeParams t) := by
  unfold contBridgeDensity mehlerTupleDensity mehlerHeatKernel
  simp [contBridgeParams]

lemma contBridgeLaw_eq_mehlerTupleLaw (x : ℝ) {r : ℕ} (t : Fin (r + 1) → ℝ) :
    contBridgeLaw x t = mehlerTupleLaw x (contBridgeParams t) := by
  unfold contBridgeLaw mehlerTupleLaw
  rw [show (fun y : Fin (r + 1) → ℝ => ENNReal.ofReal (contBridgeDensity x t y)) =
      (fun y : Fin (r + 1) → ℝ =>
        ENNReal.ofReal (mehlerTupleDensity x (contBridgeParams t) y)) by
    funext y
    rw [contBridgeDensity_eq_mehlerTupleDensity]]

lemma contBridgeParams_sq_lt_one {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht0 : 0 < t 0) (ht : StrictMono t) :
    ∀ i, (contBridgeParams t i) ^ 2 < 1 := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa [contBridgeParams] using exp_neg_sq_lt_one ht0
  · intro j
    have hdiff : 0 < t j.succ - t j.castSucc :=
      sub_pos.mpr (ht j.castSucc_lt_succ)
    simpa [contBridgeParams] using exp_neg_sq_lt_one hdiff

lemma contBridgeParams_snoc {r : ℕ} (t : Fin (r + 1) → ℝ) (s : ℝ) :
    contBridgeParams (Fin.snoc t s) =
      Fin.snoc (contBridgeParams t) (Real.exp (-(s - t (Fin.last r)))) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [contBridgeParams, Fin.snoc_last]
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [contBridgeParams, Fin.snoc_castSucc]
    · intro k
      simp only [Fin.snoc_castSucc]
      simp [contBridgeParams]
      have hik : k.castSucc.succ = k.succ.castSucc := by
        apply Fin.ext
        simp
      rw [hik, Fin.snoc_castSucc]

/-- **Appending one continuum heat kernel to a finite-time bridge law.** -/
lemma contBridgeLaw_append (x : ℝ) {r : ℕ} (t : Fin (r + 1) → ℝ) (δ : ℝ)
    (ht0 : 0 < t 0) (ht : StrictMono t) (hδ : 0 < δ) :
    Measure.map (finSnocEquiv (r + 1))
      (((contBridgeLaw x t).prod volume).withDensity
        (fun p : (Fin (r + 1) → ℝ) × ℝ =>
          ENNReal.ofReal (mehlerHeatKernel δ (p.1 (Fin.last r)) p.2))) =
      contBridgeLaw x (Fin.snoc t (t (Fin.last r) + δ)) := by
  classical
  have ha := contBridgeParams_sq_lt_one ht0 ht
  have hc : (Real.exp (-δ)) ^ 2 < 1 := exp_neg_sq_lt_one hδ
  have hK : (fun p : (Fin (r + 1) → ℝ) × ℝ =>
        ENNReal.ofReal (mehlerHeatKernel δ (p.1 (Fin.last r)) p.2)) =
      (fun p : (Fin (r + 1) → ℝ) × ℝ =>
        ENNReal.ofReal (mehlerKernel (Real.exp (-δ)) (p.1 (Fin.last r)) p.2)) := by
    funext p
    rfl
  rw [hK]
  have hparams : contBridgeParams (Fin.snoc t (t (Fin.last r) + δ)) =
      Fin.snoc (contBridgeParams t) (Real.exp (-δ)) := by
    rw [contBridgeParams_snoc]
    have hsub : t (Fin.last r) + δ - t (Fin.last r) = δ := by ring
    rw [hsub]
  rw [contBridgeLaw_eq_mehlerTupleLaw x t,
    contBridgeLaw_eq_mehlerTupleLaw x (Fin.snoc t (t (Fin.last r) + δ)), hparams]
  exact mehlerTupleLaw_append x (contBridgeParams t) (Real.exp (-δ)) ha hc

/-- The one-slice bridge law is the constant pushforward of the one-slice Mehler measure. -/
lemma contBridgeLaw_one_eq (x : ℝ) {s : ℝ} (hs : 0 < s) :
    contBridgeLaw x (fun _ : Fin 1 => s) =
      Measure.map (fun y : ℝ => fun _ : Fin 1 => y)
        (volume.withDensity (fun y : ℝ =>
          ENNReal.ofReal (mehlerHeatKernel s x y))) := by
  classical
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hlaw : contBridgeLaw x (fun _ : Fin 1 => s) =
      (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))).withDensity
        (fun z : Fin 1 → ℝ =>
          ENNReal.ofReal (mehlerHeatKernel s x (z 0))) := by
    unfold contBridgeLaw
    congr 1
    funext z
    unfold contBridgeDensity
    simp
  have hmap : Measure.map e.symm (volume : Measure ℝ) =
      Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ)) := by
    have hmp := measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ)
      (μ := fun _ : Fin 1 => (volume : Measure ℝ))
    simpa [e] using hmp.symm.map_eq
  have hconst : (fun y : ℝ => fun _ : Fin 1 => y) = e.symm := by
    funext y i
    fin_cases i
    simp [e, MeasurableEquiv.piUnique]
  have hmeas : Measurable (fun y : ℝ =>
      ENNReal.ofReal (mehlerHeatKernel s x y)) := by
    have hc : Continuous (fun y : ℝ => mehlerHeatKernel s x y) :=
      (continuous_mehlerHeatKernel_pair hs).comp
        (continuous_const.prodMk continuous_id)
    exact hc.measurable.ennreal_ofReal
  rw [hlaw, ← hmap, hconst]
  have hstep := map_withDensity_measurableEquiv e.symm (volume : Measure ℝ) hmeas
  rw [hstep]
  congr 1

lemma exp_neg_pow_eq (c : ℝ) (m : ℕ) :
    (Real.exp (-c)) ^ m = Real.exp (-(c * (m : ℝ))) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- **Finite-tuple law for the uniform schedule.**  For any strictly increasing tuple of
    positive coordinates in a path of `N` equal Mehler steps, the joint law is the finite-time
    continuum bridge law at the scaled times `c * idx`. -/
theorem pathMeasure_uniform_tuple_marginal (c : ℝ) (hc : 0 < c) (x : ℝ) :
    ∀ (N r : ℕ) (idx : Fin (r + 1) → ℕ) (hidx0 : 0 < idx 0)
      (hmono : StrictMono idx) (hle : ∀ i, idx i ≤ N),
      (pathMeasure x (fun _ : Fin N => Real.exp (-c))).map
        (fun z : Fin (N + 1) → ℝ => fun i : Fin (r + 1) =>
          z ⟨idx i, Nat.lt_succ_of_le (hle i)⟩) =
      contBridgeLaw x (fun i => c * (idx i : ℝ)) := by
  intro N
  induction N with
  | zero =>
      intro r idx hidx0 hmono hle
      have h0 := hle 0
      omega
  | succ N ih =>
      intro r idx hidx0 hmono hle
      let ρ : ℝ := Real.exp (-c)
      have hρ : ρ ^ 2 < 1 := by
        simpa [ρ] using exp_neg_sq_lt_one hc
      have hlast_le := hle (Fin.last r)
      rcases lt_or_eq_of_le hlast_le with hlt | hlast_eq
      · -- The last tuple index is before the path endpoint.
        have hleN : ∀ i, idx i ≤ N := by
          intro i
          have hi : i ≤ Fin.last r := Fin.le_last i
          have hmono_le := hmono.monotone hi
          omega
        let Tmap : (Fin (N + 2) → ℝ) → (Fin (r + 1) → ℝ) :=
          fun z i => z ⟨idx i, Nat.lt_succ_of_le (hle i)⟩
        let OldMap : (Fin (N + 1) → ℝ) → (Fin (r + 1) → ℝ) :=
          fun w i => w ⟨idx i, Nat.lt_succ_of_le (hleN i)⟩
        have hfact : Tmap = OldMap ∘ dropLast := by
          funext z i
          dsimp [Tmap, OldMap, dropLast]
        have hOld : Measurable OldMap :=
          measurable_pi_lambda _ (fun i => measurable_pi_apply _)
        change Measure.map Tmap (pathMeasure x (fun _ : Fin (N + 1) => Real.exp (-c))) =
          contBridgeLaw x (fun i => c * (idx i : ℝ))
        rw [hfact, ← Measure.map_map hOld measurable_dropLast]
        rw [pathMeasure_marginal (N := N)
          (ρ := fun _ : Fin (N + 1) => ρ) (fun _ => hρ) x]
        have hρeq : (fun j : Fin N => (fun _ : Fin (N + 1) => ρ) j.castSucc) =
            fun _ : Fin N => Real.exp (-c) := by
          funext j
          simp [ρ]
        rw [hρeq]
        exact ih r idx hidx0 hmono hleN
      · -- The last tuple index is the path endpoint `N + 1`.
        have hlast_end : idx (Fin.last r) = N + 1 := hlast_eq
        cases r with
        | zero =>
            let endpoint : (Fin (N + 2) → ℝ) → ℝ := fun z => z (Fin.last (N + 1))
            let constMap : ℝ → (Fin 1 → ℝ) := fun y _ => y
            have hT : (fun z : Fin (N + 2) → ℝ =>
                fun i : Fin (0 + 1) => z ⟨idx i, Nat.lt_succ_of_le (hle i)⟩) =
                constMap ∘ endpoint := by
              funext z i
              fin_cases i
              dsimp [constMap, endpoint]
              congr 1
              apply Fin.ext
              simpa using hlast_end
            have hEnd : Measurable endpoint := measurable_pi_apply _
            have hConst : Measurable constMap :=
              measurable_pi_lambda _ (fun _ => measurable_id)
            rw [hT, ← Measure.map_map hConst hEnd]
            rw [pathMeasure_last_const (N := N) hρ x]
            have htimes : (fun i : Fin (0 + 1) => c * (idx i : ℝ)) =
                fun _ : Fin 1 => c * (((N + 1 : ℕ) : ℝ)) := by
              funext i
              fin_cases i
              simpa [Fin.last] using
                congrArg (fun v : ℕ => c * (v : ℝ)) hlast_end
            let s : ℝ := c * (((N + 1 : ℕ) : ℝ))
            have hs : 0 < s := mul_pos hc (by positivity)
            have hdens : (fun y : ℝ =>
                ENNReal.ofReal (mehlerKernel (ρ ^ (N + 1)) x y)) =
                (fun y : ℝ =>
                  ENNReal.ofReal (mehlerHeatKernel s x y)) := by
              funext y
              unfold mehlerHeatKernel
              have hpow : ρ ^ (N + 1) =
                  Real.exp (-(c * ((N + 1 : ℕ) : ℝ))) := by
                simpa [ρ] using exp_neg_pow_eq c (N + 1)
              rw [hpow]
            rw [hdens, htimes, ← contBridgeLaw_one_eq x hs]
        | succ s =>
            let prefixLe : ∀ i : Fin (s + 1), idx i.castSucc ≤ N := by
              intro i
              have hlt_i : i.castSucc < Fin.last (s + 1) :=
                Fin.castSucc_lt_last i
              have := hmono hlt_i
              omega
            let F : (Fin (N + 1) → ℝ) → (Fin (s + 1) → ℝ) :=
              fun b i => b ⟨idx i.castSucc, Nat.lt_succ_of_le (prefixLe i)⟩
            have hF : Measurable F :=
              measurable_pi_lambda _ (fun i => measurable_pi_apply _)
            let ν : Measure (Fin (N + 1) → ℝ) :=
              pathMeasure x (fun _ : Fin N => ρ)
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
              (Fin.last (N + 1))
            let g : ℝ × (Fin (N + 1) → ℝ) → (Fin (s + 2) → ℝ) :=
              fun p => Fin.snoc (F p.2) p.1
            let pairMap : ℝ × (Fin (N + 1) → ℝ) → (Fin (s + 1) → ℝ) × ℝ :=
              fun p => (F p.2, p.1)
            have hpair : Measurable pairMap :=
              (hF.comp measurable_snd).prodMk measurable_fst
            have hg : Measurable g := by
              have hfun : g = finSnocEquiv (s + 1) ∘ pairMap := by
                funext p
                exact (finSnocEquiv_apply (F p.2, p.1)).symm
              rw [hfun]
              exact (finSnocEquiv (s + 1)).measurable.comp hpair
            have hT : (fun z : Fin (N + 2) → ℝ =>
                fun i : Fin (s + 1 + 1) => z ⟨idx i, Nat.lt_succ_of_le (hle i)⟩) =
                g ∘ e := by
              funext z i
              refine Fin.lastCases ?_ ?_ i
              · dsimp [g, F, e]
                simp only [Fin.snoc_last, Prod.fst]
                congr 1
                apply Fin.ext
                simpa [Fin.last] using hlast_end
              · intro j
                dsimp [g, F, e]
                simp [Fin.snoc_castSucc, MeasurableEquiv.piFinSuccAbove,
                  Fin.succAbove_last]
                congr 1
            rw [hT, ← Measure.map_map hg e.measurable]
            rw [pathMeasure_split_last (N := N)
              (ρ := fun _ : Fin (N + 1) => ρ) (fun _ => hρ) x]
            haveI : IsProbabilityMeasure ν := by
              refine ⟨?_⟩
              dsimp [ν]
              rw [pathMeasure_univ N (fun _ : Fin N => ρ) (fun _ => hρ) x]
            have hjoint := joint_tracked_endpoint_step (ν := ν) (ρ := ρ)
              (f := F) hF
            have hg_decomp : g = finSnocEquiv (s + 1) ∘ pairMap := by
              funext p
              exact (finSnocEquiv_apply (F p.2, p.1)).symm
            rw [hg_decomp, ← Measure.map_map (finSnocEquiv (s + 1)).measurable hpair]
            rw [hjoint]
            let Lmap : ((Fin (s + 1) → ℝ) × ℝ) × ℝ →
                (Fin (s + 1) → ℝ) × ℝ :=
              fun q => (q.1.1, q.2)
            let μ : Measure ((Fin (s + 1) → ℝ) × ℝ) :=
              ν.map (fun b : Fin (N + 1) → ℝ => (F b, b (Fin.last N)))
            let Kpair : ((Fin (s + 1) → ℝ) × ℝ) × ℝ → ENNReal :=
              fun q => ENNReal.ofReal (mehlerKernel ρ q.1.2 q.2)
            let JointOrig : Measure (((Fin (s + 1) → ℝ) × ℝ) × ℝ) :=
              ((μ).prod volume).withDensity Kpair
            change Measure.map (finSnocEquiv (s + 1))
              (Measure.map Lmap JointOrig) =
              contBridgeLaw x (fun i : Fin (s + 2) => c * (idx i : ℝ))
            have hLmap : Measurable Lmap :=
              (measurable_fst.comp measurable_fst).prodMk measurable_snd
            rw [Measure.map_map (finSnocEquiv (s + 1)).measurable hLmap]
            have hpre_le : idx ((Fin.last s).castSucc) ≤ N := prefixLe (Fin.last s)
            rcases lt_or_eq_of_le hpre_le with hpre_lt | hpre_eq
            · -- The old endpoint is a new extra index.
              let idxExt : Fin (s + 2) → ℕ :=
                Fin.snoc (fun j : Fin (s + 1) => idx j.castSucc) N
              have hidxExt0 : 0 < idxExt 0 := by
                dsimp [idxExt]
                simpa using hidx0
              have hidxExt_le : ∀ i, idxExt i ≤ N := by
                intro i
                refine Fin.lastCases ?_ ?_ i
                · simp [idxExt]
                · intro j
                  have hj_le : idx j.castSucc ≤ idx ((Fin.last s).castSucc) :=
                    hmono.monotone (Fin.le_last j)
                  simp [idxExt]
                  omega
              have hidxExt_mono : StrictMono idxExt := by
                intro i j hij
                cases j using Fin.lastCases with
                | last =>
                  cases i using Fin.lastCases with
                  | last => exact absurd hij (lt_irrefl _)
                  | cast i' =>
                    have hi_le : idx i'.castSucc ≤ idx ((Fin.last s).castSucc) :=
                      hmono.monotone (Fin.le_last i')
                    simp [idxExt]
                    omega
                | cast j' =>
                  cases i using Fin.lastCases with
                  | last =>
                    have hjlt : j'.castSucc < (Fin.last (s + 1) : Fin (s + 2)) :=
                      Fin.castSucc_lt_last j'
                    exact absurd hij (not_lt_of_ge (le_of_lt hjlt))
                  | cast i' =>
                    have hlt_ij : i' < j' :=
                      Fin.castSucc_lt_castSucc_iff.mp hij
                    simpa [idxExt] using
                      hmono (Fin.castSucc_lt_castSucc_iff.mpr hlt_ij)
              let timesExt : Fin (s + 2) → ℝ := fun i => c * (idxExt i : ℝ)
              have ht0Ext : 0 < timesExt 0 :=
                mul_pos hc (by exact_mod_cast hidxExt0)
              have htmonoExt : StrictMono timesExt := by
                intro i j hij
                dsimp [timesExt]
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hidxExt_mono hij) hc
              let timesAppend : Fin (s + 3) → ℝ :=
                Fin.snoc timesExt (timesExt (Fin.last (s + 1)) + c)
              have ht0Append : 0 < timesAppend 0 := by
                dsimp [timesAppend]
                simpa using ht0Ext
              have htmonoAppend : StrictMono timesAppend := by
                intro i j hij
                cases j using Fin.lastCases with
                | last =>
                  cases i using Fin.lastCases with
                  | last => exact absurd hij (lt_irrefl _)
                  | cast i' =>
                    dsimp [timesAppend]
                    rw [Fin.snoc_castSucc, Fin.snoc_last]
                    have hi_le : timesExt i' ≤ timesExt (Fin.last (s + 1)) :=
                      htmonoExt.monotone (Fin.le_last i')
                    linarith
                | cast j' =>
                  cases i using Fin.lastCases with
                  | last =>
                    have hjlt : j'.castSucc < (Fin.last (s + 2) : Fin (s + 3)) :=
                      Fin.castSucc_lt_last j'
                    exact absurd hij (not_lt_of_ge (le_of_lt hjlt))
                  | cast i' =>
                    have hlt_ij : i' < j' :=
                      Fin.castSucc_lt_castSucc_iff.mp hij
                    dsimp [timesAppend]
                    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                    exact htmonoExt hlt_ij
              have hmap_mu : Measure.map (finSnocEquiv (s + 1)) μ =
                  contBridgeLaw x timesExt := by
                have hcomp_fun : (fun b : Fin (N + 1) → ℝ =>
                    finSnocEquiv (s + 1) (F b, b (Fin.last N))) =
                    fun b => fun i : Fin (s + 2) =>
                      b ⟨idxExt i, Nat.lt_succ_of_le (hidxExt_le i)⟩ := by
                  funext b i
                  refine Fin.lastCases ?_ ?_ i
                  · dsimp [idxExt]
                    simp [finSnocEquiv_apply, Fin.snoc_last]
                    congr 1
                  · intro j
                    dsimp [idxExt, F]
                    simp [finSnocEquiv_apply, Fin.snoc_castSucc]
                dsimp [μ]
                rw [Measure.map_map (finSnocEquiv (s + 1)).measurable
                  (hF.prodMk (measurable_pi_apply (Fin.last N)))]
                change Measure.map (fun b : Fin (N + 1) → ℝ =>
                  finSnocEquiv (s + 1) (F b, b (Fin.last N))) ν =
                  contBridgeLaw x timesExt
                rw [hcomp_fun]
                simpa [timesExt] using
                  ih (s + 1) idxExt hidxExt0 hidxExt_mono hidxExt_le
              let eJoint : ((Fin (s + 1) → ℝ) × ℝ) × ℝ ≃ᵐ
                  (Fin (s + 2) → ℝ) × ℝ :=
                (finSnocEquiv (s + 1)).prodCongr (MeasurableEquiv.refl ℝ)
              let jointAppend : Measure ((Fin (s + 2) → ℝ) × ℝ) :=
                (((contBridgeLaw x timesExt).prod volume).withDensity
                  (fun p : (Fin (s + 2) → ℝ) × ℝ =>
                    ENNReal.ofReal (mehlerHeatKernel c (p.1 (Fin.last (s + 1))) p.2)))
              have hKpair_meas : Measurable Kpair := by
                have hc' : Continuous (fun q : ((Fin (s + 1) → ℝ) × ℝ) × ℝ =>
                    mehlerKernel ρ q.1.2 q.2) := by
                  unfold mehlerKernel
                  fun_prop
                exact hc'.measurable.ennreal_ofReal
              have hmap_eJoint : Measure.map eJoint JointOrig = jointAppend := by
                have hbase : Measure.map eJoint (μ.prod volume) =
                    (Measure.map (finSnocEquiv (s + 1)) μ).prod volume := by
                  have hprod := Measure.map_prod_map μ (volume : Measure ℝ)
                    (finSnocEquiv (s + 1)).measurable measurable_id
                  simpa [eJoint, MeasurableEquiv.prodCongr, Measure.map_id]
                    using hprod.symm
                calc
                  Measure.map eJoint JointOrig
                      = ((Measure.map eJoint (μ.prod volume)).withDensity
                          (fun q : (Fin (s + 2) → ℝ) × ℝ =>
                            Kpair (eJoint.symm q))) := by
                        dsimp [JointOrig]
                        exact map_withDensity_measurableEquiv eJoint (μ.prod volume) hKpair_meas
                  _ = (((Measure.map (finSnocEquiv (s + 1)) μ).prod volume).withDensity
                          (fun q : (Fin (s + 2) → ℝ) × ℝ =>
                            ENNReal.ofReal (mehlerKernel ρ
                              (q.1 (Fin.last (s + 1))) q.2))) := by
                        rw [hbase]
                        congr 1
                  _ = jointAppend := by
                        rw [hmap_mu]
                        dsimp [jointAppend, ρ]
                        rfl
              let Fappend : ((Fin (s + 1) → ℝ) × ℝ) × ℝ →
                  (Fin (s + 3) → ℝ) :=
                fun q => finSnocEquiv (s + 2) (eJoint q)
              have hFappend : Measurable Fappend :=
                (finSnocEquiv (s + 2)).measurable.comp eJoint.measurable
              let u : Fin (s + 3) :=
                (Fin.last s).succ.castSucc
              have hu_last : u.succAbove (Fin.last (s + 1)) = Fin.last (s + 2) := by
                apply Fin.ext
                simp [Fin.succAbove, u]
              have hu_cast : ∀ j : Fin (s + 1),
                  u.succAbove j.castSucc = j.castSucc.castSucc := by
                intro j
                have hj : j ≤ Fin.last s := Fin.le_last j
                apply Fin.ext
                simp [Fin.succAbove, u, hj]
              have hfactor : (fun q : ((Fin (s + 1) → ℝ) × ℝ) × ℝ =>
                  finSnocEquiv (s + 1) (Lmap q)) =
                  dropCoord u ∘ Fappend := by
                funext q i
                rcases q with ⟨⟨pre, oldLast⟩, y⟩
                refine Fin.lastCases ?_ ?_ i
                · have hsucc := hu_last
                  dsimp [Lmap, Fappend, eJoint, finSnocEquiv_apply, dropCoord]
                  rw [hsucc]
                  simp [finSnocEquiv_apply, Fin.snoc_last,
                    MeasurableEquiv.prodCongr, MeasurableEquiv.refl]
                · intro j
                  have hsucc := hu_cast j
                  dsimp [Lmap, Fappend, eJoint, finSnocEquiv_apply, dropCoord]
                  rw [hsucc]
                  simp [finSnocEquiv_apply, Fin.snoc_castSucc,
                    MeasurableEquiv.prodCongr, MeasurableEquiv.refl]
              change Measure.map (fun q => finSnocEquiv (s + 1) (Lmap q)) JointOrig =
                contBridgeLaw x (fun i : Fin (s + 2) => c * (idx i : ℝ))
              rw [hfactor, ← Measure.map_map (measurable_dropCoord u) hFappend]
              change Measure.map (dropCoord u)
                (Measure.map ((⇑(finSnocEquiv (s + 2))) ∘ eJoint) JointOrig) =
                contBridgeLaw x (fun i : Fin (s + 2) => c * (idx i : ℝ))
              rw [← Measure.map_map (finSnocEquiv (s + 2)).measurable eJoint.measurable]
              rw [hmap_eJoint]
              rw [contBridgeLaw_append x timesExt c ht0Ext htmonoExt hc]
              have htime_drop : (fun k : Fin (s + 2) => timesAppend (u.succAbove k)) =
                  fun k : Fin (s + 2) => c * (idx k : ℝ) := by
                funext k
                refine Fin.lastCases ?_ ?_ k
                · rw [hu_last]
                  dsimp [timesAppend, timesExt, idxExt]
                  simp [Fin.snoc_last, hlast_end]
                  ring
                · intro j
                  rw [hu_cast j]
                  dsimp [timesAppend, timesExt, idxExt]
                  simp [Fin.snoc_castSucc]
              rw [contBridgeLaw_marginal_interior x timesAppend ht0Append htmonoAppend
                (Fin.last s)]
              rw [show ((Fin.last s).succ.castSucc) = u from rfl]
              rw [htime_drop]
            · -- The old endpoint is already the last prefix index.
              let idxP : Fin (s + 1) → ℕ := fun i => idx i.castSucc
              have hidxP0 : 0 < idxP 0 := by
                dsimp [idxP]
                simpa using hidx0
              have hmonoP : StrictMono idxP := by
                intro i j hij
                exact hmono (by simpa using hij)
              let timesPrefix : Fin (s + 1) → ℝ := fun i => c * (idxP i : ℝ)
              have hmapF : Measure.map F ν = contBridgeLaw x timesPrefix := by
                simpa [F, idxP, ν, ρ, timesPrefix] using
                  ih s idxP hidxP0 hmonoP prefixLe
              have hF_last : ∀ b : Fin (N + 1) → ℝ,
                  F b (Fin.last s) = b (Fin.last N) := by
                intro b
                dsimp [F, idxP]
                congr 1
                apply Fin.ext
                simpa using hpre_eq
              let dup : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ) × ℝ :=
                fun q => (q, q (Fin.last s))
              have hdup : Measurable dup :=
                measurable_id.prodMk (measurable_pi_apply (Fin.last s))
              have hμ : μ = Measure.map dup (contBridgeLaw x timesPrefix) := by
                have hfun : (fun b : Fin (N + 1) → ℝ => (F b, b (Fin.last N))) =
                    dup ∘ F := by
                  funext b
                  dsimp [dup]
                  rw [hF_last b]
                dsimp [μ]
                rw [← hmapF]
                rw [hfun, ← Measure.map_map hdup hF]
              let Femb : ((Fin (s + 1) → ℝ) × ℝ) →
                  ((Fin (s + 1) → ℝ) × ℝ) × ℝ :=
                fun p => (dup p.1, p.2)
              have hFemb : Measurable Femb :=
                (hdup.comp measurable_fst).prodMk measurable_snd
              let gpre : (Fin (s + 1) → ℝ) × ℝ → ENNReal :=
                fun p => ENNReal.ofReal (mehlerKernel ρ (p.1 (Fin.last s)) p.2)
              have hgpre : Measurable gpre := by
                have hc' : Continuous (fun p : (Fin (s + 1) → ℝ) × ℝ =>
                    mehlerKernel ρ (p.1 (Fin.last s)) p.2) := by
                  unfold mehlerKernel
                  fun_prop
                exact hc'.measurable.ennreal_ofReal
              have ht0P : 0 < timesPrefix 0 :=
                mul_pos hc (by exact_mod_cast hidxP0)
              have htmonoP : StrictMono timesPrefix := by
                intro i j hij
                dsimp [timesPrefix]
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hmonoP hij) hc
              haveI : IsProbabilityMeasure (contBridgeLaw x timesPrefix) := by
                refine ⟨?_⟩
                rw [contBridgeLaw_univ x s timesPrefix ht0P htmonoP]
              have hprod_embed : μ.prod volume =
                  Measure.map Femb ((contBridgeLaw x timesPrefix).prod volume) := by
                have hprod := Measure.map_prod_map (contBridgeLaw x timesPrefix)
                  (volume : Measure ℝ) hdup measurable_id
                calc
                  μ.prod volume = (Measure.map dup (contBridgeLaw x timesPrefix)).prod volume := by
                    rw [hμ]
                  _ = Measure.map (Prod.map dup id)
                      ((contBridgeLaw x timesPrefix).prod volume) := by
                    rw [← hprod]
                    simp [Measure.map_id]
                  _ = Measure.map Femb ((contBridgeLaw x timesPrefix).prod volume) := by
                    rfl
              have hKpair_meas : Measurable Kpair := by
                have hc' : Continuous (fun q : ((Fin (s + 1) → ℝ) × ℝ) × ℝ =>
                    mehlerKernel ρ q.1.2 q.2) := by
                  unfold mehlerKernel
                  fun_prop
                exact hc'.measurable.ennreal_ofReal
              have hdropJoint : Measure.map Lmap JointOrig =
                  ((contBridgeLaw x timesPrefix).prod volume).withDensity gpre := by
                have hJointEq : JointOrig =
                    (Measure.map Femb
                      ((contBridgeLaw x timesPrefix).prod volume)).withDensity Kpair := by
                  dsimp [JointOrig]
                  rw [hprod_embed]
                rw [hJointEq]
                apply map_withDensity_leftInverse hFemb hLmap
                  (fun p => rfl) ((contBridgeLaw x timesPrefix).prod volume)
                  hKpair_meas hgpre
                intro p
                rcases p with ⟨q, y⟩
                dsimp [Femb, dup, Kpair, gpre]
              rw [← Measure.map_map (finSnocEquiv (s + 1)).measurable hLmap]
              rw [hdropJoint]
              have happ := contBridgeLaw_append x timesPrefix c ht0P htmonoP hc
              have hdens_eq : (fun p : (Fin (s + 1) → ℝ) × ℝ =>
                  ENNReal.ofReal (mehlerHeatKernel c (p.1 (Fin.last s)) p.2)) = gpre := by
                funext p
                rfl
              rw [← hdens_eq]
              have htime_eq : Fin.snoc timesPrefix (timesPrefix (Fin.last s) + c) =
                  fun i : Fin (s + 2) => c * (idx i : ℝ) := by
                funext i
                refine Fin.lastCases ?_ ?_ i
                · simp [timesPrefix, idxP, hpre_eq, hlast_end]
                  ring
                · intro j
                  simp only [Fin.snoc_castSucc]
                  rfl
              rw [← htime_eq]
              exact happ

end BookProof.PathMeasureMarginal
