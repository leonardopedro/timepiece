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

end BookProof.PathMeasureMarginal
