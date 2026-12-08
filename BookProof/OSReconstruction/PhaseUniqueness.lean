import Mathlib
import BookProof.OSReconstruction.Clustering
import BookProof.OSReconstruction.OneParticleBridge
import BookProof.OSReconstruction.L2Multiplier
import BookProof.OSReconstruction.ChapterBridgeGapInvariance

/-!
# Chapter PhaseUniqueness — clustering forces the invariant vacuum to be unique

Plan: `cftproof.md`, **C9** — "Keep uniqueness questions separate: limit along the selected
trajectory, independence of subsequence, regulator/counterterm universality, phase uniqueness and
contact-prescription uniqueness."  The 2026-12-06g audit recorded one absence that the subsequent
waves did not fill: *no phase-uniqueness statement for the reconstruction*.  This module states
the one direction of that question which is a theorem in the OS framework, and names the other.

## 1. The statement

A phase is an invariant state of the Euclidean flow; two phases with distinct invariant vacua
differ by a second observable `F` that the transfer operator fixes.  What the corpus can decide is
the implication

`clustering at positive rate  ⇒  the invariant observable is the vacuum ray`,

because clustering bounds `‖T_τ F‖` by `√C e^{−mτ}‖F‖` off the vacuum
(`osNorm_evol_le_of_clustering`), and an invariant `F` makes the left side `‖F‖` for *every* `τ`.
Letting `τ → ∞` leaves `‖F‖ ≤ 0`.

* `Invariant T F` — `T_τ F = F` for every `τ ≥ 0`, the observable-level form of a phase;
* **`osNorm_eq_zero_of_invariant`** — a centred invariant observable has vanishing OS norm under
  clustering at any positive rate, with no hypothesis on the clustering constant beyond `0 ≤ C`;
* **`invariant_sub_mem_radical`** — so two invariant observables agree in the physical Hilbert
  space `𝔄/𝔑`: `F − G ∈ Radical ω`.  This is the uniqueness statement itself, and it is what a
  "unique invariant vacuum" means once the OS form is read in the quotient;
* **`not_schwingerClustering_of_second_vacuum`** — the contrapositive, which is the phase-mixture
  obstruction: a second centred invariant observable of positive norm excludes clustering at every
  positive rate.  A theory that keeps two invariant vacua is therefore not clustering, and a
  clustering theory has one vacuum in the OS sense.

## 2. The model that keeps the statement honest

`idTimeTranslation` is the degenerate one-parameter group `T_τ = id`, and `evalZeroLF`
(`OSReconstruction.OneParticleBridge`) is the point-evaluation state, whose OS form is rank one
(`evalZero_osBilin`).  On that model

* `evalZero_transferSymmetric` — the identity flow is symmetric for the OS form;
* **`evalZero_clustering`** — the connected correlations vanish identically, so clustering holds at
  every rate with constant `0`.  The hypotheses of §1 are therefore satisfiable, and the module's
  theorem is not an implication with an empty antecedent;
* **`evalZero_no_second_vacuum`** — and the conclusion is the true one there: a centred
  observable of the point-evaluation state already has zero OS norm.

## Honest boundary

This is *not* a proof of phase uniqueness for the interacting reconstruction.  What is proved is
the criterion: uniqueness follows from clustering, and clustering is the Euclidean mass-gap input
that `Clustering` records as open (Bałaban's infrared analysis / the cluster expansion).  The
converse direction — that uniqueness forces clustering — is false as stated: a one-dimensional
invariant subspace is compatible with arbitrarily slow (non-exponential) decay, so the criterion is
one-way.  Nor does anything here decide *which* phase a regulator family selects; that is the
regulator-independence half, closed only in its subsequence form (`OSRegulatorIndependence`), and
`ContinuumManifest.phase_unique_not_forced` remains the record that completion and OS
reconstruction alone force neither uniqueness nor a gap.  The model of §2 is degenerate by
construction (rank-one OS form, identity flow), so it certifies satisfiability and nothing about a
physical theory.
-/

namespace BookProof.OSReconstruction

open BookProof.ReflectionPositivity
open Filter Topology

noncomputable section

/-! ## 1. The invariant vacuum and the clustering criterion -/

/-- **A phase, at the level of observables**: `F` is fixed by the Euclidean time evolution for
every nonnegative time.  It is the observable-level reading of an invariant state — the vacuum ray
of a phase, or a second invariant vector when a theory keeps more than one. -/
def Invariant (T : TimeTranslation) (F : Observable) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → T τ F = F

/-- **Clustering kills a centred invariant observable.**  If `F` is centred (`ω F = 0`) and
invariant, the clustering bound applies at every `τ` with the same left side `‖F‖`, so taking
`τ → ∞` leaves `‖F‖ ≤ 0`.  No smallness of `C` is needed, only `m > 0`. -/
theorem osNorm_eq_zero_of_invariant {ω : LinearFunctional}
    (hRP : IsReflectionPositive (fun F => ω.toFun F)) {T : TimeTranslation} {m C : ℝ}
    (hcl : SchwingerClustering ω T m C) (hsymm : TransferSymmetric ω T) (hC : 0 ≤ C)
    (hm : 0 < m) {F : Observable} (hF : ω.toFun F = 0) (hinv : Invariant T F) :
    osNorm ω F = 0 := by
  have htend : Tendsto (fun τ : ℝ => Real.sqrt C * Real.exp (-(m * τ)) * osNorm ω F)
      atTop (𝓝 0) := by
    simpa using cluster_decay_tendsto_zero (C := Real.sqrt C) (K := osNorm ω F) hm
  have hle : osNorm ω F ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have h := osNorm_evol_le_of_clustering hRP hcl hsymm hC hF hτ
    rwa [hinv τ hτ] at h
  exact le_antisymm hle (osNorm_nonneg ω F)

/-- **The invariant vacuum is unique in the physical Hilbert space.**  Two centred invariant
observables differ by an element of the radical `𝔑`, so they define the same vector of `𝔄/𝔑`:
`F − G ∈ Radical ω`.  This is `cftproof.md` C9's phase uniqueness, stated where the corpus can
state it. -/
theorem invariant_sub_mem_radical {ω : LinearFunctional}
    (hRP : IsReflectionPositive (fun F => ω.toFun F)) {T : TimeTranslation} {m C : ℝ}
    (hcl : SchwingerClustering ω T m C) (hsymm : TransferSymmetric ω T) (hC : 0 ≤ C)
    (hm : 0 < m) {F G : Observable} (hF : ω.toFun F = 0) (hG : ω.toFun G = 0)
    (hFi : Invariant T F) (hGi : Invariant T G) :
    F - G ∈ Radical ω := by
  have hcent : ω.toFun (F - G) = 0 := by
    have h := ω.map_add (F - G) G
    rw [sub_add_cancel, hG] at h
    linarith
  have hinv : Invariant T (F - G) := by
    intro τ hτ
    rw [map_sub, hFi τ hτ, hGi τ hτ]
  have h0 := osNorm_eq_zero_of_invariant hRP hcl hsymm hC hm hcent hinv
  refine mem_radical_of_self_eq_zero ω hRP ?_
  rw [← osNorm_sq ω hRP (F - G), h0]
  simp

/-- **A second invariant vacuum excludes clustering.**  The contrapositive of
`osNorm_eq_zero_of_invariant`: if the theory has a centred invariant observable of positive OS
norm — a second phase's vacuum, distinct from the first in `𝔄/𝔑` — then no clustering bound at a
positive rate holds for it.  A theory that keeps two invariant vacua is not clustering. -/
theorem not_schwingerClustering_of_second_vacuum {ω : LinearFunctional} {T : TimeTranslation}
    (hRP : IsReflectionPositive (fun F => ω.toFun F)) (hsymm : TransferSymmetric ω T)
    {F : Observable} (hF : ω.toFun F = 0) (hinv : Invariant T F) (hpos : 0 < osNorm ω F)
    {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) : ¬ SchwingerClustering ω T m C := by
  intro hcl
  have h0 := osNorm_eq_zero_of_invariant hRP hcl hsymm hC hm hF hinv
  linarith

/-! ## 2. The degenerate model: the identity flow and the point-evaluation state -/

/-- The **identity time translation** `T_τ = id`: the flow of a theory whose observables do not
move.  It is the smallest `TimeTranslation`, and it makes the §1 hypotheses checkable. -/
def idTimeTranslation : TimeTranslation where
  toFun _ := LinearMap.id
  map_zero := rfl
  map_add _ _ := by
    ext F
    rfl

theorem idTimeTranslation_apply (τ : ℝ) (F : Observable) : idTimeTranslation τ F = F := rfl

/-- The identity flow is symmetric for the OS form, because it moves nothing. -/
theorem evalZero_transferSymmetric : TransferSymmetric evalZeroLF idTimeTranslation := by
  intro τ F G
  rfl

/-- **The point-evaluation state clusters at every rate, with constant `0`.**  Its OS form is
rank one (`evalZero_osBilin`), so the connected two-point function is `F 0 · G 0 − F 0 · G 0 = 0`
identically and the clustering inequality holds for every `m` and `C = 0`.  The hypotheses of §1
are therefore satisfiable, on a degenerate model. -/
theorem evalZero_clustering (m : ℝ) : SchwingerClustering evalZeroLF idTimeTranslation m 0 := by
  intro F G τ hτ
  have hconn : connectedCorr evalZeroLF idTimeTranslation F G τ = 0 := by
    simp only [connectedCorr, schwinger]
    rw [idTimeTranslation_apply, evalZero_osBilin]
    simp [evalZeroLF]
  rw [hconn, abs_zero]
  simp

/-- **The point-evaluation model has no second vacuum**, read through the general criterion: its
only centred invariant observables have zero OS norm.  This is a consistency check on §1 — the
theorem's conclusion is the true one in the model where its hypotheses are cheap. -/
theorem evalZero_no_second_vacuum {m : ℝ} (hm : 0 < m) {F : Observable} (hF : F 0 = 0) :
    osNorm evalZeroLF F = 0 :=
  osNorm_eq_zero_of_invariant evalZero_reflectionPositive (evalZero_clustering m)
    evalZero_transferSymmetric le_rfl hm hF (fun _ _ => rfl)

/-! ## 3. The converse fails: a one-dimensional vacuum with no exponential rate

§1 proved that clustering forces the invariant vacuum to be unique.  The converse is false, and
this section proves it on a model rather than asserting it.  The density is `0` at the single
index `0` and `1/(n+1)` everywhere else, so the rates have infimum zero.  The chart measure is
counting measure on `ℕ`, so a.e. equality is equality at every index (`ae_count_nat`) and the
fixed space can be read pointwise.

* `slowFlow_eq_iff` — fixed by the flow at any `τ > 0` iff vanishing off the atom `0`;
* `slowFlow_invariant_eq_of_apply_zero` — hence the fixed space is one-dimensional: an invariant
  class is determined by its value at `0`;
* **`slowFlow_no_flowGap`** — no `FlowGapOn` at any positive rate and any constant, because the
  atom `N` is a unit vector whose image has norm `e^{−τ/(N+1)}`, slower than `e^{−mτ}` once
  `1/(N+1) < m`.

So uniqueness of the invariant vacuum does not give exponential decay, which is the one-way
direction §1's boundary records.  Nothing here is a physical model: it is the counterexample that
keeps "phase uniqueness implies clustering" from being read as an equivalence.
-/

section SlowDecay

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- The chart measure of the witness: counting measure on `ℕ`. -/
abbrev slowMeasure : Measure ℕ := Measure.count

/-- **The slow-decay density**: zero at the single index `0`, and `1/(n+1)` at every `n ≥ 1`.
The rates `1/(n+1)` have infimum `0`, which is what makes the decay slower than any exponential. -/
def slowDensity (n : ℕ) : ℝ := if n = 0 then 0 else ((n : ℝ) + 1)⁻¹

theorem measurable_slowDensity : Measurable slowDensity := measurable_of_countable _

theorem slowDensity_zero : slowDensity 0 = 0 := by simp [slowDensity]

theorem slowDensity_pos {n : ℕ} (hn : n ≠ 0) : 0 < slowDensity n := by
  rw [slowDensity, if_neg hn]
  positivity

theorem slowDensity_nonneg : ∀ᵐ n ∂slowMeasure, 0 ≤ slowDensity n :=
  Filter.Eventually.of_forall fun n => by
    rcases eq_or_ne n 0 with h | h
    · simp [h, slowDensity]
    · exact (slowDensity_pos h).le

/-- **A.e. equality with respect to counting measure on `ℕ` is pointwise equality.**  Every
singleton has measure `1`, so no nonempty set is null. -/
theorem ae_count_nat {P : ℕ → Prop} : (∀ᵐ n ∂slowMeasure, P n) ↔ ∀ n, P n := by
  constructor
  · intro h n
    by_contra hn
    have h0 : slowMeasure {n : ℕ | ¬ P n} = 0 := ae_iff.mp h
    have hsubset : ({n} : Set ℕ) ⊆ {n : ℕ | ¬ P n} := by
      intro m hm
      have hmn : m = n := by simpa using hm
      simpa [hmn] using hn
    have hle : slowMeasure ({n} : Set ℕ) ≤ slowMeasure {n : ℕ | ¬ P n} :=
      measure_mono hsubset
    rw [Measure.count_singleton, h0] at hle
    exact one_ne_zero (le_antisymm hle (zero_le _))
  · exact fun h => Filter.Eventually.of_forall h

/-- The witness flow: multiplication by `e^{−τ f}` for `slowDensity`. -/
def slowFlow (τ : ℝ) : Lp ℝ 2 slowMeasure →L[ℝ] Lp ℝ 2 slowMeasure :=
  expFlow slowDensity measurable_slowDensity slowDensity_nonneg τ

theorem slowFlow_coeFn {τ : ℝ} (hτ : 0 ≤ τ) (u : Lp ℝ 2 slowMeasure) :
    (slowFlow τ u : ℕ → ℝ) =ᵐ[slowMeasure]
      fun n => Real.exp (-(τ * slowDensity n)) * (u : ℕ → ℝ) n :=
  expFlow_coeFn measurable_slowDensity slowDensity_nonneg hτ u

/-- **The fixed space of the witness flow is the line of the atom `0`.**  At time `τ > 0` a class
is fixed iff it vanishes off `0`: where the density is positive the multiplier is strictly smaller
than `1`, and where it is zero the multiplier is `1`. -/
theorem slowFlow_eq_iff (u : Lp ℝ 2 slowMeasure) {τ : ℝ} (hτ : 0 < τ) :
    slowFlow τ u = u ↔ ∀ n, n ≠ 0 → (u : ℕ → ℝ) n = 0 := by
  constructor
  · intro h n hn
    have hpt : ∀ᵐ x ∂slowMeasure,
        Real.exp (-(τ * slowDensity x)) * (u : ℕ → ℝ) x = (u : ℕ → ℝ) x := by
      filter_upwards [slowFlow_coeFn hτ.le u] with x hx
      rw [← hx, h]
    have hx := (ae_count_nat.mp hpt) n
    have hlt : Real.exp (-(τ * slowDensity n)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hτ (slowDensity_pos hn)])
    have hzero : (Real.exp (-(τ * slowDensity n)) - 1) * (u : ℕ → ℝ) n = 0 := by
      have hsub : Real.exp (-(τ * slowDensity n)) * (u : ℕ → ℝ) n - (u : ℕ → ℝ) n = 0 := by
        linarith
      calc (Real.exp (-(τ * slowDensity n)) - 1) * (u : ℕ → ℝ) n
          = Real.exp (-(τ * slowDensity n)) * (u : ℕ → ℝ) n - (u : ℕ → ℝ) n := by ring
        _ = 0 := hsub
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (ne_of_lt hlt))
  · intro h
    refine Lp.ext ?_
    filter_upwards [slowFlow_coeFn hτ.le u] with n hn
    rw [hn]
    rcases eq_or_ne n 0 with h0 | h0
    · rw [h0, slowDensity_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
    · rw [h n h0, mul_zero]

/-- **The invariant vacuum is one-dimensional**: two classes fixed by the witness flow that agree
at the atom `0` are equal, because both vanish everywhere else. -/
theorem slowFlow_invariant_eq_of_apply_zero {u v : Lp ℝ 2 slowMeasure} {τ : ℝ} (hτ : 0 < τ)
    (hu : slowFlow τ u = u) (hv : slowFlow τ v = v)
    (h0 : (u : ℕ → ℝ) 0 = (v : ℕ → ℝ) 0) : u = v := by
  have hup := (slowFlow_eq_iff u hτ).mp hu
  have hvp := (slowFlow_eq_iff v hτ).mp hv
  refine Lp.ext (Filter.Eventually.of_forall fun n => ?_)
  rcases eq_or_ne n 0 with h | h
  · rw [h]; exact h0
  · rw [hup n h, hvp n h]

/-- The unit vector at the atom `N`. -/
def slowAtom (N : ℕ) : Lp ℝ 2 slowMeasure :=
  indicatorConstLp 2 (measurableSet_singleton N) (by simp [slowMeasure]) (1 : ℝ)

theorem norm_slowAtom (N : ℕ) : ‖slowAtom N‖ = 1 := by
  rw [slowAtom, norm_indicatorConstLp' (p := (2 : ℝ≥0∞)) (by norm_num)
    (by simp [slowMeasure])]
  have hreal : slowMeasure.real ({N} : Set ℕ) = 1 := by
    simp [Measure.real, slowMeasure]
  rw [hreal]
  norm_num

/-- **The flow scales an atom by the exponential of its own density.** -/
theorem slowFlow_slowAtom (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    slowFlow τ (slowAtom N) = Real.exp (-(τ * slowDensity N)) • slowAtom N := by
  have hind : ∀ᵐ n ∂slowMeasure,
      (slowAtom N : ℕ → ℝ) n = ({N} : Set ℕ).indicator (fun _ => (1 : ℝ)) n :=
    indicatorConstLp_coeFn (μ := slowMeasure) (s := {N}) (c := (1 : ℝ))
  refine Lp.ext ?_
  filter_upwards [slowFlow_coeFn hτ (slowAtom N), hind,
    Lp.coeFn_smul (Real.exp (-(τ * slowDensity N))) (slowAtom N)] with n h1 h2 h3
  rw [h1, h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : n = N
  · subst h
    rw [h2]
  · have hnot : n ∉ ({N} : Set ℕ) := by simpa using h
    rw [h2]
    simp [hnot]

/-- **No positive exponential rate bounds the witness flow.**  For any rate `m > 0` and any
constant `C`, the atom `N` with `1/(N+1) < m` is a unit vector whose image keeps norm
`e^{−τ/(N+1)}`, which exceeds `C e^{−mτ}` once `τ` is large.  Hence the one-dimensional vacuum of
`slowFlow_eq_iff` comes with no `FlowGapOn`: uniqueness does not give clustering. -/
theorem slowFlow_no_flowGap {m C : ℝ} (hm : 0 < m) :
    ¬ BridgeGapInvariance.FlowGapOn slowFlow (0 : Lp ℝ 2 slowMeasure) m C := by
  intro hgap
  obtain ⟨N, hN⟩ : ∃ N : ℕ, slowDensity N < m := by
    obtain ⟨k, hk⟩ := exists_nat_gt m⁻¹
    refine ⟨k + 1, ?_⟩
    have hk' : m⁻¹ < (k : ℝ) + 1 := by
      have : (k : ℝ) < (k : ℝ) + 1 := by linarith
      linarith
    have hx : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hd : slowDensity (k + 1) = ((k : ℝ) + 2)⁻¹ := by
      rw [slowDensity, if_neg (by omega : k + 1 ≠ 0)]
      push_cast
      ring_nf
    rw [hd]
    have hlt : ((k : ℝ) + 2)⁻¹ < ((k : ℝ) + 1)⁻¹ :=
      (inv_lt_inv₀ (by linarith : (0 : ℝ) < (k : ℝ) + 2) hx).mpr (by linarith)
    have hlt2 : ((k : ℝ) + 1)⁻¹ < m := by
      simpa using (inv_lt_inv₀ hx (inv_pos.mpr hm)).mpr hk'
    linarith
  have hd : 0 < m - slowDensity N := by linarith
  have htend : Tendsto (fun τ : ℝ => Real.exp ((m - slowDensity N) * τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hd tendsto_id)
  obtain ⟨τ, hτC, hτ0⟩ := (htend.eventually (eventually_ge_atTop (C + 1))).and
    (eventually_ge_atTop (0 : ℝ)) |>.exists
  have hgap' := hgap τ hτ0 (slowAtom N)
  rw [slowFlow_slowAtom N hτ0, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le, norm_slowAtom, mul_one] at hgap'
  -- `e^{−τd} ≤ C e^{−mτ}`, so multiplying by `e^{mτ}` gives `e^{(m−d)τ} ≤ C`
  have hgap'' : Real.exp (-(τ * slowDensity N)) ≤ C * Real.exp (-m * τ) := by
    simpa using hgap'
  have hmul := mul_le_mul_of_nonneg_right hgap'' (Real.exp_nonneg (m * τ))
  have hleft : Real.exp (-(τ * slowDensity N)) * Real.exp (m * τ)
      = Real.exp ((m - slowDensity N) * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hright : (C * Real.exp (-m * τ)) * Real.exp (m * τ) = C := by
    rw [mul_assoc, ← Real.exp_add, show -m * τ + m * τ = 0 by ring, Real.exp_zero, mul_one]
  rw [hleft, hright] at hmul
  linarith

end SlowDecay

end

end BookProof.OSReconstruction
