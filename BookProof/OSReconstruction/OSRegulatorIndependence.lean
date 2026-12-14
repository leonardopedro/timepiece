import Mathlib
import BookProof.OSReconstruction.ContinuumManifest
import BookProof.OSReconstruction.MultiplierSelfAdjoint
import BookProof.BalabanRG.Convergence

/-!
# Subsequence / regulator independence of the OS limit

`CONSOLIDATED_PLAN.md` 2026-12-06g's audit lists the second item `C9` still owes: *nothing in the
corpus compares limits along different sequences, different regulators or different contact
prescriptions; `HorizonSchedule` fixes a schedule, not the independence of the limit from it.*  This
module states and proves what that comparison is, on the two regulators the OS reconstruction
actually has.

## The subsequence principle

Convergence is a property of the tail, so a cofinal subsequence of a convergent family converges to
the *same* limit, and any two cofinal subsequences do:

* `tendsto_subseq` — `x → a` and `φ → ∞` give `x ∘ φ → a`;
* `subseq_limit_eq` — a cofinal subsequence's limit equals the family's;
* `cofinal_subseq_same_limit` — two cofinal subsequences of one convergent family have equal
  limits.

These are the abstract content of "the limit does not depend on the chosen subsequence".  They are
about limits that *exist*: the principle removes the dependence on the subsequence, it does not
supply convergence by itself.  What it lacks is boundedness, and that is the whole of the gap (§
"Existence from subsequential uniqueness" below): a bounded family whose cofinal subsequences never
disagree *does* converge, and the two witnesses at the end of that section show that neither
hypothesis can be dropped.

## The time regulator

The multiplier model's flow converges strongly to `limitProjection D` along the continuous time
parameter (`tendsto_flowOfHCLM_atTop`).  Composing with any sequence of times tending to infinity
gives the same limit (`flow_tendsto_along_times`), and passing to a cofinal subsequence of times
does not change it (`flow_times_subseq_independent`): the OS limit is independent of the time
regulator.

## The schedule regulator

`HorizonSchedule`'s tent data are independent of the schedule wherever both schedules carry the
grade:

* `tentPoly_schedule_independent` / `tentNormSq_schedule_independent` — the tent polynomial and
  its squared norm at physical grade `k` are the same for every schedule whose horizon contains
  `k` (both equal the `M`-independent `probHermiteQ k` / `k!`);
* `exists_common_refinement` — any two schedules have a common refinement (a schedule whose
  horizon dominates both), via `HorizonSchedule.refine`;
* `exists_schedule_realizing` — every finite grade is realized by some schedule, so the family of
  schedules is cofinal in the grades.

This is the schedule half of regulator independence: the *finite* tent data are schedule-independent
and every finite piece of them is reached by some regulator.  The passage from the compatible
finite data to one continuum limit is not proved.

## Boundary

The theorems here make the limit independent of the regulator *given* that it exists (or given the
concrete limit `limitProjection` of the model flow).  For a *bounded* family that is also the whole
gap: `exists_tendsto_of_cofinal_subseq_unique` derives convergence from the agreement of cofinal
subsequences plus a bound, and the two witnesses in that section show that neither hypothesis can
be dropped.  So the `C6`/`U-C3` obligation for the interacting schedule family is exactly its
bound (or, equivalently, the summability of its increments); what is not proved is that the
tent-data family has one.  `PolymerFriedrichs`/`PolymerResolvent` supply the norm-resolvent
convergence of the bounded perturbation family, not of the tent data.
-/

namespace BookProof.OSReconstruction

open Filter Topology MeasureTheory
open BookProof.OSReconstruction.ContinuumManifest
open BookProof.Ultrafinitism.ChapterGegenbauerCCR

noncomputable section

/-! ## The subsequence principle -/

/-- **A cofinal subsequence of a convergent family converges to the same limit.** -/
theorem tendsto_subseq {α : Type*} [TopologicalSpace α] {x : ℕ → α} {a : α} {φ : ℕ → ℕ}
    (hx : Tendsto x atTop (𝓝 a)) (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 a) :=
  hx.comp hφ

/-- **A cofinal subsequence's limit is the family's limit.** -/
theorem subseq_limit_eq {α : Type*} [TopologicalSpace α] [T2Space α] {x : ℕ → α} {a b : α}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (ha : Tendsto x atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 b)) : b = a :=
  tendsto_nhds_unique hb (ha.comp hφ)

/-- **Two cofinal subsequences of one convergent family have the same limit.** -/
theorem cofinal_subseq_same_limit {α : Type*} [TopologicalSpace α] [T2Space α]
    {x : ℕ → α} {a b : α} {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    (ha : Tendsto x atTop (𝓝 a)) (hb : Tendsto (fun n : ℕ => x (ψ n)) atTop (𝓝 b)) :
    a = b :=
  tendsto_nhds_unique (ha.comp hψ) hb

/-! ## Existence from subsequential uniqueness

`cofinal_subseq_same_limit` identifies a limit that exists.  In the other direction the corpus's
independence results are, up to one hypothesis, the same statement as existence: a family bounded
in an interval has a cluster point by compactness, and uniqueness of cluster points makes it a
limit.  So for a bounded family the open half of `C6`/`C9` is not "add convergence", it is "add the
bound".

* `tendsto_of_unique_subseq_limit` — a family in `[a, b]` every cofinal subsequence of which
  converges (when it converges at all) to `L` converges to `L`;
* `exists_tendsto_of_cofinal_subseq_unique` — the same statement without naming `L`: a family in
  `[a, b]` whose cofinal subsequences never disagree has a limit, and the limit is in `[a, b]`.

The scalar form is the `ℝ`-instance of a statement about any space, and the vector-valued form is
the one the schedule family needs (§"The vector-valued analogue" below).  There the replacement
for "bounded in `[a, b]`" is *compactness* of a set containing the family, not boundedness: a
bounded subset of an infinite-dimensional Hilbert space need not be relatively compact.  In a
complete space the hypothesis the corpus actually supplies — the `C6` certificate's Cauchy
sequence — is enough by itself.

Both hypotheses are genuinely used.  `altSeq_two_cluster_points` and `altSeq_not_tendsto` exhibit a
bounded family with two cluster points, so uniqueness fails and there is no limit;
`natCast_not_tendsto` exhibits a family with no convergent cofinal subsequence at all, so
uniqueness holds vacuously and there is still no limit.
-/

/-! ### The vector-valued analogue

The scalar statement is compactness in disguise: `[a, b]` is a compact set.  In an arbitrary space
the hypothesis has to be stated as such, since a bounded set need not be relatively compact
(otherwise every bounded sequence in a Hilbert space would converge on a subsequence).  So the
general form replaces "bounded in `[a, b]`" by "contained in a compact `K`", and the compactness
supplies the cluster point through `IsCompact.tendsto_subseq` exactly as before.

In a complete space there is a second, weaker form: a Cauchy family's range is totally bounded, so
its closure is compact, and the compact statement applies.  That is the shape the `C6` certificate
produces (`BookProof.BalabanRG.C6Certificate.cauchy`), which is why it is stated separately.
-/

/-- **A family in a compact set with a single cluster point converges to it** (any topological
space, not just `ℝ`).  Compactness gives every subsequence a convergent sub-subsequence
(`IsCompact.tendsto_subseq`), and `Filter.tendsto_of_subseq_tendsto` turns that plus the agreement
of all the limits into convergence. -/
theorem tendsto_of_unique_subseq_limit_compact {F : Type*} [TopologicalSpace F]
    [FirstCountableTopology F] {K : Set F} (hK : IsCompact K) {x : ℕ → F}
    (hx : ∀ n, x n ∈ K) {L : F}
    (huniq : ∀ (φ : ℕ → ℕ) (M : F), Tendsto φ atTop atTop →
      Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 M) → M = L) :
    Tendsto x atTop (𝓝 L) := by
  refine Filter.tendsto_of_subseq_tendsto (fun ns hns => ?_)
  obtain ⟨M, -, ψ, hψ, htend⟩ := hK.tendsto_subseq (fun n => hx (ns n))
  have hcomp : Tendsto (fun n : ℕ => x (ns (ψ n))) atTop (𝓝 M) := by
    simpa [Function.comp_def] using htend
  refine ⟨ψ, ?_⟩
  simpa [huniq (fun n => ns (ψ n)) M (hns.comp hψ.tendsto_atTop) hcomp] using hcomp

/-- **Existence from subsequential agreement, in an arbitrary space**: a family in a compact `K`
whose cofinal subsequences never have two different limits converges, and the common limit is in
`K`. -/
theorem exists_tendsto_of_cofinal_subseq_unique_compact {F : Type*} [TopologicalSpace F]
    [FirstCountableTopology F] {K : Set F} (hK : IsCompact K) {x : ℕ → F}
    (hx : ∀ n, x n ∈ K)
    (huniq : ∀ (φ ψ : ℕ → ℕ) (M N : F), Tendsto φ atTop atTop →
      Tendsto ψ atTop atTop →
      Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 M) →
      Tendsto (fun n : ℕ => x (ψ n)) atTop (𝓝 N) → M = N) :
    ∃ L ∈ K, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, hL, σ, hσ, hσt⟩ := hK.tendsto_subseq hx
  refine ⟨L, hL, tendsto_of_unique_subseq_limit_compact hK hx ?_⟩
  intro φ M hφ hφt
  exact huniq φ σ M L hφ hσ.tendsto_atTop hφt hσt

/-- **A Cauchy family in a complete space with a single cluster point converges to it.**  The range
of a Cauchy sequence is totally bounded (`CauchySeq.totallyBounded_range`), so its closure is
compact, and the compact statement applies to that closure.  This is the form in which the `C6`
certificate would give the interacting schedule limit: `C6Certificate.cauchy` is the hypothesis, the
agreement of the subsequential limits is the regulator-independence input, and the conclusion is
existence. -/
theorem tendsto_of_cauchy_of_unique_subseq_limit {F : Type*} [PseudoMetricSpace F]
    [CompleteSpace F] {x : ℕ → F} {L : F} (hc : CauchySeq x)
    (huniq : ∀ (φ : ℕ → ℕ) (M : F), Tendsto φ atTop atTop →
      Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 M) → M = L) :
    Tendsto x atTop (𝓝 L) := by
  have hTB : TotallyBounded (closure (Set.range x)) := hc.totallyBounded_range.closure
  have hK : IsCompact (closure (Set.range x)) := hTB.isCompact_of_isClosed isClosed_closure
  exact tendsto_of_unique_subseq_limit_compact hK (fun n => subset_closure ⟨n, rfl⟩) huniq

/-- **The interacting schedule limit from a `C6` certificate and subsequential agreement.**
`C6Certificate.cauchy` supplies the Cauchy hypothesis — the summable physical envelope and solver
remainder — and the regulator-independence input supplies the agreement of the subsequential
limits.  The conclusion is existence of the limit `L`, not only its independence from the schedule:
for a `C6`-bounded family the two are the same statement. -/
theorem c6Certificate_tendsto_of_unique_subseq_limit {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (C : BookProof.BalabanRG.C6Certificate E) {L : E}
    (huniq : ∀ (φ : ℕ → ℕ) (M : E), Tendsto φ atTop atTop →
      Tendsto (fun n : ℕ => C.psi (φ n)) atTop (𝓝 M) → M = L) :
    Tendsto C.psi atTop (𝓝 L) :=
  tendsto_of_cauchy_of_unique_subseq_limit C.cauchy huniq

/-! ### The scalar case, as the `K = [a, b]` instance -/

/-- **A bounded family with a single cluster point converges to it.**  `[a, b]` is compact
(`isCompact_Icc`), so this is `tendsto_of_unique_subseq_limit_compact` in `ℝ`. -/
theorem tendsto_of_unique_subseq_limit {x : ℕ → ℝ} {a b L : ℝ}
    (hx : ∀ n, x n ∈ Set.Icc a b)
    (huniq : ∀ (φ : ℕ → ℕ) (M : ℝ), Tendsto φ atTop atTop →
      Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 M) → M = L) :
    Tendsto x atTop (𝓝 L) :=
  tendsto_of_unique_subseq_limit_compact (K := Set.Icc a b) isCompact_Icc hx huniq

/-- **Existence from subsequential agreement.**  A family in `[a, b]` whose cofinal subsequences
never have two different limits converges, and the common limit is the one in `[a, b]`.  This is the
form in which the regulator-independence results would give existence: the missing hypothesis is the
bound, not the convergence. -/
theorem exists_tendsto_of_cofinal_subseq_unique {x : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ n, x n ∈ Set.Icc a b)
    (huniq : ∀ (φ ψ : ℕ → ℕ) (M N : ℝ), Tendsto φ atTop atTop →
      Tendsto ψ atTop atTop →
      Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 M) →
      Tendsto (fun n : ℕ => x (ψ n)) atTop (𝓝 N) → M = N) :
    ∃ L ∈ Set.Icc a b, Tendsto x atTop (𝓝 L) :=
  exists_tendsto_of_cofinal_subseq_unique_compact (K := Set.Icc a b) isCompact_Icc hx huniq

/-! ### Neither hypothesis can be dropped -/

/-- The alternating family `0, 1, 0, 1, …`: bounded, and not convergent. -/
def altSeq (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1

theorem altSeq_mem (n : ℕ) : altSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold altSeq
  split <;> simp

theorem altSeq_two_mul (n : ℕ) : altSeq (2 * n) = 0 := by
  have : (2 * n) % 2 = 0 := by omega
  simp [altSeq, this]

theorem altSeq_two_mul_add_one (n : ℕ) : altSeq (2 * n + 1) = 1 := by
  have : (2 * n + 1) % 2 = 1 := by omega
  simp [altSeq, this]

theorem tendsto_two_mul : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩)

theorem tendsto_two_mul_add_one : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩)

/-- **Boundedness alone does not give convergence**: the even and the odd cofinal subsequences of
`altSeq` converge to `0` and to `1`, so the uniqueness hypothesis of
`exists_tendsto_of_cofinal_subseq_unique` fails. -/
theorem altSeq_two_cluster_points :
    Tendsto (fun n : ℕ => altSeq (2 * n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => altSeq (2 * n + 1)) atTop (𝓝 1) := by
  constructor
  · simp [altSeq_two_mul]
  · simp [altSeq_two_mul_add_one]

/-- `altSeq` has no limit. -/
theorem altSeq_not_tendsto : ¬ ∃ L : ℝ, Tendsto altSeq atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨h0, h1⟩ := altSeq_two_cluster_points
  have hL1 : L = 1 := tendsto_nhds_unique (hL.comp tendsto_two_mul_add_one) h1
  have hL0 : L = 0 := tendsto_nhds_unique (hL.comp tendsto_two_mul) h0
  linarith

/-- **Subsequential agreement alone does not give convergence**: `n ↦ n` has no convergent cofinal
subsequence, so the uniqueness hypothesis holds vacuously, and it has no limit either. -/
theorem natCast_not_tendsto : ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hlt : ∀ᶠ n : ℕ in atTop, (n : ℝ) < L + 1 :=
    hL.eventually (Iio_mem_nhds (lt_add_one L))
  have hge : ∀ᶠ n : ℕ in atTop, L + 1 ≤ (n : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (L + 1)
    exact eventually_atTop.2 ⟨m, fun n hn => le_trans hm (by exact_mod_cast hn)⟩
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  linarith

/-! ## The time regulator of the multiplier flow -/

variable {Λ : OSState} {T : TimeTranslation}
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- **The flow along any Euclidean-time sequence tending to infinity.**  The OS time regulator is
an arbitrary sequence `t n → ∞`; the limit is the model's `limitProjection`, independent of the
sequence. -/
theorem flow_tendsto_along_times (D : MulModel X ν Λ T) {t : ℕ → ℝ}
    (_ht : Tendsto t atTop atTop) (y : Hphys Λ) :
    Tendsto (fun n : ℕ => flowOfHCLM D (t n) y) atTop (𝓝 (limitProjection D y)) :=
  (tendsto_flowOfHCLM_atTop D y).comp _ht

/-- **Independence of the time regulator from a cofinal subsequence**: passing to a subsequence of
the Euclidean times does not change the limit. -/
theorem flow_times_subseq_independent (D : MulModel X ν Λ T) {t : ℕ → ℝ}
    (_ht : Tendsto t atTop atTop) {φ : ℕ → ℕ} (_hφ : Tendsto φ atTop atTop) (y : Hphys Λ) :
    Tendsto (fun n : ℕ => flowOfHCLM D (t (φ n)) y) atTop (𝓝 (limitProjection D y)) :=
  (flow_tendsto_along_times D _ht y).comp _hφ

/-! ## The schedule regulator -/

namespace ContinuumManifest

namespace HorizonSchedule

/-- **The schedule refined to a larger scale index**: the same reference spacing, volume, capacity
and precision, at `q' ≥ q`.  Refinement is what makes the family of schedules directed. -/
def refine (H : HorizonSchedule) (q : ℕ) (hq : H.q ≤ q) : HorizonSchedule where
  q := q
  q_ge_two := le_trans H.q_ge_two hq
  reference := H.reference
  reference_pos := H.reference_pos
  volume := H.volume
  volume_pos := H.volume_pos
  hermiteRank := H.hermiteRank
  coordCapacity := H.coordCapacity
  precision := H.precision

@[simp] theorem refine_q (H : HorizonSchedule) (q : ℕ) (hq : H.q ≤ q) :
    (H.refine q hq).q = q := rfl

@[simp] theorem refine_reference (H : HorizonSchedule) (q : ℕ) (hq : H.q ≤ q) :
    (H.refine q hq).reference = H.reference := rfl

/-- Refinement does not shrink the horizon. -/
theorem horizon_le_refine (H : HorizonSchedule) (q : ℕ) (hq : H.q ≤ q) :
    H.horizon ≤ (H.refine q hq).horizon :=
  horizon_mono hq

end HorizonSchedule

/-- **Every two schedules have a common refinement**, so the schedule family is directed: the
common refinement dominates both horizons. -/
theorem exists_common_refinement (H H' : HorizonSchedule) :
    ∃ H'' : HorizonSchedule, H.horizon ≤ H''.horizon ∧ H'.horizon ≤ H''.horizon :=
  ⟨H'.refine (max H.q H'.q) (le_max_right _ _),
    horizon_mono (le_max_left _ _), horizon_mono (le_max_right _ _)⟩

/-- **The tent polynomial at a physical grade is schedule-independent**: every schedule whose
horizon contains `k` gives the same value, because both equal the `M`-independent
`probHermiteQ k`. -/
theorem tentPoly_schedule_independent {H H' : HorizonSchedule} {k : ℕ} {x : ℚ}
    (hH : k ≤ H.horizon) (hH' : k ≤ H'.horizon) :
    tentPoly H.horizon k x = tentPoly H'.horizon k x := by
  rw [tentPoly_eq_probHermiteQ k H.horizon hH, tentPoly_eq_probHermiteQ k H'.horizon hH']

/-- **The tent squared norms are schedule-independent** on physical grades: both are `k!`. -/
theorem tentNormSq_schedule_independent {H H' : HorizonSchedule} {k : ℕ}
    (hH : k ≤ H.horizon) (hH' : k ≤ H'.horizon) :
    tentNormSq H.horizon k = tentNormSq H'.horizon k := by
  rw [tentNormSq_eq_factorial k H.horizon hH, tentNormSq_eq_factorial k H'.horizon hH']

/-- **Every finite grade is realized by some schedule**: the family of horizons is cofinal in `ℕ`,
so no finite piece of tent data is lost by staying on schedules. -/
theorem exists_schedule_realizing (A : ℕ) : ∃ H : HorizonSchedule, A ≤ H.horizon := by
  obtain ⟨q, hq⟩ := exists_horizon_gt A
  refine ⟨HorizonSchedule.mk (max q 2) (le_max_right _ _) 1 one_pos 1 one_pos 0 0 0, ?_⟩
  have hle : (4 : ℕ) ^ q ≤ 4 ^ max q 2 :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hlt : A < 4 ^ max q 2 := lt_of_lt_of_le hq hle
  simpa [HorizonSchedule.horizon] using hlt.le

end ContinuumManifest

end

end BookProof.OSReconstruction
