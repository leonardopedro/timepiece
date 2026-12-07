import Mathlib
import BookProof.OSReconstruction.ContinuumManifest
import BookProof.OSReconstruction.MultiplierSelfAdjoint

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
supply convergence (which is exactly the honest boundary the audit records).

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
concrete limit `limitProjection` of the model flow).  They do not prove that the interacting
schedule family converges in the first place: that is the `C6`/`U-C3` Cauchy obligation, and
`PolymerFriedrichs`/`PolymerResolvent` only supply the norm-resolvent convergence of the bounded
perturbation family, not of the tent data.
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
