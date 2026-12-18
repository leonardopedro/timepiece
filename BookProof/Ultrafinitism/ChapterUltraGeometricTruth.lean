import BookProof.Ultrafinitism.ChapterGegenbauerCCR
import BookProof.Ultrafinitism.ChapterGramPolyDecision

/-!
# Chapter UltraGeometricTruth — Constructive Bounded Geometric Truth in `ℚ^(2M)`

Workstream 4 of `PLAN_ULTRAFINITIST_PNP.md`.  This module replaces the
non-constructive `PnpProof/GeometricTruth.lean` (`okOf`, `Classical.choice`,
infinite `ℓ²`) with a strictly computable rational model on the `2M`-dimensional
mirrored-tent space `Fin (2 * M) → ℚ`.

All definitions and theorems are over `ℕ`/`ℚ` and contain no `sorry`.  On this
Mathlib toolchain `Rat` arithmetic and `Fintype`/`Finset` API carry
`Classical.choice`, so `#print axioms` reports the standard footprint for the
residual/Gram results; `geometric_restatement_not_decision` itself is
`[propext, Quot.sound]`-only.  The honesty theorem records that the bounded
search `okOfFin` costs `O(M * B)` steps and stores its result; it does not
decide SAT in polynomial time.

## Main results

* `BoundedPi02`, `okOfFin`, `okOfFin_true_iff` — computable bounded `Π⁰₂` truth
  by finite Boolean search.
* `psiOfFin` — rational vector with `(if g k then 1 else 0) / (k + 1)` on the
  physical sector `k < M` and `0` on mirror modes.
* `tentDot_psiOfFin_sub_eq_zero_iff` — the truth residual vanishes in the
  rational `tentDot` norm iff `BoundedPi02 M B p`.
* `psiOfFin_horizon_coherent`, `psiOfFin_horizon_coherent_dot` — horizon
  enlargement through `tentEmbedHorizon` preserves exact inner products.
* `psiOfFin_decideGram_cert` — the truth residual is certified by a `2 × 2`
  rational Gram matrix through `decideGram`.
-/

namespace BookProof.Ultrafinitism.ChapterUltraGeometricTruth

open scoped BigOperators Matrix
open BookProof.Ultrafinitism.ChapterGegenbauerCCR
open BookProof.Ultrafinitism.ChapterGramPolyDecision

/-! ## 1. Computable bounded `Π⁰₂` truth -/

/-- Bounded `Π⁰₂` truth: for every `x : Fin M` there is a witness `y : Fin B`. -/
def BoundedPi02 (M B : ℕ) (p : Fin M → Fin B → Bool) : Prop :=
  ∀ x : Fin M, ∃ y : Fin B, p x y = true

/-- Completely computable Boolean search up to `B`; uses only finite `decide`. -/
def okOfFin (M B : ℕ) (p : Fin M → Fin B → Bool) : Fin M → Bool :=
  fun x => decide (∃ y : Fin B, p x y = true)

theorem okOfFin_true_iff (M B : ℕ) (p : Fin M → Fin B → Bool) (x : Fin M) :
    okOfFin M B p x = true ↔ ∃ y : Fin B, p x y = true := by
  simp [okOfFin]

/-- Worst-case number of Boolean tests performed by `okOfFin`. -/
def boundedSearchSteps (M B : ℕ) : ℕ := M * B

/-- **Honesty theorem (`geometric_restatement_not_decision`).**  The rational
geometric restatement is exactly the bounded search result `okOfFin`, whose
evaluation takes `M * B` Boolean tests.  When `M` and `B` encode circuits or
witnesses of size `2 ^ n`, the vector stores the search output and does not
decide SAT in polynomial time. -/
theorem geometric_restatement_not_decision (M B : ℕ) (p : Fin M → Fin B → Bool) :
    (BoundedPi02 M B p ↔ ∀ x : Fin M, okOfFin M B p x = true) ∧
    (∀ x : Fin M, okOfFin M B p x = true ↔ ∃ y : Fin B, p x y = true) := by
  constructor
  · constructor
    · intro h x
      exact (okOfFin_true_iff M B p x).mpr (h x)
    · intro h x
      exact (okOfFin_true_iff M B p x).mp (h x)
  · intro x
    exact okOfFin_true_iff M B p x

/-! ## 2. The rational physical-sector vector `psiOfFin` -/

/-- Place `(if g k then 1 else 0) / (k + 1)` on the physical sector `k < M`
and `0` on mirror closure modes `M ≤ k < 2 * M`. -/
def psiOfFin (M : ℕ) (g : Fin M → Bool) : Fin (2 * M) → ℚ :=
  fun k =>
    if h : (k : ℕ) < M then
      (if g ⟨(k : ℕ), h⟩ then (1 : ℚ) else 0) / (((k : ℕ) + 1 : ℕ) : ℚ)
    else 0

/-- The all-ones reference vector `psiOfFin M (fun _ => true)`. -/
def psiTrueFin (M : ℕ) : Fin (2 * M) → ℚ :=
  psiOfFin M (fun _ => true)

theorem psiOfFin_apply_lt {M : ℕ} (g : Fin M → Bool) {k : Fin (2 * M)}
    (hk : (k : ℕ) < M) :
    psiOfFin M g k =
      (if g ⟨(k : ℕ), hk⟩ then (1 : ℚ) else 0) / (((k : ℕ) + 1 : ℕ) : ℚ) := by
  simp [psiOfFin, hk]

theorem psiOfFin_apply_ge {M : ℕ} (g : Fin M → Bool) {k : Fin (2 * M)}
    (hk : M ≤ (k : ℕ)) : psiOfFin M g k = 0 := by
  have hnot : ¬ (k : ℕ) < M := Nat.not_lt.mpr hk
  simp [psiOfFin, hnot]

theorem psiTrueFin_apply_lt {M : ℕ} {k : Fin (2 * M)} (hk : (k : ℕ) < M) :
    psiTrueFin M k = 1 / (((k : ℕ) + 1 : ℕ) : ℚ) := by
  rw [psiTrueFin, psiOfFin_apply_lt (fun _ => true) hk]
  simp

/-- The residual vector vanishes iff `g` is identically `true`. -/
theorem psiOfFin_sub_eq_zero_iff (M B : ℕ) (p : Fin M → Fin B → Bool) :
    (fun k : Fin (2 * M) =>
      psiOfFin M (okOfFin M B p) k - psiTrueFin M k) = 0 ↔
      BoundedPi02 M B p := by
  constructor
  · intro h x
    let k : Fin (2 * M) := ⟨x.val, by omega⟩
    have hk : (k : ℕ) < M := x.isLt
    have hz := congrFun h k
    simp only [Pi.zero_apply] at hz
    have hsub : psiOfFin M (okOfFin M B p) k = psiTrueFin M k := sub_eq_zero.mp hz
    rw [psiOfFin_apply_lt _ hk, psiTrueFin_apply_lt hk] at hsub
    have hD : (((k : ℕ) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hnum : (if okOfFin M B p ⟨(k : ℕ), hk⟩ then (1 : ℚ) else 0) = 1 := by
      have hmul := congrArg (fun q : ℚ => q * (((k : ℕ) + 1 : ℕ) : ℚ)) hsub
      field_simp [hD] at hmul
      simpa using hmul
    have hok : okOfFin M B p ⟨(k : ℕ), hk⟩ = true := by
      by_cases hb : okOfFin M B p ⟨(k : ℕ), hk⟩ = true
      · exact hb
      · have hbf : okOfFin M B p ⟨(k : ℕ), hk⟩ = false := by
          cases h' : okOfFin M B p ⟨(k : ℕ), hk⟩ <;> simp_all
        simp [hbf] at hnum
    have hk_eq : (⟨(k : ℕ), hk⟩ : Fin M) = x := Fin.ext rfl
    rw [hk_eq] at hok
    exact (okOfFin_true_iff M B p x).mp hok
  · intro h
    funext k
    simp only [Pi.zero_apply]
    by_cases hk : (k : ℕ) < M
    · have hok : okOfFin M B p ⟨(k : ℕ), hk⟩ = true :=
        (okOfFin_true_iff M B p ⟨(k : ℕ), hk⟩).mpr (h ⟨(k : ℕ), hk⟩)
      rw [psiOfFin_apply_lt _ hk, psiTrueFin_apply_lt hk, hok]
      simp
    · have hge : M ≤ (k : ℕ) := Nat.le_of_not_lt hk
      rw [psiOfFin_apply_ge _ hge, psiTrueFin, psiOfFin_apply_ge _ hge]
      simp

/-- **Truth residual criterion:** the weighted inner product of the residual
vector with itself is zero iff `BoundedPi02 M B p`. -/
theorem tentDot_psiOfFin_sub_eq_zero_iff (M B : ℕ) (p : Fin M → Fin B → Bool) :
    tentDot (fun k => psiOfFin M (okOfFin M B p) k - psiTrueFin M k)
      (fun k => psiOfFin M (okOfFin M B p) k - psiTrueFin M k) = 0 ↔
      BoundedPi02 M B p := by
  rw [tentDot_self_eq_zero_iff]
  exact psiOfFin_sub_eq_zero_iff M B p

/-! ## 3. Horizon coherence -/

/-- Enlarging the horizon `M₁ ≤ M₂` via `tentEmbedHorizon` sends `psiOfFin M₁ g`
to `psiOfFin M₂ g'`, where `g'` is `g` extended by `false` on new coordinates. -/
theorem psiOfFin_horizon_coherent {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (g : Fin M₁ → Bool) :
    psiOfFin M₂
      (fun k : Fin M₂ => if h : (k : ℕ) < M₁ then g ⟨(k : ℕ), h⟩ else false) =
      tentEmbedHorizon hM (psiOfFin M₁ g) := by
  funext k
  by_cases hk : (k : ℕ) < M₁
  · have hk₂ : (k : ℕ) < M₂ := lt_of_lt_of_le hk hM
    rw [psiOfFin_apply_lt _ hk₂, tentEmbedHorizon_apply_lt _ hk,
      psiOfFin_apply_lt _ hk]
    simp [hk]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [tentEmbedHorizon_apply_ge _ hge]
    by_cases hk₂ : (k : ℕ) < M₂
    · rw [psiOfFin_apply_lt _ hk₂]
      simp [hk]
    · exact psiOfFin_apply_ge _ (Nat.le_of_not_lt hk₂)

/-- The embedding is an exact isometry for the `tentDot` inner product. -/
theorem tentDot_psiOfFin_embed {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (g : Fin M₁ → Bool) :
    tentDot (tentEmbedHorizon hM (psiOfFin M₁ g))
      (tentEmbedHorizon hM (psiOfFin M₁ g)) =
      tentDot (psiOfFin M₁ g) (psiOfFin M₁ g) := by
  apply tentDot_tentEmbedHorizon hM
  · intro k hk
    exact psiOfFin_apply_ge g hk
  · intro k hk
    exact psiOfFin_apply_ge g hk

/-- Horizon coherence of inner products: the extended `psiOfFin` has the same
exact inner product at the larger horizon. -/
theorem psiOfFin_horizon_coherent_dot {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (g : Fin M₁ → Bool) :
    let g' : Fin M₂ → Bool :=
      fun k => if h : (k : ℕ) < M₁ then g ⟨(k : ℕ), h⟩ else false
    tentDot (psiOfFin M₂ g') (psiOfFin M₂ g') =
      tentDot (psiOfFin M₁ g) (psiOfFin M₁ g) := by
  intro g'
  rw [psiOfFin_horizon_coherent hM g]
  exact tentDot_psiOfFin_embed hM g

/-! ## 4. `2 × 2` rational Gram certificate via `decideGram` -/

/-- The `2 × 2` rational Gram matrix of the residual vector paired with itself. -/
def residualGram {M : ℕ} (v : Fin (2 * M) → ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![tentDot v v, tentDot v v; tentDot v v, tentDot v v]

theorem residualGram_transpose {M : ℕ} (v : Fin (2 * M) → ℚ) :
    (residualGram v)ᵀ = residualGram v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [residualGram]

theorem residualGram_eq_zero_iff (M : ℕ) (v : Fin (2 * M) → ℚ) :
    residualGram (M := M) v = 0 ↔ tentDot v v = 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simpa [residualGram] using h00
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [residualGram, h]

/-- A symmetric matrix has rank `≤ 0` iff it is the zero matrix. -/
theorem hasBoundedGramFactor_zero_iff {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) :
    HasBoundedGramFactor G 0 ↔ G = 0 := by
  constructor
  · rintro ⟨k, hk, d, L, hd, hL⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    ext i j
    rw [hL i j]
    simp
  · intro hG
    refine ⟨0, le_rfl, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r, fun i j => ?_⟩
    rw [hG]
    simp

/-- **Exact `decideGram` certificate:** the `2 × 2` residual Gram matrix is
certified to have rank `≤ 0` by `decideGram` in `O(1)` steps iff the bounded
`Π⁰₂` truth statement holds. -/
theorem psiOfFin_decideGram_cert (M B : ℕ) (p : Fin M → Fin B → Bool) :
    decideGram (residualGram
      (fun k => psiOfFin M (okOfFin M B p) k - psiTrueFin M k)) 0 = true ↔
      BoundedPi02 M B p := by
  rw [decideGram_iff (residualGram_transpose _)]
  rw [hasBoundedGramFactor_zero_iff, residualGram_eq_zero_iff]
  exact tentDot_psiOfFin_sub_eq_zero_iff M B p

end BookProof.Ultrafinitism.ChapterUltraGeometricTruth
