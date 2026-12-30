import Mathlib

/-!
# C2, first slice: the regulated Euclidean moment hierarchy

`cftproof.md` **C2** asks, at fixed cutoff, for the physical observables and the Euclidean
moments of ordered times built from `exp(-(t_{i+1} - t_i) K)` between reference vectors, with
domain and integrability of every word, the extension conventions, and a demonstration that
the resulting correlations are nonzero and have nontrivial time dependence.

This module formalizes that hierarchy for a **bounded** generator `K` on a complex Hilbert
space — the finite‑mode regulator, where every operator is bounded and every moment is a
finite scalar, so domain and integrability hold by construction rather than by assumption.
The interacting, unbounded, distribution‑valued case is the boundary (below).

## Contents

* `euclidEvol K t` — the Euclidean evolution `e^{-tK}`, with `euclidEvol_zero` and the
  semigroup law `euclidEvol_add` (exponentials of commuting multiples of one generator);
* `euclidWord K A word` — the ordered product `A₀ e^{-Δ₁K} A₁ ⋯ e^{-ΔₙK} Aₙ`;
* `euclidMoment K Ω A word` — the moment `⟨Ω, (that product) Ω⟩`;
* `euclidWord_append` — the **extension convention**: splitting a word at a time gap
  composes the corresponding operator products, so appending a word is composing with its
  operator;
* `euclidMoment_nil`, `euclidMoment_one_nil` — the empty word and the **normalization** of a
  unit reference vector;
* `euclidMoment_zero_adjoint` — **two‑point positivity at coincident times**:
  `⟨Ω, A† A Ω⟩ = ‖A Ω‖² ≥ 0`, the regulator‑level square that the OS form generalizes;
* the **one‑mode free regulator** `scalarK m = m • 1` with `euclidMoment_scalarK` giving
  `e^{-t m}`: a correlation that is nonzero for every `t` and genuinely time dependent
  (`scalarMoment_ne_one`), which is the C2 acceptance's non‑triviality condition at the
  regulator level.

## Honest boundary

* `K` is a **bounded** operator on a complete complex Hilbert space: this is the finite‑mode
  regulator `NestedSpec` at a fixed cutoff, not the unbounded `h_sigma` with an identified
  domain.  No selection theorem for the unbounded closure is used or claimed here.
* Only the moment hierarchy and its conventions are constructed.  **Half‑space OS positivity
  at the interacting regulator**, the configuration/field‑law representation, and the
  positivity‑preserving semigroup with ground function are not built in this slice; a
  positive but non‑contracting `K` supplies moments, not a classical path measure.  In
  particular `euclidMoment K Ω A [(t, A)] = e^{-tm}` below is a **scalar** free moment, not
  a proof that the interaction survives.
* The reference vector is a unit vector; the ground‑state condition `K Ω = 0`, the spectral
  positivity of `K`, and the contraction `‖e^{-tK}‖ ≤ 1` are stated as hypotheses where used,
  not derived.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ENNReal
open Topology

namespace BookProof.OSReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## 1. Euclidean evolution and its semigroup -/

/-- The **Euclidean time evolution** `e^{-tK}` of a bounded generator `K`, as a bounded
operator.  On the finite‑mode regulator this is the only operator the moment hierarchy
needs. -/
def euclidEvol (K : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-(t : ℂ)) • K)

theorem euclidEvol_zero (K : E →L[ℂ] E) : euclidEvol K 0 = 1 := by
  unfold euclidEvol
  simp

/-- Two Euclidean evolutions of the same generator commute. -/
theorem commute_euclidEvol (K : E →L[ℂ] E) (s t : ℝ) :
    Commute (euclidEvol K s) (euclidEvol K t) := by
  unfold euclidEvol
  exact (((Commute.refl K).smul_left _).smul_right _).exp

/-- **The semigroup law** `e^{-(s+t)K} = e^{-sK} e^{-tK}` for the Euclidean evolution. -/
theorem euclidEvol_add (K : E →L[ℂ] E) (s t : ℝ) :
    euclidEvol K (s + t) = euclidEvol K s * euclidEvol K t := by
  unfold euclidEvol
  have h : (-((s + t : ℝ) : ℂ)) • K = (-(s : ℂ)) • K + (-(t : ℂ)) • K := by
    push_cast
    rw [neg_add, add_smul]
  rw [h]
  haveI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add_of_commute (((Commute.refl K).smul_left _).smul_right _)

/-! ## 2. Words and moments -/

/-- The **ordered product** of a word: the accumulator starts at the first observable `A`,
and each later `(Δ, B)` multiplies by `e^{-ΔK} B` on the right.  Thus
`euclidWord K A [(Δ₁, A₁), (Δ₂, A₂)] = A e^{-Δ₁K} A₁ e^{-Δ₂K} A₂`. -/
def euclidWord (K : E →L[ℂ] E) : (E →L[ℂ] E) → List (ℝ × (E →L[ℂ] E)) → E →L[ℂ] E
  | A, [] => A
  | A, (Δ, B) :: rest => euclidWord K (A * euclidEvol K Δ * B) rest

/-- The **Euclidean moment** of an ordered word between the reference vector `Ω`:
`⟨Ω, A e^{-Δ₁K} A₁ ⋯ e^{-ΔₙK} Aₙ Ω⟩`. -/
def euclidMoment (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (word : List (ℝ × (E →L[ℂ] E))) : ℂ :=
  ⟪Ω, euclidWord K A word Ω⟫_ℂ

/-- **The extension convention**: splitting a word at a gap composes the two operator
products, so appending a word is composing with the operator of the appended word. -/
theorem euclidWord_append (K : E →L[ℂ] E) (A : E →L[ℂ] E) (l₁ l₂ : List (ℝ × (E →L[ℂ] E))) :
    euclidWord K A (l₁ ++ l₂) = euclidWord K (euclidWord K A l₁) l₂ := by
  induction l₁ generalizing A with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨Δ, B⟩ := head
    exact ih (A * euclidEvol K Δ * B)

theorem euclidMoment_nil (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E) :
    euclidMoment K Ω A [] = ⟪Ω, A Ω⟫_ℂ := rfl

/-- **Normalization of the reference vector**: for `‖Ω‖ = 1` the empty word of the identity
observable has moment one. -/
theorem euclidMoment_one_nil (K : E →L[ℂ] E) (Ω : E) (hΩ : ‖Ω‖ = 1) :
    euclidMoment K Ω 1 [] = 1 := by
  rw [euclidMoment_nil]
  simp [hΩ]

/-- **Two-point positivity at coincident times**: with the adjoint observable,
`⟨Ω, A† A Ω⟩ = ‖A Ω‖²`, so the real part is nonnegative.  This is the regulator-level square
that the half-space OS form has to generalize to separated times. -/
theorem euclidMoment_zero_adjoint (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E) :
    euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(0, A)]
      = ((‖A Ω‖ ^ 2 : ℝ) : ℂ) := by
  unfold euclidMoment euclidWord
  simp only [euclidEvol_zero, mul_one, euclidWord]
  rw [ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (A := A) (x := Ω) (y := A Ω)]
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (A Ω)]
  push_cast
  rfl

theorem euclidMoment_zero_adjoint_re_nonneg (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E) :
    0 ≤ (euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(0, A)]).re := by
  rw [euclidMoment_zero_adjoint, Complex.ofReal_re]
  positivity

/-! ## 3. The one-mode free regulator -/

/-- The **one-mode free regulator**: the generator `K = m • 1` on the one-dimensional complex
Hilbert space.  Its moments are the free Euclidean correlations of a single mode. -/
def scalarK (m : ℝ) : ℂ →L[ℂ] ℂ := (m : ℂ) • 1

/-- The Euclidean evolution of the one-mode regulator is scalar multiplication by
`e^{-t m}`. -/
theorem euclidEvol_scalarK (m t : ℝ) :
    euclidEvol (scalarK m) t = (Real.exp (-(t * m)) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  unfold euclidEvol scalarK
  have h : (-(t : ℂ)) • ((m : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      = ((-(t * m) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [smul_smul]
    push_cast
    ring_nf
  rw [h]
  have hkey := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := ℂ →L[ℂ] ℂ) ((-(t * m) : ℝ) : ℂ)
  simp only [Algebra.algebraMap_eq_smul_one] at hkey
  rw [← hkey]
  have hscalar : NormedSpace.exp ((-(t * m) : ℝ) : ℂ)
      = ((Real.exp (-(t * m)) : ℝ) : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  rw [hscalar]

/-- **The free one-mode moment** `⟨1, e^{-tK} 1⟩ = e^{-t m}`: nonzero for every `t` and
strictly time dependent for `m ≠ 0`. -/
theorem euclidMoment_scalarK (m t : ℝ) :
    euclidMoment (scalarK m) 1 1 [(t, 1)] = (Real.exp (-(t * m)) : ℂ) := by
  simp only [euclidMoment, euclidWord, one_mul, mul_one]
  rw [euclidEvol_scalarK]
  simp

/-- The free one-mode moment is **strictly positive**. -/
theorem euclidMoment_scalarK_re_pos (m t : ℝ) :
    0 < (euclidMoment (scalarK m) 1 1 [(t, 1)]).re := by
  rw [euclidMoment_scalarK, Complex.ofReal_re]
  exact Real.exp_pos _

/-- The free one-mode moment has **nontrivial time dependence**: for a nonzero mass the
moment at Euclidean time `1` differs from the moment at time `0`. -/
theorem scalarMoment_ne_one (m : ℝ) (hm : m ≠ 0) :
    euclidMoment (scalarK m) 1 1 [(1, 1)] ≠ euclidMoment (scalarK m) 1 1 [(0, 1)] := by
  rw [euclidMoment_scalarK, euclidMoment_scalarK]
  simp only [zero_mul, neg_zero, Real.exp_zero]
  intro h
  have h' : Real.exp (-(1 * m)) = 1 := by exact_mod_cast h
  have hzero : -(1 * m) = 0 := (Real.exp_eq_one_iff (-(1 * m))).mp h'
  exact hm (by linarith)

/-! ## 4. Separated-time two-point functions -/

/-- The **separated-time two-point function** of the hierarchy: `A` inserted at time `0`,
`B` inserted at the later time `h`, i.e. `⟨Ω, A e^{-hK} B Ω⟩`.  `h` is the time gap, and on
this convention `A` is the earlier insertion. -/
def twoPoint (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) (h : ℝ) : ℂ :=
  euclidMoment K Ω A [(h, B)]

theorem twoPoint_eq (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) (h : ℝ) :
    twoPoint K Ω A B h = ⟪Ω, A (euclidEvol K h (B Ω))⟫_ℂ := by
  simp [twoPoint, euclidMoment, euclidWord, ContinuousLinearMap.mul_apply]

/-- At zero separation the two insertions sit at the same time. -/
theorem twoPoint_zero (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) :
    twoPoint K Ω A B 0 = ⟪Ω, A (B Ω)⟫_ℂ := by
  rw [twoPoint_eq, euclidEvol_zero, ContinuousLinearMap.one_apply]

/-- **Coincident-time square**: the two-point function of an observable with its adjoint at
zero separation is `‖A Ω‖²`.  The separated-time form below generalizes this. -/
theorem twoPoint_adjoint_zero (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E) :
    twoPoint K Ω (ContinuousLinearMap.adjoint A) A 0 = ((‖A Ω‖ ^ 2 : ℝ) : ℂ) :=
  euclidMoment_zero_adjoint K Ω A

/-- The two-point function at separation `h` is the moment of the **appended word**:
splitting a word at a gap is composing with `e^{-hK}` and the later insertion. -/
theorem twoPoint_eq_euclidMoment (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) (h : ℝ) :
    twoPoint K Ω A B h = euclidMoment K Ω A [(h, B)] := rfl

/-! ## 5. Reflection positivity of the separated-time form -/

/-- The moment of an **adjoint insertion paired with a later one** unfolds to the inner
product `⟪A Ω, e^{-(s+t)K} (B Ω)⟫`; this is the entry that time reflection produces. -/
theorem euclidMoment_adjoint_pair (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) (s t : ℝ) :
    euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + t, B)]
      = ⟪A Ω, euclidEvol K (s + t) (B Ω)⟫_ℂ := by
  unfold euclidMoment euclidWord
  simp only [euclidWord, ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (A := A) (x := Ω)
    (y := euclidEvol K (s + t) (B Ω))]

/-- **Inner-product symmetry of a self-adjoint Euclidean evolution**. -/
theorem inner_euclidEvol_selfAdjoint (K : E →L[ℂ] E) {s : ℝ}
    (hT : IsSelfAdjoint (euclidEvol K s)) (x y : E) :
    ⟪euclidEvol K s x, y⟫_ℂ = ⟪x, euclidEvol K s y⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint (euclidEvol K s) = euclidEvol K s :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hT
  rw [← ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (A := euclidEvol K s) (x := x)
    (y := y), hadj]

/-- A **self-adjoint generator** has a self-adjoint Euclidean evolution: the exponent
`-(t : ℂ) • K` is self-adjoint for real `t`, and `exp` preserves self-adjointness. -/
theorem euclidEvol_isSelfAdjoint (K : E →L[ℂ] E) (hK : IsSelfAdjoint K) (s : ℝ) :
    IsSelfAdjoint (euclidEvol K s) := by
  have hs : IsSelfAdjoint ((-(s : ℂ)) • K) := by
    refine IsSelfAdjoint.smul (r := (-(s : ℂ))) (x := K) ?_ hK
    rw [isSelfAdjoint_iff]
    simp
  unfold euclidEvol
  exact IsSelfAdjoint.exp (x := (-(s : ℂ)) • K) hs

/-- **The reflected two-point moment is an inner product of evolved vectors** — the
regulator-level form of `⟨θ F, F⟩`.  For real times `s`, `t` the adjoint insertion at `s`
paired with the insertion at `t` is `⟪e^{-sK}(A Ω), e^{-tK}(B Ω)⟫`. -/
theorem euclidMoment_adjoint_eq_inner (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (s t : ℝ) (hS : IsSelfAdjoint (euclidEvol K s)) :
    euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + t, B)]
      = ⟪euclidEvol K s (A Ω), euclidEvol K t (B Ω)⟫_ℂ := by
  rw [euclidMoment_adjoint_pair (K := K) (Ω := Ω) (A := A) (B := B) (s := s) (t := t),
    euclidEvol_add, ContinuousLinearMap.mul_apply]
  exact (inner_euclidEvol_selfAdjoint K hS (A Ω) _).symm

/-- **Adjoint reversal of a bounded-generator two-point moment**: complex conjugation swaps
    the two insertions and replaces each by its adjoint. -/
theorem conj_euclidMoment_eq_adjoint_reverse (K : E →L[ℂ] E) (Ω : E)
    (A B : E →L[ℂ] E) (t : ℝ) (hK : IsSelfAdjoint K) :
    (starRingEnd ℂ) (euclidMoment K Ω A [(t, B)]) =
      euclidMoment K Ω (ContinuousLinearMap.adjoint B)
        [(t, ContinuousLinearMap.adjoint A)] := by
  simp only [euclidMoment, euclidWord, ContinuousLinearMap.mul_apply]
  rw [inner_conj_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right A (euclidEvol K t (B Ω)) Ω]
  rw [inner_euclidEvol_selfAdjoint K (euclidEvol_isSelfAdjoint K hK t)]
  rw [← ContinuousLinearMap.adjoint_inner_right B Ω
    (euclidEvol K t (ContinuousLinearMap.adjoint A Ω))]

/-- **Time-reflection symmetry of the bounded-generator two-point function** for
    self-adjoint insertions: conjugating the moment swaps the two observables. -/
theorem conj_euclidMoment_selfAdjoint_eq_swap (K : E →L[ℂ] E) (Ω : E)
    (A B : E →L[ℂ] E) (t : ℝ) (hK : IsSelfAdjoint K)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (starRingEnd ℂ) (euclidMoment K Ω A [(t, B)]) =
      euclidMoment K Ω B [(t, A)] := by
  rw [conj_euclidMoment_eq_adjoint_reverse K Ω A B t hK,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hA,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hB]

/-- A self-adjoint two-point moment at the bounded-generator regulator is real. -/
theorem conj_euclidMoment_selfAdjoint_pair (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E) (t : ℝ) (hK : IsSelfAdjoint K) (hA : IsSelfAdjoint A) :
    (starRingEnd ℂ) (euclidMoment K Ω A [(t, A)]) =
      euclidMoment K Ω A [(t, A)] := by
  exact conj_euclidMoment_selfAdjoint_eq_swap K Ω A A t hK hA hA

/-- The adjoint-reversed representation of an ordered word: its new base insertion and the
    list of gap-insertion pairs. -/
def adjointReverseParts (A : E →L[ℂ] E) :
    List (ℝ × (E →L[ℂ] E)) → (E →L[ℂ] E) × List (ℝ × (E →L[ℂ] E))
  | [] => (ContinuousLinearMap.adjoint A, [])
  | (Δ, B) :: rest =>
      let p := adjointReverseParts B rest
      (p.1, p.2 ++ [(Δ, ContinuousLinearMap.adjoint A)])

/-- Splitting off the leftmost insertion: the word is `A e^{-ΔK}` followed by the word
    starting at `B`. -/
theorem euclidWord_eq_mul_one (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (word : List (ℝ × (E →L[ℂ] E))) :
    euclidWord K A word = A * euclidWord K 1 word := by
  induction word generalizing A with
  | nil => simp [euclidWord]
  | cons head rest ih =>
      obtain ⟨Δ, B⟩ := head
      change euclidWord K (A * euclidEvol K Δ * B) rest =
        A * euclidWord K (1 * euclidEvol K Δ * B) rest
      rw [ih (A * euclidEvol K Δ * B), ih (1 * euclidEvol K Δ * B)]
      simp [mul_assoc]

theorem euclidWord_cons_eq (K : E →L[ℂ] E) (A B : E →L[ℂ] E) (Δ : ℝ)
    (rest : List (ℝ × (E →L[ℂ] E))) :
    euclidWord K A ((Δ, B) :: rest) =
      A * euclidEvol K Δ * euclidWord K B rest := by
  rw [euclidWord_eq_mul_one K A, euclidWord_eq_mul_one K B]
  have h : euclidWord K 1 ((Δ, B) :: rest) =
      euclidEvol K Δ * euclidWord K B rest := by
    change euclidWord K (1 * euclidEvol K Δ * B) rest =
      euclidEvol K Δ * euclidWord K B rest
    rw [euclidWord_eq_mul_one K (1 * euclidEvol K Δ * B), euclidWord_eq_mul_one K B]
    simp [mul_assoc]
  rw [h, euclidWord_eq_mul_one K B]
  simp [mul_assoc]

/-- **Adjoint reversal of a bounded-generator ordered word**: the operator adjoint of
    `euclidWord` is again an `euclidWord` with the reversed gaps and adjointed insertions. -/
theorem adjoint_euclidWord (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (word : List (ℝ × (E →L[ℂ] E))) (hK : IsSelfAdjoint K) :
    ContinuousLinearMap.adjoint (euclidWord K A word) =
      euclidWord K (adjointReverseParts A word).1 (adjointReverseParts A word).2 := by
  induction word generalizing A with
  | nil =>
      simp [euclidWord, adjointReverseParts]
  | cons head rest ih =>
      obtain ⟨Δ, B⟩ := head
      rw [euclidWord_cons_eq]
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
      have hE : ContinuousLinearMap.adjoint (euclidEvol K Δ) = euclidEvol K Δ :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (euclidEvol_isSelfAdjoint K hK Δ)
      rw [hE, ih B]
      simp only [adjointReverseParts]
      rw [euclidWord_append]
      simp [euclidWord, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- **Multi-point Euclidean reflection symmetry at the bounded-generator regulator**:
    complex conjugation of an arbitrary ordered moment equals the moment of the
    adjoint-reversed word. -/
theorem conj_euclidMoment_eq_adjoint_reverse_word (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E) (word : List (ℝ × (E →L[ℂ] E))) (hK : IsSelfAdjoint K) :
    (starRingEnd ℂ) (euclidMoment K Ω A word) =
      euclidMoment K Ω (adjointReverseParts A word).1 (adjointReverseParts A word).2 := by
  simp only [euclidMoment]
  rw [inner_conj_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right (euclidWord K A word) Ω Ω]
  rw [adjoint_euclidWord K A word hK]

/-- The **reflected vector** of a finite family of positive-time insertions:
`Σᵢ e^{-sᵢK}(Aᵢ Ω)`.  It is the vector whose norm square is the reflected (OS) form. -/
def reflectedVector (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) : E :=
  ∑ i, euclidEvol K (f i).1 ((f i).2 Ω)

/-- The **reflected (OS) form** of a finite family of insertions: the adjoint of each
insertion at its time `sᵢ` paired with every insertion at `sⱼ`, i.e.
`Σᵢ Σⱼ ⟨Aᵢ Ω, e^{-(sᵢ+sⱼ)K} Aⱼ Ω⟩`.  Time reflection sends `Aᵢ` at `+sᵢ` to `Aᵢ†` at `-sᵢ`,
so the exponent is the sum of the two positive times. -/
def reflectedForm (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) : ℂ :=
  ∑ i, ∑ j, euclidMoment K Ω (ContinuousLinearMap.adjoint (f i).2)
    [((f i).1 + (f j).1, (f j).2)]

/-- **The reflected form is a squared norm.**  This is the reflection-positivity statement
at the regulator: with a self-adjoint generator the doubly-summed separated-time form
collapses to `‖Σᵢ e^{-sᵢK}(Aᵢ Ω)‖²`, with no degree restriction on the observables. -/
theorem reflectedForm_eq_inner (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    reflectedForm K Ω f = ⟪reflectedVector K Ω f, reflectedVector K Ω f⟫_ℂ := by
  have hterm : ∀ i j : ι, euclidMoment K Ω (ContinuousLinearMap.adjoint (f i).2)
      [((f i).1 + (f j).1, (f j).2)]
      = ⟪euclidEvol K (f i).1 ((f i).2 Ω), euclidEvol K (f j).1 ((f j).2 Ω)⟫_ℂ :=
    fun i j => euclidMoment_adjoint_eq_inner K Ω _ _ _ _
      (euclidEvol_isSelfAdjoint K hK _)
  simp only [reflectedForm, reflectedVector, hterm]
  rw [sum_inner]
  simp only [inner_sum]

/-- The real part of `↑r ^ 2` is the nonnegative number `r ^ 2`. -/
theorem ofReal_sq_re (r : ℝ) : (((r : ℂ) ^ 2)).re = r ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem ofReal_sq_re_nonneg (r : ℝ) : 0 ≤ (((r : ℂ) ^ 2)).re := by
  rw [ofReal_sq_re]
  positivity

/-- **Reflection positivity at the regulator**: the reflected form has nonnegative real
part, for every finite family of insertions at arbitrary (positive or negative) times, and
for every bounded observable. -/
theorem reflectedForm_re_nonneg (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    0 ≤ (reflectedForm K Ω f).re := by
  rw [reflectedForm_eq_inner K Ω f hK, inner_self_eq_norm_sq_to_K]
  exact ofReal_sq_re_nonneg _

/-- **Reflection positivity of two separated-time insertions, explicitly.**  For a
self-adjoint generator the four-term reflected form of insertions at times `s` and `t` is the
squared norm of `e^{-sK}(A Ω) + e^{-tK}(B Ω)`.  The cross terms are the separated-time
two-point functions `⟨A† e^{-(s+t)K} B⟩`, so this is exactly OS positivity of the two-point
function at the regulator. -/
theorem twoPoint_reflected_eq_normSq (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (s t : ℝ) (hK : IsSelfAdjoint K) :
    euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + s, A)]
        + euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + t, B)]
        + euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + s, A)]
        + euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + t, B)]
      = ((‖euclidEvol K s (A Ω) + euclidEvol K t (B Ω)‖ ^ 2 : ℝ) : ℂ) := by
  have hS := euclidEvol_isSelfAdjoint K hK s
  have hT := euclidEvol_isSelfAdjoint K hK t
  set x := euclidEvol K s (A Ω)
  set y := euclidEvol K t (B Ω)
  have h1 : euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + s, A)] = ⟪x, x⟫_ℂ :=
    euclidMoment_adjoint_eq_inner K Ω A A s s hS
  have h2 : euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + t, B)] = ⟪x, y⟫_ℂ :=
    euclidMoment_adjoint_eq_inner K Ω A B s t hS
  have h3 : euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + s, A)] = ⟪y, x⟫_ℂ :=
    euclidMoment_adjoint_eq_inner K Ω B A t s hT
  have h4 : euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + t, B)] = ⟪y, y⟫_ℂ :=
    euclidMoment_adjoint_eq_inner K Ω B B t t hT
  have hnorm : ⟪x + y, x + y⟫_ℂ = ((‖x + y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, h2, h3, h4, ← hnorm, inner_add_left, inner_add_right, inner_add_right]
  ring

/-- **Reflection positivity of two separated-time insertions**: the real part of the
four-term form is nonnegative. -/
theorem twoPoint_reflected_re_nonneg (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (s t : ℝ) (hK : IsSelfAdjoint K) :
    0 ≤ (euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + s, A)]
        + euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + t, B)]
        + euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + s, A)]
        + euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + t, B)]).re := by
  rw [twoPoint_reflected_eq_normSq K Ω A B s t hK, Complex.ofReal_re]
  positivity

/-- The free one-mode regulator is **self-adjoint**: its generator is a real multiple of the
identity. -/
theorem scalarK_isSelfAdjoint (m : ℝ) : IsSelfAdjoint (scalarK m) := by
  unfold scalarK
  refine IsSelfAdjoint.smul (r := (m : ℂ)) (x := (1 : ℂ →L[ℂ] ℂ)) ?_ ?_
  · rw [isSelfAdjoint_iff]
    simp
  · rw [isSelfAdjoint_iff]
    simp

/-- **Reflection positivity of the free regulator** follows from the general statement. -/
theorem reflectedForm_scalarK_re_nonneg {ι : Type*} [Fintype ι] (m : ℝ)
    (f : ι → ℝ × (ℂ →L[ℂ] ℂ)) : 0 ≤ (reflectedForm (scalarK m) 1 f).re :=
  reflectedForm_re_nonneg (scalarK m) 1 f (scalarK_isSelfAdjoint m)

/-! ## 6. The reflected form as a positive semidefinite form

Reflection positivity gives nonnegativity on the diagonal.  What the Euclidean
reconstruction needs next is the structure that nonnegativity buys: the reflected form is a
**sesquilinear** form, its null space is exactly the kernel of the reflected vector (so the
quotient by null vectors is well posed), and it satisfies **Cauchy–Schwarz**.  At the
regulator this is the whole of the first reconstruction step: no degree restriction and no
measure theory is involved, because the form *is* an inner product already.
-/

/-- The **reflected pairing** of two finite families of insertions: the adjoint of each
insertion of `f` at its time `sᵢ` paired with each insertion of `g` at its time `tⱼ`.
`reflectedPair K Ω f f` is the reflected form of `f`. -/
def reflectedPair (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (g : κ → ℝ × (E →L[ℂ] E)) : ℂ :=
  ∑ i, ∑ j, euclidMoment K Ω (ContinuousLinearMap.adjoint (f i).2)
    [((f i).1 + (g j).1, (g j).2)]

/-- The reflected pairing of a family with itself is its reflected form. -/
theorem reflectedPair_self (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) : reflectedPair K Ω f f = reflectedForm K Ω f := rfl

/-- **The reflected pairing is the inner product of the reflected vectors.** -/
theorem reflectedPair_eq_inner (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (g : κ → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    reflectedPair K Ω f g = ⟪reflectedVector K Ω f, reflectedVector K Ω g⟫_ℂ := by
  have hterm : ∀ (i : ι) (j : κ), euclidMoment K Ω (ContinuousLinearMap.adjoint (f i).2)
      [((f i).1 + (g j).1, (g j).2)]
      = ⟪euclidEvol K (f i).1 ((f i).2 Ω), euclidEvol K (g j).1 ((g j).2 Ω)⟫_ℂ :=
    fun i j => euclidMoment_adjoint_eq_inner K Ω _ _ _ _
      (euclidEvol_isSelfAdjoint K hK _)
  simp only [reflectedPair, reflectedVector, hterm]
  rw [sum_inner]
  simp only [inner_sum]

/-- **The reflected pairing is conjugate-symmetric.** -/
theorem reflectedPair_conj_swap (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (g : κ → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    reflectedPair K Ω g f = (starRingEnd ℂ) (reflectedPair K Ω f g) := by
  rw [reflectedPair_eq_inner K Ω g f hK, reflectedPair_eq_inner K Ω f g hK, inner_conj_symm]

/-- The real part of the reflected form is the **squared norm** of the reflected vector. -/
theorem reflectedForm_re_eq_normSq (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    (reflectedForm K Ω f).re = ‖reflectedVector K Ω f‖ ^ 2 := by
  rw [reflectedForm_eq_inner K Ω f hK]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- The **weighted reflected vector** of a finite family of insertions with complex
coefficients.  It is the vector form of an arbitrary finite linear combination in the
positive-time OS space. -/
def weightedReflectedVector (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ) : E :=
  ∑ i, c i • euclidEvol K (f i).1 ((f i).2 Ω)

/-- The **reflected Gram form** with complex coefficients: the finite Gram matrix
`Σᵢⱼ conj(cᵢ) cⱼ ⟨Aᵢ Ω, e^{-(sᵢ+sⱼ)K} Aⱼ Ω⟩` of the reflected insertions. -/
def reflectedGram (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
    euclidMoment K Ω (ContinuousLinearMap.adjoint (f i).2)
      [((f i).1 + (f j).1, (f j).2)]

/-- **The weighted reflected Gram form is a squared norm** at the bounded-generator
regulator: it is the inner product of the weighted reflected vector with itself. -/
theorem reflectedGram_eq_inner (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ) (hK : IsSelfAdjoint K) :
    reflectedGram K Ω f c =
      ⟪weightedReflectedVector K Ω f c, weightedReflectedVector K Ω f c⟫_ℂ := by
  simp only [reflectedGram, weightedReflectedVector]
  rw [sum_inner]
  simp only [inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [euclidMoment_adjoint_eq_inner K Ω _ _ _ _ (euclidEvol_isSelfAdjoint K hK _)]
  simp [inner_smul_left, inner_smul_right]
  ring

/-- **OS2 finite Gram bound at the bounded-generator regulator**: the reflected Gram form
of any finite family of insertions with arbitrary complex coefficients has nonnegative real
part.  Its real part is exactly `‖Σᵢ cᵢ e^{-sᵢK}(Aᵢ Ω)‖²`. -/
theorem reflectedGram_re_eq_normSq (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ) (hK : IsSelfAdjoint K) :
    (reflectedGram K Ω f c).re =
      ‖weightedReflectedVector K Ω f c‖ ^ 2 := by
  rw [reflectedGram_eq_inner K Ω f c hK]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem reflectedGram_re_nonneg (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ) (hK : IsSelfAdjoint K) :
    0 ≤ (reflectedGram K Ω f c).re := by
  rw [reflectedGram_re_eq_normSq K Ω f c hK]
  positivity

/-- The **weighted reflected Gram pairing** between two finite families of insertions. -/
def reflectedGramPair (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ)
    (g : κ → ℝ × (E →L[ℂ] E)) (d : κ → ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (c i) * d j *
    euclidMoment K Ω (ContinuousLinearMap.adjoint (f i).2)
      [((f i).1 + (g j).1, (g j).2)]

/-- The weighted Gram pairing is the inner product of the weighted reflected vectors. -/
theorem reflectedGramPair_eq_inner (K : E →L[ℂ] E) (Ω : E)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ)
    (g : κ → ℝ × (E →L[ℂ] E)) (d : κ → ℂ) (hK : IsSelfAdjoint K) :
    reflectedGramPair K Ω f c g d =
      ⟪weightedReflectedVector K Ω f c, weightedReflectedVector K Ω g d⟫_ℂ := by
  simp only [reflectedGramPair, weightedReflectedVector]
  rw [sum_inner]
  simp only [inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [euclidMoment_adjoint_eq_inner K Ω _ _ _ _ (euclidEvol_isSelfAdjoint K hK _)]
  simp [inner_smul_left, inner_smul_right]
  ring

/-- The weighted Gram pairing is conjugate-symmetric on swapping its two families. -/
theorem reflectedGramPair_conj_swap (K : E →L[ℂ] E) (Ω : E)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ)
    (g : κ → ℝ × (E →L[ℂ] E)) (d : κ → ℂ) (hK : IsSelfAdjoint K) :
    (starRingEnd ℂ) (reflectedGramPair K Ω f c g d) =
      reflectedGramPair K Ω g d f c := by
  rw [reflectedGramPair_eq_inner K Ω f c g d hK,
    reflectedGramPair_eq_inner K Ω g d f c hK, inner_conj_symm]

/-- **OS2 weighted Cauchy–Schwarz bound** at the bounded-generator regulator. -/
theorem reflectedGramPair_cauchy_schwarz (K : E →L[ℂ] E) (Ω : E)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ × (E →L[ℂ] E)) (c : ι → ℂ)
    (g : κ → ℝ × (E →L[ℂ] E)) (d : κ → ℂ) (hK : IsSelfAdjoint K) :
    ‖reflectedGramPair K Ω f c g d‖
      ≤ Real.sqrt (reflectedGram K Ω f c).re *
        Real.sqrt (reflectedGram K Ω g d).re := by
  rw [reflectedGramPair_eq_inner K Ω f c g d hK,
    reflectedGram_re_eq_normSq K Ω f c hK,
    reflectedGram_re_eq_normSq K Ω g d hK,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

/-- **The null space of the reflected form is the kernel of the reflected vector**: a family
whose reflected form vanishes reflects to the zero vector.  This is what makes the
reconstructed inner product well defined on the quotient by null families. -/
theorem reflectedForm_eq_zero_iff (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (f : ι → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    reflectedForm K Ω f = 0 ↔ reflectedVector K Ω f = 0 := by
  rw [reflectedForm_eq_inner K Ω f hK, inner_self_eq_zero]

/-- **Null families pair to zero with everything**: the reflected pairing descends to the
quotient by the null space of the reflected form. -/
theorem reflectedPair_eq_zero_of_null (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (f : ι → ℝ × (E →L[ℂ] E)) (g : κ → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K)
    (hf : reflectedForm K Ω f = 0) : reflectedPair K Ω f g = 0 := by
  rw [reflectedPair_eq_inner K Ω f g hK, (reflectedForm_eq_zero_iff K Ω f hK).1 hf,
    inner_zero_left]

/-- **Cauchy–Schwarz for the reflected pairing.**  This is the inequality that turns
reflection positivity into a usable positive semidefinite inner product: the reflected
pairing of two families is bounded by the geometric mean of their reflected forms. -/
theorem reflectedPair_cauchy_schwarz (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (f : ι → ℝ × (E →L[ℂ] E)) (g : κ → ℝ × (E →L[ℂ] E)) (hK : IsSelfAdjoint K) :
    ‖reflectedPair K Ω f g‖
      ≤ Real.sqrt (reflectedForm K Ω f).re * Real.sqrt (reflectedForm K Ω g).re := by
  rw [reflectedPair_eq_inner K Ω f g hK, reflectedForm_re_eq_normSq K Ω f hK,
    reflectedForm_re_eq_normSq K Ω g hK, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

/-- **Cauchy–Schwarz for the two-point function**, the distinguished consequence of
reflection positivity: the squared separated-time correlation is bounded by the product of
the two coincident-time squares.  Equivalently, the two-by-two reflected matrix of the pair
of insertions is positive semidefinite. -/
theorem twoPoint_cauchy_schwarz (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) (s t : ℝ)
    (hK : IsSelfAdjoint K) :
    ‖euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + t, B)]‖ ^ 2
      ≤ (euclidMoment K Ω (ContinuousLinearMap.adjoint A) [(s + s, A)]).re
        * (euclidMoment K Ω (ContinuousLinearMap.adjoint B) [(t + t, B)]).re := by
  have hS := euclidEvol_isSelfAdjoint K hK s
  have hT := euclidEvol_isSelfAdjoint K hK t
  rw [euclidMoment_adjoint_eq_inner K Ω A B s t hS,
    euclidMoment_adjoint_eq_inner K Ω A A s s hS,
    euclidMoment_adjoint_eq_inner K Ω B B t t hT]
  have hx : (⟪euclidEvol K s (A Ω), euclidEvol K s (A Ω)⟫_ℂ).re
      = ‖euclidEvol K s (A Ω)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hy : (⟪euclidEvol K t (B Ω), euclidEvol K t (B Ω)⟫_ℂ).re
      = ‖euclidEvol K t (B Ω)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hx, hy]
  have h := norm_inner_le_norm (𝕜 := ℂ) (euclidEvol K s (A Ω)) (euclidEvol K t (B Ω))
  have h2 := mul_self_le_mul_self (norm_nonneg (⟪euclidEvol K s (A Ω),
    euclidEvol K t (B Ω)⟫_ℂ)) h
  nlinarith [h2, sq_nonneg (‖euclidEvol K s (A Ω)‖ : ℝ),
    sq_nonneg (‖euclidEvol K t (B Ω)‖ : ℝ)]

/-! ## 7. The pre-Hilbert space of the reconstruction

Sections 5 and 6 prove that the reflected form is nonnegative and that its null families
pair to zero with everything.  Here that observation is upgraded to the reconstruction
statement itself: the reflected pairing of two families is the inner product of an
explicitly given **linear map** into the ambient Hilbert space, so the quotient by null
families carries a genuine inner product — namely the restriction of the ambient one to
the range of the reconstruction map — and the class norm is the ambient norm.
-/

/-- The **reflected vector** of a family whose insertion times are kept separate from its
operators: `Σᵢ e^{-sᵢK}(Aᵢ Ω)`.  Separating `s` from `A` is what lets the operators carry a
vector-space structure, so that the reconstruction becomes a linear map. -/
def familyVector (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (A : ι → E →L[ℂ] E) : E :=
  ∑ i, euclidEvol K (s i) (A i Ω)

/-- The reflected vector is additive in the operators. -/
theorem familyVector_add (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (A B : ι → E →L[ℂ] E) :
    familyVector K Ω s (A + B) = familyVector K Ω s A + familyVector K Ω s B := by
  simp only [familyVector, Pi.add_apply, ContinuousLinearMap.add_apply, map_add,
    Finset.sum_add_distrib]

/-- The reflected vector is complex-homogeneous in the operators. -/
theorem familyVector_smul (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (c : ℂ) (A : ι → E →L[ℂ] E) :
    familyVector K Ω s (c • A) = c • familyVector K Ω s A := by
  simp only [familyVector, Pi.smul_apply, ContinuousLinearMap.smul_apply, map_smul,
    Finset.smul_sum]

/-- **The reconstruction map**: families of operators at fixed insertion times map linearly
into the ambient Hilbert space. -/
def familyVectorLM (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (ι → E →L[ℂ] E) →ₗ[ℂ] E where
  toFun := familyVector K Ω s
  map_add' := familyVector_add K Ω s
  map_smul' := familyVector_smul K Ω s

/-- **The reflected pairing of two families**, as the inner product of their reflected
vectors. -/
def familyPair (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) : ℂ :=
  ⟪familyVector K Ω s A, familyVector K Ω t B⟫_ℂ

/-- A family of insertions as a function of index type, so that the pairing of section 6 and
the pairing of this section are literally the same object. -/
def toInsertions {ι : Type*} (s : ι → ℝ) (A : ι → E →L[ℂ] E) : ι → ℝ × (E →L[ℂ] E) :=
  fun i => (s i, A i)

/-- **Compatibility with section 6**: the pairing of the insertion families is the
section-6 reflected pairing of the same families. -/
theorem familyPair_eq_reflectedPair (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E)
    (hK : IsSelfAdjoint K) :
    familyPair K Ω s A t B = reflectedPair K Ω (toInsertions s A) (toInsertions t B) := by
  rw [reflectedPair_eq_inner K Ω (toInsertions s A) (toInsertions t B) hK]
  rfl

/-- The pairing is additive in its first family. -/
theorem familyPair_add_left (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℝ) (A A' : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) :
    familyPair K Ω s (A + A') t B = familyPair K Ω s A t B + familyPair K Ω s A' t B := by
  simp only [familyPair, familyVector_add, inner_add_left]

/-- The pairing is additive in its second family. -/
theorem familyPair_add_right (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B B' : κ → E →L[ℂ] E) :
    familyPair K Ω s A t (B + B') = familyPair K Ω s A t B + familyPair K Ω s A t B' := by
  simp only [familyPair, familyVector_add, inner_add_right]

/-- The **reflected form** of a family in the reconstruction picture. -/
def familyForm (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (A : ι → E →L[ℂ] E) : ℂ :=
  familyPair K Ω s A s A

/-- The reflected form is the squared norm of the reflected vector. -/
theorem familyForm_eq_normSq (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (A : ι → E →L[ℂ] E) :
    familyForm K Ω s A = ((‖familyVector K Ω s A‖ : ℝ) ^ 2 : ℂ) := by
  rw [familyForm, familyPair, inner_self_eq_norm_sq_to_K]
  norm_num

/-- The real part of the reflected form is the squared norm, hence nonnegative. -/
theorem familyForm_re_nonneg (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (A : ι → E →L[ℂ] E) : 0 ≤ (familyForm K Ω s A).re := by
  rw [familyForm_eq_normSq]
  exact ofReal_sq_re_nonneg _

/-- **Positive definiteness modulo null families**: a family has zero reflected form exactly
when its reflected vector vanishes. -/
theorem familyForm_eq_zero_iff (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (A : ι → E →L[ℂ] E) :
    familyForm K Ω s A = 0 ↔ familyVector K Ω s A = 0 := by
  simp only [familyForm, familyPair, inner_self_eq_zero]

/-- Null families pair to zero with every family, so the pairing is a function of the class
of the reflected vector. -/
theorem familyPair_eq_zero_of_null (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E)
    (hA : familyForm K Ω s A = 0) : familyPair K Ω s A t B = 0 := by
  rw [familyPair, (familyForm_eq_zero_iff K Ω s A).1 hA, inner_zero_left]

/-- **The class pairing depends only on the reflected vectors.**  Two families with the same
reflected vector — i.e. the same class modulo null families — pair identically. -/
theorem familyPair_congr_left {K : E →L[ℂ] E} {Ω : E} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ι → ℝ} {A A' : ι → E →L[ℂ] E} {t : κ → ℝ} {B : κ → E →L[ℂ] E}
    (h : familyVector K Ω s A = familyVector K Ω s A') :
    familyPair K Ω s A t B = familyPair K Ω s A' t B := by
  rw [familyPair, familyPair, h]

/-- **The class form is the ambient squared norm**, i.e. the reconstruction is isometric on
the quotient: the class norm of a family is the norm of its reflected vector. -/
theorem familyForm_sub_re_eq_dist_sq (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (s : ι → ℝ) (A A' : ι → E →L[ℂ] E) :
    (familyForm K Ω s (A - A')).re
      = ‖familyVector K Ω s A - familyVector K Ω s A'‖ ^ 2 := by
  have h : familyVector K Ω s (A - A')
      = familyVector K Ω s A - familyVector K Ω s A' :=
    (familyVectorLM K Ω s).map_sub A A'
  rw [familyForm_eq_normSq, h, ofReal_sq_re]

/-- **Cauchy–Schwarz for the reflected pairing of families.** -/
theorem familyPair_cauchy_schwarz (K : E →L[ℂ] E) (Ω : E) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) :
    ‖familyPair K Ω s A t B‖
      ≤ Real.sqrt (familyForm K Ω s A).re * Real.sqrt (familyForm K Ω t B).re := by
  rw [familyPair, familyForm_eq_normSq, familyForm_eq_normSq, ofReal_sq_re, ofReal_sq_re,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

/-- **The reflection-positive reconstruction at the regulator.**  The reflected pairing of
families is the inner product of their images under a complex-linear map, the kernel of that
map is exactly the null families, the diagonal is nonnegative, and the pairing obeys
Cauchy–Schwarz.  Taken together these are the axioms of an inner product on the quotient of
families by null families, realized isometrically inside the regulator Hilbert space. -/
theorem reflected_reconstruction (K : E →L[ℂ] E) (Ω : E) {ι : Type*} [Fintype ι]
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) :
    (∀ B, familyPair K Ω s A s B = ⟪familyVector K Ω s A, familyVector K Ω s B⟫_ℂ) ∧
    (familyForm K Ω s A = 0 ↔ familyVector K Ω s A = 0) ∧
    (0 ≤ (familyForm K Ω s A).re) ∧
    (∀ B, ‖familyPair K Ω s A s B‖
      ≤ Real.sqrt (familyForm K Ω s A).re * Real.sqrt (familyForm K Ω s B).re) :=
  ⟨fun _ => rfl, familyForm_eq_zero_iff K Ω s A, familyForm_re_nonneg K Ω s A,
    fun B => familyPair_cauchy_schwarz K Ω s A s B⟩

/-! ## 8. The completion of the pre-Hilbert space, and products of families

Section 7 realizes the inner product of the quotient of families by null families inside `E`, but
two things are still missing before that is a Hilbert space with an algebra on it.  First, the
realization is a *span*, and a span is not complete: the space has to be closed.  Second, nothing
there says what the product of two families is, so the claim that the positive-time algebra closes
is not yet a statement about these objects.

Both are supplied here.  `reconSpace` is the closed span of the reconstructed vectors; it is closed
by construction, hence complete, it inherits the ambient inner product, and it is the *smallest*
closed subspace containing every reflected vector, so it is the completion rather than one
completion among many.  The product of two families is the joint insertion family on `ι ⊕ κ` -- the
OS product of two observables, one insertion set united with the other -- and its reflected vector
is the *sum* of the two vectors.  That is what makes the algebra close: a product of families is
again a family, the passage to vectors is additive, and the sum is continuous, so the product
descends to the completion.

Index types are `Type` in this section; every finite family in the corpus is one of these.
-/

/-- The set of vectors realized by finite insertion families: the pre-Hilbert space of section 7,
as a set. -/
def reconstructionVectors (K : E →L[ℂ] E) (Ω : E) : Set E :=
  {v | ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℝ) (A : ι → E →L[ℂ] E), familyVector K Ω s A = v}

/-- **The product of two families**: the joint insertion family on the disjoint union of the two
index sets.  Its reflected vector is the sum of the two reflected vectors (next theorem), which is
the sense in which the positive-time algebra closes on these objects. -/
def familyProduct {ι κ : Type} (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ)
    (B : κ → E →L[ℂ] E) : (ι ⊕ κ) → ℝ × (E →L[ℂ] E) :=
  Sum.elim (toInsertions s A) (toInsertions t B)

/-- **The reflected vector of a product is the sum of the reflected vectors.**  Concatenating the
insertions of two families adds their contributions to the reconstruction map, which is exactly why
products stay inside the reconstruction space. -/
theorem familyVector_sum {ι κ : Type} [Fintype ι] [Fintype κ] (K : E →L[ℂ] E) (Ω : E)
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) :
    familyVector K Ω (Sum.elim s t) (Sum.elim A B)
      = familyVector K Ω s A + familyVector K Ω t B := by
  simp only [familyVector, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The reflected form of a product is the squared norm of the sum of the two vectors, so it is
nonnegative without any hypothesis on the families. -/
theorem familyForm_familyProduct {ι κ : Type} [Fintype ι] [Fintype κ] (K : E →L[ℂ] E) (Ω : E)
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) :
    familyForm K Ω (Sum.elim s t) (Sum.elim A B)
      = ((‖familyVector K Ω s A + familyVector K Ω t B‖ : ℝ) ^ 2 : ℂ) := by
  rw [familyForm_eq_normSq, familyVector_sum]

/-- The product of two families has a nonnegative reflected form. -/
theorem familyForm_familyProduct_re_nonneg {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : E →L[ℂ] E) (Ω : E) (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ)
    (B : κ → E →L[ℂ] E) :
    0 ≤ (familyForm K Ω (Sum.elim s t) (Sum.elim A B)).re :=
  familyForm_re_nonneg K Ω _ _

/-- A product's vector is bounded by the sum of the norms of its factors, which is the continuity
that lets the product descend to the completion. -/
theorem norm_familyVector_le_add {ι κ : Type} [Fintype ι] [Fintype κ] (K : E →L[ℂ] E) (Ω : E)
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) :
    ‖familyVector K Ω (Sum.elim s t) (Sum.elim A B)‖
      ≤ ‖familyVector K Ω s A‖ + ‖familyVector K Ω t B‖ := by
  rw [familyVector_sum]
  exact norm_add_le _ _

/-- The zero vector is realized by the empty family. -/
theorem zero_mem_reconstructionVectors (K : E →L[ℂ] E) (Ω : E) :
    (0 : E) ∈ reconstructionVectors K Ω := by
  refine ⟨Empty, inferInstance, fun i => isEmptyElim i, fun i => isEmptyElim i, ?_⟩
  simp [familyVector]

/-- Sums of realized vectors are realized: the product of the two families realizes the sum. -/
theorem add_mem_reconstructionVectors {K : E →L[ℂ] E} {Ω : E} {v w : E}
    (hv : v ∈ reconstructionVectors K Ω) (hw : w ∈ reconstructionVectors K Ω) :
    v + w ∈ reconstructionVectors K Ω := by
  obtain ⟨ι, hι, s, A, rfl⟩ := hv
  obtain ⟨κ, hκ, t, B, rfl⟩ := hw
  letI := hι
  letI := hκ
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim s t, Sum.elim A B, familyVector_sum K Ω s A t B⟩

/-- Scalar multiples of realized vectors are realized. -/
theorem smul_mem_reconstructionVectors {K : E →L[ℂ] E} {Ω : E} (c : ℂ) {v : E}
    (hv : v ∈ reconstructionVectors K Ω) : c • v ∈ reconstructionVectors K Ω := by
  obtain ⟨ι, hι, s, A, rfl⟩ := hv
  letI := hι
  exact ⟨ι, hι, s, c • A, familyVector_smul K Ω s c A⟩

/-- **The pre-Hilbert space** of the reconstruction, as a submodule: exactly the realized vectors.
The two closure properties above are the reason it is a space rather than a bare set. -/
def reconPreHilbert (K : E →L[ℂ] E) (Ω : E) : Submodule ℂ E where
  carrier := reconstructionVectors K Ω
  zero_mem' := zero_mem_reconstructionVectors K Ω
  add_mem' := fun hv hw => add_mem_reconstructionVectors hv hw
  smul_mem' := fun c _ hv => smul_mem_reconstructionVectors (K := K) (Ω := Ω) c hv

/-- The span of the realized vectors is the pre-Hilbert space itself: realized vectors are already
closed under the vector-space operations. -/
theorem span_reconstructionVectors (K : E →L[ℂ] E) (Ω : E) :
    Submodule.span ℂ (reconstructionVectors K Ω) = reconPreHilbert K Ω := by
  refine le_antisymm (Submodule.span_le.2 fun v hv => hv) Submodule.subset_span

/-- **The reconstruction space**: the closure of the pre-Hilbert space.  This is the completion the
chapter's boundary list asked for -- a complete space, not the span of section 7. -/
def reconSpace (K : E →L[ℂ] E) (Ω : E) : Submodule ℂ E :=
  (reconPreHilbert K Ω).topologicalClosure

/-- The reconstruction space is closed. -/
theorem reconSpace_isClosed (K : E →L[ℂ] E) (Ω : E) : IsClosed (reconSpace K Ω : Set E) :=
  Submodule.isClosed_topologicalClosure _

/-- The pre-Hilbert space is dense in the reconstruction space. -/
theorem closure_reconPreHilbert (K : E →L[ℂ] E) (Ω : E) :
    closure (reconstructionVectors K Ω) = (reconSpace K Ω : Set E) := by
  rw [reconSpace, Submodule.topologicalClosure_coe]
  rfl

/-- **The completion is complete.** -/
theorem reconSpace_complete (K : E →L[ℂ] E) (Ω : E) : CompleteSpace (reconSpace K Ω) :=
  haveI : IsClosed (reconSpace K Ω : Set E) := reconSpace_isClosed K Ω
  inferInstance

/-- Every realized vector lies in the reconstruction space, i.e. every family class has a limit in
it. -/
theorem familyVector_mem_reconSpace {ι : Type} [Fintype ι] (K : E →L[ℂ] E) (Ω : E)
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) : familyVector K Ω s A ∈ reconSpace K Ω :=
  Submodule.le_topologicalClosure _ ⟨ι, ‹Fintype ι›, s, A, rfl⟩

/-- **The reconstruction space is the smallest closed subspace containing every realized vector**:
the completion is canonical, not a choice. -/
theorem reconSpace_minimal {K : E →L[ℂ] E} {Ω : E} {q : Submodule ℂ E}
    (hq : IsClosed (q : Set E)) (h : reconstructionVectors K Ω ⊆ q) : reconSpace K Ω ≤ q := by
  rw [reconSpace, ← span_reconstructionVectors]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 h) hq

/-! ### The pointwise product: what closes and what does not

The product above is the joint insertion family, the OS product of two observables.  The *pointwise*
product of two `L²` functions is a different operation, and on `L²` it closes only against an
essentially bounded factor: Hölder with `p = 2`, `q = ∞` gives `MemLp (b * f) 2` from `MemLp f 2`
and `MemLp b ∞`.  Without that hypothesis the statement is false rather than open — on
`volume.restrict (Ioo 0 1)` the function `x ↦ x ^ (-(1/3))` is square integrable, since `-2/3 > -1`,
while its square `x ↦ x ^ (-(4/3))` is not.  So the `L²` closure of the positive-time algebra is a
module over the essentially bounded observables, not an algebra under pointwise multiplication.
The counterexample is `l2_not_closed_under_pointwise_mul` below: `x ↦ x ^ (-(1/3))` on `(0,1)`,
square integrable with a square that is not.
-/

open MeasureTheory in
/-- **`L²` is not closed under pointwise products.**  The witness lives on `(0,1)` with Lebesgue
measure: `x ↦ x ^ (-(1/3))` is square integrable there, because `x ^ (-(2/3))` has exponent `-2/3`
and `-2/3 > -1`, while the pointwise square of that function is `x ^ (-(4/3))`, whose exponent
`-4/3 < -1` makes it non-integrable.  So no hypothesis short of essential boundedness (or a
higher integrability, as in `memLp_shift_mul_of_memLp`) makes a product of two `L²` functions
`L²`. -/
theorem memLp_rpow_neg_third :
    MemLp (fun x : ℝ => x ^ (-(1/3) : ℝ)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have h : IntegrableOn (fun x : ℝ => x ^ (-(2 / 3) : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
  refine h.congr_fun ?_ measurableSet_Ioo
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx.1
  change x ^ (-(2 / 3) : ℝ) = (x ^ (-(1 / 3) : ℝ)) ^ 2
  rw [show (-(2 / 3) : ℝ) = -(1 / 3) * 2 by norm_num, Real.rpow_mul hx0, Real.rpow_two]

open MeasureTheory in
/-- The pointwise square of the witness is **not** square integrable: its exponent `-4/3` is below
`-1`, so `x ^ (-(4/3))` is not integrable on `(0,1)`. -/
theorem not_memLp_rpow_neg_third_mul_self :
    ¬ MemLp (fun x : ℝ => x ^ (-(1/3) : ℝ) * x ^ (-(1/3) : ℝ)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  intro h
  rw [memLp_two_iff_integrable_sq (by fun_prop)] at h
  have h' : IntegrableOn (fun x : ℝ => x ^ (-(4 / 3) : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun (s := Set.Ioo (0 : ℝ) 1) h ?_ measurableSet_Ioo
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx.1
    change (x ^ (-(1 / 3) : ℝ) * x ^ (-(1 / 3) : ℝ)) ^ 2 = x ^ (-(4 / 3) : ℝ)
    rw [(Real.rpow_add hx.1 (-(1/3)) (-(1/3))).symm]
    rw [← Real.rpow_two (x ^ ((-(1/3) : ℝ) + (-(1/3))))]
    rw [← Real.rpow_mul hx0 ((-(1/3) : ℝ) + (-(1/3))) 2]
    rw [show ((-(1/3) : ℝ) + (-(1/3))) * 2 = -(4/3) by norm_num]
  have hlt : -1 < -(4 / 3 : ℝ) := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 h'
  norm_num at hlt

open MeasureTheory in
/-- **The packaged failure**: a square integrable function whose pointwise product with itself is
not square integrable. -/
theorem l2_not_closed_under_pointwise_mul :
    ∃ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      ¬ MemLp (fun x => f x * f x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨fun x => x ^ (-(1/3) : ℝ), memLp_rpow_neg_third, not_memLp_rpow_neg_third_mul_self⟩

open MeasureTheory in
/-- **The pointwise product closes on `L²` against an essentially bounded factor.**  This is Hölder
with the pair `(2, ∞)`, the only exponent pair for which a product of two `L²` functions is again
`L²`. -/
theorem memLp_mul_of_memLp_top {α : Type*} [MeasurableSpace α] (μ : Measure α) {b f : α → ℝ}
    (hb : MemLp b (∞ : ℝ≥0∞) μ) (hf : MemLp f 2 μ) :
    MemLp (fun x => b x * f x) 2 μ :=
  MemLp.mul' hf hb

/-- **The pairing on the completion agrees with the family pairing on the dense subspace**: for
realized vectors the ambient inner product is `familyPair`, so the product of two families is the
inner product of the completed space restricted to the dense pre-Hilbert space. -/
theorem reconSpace_inner_familyPair {ι κ : Type} [Fintype ι] [Fintype κ] (K : E →L[ℂ] E) (Ω : E)
    (s : ι → ℝ) (A : ι → E →L[ℂ] E) (t : κ → ℝ) (B : κ → E →L[ℂ] E) :
    ⟪familyVector K Ω s A, familyVector K Ω t B⟫_ℂ = familyPair K Ω s A t B := rfl

/-! ## Complex-time analyticity (EF4 OS0 input for a bounded generator)

The bounded-generator hierarchy is extended to complex Euclidean time gaps.
`euclidEvolC K z = exp((-z) • K)` is entire in `z` (`analyticAt_euclidEvolC`), and
every fixed word is analytic in its lead gap.  Hence the bounded-generator moment
`euclidMomentC K Ω A ((w, B) :: rest)` is analytic in the complex gap `w`
(`analyticAt_euclidMomentC_cons`), hence continuous there (`continuous_euclidMomentC_cons`),
and the same holds in every later gap (`analyticAt_euclidMomentC_append_cons`). Real-gap
moments are continuous in the lead time `w` (`continuous_euclidMoment_cons`) and in every
later gap (`continuous_euclidMoment_append_cons`). The same every-gap statements hold for
the ordered words themselves (`analyticAt_euclidWordC_append_cons`,
`continuous_euclidWordC_append_cons`, `continuous_euclidWord_cons`,
`continuous_euclidWord_append_cons`).
Stationary time-translation covariance is recorded in real time by
`euclidMoment_append_zero_eigenvector_eq` and in complex time by
`euclidMomentC_append_zero_eigenvector_eq`.
On real gaps `euclidWordC` agrees with
`euclidWord` (`euclidWordC_toComplexWord`).  This supplies the OS0 analyticity step
at the bounded-generator regulator only; temperedness and the unbounded 4D case
remain open.
-/

/-- Complex-time Euclidean evolution `e^{-zK}` of a bounded generator `K`. -/
def euclidEvolC (K : E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E :=
  NormedSpace.exp ((-z) • K)

/-- On real complexified times the complex evolution is the real evolution. -/
lemma euclidEvolC_ofReal (K : E →L[ℂ] E) (t : ℝ) :
    euclidEvolC K (t : ℂ) = euclidEvol K t := rfl

theorem analyticAt_euclidEvolC (K : E →L[ℂ] E) (z : ℂ) :
    AnalyticAt ℂ (euclidEvolC K) z := by
  change AnalyticAt ℂ (fun w : ℂ => NormedSpace.exp ((-w) • K)) z
  have hlin : AnalyticAt ℂ (fun w : ℂ => (-w) • K) z := by
    have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    have hneg : AnalyticAt ℂ (fun w : ℂ => -w) z := hid.neg
    exact hneg.smul (analyticAt_const (v := K) (x := z))
  exact AnalyticAt.comp (g := fun x : E →L[ℂ] E => NormedSpace.exp x)
    (f := fun w : ℂ => (-w) • K) (x := z)
    (NormedSpace.exp_analytic ((-z) • K)) hlin

theorem continuous_euclidEvolC (K : E →L[ℂ] E) :
    Continuous (euclidEvolC K) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (analyticAt_euclidEvolC K z).continuousAt

/-- Real-time continuity of the bounded-generator Euclidean evolution. -/
theorem continuous_euclidEvol (K : E →L[ℂ] E) :
    Continuous (fun t : ℝ => euclidEvol K t) := by
  have h : Continuous (fun t : ℝ => euclidEvolC K (t : ℂ)) :=
    (continuous_euclidEvolC K).comp Complex.continuous_ofReal
  simpa [euclidEvolC_ofReal] using h

/-- Ordered complex-gap word `A e^{-z₁K} A₁ ... e^{-zₙK} Aₙ`. -/
def euclidWordC (K : E →L[ℂ] E) :
    (E →L[ℂ] E) → List (ℂ × (E →L[ℂ] E)) → E →L[ℂ] E
  | A, [] => A
  | A, (z, B) :: rest => euclidWordC K (A * euclidEvolC K z * B) rest

/-- Complex-gap Euclidean moment between `Ω` and the ordered word. -/
def euclidMomentC (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (word : List (ℂ × (E →L[ℂ] E))) : ℂ :=
  ⟪Ω, euclidWordC K A word Ω⟫_ℂ

/-- A real word as a complex-gap word. -/
def toComplexWord : List (ℝ × (E →L[ℂ] E)) → List (ℂ × (E →L[ℂ] E))
  | [] => []
  | (t, B) :: rest => ((t : ℂ), B) :: toComplexWord rest

/-- The complex-gap word on real gaps agrees with the real-gap word. -/
theorem euclidWordC_toComplexWord (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (word : List (ℝ × (E →L[ℂ] E))) :
    euclidWordC K A (toComplexWord word) = euclidWord K A word := by
  induction word generalizing A with
  | nil => rfl
  | cons head rest ih =>
      obtain ⟨t, B⟩ := head
      simp [toComplexWord, euclidWord, euclidWordC, euclidEvolC_ofReal, ih]

/-- The complex-gap moment on real gaps agrees with the real-gap moment. -/
theorem euclidMomentC_toComplexWord (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (word : List (ℝ × (E →L[ℂ] E))) :
    euclidMomentC K Ω A (toComplexWord word) = euclidMoment K Ω A word := by
  simp [euclidMomentC, euclidMoment, euclidWordC_toComplexWord]

lemma analyticAt_euclidWordC_const (K : E →L[ℂ] E)
    (rest : List (ℂ × (E →L[ℂ] E))) {f : ℂ → (E →L[ℂ] E)} {z : ℂ}
    (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => euclidWordC K (f w) rest) z := by
  induction rest generalizing f with
  | nil => simpa [euclidWordC] using hf
  | cons p rest ih =>
      obtain ⟨c, C⟩ := p
      have hg : AnalyticAt ℂ (fun w => f w * euclidEvolC K c * C) z :=
        (hf.mul (analyticAt_const (v := euclidEvolC K c))).mul
          (analyticAt_const (v := C))
      exact ih hg

theorem analyticAt_euclidWordC_cons (K : E →L[ℂ] E) (A B : E →L[ℂ] E)
    (rest : List (ℂ × (E →L[ℂ] E))) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => euclidWordC K A ((w, B) :: rest)) z := by
  have hf : AnalyticAt ℂ (fun w : ℂ => A * euclidEvolC K w * B) z :=
    ((analyticAt_const (v := A)).mul (analyticAt_euclidEvolC K z)).mul
      (analyticAt_const (v := B))
  simpa only [euclidWordC] using analyticAt_euclidWordC_const K rest hf

/-- **OS0 analyticity at the bounded-generator regulator**: every moment is analytic
    in its lead complex time gap. -/
theorem analyticAt_euclidMomentC_cons (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (rest : List (ℂ × (E →L[ℂ] E))) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => euclidMomentC K Ω A ((w, B) :: rest)) z := by
  have hword := analyticAt_euclidWordC_cons K A B rest z
  have happ : AnalyticAt ℂ
      (fun w : ℂ => (euclidWordC K A ((w, B) :: rest)) Ω) z :=
    ((ContinuousLinearMap.apply ℂ E) Ω).analyticAt _ |>.comp hword
  have hinner : AnalyticAt ℂ
      (fun w : ℂ => (innerSL ℂ) Ω
        ((euclidWordC K A ((w, B) :: rest)) Ω)) z :=
    ((innerSL ℂ) Ω).analyticAt _ |>.comp happ
  simpa [euclidMomentC] using hinner

/-- Complex-time continuity of a bounded-generator ordered word in its lead gap. -/
theorem continuous_euclidWordC_cons (K : E →L[ℂ] E) (A B : E →L[ℂ] E)
    (rest : List (ℂ × (E →L[ℂ] E))) :
    Continuous (fun z : ℂ => euclidWordC K A ((z, B) :: rest)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  exact (analyticAt_euclidWordC_cons K A B rest z).continuousAt

/-- Complex-time continuity of a bounded-generator moment in its lead gap. -/
theorem continuous_euclidMomentC_cons (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (rest : List (ℂ × (E →L[ℂ] E))) :
    Continuous (fun z : ℂ => euclidMomentC K Ω A ((z, B) :: rest)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  exact (analyticAt_euclidMomentC_cons K Ω A B rest z).continuousAt

/-- **EF3 time-gap continuity at the bounded-generator regulator**: a real-gap moment is
    continuous in its lead time gap. -/
theorem continuous_euclidMoment_cons (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (rest : List (ℝ × (E →L[ℂ] E))) :
    Continuous (fun w : ℝ => euclidMoment K Ω A ((w, B) :: rest)) := by
  have hcontC : Continuous (fun z : ℂ =>
      euclidMomentC K Ω A ((z, B) :: toComplexWord rest)) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact (analyticAt_euclidMomentC_cons K Ω A B (toComplexWord rest) z).continuousAt
  have hcomp : Continuous (fun w : ℝ =>
      euclidMomentC K Ω A (((w : ℂ), B) :: toComplexWord rest)) :=
    hcontC.comp Complex.continuous_ofReal
  refine hcomp.congr ?_
  intro w
  simpa [toComplexWord] using
    (euclidMomentC_toComplexWord K Ω A ((w, B) :: rest))

/-- **OS0 analyticity of an ordered word in every complex time gap**. -/
theorem analyticAt_euclidWordC_append_cons (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (pre : List (ℂ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (suffix : List (ℂ × (E →L[ℂ] E))) (z0 : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => euclidWordC K A (pre ++ (z, B) :: suffix)) z0 := by
  induction pre generalizing A with
  | nil =>
      exact analyticAt_euclidWordC_cons K A B suffix z0
  | cons head rest ih =>
      obtain ⟨w, C⟩ := head
      change AnalyticAt ℂ (fun z : ℂ =>
        euclidWordC K A ((w, C) :: (rest ++ (z, B) :: suffix))) z0
      have hfun : (fun z : ℂ => euclidWordC K A ((w, C) :: (rest ++ (z, B) :: suffix))) =
          fun z : ℂ => euclidWordC K (A * euclidEvolC K w * C)
            (rest ++ (z, B) :: suffix) := by
        funext z
        rfl
      rw [hfun]
      exact ih (A * euclidEvolC K w * C)

/-- Complex-time continuity of an ordered word in every gap. -/
theorem continuous_euclidWordC_append_cons (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (pre : List (ℂ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (suffix : List (ℂ × (E →L[ℂ] E))) :
    Continuous (fun z : ℂ => euclidWordC K A (pre ++ (z, B) :: suffix)) := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  exact (analyticAt_euclidWordC_append_cons K A pre B suffix z0).continuousAt

/-- Real-time continuity of an ordered word in its lead gap. -/
theorem continuous_euclidWord_cons (K : E →L[ℂ] E) (A B : E →L[ℂ] E)
    (rest : List (ℝ × (E →L[ℂ] E))) :
    Continuous (fun w : ℝ => euclidWord K A ((w, B) :: rest)) := by
  have hcontC : Continuous (fun z : ℂ =>
      euclidWordC K A ((z, B) :: toComplexWord rest)) :=
    continuous_euclidWordC_cons K A B (toComplexWord rest)
  have hcomp : Continuous (fun w : ℝ =>
      euclidWordC K A (((w : ℂ), B) :: toComplexWord rest)) :=
    hcontC.comp Complex.continuous_ofReal
  refine hcomp.congr ?_
  intro w
  simpa [toComplexWord] using
    (euclidWordC_toComplexWord K A ((w, B) :: rest))

/-- **EF3 time-gap continuity of an ordered word in every gap**. -/
theorem continuous_euclidWord_append_cons (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (pre : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (suffix : List (ℝ × (E →L[ℂ] E))) :
    Continuous (fun w : ℝ => euclidWord K A (pre ++ (w, B) :: suffix)) := by
  induction pre generalizing A with
  | nil =>
      exact continuous_euclidWord_cons K A B suffix
  | cons head rest ih =>
      obtain ⟨w, C⟩ := head
      change Continuous (fun z : ℝ =>
        euclidWord K A ((w, C) :: (rest ++ (z, B) :: suffix)))
      have hfun : (fun z : ℝ => euclidWord K A ((w, C) :: (rest ++ (z, B) :: suffix))) =
          fun z : ℝ => euclidWord K (A * euclidEvol K w * C)
            (rest ++ (z, B) :: suffix) := by
        funext z
        rfl
      rw [hfun]
      exact ih (A * euclidEvol K w * C)

/-- **OS0 analyticity in every complex time gap at the bounded-generator regulator**: a
    bounded-generator moment is analytic in any chosen gap, not only the lead gap. -/
theorem analyticAt_euclidMomentC_append_cons (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E)
    (pre : List (ℂ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (suffix : List (ℂ × (E →L[ℂ] E))) (z0 : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => euclidMomentC K Ω A (pre ++ (z, B) :: suffix)) z0 := by
  induction pre generalizing A with
  | nil =>
      exact analyticAt_euclidMomentC_cons K Ω A B suffix z0
  | cons head rest ih =>
      obtain ⟨w, C⟩ := head
      change AnalyticAt ℂ (fun z : ℂ =>
        euclidMomentC K Ω A ((w, C) :: (rest ++ (z, B) :: suffix))) z0
      have hfun : (fun z : ℂ => euclidMomentC K Ω A ((w, C) :: (rest ++ (z, B) :: suffix))) =
          fun z : ℂ => euclidMomentC K Ω (A * euclidEvolC K w * C)
            (rest ++ (z, B) :: suffix) := by
        funext z
        rfl
      rw [hfun]
      exact ih (A * euclidEvolC K w * C)

/-- Complex-time continuity in every gap, as a consequence of analyticity. -/
theorem continuous_euclidMomentC_append_cons (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E)
    (pre : List (ℂ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (suffix : List (ℂ × (E →L[ℂ] E))) :
    Continuous (fun z : ℂ => euclidMomentC K Ω A (pre ++ (z, B) :: suffix)) := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  exact (analyticAt_euclidMomentC_append_cons K Ω A pre B suffix z0).continuousAt

/-- **EF3 time-gap continuity in every gap at the bounded-generator regulator**. -/
theorem continuous_euclidMoment_append_cons (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E)
    (pre : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (suffix : List (ℝ × (E →L[ℂ] E))) :
    Continuous (fun w : ℝ => euclidMoment K Ω A (pre ++ (w, B) :: suffix)) := by
  induction pre generalizing A with
  | nil =>
      exact continuous_euclidMoment_cons K Ω A B suffix
  | cons head rest ih =>
      obtain ⟨w, C⟩ := head
      change Continuous (fun z : ℝ =>
        euclidMoment K Ω A ((w, C) :: (rest ++ (z, B) :: suffix)))
      have hfun : (fun z : ℝ => euclidMoment K Ω A ((w, C) :: (rest ++ (z, B) :: suffix))) =
          fun z : ℝ => euclidMoment K Ω (A * euclidEvol K w * C)
            (rest ++ (z, B) :: suffix) := by
        funext z
        rfl
      rw [hfun]
      exact ih (A * euclidEvol K w * C)

/-- Appending two complex-gap words composes their operators. -/
theorem euclidWordC_append (K : E →L[ℂ] E) (A : E →L[ℂ] E)
    (l₁ l₂ : List (ℂ × (E →L[ℂ] E))) :
    euclidWordC K A (l₁ ++ l₂) = euclidWordC K (euclidWordC K A l₁) l₂ := by
  induction l₁ generalizing A with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨Δ, B⟩ := head
      exact ih (A * euclidEvolC K Δ * B)

/-- **Fixed vectors of a bounded operator exponential**: if `A Ω = 0`, then `exp A Ω = Ω`. -/
theorem exp_apply_eq_self_of_map_zero (A : E →L[ℂ] E) {Ω : E}
    (hΩ : A Ω = 0) :
    NormedSpace.exp A Ω = Ω := by
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' A
  rw [NormedSpace.exp_eq_tsum ℂ (𝔸 := E →L[ℂ] E)]
  let evalΩ : (E →L[ℂ] E) →L[ℂ] E :=
    ContinuousLinearMap.apply (𝕜 := ℂ) (E := E) (Fₗ := E) Ω
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n) Ω =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n) Ω := by
    have hmap := evalΩ.map_tsum hsum
    simpa [evalΩ, ContinuousLinearMap.apply_apply] using hmap
  have hfun : Summable (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n) Ω) :=
    hsum.map evalΩ evalΩ.continuous
  rw [heval]
  have hpow : ∀ n : ℕ, n ≠ 0 → (A ^ n) Ω = 0 := by
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
        rw [pow_succ]
        simp only [ContinuousLinearMap.mul_apply]
        rw [hΩ, map_zero]
  have hzero : ∀ n : ℕ, n ≠ 0 → (((n.factorial : ℂ)⁻¹) • A ^ n) Ω = 0 := by
    intro n hn
    rw [ContinuousLinearMap.smul_apply, hpow n hn, smul_zero]
  rw [tsum_eq_single (f := fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n) Ω) 0 hzero]
  simp

/-- **Stationary vectors are fixed by the Euclidean evolution**: if `K Ω = 0`, then
    `e^{-sK} Ω = Ω`. -/
theorem euclidEvol_apply_eq_self_of_map_zero (K : E →L[ℂ] E) {Ω : E}
    (hΩ : K Ω = 0) (s : ℝ) :
    euclidEvol K s Ω = Ω := by
  unfold euclidEvol
  exact exp_apply_eq_self_of_map_zero ((-(s : ℂ)) • K) (by simp [hΩ])

/-- **Stationary vectors are fixed by complex-time Euclidean evolution**. -/
theorem euclidEvolC_apply_eq_self_of_map_zero (K : E →L[ℂ] E) {Ω : E}
    (hΩ : K Ω = 0) (z : ℂ) :
    euclidEvolC K z Ω = Ω := by
  unfold euclidEvolC
  exact exp_apply_eq_self_of_map_zero ((-z) • K) (by simp [hΩ])

/-- **EF4 OS1 stationary time-translation covariance in complex time**: when the reference
    vector is stationary, appending a complex time shift to an ordered word leaves every
    complex-gap moment unchanged. -/
theorem euclidMomentC_append_zero_eigenvector_eq (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E) (word : List (ℂ × (E →L[ℂ] E))) (z : ℂ) (hΩ : K Ω = 0) :
    euclidMomentC K Ω A (word ++ [(z, 1)]) = euclidMomentC K Ω A word := by
  rw [euclidMomentC, euclidWordC_append, euclidWordC, euclidWordC]
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
  rw [euclidEvolC_apply_eq_self_of_map_zero K hΩ z, euclidMomentC]

/-- **EF4 OS1 stationary time-translation covariance at the bounded-generator regulator**:
    when the reference vector is stationary (`K Ω = 0`), appending an overall Euclidean time
    shift `s` to the right end of an ordered word leaves every moment unchanged. -/
theorem euclidMoment_append_zero_eigenvector_eq (K : E →L[ℂ] E) (Ω : E)
    (A : E →L[ℂ] E) (word : List (ℝ × (E →L[ℂ] E))) (s : ℝ) (hΩ : K Ω = 0) :
    euclidMoment K Ω A (word ++ [(s, 1)]) = euclidMoment K Ω A word := by
  rw [euclidMoment, euclidWord_append, euclidWord, euclidWord]
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
  rw [euclidEvol_apply_eq_self_of_map_zero K hΩ s, euclidMoment]

/-! ## OS4 temporal clustering under a semigroup gap bound -/

/-- The **semigroup gap bound** on the orthogonal complement of the reference vector `Ω`:
the Euclidean evolution contracts vectors orthogonal to `Ω` at the exponential rate `δ`.
This is the spectral-gap input for bounded-generator OS4 clustering. -/
def HasSemigroupGap (K : E →L[ℂ] E) (Ω : E) (δ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ v : E, ⟪Ω, v⟫_ℂ = 0 →
    ‖euclidEvol K t v‖ ≤ Real.exp (-δ * t) * ‖v‖

omit [CompleteSpace E] in
/-- The component `v - ⟪Ω, v⟫ • Ω` is orthogonal to `Ω` when `Ω` is a unit vector. -/
theorem inner_orthogonal_projection_eq_zero (Ω v : E) (hΩ : ‖Ω‖ = 1) :
    ⟪Ω, v - ⟪Ω, v⟫_ℂ • Ω⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
  simp

/-- **Decomposition of a two-point moment into its product part and its orthogonal part**:
if `K Ω = 0`, then `⟨Ω, A e^{-hK} B Ω⟩ = ⟨Ω, A Ω⟩ ⟨Ω, B Ω⟩ +
⟨Ω, A e^{-hK} (B Ω - ⟨Ω, B Ω⟩ Ω)⟩`. -/
theorem twoPoint_decompose_product (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E) (h : ℝ)
    (hstat : K Ω = 0) :
    twoPoint K Ω A B h =
      ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ +
        ⟪Ω, A (euclidEvol K h (B Ω - ⟪Ω, B Ω⟫_ℂ • Ω))⟫_ℂ := by
  rw [twoPoint_eq]
  have hfix := euclidEvol_apply_eq_self_of_map_zero K hstat h
  have hsplit : B Ω = ⟪Ω, B Ω⟫_ℂ • Ω + (B Ω - ⟪Ω, B Ω⟫_ℂ • Ω) := by
    simp
  conv_lhs =>
    rw [hsplit, map_add, map_smul, hfix, map_add, map_smul]
  simp only [inner_add_right, inner_smul_right]
  ring

/-- **EF4 OS4 two-point clustering bound at the bounded-generator regulator**: under a
semigroup gap bound with rate `δ`, the two-point moment differs from the product of its one-point
moments by at most the orthogonal remainder contracted by `e^{-δ h}`. -/
theorem twoPoint_cluster_bound (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (h δ : ℝ) (hΩ : ‖Ω‖ = 1) (hstat : K Ω = 0) (hh : 0 ≤ h)
    (hgap : HasSemigroupGap K Ω δ) :
    ‖twoPoint K Ω A B h - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ‖
      ≤ ‖ContinuousLinearMap.adjoint A Ω‖ *
          (Real.exp (-δ * h) * ‖B Ω - ⟪Ω, B Ω⟫_ℂ • Ω‖) := by
  rw [twoPoint_decompose_product K Ω A B h hstat, add_sub_cancel_left]
  have horth : ⟪Ω, B Ω - ⟪Ω, B Ω⟫_ℂ • Ω⟫_ℂ = 0 :=
    inner_orthogonal_projection_eq_zero Ω (B Ω) hΩ
  have hdecay := hgap h hh _ horth
  calc ‖⟪Ω, A (euclidEvol K h (B Ω - ⟪Ω, B Ω⟫_ℂ • Ω))⟫_ℂ‖
      = ‖⟪ContinuousLinearMap.adjoint A Ω,
          euclidEvol K h (B Ω - ⟪Ω, B Ω⟫_ℂ • Ω)⟫_ℂ‖ := by
        exact congrArg norm (ContinuousLinearMap.adjoint_inner_left A _ Ω).symm
    _ ≤ ‖ContinuousLinearMap.adjoint A Ω‖ *
          ‖euclidEvol K h (B Ω - ⟪Ω, B Ω⟫_ℂ • Ω)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ContinuousLinearMap.adjoint A Ω‖ *
          (Real.exp (-δ * h) * ‖B Ω - ⟪Ω, B Ω⟫_ℂ • Ω‖) := by
        gcongr

/-- **EF4 OS4 two-point exponential clustering at the bounded-generator regulator**: under a
semigroup gap bound with positive rate `δ`, every two-point moment tends to the product of its
one-point moments as the time gap `h → +∞`. -/
theorem twoPoint_tendsto_product (K : E →L[ℂ] E) (Ω : E) (A B : E →L[ℂ] E)
    (δ : ℝ) (hδ : 0 < δ) (hΩ : ‖Ω‖ = 1) (hstat : K Ω = 0)
    (hgap : HasSemigroupGap K Ω δ) :
    Filter.Tendsto (fun h : ℝ => twoPoint K Ω A B h) Filter.atTop
      (𝓝 (⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp : Filter.Tendsto (fun h : ℝ => Real.exp (-δ * h)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_atTop_atBot.mpr fun b =>
      ⟨max 0 (-b / δ), fun h hh => by
        have hb : -b / δ ≤ h := le_trans (le_max_right _ _) hh
        have hmul : -b ≤ δ * h := by
          have := mul_le_mul_of_nonneg_left hb hδ.le
          rwa [mul_div_cancel₀ _ hδ.ne'] at this
        nlinarith⟩)
  have hC : Filter.Tendsto (fun h : ℝ => (‖ContinuousLinearMap.adjoint A Ω‖ *
      ‖B Ω - ⟪Ω, B Ω⟫_ℂ • Ω‖) * Real.exp (-δ * h)) Filter.atTop (𝓝 0) := by
    simpa using hexp.const_mul (‖ContinuousLinearMap.adjoint A Ω‖ *
      ‖B Ω - ⟪Ω, B Ω⟫_ℂ • Ω‖)
  rw [Metric.tendsto_atTop] at hC
  obtain ⟨R, hR⟩ := hC ε hε
  refine ⟨max R 0, fun h hh => ?_⟩
  have hh0 : 0 ≤ h := le_trans (le_max_right _ _) hh
  have hhR : R ≤ h := le_trans (le_max_left _ _) hh
  have hdist := hR h hhR
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hdist
  rw [dist_eq_norm]
  have hbound := twoPoint_cluster_bound K Ω A B h δ hΩ hstat hh0 hgap
  calc ‖twoPoint K Ω A B h - ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ‖
      ≤ ‖ContinuousLinearMap.adjoint A Ω‖ *
          (Real.exp (-δ * h) * ‖B Ω - ⟪Ω, B Ω⟫_ℂ • Ω‖) := hbound
    _ = (‖ContinuousLinearMap.adjoint A Ω‖ *
          ‖B Ω - ⟪Ω, B Ω⟫_ℂ • Ω‖) * Real.exp (-δ * h) := by ring
    _ < ε := hdist

/-- A left factor pulls out of every Euclidean word. -/
theorem euclidWord_mul_left (K : E →L[ℂ] E) (X Y : E →L[ℂ] E)
    (l : List (ℝ × (E →L[ℂ] E))) :
    euclidWord K (X * Y) l = X * euclidWord K Y l := by
  induction l generalizing Y with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨Δ, B⟩ := head
      calc euclidWord K (X * Y) ((Δ, B) :: tail)
          = euclidWord K ((X * Y) * euclidEvol K Δ * B) tail := rfl
        _ = euclidWord K (X * (Y * euclidEvol K Δ * B)) tail := by
              simp only [mul_assoc]
        _ = X * euclidWord K (Y * euclidEvol K Δ * B) tail := ih _
        _ = X * euclidWord K Y ((Δ, B) :: tail) := rfl

/-- **EF4 OS4 gap split of an ordered word**: inserting a time gap `h` between two word
blocks gives the two-point moment of the two block operators. -/
theorem euclidMoment_split_gap (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (l₁ l₂ : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E) (h : ℝ) :
    euclidMoment K Ω A (l₁ ++ (h, B) :: l₂)
      = twoPoint K Ω (euclidWord K A l₁) (euclidWord K B l₂) h := by
  rw [euclidMoment, euclidWord_append]
  have hword : euclidWord K (euclidWord K A l₁) ((h, B) :: l₂)
      = euclidWord K A l₁ * euclidEvol K h * euclidWord K B l₂ := by
    change euclidWord K (euclidWord K A l₁ * euclidEvol K h * B) l₂ = _
    exact euclidWord_mul_left K (euclidWord K A l₁ * euclidEvol K h) B l₂
  rw [hword, twoPoint_eq]
  simp only [ContinuousLinearMap.mul_apply]

/-- **EF4 OS4 word clustering bound**: the error in splitting an ordered word at a gap `h` is
bounded by the orthogonal block remainder contracted by the semigroup gap. -/
theorem euclidMoment_split_gap_bound (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (l₁ l₂ : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E) (h δ : ℝ)
    (hΩ : ‖Ω‖ = 1) (hstat : K Ω = 0) (hh : 0 ≤ h) (hgap : HasSemigroupGap K Ω δ) :
    ‖euclidMoment K Ω A (l₁ ++ (h, B) :: l₂) -
        euclidMoment K Ω A l₁ * euclidMoment K Ω B l₂‖
      ≤ ‖ContinuousLinearMap.adjoint (euclidWord K A l₁) Ω‖ *
          (Real.exp (-δ * h) * ‖euclidWord K B l₂ Ω -
            ⟪Ω, euclidWord K B l₂ Ω⟫_ℂ • Ω‖) := by
  rw [euclidMoment_split_gap]
  have h := twoPoint_cluster_bound K Ω (euclidWord K A l₁) (euclidWord K B l₂)
    h δ hΩ hstat hh hgap
  simpa [euclidMoment] using h

/-- **EF4 OS4 ordered-word exponential clustering**: under a positive semigroup gap rate, the
moment of any ordered word split at a gap `h` tends to the product of the two block moments as
`h → +∞`. -/
theorem euclidMoment_tendsto_split_gap (K : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (l₁ l₂ : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E) (δ : ℝ) (hδ : 0 < δ)
    (hΩ : ‖Ω‖ = 1) (hstat : K Ω = 0) (hgap : HasSemigroupGap K Ω δ) :
    Filter.Tendsto (fun h : ℝ => euclidMoment K Ω A (l₁ ++ (h, B) :: l₂)) Filter.atTop
      (𝓝 (euclidMoment K Ω A l₁ * euclidMoment K Ω B l₂)) := by
  have h := twoPoint_tendsto_product K Ω (euclidWord K A l₁) (euclidWord K B l₂)
    δ hδ hΩ hstat hgap
  have hfun : (fun h : ℝ => euclidMoment K Ω A (l₁ ++ (h, B) :: l₂)) =
      fun h : ℝ => twoPoint K Ω (euclidWord K A l₁) (euclidWord K B l₂) h := by
    funext h
    exact euclidMoment_split_gap K Ω A l₁ l₂ B h
  rw [hfun]
  simpa [euclidMoment] using h

/-! ## OS1/EF3 one-parameter symmetry and momentum selection -/

/-- A **unitary operator** on `E`: a bounded operator that preserves all inner products. -/
def IsUnitaryOp (U : E →L[ℂ] E) : Prop :=
  ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ

omit [CompleteSpace E] in
/-- A unitary operator that fixes `Ω` leaves `⟪Ω, U x⟫` unchanged. -/
theorem inner_fixed_left_of_unitary (U : E →L[ℂ] E) (hU : IsUnitaryOp U)
    {Ω : E} (hΩ : U Ω = Ω) (x : E) :
    ⟪Ω, U x⟫_ℂ = ⟪Ω, x⟫_ℂ := by
  calc ⟪Ω, U x⟫_ℂ = ⟪U Ω, U x⟫_ℂ := by rw [hΩ]
    _ = ⟪Ω, x⟫_ℂ := hU Ω x

/-- The **word phase product** of the insertion phases `φ B` along a word. -/
def wordPhase (φ : (E →L[ℂ] E) → ℂ) : List (ℝ × (E →L[ℂ] E)) → ℂ
  | [] => 1
  | (_, B) :: rest => φ B * wordPhase φ rest

/-- **EF3 momentum-selection intertwiner**: if `U` commutes with the Euclidean evolution, and
`U A = lamA • (A U)` and `U B = φ B • (B U)` for every insertion `B` in the word, then `U`
intertwines the word operator by the product of its phases. -/
theorem euclidWord_intertwine (K U A : E →L[ℂ] E) (φ : (E →L[ℂ] E) → ℂ) (lamA : ℂ)
    (hUK : ∀ Δ : ℝ, U * euclidEvol K Δ = euclidEvol K Δ * U)
    (hUA : U * A = lamA • (A * U))
    (word : List (ℝ × (E →L[ℂ] E)))
    (hword : ∀ q ∈ word, U * q.2 = φ q.2 • (q.2 * U)) :
    U * euclidWord K A word =
      (lamA * wordPhase φ word) • (euclidWord K A word * U) := by
  induction word generalizing A lamA with
  | nil =>
      simp [euclidWord, wordPhase, hUA]
  | cons head tail ih =>
      obtain ⟨Δ, B⟩ := head
      have hB : U * B = φ B • (B * U) := hword (Δ, B) (by simp)
      have htail : ∀ q ∈ tail, U * q.2 = φ q.2 • (q.2 * U) := by
        intro q hq
        exact hword q (by simp [hq])
      have hU_A : ∀ y : E, U (A y) = lamA • A (U y) := by
        intro y
        have := congrArg (fun T : E →L[ℂ] E => T y) hUA
        simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply] using this
      have hU_B : ∀ y : E, U (B y) = φ B • B (U y) := by
        intro y
        have := congrArg (fun T : E →L[ℂ] E => T y) hB
        simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply] using this
      have hU_e : ∀ y : E, U (euclidEvol K Δ y) = euclidEvol K Δ (U y) := by
        intro y
        have := congrArg (fun T : E →L[ℂ] E => T y) (hUK Δ)
        simpa only [ContinuousLinearMap.mul_apply] using this
      have hstep : U * (A * euclidEvol K Δ * B)
          = (lamA * φ B) • ((A * euclidEvol K Δ * B) * U) := by
        ext x
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]
        calc U (A (euclidEvol K Δ (B x)))
            = lamA • A (U (euclidEvol K Δ (B x))) := hU_A _
          _ = lamA • A (euclidEvol K Δ (U (B x))) := by rw [hU_e]
          _ = lamA • A (euclidEvol K Δ (φ B • B (U x))) := by rw [hU_B]
          _ = lamA • A (φ B • euclidEvol K Δ (B (U x))) := by rw [map_smul]
          _ = lamA • (φ B • A (euclidEvol K Δ (B (U x)))) := by rw [map_smul]
          _ = (lamA * φ B) • A (euclidEvol K Δ (B (U x))) := by rw [smul_smul]
      have hword' : euclidWord K A ((Δ, B) :: tail)
          = euclidWord K (A * euclidEvol K Δ * B) tail := rfl
      rw [hword']
      have hih := ih (A * euclidEvol K Δ * B) (lamA * φ B) hstep htail
      rw [hih]
      simp only [wordPhase]
      rw [mul_assoc]

/-- **EF3/OS1 symmetry action on ordered moments**: a unitary symmetry that fixes the
reference vector and commutes with the semigroup multiplies every ordered moment by the
corresponding product of insertion phases. -/
theorem euclidMoment_intertwine (K U : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (φ : (E →L[ℂ] E) → ℂ) (lamA : ℂ)
    (hU : IsUnitaryOp U) (hΩ : U Ω = Ω)
    (hUK : ∀ Δ : ℝ, U * euclidEvol K Δ = euclidEvol K Δ * U)
    (hUA : U * A = lamA • (A * U))
    (word : List (ℝ × (E →L[ℂ] E)))
    (hword : ∀ q ∈ word, U * q.2 = φ q.2 • (q.2 * U)) :
    euclidMoment K Ω A word =
      (lamA * wordPhase φ word) * euclidMoment K Ω A word := by
  unfold euclidMoment
  have hW := euclidWord_intertwine K U A φ lamA hUK hUA word hword
  have happly : U (euclidWord K A word Ω)
      = (lamA * wordPhase φ word) • (euclidWord K A word Ω) := by
    have := congrArg (fun T : E →L[ℂ] E => T Ω) hW
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, hΩ] using this
  calc ⟪Ω, euclidWord K A word Ω⟫_ℂ
      = ⟪Ω, U (euclidWord K A word Ω)⟫_ℂ :=
        (inner_fixed_left_of_unitary U hU hΩ _).symm
    _ = ⟪Ω, (lamA * wordPhase φ word) • (euclidWord K A word Ω)⟫_ℂ := by rw [happly]
    _ = (lamA * wordPhase φ word) * ⟪Ω, euclidWord K A word Ω⟫_ℂ := by
        rw [inner_smul_right]

/-- **EF3 total-phase selection**: a bounded-generator ordered moment vanishes whenever its
symmetry phase product is not `1`.  This is the finite-mode form of total momentum
conservation: for translation characters `e^{i k_j a}`, a nonzero moment forces `Σ k_j = 0`. -/
theorem euclidMoment_eq_zero_of_phase_ne_one (K U : E →L[ℂ] E) (Ω : E) (A : E →L[ℂ] E)
    (φ : (E →L[ℂ] E) → ℂ) (lamA : ℂ)
    (hU : IsUnitaryOp U) (hΩ : U Ω = Ω)
    (hUK : ∀ Δ : ℝ, U * euclidEvol K Δ = euclidEvol K Δ * U)
    (hUA : U * A = lamA • (A * U))
    (word : List (ℝ × (E →L[ℂ] E)))
    (hword : ∀ q ∈ word, U * q.2 = φ q.2 • (q.2 * U))
    (hphase : lamA * wordPhase φ word ≠ 1) :
    euclidMoment K Ω A word = 0 := by
  have h := euclidMoment_intertwine K U Ω A φ lamA hU hΩ hUK hUA word hword
  have hzero : (lamA * wordPhase φ word - 1) * euclidMoment K Ω A word = 0 := by
    calc (lamA * wordPhase φ word - 1) * euclidMoment K Ω A word
        = (lamA * wordPhase φ word) * euclidMoment K Ω A word -
            euclidMoment K Ω A word := by ring
      _ = euclidMoment K Ω A word - euclidMoment K Ω A word := by rw [← h]
      _ = 0 := sub_self _
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hphase)


/-! ## A concrete two-site bounded-generator translation model -/

/-- The two-site finite-mode space `ℂ²` with its Euclidean inner product. -/
abbrev finiteTransSpace := EuclideanSpace ℂ (Fin 2)

/-- The coordinate swap on `ℂ²`, the order-two translation action. -/
def finiteTransSwapL : finiteTransSpace →ₗ[ℂ] finiteTransSpace where
  toFun x := WithLp.toLp 2 fun i => WithLp.ofLp x (Equiv.swap 0 1 i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The two-site translation unitary (the order-two swap). -/
def finiteTransSwap : finiteTransSpace →L[ℂ] finiteTransSpace :=
  LinearMap.toContinuousLinearMap finiteTransSwapL

@[simp] theorem finiteTransSwap_apply (x : finiteTransSpace) (i : Fin 2) :
    (finiteTransSwap x).ofLp i = x.ofLp (Equiv.swap 0 1 i) := rfl

theorem finiteTransSwap_invol (x : finiteTransSpace) :
    finiteTransSwap (finiteTransSwap x) = x := by
  ext i
  simp [Equiv.swap_apply_self]

theorem finiteTransSwap_unitary : IsUnitaryOp finiteTransSwap := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  rw [← Equiv.sum_comp (Equiv.swap 0 1)]
  simp

/-- The translation-invariant vector `(1, 1)`. -/
def finiteTransOmega : finiteTransSpace := WithLp.toLp 2 fun _ => (1 : ℂ)

@[simp] theorem finiteTransOmega_apply (i : Fin 2) : finiteTransOmega.ofLp i = 1 := rfl

theorem finiteTransSwap_omega : finiteTransSwap finiteTransOmega = finiteTransOmega := by
  ext i
  simp [finiteTransOmega]

/-- The momentum-sign insertion `diag(1, -1)`. -/
def finiteTransDiagL : finiteTransSpace →ₗ[ℂ] finiteTransSpace where
  toFun x := WithLp.toLp 2 fun i => if i = 0 then x.ofLp 0 else -x.ofLp 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The momentum-sign operator `diag(1, -1)` as a bounded operator. -/
def finiteTransDiag : finiteTransSpace →L[ℂ] finiteTransSpace :=
  LinearMap.toContinuousLinearMap finiteTransDiagL

@[simp] theorem finiteTransDiag_apply (x : finiteTransSpace) (i : Fin 2) :
    (finiteTransDiag x).ofLp i = if i = 0 then x.ofLp 0 else -x.ofLp 1 := rfl

theorem finiteTransSwap_diag_phase :
    finiteTransSwap * finiteTransDiag = (-1 : ℂ) • (finiteTransDiag * finiteTransSwap) := by
  ext x i
  fin_cases i <;> simp [finiteTransSwap_apply, finiteTransDiag_apply]

/-- The two-site translation-invariant bounded generator `K = 1 - T`. -/
def finiteTransK : finiteTransSpace →L[ℂ] finiteTransSpace := 1 - finiteTransSwap

theorem finiteTransK_omega : finiteTransK finiteTransOmega = 0 := by
  simp [finiteTransK, finiteTransSwap_omega]

theorem finiteTransK_comm_swap :
    finiteTransSwap * finiteTransK = finiteTransK * finiteTransSwap := by
  ext x i
  fin_cases i <;> simp [finiteTransK, finiteTransSwap_apply]

/-- A bounded operator commuting with `K` commutes with its Euclidean evolution. -/
theorem euclidEvol_comm_of_commute {K U : E →L[ℂ] E} (hUK : U * K = K * U) (Δ : ℝ) :
    U * euclidEvol K Δ = euclidEvol K Δ * U := by
  have hcomm : Commute U K := hUK
  have h1 : Commute U ((-(Δ : ℂ)) • K) := hcomm.smul_right _
  have h2 : Commute U (NormedSpace.exp ((-(Δ : ℂ)) • K)) := h1.exp_right
  exact h2.eq

set_option maxHeartbeats 800000 in
/-- **Eigenvector exponential formula**: if `A v = c v`, then `exp A v = exp c • v`. -/
theorem exp_apply_eq_smul_of_apply_eq_smul (A : E →L[ℂ] E) (c : ℂ) {v : E}
    (hv : A v = c • v) :
    NormedSpace.exp A v = NormedSpace.exp c • v := by
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' A
  rw [NormedSpace.exp_eq_tsum ℂ (𝔸 := E →L[ℂ] E)]
  let evalv : (E →L[ℂ] E) →L[ℂ] E :=
    ContinuousLinearMap.apply (𝕜 := ℂ) (E := E) (Fₗ := E) v
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n) v =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n) v := by
    have hmap := evalv.map_tsum hsum
    simpa [evalv, ContinuousLinearMap.apply_apply] using hmap
  have hpow : ∀ n : ℕ, (A ^ n) v = c ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hv, smul_smul]
        congr 1
  have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n) v
      = (((n.factorial : ℂ)⁻¹) * c ^ n) • v := by
    intro n
    rw [ContinuousLinearMap.smul_apply, hpow n, smul_smul]
  rw [heval]
  simp_rw [hterm]
  have hscalar : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * c ^ n) := by
    simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := ℂ) c)
  rw [hscalar.tsum_smul_const v]
  have hexp : NormedSpace.exp c = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * c ^ n := by
    rw [NormedSpace.exp_eq_tsum ℂ (𝔸 := ℂ)]
    simp [smul_eq_mul]
  rw [← hexp]

/-- On the orthogonal complement of `Ω`, the two-site generator `K = 1 - T` is `2`. -/
theorem finiteTransK_apply_of_inner_zero (v : finiteTransSpace)
    (hv : ⟪finiteTransOmega, v⟫_ℂ = 0) :
    finiteTransK v = (2 : ℂ) • v := by
  have hv0 : v.ofLp 0 = -v.ofLp 1 := by
    rw [PiLp.inner_apply] at hv
    simp only [Fin.sum_univ_two, finiteTransOmega, WithLp.ofLp_toLp, RCLike.inner_apply] at hv
    simp at hv
    exact eq_neg_of_add_eq_zero_left hv
  ext i
  fin_cases i <;> simp [finiteTransK, finiteTransSwap_apply, hv0] <;> ring

/-- The Euclidean evolution on the orthogonal complement of `Ω` contracts at rate `2`. -/
theorem finiteTransEvol_apply_of_inner_zero (t : ℝ) (v : finiteTransSpace)
    (hv : ⟪finiteTransOmega, v⟫_ℂ = 0) :
    euclidEvol finiteTransK t v = ((Real.exp (-(t * 2)) : ℝ) : ℂ) • v := by
  unfold euclidEvol
  have hKv := finiteTransK_apply_of_inner_zero v hv
  have hlin : ((-(t : ℂ)) • finiteTransK) v = ((-(t * 2) : ℝ) : ℂ) • v := by
    rw [ContinuousLinearMap.smul_apply, hKv, smul_smul]
    congr 1
    push_cast
    ring
  rw [exp_apply_eq_smul_of_apply_eq_smul ((-(t : ℂ)) • finiteTransK)
    ((-(t * 2) : ℝ) : ℂ) hlin]
  have hscalar : NormedSpace.exp ((-(t * 2) : ℝ) : ℂ)
      = ((Real.exp (-(t * 2)) : ℝ) : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  rw [hscalar]

/-- **The concrete two-site model has the positive semigroup gap `2`**. -/
theorem finiteTransK_gap : HasSemigroupGap finiteTransK finiteTransOmega 2 := by
  intro t ht v hv
  rw [finiteTransEvol_apply_of_inner_zero t v hv, norm_smul]
  have hnorm : ‖((Real.exp (-(t * 2)) : ℝ) : ℂ)‖ = Real.exp (-(t * 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm]
  have h2 : -(t * 2) = -2 * t := by ring
  rw [h2]

/-- A concrete phase function for the momentum-odd two-site insertion (`φ = -1`). -/
def finiteTransNegPhase : (finiteTransSpace →L[ℂ] finiteTransSpace) → ℂ := fun _ => -1

theorem finiteTransInner_self : ⟪finiteTransOmega, finiteTransOmega⟫_ℂ = 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, finiteTransOmega, WithLp.ofLp_toLp, RCLike.inner_apply]
  norm_num

/-- **Concrete momentum selection**: the one-insertion moment of the momentum-odd
insertion vanishes in the two-site translation model. -/
theorem finiteTransMoment_phase_not_one :
    euclidMoment finiteTransK finiteTransOmega (1 : finiteTransSpace →L[ℂ] finiteTransSpace)
      [((0 : ℝ), finiteTransDiag)] = 0 := by
  have hUK : ∀ Δ : ℝ,
      finiteTransSwap * euclidEvol finiteTransK Δ =
        euclidEvol finiteTransK Δ * finiteTransSwap :=
    euclidEvol_comm_of_commute finiteTransK_comm_swap
  have hUA : finiteTransSwap * (1 : finiteTransSpace →L[ℂ] finiteTransSpace)
      = (1 : ℂ) • ((1 : finiteTransSpace →L[ℂ] finiteTransSpace) * finiteTransSwap) := by
    simp
  have hword : ∀ q ∈ [((0 : ℝ), finiteTransDiag)],
      finiteTransSwap * q.2 = finiteTransNegPhase q.2 • (q.2 * finiteTransSwap) := by
    intro q hq
    rw [List.mem_singleton] at hq
    rw [hq]
    exact finiteTransSwap_diag_phase
  refine euclidMoment_eq_zero_of_phase_ne_one finiteTransK finiteTransSwap finiteTransOmega
    1 finiteTransNegPhase 1 finiteTransSwap_unitary finiteTransSwap_omega hUK hUA
    [((0 : ℝ), finiteTransDiag)] hword ?_
  norm_num [finiteTransNegPhase, wordPhase]

/-- **Concrete invariant two-point moment**: the momentum-neutral two-insertion word is
`2 e^{-2h}`, and it decays from `2` at coincidence. -/
theorem finiteTransMoment_invariant_eq (h : ℝ) :
    euclidMoment finiteTransK finiteTransOmega finiteTransDiag [(h, finiteTransDiag)]
      = ((Real.exp (-(h * 2)) : ℝ) : ℂ) * 2 := by
  have hdag : finiteTransDiag (finiteTransDiag finiteTransOmega) = finiteTransOmega := by
    ext i; fin_cases i <;> simp [finiteTransDiag_apply, finiteTransOmega]
  have horth : ⟪finiteTransOmega, finiteTransDiag finiteTransOmega⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, finiteTransOmega, finiteTransDiag_apply,
      WithLp.ofLp_toLp, RCLike.inner_apply]
    norm_num
  have hevol := finiteTransEvol_apply_of_inner_zero h (finiteTransDiag finiteTransOmega) horth
  change ⟪finiteTransOmega,
    finiteTransDiag (euclidEvol finiteTransK h (finiteTransDiag finiteTransOmega))⟫_ℂ
      = ((Real.exp (-(h * 2)) : ℝ) : ℂ) * 2
  rw [hevol, map_smul, hdag, inner_smul_right, finiteTransInner_self]


end BookProof.OSReconstruction
