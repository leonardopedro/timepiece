import Mathlib

/-!
# The UV/IR interchange guard, in the smallest model that exhibits it

`cftproof.md` (C9, and the audit at the end of `softmodes.md` U0) warns against two
interchanges.  Both are about *which* positivity a mass claim needs:

* an **inner excitation mass** `M(g) = inf σ(h_g | P_g^⊥) − E_0(g)` is a spacing above a
  ground energy `E_0` that may itself be negative; the **outer-vacuum gap** needs a positive
  lower bound on the whole inner space `σ(h_g) ⊂ [δ, ∞)`, `δ > 0`.  A positive `M(g)` is
  compatible with a state below the vacuum, so it certifies nothing about the outer gap
  (`excitation_mass_not_outer_gap`).
* adding `c I` inside `h_g` adds `c N_out` outside, i.e. `c` times the number operator, not
  `c` times the identity: the vacuum moves by `0` and the one-particle sector by `c`.  Such a
  shift can manufacture a positive gap without changing the model's structure
  (`shift_sector_dependent`, `manufactured_gap`), which is why U0 forbids it.

The model here is the two-level inner space that separates the two notions with the least
structure possible: energies `−1` (ground, `P_g` one-dimensional) and `M − 1` (excited), so
the excitation mass is exactly `M > 0` while the bottom of the spectrum is `−1`
(`not_uniformly_positive`, `vacuum_not_bottom`).  That is what the guard has to be: the
implication *excitation mass ⇒ outer-vacuum gap* fails for a real Hamiltonian, not for a
syntactic `Prop` pair.

## Boundary

This module does not build the QYM inner operator, its ground projection or the Fock
Hamiltonian `dΓ(h_g)`; it reads off the two guard statements from the spectra, using the
number operator `N(v) = ‖v‖²` of a one-particle sector as the outer `N_out`.  Nothing here
asserts that a specific interacting model has a gap, in either sense.  The value is that the
*separation* U0 asks for is now a theorem about energies rather than prose: `excitation_mass`
fixes the spacing, `not_uniformly_positive` rules out the whole-space bound, and
`shift_sector_dependent` shows the shift is `c N_out`.
-/

namespace BookProof.OSReconstruction

/-! ## The two-level inner model -/

/-- Squared norm of a one-particle vector: the number operator `N_out` of the sector. -/
def guardNormSq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- Inner energy of a two-level Hamiltonian with ground energy `−1` and excited energy
`M − 1`: the excitation mass is `M`. -/
def guardEnergy (M : ℝ) (v : Fin 2 → ℝ) : ℝ := -(v 0) ^ 2 + (M - 1) * v 1 ^ 2

/-- The shift `h_g + c I` inside, read on the one-particle sector. -/
def guardShiftedEnergy (M c : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  guardEnergy M v + c * guardNormSq v

/-- The ground vector of the inner Hamiltonian. -/
def guardGround : Fin 2 → ℝ := ![1, 0]

/-- The first excited vector. -/
def guardExcited : Fin 2 → ℝ := ![0, 1]

@[simp] theorem guardNormSq_ground : guardNormSq guardGround = 1 := by
  simp [guardNormSq, guardGround]

@[simp] theorem guardNormSq_excited : guardNormSq guardExcited = 1 := by
  simp [guardNormSq, guardExcited]

@[simp] theorem guardEnergy_ground (M : ℝ) : guardEnergy M guardGround = -1 := by
  simp [guardEnergy, guardGround]

@[simp] theorem guardEnergy_excited (M : ℝ) : guardEnergy M guardExcited = M - 1 := by
  simp [guardEnergy, guardExcited]

/-! ## The excitation mass -/

/-- **The excitation mass is `M`.**  The spacing between the first excited state and the
ground is `(M − 1) − (−1) = M`, so `M > 0` is exactly the hypothesis a mass claim needs. -/
theorem excitation_mass (M : ℝ) :
    guardEnergy M guardExcited - guardEnergy M guardGround = M := by
  simp

/-- **Every normalized excited state lies above the ground.**  For `M > 0`, a *unit* vector
with no ground component (`v 0 = 0`) has energy strictly larger than the ground energy `−1`, so
`M` really is the spectral spacing on the unit sphere.  (Normalization matters: the energy is a
quadratic form, so an unnormalized excited vector can dive below any level.) -/
theorem ground_lt_excited (M : ℝ) (hM : 0 < M) (v : Fin 2 → ℝ) (h0 : v 0 = 0)
    (hnorm : guardNormSq v = 1) : -1 < guardEnergy M v := by
  have hsq : v 1 ^ 2 = 1 := by
    simpa [guardNormSq, h0] using hnorm
  have heq : guardEnergy M v = M - 1 := by
    simp [guardEnergy, h0, hsq]
  rw [heq]
  linarith

/-! ## What the excitation mass does not give -/

/-- **No uniform lower bound.**  However positive `M` is, the whole inner space is not
bounded below by any `δ > 0`: the ground vector has energy `−1`.  This is the failure of the
hypothesis the outer-vacuum gap needs. -/
theorem not_uniformly_positive (M : ℝ) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin 2 → ℝ, δ * guardNormSq v ≤ guardEnergy M v := by
  rintro ⟨δ, hδ, h⟩
  have hg := h guardGround
  rw [guardNormSq_ground, guardEnergy_ground] at hg
  linarith

/-- **A state below the vacuum.**  The ground vector has negative energy while the outer
vacuum sits at `0`, so the vacuum is not the bottom of the spectrum: no outer-vacuum gap. -/
theorem vacuum_not_bottom (M : ℝ) :
    ∃ v : Fin 2 → ℝ, guardNormSq v = 1 ∧ guardEnergy M v < 0 := by
  refine ⟨guardGround, guardNormSq_ground, ?_⟩
  rw [guardEnergy_ground]
  norm_num

/-- **The guard.**  A positive excitation mass coexists with a state below the vacuum: the
*spacing* `M > 0` and the *absence* of a positive whole-space lower bound hold for the same
inner Hamiltonian.  `C9`'s "do not interchange the inner excitation spacing and the absolute
outer-vacuum gap" is therefore a statement about spectra, not a bookkeeping convention. -/
theorem excitation_mass_not_outer_gap (M : ℝ) (hM : 0 < M) :
    0 < guardEnergy M guardExcited - guardEnergy M guardGround ∧
      ∃ v : Fin 2 → ℝ, guardNormSq v = 1 ∧ guardEnergy M v < 0 ∧
        ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 2 → ℝ, δ * guardNormSq w ≤ guardEnergy M w := by
  refine ⟨by rw [excitation_mass]; exact hM, guardGround, guardNormSq_ground, ?_, ?_⟩
  · rw [guardEnergy_ground]; norm_num
  · exact not_uniformly_positive M

/-- The converse direction, which *is* available: a positive whole-space lower bound puts
every state at or above the vacuum, so it rules out a state below it.  This is the hypothesis
`excitation_mass_not_outer_gap` shows is missing. -/
theorem positive_bottom_has_no_negative_state {M δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v : Fin 2 → ℝ, δ * guardNormSq v ≤ guardEnergy M v) :
    ¬ ∃ v : Fin 2 → ℝ, guardEnergy M v < 0 := by
  rintro ⟨v, hv⟩
  have hnv : 0 ≤ guardNormSq v := by
    simp only [guardNormSq]
    positivity
  have := h v
  nlinarith

/-! ## The shift `c I` is `c N_out`, not `c I` -/

@[simp] theorem guardShiftedEnergy_ground (M c : ℝ) :
    guardShiftedEnergy M c guardGround = -1 + c := by
  simp [guardShiftedEnergy, guardEnergy, guardNormSq, guardGround]

/-- **The vacuum does not move** under the shift: the zero-particle state has zero energy
for every `c`. -/
@[simp] theorem guardShiftedEnergy_vacuum (M c : ℝ) :
    guardShiftedEnergy M c (fun _ => 0) = 0 := by
  simp [guardShiftedEnergy, guardEnergy, guardNormSq]

/-- **The two sectors move differently.**  For `c ≠ 0` the ground/first-excited vector
changes energy while the vacuum does not, so the shift is not a normalization constant: it is
`c N_out`. -/
theorem shift_sector_dependent (M : ℝ) {c : ℝ} (hc : c ≠ 0) :
    guardShiftedEnergy M c guardGround ≠ guardEnergy M guardGround ∧
      guardShiftedEnergy M c (fun _ => 0) = guardEnergy M (fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · rw [guardShiftedEnergy_ground, guardEnergy_ground]
    intro hcontra
    exact hc (by linarith)
  · rw [guardShiftedEnergy_vacuum]
    simp [guardEnergy]

/-- **A gap can be manufactured by the shift.**  Choosing `c > 1` makes the one-particle
sector positive even though the unshifted inner Hamiltonian has a state at `−1`.  Since the
shift changes the operator — `shift_sector_dependent` — the resulting "gap" is not a property
of the model, which is exactly why U0 forbids using `c I` to supply it. -/
theorem manufactured_gap (M : ℝ) (hM : 0 < M) {c : ℝ} (hc : 1 < c) :
    0 < guardEnergy M guardExcited - guardEnergy M guardGround ∧
      0 < guardShiftedEnergy M c guardGround := by
  refine ⟨by rw [excitation_mass]; exact hM, ?_⟩
  rw [guardShiftedEnergy_ground]
  linarith

/-- **The manufactured gap is not bought by the excitation mass.**  For every `M > 0` the
unshifted bottom stays `−1`; only changing the operator moves it.  Stated as: the shifted
ground energy is `−1 + c` while the unshifted one is `−1`, uniformly in `M`. -/
theorem shift_is_the_only_mover (M c : ℝ) :
    guardShiftedEnergy M c guardGround - guardEnergy M guardGround = c := by
  rw [guardShiftedEnergy_ground, guardEnergy_ground]
  ring

end BookProof.OSReconstruction
