import Mathlib
import BookProof.ChapterSmHiggsVacuum

/-!
# Chapter ShiftedVacuumEquivalence — H6 Route A, finite-volume shift

`cftproof.md` H6 Route A shifts the field to a vacuum `φ = v + h` and requires that the
fluctuation `h` sees strictly positive radial curvature and zero Goldstone curvature at
`v`.  This module proves exactly that finite-volume algebraic input from the existing Higgs
lemmas: at a vacuum `v`, the potential is at its minimum, the radial second-order coefficient
is strictly positive (`μ²‖v‖² > 0`), and a transverse shift has no quadratic term.

The field redefinition at the level of the full Mehler/SIRK Hamiltonian and the infinite-volume
sector inequivalence are separate work.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace BookProof.ShiftedVacuumEquivalence

open BookProof.SmHiggsVacuum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in

/-- At a vacuum the radial curvature `μ²‖v‖²` is strictly positive when `μ² > 0` and `v ≠ 0`. -/
theorem radial_curvature_pos {lam mu2 : ℝ} {v : E} (hlam : 0 < lam) (hmu : 0 < mu2)
    (hv : lam * ‖v‖ ^ 2 = mu2) : 0 < mu2 * ‖v‖ ^ 2 := by
  have hvpos : 0 < ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  exact mul_pos hmu hvpos

omit [InnerProductSpace ℝ E] in
/-- The shifted vacuum is a minimum: `h = 0` is the ground of the fluctuation potential. -/
theorem shifted_vacuum_min {lam mu2 : ℝ} (hlam : 0 < lam) {v : E}
    (hv : lam * ‖v‖ ^ 2 = mu2) :
    higgsV lam mu2 v = -(mu2 ^ 2 / (4 * lam)) := by
  apply (higgsV_eq_min_iff hlam v).2
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  rw [eq_div_iff hlam0]
  simpa [mul_comm] using hv

/-- Along a Goldstone direction the fluctuation potential has no quadratic term. -/
theorem goldstone_no_quadratic {lam mu2 : ℝ} {v w : E} (hv : lam * ‖v‖ ^ 2 = mu2)
    (hperp : (inner ℝ v w : ℝ) = 0) (t : ℝ) :
    higgsV lam mu2 (v + t • w) = higgsV lam mu2 v +
      (lam / 4) * t ^ 4 * ‖w‖ ^ 4 := by
  exact higgs_goldstone hv hperp t

/-- The radial factor of `higgs_radial` is an exact square: `1 + t + t²/4 = (1 + t/2)²`. -/
theorem radial_factor_sq (t : ℝ) : 1 + t + t ^ 2 / 4 = (1 + t / 2) ^ 2 := by
  ring

/-- The radial factor is strictly positive except at `t = −2`, the location of the opposite
    vacuum on the radial line. -/
theorem radial_factor_pos_of_ne (t : ℝ) (ht : t ≠ -2) : 0 < 1 + t + t ^ 2 / 4 := by
  rw [radial_factor_sq]
  apply sq_pos_of_ne_zero
  intro h
  have : t = -2 := by linarith
  exact ht this

/-- The radial fluctuation around a vacuum never lowers the potential.  This is the finite-
    volume H6 input that makes the shifted fluctuation `h` sit at a minimum of its potential. -/
theorem higgs_radial_nonneg {lam mu2 : ℝ} {u : E} (hmu : 0 < mu2)
    (hu : lam * ‖u‖ ^ 2 = mu2) (t : ℝ) :
    0 ≤ higgsV lam mu2 ((1 + t) • u) - higgsV lam mu2 u := by
  rw [higgs_radial hu t]
  have hcoef : 0 ≤ mu2 * ‖u‖ ^ 2 := mul_nonneg hmu.le (sq_nonneg _)
  have ht : 0 ≤ 1 + t + t ^ 2 / 4 := by
    rw [radial_factor_sq]
    positivity
  nlinarith [mul_nonneg hcoef ht]

/-- Away from the original vacuum (`t = 0`) and the opposite one (`t = −2`), the radial
    fluctuation strictly raises the potential.  Together with `goldstone_no_quadratic` this
    separates the massive radial mode from the flat Goldstone directions. -/
theorem higgs_radial_pos {lam mu2 : ℝ} {u : E} (hmu : 0 < mu2)
    (hu : lam * ‖u‖ ^ 2 = mu2) (t : ℝ) (ht0 : t ≠ 0) (ht2 : t ≠ -2) :
    0 < higgsV lam mu2 ((1 + t) • u) - higgsV lam mu2 u := by
  rw [higgs_radial hu t]
  have hcoef : 0 < mu2 * ‖u‖ ^ 2 := mul_pos hmu (sq_pos_of_ne_zero (by
    intro hn
    have : mu2 = 0 := by
      rw [← hu, hn]
      ring
    linarith))
  have htpos : 0 < 1 + t + t ^ 2 / 4 := radial_factor_pos_of_ne t ht2
  have ht2pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  have hprod : 0 < (mu2 * ‖u‖ ^ 2) * t ^ 2 * (1 + t + t ^ 2 / 4) :=
    mul_pos (mul_pos hcoef ht2pos) htpos
  nlinarith [hprod]

end BookProof.ShiftedVacuumEquivalence
