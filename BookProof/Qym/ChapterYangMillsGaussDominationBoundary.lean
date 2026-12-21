import BookProof.Qym.ChapterYangMillsIdxDBound

/-!
# The `HamControlsChargeOnCore` input is false on the `99`-coordinate jet core

`PLAN_LEAN_SPECIALIST_QYM_FLOW.md` (`Y4`) records `HamControlsChargeOnCore`:
`‖𝒢_d x‖ ≤ C (‖H x‖ + ‖x‖)` on the Gauss-polynomial core.  The module
`ChapterYangMillsIdxDBound` refutes the *per-monomial* bound `MonomialDomination`
with the family `x_N = X (idxD 0 0 1) ^ N`.  On that family only the single
monomial block at `idxD 0 0 1` acts: every other derivative kills `X i ^ N`.
Thus the charge norm equals that one block norm, and the same divergence refutes
`HamControlsChargeOnCore` itself for any non-abelian algebra with `f 0 1 2 = 1`.

This closes `Y4` negatively for the `99`-coordinate jet realization: no positive
graph-norm domination of the Gauss charge by `ymHamiltonian` exists there.  The
domain inclusion `dom H̄ ⊆ dom Ā` therefore cannot be obtained from
`clDom_charge_of_ham_estimate` on this model; a different regularity statement or
a different coordinate realization is required.  The continuum/OS boundary is
unchanged and no mass-gap claim is made.
-/

namespace BookProof.Qym.GaussDominationBoundary

open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.Qym.GaussHamiltonianDomain BookProof.Qym.GaussHamiltonianClosure
open BookProof.Qym.IdxDBound BookProof.BrstYmCommute BookProof.BookBrstYangMills

noncomputable section

/-- On the power family `X (idxD 0 0 1) ^ N`, the Gauss charge equals the single
mixed monomial block at `idxD 0 0 1`. -/
theorem gaussEndo_X_pow_eq_monomial (G : GaugeAlgebra 8) (N : ℕ) :
    ((gaussEndo G 2
        ((coreRepPoly 99).equiv
          ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N))
        : PolyCore) : L2d 99)
      = ((monomialBlock G 2 (idxD 0 0 1)
          ((coreRepPoly 99).equiv
            ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N))
          : PolyCore) : L2d 99) := by
  rw [gaussEndo_eq_sum_monomial G 2]
  refine Finset.sum_eq_single (idxD 0 0 1) (fun j _ hj => ?_) (fun h => ?_)
  · rw [monomialBlock_equiv_apply, pderiv_X_pow_of_ne hj N, mul_zero]
    have hzero : pgLp (0 : MvPolynomial (Fin 99) ℂ) = 0 := by
      simpa [pgMap_apply] using map_zero (pgMap (d := 99))
    exact hzero
  · exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 2500000 in
-- the `N`-indexed norm algebra and the `L²` coercions need a large budget
/-- **`HamControlsChargeOnCore` is false for every non-abelian `GaugeAlgebra 8`
with `f 0 1 2 = 1`.**  On `x_N = X (idxD 0 0 1) ^ N` the Hamiltonian stays
proportional to `‖x_N‖`, while the Gauss charge equals one monomial block and
grows like `N · √(2N − 1)`. -/
theorem not_hamControlsChargeOnCore (G : GaugeAlgebra 8) (hG : G.f 0 1 2 = 1)
    (C : ℝ) : ¬ HamControlsChargeOnCore G 2 C := by
  rintro ⟨hCpos, hC⟩
  have hvne : ymGaussVec G 2 (idxD 0 0 1) ≠ 0 := ymGaussVec_idxDOne_ne_zero G hG
  have hvpos : 0 < ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2 := by
    have h := norm_pgLp_pos hvne
    positivity
  have h1pos : 0 < ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := norm_pgLp_pos one_ne_zero
  set K : ℝ := hamConst G / ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ with hK
  set M : ℝ := (C * (K + 1)) ^ 2 * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ ^ 2 with hM
  have hkey : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2
        ≤ M * (2 * (N : ℝ) - 1) := by
    intro N hN
    set P : MvPolynomial (Fin 99) ℂ :=
      (MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N with hP
    have hxnorm : ‖(((coreRepPoly 99).equiv P : PolyCore) : L2d 99)‖ = ‖pgLp P‖ := by
      rw [CoreRep.coe_equiv]
    have hH : ‖ymHamiltonian (coreRepPoly 99) G.f ((coreRepPoly 99).equiv P)‖
        ≤ K * ‖pgLp P‖ := by
      have h := ham_pow G N
      rw [← hP] at h
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ h1pos]
      exact h
    have hdom : ‖((monomialBlock G 2 (idxD 0 0 1)
          ((coreRepPoly 99).equiv P) : PolyCore) : L2d 99)‖
        ≤ C * (‖ymHamiltonian (coreRepPoly 99) G.f ((coreRepPoly 99).equiv P)‖
          + ‖(((coreRepPoly 99).equiv P : PolyCore) : L2d 99)‖) := by
      rw [← gaussEndo_X_pow_eq_monomial G N, ← hP]
      exact hC ((coreRepPoly 99).equiv P)
    rw [hxnorm] at hdom
    have hstep1 : ‖((monomialBlock G 2 (idxD 0 0 1)
          ((coreRepPoly 99).equiv P) : PolyCore) : L2d 99)‖ ≤ C * (K + 1) * ‖pgLp P‖ := by
      nlinarith [hdom, hH, norm_nonneg (pgLp P), hCpos]
    have hlow := monoBlock_pow G N
    rw [← hP] at hlow
    have hstep2 : (N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
          ^ (N - 1))‖ * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖)
        ≤ C * (K + 1) * ‖pgLp P‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
      rw [← hlow]
      exact mul_le_mul_of_nonneg_right hstep1 (le_of_lt h1pos)
    have hrec : ‖pgLp P‖ ^ 2
        = (2 * (N : ℝ) - 1)
          * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2 := by
      have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * N := by omega
        push_cast [Nat.cast_sub h1]
        ring
      rw [hP, norm_pgLp_X_pow_sq, norm_pgLp_X_pow_sq,
        show 2 * (N - 1) = 2 * N - 2 from by omega,
        gaussMoment_two_mul N hN, hcast]
      ring
    have hsq : ((N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
            ^ (N - 1))‖ * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖)) ^ 2
        ≤ (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2
          * ((2 * (N : ℝ) - 1)
            * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2) := by
      have h2 : (C * (K + 1) * ‖pgLp P‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2
          = (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2 * ‖pgLp P‖ ^ 2 := by
        ring
      calc ((N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
              ^ (N - 1))‖ * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖)) ^ 2
          = (N : ℝ) ^ 2 * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
              ^ (N - 1))‖ ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2 := by ring
        _ ≤ (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2 * ‖pgLp P‖ ^ 2 := by
            rw [← h2]
            have h := pow_le_pow_left₀ (by positivity) hstep2 2
            nlinarith [h]
        _ = (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2
            * ((2 * (N : ℝ) - 1)
              * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
                  ^ (N - 1))‖ ^ 2) := by
            rw [hrec]
    have hapos : 0 < ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
        ^ (N - 1))‖ ^ 2 := by
      have h := norm_pgLp_pos (pow_ne_zero (N - 1) (MvPolynomial.X_ne_zero (idxD 0 0 1)))
      positivity
    have hmul : (N : ℝ) ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2
          * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2
        ≤ M * (2 * (N : ℝ) - 1)
          * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2 := by
      rw [hM]
      nlinarith [hsq]
    exact le_of_mul_le_mul_right hmul hapos
  obtain ⟨N, hgt, hN1⟩ := ((tendsto_sq_div_atTop.eventually
    (Filter.eventually_gt_atTop (M / ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2))).and
      (Filter.eventually_ge_atTop 1)).exists
  have h2N : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hlt : M * (2 * (N : ℝ) - 1)
      < (N : ℝ) ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2 :=
    (div_lt_div_iff₀ hvpos h2N).1 hgt
  have hle := hkey N hN1
  linarith

end

end BookProof.Qym.GaussDominationBoundary
