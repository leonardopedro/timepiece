import BookProof.Toolbox.ChapterKvnKatoPoly
import BookProof.Ns.ChapterNsNonlinearFarisLavine

/-!
# Essential self-adjointness of the nonlinear NS comparison operator `N_NS`

The Faris–Lavine reduction `nsKoopman_esa_of_squareComparison_esa` carried the
essential self-adjointness of `N_NS = H_NS² + 1 + ‖u‖²` on the Gauss–polynomial
core as an explicit hypothesis.  The Leray energy identity makes
`E = 1 + ‖u‖²` a polynomial Lyapunov function for the exact nonlinear drift
`F = -νλu + B(u,u)`:

`F · ∇E = -2 ν Σ_i λ_i u_i²`, so `|F · ∇E| ≤ 2 ν Λ E`.

Applying `KvnKato.lyapunovComparison_esa_poly` with `G = F`, `E = P = 1 + ‖u‖²`
therefore proves `N_NS` essentially self-adjoint on the Gauss–polynomial core for
every finite-mode mainstream system, with the exact quadratic advection kept.

No `sorry` and no `axiom`.
-/

namespace BookProof.NsSquareComparisonEsa

open MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.FarisLavine
open BookProof.NsKoopman BookProof.NsNonlinearFarisLavine
open BookProof.KoopmanLyapunov BookProof.KvnKato

noncomputable section

variable {d : ℕ} (S : NsSystem d)

/-- `nsSquareComparison` is the Koopman–Lyapunov comparison operator for the NS drift
`F = drift S` and the Leray energy `E = 1 + ‖u‖²`. -/
theorem nsSquareComparison_eq_lyapunovComparison :
    nsSquareComparison S = lyapunovComparison (drift S) (energyPoly d) := rfl

/-- **The nonlinear NS comparison operator is essentially self-adjoint on the core.**
The Leray energy `1 + ‖u‖²` is a proper polynomial Lyapunov function for the exact
nonlinear drift, so the polynomial Kato/Faris–Lavine theorem applies directly. -/
theorem nsSquareComparison_esa :
    EssentiallySelfAdjointOn (polyGaussCore (d := d)) (nsSquareComparison S) := by
  rw [nsSquareComparison_eq_lyapunovComparison]
  have hG : ∀ i, RealCoeff (drift S i) := fun i => drift_realCoeff S i
  have hE : RealCoeff (energyPoly d) := energyPoly_realCoeff
  have hE1 : ∀ y : Vd d, 1 ≤ (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
      (energyPoly d)).re := by
    intro y
    rw [eval_energyPoly, Complex.ofReal_re]
    have hsum : 0 ≤ ∑ i, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hPn : ∀ y : Vd d, ‖y‖ ≤ (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
      (energyPoly d)).re := by
    intro y
    rw [eval_energyPoly, Complex.ofReal_re]
    set s : ℝ := ∑ i, (y i) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq : ‖y‖ ^ 2 ≤ (1 + s) ^ 2 := by
      rw [norm_sq_eq_sum, hs]
      nlinarith [hs0, sq_nonneg s]
    have hpos : 0 ≤ 1 + s := by linarith
    have hsqrt : Real.sqrt (‖y‖ ^ 2) ≤ Real.sqrt ((1 + s) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos] at hsqrt
  have hPf : ∃ c₀ : ℝ, ∀ y : Vd d,
      |(MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
          (∑ i, drift S i * pderiv i (energyPoly d))).re|
        ≤ c₀ * (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) (energyPoly d)).re := by
    let L : ℝ := ∑ i, S.lam i
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => S.lam_nonneg i
    refine ⟨2 * S.nu * L, fun y => ?_⟩
    have hre : (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (∑ i, drift S i * pderiv i (energyPoly d))).re
          = -2 * S.nu * ∑ i, S.lam i * (y i) ^ 2 := by
      rw [fluxPoly_eq, eval_fluxPoly, Complex.ofReal_re]
    rw [hre, eval_energyPoly, Complex.ofReal_re]
    have hsum0 : 0 ≤ ∑ i, S.lam i * (y i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (S.lam_nonneg i) (sq_nonneg _)
    have hsq0 : 0 ≤ ∑ i, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hle : ∑ i, S.lam i * (y i) ^ 2 ≤ L * (1 + ∑ i, (y i) ^ 2) := by
      have h1 : ∑ i, S.lam i * (y i) ^ 2 ≤ ∑ i, L * (y i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => S.lam_nonneg j) (Finset.mem_univ i))
          (sq_nonneg _)
      have h2 : ∑ i, L * (y i) ^ 2 = L * ∑ i, (y i) ^ 2 := by rw [Finset.mul_sum]
      nlinarith [hL0, hsq0]
    have hneg : -2 * S.nu * (∑ i, S.lam i * (y i) ^ 2) ≤ 0 := by
      nlinarith [S.nu_nonneg, hsum0]
    rw [abs_of_nonpos hneg]
    have h2nu : 0 ≤ 2 * S.nu := by linarith [S.nu_nonneg]
    have hprod : (2 * S.nu) * (∑ i, S.lam i * (y i) ^ 2)
        ≤ (2 * S.nu) * (L * (1 + ∑ i, (y i) ^ 2)) :=
      mul_le_mul_of_nonneg_left hle h2nu
    nlinarith
  obtain ⟨c₀, hPf⟩ := hPf
  exact lyapunovComparison_esa_poly (drift S) hG hE hE1 (P := energyPoly d) hPn
    (c₀ := c₀) hPf

/-- **Unconditional ESA of the nonlinear NS Koopman generator on the Gauss–polynomial
core**, by the Faris–Lavine reduction. -/
theorem nsKoopman_esa :
    EssentiallySelfAdjointOn (polyGaussCore (d := d)) (nsKoopmanOp S) :=
  nsKoopman_esa_of_squareComparison_esa S (nsSquareComparison_esa S)

end

end BookProof.NsSquareComparisonEsa
