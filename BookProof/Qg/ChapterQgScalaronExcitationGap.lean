import Mathlib
import BookProof.Qg.ChapterScalaronEdge
import BookProof.Qg.ChapterQgHermiteFriedrichs
import BookProof.Sm.ChapterSmExistenceUniqueness

/-!
# Starobinsky Scalaron Bound-State Below Plateau & Confining Excitation Gap (`QG-3`)

This module proves two rigorous spectral results for the Einstein-frame Starobinsky scalaron
`V(φ) = K (1 - e^{-a φ})²` with plateau `K = M⁴ / (16 α)` and inverse length `a = √(2/3) / M`:

1. **`QG-3a` — `starobinsky_ground_lt_plateau`:**
   For `M > 0`, `α > 0` in the physical bound-state regime `8 e α < 3 M⁶`, the shifted Gaussian
   trial state `ψ_{σ,φ₀}(φ) = (σ/π)^{1/4} e^{-σ(φ-φ₀)²/2}` with `σ = a²/2` and `φ₀ = 3/(2a)`
   has exact Rayleigh quotient
   `E = a²/4 + K(1 - e⁻¹) = K - (K e⁻¹ - a²/4) < K`.
   Approximating `ψ_{σ,φ₀}` by smooth compactly supported cutoffs `χ_R(φ) = χ₀(φ/R)` produces a
   unit vector in `ccDomain ℝ` (and hence in the Friedrichs domain of the unmodified
   `ScalaronEdge.starobinskyEdgeHam M alpha`) with energy strictly below the continuum plateau
   `M⁴ / (16 α)`.
   * `starobinsky_ground_lt_plateau_benchmark`: concrete instantiation at `M = 1, α = 1/12`
     (where `8 e / 12 < 3` is discharged via `Real.exp_one_lt_d9`).
2. **`QG-3b` — `qgConfiningScalaron_exists_excited_form_gap`:**
   Adding any quadratic IR confinement `c φ²` (`c > 0`) to `scalaronW M alpha` on `L²(ℝ¹)` makes
   the Friedrichs resolvent compact via `isCompactOperator_formExt_of_quadOp_le`, yielding a
   nontrivial finite-dimensional ground eigenspace `E₀` and a strict discrete excitation gap
   `δ > 0` on `E₀⊥ ∩ dom(A)` via `compact_friedrichs_discrete_excitation_gap`.

## Honest boundary

The exact Morse bound-state condition is `√K / a > 1/2` (equivalently `α < 3 M⁶ / 8`); the
closed-form shifted Gaussian proves existence of a bound state below plateau under the slightly
stronger condition `8 e α < 3 M⁶` (satisfied by the benchmark `M = 1, α = 1/12`). For the pure
unconfined Starobinsky potential the spectrum above `K = M⁴ / (16 α)` is continuous; adding
`c φ²` (`c > 0`) produces the compact-resolvent discrete excitation gap in `QG-3b`.
-/

namespace BookProof.QgScalaronExcitationGap

open MeasureTheory Complex Real Filter Topology SchwartzMap
open BookProof.Starobinsky BookProof.ScalaronEdge BookProof.ScalaronEsa
open BookProof.WallEsaSemibounded BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.HermiteProductCore BookProof.HermiteRelative BookProof.HyperbolicQuadratic
open BookProof.YangMillsNonAbelianEsa
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical BookProof.SecondQuantizationFriedrichs BookProof.TensorCore
open BookProof.SmExistenceUniqueness
open scoped BigOperators InnerProductSpace ComplexOrder ENNReal

noncomputable section

/-! ## Part 1 — Exact shifted Gaussian integrals & `starobinsky_ground_lt_plateau` (`QG-3a`) -/

private theorem integral_exp_neg_mul_sq_shift {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2) = Real.sqrt (Real.pi / σ) := by
  rw [MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-σ * y ^ 2)) c]
  exact integral_gaussian σ

private theorem integrable_exp_neg_mul_sq_shift {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-σ * (x - c) ^ 2)) volume :=
  (integrable_exp_neg_mul_sq hσ).comp_sub_right c

private theorem integrable_exp_lin_gauss {σ : ℝ} (hσ : 0 < σ) (t c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-t * x) * Real.exp (-σ * (x - c) ^ 2)) volume := by
  have heq : (fun x : ℝ => Real.exp (-t * x) * Real.exp (-σ * (x - c) ^ 2)) =
      fun x : ℝ => Real.exp (-t * c + t ^ 2 / (4 * σ)) *
        Real.exp (-σ * (x - (c - t / (2 * σ))) ^ 2) := by
    funext x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hσ.ne']; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq_shift hσ _).const_mul _

private theorem integral_exp_lin_gauss {σ : ℝ} (hσ : 0 < σ) (t c : ℝ) :
    ∫ x : ℝ, Real.exp (-t * x) * Real.exp (-σ * (x - c) ^ 2) =
      Real.exp (-t * c + t ^ 2 / (4 * σ)) * Real.sqrt (Real.pi / σ) := by
  have heq : (fun x : ℝ => Real.exp (-t * x) * Real.exp (-σ * (x - c) ^ 2)) =
      fun x : ℝ => Real.exp (-t * c + t ^ 2 / (4 * σ)) *
        Real.exp (-σ * (x - (c - t / (2 * σ))) ^ 2) := by
    funext x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hσ.ne']; ring
  rw [heq, integral_const_mul, integral_exp_neg_mul_sq_shift hσ]

private theorem integrable_sq_mul_exp_neg_mul_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-σ * x ^ 2)) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(σ / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by linarith)
  refine (h1.const_mul (2 / σ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hbound : (σ / 2) * x ^ 2 ≤ Real.exp ((σ / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((σ / 2) * x ^ 2)]
  have hmul : x ^ 2 * Real.exp (-σ * x ^ 2) =
      (2 / σ) * ((σ / 2) * x ^ 2 * Real.exp (-(σ / 2) * x ^ 2)) *
        Real.exp (-(σ / 2) * x ^ 2) := by
    rw [show -σ * x ^ 2 = -(σ / 2) * x ^ 2 + -(σ / 2) * x ^ 2 by ring, Real.exp_add]
    field_simp [hσ.ne']
  rw [Real.norm_of_nonneg (by positivity), hmul]
  have hle1 : (σ / 2) * x ^ 2 * Real.exp (-(σ / 2) * x ^ 2) ≤ 1 := by
    calc (σ / 2) * x ^ 2 * Real.exp (-(σ / 2) * x ^ 2)
        ≤ Real.exp ((σ / 2) * x ^ 2) * Real.exp (-(σ / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc (2 / σ) * ((σ / 2) * x ^ 2 * Real.exp (-(σ / 2) * x ^ 2)) *
        Real.exp (-(σ / 2) * x ^ 2)
      ≤ (2 / σ) * 1 * Real.exp (-(σ / 2) * x ^ 2) := by
        gcongr
    _ = (2 / σ) * Real.exp (-(σ / 2) * x ^ 2) := by ring

private theorem integral_sq_mul_exp_neg_mul_sq {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, σ ^ 2 * x ^ 2 * Real.exp (-σ * x ^ 2) =
      (σ / 2) * Real.sqrt (Real.pi / σ) := by
  let F : ℝ → ℝ := fun x => -(σ / 2) * x * Real.exp (-σ * x ^ 2)
  let F' : ℝ → ℝ := fun x =>
    σ ^ 2 * x ^ 2 * Real.exp (-σ * x ^ 2) - (σ / 2) * Real.exp (-σ * x ^ 2)
  have hder : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => -(σ / 2) * y) (-(σ / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(σ / 2))
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-σ * y ^ 2))
        (-σ * (2 * x) * Real.exp (-σ * x ^ 2)) x := by
      have hp : HasDerivAt (fun y : ℝ => -σ * y ^ 2) (-σ * (2 * x)) x := by
        have := (hasDerivAt_pow 2 x).const_mul (-σ)
        simpa [pow_one] using this
      exact (hp.exp).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp [F']; ring)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => (1 : ℝ) / (x + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonpos (by
        have : 0 ≤ (σ / 2) * x * Real.exp (-σ * x ^ 2) := by positivity
        dsimp [F]; linarith)]
      have hquad : 1 + σ * x ^ 2 + (σ * x ^ 2) ^ 2 / 2 ≤ Real.exp (σ * x ^ 2) := by
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ σ * x ^ 2 by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpos_e : 0 < Real.exp (σ * x ^ 2) := Real.exp_pos _
      rw [show -(-(σ / 2) * x * Real.exp (-σ * x ^ 2)) =
          (σ / 2) * x / Real.exp (σ * x ^ 2) by
        rw [show -σ * x ^ 2 = -(σ * x ^ 2) by ring, Real.exp_neg]; ring]
      rw [div_le_div_iff₀ hpos_e (by linarith)]
      have hx1 : x + 1 ≤ 2 * x := by linarith
      have h1 : (σ / 2) * x * (x + 1) ≤ σ * x ^ 2 := by
        have hx0 : 0 ≤ (σ / 2) * x := by positivity
        calc (σ / 2) * x * (x + 1) ≤ (σ / 2) * x * (2 * x) :=
              mul_le_mul_of_nonneg_left hx1 hx0
          _ = σ * x ^ 2 := by ring
      nlinarith [sq_nonneg (σ * x ^ 2)]
    · exact tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hcomp : F = fun x => -F (-x) := by funext x; dsimp [F]; ring_nf
    rw [hcomp]
    simpa using (hF_top.comp tendsto_neg_atBot_atTop).neg
  have hF'_int : Integrable F' volume :=
    (((integrable_sq_mul_exp_neg_mul_sq hσ).const_mul (σ ^ 2)).sub
      ((integrable_exp_neg_mul_sq hσ).const_mul (σ / 2))).congr
      (Filter.Eventually.of_forall fun x => by dsimp [F']; ring)
  have h0 : ∫ x : ℝ, F' x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hder hF'_int hF_bot hF_top
    simpa using h
  have hsub := integral_sub
    ((integrable_sq_mul_exp_neg_mul_sq hσ).const_mul (σ ^ 2))
    ((integrable_exp_neg_mul_sq hσ).const_mul (σ / 2))
  have hF'_eq : ∫ x : ℝ, F' x =
      (∫ x : ℝ, σ ^ 2 * (x ^ 2 * Real.exp (-σ * x ^ 2))) -
      (∫ x : ℝ, (σ / 2) * Real.exp (-σ * x ^ 2)) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [F']; ring)).trans hsub
  rw [h0, integral_const_mul, integral_const_mul, integral_gaussian σ] at hF'_eq
  have hmul : ∫ x : ℝ, σ ^ 2 * x ^ 2 * Real.exp (-σ * x ^ 2) =
      σ ^ 2 * ∫ x : ℝ, x ^ 2 * Real.exp (-σ * x ^ 2) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hmul]; linarith

private theorem integrable_sq_mul_exp_neg_mul_sq_shift {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Integrable (fun x : ℝ => σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2)) volume :=
  (((integrable_sq_mul_exp_neg_mul_sq hσ).const_mul (σ ^ 2)).comp_sub_right c).congr
    (Filter.Eventually.of_forall fun _ => by ring)

private theorem integral_sq_mul_exp_neg_mul_sq_shift {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∫ x : ℝ, σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2) =
      (σ / 2) * Real.sqrt (Real.pi / σ) := by
  rw [MeasureTheory.integral_sub_right_eq_self
    (fun y : ℝ => σ ^ 2 * y ^ 2 * Real.exp (-σ * y ^ 2)) c]
  exact integral_sq_mul_exp_neg_mul_sq hσ

private theorem integrable_starobinsky_mul_gauss {M alpha σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (c : ℝ) :
    Integrable (fun x : ℝ =>
      scalV M alpha x * Real.exp (-σ * (x - c) ^ 2)) volume := by
  set K : ℝ := M ^ 4 / (16 * alpha)
  set a : ℝ := Real.sqrt (2 / 3) / M
  have hexp : ∀ x : ℝ, scalV M alpha x * Real.exp (-σ * (x - c) ^ 2) =
      K * (Real.exp (-σ * (x - c) ^ 2)
        - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))
        + (Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2))) := fun x => by
    unfold scalV starobinskyV
    have ha : -(Real.sqrt (2 / 3)) * x / M = -a * x := by dsimp [a]; field_simp
    rw [ha]
    have h2a : Real.exp (-a * x) ^ 2 = Real.exp (-(2 * a) * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [K]
    rw [← h2a]; ring
  have hfun : (fun x : ℝ => scalV M alpha x * Real.exp (-σ * (x - c) ^ 2)) =
      fun x : ℝ => K * (Real.exp (-σ * (x - c) ^ 2)
        - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))
        + (Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2))) := funext hexp
  rw [hfun]
  exact (((integrable_exp_neg_mul_sq_shift hσ c).sub
    ((integrable_exp_lin_gauss hσ a c).const_mul 2)).add
    (integrable_exp_lin_gauss hσ (2 * a) c)).const_mul K

private theorem integral_starobinsky_mul_gauss_exact {M alpha : ℝ} (hM : 0 < M) (halpha : 0 < alpha) :
    let K : ℝ := M ^ 4 / (16 * alpha)
    let a : ℝ := Real.sqrt (2 / 3) / M
    let σ : ℝ := a ^ 2 / 2
    let c : ℝ := 3 / (2 * a)
    ∫ x : ℝ, scalV M alpha x * Real.exp (-σ * (x - c) ^ 2) =
      K * (1 - Real.exp (-1)) * Real.sqrt (Real.pi / σ) := by
  intro K a σ c
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) hM
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hexp : (fun x : ℝ => scalV M alpha x * Real.exp (-σ * (x - c) ^ 2)) =
      fun x : ℝ => K * (Real.exp (-σ * (x - c) ^ 2)
        - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))
        + (Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2))) := by
    funext x
    unfold scalV starobinskyV
    have hax : -(Real.sqrt (2 / 3)) * x / M = -a * x := by dsimp [a]; field_simp
    rw [hax]
    have h2a : Real.exp (-a * x) ^ 2 = Real.exp (-(2 * a) * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [K]
    rw [← h2a]; ring
  rw [hexp, integral_const_mul]
  have hi0 : Integrable (fun x : ℝ => Real.exp (-σ * (x - c) ^ 2)) volume :=
    integrable_exp_neg_mul_sq_shift hσ c
  have hi1 : Integrable (fun x : ℝ => 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))) volume :=
    (integrable_exp_lin_gauss hσ a c).const_mul 2
  have hi2 : Integrable (fun x : ℝ => Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2)) volume :=
    integrable_exp_lin_gauss hσ (2 * a) c
  have hsum := integral_add (hi0.sub hi1) hi2
  have hsub := integral_sub hi0 hi1
  have hint_eq : ∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2)
        - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))
        + Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2) =
      (∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2))
        - 2 * (∫ x : ℝ, Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))
        + (∫ x : ℝ, Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2)) := by
    have h1 : (∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2)
          - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))
          + Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2)) =
        (∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2)
          - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2)))
        + ∫ x : ℝ, Real.exp (-(2 * a) * x) * Real.exp (-σ * (x - c) ^ 2) := hsum
    have h2 : (∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2)
          - 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2))) =
        (∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2))
        - ∫ x : ℝ, 2 * (Real.exp (-a * x) * Real.exp (-σ * (x - c) ^ 2)) := hsub
    rw [h1, h2, integral_const_mul]
  rw [hint_eq, integral_exp_neg_mul_sq_shift hσ c, integral_exp_lin_gauss hσ a c,
    integral_exp_lin_gauss hσ (2 * a) c]
  have he1 : -a * c + a ^ 2 / (4 * σ) = -1 := by dsimp [σ, c]; field_simp [ha.ne']; ring
  have he2 : -(2 * a) * c + (2 * a) ^ 2 / (4 * σ) = -1 := by
    dsimp [σ, c]; field_simp [ha.ne']; ring
  rw [he1, he2]
  ring

private def trialBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def trialCutoff (n : ℕ) (x : ℝ) : ℝ :=
  trialBump (x / ((n : ℝ) + 1))

private def trialFun (σ c : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(σ / 2) * (x - c) ^ 2)

private def trialDeriv (σ c : ℝ) (x : ℝ) : ℝ :=
  -σ * (x - c) * Real.exp (-(σ / 2) * (x - c) ^ 2)

private theorem hasDerivAt_trialFun (σ c x : ℝ) :
    HasDerivAt (trialFun σ c) (trialDeriv σ c x) x := by
  have hp : HasDerivAt (fun y : ℝ => -(σ / 2) * (y - c) ^ 2) (-σ * (x - c)) x := by
    have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hsq := hsub.pow 2
    exact (hsq.const_mul (-(σ / 2))).congr_deriv (by ring)
  exact (hp.exp).congr_deriv (by dsimp [trialDeriv]; ring)

private theorem trialBump_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, |deriv trialBump y| ≤ B := by
  have hcont : Continuous (deriv trialBump) :=
    (trialBump.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨y0, _, hy0⟩ := isCompact_Icc (a := (-2 : ℝ)) (b := 2) |>.exists_isMaxOn
    ⟨0, by norm_num⟩ (hcont.abs.continuousOn)
  refine ⟨|deriv trialBump y0|, abs_nonneg _, fun y => ?_⟩
  by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
  · exact hy0 hy
  · have hnot : y ∉ Metric.closedBall (0 : ℝ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact hy
    have hopen : IsOpen (Metric.closedBall (0 : ℝ) 2)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hev : (trialBump : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hnot] with z hz
      exact trialBump.zero_of_le_dist (by
        have : 2 < dist z 0 := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
        exact this.le)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact abs_nonneg _

private def trialCcSchwartz (σ c : ℝ) (n : ℕ) : ccSchwartz ℝ := by
  let g : ℝ → ℂ := fun x => ((trialCutoff n x * trialFun σ c x : ℝ) : ℂ)
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trialCutoff n) :=
      (trialBump.contDiff (n := ⊤)).comp (contDiff_id.div_const _)
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trialFun σ c) := by
      unfold trialFun
      exact ContDiff.exp (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
    exact Complex.ofRealCLM.contDiff.comp (h1.mul h2)
  have hcomp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1))) fun x hx => ?_
    by_contra hnot
    apply hx
    have hdist : 2 ≤ |x / ((n : ℝ) + 1)| := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
        le_div_iff₀ (by positivity)]
      rw [Set.mem_Icc, not_and_or] at hnot
      rcases hnot with hl | hr
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hz : trialCutoff n x = 0 := by
      refine trialBump.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero, abs_div]
      simpa only [abs_div] using hdist
    simp [g, hz]
  exact ⟨hcomp.toSchwartzMap hsmooth, by
    change HasCompactSupport (g : ℝ → ℂ); exact hcomp⟩

/-- **Starobinsky scalaron bound state strictly below the continuum plateau (`QG-3a`):**
for `M > 0`, `α > 0` with `8 e α < 3 M⁶`, the unmodified Starobinsky fiber Hamiltonian
`ScalaronEdge.starobinskyEdgeHam M alpha` possesses a unit vector `ψ ∈ ccDomain ℝ` whose
quadratic form is strictly less than the plateau `K = M⁴ / (16 α)`. -/
theorem starobinsky_ground_lt_plateau {M alpha : ℝ} (hM : 0 < M) (halpha : 0 < alpha)
    (hreg : 8 * Real.exp 1 * alpha < 3 * M ^ 6) :
    ∃ ψ : ccDomain ℝ, ‖(ψ : Lp ℂ 2 (volume : Measure ℝ))‖ = 1 ∧
      quadForm (starobinskyEdgeHam M alpha) ψ < M ^ 4 / (16 * alpha) := by
  set K : ℝ := M ^ 4 / (16 * alpha)
  set a : ℝ := Real.sqrt (2 / 3) / M
  set σ : ℝ := a ^ 2 / 2
  set c : ℝ := 3 / (2 * a)
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) hM
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hNpos : 0 < Real.sqrt (Real.pi / σ) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hσ)
  have hE_lt : a ^ 2 / 4 + K * (1 - Real.exp (-1)) < K := by
    have ha2 : a ^ 2 = (2 / 3) / M ^ 2 := by
      dsimp [a]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hKpos : 0 < K := by dsimp [K]; positivity
    have h1 : a ^ 2 / 4 < K * Real.exp (-1) := by
      rw [ha2, Real.exp_neg]
      dsimp [K]
      rw [show (2 / 3 : ℝ) / M ^ 2 / 4 = 1 / (6 * M ^ 2) by ring,
        show M ^ 4 / (16 * alpha) * (Real.exp 1)⁻¹ = M ^ 4 / (16 * alpha * Real.exp 1) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  obtain ⟨B, hBnn, hB⟩ := trialBump_deriv_bound
  -- Pointwise norm-squared, kinetic, and potential limits via dominated convergence
  have hlim_norm : Tendsto (fun n : ℕ =>
      ∫ x : ℝ, ‖(trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) x‖ ^ 2)
      atTop (𝓝 (Real.sqrt (Real.pi / σ))) := by
    have htarget : ∫ x : ℝ, Real.exp (-σ * (x - c) ^ 2) = Real.sqrt (Real.pi / σ) :=
      integral_exp_neg_mul_sq_shift hσ c
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ => Real.exp (-σ * (x - c) ^ 2))
      (fun n => ((trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)).continuous.norm.pow 2).aestronglyMeasurable)
      (integrable_exp_neg_mul_sq_shift hσ c)
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · have hval : ‖(trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) x‖ ^ 2 =
          (trialCutoff n x) ^ 2 * Real.exp (-σ * (x - c) ^ 2) := by
        change ‖((trialCutoff n x * trialFun σ c x : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        unfold trialFun; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [Real.norm_of_nonneg (sq_nonneg _), hval]
      have hsq1 : (trialCutoff n x) ^ 2 ≤ 1 := by
        dsimp [trialCutoff]
        have h1 : 0 ≤ trialBump (x / ((n : ℝ) + 1)) := trialBump.nonneg
        have h2 : trialBump (x / ((n : ℝ) + 1)) ≤ 1 := trialBump.le_one
        nlinarith
      nlinarith [Real.exp_pos (-σ * (x - c) ^ 2)]
    · have hval : ∀ n : ℕ, ‖(trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) x‖ ^ 2 =
          (trialCutoff n x) ^ 2 * Real.exp (-σ * (x - c) ^ 2) := fun n => by
        change ‖((trialCutoff n x * trialFun σ c x : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        unfold trialFun; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      simp_rw [hval]
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      have h1_lim : Tendsto (fun n : ℕ => (trialCutoff n x) ^ 2) atTop (𝓝 (1 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hdist : |x / ((n : ℝ) + 1)| ≤ 1 := by
          rw [abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
            div_le_one (by positivity)]
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h1 : trialCutoff n x = 1 :=
          trialBump.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
            exact hdist)
        simp [h1]
      have hlim' := h1_lim.mul_const (Real.exp (-σ * (x - c) ^ 2))
      rw [one_mul] at hlim'
      exact hlim'.congr (fun n => by rw [neg_mul]) |> fun h => by
        convert h using 2 <;> ring
  have hlim_pot : Tendsto (fun n : ℕ =>
      ∫ x : ℝ, scalV M alpha x * ‖(trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) x‖ ^ 2)
      atTop (𝓝 (K * (1 - Real.exp (-1)) * Real.sqrt (Real.pi / σ))) := by
    rw [← integral_starobinsky_mul_gauss_exact hM halpha]
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ => scalV M alpha x * Real.exp (-σ * (x - c) ^ 2))
      (fun n => ((scalV_smooth M alpha).continuous.mul
        ((trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)).continuous.norm.pow 2)).aestronglyMeasurable)
      (integrable_starobinsky_mul_gauss hM hσ c)
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · have h01 : (trialCutoff n x) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ trialCutoff n x := trialBump.nonneg
        have h2 : trialCutoff n x ≤ 1 := trialBump.le_one
        nlinarith
      have hval : ‖(trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) x‖ ^ 2 =
          (trialCutoff n x) ^ 2 * Real.exp (-σ * (x - c) ^ 2) := by
        change ‖((trialCutoff n x * trialFun σ c x : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        unfold trialFun; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [Real.norm_of_nonneg (mul_nonneg (scalV_nonneg M alpha halpha x) (sq_nonneg _)), hval]
      have hVnn := scalV_nonneg M alpha halpha x
      dsimp only
      nlinarith [mul_nonneg hVnn (Real.exp_pos (-σ * (x - c) ^ 2)).le]
    · have hval : ∀ n : ℕ, ‖(trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) x‖ ^ 2 =
          (trialCutoff n x) ^ 2 * Real.exp (-σ * (x - c) ^ 2) := fun n => by
        change ‖((trialCutoff n x * trialFun σ c x : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        unfold trialFun; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      simp_rw [hval]
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      have h1_lim : Tendsto (fun n : ℕ => (trialCutoff n x) ^ 2) atTop (𝓝 (1 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hdist : |x / ((n : ℝ) + 1)| ≤ 1 := by
          rw [abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
            div_le_one (by positivity)]
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h1 : trialCutoff n x = 1 :=
          trialBump.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
            exact hdist)
        simp [h1]
      have hlim' := (h1_lim.mul_const (Real.exp (-σ * (x - c) ^ 2))).const_mul (scalV M alpha x)
      rw [one_mul] at hlim'
      convert hlim' using 2 <;> simp [σ, c, a, neg_mul]
  have hlim_kin : Tendsto (fun n : ℕ =>
      ∫ x : ℝ, ‖deriv ((trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ ^ 2)
      atTop (𝓝 ((σ / 2) * Real.sqrt (Real.pi / σ))) := by
    rw [← integral_sq_mul_exp_neg_mul_sq_shift hσ c]
    have hdom_int : Integrable (fun x : ℝ =>
        2 * B ^ 2 * Real.exp (-σ * (x - c) ^ 2) +
          2 * (σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2))) volume :=
      ((integrable_exp_neg_mul_sq_shift hσ c).const_mul (2 * B ^ 2)).add
        ((integrable_sq_mul_exp_neg_mul_sq_shift hσ c).const_mul 2)
    have hderiv_eq : ∀ (n : ℕ) (x : ℝ),
        deriv ((trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
          (((deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) * trialFun σ c x +
            trialCutoff n x * trialDeriv σ c x : ℝ) : ℂ) := fun n x => by
      have hd1 : HasDerivAt (trialCutoff n)
          (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) x := by
        have hb : HasDerivAt (trialBump : ℝ → ℝ)
            (deriv trialBump (x / ((n : ℝ) + 1))) (x / ((n : ℝ) + 1)) :=
          ((trialBump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        have hl : HasDerivAt (fun y : ℝ => y / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) x :=
          (hasDerivAt_id x).div_const _
        exact (hb.comp x hl).congr_deriv (by ring)
      have hd2 := hasDerivAt_trialFun σ c x
      have hmul := (hd1.mul hd2).ofReal_comp
      exact hmul.deriv
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ => 2 * B ^ 2 * Real.exp (-σ * (x - c) ^ 2) +
        2 * (σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2)))
      (fun n => (((trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)).smooth 1).continuous_deriv le_rfl |>.norm.pow 2).aestronglyMeasurable)
      hdom_int
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [hderiv_eq n x, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hB1 : |deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)| ≤ B := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
        calc |deriv trialBump (x / ((n : ℝ) + 1))| / ((n : ℝ) + 1)
            ≤ B / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (hB _) (by positivity)
          _ ≤ B / 1 := div_le_div_of_nonneg_left hBnn zero_lt_one (by linarith)
          _ = B := div_one B
      have h01 : |trialCutoff n x| ≤ 1 := by
        dsimp [trialCutoff]
        rw [abs_of_nonneg (trialBump.nonneg)]; exact trialBump.le_one
      have ht1 : (trialFun σ c x) ^ 2 = Real.exp (-σ * (x - c) ^ 2) := by
        unfold trialFun; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have ht2 : (trialDeriv σ c x) ^ 2 = σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2) := by
        unfold trialDeriv; rw [mul_pow, mul_pow, show (-(σ) : ℝ) ^ 2 = σ ^ 2 by ring,
          ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hsq : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
        nlinarith [sq_nonneg (p - q)]
      calc (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1) * trialFun σ c x +
              trialCutoff n x * trialDeriv σ c x) ^ 2
          ≤ 2 * (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1) * trialFun σ c x) ^ 2 +
            2 * (trialCutoff n x * trialDeriv σ c x) ^ 2 := hsq _ _
        _ = 2 * (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) ^ 2 *
              (trialFun σ c x) ^ 2 +
            2 * (trialCutoff n x) ^ 2 * (trialDeriv σ c x) ^ 2 := by ring
        _ ≤ 2 * B ^ 2 * Real.exp (-σ * (x - c) ^ 2) +
            2 * 1 * (σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2)) := by
          rw [ht1, ht2]
          have hs1 : (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB1 2
          have hs2 : (trialCutoff n x) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (trialCutoff n x)]
          gcongr
        _ = _ := by ring
    · have hval : ∀ n : ℕ, ‖deriv ((trialCcSchwartz σ c n : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ ^ 2 =
          (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1) * trialFun σ c x +
            trialCutoff n x * trialDeriv σ c x) ^ 2 := fun n => by
        rw [hderiv_eq n x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hval]
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      have hterm : ∀ᶠ n : ℕ in atTop,
          (deriv trialBump (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1) * trialFun σ c x +
            trialCutoff n x * trialDeriv σ c x) ^ 2 =
          σ ^ 2 * (x - c) ^ 2 * Real.exp (-σ * (x - c) ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hlt : |x / ((n : ℝ) + 1)| < 1 := by
          rw [abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
            div_lt_one (by positivity)]
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h1 : trialCutoff n x = 1 :=
          trialBump.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hlt.le)
        have hev : (trialBump : ℝ → ℝ) =ᶠ[𝓝 (x / ((n : ℝ) + 1))] fun _ => 1 := by
          have hopen : IsOpen (Metric.ball (0 : ℝ) 1) := Metric.isOpen_ball
          filter_upwards [hopen.mem_nhds (by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hlt)] with z hz
          exact trialBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
        rw [hev.deriv_eq, deriv_const, zero_div, zero_mul, zero_add, h1, one_mul]
        unfold trialDeriv; rw [mul_pow, mul_pow, show (-(σ) : ℝ) ^ 2 = σ ^ 2 by ring,
          ← Real.exp_nat_mul]; congr 2; push_cast; ring
      exact tendsto_const_nhds.congr' (hterm.mono fun _ h => h.symm)
  have hlim_ray : Tendsto (fun n : ℕ =>
      quadForm (starobinskyEdgeHam M alpha) (ccEquiv ℝ (trialCcSchwartz σ c n)) /
        ‖((ccEquiv ℝ (trialCcSchwartz σ c n) : ccDomain ℝ) :
          Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2)
      atTop (𝓝 (a ^ 2 / 4 + K * (1 - Real.exp (-1)))) := by
    have hq_lim := hlim_kin.add hlim_pot
    have hdiv := hq_lim.div hlim_norm hNpos.ne'
    have hval : ((σ / 2) * Real.sqrt (Real.pi / σ) +
        K * (1 - Real.exp (-1)) * Real.sqrt (Real.pi / σ)) /
        Real.sqrt (Real.pi / σ) = a ^ 2 / 4 + K * (1 - Real.exp (-1)) := by
      dsimp [σ]; field_simp [hNpos.ne']; ring
    rw [hval] at hdiv
    refine hdiv.congr fun n => ?_
    rw [starobinskyEdge_quadForm_eq, ccEquiv_norm_sq]
    rfl
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      quadForm (starobinskyEdgeHam M alpha) (ccEquiv ℝ (trialCcSchwartz σ c n)) /
        ‖((ccEquiv ℝ (trialCcSchwartz σ c n) : ccDomain ℝ) :
          Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 < K :=
    hlim_ray.eventually (gt_mem_nhds hE_lt)
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      0 < ‖((ccEquiv ℝ (trialCcSchwartz σ c n) : ccDomain ℝ) :
        Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 := by
    refine (hlim_norm.eventually (lt_mem_nhds hNpos)).mono fun n hn => ?_
    rwa [ccEquiv_norm_sq]
  obtain ⟨n, hn_lt, hn_pos⟩ := (hev_lt.and hev_pos).exists
  let u : ccDomain ℝ := ccEquiv ℝ (trialCcSchwartz σ c n)
  have hu_norm_pos : 0 < ‖(u : Lp ℂ 2 (volume : Measure ℝ))‖ := by
    by_contra h0; push_neg at h0
    have hz : ‖(u : Lp ℂ 2 (volume : Measure ℝ))‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [hz, zero_pow two_ne_zero] at hn_pos
    exact lt_irrefl 0 hn_pos
  let ψ : ccDomain ℝ := ((‖(u : Lp ℂ 2 (volume : Measure ℝ))‖⁻¹ : ℝ) : ℂ) • u
  refine ⟨ψ, ?_, ?_⟩
  · change ‖((‖(u : Lp ℂ 2 (volume : Measure ℝ))‖⁻¹ : ℝ) : ℂ) •
      (u : Lp ℂ 2 (volume : Measure ℝ))‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm_pos.le),
      inv_mul_cancel₀ hu_norm_pos.ne']
  · have hq : quadForm (starobinskyEdgeHam M alpha) ψ =
        (‖(u : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2)⁻¹ *
          quadForm (starobinskyEdgeHam M alpha) u := by
      unfold quadForm
      change (inner ℂ (((‖(u : Lp ℂ 2 (volume : Measure ℝ))‖⁻¹ : ℝ) : ℂ) •
          (u : Lp ℂ 2 (volume : Measure ℝ)))
        (starobinskyEdgeHam M alpha
          (((‖(u : Lp ℂ 2 (volume : Measure ℝ))‖⁻¹ : ℝ) : ℂ) • u))).re = _
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1; field_simp [hu_norm_pos.ne']
    rw [hq, inv_mul_eq_div]
    exact hn_lt

/-- **Benchmark corollary at `M = 1, α = 1/12`:** `8 e (1/12) < 3`, so the unmodified
Starobinsky scalaron has a state strictly below its plateau `K = 3/4`. -/
theorem starobinsky_ground_lt_plateau_benchmark :
    ∃ ψ : ccDomain ℝ, ‖(ψ : Lp ℂ 2 (volume : Measure ℝ))‖ = 1 ∧
      quadForm (starobinskyEdgeHam 1 (1 / 12)) ψ < 3 / 4 := by
  have hreg : 8 * Real.exp 1 * (1 / 12) < 3 * (1 : ℝ) ^ 6 := by
    have he := Real.exp_one_lt_d9
    linarith
  have := starobinsky_ground_lt_plateau (M := 1) (alpha := 1 / 12)
    zero_lt_one (by norm_num) hreg
  convert this using 2
  norm_num

/-! ## Part 2 — Confining Starobinsky scalaron discrete excitation gap (`QG-3b`) -/

/-- Confining Starobinsky scalaron potential `V(φ) + c φ²` on `ℝ¹` (`c > 0`). -/
def confiningScalaronW (M alpha c : ℝ) (x : Vd 1) : ℝ :=
  scalaronW M alpha x + c * (x 0) ^ 2

theorem continuous_confiningScalaronW (M alpha c : ℝ) :
    Continuous (confiningScalaronW M alpha c) :=
  (continuous_scalaronW M alpha).add (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2))

theorem expBounded_confiningScalaronW (M alpha c : ℝ) (hM : 0 < M) :
    ExpBounded (confiningScalaronW M alpha c) := by
  obtain ⟨A, B, hB, hbd⟩ := expBounded_scalaronW M alpha hM
  have hA : 0 ≤ A := ExpBounded.nonneg_const hbd
  refine ⟨A + |c| * 4, B + 1, by linarith, fun x => ?_⟩
  have h1 := hbd x
  have hsq : |c| * (x 0) ^ 2 ≤ |c| * 4 * Real.exp (‖x‖) := by
    have hx : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have h2 : (x 0) ^ 2 ≤ 4 * Real.exp (‖x‖) := by
      have he := Real.sum_le_exp_of_nonneg (norm_nonneg x) 3
      simp [Finset.sum_range_succ, Nat.factorial] at he
      have hx2 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      linarith [norm_nonneg x, sq_nonneg ‖x‖]
    nlinarith [abs_nonneg c]
  have hmono : Real.exp (B * ‖x‖) ≤ Real.exp ((B + 1) * ‖x‖) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
  have hmono2 : Real.exp (‖x‖) ≤ Real.exp ((B + 1) * ‖x‖) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
  calc |confiningScalaronW M alpha c x|
      ≤ |scalaronW M alpha x| + |c * (x 0) ^ 2| := abs_add_le _ _
    _ = |scalaronW M alpha x| + |c| * (x 0) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x 0))]
    _ ≤ A * Real.exp (B * ‖x‖) + |c| * 4 * Real.exp (‖x‖) := add_le_add h1 hsq
    _ ≤ A * Real.exp ((B + 1) * ‖x‖) + |c| * 4 * Real.exp ((B + 1) * ‖x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hmono hA)
          (mul_le_mul_of_nonneg_left hmono2 (by positivity))
    _ = (A + |c| * 4) * Real.exp ((B + 1) * ‖x‖) := by ring

theorem confiningScalaronW_nonneg {M alpha c : ℝ} (halpha : 0 < alpha) (hc : 0 < c) (x : Vd 1) :
    0 ≤ confiningScalaronW M alpha c x :=
  add_nonneg (scalaronW_nonneg halpha x) (mul_nonneg hc.le (sq_nonneg _))

/-- Positive symmetric operator for the confining Starobinsky scalaron on `L2dSpace 1`. -/
def qgConfiningScalaronPosSymOp (M alpha c : ℝ) (hM : 0 < M) (halpha : 0 < alpha)
    (hc : 0 < c) : PosSymOp (L2dSpace 1).carrier where
  dom := polyGaussCore (d := 1)
  op := hamCore (confiningScalaronW M alpha c)
    (continuous_confiningScalaronW M alpha c) (expBounded_confiningScalaronW M alpha c hM)
  sym := hamCore_symmetricOn _ _ _
  pos := hamCore_quadForm_nonneg _ _ _ (confiningScalaronW_nonneg halpha hc)

theorem qgConfiningScalaronPosSymOp_dense (M alpha c : ℝ) (hM : 0 < M) (halpha : 0 < alpha)
    (hc : 0 < c) :
    Dense ((qgConfiningScalaronPosSymOp M alpha c hM halpha hc).dom : Set (L2dSpace 1).carrier) :=
  polyGaussCore_dense (d := 1)

set_option maxHeartbeats 800000 in
-- reason: `isDefEq` reduces `coreEquiv` and `hamCore` over `L2dSpace 1`.
/-- **Strict discrete excitation gap for the confining Starobinsky scalaron (`QG-3b`):**
for `M > 0`, `α > 0`, `c > 0`, the Friedrichs extension of `−∂_φ² + V(φ) + c φ²` on `L²(ℝ)`
has a compact resolvent, a nontrivial finite-dimensional ground eigenspace `E₀`, and a strict
discrete excitation gap `δ > 0` on `E₀⊥ ∩ dom(A)`. -/
theorem qgConfiningScalaron_exists_excited_form_gap {M alpha c : ℝ}
    (hM : 0 < M) (halpha : 0 < alpha) (hc : 0 < c) :
    let P := qgConfiningScalaronPosSymOp M alpha c hM halpha hc
    let R := friedrichsResolvent P
    let A := friedrichsUSA (Hs := L2dSpace 1) P
      (qgConfiningScalaronPosSymOp_dense M alpha c hM halpha hc)
    let μ0 := ‖R‖⁻¹ - 1
    let E0 : Submodule ℂ (L2d 1) :=
      LinearMap.ker (R.toLinearMap - ((‖R‖ : ℝ) : ℂ) • LinearMap.id)
    0 < ‖R‖ ∧ 0 ≤ μ0 ∧ Nontrivial E0 ∧ FiniteDimensional ℂ E0 ∧
      ∃ δ > 0, ∀ y : A.domain, y.val ∈ Submodule.orthogonal E0 →
        (μ0 + δ) * ‖y.val‖ ^ 2 ≤ quadForm A.op y := by
  let c0 : ℝ := min 1 (4 * c)
  have hc0 : 0 < c0 := lt_min zero_lt_one (by positivity)
  have hcomp : IsCompactOperator (formExt (qgConfiningScalaronPosSymOp M alpha c hM halpha hc)) := by
    refine isCompactOperator_formExt_of_quadOp_le
      (qgConfiningScalaronPosSymOp M alpha c hM halpha hc) rfl hc0 fun u => ?_
    set p := (NavierStokesFlow.DifferentialL2.coreEquiv (d := 1)).symm u
    have hu_ce : u = NavierStokesFlow.DifferentialL2.coreEquiv (d := 1) p :=
      ((NavierStokesFlow.DifferentialL2.coreEquiv (d := 1)).apply_symm_apply u).symm
    have hu : u = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext (by
      rw [hu_ce]; exact NavierStokesFlow.DifferentialL2.coreEquiv_coe p)
    have hqO : (inner ℂ (u : L2d 1) (quadOp (fun _ : Fin 1 => (1 : ℝ)) u)).re =
        ‖momL (0 : Fin 1) u‖ ^ 2 + ‖posL (0 : Fin 1) u‖ ^ 2 / 4 := by
      have h1 : quadOp (fun _ : Fin 1 => (1 : ℝ)) u = oscL (0 : Fin 1) u := by
        have hp1 : quadPoly (fun _ : Fin 1 => (1 : ℝ)) = oscPoly (0 : Fin 1) := by
          simp [quadPoly, oscPoly]
        unfold quadOp oscL
        rw [LinearMap.comp_apply, hp1]
        rfl
      rw [h1]
      exact re_inner_oscL_eq 0 u
    have hWc := continuous_confiningScalaronW M alpha c
    have hWb := expBounded_confiningScalaronW M alpha c hM
    have hqH : (inner ℂ (u : L2d 1)
          ((qgConfiningScalaronPosSymOp M alpha c hM halpha hc).op ⟨u.1, u.2⟩)).re =
        ‖pgLp (coreD 0 p)‖ ^ 2 +
          ∫ y : Vd 1, confiningScalaronW M alpha c y * ‖pgFun p y‖ ^ 2 := by
      have hpot : (inner ℂ (pgLp p) (potLp (confiningScalaronW M alpha c) hWc hWb p) : ℂ) =
          ((∫ y : Vd 1, confiningScalaronW M alpha c y * ‖pgFun p y‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_pgLp_potLp, ← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        have hy : (starRingEnd ℂ) (pgFun p y) *
              (((confiningScalaronW M alpha c y : ℝ) : ℂ) * pgFun p y) =
            ((confiningScalaronW M alpha c y : ℝ) : ℂ) *
              ((starRingEnd ℂ) (pgFun p y) * pgFun p y) := by ring
        change (starRingEnd ℂ) (pgFun p y) *
              (((confiningScalaronW M alpha c y : ℝ) : ℂ) * pgFun p y) =
            ((confiningScalaronW M alpha c y * ‖pgFun p y‖ ^ 2 : ℝ) : ℂ)
        rw [hy, conj_mul_self]; push_cast; ring
      have hquad : (inner ℂ (pgLp p)
            (hamCore (confiningScalaronW M alpha c) hWc hWb ⟨pgLp p, pgLp_mem_core p⟩)).re =
          ‖pgLp (coreD 0 p)‖ ^ 2 +
            ∫ y : Vd 1, confiningScalaronW M alpha c y * ‖pgFun p y‖ ^ 2 := by
        rw [hamCore_pgLp]
        change (inner ℂ (pgLp p)
            (pgLp (kinPoly p) + potLp (confiningScalaronW M alpha c) hWc hWb p)).re = _
        rw [inner_add_right, Complex.add_re, inner_pgLp_pgLp, re_gaussInt_kinPoly_self,
          Fin.sum_univ_one, hpot, Complex.ofReal_re]
      rw [hu]; exact hquad
    have hmom_eq : ‖momL (0 : Fin 1) u‖ = ‖pgLp (coreD 0 p)‖ := by
      have hmom_val : momL (0 : Fin 1) u =
          pgLp (NavierStokesFlow.DifferentialL2.momPoly (0 : Fin 1) p) := by
        rw [hu_ce]; exact NavierStokesFlow.DifferentialL2.coreOp_coe _ p
      have hmp : NavierStokesFlow.DifferentialL2.momPoly (0 : Fin 1) p =
          (-Complex.I) • coreD 0 p := by
        rw [NavierStokesFlow.DifferentialL2.momPoly_apply]
        unfold coreD; rw [MvPolynomial.smul_eq_C_mul]
      rw [hmom_val, hmp, NavierStokesFlow.DifferentialL2.pgLp_smul, norm_smul, norm_neg,
        Complex.norm_I, one_mul]
    have hpos_eq : ‖posL (0 : Fin 1) u‖ ^ 2 = ∫ y : Vd 1, (y 0) ^ 2 * ‖pgFun p y‖ ^ 2 := by
      have hpos_val : posL (0 : Fin 1) u =
          pgLp (NavierStokesFlow.DifferentialL2.mulXPoly (0 : Fin 1) p) := by
        rw [hu_ce]; exact NavierStokesFlow.DifferentialL2.coreOp_coe _ p
      rw [hpos_val, norm_sq_pgLp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp [pgFun, NavierStokesFlow.DifferentialL2.mulXPoly_apply, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hint_v : Integrable (fun y : Vd 1 => scalaronW M alpha y * ‖pgFun p y‖ ^ 2) volume :=
      integrable_potential_normSq (scalaronW M alpha) (continuous_scalaronW M alpha)
        (expBounded_scalaronW M alpha hM) p
    have hq_exp : ExpBounded (fun y : Vd 1 => (y 0) ^ 2) := by
      refine ⟨4, 1, by norm_num, fun x => ?_⟩
      have hx : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have he := Real.sum_le_exp_of_nonneg (norm_nonneg x) 3
      simp [Finset.sum_range_succ, Nat.factorial] at he
      have hx2 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      linarith [norm_nonneg x, sq_nonneg ‖x‖]
    have hint_q : Integrable (fun y : Vd 1 => c * (y 0) ^ 2 * ‖pgFun p y‖ ^ 2) volume :=
      ((integrable_potential_normSq (fun y : Vd 1 => (y 0) ^ 2)
        ((PiLp.continuous_apply 2 _ 0).pow 2) hq_exp p).const_mul c).congr
        (Filter.Eventually.of_forall fun y => by ring)
    have hpot_ge : c * ‖posL (0 : Fin 1) u‖ ^ 2 ≤
        ∫ y : Vd 1, confiningScalaronW M alpha c y * ‖pgFun p y‖ ^ 2 := by
      have hsplit : (fun y : Vd 1 => confiningScalaronW M alpha c y * ‖pgFun p y‖ ^ 2) =
          fun y : Vd 1 => scalaronW M alpha y * ‖pgFun p y‖ ^ 2 +
            c * (y 0) ^ 2 * ‖pgFun p y‖ ^ 2 := funext fun y => by
        unfold confiningScalaronW; ring
      rw [hsplit, integral_add hint_v hint_q, hpos_eq, ← integral_const_mul]
      have hVnn : 0 ≤ ∫ y : Vd 1, scalaronW M alpha y * ‖pgFun p y‖ ^ 2 :=
        integral_nonneg fun y => mul_nonneg (scalaronW_nonneg halpha y) (sq_nonneg _)
      have heq : (fun y : Vd 1 => c * ((y 0) ^ 2 * ‖pgFun p y‖ ^ 2)) =
          fun y : Vd 1 => c * (y 0) ^ 2 * ‖pgFun p y‖ ^ 2 := funext fun y => by ring
      rw [heq]; linarith
    have hc1 : c0 ≤ 1 := min_le_left _ _
    have hc2 : c0 ≤ 4 * c := min_le_right _ _
    rw [hqO, hmom_eq]
    refine le_trans ?_ hqH.ge
    nlinarith [sq_nonneg ‖pgLp (coreD 0 p)‖, sq_nonneg ‖posL (0 : Fin 1) u‖]
  haveI : Nontrivial (L2dSpace 1).carrier :=
    ⟨⟨HermiteProductBasis.hermiteMvBasis (d := 1) 0, 0, fun h => by
      have hn := (HermiteProductBasis.hermiteMvBasis (d := 1)).orthonormal.1 0
      simp [h] at hn⟩⟩
  obtain ⟨hRp, hμnn, hnt, hfin, _, hgap⟩ :=
    compact_friedrichs_discrete_excitation_gap (L2dSpace 1)
      (qgConfiningScalaronPosSymOp M alpha c hM halpha hc)
      (qgConfiningScalaronPosSymOp_dense M alpha c hM halpha hc) hcomp
  exact ⟨hRp, hμnn, hnt, hfin, hgap⟩

end

end BookProof.QgScalaronExcitationGap
