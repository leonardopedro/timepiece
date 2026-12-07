import BookProof.Ultrafinitism.ChapterMehlerFeasibility

/-!
# Chapter GegenbauerCCR — López–Temme Gegenbauer → Hermite Limit & Constant-in-`M` CCR

Using the finite asymptotic Hermite representation of López and Temme (1999, *Approximations of
Orthogonal Polynomials in Terms of Hermite Polynomials*, eqs. (1.1)–(1.4) and (3.2)–(3.11)),
rescaled Gegenbauer polynomials converge rationally at rate `O(1 / γ)` to physicists' Hermite
polynomials, while hyperspherical moments and Jacobi ladder weights converge at `O(1 / λ)`
independently of any degree cutoff `M`.

Passing directly to the discrete Hermite basis on `Fin (M + 1) → ℚ` weighted by `gaussDot`
(`n!`-weighted inner product) eliminates the bulk `-(2 / M) N̂` CCR deformation:

* `lopez_temme_gegenbauer_to_hermite_rate` — quantitative rational López–Temme convergence
  `|G_n^(γ)(x) - H_n(x)| ≤ E_n (1 + |x|)ⁿ / γ` over `ℚ` (zero `Real.sqrt`).
* `lopezCoeff_degree_bound`, `lopezCoeff_degree_bound_zero` — exact recurrence & `O(γ^⌊k/3⌋)`
  (and `O(γ^⌊k/4⌋)` at `x = 0`) coefficient growth bounds from López–Temme eqs. (3.5)–(3.11).
* `gegenbauerMoment_convergence_bound`, `gegenbauerLadderSq_convergence_bound`,
  `gegenbauerRescaledQ_mul_eq_ladder`, `probHermiteQ_mul_eq_cre_add_ann`,
  `gegenbauerCommDiag_trace_zero`, `gegenbauerCommDiag_sub_one_bound` — `O(1 / λ)`
  convergence of hyperspherical moments, Jacobi ladder weights, and the finite-sphere
  Gegenbauer commutator `[a_{λ,M}, a_{λ,M}†]` to the Hermite creation/annihilation sum
  `x · He_{n+1} = He_{n+2} + (n + 1) He_n`.
* `hermCreOp_hermAnnOp_eq_numOp`, `constant_ccr_interior`, `constant_ccr_full`,
  `trace_constant_ccr_eq_zero`, `constant_ccr_horizon_invariant` — exact **`a_M† a_M = N̂`**
  and **constant-in-`M` interior CCR** (`[a_M, a_M†] v k = v k` for all `k < M`), with global
  zero trace `[a_M, a_M†] = I - (M + 1) Π_M` and horizon invariance under `embedHorizon`.
* `constant_ccr_ceiling_mehler_suppressed` — the sole ceiling projector `Π_M` at grade `M` is
  Mehler-damped by `(1 - β)^M ≤ 1 / (1 + M β)`.
* `tentGegenbauerCommDiag_trace_zero`, `tentGegenbauerCommDiag_tendsto_pm_one`,
  `tentPoly_eq_probHermiteQ`, `tentCreOp_tentAnnOp_physical`, `tentCreOp_tentAnnOp_mirror`,
  `tent_ccr_full`, `tent_ccr_involution`, `trace_tent_ccr_eq_zero`,
  `tentCreOp_norm_sq_le`, `tentAnnOp_norm_sq_le`, `tent_mirror_mehler_suppressed` —
  the `2M`-dimensional **mirrored-tent** Gegenbauer–Hermite ladder where `[a_M, a_M†]` equals
  `+1` on the physical sector `0 ≤ k < M` and `-1` on the mirror closure sector
  `M ≤ k < 2M`, with global trace `0`, bounded operator norm `‖a_M‖_op^2 ≤ M`, exact
  `probHermiteQ` match for `k ≤ M`, and `(1 + M β)^{-1}` Mehler suppression of all mirror
  modes `k ≥ M`.
* `tentEmbedHorizon`, `tentDot_tentEmbedHorizon`, `tentAnnOp_tentEmbedHorizon`,
  `tentCreOp_tentEmbedHorizon`, `tentNumOp_tentEmbedHorizon`, `tentPosOp_tentEmbedHorizon`,
  `tentWordApply_tentEmbedHorizon` — the `2M`-tent physical-sector horizon embedding
  (`k < M₁` into `Fin (2 * M₂)`, `M₁ ≤ M₂`), an exact `tentDot` isometry on physical
  support, and the cleared-word intertwiner for arbitrary mixed tent words.
-/

namespace BookProof.Ultrafinitism.ChapterGegenbauerCCR

open scoped BigOperators
open BookProof.Ultrafinitism.ChapterMehlerFeasibility

/-! ## 1. Pure-`ℚ` Hermite and Rescaled Gegenbauer Polynomials (López–Temme eqs. (1.1)–(1.4)) -/

/-- Physicists' Hermite polynomials `H_n(x)` over `ℚ` (López–Temme eq. (1.1)). -/
def physHermiteQ : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * physHermiteQ (n + 1) x - 2 * ((n + 1 : ℕ) : ℚ) * physHermiteQ n x

@[simp] theorem physHermiteQ_zero (x : ℚ) : physHermiteQ 0 x = 1 := rfl
@[simp] theorem physHermiteQ_one (x : ℚ) : physHermiteQ 1 x = 2 * x := rfl

theorem physHermiteQ_two (x : ℚ) : physHermiteQ 2 x = 4 * x ^ 2 - 2 := by
  simp [physHermiteQ]
  ring

/-- Probabilists' Hermite polynomials `He_n(x)` over `ℚ`. -/
def probHermiteQ : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * probHermiteQ (n + 1) x - ((n + 1 : ℕ) : ℚ) * probHermiteQ n x

@[simp] theorem probHermiteQ_zero (x : ℚ) : probHermiteQ 0 x = 1 := rfl
@[simp] theorem probHermiteQ_one (x : ℚ) : probHermiteQ 1 x = x := rfl

/-- Unrescaled Gegenbauer polynomials `C_n^{(γ)}(x)` over `ℚ` via the 3-term recurrence. -/
def gegenbauerQ : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | 1, γ, x => 2 * γ * x
  | n + 2, γ, x =>
      (2 * x * (((n + 1 : ℕ) : ℚ) + γ) * gegenbauerQ (n + 1) γ x -
        ((n : ℚ) + 2 * γ) * gegenbauerQ n γ x) / ((n + 2 : ℕ) : ℚ)

@[simp] theorem gegenbauerQ_zero (γ x : ℚ) : gegenbauerQ 0 γ x = 1 := rfl
@[simp] theorem gegenbauerQ_one (γ x : ℚ) : gegenbauerQ 1 γ x = 2 * γ * x := rfl

/-- López–Temme eq. (3.2): `C_2^{(γ)}(x) = 2 γ (γ + 1) x² - γ`. -/
theorem gegenbauerQ_two (γ x : ℚ) :
    gegenbauerQ 2 γ x = 2 * γ * (γ + 1) * x ^ 2 - γ := by
  rw [gegenbauerQ]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, gegenbauerQ_one,
    gegenbauerQ_zero]
  ring

/-- Square-root-free rescaled Gegenbauer polynomial `G_n^{(γ)}(x) = n! γ^{-n/2} C_n^{(γ)}(x/√γ)`
defined purely over `ℚ` by the transformed three-term recurrence. -/
def gegenbauerRescaledQ : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | 1, _, x => 2 * x
  | n + 2, γ, x =>
      2 * x * (1 + ((n + 1 : ℕ) : ℚ) / γ) * gegenbauerRescaledQ (n + 1) γ x -
        2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * γ)) * gegenbauerRescaledQ n γ x

@[simp] theorem gegenbauerRescaledQ_zero (γ x : ℚ) : gegenbauerRescaledQ 0 γ x = 1 := rfl
@[simp] theorem gegenbauerRescaledQ_one (γ x : ℚ) : gegenbauerRescaledQ 1 γ x = 2 * x := rfl

/-- Exact algebraic bridge `sⁿ G_n^{(s²)}(x) = n! C_n^{(s²)}(x / s)` over `ℚ` (zero `sqrt`). -/
theorem gegenbauerRescaledQ_eq_factorial_mul (n : ℕ) {s : ℚ} (hs : s ≠ 0) (x : ℚ) :
    s ^ n * gegenbauerRescaledQ n (s ^ 2) x =
      (n.factorial : ℚ) * gegenbauerQ n (s ^ 2) (x / s) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [gegenbauerRescaledQ, gegenbauerQ]
      field_simp [hs]
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
      have hfac2 : ((Nat.factorial (n + 2) : ℕ) : ℚ) =
          ((n + 2 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hfac1 : ((Nat.factorial (n + 1) : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [gegenbauerRescaledQ, gegenbauerQ]
      have hdiv : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      calc s ^ (n + 2) *
            (2 * x * (1 + ((n + 1 : ℕ) : ℚ) / s ^ 2) * gegenbauerRescaledQ (n + 1) (s ^ 2) x -
              2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * s ^ 2)) *
                gegenbauerRescaledQ n (s ^ 2) x)
          = 2 * (x / s) * (((n + 1 : ℕ) : ℚ) + s ^ 2) *
              (s ^ (n + 1) * gegenbauerRescaledQ (n + 1) (s ^ 2) x) -
            ((n + 1 : ℕ) : ℚ) * ((n : ℚ) + 2 * s ^ 2) *
              (s ^ n * gegenbauerRescaledQ n (s ^ 2) x) := by
            rw [pow_succ, pow_succ]
            field_simp [hs, hs2]
            ring
        _ = 2 * (x / s) * (((n + 1 : ℕ) : ℚ) + s ^ 2) *
              ((Nat.factorial (n + 1) : ℕ) * gegenbauerQ (n + 1) (s ^ 2) (x / s)) -
            ((n + 1 : ℕ) : ℚ) * ((n : ℚ) + 2 * s ^ 2) *
              ((Nat.factorial n : ℕ) * gegenbauerQ n (s ^ 2) (x / s)) := by
            rw [ih1, ih0]
        _ = ((Nat.factorial (n + 2) : ℕ) : ℚ) *
              ((2 * (x / s) * (((n + 1 : ℕ) : ℚ) + s ^ 2) *
                  gegenbauerQ (n + 1) (s ^ 2) (x / s) -
                ((n : ℚ) + 2 * s ^ 2) * gegenbauerQ n (s ^ 2) (x / s)) /
              ((n + 2 : ℕ) : ℚ)) := by
            rw [hfac2, hfac1]
            field_simp [hdiv]

/-- Explicit quadratic difference `G_2^{(γ)}(x) - H_2(x) = 4 x² / γ`. -/
theorem gegenbauerRescaledQ_two_sub_physHermite {γ : ℚ} (hγ : γ ≠ 0) (x : ℚ) :
    gegenbauerRescaledQ 2 γ x - physHermiteQ 2 x = 4 * x ^ 2 / γ := by
  rw [gegenbauerRescaledQ, physHermiteQ_two]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, gegenbauerRescaledQ_one,
    gegenbauerRescaledQ_zero]
  field_simp [hγ]
  ring

/-- Uniform-in-`γ` rational polynomial envelope `|G_n^{(γ)}(x)| ≤ B_n (1 + |x|)ⁿ` for `1 ≤ γ`. -/
theorem gegenbauerRescaledQ_bound (n : ℕ) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ γ x : ℚ, 1 ≤ γ → |gegenbauerRescaledQ n γ x| ≤ B * (1 + |x|) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · refine ⟨1, zero_le_one, fun γ x _ => by simp⟩
    · refine ⟨2, by norm_num, fun γ x _ => ?_⟩
      simp [gegenbauerRescaledQ, abs_mul]
    · obtain ⟨B₁, hB1, ih1⟩ := ih (n + 1) (by omega)
      obtain ⟨B₀, hB0, ih0⟩ := ih n (by omega)
      let c1 : ℚ := 2 * (1 + ((n + 1 : ℕ) : ℚ))
      let c0 : ℚ := 2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / 2)
      refine ⟨c1 * B₁ + c0 * B₀, by positivity, fun γ x hγ => ?_⟩
      have hγpos : 0 < γ := by linarith
      have hx1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      have hpow0 : (1 + |x|) ^ n ≤ (1 + |x|) ^ (n + 2) :=
        pow_le_pow_right₀ hx1 (by omega)
      have hpow1 : 0 ≤ (1 + |x|) ^ (n + 1) := by positivity
      have hfac1 : |1 + ((n + 1 : ℕ) : ℚ) / γ| ≤ 1 + ((n + 1 : ℕ) : ℚ) := by
        have hpos : 0 ≤ 1 + ((n + 1 : ℕ) : ℚ) / γ := by positivity
        have hdiv : ((n + 1 : ℕ) : ℚ) / γ ≤ ((n + 1 : ℕ) : ℚ) :=
          div_le_self (by positivity) hγ
        rw [abs_of_nonneg hpos]
        linarith
      have hfac0 : |1 + (n : ℚ) / (2 * γ)| ≤ 1 + (n : ℚ) / 2 := by
        have hpos : 0 ≤ 1 + (n : ℚ) / (2 * γ) := by positivity
        have hdiv : (n : ℚ) / (2 * γ) ≤ (n : ℚ) / 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        rw [abs_of_nonneg hpos]
        linarith
      rw [gegenbauerRescaledQ]
      have htri := abs_sub (2 * x * (1 + ((n + 1 : ℕ) : ℚ) / γ) * gegenbauerRescaledQ (n + 1) γ x)
        (2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * γ)) * gegenbauerRescaledQ n γ x)
      have h1 : |2 * x * (1 + ((n + 1 : ℕ) : ℚ) / γ) * gegenbauerRescaledQ (n + 1) γ x| ≤
          c1 * B₁ * (1 + |x|) ^ (n + 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        have hb1 := ih1 γ x hγ
        have hax : |x| ≤ 1 + |x| := by linarith
        have hmul1 : 2 * |x| * |1 + ((n + 1 : ℕ) : ℚ) / γ| ≤ c1 * (1 + |x|) := by
          dsimp [c1]
          nlinarith [abs_nonneg x]
        calc (2 * |x| * |1 + ((n + 1 : ℕ) : ℚ) / γ|) * |gegenbauerRescaledQ (n + 1) γ x|
            ≤ (c1 * (1 + |x|)) * (B₁ * (1 + |x|) ^ (n + 1)) :=
              mul_le_mul hmul1 hb1 (abs_nonneg _) (by positivity)
          _ = c1 * B₁ * (1 + |x|) ^ (n + 2) := by rw [pow_succ']; ring
      have h0 : |2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * γ)) *
          gegenbauerRescaledQ n γ x| ≤ c0 * B₀ * (1 + |x|) ^ (n + 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((n + 1 : ℕ) : ℚ))]
        have hb0 := ih0 γ x hγ
        have hmul0 : 2 * ((n + 1 : ℕ) : ℚ) * |1 + (n : ℚ) / (2 * γ)| ≤ c0 := by
          dsimp [c0]
          nlinarith [show (0 : ℚ) ≤ 2 * ((n + 1 : ℕ) : ℚ) by positivity]
        calc (2 * ((n + 1 : ℕ) : ℚ) * |1 + (n : ℚ) / (2 * γ)|) * |gegenbauerRescaledQ n γ x|
            ≤ c0 * (B₀ * (1 + |x|) ^ n) :=
              mul_le_mul hmul0 hb0 (abs_nonneg _) (by positivity)
          _ ≤ c0 * (B₀ * (1 + |x|) ^ (n + 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow0 hB0) (by positivity)
          _ = c0 * B₀ * (1 + |x|) ^ (n + 2) := by ring
      calc |2 * x * (1 + ((n + 1 : ℕ) : ℚ) / γ) * gegenbauerRescaledQ (n + 1) γ x -
              2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * γ)) * gegenbauerRescaledQ n γ x|
          ≤ |2 * x * (1 + ((n + 1 : ℕ) : ℚ) / γ) * gegenbauerRescaledQ (n + 1) γ x| +
            |2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * γ)) * gegenbauerRescaledQ n γ x| :=
            htri
        _ ≤ c1 * B₁ * (1 + |x|) ^ (n + 2) + c0 * B₀ * (1 + |x|) ^ (n + 2) :=
            add_le_add h1 h0
        _ = (c1 * B₁ + c0 * B₀) * (1 + |x|) ^ (n + 2) := by ring

/-- **Quantitative López–Temme Gegenbauer → Hermite theorem over `ℚ`:** for every degree `n`,
`|G_n^{(γ)}(x) - H_n(x)| ≤ E_n (1 + |x|)ⁿ / γ` uniformly for all `1 ≤ γ` and `x : ℚ`. -/
theorem lopez_temme_gegenbauer_to_hermite_rate (n : ℕ) :
    ∃ E : ℚ, 0 ≤ E ∧
      ∀ γ x : ℚ, 1 ≤ γ →
        |gegenbauerRescaledQ n γ x - physHermiteQ n x| ≤ E * (1 + |x|) ^ n / γ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · refine ⟨0, le_rfl, fun γ x _ => by simp⟩
    · refine ⟨0, le_rfl, fun γ x _ => by simp⟩
    · obtain ⟨E₁, hE1, ih1⟩ := ih (n + 1) (by omega)
      obtain ⟨E₀, hE0, ih0⟩ := ih n (by omega)
      obtain ⟨B₁, hB1, hb1⟩ := gegenbauerRescaledQ_bound (n + 1)
      obtain ⟨B₀, hB0, hb0⟩ := gegenbauerRescaledQ_bound n
      let n1 : ℚ := ((n + 1 : ℕ) : ℚ)
      refine ⟨2 * E₁ + 2 * n1 * B₁ + 2 * n1 * E₀ + n1 * (n : ℚ) * B₀, by positivity,
        fun γ x hγ => ?_⟩
      have hγpos : 0 < γ := by linarith
      have hx1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      have hpow0 : (1 + |x|) ^ n ≤ (1 + |x|) ^ (n + 2) := pow_le_pow_right₀ hx1 (by omega)
      have hdiff_eq : gegenbauerRescaledQ (n + 2) γ x - physHermiteQ (n + 2) x =
          2 * x * (gegenbauerRescaledQ (n + 1) γ x - physHermiteQ (n + 1) x) +
          (2 * n1 / γ) * x * gegenbauerRescaledQ (n + 1) γ x -
          2 * n1 * (gegenbauerRescaledQ n γ x - physHermiteQ n x) -
          (n1 * (n : ℚ) / γ) * gegenbauerRescaledQ n γ x := by
        rw [gegenbauerRescaledQ, physHermiteQ]
        dsimp [n1]
        ring
      have hterm1 : |2 * x * (gegenbauerRescaledQ (n + 1) γ x - physHermiteQ (n + 1) x)| ≤
          2 * E₁ * (1 + |x|) ^ (n + 2) / γ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        have he1 := ih1 γ x hγ
        have hax : |x| ≤ 1 + |x| := by linarith
        calc 2 * |x| * |gegenbauerRescaledQ (n + 1) γ x - physHermiteQ (n + 1) x|
            ≤ (2 * (1 + |x|)) * (E₁ * (1 + |x|) ^ (n + 1) / γ) :=
              mul_le_mul (by linarith) he1 (abs_nonneg _) (by positivity)
          _ = 2 * E₁ * (1 + |x|) ^ (n + 2) / γ := by rw [pow_succ']; ring
      have hterm2 : |(2 * n1 / γ) * x * gegenbauerRescaledQ (n + 1) γ x| ≤
          2 * n1 * B₁ * (1 + |x|) ^ (n + 2) / γ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * n1 / γ)]
        have hbx := hb1 γ x hγ
        have hax : |x| ≤ 1 + |x| := by linarith
        calc (2 * n1 / γ * |x|) * |gegenbauerRescaledQ (n + 1) γ x|
            ≤ (2 * n1 / γ * (1 + |x|)) * (B₁ * (1 + |x|) ^ (n + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hax (by positivity)) hbx (abs_nonneg _)
                (by positivity)
          _ = 2 * n1 * B₁ * (1 + |x|) ^ (n + 2) / γ := by rw [pow_succ']; ring
      have hterm3 : |2 * n1 * (gegenbauerRescaledQ n γ x - physHermiteQ n x)| ≤
          2 * n1 * E₀ * (1 + |x|) ^ (n + 2) / γ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * n1)]
        have he0 := ih0 γ x hγ
        calc 2 * n1 * |gegenbauerRescaledQ n γ x - physHermiteQ n x|
            ≤ 2 * n1 * (E₀ * (1 + |x|) ^ n / γ) :=
              mul_le_mul_of_nonneg_left he0 (by positivity)
          _ ≤ 2 * n1 * (E₀ * (1 + |x|) ^ (n + 2) / γ) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow0 hE0) hγpos.le) (by positivity)
          _ = 2 * n1 * E₀ * (1 + |x|) ^ (n + 2) / γ := by ring
      have hterm4 : |(n1 * (n : ℚ) / γ) * gegenbauerRescaledQ n γ x| ≤
          n1 * (n : ℚ) * B₀ * (1 + |x|) ^ (n + 2) / γ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ n1 * (n : ℚ) / γ)]
        have hbx := hb0 γ x hγ
        calc (n1 * (n : ℚ) / γ) * |gegenbauerRescaledQ n γ x|
            ≤ (n1 * (n : ℚ) / γ) * (B₀ * (1 + |x|) ^ n) :=
              mul_le_mul_of_nonneg_left hbx (by positivity)
          _ ≤ (n1 * (n : ℚ) / γ) * (B₀ * (1 + |x|) ^ (n + 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow0 hB0) (by positivity)
          _ = n1 * (n : ℚ) * B₀ * (1 + |x|) ^ (n + 2) / γ := by ring
      rw [hdiff_eq]
      have htri1 := abs_sub
        (2 * x * (gegenbauerRescaledQ (n + 1) γ x - physHermiteQ (n + 1) x) +
          (2 * n1 / γ) * x * gegenbauerRescaledQ (n + 1) γ x -
          2 * n1 * (gegenbauerRescaledQ n γ x - physHermiteQ n x))
        ((n1 * (n : ℚ) / γ) * gegenbauerRescaledQ n γ x)
      have htri2 := abs_sub
        (2 * x * (gegenbauerRescaledQ (n + 1) γ x - physHermiteQ (n + 1) x) +
          (2 * n1 / γ) * x * gegenbauerRescaledQ (n + 1) γ x)
        (2 * n1 * (gegenbauerRescaledQ n γ x - physHermiteQ n x))
      have htri3 := abs_add_le
        (2 * x * (gegenbauerRescaledQ (n + 1) γ x - physHermiteQ (n + 1) x))
        ((2 * n1 / γ) * x * gegenbauerRescaledQ (n + 1) γ x)
      have hsum : 2 * E₁ * (1 + |x|) ^ (n + 2) / γ + 2 * n1 * B₁ * (1 + |x|) ^ (n + 2) / γ +
            2 * n1 * E₀ * (1 + |x|) ^ (n + 2) / γ + n1 * (n : ℚ) * B₀ * (1 + |x|) ^ (n + 2) / γ =
          (2 * E₁ + 2 * n1 * B₁ + 2 * n1 * E₀ + n1 * (n : ℚ) * B₀) * (1 + |x|) ^ (n + 2) / γ := by
        ring
      linarith [htri1, htri2, htri3, hterm1, hterm2, hterm3, hterm4, hsum]

/-! ## 2. López & Temme Asymptotic Expansion Coefficients (eqs. (3.4)–(3.11)) -/

/-- Exact Maclaurin coefficients `c_k(x, γ)` of the López–Temme Gegenbauer expansion
(eqs. (3.4)–(3.5)). -/
def lopezCoeff : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | 1, _, _ => 0
  | 2, _, _ => 0
  | 3, γ, x => (2 / 3) * γ * x * (4 * x ^ 2 - 3)
  | k + 4, γ, x =>
      (2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x -
        ((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x +
        2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x +
        2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x) / ((k + 4 : ℕ) : ℚ)

@[simp] theorem lopezCoeff_zero (γ x : ℚ) : lopezCoeff 0 γ x = 1 := rfl
@[simp] theorem lopezCoeff_one (γ x : ℚ) : lopezCoeff 1 γ x = 0 := rfl
@[simp] theorem lopezCoeff_two (γ x : ℚ) : lopezCoeff 2 γ x = 0 := rfl

theorem lopezCoeff_three (γ x : ℚ) :
    lopezCoeff 3 γ x = (2 / 3) * γ * x * (4 * x ^ 2 - 3) := rfl

/-- López–Temme eq. (3.4) / line 156: `c_4 = (1/2) γ (1 + 8 x² (x² - 1))`. -/
theorem lopezCoeff_four (γ x : ℚ) :
    lopezCoeff 4 γ x = (1 / 2) * γ * (1 + 8 * x ^ 2 * (x ^ 2 - 1)) := by
  rw [lopezCoeff]
  simp only [zero_add, Nat.cast_ofNat, lopezCoeff_three, lopezCoeff_two,
    lopezCoeff_one, lopezCoeff_zero]
  ring

@[simp] theorem lopezCoeff_three_zero (γ : ℚ) : lopezCoeff 3 γ 0 = 0 := by
  simp [lopezCoeff_three]

/-- **López–Temme eq. (3.8):** `c_k(x, γ) = O(γ^{⌊k/3⌋})` for all `k : ℕ` and `x : ℚ`. -/
theorem lopezCoeff_degree_bound (k : ℕ) (x : ℚ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ γ : ℚ, 1 ≤ γ → |lopezCoeff k γ x| ≤ C * γ ^ (k / 3) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | _ | _ | k
    · refine ⟨1, zero_le_one, fun γ _ => by simp⟩
    · refine ⟨0, le_rfl, fun γ _ => by simp⟩
    · refine ⟨0, le_rfl, fun γ _ => by simp⟩
    · refine ⟨|(2 / 3 : ℚ) * x * (4 * x ^ 2 - 3)|, abs_nonneg _, fun γ hγ => ?_⟩
      rw [lopezCoeff_three]
      have h1 : (3 : ℕ) / 3 = 1 := rfl
      rw [h1, pow_one]
      have hγpos : 0 ≤ γ := by linarith
      have heq : (2 / 3 : ℚ) * γ * x * (4 * x ^ 2 - 3) =
          ((2 / 3 : ℚ) * x * (4 * x ^ 2 - 3)) * γ := by ring
      rw [heq, abs_mul, abs_of_nonneg hγpos]
    · obtain ⟨C3, hC3, ih3⟩ := ih (k + 3) (by omega)
      obtain ⟨C2, hC2, ih2⟩ := ih (k + 2) (by omega)
      obtain ⟨C1, hC1, ih1⟩ := ih (k + 1) (by omega)
      obtain ⟨C0, hC0, ih0⟩ := ih k (by omega)
      let a : ℚ := |2 * x * ((k + 3 : ℕ) : ℚ)| / ((k + 4 : ℕ) : ℚ)
      let b : ℚ := ((k + 2 : ℕ) : ℚ) / ((k + 4 : ℕ) : ℚ)
      let c : ℚ := |2 * x * (4 * x ^ 2 - 3)| / ((k + 4 : ℕ) : ℚ)
      let d : ℚ := |2 * (1 - 2 * x ^ 2)| / ((k + 4 : ℕ) : ℚ)
      refine ⟨a * C3 + b * C2 + c * C1 + d * C0, by positivity, fun γ hγ => ?_⟩
      have h3 : (k + 3) / 3 ≤ (k + 4) / 3 := Nat.div_le_div_right (by omega)
      have h2 : (k + 2) / 3 ≤ (k + 4) / 3 := Nat.div_le_div_right (by omega)
      have h1 : (k + 1) / 3 + 1 = (k + 4) / 3 := by omega
      have h0 : k / 3 + 1 ≤ (k + 4) / 3 := by omega
      have hp3 : γ ^ ((k + 3) / 3) ≤ γ ^ ((k + 4) / 3) := pow_le_pow_right₀ hγ h3
      have hp2 : γ ^ ((k + 2) / 3) ≤ γ ^ ((k + 4) / 3) := pow_le_pow_right₀ hγ h2
      have hp1 : γ * γ ^ ((k + 1) / 3) = γ ^ ((k + 4) / 3) := by
        rw [← h1, pow_succ']
      have hp0 : γ * γ ^ (k / 3) ≤ γ ^ ((k + 4) / 3) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hγ h0
      have hγ0 : 0 ≤ γ := by linarith
      have hk4 : (0 : ℚ) < ((k + 4 : ℕ) : ℚ) := by positivity
      rw [lopezCoeff, abs_div, abs_of_pos hk4]
      have htri1 := abs_add_le
        (2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x -
          ((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x +
          2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x)
        (2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x)
      have htri2 := abs_add_le
        (2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x -
          ((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x)
        (2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x)
      have htri3 := abs_sub (2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x)
        (((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x)
      have ht3 : |2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x| / ((k + 4 : ℕ) : ℚ) ≤
          a * C3 * γ ^ ((k + 4) / 3) := by
        rw [abs_mul]
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ih3 γ hγ) (abs_nonneg (2 * x * ((k + 3 : ℕ) : ℚ)))) hk4.le
        have hle := mul_le_mul_of_nonneg_left hp3 (by positivity : 0 ≤ a * C3)
        have heq : |2 * x * ((k + 3 : ℕ) : ℚ)| * (C3 * γ ^ ((k + 3) / 3)) / ((k + 4 : ℕ) : ℚ) =
            a * C3 * γ ^ ((k + 3) / 3) := by
          dsimp [a]; ring
        rw [heq] at hm
        exact hm.trans hle
      have ht2 : |((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x| / ((k + 4 : ℕ) : ℚ) ≤
          b * C2 * γ ^ ((k + 4) / 3) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k + 2 : ℕ) : ℚ))]
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ih2 γ hγ) (by positivity : 0 ≤ ((k + 2 : ℕ) : ℚ))) hk4.le
        have hle := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ b * C2)
        have heq : ((k + 2 : ℕ) : ℚ) * (C2 * γ ^ ((k + 2) / 3)) / ((k + 4 : ℕ) : ℚ) =
            b * C2 * γ ^ ((k + 2) / 3) := by
          dsimp [b]; ring
        rw [heq] at hm
        exact hm.trans hle
      have ht1 : |2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x| / ((k + 4 : ℕ) : ℚ) ≤
          c * C1 * γ ^ ((k + 4) / 3) := by
        have hfac : 2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x =
            γ * ((2 * x * (4 * x ^ 2 - 3)) * lopezCoeff (k + 1) γ x) := by ring
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg hγ0]
        have h1m : γ * (|2 * x * (4 * x ^ 2 - 3)| * |lopezCoeff (k + 1) γ x|) ≤
            γ * (|2 * x * (4 * x ^ 2 - 3)| * (C1 * γ ^ ((k + 1) / 3))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ih1 γ hγ) (abs_nonneg (2 * x * (4 * x ^ 2 - 3)))) hγ0
        have hm := div_le_div_of_nonneg_right h1m hk4.le
        have heq : γ * (|2 * x * (4 * x ^ 2 - 3)| * (C1 * γ ^ ((k + 1) / 3))) / ((k + 4 : ℕ) : ℚ) =
            c * C1 * (γ * γ ^ ((k + 1) / 3)) := by
          dsimp [c]; ring
        rw [heq, hp1] at hm
        exact hm
      have ht0 : |2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x| / ((k + 4 : ℕ) : ℚ) ≤
          d * C0 * γ ^ ((k + 4) / 3) := by
        have hfac : 2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x =
            γ * ((2 * (1 - 2 * x ^ 2)) * lopezCoeff k γ x) := by ring
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg hγ0]
        have h0m : γ * (|2 * (1 - 2 * x ^ 2)| * |lopezCoeff k γ x|) ≤
            γ * (|2 * (1 - 2 * x ^ 2)| * (C0 * γ ^ (k / 3))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ih0 γ hγ) (abs_nonneg (2 * (1 - 2 * x ^ 2)))) hγ0
        have hm := div_le_div_of_nonneg_right h0m hk4.le
        have hle := mul_le_mul_of_nonneg_left hp0 (by positivity : 0 ≤ d * C0)
        have heq : γ * (|2 * (1 - 2 * x ^ 2)| * (C0 * γ ^ (k / 3))) / ((k + 4 : ℕ) : ℚ) =
            d * C0 * (γ * γ ^ (k / 3)) := by
          dsimp [d]; ring
        rw [heq] at hm
        exact hm.trans hle
      have hdiv :
          |(2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x -
              ((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x +
              2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x +
              2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x)| / ((k + 4 : ℕ) : ℚ) ≤
            |2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x| / ((k + 4 : ℕ) : ℚ) +
              |((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x| / ((k + 4 : ℕ) : ℚ) +
              |2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x| / ((k + 4 : ℕ) : ℚ) +
              |2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x| / ((k + 4 : ℕ) : ℚ) := by
        have hsum_abs :
            |(2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x -
                ((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x +
                2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x +
                2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x)| ≤
              |2 * x * ((k + 3 : ℕ) : ℚ) * lopezCoeff (k + 3) γ x| +
                |((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ x| +
                |2 * γ * x * (4 * x ^ 2 - 3) * lopezCoeff (k + 1) γ x| +
                |2 * γ * (1 - 2 * x ^ 2) * lopezCoeff k γ x| := by linarith [htri1, htri2, htri3]
        have hd := div_le_div_of_nonneg_right hsum_abs hk4.le
        simp only [add_div] at hd
        exact hd
      linarith

/-- **López–Temme eq. (3.10) at `x = 0` (`c_3 = 0`):** sharper asymptotic degree bound
`c_k(0, γ) = O(γ^{⌊k/4⌋})`. -/
theorem lopezCoeff_degree_bound_zero (k : ℕ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ γ : ℚ, 1 ≤ γ → |lopezCoeff k γ 0| ≤ C * γ ^ (k / 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | _ | _ | k
    · refine ⟨1, zero_le_one, fun γ _ => by simp⟩
    · refine ⟨0, le_rfl, fun γ _ => by simp⟩
    · refine ⟨0, le_rfl, fun γ _ => by simp⟩
    · refine ⟨0, le_rfl, fun γ _ => by simp⟩
    · obtain ⟨C2, hC2, ih2⟩ := ih (k + 2) (by omega)
      obtain ⟨C0, hC0, ih0⟩ := ih k (by omega)
      let b : ℚ := ((k + 2 : ℕ) : ℚ) / ((k + 4 : ℕ) : ℚ)
      let d : ℚ := 2 / ((k + 4 : ℕ) : ℚ)
      refine ⟨b * C2 + d * C0, by positivity, fun γ hγ => ?_⟩
      have h2 : (k + 2) / 4 ≤ (k + 4) / 4 := Nat.div_le_div_right (by omega)
      have h0 : k / 4 + 1 = (k + 4) / 4 := by omega
      have hp2 : γ ^ ((k + 2) / 4) ≤ γ ^ ((k + 4) / 4) := pow_le_pow_right₀ hγ h2
      have hp0 : γ * γ ^ (k / 4) = γ ^ ((k + 4) / 4) := by rw [← h0, pow_succ']
      have hγ0 : 0 ≤ γ := by linarith
      have hk4 : (0 : ℚ) < ((k + 4 : ℕ) : ℚ) := by positivity
      have heq0 : lopezCoeff (k + 4) γ 0 =
          (-((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ 0 +
            2 * γ * lopezCoeff k γ 0) / ((k + 4 : ℕ) : ℚ) := by
        rw [lopezCoeff]
        ring
      rw [heq0, abs_div, abs_of_pos hk4]
      have htri := abs_add_le (-((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ 0)
        (2 * γ * lopezCoeff k γ 0)
      have ht2 : |-((k + 2 : ℕ) : ℚ) * lopezCoeff (k + 2) γ 0| / ((k + 4 : ℕ) : ℚ) ≤
          b * C2 * γ ^ ((k + 4) / 4) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ((k + 2 : ℕ) : ℚ))]
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ih2 γ hγ) (by positivity : 0 ≤ ((k + 2 : ℕ) : ℚ))) hk4.le
        have hle := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ b * C2)
        have heq : ((k + 2 : ℕ) : ℚ) * (C2 * γ ^ ((k + 2) / 4)) / ((k + 4 : ℕ) : ℚ) =
            b * C2 * γ ^ ((k + 2) / 4) := by
          dsimp [b]; ring
        rw [heq] at hm
        exact hm.trans hle
      have ht0 : |2 * γ * lopezCoeff k γ 0| / ((k + 4 : ℕ) : ℚ) ≤
          d * C0 * γ ^ ((k + 4) / 4) := by
        have hm1 : |2 * γ * lopezCoeff k γ 0| = 2 * γ * |lopezCoeff k γ 0| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * γ)]
        rw [hm1]
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ih0 γ hγ) (by positivity : 0 ≤ 2 * γ)) hk4.le
        have heq : 2 * γ * (C0 * γ ^ (k / 4)) / ((k + 4 : ℕ) : ℚ) =
            d * C0 * (γ * γ ^ (k / 4)) := by
          dsimp [d]; ring
        rw [heq, hp0] at hm
        exact hm
      have hd := div_le_div_of_nonneg_right htri hk4.le
      simp only [add_div] at hd
      linarith

/-! ## 3. Exact Rational Hyperspherical → Gaussian Moments and Ladder Convergence -/

/-- Double factorial `(2k - 1)!!` (`0 => 1`, `k + 1 => (2k + 1) * doubleFactOdd k`). -/
def doubleFactOdd : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * doubleFactOdd k

@[simp] theorem doubleFactOdd_zero : doubleFactOdd 0 = 1 := rfl
@[simp] theorem doubleFactOdd_one : doubleFactOdd 1 = 1 := by decide
@[simp] theorem doubleFactOdd_two : doubleFactOdd 2 = 3 := by decide

/-- Exact normalized Gaussian moments `M_{Gauss}(n) = ∫ xⁿ e^{-x²} dx / √π` scaled so
variance is `1 / 2` (`M_{Gauss}(2k) = (2k - 1)!! / 2^k`), or here standard `N(0, 1)` moments
`M_{Gauss}(2k) = (2k - 1)!!` and odd moments `0`. -/
def gaussMoment : ℕ → ℚ
  | n => if n % 2 = 0 then (doubleFactOdd (n / 2) : ℚ) else 0

@[simp] theorem gaussMoment_zero : gaussMoment 0 = 1 := by simp [gaussMoment]
@[simp] theorem gaussMoment_two : gaussMoment 2 = 1 := by simp [gaussMoment]
@[simp] theorem gaussMoment_four : gaussMoment 4 = 3 := by simp [gaussMoment]

/-- Exact normalized hyperspherical (Gegenbauer) even moments in López–Temme scaling
`E_λ[(√(2λ) cos θ)^n]`, evaluated purely over `ℚ`:
at `2k`, equal to `(2k - 1)!! ∏_{j=0}^{k-1} λ / (λ + j + 1)`. -/
def gegenbauerMoment (lam : ℚ) : ℕ → ℚ
  | n =>
      if n % 2 = 0 then
        (doubleFactOdd (n / 2) : ℚ) *
          ∏ j ∈ Finset.range (n / 2), (lam / (lam + ((j + 1 : ℕ) : ℚ)))
      else 0

theorem gegenbauerMoment_zero (lam : ℚ) : gegenbauerMoment lam 0 = 1 := by
  simp [gegenbauerMoment]

theorem gegenbauerMoment_two (lam : ℚ) :
    gegenbauerMoment lam 2 = lam / (lam + 1) := by
  simp [gegenbauerMoment]

theorem gegenbauerMoment_four (lam : ℚ) :
    gegenbauerMoment lam 4 = 3 * ((lam / (lam + 1)) * (lam / (lam + 2))) := by
  unfold gegenbauerMoment
  simp only [Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, doubleFactOdd_two, Nat.cast_ofNat,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_add, Nat.cast_one]
  norm_num

private theorem one_sub_prod_le_sum (k : ℕ) (p : ℕ → ℚ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    0 ≤ 1 - ∏ j ∈ Finset.range k, p j ∧
      1 - ∏ j ∈ Finset.range k, p j ≤ ∑ j ∈ Finset.range k, (1 - p j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hprod0 : 0 ≤ ∏ j ∈ Finset.range k, p j :=
      Finset.prod_nonneg fun j _ => hp0 j
    have hprod1 : ∏ j ∈ Finset.range k, p j ≤ 1 :=
      Finset.prod_le_one (fun j _ => hp0 j) (fun j _ => hp1 j)
    have hid : 1 - (∏ j ∈ Finset.range k, p j) * p k =
        (1 - ∏ j ∈ Finset.range k, p j) + (∏ j ∈ Finset.range k, p j) * (1 - p k) := by
      ring
    have hp_k0 : 0 ≤ p k := hp0 k
    have hp_k1 : 0 ≤ 1 - p k := sub_nonneg.mpr (hp1 k)
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2]

private theorem sum_succ_eq_tri (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℚ) = ((k * (k + 1) : ℕ) : ℚ) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Quantitative moment convergence `Gegenbauer → Gaussian` over `ℚ`:**
for every `lam > 0` and order `2k`, the hyperspherical-to-Gaussian moment defect is non-negative
and bounded explicitly by `M_{Gauss}(2k) * k(k + 1) / (2 λ)`. -/
theorem gegenbauerMoment_convergence_bound {lam : ℚ} (hlam : 0 < lam) (k : ℕ) :
    0 ≤ gaussMoment (2 * k) - gegenbauerMoment lam (2 * k) ∧
      gaussMoment (2 * k) - gegenbauerMoment lam (2 * k) ≤
        gaussMoment (2 * k) * ((k * (k + 1) : ℕ) : ℚ) / (2 * lam) := by
  have heven : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  have hm : gaussMoment (2 * k) = (doubleFactOdd k : ℚ) := by
    simp [gaussMoment, heven, hdiv]
  have hg : gegenbauerMoment lam (2 * k) =
      (doubleFactOdd k : ℚ) * ∏ j ∈ Finset.range k, (lam / (lam + ((j + 1 : ℕ) : ℚ))) := by
    simp [gegenbauerMoment, heven, hdiv]
  have hp0 : ∀ j : ℕ, 0 ≤ lam / (lam + ((j + 1 : ℕ) : ℚ)) := fun j => by positivity
  have hp1 : ∀ j : ℕ, lam / (lam + ((j + 1 : ℕ) : ℚ)) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    linarith [show (0 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) by positivity]
  have hprod := one_sub_prod_le_sum k (fun j => lam / (lam + ((j + 1 : ℕ) : ℚ))) hp0 hp1
  have hsum_le : ∑ j ∈ Finset.range k, (1 - lam / (lam + ((j + 1 : ℕ) : ℚ))) ≤
      ((k * (k + 1) : ℕ) : ℚ) / (2 * lam) := by
    have hterm : ∀ j ∈ Finset.range k,
        1 - lam / (lam + ((j + 1 : ℕ) : ℚ)) ≤ ((j + 1 : ℕ) : ℚ) / lam := by
      intro j _
      have hden : 0 < lam + ((j + 1 : ℕ) : ℚ) := by positivity
      have heq : 1 - lam / (lam + ((j + 1 : ℕ) : ℚ)) =
          ((j + 1 : ℕ) : ℚ) / (lam + ((j + 1 : ℕ) : ℚ)) := by
        field_simp [hden.ne']
        ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) hlam
        (by linarith [show (0 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) by positivity])
    calc ∑ j ∈ Finset.range k, (1 - lam / (lam + ((j + 1 : ℕ) : ℚ)))
        ≤ ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℚ) / lam) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℚ)) / lam := (Finset.sum_div _ _ _).symm
      _ = ((k * (k + 1) : ℕ) : ℚ) / (2 * lam) := by rw [sum_succ_eq_tri]; ring
  have hdf : (0 : ℚ) ≤ (doubleFactOdd k : ℚ) := Nat.cast_nonneg _
  rw [hm, hg]
  have hdiff_eq : (doubleFactOdd k : ℚ) -
      (doubleFactOdd k : ℚ) * ∏ j ∈ Finset.range k, (lam / (lam + ((j + 1 : ℕ) : ℚ))) =
      (doubleFactOdd k : ℚ) * (1 - ∏ j ∈ Finset.range k, (lam / (lam + ((j + 1 : ℕ) : ℚ)))) := by
    ring
  rw [hdiff_eq]
  constructor
  · exact mul_nonneg hdf hprod.1
  · calc (doubleFactOdd k : ℚ) *
          (1 - ∏ j ∈ Finset.range k, (lam / (lam + ((j + 1 : ℕ) : ℚ))))
        ≤ (doubleFactOdd k : ℚ) * (∑ j ∈ Finset.range k, (1 - lam / (lam + ((j + 1 : ℕ) : ℚ)))) :=
          mul_le_mul_of_nonneg_left hprod.2 hdf
      _ ≤ (doubleFactOdd k : ℚ) * (((k * (k + 1) : ℕ) : ℚ) / (2 * lam)) :=
          mul_le_mul_of_nonneg_left hsum_le hdf
      _ = (doubleFactOdd k : ℚ) * ((k * (k + 1) : ℕ) : ℚ) / (2 * lam) := by ring

/-- Exact squared Jacobi ladder weight in orthonormal rescaled Gegenbauer harmonics
at sphere parameter `λ > 0` (independent of any horizon `M`). -/
def gegenbauerLadderSq (lam : ℚ) (n : ℕ) : ℚ :=
  ((n + 1 : ℕ) : ℚ) * (lam * ((n : ℚ) + 2 * lam)) /
    (2 * ((n : ℚ) + lam) * (((n + 1 : ℕ) : ℚ) + lam))

/-- **Jacobi ladder convergence to Hermite `n + 1`:** the `O(1/λ)` defect vanishes with `λ`
while carrying **zero dependence on any finite degree cutoff `M`**. -/
theorem gegenbauerLadderSq_convergence_bound {lam : ℚ} (hlam : 0 < lam) (n : ℕ) :
    0 ≤ ((n + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam n ∧
      ((n + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam n ≤ 2 * ((n + 1 : ℕ) : ℚ) ^ 2 / lam := by
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hd1 : 0 < (n : ℚ) + lam := by linarith
  have hd2 : 0 < ((n + 1 : ℕ) : ℚ) + lam := by positivity
  have hden : 0 < 2 * ((n : ℚ) + lam) * (((n + 1 : ℕ) : ℚ) + lam) := by positivity
  have hdiff : ((n + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam n =
      ((n + 1 : ℕ) : ℚ) * ((3 * (n : ℚ) + 2) * lam + 2 * (n : ℚ) * ((n + 1 : ℕ) : ℚ)) /
        (2 * ((n : ℚ) + lam) * (((n + 1 : ℕ) : ℚ) + lam)) := by
    unfold gegenbauerLadderSq
    field_simp [hden.ne']
    push_cast
    ring
  rw [hdiff]
  constructor
  · exact div_nonneg (by positivity) hden.le
  · rw [div_le_div_iff₀ hden hlam, ← sub_nonneg]
    have hpoly :
        2 * ((n + 1 : ℕ) : ℚ) ^ 2 * (2 * ((n : ℚ) + lam) * (((n + 1 : ℕ) : ℚ) + lam)) -
          ((n + 1 : ℕ) : ℚ) *
            ((3 * (n : ℚ) + 2) * lam + 2 * (n : ℚ) * ((n + 1 : ℕ) : ℚ)) * lam =
        ((n : ℚ) + 1) * (4 * (n : ℚ) * ((n : ℚ) + 1) ^ 2 +
          (6 * (n : ℚ) ^ 2 + 10 * (n : ℚ) + 4) * lam + ((n : ℚ) + 2) * lam ^ 2) := by
      push_cast
      ring
    rw [hpoly]
    positivity

/-- **Gegenbauer coordinate multiplication as a ladder operator:** multiplying rescaled
Gegenbauer polynomials by `2 x` splits into a raising step (`n + 1 ↦ n + 2`) plus a lowering step
(`n + 1 ↦ n`) whose weights tend to `1` and `2(n + 1)` as `γ → ∞`. -/
theorem gegenbauerRescaledQ_mul_eq_ladder (n : ℕ) {γ : ℚ} (hγ : 0 < γ) (x : ℚ) :
    2 * x * gegenbauerRescaledQ (n + 1) γ x =
      (1 / (1 + ((n + 1 : ℕ) : ℚ) / γ)) * gegenbauerRescaledQ (n + 2) γ x +
        (2 * ((n + 1 : ℕ) : ℚ) * (1 + (n : ℚ) / (2 * γ)) /
          (1 + ((n + 1 : ℕ) : ℚ) / γ)) * gegenbauerRescaledQ n γ x := by
  have hden : 1 + ((n + 1 : ℕ) : ℚ) / γ ≠ 0 := by positivity
  rw [gegenbauerRescaledQ]
  field_simp [hden]
  ring

/-- **Hermite limit of coordinate multiplication:** multiplying `He_{n+1}(x)` by `x` equals the
exact sum of raising (`He_{n+2}`) and lowering (`(n + 1) He_n`), matching `hermCreOp + hermAnnOp`
in Section 4. -/
theorem probHermiteQ_mul_eq_cre_add_ann (n : ℕ) (x : ℚ) :
    x * probHermiteQ (n + 1) x =
      probHermiteQ (n + 2) x + ((n + 1 : ℕ) : ℚ) * probHermiteQ n x := by
  rw [probHermiteQ]
  ring

/-- Interior diagonal entry `w_k^{Geg}(λ) - w_{k-1}^{Geg}(λ)` of the finite-sphere Gegenbauer
commutator `[a_{λ,M}, a_{λ,M}†]` on grade `k < M` (already independent of horizon `M`). -/
def gegenbauerCommDiag (lam : ℚ) : ℕ → ℚ
  | 0 => gegenbauerLadderSq lam 0
  | k + 1 => gegenbauerLadderSq lam (k + 1) - gegenbauerLadderSq lam k

theorem gegenbauerCommDiag_sum_eq (lam : ℚ) (M : ℕ) (hM : 0 < M) :
    ∑ k ∈ Finset.range M, gegenbauerCommDiag lam k = gegenbauerLadderSq lam (M - 1) := by
  cases M with
  | zero => omega
  | succ M =>
    clear hM
    induction M with
    | zero => simp [gegenbauerCommDiag]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hsub : M + 1 - 1 = M := by omega
      rw [hsub]
      simp [gegenbauerCommDiag]

/-- Telescoping trace cancellation of the finite-sphere Gegenbauer commutator `[a_{λ,M}, a_{λ,M}†]`
against the single ceiling boundary entry `-w_{M-1}^{Geg}(λ)` at every horizon `M > 0`. -/
theorem gegenbauerCommDiag_trace_zero (lam : ℚ) (M : ℕ) (hM : 0 < M) :
    (∑ k ∈ Finset.range M, gegenbauerCommDiag lam k) +
      (-gegenbauerLadderSq lam (M - 1)) = 0 := by
  rw [gegenbauerCommDiag_sum_eq lam M hM, add_neg_cancel]

/-- **Convergence of the finite-sphere Gegenbauer commutator to `1`:** at interior grade `k < M`,
`|[a_{λ,M}, a_{λ,M}†]_k - 1| ≤ 4 (k + 2)² / λ` with zero dependence on `M`. -/
theorem gegenbauerCommDiag_sub_one_bound {lam : ℚ} (hlam : 0 < lam) (k : ℕ) :
    |gegenbauerCommDiag lam k - 1| ≤ 4 * ((k + 2 : ℕ) : ℚ) ^ 2 / lam := by
  cases k with
  | zero =>
    have h0 := gegenbauerLadderSq_convergence_bound hlam 0
    norm_num at h0 ⊢
    rw [gegenbauerCommDiag]
    have habs : |gegenbauerLadderSq lam 0 - 1| = 1 - gegenbauerLadderSq lam 0 := by
      have hle : gegenbauerLadderSq lam 0 - 1 ≤ 0 := by linarith [h0.1]
      rw [abs_of_nonpos hle]
      ring
    rw [habs]
    have h16 : (2 : ℚ) / lam ≤ 16 / lam := div_le_div_of_nonneg_right (by norm_num) hlam.le
    linarith [h0.2, h16]
  | succ k =>
    have h1 := gegenbauerLadderSq_convergence_bound hlam (k + 1)
    have h0 := gegenbauerLadderSq_convergence_bound hlam k
    rw [gegenbauerCommDiag]
    have heq : gegenbauerLadderSq lam (k + 1) - gegenbauerLadderSq lam k - 1 =
        (((k + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam k) -
          (((k + 2 : ℕ) : ℚ) - gegenbauerLadderSq lam (k + 1)) := by
      push_cast
      ring
    rw [heq]
    have htri := abs_sub (((k + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam k)
      (((k + 2 : ℕ) : ℚ) - gegenbauerLadderSq lam (k + 1))
    have ha0 : |((k + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam k| =
        ((k + 1 : ℕ) : ℚ) - gegenbauerLadderSq lam k := abs_of_nonneg h0.1
    have ha1 : |((k + 2 : ℕ) : ℚ) - gegenbauerLadderSq lam (k + 1)| =
        ((k + 2 : ℕ) : ℚ) - gegenbauerLadderSq lam (k + 1) := abs_of_nonneg h1.1
    have hb0 : 2 * ((k + 1 : ℕ) : ℚ) ^ 2 / lam ≤ 2 * ((k + 3 : ℕ) : ℚ) ^ 2 / lam := by
      apply div_le_div_of_nonneg_right _ hlam.le
      gcongr
      omega
    have hb1 : 2 * ((k + 2 : ℕ) : ℚ) ^ 2 / lam ≤ 2 * ((k + 3 : ℕ) : ℚ) ^ 2 / lam := by
      apply div_le_div_of_nonneg_right _ hlam.le
      gcongr
      omega
    have hsum : 2 * ((k + 3 : ℕ) : ℚ) ^ 2 / lam + 2 * ((k + 3 : ℕ) : ℚ) ^ 2 / lam =
        4 * ((k + 1 + 2 : ℕ) : ℚ) ^ 2 / lam := by
      push_cast
      ring
    linarith [htri, ha0, ha1, h0.2, h1.2, hb0, hb1, hsum]

/-! ## 4. Constant-in-`M` Interior CCR on the Finite Hermite Space -/

/-- Rational Gaussian–Hermite weighted inner product `⟨u, v⟩_γ = ∑ k! u_k v_k`
(matching `probHermiteQ k` orthogonality under the Gaussian law). -/
def gaussDot {M : ℕ} (u v : Fin (M + 1) → ℚ) : ℚ :=
  ∑ k : Fin (M + 1), ((k : ℕ).factorial : ℚ) * u k * v k

theorem gaussDot_symm {M : ℕ} (u v : Fin (M + 1) → ℚ) :
    gaussDot u v = gaussDot v u := by
  refine Finset.sum_congr rfl fun k _ => by ring

theorem gaussDot_self_nonneg {M : ℕ} (v : Fin (M + 1) → ℚ) :
    0 ≤ gaussDot v v := by
  refine Finset.sum_nonneg fun k _ => ?_
  have hfac : (0 : ℚ) ≤ ((k : ℕ).factorial : ℚ) := Nat.cast_nonneg _
  have hsq : 0 ≤ v k * v k := mul_self_nonneg (v k)
  nlinarith

theorem gaussDot_self_eq_zero_iff {M : ℕ} (v : Fin (M + 1) → ℚ) :
    gaussDot v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext k
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
        0 ≤ ((j : ℕ).factorial : ℚ) * v j * v j := fun j _ => by
      have hf : (0 : ℚ) ≤ ((j : ℕ).factorial : ℚ) := Nat.cast_nonneg _
      nlinarith [mul_self_nonneg (v j)]
    have hk0 : ((k : ℕ).factorial : ℚ) * v k * v k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h k (Finset.mem_univ k)
    have hfac : (0 : ℚ) < ((k : ℕ).factorial : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsq : v k * v k = 0 := by nlinarith
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    simp [gaussDot]

/-- Pure-`ℚ` constant-step creation operator `a_M†` on `Fin (M + 1) → ℚ`:
`a_M†(He_n) = He_{n+1}` for `n < M`, halting at `n = M`. -/
def hermCreOp (M : ℕ) (v : Fin (M + 1) → ℚ) : Fin (M + 1) → ℚ :=
  fun k => if h : (k : ℕ) = 0 then 0 else v ⟨(k : ℕ) - 1, by omega⟩

/-- Pure-`ℚ` constant-step annihilation operator `a_M` on `Fin (M + 1) → ℚ`:
`a_M(He_{n+1}) = (n + 1) He_n` (`M`-independent!) for `n < M`. -/
def hermAnnOp (M : ℕ) (v : Fin (M + 1) → ℚ) : Fin (M + 1) → ℚ :=
  fun k => if h : (k : ℕ) < M then ((k + 1 : ℕ) : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩ else 0

/-- Number operator `N̂` on the Hermite degree space `Fin (M + 1) → ℚ`. -/
def hermNumOp (M : ℕ) (v : Fin (M + 1) → ℚ) : Fin (M + 1) → ℚ :=
  fun k => (k : ℚ) * v k

/-- Symmetric field quadrature operator `a_M† + a_M` over `ℚ`. -/
def hermPosOp (M : ℕ) (v : Fin (M + 1) → ℚ) : Fin (M + 1) → ℚ :=
  fun k => hermCreOp M v k + hermAnnOp M v k

/-- Rational Mehler semigroup `T_ρ` on `Fin (M + 1) → ℚ`. -/
def hermMehler (M : ℕ) (ρ : ℚ) (v : Fin (M + 1) → ℚ) : Fin (M + 1) → ℚ :=
  fun k => ρ ^ (k : ℕ) * v k

/-- Vacuum annihilation `a_M |0⟩ = 0`. -/
theorem hermAnnOp_vac (M : ℕ) :
    hermAnnOp M (Pi.single ⟨0, Nat.succ_pos M⟩ 1) = 0 := by
  ext k
  unfold hermAnnOp
  split_ifs with hk
  · have hne : (⟨(k : ℕ) + 1, by omega⟩ : Fin (M + 1)) ≠ ⟨0, Nat.succ_pos M⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    simp
  · rfl

/-- Creation halts at the top degree `M`: `a_M† |M⟩ = 0`. -/
theorem hermCreOp_top (M : ℕ) :
    hermCreOp M (Pi.single ⟨M, Nat.lt_succ_self M⟩ 1) = 0 := by
  ext k
  unfold hermCreOp
  split_ifs with hk
  · rfl
  · have hne : (⟨(k : ℕ) - 1, by omega⟩ : Fin (M + 1)) ≠ ⟨M, Nat.lt_succ_self M⟩ := by
      intro h
      have hv : (k : ℕ) - 1 = M := by simpa using congrArg Fin.val h
      omega
    simp [hne]

private theorem hermCreOp_zero {M : ℕ} (u : Fin (M + 1) → ℚ) : hermCreOp M u 0 = 0 := by
  unfold hermCreOp
  exact dif_pos rfl

private theorem hermAnnOp_last {M : ℕ} (v : Fin (M + 1) → ℚ) :
    hermAnnOp M v (Fin.last M) = 0 := by
  unfold hermAnnOp
  exact dif_neg (lt_irrefl M)

private theorem hermCreOp_succ {M : ℕ} (u : Fin (M + 1) → ℚ) (j : Fin M) :
    hermCreOp M u (Fin.succ j) = u (Fin.castSucc j) := by
  have hne : ((Fin.succ j : Fin (M + 1)) : ℕ) ≠ 0 := by simp
  unfold hermCreOp
  rw [dif_neg hne]
  rfl

private theorem hermAnnOp_castSucc {M : ℕ} (v : Fin (M + 1) → ℚ) (j : Fin M) :
    hermAnnOp M v (Fin.castSucc j) = ((j + 1 : ℕ) : ℚ) * v (Fin.succ j) := by
  have hlt : ((Fin.castSucc j : Fin (M + 1)) : ℕ) < M := j.isLt
  unfold hermAnnOp
  rw [dif_pos hlt]
  rfl

/-- **Exact rational adjointness** `⟨a_M† u, v⟩_γ = ⟨u, a_M v⟩_γ` over `ℚ`. -/
theorem gaussDot_hermCreOp_eq_hermAnnOp (M : ℕ) (u v : Fin (M + 1) → ℚ) :
    gaussDot (hermCreOp M u) v = gaussDot u (hermAnnOp M v) := by
  unfold gaussDot
  have hL : (∑ k : Fin (M + 1), ((k : ℕ).factorial : ℚ) * hermCreOp M u k * v k) =
      ∑ j : Fin M, (((j + 1 : ℕ).factorial : ℚ) * u (Fin.castSucc j) * v (Fin.succ j)) := by
    rw [Fin.sum_univ_succ, hermCreOp_zero]
    simp only [mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hermCreOp_succ]
    simp
  have hR : (∑ k : Fin (M + 1), ((k : ℕ).factorial : ℚ) * u k * hermAnnOp M v k) =
      ∑ j : Fin M, (((j + 1 : ℕ).factorial : ℚ) * u (Fin.castSucc j) * v (Fin.succ j)) := by
    rw [Fin.sum_univ_castSucc, hermAnnOp_last]
    simp only [mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hermAnnOp_castSucc]
    have hfac : ((Nat.factorial ((j : ℕ) + 1) : ℕ) : ℚ) =
        ((j + 1 : ℕ) : ℚ) * ((Nat.factorial (j : ℕ) : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    simp only [Fin.val_castSucc]
    rw [hfac]
    ring
  rw [hL, hR]

theorem gaussDot_hermPosOp_symm (M : ℕ) (u v : Fin (M + 1) → ℚ) :
    gaussDot (hermPosOp M u) v = gaussDot u (hermPosOp M v) := by
  have h1 : gaussDot (hermPosOp M u) v =
      gaussDot (hermCreOp M u) v + gaussDot (hermAnnOp M u) v := by
    simp only [gaussDot, hermPosOp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : gaussDot u (hermPosOp M v) =
      gaussDot u (hermCreOp M v) + gaussDot u (hermAnnOp M v) := by
    simp only [gaussDot, hermPosOp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, gaussDot_hermCreOp_eq_hermAnnOp M u v, gaussDot_symm (hermAnnOp M u) v,
    ← gaussDot_hermCreOp_eq_hermAnnOp M v u, gaussDot_symm (hermCreOp M v) u, add_comm]

/-- **Exact number operator identity:** `a_M† (a_M v) = N̂ v` on **all** grades `0 ≤ k ≤ M`
(zero `(1 - k/M)` deformation factor). -/
theorem hermCreOp_hermAnnOp_eq_numOp (M : ℕ) (v : Fin (M + 1) → ℚ) :
    hermCreOp M (hermAnnOp M v) = hermNumOp M v := by
  ext k
  by_cases hk0 : (k : ℕ) = 0
  · have hke : k = 0 := Fin.ext hk0
    rw [hke, hermCreOp_zero]
    simp [hermNumOp]
  · have hkM : (k : ℕ) - 1 < M := by omega
    have hk' : k = Fin.succ ⟨(k : ℕ) - 1, hkM⟩ := Fin.ext (by simp; omega)
    rw [hk', hermCreOp_succ, hermAnnOp_castSucc]
    simp only [Fin.val_succ, hermNumOp]

private theorem hermAnnOp_hermCreOp_lt {M : ℕ} (v : Fin (M + 1) → ℚ)
    {k : Fin (M + 1)} (hk : (k : ℕ) < M) :
    hermAnnOp M (hermCreOp M v) k = ((k + 1 : ℕ) : ℚ) * v k := by
  have hk' : k = Fin.castSucc ⟨(k : ℕ), hk⟩ := Fin.ext rfl
  rw [hk', hermAnnOp_castSucc, hermCreOp_succ]
  simp only [Fin.val_castSucc]

/-- **Constant-in-`M` interior CCR:** for every interior grade `(k : ℕ) < M`,
`[a_M, a_M†] v k = v k` with zero `1 / M` defect. -/
theorem constant_ccr_interior {M : ℕ} (v : Fin (M + 1) → ℚ)
    {k : Fin (M + 1)} (hk : (k : ℕ) < M) :
    hermAnnOp M (hermCreOp M v) k - hermCreOp M (hermAnnOp M v) k = v k := by
  rw [hermAnnOp_hermCreOp_lt v hk, hermCreOp_hermAnnOp_eq_numOp]
  simp [hermNumOp]
  ring

/-- On the single top grade `k = M`, creation halts (`a_M† |M⟩ = 0`), producing the exact
trace-balancing ceiling entry `-M · v_M`. -/
theorem constant_ccr_ceiling (M : ℕ) (v : Fin (M + 1) → ℚ) :
    hermAnnOp M (hermCreOp M v) (Fin.last M) -
      hermCreOp M (hermAnnOp M v) (Fin.last M) = -(M : ℚ) * v (Fin.last M) := by
  rw [hermAnnOp_last, hermCreOp_hermAnnOp_eq_numOp]
  simp [hermNumOp]

/-- **Global constant-interior CCR formula:** `[a_M, a_M†] = I - (M + 1) Π_M`, i.e. equal to `1`
on every interior grade `k < M` and `-M` at the top ceiling `k = M`. -/
theorem constant_ccr_full (M : ℕ) (v : Fin (M + 1) → ℚ) (k : Fin (M + 1)) :
    hermAnnOp M (hermCreOp M v) k - hermCreOp M (hermAnnOp M v) k =
      (if (k : ℕ) < M then (1 : ℚ) else -(M : ℚ)) * v k := by
  split_ifs with hk
  · rw [one_mul]
    exact constant_ccr_interior v hk
  · have hkM : (k : ℕ) = M := by omega
    have hkl : k = Fin.last M := Fin.ext hkM
    rw [hkl]
    exact constant_ccr_ceiling M v

/-- **Resolution of the Wintner–Wielandt obstruction with constant interior CCR:**
the trace of `[a_M, a_M†] = I - (M + 1) Π_M` vanishes identically over `Fin (M + 1)`. -/
theorem trace_constant_ccr_eq_zero (M : ℕ) :
    (∑ k : Fin (M + 1), if (k : ℕ) < M then (1 : ℚ) else -(M : ℚ)) = 0 := by
  simp [Fin.sum_univ_castSucc]

/-- On any vector supported strictly below the ceiling (`v (Fin.last M) = 0`), the finite
Hermite commutator satisfies the exact continuous CCR `[a_M, a_M†] v = v` identically. -/
theorem constant_ccr_zero_defect_below_ceiling (M : ℕ) (v : Fin (M + 1) → ℚ)
    (hv : v (Fin.last M) = 0) :
    (fun k => hermAnnOp M (hermCreOp M v) k - hermCreOp M (hermAnnOp M v) k) = v := by
  ext k
  rw [constant_ccr_full]
  split_ifs with hk
  · ring
  · have hkM : k = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hkM, hv, mul_zero]

/-- Explicit `gaussDot` operator bound `‖a_M† v‖² ≤ M ‖v‖²`. -/
theorem hermCreOp_norm_sq_le (M : ℕ) (v : Fin (M + 1) → ℚ) :
    gaussDot (hermCreOp M v) (hermCreOp M v) ≤ (M : ℚ) * gaussDot v v := by
  unfold gaussDot
  rw [Fin.sum_univ_succ, hermCreOp_zero]
  simp only [mul_zero, zero_add]
  have hle : (∑ j : Fin M, ((Fin.succ j : ℕ).factorial : ℚ) *
        hermCreOp M v (Fin.succ j) * hermCreOp M v (Fin.succ j)) ≤
      ∑ j : Fin M, (M : ℚ) * (((j : ℕ).factorial : ℚ) *
        v (Fin.castSucc j) * v (Fin.castSucc j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hermCreOp_succ]
    simp only [Fin.val_succ]
    rw [Nat.factorial_succ]
    push_cast
    have hjM : ((j : ℕ) + 1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast j.isLt
    have hf : (0 : ℚ) ≤ ((Nat.factorial (j : ℕ) : ℕ) : ℚ) := Nat.cast_nonneg _
    have hsq : 0 ≤ v (Fin.castSucc j) * v (Fin.castSucc j) := mul_self_nonneg _
    nlinarith [mul_nonneg hf hsq]
  refine hle.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
  rw [Fin.sum_univ_castSucc]
  have hlast : 0 ≤ ((Fin.last M : ℕ).factorial : ℚ) * v (Fin.last M) * v (Fin.last M) := by
    have hf : (0 : ℚ) ≤ ((Fin.last M : ℕ).factorial : ℚ) := Nat.cast_nonneg _
    nlinarith [mul_self_nonneg (v (Fin.last M))]
  exact le_add_of_nonneg_right hlast

/-- Explicit `gaussDot` operator bound `‖a_M v‖² ≤ M ‖v‖²`. -/
theorem hermAnnOp_norm_sq_le (M : ℕ) (v : Fin (M + 1) → ℚ) :
    gaussDot (hermAnnOp M v) (hermAnnOp M v) ≤ (M : ℚ) * gaussDot v v := by
  unfold gaussDot
  rw [Fin.sum_univ_castSucc, hermAnnOp_last]
  simp only [mul_zero, add_zero]
  have hle : (∑ j : Fin M, ((Fin.castSucc j : ℕ).factorial : ℚ) *
        hermAnnOp M v (Fin.castSucc j) * hermAnnOp M v (Fin.castSucc j)) ≤
      ∑ j : Fin M, (M : ℚ) * (((Fin.succ j : ℕ).factorial : ℚ) *
        v (Fin.succ j) * v (Fin.succ j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hermAnnOp_castSucc]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Nat.factorial_succ]
    push_cast
    have hjM : ((j : ℕ) + 1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast j.isLt
    let T : ℚ := ((Nat.factorial (j : ℕ) : ℕ) : ℚ) * (((j : ℕ) + 1 : ℚ) *
      (v (Fin.succ j) * v (Fin.succ j)))
    have hT0 : 0 ≤ T := by
      dsimp [T]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (mul_self_nonneg _))
    have hL : ((Nat.factorial (j : ℕ) : ℕ) : ℚ) * (((j : ℕ) + 1 : ℚ) * v (Fin.succ j)) *
        (((j : ℕ) + 1 : ℚ) * v (Fin.succ j)) = ((j : ℕ) + 1 : ℚ) * T := by
      dsimp [T]; ring
    have hR : (M : ℚ) * (((j : ℕ) + 1 : ℚ) * ((Nat.factorial (j : ℕ) : ℕ) : ℚ) *
        v (Fin.succ j) * v (Fin.succ j)) = (M : ℚ) * T := by
      dsimp [T]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hjM hT0
  refine hle.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
  rw [Fin.sum_univ_succ]
  have h0 : 0 ≤ (((0 : Fin (M + 1)).val).factorial : ℚ) * v 0 * v 0 := by
    have hf : (0 : ℚ) ≤ (((0 : Fin (M + 1)).val).factorial : ℚ) := Nat.cast_nonneg _
    nlinarith [mul_self_nonneg (v 0)]
  exact le_add_of_nonneg_left h0

/-! ## 5. Horizon-Change Invariance and Mehler Ceiling Suppression -/

/-- Canonical zero-padded embedding from horizon `M₁` into a larger horizon `M₂ ≥ M₁`. -/
def embedHorizon {M₁ M₂ : ℕ} (_hM : M₁ ≤ M₂) (v : Fin (M₁ + 1) → ℚ) :
    Fin (M₂ + 1) → ℚ :=
  fun k => if h : (k : ℕ) ≤ M₁ then v ⟨(k : ℕ), by omega⟩ else 0

theorem embedHorizon_apply_le {M₁ M₂ : ℕ} {hM : M₁ ≤ M₂} (v : Fin (M₁ + 1) → ℚ)
    {k : Fin (M₂ + 1)} (hk : (k : ℕ) ≤ M₁) :
    embedHorizon hM v k = v ⟨(k : ℕ), by omega⟩ :=
  dif_pos hk

theorem embedHorizon_apply_gt {M₁ M₂ : ℕ} {hM : M₁ ≤ M₂} (v : Fin (M₁ + 1) → ℚ)
    {k : Fin (M₂ + 1)} (hk : M₁ < (k : ℕ)) :
    embedHorizon hM v k = 0 :=
  dif_neg (Nat.not_le_of_gt hk)

/-- `embedHorizon` is an exact rational isometry for `gaussDot`. -/
theorem gaussDot_embedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (u v : Fin (M₁ + 1) → ℚ) :
    gaussDot (embedHorizon hM u) (embedHorizon hM v) = gaussDot u v := by
  unfold gaussDot
  let S₁ : Finset (Fin (M₂ + 1)) := Finset.univ.filter fun k => (k : ℕ) ≤ M₁
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (M₂ + 1)))
    (fun k => (k : ℕ) ≤ M₁)
    (fun k => ((k : ℕ).factorial : ℚ) * embedHorizon hM u k * embedHorizon hM v k)).symm
  have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin (M₂ + 1) => ¬ (k : ℕ) ≤ M₁),
      ((k : ℕ).factorial : ℚ) * embedHorizon hM u k * embedHorizon hM v k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hgt : M₁ < (k : ℕ) := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
    rw [embedHorizon_apply_gt u hgt]
    simp
  rw [hzero, add_zero] at hsplit
  rw [hsplit]
  symm
  refine Finset.sum_nbij'
    (fun j : Fin (M₁ + 1) => (⟨j, by omega⟩ : Fin (M₂ + 1)))
    (fun k : Fin (M₂ + 1) => if h : (k : ℕ) ≤ M₁ then (⟨k, by omega⟩ : Fin (M₁ + 1)) else 0)
    ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
  · intro k hk
    exact Finset.mem_univ _
  · intro j _
    ext
    simp [Nat.lt_succ_iff.mp j.isLt]
  · intro k hk
    have hle : (k : ℕ) ≤ M₁ := (Finset.mem_filter.mp hk).2
    ext
    simp [hle]
  · intro j _
    have hle : ((⟨j, by omega⟩ : Fin (M₂ + 1)) : ℕ) ≤ M₁ := by simp; omega
    rw [embedHorizon_apply_le u hle, embedHorizon_apply_le v hle]

/-- `embedHorizon` intertwines `hermAnnOp` with **zero approximation error** (no `O(1/M)` drift). -/
theorem hermAnnOp_embedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (v : Fin (M₁ + 1) → ℚ) :
    hermAnnOp M₂ (embedHorizon hM v) = embedHorizon hM (hermAnnOp M₁ v) := by
  ext k
  by_cases hk1 : (k : ℕ) < M₁
  · have hk2 : (k : ℕ) < M₂ := lt_of_lt_of_le hk1 hM
    have hle : (k : ℕ) ≤ M₁ := hk1.le
    have hsucc : (k : ℕ) + 1 ≤ M₁ := hk1
    rw [hermAnnOp, dif_pos hk2, embedHorizon_apply_le v hsucc, embedHorizon_apply_le _ hle]
    rw [hermAnnOp, dif_pos hk1]
  · by_cases hkeq : (k : ℕ) = M₁
    · have hgt : M₁ < (k : ℕ) + 1 := by omega
      have hle : (k : ℕ) ≤ M₁ := hkeq.le
      rw [embedHorizon_apply_le _ hle]
      unfold hermAnnOp
      rw [dif_neg hk1]
      split_ifs with hk2
      · rw [embedHorizon_apply_gt v hgt, mul_zero]
      · rfl
    · have hgt1 : M₁ < (k : ℕ) := by omega
      have hgt2 : M₁ < (k : ℕ) + 1 := by omega
      rw [embedHorizon_apply_gt _ hgt1]
      unfold hermAnnOp
      split_ifs with hk2
      · rw [embedHorizon_apply_gt v hgt2, mul_zero]
      · rfl

/-- `embedHorizon` intertwines `hermCreOp` identically whenever the ceiling component vanishes. -/
theorem hermCreOp_embedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (v : Fin (M₁ + 1) → ℚ)
    (hv : v (Fin.last M₁) = 0) :
    hermCreOp M₂ (embedHorizon hM v) = embedHorizon hM (hermCreOp M₁ v) := by
  ext k
  by_cases hk0 : (k : ℕ) = 0
  · have hle : (k : ℕ) ≤ M₁ := by omega
    rw [hermCreOp, dif_pos hk0, embedHorizon_apply_le _ hle, hermCreOp, dif_pos hk0]
  · by_cases hk1 : (k : ℕ) ≤ M₁
    · have hpred : (k : ℕ) - 1 ≤ M₁ := by omega
      rw [hermCreOp, dif_neg hk0, embedHorizon_apply_le v hpred, embedHorizon_apply_le _ hk1,
        hermCreOp, dif_neg hk0]
    · have hgt : M₁ < (k : ℕ) := by omega
      rw [embedHorizon_apply_gt _ hgt, hermCreOp, dif_neg hk0]
      by_cases hkeq : (k : ℕ) = M₁ + 1
      · have hpred : (k : ℕ) - 1 ≤ M₁ := by omega
        rw [embedHorizon_apply_le v hpred]
        have hlast : (⟨(k : ℕ) - 1, by omega⟩ : Fin (M₁ + 1)) = Fin.last M₁ :=
          Fin.ext (by simp; omega)
        rw [hlast, hv]
      · have hpred_gt : M₁ < (k : ℕ) - 1 := by omega
        rw [embedHorizon_apply_gt v hpred_gt]

/-- **Horizon-change invariance of the interior CCR:** changing `M₁` to any larger `M₂ ≥ M₁`
leaves the interior commutator `[a_M, a_M†]` strictly unchanged on all `k < M₁`. -/
theorem constant_ccr_horizon_invariant {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (v : Fin (M₁ + 1) → ℚ)
    {k : Fin (M₁ + 1)} (hk : (k : ℕ) < M₁) :
    (hermAnnOp M₂ (hermCreOp M₂ (embedHorizon hM v)) ⟨k, by omega⟩ -
      hermCreOp M₂ (hermAnnOp M₂ (embedHorizon hM v)) ⟨k, by omega⟩) =
      (hermAnnOp M₁ (hermCreOp M₁ v) k - hermCreOp M₁ (hermAnnOp M₁ v) k) := by
  have hk2 : ((⟨(k : ℕ), by omega⟩ : Fin (M₂ + 1)) : ℕ) < M₂ := lt_of_lt_of_le hk hM
  rw [constant_ccr_interior (embedHorizon hM v) hk2, constant_ccr_interior v hk]
  exact embedHorizon_apply_le (hM := hM) v hk.le

theorem hermMehler_selfAdjoint (M : ℕ) (ρ : ℚ) (u v : Fin (M + 1) → ℚ) :
    gaussDot (hermMehler M ρ u) v = gaussDot u (hermMehler M ρ v) := by
  unfold gaussDot hermMehler
  refine Finset.sum_congr rfl fun k _ => by ring

theorem hermMehler_comp (M : ℕ) (ρ₁ ρ₂ : ℚ) (v : Fin (M + 1) → ℚ) :
    hermMehler M ρ₁ (hermMehler M ρ₂ v) = hermMehler M (ρ₁ * ρ₂) v := by
  ext k
  simp [hermMehler, mul_pow, mul_assoc]

/-- Mehler semigroup intertwining `a_M T_ρ = ρ T_ρ a_M` over `ℚ`. -/
theorem hermAnnOp_hermMehler_comm (M : ℕ) (ρ : ℚ) (v : Fin (M + 1) → ℚ) :
    hermAnnOp M (hermMehler M ρ v) = fun k => ρ * hermMehler M ρ (hermAnnOp M v) k := by
  ext k
  by_cases hk : (k : ℕ) < M
  · simp [hermAnnOp, hermMehler, hk, pow_succ]
    ring
  · simp [hermAnnOp, hermMehler, hk]

/-- Mehler semigroup intertwining `T_ρ a_M† = ρ a_M† T_ρ` over `ℚ`. -/
theorem hermMehler_hermCreOp_comm (M : ℕ) (ρ : ℚ) (v : Fin (M + 1) → ℚ) :
    hermMehler M ρ (hermCreOp M v) = fun k => ρ * hermCreOp M (hermMehler M ρ v) k := by
  ext k
  unfold hermMehler hermCreOp
  split_ifs with hk
  · simp
  · have hsucc : (k : ℕ) - 1 + 1 = (k : ℕ) := by omega
    have hpow : ρ ^ (k : ℕ) = ρ * ρ ^ ((k : ℕ) - 1) := by
      conv_lhs => rw [← hsucc, pow_succ']
    rw [hpow]
    ring

/-- **Mehler suppression of the sole ceiling boundary term:** under `mehlerFeasEffect M (1 - β)`,
the boundary projector `|M⟩⟨M|` at the constant-CCR ceiling `k = M` has truth value at most
`1 / (1 + M β)`. -/
theorem constant_ccr_ceiling_mehler_suppressed (M : ℕ) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    (mehlerFeasEffect M (1 - β) (sub_nonneg.mpr h1.le) (by linarith)).truthVal
        (Pi.single (Fin.last M) 1) ≤
      1 / (1 + (M : ℝ) * β) := by
  rw [mehlerFeas_grade]
  exact one_sub_pow_le_inv h0 h1 M

/-! ## Support clearance at the constant-CCR ceiling

`softmodes.md` (2026-11-28 update) records the interior condition `L_occ + deg(H) ≤ M` as the
alternative to Mehler ceiling damping.  These two lemmas make it exact for creation words: `d`
applications of `a_M†` shift every grade up by exactly `d`, so a vector with no amplitude at
grade `k − d` has no amplitude at grade `k` after the word.  In particular a word of length
`d ≤ M` cannot leak into the ceiling grade `M` from an empty source grade. -/

/-- `d` applications of the creation operator shift grade `k` to grade `k − d` with no
    coefficient and no ceiling wrap, whenever `d ≤ k`. -/
theorem hermCreOp_iterate_apply {M d : ℕ} (hd : d ≤ M) (v : Fin (M + 1) → ℚ)
    (k : Fin (M + 1)) (hdk : d ≤ (k : ℕ)) :
    ((hermCreOp M)^[d]) v k = v ⟨(k : ℕ) - d, by omega⟩ := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      rw [hermCreOp]
      have hk0 : (k : ℕ) ≠ 0 := by omega
      simp [hk0]
      have hk1lt : (k : ℕ) - 1 < M + 1 := by omega
      have hkle : d ≤ (k : ℕ) - 1 := by omega
      rw [ih (by omega) ⟨(k : ℕ) - 1, hk1lt⟩ hkle]
      congr 1
      apply Fin.ext
      simp
      omega

/-- Interior support clearance: if grade `k − d` is empty, `d` creations leave grade `k` empty.
    This is the operator-level form of `L_occ + deg(H) ≤ M`, complementary to
    `constant_ccr_ceiling_mehler_suppressed`. -/
theorem hermCreOp_iterate_clearance {M d : ℕ} (hd : d ≤ M) (v : Fin (M + 1) → ℚ)
    (k : Fin (M + 1)) (hdk : d ≤ (k : ℕ)) (hv : v ⟨(k : ℕ) - d, by omega⟩ = 0) :
    ((hermCreOp M)^[d]) v k = 0 := by
  rw [hermCreOp_iterate_apply hd v k hdk, hv]

/-- The annihilation side: `d` applications of `a_M` read grade `k + d` with the exact
    rising-factorial coefficient `∏_{i<d} (k + i + 1)`.  Annihilation therefore never *raises*
    a grade, and in particular cannot leak amplitude into the ceiling. -/
theorem hermAnnOp_iterate_apply {M d k : ℕ} (hkd : k + d ≤ M) (v : Fin (M + 1) → ℚ) :
    ((hermAnnOp M)^[d]) v ⟨k, by omega⟩ =
      (∏ i ∈ Finset.range d, ((k + i + 1 : ℕ) : ℚ)) * v ⟨k + d, by omega⟩ := by
  induction d generalizing k v with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply]
      rw [ih (by omega : k + d ≤ M)]
      have hk1dlt : k + d < M := by omega
      simp only [hermAnnOp, dif_pos hk1dlt]
      rw [Finset.prod_range_succ]
      push_cast
      ring_nf

/-- Annihilation at the ceiling grade is identically zero, so no annihilation word can put
    amplitude at `k = M`; the only ceiling leak is through creations, covered above by
    `hermCreOp_iterate_clearance` and by the Mehler weight. -/
theorem hermAnnOp_ceiling_zero (M : ℕ) (v : Fin (M + 1) → ℚ) :
    hermAnnOp M v (Fin.last M) = 0 := by
  rw [hermAnnOp]
  simp

/-- One-step support preservation under annihilation: a vector vanishing strictly above grade
    `K` stays so after `a_M`.  This is the induction step for mixed ladder words. -/
theorem hermAnnOp_support_clear {M K : ℕ} (v : Fin (M + 1) → ℚ)
    (hv : ∀ k : Fin (M + 1), K < (k : ℕ) → v k = 0) :
    ∀ k : Fin (M + 1), K < (k : ℕ) → hermAnnOp M v k = 0 := by
  intro k hk
  rw [hermAnnOp]
  split_ifs with hklt
  · have hk1 : K < (k : ℕ) + 1 := by omega
    rw [mul_eq_zero_of_right]
    exact hv ⟨(k : ℕ) + 1, by omega⟩ hk1
  · rfl

/-- One-step support preservation under creation: vanishing above `K − 1` becomes vanishing
    above `K`.  Setting `K = M` is the ceiling-clearance condition for one creation. -/
theorem hermCreOp_support_clear {M K : ℕ} (hK : 0 < K) (v : Fin (M + 1) → ℚ)
    (hv : ∀ k : Fin (M + 1), K - 1 < (k : ℕ) → v k = 0) :
    ∀ k : Fin (M + 1), K < (k : ℕ) → hermCreOp M v k = 0 := by
  intro k hk
  rw [hermCreOp]
  have hk0 : (k : ℕ) ≠ 0 := by omega
  simp [hk0]
  have hk1lt : (k : ℕ) - 1 < M + 1 := by omega
  have hlt : K - 1 < (k : ℕ) - 1 := by omega
  exact hv ⟨(k : ℕ) - 1, hk1lt⟩ hlt

/-- Action of a mixed ladder word on `Fin (M + 1) → ℚ`: `true` is one creation `a_M†`,
    `false` one annihilation `a_M`, applied left to right. -/
def ladderWordApply (M : ℕ) : List Bool → (Fin (M + 1) → ℚ) → Fin (M + 1) → ℚ
  | [], v => v
  | true :: w, v => ladderWordApply M w (hermCreOp M v)
  | false :: w, v => ladderWordApply M w (hermAnnOp M v)

/-- Mixed-word support clearance: a word with `c` creations maps a vector vanishing above
    grade `K` to one vanishing above `K + c`, provided `K + c ≤ M`.  This is the induction
    assembled from the one-step lemmas, and it is the operator-level form of the 2026-11-28
    `softmodes.md` clearance condition for arbitrary ladder words (not just pure creation runs). -/
theorem ladderWord_support (M K : ℕ) (w : List Bool) (v : Fin (M + 1) → ℚ)
    (hv : ∀ k : Fin (M + 1), K < (k : ℕ) → v k = 0)
    (hbound : K + w.count true ≤ M) :
    ∀ k : Fin (M + 1), K + w.count true < (k : ℕ) → ladderWordApply M w v k = 0 := by
  induction w generalizing K v with
  | nil =>
      simpa using hv
  | cons b w ih =>
      cases b with
      | false =>
          have hsupp : ∀ k : Fin (M + 1), K < (k : ℕ) → hermAnnOp M v k = 0 :=
            hermAnnOp_support_clear v hv
          simpa using ih K (hermAnnOp M v) hsupp hbound
      | true =>
          have hsupp : ∀ k : Fin (M + 1), K + 1 < (k : ℕ) → hermCreOp M v k = 0 :=
            hermCreOp_support_clear (by omega : 0 < K + 1) v (by
              intro k hk
              exact hv k (by omega))
          have hb0 : K + (w.count true + 1) ≤ M := by simpa using hbound
          have hb : K + 1 + w.count true ≤ M := by omega
          have hres := ih (K + 1) (hermCreOp M v) hsupp hb
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

/-- Ceiling clearance for mixed words: if `K + (#creations) < M` and the input is empty above
    `K`, the word has no amplitude at the ceiling grade `M`.  This is the exact alternative to
    Mehler ceiling damping for ladder words; nonlinear/iterated operators still need their own
    check. -/
theorem ladderWord_ceiling_clear (M K : ℕ) (w : List Bool) (v : Fin (M + 1) → ℚ)
    (hv : ∀ k : Fin (M + 1), K < (k : ℕ) → v k = 0)
    (hbound : K + w.count true < M) :
    ladderWordApply M w v (Fin.last M) = 0 := by
  have hle : K + w.count true ≤ M := le_of_lt hbound
  exact ladderWord_support M K w v hv hle (Fin.last M) (by simpa using hbound)

/-- A polynomial of ladder operators as a finite linear combination of words: `true` is one
    creation, `false` one annihilation.  This is the concrete finite object whose production
    degree is `deg(H)` in the `softmodes.md` clearance condition. -/
def ladderPolyApply (M : ℕ) : List (ℚ × List Bool) → (Fin (M + 1) → ℚ) → Fin (M + 1) → ℚ
  | [], _ => 0
  | (a, w) :: p, v => fun k => a * ladderWordApply M w v k + ladderPolyApply M p v k

private lemma support_mono {M K c0 c : ℕ} (hc : c0 ≤ c) (f : Fin (M + 1) → ℚ)
    (hf : ∀ k : Fin (M + 1), K + c0 < (k : ℕ) → f k = 0) :
    ∀ k : Fin (M + 1), K + c < (k : ℕ) → f k = 0 := by
  intro k hk
  exact hf k (by omega)

/-- Polynomial support clearance: if every word of the polynomial has at most `c` creations
    and the input vanishes above `K`, the output vanishes above `K + c`.  This lifts the
    word-level result to the finite linear combinations used for an operator `H` of degree
    `deg(H) ≤ c`, exactly the `L_occ + deg(H) ≤ M` condition on the ceiling. -/
theorem ladderPoly_support (M K c : ℕ) (p : List (ℚ × List Bool)) (v : Fin (M + 1) → ℚ)
    (hp : ∀ x ∈ p, x.2.count true ≤ c)
    (hv : ∀ k : Fin (M + 1), K < (k : ℕ) → v k = 0)
    (hbound : K + c ≤ M) :
    ∀ k : Fin (M + 1), K + c < (k : ℕ) → ladderPolyApply M p v k = 0 := by
  induction p with
  | nil => intro k hk; rfl
  | cons x p ih =>
      intro k hk
      simp only [ladderPolyApply]
      have hxw : x.2.count true ≤ c := hp x (by simp)
      have hxb : K + x.2.count true ≤ M := (Nat.add_le_add_left hxw K).trans hbound
      have hword := ladderWord_support M K x.2 v hv hxb
      have hword' : ∀ k : Fin (M + 1), K + c < (k : ℕ) → ladderWordApply M x.2 v k = 0 :=
        support_mono hxw _ hword
      have hp' : ∀ y ∈ p, y.2.count true ≤ c := by
        intro y hy
        exact hp y (by simp [hy])
      rw [hword' k hk, ih hp' k hk]
      ring

/-- A polynomial of ladder words of production degree `c` has no ceiling amplitude when
    `K + c < M` and the input is empty above `K`. -/
theorem ladderPoly_ceiling_clear (M K c : ℕ) (p : List (ℚ × List Bool)) (v : Fin (M + 1) → ℚ)
    (hp : ∀ x ∈ p, x.2.count true ≤ c)
    (hv : ∀ k : Fin (M + 1), K < (k : ℕ) → v k = 0)
    (hbound : K + c < M) :
    ladderPolyApply M p v (Fin.last M) = 0 := by
  have hle : K + c ≤ M := le_of_lt hbound
  exact ladderPoly_support M K c p v hp hv hle (Fin.last M) (by simpa using hbound)


/-! ## Composition and iteration of ladder polynomials

The 2026-11-28 `softmodes.md` caveat concerns an *iterated nonlinear* operator leaking amplitude
to grade `M`.  This section closes it for the finite ladder-polynomial model: ladder words and
their finite `ℚ`-linear combinations are closed under composition, the production degree adds,
and hence `d` iterations of a degree-`c` polynomial have degree `d·c`.  Together with the support
lemmas above, `L_occ + d·deg(H) < M` then excludes any ceiling amplitude. -/

/-- The creation operator is additive on functions. -/
theorem hermCreOp_add (M : ℕ) (u v : Fin (M + 1) → ℚ) :
    hermCreOp M (fun k => u k + v k) = fun k => hermCreOp M u k + hermCreOp M v k := by
  ext k
  simp only [hermCreOp]
  split_ifs <;> simp

theorem hermCreOp_smul (M : ℕ) (a : ℚ) (v : Fin (M + 1) → ℚ) :
    hermCreOp M (fun k => a * v k) = fun k => a * hermCreOp M v k := by
  ext k
  simp only [hermCreOp]
  split_ifs <;> ring

theorem hermAnnOp_add (M : ℕ) (u v : Fin (M + 1) → ℚ) :
    hermAnnOp M (fun k => u k + v k) = fun k => hermAnnOp M u k + hermAnnOp M v k := by
  ext k
  simp only [hermAnnOp]
  split_ifs <;> ring

theorem hermAnnOp_smul (M : ℕ) (a : ℚ) (v : Fin (M + 1) → ℚ) :
    hermAnnOp M (fun k => a * v k) = fun k => a * hermAnnOp M v k := by
  ext k
  simp only [hermAnnOp]
  split_ifs <;> ring

theorem ladderWordApply_add (M : ℕ) (w : List Bool) (u v : Fin (M + 1) → ℚ) :
    ladderWordApply M w (fun k => u k + v k) =
      fun k => ladderWordApply M w u k + ladderWordApply M w v k := by
  induction w generalizing u v with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false =>
          rw [ladderWordApply, ladderWordApply, ladderWordApply, hermAnnOp_add]
          exact ih (hermAnnOp M u) (hermAnnOp M v)
      | true =>
          rw [ladderWordApply, ladderWordApply, ladderWordApply, hermCreOp_add]
          exact ih (hermCreOp M u) (hermCreOp M v)

theorem ladderWordApply_smul (M : ℕ) (w : List Bool) (a : ℚ) (v : Fin (M + 1) → ℚ) :
    ladderWordApply M w (fun k => a * v k) = fun k => a * ladderWordApply M w v k := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false =>
          rw [ladderWordApply, ladderWordApply, hermAnnOp_smul]
          exact ih (hermAnnOp M v)
      | true =>
          rw [ladderWordApply, ladderWordApply, hermCreOp_smul]
          exact ih (hermCreOp M v)

theorem ladderWordApply_zero (M : ℕ) (w : List Bool) :
    ladderWordApply M w (0 : Fin (M + 1) → ℚ) = 0 := by
  simpa using ladderWordApply_smul M w 0 (0 : Fin (M + 1) → ℚ)

theorem word_append (M : ℕ) (w u : List Bool) (v : Fin (M + 1) → ℚ) :
    ladderWordApply M (w ++ u) v = ladderWordApply M u (ladderWordApply M w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false => simpa [ladderWordApply] using ih (hermAnnOp M v)
      | true => simpa [ladderWordApply] using ih (hermCreOp M v)

theorem polyApply_append (M : ℕ) (p q : List (ℚ × List Bool)) (v : Fin (M + 1) → ℚ) (k) :
    ladderPolyApply M (p ++ q) v k = ladderPolyApply M p v k + ladderPolyApply M q v k := by
  induction p with
  | nil => simp [ladderPolyApply]
  | cons x p ih =>
      simp only [ladderPolyApply, List.cons_append]
      rw [ih]
      ring

/-- Composition of ladder polynomials: `polyComp p q` applies `p` first and `q` second, by
    concatenating the words of every pair and multiplying their rational coefficients. -/
def polyComp (p q : List (ℚ × List Bool)) : List (ℚ × List Bool) :=
  q.flatMap (fun x => p.map (fun y => (x.1 * y.1, y.2 ++ x.2)))

private theorem polyComp_map (M : ℕ) (p : List (ℚ × List Bool)) (b : ℚ × List Bool)
    (v : Fin (M + 1) → ℚ) (k) :
    ladderPolyApply M (p.map (fun y => (b.1 * y.1, y.2 ++ b.2))) v k =
      b.1 * ladderWordApply M b.2 (ladderPolyApply M p v) k := by
  induction p with
  | nil => simp [ladderPolyApply, ladderWordApply_zero]
  | cons a p ih =>
      simp only [List.map_cons, ladderPolyApply]
      rw [ih]
      rw [word_append]
      rw [ladderWordApply_add, ladderWordApply_smul]
      ring

/-- Composition is exact at the level of the applied operator:
    `ladderPolyApply (polyComp p q) v = ladderPolyApply q (ladderPolyApply p v)`. -/
theorem polyComp_apply (M : ℕ) (p q : List (ℚ × List Bool)) (v : Fin (M + 1) → ℚ) :
    ladderPolyApply M (polyComp p q) v = ladderPolyApply M q (ladderPolyApply M p v) := by
  induction q with
  | nil => rfl
  | cons x q ih =>
      funext k
      change ladderPolyApply M ((p.map (fun y => (x.1 * y.1, y.2 ++ x.2))) ++ polyComp p q) v k = _
      rw [polyApply_append, polyComp_map, ih]
      rfl

/-- Production degree is additive under composition: if `p` has at most `cp` creations per word
    and `q` at most `cq`, the composed polynomial has at most `cp + cq`. -/
theorem polyComp_degree (p q : List (ℚ × List Bool)) (cp cq : ℕ)
    (hp : ∀ x ∈ p, x.2.count true ≤ cp) (hq : ∀ x ∈ q, x.2.count true ≤ cq) :
    ∀ x ∈ polyComp p q, x.2.count true ≤ cp + cq := by
  intro x hx
  rw [polyComp] at hx
  rcases List.mem_flatMap.mp hx with ⟨b, hbq, hxb⟩
  rcases List.mem_map.mp hxb with ⟨a, hap, hax⟩
  rw [← hax, List.count_append]
  exact Nat.add_le_add (hp a hap) (hq b hbq)


/-- The `d`-fold iterate of a ladder polynomial, with the identity polynomial at `d = 0`. -/
def polyIter (p : List (ℚ × List Bool)) : ℕ → List (ℚ × List Bool)
  | 0 => [(1, [])]
  | d + 1 => polyComp p (polyIter p d)

/-- Iteration multiplies the production degree by the number of steps. -/
theorem polyIter_degree (p : List (ℚ × List Bool)) (c d : ℕ)
    (hp : ∀ x ∈ p, x.2.count true ≤ c) :
    ∀ x ∈ polyIter p d, x.2.count true ≤ d * c := by
  induction d with
  | zero =>
      intro x hx
      simp [polyIter] at hx
      subst x
      simp
  | succ d ih =>
      intro x hx
      have h := polyComp_degree p (polyIter p d) c (d * c) hp ih x hx
      simpa [Nat.succ_mul, Nat.add_comm] using h

/-- Iterated ceiling clearance: `K + d·deg(H) < M` rules out any ceiling amplitude after `d`
    iterations, closing the iterated-operator caveat at the ladder-polynomial level. -/
theorem polyIter_ceiling_clear (M K c d : ℕ) (p : List (ℚ × List Bool))
    (v : Fin (M + 1) → ℚ) (hp : ∀ x ∈ p, x.2.count true ≤ c)
    (hv : ∀ k : Fin (M + 1), K < (k : ℕ) → v k = 0)
    (hbound : K + d * c < M) :
    ladderPolyApply M (polyIter p d) v (Fin.last M) = 0 := by
  exact ladderPoly_ceiling_clear M K (d * c) (polyIter p d) v
    (polyIter_degree p c d hp) hv hbound

/-! ## Ladder words and horizon embedding

The two one-step intertwining lemmas `hermAnnOp_embedHorizon` and
`hermCreOp_embedHorizon` (the latter needing an empty ceiling grade) lift to arbitrary ladder
words when the input has enough support clearance.  This is the operator-level form of the
2026-11-28 `softmodes.md` condition: a word with `c` creations embeds exactly from horizon `M₁`
to `M₂ ≥ M₁`, provided the source vanishes above grade `M₁ − c`. -/

/-- Intertwining with an explicit creation budget `c`: the induction step uses the one-step
    creation/annihilation intertwining lemmas and the support preservation lemmas. -/
theorem ladderWordApply_embedHorizon_aux {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (w : List Bool) (v : Fin (M₁ + 1) → ℚ) (c : ℕ)
    (hcM : c ≤ M₁) (hc : w.count true ≤ c)
    (hsupp : ∀ k : Fin (M₁ + 1), M₁ - c < (k : ℕ) → v k = 0) :
    ladderWordApply M₂ w (embedHorizon hM v) =
      embedHorizon hM (ladderWordApply M₁ w v) := by
  induction w generalizing v c with
  | nil =>
      simp [ladderWordApply]
  | cons b w ih =>
      cases b with
      | false =>
          have hc' : w.count true ≤ c := by simpa using hc
          have hsupp' : ∀ k : Fin (M₁ + 1), M₁ - c < (k : ℕ) → hermAnnOp M₁ v k = 0 :=
            hermAnnOp_support_clear v hsupp
          rw [ladderWordApply, hermAnnOp_embedHorizon hM v]
          exact ih (hermAnnOp M₁ v) c hcM hc' hsupp'
      | true =>
          have hc' : w.count true + 1 ≤ c := by simpa using hc
          have hcpos : 0 < c := by
            have h1 : 1 ≤ w.count true + 1 := Nat.succ_le_succ (Nat.zero_le _)
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (h1.trans hc')
          have hclast : v (Fin.last M₁) = 0 := by
            apply hsupp (Fin.last M₁)
            simp
            omega
          have hKpos : 0 < M₁ - (c - 1) := by omega
          have hKpred : M₁ - (c - 1) - 1 = M₁ - c := by omega
          have hsuppK : ∀ k : Fin (M₁ + 1), M₁ - (c - 1) - 1 < (k : ℕ) → v k = 0 := by
            intro k hk
            apply hsupp k
            rwa [hKpred] at hk
          have hsupp' : ∀ k : Fin (M₁ + 1), M₁ - (c - 1) < (k : ℕ) →
              hermCreOp M₁ v k = 0 := hermCreOp_support_clear hKpos v hsuppK
          have hc'' : w.count true ≤ c - 1 := by omega
          have hcM' : c - 1 ≤ M₁ := by omega
          simp only [ladderWordApply]
          rw [hermCreOp_embedHorizon hM v hclast]
          exact ih (hermCreOp M₁ v) (c - 1) hcM' hc'' hsupp'

/-- A ladder word with `c = w.count true` creations intertwines `embedHorizon` exactly once the
    source is cleared below grade `M₁ − c`. -/
theorem ladderWordApply_embedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (w : List Bool) (v : Fin (M₁ + 1) → ℚ) (hcM : w.count true ≤ M₁)
    (hsupp : ∀ k : Fin (M₁ + 1), M₁ - w.count true < (k : ℕ) → v k = 0) :
    ladderWordApply M₂ w (embedHorizon hM v) =
      embedHorizon hM (ladderWordApply M₁ w v) := by
  exact ladderWordApply_embedHorizon_aux hM w v (w.count true) hcM (le_refl _) hsupp

/-! ## Ladder polynomials and horizon embedding

The word-level embedding intertwining lifts to finite `ℚ`-linear combinations of words: with a
creation budget `c` and source clearance above grade `M₁ − c`, a ladder polynomial commutes with
`embedHorizon`.  The two elementary facts used are the pointwise additivity and `ℚ`-homogeneity
of the zero-padded embedding. -/

/-- The zero-padded embedding is additive pointwise. -/
lemma embedHorizon_add {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (u v : Fin (M₁ + 1) → ℚ) :
    embedHorizon hM (fun k => u k + v k) =
      fun k => embedHorizon hM u k + embedHorizon hM v k := by
  ext k
  by_cases hk : (k : ℕ) ≤ M₁
  · rw [embedHorizon_apply_le _ hk, embedHorizon_apply_le _ hk, embedHorizon_apply_le _ hk]
  · rw [embedHorizon_apply_gt _ (by omega : M₁ < (k : ℕ)),
        embedHorizon_apply_gt _ (by omega : M₁ < (k : ℕ)),
        embedHorizon_apply_gt _ (by omega : M₁ < (k : ℕ))]
    ring

/-- The zero-padded embedding is `ℚ`-homogeneous pointwise. -/
lemma embedHorizon_smul {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (a : ℚ) (v : Fin (M₁ + 1) → ℚ) :
    embedHorizon hM (fun k => a * v k) = fun k => a * embedHorizon hM v k := by
  ext k
  by_cases hk : (k : ℕ) ≤ M₁
  · rw [embedHorizon_apply_le _ hk, embedHorizon_apply_le _ hk]
  · rw [embedHorizon_apply_gt _ (by omega : M₁ < (k : ℕ)),
        embedHorizon_apply_gt _ (by omega : M₁ < (k : ℕ))]
    ring

/-- A ladder polynomial whose words each use at most `c` creations intertwines `embedHorizon`
    exactly, provided the source vanishes above grade `M₁ − c`.  This is the polynomial-level
    counterpart of `ladderWordApply_embedHorizon_aux`. -/
theorem ladderPolyApply_embedHorizon_aux {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (p : List (ℚ × List Bool)) (v : Fin (M₁ + 1) → ℚ) (c : ℕ)
    (hcM : c ≤ M₁) (hp : ∀ x ∈ p, x.2.count true ≤ c)
    (hsupp : ∀ k : Fin (M₁ + 1), M₁ - c < (k : ℕ) → v k = 0) :
    ladderPolyApply M₂ p (embedHorizon hM v) =
      embedHorizon hM (ladderPolyApply M₁ p v) := by
  induction p with
  | nil =>
      have hzero : embedHorizon hM (0 : Fin (M₁ + 1) → ℚ) = 0 := by
        simpa using (embedHorizon_smul hM 0 (0 : Fin (M₁ + 1) → ℚ))
      simpa [ladderPolyApply] using hzero.symm
  | cons x p ih =>
      have hx : x.2.count true ≤ c := hp x (by simp)
      have hp' : ∀ y ∈ p, y.2.count true ≤ c := by
        intro y hy
        exact hp y (by simp [hy])
      have hword := ladderWordApply_embedHorizon_aux hM x.2 v c hcM hx hsupp
      have hrest := ih hp'
      simp only [ladderPolyApply]
      rw [hword, hrest]
      rw [embedHorizon_add, embedHorizon_smul]

/-- Composition of ladder polynomials intertwines `embedHorizon` when the total production
    degree `cp + cq` is cleared below the ceiling: embed the first polynomial, use polynomial
    support clearance to feed the second its own budget, then embed the second. -/
theorem ladderPolyComp_embedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (p q : List (ℚ × List Bool)) (cp cq : ℕ) (hcM : cp + cq ≤ M₁)
    (hp : ∀ x ∈ p, x.2.count true ≤ cp) (hq : ∀ x ∈ q, x.2.count true ≤ cq)
    (v : Fin (M₁ + 1) → ℚ)
    (hsupp : ∀ k : Fin (M₁ + 1), M₁ - (cp + cq) < (k : ℕ) → v k = 0) :
    ladderPolyApply M₂ (polyComp p q) (embedHorizon hM v) =
      embedHorizon hM (ladderPolyApply M₁ (polyComp p q) v) := by
  rw [polyComp_apply, polyComp_apply]
  have hcpM : cp ≤ M₁ := by omega
  have hcqM : cq ≤ M₁ := by omega
  have hsuppp : ∀ k : Fin (M₁ + 1), M₁ - cp < (k : ℕ) → v k = 0 := by
    intro k hk
    exact hsupp k (by omega)
  have hpemb := ladderPolyApply_embedHorizon_aux hM p v cp hcpM hp hsuppp
  have hle : M₁ - (cp + cq) + cp ≤ M₁ := by omega
  have hpsupp := ladderPoly_support M₁ (M₁ - (cp + cq)) cp p v hp hsupp hle
  have hk_eq : M₁ - (cp + cq) + cp = M₁ - cq := by omega
  have hsuppq : ∀ k : Fin (M₁ + 1), M₁ - cq < (k : ℕ) →
      ladderPolyApply M₁ p v k = 0 := by
    intro k hk
    apply hpsupp k
    rwa [hk_eq]
  have hqemb := ladderPolyApply_embedHorizon_aux hM q (ladderPolyApply M₁ p v) cq hcqM hq hsuppq
  rw [hpemb, hqemb]

/-- Iteration capstone: `d` iterations of a production-degree-`c` ladder polynomial intertwine
    `embedHorizon` when the source is cleared above grade `M₁ − d·c`.  The induction embeds the
    first factor, uses `ladderPoly_support` to obtain the clearance needed by the remaining `d−1`
    iterations, and applies the IH. -/
theorem polyIter_embedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (p : List (ℚ × List Bool)) (c d : ℕ) (hp : ∀ x ∈ p, x.2.count true ≤ c)
    (v : Fin (M₁ + 1) → ℚ) (hclear : d * c ≤ M₁)
    (hsupp : ∀ k : Fin (M₁ + 1), M₁ - d * c < (k : ℕ) → v k = 0) :
    ladderPolyApply M₂ (polyIter p d) (embedHorizon hM v) =
      embedHorizon hM (ladderPolyApply M₁ (polyIter p d) v) := by
  induction d generalizing v with
  | zero =>
      ext k
      simp [polyIter, ladderPolyApply, ladderWordApply]
  | succ d ih =>
      have htotal : (d + 1) * c = c + d * c := by
        rw [Nat.succ_mul, Nat.add_comm]
      have hclear' : c + d * c ≤ M₁ := by rwa [← htotal]
      have hcM : c ≤ M₁ := by omega
      have hclear_d : d * c ≤ M₁ := by omega
      have hsupp_p : ∀ k : Fin (M₁ + 1), M₁ - c < (k : ℕ) → v k = 0 := by
        intro k hk
        exact hsupp k (by omega)
      have hpemb := ladderPolyApply_embedHorizon_aux hM p v c hcM hp hsupp_p
      have hK : M₁ - (d + 1) * c + c ≤ M₁ := by omega
      have hpsupp0 := ladderPoly_support M₁ (M₁ - (d + 1) * c) c p v hp hsupp hK
      have hk_le : M₁ - (d + 1) * c + c ≤ M₁ - d * c := by
        rw [htotal]
        omega
      have hpsupp : ∀ k : Fin (M₁ + 1), M₁ - d * c < (k : ℕ) →
          ladderPolyApply M₁ p v k = 0 := by
        intro k hk
        exact hpsupp0 k (lt_of_le_of_lt hk_le hk)
      unfold polyIter
      rw [polyComp_apply, polyComp_apply]
      rw [hpemb]
      exact ih (v := ladderPolyApply M₁ p v) hclear_d hpsupp

/-! ## Adjoints of ladder words

The one-step adjoint relation `gaussDot_hermCreOp_eq_hermAnnOp` lifts to arbitrary words: the
adjoint of a word is the reversed word with creation and annihilation swapped.  This is the
finite-horizon `ℚ` analogue of the adjoint of a product of operators. -/

/-- Annihilation is the `gaussDot` adjoint of creation, by symmetry of `gaussDot`. -/
lemma gaussDot_hermAnnOp_eq_hermCreOp (M : ℕ) (u v : Fin (M + 1) → ℚ) :
    gaussDot (hermAnnOp M u) v = gaussDot u (hermCreOp M v) := by
  rw [gaussDot_symm u (hermCreOp M v)]
  rw [gaussDot_hermCreOp_eq_hermAnnOp]
  rw [gaussDot_symm (hermAnnOp M u) v]

/-- Word application is a left action: applying `w₁` then `w₂` is applying `w₁ ++ w₂`. -/
lemma ladderWordApply_append (M : ℕ) (w₁ w₂ : List Bool) (v : Fin (M + 1) → ℚ) :
    ladderWordApply M (w₁ ++ w₂) v = ladderWordApply M w₂ (ladderWordApply M w₁ v) := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false => exact ih (hermAnnOp M v)
      | true => exact ih (hermCreOp M v)

/-- A ladder word's `gaussDot` adjoint is the reversed word with each letter flipped:
    `true` (creation) ↔ `false` (annihilation). -/
lemma gaussDot_ladderWordApply_flip (M : ℕ) (w : List Bool) (u v : Fin (M + 1) → ℚ) :
    gaussDot (ladderWordApply M w u) v =
      gaussDot u (ladderWordApply M (w.reverse.map Bool.not) v) := by
  induction w generalizing u v with
  | nil => simp [ladderWordApply]
  | cons b w ih =>
      cases b with
      | false =>
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            Bool.not_false]
          change gaussDot (ladderWordApply M w (hermAnnOp M u)) v = _
          rw [ladderWordApply_append]
          rw [ih (hermAnnOp M u) v]
          rw [gaussDot_hermAnnOp_eq_hermCreOp]
          rfl
      | true =>
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            Bool.not_true]
          change gaussDot (ladderWordApply M w (hermCreOp M u)) v = _
          rw [ladderWordApply_append]
          rw [ih (hermCreOp M u) v]
          rw [gaussDot_hermCreOp_eq_hermAnnOp]
          rfl

/-! ## Adjoints of ladder polynomials

The `gaussDot` pairing is bilinear over `ℚ`, so the word adjoint lifts to finite linear
combinations: `flipPoly` reverses and flips each word, leaving its rational coefficient fixed. -/

/-- `gaussDot` is additive in its first argument. -/
lemma gaussDot_add_left {M : ℕ} (u₁ u₂ v : Fin (M + 1) → ℚ) :
    gaussDot (fun k => u₁ k + u₂ k) v = gaussDot u₁ v + gaussDot u₂ v := by
  unfold gaussDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- `gaussDot` is `ℚ`-homogeneous in its first argument. -/
lemma gaussDot_smul_left {M : ℕ} (a : ℚ) (u v : Fin (M + 1) → ℚ) :
    gaussDot (fun k => a * u k) v = a * gaussDot u v := by
  unfold gaussDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- `gaussDot` is additive in its second argument, by symmetry. -/
lemma gaussDot_add_right {M : ℕ} (u v₁ v₂ : Fin (M + 1) → ℚ) :
    gaussDot u (fun k => v₁ k + v₂ k) = gaussDot u v₁ + gaussDot u v₂ := by
  rw [gaussDot_symm, gaussDot_add_left, gaussDot_symm u v₁, gaussDot_symm u v₂]

/-- `gaussDot` is `ℚ`-homogeneous in its second argument, by symmetry. -/
lemma gaussDot_smul_right {M : ℕ} (a : ℚ) (u v : Fin (M + 1) → ℚ) :
    gaussDot u (fun k => a * v k) = a * gaussDot u v := by
  rw [gaussDot_symm, gaussDot_smul_left, gaussDot_symm u v]

/-- The adjoint of a ladder polynomial: flip each word, keep its rational coefficient. -/
def flipPoly (p : List (ℚ × List Bool)) : List (ℚ × List Bool) :=
  p.map (fun x => (x.1, x.2.reverse.map Bool.not))

/-- The `gaussDot` adjoint of a ladder polynomial is `flipPoly p`. -/
lemma gaussDot_ladderPolyApply_flip (M : ℕ) (p : List (ℚ × List Bool))
    (u v : Fin (M + 1) → ℚ) :
    gaussDot (ladderPolyApply M p u) v = gaussDot u (ladderPolyApply M (flipPoly p) v) := by
  induction p with
  | nil => simp [ladderPolyApply, flipPoly, gaussDot]
  | cons x p ih =>
      simp only [ladderPolyApply, flipPoly, List.map_cons]
      rw [gaussDot_add_left]
      rw [gaussDot_smul_left]
      rw [gaussDot_ladderWordApply_flip]
      rw [ih]
      rw [gaussDot_add_right, gaussDot_smul_right]
      simp [flipPoly]

/-! ## Involution of the adjoint map

Reversing and flipping a word twice is the identity, hence `flipPoly` is an involution and the
`gaussDot` adjoint of a ladder polynomial is involutive. -/

/-- Reversing and flipping a `List Bool` twice is the identity. -/
lemma word_flip_flip (w : List Bool) :
    (w.reverse.map Bool.not).reverse.map Bool.not = w := by
  simp [Function.comp_def]

/-- `flipPoly` is an involution on ladder polynomials. -/
lemma flipPoly_flip (p : List (ℚ × List Bool)) : flipPoly (flipPoly p) = p := by
  simp [flipPoly, Function.comp_def]

/-- Taking the `gaussDot` adjoint twice returns the original polynomial. -/
lemma gaussDot_ladderPolyApply_flip_flip (M : ℕ) (p : List (ℚ × List Bool))
    (u v : Fin (M + 1) → ℚ) :
    gaussDot (ladderPolyApply M (flipPoly (flipPoly p)) u) v =
      gaussDot (ladderPolyApply M p u) v := by
  rw [flipPoly_flip]

/-- The adjoint polynomial's production degree is bounded by the annihilation degree of the
    original: flipping a word turns `false`s into `true`s. -/
lemma flipPoly_degree (p : List (ℚ × List Bool)) (c : ℕ)
    (hp : ∀ x ∈ p, x.2.count false ≤ c) :
    ∀ x ∈ flipPoly p, x.2.count true ≤ c := by
  intro x hx
  rw [flipPoly] at hx
  rcases List.mem_map.mp hx with ⟨y, hyp, rfl⟩
  have hcnt : (y.2.reverse.map Bool.not).count true = y.2.count false := by
    rw [show (y.2.reverse.map Bool.not).count true = y.2.reverse.count false by
      induction y.2.reverse with
      | nil => rfl
      | cons b tl ih => cases b <;> simp [ih]]
    simp
  rw [hcnt]
  exact hp y hyp

/-! ## Section 6: 2M-Dimensional Mirrored-Tent Gegenbauer–Hermite Ladder -/

/-- Symmetric tent transition weights on `0, …, 2M - 1`: ascending `k + 1` on `k < M`
and descending `2M - 1 - k` on `M ≤ k < 2M - 1`, terminating with `0` at `2M - 1`. -/
def tentWeight (M k : ℕ) : ℕ :=
  if k < 2 * M - 1 then min (k + 1) (2 * M - 1 - k) else 0

lemma tentWeight_physical {M k : ℕ} (hk : k < M) :
    tentWeight M k = k + 1 := by
  unfold tentWeight
  rw [if_pos (by omega)]
  exact min_eq_left (by omega)

lemma tentWeight_mirror {M k : ℕ} (hM : M ≤ k) (hk : k < 2 * M - 1) :
    tentWeight M k = 2 * M - 1 - k := by
  unfold tentWeight
  rw [if_pos hk]
  exact min_eq_right (by omega)

lemma tentWeight_top (M : ℕ) :
    tentWeight M (2 * M - 1) = 0 := by
  unfold tentWeight
  simp

lemma tentWeight_symm {M k : ℕ} (hk : k < 2 * M - 1) :
    tentWeight M (2 * M - 2 - k) = tentWeight M k := by
  unfold tentWeight
  rw [if_pos (by omega), if_pos hk]
  have h1 : 2 * M - 2 - k + 1 = 2 * M - 1 - k := by omega
  have h2 : 2 * M - 1 - (2 * M - 2 - k) = k + 1 := by omega
  rw [h1, h2, min_comm]

lemma tentWeight_le (M k : ℕ) : tentWeight M k ≤ M := by
  unfold tentWeight
  split_ifs with hk
  · omega
  · omega

lemma tentWeight_pos {M k : ℕ} (hk : k < 2 * M - 1) : 0 < tentWeight M k := by
  unfold tentWeight
  rw [if_pos hk]
  omega

/-- Mirrored Gegenbauer squared ladder weights on `0, …, 2M - 1`: exact
`gegenbauerLadderSq lam k` on `k < M` and mirrored `2M - 2 - k` on `M ≤ k < 2M - 1`. -/
def tentGegenbauerLadderSq (lam : ℚ) (M k : ℕ) : ℚ :=
  if k < M then gegenbauerLadderSq lam k
  else if k < 2 * M - 1 then gegenbauerLadderSq lam (2 * M - 2 - k)
  else 0

/-- Diagonal of the mirrored finite-sphere Gegenbauer commutator `[a_{λ,M}, a_{λ,M}†]`
on `Fin (2 * M)`. -/
def tentGegenbauerCommDiag (lam : ℚ) (M : ℕ) : ℕ → ℚ
  | 0 => tentGegenbauerLadderSq lam M 0
  | k + 1 => tentGegenbauerLadderSq lam M (k + 1) - tentGegenbauerLadderSq lam M k

theorem tentGegenbauerCommDiag_physical {lam : ℚ} {M k : ℕ} (hk : k < M) :
    tentGegenbauerCommDiag lam M k = gegenbauerCommDiag lam k := by
  cases k with
  | zero =>
      simp [tentGegenbauerCommDiag, tentGegenbauerLadderSq, gegenbauerCommDiag, hk]
  | succ k =>
      have hk1 : k < M := by omega
      simp [tentGegenbauerCommDiag, tentGegenbauerLadderSq, gegenbauerCommDiag, hk, hk1]

theorem tentGegenbauerCommDiag_mirror {lam : ℚ} {M k : ℕ} (hM : M ≤ k) (hk : k < 2 * M) :
    tentGegenbauerCommDiag lam M k = -gegenbauerCommDiag lam (2 * M - 1 - k) := by
  have hposk : 0 < k := by omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hposk) with ⟨j, rfl⟩
  change tentGegenbauerLadderSq lam M (j + 1) - tentGegenbauerLadderSq lam M j =
    -gegenbauerCommDiag lam (2 * M - 1 - (j + 1))
  have hnot : ¬ (j + 1 < M) := by omega
  by_cases hjlt : j < M
  · have hjeq : j = M - 1 := by omega
    have hidx : 2 * M - 1 - (j + 1) = M - 1 := by omega
    rw [hidx]
    by_cases hm1 : M = 1
    · subst hm1
      have hj0 : j = 0 := by omega
      subst hj0
      simp [tentGegenbauerLadderSq, gegenbauerCommDiag]
    · have h3 : j + 1 < 2 * M - 1 := by omega
      have hidx2 : 2 * M - 2 - (j + 1) = M - 2 := by omega
      have hjprev : j = (M - 2) + 1 := by omega
      simp only [tentGegenbauerLadderSq, hjlt, hnot, h3, hidx2, ↓reduceIte]
      rw [hjprev]
      have hmr : M - 1 = (M - 2) + 1 := by omega
      rw [hmr, gegenbauerCommDiag]
      ring
  · have hj_lt2 : j < 2 * M - 1 := by omega
    by_cases htop : j + 1 < 2 * M - 1
    · have hidx : 2 * M - 1 - (j + 1) = (2 * M - 2 - (j + 1)) + 1 := by omega
      have hj_idx : 2 * M - 2 - j = (2 * M - 2 - (j + 1)) + 1 := by omega
      simp only [tentGegenbauerLadderSq, hnot, hjlt, htop, hj_lt2, ↓reduceIte]
      rw [hidx, hj_idx, gegenbauerCommDiag]
      ring
    · have hidx : 2 * M - 1 - (j + 1) = 0 := by omega
      have hj_idx : 2 * M - 2 - j = 0 := by omega
      simp only [tentGegenbauerLadderSq, hnot, hjlt, htop, hj_lt2, ↓reduceIte]
      rw [hidx, hj_idx, gegenbauerCommDiag]
      ring

private lemma sum_tentGegenbauerCommDiag (lam : ℚ) (M n : ℕ) :
    ∑ k : Fin (n + 1), tentGegenbauerCommDiag lam M k =
      tentGegenbauerLadderSq lam M n := by
  induction n with
  | zero =>
      simp [tentGegenbauerCommDiag]
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      simp [tentGegenbauerCommDiag]

theorem tentGegenbauerCommDiag_trace_zero (lam : ℚ) (M : ℕ) :
    ∑ k : Fin (2 * M), tentGegenbauerCommDiag lam M k = 0 := by
  cases M with
  | zero => simp
  | succ m =>
      have hsum := sum_tentGegenbauerCommDiag lam (m + 1) (2 * m + 1)
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [h2m, hsum]
      unfold tentGegenbauerLadderSq
      have h1 : ¬ (2 * m + 1 < m + 1) := by omega
      have h2 : ¬ (2 * m + 1 < 2 * (m + 1) - 1) := by omega
      simp [h1, h2]

theorem tentGegenbauerCommDiag_tendsto_pm_one {lam : ℚ} (hlam : 0 < lam)
    {M : ℕ} (k : Fin (2 * M)) :
    ((k : ℕ) < M →
      |tentGegenbauerCommDiag lam M k - 1| ≤ 4 * (((k : ℕ) + 2 : ℕ) : ℚ) ^ 2 / lam) ∧
    (M ≤ (k : ℕ) →
      |tentGegenbauerCommDiag lam M k + 1| ≤
        4 * ((2 * M - (k : ℕ) + 1 : ℕ) : ℚ) ^ 2 / lam) := by
  constructor
  · intro hk
    rw [tentGegenbauerCommDiag_physical hk]
    exact gegenbauerCommDiag_sub_one_bound hlam (k : ℕ)
  · intro hM
    rw [tentGegenbauerCommDiag_mirror hM k.isLt]
    have hsub : |-gegenbauerCommDiag lam (2 * M - 1 - (k : ℕ)) + 1| =
        |gegenbauerCommDiag lam (2 * M - 1 - (k : ℕ)) - 1| := by
      have h : -gegenbauerCommDiag lam (2 * M - 1 - (k : ℕ)) + 1 =
          -(gegenbauerCommDiag lam (2 * M - 1 - (k : ℕ)) - 1) := by ring
      rw [h, abs_neg]
    rw [hsub]
    have hnat : 2 * M - 1 - (k : ℕ) + 2 = 2 * M - (k : ℕ) + 1 := by
      have hklt : (k : ℕ) < 2 * M := k.isLt
      omega
    simpa [hnat] using gegenbauerCommDiag_sub_one_bound hlam (2 * M - 1 - (k : ℕ))

/-- Jacobi closure polynomials associated with the `2M`-dimensional mirrored-tent ladder.
For `0 ≤ k ≤ M`, these coincide identically with `probHermiteQ k x`; for `k > M`,
they are mirror closure modes governed by the descending tent weights `tentWeight M`. -/
def tentPoly (M : ℕ) : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => x * tentPoly M (k + 1) x - (tentWeight M k : ℚ) * tentPoly M k x

theorem tentPoly_three_term (M k : ℕ) (x : ℚ) :
    x * tentPoly M (k + 1) x =
      tentPoly M (k + 2) x + (tentWeight M k : ℚ) * tentPoly M k x := by
  simp [tentPoly]

theorem tentPoly_eq_probHermiteQ :
    ∀ k M : ℕ, k ≤ M → ∀ x : ℚ, tentPoly M k x = probHermiteQ k x
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | k + 2, M, hk, x => by
      have hk1 : k + 1 ≤ M := by omega
      have hk0 : k ≤ M := by omega
      have hw : tentWeight M k = k + 1 := tentWeight_physical (by omega)
      simp only [tentPoly, probHermiteQ]
      rw [tentPoly_eq_probHermiteQ (k + 1) M hk1 x,
          tentPoly_eq_probHermiteQ k M hk0 x, hw]

/-- Rational squared norms of the `2M`-dimensional mirrored-tent basis vectors:
`tentNormSq M 0 = 1` and `tentNormSq M (k + 1) = tentWeight M k * tentNormSq M k`. -/
def tentNormSq (M : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => (tentWeight M k : ℚ) * tentNormSq M k

lemma tentNormSq_eq_factorial :
    ∀ k M : ℕ, k ≤ M → tentNormSq M k = ((k.factorial : ℕ) : ℚ)
  | 0, _, _ => by simp [tentNormSq]
  | k + 1, M, hk => by
      have hw : tentWeight M k = k + 1 := tentWeight_physical (by omega)
      simp only [tentNormSq]
      rw [tentNormSq_eq_factorial k M (by omega), hw, Nat.factorial_succ]
      push_cast
      ring

lemma tentNormSq_pos {M : ℕ} :
    ∀ k : ℕ, k < 2 * M → 0 < tentNormSq M k
  | 0, _ => by simp [tentNormSq]
  | k + 1, hk => by
      have hw : (0 : ℚ) < (tentWeight M k : ℚ) :=
        Nat.cast_pos.mpr (tentWeight_pos (by omega))
      have hprev : 0 < tentNormSq M k := tentNormSq_pos k (by omega)
      simpa [tentNormSq] using mul_pos hw hprev

/-- Weighted inner product on the `2M`-dimensional mirrored-tent space `Fin (2 * M) → ℚ`. -/
def tentDot {M : ℕ} (u v : Fin (2 * M) → ℚ) : ℚ :=
  ∑ k : Fin (2 * M), tentNormSq M k * u k * v k

theorem tentDot_symm {M : ℕ} (u v : Fin (2 * M) → ℚ) :
    tentDot u v = tentDot v u := by
  refine Finset.sum_congr rfl fun k _ => by ring

theorem tentDot_self_nonneg {M : ℕ} (v : Fin (2 * M) → ℚ) :
    0 ≤ tentDot v v := by
  refine Finset.sum_nonneg fun k _ => ?_
  have hpos : 0 ≤ tentNormSq M k := le_of_lt (tentNormSq_pos k k.isLt)
  have hsq : 0 ≤ v k * v k := mul_self_nonneg (v k)
  nlinarith

theorem tentDot_self_eq_zero_iff {M : ℕ} (v : Fin (2 * M) → ℚ) :
    tentDot v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext k
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (2 * M))),
        0 ≤ tentNormSq M j * v j * v j := fun j _ => by
      have hp : 0 ≤ tentNormSq M j := le_of_lt (tentNormSq_pos j j.isLt)
      nlinarith [mul_self_nonneg (v j)]
    have hk0 : tentNormSq M k * v k * v k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h k (Finset.mem_univ k)
    have hp : 0 < tentNormSq M k := tentNormSq_pos k k.isLt
    have hsq : v k * v k = 0 := by nlinarith
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    simp [tentDot]

/-- Pure-`ℚ` `2M`-dimensional mirrored-tent creation operator `a_M†` on `Fin (2 * M) → ℚ`. -/
def tentCreOp (M : ℕ) (v : Fin (2 * M) → ℚ) : Fin (2 * M) → ℚ :=
  fun k => if h : (k : ℕ) = 0 then 0 else v ⟨(k : ℕ) - 1, by omega⟩

/-- Pure-`ℚ` `2M`-dimensional mirrored-tent annihilation operator `a_M` on `Fin (2 * M) → ℚ`. -/
def tentAnnOp (M : ℕ) (v : Fin (2 * M) → ℚ) : Fin (2 * M) → ℚ :=
  fun k =>
    if h : (k : ℕ) < 2 * M - 1 then
      (tentWeight M k : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩
    else 0

/-- Grade number operator `N̂` (`k ↦ k v_k`) on the `2M`-dimensional tent space. -/
def tentNumOp (M : ℕ) (v : Fin (2 * M) → ℚ) : Fin (2 * M) → ℚ :=
  fun k => (k : ℚ) * v k

/-- Symmetric quadrature operator `a_M† + a_M` on the `2M`-dimensional tent space. -/
def tentPosOp (M : ℕ) (v : Fin (2 * M) → ℚ) : Fin (2 * M) → ℚ :=
  fun k => tentCreOp M v k + tentAnnOp M v k

/-- Commutator `[a_M, a_M†] = a_M ∘ a_M† - a_M† ∘ a_M` on `Fin (2 * M) → ℚ`. -/
def tentCommOp (M : ℕ) (v : Fin (2 * M) → ℚ) : Fin (2 * M) → ℚ :=
  fun k => tentAnnOp M (tentCreOp M v) k - tentCreOp M (tentAnnOp M v) k

/-- Mirror involution `|k⟩ ↔ |2M - 1 - k⟩` on `Fin (2 * M) → ℚ`. -/
def tentFlip (M : ℕ) (v : Fin (2 * M) → ℚ) : Fin (2 * M) → ℚ :=
  fun k => v ⟨2 * M - 1 - (k : ℕ), by omega⟩

private lemma sum_fin_two_mul_succ_front {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (2 * (m + 1)) → α) :
    ∑ k : Fin (2 * (m + 1)), f k =
      f ⟨0, by omega⟩ + ∑ k : Fin (2 * m + 1), f ⟨(k : ℕ) + 1, by omega⟩ := by
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
  rw [← Equiv.sum_comp (finCongr h2m.symm) f, Fin.sum_univ_succ]
  congr 1

private lemma sum_fin_two_mul_succ_back {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (2 * (m + 1)) → α) :
    ∑ k : Fin (2 * (m + 1)), f k =
      (∑ k : Fin (2 * m + 1), f ⟨(k : ℕ), by omega⟩) + f ⟨2 * m + 1, by omega⟩ := by
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
  rw [← Equiv.sum_comp (finCongr h2m.symm) f, Fin.sum_univ_castSucc]
  congr 1

theorem tentDot_tentCreOp_eq_tentAnnOp {M : ℕ} (u v : Fin (2 * M) → ℚ) :
    tentDot (tentCreOp M u) v = tentDot u (tentAnnOp M v) := by
  cases M with
  | zero => simp [tentDot]
  | succ m =>
      let lhsF : Fin (2 * (m + 1)) → ℚ := fun k =>
        tentNormSq (m + 1) k * tentCreOp (m + 1) u k * v k
      let rhsF : Fin (2 * (m + 1)) → ℚ := fun k =>
        tentNormSq (m + 1) k * u k * tentAnnOp (m + 1) v k
      change (∑ k : Fin (2 * (m + 1)), lhsF k) = ∑ k : Fin (2 * (m + 1)), rhsF k
      rw [sum_fin_two_mul_succ_front, sum_fin_two_mul_succ_back]
      have h0 : lhsF ⟨0, by omega⟩ = 0 := by
        dsimp only [lhsF, tentCreOp]
        simp
      have hlast : rhsF ⟨2 * m + 1, by omega⟩ = 0 := by
        dsimp only [rhsF, tentAnnOp]
        have hlt : ¬ (2 * m + 1 < 2 * (m + 1) - 1) := by omega
        simp [hlt]
      rw [h0, zero_add, hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : ((⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) : ℕ) ≠ 0 := by simp
      have hklt : ((⟨(k : ℕ), by omega⟩ : Fin (2 * (m + 1))) : ℕ) < 2 * (m + 1) - 1 := by
        dsimp; omega
      dsimp only [lhsF, rhsF]
      unfold tentCreOp tentAnnOp
      rw [dif_neg hk1, dif_pos hklt]
      have hidx1 : (⟨((⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) : ℕ) - 1, by omega⟩ :
          Fin (2 * (m + 1))) = ⟨(k : ℕ), by omega⟩ := by
        ext; dsimp
      have hidx2 : (⟨((⟨(k : ℕ), by omega⟩ : Fin (2 * (m + 1))) : ℕ) + 1, by omega⟩ :
          Fin (2 * (m + 1))) = ⟨(k : ℕ) + 1, by omega⟩ := by
        ext; dsimp
      rw [hidx1, hidx2]
      change tentNormSq (m + 1) ((k : ℕ) + 1) * u ⟨(k : ℕ), by omega⟩ *
          v ⟨(k : ℕ) + 1, by omega⟩ =
        tentNormSq (m + 1) k * u ⟨(k : ℕ), by omega⟩ *
          ((tentWeight (m + 1) k : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩)
      simp only [tentNormSq]
      ring

theorem tentCreOp_tentAnnOp_physical {M : ℕ} (v : Fin (2 * M) → ℚ) (k : Fin (2 * M))
    (hk : (k : ℕ) ≤ M) :
    tentCreOp M (tentAnnOp M v) k = (k : ℚ) * v k := by
  unfold tentCreOp
  split_ifs with h0
  · simp [h0]
  · have hlt : (k : ℕ) - 1 < 2 * M - 1 := by omega
    unfold tentAnnOp
    rw [dif_pos hlt]
    have hw : tentWeight M ((k : ℕ) - 1) = (k : ℕ) := by
      rw [tentWeight_physical (by omega)]
      omega
    have hidx : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (2 * M)) = k := by
      ext; dsimp; omega
    rw [hw, hidx]

theorem tentCreOp_tentAnnOp_mirror {M : ℕ} (v : Fin (2 * M) → ℚ) (k : Fin (2 * M))
    (hk : M ≤ (k : ℕ)) :
    tentCreOp M (tentAnnOp M v) k = ((2 * M - (k : ℕ) : ℕ) : ℚ) * v k := by
  have hkpos : 0 < (k : ℕ) := by omega
  have hne : (k : ℕ) ≠ 0 := Nat.ne_of_gt hkpos
  unfold tentCreOp
  rw [dif_neg hne]
  have hlt : (k : ℕ) - 1 < 2 * M - 1 := by omega
  unfold tentAnnOp
  rw [dif_pos hlt]
  have hw : tentWeight M ((k : ℕ) - 1) = 2 * M - (k : ℕ) := by
    by_cases heq : (k : ℕ) = M
    · have hphys : (k : ℕ) - 1 < M := by omega
      rw [tentWeight_physical hphys]
      omega
    · have hmir : M ≤ (k : ℕ) - 1 := by omega
      rw [tentWeight_mirror hmir hlt]
      omega
  have hidx : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (2 * M)) = k := by
    ext; dsimp; omega
  rw [hw, hidx]

theorem tent_ccr_full (M : ℕ) (v : Fin (2 * M) → ℚ) (k : Fin (2 * M)) :
    tentCommOp M v k = (if (k : ℕ) < M then (1 : ℚ) else -1) * v k := by
  have hAC : tentAnnOp M (tentCreOp M v) k = (tentWeight M k : ℚ) * v k := by
    unfold tentAnnOp
    split_ifs with hlt
    · have hne : (⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * M)).val ≠ 0 := by simp
      unfold tentCreOp
      rw [dif_neg hne]
      have hidx : (⟨(k : ℕ) + 1 - 1, by omega⟩ : Fin (2 * M)) = k := by
        ext; simp
      rw [hidx]
    · have hk_eq : (k : ℕ) = 2 * M - 1 := by omega
      rw [hk_eq, tentWeight_top]
      simp
  unfold tentCommOp
  rw [hAC]
  by_cases hk : (k : ℕ) < M
  · rw [if_pos hk, tentWeight_physical hk]
    rw [tentCreOp_tentAnnOp_physical v k (le_of_lt hk)]
    push_cast
    ring
  · have hge : M ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [if_neg hk, tentCreOp_tentAnnOp_mirror v k hge]
    by_cases hlt : (k : ℕ) < 2 * M - 1
    · rw [tentWeight_mirror hge hlt]
      have hsub1 : (2 * M - 1 - (k : ℕ) : ℕ) + 1 = 2 * M - (k : ℕ) := by omega
      have hsub : ((2 * M - 1 - (k : ℕ) : ℕ) : ℚ) = ((2 * M - (k : ℕ) : ℕ) : ℚ) - 1 := by
        have : ((2 * M - (k : ℕ) : ℕ) : ℚ) = ((2 * M - 1 - (k : ℕ) : ℕ) : ℚ) + 1 := by
          exact_mod_cast hsub1.symm
        linarith
      rw [hsub]
      ring
    · have htop : (k : ℕ) = 2 * M - 1 := by omega
      have hsub1 : 2 * M - (k : ℕ) = 1 := by omega
      rw [htop, tentWeight_top, ← htop, hsub1]
      norm_num

theorem tent_ccr_involution (M : ℕ) (v : Fin (2 * M) → ℚ) :
    tentCommOp M (tentFlip M v) = -(tentFlip M (tentCommOp M v)) := by
  ext k
  change tentCommOp M (tentFlip M v) k = -tentFlip M (tentCommOp M v) k
  rw [tent_ccr_full]
  unfold tentFlip
  rw [tent_ccr_full]
  have hklt : (k : ℕ) < 2 * M := k.isLt
  by_cases hk : (k : ℕ) < M
  · have hm : ¬ (2 * M - 1 - (k : ℕ) < M) := by omega
    simp [hk, hm]
  · have hm : 2 * M - 1 - (k : ℕ) < M := by omega
    simp [hk, hm]

theorem trace_tent_ccr_eq_zero (M : ℕ) :
    ∑ k : Fin (2 * M), tentCommOp M (Pi.single k 1) k = 0 := by
  cases M with
  | zero => simp
  | succ m =>
      let f : Fin (2 * (m + 1)) → ℚ := fun k => tentCommOp (m + 1) (Pi.single k 1) k
      have hf : ∀ k : Fin (2 * (m + 1)),
          f k = if (k : ℕ) < m + 1 then (1 : ℚ) else -1 := fun k => by
        simp [f, tent_ccr_full]
      change ∑ k : Fin (2 * (m + 1)), f k = 0
      have hcongr : ∑ k : Fin (2 * (m + 1)), f k =
          ∑ k : Fin (2 * (m + 1)), (if (k : ℕ) < m + 1 then (1 : ℚ) else -1) :=
        Finset.sum_congr rfl fun k _ => hf k
      rw [hcongr]
      have hsplit : ∑ k : Fin (2 * (m + 1)), (if (k : ℕ) < m + 1 then (1 : ℚ) else -1) =
          (∑ k : Fin (2 * (m + 1)), if (k : ℕ) < m + 1 then (1 : ℚ) else 0) +
          (∑ k : Fin (2 * (m + 1)), if (k : ℕ) < m + 1 then 0 else (-1 : ℚ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hsplit]
      let fwd : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) := fun k => ⟨2 * (m + 1) - 1 - k, by omega⟩
      have hinv : Function.Involutive fwd := fun k => by
        ext; dsimp [fwd]; omega
      have hswap : (∑ k : Fin (2 * (m + 1)), if (k : ℕ) < m + 1 then 0 else (-1 : ℚ)) =
          ∑ k : Fin (2 * (m + 1)), if (k : ℕ) < m + 1 then (-1 : ℚ) else 0 := by
        rw [← Equiv.sum_comp hinv.toPerm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hklt : (k : ℕ) < 2 * (m + 1) := k.isLt
        by_cases hk : (k : ℕ) < m + 1
        · have hm : ¬ (2 * (m + 1) - 1 - (k : ℕ) < m + 1) := by omega
          simp [fwd, hk, hm]
        · have hm : 2 * (m + 1) - 1 - (k : ℕ) < m + 1 := by omega
          simp [fwd, hk, hm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => by split_ifs <;> ring

theorem tentCreOp_norm_sq_le (M : ℕ) (v : Fin (2 * M) → ℚ) :
    tentDot (tentCreOp M v) (tentCreOp M v) ≤ (M : ℚ) * tentDot v v := by
  cases M with
  | zero => simp [tentDot]
  | succ m =>
      let g : Fin (2 * (m + 1)) → ℚ := fun k =>
        tentNormSq (m + 1) k * tentCreOp (m + 1) v k * tentCreOp (m + 1) v k
      have h0 : g ⟨0, by omega⟩ = 0 := by
        dsimp only [g, tentCreOp]
        simp
      have hg : ∑ k : Fin (2 * (m + 1)), g k =
          ∑ k : Fin (2 * m + 1), g ⟨(k : ℕ) + 1, by omega⟩ := by
        rw [sum_fin_two_mul_succ_front, h0, zero_add]
      have hbound : ∑ k : Fin (2 * m + 1), g ⟨(k : ℕ) + 1, by omega⟩ ≤
          ∑ k : Fin (2 * m + 1),
            ((m + 1 : ℕ) : ℚ) * (tentNormSq (m + 1) k *
              v ⟨(k : ℕ), by omega⟩ * v ⟨(k : ℕ), by omega⟩) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hne : ((⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) : ℕ) ≠ 0 := by simp
        dsimp only [g]
        unfold tentCreOp
        rw [dif_neg hne]
        have hidx : (⟨((⟨(k : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) : ℕ) - 1, by omega⟩ :
            Fin (2 * (m + 1))) = ⟨(k : ℕ), by omega⟩ := by
          ext; dsimp
        rw [hidx]
        change tentNormSq (m + 1) ((k : ℕ) + 1) * v ⟨(k : ℕ), by omega⟩ *
            v ⟨(k : ℕ), by omega⟩ ≤
          ((m + 1 : ℕ) : ℚ) * (tentNormSq (m + 1) k * v ⟨(k : ℕ), by omega⟩ *
            v ⟨(k : ℕ), by omega⟩)
        have hnorm : tentNormSq (m + 1) ((k : ℕ) + 1) =
            (tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k := rfl
        rw [hnorm]
        have hw : (tentWeight (m + 1) k : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by
          exact_mod_cast tentWeight_le (m + 1) k
        have hn : 0 ≤ tentNormSq (m + 1) k := le_of_lt (tentNormSq_pos k (by omega))
        have hsq : 0 ≤ v ⟨(k : ℕ), by omega⟩ * v ⟨(k : ℕ), by omega⟩ := mul_self_nonneg _
        have hmul : (tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k ≤
            ((m + 1 : ℕ) : ℚ) * tentNormSq (m + 1) k :=
          mul_le_mul_of_nonneg_right hw hn
        have hfinal : ((tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k) *
            (v ⟨(k : ℕ), by omega⟩ * v ⟨(k : ℕ), by omega⟩) ≤
            (((m + 1 : ℕ) : ℚ) * tentNormSq (m + 1) k) *
              (v ⟨(k : ℕ), by omega⟩ * v ⟨(k : ℕ), by omega⟩) :=
          mul_le_mul_of_nonneg_right hmul hsq
        linarith
      have hfull : ∑ k : Fin (2 * m + 1),
            ((m + 1 : ℕ) : ℚ) * (tentNormSq (m + 1) k *
              v ⟨(k : ℕ), by omega⟩ * v ⟨(k : ℕ), by omega⟩) ≤
          ((m + 1 : ℕ) : ℚ) * tentDot v v := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold tentDot
        let h : Fin (2 * (m + 1)) → ℚ := fun k => tentNormSq (m + 1) k * v k * v k
        change (∑ k : Fin (2 * m + 1), h ⟨(k : ℕ), by omega⟩) ≤
          ∑ k : Fin (2 * (m + 1)), h k
        rw [sum_fin_two_mul_succ_back]
        have hlast : 0 ≤ h ⟨2 * m + 1, by omega⟩ := by
          have hn : 0 ≤ tentNormSq (m + 1) (2 * m + 1) :=
            le_of_lt (tentNormSq_pos (2 * m + 1) (by omega))
          have hsq : 0 ≤ v ⟨2 * m + 1, by omega⟩ * v ⟨2 * m + 1, by omega⟩ := mul_self_nonneg _
          dsimp only [h]
          nlinarith
        linarith
      exact le_trans (by simpa [tentDot, g] using hg.le) (le_trans hbound hfull)

theorem tentAnnOp_norm_sq_le (M : ℕ) (v : Fin (2 * M) → ℚ) :
    tentDot (tentAnnOp M v) (tentAnnOp M v) ≤ (M : ℚ) * tentDot v v := by
  cases M with
  | zero => simp [tentDot]
  | succ m =>
      let g : Fin (2 * (m + 1)) → ℚ := fun k =>
        tentNormSq (m + 1) k * tentAnnOp (m + 1) v k * tentAnnOp (m + 1) v k
      have hlast : g ⟨2 * m + 1, by omega⟩ = 0 := by
        dsimp only [g, tentAnnOp]
        have hlt : ¬ (2 * m + 1 < 2 * (m + 1) - 1) := by omega
        simp [hlt]
      have hg : ∑ k : Fin (2 * (m + 1)), g k =
          ∑ k : Fin (2 * m + 1), g ⟨(k : ℕ), by omega⟩ := by
        rw [sum_fin_two_mul_succ_back, hlast, add_zero]
      have hbound : ∑ k : Fin (2 * m + 1), g ⟨(k : ℕ), by omega⟩ ≤
          ∑ k : Fin (2 * m + 1), ((m + 1 : ℕ) : ℚ) *
            (tentNormSq (m + 1) ((k : ℕ) + 1) * v ⟨(k : ℕ) + 1, by omega⟩ *
              v ⟨(k : ℕ) + 1, by omega⟩) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hlt : ((⟨(k : ℕ), by omega⟩ : Fin (2 * (m + 1))) : ℕ) < 2 * (m + 1) - 1 := by
          dsimp; omega
        dsimp only [g]
        unfold tentAnnOp
        rw [dif_pos hlt]
        have hidx : (⟨((⟨(k : ℕ), by omega⟩ : Fin (2 * (m + 1))) : ℕ) + 1, by omega⟩ :
            Fin (2 * (m + 1))) = ⟨(k : ℕ) + 1, by omega⟩ := by
          ext; dsimp
        rw [hidx]
        change tentNormSq (m + 1) k * ((tentWeight (m + 1) k : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩) *
            ((tentWeight (m + 1) k : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩) ≤
          ((m + 1 : ℕ) : ℚ) * (tentNormSq (m + 1) ((k : ℕ) + 1) *
            v ⟨(k : ℕ) + 1, by omega⟩ * v ⟨(k : ℕ) + 1, by omega⟩)
        have hnorm : tentNormSq (m + 1) ((k : ℕ) + 1) =
            (tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k := rfl
        rw [hnorm]
        have hw : (tentWeight (m + 1) k : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by
          exact_mod_cast tentWeight_le (m + 1) k
        have hn0 : 0 ≤ tentNormSq (m + 1) k := le_of_lt (tentNormSq_pos k (by omega))
        have hw0 : (0 : ℚ) ≤ (tentWeight (m + 1) k : ℚ) := Nat.cast_nonneg _
        have hsq : 0 ≤ v ⟨(k : ℕ) + 1, by omega⟩ * v ⟨(k : ℕ) + 1, by omega⟩ := mul_self_nonneg _
        have hcoef : (tentWeight (m + 1) k : ℚ) * (tentWeight (m + 1) k : ℚ) *
            tentNormSq (m + 1) k ≤
            ((m + 1 : ℕ) : ℚ) * ((tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k) := by
          have hmul := mul_le_mul_of_nonneg_right hw (mul_nonneg hw0 hn0)
          linarith
        have hfinal : tentNormSq (m + 1) k *
            ((tentWeight (m + 1) k : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩) *
            ((tentWeight (m + 1) k : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩) =
            ((tentWeight (m + 1) k : ℚ) * (tentWeight (m + 1) k : ℚ) *
              tentNormSq (m + 1) k) * (v ⟨(k : ℕ) + 1, by omega⟩ *
              v ⟨(k : ℕ) + 1, by omega⟩) := by ring
        have hfinal2 : ((m + 1 : ℕ) : ℚ) * (((tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k) *
            v ⟨(k : ℕ) + 1, by omega⟩ * v ⟨(k : ℕ) + 1, by omega⟩) =
            (((m + 1 : ℕ) : ℚ) * ((tentWeight (m + 1) k : ℚ) * tentNormSq (m + 1) k)) *
            (v ⟨(k : ℕ) + 1, by omega⟩ * v ⟨(k : ℕ) + 1, by omega⟩) := by ring
        rw [hfinal, hfinal2]
        exact mul_le_mul_of_nonneg_right hcoef hsq
      have hfull : ∑ k : Fin (2 * m + 1), ((m + 1 : ℕ) : ℚ) *
            (tentNormSq (m + 1) ((k : ℕ) + 1) * v ⟨(k : ℕ) + 1, by omega⟩ *
              v ⟨(k : ℕ) + 1, by omega⟩) ≤
          ((m + 1 : ℕ) : ℚ) * tentDot v v := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold tentDot
        let h : Fin (2 * (m + 1)) → ℚ := fun k => tentNormSq (m + 1) k * v k * v k
        change (∑ k : Fin (2 * m + 1), h ⟨(k : ℕ) + 1, by omega⟩) ≤
          ∑ k : Fin (2 * (m + 1)), h k
        rw [sum_fin_two_mul_succ_front]
        have h0 : 0 ≤ h ⟨0, by omega⟩ := by
          have hn : 0 ≤ tentNormSq (m + 1) 0 := le_of_lt (tentNormSq_pos 0 (by omega))
          have hsq : 0 ≤ v ⟨0, by omega⟩ * v ⟨0, by omega⟩ := mul_self_nonneg _
          dsimp only [h]
          nlinarith
        linarith
      exact le_trans (by simpa [tentDot, g] using hg.le) (le_trans hbound hfull)

/-- Every mirror closure mode `M ≤ k` (`k ∈ Fin ((2 * M - 1) + 1)`) is suppressed by at least
`(1 + M β)⁻¹` under Mehler damping with step `β ∈ [0, 1)`. -/
theorem tent_mirror_mehler_suppressed (M : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (k : Fin ((2 * M - 1) + 1)) (hk : M ≤ (k : ℕ)) :
    (BookProof.Ultrafinitism.ChapterMehlerFeasibility.mehlerFeasEffect
        (2 * M - 1) (1 - β) (sub_nonneg.mpr hβ1.le) (by linarith)).truthVal
        (Pi.single k 1) ≤
      1 / (1 + (M : ℝ) * β) := by
  rw [BookProof.Ultrafinitism.ChapterMehlerFeasibility.mehlerFeas_grade]
  have hpow : (1 - β) ^ (k : ℕ) ≤ (1 - β) ^ M :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hk
  exact le_trans hpow
    (BookProof.Ultrafinitism.ChapterMehlerFeasibility.one_sub_pow_le_inv hβ0 hβ1 M)

/-! ## Section 7: `2M`-tent physical-sector horizon embedding

On the physical grades `0 ≤ k < M` the tent weights are `k + 1` independently of the horizon
`M`, so the first `M` coordinates of the `2M`-tent ladder embed exactly into any larger
`2M'`-tent ladder (`M ≤ M'`).  Mirror closure modes `M ≤ k < 2M` are horizon-specific and are
dropped by the embedding, which is exactly why `tentDot` is preserved only on physical-sector
support.  The one-step creation/annihilation intertwinings then lift to arbitrary mixed words
once the source is cleared below grade `M - c` for `c` creations. -/

/-- Zero-padded embedding of the physical sector `k < M₁` of `Fin (2 * M₁)` into
`Fin (2 * M₂)` for `M₁ ≤ M₂`; mirror modes of the small horizon are not carried. -/
def tentEmbedHorizon {M₁ M₂ : ℕ} (_hM : M₁ ≤ M₂) (v : Fin (2 * M₁) → ℚ) :
    Fin (2 * M₂) → ℚ :=
  fun k => if h : (k : ℕ) < M₁ then v ⟨(k : ℕ), by omega⟩ else 0

theorem tentEmbedHorizon_apply_lt {M₁ M₂ : ℕ} {hM : M₁ ≤ M₂} (v : Fin (2 * M₁) → ℚ)
    {k : Fin (2 * M₂)} (hk : (k : ℕ) < M₁) :
    tentEmbedHorizon hM v k = v ⟨(k : ℕ), by omega⟩ :=
  dif_pos hk

theorem tentEmbedHorizon_apply_ge {M₁ M₂ : ℕ} {hM : M₁ ≤ M₂} (v : Fin (2 * M₁) → ℚ)
    {k : Fin (2 * M₂)} (hk : M₁ ≤ (k : ℕ)) :
    tentEmbedHorizon hM v k = 0 :=
  dif_neg (Nat.not_lt.mpr hk)

/-- The zero-padded embedding is pointwise additive. -/
lemma tentEmbedHorizon_add {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (u v : Fin (2 * M₁) → ℚ) :
    tentEmbedHorizon hM (fun k => u k + v k) =
      fun k => tentEmbedHorizon hM u k + tentEmbedHorizon hM v k := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · rw [tentEmbedHorizon_apply_lt _ hk, tentEmbedHorizon_apply_lt _ hk,
      tentEmbedHorizon_apply_lt _ hk]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [tentEmbedHorizon_apply_ge _ hge, tentEmbedHorizon_apply_ge _ hge,
      tentEmbedHorizon_apply_ge _ hge]
    ring

/-- The zero-padded embedding is pointwise `ℚ`-homogeneous. -/
lemma tentEmbedHorizon_smul {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (a : ℚ) (v : Fin (2 * M₁) → ℚ) :
    tentEmbedHorizon hM (fun k => a * v k) = fun k => a * tentEmbedHorizon hM v k := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · rw [tentEmbedHorizon_apply_lt _ hk, tentEmbedHorizon_apply_lt _ hk]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [tentEmbedHorizon_apply_ge _ hge, tentEmbedHorizon_apply_ge _ hge]
    ring

/-- The embedding is an exact isometry for `tentDot` on vectors supported in the physical
sector `k < M₁`. -/
theorem tentDot_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (u v : Fin (2 * M₁) → ℚ)
    (hu : ∀ k : Fin (2 * M₁), M₁ ≤ (k : ℕ) → u k = 0)
    (hv : ∀ k : Fin (2 * M₁), M₁ ≤ (k : ℕ) → v k = 0) :
    tentDot (tentEmbedHorizon hM u) (tentEmbedHorizon hM v) = tentDot u v := by
  let f₁ : Fin (2 * M₂) → ℚ := fun k =>
    tentNormSq M₂ k * tentEmbedHorizon hM u k * tentEmbedHorizon hM v k
  let f₂ : Fin (2 * M₁) → ℚ := fun k => tentNormSq M₁ k * u k * v k
  have hleft : tentDot (tentEmbedHorizon hM u) (tentEmbedHorizon hM v) =
      ∑ k ∈ (Finset.univ.filter fun k : Fin (2 * M₂) => (k : ℕ) < M₁), f₁ k := by
    unfold tentDot
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (2 * M₂))) (fun k => (k : ℕ) < M₁) f₁]
    have hzero : (∑ k ∈ Finset.univ.filter
        (fun k : Fin (2 * M₂) => ¬ (k : ℕ) < M₁), f₁ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
      simp only [f₁, tentEmbedHorizon_apply_ge u hge, tentEmbedHorizon_apply_ge v hge]
      ring
    rw [hzero, add_zero]
  have hright : tentDot u v =
      ∑ k ∈ (Finset.univ.filter fun k : Fin (2 * M₁) => (k : ℕ) < M₁), f₂ k := by
    unfold tentDot
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (2 * M₁))) (fun k => (k : ℕ) < M₁) f₂]
    have hzero : (∑ k ∈ Finset.univ.filter
        (fun k : Fin (2 * M₁) => ¬ (k : ℕ) < M₁), f₂ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
      simp only [f₂, hu k hge, hv k hge]
      ring
    rw [hzero, add_zero]
  rw [hleft, hright]
  symm
  refine Finset.sum_nbij (fun j : Fin (2 * M₁) => (⟨j, by omega⟩ : Fin (2 * M₂)))
    ?_ ?_ ?_ ?_
  · intro j hj
    have hjlt : (j : ℕ) < M₁ := by simpa using hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjlt⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (by simpa using congrArg (fun x : Fin (2 * M₂) => (x : ℕ)) heq)
  · intro b hb
    have hlt : (b : ℕ) < M₁ := by simpa using hb
    refine ⟨⟨(b : ℕ), by omega⟩, Finset.mem_coe.mpr ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · ext
      rfl
  · intro j hj
    have hjlt : (j : ℕ) < M₁ := by simpa using hj
    have hle : ((⟨j, by omega⟩ : Fin (2 * M₂)) : ℕ) < M₁ := by simpa using hjlt
    have hfac : tentNormSq M₂ (j : ℕ) = tentNormSq M₁ (j : ℕ) :=
      (tentNormSq_eq_factorial (j : ℕ) M₂ (by omega)).trans
        (tentNormSq_eq_factorial (j : ℕ) M₁ (le_of_lt hjlt)).symm
    simp only [f₁, f₂, tentEmbedHorizon_apply_lt u hle, tentEmbedHorizon_apply_lt v hle]
    rw [hfac]

/-- The embedding intertwines annihilation exactly when the source carries no amplitude at
the first mirror grade `M₁` (in particular on physical-sector support). -/
theorem tentAnnOp_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (v : Fin (2 * M₁) → ℚ) (hv : ∀ k : Fin (2 * M₁), M₁ ≤ (k : ℕ) → v k = 0) :
    tentAnnOp M₂ (tentEmbedHorizon hM v) = tentEmbedHorizon hM (tentAnnOp M₁ v) := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · rw [tentEmbedHorizon_apply_lt (tentAnnOp M₁ v) hk]
    have hk2 : (k : ℕ) < 2 * M₂ - 1 := by omega
    have hk1 : (k : ℕ) < 2 * M₁ - 1 := by omega
    have hL : tentAnnOp M₂ (tentEmbedHorizon hM v) k =
        (tentWeight M₂ (k : ℕ) : ℚ) *
          tentEmbedHorizon hM v ⟨(k : ℕ) + 1, by omega⟩ := by
      rw [tentAnnOp, dif_pos hk2]
    have hR : tentAnnOp M₁ v ⟨(k : ℕ), by omega⟩ =
        (tentWeight M₁ (k : ℕ) : ℚ) * v ⟨(k : ℕ) + 1, by omega⟩ := by
      rw [tentAnnOp, dif_pos hk1]
    have hw : tentWeight M₂ (k : ℕ) = tentWeight M₁ (k : ℕ) := by
      rw [tentWeight_physical (M := M₂) (by omega), tentWeight_physical (M := M₁) hk]
    rw [hL, hR, hw]
    congr 1
    by_cases hnext : (k : ℕ) + 1 < M₁
    · rw [tentEmbedHorizon_apply_lt v hnext]
    · have heq : (k : ℕ) + 1 = M₁ := by omega
      rw [tentEmbedHorizon_apply_ge v (by change M₁ ≤ (k : ℕ) + 1; omega)]
      exact (hv ⟨(k : ℕ) + 1, by omega⟩ heq.ge).symm
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [tentEmbedHorizon_apply_ge (tentAnnOp M₁ v) hge]
    unfold tentAnnOp
    split_ifs with hlt
    · rw [tentEmbedHorizon_apply_ge v (by change M₁ ≤ (k : ℕ) + 1; omega)]
      ring
    · rfl

/-- The embedding intertwines creation exactly once the top physical grade is empty. -/
theorem tentCreOp_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (v : Fin (2 * M₁) → ℚ) (hv : ∀ k : Fin (2 * M₁), (k : ℕ) + 1 = M₁ → v k = 0) :
    tentCreOp M₂ (tentEmbedHorizon hM v) = tentEmbedHorizon hM (tentCreOp M₁ v) := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · rw [tentEmbedHorizon_apply_lt (tentCreOp M₁ v) hk]
    unfold tentCreOp
    by_cases hk0 : (k : ℕ) = 0
    · rw [dif_pos hk0, dif_pos hk0]
    · rw [dif_neg hk0, dif_neg hk0]
      rw [tentEmbedHorizon_apply_lt v (by change (k : ℕ) - 1 < M₁; omega)]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [tentEmbedHorizon_apply_ge (tentCreOp M₁ v) hge]
    unfold tentCreOp
    by_cases hk0 : (k : ℕ) = 0
    · rw [dif_pos hk0]
    · rw [dif_neg hk0]
      by_cases hpred : (k : ℕ) - 1 < M₁
      · rw [tentEmbedHorizon_apply_lt v hpred]
        exact hv ⟨(k : ℕ) - 1, by omega⟩ (by change (k : ℕ) - 1 + 1 = M₁; omega)
      · rw [tentEmbedHorizon_apply_ge v (Nat.le_of_not_lt hpred)]

/-- The embedding intertwines the grade number operator for every source. -/
theorem tentNumOp_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (v : Fin (2 * M₁) → ℚ) :
    tentNumOp M₂ (tentEmbedHorizon hM v) = tentEmbedHorizon hM (tentNumOp M₁ v) := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · rw [tentEmbedHorizon_apply_lt (tentNumOp M₁ v) hk]
    unfold tentNumOp
    rw [tentEmbedHorizon_apply_lt v hk]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [tentEmbedHorizon_apply_ge (tentNumOp M₁ v) hge]
    unfold tentNumOp
    rw [tentEmbedHorizon_apply_ge v hge]
    ring

/-- The embedding intertwines the symmetric quadrature operator on cleared support. -/
theorem tentPosOp_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (v : Fin (2 * M₁) → ℚ)
    (hvann : ∀ k : Fin (2 * M₁), M₁ ≤ (k : ℕ) → v k = 0)
    (hvcre : ∀ k : Fin (2 * M₁), (k : ℕ) + 1 = M₁ → v k = 0) :
    tentPosOp M₂ (tentEmbedHorizon hM v) = tentEmbedHorizon hM (tentPosOp M₁ v) := by
  unfold tentPosOp
  rw [tentCreOp_tentEmbedHorizon hM v hvcre, tentAnnOp_tentEmbedHorizon hM v hvann,
    tentEmbedHorizon_add]

/-- Action of a mixed `2M`-tent ladder word: `true` is one creation `a_M†`, `false` one
annihilation `a_M`, applied left to right. -/
def tentWordApply (M : ℕ) : List Bool → (Fin (2 * M) → ℚ) → Fin (2 * M) → ℚ
  | [], v => v
  | true :: w, v => tentWordApply M w (tentCreOp M v)
  | false :: w, v => tentWordApply M w (tentAnnOp M v)

/-- **Cleared-word horizon intertwining.**  A mixed tent word with `c` creations embeds
exactly from horizon `M₁` to any `M₂ ≥ M₁` once the source is cleared below grade
`M₁ - c`.  This is the `2M`-tent counterpart of `ladderWordApply_embedHorizon` and the
operator-level form of the `U-S1` clearance condition `L_occ + deg(H) < M`. -/
theorem tentWordApply_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (w : List Bool) (v : Fin (2 * M₁) → ℚ) (c : ℕ)
    (hcM : c ≤ M₁) (hc : w.count true ≤ c)
    (hsupp : ∀ k : Fin (2 * M₁), M₁ - c ≤ (k : ℕ) → v k = 0) :
    tentWordApply M₂ w (tentEmbedHorizon hM v) =
      tentEmbedHorizon hM (tentWordApply M₁ w v) := by
  induction w generalizing v c with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false =>
          have hc' : w.count true ≤ c := by simpa using hc
          have hvann : ∀ k : Fin (2 * M₁), M₁ ≤ (k : ℕ) → v k = 0 := by
            intro k hk
            exact hsupp k (by omega)
          have hsupp' : ∀ k : Fin (2 * M₁), M₁ - c ≤ (k : ℕ) → tentAnnOp M₁ v k = 0 := by
            intro k hk
            unfold tentAnnOp
            split_ifs with hlt
            · rw [mul_eq_zero_of_right]
              exact hsupp ⟨(k : ℕ) + 1, by omega⟩ (by change M₁ - c ≤ (k : ℕ) + 1; omega)
            · rfl
          rw [tentWordApply, tentAnnOp_tentEmbedHorizon hM v hvann]
          exact ih (tentAnnOp M₁ v) c hcM hc' hsupp'
      | true =>
          have hc' : w.count true + 1 ≤ c := by simpa using hc
          have hvcre : ∀ k : Fin (2 * M₁), (k : ℕ) + 1 = M₁ → v k = 0 := by
            intro k hk
            exact hsupp k (by omega)
          have hsupp' : ∀ k : Fin (2 * M₁), M₁ - (c - 1) ≤ (k : ℕ) →
              tentCreOp M₁ v k = 0 := by
            intro k hk
            unfold tentCreOp
            by_cases hk0 : (k : ℕ) = 0
            · rw [dif_pos hk0]
            · rw [dif_neg hk0]
              exact hsupp ⟨(k : ℕ) - 1, by omega⟩ (by change M₁ - c ≤ (k : ℕ) - 1; omega)
          have hcM' : c - 1 ≤ M₁ := by omega
          have hc'' : w.count true ≤ c - 1 := by omega
          rw [tentWordApply, tentCreOp_tentEmbedHorizon hM v hvcre]
          exact ih (tentCreOp M₁ v) (c - 1) hcM' hc'' hsupp'

/-- Shifted quadrature on the entire mirrored tent, in its factorial-weighted coordinates. -/
def tentShiftedPos (M : ℕ) (σ : ℚ) (v : Fin (2 * M) → ℚ) (k : Fin (2 * M)) : ℚ :=
  σ * v k - tentPosOp M v k

/-- Across the physical-sector inclusion the shifted quadrature has exactly two boundary
terms. The last retained output misses a lowering from the mirror, and the first omitted
output receives a creation from the retained input. The formula includes arbitrary mirror data. -/
theorem tentShiftedPos_embed_defect {m N : ℕ} (h : m + 1 ≤ N) (σ : ℚ)
    (y : Fin (2 * (m + 1)) → ℚ) (k : Fin (2 * N)) :
    tentShiftedPos N σ (tentEmbedHorizon h y) k -
      tentEmbedHorizon h (tentShiftedPos (m + 1) σ y) k =
      (if k.val = m then (m + 1 : ℚ) * y ⟨m + 1, by omega⟩ else 0) -
      (if k.val = m + 1 then y ⟨m, by omega⟩ else 0) := by
  by_cases hk : k.val < m + 1
  · have hw : tentWeight N k = tentWeight (m + 1) k := by
      rw [tentWeight_physical (by omega), tentWeight_physical hk]
    have hpred : k.val - 1 < m + 1 := by omega
    simp only [tentShiftedPos, tentPosOp, tentCreOp, tentAnnOp, tentEmbedHorizon,
      dif_pos hk, dif_pos (show k.val < 2 * N - 1 by omega),
      dif_pos (show k.val < 2 * (m + 1) - 1 by omega), dif_pos hpred, hw,
      if_neg (show k.val ≠ m + 1 by omega)]
    by_cases hlast : k.val = m
    · simp [hlast, tentWeight_physical (show m < m + 1 by omega)]
    · simp [hlast, show k.val + 1 < m + 1 by omega]
  · have hnext : ¬ k.val + 1 < m + 1 := by omega
    have hk0 : k.val ≠ 0 := by omega
    simp only [tentShiftedPos, tentPosOp, tentCreOp, tentAnnOp, tentEmbedHorizon,
      dif_neg hk, dif_neg hk0, dif_neg hnext, mul_zero, ite_self, dite_eq_ite,
      if_neg (show k.val ≠ m by omega)]
    by_cases heq : k.val = m + 1
    · simp [heq]
    · simp [heq, show ¬ k.val - 1 < m + 1 by omega]

/-- For an exact small solve the large-horizon squared residual is a two-coordinate
factorial-weighted sum. It is independent of every further increase in the target horizon. -/
theorem tentShiftedPos_embed_residual_sq {m N : ℕ} (h : m + 1 ≤ N) (σ : ℚ)
    (y v : Fin (2 * (m + 1)) → ℚ) (hy : tentShiftedPos (m + 1) σ y = v) :
    let r := tentShiftedPos N σ (tentEmbedHorizon h y) - tentEmbedHorizon h v
    tentDot r r = (m.factorial : ℚ) * (((m + 1 : ℚ) * y ⟨m + 1, by omega⟩) ^ 2) +
      ((m + 1).factorial : ℚ) * y ⟨m, by omega⟩ ^ 2 := by
  subst v
  let i : Fin (2 * N) := ⟨m, by omega⟩
  let j : Fin (2 * N) := ⟨m + 1, by omega⟩
  let a := (m + 1 : ℚ) * y ⟨m + 1, by omega⟩
  let b := y ⟨m, by omega⟩
  let r := tentShiftedPos N σ (tentEmbedHorizon h y) -
    tentEmbedHorizon h (tentShiftedPos (m + 1) σ y)
  have hr (k : Fin (2 * N)) : r k = (if k = i then a else 0) - (if k = j then b else 0) := by
    simpa [r, Fin.ext_iff, i, j, a, b] using tentShiftedPos_embed_defect h σ y k
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have term (k : Fin (2 * N)) : tentNormSq N k * r k * r k =
      (if k = i then tentNormSq N i * a ^ 2 else 0) +
      (if k = j then tentNormSq N j * b ^ 2 else 0) := by
    rw [hr]
    by_cases hi : k = i
    · subst k
      simp [hij, sq, mul_assoc]
    · by_cases hj : k = j
      · subst k
        simp [hi, sq, mul_assoc]
      · simp [hi, hj]
  change (∑ k : Fin (2 * N), tentNormSq N k * r k * r k) = _
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [tentNormSq_eq_factorial i N (by dsimp [i]; omega),
    tentNormSq_eq_factorial j N (by dsimp [j]; omega)]

/-- A rational lower singular-value estimate for shifted quadrature in the same weight as
the horizon residual. Taking a rational upper bound for twice the square root of the horizon
keeps the entire certificate over the rationals. -/
theorem tentShiftedPos_lower_bound (M : ℕ) {σ B : ℚ} (hB : 0 < B) (hσ : B ≤ σ)
    (hM : 4 * (M : ℚ) ≤ B ^ 2) (y : Fin (2 * M) → ℚ) :
    (σ - B) ^ 2 * tentDot y y ≤
      tentDot (tentShiftedPos M σ y) (tentShiftedPos M σ y) := by
  let x := tentPosOp M y
  have hx : tentDot x x ≤ B ^ 2 * tentDot y y := by
    calc
      tentDot x x ≤ 2 * (tentDot (tentCreOp M y) (tentCreOp M y) +
          tentDot (tentAnnOp M y) (tentAnnOp M y)) := by
        unfold tentDot
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        have hw := (tentNormSq_pos k.val k.isLt).le
        dsimp only [x, tentPosOp]
        nlinarith [mul_nonneg hw (sq_nonneg (tentCreOp M y k - tentAnnOp M y k))]
      _ ≤ 4 * (M : ℚ) * tentDot y y := by
        linarith [tentCreOp_norm_sq_le M y, tentAnnOp_norm_sq_le M y]
      _ ≤ B ^ 2 * tentDot y y := mul_le_mul_of_nonneg_right hM (tentDot_self_nonneg _)
  have hs : (σ - B) * (B ^ 2 * tentDot y y - tentDot x x) ≤
      B * (tentDot (tentShiftedPos M σ y) (tentShiftedPos M σ y) -
        (σ - B) ^ 2 * tentDot y y) := by
    unfold tentDot
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k _
    have hw := (tentNormSq_pos k.val k.isLt).le
    change _ ≤ B * (tentNormSq M k.val * (σ * y k - x k) * (σ * y k - x k)) - _
    nlinarith [mul_nonneg (mul_nonneg (hB.le.trans hσ) hw) (sq_nonneg (B * y k - x k))]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hB).mp
    ((mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr hx)).trans hs))

/-- The two full shifted systems and their enlarged residual, using the physical-sector map
which drops grades 2 and 3 of the smaller solution. -/
theorem tentShiftedPos_two_horizon_replay :
    let y₂ : Fin (2 * 2) → ℚ := ![110, 24, 5, 1] / (fun _ => 526)
    let y₃ : Fin (2 * 3) → ℚ := ![2170, 478, 110, 24, 5, 1] / (fun _ => 10372)
    let e₂ : Fin (2 * 2) → ℚ := ![1, 0, 0, 0]
    let e₃ := tentEmbedHorizon (by decide : 2 ≤ 3) e₂
    let r := tentShiftedPos 3 5 (tentEmbedHorizon (by decide : 2 ≤ 3) y₂) - e₃
    tentShiftedPos 2 5 y₂ = e₂ ∧ tentShiftedPos 3 5 y₃ = e₃ ∧
      r = ![0, 10, -24, 0, 0, 0] / (fun _ => 526) ∧ tentDot r r = 313 / 69169 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | (ext k; fin_cases k <;> norm_num [tentShiftedPos, tentPosOp, tentAnnOp, tentCreOp,
        tentEmbedHorizon, tentWeight, Matrix.cons_val, Fin.isValue])
    | norm_num [tentDot, Fin.sum_univ_succ, tentNormSq, tentShiftedPos, tentPosOp,
        tentAnnOp, tentCreOp, tentEmbedHorizon, tentWeight, Matrix.cons_val, Fin.isValue]

end BookProof.Ultrafinitism.ChapterGegenbauerCCR
