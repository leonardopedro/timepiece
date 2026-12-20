import BookProof.Sirk.ChapterSirkCrtPrecision
import BookProof.Sirk.ChapterSirkFinitePrecision
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Phi4.ChapterScalarSpectralPvm

/-!
# Certified CRT numerical bounds and Neumann stability for continuous-momentum `φ⁴`

This chapter joins the finite-rank Duhamel amplitude/return-probability bounds
(`ChapterScalarAmplitudeDefect`), the inner self-adjoint Stone flow (`ChapterScalarSpectralPvm`),
and the Chinese Remainder Theorem fixed-point calculus (`ChapterSirkCrtPrecision`):

1. **`neumann_inv_perturbation`**: standard Banach-algebra stability of bounded operator inverses
   under small perturbations `‖A⁻¹‖ · ‖A - B‖ < 1`, certifying shifted resolvent solves when matrix
   or Gram approximations suffer CRT/quantization or truncation discrepancies.
2. **`dyadic_crt_exact_recovery`** / **`dyadic_crt_matrix_exact_recovery`**: exact zero-error
   CRT representation (`crtDecodeRat sys (2 ^ K) (crtEncodeReal sys (2 ^ K) q) = q`) for all
   dyadic rationals `q` whose denominator divides `S = 2 ^ K` inside CRT dynamic range.
3. **`phi4_crt_duhamel_return_bound`** and **`phi4_dyadic_crt_duhamel_return_bound`**: end-to-end
   return-probability error bounds combining the general Duhamel signed-amplitude residual budget
   with CRT quantization (and exact zero-CRT-overhead recovery on dyadic amplitudes).
-/

namespace BookProof.Phi4

open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.YangMillsNonAbelianEsa BookProof.HermiteProductCore BookProof.FarisLavine
open scoped InnerProductSpace

noncomputable section

/-! ## 1. Neumann inverse perturbation stability -/

/-- **Neumann series perturbation bound for bounded linear operators.**
If `A_inv` is the two-sided bounded inverse of `A : E →L[ℂ] E` on a complete space `E` and
`‖A_inv‖ * ‖A - B‖ < 1`, then `B` has a two-sided bounded inverse `B_inv` satisfying
`‖A_inv - B_inv‖ ≤ ‖A_inv‖ ^ 2 * ‖A - B‖ / (1 - ‖A_inv‖ * ‖A - B‖)`. -/
theorem neumann_inv_perturbation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B A_inv : E →L[ℂ] E)
    (hL : A_inv.comp A = 1) (hR : A.comp A_inv = 1)
    (hsmall : ‖A_inv‖ * ‖A - B‖ < 1) :
    ∃ B_inv : E →L[ℂ] E,
      B_inv.comp B = 1 ∧ B.comp B_inv = 1 ∧
        ‖A_inv - B_inv‖ ≤ ‖A_inv‖ ^ 2 * ‖A - B‖ / (1 - ‖A_inv‖ * ‖A - B‖) := by
  let X : E →L[ℂ] E := A_inv.comp (A - B)
  have hX_norm : ‖X‖ ≤ ‖A_inv‖ * ‖A - B‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have hX_lt : ‖X‖ < 1 := lt_of_le_of_lt hX_norm hsmall
  have hpow : ∀ n : ℕ, ‖X ^ n‖ ≤ ‖X‖ ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le (X ^ n) X).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg X))
  have hgeom : Summable fun n : ℕ => ‖X‖ ^ n :=
    (hasSum_geometric_of_lt_one (norm_nonneg X) hX_lt).summable
  have hnorm_sum : Summable fun n : ℕ => ‖X ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpow hgeom
  have hsum : Summable fun n : ℕ => X ^ n := hnorm_sum.of_norm
  let Y : E →L[ℂ] E := ∑' n : ℕ, X ^ n
  have hHas : HasSum (fun n : ℕ => X ^ n) Y := hsum.hasSum
  have hTail : HasSum (fun n : ℕ => X ^ (n + 1)) (Y - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => X ^ n)).mpr hHas
    simpa only [Finset.sum_range_one, pow_zero] using h
  have hXY : X * Y = Y - 1 := by
    have hmul : HasSum (fun n : ℕ => X * X ^ n) (X * Y) := hHas.mul_left X
    have heq : (fun n : ℕ => X * X ^ n) = fun n : ℕ => X ^ (n + 1) := by
      funext n
      rw [← pow_succ']
    rw [heq] at hmul
    exact hmul.unique hTail
  have hYX : Y * X = Y - 1 := by
    have hmul : HasSum (fun n : ℕ => X ^ n * X) (Y * X) := hHas.mul_right X
    have heq : (fun n : ℕ => X ^ n * X) = fun n : ℕ => X ^ (n + 1) := by
      funext n
      rw [← pow_succ]
    rw [heq] at hmul
    exact hmul.unique hTail
  have hleftY : Y * (1 - X) = 1 := by
    rw [mul_sub, mul_one, hYX]
    abel
  have hrightY : (1 - X) * Y = 1 := by
    rw [sub_mul, one_mul, hXY]
    abel
  have hB_fac : B = A * (1 - X) := by
    change B = A * (1 - A_inv * (A - B))
    rw [mul_sub, mul_one, ← mul_assoc, show A * A_inv = (1 : E →L[ℂ] E) from hR, one_mul]
    abel
  let B_inv : E →L[ℂ] E := Y.comp A_inv
  refine ⟨B_inv, ?_, ?_, ?_⟩
  · change (Y * A_inv) * B = 1
    rw [hB_fac]
    calc (Y * A_inv) * (A * (1 - X))
        = Y * ((A_inv * A) * (1 - X)) := by simp only [mul_assoc]
      _ = Y * (1 * (1 - X)) := by rw [show A_inv * A = (1 : E →L[ℂ] E) from hL]
      _ = Y * (1 - X) := by rw [one_mul]
      _ = 1 := hleftY
  · change B * (Y * A_inv) = 1
    rw [hB_fac]
    calc (A * (1 - X)) * (Y * A_inv)
        = A * (((1 - X) * Y) * A_inv) := by simp only [mul_assoc]
      _ = A * (1 * A_inv) := by rw [hrightY]
      _ = A * A_inv := by rw [one_mul]
      _ = 1 := hR
  · have hY_norm : ‖Y‖ ≤ (1 - ‖X‖)⁻¹ := by
      have htsum : ‖Y‖ ≤ ∑' n : ℕ, ‖X ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
      have hle : ∑' n : ℕ, ‖X ^ n‖ ≤ ∑' n : ℕ, ‖X‖ ^ n :=
        hnorm_sum.tsum_le_tsum hpow hgeom
      rw [tsum_geometric_of_lt_one (norm_nonneg X) hX_lt] at hle
      exact htsum.trans hle
    have hden_pos : 0 < 1 - ‖A_inv‖ * ‖A - B‖ := sub_pos.mpr hsmall
    have hXden_pos : 0 < 1 - ‖X‖ := sub_pos.mpr hX_lt
    have hY_le : ‖Y‖ ≤ (1 - ‖A_inv‖ * ‖A - B‖)⁻¹ :=
      hY_norm.trans (inv_anti₀ hden_pos (sub_le_sub_left hX_norm 1))
    have hdiff_eq : A_inv - B_inv = -(X * Y * A_inv) := by
      change A_inv - Y * A_inv = -(X * Y * A_inv)
      rw [hXY]
      calc A_inv - Y * A_inv = 1 * A_inv - Y * A_inv := by rw [one_mul]
        _ = (1 - Y) * A_inv := by rw [sub_mul]
        _ = -((Y - 1) * A_inv) := by rw [← neg_mul, neg_sub]
    rw [hdiff_eq, norm_neg]
    have hsub_le : ‖X * Y * A_inv‖ ≤ ‖X‖ * ‖Y‖ * ‖A_inv‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le X Y) (norm_nonneg A_inv))
    have hmul_le : ‖X‖ * ‖Y‖ * ‖A_inv‖ ≤
        (‖A_inv‖ * ‖A - B‖) * (1 - ‖A_inv‖ * ‖A - B‖)⁻¹ * ‖A_inv‖ := by
      refine mul_le_mul (mul_le_mul hX_norm hY_le (norm_nonneg Y) (by positivity))
        le_rfl (norm_nonneg A_inv) (by positivity)
    calc ‖X * Y * A_inv‖
        ≤ ‖X‖ * ‖Y‖ * ‖A_inv‖ := hsub_le
      _ ≤ (‖A_inv‖ * ‖A - B‖) * (1 - ‖A_inv‖ * ‖A - B‖)⁻¹ * ‖A_inv‖ := hmul_le
      _ = ‖A_inv‖ ^ 2 * ‖A - B‖ / (1 - ‖A_inv‖ * ‖A - B‖) := by
          rw [div_eq_mul_inv]
          ring

/-! ## 2. Exact dyadic CRT representation (`S = 2 ^ K`) -/

/-- **Exact CRT representation for dyadic rationals**: when `S = 2 ^ K` and a rational `q`
has denominator dividing `2 ^ K` inside the CRT dynamic range `2 * 2^K * |q| + 1 < P`,
CRT encoding and decoding recover `q` with zero quantization error. -/
theorem dyadic_crt_exact_recovery {k : ℕ} (sys : CrtSystem k) (K : ℕ)
    (q : ℚ) (hdvd : q.den ∣ 2 ^ K)
    (hrange : 2 * ((2 ^ K : ℕ) : ℝ) * |(q : ℝ)| + 1 < (sys.modulus : ℝ)) :
    crtDecodeRat sys (2 ^ K) (crtEncodeReal sys (2 ^ K) (q : ℝ)) = q :=
  crtDecodeRat_crtEncodeReal_exact_of_rat sys (pow_pos (by norm_num) K) q hdvd hrange

/-- **Exact CRT representation for complex matrices with dyadic rational entries**: when every
entry's real and imaginary parts are rationals whose denominators divide `2 ^ K` inside dynamic
range, `crtQuantMatrix sys (2 ^ K) A = A`. -/
theorem dyadic_crt_matrix_exact_recovery {k N m : ℕ} (sys : CrtSystem k) (K : ℕ)
    (A : Matrix (Fin N) (Fin m) ℂ) (Qre Qim : Matrix (Fin N) (Fin m) ℚ)
    (hre_eq : ∀ i j, (A i j).re = (Qre i j : ℝ))
    (him_eq : ∀ i j, (A i j).im = (Qim i j : ℝ))
    (hre_dvd : ∀ i j, (Qre i j).den ∣ 2 ^ K)
    (him_dvd : ∀ i j, (Qim i j).den ∣ 2 ^ K)
    (hre_range : ∀ i j, 2 * ((2 ^ K : ℕ) : ℝ) * |(A i j).re| + 1 < (sys.modulus : ℝ))
    (him_range : ∀ i j, 2 * ((2 ^ K : ℕ) : ℝ) * |(A i j).im| + 1 < (sys.modulus : ℝ)) :
    crtQuantMatrix sys (2 ^ K) A = A := by
  funext i j
  apply Complex.ext
  · simp only [crtQuantMatrix, crtQuantComplex, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      sub_zero, add_zero]
    have hq : crtDecodeRat sys (2 ^ K) (crtEncodeReal sys (2 ^ K) (A i j).re) = Qre i j := by
      rw [hre_eq i j]
      exact dyadic_crt_exact_recovery sys K (Qre i j) (hre_dvd i j)
        (by simpa [hre_eq i j] using hre_range i j)
    rw [hq, ← hre_eq i j]
  · simp only [crtQuantMatrix, crtQuantComplex, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
    have hq : crtDecodeRat sys (2 ^ K) (crtEncodeReal sys (2 ^ K) (A i j).im) = Qim i j := by
      rw [him_eq i j]
      exact dyadic_crt_exact_recovery sys K (Qim i j) (him_dvd i j)
        (by simpa [him_eq i j] using him_range i j)
    rw [hq, ← him_eq i j]

/-! ## 3. CRT-certified Duhamel return-probability error bounds for `φ⁴` -/

private theorem innerStoneFlow_eq_stoneU (p : Parameters) (t : ℝ) :
    innerStoneFlow p t = (innerSelfAdjoint p).stoneU t := by
  have hflow := innerStoneFlow_isStoneFlow p
  exact eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
    (U := innerStoneFlow p) hflow.1 (fun x s => hflow.2.2.2 (x : L2d 4) x.2 s) t

/-- **CRT-certified Duhamel return-probability error bound for `φ⁴`**:
combines the finite-rank Duhamel residual bound on `innerStoneFlow p t` with the CRT
quantization bound `1 / S` on the numerical amplitude `a_num = ⟪ψ, w t⟫`. -/
theorem phi4_crt_duhamel_return_bound (p : Parameters) {k S : ℕ} (sys : CrtSystem k)
    (hS : 0 < S) (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (hre_range : 2 * (S : ℝ) * |(⟪ψ, w t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * (S : ℝ) * |(⟪ψ, w t⟫_ℂ).im| + 1 < (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys S ⟪ψ, w t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤
      2 * (η_duh + 1 / (S : ℝ)) + (η_duh + 1 / (S : ℝ)) ^ 2 := by
  intro a_exact a_crt η_duh
  have hduh : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    have hst := duhamel_signed_amplitude_bound p hψ ht
      hw_dom hw_deriv hr_eq hr_cont
    have heq : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
      innerStoneFlow_eq_stoneU p t
    simpa only [a_exact, heq] using hst
  have hcrt : ‖⟪ψ, w t⟫_ℂ - a_crt‖ ≤ 1 / (S : ℝ) :=
    norm_sub_crtQuantComplex_le sys hS ⟪ψ, w t⟫_ℂ hre_range him_range
  have hamp : ‖a_exact - a_crt‖ ≤ η_duh + 1 / (S : ℝ) := by
    have hsplit : a_exact - a_crt = (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - a_crt) := by
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hduh hcrt)
  have ha_le : ‖a_exact‖ ≤ 1 := by
    calc ‖a_exact‖ = ‖⟪ψ, innerStoneFlow p t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖innerStoneFlow p t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [(innerStoneFlow_isStoneFlow p).2.2.1 t ψ]
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_duh + 1 / (S : ℝ) := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_duh + 1 / (S : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith

/-- **Zero-CRT-overhead specialization on dyadic numerical amplitudes (`S = 2 ^ K`)**:
when the numerical amplitude `⟪ψ, w t⟫` has dyadic rational real and imaginary parts with
denominators dividing `2 ^ K` inside the CRT dynamic range, `crtQuantComplex sys (2 ^ K)`
reproduces `⟪ψ, w t⟫` identically and adds zero CRT error to the Duhamel return-probability
bound. -/
theorem phi4_dyadic_crt_duhamel_return_bound (p : Parameters) {k K : ℕ} (sys : CrtSystem k)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (q_re q_im : ℚ)
    (hre_eq : (⟪ψ, w t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, w t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).im| + 1 < (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, w t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    a_crt = ⟪ψ, w t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * η_duh + η_duh ^ 2 := by
  intro a_exact a_crt η_duh
  have hcrt_eq : a_crt = ⟪ψ, w t⟫_ℂ := by
    apply Complex.ext
    · simp only [a_crt, crtQuantComplex, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
        sub_zero, add_zero]
      have hq : crtDecodeRat sys (2 ^ K) (crtEncodeReal sys (2 ^ K) (⟪ψ, w t⟫_ℂ).re) = q_re := by
        rw [hre_eq]
        exact dyadic_crt_exact_recovery sys K q_re hre_dvd (by simpa [hre_eq] using hre_range)
      rw [hq, ← hre_eq]
    · simp only [a_crt, crtQuantComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      have hq : crtDecodeRat sys (2 ^ K) (crtEncodeReal sys (2 ^ K) (⟪ψ, w t⟫_ℂ).im) = q_im := by
        rw [him_eq]
        exact dyadic_crt_exact_recovery sys K q_im him_dvd (by simpa [him_eq] using him_range)
      rw [hq, ← him_eq]
  refine ⟨hcrt_eq, ?_⟩
  have hduh : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    have hst := duhamel_signed_amplitude_bound p hψ ht
      hw_dom hw_deriv hr_eq hr_cont
    have heq : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
      innerStoneFlow_eq_stoneU p t
    simpa only [a_exact, heq] using hst
  have hamp : ‖a_exact - a_crt‖ ≤ η_duh := by rwa [hcrt_eq]
  have ha_le : ‖a_exact‖ ≤ 1 := by
    calc ‖a_exact‖ = ‖⟪ψ, innerStoneFlow p t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖innerStoneFlow p t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [(innerStoneFlow_isStoneFlow p).2.2.1 t ψ]
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ η_duh ^ 2 := pow_le_pow_left₀ hnn hamp 2
  linarith

/-! ## 4. Concrete IEEE-754 dyadic-rational & Horner-interval certificates (`U4b`) -/

/-- Every dyadic rational `(m : ℚ) / (2 : ℚ) ^ e` has reduced denominator dividing `2 ^ e`. -/
theorem dyadic_den_dvd_pow_two (m : ℤ) (e : ℕ) :
    ((m : ℚ) / (2 : ℚ) ^ e).den ∣ 2 ^ e := by
  have h : ((m : ℚ) / (2 : ℚ) ^ e) = Rat.divInt m (2 ^ e : ℕ) := by
    rw [Rat.divInt_eq_div]
    norm_cast
  rw [h]
  exact Int.ofNat_dvd.mp (Rat.den_dvd m ((2 ^ e : ℕ) : ℤ))

/-- Explicit 4-modulus CRT system `[3, 5, 7, 11]` of total dynamic range `1155`, supporting exact
zero-error recovery of dyadic rationals at scales `S = 2 ^ K` inside dynamic range. -/
def crtSystem_3_5_7_11 : CrtSystem 4 where
  moduli := ![3, 5, 7, 11]
  coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  moduli_ge_two := by
    intro i
    fin_cases i <;> decide

theorem crtSystem_3_5_7_11_modulus : crtSystem_3_5_7_11.modulus = 1155 := by
  decide

/-- Exact IEEE-754 dyadic CRT Duhamel return-probability bound: for dyadic amplitudes
`q_re = m_re / 2 ^ e_re` and `q_im = m_im / 2 ^ e_im` (the representation emitted by
`sm_defect::f64_to_dyadic`) at common scale `K = max e_re e_im`, CRT quantization adds zero error
when inside `sys.modulus`. -/
theorem phi4_ieee_dyadic_crt_duhamel_return_bound (p : Parameters) {k : ℕ} (sys : CrtSystem k)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (m_re m_im : ℤ) (e_re e_im : ℕ)
    (hre_eq : (⟪ψ, w t⟫_ℂ).re = (((m_re : ℚ) / (2 : ℚ) ^ e_re : ℚ) : ℝ))
    (him_eq : (⟪ψ, w t⟫_ℂ).im = (((m_im : ℚ) / (2 : ℚ) ^ e_im : ℚ) : ℝ))
    (hre_range : 2 * ((2 ^ max e_re e_im : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ max e_re e_im : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let K : ℕ := max e_re e_im
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, w t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    a_crt = ⟪ψ, w t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * η_duh + η_duh ^ 2 := by
  have hdvd_re : ((m_re : ℚ) / (2 : ℚ) ^ e_re).den ∣ 2 ^ max e_re e_im :=
    (dyadic_den_dvd_pow_two m_re e_re).trans (pow_dvd_pow 2 (le_max_left e_re e_im))
  have hdvd_im : ((m_im : ℚ) / (2 : ℚ) ^ e_im).den ∣ 2 ^ max e_re e_im :=
    (dyadic_den_dvd_pow_two m_im e_im).trans (pow_dvd_pow 2 (le_max_right e_re e_im))
  exact phi4_dyadic_crt_duhamel_return_bound p sys ψ hψ hnorm ht hw_dom hw_deriv hr_eq hr_cont
    ((m_re : ℚ) / (2 : ℚ) ^ e_re) ((m_im : ℚ) / (2 : ℚ) ^ e_im) hre_eq him_eq
    hdvd_re hdvd_im hre_range him_range

/-- **Concrete rank-2 dyadic CRT return-probability certificate**: instantiates
`phi4_ieee_dyadic_crt_duhamel_return_bound` with the explicit 4-modulus system `crtSystem_3_5_7_11`
(`P = 1155`) at scale `K ≤ 8` (`2^K ≤ 256`) for any unit-disk dyadic amplitude (`|q| ≤ 2`). -/
theorem phi4_rank2_dyadic_crt_return_certificate (p : Parameters)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (m_re m_im : ℤ) {e_re e_im : ℕ} (he_re : e_re ≤ 8) (he_im : e_im ≤ 8)
    (hre_eq : (⟪ψ, w t⟫_ℂ).re = (((m_re : ℚ) / (2 : ℚ) ^ e_re : ℚ) : ℝ))
    (him_eq : (⟪ψ, w t⟫_ℂ).im = (((m_im : ℚ) / (2 : ℚ) ^ e_im : ℚ) : ℝ))
    (hre_le : |(⟪ψ, w t⟫_ℂ).re| ≤ 2) (him_le : |(⟪ψ, w t⟫_ℂ).im| ≤ 2) :
    let K : ℕ := max e_re e_im
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_3_5_7_11 (2 ^ K) ⟪ψ, w t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    a_crt = ⟪ψ, w t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * η_duh + η_duh ^ 2 := by
  have hK : max e_re e_im ≤ 8 := max_le he_re he_im
  have hpow : ((2 ^ max e_re e_im : ℕ) : ℝ) ≤ (256 : ℝ) := by
    have hn : 2 ^ max e_re e_im ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hK
    exact_mod_cast hn.trans (by decide : 2 ^ 8 ≤ 256)
  have hre_range :
      2 * ((2 ^ max e_re e_im : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).re| + 1 <
        (crtSystem_3_5_7_11.modulus : ℝ) := by
    have hmod : (crtSystem_3_5_7_11.modulus : ℝ) = 1155 := by
      exact_mod_cast crtSystem_3_5_7_11_modulus
    have hmul : 2 * ((2 ^ max e_re e_im : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).re| ≤ 2 * 256 * 2 := by
      gcongr
    linarith
  have him_range :
      2 * ((2 ^ max e_re e_im : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).im| + 1 <
        (crtSystem_3_5_7_11.modulus : ℝ) := by
    have hmod : (crtSystem_3_5_7_11.modulus : ℝ) = 1155 := by
      exact_mod_cast crtSystem_3_5_7_11_modulus
    have hmul : 2 * ((2 ^ max e_re e_im : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).im| ≤ 2 * 256 * 2 := by
      gcongr
    linarith
  exact phi4_ieee_dyadic_crt_duhamel_return_bound p crtSystem_3_5_7_11 ψ hψ hnorm ht
    hw_dom hw_deriv hr_eq hr_cont m_re m_im e_re e_im hre_eq him_eq hre_range him_range

/-- **Interval-enclosed Horner return-probability bound**: connecting `CertInterval.evalHorner`
to `phi4_dyadic_crt_duhamel_return_bound`, any interval `I` containing the Duhamel amplitude
charge `η_duh` encloses the full return-probability discrepancy inside
`(CertInterval.evalHorner [0, 2, 1] I).hi`. -/
theorem phi4_horner_certInterval_duhamel_return_bound (p : Parameters) {k K : ℕ}
    (sys : CrtSystem k) (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (q_re q_im : ℚ)
    (hre_eq : (⟪ψ, w t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, w t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, w t⟫_ℂ).im| + 1 < (sys.modulus : ℝ))
    (I : CertInterval)
    (hI : I.Mem (‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, w t⟫_ℂ
    a_crt = ⟪ψ, w t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ (CertInterval.evalHorner [0, 2, 1] I).hi := by
  have hcrt := phi4_dyadic_crt_duhamel_return_bound p sys ψ hψ hnorm ht hw_dom hw_deriv hr_eq
    hr_cont q_re q_im hre_eq him_eq hre_dvd him_dvd hre_range him_range
  dsimp only at hcrt ⊢
  refine ⟨hcrt.1, hcrt.2.trans ?_⟩
  have hpoly : CertInterval.polyEval [0, 2, 1]
      (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖) =
      2 * (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖) +
      (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖) ^ 2 := by
    simp [CertInterval.polyEval]
    ring
  rw [← hpoly]
  exact CertInterval.polyEval_le_of_mem [0, 2, 1] I hI

/-! ## 5. Taylor-polynomial remainder bridge (`V3a`) -/

/-- `m! * n! ≤ (m + n)!` for all `m, n : ℕ`. -/
private lemma factorial_mul_factorial_le_add (m n : ℕ) :
    m.factorial * n.factorial ≤ (m + n).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : (m + 1).factorial * n.factorial =
          (m + 1) * (m.factorial * n.factorial) := by rw [Nat.factorial_succ]; ring
      rw [h1, show m + 1 + n = (m + n) + 1 by omega, Nat.factorial_succ]
      calc (m + 1) * (m.factorial * n.factorial)
          ≤ (m + 1) * (m + n).factorial := Nat.mul_le_mul_left _ ih
        _ ≤ (m + n + 1) * (m + n).factorial := by
            gcongr
            omega

theorem norm_apply_exp_sub_taylor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (s : ℝ) (d : ℕ) (c : E) :
    ‖NormedSpace.exp ((s : ℂ) • G) c -
        ∑ k ∈ Finset.range (d + 1),
          (((s : ℂ) ^ k / (k.factorial : ℂ)) • (G ^ k)) c‖ ≤
      (‖G‖ * |s|) ^ (d + 1) / ((d + 1).factorial : ℝ) *
        Real.exp (‖G‖ * |s|) * ‖c‖ := by
  set A : E →L[ℂ] E := (s : ℂ) • G with hA_def
  set r : ℝ := ‖G‖ * |s| with hr_def
  have hAnorm : ‖A‖ = r := by
    rw [hr_def, hA_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have hpow : ∀ k : ℕ, A ^ k = ((s : ℂ) ^ k) • G ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, ← pow_succ]
  have hterm_eq : ∀ k : ℕ,
      ((((s : ℂ) ^ k / (k.factorial : ℂ)) • (G ^ k)) c) =
        ((((k.factorial : ℂ)⁻¹) • A ^ k) c) := by
    intro k
    rw [hpow k, div_eq_mul_inv, mul_comm ((s : ℂ) ^ k), smul_smul]
  have hsumCLM : Summable
      (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n)) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := E →L[ℂ] E) A
  have happly := (ContinuousLinearMap.apply ℂ E c).map_tsum hsumCLM
  have hspace : (NormedSpace.exp A) c =
      ∑' n : ℕ, ((((n.factorial : ℂ)⁻¹) • A ^ n) c) := by
    have hexp : NormedSpace.exp A =
        ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n) := by
      simpa using congrFun (NormedSpace.exp_eq_tsum ℂ) A
    rw [hexp]
    exact happly
  let f : ℕ → E := fun n => ((((n.factorial : ℂ)⁻¹) • A ^ n) c)
  have hsumF : Summable f :=
    hsumCLM.mapL (ContinuousLinearMap.apply ℂ E c)
  have hf : HasSum f (NormedSpace.exp A c) := by
    rw [hspace]
    exact hsumF.hasSum
  have hpartial : ∑ k ∈ Finset.range (d + 1),
      ((((s : ℂ) ^ k / (k.factorial : ℂ)) • (G ^ k)) c) =
      ∑ k ∈ Finset.range (d + 1), f k := by
    simp [f, hterm_eq]
  rw [hpartial]
  have htail : HasSum (fun k : ℕ => f (k + (d + 1)))
      ((NormedSpace.exp A) c - ∑ k ∈ Finset.range (d + 1), f k) :=
    (hasSum_nat_add_iff' (d + 1)).mpr hf
  have hpow_norm : ∀ n : ℕ, ‖A ^ n‖ ≤ r ^ n := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero]
        have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
          intro x
          simp
        simpa using h1
    | succ n ih =>
        rw [pow_succ, pow_succ]
        calc ‖A ^ n * A‖ ≤ ‖A ^ n‖ * ‖A‖ := norm_mul_le _ _
          _ ≤ r ^ n * r := by
              exact mul_le_mul ih (le_of_eq hAnorm) (norm_nonneg A)
                (pow_nonneg (by rw [← hAnorm]; exact norm_nonneg A) n)
  have hterm_le : ∀ k : ℕ,
      ‖f (k + (d + 1))‖ ≤
        (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) * (r ^ k / (k.factorial : ℝ)) := by
    intro k
    have hcast : ‖(((k + (d + 1)).factorial : ℂ)⁻¹ : ℂ)‖ =
        1 / ((k + (d + 1)).factorial : ℝ) := by
      rw [norm_inv, Complex.norm_natCast, one_div]
    have hbound : ‖f (k + (d + 1))‖ ≤
        ‖(((k + (d + 1)).factorial : ℂ)⁻¹ : ℂ)‖ *
          ‖A ^ (k + (d + 1))‖ * ‖c‖ := by
      calc ‖f (k + (d + 1))‖
          = ‖(((k + (d + 1)).factorial : ℂ)⁻¹ : ℂ)‖ *
              ‖(A ^ (k + (d + 1))) c‖ := by
            simp [f, ContinuousLinearMap.smul_apply, norm_smul]
        _ ≤ ‖(((k + (d + 1)).factorial : ℂ)⁻¹ : ℂ)‖ *
              (‖A ^ (k + (d + 1))‖ * ‖c‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖(((k + (d + 1)).factorial : ℂ)⁻¹ : ℂ)‖ *
              ‖A ^ (k + (d + 1))‖ * ‖c‖ := by ring
    have hpow_le : ‖A ^ (k + (d + 1))‖ ≤ r ^ (k + (d + 1)) := hpow_norm _
    have hfac : ((d + 1).factorial * k.factorial : ℕ) ≤ (k + (d + 1)).factorial := by
      simpa [Nat.add_comm] using factorial_mul_factorial_le_add (d + 1) k
    have hfacpos : (0 : ℝ) < (((d + 1).factorial * k.factorial : ℕ) : ℝ) := by
      positivity
    have hfacle : (((d + 1).factorial * k.factorial : ℕ) : ℝ) ≤
        ((k + (d + 1)).factorial : ℝ) := by exact_mod_cast hfac
    have hprod : (((d + 1).factorial * k.factorial : ℕ) : ℝ) =
        ((d + 1).factorial : ℝ) * (k.factorial : ℝ) := by push_cast; ring
    have hinv : (1 : ℝ) / ((k + (d + 1)).factorial : ℝ) ≤
        1 / (((d + 1).factorial : ℝ) * (k.factorial : ℝ)) := by
      have := one_div_le_one_div_of_le hfacpos hfacle
      simpa [hprod] using this
    calc ‖f (k + (d + 1))‖
        ≤ (1 / ((k + (d + 1)).factorial : ℝ)) * r ^ (k + (d + 1)) * ‖c‖ := by
          rw [hcast] at hbound
          exact hbound.trans (by
            gcongr)
      _ ≤ (1 / (((d + 1).factorial : ℝ) * (k.factorial : ℝ))) *
            r ^ (k + (d + 1)) * ‖c‖ := by
          gcongr
      _ = (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) *
            (r ^ k / (k.factorial : ℝ)) := by
          rw [pow_add]
          field_simp
  have hgeo_sum : Summable (fun k : ℕ => r ^ k / (k.factorial : ℝ)) := by
    have hbase : Summable (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • r ^ n : ℝ)) :=
      NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) r
    exact hbase.congr fun n => by simp [div_eq_mul_inv, mul_comm]
  have hbound_sum : Summable (fun k : ℕ =>
      (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) *
        (r ^ k / (k.factorial : ℝ))) := hgeo_sum.mul_left _
  have htail_norm : Summable (fun k : ℕ => ‖f (k + (d + 1))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm_le hbound_sum
  have hsum_le : ‖∑' k : ℕ, f (k + (d + 1))‖ ≤
      ∑' k : ℕ, ‖f (k + (d + 1))‖ :=
    norm_tsum_le_tsum_norm htail_norm
  have htsum_le : ∑' k : ℕ, ‖f (k + (d + 1))‖ ≤
      ∑' k : ℕ, (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) *
        (r ^ k / (k.factorial : ℝ)) :=
    htail_norm.tsum_le_tsum hterm_le hbound_sum
  have hexp_r : ∑' k : ℕ, r ^ k / (k.factorial : ℝ) = Real.exp r := by
    have hh : Real.exp r = ∑' n : ℕ, (((n.factorial : ℝ)⁻¹) • r ^ n) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa using congrFun (NormedSpace.exp_eq_tsum ℝ) r
    rw [hh]
    refine tsum_congr fun k => ?_
    simp [div_eq_mul_inv, mul_comm]
  have htsum_eq : ∑' k : ℕ,
      (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) *
        (r ^ k / (k.factorial : ℝ)) =
      (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) * Real.exp r := by
    rw [tsum_mul_left, hexp_r]
  calc ‖(NormedSpace.exp A) c - ∑ k ∈ Finset.range (d + 1), f k‖
      = ‖∑' k : ℕ, f (k + (d + 1))‖ := by rw [← htail.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖f (k + (d + 1))‖ := hsum_le
    _ ≤ ∑' k : ℕ, (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) *
          (r ^ k / (k.factorial : ℝ)) := htsum_le
    _ = (r ^ (d + 1) / ((d + 1).factorial : ℝ) * ‖c‖) * Real.exp r := htsum_eq
    _ = r ^ (d + 1) / ((d + 1).factorial : ℝ) * Real.exp r * ‖c‖ := by ring


/-- **Taylor-remainder Duhamel return-probability bound (`V3a`).**  When the finite-rank
Duhamel state `w(s)` is tracked by its degree-`d` Taylor polynomial `p_d(s)` to within
`rem` on `[0,t]` (for example `rem = rem_d(‖G‖, t)` from
`norm_apply_exp_sub_taylor_le` for `p_d(s) = V(∑_{k≤d} (s^k/k!) G^k c)`), and
the amplitude `⟪ψ, p_d t⟫` is dyadic at scale `K` inside the CRT range, then replacing the
numerical amplitude `⟪ψ, w t⟫` by `⟪ψ, p_d t⟫` adds `rem` to the Duhamel charge and the
Dyadic CRT map reproduces `⟪ψ, p_d t⟫` exactly.  The return-probability discrepancy is
bounded purely by `η_duh + rem`. -/
theorem phi4_taylor_duhamel_return_bound (p : Parameters) {k K : ℕ} (sys : CrtSystem k)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (q_re q_im : ℚ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 < (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * (η_duh + rem) + (η_duh + rem) ^ 2 := by
  intro a_exact a_crt η_duh
  have hcrt_eq : a_crt = ⟪ψ, p_d t⟫_ℂ := by
    apply Complex.ext
    · simp only [a_crt, crtQuantComplex, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
        sub_zero, add_zero]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψ, p_d t⟫_ℂ).re) = q_re := by
        rw [hre_eq]
        exact dyadic_crt_exact_recovery sys K q_re hre_dvd
          (by simpa [hre_eq] using hre_range)
      rw [hq, ← hre_eq]
    · simp only [a_crt, crtQuantComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψ, p_d t⟫_ℂ).im) = q_im := by
        rw [him_eq]
        exact dyadic_crt_exact_recovery sys K q_im him_dvd
          (by simpa [him_eq] using him_range)
      rw [hq, ← him_eq]
  refine ⟨hcrt_eq, ?_⟩
  have hduh : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    have hst := duhamel_signed_amplitude_bound p hψ ht hw_dom hw_deriv hr_eq hr_cont
    have heq : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
      innerStoneFlow_eq_stoneU p t
    simpa only [a_exact, heq] using hst
  have hinner_rem : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm hrem (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
      (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by abel
  have hamp_raw : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ η_duh + rem := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hduh hinner_rem)
  have hamp : ‖a_exact - a_crt‖ ≤ η_duh + rem := by rwa [hcrt_eq]
  have ha_le : ‖a_exact‖ ≤ 1 := by
    calc ‖a_exact‖ = ‖⟪ψ, innerStoneFlow p t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖innerStoneFlow p t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [(innerStoneFlow_isStoneFlow p).2.2.1 t ψ]
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_duh + rem := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_duh + rem) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith

set_option maxHeartbeats 1000000 in
-- reason: the extra mismatch integral term makes the final arithmetic split heavier.
/-- **Near-real Taylor Duhamel return bound with approximate endpoints.**  Generalizes
`phi4_taylor_duhamel_return_bound` to seeds with `‖conjL2 4 ψ - ψ‖ ≤ ε`; the signed
Duhamel charge gains the mismatch term `ε ∫₀ᵗ ‖r s‖ ds`.  The endpoint dyadic CRT
recovery and the `rem` absorption are unchanged. -/
theorem phi4_taylor_duhamel_return_bound_near (p : Parameters) {k K : ℕ}
    (sys : CrtSystem k)
    (ψ : L2d 4) {ε : ℝ} (hψ : ‖conjL2 4 ψ - ψ‖ ≤ ε) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (q_re q_im : ℚ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
      (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
      (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖r s‖)
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      |‖a_exact‖ ^ 2 - ‖a_crt‖ ^ 2| ≤ 2 * (η_duh + rem) + (η_duh + rem) ^ 2 := by
  intro a_exact a_crt η_duh
  have hcrt_eq : a_crt = ⟪ψ, p_d t⟫_ℂ := by
    apply Complex.ext
    · simp only [a_crt, crtQuantComplex, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
        sub_zero, add_zero]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψ, p_d t⟫_ℂ).re) = q_re := by
        rw [hre_eq]
        exact dyadic_crt_exact_recovery sys K q_re hre_dvd
          (by simpa [hre_eq] using hre_range)
      rw [hq, ← hre_eq]
    · simp only [a_crt, crtQuantComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      have hq : crtDecodeRat sys (2 ^ K)
          (crtEncodeReal sys (2 ^ K) (⟪ψ, p_d t⟫_ℂ).im) = q_im := by
        rw [him_eq]
        exact dyadic_crt_exact_recovery sys K q_im him_dvd
          (by simpa [him_eq] using him_range)
      rw [hq, ← him_eq]
  refine ⟨hcrt_eq, ?_⟩
  have hduh : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    have hst := duhamel_signed_amplitude_bound_near p hψ ht
      hw_dom hw_deriv hr_eq hr_cont
    have heq : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
      innerStoneFlow_eq_stoneU p t
    simpa only [a_exact, heq] using hst
  have hinner_rem : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm hrem (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
      (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by abel
  have hamp_raw : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ η_duh + rem := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hduh hinner_rem)
  have hamp : ‖a_exact - a_crt‖ ≤ η_duh + rem := by rwa [hcrt_eq]
  have ha_le : ‖a_exact‖ ≤ 1 := by
    calc ‖a_exact‖ = ‖⟪ψ, innerStoneFlow p t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖innerStoneFlow p t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [(innerStoneFlow_isStoneFlow p).2.2.1 t ψ]
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_duh + rem := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_duh + rem) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith

end

end BookProof.Phi4
