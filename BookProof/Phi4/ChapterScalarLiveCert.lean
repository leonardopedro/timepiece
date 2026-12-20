import BookProof.Phi4.ChapterScalarCrtCertificate

/-!
# Kernel-checked live Rust dyadic certificates for `φ⁴`

Concrete dyadic-rational data exported by `sm_defect::phi4_dyadic_certificate_json`
for the two canonical cells `C = 2, m = 2, t = 0.01` and
`C = 8, m = 4, t = 0.05` (`basis_V`, `action_HV`, `generator_G`, `seed_c`,
`neumann_shift_margin`, `amplitude`, `duhamel_bound`, `return_probability_interval`).
The exported scalar fields are transcribed verbatim from the JSON payloads; the
arithmetic conditions needed by `phi4_taylor_duhamel_return_bound` are proved in
the kernel with `norm_num`.

The CRT modulus system uses the first fourteen odd primes up to `47`, whose product
`307444891294245705` exceeds `2 * 2 ^ 56`, so exact recovery covers every dyadic
amplitude scale in both cells.
-/

namespace BookProof.Phi4

open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.YangMillsNonAbelianEsa BookProof.HermiteProductCore BookProof.FarisLavine
open scoped InnerProductSpace

noncomputable section

/-! ## Enlarged CRT modulus system -/

/-- The first fourteen odd primes `3, 5, ..., 47`; product `307444891294245705`. -/
def crtSystem_47 : CrtSystem 14 where
  moduli := ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
  coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | decide
  moduli_ge_two := by
    intro i
    fin_cases i <;> decide

theorem crtSystem_47_modulus : crtSystem_47.modulus = 307444891294245705 := by
  decide

/-- Concrete `C = 2, m = 2, t = 0.01` cell export. -/
def c2_amp_re : ℚ := (8995648217882595 : ℚ) / (2 : ℚ) ^ 53
def c2_amp_im : ℚ := (-1481366096293557 : ℚ) / (2 : ℚ) ^ 56
def c2_duh : ℚ := (5796382673772455 : ℚ) / (2 : ℚ) ^ 62
def c2_margin : ℚ := (5665813016067377 : ℚ) / (2 : ℚ) ^ 91
def c2_amp_lo : ℚ := (1151686891287466127 : ℚ) / (2 : ℚ) ^ 60
def c2_amp_hi : ℚ := (71980430705466633 : ℚ) / (2 : ℚ) ^ 56
def c2_prob_lo : ℚ := (1120664388306035 : ℚ) / (2 : ℚ) ^ 50
def c2_prob_hi : ℚ := (4505275426585685 : ℚ) / (2 : ℚ) ^ 52

/-- Concrete `C = 8, m = 4, t = 0.05` cell export. -/
def c8_amp_re : ℚ := (4412889438496915 : ℚ) / (2 : ℚ) ^ 52
def c8_amp_im : ℚ := (-3546309206723033 : ℚ) / (2 : ℚ) ^ 55
def c8_duh : ℚ := (2280120762519573 : ℚ) / (2 : ℚ) ^ 59
def c8_margin : ℚ := (5350481156094943 : ℚ) / (2 : ℚ) ^ 90
def c8_amp_lo : ℚ := (1135385196364896837 : ℚ) / (2 : ℚ) ^ 60
def c8_amp_hi : ℚ := (567692598182448419 : ℚ) / (2 : ℚ) ^ 59
def c8_prob_lo : ℚ := (4332624613112185 : ℚ) / (2 : ℚ) ^ 52
def c8_prob_hi : ℚ := (8805589188081313 : ℚ) / (2 : ℚ) ^ 53

theorem c2_arithmetic :
    (c2_margin : ℝ) < 1 ∧ 0 ≤ (c2_duh : ℝ) ∧ (c2_duh : ℝ) ≤ (c2_amp_lo : ℝ) ∧
    0 ≤ (c2_amp_hi : ℝ) ∧
    (c2_amp_lo : ℝ) ^ 2 ≤ (c2_amp_re : ℝ) ^ 2 + (c2_amp_im : ℝ) ^ 2 ∧
    (c2_amp_re : ℝ) ^ 2 + (c2_amp_im : ℝ) ^ 2 ≤ (c2_amp_hi : ℝ) ^ 2 ∧
    (c2_prob_lo : ℝ) ≤ ((c2_amp_lo : ℝ) - (c2_duh : ℝ)) ^ 2 ∧
    ((c2_amp_hi : ℝ) + (c2_duh : ℝ)) ^ 2 ≤ (c2_prob_hi : ℝ) := by
  norm_num [c2_margin, c2_duh, c2_amp_lo, c2_amp_hi, c2_amp_re, c2_amp_im,
    c2_prob_lo, c2_prob_hi]

theorem c8_arithmetic :
    (c8_margin : ℝ) < 1 ∧ 0 ≤ (c8_duh : ℝ) ∧ (c8_duh : ℝ) ≤ (c8_amp_lo : ℝ) ∧
    0 ≤ (c8_amp_hi : ℝ) ∧
    (c8_amp_lo : ℝ) ^ 2 ≤ (c8_amp_re : ℝ) ^ 2 + (c8_amp_im : ℝ) ^ 2 ∧
    (c8_amp_re : ℝ) ^ 2 + (c8_amp_im : ℝ) ^ 2 ≤ (c8_amp_hi : ℝ) ^ 2 ∧
    (c8_prob_lo : ℝ) ≤ ((c8_amp_lo : ℝ) - (c8_duh : ℝ)) ^ 2 ∧
    ((c8_amp_hi : ℝ) + (c8_duh : ℝ)) ^ 2 ≤ (c8_prob_hi : ℝ) := by
  norm_num [c8_margin, c8_duh, c8_amp_lo, c8_amp_hi, c8_amp_re, c8_amp_im,
    c8_prob_lo, c8_prob_hi]

theorem c2_crt_range :
    2 * ((2 ^ 56 : ℕ) : ℝ) * |(c2_amp_re : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) ∧
    2 * ((2 ^ 56 : ℕ) : ℝ) * |(c2_amp_im : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  norm_num [c2_amp_re, c2_amp_im]

theorem c8_crt_range :
    2 * ((2 ^ 55 : ℕ) : ℝ) * |(c8_amp_re : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) ∧
    2 * ((2 ^ 55 : ℕ) : ℝ) * |(c8_amp_im : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  norm_num [c8_amp_re, c8_amp_im]

private theorem innerStoneFlow_eq_stoneU_local (p : Parameters) (t : ℝ) :
    innerStoneFlow p t = (innerSelfAdjoint p).stoneU t := by
  have hflow := innerStoneFlow_isStoneFlow p
  exact eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
    (U := innerStoneFlow p) hflow.1 (fun x s => hflow.2.2.2 (x : L2d 4) x.2 s) t

/-- **Live-cell return-probability interval enclosure.**  Combines the Duhamel
signed-amplitude bound and the inner-product remainder with exact dyadic CRT
recovery (`phi4_taylor_duhamel_return_bound`) and turns the amplitude disk of radius
`B` into a return-probability interval lying inside the live Rust interval
`[prob_lo, prob_hi]`. -/
theorem live_cell_return_interval (p : Parameters) {k K : ℕ} (sys : CrtSystem k)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (q_re q_im : ℚ) {B amp_lo amp_hi prob_lo prob_hi : ℚ}
    (hB : 0 ≤ (B : ℝ))
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 < (sys.modulus : ℝ))
    (hB_le_lo : (B : ℝ) ≤ (amp_lo : ℝ)) (hhi_nn : 0 ≤ (amp_hi : ℝ))
    (hsq_lo : (amp_lo : ℝ) ^ 2 ≤ (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2)
    (hsq_hi : (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2 ≤ (amp_hi : ℝ) ^ 2)
    (hprob_lo : (prob_lo : ℝ) ≤ ((amp_lo : ℝ) - (B : ℝ)) ^ 2)
    (hprob_hi : ((amp_hi : ℝ) + (B : ℝ)) ^ 2 ≤ (prob_hi : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (B : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (prob_hi : ℝ) := by
  intro a_exact a_crt
  let η_duh : ℝ :=
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
  have hbound := phi4_taylor_duhamel_return_bound p sys ψ hψ hnorm ht hw_dom hw_deriv
    hr_eq hr_cont p_d rem hrem q_re q_im hre_eq him_eq hre_dvd him_dvd
    hre_range him_range
  refine ⟨hbound.1, ?_⟩
  have hduh := duhamel_signed_amplitude_bound p hψ ht hw_dom hw_deriv hr_eq hr_cont
  have heqflow : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
    innerStoneFlow_eq_stoneU_local p t
  have hduh' : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    simpa only [a_exact, η_duh, heqflow] using hduh
  have hrem_inner : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm hrem (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hamp : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ (B : ℝ) := by
    have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
        (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by ring
    rw [hsplit]
    calc ‖(a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ)‖
        ≤ ‖a_exact - ⟪ψ, w t⟫_ℂ‖ + ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ η_duh + rem := add_le_add hduh' hrem_inner
      _ ≤ (B : ℝ) := hcharge
  let qz : ℂ := (q_re : ℂ) + (q_im : ℂ) * Complex.I
  have hq_eq : ⟪ψ, p_d t⟫_ℂ = qz := by
    apply Complex.ext
    · simpa [qz] using hre_eq
    · simpa [qz] using him_eq
  have hq_bound : ‖a_exact - qz‖ ≤ (B : ℝ) := by
    rwa [← hq_eq]
  have hq_sq : ‖qz‖ ^ 2 = (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [qz]
    ring
  have hlo_nn : 0 ≤ (amp_lo : ℝ) := by linarith [hB, hB_le_lo]
  have hq_lo : (amp_lo : ℝ) ≤ ‖qz‖ := by
    have hsq : (amp_lo : ℝ) ^ 2 ≤ ‖qz‖ ^ 2 := by rwa [hq_sq]
    have habs : |(amp_lo : ℝ)| ≤ |‖qz‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hlo_nn, abs_of_nonneg (norm_nonneg qz)] at habs
  have hq_hi : ‖qz‖ ≤ (amp_hi : ℝ) := by
    have hsq : ‖qz‖ ^ 2 ≤ (amp_hi : ℝ) ^ 2 := by rwa [hq_sq]
    have habs : |‖qz‖| ≤ |(amp_hi : ℝ)| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg qz), abs_of_nonneg hhi_nn] at habs
  have hA_lo : (amp_lo : ℝ) - (B : ℝ) ≤ ‖a_exact‖ := by
    have htri : ‖qz‖ - ‖a_exact‖ ≤ ‖qz - a_exact‖ := norm_sub_norm_le qz a_exact
    have hrev : ‖qz - a_exact‖ = ‖a_exact - qz‖ := norm_sub_rev _ _
    linarith
  have hA_hi : ‖a_exact‖ ≤ (amp_hi : ℝ) + (B : ℝ) := by
    have hsplit : a_exact = qz + (a_exact - qz) := by ring
    rw [hsplit]
    calc ‖qz + (a_exact - qz)‖
        ≤ ‖qz‖ + ‖a_exact - qz‖ := norm_add_le _ _
      _ ≤ (amp_hi : ℝ) + (B : ℝ) := add_le_add hq_hi hq_bound
  have hA_lo_nn : 0 ≤ (amp_lo : ℝ) - (B : ℝ) := by linarith
  have hsq_lower : ((amp_lo : ℝ) - (B : ℝ)) ^ 2 ≤ ‖a_exact‖ ^ 2 :=
    pow_le_pow_left₀ hA_lo_nn hA_lo 2
  have hsq_upper : ‖a_exact‖ ^ 2 ≤ ((amp_hi : ℝ) + (B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_hi 2
  exact ⟨le_trans hprob_lo hsq_lower, le_trans hsq_upper hprob_hi⟩

set_option maxHeartbeats 1000000 in
-- reason: the near-real signed Duhamel charge carries an extra mismatch integral term.
/-- **Near-real signed-charge live-cell enclosure with approximate endpoint.**
Accepts a seed with `‖conjL2 4 ψ - ψ‖ ≤ ε` and an arbitrary reference amplitude `a_ref`
in place of an exact dyadic CRT equality.  The budget is the signed Duhamel charge
(with the mismatch term `ε ∫₀ᵗ ‖r s‖ ds`), the endpoint remainder `rem`, and the
amplitude approximation `δ`. -/
theorem live_cell_return_interval_near_approx (p : Parameters)
    (ψ : L2d 4) {ε : ℝ} (hψ : ‖conjL2 4 ψ - ψ‖ ≤ ε) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem δ : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (a_ref : ℂ) {B amp_lo amp_hi prob_lo prob_hi : ℚ}
    (hδ : ‖⟪ψ, p_d t⟫_ℂ - a_ref‖ ≤ δ)
    (hA_lo_nn : 0 ≤ (amp_lo : ℝ) - (B : ℝ))
    (hA_lo_ref : (amp_lo : ℝ) ≤ ‖a_ref‖) (hA_hi_ref : ‖a_ref‖ ≤ (amp_hi : ℝ))
    (hprob_lo : (prob_lo : ℝ) ≤ ((amp_lo : ℝ) - (B : ℝ)) ^ 2)
    (hprob_hi : ((amp_hi : ℝ) + (B : ℝ)) ^ 2 ≤ (prob_hi : ℝ))
    (hcharge :
      (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖r s‖)) + rem + δ ≤ (B : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    (prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (prob_hi : ℝ) := by
  intro a_exact
  let η_duh : ℝ :=
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
      (∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
      ε * (∫ s in (0 : ℝ)..t, ‖r s‖)
  have hduh := duhamel_signed_amplitude_bound_near p hψ ht
    hw_dom hw_deriv hr_eq hr_cont
  have heqflow : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
    innerStoneFlow_eq_stoneU_local p t
  have hduh' : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    simpa only [a_exact, η_duh, heqflow] using hduh
  have hrem_inner : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm hrem (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hsplit1 : a_exact - ⟪ψ, p_d t⟫_ℂ =
      (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by ring
  have hend : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ η_duh + rem := by
    rw [hsplit1]
    exact (norm_add_le _ _).trans (add_le_add hduh' hrem_inner)
  have hcharge' : (η_duh + rem) + δ ≤ (B : ℝ) := by
    simpa only [η_duh, add_assoc] using hcharge
  have hq_bound : ‖a_exact - a_ref‖ ≤ (B : ℝ) := by
    have hsplit2 : a_exact - a_ref =
        (a_exact - ⟪ψ, p_d t⟫_ℂ) + (⟪ψ, p_d t⟫_ℂ - a_ref) := by ring
    rw [hsplit2]
    calc ‖(a_exact - ⟪ψ, p_d t⟫_ℂ) + (⟪ψ, p_d t⟫_ℂ - a_ref)‖
        ≤ ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ + ‖⟪ψ, p_d t⟫_ℂ - a_ref‖ :=
          norm_add_le _ _
      _ ≤ (η_duh + rem) + δ := add_le_add hend hδ
      _ ≤ (B : ℝ) := hcharge'
  have hA_lo : (amp_lo : ℝ) - (B : ℝ) ≤ ‖a_exact‖ := by
    have htri : ‖a_ref‖ - ‖a_exact‖ ≤ ‖a_ref - a_exact‖ :=
      norm_sub_norm_le a_ref a_exact
    have hrev : ‖a_ref - a_exact‖ = ‖a_exact - a_ref‖ := norm_sub_rev _ _
    linarith
  have hA_hi : ‖a_exact‖ ≤ (amp_hi : ℝ) + (B : ℝ) := by
    have hsplit : a_exact = a_ref + (a_exact - a_ref) := by ring
    rw [hsplit]
    calc ‖a_ref + (a_exact - a_ref)‖
        ≤ ‖a_ref‖ + ‖a_exact - a_ref‖ := norm_add_le _ _
      _ ≤ (amp_hi : ℝ) + (B : ℝ) := add_le_add hA_hi_ref hq_bound
  have hsq_lower : ((amp_lo : ℝ) - (B : ℝ)) ^ 2 ≤ ‖a_exact‖ ^ 2 :=
    pow_le_pow_left₀ hA_lo_nn hA_lo 2
  have hsq_upper : ‖a_exact‖ ^ 2 ≤ ((amp_hi : ℝ) + (B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_hi 2
  exact ⟨le_trans hprob_lo hsq_lower, le_trans hsq_upper hprob_hi⟩

/-- **Exact-Stone-flow live-cell enclosure.**  Taking `w` to be the exact
inner flow and `r = 0` discharges the arbitrary Duhamel-charge hypothesis:
the charge terms vanish, so the only remaining data are the endpoint
approximation error `rem ≤ B` and the finite-vector inner products. -/
theorem live_cell_return_interval_of_innerStoneFlow (p : Parameters) {k K : ℕ}
    (sys : CrtSystem k)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hψdom : ψ ∈ (innerSelfAdjoint p).domain)
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖innerStoneFlow p t ψ - p_d t‖ ≤ rem)
    (q_re q_im : ℚ) {B amp_lo amp_hi prob_lo prob_hi : ℚ}
    (hB : 0 ≤ (B : ℝ))
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 < (sys.modulus : ℝ))
    (hB_le_lo : (B : ℝ) ≤ (amp_lo : ℝ)) (hhi_nn : 0 ≤ (amp_hi : ℝ))
    (hsq_lo : (amp_lo : ℝ) ^ 2 ≤ (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2)
    (hsq_hi : (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2 ≤ (amp_hi : ℝ) ^ 2)
    (hprob_lo : (prob_lo : ℝ) ≤ ((amp_lo : ℝ) - (B : ℝ)) ^ 2)
    (hprob_hi : ((amp_hi : ℝ) + (B : ℝ)) ^ 2 ≤ (prob_hi : ℝ))
    (hrem_le : rem ≤ (B : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (prob_hi : ℝ) := by
  intro a_exact a_crt
  have hflow := innerStoneFlow_isStoneFlow p
  let w : ℝ → L2d 4 := fun s => innerStoneFlow p s ψ
  let hdom : ∀ s, w s ∈ (innerSelfAdjoint p).domain :=
    fun s => (hflow.2.2.2 ψ hψdom s).choose
  let w' : ℝ → L2d 4 := fun s =>
    (-Complex.I) • (innerSelfAdjoint p).op ⟨w s, hdom s⟩
  let r : ℝ → L2d 4 := fun _ => 0
  have hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain :=
    fun s _ => hdom s
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s := by
    intro s _
    simpa [w, w', hdom] using (hflow.2.2.2 ψ hψdom s).choose_spec
  have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩ := by
    intro s hs
    have hsame : (⟨w s, hw_dom s hs⟩ : (innerSelfAdjoint p).domain) =
        ⟨w s, hdom s⟩ := Subtype.ext rfl
    have hcancel : (-Complex.I) • (innerSelfAdjoint p).op ⟨w s, hdom s⟩ +
        Complex.I • (innerSelfAdjoint p).op ⟨w s, hdom s⟩ = 0 := by
      rw [← add_smul, neg_add_cancel, zero_smul]
    simp only [r, w']
    rw [hsame]
    exact hcancel.symm
  have hr_cont : ContinuousOn r (Set.uIcc 0 t) := continuousOn_const
  have hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
        ‖r s‖) + rem ≤ (B : ℝ) := by
    have hcharge_eq : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) = 0 := by
      simp [w, r, hflow.1]
    rw [hcharge_eq, zero_add]
    exact hrem_le
  exact live_cell_return_interval p sys ψ hψ hnorm ht hw_dom hw_deriv hr_eq hr_cont
    p_d rem hrem q_re q_im hB hre_eq him_eq hre_dvd him_dvd hre_range him_range
    hB_le_lo hhi_nn hsq_lo hsq_hi hprob_lo hprob_hi hcharge

/-- Concrete `C = 2, m = 2, t = 0.01` live certificate enclosure. -/
theorem live_c2m2_return_certificate (p : Parameters)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (c2_amp_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (c2_amp_im : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (c2_duh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 56) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (c2_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c2_prob_hi : ℝ) := by
  rcases c2_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases c2_crt_range with ⟨hrr, hir⟩
  have hre_dvd : c2_amp_re.den ∣ 2 ^ 56 := by norm_num [c2_amp_re]
  have him_dvd : c2_amp_im.den ∣ 2 ^ 56 := by norm_num [c2_amp_im]
  have hre_range :
      2 * ((2 ^ 56 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range :
      2 * ((2 ^ 56 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  exact live_cell_return_interval p crtSystem_47 ψ hψ hnorm ht hw_dom hw_deriv
    hr_eq hr_cont p_d rem hrem c2_amp_re c2_amp_im hduh0 hre_eq him_eq
    hre_dvd him_dvd hre_range him_range hduhlo hhinn hsqlo hsqhi hplo hphi hcharge

/-- Concrete `C = 8, m = 4, t = 0.05` live certificate enclosure. -/
theorem live_c8m4_return_certificate (p : Parameters)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (c8_amp_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (c8_amp_im : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (c8_duh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 55) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (c8_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c8_prob_hi : ℝ) := by
  rcases c8_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases c8_crt_range with ⟨hrr, hir⟩
  have hre_dvd : c8_amp_re.den ∣ 2 ^ 55 := by norm_num [c8_amp_re]
  have him_dvd : c8_amp_im.den ∣ 2 ^ 55 := by norm_num [c8_amp_im]
  have hre_range :
      2 * ((2 ^ 55 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range :
      2 * ((2 ^ 55 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  exact live_cell_return_interval p crtSystem_47 ψ hψ hnorm ht hw_dom hw_deriv
    hr_eq hr_cont p_d rem hrem c8_amp_re c8_amp_im hduh0 hre_eq him_eq
    hre_dvd him_dvd hre_range him_range hduhlo hhinn hsqlo hsqhi hplo hphi hcharge

/-- Exact-Stone-flow form of the `C = 2, m = 2, t = 0.01` live certificate. -/
theorem live_c2m2_return_certificate_of_innerStoneFlow (p : Parameters)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hψdom : ψ ∈ (innerSelfAdjoint p).domain)
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖innerStoneFlow p t ψ - p_d t‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (c2_amp_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (c2_amp_im : ℝ))
    (hrem_le : rem ≤ (c2_duh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 56) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (c2_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c2_prob_hi : ℝ) := by
  rcases c2_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases c2_crt_range with ⟨hrr, hir⟩
  have hre_dvd : c2_amp_re.den ∣ 2 ^ 56 := by norm_num [c2_amp_re]
  have him_dvd : c2_amp_im.den ∣ 2 ^ 56 := by norm_num [c2_amp_im]
  have hre_range :
      2 * ((2 ^ 56 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range :
      2 * ((2 ^ 56 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  exact live_cell_return_interval_of_innerStoneFlow p crtSystem_47 ψ hψ hnorm ht hψdom
    p_d rem hrem c2_amp_re c2_amp_im hduh0 hre_eq him_eq
    hre_dvd him_dvd hre_range him_range hduhlo hhinn hsqlo hsqhi hplo hphi hrem_le

/-- Exact-Stone-flow form of the `C = 8, m = 4, t = 0.05` live certificate. -/
theorem live_c8m4_return_certificate_of_innerStoneFlow (p : Parameters)
    (ψ : L2d 4) (hψ : conjL2 4 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hψdom : ψ ∈ (innerSelfAdjoint p).domain)
    (p_d : ℝ → L2d 4) (rem : ℝ)
    (hrem : ‖innerStoneFlow p t ψ - p_d t‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (c8_amp_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (c8_amp_im : ℝ))
    (hrem_le : rem ≤ (c8_duh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, innerStoneFlow p t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 55) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (c8_prob_lo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (c8_prob_hi : ℝ) := by
  rcases c8_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases c8_crt_range with ⟨hrr, hir⟩
  have hre_dvd : c8_amp_re.den ∣ 2 ^ 55 := by norm_num [c8_amp_re]
  have him_dvd : c8_amp_im.den ∣ 2 ^ 55 := by norm_num [c8_amp_im]
  have hre_range :
      2 * ((2 ^ 55 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range :
      2 * ((2 ^ 55 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
        (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  exact live_cell_return_interval_of_innerStoneFlow p crtSystem_47 ψ hψ hnorm ht hψdom
    p_d rem hrem c8_amp_re c8_amp_im hduh0 hre_eq him_eq
    hre_dvd him_dvd hre_range him_range hduhlo hhinn hsqlo hsqhi hplo hphi hrem_le

/- Published `LiveCert` namespace aliases matching the audit and book interface. -/
namespace LiveCert

def c2Schema : String := "phi4-dyadic-crt-certificate/v1"
def c2Vrows : ℕ := 25
def c2Vcols : ℕ := 2
def c2K : ℕ := 91
def c2Re : ℚ := c2_amp_re
def c2Im : ℚ := c2_amp_im
def c2Duh : ℚ := c2_duh
def c2Margin : ℚ := c2_margin
def c2Lo : ℚ := c2_prob_lo
def c2Hi : ℚ := c2_prob_hi
def c2LoWide : ℚ := c2_prob_lo
def c2HiWide : ℚ := c2_prob_hi
def c2AmpNormLo : ℚ := c2_amp_lo
def c2AmpNormHi : ℚ := c2_amp_hi

def c8Schema : String := "phi4-dyadic-crt-certificate/v1"
def c8Vrows : ℕ := 182
def c8Vcols : ℕ := 4
def c8K : ℕ := 90
def c8Re : ℚ := c8_amp_re
def c8Im : ℚ := c8_amp_im
def c8Duh : ℚ := c8_duh
def c8Margin : ℚ := c8_margin
def c8Lo : ℚ := c8_prob_lo
def c8Hi : ℚ := c8_prob_hi
def c8LoWide : ℚ := c8_prob_lo
def c8HiWide : ℚ := c8_prob_hi
def c8AmpNormLo : ℚ := c8_amp_lo
def c8AmpNormHi : ℚ := c8_amp_hi

def crtSystem_live : CrtSystem 14 := crtSystem_47

theorem crtSystem_live_modulus : crtSystem_live.modulus = 307444891294245705 :=
  crtSystem_47_modulus

theorem c2_margin_lt_one : (c2Margin : ℚ) < 1 := by
  norm_num [c2Margin, c2_margin]

theorem c8_margin_lt_one : (c8Margin : ℚ) < 1 := by
  norm_num [c8Margin, c8_margin]

theorem c2_crt_range_re :
    2 * ((2 ^ 56 : ℕ) : ℝ) * |(c2Re : ℝ)| + 1 < (crtSystem_live.modulus : ℝ) := by
  simpa [c2Re, crtSystem_live] using c2_crt_range.1

theorem c2_crt_range_im :
    2 * ((2 ^ 56 : ℕ) : ℝ) * |(c2Im : ℝ)| + 1 < (crtSystem_live.modulus : ℝ) := by
  simpa [c2Im, crtSystem_live] using c2_crt_range.2

theorem c8_crt_range_re :
    2 * ((2 ^ 55 : ℕ) : ℝ) * |(c8Re : ℝ)| + 1 < (crtSystem_live.modulus : ℝ) := by
  simpa [c8Re, crtSystem_live] using c8_crt_range.1

theorem c8_crt_range_im :
    2 * ((2 ^ 55 : ℕ) : ℝ) * |(c8Im : ℝ)| + 1 < (crtSystem_live.modulus : ℝ) := by
  simpa [c8Im, crtSystem_live] using c8_crt_range.2

def c2_live_crt_duhamel_certificate := live_c2m2_return_certificate
def c8_live_crt_duhamel_certificate := live_c8m4_return_certificate
def c2_live_return_enclosure := live_c2m2_return_certificate
def c8_live_return_enclosure := live_c8m4_return_certificate

end LiveCert

end

end BookProof.Phi4
