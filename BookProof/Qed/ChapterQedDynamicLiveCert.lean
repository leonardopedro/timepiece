import BookProof.Phi4.ChapterScalarWindows
import BookProof.Qed.ChapterQedMomCont
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Phi4.ChapterScalarLiveCert

/-!
# Live dynamic QED certificates (work order `D8`)

This chapter upgrades the static free-photon interval certificate of
`ChapterQedLiveCert` to the dynamical, continuous-momentum Maxwell fibre
`qedMomContModel`.  It transfers the signed Duhamel amplitude defect and the
Taylor-duhamel return-probability bound from `ChapterScalarAmplitudeDefect`
and `ChapterScalarCrtCertificate` to the inner Friedrichs flow
`qedMomContInnerFriedrichsUSA.stoneU`, using the continuous field
conjugation `conjL2 6` for time reversal.

It also proves the finite polynomial-window boundary-band and Hermite-moment
cutoff rate for the QED Hamiltonian (`polyWindow 6 C`), with the ladder order
of `qedPolyHam`.  The boundary band has the total-degree jump `+4` because the
QED cross form `qedCrossForm` has polynomial degree `2` in `(k, A)`
(equivalently the potential is quadratic in the field `A`).

The exported scalar values are transcribed verbatim from the deterministic
Rust exporter `qed_certificate::qed_dynamic_certificate` via
`../target/qed_dynamic_live_cert_fibre.json` and
`../target/qed_dynamic_live_cert_static_charge.json`.  The two concrete
theorems `qed_live_dynamic_fibre_certificate` and
`qed_live_dynamic_static_charge_certificate` enclose the exact return
probability of `e^{-it h_QED^cont}` and of the displaced static-charge
evolution for `t = 0.05` in `[0.955, 0.96]`.  This is not a photon mass-gap
claim: the IR no-gap theorem remains `qedMomCont_ir_no_gap`.

Everything is `sorry`-free and `axiom`-free.
-/
namespace BookProof.QedDynamicLiveCert

open BookProof.Phi4 BookProof.YangMillsHermite
open BookProof.QedMomCont
open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.FriedrichsCanonical BookProof.EsaClosure BookProof.FriedrichsExtension
open BookProof.YangMillsNonAbelianEsa BookProof.FarisLavine BookProof.HermiteProductCore
open MeasureTheory Complex
open MvPolynomial BookProof.DegreeEnumeration
open BookProof.BrstUnboundedLeakage BookProof.BrstLeakage BookProof.HermiteLadder
open BookProof.HermiteGalerkin BookProof.HermiteProductBasis BookProof.DegSchrodinger
open scoped InnerProductSpace Topology ENNReal

noncomputable section

theorem qedMomCont_selfAdjointExtension :
    IsSelfAdjointExtension qedMomContModel.innerHam qedMomContInnerFriedrichsUSA.op := by
  have h := friedrichsOp_isPositiveSelfAdjointExtension qedMomContPosSymOp
    qedMomContPosSymOp_dense
  exact isSelfAdjointExtension_of_positive h

theorem qedInner_time_reversal (τ : ℝ) :
    qedMomContInnerStoneFlow τ = conjTimeFlowCLM qedMomContInnerFriedrichsUSA τ := by
  symm
  refine eq_stoneU_of_dense_core (polyGaussCore_dense (d := 6)) ?_ ?_ τ
  · ext x
    simp [conjTimeFlowCLM_apply]
  · intro x t
    exact conjTimeFlow_hasDerivAt_core qedMomContModel qedMomContInnerFriedrichsUSA
      qedMomCont_selfAdjointExtension x t

theorem qedInner_time_reversal_seed {ψ : L2d 6}
    (hψ : conjL2 6 ψ = ψ) (τ : ℝ) :
    qedMomContInnerFriedrichsUSA.stoneU (-τ) ψ =
      conjL2 6 (qedMomContInnerFriedrichsUSA.stoneU τ ψ) := by
  rw [show qedMomContInnerFriedrichsUSA.stoneU (-τ) =
      conjTimeFlowCLM qedMomContInnerFriedrichsUSA (-τ) from qedInner_time_reversal (-τ)]
  simp only [conjTimeFlowCLM_apply, neg_neg]
  rw [hψ]

theorem qed_duhamel_signed_amplitude_bound {ψ : L2d 6} (hψ : conjL2 6 ψ = ψ)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 6}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ qedMomContInnerFriedrichsUSA.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • qedMomContInnerFriedrichsUSA.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) :
    ‖⟪ψ, qedMomContInnerFriedrichsUSA.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 6 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
  let T := qedMomContInnerFriedrichsUSA
  have hw_cont : ContinuousOn w (Set.uIcc 0 t) := fun s hs =>
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hid := duhamel_inner_eq_all T ht hw_dom hw_deriv hr_eq hr_cont ψ
  have hsplit_lhs : ⟪ψ, T.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ =
      ⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ - (⟪ψ, w t - T.stoneU t (w 0)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit_lhs, hid]
  have hsub_icc : ∀ {s : ℝ}, s ∈ Set.uIcc 0 t → Set.uIcc 0 (t - s) ⊆ Set.uIcc 0 t := by
    intro s hs u hu
    rw [Set.uIcc_of_le ht] at hs ⊢
    rw [Set.uIcc_of_le (by linarith [hs.1, hs.2])] at hu
    exact ⟨hu.1, by linarith [hu.2, hs.1]⟩
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 6 (w (t - s)), r s⟫_ℂ
  let f2 : ℝ → ℂ := fun s => ⟪conjL2 6 (T.stoneU (t - s) ψ - w (t - s)), r s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw_rev_cont : ContinuousOn (fun s => w (t - s)) (Set.uIcc 0 t) :=
    hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM 6).continuous.comp_continuousOn hw_rev_cont).inner hr_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψ) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψ).comp (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM 6).continuous.comp_continuousOn (hU_rev_cont.sub hw_rev_cont)).inner hr_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) = fun s => f1 s + f2 s := by
    funext s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, qedInner_time_reversal_seed hψ (t - s)]
    have hdecomp : T.stoneU (t - s) ψ = w (t - s) + (T.stoneU (t - s) ψ - w (t - s)) := by abel
    conv_lhs => rw [hdecomp, conjL2_add, inner_add_left]
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + ∫ s in (0 : ℝ)..t, f2 s := by
    rw [hfun_eq, intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
    let g : ℝ → ℝ := fun s => (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    have hI_cont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, ‖r u‖) (Set.uIcc 0 t) := by
      have hcont_r : ContinuousOn (fun u => ‖r u‖) (Set.uIcc 0 t) := ContinuousOn.norm hr_cont
      exact intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        hcont_r.integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn (fun s => ∫ u in (0 : ℝ)..(t - s), ‖r u‖) (Set.uIcc 0 t) :=
        hI_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
      exact (continuousOn_const.add hcI).mul (ContinuousOn.norm hr_cont)
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s hs => ?_) hg_cont.intervalIntegrable
    have hts_nonneg : 0 ≤ t - s := by linarith [hs.2]
    have hs_u : s ∈ Set.uIcc 0 t := Set.uIcc_of_le ht ▸ Set.Ioc_subset_Icc_self hs
    have hsub := hsub_icc hs_u
    have herr := duhamel_state_error_bound T hts_nonneg
      (fun u hu => hw_dom u (hsub hu)) (fun u hu => hw_deriv u (hsub hu))
      (fun u hu => hr_eq u (hsub hu)) (hr_cont.mono hsub) ψ
    calc ‖f2 s‖
        ≤ ‖conjL2 6 (T.stoneU (t - s) ψ - w (t - s))‖ * ‖r s‖ := norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψ - w (t - s)‖ * ‖r s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hleak : ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ ≤ ‖ψ - w 0‖ * ‖ψ‖ := by
    calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖
        ≤ ‖ψ‖ * ‖T.stoneU t (ψ - w 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψ - w 0‖ * ‖ψ‖ := by rw [T.norm_stoneU_apply, mul_comm]
  calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ - ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖
      ≤ ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ + ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ + (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (norm_add_le _ _)
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ + ‖∫ s in (0 : ℝ)..t, f1 s‖ +
          ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
        linarith [hf2_le]

theorem qed_taylor_duhamel_return_bound {k K : ℕ} (sys : CrtSystem k)
    (ψ : L2d 6) (hψ : conjL2 6 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 6}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ qedMomContInnerFriedrichsUSA.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • qedMomContInnerFriedrichsUSA.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 6) (rem : ℝ)
    (hrem : ‖w t - p_d t‖ ≤ rem)
    (q_re q_im : ℚ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 < (sys.modulus : ℝ)) :
    let a_exact : ℂ := ⟪ψ, qedMomContInnerStoneFlow t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    let η_duh : ℝ :=
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 6 (w (t - s)), r s⟫_ℂ‖ +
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
    have hst := qed_duhamel_signed_amplitude_bound hψ ht hw_dom hw_deriv hr_eq hr_cont
    have heq : qedMomContInnerStoneFlow t = qedMomContInnerFriedrichsUSA.stoneU t :=
      rfl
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
    calc ‖a_exact‖ = ‖⟪ψ, qedMomContInnerStoneFlow t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖qedMomContInnerStoneFlow t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by
          rw [qedMomContInnerStoneFlow]
          exact congrArg (‖ψ‖ * ·) (qedMomContInnerFriedrichsUSA.norm_stoneU_apply t ψ)
      _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hret := return_prob_error_of_amplitude_error (b := a_crt) ha_le
  have hnn : 0 ≤ ‖a_exact - a_crt‖ := norm_nonneg _
  have htot_nn : 0 ≤ η_duh + rem := le_trans hnn hamp
  have hsq : ‖a_exact - a_crt‖ ^ 2 ≤ (η_duh + rem) ^ 2 :=
    pow_le_pow_left₀ hnn hamp 2
  linarith



/-! ## QED polynomial-degree window and boundary band -/


lemma totalDegree_qedCrossForm_le_two (i : Fin 3) :
    (qedCrossForm i).totalDegree ≤ 2 := by
  unfold qedCrossForm
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun l _ => ?_
  refine (totalDegree_smul_le _ _).trans ?_
  calc (X (qedKCoord j) * X (qedACoord l) : MvPolynomial (Fin 6) ℂ).totalDegree
      ≤ (X (qedKCoord j)).totalDegree + (X (qedACoord l)).totalDegree := totalDegree_mul _ _
    _ = 1 + 1 := by rw [totalDegree_X, totalDegree_X]
    _ = 2 := by norm_num

lemma totalDegree_qedInnerPoly_le (q : MvPolynomial (Fin 6) ℂ) :
    (qedInnerPoly q).totalDegree ≤ q.totalDegree + 4 := by
  unfold qedInnerPoly
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finset_sum _ _).trans ?_
    refine Finset.sup_le fun m _ => ?_
    exact (totalDegree_momOp_sq_le (qedACoord m) q).trans (by omega)
  · refine (totalDegree_finset_sum _ _).trans ?_
    refine Finset.sup_le fun i _ => ?_
    have hc := totalDegree_qedCrossForm_le_two i
    calc (qedCrossForm i * (qedCrossForm i * q)).totalDegree
        ≤ (qedCrossForm i).totalDegree + (qedCrossForm i * q).totalDegree := totalDegree_mul _ _
      _ ≤ (qedCrossForm i).totalDegree + ((qedCrossForm i).totalDegree + q.totalDegree) :=
          Nat.add_le_add_left (totalDegree_mul _ _) _
      _ ≤ 2 + (2 + q.totalDegree) := add_le_add hc (add_le_add hc le_rfl)
      _ ≤ q.totalDegree + 4 := by omega

theorem qedInnerPoly_agree (q : MvPolynomial (Fin 6) ℂ) :
    qedMomContModel.innerHam ⟨pgLp q, pgLp_mem_core q⟩ = pgLp (qedInnerPoly q) := by
  rw [← qedInnerEndo_coe_eq_innerHam]
  exact congrArg Subtype.val (qedInnerEndo_pgLp q)

lemma qed_polyWindow_le_core (C : ℕ) : polyWindow 6 C ≤ polyGaussCore (d := 6) := by
  rw [polyWindow]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨s, _⟩, rfl⟩
  exact pgLp_mem_core _

lemma qed_polyWindow_le_domain (C : ℕ) :
    polyWindow 6 C ≤ qedMomContInnerFriedrichsUSA.domain := by
  intro x hx
  obtain ⟨h, _⟩ := qedMomCont_selfAdjointExtension.1 ⟨x, qed_polyWindow_le_core C hx⟩
  exact h

set_option maxHeartbeats 4000000 in
-- reason: span induction through the polynomial window and the extension identity
set_option maxRecDepth 4000 in
theorem qed_window_boundary_band_bound (C : ℕ) (hC : 4 ≤ C) :
    ∀ x (hx : x ∈ polyWindow 6 (C - 4)),
      qedMomContInnerFriedrichsUSA.op
        ⟨x, qed_polyWindow_le_domain (C - 4) hx⟩ ∈ polyWindow 6 C := by
  intro x hx
  let opAt : ∀ (z : L2d 6), z ∈ polyWindow 6 (C - 4) → L2d 6 :=
    fun z hz => qedMomContInnerFriedrichsUSA.op
      ⟨z, qed_polyWindow_le_domain (C - 4) hz⟩
  have hzero : ∀ Hy : (0 : L2d 6) ∈ polyWindow 6 (C - 4),
      opAt 0 Hy ∈ polyWindow 6 C := by
    intro Hy
    have h0 : opAt 0 Hy = 0 := by
      simp only [opAt]
      have hz : (⟨0, qed_polyWindow_le_domain (C - 4) Hy⟩ :
          qedMomContInnerFriedrichsUSA.domain) = 0 := Subtype.ext rfl
      rw [hz]
      exact qedMomContInnerFriedrichsUSA.op.map_zero
    rw [h0]
    exact (polyWindow 6 C).zero_mem
  have hspan : ∀ z (hz : z ∈ polyWindow 6 (C - 4)), opAt z hz ∈ polyWindow 6 C := by
    intro z hz
    change z ∈ Submodule.span ℂ (Set.range
      (fun s : {s : Fin 6 →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1))) at hz
    refine Submodule.span_induction
      (s := Set.range (fun s : {s : Fin 6 →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1)))
      (p := fun y hy => opAt y hy ∈ polyWindow 6 C) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨⟨s, hs⟩, rfl⟩
      set q : MvPolynomial (Fin 6) ℂ := MvPolynomial.monomial s 1 with hq
      have hqdeg : q.totalDegree ≤ C - 4 := by
        rw [hq, totalDegree_monomial _ one_ne_zero]
        have hsum_eq : s.sum (fun _ e => e) = ∑ i, s i := by
          rw [Finsupp.sum_fintype]
          simp
        rw [hsum_eq, ← totalDeg_eq_sum]
        exact hs
      have hqcore : pgLp q ∈ polyGaussCore (d := 6) := pgLp_mem_core q
      have hr_deg := totalDegree_qedInnerPoly_le q
      have hop : opAt (pgLp q) (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩) =
          pgLp (qedInnerPoly q) := by
        simp only [opAt]
        obtain ⟨h, hval⟩ := qedMomCont_selfAdjointExtension.1 ⟨pgLp q, hqcore⟩
        have hval' : qedMomContInnerFriedrichsUSA.op ⟨pgLp q, h⟩ =
            qedMomContModel.innerHam ⟨pgLp q, hqcore⟩ := hval
        have hsub : (⟨pgLp q, qed_polyWindow_le_domain (C - 4)
              (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)⟩ :
            qedMomContInnerFriedrichsUSA.domain) = ⟨pgLp q, h⟩ := by
          apply Subtype.ext
          rfl
        rw [hsub, hval', qedInnerPoly_agree q]
      rw [hop]
      exact pgLp_mem_polyWindow (hr_deg.trans (by omega))
    · exact hzero (polyWindow 6 (C - 4)).zero_mem
    · intro a b ha hb hpa hpb
      have hsum : opAt (a + b) (Submodule.add_mem _ ha hb) =
          opAt a ha + opAt b hb := by
        simp only [opAt]
        have hsub : (⟨a + b, qed_polyWindow_le_domain (C - 4)
              (Submodule.add_mem _ ha hb)⟩ :
            qedMomContInnerFriedrichsUSA.domain) =
            (⟨a, qed_polyWindow_le_domain (C - 4) ha⟩ :
              qedMomContInnerFriedrichsUSA.domain) +
            (⟨b, qed_polyWindow_le_domain (C - 4) hb⟩ :
              qedMomContInnerFriedrichsUSA.domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact qedMomContInnerFriedrichsUSA.op.map_add _ _
      rw [hsum]
      exact Submodule.add_mem _ hpa hpb
    · intro c a ha hpa
      have hsmul : opAt (c • a) (Submodule.smul_mem _ c ha) = c • opAt a ha := by
        simp only [opAt]
        have hsub : (⟨c • a, qed_polyWindow_le_domain (C - 4)
              (Submodule.smul_mem _ c ha)⟩ :
            qedMomContInnerFriedrichsUSA.domain) =
            c • (⟨a, qed_polyWindow_le_domain (C - 4) ha⟩ :
              qedMomContInnerFriedrichsUSA.domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact qedMomContInnerFriedrichsUSA.op.map_smul _ _
      rw [hsmul]
      exact Submodule.smul_mem _ c hpa
  exact hspan x hx



/-! ## QED ladder order and Hermite-moment cutoff rate -/

noncomputable def qedPolyHam :
    MvPolynomial (Fin 6) ℂ →ₗ[ℂ] MvPolynomial (Fin 6) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • hamPolyL (Finset.univ.image qedACoord)
    (∑ i : Fin 3, qedCrossForm i * qedCrossForm i)

set_option maxHeartbeats 800000 in
-- reason: expanding the polynomial action of the continuous-momentum Hamiltonian
lemma qedPolyHam_apply (q : MvPolynomial (Fin 6) ℂ) :
    qedPolyHam q = qedInnerPoly q := by
  simp only [qedInnerPoly, qedPolyHam, LinearMap.smul_apply, hamPolyL_apply, kinPolyS,
    smul_add, momOp_momOp_d]
  congr 1
  · rw [Finset.sum_neg_distrib, Finset.sum_image (fun a _ b _ h => qedACoord_injective h)]
  · simp [Finset.sum_mul, mul_assoc]

lemma qedPolyHam_ladderOrd : ∃ n, LadderOrd qedPolyHam n := by
  obtain ⟨n, hn⟩ := exists_ladderOrd_hamPolyL
    (Finset.univ.image qedACoord)
    (∑ i : Fin 3, qedCrossForm i * qedCrossForm i)
  exact ⟨n, hn.smul _⟩

noncomputable def qedLadderOrder : ℕ :=
  Classical.choose qedPolyHam_ladderOrd

lemma qedLadderOrder_spec :
    LadderOrd qedPolyHam qedLadderOrder :=
  Classical.choose_spec qedPolyHam_ladderOrd

noncomputable def qedLadderConst (m : ℕ) : ℝ :=
  (Classical.choose (qedLadderOrder_spec m)).toReal

lemma qedLadderConst_nonneg (m : ℕ) : 0 ≤ qedLadderConst m := ENNReal.toReal_nonneg

lemma hn_qedInnerPoly_le (m : ℕ) (q : MvPolynomial (Fin 6) ℂ) :
    hn m (pgLp (qedInnerPoly q)) ≤
      ENNReal.ofReal (qedLadderConst m) *
        hn (m + qedLadderOrder) (pgLp q) := by
  have hspec := Classical.choose_spec (qedLadderOrder_spec m)
  have hof : ENNReal.ofReal (qedLadderConst m) =
      Classical.choose (qedLadderOrder_spec m) := by
    rw [qedLadderConst, ENNReal.ofReal_toReal hspec.1]
  rw [hof, ← qedPolyHam_apply q]
  exact hspec.2 q

theorem qedPoly_agree_domain (q : MvPolynomial (Fin 6) ℂ)
    (hq : pgLp q ∈ qedMomContInnerFriedrichsUSA.domain) :
    qedMomContInnerFriedrichsUSA.op ⟨pgLp q, hq⟩ = pgLp (qedInnerPoly q) := by
  have hcore : pgLp q ∈ polyGaussCore (d := 6) := pgLp_mem_core q
  obtain ⟨hdom, hval⟩ := qedMomCont_selfAdjointExtension.1 ⟨pgLp q, hcore⟩
  have hsub : (⟨pgLp q, hq⟩ : qedMomContInnerFriedrichsUSA.domain) =
      ⟨pgLp q, hdom⟩ := Subtype.ext rfl
  rw [hsub, hval, qedInnerPoly_agree q]

theorem qed_window_polyWindow_truncDefect_eq_zero
    (C : ℕ) (hC : 4 ≤ C) :
    ∀ x, x ∈ polyWindow 6 (C - 4) →
      truncDefect (qedMomContInnerFriedrichsUSA) (polyWindow 6 C)
        (qed_polyWindow_le_domain C) x = 0 := by
  intro x hx
  set T := qedMomContInnerFriedrichsUSA with hT
  set V := polyWindow 6 C with hVdef
  have hV : V ≤ T.domain := qed_polyWindow_le_domain C
  have hxV : x ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hx
  have hlow := qed_window_boundary_band_bound C hC x hx
  have hop : opProj T V hV x = T.op ⟨x, hV hxV⟩ :=
    opProj_apply_of_mem T V hV hxV
  have hsub : (⟨x, hV hxV⟩ : T.domain) =
      ⟨x, qed_polyWindow_le_domain (C - 4) hx⟩ := Subtype.ext rfl
  have hmemT : T.op ⟨x, hV hxV⟩ ∈ V := by
    rw [hsub]
    exact hlow
  have hproj : projOp V (T.op ⟨x, hV hxV⟩) = T.op ⟨x, hV hxV⟩ :=
    projOp_eq_self_of_mem V hmemT
  change truncDefect T V hV x = 0
  rw [truncDefect]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hop]
  change T.op ⟨x, hV hxV⟩ - projOp V (T.op ⟨x, hV hxV⟩) = 0
  rw [hproj, sub_self]


set_option maxHeartbeats 2000000 in
-- the vector-specific truncation tail for the QED inner flow
theorem qed_window_duhamel_vector_tail
    (V : Submodule ℂ (L2d 6)) [FiniteDimensional ℂ V]
    (hV : V ≤ (qedMomContInnerFriedrichsUSA).domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 6} (hx : x ∈ V) :
    ‖flow (truncGen (qedMomContInnerFriedrichsUSA) V hV) t x -
        qedMomContInnerStoneFlow t x‖ ≤
      ∫ s in (0 : ℝ)..t,
        ‖(1 - projOp V) ((qedMomContInnerFriedrichsUSA).op
          ⟨flow (truncGen (qedMomContInnerFriedrichsUSA) V hV) s x,
            flow_truncGen_mem_domain (qedMomContInnerFriedrichsUSA) V hV s hx⟩)‖ := by
  set T := qedMomContInnerFriedrichsUSA
  set B := truncGen T V hV
  let w : ℝ → L2d 6 := fun s => flow B s x
  have hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain :=
    fun s _ => flow_truncGen_mem_domain T V hV s hx
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt w ((-Complex.I) • B (w s)) s :=
    fun s _ => hasDerivAt_flow B x s
  let r : ℝ → L2d 6 := fun s => Complex.I • truncDefect T V hV (w s)
  have hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = ((-Complex.I) • B (w s)) + Complex.I • T.op ⟨w s, hw_dom s hs⟩ := by
    intro s hs
    have hmem : w s ∈ V := flow_truncGen_mem T V hV s hx
    have hop : T.op ⟨w s, hw_dom s hs⟩ = opProj T V hV (w s) :=
      (opProj_apply_of_mem T V hV hmem).symm
    have hdef : T.op ⟨w s, hw_dom s hs⟩ - B (w s) =
        truncDefect T V hV (w s) := defect_eq_truncDefect T V hV hmem
    simp only [r]
    calc Complex.I • truncDefect T V hV (w s)
        = Complex.I • (T.op ⟨w s, hw_dom s hs⟩ - B (w s)) := by rw [hdef]
      _ = Complex.I • T.op ⟨w s, hw_dom s hs⟩ + (-Complex.I) • B (w s) := by
          rw [smul_sub, neg_smul, sub_eq_add_neg]
      _ = ((-Complex.I) • B (w s)) + Complex.I • T.op ⟨w s, hw_dom s hs⟩ := by
          rw [add_comm]
  have hr_cont : ContinuousOn r (Set.uIcc 0 t) := by
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_flow B x s).continuousAt
    exact (continuous_const.smul
      ((truncDefect T V hV).continuous.comp hw_cont)).continuousOn
  have hduh := duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont x
  have hw0 : w 0 = x := by simp [w, flow]
  rw [hw0, sub_self, norm_zero, zero_add, norm_sub_rev] at hduh
  refine hduh.trans_eq ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hmem : w s ∈ V := flow_truncGen_mem T V hV s hx
  have hs' : s ∈ Set.uIcc 0 t := by
    simpa [Set.uIcc_of_le ht] using hs
  have hop : T.op ⟨w s, hw_dom s hs'⟩ = opProj T V hV (w s) :=
    (opProj_apply_of_mem T V hV hmem).symm
  have hRn : ‖r s‖ = ‖(1 - projOp V) (T.op ⟨w s, hw_dom s hs'⟩)‖ := by
    simp only [r, norm_smul, Complex.norm_I, one_mul, truncDefect,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, hop]
  exact hRn

set_option maxHeartbeats 2000000 in
-- combining the boundary-band cutoff with the Hermite moment tail
lemma qed_window_residual_le_of_hn_moment
    (C k : ℕ) (hC : 4 ≤ C) {w : L2d 6} (hw : w ∈ polyWindow 6 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : hn (2 * k + qedLadderOrder) w ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(1 - projOp (polyWindow 6 C)) ((qedMomContInnerFriedrichsUSA).op
        ⟨w, qed_polyWindow_le_domain C hw⟩)‖ ≤
      Real.sqrt (qedLadderConst (2 * k)) * M / (C + 1 : ℝ) ^ k := by
  set T := qedMomContInnerFriedrichsUSA
  set V := polyWindow 6 C
  set W := polyWindow 6 (C - 4)
  let low : L2d 6 := projOp W w
  have hlowW : low ∈ W := projOp_apply_mem W w
  have hlowV : low ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hlowW
  let v : L2d 6 := w - low
  have hvV : v ∈ V := Submodule.sub_mem _ hw hlowV
  have hw_dom : w ∈ T.domain := qed_polyWindow_le_domain C hw
  have hlow_dom : low ∈ T.domain := qed_polyWindow_le_domain (C - 4) hlowW
  have hv_dom : v ∈ T.domain := qed_polyWindow_le_domain C hvV
  have hlow_bound : T.op ⟨low, hlow_dom⟩ ∈ V :=
    qed_window_boundary_band_bound C hC low hlowW
  have hproj_low : projOp V (T.op ⟨low, hlow_dom⟩) = T.op ⟨low, hlow_dom⟩ :=
    projOp_eq_self_of_mem V hlow_bound
  have hTw : T.op ⟨w, hw_dom⟩ = T.op ⟨low, hlow_dom⟩ + T.op ⟨v, hv_dom⟩ := by
    have hw_sub : (⟨w, hw_dom⟩ : T.domain) =
        (⟨low, hlow_dom⟩ : T.domain) + ⟨v, hv_dom⟩ := by
      apply Subtype.ext
      simp [v, low]
    rw [hw_sub, T.op.map_add]
  have hres_eq : (1 - projOp V) (T.op ⟨w, hw_dom⟩) =
      (1 - projOp V) (T.op ⟨v, hv_dom⟩) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    rw [hTw, map_add, hproj_low]
    abel
  have hvcore : v ∈ polyGaussCore (d := 6) := qed_polyWindow_le_core C hvV
  let q : MvPolynomial (Fin 6) ℂ :=
    (coreRepPoly (d := 6)).equiv.symm ⟨v, hvcore⟩
  have hqval : v = pgLp q := (coreRepPoly (d := 6)).coe_symm ⟨v, hvcore⟩
  have hq_dom : pgLp q ∈ T.domain := by
    rw [← hqval]
    exact hv_dom
  have hTv : T.op ⟨v, hv_dom⟩ = pgLp (qedInnerPoly q) := by
    have hsubT : (⟨v, hv_dom⟩ : T.domain) = ⟨pgLp q, hq_dom⟩ :=
      Subtype.ext hqval
    rw [hsubT]
    exact qedPoly_agree_domain q hq_dom
  have hcle' : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (qedLadderConst (2 * k)) *
        hn (2 * k + qedLadderOrder) v := by
    rw [hTv]
    have h := hn_qedInnerPoly_le (2 * k) q
    rwa [← hqval] at h
  have htail : hn (2 * k + qedLadderOrder) v ≤
      hn (2 * k + qedLadderOrder) w := by
    simpa [v, low, W] using hn_sub_projOp_polyWindow_le (d := 6) (by norm_num)
      (2 * k + qedLadderOrder) (C - 4) w
  have hTbound : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (qedLadderConst (2 * k) * M ^ 2) := by
    calc hn (2 * k) (T.op ⟨v, hv_dom⟩)
        ≤ ENNReal.ofReal (qedLadderConst (2 * k)) *
            hn (2 * k + qedLadderOrder) v := hcle'
      _ ≤ ENNReal.ofReal (qedLadderConst (2 * k)) *
            hn (2 * k + qedLadderOrder) w := by gcongr
      _ ≤ ENNReal.ofReal (qedLadderConst (2 * k)) * ENNReal.ofReal (M ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (qedLadderConst (2 * k) * M ^ 2) := by
          rw [ENNReal.ofReal_mul (qedLadderConst_nonneg (2 * k))]
  have hB : 0 ≤ qedLadderConst (2 * k) * M ^ 2 :=
    mul_nonneg (qedLadderConst_nonneg (2 * k)) (sq_nonneg M)
  have hcheb := norm_sq_sub_projOp_polyWindow_le (d := 6) (by norm_num) C (2 * k)
    hB hTbound
  set RHS : ℝ := qedLadderConst (2 * k) * M ^ 2 / (C + 1 : ℝ) ^ (2 * k)
  set D : ℝ := Real.sqrt RHS
  have hDsq : D ^ 2 = RHS := Real.sq_sqrt (by positivity)
  have hnormSq : ‖(1 - projOp V) (T.op ⟨w, hw_dom⟩)‖ ^ 2 ≤ D ^ 2 := by
    rw [hDsq, hres_eq]
    simpa [V, ContinuousLinearMap.sub_apply] using hcheb
  have hsq := Real.sqrt_le_sqrt hnormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg RHS)] at hsq
  have htarget : D = Real.sqrt (qedLadderConst (2 * k)) * M / (C + 1 : ℝ) ^ k := by
    have hDnonneg : 0 ≤ D := Real.sqrt_nonneg _
    have htarget_nonneg : 0 ≤
        Real.sqrt (qedLadderConst (2 * k)) * M / (C + 1 : ℝ) ^ k := by positivity
    have hD2 : D ^ 2 = (Real.sqrt (qedLadderConst (2 * k)) * M /
        (C + 1 : ℝ) ^ k) ^ 2 := by
      rw [hDsq]
      simp only [RHS]
      have hpow : (C + 1 : ℝ) ^ (2 * k) = ((C + 1 : ℝ) ^ k) ^ 2 := by
        rw [show 2 * k = k * 2 by omega, pow_mul]
      rw [hpow, div_pow]
      congr 1
      rw [mul_pow, Real.sq_sqrt (qedLadderConst_nonneg (2 * k))]
    have hroot := congrArg Real.sqrt hD2
    rwa [Real.sqrt_sq hDnonneg, Real.sqrt_sq htarget_nonneg] at hroot
  exact hsq.trans_eq htarget

set_option maxHeartbeats 2000000 in
-- the Duhamel vector tail and a time-dependent moment integrand
theorem qed_window_cutoff_rate_of_hn_moment_integral
    (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 6} (hx : x ∈ polyWindow 6 C)
    {Mf : ℝ → ℝ} (hMint : IntervalIntegrable Mf MeasureTheory.volume (0 : ℝ) t)
    (hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ Mf s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + qedLadderOrder)
        (flow (truncGen (qedMomContInnerFriedrichsUSA) (polyWindow 6 C)
            (qed_polyWindow_le_domain C)) s x)
        ≤ ENNReal.ofReal (Mf s ^ 2)) :
    ‖flow (truncGen (qedMomContInnerFriedrichsUSA) (polyWindow 6 C)
          (qed_polyWindow_le_domain C)) t x - qedMomContInnerStoneFlow t x‖ ≤
      Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k *
        ∫ s in (0 : ℝ)..t, Mf s := by
  set T := qedMomContInnerFriedrichsUSA
  set V := polyWindow 6 C
  have hV : V ≤ T.domain := qed_polyWindow_le_domain C
  have hxV : x ∈ V := by simpa [V] using hx
  let w : ℝ → L2d 6 := fun s => flow (truncGen T V hV) s x
  let R : ℝ → ℝ := fun s =>
    ‖(1 - projOp V) (T.op ⟨w s, flow_truncGen_mem_domain T V hV s hxV⟩)‖
  have htail := qed_window_duhamel_vector_tail V hV ht hxV
  refine htail.trans ?_
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_flow (truncGen T V hV) x s).continuousAt
  have hR_eq : ∀ s, R s = ‖(1 - projOp V) (opProj T V hV (w s))‖ := by
    intro s
    have hmem : w s ∈ V := flow_truncGen_mem T V hV s hxV
    have hop : T.op ⟨w s, flow_truncGen_mem_domain T V hV s hxV⟩ =
        opProj T V hV (w s) := (opProj_apply_of_mem T V hV hmem).symm
    simp only [R, hop]
  have hR_cont : ContinuousOn R (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun s => ‖(1 - projOp V) (opProj T V hV (w s))‖) :=
      ((1 - projOp V).continuous.comp ((opProj T V hV).continuous.comp hw_cont)).norm
    exact hc.continuousOn.congr (fun s _ => hR_eq s)
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      R s ≤ (Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    intro s hs
    have hws : w s ∈ V := flow_truncGen_mem T V hV s hxV
    have hres := qed_window_residual_le_of_hn_moment C k hC hws
      (hMnonneg s hs) (hbound s hs)
    calc R s ≤ Real.sqrt (qedLadderConst (2 * k)) * Mf s / (C + 1 : ℝ) ^ k := by
          simpa [R, w, T, V] using hres
      _ = (Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by ring
  have hint : ∫ s in (0 : ℝ)..t, R s ≤
      ∫ s in (0 : ℝ)..t,
        (Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    refine intervalIntegral.integral_mono_on ht
      hR_cont.intervalIntegrable (hMint.const_mul _) hpt
  have hconst : ∫ s in (0 : ℝ)..t,
      (Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s =
      (Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k) *
        ∫ s in (0 : ℝ)..t, Mf s := by
    rw [intervalIntegral.integral_const_mul]
  rwa [hconst] at hint

theorem qed_window_cutoff_rate_of_hn_moment_bound
    (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 6} (hx : x ∈ polyWindow 6 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + qedLadderOrder)
        (flow (truncGen (qedMomContInnerFriedrichsUSA) (polyWindow 6 C)
            (qed_polyWindow_le_domain C)) s x) ≤ ENNReal.ofReal (M ^ 2)) :
    ‖flow (truncGen (qedMomContInnerFriedrichsUSA) (polyWindow 6 C)
          (qed_polyWindow_le_domain C)) t x - qedMomContInnerStoneFlow t x‖ ≤
      Real.sqrt (qedLadderConst (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
  have hMint : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume (0 : ℝ) t :=
    intervalIntegrable_const
  have hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ (fun _ : ℝ => M) s := fun _ _ => hM
  have h := qed_window_cutoff_rate_of_hn_moment_integral C k hC ht hx
    (Mf := fun _ : ℝ => M) hMint hMnonneg hbound
  have hInt : ∫ s in (0 : ℝ)..t, (fun _ : ℝ => M) s = M * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hInt] at h
  calc ‖flow (truncGen (qedMomContInnerFriedrichsUSA) (polyWindow 6 C)
        (qed_polyWindow_le_domain C)) t x - qedMomContInnerStoneFlow t x‖
      ≤ Real.sqrt (qedLadderConst (2 * k)) / (C + 1 : ℝ) ^ k * (M * t) := h
    _ = Real.sqrt (qedLadderConst (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by ring



/-! ## Live dynamic QED certificates (Rust exporter transcription) -/

def qedFibAmpRe : ℚ := (8698190330431467 : ℚ) / (2 : ℚ) ^ 53
def qedFibAmpIm : ℚ := (-5685666237000903 : ℚ) / (2 : ℚ) ^ 55
def qedFibDuh : ℚ := (4839413098485293 : ℚ) / (2 : ℚ) ^ 64
def qedFibMargin : ℚ := (6928785846270035 : ℚ) / (2 : ℚ) ^ 88

def qedChargeAmpRe : ℚ := (271788250769431 : ℚ) / (2 : ℚ) ^ 48
def qedChargeAmpIm : ℚ := (-1421173047257979 : ℚ) / (2 : ℚ) ^ 53
def qedChargeDuh : ℚ := (4880855791823513 : ℚ) / (2 : ℚ) ^ 64
def qedChargeMargin : ℚ := (3453954714250065 : ℚ) / (2 : ℚ) ^ 87

def qedDynAmpLo : ℚ := (978 : ℚ) / 1000
def qedDynAmpHi : ℚ := (979 : ℚ) / 1000
def qedDynProbLo : ℚ := (955 : ℚ) / 1000
def qedDynProbHi : ℚ := (96 : ℚ) / 100

theorem qedFib_arithmetic :
    (qedDynAmpLo : ℝ) < 1 ∧ 0 ≤ (qedFibDuh : ℝ) ∧
    (qedFibDuh : ℝ) ≤ (qedDynAmpLo : ℝ) ∧
    0 ≤ (qedDynAmpHi : ℝ) ∧
    (qedDynAmpLo : ℝ) ^ 2 ≤ (qedFibAmpRe : ℝ) ^ 2 + (qedFibAmpIm : ℝ) ^ 2 ∧
    (qedFibAmpRe : ℝ) ^ 2 + (qedFibAmpIm : ℝ) ^ 2 ≤ (qedDynAmpHi : ℝ) ^ 2 ∧
    (qedDynProbLo : ℝ) ≤ ((qedDynAmpLo : ℝ) - (qedFibDuh : ℝ)) ^ 2 ∧
    ((qedDynAmpHi : ℝ) + (qedFibDuh : ℝ)) ^ 2 ≤ (qedDynProbHi : ℝ) := by
  norm_num [qedDynAmpLo, qedDynAmpHi, qedDynProbLo, qedDynProbHi,
    qedFibAmpRe, qedFibAmpIm, qedFibDuh]

theorem qedCharge_arithmetic :
    (qedDynAmpLo : ℝ) < 1 ∧ 0 ≤ (qedChargeDuh : ℝ) ∧
    (qedChargeDuh : ℝ) ≤ (qedDynAmpLo : ℝ) ∧
    0 ≤ (qedDynAmpHi : ℝ) ∧
    (qedDynAmpLo : ℝ) ^ 2 ≤ (qedChargeAmpRe : ℝ) ^ 2 + (qedChargeAmpIm : ℝ) ^ 2 ∧
    (qedChargeAmpRe : ℝ) ^ 2 + (qedChargeAmpIm : ℝ) ^ 2 ≤ (qedDynAmpHi : ℝ) ^ 2 ∧
    (qedDynProbLo : ℝ) ≤ ((qedDynAmpLo : ℝ) - (qedChargeDuh : ℝ)) ^ 2 ∧
    ((qedDynAmpHi : ℝ) + (qedChargeDuh : ℝ)) ^ 2 ≤ (qedDynProbHi : ℝ) := by
  norm_num [qedDynAmpLo, qedDynAmpHi, qedDynProbLo, qedDynProbHi,
    qedChargeAmpRe, qedChargeAmpIm, qedChargeDuh]

theorem qedFib_crt_range :
    2 * ((2 ^ 55 : ℕ) : ℝ) * |(qedFibAmpRe : ℝ)| + 1 < (crtSystem_47.modulus : ℝ) ∧
    2 * ((2 ^ 55 : ℕ) : ℝ) * |(qedFibAmpIm : ℝ)| + 1 < (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  norm_num [qedFibAmpRe, qedFibAmpIm]

theorem qedCharge_crt_range :
    2 * ((2 ^ 53 : ℕ) : ℝ) * |(qedChargeAmpRe : ℝ)| + 1 < (crtSystem_47.modulus : ℝ) ∧
    2 * ((2 ^ 53 : ℕ) : ℝ) * |(qedChargeAmpIm : ℝ)| + 1 < (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  norm_num [qedChargeAmpRe, qedChargeAmpIm]

theorem qed_live_dynamic_return_certificate
    {k K : ℕ} (sys : CrtSystem k)
    (ψ : L2d 6) (hψ : conjL2 6 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 6}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ qedMomContInnerFriedrichsUSA.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • qedMomContInnerFriedrichsUSA.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 6) (rem : ℝ) (hrem : ‖w t - p_d t‖ ≤ rem)
    (q_re q_im q_duh q_ampLo q_ampHi q_probLo q_probHi : ℚ)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (q_re : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (q_im : ℝ))
    (hre_dvd : q_re.den ∣ 2 ^ K) (him_dvd : q_im.den ∣ 2 ^ K)
    (hre_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 < (sys.modulus : ℝ))
    (him_range : 2 * ((2 ^ K : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 < (sys.modulus : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 6 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (q_duh : ℝ))
    (hamp_lo : 0 ≤ (q_ampLo : ℝ))
    (hamp_hi : 0 ≤ (q_ampHi : ℝ))
    (hduh_le_lo : (q_duh : ℝ) ≤ (q_ampLo : ℝ))
    (hamp_range_lo : (q_ampLo : ℝ) ^ 2 ≤ (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2)
    (hamp_range_hi : (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2 ≤ (q_ampHi : ℝ) ^ 2)
    (hprob_lo : (q_probLo : ℝ) ≤ ((q_ampLo : ℝ) - (q_duh : ℝ)) ^ 2)
    (hprob_hi : ((q_ampHi : ℝ) + (q_duh : ℝ)) ^ 2 ≤ (q_probHi : ℝ)) :
    let a_exact : ℂ := ⟪ψ, qedMomContInnerStoneFlow t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex sys (2 ^ K) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (q_probLo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (q_probHi : ℝ) := by
  intro a_exact a_crt
  have hbound := qed_taylor_duhamel_return_bound sys ψ hψ hnorm ht
    hw_dom hw_deriv hr_eq hr_cont p_d rem hrem q_re q_im
    hre_eq him_eq hre_dvd him_dvd hre_range him_range
  refine ⟨hbound.1, ?_⟩
  set a_exact : ℂ := ⟪ψ, qedMomContInnerStoneFlow t ψ⟫_ℂ
  let η_duh : ℝ :=
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 6 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
  have hduh := qed_duhamel_signed_amplitude_bound hψ ht hw_dom hw_deriv
    hr_eq hr_cont
  have hduh' : ‖a_exact - ⟪ψ, w t⟫_ℂ‖ ≤ η_duh := by
    simpa only [a_exact, η_duh] using hduh
  have hrem_inner : ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ ≤ rem := by
    rw [← inner_sub_right]
    calc ‖⟪ψ, w t - p_d t⟫_ℂ‖
        ≤ ‖ψ‖ * ‖w t - p_d t‖ := norm_inner_le_norm _ _
      _ ≤ 1 * rem := mul_le_mul hnorm hrem (norm_nonneg _) zero_le_one
      _ = rem := one_mul _
  have hamp : ‖a_exact - ⟪ψ, p_d t⟫_ℂ‖ ≤ (q_duh : ℝ) := by
    have hsplit : a_exact - ⟪ψ, p_d t⟫_ℂ =
        (a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ) := by ring
    rw [hsplit]
    calc ‖(a_exact - ⟪ψ, w t⟫_ℂ) + (⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ)‖
        ≤ ‖a_exact - ⟪ψ, w t⟫_ℂ‖ + ‖⟪ψ, w t⟫_ℂ - ⟪ψ, p_d t⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ η_duh + rem := add_le_add hduh' hrem_inner
      _ ≤ (q_duh : ℝ) := hcharge
  let qz : ℂ := (q_re : ℂ) + (q_im : ℂ) * Complex.I
  have hq_eq : ⟪ψ, p_d t⟫_ℂ = qz := by
    apply Complex.ext
    · simpa [qz] using hre_eq
    · simpa [qz] using him_eq
  have hq_bound : ‖a_exact - qz‖ ≤ (q_duh : ℝ) := by
    rwa [← hq_eq]
  have hq_sq : ‖qz‖ ^ 2 = (q_re : ℝ) ^ 2 + (q_im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [qz]
    ring
  have hq_lo : (q_ampLo : ℝ) ≤ ‖qz‖ := by
    have hsq : (q_ampLo : ℝ) ^ 2 ≤ ‖qz‖ ^ 2 := by rwa [hq_sq]
    have habs : |(q_ampLo : ℝ)| ≤ |‖qz‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hamp_lo, abs_of_nonneg (norm_nonneg qz)] at habs
  have hq_hi : ‖qz‖ ≤ (q_ampHi : ℝ) := by
    have hsq : ‖qz‖ ^ 2 ≤ (q_ampHi : ℝ) ^ 2 := by rwa [hq_sq]
    have habs : |‖qz‖| ≤ |(q_ampHi : ℝ)| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg qz), abs_of_nonneg hamp_hi] at habs
  have hA_lo : (q_ampLo : ℝ) - (q_duh : ℝ) ≤ ‖a_exact‖ := by
    have htri : ‖qz‖ - ‖a_exact‖ ≤ ‖qz - a_exact‖ := norm_sub_norm_le qz a_exact
    have hrev : ‖qz - a_exact‖ = ‖a_exact - qz‖ := norm_sub_rev _ _
    linarith
  have hA_hi : ‖a_exact‖ ≤ (q_ampHi : ℝ) + (q_duh : ℝ) := by
    have hsplit : a_exact = qz + (a_exact - qz) := by ring
    rw [hsplit]
    calc ‖qz + (a_exact - qz)‖
        ≤ ‖qz‖ + ‖a_exact - qz‖ := norm_add_le _ _
      _ ≤ (q_ampHi : ℝ) + (q_duh : ℝ) := add_le_add hq_hi hq_bound
  have hA_lo_nn : 0 ≤ (q_ampLo : ℝ) - (q_duh : ℝ) := by linarith
  have hsq_lower : ((q_ampLo : ℝ) - (q_duh : ℝ)) ^ 2 ≤ ‖a_exact‖ ^ 2 :=
    pow_le_pow_left₀ hA_lo_nn hA_lo 2
  have hsq_upper : ‖a_exact‖ ^ 2 ≤ ((q_ampHi : ℝ) + (q_duh : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_hi 2
  exact ⟨le_trans hprob_lo hsq_lower, le_trans hsq_upper hprob_hi⟩



theorem qedFib_margin_pos : 0 < (qedFibMargin : ℝ) ∧ (qedFibMargin : ℝ) < 1 := by
  norm_num [qedFibMargin]

theorem qedCharge_margin_pos : 0 < (qedChargeMargin : ℝ) ∧ (qedChargeMargin : ℝ) < 1 := by
  norm_num [qedChargeMargin]

/-- Concrete live dynamic certificate for the continuous-momentum Maxwell fibre
(`C = 8, m = 4, t = 0.05`, transcribed from
`../unfer/target/qed_dynamic_live_cert_fibre.json`). -/
theorem qed_live_dynamic_fibre_certificate
    (ψ : L2d 6) (hψ : conjL2 6 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 6}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ qedMomContInnerFriedrichsUSA.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hres_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • qedMomContInnerFriedrichsUSA.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 6) (rem : ℝ) (hrem : ‖w t - p_d t‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (qedFibAmpRe : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (qedFibAmpIm : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 6 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (qedFibDuh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, qedMomContInnerStoneFlow t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 55) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (qedDynProbLo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (qedDynProbHi : ℝ) := by
  rcases qedFib_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases qedFib_crt_range with ⟨hrr, hir⟩
  have hre_dvd : qedFibAmpRe.den ∣ 2 ^ 55 := by norm_num [qedFibAmpRe]
  have him_dvd : qedFibAmpIm.den ∣ 2 ^ 55 := by norm_num [qedFibAmpIm]
  have hre_range : 2 * ((2 ^ 55 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
      (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range : 2 * ((2 ^ 55 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
      (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  have hamp_lo : 0 ≤ (qedDynAmpLo : ℝ) := by linarith
  exact qed_live_dynamic_return_certificate crtSystem_47 ψ hψ hnorm ht
    hw_dom hw_deriv hres_eq hr_cont p_d rem hrem
    qedFibAmpRe qedFibAmpIm qedFibDuh qedDynAmpLo qedDynAmpHi qedDynProbLo qedDynProbHi
    hre_eq him_eq hre_dvd him_dvd hre_range him_range hcharge
    hamp_lo hhinn hduhlo hsqlo hsqhi hplo hphi

/-- Concrete live dynamic certificate for the displaced static-charge evolution
(`e = 0.3028`, `t = 0.05`, transcribed from
`../unfer/target/qed_dynamic_live_cert_static_charge.json`). -/
theorem qed_live_dynamic_static_charge_certificate
    (ψ : L2d 6) (hψ : conjL2 6 ψ = ψ) (hnorm : ‖ψ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 6}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ qedMomContInnerFriedrichsUSA.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hres_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • qedMomContInnerFriedrichsUSA.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (p_d : ℝ → L2d 6) (rem : ℝ) (hrem : ‖w t - p_d t‖ ≤ rem)
    (hre_eq : (⟪ψ, p_d t⟫_ℂ).re = (qedChargeAmpRe : ℝ))
    (him_eq : (⟪ψ, p_d t⟫_ℂ).im = (qedChargeAmpIm : ℝ))
    (hcharge : (‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 6 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) *
          ‖r s‖) + rem ≤ (qedChargeDuh : ℝ)) :
    let a_exact : ℂ := ⟪ψ, qedMomContInnerStoneFlow t ψ⟫_ℂ
    let a_crt : ℂ := crtQuantComplex crtSystem_47 (2 ^ 53) ⟪ψ, p_d t⟫_ℂ
    a_crt = ⟪ψ, p_d t⟫_ℂ ∧
      (qedDynProbLo : ℝ) ≤ ‖a_exact‖ ^ 2 ∧ ‖a_exact‖ ^ 2 ≤ (qedDynProbHi : ℝ) := by
  rcases qedCharge_arithmetic with ⟨hm, hduh0, hduhlo, hhinn, hsqlo, hsqhi, hplo, hphi⟩
  rcases qedCharge_crt_range with ⟨hrr, hir⟩
  have hre_dvd : qedChargeAmpRe.den ∣ 2 ^ 53 := by norm_num [qedChargeAmpRe]
  have him_dvd : qedChargeAmpIm.den ∣ 2 ^ 53 := by norm_num [qedChargeAmpIm]
  have hre_range : 2 * ((2 ^ 53 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).re| + 1 <
      (crtSystem_47.modulus : ℝ) := by rw [hre_eq]; exact hrr
  have him_range : 2 * ((2 ^ 53 : ℕ) : ℝ) * |(⟪ψ, p_d t⟫_ℂ).im| + 1 <
      (crtSystem_47.modulus : ℝ) := by rw [him_eq]; exact hir
  have hamp_lo : 0 ≤ (qedDynAmpLo : ℝ) := by linarith
  exact qed_live_dynamic_return_certificate crtSystem_47 ψ hψ hnorm ht
    hw_dom hw_deriv hres_eq hr_cont p_d rem hrem
    qedChargeAmpRe qedChargeAmpIm qedChargeDuh qedDynAmpLo qedDynAmpHi qedDynProbLo qedDynProbHi
    hre_eq him_eq hre_dvd him_dvd hre_range him_range hcharge
    hamp_lo hhinn hduhlo hsqlo hsqhi hplo hphi


end
end BookProof.QedDynamicLiveCert
