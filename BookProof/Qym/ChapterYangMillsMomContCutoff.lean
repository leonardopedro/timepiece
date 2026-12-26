import BookProof.Qym.ChapterYangMillsMomContSirk
import BookProof.Toolbox.ChapterHermiteLadderOrder

/-!
# Continuous-momentum Yang–Mills Hermite cutoff rates (`Y16c` continued)

This module builds the polynomial ladder-order bound for `ymMomContModel` and
ports the `O((C + 1)^{-k} t)` cutoff-rate machinery from the `99`-coordinate
model into the continuous-momentum Hamiltonian.  The boundary-band and window
identities are the ones proved in `ChapterYangMillsMomContDynamic`.
-/

namespace BookProof.YangMillsMomContCutoff

open Complex MvPolynomial
open scoped InnerProductSpace ENNReal
open BookProof.HermiteProductCore
open BookProof.HermiteGalerkin
open BookProof.HermiteProductBasis
open BookProof.DegreeEnumeration
open BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.StoneBridge
open BookProof.YangMillsHermite
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsMomCont
open BookProof.YangMillsMomContDynamic
open BookProof.ChapterSirkEndToEnd
open BookProof.BrstUnboundedLeakage
open BookProof.BrstLeakage
open BookProof.NonnegSemigroup
open BookProof.PositiveSquareRoot
open BookProof.FarisLavine
open BookProof.Phi4
open BookProof.Phi4.Model
open BookProof.HashimotoShiftInvert
open BookProof.SirkSingleTime
open BookProof.ChapterSirkCrouzeixNumericalRange
open BookProof.ChapterNumericalRangeCrouzeix
open BookProof.ChapterSirkSpectralGeometry
open BookProof.ChapterSirkPerSystemFlowBound
open BookProof.ChapterH9
open BookProof.ChapterH6
open BookProof.ChapterH4
open BookProof.HermiteLadder
open Filter Topology

noncomputable section

/-! ## Polynomial ladder order of the continuous-momentum Hamiltonian -/

/-- The polynomial realization of `ymMomContModel.innerHam` on the Gauss core. -/
noncomputable def ymMomContPolyHam (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    MvPolynomial (Fin (3 + 3 * Nc)) ℂ →ₗ[ℂ] MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  (((1 / 2 : ℝ)) : ℂ) • hamPolyL
    (Finset.image (ymMomContModel Nc g fabc).momentum Finset.univ)
    (∑ j : Fin (3 * Nc + 3 * Nc), formOf Nc g fabc j * formOf Nc g fabc j)

lemma innerHam_pgLp_eq_ymMomContPolyHam (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (p : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    (ymMomContModel Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (ymMomContPolyHam Nc g fabc p) := by
  rw [Model.innerHam_pgLp (M := ymMomContModel Nc g fabc) p]
  apply congrArg pgLp
  simp only [ymMomContPolyHam, LinearMap.smul_apply, hamPolyL_apply]
  congr 1
  rw [sum_momOp_eq_kinPolyS (ymMomContModel Nc g fabc).distinct p]
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    dsimp only [ymMomContModel]
    ring

theorem ymMomContPolyHam_ladderOrd (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∃ n, LadderOrd (ymMomContPolyHam Nc g fabc) n := by
  obtain ⟨n, h⟩ := exists_ladderOrd_hamPolyL
    (Finset.image (ymMomContModel Nc g fabc).momentum Finset.univ)
    (∑ j : Fin (3 * Nc + 3 * Nc), formOf Nc g fabc j * formOf Nc g fabc j)
  refine ⟨n, ?_⟩
  unfold ymMomContPolyHam
  exact h.smul _

noncomputable def ymMomContLadderOrder (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) : ℕ :=
  Classical.choose (ymMomContPolyHam_ladderOrd Nc g fabc)

lemma ymMomContLadderOrder_spec (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    LadderOrd (ymMomContPolyHam Nc g fabc) (ymMomContLadderOrder Nc g fabc) :=
  Classical.choose_spec (ymMomContPolyHam_ladderOrd Nc g fabc)

noncomputable def ymMomContLadderConst (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ) : ℝ :=
  (Classical.choose (ymMomContLadderOrder_spec Nc g fabc m)).toReal

lemma ymMomContLadderConst_nonneg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ) :
    0 ≤ ymMomContLadderConst Nc g fabc m := ENNReal.toReal_nonneg

lemma hn_ymMomContPoly_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (m : ℕ)
    (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    hn m (pgLp (ymMomContPolyHam Nc g fabc q)) ≤
      ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
        hn (m + ymMomContLadderOrder Nc g fabc) (pgLp q) := by
  have hspec := Classical.choose_spec (ymMomContLadderOrder_spec Nc g fabc m)
  have hof : ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) =
      Classical.choose (ymMomContLadderOrder_spec Nc g fabc m) := by
    rw [ymMomContLadderConst, ENNReal.ofReal_toReal hspec.1]
  rw [hof]
  exact hspec.2 q

/-- Core membership of `T.domain` for `pgLp q` and the extension action. -/
lemma ymMomCont_pgLp_mem_domain (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    pgLp q ∈ T.domain := by
  obtain ⟨h, _⟩ := hext.1 ⟨pgLp q, pgLp_mem_core q⟩
  exact h

theorem ymMomCont_T_op_pgLp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    T.op ⟨pgLp q, ymMomCont_pgLp_mem_domain Nc g fabc T hext q⟩ =
      pgLp (ymMomContPolyHam Nc g fabc q) := by
  obtain ⟨h, hval⟩ := hext.1 ⟨pgLp q, pgLp_mem_core q⟩
  have hsub : (⟨pgLp q, ymMomCont_pgLp_mem_domain Nc g fabc T hext q⟩ : T.domain) =
      ⟨pgLp q, h⟩ := Subtype.ext rfl
  rw [hsub, hval, innerHam_pgLp_eq_ymMomContPolyHam]

/-! ## Window residual and truncation bounds -/

set_option maxHeartbeats 30000000 in
-- combining the boundary-band cutoff with the Hermite moment tail
lemma ymMomCont_window_residual_le_of_hn_moment (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C)
    {w : L2d (3 + 3 * Nc)} (hw : w ∈ polyWindow (3 + 3 * Nc) C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : hn (2 * k + ymMomContLadderOrder Nc g fabc) w ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(1 - projOp (polyWindow (3 + 3 * Nc) C)) (T.op
        ⟨w, ymMomCont_polyWindow_le_domain Nc g fabc T hext C hw⟩)‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M / (C + 1 : ℝ) ^ k := by
  set V := polyWindow (3 + 3 * Nc) C
  set W := polyWindow (3 + 3 * Nc) (C - 4)
  let low : L2d (3 + 3 * Nc) := projOp W w
  have hlowW : low ∈ W := projOp_apply_mem W w
  have hlowV : low ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hlowW
  let v : L2d (3 + 3 * Nc) := w - low
  have hvV : v ∈ V := Submodule.sub_mem _ hw hlowV
  have hw_dom : w ∈ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C hw
  have hlow_dom : low ∈ T.domain :=
    ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) hlowW
  have hv_dom : v ∈ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C hvV
  have hlow_bound : T.op ⟨low, hlow_dom⟩ ∈ V :=
    ymMomCont_window_boundary_band_bound Nc g fabc T hext C hC low hlowW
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
  have hvcore : v ∈ polyGaussCore (d := 3 + 3 * Nc) := ymMomCont_polyWindow_le_core Nc C hvV
  let q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
    (coreRepPoly (d := 3 + 3 * Nc)).equiv.symm ⟨v, hvcore⟩
  have hqval : v = pgLp q := (coreRepPoly (d := 3 + 3 * Nc)).coe_symm ⟨v, hvcore⟩
  have hq_dom : pgLp q ∈ T.domain := by
    rw [← hqval]
    exact hv_dom
  have hTv : T.op ⟨v, hv_dom⟩ = pgLp (ymMomContPolyHam Nc g fabc q) := by
    have hsubT : (⟨v, hv_dom⟩ : T.domain) =
        ⟨pgLp q, ymMomCont_pgLp_mem_domain Nc g fabc T hext q⟩ := Subtype.ext hqval
    rw [hsubT]
    exact ymMomCont_T_op_pgLp Nc g fabc T hext q
  have hcle' : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (ymMomContLadderConst Nc g fabc (2 * k)) *
        hn (2 * k + ymMomContLadderOrder Nc g fabc) v := by
    rw [hTv]
    have h := hn_ymMomContPoly_le Nc g fabc (2 * k) q
    rwa [← hqval] at h
  have htail : hn (2 * k + ymMomContLadderOrder Nc g fabc) v ≤
      hn (2 * k + ymMomContLadderOrder Nc g fabc) w := by
    simpa [v, low, W] using hn_sub_projOp_polyWindow_le (d := 3 + 3 * Nc) (by omega)
      (2 * k + ymMomContLadderOrder Nc g fabc) (C - 4) w
  have hTbound : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (ymMomContLadderConst Nc g fabc (2 * k) * M ^ 2) := by
    calc hn (2 * k) (T.op ⟨v, hv_dom⟩)
        ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc (2 * k)) *
            hn (2 * k + ymMomContLadderOrder Nc g fabc) v := hcle'
      _ ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc (2 * k)) *
            hn (2 * k + ymMomContLadderOrder Nc g fabc) w := by gcongr
      _ ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc (2 * k)) *
            ENNReal.ofReal (M ^ 2) := by gcongr
      _ = ENNReal.ofReal (ymMomContLadderConst Nc g fabc (2 * k) * M ^ 2) := by
          rw [ENNReal.ofReal_mul (ymMomContLadderConst_nonneg Nc g fabc (2 * k))]
  have hB : 0 ≤ ymMomContLadderConst Nc g fabc (2 * k) * M ^ 2 :=
    mul_nonneg (ymMomContLadderConst_nonneg Nc g fabc (2 * k)) (sq_nonneg M)
  have hcheb := norm_sq_sub_projOp_polyWindow_le (d := 3 + 3 * Nc) (by omega) C (2 * k) hB hTbound
  set RHS : ℝ := ymMomContLadderConst Nc g fabc (2 * k) * M ^ 2 / (C + 1 : ℝ) ^ (2 * k)
  set D : ℝ := Real.sqrt RHS
  have hDsq : D ^ 2 = RHS := Real.sq_sqrt (by positivity)
  have hnormSq : ‖(1 - projOp V) (T.op ⟨w, hw_dom⟩)‖ ^ 2 ≤ D ^ 2 := by
    rw [hDsq, hres_eq]
    simpa [V, ContinuousLinearMap.sub_apply] using hcheb
  have hsq := Real.sqrt_le_sqrt hnormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg RHS)] at hsq
  have htarget : D = Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
      (C + 1 : ℝ) ^ k := by
    have hDnonneg : 0 ≤ D := Real.sqrt_nonneg _
    have htarget_nonneg : 0 ≤
        Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M / (C + 1 : ℝ) ^ k := by
      positivity
    have hD2 : D ^ 2 = (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k) ^ 2 := by
      rw [hDsq]
      simp only [RHS]
      have hpow : (C + 1 : ℝ) ^ (2 * k) = ((C + 1 : ℝ) ^ k) ^ 2 := by
        rw [show 2 * k = k * 2 by omega, pow_mul]
      rw [hpow, div_pow]
      congr 1
      rw [mul_pow, Real.sq_sqrt (ymMomContLadderConst_nonneg Nc g fabc (2 * k))]
    have hroot := congrArg Real.sqrt hD2
    rwa [Real.sqrt_sq hDnonneg, Real.sqrt_sq htarget_nonneg] at hroot
  exact hsq.trans_eq htarget

set_option maxHeartbeats 3000000 in
-- rewriting the uniform polyWindow Hermite moment bound through `ofReal`
theorem ymMomCont_window_residual_uniform_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C)
    {w : L2d (3 + 3 * Nc)} (hw : w ∈ polyWindow (3 + 3 * Nc) C) :
    ‖(1 - projOp (polyWindow (3 + 3 * Nc) C)) (T.op
        ⟨w, ymMomCont_polyWindow_le_domain Nc g fabc T hext C hw⟩)‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k * ‖w‖ := by
  set m : ℕ := 2 * k + ymMomContLadderOrder Nc g fabc with hmdef
  set M : ℝ := Real.sqrt ((C + 1 : ℝ) ^ m) * ‖w‖ with hMdef
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hbound : hn m w ≤ ENNReal.ofReal (M ^ 2) := by
    have hbase := hn_polyWindow_le (d := 3 + 3 * Nc) (by omega) m C hw
    rw [hn_zero_eq] at hbase
    have h1 : ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    have hcast : (((C + 1 : ℕ) : ℝ≥0∞) ^ m) = ENNReal.ofReal ((C + 1 : ℝ) ^ m) := by
      rw [h1, ← ENNReal.ofReal_pow (by positivity)]
      norm_num
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)] at hbase
    have hsq : M ^ 2 = (C + 1 : ℝ) ^ m * ‖w‖ ^ 2 := by
      rw [hMdef, mul_pow, Real.sq_sqrt (by positivity)]
    rwa [← hsq] at hbase
  have hres := ymMomCont_window_residual_le_of_hn_moment Nc g fabc T hext C k hC hw hM hbound
  have hrewrite : Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
      (C + 1 : ℝ) ^ k =
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^ m) /
        (C + 1 : ℝ) ^ k * ‖w‖ := by
    rw [hMdef]
    calc
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) *
          (Real.sqrt ((C + 1 : ℝ) ^ m) * ‖w‖) / (C + 1 : ℝ) ^ k
          = (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) *
              Real.sqrt ((C + 1 : ℝ) ^ m)) * ‖w‖ / (C + 1 : ℝ) ^ k := by ring
      _ = Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^ m) *
              ‖w‖ / (C + 1 : ℝ) ^ k := by
          rw [Real.sqrt_mul (ymMomContLadderConst_nonneg Nc g fabc (2 * k))]
      _ = Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^ m) /
              (C + 1 : ℝ) ^ k * ‖w‖ := by ring
  rw [hrewrite] at hres
  simpa [hmdef] using hres

set_option maxHeartbeats 3000000 in
-- unfolding the truncated boundary block and the window projection needs extra beats
theorem ymMomCont_window_truncDefect_norm_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C) :
    ‖truncDefect T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  set K : ℝ := Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k with hK
  have hKnonneg : 0 ≤ K := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hKnonneg
  intro x
  have hprojmem : projOp V x ∈ V := projOp_apply_mem V x
  have hres : ‖(1 - projOp V) (T.op ⟨projOp V x, hV hprojmem⟩)‖ ≤
      K * ‖projOp V x‖ := by
    have h := ymMomCont_window_residual_uniform_bound Nc g fabc T hext C k hC hprojmem
    simpa [hK, V, hV] using h
  have hdef : truncDefect T V hV x =
      (1 - projOp V) (T.op ⟨projOp V x, hV hprojmem⟩) := by
    rw [truncDefect, ContinuousLinearMap.comp_apply, opProj_apply]
  calc ‖truncDefect T V hV x‖
      = ‖(1 - projOp V) (T.op ⟨projOp V x, hV hprojmem⟩)‖ := by rw [hdef]
    _ ≤ K * ‖projOp V x‖ := hres
    _ ≤ K * ‖x‖ := by
        gcongr
        exact V.norm_starProjection_apply_le x

set_option maxHeartbeats 2000000 in
theorem ymMomCont_window_sirk_coupling_norm_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C) :
    ‖(sirkComplement (ymMomContWindowV Nc C)).comp
        (opProj T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C))‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k := by
  rw [← ymMomCont_window_truncDefect_eq_sirk_block Nc g fabc T hext C]
  exact ymMomCont_window_truncDefect_norm_le Nc g fabc T hext C k hC

set_option maxHeartbeats 2000000 in
/-- Unconditional finite-window flow error for the continuous-momentum model. -/
theorem ymMomCont_window_flow_error_uniform_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C) {t : ℝ} (ht : 0 ≤ t)
    {x : L2d (3 + 3 * Nc)} (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    ‖flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x -
        T.stoneU t x‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k * ‖x‖ * t := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  set K : ℝ := Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k with hK
  have h := norm_flow_truncGen_sub_stoneU_le T V hV t ht hx
  have hD := ymMomCont_window_truncDefect_norm_le Nc g fabc T hext C k hC
  calc ‖flow (truncGen T V hV) t x - T.stoneU t x‖
      ≤ ‖truncDefect T V hV‖ * ‖x‖ * t := h
    _ ≤ K * ‖x‖ * t := by gcongr

set_option maxHeartbeats 4000000 in
/-- Return-probability error for the compressed continuous-momentum window flow. -/
theorem ymMomCont_window_return_prob_error_uniform_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C) {t : ℝ} (ht : 0 ≤ t)
    {x : L2d (3 + 3 * Nc)} (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    |‖⟪x, flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, T.stoneU t x⟫_ℂ‖ ^ 2| ≤
      2 * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k) * ‖x‖ ^ 4 * t := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  set K : ℝ := Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymMomContLadderOrder Nc g fabc)) / (C + 1 : ℝ) ^ k with hK
  let w : L2d (3 + 3 * Nc) := flow (truncGen T V hV) t x
  let u : L2d (3 + 3 * Nc) := T.stoneU t x
  have hflow : ‖w - u‖ ≤ K * ‖x‖ * t :=
    ymMomCont_window_flow_error_uniform_bound Nc g fabc T hext C k hC ht hx
  have hw_norm : ‖w‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) t x
  have hu_norm : ‖u‖ = ‖x‖ := T.norm_stoneU_apply t x
  have hdiff : |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| ≤ K * ‖x‖ ^ 2 * t := by
    calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖|
        ≤ ‖⟪x, w⟫_ℂ - ⟪x, u⟫_ℂ‖ := abs_norm_sub_norm_le _ _
      _ = ‖⟪x, w - u⟫_ℂ‖ := by rw [← inner_sub_right]
      _ ≤ ‖x‖ * ‖w - u‖ := norm_inner_le_norm x (w - u)
      _ ≤ ‖x‖ * (K * ‖x‖ * t) :=
          mul_le_mul_of_nonneg_left hflow (norm_nonneg x)
      _ = K * ‖x‖ ^ 2 * t := by ring
  have hsum : |‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖| ≤ 2 * ‖x‖ ^ 2 := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have ha : ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm x w
        _ = ‖x‖ ^ 2 := by rw [hw_norm, sq]
    have hb : ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ * ‖u‖ := norm_inner_le_norm x u
        _ = ‖x‖ ^ 2 := by rw [hu_norm, sq]
    linarith
  calc |‖⟪x, w⟫_ℂ‖ ^ 2 - ‖⟪x, u⟫_ℂ‖ ^ 2|
      = |(‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖) * (‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖)| := by ring_nf
    _ = |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| * |‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖| := abs_mul _ _
    _ ≤ (K * ‖x‖ ^ 2 * t) * (2 * ‖x‖ ^ 2) :=
        mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 2 * K * ‖x‖ ^ 4 * t := by ring

set_option maxHeartbeats 4000000 in
-- the Duhamel vector tail for an arbitrary continuous-momentum extension
theorem model_window_duhamel_vector_tail {d : ℕ}
    (T : UnboundedSelfAdjoint (L2d d))
    (V : Submodule ℂ (L2d d)) [FiniteDimensional ℂ V]
    (hV : V ≤ T.domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d d} (hx : x ∈ V) :
    ‖flow (truncGen T V hV) t x - T.stoneU t x‖ ≤
      ∫ s in (0 : ℝ)..t,
        ‖(1 - projOp V) (T.op
          ⟨flow (truncGen T V hV) s x,
            flow_truncGen_mem_domain T V hV s hx⟩)‖ := by
  set B := truncGen T V hV
  let w : ℝ → L2d d := fun s => flow B s x
  have hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain :=
    fun s _ => flow_truncGen_mem_domain T V hV s hx
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt w ((-Complex.I) • B (w s)) s :=
    fun s _ => hasDerivAt_flow B x s
  let r : ℝ → L2d d := fun s => Complex.I • truncDefect T V hV (w s)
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

set_option maxHeartbeats 8000000 in
-- the Duhamel vector tail and a time-dependent moment integrand
theorem ymMomCont_window_cutoff_rate_of_hn_moment_integral (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C)
    {Mf : ℝ → ℝ} (hMint : IntervalIntegrable Mf MeasureTheory.volume (0 : ℝ) t)
    (hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ Mf s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymMomContLadderOrder Nc g fabc)
        (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
            (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x)
        ≤ ENNReal.ofReal (Mf s ^ 2)) :
    ‖flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x -
        T.stoneU t x‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) / (C + 1 : ℝ) ^ k *
        ∫ s in (0 : ℝ)..t, Mf s := by
  set V := polyWindow (3 + 3 * Nc) C
  have hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  have hxV : x ∈ V := by simpa [V] using hx
  let w : ℝ → L2d (3 + 3 * Nc) := fun s => flow (truncGen T V hV) s x
  let R : ℝ → ℝ := fun s =>
    ‖(1 - projOp V) (T.op ⟨w s, flow_truncGen_mem_domain T V hV s hxV⟩)‖
  have htail := model_window_duhamel_vector_tail T V hV ht hxV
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
      R s ≤ (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) /
        (C + 1 : ℝ) ^ k) * Mf s := by
    intro s hs
    have hws : w s ∈ V := flow_truncGen_mem T V hV s hxV
    have hres := ymMomCont_window_residual_le_of_hn_moment Nc g fabc T hext
      C k hC hws (hMnonneg s hs) (hbound s hs)
    calc R s ≤ Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * Mf s /
          (C + 1 : ℝ) ^ k := by
          simpa [R, w, V] using hres
      _ = (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) / (C + 1 : ℝ) ^ k) *
          Mf s := by ring
  have hint : ∫ s in (0 : ℝ)..t, R s ≤
      ∫ s in (0 : ℝ)..t,
        (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    refine intervalIntegral.integral_mono_on ht
      hR_cont.intervalIntegrable (hMint.const_mul _) hpt
  have hconst : ∫ s in (0 : ℝ)..t,
      (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s =
      (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) / (C + 1 : ℝ) ^ k) *
        ∫ s in (0 : ℝ)..t, Mf s := by
    rw [intervalIntegral.integral_const_mul]
  rwa [hconst] at hint

set_option maxHeartbeats 4000000 in
theorem ymMomCont_window_cutoff_rate_of_hn_moment_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymMomContLadderOrder Nc g fabc)
        (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
            (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x) ≤
        ENNReal.ofReal (M ^ 2)) :
    ‖flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x -
        T.stoneU t x‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t := by
  have hMint : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume (0 : ℝ) t :=
    intervalIntegral.intervalIntegrable_const
  have hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ (fun _ : ℝ => M) s :=
    fun _ _ => hM
  have h := ymMomCont_window_cutoff_rate_of_hn_moment_integral Nc g fabc T hext C k hC
    ht hx (Mf := fun _ : ℝ => M) hMint hMnonneg hbound
  have hInt : ∫ s in (0 : ℝ)..t, (fun _ : ℝ => M) s = M * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hInt] at h
  have hgoal : Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) / (C + 1 : ℝ) ^ k *
        (M * t) =
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t := by ring
  rwa [hgoal] at h

/-- Windowed Hermite trajectory of the continuous-momentum model. -/
noncomputable def ymMomContWindowTrajectory (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (x : L2d (3 + 3 * Nc)) (C : ℕ) (s : ℝ) : L2d (3 + 3 * Nc) :=
  flow (truncGen T (polyWindow (3 + 3 * Nc) C)
    (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x

theorem ymMomContWindowTrajectory_mem (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (x : L2d (3 + 3 * Nc)) (C : ℕ) (s : ℝ)
    (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    ymMomContWindowTrajectory Nc g fabc T hext x C s ∈ polyWindow (3 + 3 * Nc) C :=
  flow_truncGen_mem T (polyWindow (3 + 3 * Nc) C)
    (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) s hx

/-- `C`-uniform weighted Hermite moment condition for the continuous-momentum
windowed trajectory family. -/
def IsUniformYMWindowMomentBound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (x : L2d (3 + 3 * Nc)) (k : ℕ) (t M : ℝ) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
    hn (2 * k + ymMomContLadderOrder Nc g fabc)
      (ymMomContWindowTrajectory Nc g fabc T hext x C s) ≤ ENNReal.ofReal (M ^ 2)

theorem ymMomCont_window_cutoff_rate_uniform (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (x : L2d (3 + 3 * Nc)) {k : ℕ} {t M : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (huniform : IsUniformYMWindowMomentBound Nc g fabc T hext x k t M)
    {C : ℕ} (hC : 4 ≤ C) (hx : x ∈ polyWindow (3 + 3 * Nc) C) :
    ‖ymMomContWindowTrajectory Nc g fabc T hext x C t - T.stoneU t x‖ ≤
      Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t := by
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymMomContLadderOrder Nc g fabc)
        (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
            (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x) ≤
        ENNReal.ofReal (M ^ 2) :=
    fun s hs => huniform C hC s hs
  simpa [ymMomContWindowTrajectory] using
    ymMomCont_window_cutoff_rate_of_hn_moment_bound Nc g fabc T hext C k hC ht hx hM hbound

set_option maxHeartbeats 4000000 in
theorem ymMomCont_window_return_prob_error_uniform (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C) {t : ℝ} (ht : 0 ≤ t)
    {x : L2d (3 + 3 * Nc)} (hx : x ∈ polyWindow (3 + 3 * Nc) C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymMomContLadderOrder Nc g fabc)
        (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
            (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x) ≤
        ENNReal.ofReal (M ^ 2)) :
    |‖⟪x, flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, T.stoneU t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  let w : L2d (3 + 3 * Nc) := flow (truncGen T V hV) t x
  let u : L2d (3 + 3 * Nc) := T.stoneU t x
  have hE : ‖w - u‖ ≤ Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
      (C + 1 : ℝ) ^ k * t := by
    simpa [w, u, V, hV] using
      ymMomCont_window_cutoff_rate_of_hn_moment_bound Nc g fabc T hext C k hC ht hx hM hbound
  have hdiff : |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| ≤ ‖x‖ * (Real.sqrt
      (ymMomContLadderConst Nc g fabc (2 * k)) * M / (C + 1 : ℝ) ^ k * t) := by
    calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖|
        ≤ ‖⟪x, w⟫_ℂ - ⟪x, u⟫_ℂ‖ := abs_norm_sub_norm_le _ _
      _ = ‖⟪x, w - u⟫_ℂ‖ := by rw [← inner_sub_right]
      _ ≤ ‖x‖ * ‖w - u‖ := norm_inner_le_norm x (w - u)
      _ ≤ ‖x‖ * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
          (C + 1 : ℝ) ^ k * t) := mul_le_mul_of_nonneg_left hE (norm_nonneg x)
  have hw_norm : ‖w‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) t x
  have hu_norm : ‖u‖ = ‖x‖ := T.norm_stoneU_apply t x
  have hsum : |‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖| ≤ 2 * ‖x‖ ^ 2 := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have ha : ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm x w
        _ = ‖x‖ ^ 2 := by rw [hw_norm, sq]
    have hb : ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ * ‖u‖ := norm_inner_le_norm x u
        _ = ‖x‖ ^ 2 := by rw [hu_norm, sq]
    linarith
  calc |‖⟪x, w⟫_ℂ‖ ^ 2 - ‖⟪x, u⟫_ℂ‖ ^ 2|
      = |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| * |‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖| := by
          rw [← abs_mul]; ring_nf
    _ ≤ (‖x‖ * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
          (C + 1 : ℝ) ^ k * t)) * (2 * ‖x‖ ^ 2) :=
        mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 2 * ‖x‖ ^ 3 * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by ring

set_option maxHeartbeats 4000000 in
-- observable leakage through the compressed continuous-momentum window flow
theorem ymMomCont_window_truncation_leakage_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C)
    {Om : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)}
    (hcomm : ∀ (s : ℝ) (y : L2d (3 + 3 * Nc)),
      Om (T.stoneU s y) = T.stoneU s (Om y)) :
    ‖Om (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x)‖ ≤
      ‖Om x‖ + ‖Om‖ * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) *
          (C + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc)) /
          (C + 1 : ℝ) ^ k * ‖x‖ * t) := by
  set K : ℝ := Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) *
      (C + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc)) /
      (C + 1 : ℝ) ^ k with hK
  have hbase := truncation_leakage_le T (polyWindow (3 + 3 * Nc) C)
    (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) (Om := Om) hcomm t ht hx
  have hD := ymMomCont_window_truncDefect_norm_le Nc g fabc T hext C k hC
  calc ‖Om (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x)‖
      ≤ ‖Om x‖ + ‖Om‖ * (‖truncDefect T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)‖ * ‖x‖ * t) := hbase
    _ ≤ ‖Om x‖ + ‖Om‖ * (K * ‖x‖ * t) := by gcongr

set_option maxHeartbeats 4000000 in
theorem ymMomCont_window_truncation_leakage_le_of_physical (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C)
    {Om : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc)}
    (hcomm : ∀ (s : ℝ) (y : L2d (3 + 3 * Nc)),
      Om (T.stoneU s y) = T.stoneU s (Om y)) (hOm : Om x = 0) :
    ‖Om (flow (truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) t x)‖ ≤
      ‖Om‖ * (Real.sqrt (ymMomContLadderConst Nc g fabc (2 * k) *
          (C + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc)) /
          (C + 1 : ℝ) ^ k * ‖x‖ * t) := by
  have h := ymMomCont_window_truncation_leakage_le Nc g fabc T hext C k hC
    ht hx hcomm
  rw [hOm, norm_zero, zero_add] at h
  exact h

end

end BookProof.YangMillsMomContCutoff
