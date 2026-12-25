import Mathlib
import BookProof.Qym.ChapterYangMillsK0FreeResolvent
import BookProof.Qym.ChapterYangMillsK0ExcitationGap
import BookProof.OSReconstruction.RelativeBoundFormDomain
import BookProof.ChapterLinftyMultiplication
import BookProof.Qym.ChapterYangMillsNonAbelianEsa

/-!
# Unconditional QYM Rest-Frame (`k = 0`) Excitation Mass Gap for All `SU(N)` (`N ≥ 2`, `g ≠ 0`)

This module discharges `Y14` — full positivity improving of the concrete `k = 0` Friedrichs
resolvent `friedrichsResolvent (ymK0PosSymOp Nc g fabc)` on `L2d (3 * Nc)` — unconditionally,
with **no** Brownian motion, Feynman–Kac formula, or Trotter product formula:

1. **Truncated-potential Neumann series** (`truncResolvent`) converging strongly to
   `(H + α + 1)⁻¹` for every `α ≥ 0`, giving positivity preservation of `R = (H + 1)⁻¹` and
   `R₂ = (H + 2)⁻¹`, and the resolvent Neumann identity `R = ∑' n, R₂^(n+1)` yielding
   `L2Nonnegative (R f - R₂ (R f))`.
2. **Support-commutation + 1D `H¹`-slice connectedness**: for `u = R f` (`f ≥ 0, f ≠ 0`)
   and `S = {x | 0 < (u x).re}`, `M_S` commutes with `R₂`, placing `1_S φ₀` in
   `FormSpace (H + 1)`.  Along a.e. coordinate line in every direction `j`, 1D FTC +
   Cauchy–Schwarz gives a continuous representative of `1_S` taking values in `{0, 1}`, hence
   constant by connectedness of `ℝ`.  Translation invariance in every direction plus Tonelli
   gives `volume S = 0 ∨ volume Sᶜ = 0`; injectivity of `R` rules out `volume S = 0`.
3. **Unconditional excitation mass gap**: combining `ymK0_friedrichsResolvent_positivityImproving`
   with `suN_ymK0_compactFormEmbedding`, `suN_ymK0_friedrichs_form_gap`,
   `conjL2_friedrichsResolvent_ymK0PosSymOp`, and `ymK0_simpleGround_real_colorInvariant` yields
   the unconditional physical 1-Universe rest-frame (`k = 0`) simple-ground excitation mass gap
   `M_phys(g) = λ₁(h(0)) - λ₀(h(0)) > 0` and global-`SU(N)` colour-singlet sector inheritance
   for **all `SU(N)` (`N ≥ 2`, `g ≠ 0`)**, plus explicit `SU(2)` and `SU(3)` specializations.

This proves the physical 1-Universe rest-frame (`k = 0`) excitation gap in `book.tex`'s
nested-Fock/Mehler formalism.  It does **not** prove quantitative lower bounds (`SM7`/`Y15b`)
or the formally distinct Clay/OS 4D continuum Yang–Mills Millennium statement.
-/

noncomputable section

namespace BookProof.YangMillsK0MassGap

open MeasureTheory Filter Topology MvPolynomial
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsFormGap BookProof.FriedrichsCanonical BookProof.HashimotoShiftInvert
open BookProof.HermiteProductCore BookProof.QgHermiteFriedrichs BookProof.QgOneParticleCc
open BookProof.ChapterLinftyMultiplication BookProof.OSReconstruction
open BookProof.YangMillsHermite (RealCoeff momOp momOp_apply)
open BookProof.Phi4 (conjL2_def cayley_spectrum_norm not_mem_spectrum_cayley_of_coercive
  spectralMeasure_singleton_eq_zero_of_injective cayleyInv cayleyInv_im_eq_zero)
open BookProof.ChapterCayleyTransform (cayley)
open BookProof.ChapterCayleySpectralModel (cayleyCLM cayleyCLM_apply
  isStarNormal_cayleyCLM res_neg_one_eq_cayley)
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsSUNSymmetry (suNFabc suNGaugeAlgebra)
open BookProof.YangMillsK0ExcitationGap
open BookProof.YangMillsK0FreeResolvent
open BookProof.ChapterPvmMeasure (pvmMeasure_eq_zero_iff)
open scoped ENNReal InnerProductSpace

private lemma clm_ext_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A B : E →L[ℂ] F} {s : Set E}
    (hs : Dense s) (h : ∀ x ∈ s, A x = B x) : A = B := by
  have hsub : Set.univ ⊆ {z : E | A z = B z} := by
    rw [← hs.closure_eq]
    exact closure_minimal h (isClosed_eq A.continuous B.continuous)
  exact ContinuousLinearMap.ext fun z => hsub (Set.mem_univ z)

private lemma opNorm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (k : ℕ) : ‖L ^ k‖ ≤ ‖L‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc ‖L ^ k * L‖ ≤ ‖L ^ k‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L‖ ^ k * ‖L‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg L)

private lemma tendsto_of_uniform_bound_on_dense {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : ℕ → H →L[ℂ] H) (R : H →L[ℂ] H) {s : Set H}
    (hs : Dense s) (hT : ∀ M, ‖T M‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (hcore : ∀ y ∈ s, Tendsto (fun M => T M y) atTop (𝓝 (R y))) (f : H) :
    Tendsto (fun M => T M f) atTop (𝓝 (R f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy_mem, hy_close⟩ := Metric.mem_closure_iff.mp (hs f) (ε / 3) (by positivity)
  have hy_norm : ‖f - y‖ < ε / 3 := by simpa [dist_eq_norm] using hy_close
  filter_upwards [(Metric.tendsto_nhds.mp (hcore y hy_mem)) (ε / 3) (by positivity)] with M hM
  rw [dist_eq_norm] at hM ⊢
  have h1 : ‖T M (f - y)‖ ≤ ‖f - y‖ :=
    ((T M).le_opNorm _).trans (by
      have h := mul_le_mul_of_nonneg_right (hT M) (norm_nonneg (f - y))
      rwa [one_mul] at h)
  have h2 : ‖R (y - f)‖ ≤ ‖f - y‖ := by
    calc ‖R (y - f)‖ ≤ ‖R‖ * ‖y - f‖ := R.le_opNorm _
      _ ≤ 1 * ‖y - f‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = ‖f - y‖ := by rw [one_mul, norm_sub_rev]
  have htri : T M f - R f = T M (f - y) + (T M y - R y) + R (y - f) := by
    rw [map_sub, map_sub]; abel
  rw [htri]
  calc ‖T M (f - y) + (T M y - R y) + R (y - f)‖
      ≤ ‖T M (f - y) + (T M y - R y)‖ + ‖R (y - f)‖ := norm_add_le _ _
    _ ≤ (‖T M (f - y)‖ + ‖T M y - R y‖) + ‖R (y - f)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma proportional_of_collinear {H : Type*} [AddCommGroup H] [Module ℂ H]
    {v0 x y : H} {c1 c2 : ℂ} (hc1 : x = c1 • v0) (hc2 : y = c2 • v0) (hy : y ≠ 0) :
    ∃ c : ℂ, x = c • y := by
  have hc2ne : c2 ≠ 0 := fun h0 => hy (by rw [hc2, h0, zero_smul])
  exact ⟨c1 / c2, by rw [hc1, hc2, smul_smul, div_mul_cancel₀ _ hc2ne]⟩

private lemma inner_eq_zero_of_smul_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y z : H} {c : ℂ}
    (hc : x = c • y) (hx : ‖x‖ = 1) (hxz : inner ℂ x z = 0) : inner ℂ y z = 0 := by
  have hcne : c ≠ 0 := fun h0 => by rw [h0, zero_smul] at hc; rw [hc] at hx; simp at hx
  rw [hc, inner_smul_left] at hxz
  exact (mul_eq_zero.mp hxz).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hcne)

/-! ## 1. Shifted `k = 0` positive operator and its resolvent properties -/

/-- The shifted `k = 0` positive symmetric operator `H + α` (`α ≥ 0`) on `polyGaussCore`. -/
def ymK0ShiftPosSymOp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) : PosSymOp (L2d (3 * Nc)) where
  dom := polyGaussCore (d := 3 * Nc)
  op := (ymK0Model Nc g fabc).innerHam +
    ((α : ℂ) • (ContinuousLinearMap.id ℂ (L2d (3 * Nc))).toLinearMap.comp
      (polyGaussCore (d := 3 * Nc)).subtype)
  sym := by
    intro x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, Submodule.coe_subtype,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [ymK0_inner_symmetric Nc g fabc x y]
  pos := by
    intro x
    have h1 := ymK0_inner_nonneg Nc g fabc x
    have h2 : 0 ≤ α * ‖(x : L2d (3 * Nc))‖ ^ 2 := mul_nonneg hα (sq_nonneg _)
    simp only [quadForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, Submodule.coe_subtype,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      re_inner_self] at h1 ⊢
    linarith

theorem ymK0ShiftPosSymOp_dense (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) :
    Dense ((ymK0ShiftPosSymOp Nc g fabc α hα).dom : Set (L2d (3 * Nc))) := by
  simpa [ymK0ShiftPosSymOp] using polyGaussCore_dense (d := 3 * Nc)

theorem ymK0Shift_esa (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) :
    EssentiallySelfAdjointOn (ymK0ShiftPosSymOp Nc g fabc α hα).dom
      (ymK0ShiftPosSymOp Nc g fabc α hα).op := by
  let B : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) :=
    (α : ℂ) • ContinuousLinearMap.id ℂ (L2d (3 * Nc))
  have hBsym : ∀ x y : L2d (3 * Nc), (inner ℂ (B x) y : ℂ) = inner ℂ x (B y) := by
    intro x y
    simp only [B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have h := BookProof.KatoRellich.essentiallySelfAdjointOn_add_bounded'
    (ymK0Model Nc g fabc).innerHam (ymK0_inner_symmetric Nc g fabc)
    (ymK0_inner_esa Nc g fabc) B hBsym
  have heq : (ymK0Model Nc g fabc).innerHam +
      B.toLinearMap ∘ₗ (polyGaussCore (d := 3 * Nc)).subtype =
      (ymK0ShiftPosSymOp Nc g fabc α hα).op := by
    ext x
    simp [ymK0ShiftPosSymOp, B]
  rwa [heq] at h

theorem ymK0Shift_shiftRange_dense (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) :
    Dense (Set.range fun x : (ymK0ShiftPosSymOp Nc g fabc α hα).dom =>
      (x : L2d (3 * Nc)) + (ymK0ShiftPosSymOp Nc g fabc α hα).op x) :=
  dense_range_add_one_of_positive_esa (ymK0ShiftPosSymOp Nc g fabc α hα).sym
    (ymK0ShiftPosSymOp Nc g fabc α hα).pos (ymK0Shift_esa Nc g fabc α hα)

private lemma op_one_sub_mul_tsum_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (hL : ‖L‖ < 1) :
    (1 - L) * (∑' k : ℕ, L ^ k) = 1 := by
  have hsum : Summable (fun k : ℕ => L ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg L) hL)
      (fun k => opNorm_pow_le L k)
  have htele : ∀ n : ℕ, (1 - L) * (∑ k ∈ Finset.range n, L ^ k) = 1 - L ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have h1 : Tendsto (fun n : ℕ => (1 - L) * (∑ k ∈ Finset.range n, L ^ k)) atTop
      (𝓝 ((1 - L) * (∑' k : ℕ, L ^ k))) :=
    tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => 1 - L ^ n) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ => L ^ n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => opNorm_pow_le L n)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg L) hL))
    simpa using tendsto_const_nhds.sub hpow
  exact tendsto_nhds_unique h1 (by simpa [htele] using h2)

theorem ymK0Shift_zero_friedrichsResolvent_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    friedrichsResolvent (ymK0ShiftPosSymOp Nc g fabc 0 le_rfl) =
      friedrichsResolvent (ymK0PosSymOp Nc g fabc) := by
  let P0 := ymK0ShiftPosSymOp Nc g fabc 0 le_rfl
  let P := ymK0PosSymOp Nc g fabc
  have hdense := ymK0Shift_shiftRange_dense Nc g fabc 0 le_rfl
  refine clm_ext_on hdense (fun y hy => ?_)
  rcases hy with ⟨x, rfl⟩
  have heq : (x : L2d (3 * Nc)) + P0.op x = (x : L2d (3 * Nc)) + P.op x := by
    simp [P0, P, ymK0ShiftPosSymOp, ymK0PosSymOp]
  change friedrichsResolvent P0 ((x : L2d (3 * Nc)) + P0.op x) =
    friedrichsResolvent P ((x : L2d (3 * Nc)) + P0.op x)
  rw [friedrichsResolvent_shift P0 x, heq, friedrichsResolvent_shift P x]

theorem ymK0Shift_one_friedrichsResolvent_norm_le_half (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ‖friedrichsResolvent (ymK0ShiftPosSymOp Nc g fabc 1 zero_le_one)‖ ≤ 1 / 2 := by
  let P1 := ymK0ShiftPosSymOp Nc g fabc 1 zero_le_one
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  have hgap : ∀ x : P1.dom, (1 : ℝ) * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P1.op x := by
    intro x
    have h0 := ymK0_inner_nonneg Nc g fabc x
    simp only [quadForm, P1, ymK0ShiftPosSymOp, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply,
      Submodule.coe_subtype, inner_add_right, inner_smul_right, Complex.add_re,
      Complex.ofReal_one, one_mul, re_inner_self] at h0 ⊢
    linarith
  have h1 : 2 * ‖formExt P1 (formRiesz P1 u)‖ ^ 2 ≤ ‖formRiesz P1 u‖ ^ 2 := by
    linarith [formSpace_norm_bound P1 hgap (formRiesz P1 u)]
  have h2 : ‖formRiesz P1 u‖ ^ 2 = (inner ℂ u (formExt P1 (formRiesz P1 u))).re := by
    rw [← formRiesz_spec, re_inner_self]
  have h3 : (inner ℂ u (formExt P1 (formRiesz P1 u))).re ≤
      ‖u‖ * ‖formExt P1 (formRiesz P1 u)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change ‖formExt P1 (formRiesz P1 u)‖ ≤ (1 / 2) * ‖u‖
  have hsq : 2 * ‖formExt P1 (formRiesz P1 u)‖ ^ 2 ≤ ‖u‖ * ‖formExt P1 (formRiesz P1 u)‖ :=
    h1.trans (h2.le.trans h3)
  by_cases he : ‖formExt P1 (formRiesz P1 u)‖ = 0
  · rw [he]; positivity
  · have hep : 0 < ‖formExt P1 (formRiesz P1 u)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
    have hmul : 2 * ‖formExt P1 (formRiesz P1 u)‖ ≤ ‖u‖ := by
      have := mul_le_mul_of_nonneg_right (by linarith :
        ‖formExt P1 (formRiesz P1 u)‖ * (2 * ‖formExt P1 (formRiesz P1 u)‖) ≤
          ‖formExt P1 (formRiesz P1 u)‖ * ‖u‖) (inv_nonneg.mpr hep.le)
      have hL : (‖formExt P1 (formRiesz P1 u)‖ * (2 * ‖formExt P1 (formRiesz P1 u)‖)) *
          ‖formExt P1 (formRiesz P1 u)‖⁻¹ = 2 * ‖formExt P1 (formRiesz P1 u)‖ := by
        field_simp [hep.ne']
      have hR : (‖formExt P1 (formRiesz P1 u)‖ * ‖u‖) *
          ‖formExt P1 (formRiesz P1 u)‖⁻¹ = ‖u‖ := by
        field_simp [hep.ne']
      linarith
    linarith

/-! ## 2. Real non-negative `k = 0` potential and truncated-potential Neumann series -/

/-- The non-negative real polynomial potential `V(A) = ½ ∑_{i,a} B_{i,a}(A)²` at `k = 0`. -/
def ymK0Pot (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (x : Vd (3 * Nc)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
    ((MvPolynomial.eval (fun r => (x r : ℂ)) (ymK0CommForm Nc g fabc i a)).re) ^ 2

theorem ymK0Pot_nonneg (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (x : Vd (3 * Nc)) : 0 ≤ ymK0Pot Nc g fabc x := by
  unfold ymK0Pot
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => sq_nonneg _)

theorem continuous_ymK0Pot (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Continuous (ymK0Pot Nc g fabc) := by
  unfold ymK0Pot
  refine continuous_const.mul (continuous_finset_sum Finset.univ fun i _ =>
    continuous_finset_sum Finset.univ fun a _ => ?_)
  refine (Complex.continuous_re.comp ?_).pow 2
  induction ymK0CommForm Nc g fabc i a using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q ihp ihq => simpa [map_add] using ihp.add ihq
  | mul_X p r ihp =>
    simpa [map_mul, MvPolynomial.eval_X] using
      ihp.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj r).continuous)

private lemma eval_realCoeff_im_zero {d : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : RealCoeff q) (x : Vd d) :
    (MvPolynomial.eval (fun r => (x r : ℂ)) q).im = 0 := by
  have hconj := conj_polyEval q x
  have hfix : cpoly q = q := hq
  rw [hfix] at hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

theorem ymK0Model_innerHam_coeFn (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ((ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ : Vd (3 * Nc) → ℂ) =ᵐ[volume]
      fun x => (((1 / 2 : ℂ) • pgLp (kinPoly p) : L2d (3 * Nc)) : Vd (3 * Nc) → ℂ) x +
        ((ymK0Pot Nc g fabc x : ℝ) : ℂ) * pgFun p x := by
  rw [ymK0Model_innerHam_pgLp]
  have hkin : (∑ m : Fin (3 * Nc), (momOp m * momOp m) p) = kinPoly p := by
    unfold kinPoly
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    change momOp m (momOp m p) = -coreD m (coreD m p)
    exact momOp_momOp_d m p
  have hham : ymK0HamPoly Nc g fabc p =
      ((1 / 2 : ℝ) : ℂ) • kinPoly p +
        ((1 / 2 : ℝ) : ℂ) • ∑ r : Fin (3 * Nc),
          ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
            (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 * p) := by
    unfold ymK0HamPoly
    rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      smul_add, hkin]
    congr 2
  have hpot_eval : ∀ x : Vd (3 * Nc),
      pgFun (((1 / 2 : ℝ) : ℂ) • ∑ r : Fin (3 * Nc),
        ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
          (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 * p)) x =
      ((ymK0Pot Nc g fabc x : ℝ) : ℂ) * pgFun p x := by
    intro x
    unfold pgFun ymK0Pot
    simp only [smul_eq_C_mul, map_mul, map_sum, MvPolynomial.eval_C]
    rw [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [show (∑ r : Fin (3 * Nc),
          ((1 / 2 : ℂ) * (MvPolynomial.eval (fun r_1 => (x r_1 : ℂ))
              (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) *
            (MvPolynomial.eval (fun r_1 => (x r_1 : ℂ))
              (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) *
              MvPolynomial.eval (fun r_1 => (x r_1 : ℂ)) p)) * ((gaussD x : ℝ) : ℂ))) =
        ∑ q : Fin 3 × Fin Nc,
          ((1 / 2 : ℂ) * (MvPolynomial.eval (fun r_1 => (x r_1 : ℂ)) (ymK0CommForm Nc g fabc q.1 q.2) *
            (MvPolynomial.eval (fun r_1 => (x r_1 : ℂ)) (ymK0CommForm Nc g fabc q.1 q.2) *
              MvPolynomial.eval (fun r_1 => (x r_1 : ℂ)) p)) * ((gaussD x : ℝ) : ℂ)) from
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have him := eval_realCoeff_im_zero (realCoeff_ymK0CommForm Nc g fabc i a) x
    set z := MvPolynomial.eval (fun r_1 => (x r_1 : ℂ)) (ymK0CommForm Nc g fabc i a)
    have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hz]
    simp only [Complex.ofReal_re]
    ring
  filter_upwards [pgLp_coeFn (ymK0HamPoly Nc g fabc p),
    Lp.coeFn_smul (1 / 2 : ℂ) (pgLp (kinPoly p)), pgLp_coeFn (kinPoly p)] with x hx hsm hkp
  rw [hx, hham]
  have hadd_pg : ∀ q₁ q₂ : MvPolynomial (Fin (3 * Nc)) ℂ,
      pgFun (q₁ + q₂) x = pgFun q₁ x + pgFun q₂ x := by
    intro q₁ q₂; unfold pgFun; simp [map_add, add_mul]
  rw [hadd_pg, hpot_eval x, hsm, Pi.smul_apply, smul_eq_mul, hkp]
  congr 1
  unfold pgFun
  simp [smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_assoc]

/-- Truncated potential `V_M(x) = min (V(x)) M`. -/
def ymK0PotTrunc (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (M : ℕ)
    (x : Vd (3 * Nc)) : ℝ :=
  min (ymK0Pot Nc g fabc x) (M : ℝ)

/-- Bounded complementary potential `W_M(x) = M - V_M(x) ∈ [0, M]`. -/
def ymK0PotComp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (M : ℕ)
    (x : Vd (3 * Nc)) : ℝ :=
  (M : ℝ) - ymK0PotTrunc Nc g fabc M x

lemma ymK0PotComp_nonneg (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (M : ℕ)
    (x : Vd (3 * Nc)) : 0 ≤ ymK0PotComp Nc g fabc M x := by
  unfold ymK0PotComp ymK0PotTrunc
  linarith [min_le_right (ymK0Pot Nc g fabc x) (M : ℝ)]

lemma ymK0PotComp_le (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (M : ℕ)
    (x : Vd (3 * Nc)) : ymK0PotComp Nc g fabc M x ≤ (M : ℝ) := by
  unfold ymK0PotComp ymK0PotTrunc
  linarith [le_min (ymK0Pot_nonneg Nc g fabc x) (Nat.cast_nonneg M)]

lemma memLp_ymK0PotComp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (M : ℕ) :
    MemLp (fun x => ((ymK0PotComp Nc g fabc M x : ℝ) : ℂ)) ⊤ (volume : Measure (Vd (3 * Nc))) := by
  refine memLp_top_of_bound ?_ (M : ℝ) ?_
  · exact (Complex.continuous_ofReal.comp
      (continuous_const.sub ((continuous_ymK0Pot Nc g fabc).min
        continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ymK0PotComp_nonneg Nc g fabc M x)]
    exact ymK0PotComp_le Nc g fabc M x

lemma memLp_ymK0PotTrunc (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (M : ℕ) :
    MemLp (fun x => ((ymK0PotTrunc Nc g fabc M x : ℝ) : ℂ)) ⊤ (volume : Measure (Vd (3 * Nc))) := by
  refine memLp_top_of_bound ?_ (M : ℝ) ?_
  · exact (Complex.continuous_ofReal.comp
      ((continuous_ymK0Pot Nc g fabc).min continuous_const)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    unfold ymK0PotTrunc
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min (ymK0Pot_nonneg Nc g fabc x) (Nat.cast_nonneg M))]
    exact min_le_right _ _

private lemma norm_multOp_real_le {d : ℕ} {φ : Vd d → ℝ}
    (hφ : MemLp (fun x => ((φ x : ℝ) : ℂ)) ⊤ volume) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x, |φ x| ≤ C) :
    ‖multOp (fun x => ((φ x : ℝ) : ℂ)) hφ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  have h1 : ‖multOp (fun x => ((φ x : ℝ) : ℂ)) hφ f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    have hsq : ∀ u : L2d d, ‖u‖ ^ 2 = ∫ x : Vd d, ‖(u : Vd d → ℂ) x‖ ^ 2 := fun u => by
      have h := re_inner_self u
      rw [← h, L2.inner_def]
      change (Complex.reCLM (∫ x : Vd d, inner ℂ (u x) (u x))) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [Complex.reCLM_apply, Complex.mul_re, pow_two]
    rw [mul_pow, hsq, hsq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
      (((Lp.memLp f).integrable_norm_pow (by norm_num)).const_mul (C ^ 2)) ?_
    filter_upwards [multOp_coeFn (fun x => ((φ x : ℝ) : ℂ)) hφ f] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2) (sq_nonneg _)
  have hnn : 0 ≤ C * ‖f‖ := mul_nonneg hC (norm_nonneg f)
  nlinarith [norm_nonneg (multOp (fun x => ((φ x : ℝ) : ℂ)) hφ f), hnn]

private lemma multOp_real_positivityPreserving {d : ℕ} {φ : Vd d → ℝ}
    (hφ : MemLp (fun x => ((φ x : ℝ) : ℂ)) ⊤ volume) (hpos : ∀ x, 0 ≤ φ x)
    {f : L2d d} (hf : L2Nonnegative f) :
    L2Nonnegative (multOp (fun x => ((φ x : ℝ) : ℂ)) hφ f) := by
  filter_upwards [multOp_coeFn (fun x => ((φ x : ℝ) : ℂ)) hφ f, hf] with x hx hfx
  rw [hx, Complex.mul_im, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, hfx.1, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg (hpos x) hfx.2⟩

/-- Neumann kernel operator `L_M = R₀(M + α + 1) ∘ M_{W_M}`. -/
def truncKernelOp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) :=
  (freeResolvent (3 * Nc) ((M : ℝ) + α + 1) (by positivity)).comp
    (multOp (fun x => ((ymK0PotComp Nc g fabc M x : ℝ) : ℂ)) (memLp_ymK0PotComp Nc g fabc M))

lemma norm_truncKernelOp_le (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    ‖truncKernelOp Nc g fabc α hα M‖ ≤ (M : ℝ) / ((M : ℝ) + α + 1) := by
  unfold truncKernelOp
  have h1 := norm_freeResolvent_le (3 * Nc) (by positivity : 0 < (M : ℝ) + α + 1)
  have h2 := norm_multOp_real_le (memLp_ymK0PotComp Nc g fabc M) (Nat.cast_nonneg M) fun x => by
    rw [abs_of_nonneg (ymK0PotComp_nonneg Nc g fabc M x)]
    exact ymK0PotComp_le Nc g fabc M x
  calc ‖(freeResolvent (3 * Nc) ((M : ℝ) + α + 1) _).comp _‖
      ≤ ‖freeResolvent (3 * Nc) ((M : ℝ) + α + 1) _‖ *
          ‖multOp (fun x => ((ymK0PotComp Nc g fabc M x : ℝ) : ℂ))
            (memLp_ymK0PotComp Nc g fabc M)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((M : ℝ) + α + 1)⁻¹ * (M : ℝ) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (M : ℝ) / ((M : ℝ) + α + 1) := by rw [inv_mul_eq_div]

lemma norm_truncKernelOp_lt_one (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    ‖truncKernelOp Nc g fabc α hα M‖ < 1 := by
  have hle := norm_truncKernelOp_le Nc g fabc α hα M
  have hlt : (M : ℝ) / ((M : ℝ) + α + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact lt_of_le_of_lt hle hlt

lemma summable_truncKernelOp_pow (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    Summable (fun k : ℕ => (truncKernelOp Nc g fabc α hα M) ^ k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ((M : ℝ) / ((M : ℝ) + α + 1)) ^ k) ?_ ?_
  · exact summable_geometric_of_lt_one (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
  · intro k
    exact (opNorm_pow_le _ k).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_truncKernelOp_le Nc g fabc α hα M) k)

/-- The truncated-potential resolvent `(H₀ + V_M + α + 1)⁻¹` via convergent Neumann series. -/
def truncResolvent (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) :=
  (∑' k : ℕ, (truncKernelOp Nc g fabc α hα M) ^ k).comp
    (freeResolvent (3 * Nc) ((M : ℝ) + α + 1) (by positivity))

private lemma op_tsum_pow_mul_one_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (hL : ‖L‖ < 1) :
    (∑' k : ℕ, L ^ k) * (1 - L) = 1 := by
  have hsum : Summable (fun k : ℕ => L ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg L) hL)
      (fun k => opNorm_pow_le L k)
  have htele : ∀ n : ℕ, (∑ k ∈ Finset.range n, L ^ k) * (1 - L) = 1 - L ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  have h1 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, L ^ k) * (1 - L)) atTop
      (𝓝 ((∑' k : ℕ, L ^ k) * (1 - L))) :=
    hsum.hasSum.tendsto_sum_nat.mul_const (1 - L)
  have h2 : Tendsto (fun n : ℕ => 1 - L ^ n) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ => L ^ n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => opNorm_pow_le L n)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg L) hL))
    simpa using tendsto_const_nhds.sub hpow
  exact tendsto_nhds_unique h1 (by simpa [htele] using h2)

lemma norm_truncResolvent_le_one (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    ‖truncResolvent Nc g fabc α hα M‖ ≤ 1 := by
  unfold truncResolvent
  set r : ℝ := (M : ℝ) / ((M : ℝ) + α + 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  have hS : Summable (fun k : ℕ => (truncKernelOp Nc g fabc α hα M) ^ k) :=
    summable_truncKernelOp_pow Nc g fabc α hα M
  have hsum : ‖∑' k : ℕ, (truncKernelOp Nc g fabc α hα M) ^ k‖ ≤ (1 - r)⁻¹ := by
    have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
    refine le_of_tendsto_of_tendsto (hS.hasSum.tendsto_sum_nat.norm)
      (tendsto_const_nhds (x := (1 - r)⁻¹)) (Filter.Eventually.of_forall fun n => ?_)
    calc ‖∑ k ∈ Finset.range n, (truncKernelOp Nc g fabc α hα M) ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖(truncKernelOp Nc g fabc α hα M) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum fun k _ => (opNorm_pow_le _ k).trans
            (pow_le_pow_left₀ (norm_nonneg _) (norm_truncKernelOp_le Nc g fabc α hα M) k)
      _ ≤ ∑' k : ℕ, r ^ k := hgeom.sum_le_tsum (Finset.range n) (fun _ _ => pow_nonneg hr0 _)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hR0 := norm_freeResolvent_le (3 * Nc) (by positivity : 0 < (M : ℝ) + α + 1)
  calc ‖(∑' k : ℕ, (truncKernelOp Nc g fabc α hα M) ^ k).comp _‖
      ≤ ‖∑' k : ℕ, (truncKernelOp Nc g fabc α hα M) ^ k‖ *
          ‖freeResolvent (3 * Nc) ((M : ℝ) + α + 1) _‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - r)⁻¹ * ((M : ℝ) + α + 1)⁻¹ :=
        mul_le_mul hsum hR0 (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
    _ = (α + 1)⁻¹ := by
        dsimp [r]
        have hpos : (0 : ℝ) < (M : ℝ) + α + 1 := by positivity
        have hpos2 : (0 : ℝ) < α + 1 := by linarith
        have hsub : 1 - (M : ℝ) / ((M : ℝ) + α + 1) = (α + 1) / ((M : ℝ) + α + 1) := by
          field_simp [hpos.ne']; ring
        rw [hsub, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hpos.ne']
        exact one_div (α + 1)
    _ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith

theorem truncResolvent_positivityPreserving (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (α : ℝ) (hα : 0 ≤ α) (M : ℕ)
    {f : L2d (3 * Nc)} (hf : L2Nonnegative f) :
    L2Nonnegative (truncResolvent Nc g fabc α hα M f) := by
  let L := truncKernelOp Nc g fabc α hα M
  let R0 := freeResolvent (3 * Nc) ((M : ℝ) + α + 1) (by positivity)
  have hLpos : ∀ {u : L2d (3 * Nc)}, L2Nonnegative u → L2Nonnegative (L u) := fun hu =>
    freeResolvent_positivityPreserving (3 * Nc) (by positivity)
      (multOp_real_positivityPreserving (memLp_ymK0PotComp Nc g fabc M)
        (ymK0PotComp_nonneg Nc g fabc M) hu)
  have hpow : ∀ k : ℕ, L2Nonnegative ((L ^ k) (R0 f)) := by
    intro k
    induction k with
    | zero =>
      exact freeResolvent_positivityPreserving (3 * Nc) (by positivity) hf
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact hLpos ih
  have hpart : ∀ n : ℕ, L2Nonnegative ((∑ k ∈ Finset.range n, L ^ k) (R0 f)) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, ContinuousLinearMap.zero_apply]
      exact l2Nonnegative_zero
    | succ n ih =>
      rw [Finset.sum_range_succ, ContinuousLinearMap.add_apply]
      exact l2Nonnegative_add ih (hpow n)
  have htend : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, L ^ k) (R0 f)) atTop
      (𝓝 (truncResolvent Nc g fabc α hα M f)) := by
    have hsum := (summable_truncKernelOp_pow Nc g fabc α hα M).hasSum.tendsto_sum_nat
    exact ((ContinuousLinearMap.apply ℂ (L2d (3 * Nc)) (R0 f)).continuous.tendsto _).comp hsum
  exact l2Nonnegative_of_tendsto hpart htend

private lemma l2_add_add_eq_add_sub {d : ℕ} (a b c d₁ e : L2d d)
    (h : ∀ᵐ z ∂volume, (b : Vd d → ℂ) z + (c : Vd d → ℂ) z =
      (d₁ : Vd d → ℂ) z - (e : Vd d → ℂ) z) :
    a + b + c = a + d₁ - e := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add a b, Lp.coeFn_add (a + b) c, Lp.coeFn_add a d₁,
    Lp.coeFn_sub (a + d₁) e, h] with z h1 h2 h3 h4 hz
  rw [h2, Pi.add_apply, h1, Pi.add_apply, h4, Pi.sub_apply, h3, Pi.add_apply]
  linear_combination hz

private lemma l2_diff_coeFn {d : ℕ} (x y z₁ z₂ z₃ : L2d d) :
    ((x + y - (z₁ + z₂ + z₃) : L2d d) : Vd d → ℂ) =ᵐ[volume]
      fun w => (x : Vd d → ℂ) w + (y : Vd d → ℂ) w -
        ((z₁ : Vd d → ℂ) w + (z₂ : Vd d → ℂ) w + (z₃ : Vd d → ℂ) w) := by
  filter_upwards [Lp.coeFn_sub (x + y) (z₁ + z₂ + z₃), Lp.coeFn_add x y,
    Lp.coeFn_add (z₁ + z₂) z₃, Lp.coeFn_add z₁ z₂] with w h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.add_apply]

private lemma clm_sub_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (a b c : E) (hb : T b = c) : T a - c = T (a - b) := by
  rw [map_sub, hb]

private lemma ymK0Shift_op_pgLp_coeFn (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ((ymK0ShiftPosSymOp Nc g fabc α hα).op ⟨pgLp p, pgLp_mem_core p⟩ : Vd (3 * Nc) → ℂ)
      =ᵐ[volume]
    fun z => (((1 / 2 : ℂ) • pgLp (kinPoly p) : L2d (3 * Nc)) : Vd (3 * Nc) → ℂ) z +
      (((ymK0Pot Nc g fabc z + α : ℝ) : ℂ)) * pgFun p z := by
  have heq : (ymK0ShiftPosSymOp Nc g fabc α hα).op ⟨pgLp p, pgLp_mem_core p⟩ =
      (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ + (α : ℂ) • pgLp p := rfl
  rw [heq]
  filter_upwards [Lp.coeFn_add ((ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩)
      ((α : ℂ) • pgLp p),
    ymK0Model_innerHam_coeFn Nc g fabc p,
    Lp.coeFn_smul (α : ℂ) (pgLp p), pgLp_coeFn p] with z ha hh hsm hpz
  rw [ha, Pi.add_apply, hh, hsm, Pi.smul_apply, smul_eq_mul, hpz]
  push_cast
  ring

set_option maxHeartbeats 600000 in
-- Unfolding `truncResolvent` and `freeResolvent_freeKinetic_add` needs extra heartbeats.
private lemma ymK0Shift_friedrichsResolvent_sub_truncResolvent_core
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (M : ℕ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    let Pα := ymK0ShiftPosSymOp Nc g fabc α hα
    let x : Pα.dom := ⟨pgLp p, pgLp_mem_core p⟩
    truncResolvent Nc g fabc α hα M ((x : L2d (3 * Nc)) + Pα.op x) - (x : L2d (3 * Nc)) =
      truncResolvent Nc g fabc α hα M
        ((x : L2d (3 * Nc)) + Pα.op x -
          (((1 / 2 : ℂ) • pgLp (kinPoly p)) +
            multOp (fun z => ((ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ))
              (memLp_ymK0PotTrunc Nc g fabc M) (pgLp p) +
            ((α + 1 : ℝ) : ℂ) • pgLp p)) := by
  intro Pα x
  let L := truncKernelOp Nc g fabc α hα M
  let R0 := freeResolvent (3 * Nc) ((M : ℝ) + α + 1) (by positivity)
  let WM := multOp (fun z => ((ymK0PotComp Nc g fabc M z : ℝ) : ℂ))
    (memLp_ymK0PotComp Nc g fabc M)
  let VM := multOp (fun z => ((ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ))
    (memLp_ymK0PotTrunc Nc g fabc M)
  have htrunc_id : truncResolvent Nc g fabc α hα M
      (((1 / 2 : ℂ) • pgLp (kinPoly p)) + VM (pgLp p) + ((α + 1 : ℝ) : ℂ) • pgLp p) =
      pgLp p := by
    have h1 : R0 (((1 / 2 : ℂ) • pgLp (kinPoly p)) + VM (pgLp p) +
        ((α + 1 : ℝ) : ℂ) • pgLp p) = ((1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) - L) (pgLp p) := by
      have hsplit : ((1 / 2 : ℂ) • pgLp (kinPoly p)) + VM (pgLp p) +
          ((α + 1 : ℝ) : ℂ) • pgLp p =
          (((1 / 2 : ℂ) • pgLp (kinPoly p)) + (((M : ℝ) + α + 1 : ℝ) : ℂ) • pgLp p) -
            WM (pgLp p) := by
        refine l2_add_add_eq_add_sub _ _ _ _ _ ?_
        filter_upwards [
          Lp.coeFn_smul ((α + 1 : ℝ) : ℂ) (pgLp p),
          Lp.coeFn_smul (((M : ℝ) + α + 1 : ℝ) : ℂ) (pgLp p),
          multOp_coeFn (fun z => ((ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ))
            (memLp_ymK0PotTrunc Nc g fabc M) (pgLp p),
          multOp_coeFn (fun z => ((ymK0PotComp Nc g fabc M z : ℝ) : ℂ))
            (memLp_ymK0PotComp Nc g fabc M) (pgLp p)]
          with z hsm1 hsm2 hv hw
        rw [hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul]
        dsimp only [VM, WM]
        rw [hv, hw]
        simp only [ymK0PotComp]
        push_cast
        ring
      have hpos_M : (0 : ℝ) < (M : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      rw [hsplit, map_sub, freeResolvent_freeKinetic_add (3 * Nc) hpos_M p]
      rfl
    change ((∑' k : ℕ, L ^ k) * R0) _ = pgLp p
    rw [ContinuousLinearMap.mul_apply, h1]
    have hinv := op_tsum_pow_mul_one_sub L (norm_truncKernelOp_lt_one Nc g fabc α hα M)
    exact congrArg (fun T : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => T (pgLp p)) hinv
  exact clm_sub_of_eq (truncResolvent Nc g fabc α hα M) _ _ _ htrunc_id

set_option maxHeartbeats 800000 in
-- Dominating the truncated-potential difference against the full `ymK0Pot` needs extra heartbeats.
/-- **Positivity preservation of `(H + α + 1)⁻¹` for every `α ≥ 0`.** -/
theorem ymK0Shift_friedrichsResolvent_positivityPreserving
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (α : ℝ) (hα : 0 ≤ α)
    {f : L2d (3 * Nc)} (hf : L2Nonnegative f) :
    L2Nonnegative (friedrichsResolvent (ymK0ShiftPosSymOp Nc g fabc α hα) f) := by
  let Pα := ymK0ShiftPosSymOp Nc g fabc α hα
  let R := friedrichsResolvent Pα
  have hcore_tend : ∀ x : Pα.dom,
      Tendsto (fun M : ℕ => truncResolvent Nc g fabc α hα M ((x : L2d (3 * Nc)) + Pα.op x))
        atTop (𝓝 (R ((x : L2d (3 * Nc)) + Pα.op x))) := by
    intro x
    obtain ⟨p, hp⟩ := x.2
    have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
    subst hx
    have hshift : R ((⟨pgLp p, pgLp_mem_core p⟩ : Pα.dom) + Pα.op ⟨pgLp p, pgLp_mem_core p⟩) =
        pgLp p := friedrichsResolvent_shift Pα ⟨pgLp p, pgLp_mem_core p⟩
    rw [hshift, Metric.tendsto_nhds]
    intro ε hε
    let diff : ℕ → L2d (3 * Nc) := fun M =>
      ((pgLp p : L2d (3 * Nc)) + Pα.op ⟨pgLp p, pgLp_mem_core p⟩) -
        (((1 / 2 : ℂ) • pgLp (kinPoly p)) +
          multOp (fun z => ((ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ))
            (memLp_ymK0PotTrunc Nc g fabc M) (pgLp p) +
          ((α + 1 : ℝ) : ℂ) • pgLp p)
    have hdiff_coe : ∀ M : ℕ, (diff M : Vd (3 * Nc) → ℂ) =ᵐ[volume]
        fun z => (((ymK0Pot Nc g fabc z - ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ)) * pgFun p z := by
      intro M
      filter_upwards [
        l2_diff_coeFn (pgLp p) (Pα.op ⟨pgLp p, pgLp_mem_core p⟩)
          ((1 / 2 : ℂ) • pgLp (kinPoly p))
          (multOp (fun z => ((ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ))
            (memLp_ymK0PotTrunc Nc g fabc M) (pgLp p))
          (((α + 1 : ℝ) : ℂ) • pgLp p),
        ymK0Shift_op_pgLp_coeFn Nc g fabc α hα p,
        Lp.coeFn_smul ((α + 1 : ℝ) : ℂ) (pgLp p),
        multOp_coeFn (fun z => ((ymK0PotTrunc Nc g fabc M z : ℝ) : ℂ))
          (memLp_ymK0PotTrunc Nc g fabc M) (pgLp p),
        pgLp_coeFn p] with z hd hop hsm2 hvm hpz
      dsimp only [diff]
      rw [hd, hop, hsm2, Pi.smul_apply, smul_eq_mul, hvm, hpz]
      push_cast
      ring
    have hdiff_sq : Tendsto (fun M : ℕ => ‖diff M‖ ^ 2) atTop (𝓝 0) := by
      have hsq : ∀ M : ℕ, ‖diff M‖ ^ 2 =
          ∫ z : Vd (3 * Nc),
            (ymK0Pot Nc g fabc z - ymK0PotTrunc Nc g fabc M z) ^ 2 * ‖pgFun p z‖ ^ 2 := by
        intro M
        have h := re_inner_self (diff M)
        rw [← h, L2.inner_def]
        change Complex.reCLM (∫ a : Vd (3 * Nc), inner ℂ (diff M a) (diff M a)) = _
        rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (diff M) (diff M))]
        refine integral_congr_ae ?_
        filter_upwards [hdiff_coe M] with z hz
        rw [Complex.reCLM_apply, hz, RCLike.inner_apply, Complex.mul_re,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      have hbound_int : Integrable (fun z : Vd (3 * Nc) =>
          (ymK0Pot Nc g fabc z) ^ 2 * ‖pgFun p z‖ ^ 2) volume := by
        have hint : Integrable (fun z : Vd (3 * Nc) => ‖(diff 0 : Vd (3 * Nc) → ℂ) z‖ ^ 2)
            volume := (Lp.memLp (diff 0)).integrable_norm_pow (by norm_num)
        refine hint.congr ?_
        filter_upwards [hdiff_coe 0] with z hz
        rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp [ymK0PotTrunc, min_eq_right (ymK0Pot_nonneg Nc g fabc z)]
      simp_rw [hsq]
      have htd := tendsto_integral_of_dominated_convergence
        (F := fun M z => (ymK0Pot Nc g fabc z - ymK0PotTrunc Nc g fabc M z) ^ 2 * ‖pgFun p z‖ ^ 2)
        (f := fun _ => (0 : ℝ))
        (fun z => (ymK0Pot Nc g fabc z) ^ 2 * ‖pgFun p z‖ ^ 2)
        (fun M => ((((continuous_ymK0Pot Nc g fabc).sub
          ((continuous_ymK0Pot Nc g fabc).min continuous_const)).pow 2).mul
          ((contDiff_pgFun p).continuous.norm.pow 2)).aestronglyMeasurable)
        hbound_int
        (fun M => Filter.Eventually.of_forall fun z => by
          have h0 : 0 ≤ ymK0Pot Nc g fabc z - ymK0PotTrunc Nc g fabc M z := by
            unfold ymK0PotTrunc; linarith [min_le_left (ymK0Pot Nc g fabc z) (M : ℝ)]
          have hle : ymK0Pot Nc g fabc z - ymK0PotTrunc Nc g fabc M z ≤ ymK0Pot Nc g fabc z := by
            dsimp only
            unfold ymK0PotTrunc
            linarith [le_min (ymK0Pot_nonneg Nc g fabc z) (Nat.cast_nonneg M)]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) (sq_nonneg _))
        (Filter.Eventually.of_forall fun z => by
          obtain ⟨M0, hM0⟩ := exists_nat_ge (ymK0Pot Nc g fabc z)
          refine tendsto_atTop_of_eventually_const (i₀ := M0) fun M hM => ?_
          have hle : ymK0Pot Nc g fabc z ≤ (M : ℝ) := hM0.trans (Nat.cast_le.mpr hM)
          dsimp only
          unfold ymK0PotTrunc
          rw [min_eq_left hle, sub_self, zero_pow (by norm_num), zero_mul])
      simpa only [integral_zero] using htd
    have hdiff_zero : Tendsto (fun M : ℕ => ‖diff M‖) atTop (𝓝 0) := by
      have h : Tendsto (fun M : ℕ => Real.sqrt (‖diff M‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
    filter_upwards [hdiff_zero.eventually (gt_mem_nhds hε)] with M hM
    rw [dist_eq_norm, ymK0Shift_friedrichsResolvent_sub_truncResolvent_core Nc g fabc α hα M p]
    calc ‖truncResolvent Nc g fabc α hα M (diff M)‖
        ≤ ‖truncResolvent Nc g fabc α hα M‖ * ‖diff M‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖diff M‖ :=
          mul_le_mul_of_nonneg_right (norm_truncResolvent_le_one Nc g fabc α hα M) (norm_nonneg _)
      _ = ‖diff M‖ := one_mul _
      _ < ε := hM
  have htend_all : Tendsto (fun M : ℕ => truncResolvent Nc g fabc α hα M f) atTop (𝓝 (R f)) := by
    refine tendsto_of_uniform_bound_on_dense
      (fun M => truncResolvent Nc g fabc α hα M) R
      (ymK0Shift_shiftRange_dense Nc g fabc α hα)
      (fun M => norm_truncResolvent_le_one Nc g fabc α hα M)
      (norm_friedrichsResolvent_le_one Pα)
      (fun y hy => by rcases hy with ⟨x, rfl⟩; exact hcore_tend x) f
  exact l2Nonnegative_of_tendsto
    (fun M => truncResolvent_positivityPreserving Nc g fabc α hα M hf) htend_all

set_option maxHeartbeats 1200000 in
-- `R = (H + 1)⁻¹` Neumann identity unfolds the shifted Friedrichs resolvent operators.
/-- **`R = (H + 1)⁻¹` satisfies `R f - R₂ (R f) = R₂ f`**, where `R₂ = (H + 2)⁻¹`. -/
theorem ymK0_resolvent_sub_R2_eq (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (f : L2d (3 * Nc)) :
    let R := friedrichsResolvent (ymK0PosSymOp Nc g fabc)
    let R2 := friedrichsResolvent (ymK0ShiftPosSymOp Nc g fabc 1 zero_le_one)
    R f - R2 (R f) = R2 f := by
  intro R R2
  have hR2norm : ‖R2‖ < 1 :=
    lt_of_le_of_lt (ymK0Shift_one_friedrichsResolvent_norm_le_half Nc g fabc) (by norm_num)
  let S : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) := (∑' k : ℕ, R2 ^ k) * R2
  have hReqS : R = S := by
    let P := ymK0PosSymOp Nc g fabc
    let P1 := ymK0ShiftPosSymOp Nc g fabc 1 zero_le_one
    have hdense := ymK0Shift_shiftRange_dense Nc g fabc 0 le_rfl
    refine clm_ext_on hdense (fun y hy => ?_)
    rcases hy with ⟨x, rfl⟩
    have hx_eq : (x : L2d (3 * Nc)) + (ymK0ShiftPosSymOp Nc g fabc 0 le_rfl).op x =
        (x : L2d (3 * Nc)) + P.op x := by
      simp [P, ymK0ShiftPosSymOp, ymK0PosSymOp]
    change R ((x : L2d (3 * Nc)) + (ymK0ShiftPosSymOp Nc g fabc 0 le_rfl).op x) =
      S ((x : L2d (3 * Nc)) + (ymK0ShiftPosSymOp Nc g fabc 0 le_rfl).op x)
    rw [hx_eq, friedrichsResolvent_shift P x]
    have h1 : R2 ((x : L2d (3 * Nc)) + P.op x) =
        ((1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) - R2) (x : L2d (3 * Nc)) := by
      have hsplit : (x : L2d (3 * Nc)) + P.op x =
          ((x : L2d (3 * Nc)) + P1.op x) - (x : L2d (3 * Nc)) := by
        simp [P, P1, ymK0ShiftPosSymOp, ymK0PosSymOp]; abel
      rw [hsplit, map_sub, friedrichsResolvent_shift P1 x]
      rfl
    have hinv := op_tsum_pow_mul_one_sub R2 hR2norm
    change (x : L2d (3 * Nc)) = ((∑' k : ℕ, R2 ^ k) * R2) ((x : L2d (3 * Nc)) + P.op x)
    rw [ContinuousLinearMap.mul_apply, h1]
    exact (congrArg (fun T : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => T (x : L2d (3 * Nc))) hinv).symm
  have hinv : (1 - R2) * (∑' k : ℕ, R2 ^ k) = 1 := op_one_sub_mul_tsum_pow R2 hR2norm
  rw [hReqS]
  have hmul : (1 - R2) * S = R2 := by
    change (1 - R2) * ((∑' k : ℕ, R2 ^ k) * R2) = R2
    rw [← mul_assoc, hinv, one_mul]
  exact congrArg (fun T : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => T f) hmul

theorem ymK0_resolvent_sub_R2_nonneg (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {f : L2d (3 * Nc)} (hf : L2Nonnegative f) :
    L2Nonnegative (friedrichsResolvent (ymK0PosSymOp Nc g fabc) f -
      friedrichsResolvent (ymK0ShiftPosSymOp Nc g fabc 1 zero_le_one)
        (friedrichsResolvent (ymK0PosSymOp Nc g fabc) f)) := by
  rw [ymK0_resolvent_sub_R2_eq Nc g fabc f]
  exact ymK0Shift_friedrichsResolvent_positivityPreserving Nc g fabc 1 zero_le_one hf

/-! ## 3. Support commutation + 1D `H¹`-slice connectedness → `Y14` positivity improving -/

private lemma memLp_indicator_one {d : ℕ} {S : Set (Vd d)} (hS : MeasurableSet S) :
    MemLp (Set.indicator S (fun _ : Vd d => (1 : ℂ))) ⊤ volume := by
  refine memLp_top_of_bound (aestronglyMeasurable_const.indicator hS) 1 ?_
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx]

private lemma multOp_indicator_isSelfAdjoint {d : ℕ} {S : Set (Vd d)} (hS : MeasurableSet S) :
    IsSelfAdjoint (multOp (Set.indicator S (fun _ : Vd d => (1 : ℂ)))
      (memLp_indicator_one hS)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) u,
    multOp_coeFn _ (memLp_indicator_one hS) v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ S <;> simp [hx, RCLike.inner_apply]

set_option maxHeartbeats 600000 in
-- Truncation-by-`k u` dominated convergence over `L2d d` needs extra elaboration heartbeats.
/-- If a self-adjoint positivity-preserving operator `R₂` satisfies `0 ≤ u` and `R₂ u ≤ u`,
then multiplication by the indicator of `S = {x | 0 < (u x).re}` commutes with `R₂`. -/
private theorem support_comm_of_positivityPreserving {d : ℕ}
    (R2 : L2d d →L[ℂ] L2d d) (hsa : IsSelfAdjoint R2)
    (hpos : ∀ {v : L2d d}, L2Nonnegative v → L2Nonnegative (R2 v))
    {u : L2d d} (hu : L2Nonnegative u) (huR : L2Nonnegative (u - R2 u))
    {S : Set (Vd d)} (hS : MeasurableSet S)
    (hSeq : ∀ᵐ x ∂volume, x ∈ S ↔ 0 < (u x).re) :
    (multOp (Set.indicator S (fun _ : Vd d => (1 : ℂ))) (memLp_indicator_one hS)).comp R2 =
      R2.comp (multOp (Set.indicator S (fun _ : Vd d => (1 : ℂ))) (memLp_indicator_one hS)) := by
  let MS := multOp (Set.indicator S (fun _ : Vd d => (1 : ℂ))) (memLp_indicator_one hS)
  have hMS_sa : IsSelfAdjoint MS := multOp_indicator_isSelfAdjoint hS
  have hMS_idem : MS.comp MS = MS := by
    refine ContinuousLinearMap.ext fun w => Lp.ext ?_
    filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) (MS w),
      multOp_coeFn _ (memLp_indicator_one hS) w] with x h1 h2
    change (MS (MS w) : Vd d → ℂ) x = (MS w : Vd d → ℂ) x
    rw [h1, h2]
    by_cases hx : x ∈ S <;> simp [hx]
  have hinv_nonneg : ∀ {v : L2d d}, L2Nonnegative v → MS v = v → MS (R2 v) = R2 v := by
    intro v hv hMSv
    have hvk_mem : ∀ k : ℕ,
        MemLp (fun x : Vd d => ((min (v x).re ((k : ℝ) * (u x).re) : ℝ) : ℂ)) 2 volume := by
      intro k
      refine (Lp.memLp v).norm.mono' ?_ ?_
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (continuous_min.comp_aestronglyMeasurable
            ((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).prodMk
              ((continuous_const.mul continuous_id).comp_aestronglyMeasurable
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))))))
      · filter_upwards [hv, hu] with x hvx hux
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_min hvx.2 (mul_nonneg (Nat.cast_nonneg k) hux.2))]
        exact (min_le_left _ _).trans (Complex.re_le_norm _)
    let vseq : ℕ → L2d d := fun k => (hvk_mem k).toLp _
    have hvk_fix : ∀ k : ℕ, MS (R2 (vseq k)) = R2 (vseq k) := by
      intro k
      have hdiff_nn : L2Nonnegative (((k : ℝ) : ℂ) • u - vseq k) := by
        filter_upwards [Lp.coeFn_sub (((k : ℝ) : ℂ) • u) (vseq k),
          Lp.coeFn_smul ((k : ℝ) : ℂ) u, (hvk_mem k).coeFn_toLp, hu] with x hs hsm hvk hux
        rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hvk]
        simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, hux.1, mul_zero, zero_mul, add_zero, sub_zero]
        exact ⟨trivial, sub_nonneg.mpr (min_le_right _ _)⟩
      have hRdiff_nn := hpos hdiff_nn
      have hRvk_le : L2Nonnegative (((k : ℝ) : ℂ) • u - R2 (vseq k)) := by
        have hkuR : L2Nonnegative (((k : ℝ) : ℂ) • (u - R2 u)) :=
          l2Nonnegative_smul_of_nonneg (Nat.cast_nonneg k) huR
        have hadd := l2Nonnegative_add hkuR hRdiff_nn
        have heq : ((k : ℝ) : ℂ) • (u - R2 u) + R2 (((k : ℝ) : ℂ) • u - vseq k) =
            ((k : ℝ) : ℂ) • u - R2 (vseq k) := by
          rw [smul_sub, map_sub, map_smul]; abel
        rwa [heq] at hadd
      have hRvk_nn : L2Nonnegative (R2 (vseq k)) := by
        refine hpos ?_
        filter_upwards [(hvk_mem k).coeFn_toLp, hv, hu] with x hvk hvx hux
        rw [hvk]
        exact ⟨by simp, le_min hvx.2 (mul_nonneg (Nat.cast_nonneg k) hux.2)⟩
      refine Lp.ext ?_
      filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) (R2 (vseq k)),
        Lp.coeFn_sub (((k : ℝ) : ℂ) • u) (R2 (vseq k)),
        Lp.coeFn_smul ((k : ℝ) : ℂ) u, hRvk_le, hRvk_nn, hu, hSeq]
        with x hms hs hsm hle hnn hux hSx
      rw [hms]
      by_cases hx : x ∈ S
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
        have hu0 : (u x).re = 0 := by
          have : ¬ 0 < (u x).re := fun h => hx (hSx.mpr h)
          linarith [hux.2]
        have hle0 : (R2 (vseq k) x).re ≤ 0 := by
          have hre := hle.2
          rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul,
            Complex.sub_re, Complex.mul_re] at hre
          simp only [Complex.ofReal_re, Complex.ofReal_im, hu0, mul_zero, zero_mul, sub_zero] at hre
          linarith
        exact (Complex.ext (le_antisymm hle0 hnn.2) hnn.1).symm
    have hvtend : Tendsto vseq atTop (𝓝 v) := by
      have hsq : Tendsto (fun k : ℕ => ‖vseq k - v‖ ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ k : ℕ, ‖vseq k - v‖ ^ 2 =
            ∫ x : Vd d, ((v x).re - min (v x).re ((k : ℝ) * (u x).re)) ^ 2 := by
          intro k
          have h := re_inner_self (vseq k - v)
          rw [← h, L2.inner_def]
          change Complex.reCLM (∫ a : Vd d, inner ℂ ((vseq k - v) a) ((vseq k - v) a)) = _
          rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (vseq k) v, (hvk_mem k).coeFn_toLp, hv] with x hs hvk hvx
          rw [Complex.reCLM_apply, hs, Pi.sub_apply, hvk, RCLike.inner_apply, Complex.mul_re]
          simp [hvx.1, pow_two]
          ring
        simp_rw [hrew]
        have htd := tendsto_integral_of_dominated_convergence
          (F := fun (k : ℕ) (x : Vd d) => ((v x).re - min (v x).re ((k : ℝ) * (u x).re)) ^ 2)
          (f := fun _ => (0 : ℝ))
          (fun x : Vd d => ‖(v : Vd d → ℂ) x‖ ^ 2)
          (fun k => ((Complex.continuous_re.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable v)).sub
            (continuous_min.comp_aestronglyMeasurable
              ((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).prodMk
                ((continuous_const.mul continuous_id).comp_aestronglyMeasurable
                  (Complex.continuous_re.comp_aestronglyMeasurable
                    (Lp.aestronglyMeasurable u)))))).pow 2)
          ((Lp.memLp v).integrable_norm_pow (by norm_num))
          (fun k => ?_)
          (?_)
        · simpa only [integral_zero] using htd
        · filter_upwards [hv, hu] with x hvx hux
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h0 : 0 ≤ (v x).re - min (v x).re ((k : ℝ) * (u x).re) :=
            sub_nonneg.mpr (min_le_left _ _)
          have hle : (v x).re - min (v x).re ((k : ℝ) * (u x).re) ≤ ‖v x‖ := by
            have hm : 0 ≤ min (v x).re ((k : ℝ) * (u x).re) :=
              le_min hvx.2 (mul_nonneg (Nat.cast_nonneg k) hux.2)
            exact (by linarith : _ ≤ (v x).re).trans (Complex.re_le_norm _)
          exact pow_le_pow_left₀ h0 hle 2
        · have hmsv : (MS v : Vd d → ℂ) =ᵐ[volume] (v : Vd d → ℂ) := by rw [hMSv]
          filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) v, hmsv, hv, hu, hSeq]
            with x hms hmv hvx hux hSx
          by_cases hx : x ∈ S
          · have hupos : 0 < (u x).re := hSx.mp hx
            obtain ⟨k0, hk0⟩ := exists_nat_ge ((v x).re / (u x).re)
            refine tendsto_atTop_of_eventually_const (i₀ := k0) fun k hk => ?_
            have hle : (v x).re ≤ (k : ℝ) * (u x).re :=
              (div_le_iff₀ hupos).mp (hk0.trans (Nat.cast_le.mpr hk))
            rw [min_eq_left hle, sub_self, zero_pow (by norm_num)]
          · have hv0 : v x = 0 :=
              hmv.symm.trans (by rw [hms, Set.indicator_of_notMem hx, zero_mul])
            refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ => ?_
            have hvr : (v x).re = 0 := by simp [hv0]
            rw [hvr, min_eq_left (mul_nonneg (Nat.cast_nonneg k) hux.2), sub_self,
              zero_pow (by norm_num)]
      have hnorm : Tendsto (fun k : ℕ => ‖vseq k - v‖) atTop (𝓝 0) := by
        have h : Tendsto (fun k : ℕ => Real.sqrt (‖vseq k - v‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
    have h1 : Tendsto (fun k : ℕ => MS (R2 (vseq k))) atTop (𝓝 (MS (R2 v))) :=
      (MS.comp R2).continuous.tendsto v |>.comp hvtend
    have h2 : Tendsto (fun k : ℕ => R2 (vseq k)) atTop (𝓝 (R2 v)) :=
      R2.continuous.tendsto v |>.comp hvtend
    exact tendsto_nhds_unique h1 (by simpa [hvk_fix] using h2)
  have hMS_pos : ∀ {w : L2d d}, MS w = w → MS (l2PosReal w) = l2PosReal w ∧
      MS (l2NegReal w) = l2NegReal w := by
    intro w hw
    have hmsw : (MS w : Vd d → ℂ) =ᵐ[volume] (w : Vd d → ℂ) := by rw [hw]
    constructor
    · refine Lp.ext ?_
      filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) (l2PosReal w),
        multOp_coeFn _ (memLp_indicator_one hS) w, hmsw,
        show (l2PosReal w : Vd d → ℂ) =ᵐ[volume] fun x => ((max (w x).re 0 : ℝ) : ℂ) from
          MemLp.coeFn_toLp _] with x h1 h2 hmw hp
      rw [h1, hp]
      by_cases hx : x ∈ S
      · simp [hx]
      · have hw0 : w x = 0 := hmw.symm.trans (by rw [h2, Set.indicator_of_notMem hx, zero_mul])
        rw [Set.indicator_of_notMem hx, zero_mul, hw0]; simp
    · refine Lp.ext ?_
      filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) (l2NegReal w),
        multOp_coeFn _ (memLp_indicator_one hS) w, hmsw,
        show (l2NegReal w : Vd d → ℂ) =ᵐ[volume] fun x => ((max (-(w x).re) 0 : ℝ) : ℂ) from
          MemLp.coeFn_toLp _] with x h1 h2 hmw hn
      rw [h1, hn]
      by_cases hx : x ∈ S
      · simp [hx]
      · have hw0 : w x = 0 := hmw.symm.trans (by rw [h2, Set.indicator_of_notMem hx, zero_mul])
        rw [Set.indicator_of_notMem hx, zero_mul, hw0]; simp
  have hMS_star : ∀ {w : L2d d}, MS w = w → MS (star w) = star w := by
    intro w hw
    have hmsw : (MS w : Vd d → ℂ) =ᵐ[volume] (w : Vd d → ℂ) := by rw [hw]
    refine Lp.ext ?_
    filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) (star w),
      multOp_coeFn _ (memLp_indicator_one hS) w, hmsw, coeFn_star_l2 w] with x h1 h2 hmw hs
    rw [h1, hs]
    by_cases hx : x ∈ S
    · simp [hx]
    · have hw0 : w x = 0 := hmw.symm.trans (by rw [h2, Set.indicator_of_notMem hx, zero_mul])
      rw [Set.indicator_of_notMem hx, zero_mul, hw0]; simp
  have hinv_all : ∀ w : L2d d, MS (R2 (MS w)) = R2 (MS w) := by
    intro w
    set z := MS w
    have hMSz : MS z = z := by
      change (MS.comp MS) w = MS w
      rw [hMS_idem]
    have hre_fix : MS (l2RealPart z) = l2RealPart z := by
      simp only [l2RealPart, map_smul, map_add, hMSz, hMS_star hMSz]
    have him_fix : MS (l2ImagPart z) = l2ImagPart z := by
      simp only [l2ImagPart, map_smul, map_sub, hMSz, hMS_star hMSz]
    have hreal_inv : ∀ r : L2d d, L2Real r → MS r = r → MS (R2 r) = R2 r := by
      intro r hrr hMSr
      rw [l2Real_eq_posReal_sub_negReal hrr, map_sub, map_sub,
        hinv_nonneg (l2PosReal_nonnegative r) (hMS_pos hMSr).1,
        hinv_nonneg (l2NegReal_nonnegative r) (hMS_pos hMSr).2]
    rw [eq_l2RealPart_add_smul_l2ImagPart z, map_add, map_smul, map_add, map_smul,
      hreal_inv _ (l2RealPart_real z) hre_fix, hreal_inv _ (l2ImagPart_real z) him_fix]
  refine ContinuousLinearMap.ext fun y => ?_
  refine ext_inner_left ℂ fun z => ?_
  change inner ℂ z (MS (R2 y)) = inner ℂ z (R2 (MS y))
  have hsymM : ∀ a b : L2d d, inner ℂ (MS a) b = inner ℂ a (MS b) := fun a b => by
    simpa using hMS_sa.isSymmetric a b
  have hsymR : ∀ a b : L2d d, inner ℂ (R2 a) b = inner ℂ a (R2 b) := fun a b => by
    simpa using hsa.isSymmetric a b
  calc inner ℂ z (MS (R2 y))
      = inner ℂ (MS z) (R2 y) := (hsymM z (R2 y)).symm
    _ = inner ℂ (R2 (MS z)) y := (hsymR (MS z) y).symm
    _ = inner ℂ (MS (R2 (MS z))) y := by rw [hinv_all z]
    _ = inner ℂ (R2 (MS z)) (MS y) := hsymM (R2 (MS z)) y
    _ = inner ℂ (MS z) (R2 (MS y)) := hsymR (MS z) (MS y)
    _ = inner ℂ z (MS (R2 (MS y))) := hsymM z (R2 (MS y))
    _ = inner ℂ z (R2 (MS y)) := by rw [hinv_all y]

/-- **1D `H¹`-slice connectedness lemma:** if `1_S · exp(-‖x‖²/4)` is approximated in `L²`
by Gauss polynomials whose coordinate derivatives `coreD j` also converge in `L²`, then
either `volume S = 0` or `volume Sᶜ = 0`. -/
private theorem h1_indicator_gauss_measure_zero_or_compl_zero {d : ℕ}
    {S : Set (Vd d)} (hS : MeasurableSet S)
    (p : ℕ → MvPolynomial (Fin d) ℂ) (w : Fin d → L2d d)
    (hp : Tendsto (fun n => pgLp (p n)) atTop
      (𝓝 (multOp (Set.indicator S (fun _ : Vd d => (1 : ℂ))) (memLp_indicator_one hS)
        (pgLp (1 : MvPolynomial (Fin d) ℂ)))))
    (hd : ∀ j : Fin d, Tendsto (fun n => pgLp (coreD j (p n))) atTop (𝓝 (w j))) :
    volume S = 0 ∨ volume Sᶜ = 0 := by
  cases d with
  | zero =>
    by_cases h0 : volume S = 0
    · exact Or.inl h0
    · right
      have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he => h0 (by simp [he])
      obtain ⟨x0, hx0⟩ := hne
      have huniv : S = Set.univ := Set.eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x x0]; exact hx0
      simp [huniv]
  | succ m =>
    let fS : L2d (m + 1) :=
      multOp (Set.indicator S (fun _ : Vd (m + 1) => (1 : ℂ))) (memLp_indicator_one hS)
        (pgLp (1 : MvPolynomial (Fin (m + 1)) ℂ))
    have htrans_coord : ∀ (j : Fin (m + 1)) (h : ℝ),
        ∀ᵐ x : Vd (m + 1) ∂volume, (x + h • kinDir (m + 1) j ∈ S) ↔ (x ∈ S) := by
      intro j h
      -- Extract fast subsequence with ‖pgLp (p (ns k)) - fS‖ < (1/2)^k and same for coreD j
      have hex : ∀ k : ℕ, ∃ n : ℕ,
          ‖pgLp (p n) - fS‖ < (1 / 2 : ℝ) ^ k ∧
          ‖pgLp (coreD j (p n)) - w j‖ < (1 / 2 : ℝ) ^ k := by
        intro k
        have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hp).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k))
        have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (hd j)).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k))
        exact (h1.and h2).exists
      choose ns hns1 hns2 using hex
      let e := ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm).trans
        (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
      have hmp : MeasurePreserving e
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
          (volume : Measure (Vd (m + 1))) :=
        (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
          (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
      let fSm : Vd (m + 1) → ℂ := fun x =>
        Set.indicator S (fun _ : Vd (m + 1) => (1 : ℂ)) x * ((gaussD x : ℝ) : ℂ)
      let wjm : Vd (m + 1) → ℂ := (Lp.aestronglyMeasurable (w j)).mk (w j)
      have hfS_coe : (fS : Vd (m + 1) → ℂ) =ᵐ[volume] fSm := by
        filter_upwards [multOp_coeFn _ (memLp_indicator_one hS) (pgLp 1), pgLp_coeFn 1]
          with x hm h1
        rw [hm, h1]
        simp [fSm, pgFun]
      have hwj_coe : (w j : Vd (m + 1) → ℂ) =ᵐ[volume] wjm :=
        (Lp.aestronglyMeasurable (w j)).ae_eq_mk
      have hfSm_meas : Measurable fSm :=
        (measurable_const.indicator hS).mul
          (Complex.continuous_ofReal.measurable.comp (contDiff_gaussD (m + 1)).continuous.measurable)
      have hwjm_meas : Measurable wjm :=
        (Lp.aestronglyMeasurable (w j)).stronglyMeasurable_mk.measurable
      have hnorm_L2_eq : ∀ u : L2d (m + 1),
          ∫⁻ x : Vd (m + 1), ‖(u : Vd (m + 1) → ℂ) x‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (‖u‖ ^ 2) := fun u => by
        have h := re_inner_self u
        rw [← h, L2.inner_def]
        change ∫⁻ x : Vd (m + 1), ‖(u : Vd (m + 1) → ℂ) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (Complex.reCLM (∫ a : Vd (m + 1), inner ℂ (u a) (u a)))
        rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
        rw [ofReal_integral_eq_lintegral_ofReal
          (Complex.reCLM.integrable_comp (L2.integrable_inner u u))]
        · refine lintegral_congr fun x => ?_
          rw [ENNReal.rpow_two, pow_two, ← ofReal_norm_eq_enorm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1
          simp [Complex.reCLM_apply, Complex.mul_re, pow_two]
        · refine Filter.Eventually.of_forall fun x => ?_
          change 0 ≤ (inner ℂ (u x) (u x)).re
          rw [re_inner_self]
          exact sq_nonneg _
      have hsum_f : ∫⁻ x' : Fin m → ℝ,
          ∑' k : ℕ, ∫⁻ t : ℝ, ‖pgFun (p (ns k)) (e (t, x')) - fSm (e (t, x'))‖ₑ ^ (2 : ℝ)
          < ⊤ := by
        rw [lintegral_tsum]
        · have hterm : ∀ k : ℕ,
              ∫⁻ x' : Fin m → ℝ, ∫⁻ t : ℝ,
                ‖pgFun (p (ns k)) (e (t, x')) - fSm (e (t, x'))‖ₑ ^ (2 : ℝ)
              ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) := by
            intro k
            have hmp_m : Measurable (fun q : ℝ × (Fin m → ℝ) =>
                ‖pgFun (p (ns k)) (e q) - fSm (e q)‖ₑ ^ (2 : ℝ)) :=
              ((((contDiff_pgFun (p (ns k))).continuous.measurable.comp e.measurable).sub
                (hfSm_meas.comp e.measurable)).enorm).pow_const (2 : ℝ)
            rw [← lintegral_prod_symm _ hmp_m.aemeasurable]
            have heq_m := hmp.lintegral_comp_emb e.measurableEmbedding
              (fun x : Vd (m + 1) => ‖pgFun (p (ns k)) x - fSm x‖ₑ ^ (2 : ℝ))
            rw [heq_m]
            have hae : (fun x : Vd (m + 1) => ‖pgFun (p (ns k)) x - fSm x‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
                fun x : Vd (m + 1) =>
                  ‖((pgLp (p (ns k)) - fS : L2d (m + 1)) : Vd (m + 1) → ℂ) x‖ₑ ^ (2 : ℝ) := by
              filter_upwards [pgLp_coeFn (p (ns k)), Lp.coeFn_sub (pgLp (p (ns k))) fS, hfS_coe]
                with x hpx hsub hfc
              rw [hsub, Pi.sub_apply, hpx, hfc]
            rw [lintegral_congr_ae hae, hnorm_L2_eq]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hns1 k).le 2)
          calc ∑' k : ℕ, ∫⁻ x' : Fin m → ℝ, ∫⁻ t : ℝ,
                ‖pgFun (p (ns k)) (e (t, x')) - fSm (e (t, x'))‖ₑ ^ (2 : ℝ)
              ≤ ∑' k : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) := ENNReal.tsum_le_tsum hterm
            _ < ⊤ := by
                have hgeom : Summable (fun k : ℕ => ((1 / 4 : ℝ) ^ k)) :=
                  summable_geometric_of_lt_one (by norm_num) (by norm_num)
                have heq : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := fun k => by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                simp_rw [heq]
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
                exact ENNReal.ofReal_lt_top
        · intro k
          have hm : Measurable (fun q : ℝ × (Fin m → ℝ) =>
              ‖pgFun (p (ns k)) (e q) - fSm (e q)‖ₑ ^ (2 : ℝ)) :=
            ((((contDiff_pgFun (p (ns k))).continuous.measurable.comp e.measurable).sub
              (hfSm_meas.comp e.measurable)).enorm).pow_const (2 : ℝ)
          exact hm.lintegral_prod_left'.aemeasurable
      have hsum_d : ∫⁻ x' : Fin m → ℝ,
          ∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
            ∫⁻ t : ℝ, ‖pgFun (coreD j (p (ns k))) (e (t, x')) - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)
          < ⊤ := by
        rw [lintegral_tsum]
        · have hterm : ∀ k : ℕ,
              ∫⁻ x' : Fin m → ℝ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
                ∫⁻ t : ℝ, ‖pgFun (coreD j (p (ns k))) (e (t, x')) - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)
              ≤ ENNReal.ofReal ((3 / 8 : ℝ) ^ k) := by
            intro k
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hmp_m : Measurable (fun q : ℝ × (Fin m → ℝ) =>
                ‖pgFun (coreD j (p (ns k))) (e q) - wjm (e q)‖ₑ ^ (2 : ℝ)) :=
              ((((contDiff_pgFun (coreD j (p (ns k)))).continuous.measurable.comp e.measurable).sub
                (hwjm_meas.comp e.measurable)).enorm).pow_const (2 : ℝ)
            rw [← lintegral_prod_symm _ hmp_m.aemeasurable]
            have heq_m := hmp.lintegral_comp_emb e.measurableEmbedding
              (fun x : Vd (m + 1) => ‖pgFun (coreD j (p (ns k))) x - wjm x‖ₑ ^ (2 : ℝ))
            rw [heq_m]
            have hae : (fun x : Vd (m + 1) =>
                ‖pgFun (coreD j (p (ns k))) x - wjm x‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
                fun x : Vd (m + 1) =>
                  ‖((pgLp (coreD j (p (ns k))) - w j : L2d (m + 1)) : Vd (m + 1) → ℂ) x‖ₑ ^ (2 : ℝ) := by
              filter_upwards [pgLp_coeFn (coreD j (p (ns k))),
                Lp.coeFn_sub (pgLp (coreD j (p (ns k)))) (w j), hwj_coe]
                with x hpx hsub hwc
              rw [hsub, Pi.sub_apply, hpx, hwc]
            rw [lintegral_congr_ae hae, hnorm_L2_eq]
            calc ENNReal.ofReal ((3 / 2 : ℝ) ^ k) * ENNReal.ofReal (‖pgLp (coreD j (p (ns k))) - w j‖ ^ 2)
                ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k) * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) :=
                  mul_le_mul_right
                    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hns2 k).le 2)) _
              _ = ENNReal.ofReal ((3 / 8 : ℝ) ^ k) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
                  norm_num
          calc ∑' k : ℕ, ∫⁻ x' : Fin m → ℝ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
                ∫⁻ t : ℝ, ‖pgFun (coreD j (p (ns k))) (e (t, x')) - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)
              ≤ ∑' k : ℕ, ENNReal.ofReal ((3 / 8 : ℝ) ^ k) := ENNReal.tsum_le_tsum hterm
            _ < ⊤ := by
                have hgeom : Summable (fun k : ℕ => ((3 / 8 : ℝ) ^ k)) :=
                  summable_geometric_of_lt_one (by norm_num) (by norm_num)
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
                exact ENNReal.ofReal_lt_top
        · intro k
          have hm : Measurable (fun q : ℝ × (Fin m → ℝ) =>
              ‖pgFun (coreD j (p (ns k))) (e q) - wjm (e q)‖ₑ ^ (2 : ℝ)) :=
            ((((contDiff_pgFun (coreD j (p (ns k)))).continuous.measurable.comp e.measurable).sub
              (hwjm_meas.comp e.measurable)).enorm).pow_const (2 : ℝ)
          exact (measurable_const.mul hm.lintegral_prod_left').aemeasurable
      have hgood_f : ∀ᵐ x' : Fin m → ℝ ∂volume,
          ∑' k : ℕ, ∫⁻ t : ℝ,
            ‖pgFun (p (ns k)) (e (t, x')) - fSm (e (t, x'))‖ₑ ^ (2 : ℝ) < ⊤ :=
        ae_lt_top' (by
          refine AEMeasurable.ennreal_tsum fun k => ?_
          have hm : Measurable (fun q : ℝ × (Fin m → ℝ) =>
              ‖pgFun (p (ns k)) (e q) - fSm (e q)‖ₑ ^ (2 : ℝ)) :=
            ((((contDiff_pgFun (p (ns k))).continuous.measurable.comp e.measurable).sub
              (hfSm_meas.comp e.measurable)).enorm).pow_const (2 : ℝ)
          exact hm.lintegral_prod_left'.aemeasurable) hsum_f.ne
      have hgood_d : ∀ᵐ x' : Fin m → ℝ ∂volume,
          ∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
            ∫⁻ t : ℝ, ‖pgFun (coreD j (p (ns k))) (e (t, x')) - wjm (e (t, x'))‖ₑ ^ (2 : ℝ) < ⊤ :=
        ae_lt_top' (by
          refine AEMeasurable.ennreal_tsum fun k => ?_
          have hm : Measurable (fun q : ℝ × (Fin m → ℝ) =>
              ‖pgFun (coreD j (p (ns k))) (e q) - wjm (e q)‖ₑ ^ (2 : ℝ)) :=
            ((((contDiff_pgFun (coreD j (p (ns k)))).continuous.measurable.comp e.measurable).sub
              (hwjm_meas.comp e.measurable)).enorm).pow_const (2 : ℝ)
          exact (measurable_const.mul hm.lintegral_prod_left').aemeasurable) hsum_d.ne
      -- On every good slice x', the 1D limit is continuous and 1_S is constant along the line
      have hgood_slice : ∀ᵐ x' : Fin m → ℝ ∂volume,
          (∀ᵐ t : ℝ ∂volume, (e (t + h, x') ∈ S) ↔ (e (t, x') ∈ S)) := by
        filter_upwards [hgood_f, hgood_d] with x' hf' hd'
        let hk : ℕ → ℝ → ℂ := fun k t => pgFun (p (ns k)) (e (t, x'))
        let hk' : ℕ → ℝ → ℂ := fun k t => pgFun (coreD j (p (ns k))) (e (t, x'))
        have he_eq : ∀ s : ℝ, e (s, x') = coordLine (e (0, x')) j s := by
          intro s; ext i
          change j.insertNth (α := fun _ => ℝ) s x' i =
            Function.update (j.insertNth (α := fun _ => ℝ) 0 x') j s i
          by_cases hi : i = j
          · subst hi; simp
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [Function.update_of_ne (Fin.succAbove_ne j r),
              Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        have hcont_e : Continuous (fun s : ℝ => e (s, x')) := by
          have hcomp : (fun s : ℝ => e (s, x')) = coordLine (e (0, x')) j := funext he_eq
          rw [hcomp]
          have hcl : Continuous (fun s : ℝ => Function.update (e (0, x') : Fin (m + 1) → ℝ) j s) :=
            continuous_pi fun i => by
              by_cases hi : i = j
              · subst hi; simpa [Function.update_self] using continuous_id
              · simpa [Function.update_of_ne hi] using continuous_const
          exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp hcl
        have hderiv_hk : ∀ (k : ℕ) (t : ℝ), HasDerivAt (hk k) (hk' k t) t := fun k t => by
          have hbase := hasDerivAt_pgFun_coord (p (ns k)) j (e (0, x')) t
          have hfeq : (fun r : ℝ => pgFun (p (ns k)) (coordLine (e (0, x')) j r)) = hk k :=
            funext fun r => congrArg (pgFun (p (ns k))) (he_eq r).symm
          have hveq : pgFun (coreD j (p (ns k))) (coordLine (e (0, x')) j t) = hk' k t :=
            congrArg (pgFun (coreD j (p (ns k)))) (he_eq t).symm
          rwa [hfeq, hveq] at hbase
        -- Almost-everywhere convergence of hk k t to fSm (e (t, x'))
        have hae_conv : ∀ᵐ t : ℝ ∂volume,
            Tendsto (fun k => hk k t) atTop (𝓝 (fSm (e (t, x')))) := by
          have hswap : ∫⁻ t : ℝ, ∑' k : ℕ, ‖hk k t - fSm (e (t, x'))‖ₑ ^ (2 : ℝ) < ⊤ := by
            rw [lintegral_tsum]
            · exact hf'
            · intro k
              exact (((((contDiff_pgFun (p (ns k))).continuous.measurable.comp
                (e.measurable.comp (measurable_id.prodMk measurable_const))).sub
                (hfSm_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const)))).enorm).pow_const
                (2 : ℝ)).aemeasurable
          have hlt := ae_lt_top' (AEMeasurable.ennreal_tsum fun k =>
            (((((contDiff_pgFun (p (ns k))).continuous.measurable.comp
              (e.measurable.comp (measurable_id.prodMk measurable_const))).sub
              (hfSm_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const)))).enorm).pow_const
              (2 : ℝ)).aemeasurable) hswap.ne
          filter_upwards [hlt] with t ht
          have hsumm : Summable (fun k : ℕ => ‖hk k t - fSm (e (t, x'))‖ ^ 2) := by
            have hs := ENNReal.summable_toReal ht.ne
            refine hs.congr fun k => ?_
            rw [ENNReal.rpow_two, pow_two, ← ofReal_norm_eq_enorm,
              ← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)]
            dsimp only [Function.comp_def, id_eq, hk]
            rw [pow_two]
          have hzero_sq : Tendsto (fun k : ℕ => ‖hk k t - fSm (e (t, x'))‖ ^ 2) atTop (𝓝 0) :=
            hsumm.tendsto_atTop_zero
          have hzero : Tendsto (fun k : ℕ => ‖hk k t - fSm (e (t, x'))‖) atTop (𝓝 0) := by
            have h : Tendsto (fun k : ℕ => Real.sqrt (‖hk k t - fSm (e (t, x'))‖ ^ 2))
                atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hzero_sq
            simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
          exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero
        obtain ⟨a0, ha0⟩ := hae_conv.exists
        -- Weighted L² bound yields summable L² errors ek k for the derivatives
        let ek : ℕ → ℝ := fun k =>
          Real.sqrt (∫⁻ t : ℝ, ‖hk' k t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)).toReal
        have hek_fin : ∀ k : ℕ,
            ∫⁻ t : ℝ, ‖hk' k t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ) < ⊤ := fun k => by
          have hle := ENNReal.le_tsum k (f := fun n : ℕ =>
            ENNReal.ofReal ((3 / 2 : ℝ) ^ n) *
              ∫⁻ t : ℝ, ‖hk' n t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ))
          have hlt := lt_of_le_of_lt hle hd'
          by_contra htop
          push_neg at htop
          rw [top_le_iff.mp htop, ENNReal.mul_top
            (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
          exact lt_irrefl ⊤ hlt
        have hek_summ : Summable ek := by
          set C : ℝ := (∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
            ∫⁻ t : ℝ, ‖hk' k t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)).toReal
          refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _)
            (fun k => ?_)
            ((summable_geometric_of_lt_one (Real.sqrt_nonneg _)
              (by
                rw [Real.sqrt_lt' one_pos]; norm_num : Real.sqrt (2 / 3 : ℝ) < 1)).mul_left
              (Real.sqrt C))
          have hle := ENNReal.le_tsum k (f := fun n : ℕ =>
            ENNReal.ofReal ((3 / 2 : ℝ) ^ n) *
              ∫⁻ t : ℝ, ‖hk' n t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ))
          have htr := ENNReal.toReal_mono hd'.ne hle
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
          have hdiv : (∫⁻ t : ℝ, ‖hk' k t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)).toReal ≤
              C * (2 / 3 : ℝ) ^ k := by
            have hinv : ((3 / 2 : ℝ) ^ k)⁻¹ = (2 / 3 : ℝ) ^ k := by
              rw [← inv_pow]; norm_num
            have hmul := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ ((3 / 2 : ℝ) ^ k)⁻¹)
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, hinv, mul_comm] at hmul
            exact hmul
          calc ek k ≤ Real.sqrt (C * (2 / 3 : ℝ) ^ k) := Real.sqrt_le_sqrt hdiv
            _ = Real.sqrt C * Real.sqrt ((2 / 3 : ℝ) ^ k) := Real.sqrt_mul ENNReal.toReal_nonneg _
            _ = Real.sqrt C * (Real.sqrt (2 / 3 : ℝ)) ^ k := by
                have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
                rw [Real.sqrt_eq_rpow ((2 / 3 : ℝ) ^ k), Real.sqrt_eq_rpow (2 / 3 : ℝ),
                  ← Real.rpow_natCast (2 / 3 : ℝ) k,
                  ← Real.rpow_natCast ((2 / 3 : ℝ) ^ (1 / 2 : ℝ)) k,
                  ← Real.rpow_mul h23, ← Real.rpow_mul h23, mul_comm (k : ℝ)]
        -- 1D FTC + Cauchy–Schwarz bound on every interval [a0, b]
        have hftc_bound : ∀ (k l : ℕ) (b : ℝ),
            ‖hk k b - hk l b‖ ≤ ‖hk k a0 - hk l a0‖ + Real.sqrt |b - a0| * (ek k + ek l) := by
          intro k l b
          have hdiff_d : ∀ t : ℝ, HasDerivAt (fun s => hk k s - hk l s) (hk' k t - hk' l t) t :=
            fun t => (hderiv_hk k t).sub (hderiv_hk l t)
          have hcont_d : Continuous (fun t : ℝ => hk' k t - hk' l t) :=
            ((contDiff_pgFun (coreD j (p (ns k)))).continuous.comp hcont_e).sub
              ((contDiff_pgFun (coreD j (p (ns l)))).continuous.comp hcont_e)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hdiff_d t) (hcont_d.intervalIntegrable a0 b) (a := a0) (b := b)
          have heq : hk k b - hk l b =
              (hk k a0 - hk l a0) + ∫ t in a0..b, (hk' k t - hk' l t) := by
            rw [hftc]; abel
          have hcs_one : ∀ (n : ℕ) (c d : ℝ), c ≤ d →
              ∫⁻ t in Set.Ioc c d, ‖hk' n t - wjm (e (t, x'))‖ₑ
                ≤ ENNReal.ofReal (Real.sqrt (d - c) * ek n) := by
            intro n c d hcd
            have hm_n : AEMeasurable (fun t : ℝ => ‖hk' n t - wjm (e (t, x'))‖ₑ)
                (volume.restrict (Set.Ioc c d)) :=
              ((((contDiff_pgFun (coreD j (p (ns n)))).continuous.measurable.comp
                (e.measurable.comp (measurable_id.prodMk measurable_const))).sub
                (hwjm_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const)))).enorm).aemeasurable
            have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc c d))
              Real.HolderConjugate.two_two (aemeasurable_const (b := (1 : ℝ≥0∞))) hm_n
            have h1 : (∫⁻ _ : ℝ in Set.Ioc c d, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
                ENNReal.ofReal (Real.sqrt (d - c)) := by
              simp only [ENNReal.one_rpow, lintegral_one, Measure.restrict_apply_univ,
                Real.volume_Ioc, ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hcd)
                  (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_eq_rpow]
            have h2 : (∫⁻ t : ℝ in Set.Ioc c d, ‖hk' n t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) ≤ ENNReal.ofReal (ek n) := by
              have hmono := lintegral_mono_set (μ := volume)
                (f := fun t : ℝ => ‖hk' n t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ))
                (Set.subset_univ (Set.Ioc c d))
              simp only [Measure.restrict_univ] at hmono
              have hrew : (∫⁻ t : ℝ, ‖hk' n t - wjm (e (t, x'))‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
                  ENNReal.ofReal (ek n) := by
                dsimp only [ek]
                rw [Real.sqrt_eq_rpow,
                  ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
                  ENNReal.ofReal_toReal (hek_fin n).ne]
              exact (ENNReal.rpow_le_rpow hmono (by norm_num)).trans hrew.le
            simpa only [Pi.mul_apply, one_mul, ENNReal.ofReal_mul (Real.sqrt_nonneg _)] using
              hcs.trans (mul_le_mul h1.le h2 (zero_le _) (zero_le _))
          have hint_bd : ‖∫ t in a0..b, (hk' k t - hk' l t)‖ ≤
              Real.sqrt |b - a0| * (ek k + ek l) := by
            have hstep : ∀ c d : ℝ, c ≤ d →
                ‖∫ t in Set.Ioc c d, (hk' k t - hk' l t)‖ ≤
                  Real.sqrt (d - c) * (ek k + ek l) := by
              intro c d hcd
              have hle_e : ‖∫ t in Set.Ioc c d, (hk' k t - hk' l t)‖ₑ ≤
                  ENNReal.ofReal (Real.sqrt (d - c) * (ek k + ek l)) := by
                calc ‖∫ t in Set.Ioc c d, (hk' k t - hk' l t)‖ₑ
                    ≤ ∫⁻ t in Set.Ioc c d, ‖hk' k t - hk' l t‖ₑ :=
                      enorm_integral_le_lintegral_enorm _
                  _ ≤ ∫⁻ t in Set.Ioc c d,
                        (‖hk' k t - wjm (e (t, x'))‖ₑ + ‖hk' l t - wjm (e (t, x'))‖ₑ) := by
                      refine lintegral_mono fun t => ?_
                      have htri : hk' k t - hk' l t =
                          (hk' k t - wjm (e (t, x'))) - (hk' l t - wjm (e (t, x'))) := by ring
                      rw [htri]
                      exact enorm_sub_le
                  _ = (∫⁻ t in Set.Ioc c d, ‖hk' k t - wjm (e (t, x'))‖ₑ) +
                      (∫⁻ t in Set.Ioc c d, ‖hk' l t - wjm (e (t, x'))‖ₑ) := by
                      refine lintegral_add_left' ?_ _
                      exact ((((contDiff_pgFun (coreD j (p (ns k)))).continuous.measurable.comp
                        (e.measurable.comp (measurable_id.prodMk measurable_const))).sub
                        (hwjm_meas.comp
                          (e.measurable.comp (measurable_id.prodMk measurable_const)))).enorm).aemeasurable
                  _ ≤ ENNReal.ofReal (Real.sqrt (d - c) * ek k) +
                      ENNReal.ofReal (Real.sqrt (d - c) * ek l) :=
                      add_le_add (hcs_one k c d hcd) (hcs_one l c d hcd)
                  _ = ENNReal.ofReal (Real.sqrt (d - c) * (ek k + ek l)) := by
                      rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
              rw [← ofReal_norm_eq_enorm] at hle_e
              exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_e
            rcases le_total a0 b with hab | hba
            · rw [intervalIntegral.integral_of_le hab, abs_of_nonneg (sub_nonneg.mpr hab)]
              exact hstep a0 b hab
            · rw [intervalIntegral.integral_of_ge hba, norm_neg,
                abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
              exact hstep b a0 hba
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add le_rfl hint_bd)
        -- Uniform convergence on every compact interval [-L, L] gives continuous limit hlim
        have hcauchy_pt : ∀ b : ℝ, CauchySeq (fun k => hk k b) := by
          intro b
          rw [Metric.cauchySeq_iff]
          intro ε hε
          have h1 := Metric.cauchySeq_iff.mp ha0.cauchySeq (ε / 2) (by positivity)
          have h2 : Tendsto ek atTop (𝓝 0) := hek_summ.tendsto_atTop_zero
          have hε4 : (0 : ℝ) < ε / 4 := div_pos hε (by norm_num)
          have h3 : ∀ᶠ k in atTop, Real.sqrt |b - a0| * ek k < ε / 4 := by
            have ht := h2.const_mul (Real.sqrt |b - a0|)
            rw [mul_zero] at ht
            exact ht.eventually (gt_mem_nhds hε4)
          obtain ⟨N1, hN1⟩ := h1
          obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp h3
          refine ⟨max N1 N2, fun k hk' l hl' => ?_⟩
          rw [dist_eq_norm]
          have hA : ‖hk k a0 - hk l a0‖ < ε / 2 := by
            simpa [dist_eq_norm] using hN1 k (le_trans (le_max_left _ _) hk')
              l (le_trans (le_max_left _ _) hl')
          have hB := hN2 k (le_trans (le_max_right _ _) hk')
          have hC := hN2 l (le_trans (le_max_right _ _) hl')
          have hftc := hftc_bound k l b
          linarith
        choose hlim hhlim using fun b => cauchySeq_tendsto_of_complete (hcauchy_pt b)
        have hcont_hlim : Continuous hlim := by
          rw [continuous_iff_continuousAt]
          intro b0
          let L : ℝ := |b0| + 1
          have hball : Metric.ball b0 1 ⊆ {b : ℝ | |b - a0| ≤ L + |a0|} := by
            intro b hb
            rw [Metric.mem_ball, Real.dist_eq] at hb
            calc |b - a0| ≤ |b| + |a0| := abs_sub b a0
              _ ≤ (|b - b0| + |b0|) + |a0| := by
                  have := abs_add_le (b - b0) b0
                  simp only [sub_add_cancel] at this
                  linarith
              _ ≤ L + |a0| := by dsimp [L]; linarith
          have hunif : TendstoUniformlyOn hk hlim atTop (Metric.ball b0 1) := by
            rw [Metric.tendstoUniformlyOn_iff]
            intro ε hε
            have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hhlim a0)).eventually
              (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
            have hε2 : (0 : ℝ) < ε / 2 := div_pos hε (by norm_num)
            have h2 : ∀ᶠ k in atTop, Real.sqrt (L + |a0|) * ek k < ε / 2 := by
              have ht := (hek_summ.tendsto_atTop_zero).const_mul (Real.sqrt (L + |a0|))
              rw [mul_zero] at ht
              exact ht.eventually (gt_mem_nhds hε2)
            filter_upwards [h1, h2] with k hk1 hk2 b hb
            have hle_k : ‖hk k b - hlim b‖ ≤
                ‖hk k a0 - hlim a0‖ + Real.sqrt (L + |a0|) * ek k := by
              have hlim_rhs : Tendsto (fun l => ‖hk k a0 - hk l a0‖ +
                  Real.sqrt |b - a0| * (ek k + ek l)) atTop
                  (𝓝 (‖hk k a0 - hlim a0‖ + Real.sqrt |b - a0| * ek k)) := by
                have ha : Tendsto (fun l => ‖hk k a0 - hk l a0‖) atTop
                    (𝓝 ‖hk k a0 - hlim a0‖) :=
                  ((tendsto_const_nhds (x := hk k a0)).sub (hhlim a0)).norm
                have hb' : Tendsto (fun l => Real.sqrt |b - a0| * (ek k + ek l)) atTop
                    (𝓝 (Real.sqrt |b - a0| * ek k)) := by
                  have h := ((tendsto_const_nhds (x := ek k)).add
                    hek_summ.tendsto_atTop_zero).const_mul (Real.sqrt |b - a0|)
                  simpa only [add_zero] using h
                exact ha.add hb'
              have hlim_lhs : Tendsto (fun l => ‖hk k b - hk l b‖) atTop (𝓝 ‖hk k b - hlim b‖) :=
                (tendsto_const_nhds.sub (hhlim b)).norm
              have hstep := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
                (Filter.Eventually.of_forall fun l => hftc_bound k l b)
              have hsq : Real.sqrt |b - a0| ≤ Real.sqrt (L + |a0|) :=
                Real.sqrt_le_sqrt (hball hb)
              have hmul : Real.sqrt |b - a0| * ek k ≤ Real.sqrt (L + |a0|) * ek k :=
                mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
              linarith
            rw [dist_comm, dist_eq_norm]
            linarith
          exact (hunif.continuousOn (Filter.Eventually.of_forall fun k =>
            ((contDiff_pgFun (p (ns k))).continuous.comp hcont_e).continuousOn).frequently).continuousAt
            (Metric.ball_mem_nhds b0 one_pos)
        -- Divide by strictly positive Gaussian
        let q : ℝ → ℝ := fun t => (hlim t / ((gaussD (e (t, x')) : ℝ) : ℂ)).re
        have hcont_q : Continuous q := by
          refine Complex.continuous_re.comp (hcont_hlim.div ?_ fun t => ?_)
          · exact Complex.continuous_ofReal.comp ((contDiff_gaussD (m + 1)).continuous.comp hcont_e)
          · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
        have hq_ae : ∀ᵐ t : ℝ ∂volume, q t = Set.indicator S (fun _ => (1 : ℝ)) (e (t, x')) := by
          filter_upwards [hae_conv] with t ht
          have heq : hlim t = fSm (e (t, x')) := tendsto_nhds_unique (hhlim t) ht
          have hgne : ((gaussD (e (t, x')) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
          change (hlim t / ((gaussD (e (t, x')) : ℝ) : ℂ)).re = _
          rw [heq]
          dsimp only [fSm]
          rw [mul_div_cancel_right₀ _ hgne]
          by_cases hx : e (t, x') ∈ S
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.one_re]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Complex.zero_re]
        have hq_01 : ∀ t : ℝ, q t = 0 ∨ q t = 1 := by
          intro t
          by_contra hnot
          have hopen : IsOpen {s : ℝ | q s ≠ 0 ∧ q s ≠ 1} :=
            (isOpen_compl_singleton.preimage hcont_q).inter
              (isOpen_compl_singleton.preimage hcont_q)
          have hpos : 0 < volume {s : ℝ | q s ≠ 0 ∧ q s ≠ 1} :=
            hopen.measure_pos volume ⟨t, by tauto⟩
          have hnull : volume {s : ℝ | q s ≠ 0 ∧ q s ≠ 1} = 0 := by
            have hbad : ∀ᵐ s : ℝ ∂volume, ¬ (q s ≠ 0 ∧ q s ≠ 1) := by
              filter_upwards [hq_ae] with s hs
              rw [hs]
              by_cases hmem : e (s, x') ∈ S
              · rw [Set.indicator_of_mem hmem]; simp
              · rw [Set.indicator_of_notMem hmem]; simp
            simpa only [not_not] using ae_iff.mp hbad
          exact (ne_of_gt hpos) hnull
        have hclop : IsClopen {s : ℝ | q s = 0} :=
          ⟨isClosed_singleton.preimage hcont_q, by
            have : {s : ℝ | q s = 0} = q ⁻¹' ({1}ᶜ) := by
              ext s; rcases hq_01 s with hs | hs <;> simp [hs]
            rw [this]; exact isOpen_compl_singleton.preimage hcont_q⟩
        have hq_const : ∀ t : ℝ, q t = q 0 := by
          rcases isClopen_iff.mp hclop with hempty | huniv
          · intro t
            have h0 : q 0 = 1 := (hq_01 0).resolve_left fun h =>
              Set.notMem_empty 0 (hempty ▸ (show (0 : ℝ) ∈ {s : ℝ | q s = 0} from h))
            have ht : q t = 1 := (hq_01 t).resolve_left fun h =>
              Set.notMem_empty t (hempty ▸ (show t ∈ {s : ℝ | q s = 0} from h))
            rw [ht, h0]
          · intro t
            have h0 : q 0 = 0 := by
              have : (0 : ℝ) ∈ {s : ℝ | q s = 0} := huniv.symm ▸ Set.mem_univ 0
              exact this
            have ht : q t = 0 := by
              have : t ∈ {s : ℝ | q s = 0} := huniv.symm ▸ Set.mem_univ t
              exact this
            rw [ht, h0]
        filter_upwards [hq_ae, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hq_ae]
          with t ht1 ht2
        have hsame := (hq_const (t + h)).trans (hq_const t).symm
        rw [ht2, ht1] at hsame
        constructor <;> intro hm
        · by_contra hnm
          rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hnm] at hsame
          norm_num at hsame
        · by_contra hnm
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_mem hm] at hsame
          norm_num at hsame
      -- Lift from slices back to Vd (m + 1)
      have he_shift : ∀ q : ℝ × (Fin m → ℝ), e (q.1 + h, q.2) = e q + h • kinDir (m + 1) j := by
        intro q; ext i
        change j.insertNth (α := fun _ => ℝ) (q.1 + h) q.2 i =
          (j.insertNth (α := fun _ => ℝ) q.1 q.2 i) + (h * EuclideanSpace.single j (1 : ℝ) i)
        by_cases hi : i = j
        · subst hi; simp
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
            EuclideanSpace.single_apply, if_neg (Fin.succAbove_ne j r)]
          ring
      have hprod_ae : ∀ᵐ q : ℝ × (Fin m → ℝ) ∂(volume.prod volume),
          (e (q.1 + h, q.2) ∈ S) ↔ (e (q.1, q.2) ∈ S) := by
        have hswap_meas : MeasurableSet {q : (Fin m → ℝ) × ℝ |
            (e (q.2 + h, q.1) ∈ S) ↔ (e (q.2, q.1) ∈ S)} := by
          have hm1 : MeasurableSet {q : (Fin m → ℝ) × ℝ | e (q.2 + h, q.1) ∈ S} :=
            (e.measurable.comp ((measurable_snd.add measurable_const).prodMk measurable_fst)) hS
          have hm2 : MeasurableSet {q : (Fin m → ℝ) × ℝ | e (q.2, q.1) ∈ S} :=
            (e.measurable.comp (measurable_snd.prodMk measurable_fst)) hS
          exact hm1.iff hm2
        have hswap_ae : ∀ᵐ q : (Fin m → ℝ) × ℝ ∂(volume.prod volume),
            (e (q.2 + h, q.1) ∈ S) ↔ (e (q.2, q.1) ∈ S) :=
          (Measure.ae_prod_iff_ae_ae hswap_meas).mpr hgood_slice
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap_ae
      have hae_shift : ∀ᵐ x : Vd (m + 1) ∂volume,
          (e ((e.symm x).1 + h, (e.symm x).2) ∈ S) ↔ (e (e.symm x) ∈ S) :=
        (hmp.symm e).quasiMeasurePreserving.ae hprod_ae
      filter_upwards [hae_shift] with x hx
      simpa only [he_shift (e.symm x), MeasurableEquiv.apply_symm_apply] using hx
    -- Compose over all coordinates j to get translation invariance for every y : Vd (m + 1)
    have htrans_all : ∀ y : Vd (m + 1),
        ∀ᵐ x : Vd (m + 1) ∂volume, (x + y ∈ S) ↔ (x ∈ S) := by
      intro y
      have hstep : ∀ (k : ℕ) (hk : k ≤ m + 1),
          ∀ᵐ x : Vd (m + 1) ∂volume,
            (x + (∑ j : Fin (m + 1), if j.val < k then y j • kinDir (m + 1) j else 0) ∈ S) ↔
              (x ∈ S) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          let jk : Fin (m + 1) := ⟨k, hk⟩
          have hprev := ih (Nat.le_of_succ_le hk)
          have hcurr := (measurePreserving_add_right volume
            (∑ j : Fin (m + 1), if j.val < k then y j • kinDir (m + 1) j else 0)).quasiMeasurePreserving.ae
            (htrans_coord jk (y jk))
          filter_upwards [hprev, hcurr] with x hx1 hx2
          have hsum_eq : (∑ j : Fin (m + 1),
              if j.val < k + 1 then y j • kinDir (m + 1) j else 0) =
              (∑ j : Fin (m + 1), if j.val < k then y j • kinDir (m + 1) j else 0) +
                y jk • kinDir (m + 1) jk := by
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ jk),
              ← Finset.sum_erase_add Finset.univ
                (fun j : Fin (m + 1) => if j.val < k then y j • kinDir (m + 1) j else 0)
                (Finset.mem_univ jk)]
            have hjk : ¬ jk.val < k := by simp [jk]
            have hjk1 : jk.val < k + 1 := by simp [jk]
            simp only [hjk, hjk1, if_true, if_false, add_zero]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j.val ≠ k := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
            simp [le_iff_lt_or_eq, hne]
          rw [hsum_eq, ← add_assoc]
          exact hx2.trans hx1
      have hfull := hstep (m + 1) le_rfl
      have hy_eq : (∑ j : Fin (m + 1),
          if j.val < m + 1 then y j • kinDir (m + 1) j else 0) = y := by
        ext i
        have hsum_i : (∑ j : Fin (m + 1),
            if j.val < m + 1 then y j • kinDir (m + 1) j else 0) i =
            ∑ j : Fin (m + 1), (y j • kinDir (m + 1) j) i := by
          have : (∑ j : Fin (m + 1),
              if j.val < m + 1 then y j • kinDir (m + 1) j else 0) =
              ∑ j : Fin (m + 1), y j • kinDir (m + 1) j :=
            Finset.sum_congr rfl fun j _ => if_pos j.isLt
          rw [this]
          simp only [Finset.sum_apply, WithLp.ofLp_sum]
        rw [hsum_i, Finset.sum_eq_single i]
        · simp [kinDir, EuclideanSpace.single_apply]
        · intro j _ hji
          simp [kinDir, EuclideanSpace.single_apply, Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hy_eq] at hfull
    -- Fubini product kills either S or Sᶜ
    let wG : Vd (m + 1) → ℝ≥0∞ := fun x => ENNReal.ofReal (gaussD x ^ 2)
    have hwG_meas : Measurable wG :=
      ENNReal.measurable_ofReal.comp ((contDiff_gaussD (m + 1)).continuous.measurable.pow_const 2)
    have hwG_pos : ∀ x : Vd (m + 1), 0 < gaussD x ^ 2 := fun x => sq_pos_of_pos (Real.exp_pos _)
    have hwG_int : ∫⁻ x : Vd (m + 1), wG x < ⊤ := by
      have hint : Integrable (fun x : Vd (m + 1) =>
          ‖(pgLp (1 : MvPolynomial (Fin (m + 1)) ℂ) : Vd (m + 1) → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp (pgLp (1 : MvPolynomial (Fin (m + 1)) ℂ))).integrable_norm_pow (by norm_num)
      have hint_g : Integrable (fun x : Vd (m + 1) => gaussD x ^ 2) volume := by
        refine hint.congr ?_
        filter_upwards [pgLp_coeFn (1 : MvPolynomial (Fin (m + 1)) ℂ)] with x hx
        rw [hx, pgFun, map_one, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlt := hint_g.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (hwG_pos x).le)] at hlt
      exact hlt
    have hzero : ∫⁻ x : Vd (m + 1), ∫⁻ y : Vd (m + 1),
        Set.indicator S wG x * Set.indicator Sᶜ wG (x + y) = 0 := by
      have hm_pair : Measurable (fun p : Vd (m + 1) × Vd (m + 1) =>
          Set.indicator S wG p.1 * Set.indicator Sᶜ wG (p.1 + p.2)) :=
        ((hwG_meas.indicator hS).comp measurable_fst).mul
          ((hwG_meas.indicator hS.compl).comp (measurable_fst.add measurable_snd))
      have hswap : ∫⁻ x : Vd (m + 1), ∫⁻ y : Vd (m + 1),
          Set.indicator S wG x * Set.indicator Sᶜ wG (x + y) =
          ∫⁻ y : Vd (m + 1), ∫⁻ x : Vd (m + 1),
            Set.indicator S wG x * Set.indicator Sᶜ wG (x + y) :=
        lintegral_lintegral_swap hm_pair.aemeasurable
      rw [hswap]
      refine (lintegral_eq_zero_iff' hm_pair.lintegral_prod_left'.aemeasurable).mpr
        (Filter.Eventually.of_forall fun y => ?_)
      refine (lintegral_eq_zero_iff'
        (hm_pair.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr ?_
      filter_upwards [htrans_all y] with x hx
      by_cases hm : x ∈ S
      · have hm' : x + y ∈ S := hx.mpr hm
        simp [hm, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm')]
      · simp [hm]
    have hprod : (∫⁻ x : Vd (m + 1), Set.indicator S wG x) *
        (∫⁻ z : Vd (m + 1), Set.indicator Sᶜ wG z) = 0 := by
      rw [← hzero]
      symm
      calc ∫⁻ x : Vd (m + 1), ∫⁻ y : Vd (m + 1),
              Set.indicator S wG x * Set.indicator Sᶜ wG (x + y)
          = ∫⁻ x : Vd (m + 1), Set.indicator S wG x *
              ∫⁻ y : Vd (m + 1), Set.indicator Sᶜ wG (x + y) := by
            refine lintegral_congr fun x => ?_
            exact lintegral_const_mul' _ _ (by dsimp [wG]; by_cases hx : x ∈ S <;> simp [hx])
        _ = ∫⁻ x : Vd (m + 1), Set.indicator S wG x *
              ∫⁻ z : Vd (m + 1), Set.indicator Sᶜ wG z := by
            refine lintegral_congr fun x => ?_
            congr 1
            exact lintegral_add_left_eq_self (Set.indicator Sᶜ wG) x
        _ = (∫⁻ x : Vd (m + 1), Set.indicator S wG x) *
              (∫⁻ z : Vd (m + 1), Set.indicator Sᶜ wG z) := by
            refine lintegral_mul_const' _ _ ?_
            exact ne_of_lt ((lintegral_mono (Set.indicator_le_self _ _)).trans_lt hwG_int)
    rcases mul_eq_zero.mp hprod with hS0 | hSc0
    · left
      have hae : (Set.indicator S wG) =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff' (hwG_meas.indicator hS).aemeasurable).mp hS0
      have hnot : ∀ᵐ x ∂volume, x ∉ S := hae.mono fun x hx hmem => by
        have h0 : wG x = 0 := by simpa [Set.indicator_of_mem hmem] using hx
        have hle : gaussD x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
        linarith [hwG_pos x]
      simpa only [not_not] using ae_iff.mp hnot
    · right
      have hae : (Set.indicator Sᶜ wG) =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff' (hwG_meas.indicator hS.compl).aemeasurable).mp hSc0
      have hnot : ∀ᵐ x ∂volume, x ∉ Sᶜ := hae.mono fun x hx hmem => by
        have h0 : wG x = 0 := by simpa [Set.indicator_of_mem hmem] using hx
        have hle : gaussD x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
        linarith [hwG_pos x]
      simpa only [Set.mem_compl_iff, not_not] using ae_iff.mp hnot

/-! ## 4. Unconditional `Y14` positivity improving and `SU(N)`, `SU(2)`, `SU(3)` mass gaps -/

set_option maxHeartbeats 1200000 in
-- Connecting the form-domain sequence with `h1_indicator_gauss_measure_zero_or_compl_zero` needs extra heartbeats.
/-- **`Y14` (unconditional):** the concrete `k = 0` Yang–Mills Friedrichs resolvent
`friedrichsResolvent (ymK0PosSymOp Nc g fabc)` is **positivity improving** on `L²(ℝ^{3 Nc})`
for every `Nc`, coupling `g`, and real structure constants `fabc`. -/
theorem ymK0_friedrichsResolvent_positivityImproving (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive (friedrichsResolvent (ymK0PosSymOp Nc g fabc) f) := by
  intro f hf hfne
  let P := ymK0PosSymOp Nc g fabc
  let P1 := ymK0ShiftPosSymOp Nc g fabc 1 zero_le_one
  let R := friedrichsResolvent P
  let R2 := friedrichsResolvent P1
  let u := R f
  have hu : L2Nonnegative u := by
    have h := ymK0Shift_friedrichsResolvent_positivityPreserving Nc g fabc 0 le_rfl hf
    rwa [ymK0Shift_zero_friedrichsResolvent_eq Nc g fabc] at h
  have huR : L2Nonnegative (u - R2 u) :=
    ymK0_resolvent_sub_R2_nonneg Nc g fabc hf
  let um : Vd (3 * Nc) → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hum_meas : Measurable um := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hum_ae : (u : Vd (3 * Nc) → ℂ) =ᵐ[volume] um := (Lp.aestronglyMeasurable u).ae_eq_mk
  let S : Set (Vd (3 * Nc)) := {x | 0 < (um x).re}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp hum_meas)
  have hSeq : ∀ᵐ x ∂volume, x ∈ S ↔ 0 < (u x).re :=
    hum_ae.mono fun x hx => by simp [S, hx]
  let MS := multOp (Set.indicator S (fun _ : Vd (3 * Nc) => (1 : ℂ))) (memLp_indicator_one hS)
  have hcomm : MS.comp R2 = R2.comp MS :=
    support_comm_of_positivityPreserving R2 (friedrichsResolvent_isSelfAdjoint P1)
      (fun hv => ymK0Shift_friedrichsResolvent_positivityPreserving Nc g fabc 1 zero_le_one hv)
      hu huR hS hSeq
  -- Place M_S (pgLp 1) in FormSpace P1
  let φ0 : P1.dom := ⟨pgLp (1 : MvPolynomial (Fin (3 * Nc)) ℂ), pgLp_mem_core 1⟩
  have hφ0_eq : R2 ((φ0 : L2d (3 * Nc)) + P1.op φ0) = (φ0 : L2d (3 * Nc)) :=
    friedrichsResolvent_shift P1 φ0
  let k0 : FormSpace P1 := formRiesz P1 (MS ((φ0 : L2d (3 * Nc)) + P1.op φ0))
  have hMSφ0 : formExt P1 k0 = MS (pgLp (1 : MvPolynomial (Fin (3 * Nc)) ℂ)) := by
    dsimp only [k0]
    have h1 : formExt P1 (formRiesz P1 (MS ((φ0 : L2d (3 * Nc)) + P1.op φ0))) =
        R2 (MS ((φ0 : L2d (3 * Nc)) + P1.op φ0)) := rfl
    have h2 : MS (R2 ((φ0 : L2d (3 * Nc)) + P1.op φ0)) =
        R2 (MS ((φ0 : L2d (3 * Nc)) + P1.op φ0)) :=
      congrArg (fun T : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => T ((φ0 : L2d (3 * Nc)) + P1.op φ0)) hcomm
    rw [h1, ← h2, hφ0_eq]
  -- Extract approximating sequence in polyGaussCore from density in FormSpace P1
  have hseq_ex : ∀ n : ℕ, ∃ q : MvPolynomial (Fin (3 * Nc)) ℂ,
      ‖((show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩ : FormDom P1) : FormSpace P1) - k0‖
        < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hy_mem, hy_close⟩ := Metric.mem_closure_iff.mp
      (UniformSpace.Completion.denseRange_coe (α := FormDom P1) k0)
      ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    rcases hy_mem with ⟨xd, rfl⟩
    obtain ⟨q, hq⟩ := xd.2
    refine ⟨q, ?_⟩
    have hxd : (show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩) = xd := Subtype.ext hq
    rw [hxd]
    rw [dist_eq_norm, norm_sub_rev] at hy_close
    exact hy_close
  choose p hp_form using hseq_ex
  have hp_tend_form : Tendsto
      (fun n => ((show FormDom P1 from ⟨pgLp (p n), pgLp_mem_core (p n)⟩ : FormDom P1) :
        FormSpace P1)) atTop (𝓝 k0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp_form n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hp_tend_L2 : Tendsto (fun n => pgLp (p n)) atTop
      (𝓝 (MS (pgLp (1 : MvPolynomial (Fin (3 * Nc)) ℂ)))) := by
    have h := ((formExt P1).continuous.tendsto k0).comp hp_tend_form
    simpa only [Function.comp_def, formExt_coe, hMSφ0] using h
  -- Bounds on ‖pgLp (coreD j q)‖ ≤ √2 * ‖q‖_{FormDom P1}
  have hcoreD_le : ∀ (j : Fin (3 * Nc)) (q : MvPolynomial (Fin (3 * Nc)) ℂ),
      ‖pgLp (coreD j q)‖ ≤
        Real.sqrt 2 * ‖(show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩ : FormDom P1)‖ := by
    intro j q
    have hnorm_eq : ‖pgLp (coreD j q)‖ = ‖pgLp (momOp j q)‖ := by
      have hm : momOp j q = (-Complex.I) • coreD j q := by
        rw [momOp_apply, coreD]
        congr 1; congr 1
        rw [MvPolynomial.smul_eq_C_mul]; norm_num
      rw [hm, show pgLp ((-Complex.I) • coreD j q) = (-Complex.I) • pgLp (coreD j q) from
        map_smul (pgMap (d := 3 * Nc)) _ _, norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [hnorm_eq]
    have hq := ymK0_quadForm_eq Nc g fabc q
    have hsum_le : (1 / 2 : ℝ) * ‖pgLp (momOp j q)‖ ^ 2 ≤
        quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp q, pgLp_mem_core q⟩ := by
      rw [hq]
      have h1 : ‖pgLp (momOp j q)‖ ^ 2 ≤ ∑ m : Fin (3 * Nc), ‖pgLp (momOp m q)‖ ^ 2 :=
        Finset.single_le_sum (f := fun m : Fin (3 * Nc) => ‖pgLp (momOp m q)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (YangMillsHermite.mulOp (ymK0CommForm Nc g fabc i a) q)‖ ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    have hP1 : quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp q, pgLp_mem_core q⟩ ≤
        ‖(show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩ : FormDom P1)‖ ^ 2 := by
      have hfd : ‖(show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩ : FormDom P1)‖ ^ 2 =
          ‖pgLp q‖ ^ 2 + quadForm P1.op ⟨pgLp q, pgLp_mem_core q⟩ :=
        FormDom.norm_sq_eq _
      have hP1q : quadForm P1.op ⟨pgLp q, pgLp_mem_core q⟩ =
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp q, pgLp_mem_core q⟩ +
            ‖pgLp q‖ ^ 2 := by
        simp only [P1, ymK0ShiftPosSymOp, quadForm, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply,
          Submodule.coe_subtype, inner_add_right, inner_smul_right, Complex.add_re,
          Complex.ofReal_one, one_mul, re_inner_self]
      linarith [sq_nonneg ‖pgLp q‖]
    have hsq : ‖pgLp (momOp j q)‖ ^ 2 ≤
        (Real.sqrt 2 * ‖(show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩ : FormDom P1)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    nlinarith [norm_nonneg (pgLp (momOp j q)),
      mul_nonneg (Real.sqrt_nonneg 2)
        (norm_nonneg (show FormDom P1 from ⟨pgLp q, pgLp_mem_core q⟩ : FormDom P1))]
  have hd_ex : ∀ j : Fin (3 * Nc), ∃ wj : L2d (3 * Nc),
      Tendsto (fun n => pgLp (coreD j (p n))) atTop (𝓝 wj) := by
    intro j
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := Metric.cauchySeq_iff.mp hp_tend_form.cauchySeq
      (ε / Real.sqrt 2) (div_pos hε (Real.sqrt_pos.mpr (by norm_num)))
    obtain ⟨N, hN⟩ := hc
    refine ⟨N, fun n hn l hl => ?_⟩
    rw [dist_eq_norm]
    have hsub_pg : pgLp (coreD j (p n)) - pgLp (coreD j (p l)) =
        pgLp (coreD j (p n - p l)) := by
      have hc : coreD j (p n - p l) = coreD j (p n) - coreD j (p l) := by
        rw [sub_eq_add_neg, show -(p l) = (-1 : ℂ) • p l by simp, coreD_add, coreD_smul]
        simp [sub_eq_add_neg]
      rw [hc]
      exact (map_sub (pgMap (d := 3 * Nc)) (coreD j (p n)) (coreD j (p l))).symm
    have hsub_fd : (show FormDom P1 from ⟨pgLp (p n - p l), pgLp_mem_core _⟩ : FormDom P1) =
        (show FormDom P1 from ⟨pgLp (p n), pgLp_mem_core _⟩) -
        (show FormDom P1 from ⟨pgLp (p l), pgLp_mem_core _⟩) := by
      refine Subtype.ext ?_
      change pgLp (p n - p l) = pgLp (p n) - pgLp (p l)
      exact map_sub (pgMap (d := 3 * Nc)) (p n) (p l)
    rw [hsub_pg]
    have hbd := hcoreD_le j (p n - p l)
    have hdist : ‖(show FormDom P1 from ⟨pgLp (p n - p l), pgLp_mem_core _⟩ : FormDom P1)‖ <
        ε / Real.sqrt 2 := by
      rw [hsub_fd]
      simpa [dist_eq_norm, ← UniformSpace.Completion.coe_sub,
        UniformSpace.Completion.norm_coe] using hN n hn l hl
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc ‖pgLp (coreD j (p n - p l))‖
        ≤ Real.sqrt 2 * ‖(show FormDom P1 from ⟨pgLp (p n - p l), pgLp_mem_core _⟩ : FormDom P1)‖ :=
          hbd
      _ < Real.sqrt 2 * (ε / Real.sqrt 2) := mul_lt_mul_of_pos_left hdist hpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hpos)
  choose w hw using hd_ex
  -- Apply 1D H¹-slice connectedness
  rcases h1_indicator_gauss_measure_zero_or_compl_zero hS p w hp_tend_L2 hw with hS0 | hSc0
  · exfalso
    have hune : u ≠ 0 := by
      intro h0
      have hRf : R f = R 0 := by rw [map_zero]; exact h0
      exact hfne (friedrichsResolvent_injective P (ymK0PosSymOp_dense Nc g fabc) hRf)
    have hu0 : u = 0 := by
      refine Lp.ext ?_
      have hnotS : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using hS0)
      filter_upwards [hnotS, hSeq, hu, Lp.coeFn_zero ℂ 2 volume] with x hx hSx hux hz
      have hre : (u x).re = 0 := by
        have : ¬ 0 < (u x).re := fun h => hx (hSx.mpr h)
        linarith [hux.2]
      rw [hz]
      exact Complex.ext hre hux.1
    exact hune hu0
  · have haeS : ∀ᵐ x ∂volume, x ∈ S := ae_iff.mpr hSc0
    filter_upwards [haeS, hSeq, hu] with x hx hSx hux
    exact ⟨hux.1, hSx.mp hx⟩

/-! ## 5. Unconditional `SU(N)` (`N ≥ 2`, `g ≠ 0`), `SU(2)`, and `SU(3)` excitation mass gaps -/

/-- Generic `Nc`: the shifted `k = 0` Friedrichs resolvent has nonzero operator norm. -/
theorem ymK0_friedrichsResolvent_norm_ne_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ‖friedrichsResolvent (ymK0PosSymOp Nc g fabc)‖ ≠ 0 := by
  intro h0
  let P := ymK0PosSymOp Nc g fabc
  let R := friedrichsResolvent P
  have hR0 : R = 0 := norm_eq_zero.mp h0
  have h1ne : pgLp (1 : MvPolynomial (Fin (3 * Nc)) ℂ) ≠ 0 := by
    intro h
    have hmap : pgMap (d := 3 * Nc) (1 : MvPolynomial (Fin (3 * Nc)) ℂ) = 0 := by
      simpa [pgMap_apply] using h
    exact one_ne_zero (pgMap_injective (hmap.trans (map_zero pgMap).symm))
  have hRx : R (pgLp 1) = R 0 := by rw [hR0, ContinuousLinearMap.zero_apply, map_zero]
  exact h1ne (friedrichsResolvent_injective P (ymK0PosSymOp_dense Nc g fabc) hRx)

set_option maxHeartbeats 1200000 in
-- Unfolding the generic `ymK0InnerFriedrichsUSA` and `friedrichsOp` needs extra heartbeats.
/-- Generic `Nc`: the top-of-resolvent energy `‖(P + 1)⁻¹‖⁻¹ - 1` bounds the Friedrichs form. -/
theorem ymK0_friedrichs_form_gap_top (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    HasK0InnerFriedrichsFormGap Nc g fabc
      (‖friedrichsResolvent (ymK0PosSymOp Nc g fabc)‖⁻¹ - 1) := by
  let P := ymK0PosSymOp Nc g fabc
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  let R := friedrichsResolvent P
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hRpos : ∀ x : L2d (3 * Nc), 0 ≤ (inner ℂ x (R x)).re := fun x => by
    rw [inner_friedrichsResolvent, re_inner_self]
    exact sq_nonneg _
  have hnorm_sq := norm_sq_le_opNorm_mul_re_inner_of_pos R hRsa hRpos
  have hlam_ne : ‖R‖ ≠ 0 := ymK0_friedrichsResolvent_norm_ne_zero Nc g fabc
  have hlam_pos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hlam_ne)
  intro y
  have h1 : R y.2.choose = (y : L2d (3 * Nc)) := y.2.choose_spec
  let u : L2d (3 * Nc) := y.2.choose
  have hu : R u = (y : L2d (3 * Nc)) := h1
  have hop : A.op y = u - (y : L2d (3 * Nc)) := by
    have hpre : preim R y = u := preim_eq R (friedrichsResolvent_injective P hdense) y hu
    have happ : A.op y = preim R y - ((1 : ℝ) : ℂ) • (y : L2d (3 * Nc)) :=
      friedrichsOp_apply P hdense y
    rw [happ, hpre, Complex.ofReal_one, one_smul]
  have hq : quadForm A.op y = (inner ℂ (R u) (u - R u)).re := by
    unfold quadForm; rw [hop, hu]
  have hA : (inner ℂ (R u) (u - R u)).re = (inner ℂ u (R u)).re - ‖R u‖ ^ 2 := by
    rw [inner_sub_right, Complex.sub_re]
    have hsym : (inner ℂ (R u) u).re = (inner ℂ u (R u)).re := by
      have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) u (R u))
      simpa only [Complex.conj_re] using h
    rw [hsym, re_inner_self]
  have hdiv : ‖R‖⁻¹ * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
    have hmul := mul_le_mul_of_nonneg_left (hnorm_sq u) (inv_nonneg.mpr hlam_pos.le)
    have hrew : ‖R‖⁻¹ * (‖R‖ * (inner ℂ u (R u)).re) = (inner ℂ u (R u)).re := by
      rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
    rwa [hrew] at hmul
  have hynorm : ‖(y : L2d (3 * Nc))‖ = ‖R u‖ := congrArg norm hu.symm
  rw [hq, hA, hynorm]
  linarith

set_option maxHeartbeats 1500000 in
-- Unfolding the generic Friedrichs realization and compact resolvent bridge needs extra heartbeats.
/-- **Generic unconditional `k = 0` excitation mass gap** from compact form embedding and any
positive lower bound on the Friedrichs quadratic form. -/
theorem ymK0_exists_excited_form_gap_of_compactFormEmbedding (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : ymK0CompactFormEmbedding Nc g fabc)
    {μ0 : ℝ} (hμ0 : 0 < μ0)
    (hfloor : HasK0InnerFriedrichsFormGap Nc g fabc μ0) :
    let R := friedrichsResolvent (ymK0PosSymOp Nc g fabc)
    let A := ymK0InnerFriedrichsUSA Nc g fabc
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧ HasK0InnerSimpleGroundState Nc g fabc μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * Nc)) (y : L2d (3 * Nc)) = 0 →
            (μ + δ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤ quadForm A.op y := by
  intro R A μ
  haveI : Nontrivial (L2d (3 * Nc)) := ⟨⟨pgLp 1, 0, fun h => by
    have hmap : pgMap (d := 3 * Nc) (1 : MvPolynomial (Fin (3 * Nc)) ℂ) = 0 := by
      simpa [pgMap_apply] using h
    exact one_ne_zero (pgMap_injective (hmap.trans (map_zero pgMap).symm))⟩⟩
  have hRcompact : IsCompactOperator R :=
    ymK0_compact_resolvent_of_compact_formExt Nc g fabc hcompact
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint (ymK0PosSymOp Nc g fabc)
  have hRpos_num : ∀ x : L2d (3 * Nc), 0 ≤ (inner ℂ x (R x)).re := fun x => by
    rw [inner_friedrichsResolvent, re_inner_self]; exact sq_nonneg _
  have hRpos_imp := ymK0_friedrichsResolvent_positivityImproving Nc g fabc
  have hlam_ne : ‖R‖ ≠ 0 := ymK0_friedrichsResolvent_norm_ne_zero Nc g fabc
  obtain ⟨u, hu1, hueig⟩ :=
    exists_unit_eigenvector_of_isCompactOperator_pos R hRsa hRpos_num hRcompact
  have hune : u ≠ 0 := fun h => by rw [h] at hu1; simp at hu1
  have hconj : ∀ f : L2d (3 * Nc), R (star f) = star (R f) := fun f => by
    have h := conjL2_friedrichsResolvent_ymK0PosSymOp Nc g fabc f
    simpa only [conjL2_def] using h.symm
  let D : Submodule ℂ (L2d (3 * Nc)) := ⊤
  let T : D →ₗ[ℂ] L2d (3 * Nc) := R.toLinearMap.comp D.subtype
  obtain ⟨ψr, hψr_norm, hψr_real, hψr_eig⟩ :=
    exists_l2Real_eigenvector_of_conjInvariant D T (fun _ => trivial)
      (fun x hx => (hconj (x : L2d (3 * Nc))).symm)
      (show T ⟨u, trivial⟩ = ((‖R‖ : ℝ) : ℂ) • (⟨u, trivial⟩ : D) from hueig) hune
  have hψr_ne : (ψr : L2d (3 * Nc)) ≠ 0 := fun h => by rw [h] at hψr_norm; simp at hψr_norm
  have hmax : ∀ x : L2d (3 * Nc), (inner ℂ x (R x)).re ≤ ‖R‖ * ‖x‖ ^ 2 := fun x => by
    calc (inner ℂ x (R x)).re ≤ ‖inner ℂ x (R x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖R x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖R‖ * ‖x‖) := by gcongr; exact R.le_opNorm x
      _ = ‖R‖ * ‖x‖ ^ 2 := by ring
  obtain ⟨φ, hφ1, hφnn, hφeig⟩ :=
    exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector
      (R := R) hRpos_imp hψr_real hψr_ne
      (show R (ψr : L2d (3 * Nc)) = ((‖R‖ : ℝ) : ℂ) • (ψr : L2d (3 * Nc)) from hψr_eig) hmax
  obtain ⟨ψA, hψA_norm, hψA_eig⟩ :=
    ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen Nc g fabc hlam_ne hφ1 hφeig
  have hμ_pos : 0 < μ := by
    have hle := hfloor ψA
    have hq : quadForm A.op ψA = μ := by
      have hinner : inner ℂ (ψA : L2d (3 * Nc)) (ψA : L2d (3 * Nc)) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hψA_norm]; norm_num
      rw [quadForm, hψA_eig, inner_smul_right, hinner]
      simp only [mul_one, Complex.ofReal_re]
      dsimp [μ]
    rw [hq, hψA_norm] at hle
    linarith
  have hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ := ymK0_friedrichs_form_gap_top Nc g fabc
  obtain ⟨yφ, hyφ_coe, hyφ_op⟩ := friedrichsResolvent_eigen_to_friedrichsOp_eigen
    (ymK0PosSymOp Nc g fabc) (ymK0PosSymOp_dense Nc g fabc)
    (Complex.ofReal_ne_zero.mpr hlam_ne) hφeig
  have hsimple : HasK0InnerSimpleGroundState Nc g fabc μ :=
    hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
      Nc g fabc hμ_pos hgap hRpos_imp
      ⟨⟨φ, hyφ_coe ▸ yφ.2⟩,
       hφ1,
       by
        have hcast : (((‖R‖ : ℝ) : ℂ)⁻¹ - 1) = (μ : ℂ) := by
          dsimp [μ]; rw [← Complex.ofReal_inv]; push_cast; ring
        have hsub_eq : (⟨φ, hyφ_coe ▸ yφ.2⟩ : A.domain) = yφ := Subtype.ext hyφ_coe.symm
        rw [hsub_eq]
        change friedrichsOp (ymK0PosSymOp Nc g fabc) (ymK0PosSymOp_dense Nc g fabc) yφ = _
        rw [hyφ_op, hcast, hyφ_coe],
       hφnn⟩
  exact ⟨hμ_pos, hsimple,
    ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple Nc g fabc
      hcompact hμ_pos hgap hsimple⟩

/-! ### Arbitrary `SU(N)` (`N ≥ 2`, `g ≠ 0`) unconditional mass gap & singlet inheritance -/

set_option maxHeartbeats 800000 in
-- unfolding `suNFabc` inside the generic `k = 0` positivity-improving theorem needs extra heartbeats
/-- **Unconditional `SU(N)` (`N ≥ 2`) positivity improving of the `k = 0` Friedrichs resolvent.** -/
theorem suN_ymK0_friedrichsResolvent_positivityImproving (N : ℕ) (hN : 2 ≤ N) (g : ℝ) :
    ∀ f : L2d (3 * (N ^ 2 - 1)), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive (friedrichsResolvent (ymK0PosSymOp (N ^ 2 - 1) g (suNFabc N hN)) f) :=
  ymK0_friedrichsResolvent_positivityImproving (N ^ 2 - 1) g (suNFabc N hN)

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` inside the generic `k = 0` mass gap theorem needs extra heartbeats
/-- **Unconditional `SU(N)` (`N ≥ 2`, `g ≠ 0`) physical 1-Universe rest-frame (`k = 0`)
excitation mass gap.** -/
theorem suN_ymK0Inner_exists_excited_form_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    let R := friedrichsResolvent (ymK0PosSymOp (N ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧ HasK0InnerSimpleGroundState (N ^ 2 - 1) g G.f μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ : L2d (3 * (N ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * (N ^ 2 - 1))) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * (N ^ 2 - 1))) (y : L2d (3 * (N ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y : L2d (3 * (N ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y := by
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hpos, hfloor⟩ := suN_ymK0_friedrichs_form_gap N hN hg
  exact ymK0_exists_excited_form_gap_of_compactFormEmbedding (N ^ 2 - 1) g G.f
    (suN_ymK0_compactFormEmbedding N hN hg) hpos hfloor

set_option maxHeartbeats 400000 in
-- Destructuring `HasK0InnerSimpleGroundState` with `ymK0InnerFriedrichsUSA` needs extra heartbeats.
set_option maxHeartbeats 800000 in
-- Unfolding `ymK0InnerFriedrichsUSA` across `HasK0InnerSimpleGroundState` and colour-flow invariance.
private lemma ymK0Inner_singlet_excited_mass_gap_of_simple {Nc : ℕ}
    (G : BookBrstYangMills.GaugeAlgebra Nc) (g : ℝ) (hNc : 0 < Nc)
    {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hsimple : HasK0InnerSimpleGroundState Nc g G.f μ)
    (ψ0 : (ymK0InnerFriedrichsUSA Nc g G.f).domain)
    (hψ0_norm : ‖(ψ0 : L2d (3 * Nc))‖ = 1)
    (hψ0_eig : (ymK0InnerFriedrichsUSA Nc g G.f).op ψ0 = (μ : ℂ) • (ψ0 : L2d (3 * Nc)))
    (hgap_exc : ∀ y : (ymK0InnerFriedrichsUSA Nc g G.f).domain,
      inner ℂ (ψ0 : L2d (3 * Nc)) (y : L2d (3 * Nc)) = 0 →
        (μ + δ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
          quadForm (ymK0InnerFriedrichsUSA Nc g G.f).op y) :
    let A := ymK0InnerFriedrichsUSA Nc g G.f
    0 < μ ∧
      ∃ ψ : A.domain, ∃ δ' > 0,
        ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
        L2Real (ψ : L2d (3 * Nc)) ∧
        (∀ (d : Fin Nc) (t : ℝ),
          ymK0ColorFlowOp G d t (ψ : L2d (3 * Nc)) = (ψ : L2d (3 * Nc))) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * Nc)) (y : L2d (3 * Nc)) = 0 →
            (μ + δ') * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤ quadForm A.op y := by
  let A := ymK0InnerFriedrichsUSA Nc g G.f
  have hcol : ∀ d : Fin Nc,
      ∃ φ : A.domain, ‖(φ : L2d (3 * Nc))‖ = 1 ∧
        A.op φ = (μ : ℂ) • (φ : L2d (3 * Nc)) ∧
        L2Real (φ : L2d (3 * Nc)) ∧
        ∀ t : ℝ, ymK0ColorFlowOp G d t (φ : L2d (3 * Nc)) = (φ : L2d (3 * Nc)) :=
    fun d => ymK0_simpleGround_real_colorInvariant G g d hsimple
  obtain ⟨ψ, hψ_norm, hψ_eig, hψ_real, _⟩ := hcol ⟨0, hNc⟩
  obtain ⟨ψ1, _, _, huniq⟩ := hsimple
  have hprop : ∀ (φ : A.domain), A.op φ = (μ : ℂ) • (φ : L2d (3 * Nc)) →
      ∃ c : ℂ, (ψ : L2d (3 * Nc)) = c • (φ : L2d (3 * Nc)) ∨
        (φ : L2d (3 * Nc)) = 0 := by
    intro φ hφeig
    by_cases hφ0 : (φ : L2d (3 * Nc)) = 0
    · exact ⟨0, Or.inr hφ0⟩
    · obtain ⟨c1, hc1⟩ := huniq ψ hψ_eig
      obtain ⟨c2, hc2⟩ := huniq φ hφeig
      obtain ⟨c, hc⟩ := proportional_of_collinear hc1 hc2 hφ0
      exact ⟨c, Or.inl hc⟩
  refine ⟨hμ, ψ, δ, hδ, hψ_norm, hψ_eig, hψ_real, ?_, ?_⟩
  · intro d t
    obtain ⟨φ, hφ_norm, hφ_eig, _, hφ_inv⟩ := hcol d
    have hφne : (φ : L2d (3 * Nc)) ≠ 0 := fun h => by rw [h] at hφ_norm; simp at hφ_norm
    obtain ⟨c, hc | h0⟩ := hprop φ hφ_eig
    · rw [hc, map_smul, hφ_inv t]
    · exact absurd h0 hφne
  · intro y hy
    obtain ⟨c, hc | h0⟩ := hprop ψ0 hψ0_eig
    · exact hgap_exc y (inner_eq_zero_of_smul_eq (H := L2d (3 * Nc)) hc hψ_norm hy)
    · exact absurd h0 (fun h => by rw [h] at hψ0_norm; simp at hψ0_norm)

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` to apply `ymK0Inner_singlet_excited_mass_gap_of_simple`
/-- **Unconditional `SU(N)` (`N ≥ 2`, `g ≠ 0`) global-`SU(N)` colour-singlet sector
excitation mass gap:** the unique real unit ground state `ψ` is invariant under every global
`SU(N)` colour rotation `ymK0ColorFlowOp G d t`, and every domain vector orthogonal to `ψ`
(in particular every colour-singlet excited state) lies strictly above `μ + δ`. -/
theorem suN_ymK0Inner_singlet_excited_mass_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    let R := friedrichsResolvent (ymK0PosSymOp (N ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ : L2d (3 * (N ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * (N ^ 2 - 1))) ∧
        L2Real (ψ : L2d (3 * (N ^ 2 - 1))) ∧
        (∀ (d : Fin (N ^ 2 - 1)) (t : ℝ),
          ymK0ColorFlowOp G d t (ψ : L2d (3 * (N ^ 2 - 1))) = (ψ : L2d (3 * (N ^ 2 - 1)))) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * (N ^ 2 - 1))) (y : L2d (3 * (N ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y : L2d (3 * (N ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y := by
  let G := suNGaugeAlgebra N hN
  have hNc_pos : 0 < N ^ 2 - 1 := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  obtain ⟨hμ, hsimple, ψ0, δ, hδ, hψ0_norm, hψ0_eig, hgap_exc⟩ :=
    suN_ymK0Inner_exists_excited_form_gap N hN hg
  exact ymK0Inner_singlet_excited_mass_gap_of_simple G g hNc_pos hμ hδ hsimple
    ψ0 hψ0_norm hψ0_eig hgap_exc

private lemma coercive_of_simple_eigenvector_form_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint H)
    {μ δ : ℝ} (ψ : A.domain) (hψ_norm : ‖(ψ : H)‖ = 1)
    (hψ_eig : A.op ψ = (μ : ℂ) • (ψ : H))
    (hgap_exc : ∀ y : A.domain, inner ℂ (ψ : H) (y : H) = 0 →
      (μ + δ) * ‖(y : H)‖ ^ 2 ≤ quadForm A.op y)
    {lam : ℝ} (hlam1 : μ < lam) (hlam2 : lam < μ + δ) :
    let c := min (lam - μ) ((μ + δ) - lam)
    0 < c ∧ ∀ y : A.domain, c * ‖(y : H)‖ ≤ ‖A.op y - (lam : ℂ) • (y : H)‖ := by
  intro c
  have hcoer_exc : ∀ y : A.domain, inner ℂ (ψ : H) (y : H) = 0 →
      ((μ + δ) - lam) * ‖(y : H)‖ ≤ ‖A.op y - (lam : ℂ) • (y : H)‖ := by
    intro y hy
    by_cases h0 : ‖(y : H)‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hp : 0 < ‖(y : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hq := hgap_exc y hy
      have hcs : ((μ + δ) - lam) * ‖(y : H)‖ ^ 2 ≤
          ‖(y : H)‖ * ‖A.op y - (lam : ℂ) • (y : H)‖ := by
        have hre : ((μ + δ) - lam) * ‖(y : H)‖ ^ 2 ≤
            (inner ℂ (y : H) (A.op y - (lam : ℂ) • (y : H))).re := by
          rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
            re_inner_self]
          change ((μ + δ) - lam) * ‖(y : H)‖ ^ 2 ≤ quadForm A.op y - lam * ‖(y : H)‖ ^ 2
          linarith
        exact hre.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      nlinarith
  have hc_pos : 0 < c := lt_min (sub_pos.mpr hlam1) (sub_pos.mpr hlam2)
  refine ⟨hc_pos, fun y => ?_⟩
  set α : ℂ := inner ℂ (ψ : H) (y : H)
  let yp : A.domain := y - α • ψ
  have hyp_orth : inner ℂ (ψ : H) (yp : H) = 0 := by
    have hψ1 : inner ℂ (ψ : H) (ψ : H) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ_norm]; norm_num
    change inner ℂ (ψ : H) ((y : H) - α • (ψ : H)) = 0
    rw [inner_sub_right, inner_smul_right, hψ1, mul_one, sub_self]
  have hpyth_y : ‖(y : H)‖ ^ 2 = ‖α‖ ^ 2 + ‖(yp : H)‖ ^ 2 := by
    have hdecomp : (y : H) = α • (ψ : H) + (yp : H) := by
      change _ = α • _ + (_ - α • _); abel
    have horth : inner ℂ (α • (ψ : H)) (yp : H) = 0 := by
      rw [inner_smul_left, hyp_orth, mul_zero]
    rw [hdecomp, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      ← pow_two, ← pow_two, norm_smul, hψ_norm, mul_one]
  have hA_decomp : A.op y - (lam : ℂ) • (y : H) =
      (α * ((μ : ℂ) - (lam : ℂ))) • (ψ : H) + (A.op yp - (lam : ℂ) • (yp : H)) := by
    have hsub : A.op y = α • A.op ψ + A.op yp := by
      rw [show y = α • ψ + yp by exact Subtype.ext (by
        change _ = α • _ + (_ - α • _); abel), map_add, map_smul]
    rw [hsub, hψ_eig, smul_smul]
    have hy_eq : (y : H) = α • (ψ : H) + (yp : H) := by
      change _ = α • _ + (_ - α • _); abel
    rw [hy_eq]; module
  have hA_orth : inner ℂ ((α * ((μ : ℂ) - (lam : ℂ))) • (ψ : H))
      (A.op yp - (lam : ℂ) • (yp : H)) = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, hyp_orth, mul_zero, sub_zero]
    have hsym : inner ℂ (ψ : H) (A.op yp) = inner ℂ (A.op ψ) (yp : H) :=
      (A.symmetric ψ yp).symm
    rw [hsym, hψ_eig, inner_smul_left, hyp_orth, mul_zero, mul_zero]
  have hpyth_A : ‖A.op y - (lam : ℂ) • (y : H)‖ ^ 2 =
      (lam - μ) ^ 2 * ‖α‖ ^ 2 + ‖A.op yp - (lam : ℂ) • (yp : H)‖ ^ 2 := by
    rw [hA_decomp, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hA_orth,
      ← pow_two, ← pow_two, norm_smul, norm_mul, hψ_norm, mul_one, mul_pow]
    have hμlam : ‖(μ : ℂ) - (lam : ℂ)‖ = |μ - lam| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hμlam, sq_abs]; ring
  have h1 : c ^ 2 ≤ (lam - μ) ^ 2 := pow_le_pow_left₀ hc_pos.le (min_le_left _ _) 2
  have h2 : c * ‖(yp : H)‖ ≤ ‖A.op yp - (lam : ℂ) • (yp : H)‖ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
      (hcoer_exc yp hyp_orth)
  have h2sq : c ^ 2 * ‖(yp : H)‖ ^ 2 ≤ ‖A.op yp - (lam : ℂ) • (yp : H)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg _)) h2 2
  have hsq : (c * ‖(y : H)‖) ^ 2 ≤ ‖A.op y - (lam : ℂ) • (y : H)‖ ^ 2 := by
    rw [mul_pow, hpyth_y, hpyth_A, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h2sq
  nlinarith [mul_nonneg hc_pos.le (norm_nonneg (y : H)),
    norm_nonneg (A.op y - (lam : ℂ) • (y : H))]

private theorem cayleyInv_eq_of_norm_one_k0 {z : ℂ} (hnorm : ‖z‖ = 1) (hz1 : z ≠ 1) :
    z = (((cayleyInv z).re : ℂ) - Complex.I) / (((cayleyInv z).re : ℂ) + Complex.I) := by
  have hz_im : (cayleyInv z).im = 0 := cayleyInv_im_eq_zero hnorm hz1
  have hz_eq : z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    unfold cayleyInv at hne ⊢
    field_simp [hne]
    ring
  have hc : cayleyInv z = ((cayleyInv z).re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  calc z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := hz_eq
    _ = (((cayleyInv z).re : ℂ) - Complex.I) /
        (((cayleyInv z).re : ℂ) + Complex.I) := by conv_lhs => rw [hc]

set_option maxHeartbeats 600000 in
-- Connecting `coercive_of_simple_eigenvector_form_gap` to `ymK0InnerPvm` needs extra heartbeats.
private lemma ymK0InnerPvm_excited_spectral_gap_of_simple
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {μ δ : ℝ} (_hμ : 0 < μ) (_hδ : 0 < δ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψ_norm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψ_eig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = (μ : ℂ) • (ψ : L2d (3 * Nc)))
    (hgap_exc : ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      inner ℂ (ψ : L2d (3 * Nc)) (y : L2d (3 * Nc)) = 0 →
        (μ + δ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
          quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y) :
    (ymK0InnerPvm Nc g fabc).p (Set.Ioo μ (μ + δ)) = 0 := by
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hcoer_all : ∀ lam : ℝ, μ < lam → lam < μ + δ →
      let c := min (lam - μ) ((μ + δ) - lam)
      0 < c ∧ ∀ y : A.domain, c * ‖(y : L2d (3 * Nc))‖ ≤
        ‖A.op y - (lam : ℂ) • (y : L2d (3 * Nc))‖ :=
    fun _ h1 h2 => coercive_of_simple_eigenvector_form_gap A ψ hψ_norm hψ_eig hgap_exc h1 h2
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Ioo μ (μ + δ)) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Ioo,
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) measurableSet_Ioo]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' Set.Ioo μ (μ + δ) ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymK0InnerCayleyCLM] using cayley_spectrum_norm A z
    have hlam1 : μ < ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z := hz.1
    have hlam2 : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z < μ + δ := hz.2
    obtain ⟨hc, hcoer⟩ := hcoer_all _ hlam1 hlam2
    have hnot := not_mem_spectrum_cayley_of_coercive A
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z) _ hc hcoer
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm (by simpa using hz1)
    have hz_eq' : (z : ℂ) =
        (((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymK0InnerEnergy] using hz_eq
    exact hnot (hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  have hker : ∀ x : L2d (3 * Nc), cayleyCLM A x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx0
    have hx' : x - cayleyCLM A x = 0 := by
      have h := sub_eq_zero.mp hx0
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : ((A.res (-1)) x : L2d (3 * Nc)) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley A x = 0 := by
        simpa only [cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : A.shift (-1) (A.res (-1) x) = x :=
      A.shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : A.res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  have hinj : Function.Injective fun x : L2d (3 * Nc) => cayleyCLM A x - (1 : ℂ) • x := by
    intro x y hxy
    have hdiff : cayleyCLM A (x - y) - (1 : ℂ) • (x - y) = 0 := by
      rw [map_sub, smul_sub, sub_sub_sub_comm]
      rw [show cayleyCLM A x - (1 : ℂ) • x - (cayleyCLM A y - (1 : ℂ) • y) = 0 from
        sub_eq_zero.mpr hxy]
    exact sub_eq_zero.mp (hker (x - y) hdiff)
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)
  · have h1' : (1 : ℂ) ∈ spectrum ℂ (cayleyCLM A) := by
      simpa only [ymK0InnerCayleyCLM] using h1
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      spectralMeasure_singleton_eq_zero_of_injective
        (cayleyCLM A) (isStarNormal_cayleyCLM A) ξ h1' hinj
  · have hEq : {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact h1 (hz ▸ z.2)
    rw [hEq, measure_empty]

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` to apply `ymK0InnerPvm_excited_spectral_gap_of_simple`
/-- **Unconditional `SU(N)` (`N ≥ 2`, `g ≠ 0`) PVM spectral gap** above `μ = ‖R‖⁻¹ - 1`:
there is `δ > 0` such that the spectral projection of `Ioo μ (μ + δ)` vanishes identically. -/
theorem suN_ymK0InnerPvm_excited_spectral_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    let R := friedrichsResolvent (ymK0PosSymOp (N ^ 2 - 1) g G.f)
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧ ∃ δ > 0, (ymK0InnerPvm (N ^ 2 - 1) g G.f).p (Set.Ioo μ (μ + δ)) = 0 := by
  let G := suNGaugeAlgebra N hN
  obtain ⟨hμ, _, ψ, δ, hδ, hψ_norm, hψ_eig, hgap_exc⟩ :=
    suN_ymK0Inner_exists_excited_form_gap N hN hg
  exact ⟨hμ, δ, hδ, ymK0InnerPvm_excited_spectral_gap_of_simple
    (N ^ 2 - 1) g G.f hμ hδ ψ hψ_norm hψ_eig hgap_exc⟩

/-! ### Explicit `SU(2)` unconditional corollaries
(discharging `ChapterYangMillsK0ExcitationGap`) -/

/-- **Unconditional `SU(2)` positivity improving (`Y14`)** on `L²(ℝ⁹)`. -/
theorem su2_ymK0_friedrichsResolvent_positivityImproving (g : ℝ) :
    ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) f) :=
  ymK0_friedrichsResolvent_positivityImproving 3 g su2K0Fabc

/-- **Unconditional `SU(2)` simple ground state** at `μ = ‖(P + 1)⁻¹‖⁻¹ - 1` for `g ≠ 0`. -/
theorem su2_hasK0InnerSimpleGroundState_top {g : ℝ} (hg : g ≠ 0) :
    HasK0InnerSimpleGroundState 3 g su2K0Fabc
      (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) :=
  su2_hasK0InnerSimpleGroundState_top_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` excited-state form gap** (`M_phys(g) > 0`) for every `g ≠ 0`. -/
theorem su2_ymK0Inner_exists_excited_form_gap {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) *
              ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y :=
  su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` no excited eigenvalue below `μ + δ`** for every `g ≠ 0`. -/
theorem su2_ymK0Inner_no_excited_eigenvalue_below_gap {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ →
        ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y =
            (lam : ℂ) • (y : L2d (3 * 3)) →
          (y : L2d (3 * 3)) = 0 :=
  su2_ymK0Inner_no_excited_eigenvalue_below_gap_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` excited-state coercivity** for every `g ≠ 0`. -/
theorem su2_ymK0Inner_excited_coercive {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ →
        ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) - lam) *
              ‖(y : L2d (3 * 3))‖ ≤
            ‖(ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y -
              (lam : ℂ) • (y : L2d (3 * 3))‖ :=
  su2_ymK0Inner_excited_coercive_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` excited-state resolvent bound** for every `g ≠ 0`. -/
theorem su2_ymK0Inner_excited_resolvent_bound {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ u : L2d (3 * 3),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u‖ ≤
            (1 / ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ + 1)) *
              ‖u‖ ∧
          (inner ℂ u (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)).re ≤
            (1 / ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ + 1)) *
              ‖u‖ ^ 2 :=
  su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` excited-state resolvent iterate bound** for every `g ≠ 0`. -/
theorem su2_ymK0Inner_excited_resolvent_iterate_bound {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (n : ℕ) (u : L2d (3 * 3)),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) :
              L2d (3 * 3) →L[ℂ] L2d (3 * 3)) ^ n) u‖ ≤
            (1 / ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ + 1)) ^ n *
              ‖u‖ :=
  su2_ymK0Inner_excited_resolvent_iterate_bound_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` top PVM ground projection** for every `g ≠ 0`. -/
theorem su2_ymK0InnerPvm_top_ground_projection {g : ℝ} (hg : g ≠ 0) :
    let μ : ℝ := ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ = (μ : ℂ) • (ψ : L2d (3 * 3)) ∧
      (ymK0InnerPvm 3 g su2K0Fabc).p (Set.Iio μ) = 0 ∧
      (ymK0InnerPvm 3 g su2K0Fabc).p (Set.Ioo 0 μ) = 0 ∧
      (∀ φ : L2d (3 * 3),
        (ymK0InnerPvm 3 g su2K0Fabc).p ({μ} : Set ℝ) φ =
          (inner ℂ (ψ : L2d (3 * 3)) φ : ℂ) • (ψ : L2d (3 * 3))) ∧
      (∀ φ : L2d (3 * 3),
        (ymK0InnerPvm 3 g su2K0Fabc).p (Set.Ioi μ) φ =
          φ - (inner ℂ (ψ : L2d (3 * 3)) φ : ℂ) • (ψ : L2d (3 * 3))) :=
  su2_ymK0InnerPvm_top_ground_projection_of_positivityImproving hg
    (su2_ymK0_friedrichsResolvent_positivityImproving g)

/-- **Unconditional `SU(2)` zero-momentum fibre positivity improving.** -/
private lemma su2_ymK0FiberModel_zero_positivityImproving (g : ℝ) :
    ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive (friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) f) := by
  intro f hf hne
  rw [ymK0FiberModel_zero_friedrichsResolvent_eq 3 g su2K0Fabc]
  exact su2_ymK0_friedrichsResolvent_positivityImproving g f hf hne

/-- **Unconditional `SU(2)` zero-momentum fibre excited-state form gap** for every `g ≠ 0`. -/
theorem su2_ymK0FiberModel_zero_exists_excited_form_gap {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          ((‖friedrichsResolvent
            (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ) *
              ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op y :=
  su2_ymK0FiberModel_zero_exists_excited_form_gap_of_positivityImproving hg
    (su2_ymK0FiberModel_zero_positivityImproving g)

/-- **Unconditional `SU(2)` zero-momentum fibre no excited eigenvalue below gap.** -/
theorem su2_ymK0FiberModel_zero_no_excited_eigenvalue_below_gap {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ →
        ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op y =
            (lam : ℂ) • (y : L2d (3 * 3)) →
          (y : L2d (3 * 3)) = 0 :=
  su2_ymK0FiberModel_zero_no_excited_eigenvalue_below_gap_of_positivityImproving hg
    (su2_ymK0FiberModel_zero_positivityImproving g)

/-- **Unconditional `SU(2)` zero-momentum fibre excited coercivity.** -/
theorem su2_ymK0FiberModel_zero_excited_coercive {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ →
        ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (((‖friedrichsResolvent
            (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ) - lam) *
              ‖(y : L2d (3 * 3))‖ ≤
            ‖(ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op y -
              (lam : ℂ) • (y : L2d (3 * 3))‖ :=
  su2_ymK0FiberModel_zero_excited_coercive_of_positivityImproving hg
    (su2_ymK0FiberModel_zero_positivityImproving g)

/-- **Unconditional `SU(2)` zero-momentum fibre excited resolvent bound.** -/
theorem su2_ymK0FiberModel_zero_excited_resolvent_bound {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ u : L2d (3 * 3),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) u‖ ≤
            (1 / ((‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ + 1)) *
                ‖u‖ ∧
          (inner ℂ u (friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) u)).re ≤
            (1 / ((‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ + 1)) *
                ‖u‖ ^ 2 :=
  su2_ymK0FiberModel_zero_excited_resolvent_bound_of_positivityImproving hg
    (su2_ymK0FiberModel_zero_positivityImproving g)

/-- **Unconditional `SU(2)` zero-momentum fibre excited resolvent iterate bound.** -/
theorem su2_ymK0FiberModel_zero_excited_resolvent_iterate_bound {g : ℝ} (hg : g ≠ 0) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (n : ℕ) (u : L2d (3 * 3)),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖((friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) :
                L2d (3 * 3) →L[ℂ] L2d (3 * 3)) ^ n) u‖ ≤
            (1 / ((‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ + 1)) ^ n *
              ‖u‖ :=
  su2_ymK0FiberModel_zero_excited_resolvent_iterate_bound_of_positivityImproving hg
    (su2_ymK0FiberModel_zero_positivityImproving g)

/-- **Unconditional `SU(2)` global-`SU(2)` colour-singlet sector excitation mass gap.** -/
theorem su2_ymK0Inner_singlet_excited_mass_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (2 ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ : L2d (3 * (2 ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * (2 ^ 2 - 1))) ∧
        L2Real (ψ : L2d (3 * (2 ^ 2 - 1))) ∧
        (∀ (d : Fin (2 ^ 2 - 1)) (t : ℝ),
          ymK0ColorFlowOp G d t (ψ : L2d (3 * (2 ^ 2 - 1))) = (ψ : L2d (3 * (2 ^ 2 - 1)))) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * (2 ^ 2 - 1))) (y : L2d (3 * (2 ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y : L2d (3 * (2 ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y :=
  suN_ymK0Inner_singlet_excited_mass_gap 2 (by norm_num) hg

/-! ### Explicit `SU(3)` unconditional corollaries (`N = 3`, `Nc = 8`, `L²(ℝ²⁴)`) -/

/-- **Unconditional `SU(3)` positivity improving (`Y14`)** on `L²(ℝ²⁴)`. -/
theorem su3_ymK0_friedrichsResolvent_positivityImproving (g : ℝ) :
    ∀ f : L2d (3 * (3 ^ 2 - 1)), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive
        (friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) g (suNFabc 3 (by norm_num))) f) :=
  suN_ymK0_friedrichsResolvent_positivityImproving 3 (by norm_num) g

/-- **Unconditional `SU(3)` physical 1-Universe rest-frame (`k = 0`) excitation mass gap.** -/
theorem su3_ymK0Inner_exists_excited_form_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 3 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (3 ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧ HasK0InnerSimpleGroundState (3 ^ 2 - 1) g G.f μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ : L2d (3 * (3 ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * (3 ^ 2 - 1))) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * (3 ^ 2 - 1))) (y : L2d (3 * (3 ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y : L2d (3 * (3 ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y :=
  suN_ymK0Inner_exists_excited_form_gap 3 (by norm_num) hg

/-- **Unconditional `SU(3)` global-`SU(3)` colour-singlet sector excitation mass gap.** -/
theorem su3_ymK0Inner_singlet_excited_mass_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 3 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) g G.f)
    let A := ymK0InnerFriedrichsUSA (3 ^ 2 - 1) g G.f
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧
      ∃ ψ : A.domain, ∃ δ > 0,
        ‖(ψ : L2d (3 * (3 ^ 2 - 1)))‖ = 1 ∧
        A.op ψ = (μ : ℂ) • (ψ : L2d (3 * (3 ^ 2 - 1))) ∧
        L2Real (ψ : L2d (3 * (3 ^ 2 - 1))) ∧
        (∀ (d : Fin (3 ^ 2 - 1)) (t : ℝ),
          ymK0ColorFlowOp G d t (ψ : L2d (3 * (3 ^ 2 - 1))) = (ψ : L2d (3 * (3 ^ 2 - 1)))) ∧
        ∀ y : A.domain,
          inner ℂ (ψ : L2d (3 * (3 ^ 2 - 1))) (y : L2d (3 * (3 ^ 2 - 1))) = 0 →
            (μ + δ) * ‖(y : L2d (3 * (3 ^ 2 - 1)))‖ ^ 2 ≤ quadForm A.op y :=
  suN_ymK0Inner_singlet_excited_mass_gap 3 (by norm_num) hg

/-- **Unconditional `SU(3)` PVM spectral gap.** -/
theorem su3_ymK0InnerPvm_excited_spectral_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 3 (by norm_num)
    let R := friedrichsResolvent (ymK0PosSymOp (3 ^ 2 - 1) g G.f)
    let μ := ‖R‖⁻¹ - 1
    0 < μ ∧ ∃ δ > 0, (ymK0InnerPvm (3 ^ 2 - 1) g G.f).p (Set.Ioo μ (μ + δ)) = 0 :=
  suN_ymK0InnerPvm_excited_spectral_gap 3 (by norm_num) hg

end BookProof.YangMillsK0MassGap
