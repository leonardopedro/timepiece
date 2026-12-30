import BookProof.Qym.ChapterYangMillsMomContCutoff

/-!
# Hermite-moment growth for the compressed continuous-momentum Hamiltonian

This module ports the Hermite-ladder power and Taylor-partial-sum estimates of
`BookProof.Phi4.ChapterScalarSirkIntegration` to the continuous-momentum
`ymMomContModel`.  These are the first pieces of the unconditional `Y16b`
moment bound; they do not yet pass from the Taylor partial sums to the full
truncated flow.
-/

namespace BookProof.YangMillsMomContMoment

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
open BookProof.YangMillsMomContCutoff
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

set_option maxHeartbeats 1000000 in
-- reason: rewriting the compressed generator through the polynomial representation.
/-- The compressed generator increases the Hermite moment by one ladder step.
No window-membership hypothesis is needed: the generator applies the projection
first. -/
theorem ymMomCont_truncGen_le_ladder (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C m : ℕ) (x : L2d (3 + 3 * Nc)) :
    hn m (BookProof.BrstUnboundedLeakage.truncGen T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x) ≤
      ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
        hn (m + ymMomContLadderOrder Nc g fabc) x := by
  have hd : 0 < 3 + 3 * Nc := by omega
  set V := polyWindow (3 + 3 * Nc) C
  set hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  set y : L2d (3 + 3 * Nc) := projOp V x
  have hyV : y ∈ V := projOp_apply_mem V x
  have htrunc : BookProof.BrstUnboundedLeakage.truncGen T V hV x =
      projOp V (T.op ⟨y, hV hyV⟩) := by
    simp only [BookProof.BrstUnboundedLeakage.truncGen, y]
    rfl
  have hycore : y ∈ polyGaussCore (d := 3 + 3 * Nc) :=
    ymMomCont_polyWindow_le_core Nc C hyV
  let q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
    (coreRepPoly (d := 3 + 3 * Nc)).equiv.symm ⟨y, hycore⟩
  have hqval : y = pgLp q := (coreRepPoly (d := 3 + 3 * Nc)).coe_symm ⟨y, hycore⟩
  have hTy : T.op ⟨y, hV hyV⟩ = pgLp (ymMomContPolyHam Nc g fabc q) := by
    have hsub : (⟨y, hV hyV⟩ : T.domain) =
        ⟨pgLp q, ymMomCont_pgLp_mem_domain Nc g fabc T hext q⟩ :=
      Subtype.ext hqval
    rw [hsub]
    exact ymMomCont_T_op_pgLp Nc g fabc T hext q
  have hproj : hn m (projOp V (T.op ⟨y, hV hyV⟩)) ≤
      hn m (T.op ⟨y, hV hyV⟩) :=
    hn_projOp_polyWindow_le hd m C _
  have hlad : hn m (pgLp (ymMomContPolyHam Nc g fabc q)) ≤
      ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
        hn (m + ymMomContLadderOrder Nc g fabc) (pgLp q) :=
    hn_ymMomContPoly_le Nc g fabc m q
  have hproj2 : hn (m + ymMomContLadderOrder Nc g fabc) y ≤
      hn (m + ymMomContLadderOrder Nc g fabc) x :=
    hn_projOp_polyWindow_le hd (m + ymMomContLadderOrder Nc g fabc) C x
  calc hn m (BookProof.BrstUnboundedLeakage.truncGen T V hV x)
      = hn m (projOp V (T.op ⟨y, hV hyV⟩)) := by rw [htrunc]
    _ ≤ hn m (T.op ⟨y, hV hyV⟩) := hproj
    _ = hn m (pgLp (ymMomContPolyHam Nc g fabc q)) := by rw [hTy]
    _ ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
          hn (m + ymMomContLadderOrder Nc g fabc) (pgLp q) := hlad
    _ = ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
          hn (m + ymMomContLadderOrder Nc g fabc) y := by rw [hqval]
    _ ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
          hn (m + ymMomContLadderOrder Nc g fabc) x := by gcongr

set_option maxHeartbeats 1000000 in
-- reason: iterating the one-step ladder estimate over generator powers.
/-- The `n`-th power of the compressed generator obeys a `C`-uniform Hermite
moment bound: only the initial moment at the shifted index and the ladder
constants appear. -/
theorem ymMomCont_truncGen_pow_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C m n : ℕ) (x : L2d (3 + 3 * Nc)) :
    hn m (((BookProof.BrstUnboundedLeakage.truncGen T (polyWindow (3 + 3 * Nc) C)
      (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) ^ n) x) ≤
      (∏ j ∈ Finset.range n,
        ENNReal.ofReal (ymMomContLadderConst Nc g fabc
          (m + j * ymMomContLadderOrder Nc g fabc))) *
        hn (m + n * ymMomContLadderOrder Nc g fabc) x := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  let A : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hstep : ∀ n : ℕ, ((A ^ (n + 1)) x) = A ((A ^ n) x) := by
    intro n
    simp [pow_succ']
  have hmain : ∀ n m, hn m ((A ^ n) x) ≤
      (∏ j ∈ Finset.range n,
        ENNReal.ofReal (ymMomContLadderConst Nc g fabc
          (m + j * ymMomContLadderOrder Nc g fabc))) *
        hn (m + n * ymMomContLadderOrder Nc g fabc) x := by
    intro n
    induction n with
    | zero =>
        intro m
        simp
    | succ n ih =>
        intro m
        have h1 : hn m (A ((A ^ n) x)) ≤
            ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
              hn (m + ymMomContLadderOrder Nc g fabc) ((A ^ n) x) := by
          simpa [A, V, hV] using
            ymMomCont_truncGen_le_ladder Nc g fabc T hext C m ((A ^ n) x)
        have h2 := ih (m + ymMomContLadderOrder Nc g fabc)
        have hprod : ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
            (∏ j ∈ Finset.range n,
              ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                (m + ymMomContLadderOrder Nc g fabc +
                  j * ymMomContLadderOrder Nc g fabc))) =
            ∏ j ∈ Finset.range (n + 1),
              ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                (m + j * ymMomContLadderOrder Nc g fabc)) := by
          rw [Finset.prod_range_succ']
          have h0 : ENNReal.ofReal (ymMomContLadderConst Nc g fabc
              (m + 0 * ymMomContLadderOrder Nc g fabc)) =
              ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) := by
            congr 1
            simp
          rw [h0]
          have hshift : (∏ j ∈ Finset.range n,
              ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                (m + ymMomContLadderOrder Nc g fabc +
                  j * ymMomContLadderOrder Nc g fabc))) =
              ∏ j ∈ Finset.range n,
                ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                  (m + (j + 1) * ymMomContLadderOrder Nc g fabc)) := by
            apply Finset.prod_congr rfl
            intro j _
            congr 1
            ring_nf
          rw [hshift, mul_comm]
        have hexp : m + ymMomContLadderOrder Nc g fabc +
            n * ymMomContLadderOrder Nc g fabc =
            m + (n + 1) * ymMomContLadderOrder Nc g fabc := by ring
        rw [hstep n]
        calc hn m (A ((A ^ n) x))
            ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
                hn (m + ymMomContLadderOrder Nc g fabc) ((A ^ n) x) := h1
          _ ≤ ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
                ((∏ j ∈ Finset.range n,
                  ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                    (m + ymMomContLadderOrder Nc g fabc +
                      j * ymMomContLadderOrder Nc g fabc))) *
                  hn (m + ymMomContLadderOrder Nc g fabc +
                    n * ymMomContLadderOrder Nc g fabc) x) := by
                gcongr
          _ = (ENNReal.ofReal (ymMomContLadderConst Nc g fabc m) *
                ∏ j ∈ Finset.range n,
                  ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                    (m + ymMomContLadderOrder Nc g fabc +
                      j * ymMomContLadderOrder Nc g fabc))) *
                hn (m + ymMomContLadderOrder Nc g fabc +
                  n * ymMomContLadderOrder Nc g fabc) x := by rw [mul_assoc]
          _ = (∏ j ∈ Finset.range (n + 1),
                ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                  (m + j * ymMomContLadderOrder Nc g fabc))) *
                hn (m + (n + 1) * ymMomContLadderOrder Nc g fabc) x := by
                rw [hprod, hexp]
  simpa [A, V, hV] using hmain n m

set_option maxHeartbeats 2000000 in
-- reason: combining the finite Taylor partial sum with the C-uniform power bound.
/-- Every finite Taylor partial sum of the windowed trajectory has a `C`-uniform
Hermite moment bound, expressed through the initial moments at shifted indices and
the ladder constants. -/
theorem ymMomCont_window_taylorPartial_hn_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C m N : ℕ) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) C) (s : ℝ) :
    Real.sqrt (hn m (∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) •
          (((BookProof.BrstUnboundedLeakage.truncGen T (polyWindow (3 + 3 * Nc) C)
            (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) ^ n) x))).toReal ≤
      ∑ n ∈ Finset.range N, (|s| ^ n / (n.factorial : ℝ)) *
        Real.sqrt ((∏ j ∈ Finset.range n,
          ENNReal.ofReal (ymMomContLadderConst Nc g fabc
            (m + j * ymMomContLadderOrder Nc g fabc))) *
          hn (m + n * ymMomContLadderOrder Nc g fabc) x).toReal := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  let A : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hmem : ∀ n ∈ Finset.range N, ((A ^ n) x) ∈ V := by
    intro n _
    have hA_mem : ∀ y : L2d (3 + 3 * Nc), A y ∈ V := by
      intro y
      change projOp V (opProj T V hV y) ∈ V
      exact projOp_apply_mem V _
    have hpow : ∀ n : ℕ, ((A ^ n) x) ∈ V := by
      intro n
      induction n with
      | zero => simpa [A] using hx
      | succ n ih =>
          rw [pow_succ']
          exact hA_mem _
    exact hpow n
  have hlin := sqrt_hn_sum_smul_le (d := 3 + 3 * Nc) (by omega) m C
    (Finset.range N)
    (fun n => (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)))
    (fun n => ((A ^ n) x)) hmem
  have hterm : ∀ n ∈ Finset.range N,
      ‖((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)‖ *
          Real.sqrt (hn m ((A ^ n) x)).toReal ≤
        (|s| ^ n / (n.factorial : ℝ)) *
          Real.sqrt ((∏ j ∈ Finset.range n,
            ENNReal.ofReal (ymMomContLadderConst Nc g fabc
              (m + j * ymMomContLadderOrder Nc g fabc))) *
            hn (m + n * ymMomContLadderOrder Nc g fabc) x).toReal := by
    intro n hnN
    have hpow := ymMomCont_truncGen_pow_le Nc g fabc T hext C m n x
    have hpow' : hn m ((A ^ n) x) ≤
        (∏ j ∈ Finset.range n,
          ENNReal.ofReal (ymMomContLadderConst Nc g fabc
            (m + j * ymMomContLadderOrder Nc g fabc))) *
          hn (m + n * ymMomContLadderOrder Nc g fabc) x := by
      simpa [A, V, hV] using hpow
    have hfinprod : (∏ j ∈ Finset.range n,
        ENNReal.ofReal (ymMomContLadderConst Nc g fabc
          (m + j * ymMomContLadderOrder Nc g fabc))) ≠ ⊤ :=
      ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
    have hfinx : hn (m + n * ymMomContLadderOrder Nc g fabc) x ≠ ⊤ :=
      hn_ne_top_of_mem_polyWindow (d := 3 + 3 * Nc) (by omega) _ C
        (by simpa using hx)
    have hfin : (∏ j ∈ Finset.range n,
        ENNReal.ofReal (ymMomContLadderConst Nc g fabc
          (m + j * ymMomContLadderOrder Nc g fabc))) *
        hn (m + n * ymMomContLadderOrder Nc g fabc) x ≠ ⊤ :=
      ENNReal.mul_ne_top hfinprod hfinx
    have hsqrt : Real.sqrt (hn m ((A ^ n) x)).toReal ≤
        Real.sqrt ((∏ j ∈ Finset.range n,
          ENNReal.ofReal (ymMomContLadderConst Nc g fabc
            (m + j * ymMomContLadderOrder Nc g fabc))) *
          hn (m + n * ymMomContLadderOrder Nc g fabc) x).toReal :=
      Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin hpow')
    have hnormc : ‖((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)‖ =
        |s| ^ n / (n.factorial : ℝ) := by
      rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    simpa [A, V, hV, hnormc] using
      mul_le_mul_of_nonneg_left hsqrt (norm_nonneg
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)))
  refine hlin.trans ?_
  exact Finset.sum_le_sum hterm

/-! ## Limit passage to the windowed flow -/

/-- Lower semicontinuity of the Hermite moment under norm convergence. -/
theorem hn_le_of_tendsto {d : ℕ} (m : ℕ) {v : ℕ → L2d d} {y : L2d d}
    (hv : Tendsto v atTop (𝓝 y)) {R : ℝ≥0∞} (hR : ∀ k, hn m (v k) ≤ R) :
    hn m y ≤ R := by
  rw [hn, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hterm : ∀ a ∈ s,
      Tendsto (fun k : ℕ => wt m a * ‖coef a (v k)‖ₑ ^ 2) atTop
        (𝓝 (wt m a * ‖coef a y‖ₑ ^ 2)) := by
    intro a _
    have hin : Continuous fun k : L2d d => coef a k :=
      (innerSL ℂ (hermiteMvLp a)).continuous
    have h1 : Continuous fun k : L2d d => ENNReal.ofReal (‖coef a k‖ ^ 2) :=
      ENNReal.continuous_ofReal.comp ((continuous_norm.comp hin).pow 2)
    have h1' : Continuous fun k : L2d d => ‖coef a k‖ₑ ^ 2 := by
      refine h1.congr fun k => ?_
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    have hwt : wt m a ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have h2 : Continuous fun k : L2d d => wt m a * ‖coef a k‖ₑ ^ 2 :=
      (ENNReal.continuous_const_mul hwt).comp h1'
    exact (h2.tendsto y).comp hv
  have hfin : Tendsto (fun k : ℕ => ∑ a ∈ s, wt m a * ‖coef a (v k)‖ₑ ^ 2) atTop
      (𝓝 (∑ a ∈ s, wt m a * ‖coef a y‖ₑ ^ 2)) :=
    tendsto_finset_sum s hterm
  exact le_of_tendsto hfin (Eventually.of_forall fun k =>
    (ENNReal.sum_le_tsum s).trans (hR k))

set_option maxHeartbeats 4000000 in
-- reason: rewriting the truncated flow through the exponential series.
/-- The Taylor partial sums of the windowed flow converge in norm to the flow. -/
theorem ymMomCont_window_taylorPartial_tendsto (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) (s : ℝ) (x : L2d (3 + 3 * Nc)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) •
          (((BookProof.BrstUnboundedLeakage.truncGen T (polyWindow (3 + 3 * Nc) C)
            (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) ^ n) x))
      atTop (𝓝 (flow (BookProof.BrstUnboundedLeakage.truncGen T
        (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x)) := by
  set V := polyWindow (3 + 3 * Nc) C
  set hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  let A : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) :=
    BookProof.BrstUnboundedLeakage.truncGen T V hV
  let Z : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) := s • ((-Complex.I) • A)
  have hZ : Z = ((-Complex.I * (s : ℂ))) • A := by
    change s • ((-Complex.I) • A) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    exact congrArg (fun c : ℂ => c • A) (mul_comm _ _)
  let E := L2d (3 + 3 * Nc)
  have hser : HasSum (fun n => ((n.factorial : ℂ)⁻¹) • ((Z ^ n) x))
      (flow A s x) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ)
      (𝔸 := E →L[ℂ] E) Z
    have h1 : HasSum (fun n => ((n.factorial : ℂ)⁻¹) • Z ^ n)
        (NormedSpace.exp Z) := by
      have hfun : (fun n => (NormedSpace.expSeries ℂ (E →L[ℂ] E) n) (fun _ => Z)) =
          fun n => ((n.factorial : ℂ)⁻¹) • Z ^ n := by
        funext n
        exact NormedSpace.expSeries_apply_eq Z n
      rwa [hfun] at h0
    have h2 := ContinuousLinearMap.hasSum
      ((ContinuousLinearMap.apply ℂ E) x) h1
    have h2' : HasSum (fun n => ((n.factorial : ℂ)⁻¹) • ((Z ^ n) x))
        ((NormedSpace.exp Z) x) := by
      simpa [ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.apply_apply] using h2
    have hflow : (NormedSpace.exp Z) x = flow A s x := by
      simp only [flow, Z]
    rwa [hflow] at h2'
  have hterms : ∀ n : ℕ,
      ((n.factorial : ℂ)⁻¹) • ((Z ^ n) x) =
      (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((A ^ n) x) := by
    intro n
    rw [hZ, smul_pow, ContinuousLinearMap.smul_apply]
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hser' : HasSum (fun n : ℕ =>
      (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((A ^ n) x))
      (flow A s x) := by
    have hfun : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((Z ^ n) x)) =
        fun n : ℕ => (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((A ^ n) x) := by
      funext n
      exact hterms n
    rwa [hfun] at hser
  simpa [A, V, hV] using hser'.tendsto_sum_nat

/-- A vector annihilated by the generator is fixed by its flow. -/
lemma flow_apply_eq_self_of_apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) {y : E} (hy : A y = 0) (s : ℝ) : flow A s y = y := by
  set Z0 : E →L[ℂ] E := s • ((-Complex.I) • A)
  have hZy : Z0 y = 0 := by simp [Z0, hy]
  have hpow : ∀ n : ℕ, n ≠ 0 → (Z0 ^ n) y = 0 := by
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n =>
        rw [pow_succ, ContinuousLinearMap.mul_apply, hZy]
        simp
  have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (𝔸 := E →L[ℂ] E) Z0
  have h1 : HasSum (fun n => (n.factorial : ℂ)⁻¹ • Z0 ^ n) (NormedSpace.exp Z0) := by
    have hfun : (fun n => (NormedSpace.expSeries ℂ (E →L[ℂ] E) n) (fun _ => Z0)) =
        fun n => (n.factorial : ℂ)⁻¹ • Z0 ^ n := by
      funext n
      exact NormedSpace.expSeries_apply_eq Z0 n
    rwa [hfun] at h0
  have h2 := ContinuousLinearMap.hasSum ((ContinuousLinearMap.apply ℂ E) y) h1
  have h2' : HasSum (fun n => ((n.factorial : ℂ)⁻¹) • ((Z0 ^ n) y))
      ((NormedSpace.exp Z0) y) := by
    simpa [ContinuousLinearMap.smul_apply, ContinuousLinearMap.apply_apply] using h2
  have hfun : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((Z0 ^ n) y)) =
      fun n : ℕ => if n = 0 then y else 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, hpow n hn]
  have hdelta : HasSum (fun n : ℕ => if n = 0 then y else 0) y :=
    hasSum_ite_eq (0 : ℕ) y
  have heq : (NormedSpace.exp Z0) y = y := by
    rw [hfun] at h2'
    exact h2'.unique hdelta
  have hflow : flow A s y = (NormedSpace.exp Z0) y := by
    simp only [flow, Z0]
  rw [hflow, heq]

/-- The truncated generator depends on the input only through its projected part. -/
lemma truncGen_apply_eq_apply_projOp {d : ℕ} (T : UnboundedSelfAdjoint (L2d d))
    (V : Submodule ℂ (L2d d)) [FiniteDimensional ℂ V] (hV : V ≤ T.domain) (x : L2d d) :
    BookProof.BrstUnboundedLeakage.truncGen T V hV x =
      BookProof.BrstUnboundedLeakage.truncGen T V hV (projOp V x) := by
  rw [show BookProof.BrstUnboundedLeakage.truncGen T V hV x =
      projOp V (opProj T V hV x) from rfl,
    show BookProof.BrstUnboundedLeakage.truncGen T V hV (projOp V x) =
      projOp V (opProj T V hV (projOp V x)) from rfl]
  have h1 : opProj T V hV (projOp V x) = opProj T V hV x := by
    rw [opProj_apply, opProj_apply]
    congr 1
    apply Subtype.ext
    exact projOp_eq_self_of_mem V (projOp_apply_mem V x)
  rw [h1]

/-- The windowed flow splits into the projected retained flow plus the fixed discarded
part. -/
lemma flow_truncGen_eq_projOp_add {d : ℕ} (T : UnboundedSelfAdjoint (L2d d))
    (V : Submodule ℂ (L2d d)) [FiniteDimensional ℂ V] (hV : V ≤ T.domain) (s : ℝ) (x : L2d d) :
    flow (BookProof.BrstUnboundedLeakage.truncGen T V hV) s x =
      flow (BookProof.BrstUnboundedLeakage.truncGen T V hV) s (projOp V x) +
        (x - projOp V x) := by
  have hsplit : x = projOp V x + (x - projOp V x) := by abel
  conv_lhs => rw [hsplit]
  rw [map_add]
  congr 1
  apply flow_apply_eq_self_of_apply_eq_zero
  rw [map_sub]
  have h := truncGen_apply_eq_apply_projOp T V hV x
  rw [h, sub_self]

/-- A windowed trajectory with a smaller window lies in any larger polynomial window. -/
lemma ymMomContWindowTrajectory_mem_of_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (x : L2d (3 + 3 * Nc)) (C C0 : ℕ) (s : ℝ)
    (hC : C ≤ C0) (hx0 : x ∈ polyWindow (3 + 3 * Nc) C0) :
    ymMomContWindowTrajectory Nc g fabc T hext x C s ∈ polyWindow (3 + 3 * Nc) C0 := by
  set V := polyWindow (3 + 3 * Nc) C
  have hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  set A := BookProof.BrstUnboundedLeakage.truncGen T V hV
  have hdec := flow_truncGen_eq_projOp_add T V hV s x
  have hflow_part : flow A s (projOp V x) ∈ V :=
    flow_truncGen_mem T V hV s (projOp_apply_mem V x)
  have hp0 : projOp V x ∈ polyWindow (3 + 3 * Nc) C0 :=
    polyWindow_mono hC (projOp_apply_mem V x)
  have hrest : x - projOp V x ∈ polyWindow (3 + 3 * Nc) C0 :=
    Submodule.sub_mem _ hx0 hp0
  have hsum : flow A s (projOp V x) + (x - projOp V x) ∈
      polyWindow (3 + 3 * Nc) C0 :=
    Submodule.add_mem _ (polyWindow_mono hC hflow_part) hrest
  have htraj : ymMomContWindowTrajectory Nc g fabc T hext x C s = flow A s x := rfl
  rw [htraj, hdec]
  exact hsum

set_option maxHeartbeats 8000000 in
-- reason: combining the Taylor partial-sum limit with the lower-semicontinuity step.
/-- If the Taylor moment majorant is summable for a polynomial initial state, then
the windowed trajectory family satisfies the uniform-weighted Hermite moment
bound (with an explicit constant). -/
theorem ymMomCont_window_isUniformMomentBound_of_summable (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (x : L2d (3 + 3 * Nc)) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (C0 : ℕ) (hx0 : x ∈ polyWindow (3 + 3 * Nc) C0)
    (hsum : Summable fun n =>
        (t ^ n / (n.factorial : ℝ)) *
          Real.sqrt ((∏ j ∈ Finset.range n,
            ENNReal.ofReal (ymMomContLadderConst Nc g fabc
              (2 * k + ymMomContLadderOrder Nc g fabc +
                j * ymMomContLadderOrder Nc g fabc))) *
            hn (2 * k + ymMomContLadderOrder Nc g fabc +
                n * ymMomContLadderOrder Nc g fabc) x).toReal) :
    ∃ M : ℝ, 0 ≤ M ∧ IsUniformYMWindowMomentBound Nc g fabc T hext x k t M := by
  let gfun : ℕ → ℝ := fun n =>
    (t ^ n / (n.factorial : ℝ)) *
      Real.sqrt ((∏ j ∈ Finset.range n,
        ENNReal.ofReal (ymMomContLadderConst Nc g fabc
          (2 * k + ymMomContLadderOrder Nc g fabc +
            j * ymMomContLadderOrder Nc g fabc))) *
        hn (2 * k + ymMomContLadderOrder Nc g fabc +
            n * ymMomContLadderOrder Nc g fabc) x).toReal
  have hgnonneg : ∀ n, 0 ≤ gfun n := by
    intro n
    exact mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)
  have hsum' : Summable gfun := hsum
  set S : ℝ := ∑' n, gfun n
  have hSnonneg : 0 ≤ S := tsum_nonneg hgnonneg
  have hmain : ∀ C : ℕ, 4 ≤ C → C0 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymMomContLadderOrder Nc g fabc)
        (ymMomContWindowTrajectory Nc g fabc T hext x C s) ≤
        ENNReal.ofReal (S ^ 2) := by
    intro C hC hC0 s hs
    set V := polyWindow (3 + 3 * Nc) C
    have hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
    set A : L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc) :=
      BookProof.BrstUnboundedLeakage.truncGen T V hV
    have hx : x ∈ polyWindow (3 + 3 * Nc) C := polyWindow_mono hC0 hx0
    have hmemA : ∀ y : L2d (3 + 3 * Nc), A y ∈ V := by
      intro y
      change projOp V (opProj T V hV y) ∈ V
      exact projOp_apply_mem V _
    have hN : ∀ N : ℕ,
        hn (2 * k + ymMomContLadderOrder Nc g fabc)
          (∑ n ∈ Finset.range N,
          (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((A ^ n) x)) ≤
        ENNReal.ofReal (S ^ 2) := by
      intro N
      set yN := ∑ n ∈ Finset.range N,
        (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((A ^ n) x)
      have hpow_mem : ∀ n : ℕ, ((A ^ n) x) ∈ V := by
        intro n
        cases n with
        | zero => simpa using hx
        | succ n =>
            rw [pow_succ']
            change A ((A ^ n) x) ∈ V
            exact hmemA _
      have hyN_mem : yN ∈ V :=
        Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hpow_mem n)
      have hfin : hn (2 * k + ymMomContLadderOrder Nc g fabc) yN ≠ ⊤ :=
        hn_ne_top_of_mem_polyWindow (by omega) _ C hyN_mem
      have htb := ymMomCont_window_taylorPartial_hn_le Nc g fabc T hext C
        (2 * k + ymMomContLadderOrder Nc g fabc) N hx s
      have htb' : Real.sqrt (hn (2 * k + ymMomContLadderOrder Nc g fabc) yN).toReal ≤
          ∑ n ∈ Finset.range N, (|s| ^ n / (n.factorial : ℝ)) *
            Real.sqrt ((∏ j ∈ Finset.range n,
              ENNReal.ofReal (ymMomContLadderConst Nc g fabc
                (2 * k + ymMomContLadderOrder Nc g fabc +
                  j * ymMomContLadderOrder Nc g fabc))) *
              hn (2 * k + ymMomContLadderOrder Nc g fabc +
                  n * ymMomContLadderOrder Nc g fabc) x).toReal := by
        simpa [yN, A, V, hV] using htb
      have hboundN :
          Real.sqrt (hn (2 * k + ymMomContLadderOrder Nc g fabc) yN).toReal ≤ S := by
        refine htb'.trans ?_
        refine (Finset.sum_le_sum fun n _n => ?_).trans
          (hsum'.sum_le_tsum (Finset.range N) (fun n _ => hgnonneg n))
        have hsn : |s| ^ n ≤ t ^ n :=
          pow_le_pow_left₀ (abs_nonneg s) (by rw [abs_of_nonneg hs.1]; exact hs.2) n
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hsn (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _)
      have hreal : (hn (2 * k + ymMomContLadderOrder Nc g fabc) yN).toReal ≤ S ^ 2 := by
        have hsq : Real.sqrt (hn (2 * k + ymMomContLadderOrder Nc g fabc) yN).toReal ^ 2 =
            (hn (2 * k + ymMomContLadderOrder Nc g fabc) yN).toReal :=
          Real.sq_sqrt ENNReal.toReal_nonneg
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hboundN 2
        rwa [hsq] at this
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal
    have htend := ymMomCont_window_taylorPartial_tendsto Nc g fabc T hext C s x
    have hlim : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range N,
          (((-Complex.I * (s : ℂ)) ^ n) / (n.factorial : ℂ)) • ((A ^ n) x))
        atTop (𝓝 (flow A s x)) := by
      simpa [A, V, hV] using htend
    have hres := hn_le_of_tendsto (2 * k + ymMomContLadderOrder Nc g fabc) hlim hN
    simpa [ymMomContWindowTrajectory, A, V, hV] using hres
  have hlow : ∀ C : ℕ, 4 ≤ C → ¬ C0 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymMomContLadderOrder Nc g fabc)
        (ymMomContWindowTrajectory Nc g fabc T hext x C s) ≤
        ENNReal.ofReal ((C0 + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc) *
          ‖x‖ ^ 2) := by
    intro C hC hlt s hs
    have hC0le : C ≤ C0 := le_of_lt (Nat.lt_of_not_ge hlt)
    have htraj_mem : ymMomContWindowTrajectory Nc g fabc T hext x C s ∈
        polyWindow (3 + 3 * Nc) C0 :=
      ymMomContWindowTrajectory_mem_of_le Nc g fabc T hext x C C0 s hC0le hx0
    have hbase := hn_polyWindow_le (d := 3 + 3 * Nc) (by omega)
      (2 * k + ymMomContLadderOrder Nc g fabc) C0 htraj_mem
    rw [hn_zero_eq] at hbase
    have hnorm : ‖ymMomContWindowTrajectory Nc g fabc T hext x C s‖ = ‖x‖ := by
      change ‖flow (BookProof.BrstUnboundedLeakage.truncGen T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) s x‖ = ‖x‖
      exact norm_flow_apply (truncGen_isSelfAdjoint T _ _) s x
    have hcast : (((C0 + 1 : ℕ) : ℝ≥0∞) ^ (2 * k + ymMomContLadderOrder Nc g fabc)) =
        ENNReal.ofReal ((C0 + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc)) := by
      have h1 : ((C0 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C0 + 1 : ℕ) : ℝ) := by
        rw [ENNReal.ofReal_natCast]
      rw [h1, ← ENNReal.ofReal_pow (by positivity)]
      norm_num
    calc hn (2 * k + ymMomContLadderOrder Nc g fabc)
          (ymMomContWindowTrajectory Nc g fabc T hext x C s)
        ≤ (((C0 + 1 : ℕ) : ℝ≥0∞) ^ (2 * k + ymMomContLadderOrder Nc g fabc)) *
            ENNReal.ofReal (‖ymMomContWindowTrajectory Nc g fabc T hext x C s‖ ^ 2) :=
          hbase
      _ = ENNReal.ofReal ((C0 + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc) *
            ‖ymMomContWindowTrajectory Nc g fabc T hext x C s‖ ^ 2) := by
          rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((C0 + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc) *
            ‖x‖ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hnorm]
  set M0 : ℝ := Real.sqrt ((C0 + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc) *
    ‖x‖ ^ 2)
  have hM0nonneg : 0 ≤ M0 := Real.sqrt_nonneg _
  have hM0sq : M0 ^ 2 = (C0 + 1 : ℝ) ^ (2 * k + ymMomContLadderOrder Nc g fabc) *
      ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨max S M0, le_trans hSnonneg (le_max_left S M0), ?_⟩
  intro C hC s hs
  by_cases hC0le : C0 ≤ C
  · have hb := hmain C hC hC0le s hs
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ hSnonneg (le_max_left S M0) 2
  · have hb := hlow C hC hC0le s hs
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hM0sq]
    exact pow_le_pow_left₀ hM0nonneg (le_max_right S M0) 2

end

end BookProof.YangMillsMomContMoment
