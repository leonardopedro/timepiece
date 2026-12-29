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

end

end BookProof.YangMillsMomContMoment
