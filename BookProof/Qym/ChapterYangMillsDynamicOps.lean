import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsCoreComparison
import BookProof.Qym.ChapterYangMillsQuarticEntry
import BookProof.Qym.ChapterYangMillsSpectralPvm
import BookProof.ChapterNonnegSemigroupGenerator
import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.Phi4.ChapterScalarWindows
import BookProof.Toolbox.ChapterHermiteLadderOrder

/-!
# Dynamical error operations for the Yang–Mills Friedrichs flow (`Y8`)

Workstream `Y8` of `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`.  This module transfers the
PHI4 dynamical error toolkit to the gauge-fixed Yang–Mills Hamiltonian on
`L²(ℝ⁹⁹)`:

* reality of `ymPoly` gives the inner time reversal
  `ymInnerStoneFlow fabc (-τ) ψ = conjL2 99 (ymInnerStoneFlow fabc τ ψ)` on
  real-symmetric seeds;
* the signed Duhamel `.T` amplitude bound for the Yang–Mills inner flow;
* the degree-`+4` polynomial-window boundary band for `ymPoly`;
* the vector-specific Hermite cutoff rate `O((C + 1)⁻ᵏ t)` from a uniform
  weighted Hermite moment bound;
* the real-shift `C = 1` Euclidean contraction `e^{-τ H}` built through the
  inner and outer Borel functional calculi.

No mass gap, continuum limit, or global existence is claimed.
-/

namespace BookProof.YangMillsDynamicOps

open Complex MvPolynomial
open scoped InnerProductSpace ENNReal
open BookProof.YangMillsHermite
open BookProof.YangMillsAbelianEsa
open BookProof.YangMillsBandBounds
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsFriedrichsFlow
open BookProof.YangMillsSpectralPvm
open BookProof.YangMillsCoreComparison
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsQuarticEntry
open BookProof.HermiteProductCore
open BookProof.FarisLavine
open BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.StoneBridge
open BookProof.FriedrichsCanonical
open BookProof.FriedrichsExtension
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleySpectralModel
open BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.NonnegSemigroup
open BookProof.PositiveSquareRoot
open BookProof.SecondQuantizationFriedrichs
open BookProof.Phi4
open BookProof.BrstUnboundedLeakage
open BookProof.BrstLeakage
open BookProof.HermiteLadder
open BookProof.DegreeEnumeration
open BookProof.HermiteGalerkin
open BookProof.HermiteProductBasis
open BookProof.HashimotoShiftInvert
open BookProof.SirkSingleTime
open BookProof.ChapterSirkCrouzeixNumericalRange
open BookProof.ChapterNumericalRangeCrouzeix
open BookProof.ChapterSirkEndToEnd
open BookProof.ChapterSirkTruncation
open BookProof.ChapterH9
open BookProof.ChapterH4
open BookProof.ChapterSirkSpectralGeometry

noncomputable section

/-! ## Reality of the polynomial Yang–Mills operator -/

set_option maxHeartbeats 1000000 in
-- conjugation on `mulOp` expands two polynomial sums and needs extra elaboration beats
private theorem starP_mulOp (f p : MvPolynomial (Fin 99) ℂ) :
    starP (mulOp f p) = mulOp (starP f) (starP p) := by
  rw [mulOp_apply, mulOp_apply, starP_mul]

set_option maxHeartbeats 4000000 in
-- the polynomial sum over `magPoly` needs extra elaboration beats
theorem starP_ymPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (p : MvPolynomial (Fin 99) ℂ) :
    starP (ymPoly fabc p) = ymPoly fabc (starP p) := by
  rw [ymPoly_apply, ymPoly_apply, starP_real_smul, starP_add]
  congr 1
  rw [starP_sum, starP_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    exact BookProof.Phi4.starP_momOp_momOp 99 (BookProof.YangMillsAbelianEsa.ymMomIdx m) p
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [starP_mulOp, starP_mulOp]
    have hreal := realCoeff_magPoly fabc (decodeSpace m) (decodeColor m)
    change starP (magPoly fabc (decodeSpace m) (decodeColor m)) =
      magPoly fabc (decodeSpace m) (decodeColor m) at hreal
    rw [hreal]

theorem ymHamiltonian_pgLp (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (p : MvPolynomial (Fin 99) ℂ) :
    ymHamiltonian (coreRepPoly 99) fabc ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (ymPoly fabc p) := by
  rw [ymHamiltonian_eq_subtype_comp_op (coreRepPoly 99) fabc]
  change ((coreRepPoly 99).op (ymPoly fabc)
    ⟨pgLp p, pgLp_mem_core p⟩ : L2d 99) = pgLp (ymPoly fabc p)
  exact congrArg (fun x : polyGaussCore (d := 99) => (x : L2d 99))
    (op_pgLp_d (ymPoly fabc) p)

/-! ## Complex conjugation and time reversal of the inner flow -/

theorem conjL2_ymHamiltonian_pgLp (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (p : MvPolynomial (Fin 99) ℂ) :
    conjL2 99 (ymHamiltonian (coreRepPoly 99) fabc
        ⟨pgLp p, pgLp_mem_core p⟩) =
      ymHamiltonian (coreRepPoly 99) fabc
        ⟨pgLp (starP p), pgLp_mem_core (starP p)⟩ := by
  rw [ymHamiltonian_pgLp, conjL2_pgLp, ymHamiltonian_pgLp, starP_ymPoly]

theorem conjL2_mem_ymOpGraph (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (v : polyGaussCore (d := 99)) :
    (conjL2 99 (v : L2d 99),
        conjL2 99 (ymHamiltonian (coreRepPoly 99) fabc v)) ∈
      opGraph (ymHamiltonian (coreRepPoly 99) fabc) := by
  obtain ⟨p, hp⟩ := v.2
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hv
  refine ⟨⟨pgLp (starP p), pgLp_mem_core (starP p)⟩, ?_⟩
  refine Prod.ext (conjL2_pgLp 99 p).symm ?_
  exact (conjL2_ymHamiltonian_pgLp fabc p).symm

theorem conjL2_mem_ymClGraph (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {p : L2d 99 × L2d 99}
    (hp : p ∈ clGraph (ymHamiltonian (coreRepPoly 99) fabc)) :
    (conjL2 99 p.1, conjL2 99 p.2) ∈
      clGraph (ymHamiltonian (coreRepPoly 99) fabc) := by
  have hcont : Continuous fun q : L2d 99 × L2d 99 =>
      (conjL2 99 q.1, conjL2 99 q.2) := by
    refine Continuous.prodMk ?_ ?_
    · exact (conjL2CLM 99).continuous.comp continuous_fst
    · exact (conjL2CLM 99).continuous.comp continuous_snd
  have hclosed : IsClosed {q : L2d 99 × L2d 99 |
      (conjL2 99 q.1, conjL2 99 q.2) ∈
        clGraph (ymHamiltonian (coreRepPoly 99) fabc)} :=
    (clGraph_isClosed (ymHamiltonian (coreRepPoly 99) fabc)).preimage hcont
  have hsub : ∀ v : polyGaussCore (d := 99),
      ((v : L2d 99), ymHamiltonian (coreRepPoly 99) fabc v) ∈
        {q : L2d 99 × L2d 99 |
          (conjL2 99 q.1, conjL2 99 q.2) ∈
            clGraph (ymHamiltonian (coreRepPoly 99) fabc)} := by
    intro v
    exact opGraph_le_clGraph (ymHamiltonian (coreRepPoly 99) fabc)
      (conjL2_mem_ymOpGraph fabc v)
  exact clGraph_subset_of_isClosed hclosed hsub hp

theorem conjL2_mem_ymClDom (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {x : L2d 99} (hx : x ∈ clDom (ymHamiltonian (coreRepPoly 99) fabc)) :
    conjL2 99 x ∈ clDom (ymHamiltonian (coreRepPoly 99) fabc) := by
  rw [mem_clDom_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨conjL2 99 y, conjL2_mem_ymClGraph fabc hy⟩

theorem conjL2_ymClExt (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : clDom (ymHamiltonian (coreRepPoly 99) fabc)) :
    conjL2 99 (clExt (ymHamiltonian (coreRepPoly 99) fabc)
        (polyGaussCore_dense (d := 99))
        (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) x) =
      clExt (ymHamiltonian (coreRepPoly 99) fabc)
        (polyGaussCore_dense (d := 99))
        (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc)
        ⟨conjL2 99 (x : L2d 99), conjL2_mem_ymClDom fabc x.2⟩ := by
  rw [clExt_apply, clExt_apply]
  have hmem : (conjL2 99 (x : L2d 99),
      conjL2 99 (clFun (ymHamiltonian (coreRepPoly 99) fabc) x)) ∈
        clGraph (ymHamiltonian (coreRepPoly 99) fabc) :=
    conjL2_mem_ymClGraph fabc
      (clFun_spec (ymHamiltonian (coreRepPoly 99) fabc) x)
  exact (clFun_unique (polyGaussCore_dense (d := 99))
    (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) hmem).symm

theorem isSelfAdjointExtension_ymClExt (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    IsSelfAdjointExtension (ymHamiltonian (coreRepPoly 99) fabc)
      (clExt (ymHamiltonian (coreRepPoly 99) fabc)
        (polyGaussCore_dense (d := 99))
        (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc)) :=
  ⟨fun v => ⟨coe_mem_clDom (ymHamiltonian (coreRepPoly 99) fabc) v,
      clExt_extends (ymHamiltonian (coreRepPoly 99) fabc) _
        (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) v⟩,
    clExt_symmetricOn (ymHamiltonian (coreRepPoly 99) fabc) _
      (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc),
    clExt_selfAdjointCriterion (ymHamiltonian (coreRepPoly 99) fabc) _
      (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) (ym_h_esa fabc)⟩

theorem ymInnerStoneFlow_isSelfAdjointExtension
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    IsSelfAdjointExtension (ymHamiltonian (coreRepPoly 99) fabc)
      (ymInnerFriedrichsUSA fabc).op :=
  isSelfAdjointExtension_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension (ymPosSymOp fabc)
      (ymPosSymOp_dense fabc))

theorem conjL2_extension_intertwines (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {Dom : Submodule ℂ (L2d 99)}
    {A : Dom →ₗ[ℂ] L2d 99}
    (hext : IsSelfAdjointExtension (ymHamiltonian (coreRepPoly 99) fabc) A) :
    (∀ x : Dom, conjL2 99 (x : L2d 99) ∈ Dom) ∧
      (∀ (x : Dom) (hx : conjL2 99 (x : L2d 99) ∈ Dom),
        conjL2 99 (A x) = A ⟨conjL2 99 (x : L2d 99), hx⟩) := by
  have hdense := polyGaussCore_dense (d := 99)
  have hsym := ymHamiltonian_symmetricOn (coreRepPoly 99) fabc
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (ym_h_esa fabc)
    hext (isSelfAdjointExtension_ymClExt fabc)
  constructor
  · intro x
    have hxcl : (x : L2d 99) ∈ clDom (ymHamiltonian (coreRepPoly 99) fabc) := by
      rw [← hdom]
      exact x.2
    have hc := conjL2_mem_ymClDom fabc hxcl
    simpa [hdom] using hc
  · intro x hx
    have hxcl : (x : L2d 99) ∈ clDom (ymHamiltonian (coreRepPoly 99) fabc) := by
      rw [← hdom]
      exact x.2
    have hxccl : conjL2 99 (x : L2d 99) ∈
        clDom (ymHamiltonian (coreRepPoly 99) fabc) := by
      rw [← hdom]
      exact hx
    have hTx := hval (x : L2d 99) x.2 hxcl
    have hTCx := hval (conjL2 99 (x : L2d 99)) hx hxccl
    rw [hTx, hTCx]
    exact conjL2_ymClExt fabc ⟨(x : L2d 99), hxcl⟩

theorem conjL2_ymInner_extension_intertwines
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    (∀ x : (ymInnerFriedrichsUSA fabc).domain,
        conjL2 99 (x : L2d 99) ∈ (ymInnerFriedrichsUSA fabc).domain) ∧
      (∀ (x : (ymInnerFriedrichsUSA fabc).domain)
          (hx : conjL2 99 (x : L2d 99) ∈ (ymInnerFriedrichsUSA fabc).domain),
        conjL2 99 ((ymInnerFriedrichsUSA fabc).op x) =
          (ymInnerFriedrichsUSA fabc).op
            ⟨conjL2 99 (x : L2d 99), hx⟩) :=
  conjL2_extension_intertwines fabc
    (ymInnerStoneFlow_isSelfAdjointExtension fabc)

noncomputable def conjTimeFlowCLM (T : UnboundedSelfAdjoint (L2d 99)) (t : ℝ) :
    L2d 99 →L[ℂ] L2d 99 :=
  (({ toFun := fun x => conjL2 99 (T.stoneU (-t) (conjL2 99 x))
      map_add' := fun x y => by
        rw [conjL2_add, map_add, conjL2_add]
      map_smul' := fun c x => by
        rw [conjL2_smul, map_smul, conjL2_smul, Complex.conj_conj]
        simp } :
      L2d 99 →ₗ[ℂ] L2d 99)).mkContinuous 1 fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjL2, T.norm_stoneU_apply, one_mul]
    exact le_rfl

@[simp] theorem conjTimeFlowCLM_apply (T : UnboundedSelfAdjoint (L2d 99)) (t : ℝ)
    (x : L2d 99) :
    conjTimeFlowCLM T t x = conjL2 99 (T.stoneU (-t) (conjL2 99 x)) := rfl

set_option maxHeartbeats 1000000 in
-- time-reversed flow derivative on the core needs extra elaboration beats
theorem conjTimeFlow_hasDerivAt_core (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (T : UnboundedSelfAdjoint (L2d 99))
    (hext : IsSelfAdjointExtension (ymHamiltonian (coreRepPoly 99) fabc) T.op)
    (x : polyGaussCore (d := 99)) (t : ℝ) :
    ∃ h : conjTimeFlowCLM T t (x : L2d 99) ∈ T.domain,
      HasDerivAt (fun s : ℝ => conjTimeFlowCLM T s (x : L2d 99))
        ((-Complex.I) • T.op ⟨conjTimeFlowCLM T t (x : L2d 99), h⟩) t := by
  let c : L2d 99 := conjL2 99 (x : L2d 99)
  have hc_core : c ∈ polyGaussCore (d := 99) := conjL2_mem_core x.2
  have hcdom : c ∈ T.domain := (hext.1 ⟨c, hc_core⟩).choose
  let y : T.domain := ⟨c, hcdom⟩
  have hmemw : T.stoneU (-t) c ∈ T.domain := T.stoneU_mem_domain (-t) y
  let w : T.domain := ⟨T.stoneU (-t) c, hmemw⟩
  have hcomm := conjL2_extension_intertwines fabc hext
  have hU : conjTimeFlowCLM T t (x : L2d 99) ∈ T.domain := by
    have hwC : conjL2 99 (w : L2d 99) ∈ T.domain := hcomm.1 w
    simpa [conjTimeFlowCLM_apply, w, c] using hwC
  have hstone := T.hasDerivAt_stoneU y (-t)
  have hstone0 : HasDerivAt (fun s : ℝ => T.stoneU s (y : L2d 99))
      (T.stoneU (-t) ((-Complex.I) • T.op y)) (0 - t) := by
    simpa using hstone
  have hf0 := hstone0.comp_const_sub 0 t
  have hfun : (fun s : ℝ => T.stoneU (0 - s) (y : L2d 99)) =
      fun s : ℝ => T.stoneU (-s) c := by
    funext s
    simp [y]
  rw [hfun] at hf0
  have hd0 : -(T.stoneU (-t) ((-Complex.I) • T.op y)) =
      T.stoneU (-t) (Complex.I • T.op y) := by
    have harg : -((-Complex.I) • T.op y) = Complex.I • T.op y := by
      calc -((-Complex.I) • T.op y)
          = (-(-Complex.I)) • T.op y := (neg_smul (-Complex.I) (T.op y)).symm
        _ = Complex.I • T.op y := by
            have hc : -(-Complex.I) = Complex.I := by ring
            rw [hc]
    exact (map_neg (T.stoneU (-t)) ((-Complex.I) • T.op y)).symm.trans
      (congrArg (fun z : L2d 99 => T.stoneU (-t) z) harg)
  have hf : HasDerivAt (fun s : ℝ => T.stoneU (-s) c)
      (T.stoneU (-t) (Complex.I • T.op y)) t :=
    hf0.congr_deriv hd0
  have hC := (conjL2CLM 99).hasFDerivAt.comp_hasDerivAt t hf
  have hC' : HasDerivAt (fun s : ℝ => conjTimeFlowCLM T s (x : L2d 99))
      (conjL2 99 (T.stoneU (-t) (Complex.I • T.op y))) t := by
    simpa [conjL2CLM_apply, conjTimeFlowCLM_apply, c] using hC
  have hderiv : conjL2 99 (T.stoneU (-t) (Complex.I • T.op y)) =
      (-Complex.I) • T.op ⟨conjTimeFlowCLM T t (x : L2d 99), hU⟩ := by
    have h1 : conjL2 99 (T.stoneU (-t) (Complex.I • T.op y)) =
        (-Complex.I) • conjL2 99 (T.op w) := by
      rw [map_smul, conjL2_smul, Complex.conj_I]
      exact congrArg ((-Complex.I) • ·)
        (congrArg (conjL2 99) (T.stoneU_op (-t) y).symm)
    have hw : conjL2 99 (T.op w) =
        T.op ⟨conjL2 99 (w : L2d 99), hcomm.1 w⟩ := hcomm.2 w (hcomm.1 w)
    have hw' : (⟨conjL2 99 (w : L2d 99), hcomm.1 w⟩ : T.domain) =
        ⟨conjTimeFlowCLM T t (x : L2d 99), hU⟩ := by
      refine Subtype.ext ?_
      simp [w, c, conjTimeFlowCLM_apply]
    calc conjL2 99 (T.stoneU (-t) (Complex.I • T.op y))
        = (-Complex.I) • conjL2 99 (T.op w) := h1
      _ = (-Complex.I) • T.op ⟨conjL2 99 (w : L2d 99), hcomm.1 w⟩ :=
          congrArg ((-Complex.I) • ·) hw
      _ = (-Complex.I) • T.op ⟨conjTimeFlowCLM T t (x : L2d 99), hU⟩ := by
          rw [hw']
  exact ⟨hU, hC'.congr_deriv hderiv⟩

theorem ymInner_time_reversal (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (τ : ℝ) :
    ymInnerStoneFlow fabc τ = conjTimeFlowCLM (ymInnerFriedrichsUSA fabc) τ := by
  symm
  refine eq_stoneU_of_dense_core (polyGaussCore_dense (d := 99)) ?_ ?_ τ
  · ext x
    simp [conjTimeFlowCLM_apply]
  · intro x t
    exact conjTimeFlow_hasDerivAt_core fabc (ymInnerFriedrichsUSA fabc)
      (ymInnerStoneFlow_isSelfAdjointExtension fabc) x t

theorem ymInner_time_reversal_seed (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {ψ : L2d 99} (hψ : conjL2 99 ψ = ψ) (τ : ℝ) :
    ymInnerStoneFlow fabc (-τ) ψ =
      conjL2 99 (ymInnerStoneFlow fabc τ ψ) := by
  rw [ymInner_time_reversal fabc (-τ)]
  simp only [conjTimeFlowCLM_apply, neg_neg, ymInnerStoneFlow]
  rw [hψ]

/-! ## Signed Duhamel `.T` amplitude bound -/

section Duhamel

open intervalIntegral

theorem duhamel_signed_amplitude_bound_ym (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {ψ : L2d 99} (hψ : conjL2 99 ψ = ψ)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 99}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t,
      w s ∈ (ymInnerFriedrichsUSA fabc).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (ymInnerFriedrichsUSA fabc).op
        ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) :
    ‖⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 99 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
  let T := ymInnerFriedrichsUSA fabc
  change ‖⟪ψ, T.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
    ‖ψ - w 0‖ * ‖ψ‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 99 (w (t - s)), r s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
  have hw_cont : ContinuousOn w (Set.uIcc 0 t) := fun s hs =>
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hid := duhamel_inner_eq_all T ht hw_dom hw_deriv hr_eq hr_cont ψ
  have hsplit_lhs : ⟪ψ, T.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ =
      ⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ - (⟪ψ, w t - T.stoneU t (w 0)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit_lhs, hid]
  have hsub_icc : ∀ {s : ℝ}, s ∈ Set.uIcc 0 t →
      Set.uIcc 0 (t - s) ⊆ Set.uIcc 0 t := by
    intro s hs u hu
    rw [Set.uIcc_of_le ht] at hs ⊢
    rw [Set.uIcc_of_le (by linarith [hs.1, hs.2])] at hu
    exact ⟨hu.1, by linarith [hu.2, hs.1]⟩
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 99 (w (t - s)), r s⟫_ℂ
  let f2 : ℝ → ℂ := fun s =>
    ⟪conjL2 99 (T.stoneU (t - s) ψ - w (t - s)), r s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s)
      (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw_rev_cont : ContinuousOn (fun s => w (t - s)) (Set.uIcc 0 t) :=
    hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM 99).continuous.comp_continuousOn hw_rev_cont).inner hr_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψ)
      (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψ).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM 99).continuous.comp_continuousOn
      (hU_rev_cont.sub hw_rev_cont)).inner hr_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      fun s => f1 s + f2 s := by
    funext s
    change ⟪ymInnerStoneFlow fabc (s - t) ψ, r s⟫_ℂ = f1 s + f2 s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, ymInner_time_reversal_seed fabc hψ (t - s)]
    have hdecomp : ymInnerStoneFlow fabc (t - s) ψ =
        w (t - s) + (ymInnerStoneFlow fabc (t - s) ψ - w (t - s)) := by abel
    conv_lhs => rw [hdecomp, conjL2_add, inner_add_left]
    rfl
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + ∫ s in (0 : ℝ)..t, f2 s := by
    rw [hfun_eq, intervalIntegral.integral_add
      hc1.intervalIntegrable hc2.intervalIntegrable]
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      ∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
    let g : ℝ → ℝ := fun s =>
      (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    have hI_cont : ContinuousOn
        (fun x => ∫ u in (0 : ℝ)..x, ‖r u‖) (Set.uIcc 0 t) := by
      have hcont_r : ContinuousOn (fun u => ‖r u‖) (Set.uIcc 0 t) :=
        ContinuousOn.norm hr_cont
      exact intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        hcont_r.integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn
          (fun s => ∫ u in (0 : ℝ)..(t - s), ‖r u‖) (Set.uIcc 0 t) :=
        hI_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
      exact (continuousOn_const.add hcI).mul (ContinuousOn.norm hr_cont)
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s hs => ?_) hg_cont.intervalIntegrable
    have hts_nonneg : 0 ≤ t - s := by linarith [hs.2]
    have hs_u : s ∈ Set.uIcc 0 t :=
      Set.uIcc_of_le ht ▸ Set.Ioc_subset_Icc_self hs
    have hsub := hsub_icc hs_u
    have herr := duhamel_state_error_bound T hts_nonneg
      (fun u hu => hw_dom u (hsub hu)) (fun u hu => hw_deriv u (hsub hu))
      (fun u hu => hr_eq u (hsub hu)) (hr_cont.mono hsub) ψ
    calc ‖f2 s‖
        ≤ ‖conjL2 99 (T.stoneU (t - s) ψ - w (t - s))‖ * ‖r s‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψ - w (t - s)‖ * ‖r s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hleak : ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ ≤ ‖ψ - w 0‖ * ‖ψ‖ := by
    calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖
        ≤ ‖ψ‖ * ‖T.stoneU t (ψ - w 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψ - w 0‖ * ‖ψ‖ := by rw [T.norm_stoneU_apply, mul_comm]
  calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ -
        ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖
      ≤ ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ +
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (norm_add_le _ _)
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ + ‖∫ s in (0 : ℝ)..t, f1 s‖ +
          ∫ s in (0 : ℝ)..t,
            (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
        linarith [hf2_le]

end Duhamel

/-! ## Real-shift `C = 1` Euclidean contraction -/

/-- A positive self-adjoint extension has a non-negative graph relation. -/
theorem isNonnegSelfAdjoint_opGraph_of_positive {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D Dom : Submodule ℂ F} {H : D →ₗ[ℂ] F}
    {A : Dom →ₗ[ℂ] F} (hpos : IsPositiveSelfAdjointExtension H A) :
    IsNonnegSelfAdjoint (opGraph A) := by
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · intro p hp
      have hrel : ∀ v : Dom, (inner ℂ (A v) p.1 : ℂ) = inner ℂ (v : F) p.2 := by
        intro v
        exact hp ((v : F), A v) (mem_opGraph A v)
      obtain ⟨hdom, hA⟩ := hpos.2.2.2 p.1 p.2 hrel
      refine ⟨⟨p.1, hdom⟩, ?_⟩
      exact Prod.ext rfl (by simpa using hA)
    · intro p hp q hq
      rcases hp with ⟨v, rfl⟩
      rcases hq with ⟨w, rfl⟩
      exact hpos.2.1 w v
  · intro p hp
    rcases hp with ⟨v, rfl⟩
    simpa [quadForm] using hpos.2.2.1 v

theorem opGraph_zero_snd_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F}
    {w : F} (hw : ((0 : F), w) ∈ opGraph A) : w = 0 := by
  rcases hw with ⟨x, hx⟩
  have hx0 : (x : F) = 0 := congrArg Prod.fst hx
  have hxzero : x = 0 := Subtype.ext hx0
  subst hxzero
  have hAx : A 0 = w := congrArg Prod.snd hx
  simpa using hAx.symm

theorem ymInnerGraph_nonneg (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    IsNonnegSelfAdjoint (opGraph (ymInnerFriedrichsUSA fabc).op) :=
  isNonnegSelfAdjoint_opGraph_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension (ymPosSymOp fabc)
      (ymPosSymOp_dense fabc))

theorem ymInnerGraph_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ∀ w : L2d 99, ((0 : L2d 99), w) ∈ opGraph (ymInnerFriedrichsUSA fabc).op → w = 0 :=
  fun _ hw => opGraph_zero_snd_eq_zero hw

theorem ymOuterGraph_nonneg (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    IsNonnegSelfAdjoint (opGraph (ymOuterFriedrichsUSA fabc).op) :=
  isNonnegSelfAdjoint_opGraph_of_positive
    (friedrichsOp_isPositiveSelfAdjointExtension
      (hbosonicDGammaPosSymOp (ymPosSymOp fabc))
      (dense_hbosonicDGammaDom (ymPosSymOp fabc) (ymPosSymOp_dense fabc)))

theorem ymOuterGraph_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ∀ w : hbosonicFock (L2dSpace 99),
      ((0 : hbosonicFock (L2dSpace 99)), w) ∈
        opGraph (ymOuterFriedrichsUSA fabc).op → w = 0 :=
  fun _ hw => opGraph_zero_snd_eq_zero hw

noncomputable def ymInnerEuclideanFlow (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (τ : ℝ) : L2d 99 →L[ℂ] L2d 99 :=
  if hτ : 0 ≤ τ then
    semigroupS (ymInnerGraph_nonneg fabc) (ymInnerGraph_zero fabc) hτ
  else 0

theorem norm_ymInnerEuclideanFlow_le (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : L2d 99) :
    ‖ymInnerEuclideanFlow fabc τ x‖ ≤ ‖x‖ := by
  unfold ymInnerEuclideanFlow
  rw [dif_pos hτ]
  exact norm_semigroupS_apply_le (ymInnerGraph_nonneg fabc)
    (ymInnerGraph_zero fabc) hτ x

noncomputable def ymOuterEuclideanFlow (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (τ : ℝ) : hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99) :=
  if hτ : 0 ≤ τ then
    semigroupS (ymOuterGraph_nonneg fabc) (ymOuterGraph_zero fabc) hτ
  else 0

theorem norm_ymOuterEuclideanFlow_le (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : hbosonicFock (L2dSpace 99)) :
    ‖ymOuterEuclideanFlow fabc τ x‖ ≤ ‖x‖ := by
  unfold ymOuterEuclideanFlow
  rw [dif_pos hτ]
  exact norm_semigroupS_apply_le (ymOuterGraph_nonneg fabc)
    (ymOuterGraph_zero fabc) hτ x


/-! ## Degree-`+4` polynomial window and cutoff decay -/

lemma totalDegree_mulOp_le (f p : MvPolynomial (Fin 99) ℂ) :
    (mulOp f p).totalDegree ≤ f.totalDegree + p.totalDegree := by
  rw [mulOp_apply]
  exact MvPolynomial.totalDegree_mul f p

set_option maxHeartbeats 2000000 in
-- the 24-term polynomial Hamiltonian and its total-degree bookkeeping
theorem totalDegree_ymPoly_exists (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (q : MvPolynomial (Fin 99) ℂ) :
    ∃ r : MvPolynomial (Fin 99) ℂ,
      ymPoly fabc q = r ∧ r.totalDegree ≤ q.totalDegree + 4 := by
  refine ⟨((1 / 2 : ℝ) : ℂ) •
      ((∑ m : Fin 24, momOp (ymMomIdx m) (momOp (ymMomIdx m) q)) +
        ∑ m : Fin 24, mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
          (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)) q)), ?_, ?_⟩
  · exact ymPoly_apply fabc q
  · refine (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun m _ => ?_
      exact (totalDegree_momOp_sq_le (ymMomIdx m) q).trans (by omega)
    · refine (totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun m _ => ?_
      have hmag : (magPoly fabc (decodeSpace m) (decodeColor m)).totalDegree ≤ 2 :=
        totalDegree_ymMag_le fabc m
      calc (mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
              (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)) q)).totalDegree
          ≤ (magPoly fabc (decodeSpace m) (decodeColor m)).totalDegree +
              (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)) q).totalDegree :=
            totalDegree_mulOp_le _ _
        _ ≤ (magPoly fabc (decodeSpace m) (decodeColor m)).totalDegree +
              ((magPoly fabc (decodeSpace m) (decodeColor m)).totalDegree + q.totalDegree) := by
            exact Nat.add_le_add_left (totalDegree_mulOp_le _ _) _
        _ ≤ 2 + (2 + q.totalDegree) :=
            add_le_add hmag (add_le_add hmag le_rfl)
        _ ≤ q.totalDegree + 4 := by omega

set_option maxHeartbeats 2000000 in
-- finite 24-term sum of finite ladder-order multipliers
theorem ymPoly_ladderOrd (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ∃ n, LadderOrd (ymPoly fabc) n := by
  let order : Fin 24 → ℕ := fun m =>
    Classical.choose (exists_ladderOrd_mulL
      (magPoly fabc (decodeSpace m) (decodeColor m) *
        magPoly fabc (decodeSpace m) (decodeColor m)))
  let N : ℕ := Finset.univ.sup order
  refine ⟨max 2 N, ?_⟩
  have hsum : ymPoly fabc =
      ((1 / 2 : ℝ) : ℂ) •
        ((∑ m : Fin 24, (momOp (ymMomIdx m)).comp (momOp (ymMomIdx m))) +
          ∑ m : Fin 24, (mulOp (magPoly fabc (decodeSpace m) (decodeColor m))).comp
            (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)))) := by
    apply LinearMap.ext
    intro q
    exact ymPoly_apply fabc q
  rw [hsum]
  refine LadderOrd.smul (LadderOrd.add ?_ ?_) _
  · refine LadderOrd.sum _ fun m _ => ?_
    have hmom : (momOp (ymMomIdx m)).comp (momOp (ymMomIdx m)) =
        -(coreDL (ymMomIdx m) ∘ₗ coreDL (ymMomIdx m)) := by
      apply LinearMap.ext
      intro q
      change momOp (ymMomIdx m) (momOp (ymMomIdx m) q) =
        -(coreDL (ymMomIdx m) (coreDL (ymMomIdx m) q))
      rw [momOp_momOp_d]
      rfl
    rw [hmom]
    exact (((ladderOrd_coreDL (ymMomIdx m)).comp (ladderOrd_coreDL (ymMomIdx m))).neg).mono
      (le_max_left _ _)
  · refine LadderOrd.sum _ fun m _ => ?_
    have hmul : (mulOp (magPoly fabc (decodeSpace m) (decodeColor m))).comp
        (mulOp (magPoly fabc (decodeSpace m) (decodeColor m))) =
        mulL (magPoly fabc (decodeSpace m) (decodeColor m) *
          magPoly fabc (decodeSpace m) (decodeColor m)) := by
      apply LinearMap.ext
      intro q
      simp [mul_assoc]
    rw [hmul]
    have hleN : order m ≤ N := Finset.le_sup (s := Finset.univ) (f := order)
      (Finset.mem_univ m)
    exact ((Classical.choose_spec (exists_ladderOrd_mulL
      (magPoly fabc (decodeSpace m) (decodeColor m) *
        magPoly fabc (decodeSpace m) (decodeColor m)))).mono
      (le_trans hleN (le_max_right _ _)))

noncomputable def ymLadderOrder (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) : ℕ :=
  Classical.choose (ymPoly_ladderOrd fabc)

lemma ymLadderOrder_spec (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    LadderOrd (ymPoly fabc) (ymLadderOrder fabc) :=
  Classical.choose_spec (ymPoly_ladderOrd fabc)

noncomputable def ymLadderConst (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : ℕ) : ℝ :=
  (Classical.choose (ymLadderOrder_spec fabc m)).toReal

lemma ymLadderConst_nonneg (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : ℕ) :
    0 ≤ ymLadderConst fabc m := ENNReal.toReal_nonneg

lemma hn_ymPoly_le (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : ℕ)
    (q : MvPolynomial (Fin 99) ℂ) :
    hn m (pgLp (ymPoly fabc q)) ≤
      ENNReal.ofReal (ymLadderConst fabc m) *
        hn (m + ymLadderOrder fabc) (pgLp q) := by
  have hspec := Classical.choose_spec (ymLadderOrder_spec fabc m)
  have hof : ENNReal.ofReal (ymLadderConst fabc m) =
      Classical.choose (ymLadderOrder_spec fabc m) := by
    rw [ymLadderConst, ENNReal.ofReal_toReal hspec.1]
  rw [hof]
  exact hspec.2 q

theorem ymPoly_agree (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (q : MvPolynomial (Fin 99) ℂ)
    (hq : pgLp q ∈ (ymInnerFriedrichsUSA fabc).domain) :
    (ymInnerFriedrichsUSA fabc).op ⟨pgLp q, hq⟩ = pgLp (ymPoly fabc q) := by
  have hcore : pgLp q ∈ polyGaussCore (d := 99) := pgLp_mem_core q
  obtain ⟨hdom, hval⟩ :=
    (ymInnerStoneFlow_isSelfAdjointExtension fabc).1 ⟨pgLp q, hcore⟩
  have hsub : (⟨pgLp q, hq⟩ : (ymInnerFriedrichsUSA fabc).domain) =
      ⟨pgLp q, hdom⟩ := Subtype.ext rfl
  rw [hsub, hval, ymHamiltonian_pgLp]

lemma ym_polyWindow_le_core (C : ℕ) :
    polyWindow 99 C ≤ polyGaussCore (d := 99) := by
  rw [polyWindow]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨s, _⟩, rfl⟩
  exact pgLp_mem_core _

lemma ym_polyWindow_le_domain (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : ℕ) :
    polyWindow 99 C ≤ (ymInnerFriedrichsUSA fabc).domain := by
  intro x hx
  obtain ⟨h, _⟩ := (ymInnerStoneFlow_isSelfAdjointExtension fabc).1
    ⟨x, ym_polyWindow_le_core C hx⟩
  exact h

/-- The isometric embedding of the degree-`C` polynomial window into `L²(ℝ⁹⁹)`. -/
noncomputable def ymWindowV (C : ℕ) :
    polyWindow 99 C →L[ℂ] L2d 99 :=
  (polyWindow 99 C).subtypeL

@[simp] theorem ymWindowV_apply (C : ℕ) (x : polyWindow 99 C) :
    ymWindowV C x = (x : L2d 99) := rfl

theorem ymWindowV_norm (C : ℕ) (x : polyWindow 99 C) :
    ‖ymWindowV C x‖ = ‖x‖ := rfl

set_option maxHeartbeats 1000000 in
-- unfolding the L² subtype embedding and its adjoint needs extra elaboration beats
theorem ymWindowV_adjoint_comp_self (C : ℕ) :
    (ymWindowV C).adjoint.comp (ymWindowV C) =
      ContinuousLinearMap.id ℂ (polyWindow 99 C) := by
  apply ContinuousLinearMap.ext
  intro x
  change ((ymWindowV C).adjoint.comp (ymWindowV C)) x =
    (ContinuousLinearMap.id ℂ (polyWindow 99 C)) x
  change (ymWindowV C).adjoint (ymWindowV C x) = x
  change ((polyWindow 99 C).subtypeL.adjoint) ((polyWindow 99 C).subtypeL x) = x
  rw [Submodule.adjoint_subtypeL]
  exact Submodule.orthogonalProjection_mem_subspace_eq_self x

/-- The SIRK reconstruction `V V*` of the concrete window embedding is the window
projection `projOp` used by the dynamical bounds. -/
theorem ymWindowV_sirkReconstruction (C : ℕ) :
    sirkReconstruction (ymWindowV C) = projOp (polyWindow 99 C) := by
  ext x
  simp [sirkReconstruction, projOp, ymWindowV, Submodule.adjoint_subtypeL]

/-- The SIRK complement `1 - V V*` of the concrete window embedding is `1 - projOp`. -/
theorem ymWindowV_sirkComplement (C : ℕ) :
    sirkComplement (ymWindowV C) = 1 - projOp (polyWindow 99 C) := by
  simp [sirkComplement, ymWindowV_sirkReconstruction]

/-- The Yang–Mills discarded boundary block is the SIRK off-block form
`(1 - V V*) (T P)` for the concrete window embedding. -/
theorem ym_window_truncDefect_eq_sirk_block
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : ℕ) :
    truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) =
      (sirkComplement (ymWindowV C)).comp
        (opProj (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) := by
  rw [truncDefect, ymWindowV_sirkComplement]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
-- span induction through the polynomial window and the extension identity
theorem ym_window_boundary_band_bound (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (C : ℕ) (hC : 4 ≤ C) :
    ∀ x (hx : x ∈ polyWindow 99 (C - 4)),
      (ymInnerFriedrichsUSA fabc).op
        ⟨x, ym_polyWindow_le_domain fabc (C - 4) hx⟩ ∈ polyWindow 99 C := by
  intro x hx
  let opAt : ∀ (z : L2d 99), z ∈ polyWindow 99 (C - 4) → L2d 99 :=
    fun z hz => (ymInnerFriedrichsUSA fabc).op
      ⟨z, ym_polyWindow_le_domain fabc (C - 4) hz⟩
  have hzero : ∀ Hy : (0 : L2d 99) ∈ polyWindow 99 (C - 4),
      opAt 0 Hy ∈ polyWindow 99 C := by
    intro Hy
    have h0 : opAt 0 Hy = 0 := by
      simp only [opAt]
      have hz : (⟨0, ym_polyWindow_le_domain fabc (C - 4) Hy⟩ :
          (ymInnerFriedrichsUSA fabc).domain) = 0 := Subtype.ext rfl
      rw [hz]
      exact (ymInnerFriedrichsUSA fabc).op.map_zero
    rw [h0]
    exact (polyWindow 99 C).zero_mem
  have hspan : ∀ z (hz : z ∈ polyWindow 99 (C - 4)),
      opAt z hz ∈ polyWindow 99 C := by
    intro z hz
    change z ∈ Submodule.span ℂ (Set.range
      (fun s : {s : Fin 99 →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1))) at hz
    refine Submodule.span_induction
      (s := Set.range (fun s : {s : Fin 99 →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1)))
      (p := fun y hy => opAt y hy ∈ polyWindow 99 C) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨⟨s, hs⟩, rfl⟩
      set q : MvPolynomial (Fin 99) ℂ := MvPolynomial.monomial s 1 with hq
      have hqdeg : q.totalDegree ≤ C - 4 := by
        rw [hq, totalDegree_monomial _ one_ne_zero]
        have hsum_eq : s.sum (fun _ e => e) = ∑ i, s i := by
          rw [Finsupp.sum_fintype]
          simp
        rw [hsum_eq, ← totalDeg_eq_sum]
        exact hs
      have hqcore : pgLp q ∈ polyGaussCore (d := 99) := pgLp_mem_core q
      obtain ⟨r, hr_eq, hr_deg⟩ := totalDegree_ymPoly_exists fabc q
      have hop : opAt (pgLp q) (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩) = pgLp r := by
        simp only [opAt]
        obtain ⟨h, hval⟩ :=
          (ymInnerStoneFlow_isSelfAdjointExtension fabc).1 ⟨pgLp q, hqcore⟩
        have hval' : (ymInnerFriedrichsUSA fabc).op ⟨pgLp q, h⟩ =
            (ymHamiltonian (coreRepPoly 99) fabc) ⟨pgLp q, hqcore⟩ := hval
        have hsub : (⟨pgLp q, ym_polyWindow_le_domain fabc (C - 4)
              (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)⟩ :
            (ymInnerFriedrichsUSA fabc).domain) = ⟨pgLp q, h⟩ := by
          apply Subtype.ext
          rfl
        rw [hsub, hval', ymHamiltonian_pgLp, hr_eq]
      rw [hop]
      exact pgLp_mem_polyWindow (hr_deg.trans (by omega))
    · exact hzero (polyWindow 99 (C - 4)).zero_mem
    · intro a b ha hb hpa hpb
      have hsum : opAt (a + b) (Submodule.add_mem _ ha hb) =
          opAt a ha + opAt b hb := by
        simp only [opAt]
        have hsub : (⟨a + b,
              ym_polyWindow_le_domain fabc (C - 4) (Submodule.add_mem _ ha hb)⟩ :
            (ymInnerFriedrichsUSA fabc).domain) =
            (⟨a, ym_polyWindow_le_domain fabc (C - 4) ha⟩ :
              (ymInnerFriedrichsUSA fabc).domain) +
            (⟨b, ym_polyWindow_le_domain fabc (C - 4) hb⟩ :
              (ymInnerFriedrichsUSA fabc).domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact (ymInnerFriedrichsUSA fabc).op.map_add _ _
      rw [hsum]
      exact Submodule.add_mem _ hpa hpb
    · intro c a ha hpa
      have hsmul : opAt (c • a) (Submodule.smul_mem _ c ha) = c • opAt a ha := by
        simp only [opAt]
        have hsub : (⟨c • a,
              ym_polyWindow_le_domain fabc (C - 4) (Submodule.smul_mem _ c ha)⟩ :
            (ymInnerFriedrichsUSA fabc).domain) =
            c • (⟨a, ym_polyWindow_le_domain fabc (C - 4) ha⟩ :
              (ymInnerFriedrichsUSA fabc).domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact (ymInnerFriedrichsUSA fabc).op.map_smul _ _
      rw [hsmul]
      exact Submodule.smul_mem _ c hpa
  exact hspan x hx

theorem ym_window_polyWindow_truncDefect_eq_zero
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : ℕ) (hC : 4 ≤ C) :
    ∀ x, x ∈ polyWindow 99 (C - 4) →
      truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) x = 0 := by
  intro x hx
  set T := ymInnerFriedrichsUSA fabc with hT
  set V := polyWindow 99 C with hVdef
  have hV : V ≤ T.domain := ym_polyWindow_le_domain fabc C
  have hxV : x ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hx
  have hlow := ym_window_boundary_band_bound fabc C hC x hx
  have hop : opProj T V hV x = T.op ⟨x, hV hxV⟩ :=
    opProj_apply_of_mem T V hV hxV
  have hsub : (⟨x, hV hxV⟩ : T.domain) =
      ⟨x, ym_polyWindow_le_domain fabc (C - 4) hx⟩ := Subtype.ext rfl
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

/-- On the lower window `polyWindow 99 (C - 4)` the discarded block vanishes, so the
compressed generator agrees with the exact Hamiltonian there. -/
theorem ym_window_truncGen_apply_of_low
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : ℕ) (hC : 4 ≤ C)
    {x : L2d 99} (hx : x ∈ polyWindow 99 (C - 4)) :
    truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) x =
      (ymInnerFriedrichsUSA fabc).op
        ⟨x, ym_polyWindow_le_domain fabc C
          (polyWindow_mono (by omega : C - 4 ≤ C) hx)⟩ := by
  set T := ymInnerFriedrichsUSA fabc with hT
  set V := polyWindow 99 C with hVdef
  have hV : V ≤ T.domain := ym_polyWindow_le_domain fabc C
  have hxV : x ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hx
  have hdef := ym_window_polyWindow_truncDefect_eq_zero fabc C hC x hx
  have hproj : projOp V (opProj T V hV x) = opProj T V hV x := by
    have hzero : (1 - projOp V) (opProj T V hV x) = 0 := hdef
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at hzero
    exact (sub_eq_zero.mp hzero).symm
  calc truncGen T V hV x = projOp V (opProj T V hV x) := rfl
    _ = opProj T V hV x := hproj
    _ = T.op ⟨x, hV hxV⟩ := opProj_apply_of_mem T V hV hxV

/-- On the lower window `polyWindow 99 (C - 4)` the concrete SIRK off-block also
vanishes. -/
theorem ym_window_sirk_coupling_apply_eq_zero
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : ℕ) (hC : 4 ≤ C)
    {x : L2d 99} (hx : x ∈ polyWindow 99 (C - 4)) :
    (sirkComplement (ymWindowV C))
      (opProj (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) x) = 0 := by
  have h : (sirkComplement (ymWindowV C))
      (opProj (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) x) =
      truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) x := by
    change ((sirkComplement (ymWindowV C)).comp
      (opProj (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C))) x =
      truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) x
    rw [ym_window_truncDefect_eq_sirk_block]
  exact h.trans (ym_window_polyWindow_truncDefect_eq_zero fabc C hC x hx)

/-- Operator decomposition of the projected Hamiltonian into the compressed generator
and the discarded boundary block. -/
theorem ym_window_opProj_eq_truncGen_add_defect
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C : ℕ) :
    opProj (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C) =
      truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C) +
        truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [BookProof.BrstUnboundedLeakage.truncGen,
    BookProof.BrstUnboundedLeakage.truncDefect, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply]
  abel


set_option maxHeartbeats 2000000 in
-- the vector-specific truncation tail for the Yang–Mills inner flow
theorem ym_window_duhamel_vector_tail (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (V : Submodule ℂ (L2d 99)) [FiniteDimensional ℂ V]
    (hV : V ≤ (ymInnerFriedrichsUSA fabc).domain)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ V) :
    ‖flow (truncGen (ymInnerFriedrichsUSA fabc) V hV) t x -
        ymInnerStoneFlow fabc t x‖ ≤
      ∫ s in (0 : ℝ)..t,
        ‖(1 - projOp V) ((ymInnerFriedrichsUSA fabc).op
          ⟨flow (truncGen (ymInnerFriedrichsUSA fabc) V hV) s x,
            flow_truncGen_mem_domain (ymInnerFriedrichsUSA fabc) V hV s hx⟩)‖ := by
  set T := ymInnerFriedrichsUSA fabc
  set B := truncGen T V hV
  let w : ℝ → L2d 99 := fun s => flow B s x
  have hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain :=
    fun s _ => flow_truncGen_mem_domain T V hV s hx
  have hw_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt w ((-Complex.I) • B (w s)) s :=
    fun s _ => hasDerivAt_flow B x s
  let r : ℝ → L2d 99 := fun s => Complex.I • truncDefect T V hV (w s)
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
lemma ym_window_residual_le_of_hn_moment (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (C k : ℕ) (hC : 4 ≤ C) {w : L2d 99} (hw : w ∈ polyWindow 99 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : hn (2 * k + ymLadderOrder fabc) w ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(1 - projOp (polyWindow 99 C)) ((ymInnerFriedrichsUSA fabc).op
        ⟨w, ym_polyWindow_le_domain fabc C hw⟩)‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k := by
  set T := ymInnerFriedrichsUSA fabc
  set V := polyWindow 99 C
  set W := polyWindow 99 (C - 4)
  let low : L2d 99 := projOp W w
  have hlowW : low ∈ W := projOp_apply_mem W w
  have hlowV : low ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hlowW
  let v : L2d 99 := w - low
  have hvV : v ∈ V := Submodule.sub_mem _ hw hlowV
  have hw_dom : w ∈ T.domain := ym_polyWindow_le_domain fabc C hw
  have hlow_dom : low ∈ T.domain := ym_polyWindow_le_domain fabc (C - 4) hlowW
  have hv_dom : v ∈ T.domain := ym_polyWindow_le_domain fabc C hvV
  have hlow_bound : T.op ⟨low, hlow_dom⟩ ∈ V :=
    ym_window_boundary_band_bound fabc C hC low hlowW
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
  have hvcore : v ∈ polyGaussCore (d := 99) := ym_polyWindow_le_core C hvV
  let q : MvPolynomial (Fin 99) ℂ :=
    (coreRepPoly (d := 99)).equiv.symm ⟨v, hvcore⟩
  have hqval : v = pgLp q := (coreRepPoly (d := 99)).coe_symm ⟨v, hvcore⟩
  have hq_dom : pgLp q ∈ T.domain := by
    rw [← hqval]
    exact hv_dom
  have hTv : T.op ⟨v, hv_dom⟩ = pgLp (ymPoly fabc q) := by
    have hsubT : (⟨v, hv_dom⟩ : T.domain) = ⟨pgLp q, hq_dom⟩ :=
      Subtype.ext hqval
    rw [hsubT]
    exact ymPoly_agree fabc q hq_dom
  have hcle' : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (ymLadderConst fabc (2 * k)) *
        hn (2 * k + ymLadderOrder fabc) v := by
    rw [hTv]
    have h := hn_ymPoly_le fabc (2 * k) q
    rwa [← hqval] at h
  have htail : hn (2 * k + ymLadderOrder fabc) v ≤
      hn (2 * k + ymLadderOrder fabc) w := by
    simpa [v, low, W] using hn_sub_projOp_polyWindow_le (d := 99) (by norm_num)
      (2 * k + ymLadderOrder fabc) (C - 4) w
  have hTbound : hn (2 * k) (T.op ⟨v, hv_dom⟩) ≤
      ENNReal.ofReal (ymLadderConst fabc (2 * k) * M ^ 2) := by
    calc hn (2 * k) (T.op ⟨v, hv_dom⟩)
        ≤ ENNReal.ofReal (ymLadderConst fabc (2 * k)) *
            hn (2 * k + ymLadderOrder fabc) v := hcle'
      _ ≤ ENNReal.ofReal (ymLadderConst fabc (2 * k)) *
            hn (2 * k + ymLadderOrder fabc) w := by gcongr
      _ ≤ ENNReal.ofReal (ymLadderConst fabc (2 * k)) * ENNReal.ofReal (M ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (ymLadderConst fabc (2 * k) * M ^ 2) := by
          rw [ENNReal.ofReal_mul (ymLadderConst_nonneg fabc (2 * k))]
  have hB : 0 ≤ ymLadderConst fabc (2 * k) * M ^ 2 :=
    mul_nonneg (ymLadderConst_nonneg fabc (2 * k)) (sq_nonneg M)
  have hcheb := norm_sq_sub_projOp_polyWindow_le (d := 99) (by norm_num) C (2 * k)
    hB hTbound
  set RHS : ℝ := ymLadderConst fabc (2 * k) * M ^ 2 / (C + 1 : ℝ) ^ (2 * k)
  set D : ℝ := Real.sqrt RHS
  have hDsq : D ^ 2 = RHS := Real.sq_sqrt (by positivity)
  have hnormSq : ‖(1 - projOp V) (T.op ⟨w, hw_dom⟩)‖ ^ 2 ≤ D ^ 2 := by
    rw [hDsq, hres_eq]
    simpa [V, ContinuousLinearMap.sub_apply] using hcheb
  have hsq := Real.sqrt_le_sqrt hnormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg RHS)] at hsq
  have htarget : D = Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k := by
    have hDnonneg : 0 ≤ D := Real.sqrt_nonneg _
    have htarget_nonneg : 0 ≤
        Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k := by positivity
    have hD2 : D ^ 2 = (Real.sqrt (ymLadderConst fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k) ^ 2 := by
      rw [hDsq]
      simp only [RHS]
      have hpow : (C + 1 : ℝ) ^ (2 * k) = ((C + 1 : ℝ) ^ k) ^ 2 := by
        rw [show 2 * k = k * 2 by omega, pow_mul]
      rw [hpow, div_pow]
      congr 1
      rw [mul_pow, Real.sq_sqrt (ymLadderConst_nonneg fabc (2 * k))]
    have hroot := congrArg Real.sqrt hD2
    rwa [Real.sqrt_sq hDnonneg, Real.sqrt_sq htarget_nonneg] at hroot
  exact hsq.trans_eq htarget

set_option maxHeartbeats 1000000 in
-- rewriting the uniform polyWindow Hermite moment bound through `ofReal`
/-- Uniform degree-`C` window residual bound with an explicit `C`-dependent constant.
Unlike `ym_window_residual_le_of_hn_moment`, the weighted Hermite moment is supplied
unconditionally by `hn_polyWindow_le`; the bound therefore does not decay as `C` grows
uniformly over the whole window.  It gives a finite boundary-band constant for every
polynomial window, with the decaying vector-specific rate left to the open `YA8(b)`
analytic estimate. -/
theorem ym_window_residual_uniform_bound (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (C k : ℕ) (hC : 4 ≤ C) {w : L2d 99} (hw : w ∈ polyWindow 99 C) :
    ‖(1 - projOp (polyWindow 99 C)) ((ymInnerFriedrichsUSA fabc).op
        ⟨w, ym_polyWindow_le_domain fabc C hw⟩)‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k * ‖w‖ := by
  set m : ℕ := 2 * k + ymLadderOrder fabc with hmdef
  set M : ℝ := Real.sqrt ((C + 1 : ℝ) ^ m) * ‖w‖ with hMdef
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hbound : hn m w ≤ ENNReal.ofReal (M ^ 2) := by
    have hbase := hn_polyWindow_le (d := 99) (by norm_num) m C hw
    rw [hn_zero_eq] at hbase
    have h1 : ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    have hcast : (((C + 1 : ℕ) : ℝ≥0∞) ^ m) =
        ENNReal.ofReal ((C + 1 : ℝ) ^ m) := by
      rw [h1, ← ENNReal.ofReal_pow (by positivity)]
      norm_num
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)] at hbase
    have hsq : M ^ 2 = (C + 1 : ℝ) ^ m * ‖w‖ ^ 2 := by
      rw [hMdef, mul_pow, Real.sq_sqrt (by positivity)]
    rwa [← hsq] at hbase
  have hres := ym_window_residual_le_of_hn_moment fabc C k hC hw hM hbound
  have hrewrite : Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k =
      Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^ m) /
        (C + 1 : ℝ) ^ k * ‖w‖ := by
    rw [hMdef]
    calc
      Real.sqrt (ymLadderConst fabc (2 * k)) *
          (Real.sqrt ((C + 1 : ℝ) ^ m) * ‖w‖) / (C + 1 : ℝ) ^ k
          = (Real.sqrt (ymLadderConst fabc (2 * k)) *
              Real.sqrt ((C + 1 : ℝ) ^ m)) * ‖w‖ / (C + 1 : ℝ) ^ k := by ring
      _ = Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^ m) *
              ‖w‖ / (C + 1 : ℝ) ^ k := by
          rw [Real.sqrt_mul (ymLadderConst_nonneg fabc (2 * k))]
      _ = Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^ m) /
              (C + 1 : ℝ) ^ k * ‖w‖ := by ring
  rw [hrewrite] at hres
  simpa [hmdef] using hres

set_option maxHeartbeats 1000000 in
-- unfolding the truncated boundary block and the window projection needs extra beats
/-- Operator-norm form of the uniform window residual bound: the discarded
boundary block `(1 - P) T P` of the inner Yang–Mills Hamiltonian on the degree-`C`
polynomial window has norm at most the explicit `C`-dependent constant.  This is a
finite-window bound, not a decaying `YA8(b)` leakage estimate. -/
theorem ym_window_truncDefect_norm_le (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (C k : ℕ) (hC : 4 ≤ C) :
    ‖truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C)‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k := by
  set T := ymInnerFriedrichsUSA fabc
  set V := polyWindow 99 C
  set hV := ym_polyWindow_le_domain fabc C
  set K : ℝ := Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k with hK
  have hKnonneg : 0 ≤ K := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hKnonneg
  intro x
  have hprojmem : projOp V x ∈ V := projOp_apply_mem V x
  have hres : ‖(1 - projOp V) (T.op ⟨projOp V x, hV hprojmem⟩)‖ ≤
      K * ‖projOp V x‖ := by
    have h := ym_window_residual_uniform_bound fabc C k hC hprojmem
    simpa [hK, T, V, hV] using h
  have hdef : truncDefect T V hV x =
      (1 - projOp V) (T.op ⟨projOp V x, hV hprojmem⟩) := by
    rw [truncDefect, ContinuousLinearMap.comp_apply, opProj_apply]
  calc ‖truncDefect T V hV x‖
      = ‖(1 - projOp V) (T.op ⟨projOp V x, hV hprojmem⟩)‖ := by rw [hdef]
    _ ≤ K * ‖projOp V x‖ := hres
    _ ≤ K * ‖x‖ := by
        gcongr
        exact V.norm_starProjection_apply_le x

set_option maxHeartbeats 1000000 in
-- rewriting the L² window embedding block through the SIRK form needs extra beats
theorem ym_window_sirk_coupling_norm_le
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C) :
    ‖(sirkComplement (ymWindowV C)).comp
        (opProj (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C))‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k := by
  rw [← ym_window_truncDefect_eq_sirk_block]
  exact ym_window_truncDefect_norm_le fabc C k hC

/-- Unconditional finite-window flow error: the compressed flow on `polyWindow 99 C`
tracks the exact Yang–Mills inner Stone flow with the explicit non-decaying boundary
constant.  The decaying `YA8(b)` estimate stays open. -/
theorem ym_window_flow_error_uniform_bound
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C) :
    ‖flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x - ymInnerStoneFlow fabc t x‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k * ‖x‖ * t := by
  set K : ℝ := Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k with hK
  have h := norm_flow_truncGen_sub_stoneU_le (ymInnerFriedrichsUSA fabc)
    (polyWindow 99 C) (ym_polyWindow_le_domain fabc C) t ht hx
  rw [show (ymInnerFriedrichsUSA fabc).stoneU t = ymInnerStoneFlow fabc t from rfl] at h
  have hD := ym_window_truncDefect_norm_le fabc C k hC
  calc ‖flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x - ymInnerStoneFlow fabc t x‖
      ≤ ‖truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)‖ * ‖x‖ * t := h
    _ ≤ K * ‖x‖ * t := by
        gcongr

/-- Return-probability error for the compressed Yang–Mills window flow.  It converts
`ym_window_flow_error_uniform_bound` into the physical observable error between the
finite-window propagator on `polyWindow 99 C` and the exact inner Stone flow.  The
constant is the same non-decaying finite-window boundary-band constant. -/
theorem ym_window_return_prob_error_uniform_bound
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C) :
    |‖⟪x, flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, ymInnerStoneFlow fabc t x⟫_ℂ‖ ^ 2| ≤
      2 * (Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k) * ‖x‖ ^ 4 * t := by
  set T := ymInnerFriedrichsUSA fabc
  set V := polyWindow 99 C
  set hV := ym_polyWindow_le_domain fabc C
  set K : ℝ := Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k with hK
  let w : L2d 99 := flow (truncGen T V hV) t x
  let u : L2d 99 := ymInnerStoneFlow fabc t x
  have hflow : ‖w - u‖ ≤ K * ‖x‖ * t :=
    ym_window_flow_error_uniform_bound fabc C k hC ht hx
  have hw_norm : ‖w‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) t x
  have hu_norm : ‖u‖ = ‖x‖ := by
    rw [show u = T.stoneU t x from rfl]
    exact T.norm_stoneU_apply t x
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

set_option maxHeartbeats 2000000 in
-- the Duhamel vector tail and a time-dependent moment integrand
theorem ym_window_cutoff_rate_of_hn_moment_integral
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C)
    {Mf : ℝ → ℝ} (hMint : IntervalIntegrable Mf MeasureTheory.volume (0 : ℝ) t)
    (hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ Mf s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x)
        ≤ ENNReal.ofReal (Mf s ^ 2)) :
    ‖flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x - ymInnerStoneFlow fabc t x‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k *
        ∫ s in (0 : ℝ)..t, Mf s := by
  set T := ymInnerFriedrichsUSA fabc
  set V := polyWindow 99 C
  have hV : V ≤ T.domain := ym_polyWindow_le_domain fabc C
  have hxV : x ∈ V := by simpa [V] using hx
  let w : ℝ → L2d 99 := fun s => flow (truncGen T V hV) s x
  let R : ℝ → ℝ := fun s =>
    ‖(1 - projOp V) (T.op ⟨w s, flow_truncGen_mem_domain T V hV s hxV⟩)‖
  have htail := ym_window_duhamel_vector_tail fabc V hV ht hxV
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
      R s ≤ (Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    intro s hs
    have hws : w s ∈ V := flow_truncGen_mem T V hV s hxV
    have hres := ym_window_residual_le_of_hn_moment fabc C k hC hws
      (hMnonneg s hs) (hbound s hs)
    calc R s ≤ Real.sqrt (ymLadderConst fabc (2 * k)) * Mf s / (C + 1 : ℝ) ^ k := by
          simpa [R, w, T, V] using hres
      _ = (Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by ring
  have hint : ∫ s in (0 : ℝ)..t, R s ≤
      ∫ s in (0 : ℝ)..t,
        (Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s := by
    refine intervalIntegral.integral_mono_on ht
      hR_cont.intervalIntegrable (hMint.const_mul _) hpt
  have hconst : ∫ s in (0 : ℝ)..t,
      (Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k) * Mf s =
      (Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k) *
        ∫ s in (0 : ℝ)..t, Mf s := by
    rw [intervalIntegral.integral_const_mul]
  rwa [hconst] at hint

theorem ym_window_cutoff_rate_of_hn_moment_bound
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x) ≤ ENNReal.ofReal (M ^ 2)) :
    ‖flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x - ymInnerStoneFlow fabc t x‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
  have hMint : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume (0 : ℝ) t :=
    intervalIntegrable_const
  have hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ (fun _ : ℝ => M) s := fun _ _ => hM
  have h := ym_window_cutoff_rate_of_hn_moment_integral fabc C k hC ht hx
    (Mf := fun _ : ℝ => M) hMint hMnonneg hbound
  have hInt : ∫ s in (0 : ℝ)..t, (fun _ : ℝ => M) s = M * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hInt] at h
  calc ‖flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
        (ym_polyWindow_le_domain fabc C)) t x - ymInnerStoneFlow fabc t x‖
      ≤ Real.sqrt (ymLadderConst fabc (2 * k)) / (C + 1 : ℝ) ^ k * (M * t) := h
    _ = Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by ring

set_option maxHeartbeats 1000000 in
-- combining the polynomial-window Hermite bound with flow norm conservation
theorem ym_window_hn_moment_bound
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} {x : L2d 99} (hx : x ∈ polyWindow 99 C) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x) ≤
      ENNReal.ofReal (((C + 1 : ℝ) ^ (2 * k + ymLadderOrder fabc)) * ‖x‖ ^ 2) := by
  intro s hs
  set T := ymInnerFriedrichsUSA fabc
  set V := polyWindow 99 C
  have hV : V ≤ T.domain := ym_polyWindow_le_domain fabc C
  have hws : flow (truncGen T V hV) s x ∈ V :=
    flow_truncGen_mem T V hV s hx
  have hb := hn_polyWindow_le (d := 99) (by norm_num)
    (2 * k + ymLadderOrder fabc) C hws
  have hnorm : ‖flow (truncGen T V hV) s x‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) s x
  have h0 : hn 0 (flow (truncGen T V hV) s x) =
      ENNReal.ofReal (‖x‖ ^ 2) := by rw [hn_zero_eq, hnorm]
  refine hb.trans ?_
  rw [h0]
  have hcast : (((C + 1 : ℕ) : ℝ≥0∞) ^ (2 * k + ymLadderOrder fabc)) =
      ENNReal.ofReal ((C + 1 : ℝ) ^ (2 * k + ymLadderOrder fabc)) := by
    have hbase : ((C + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((C + 1 : ℕ) : ℝ) :=
      (ENNReal.ofReal_natCast (C + 1)).symm
    rw [hbase, ← ENNReal.ofReal_pow (Nat.cast_nonneg (C + 1))]
    congr 1
    push_cast
    rfl
  rw [hcast, ← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 1000000 in
-- instantiating the time-dependent moment cutoff bound and the observable estimate
theorem ym_window_return_prob_error_of_hn_moment_integral
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C)
    {Mf : ℝ → ℝ} (hMint : IntervalIntegrable Mf MeasureTheory.volume (0 : ℝ) t)
    (hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ Mf s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x)
        ≤ ENNReal.ofReal (Mf s ^ 2)) :
    |‖⟪x, flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, ymInnerStoneFlow fabc t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (ymLadderConst fabc (2 * k)) /
        (C + 1 : ℝ) ^ k * ∫ s in (0 : ℝ)..t, Mf s) := by
  set T := ymInnerFriedrichsUSA fabc
  set V := polyWindow 99 C
  have hV : V ≤ T.domain := ym_polyWindow_le_domain fabc C
  let w := flow (truncGen T V hV) t x
  let u := ymInnerStoneFlow fabc t x
  let E : ℝ := Real.sqrt (ymLadderConst fabc (2 * k)) /
    (C + 1 : ℝ) ^ k * ∫ s in (0 : ℝ)..t, Mf s
  have hflow : ‖w - u‖ ≤ E :=
    ym_window_cutoff_rate_of_hn_moment_integral fabc C k hC ht hx hMint hMnonneg hbound
  have hE : 0 ≤ E := (norm_nonneg (w - u)).trans hflow
  have hw_norm : ‖w‖ = ‖x‖ :=
    norm_flow_apply (truncGen_isSelfAdjoint T V hV) t x
  have hu_norm : ‖u‖ = ‖x‖ := by
    rw [show u = T.stoneU t x from rfl]
    exact T.norm_stoneU_apply t x
  have hdiff : |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| ≤ ‖x‖ * E := by
    calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖|
        ≤ ‖⟪x, w⟫_ℂ - ⟪x, u⟫_ℂ‖ := abs_norm_sub_norm_le _ _
      _ = ‖⟪x, w - u⟫_ℂ‖ := by rw [← inner_sub_right]
      _ ≤ ‖x‖ * ‖w - u‖ := norm_inner_le_norm x (w - u)
      _ ≤ ‖x‖ * E := mul_le_mul_of_nonneg_left hflow (norm_nonneg x)
  have hsum : ‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖ ≤ 2 * ‖x‖ ^ 2 := by
    have ha : ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, w⟫_ℂ‖ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm x w
        _ = ‖x‖ ^ 2 := by rw [hw_norm, sq]
    have hb : ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
      calc ‖⟪x, u⟫_ℂ‖ ≤ ‖x‖ * ‖u‖ := norm_inner_le_norm x u
        _ = ‖x‖ ^ 2 := by rw [hu_norm, sq]
    linarith
  have hfactor : ‖⟪x, w⟫_ℂ‖ ^ 2 - ‖⟪x, u⟫_ℂ‖ ^ 2 =
      (‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖) * (‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc |‖⟪x, w⟫_ℂ‖ - ‖⟪x, u⟫_ℂ‖| *
        (‖⟪x, w⟫_ℂ‖ + ‖⟪x, u⟫_ℂ‖)
      ≤ (‖x‖ * E) * (2 * ‖x‖ ^ 2) :=
        mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg x) hE)
    _ = 2 * ‖x‖ ^ 3 * E := by ring

set_option maxHeartbeats 1000000 in
-- instantiating the Duhamel vector tail and the Hermite moment integrand
theorem ym_window_return_prob_error_of_hn_moment_bound
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    |‖⟪x, flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x⟫_ℂ‖ ^ 2 -
        ‖⟪x, ymInnerStoneFlow fabc t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (ymLadderConst fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by
  have hMint : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume (0 : ℝ) t :=
    intervalIntegrable_const
  have hMnonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ (fun _ : ℝ => M) s :=
    fun _ _ => hM
  have h := ym_window_return_prob_error_of_hn_moment_integral fabc C k hC ht hx
    (Mf := fun _ : ℝ => M) hMint hMnonneg hbound
  have hInt : ∫ s in (0 : ℝ)..t, (fun _ : ℝ => M) s = M * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hInt] at h
  have hgoal : 2 * ‖x‖ ^ 3 * (Real.sqrt (ymLadderConst fabc (2 * k)) /
        (C + 1 : ℝ) ^ k * (M * t)) =
      2 * ‖x‖ ^ 3 * (Real.sqrt (ymLadderConst fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by ring
  rwa [hgoal] at h

/-! ## `Y16b` — `C`-uniform windowed trajectory and decaying cutoff rate -/

/-- The windowed Yang–Mills Hermite trajectory `w_C(s) = exp(-i s P_C H P_C) x`. -/
noncomputable def ymWindowTrajectory (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : L2d 99) (C : ℕ) (s : ℝ) : L2d 99 :=
  flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
    (ym_polyWindow_le_domain fabc C)) s x

/-- The windowed trajectory stays in its finite polynomial window. -/
theorem ymWindowTrajectory_mem (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : L2d 99) (C : ℕ) (s : ℝ) (hx : x ∈ polyWindow 99 C) :
    ymWindowTrajectory fabc x C s ∈ polyWindow 99 C :=
  flow_truncGen_mem (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
    (ym_polyWindow_le_domain fabc C) s hx

/-- The **`C`-uniform weighted Hermite moment condition** on the windowed Yang–Mills
trajectory family: the constant `M` does not depend on the cutoff `C`. -/
def IsUniformYMWindowMomentBound (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : L2d 99) (k : ℕ) (t M : ℝ) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∀ s ∈ Set.Icc (0 : ℝ) t,
    hn (2 * k + ymLadderOrder fabc) (ymWindowTrajectory fabc x C s) ≤
      ENNReal.ofReal (M ^ 2)

/-- **`Y16b` `C`-uniform decaying cutoff rate.**  A `C`-independent weighted Hermite
moment bound gives the `O((C + 1)^{-k} t)` cutoff flow error with no hidden
`C`-dependence in `M`. -/
theorem ym_window_cutoff_rate_uniform (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : L2d 99) {k : ℕ} {t M : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (huniform : IsUniformYMWindowMomentBound fabc x k t M)
    {C : ℕ} (hC : 4 ≤ C) (hx : x ∈ polyWindow 99 C) :
    ‖ymWindowTrajectory fabc x C t - ymInnerStoneFlow fabc t x‖ ≤
      Real.sqrt (ymLadderConst fabc (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x) ≤ ENNReal.ofReal (M ^ 2) :=
    fun s hs => huniform C hC s hs
  have h := ym_window_cutoff_rate_of_hn_moment_bound fabc C k hC ht hx hM hbound
  simpa [ymWindowTrajectory] using h

/-- **`Y16b` `C`-uniform return-probability error.**  The observable error inherits
the decaying `O((C + 1)^{-k} t)` rate. -/
theorem ym_window_return_prob_error_uniform (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : L2d 99) {k : ℕ} {t M : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (huniform : IsUniformYMWindowMomentBound fabc x k t M)
    {C : ℕ} (hC : 4 ≤ C) (hx : x ∈ polyWindow 99 C) :
    |‖⟪x, ymWindowTrajectory fabc x C t⟫_ℂ‖ ^ 2 -
        ‖⟪x, ymInnerStoneFlow fabc t x⟫_ℂ‖ ^ 2| ≤
      2 * ‖x‖ ^ 3 * (Real.sqrt (ymLadderConst fabc (2 * k)) * M /
        (C + 1 : ℝ) ^ k * t) := by
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + ymLadderOrder fabc)
        (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
            (ym_polyWindow_le_domain fabc C)) s x) ≤ ENNReal.ofReal (M ^ 2) :=
    fun s hs => huniform C hC s hs
  have h := ym_window_return_prob_error_of_hn_moment_bound fabc C k hC ht hx hM hbound
  simpa [ymWindowTrajectory] using h

/-- Leakage of a bounded observable through the compressed Yang–Mills window flow.
If `Om` commutes with the inner Stone flow, then along the compressed flow on
`polyWindow 99 C` it stays bounded by `‖Om x‖` plus the explicit non-decaying
boundary-band constant times `‖Om‖ * ‖x‖ * t`. -/
theorem ym_window_truncation_leakage_le
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : L2d 99} (hx : x ∈ polyWindow 99 C)
    {Om : L2d 99 →L[ℂ] L2d 99}
    (hcomm : ∀ (s : ℝ) (y : L2d 99),
      Om ((ymInnerFriedrichsUSA fabc).stoneU s y) =
        (ymInnerFriedrichsUSA fabc).stoneU s (Om y)) :
    ‖Om (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x)‖ ≤
      ‖Om x‖ + ‖Om‖ * (Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k * ‖x‖ * t) := by
  set K : ℝ := Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k with hK
  have hbase := truncation_leakage_le (T := ymInnerFriedrichsUSA fabc)
    (V := polyWindow 99 C) (hV := ym_polyWindow_le_domain fabc C) hcomm t ht hx
  have hD := ym_window_truncDefect_norm_le fabc C k hC
  calc ‖Om (flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t x)‖
      ≤ ‖Om x‖ + ‖Om‖ * (‖truncDefect (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)‖ * ‖x‖ * t) := hbase
    _ ≤ ‖Om x‖ + ‖Om‖ * (K * ‖x‖ * t) := by
        gcongr


/-! ## A-priori SIRK numerical-ball and decay bounds -/

open BookProof.ChapterSirkCrouzeixNumericalRange BookProof.ChapterNumericalRangeCrouzeix

set_option maxHeartbeats 1000000 in
-- shift-invert numerical-ball arithmetic needs extra elaboration beats
/-- The positive-shift numerical ball and real-segment bounds for the Yang–Mills
inner shift-invert.  Only positivity of the Hamiltonian is used. -/
theorem ym_shiftInvert_numBall (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {γ : ℝ}
    (hγ : 0 < γ) {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2d 99)
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) :
    NumBallLE (-((ymInnerFriedrichsUSA fabc).resCLM γ))
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) ∧
      NumBallLE (V.adjoint.comp ((-((ymInnerFriedrichsUSA fabc).resCLM γ)).comp V))
        (-(Complex.I) * ((1 / (2 * γ) : ℝ) : ℂ)) (1 / (2 * γ)) ∧
      ∃ R : L2d 99 →L[ℂ] L2d 99,
        IsShiftInvert (ymInnerFriedrichsUSA fabc).op γ R ∧
        numRange R ⊆ realSegment 0 (1 / γ) ∧
        convexHull ℝ (numRange (compress V R)) ⊆ realSegment 0 (1 / γ) := by
  set T := ymInnerFriedrichsUSA fabc
  have hposExt : IsPositiveSelfAdjointExtension (ymPosSymOp fabc).op T.op :=
    friedrichsOp_isPositiveSelfAdjointExtension (ymPosSymOp fabc)
      (ymPosSymOp_dense fabc)
  have hX : IsShiftInvertC T.op ((γ : ℂ) * Complex.I) (-(T.resCLM γ)) :=
    isShiftInvertC_neg_resCLM_shift T hγ.ne'
  have hball := numBallLE_shiftInvertC hγ (T.symmetric) hX
  have hballB := numBallLE_compress V hViso hVV hball
  refine ⟨hball, hballB, ?_⟩
  have hpos : ∀ x : T.domain, 0 ≤ quadForm T.op x := fun x => hposExt.2.2.1 x
  have hsa : ∀ w u : L2d 99,
      (∀ v : T.domain, (inner ℂ (T.op v) w : ℂ) = inner ℂ (v : L2d 99) u) →
      ∃ h : w ∈ T.domain, T.op ⟨w, h⟩ = u := hposExt.2.2.2
  obtain ⟨R, hR⟩ := exists_isShiftInvert hpos hγ
    (shiftMap_surjective T.symmetric hpos hsa hγ)
  have hseg := numRange_subset_realSegment_shiftInvert_edge hR T.symmetric
    (fun x => by simpa using hpos x) hγ le_rfl
  have hseg' : numRange R ⊆ realSegment 0 (1 / γ) := by
    simpa [one_div, add_zero] using hseg
  refine ⟨R, hR, hseg', ?_⟩
  exact crouzeix_domain_transfer V R hViso _ (convex_realSegment 0 (1 / γ)) hseg'

/-- **A-priori real-shift geometric decay for the Yang–Mills inner flow.**  Positivity
places the shift-invert numerical range on `[0, 1/γ]`. -/
theorem ym_sirk_apriori_realShift_decay (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ (Dom : Submodule ℂ (L2d 99)) (A : Dom →ₗ[ℂ] L2d 99)
        (R : L2d 99 →L[ℂ] L2d 99),
      IsPositiveSelfAdjointExtension (ymPosSymOp fabc).op A ∧
        IsShiftInvert A γ R ∧ IsSelfAdjoint R ∧
        numRange R ⊆ realSegment 0 (1 / γ) ∧
        ∀ (q : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 / γ →
          |1 / (1 + t) - geomMarker q t| ≤
            Real.exp (-((-Real.log (1 / γ)) * q)) := by
  set T := ymInnerFriedrichsUSA fabc
  have hposExt : IsPositiveSelfAdjointExtension (ymPosSymOp fabc).op T.op :=
    friedrichsOp_isPositiveSelfAdjointExtension (ymPosSymOp fabc)
      (ymPosSymOp_dense fabc)
  have hpos : ∀ x : T.domain, 0 ≤ quadForm T.op x := fun x => hposExt.2.2.1 x
  have hsym : SymmetricOn T.domain T.op := hposExt.2.1
  have hsa : ∀ w u : L2d 99,
      (∀ v : T.domain, (inner ℂ (T.op v) w : ℂ) = inner ℂ (v : L2d 99) u) →
      ∃ h : w ∈ T.domain, T.op ⟨w, h⟩ = u := hposExt.2.2.2
  obtain ⟨R, hR⟩ := exists_isShiftInvert hpos hγ
    (shiftMap_surjective hsym hpos hsa hγ)
  have hRsa : IsSelfAdjoint R := hR.isSelfAdjoint hsym
  have hseg := numRange_subset_realSegment_shiftInvert_edge hR hsym
    (fun x => by simpa using hpos x) hγ le_rfl
  have hseg' : numRange R ⊆ realSegment 0 (1 / γ) := by
    simpa [one_div, add_zero] using hseg
  have hρpos : 0 < 1 / γ := one_div_pos.mpr hγ
  refine ⟨T.domain, T.op, R, hposExt, hR, hRsa, hseg', ?_⟩
  intro q t ht htρ
  have h1 := geomMarker_error_le q t (1 / γ) ht htρ
  have h2 := geomMarker_rate (1 / γ) hρpos q
  rw [h2] at h1
  exact h1

/-- **Accumulated restart SIRK error for `ymInnerStoneFlow fabc t`.**  Across `n` restart
cycles of duration `t`, contractions `S` satisfying the single-step `sirkBound` accumulate
error at most `n * sirkBound C Dmin h 1 m * ‖v‖`. -/
theorem ym_sirk_restart_accumulation (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (S : L2d 99 →L[ℂ] L2d 99) (C Dmin h : ℝ) (m : ℕ)
    (hS : ∀ w : L2d 99, ‖S w‖ ≤ ‖w‖)
    (hstep : ∀ w : L2d 99,
      ‖ymInnerStoneFlow fabc t w - S w‖ ≤
        BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖w‖)
    (n : ℕ) (v : L2d 99) :
    ‖((ymInnerStoneFlow fabc t) ^ n) v - (S ^ n) v‖ ≤
      n * BookProof.ChapterH6.sirkBound C Dmin h 1 m * ‖v‖ :=
  BookProof.ChapterSirkRestart.restart_error_accumulation_sirk
    (ymInnerStoneFlow fabc t) S C Dmin h m
    (fun w => ((ymInnerFriedrichsUSA fabc).norm_stoneU_apply t w).le) hS hstep n v

-- the induction over restart cycles needs more heartbeat budget
set_option maxHeartbeats 2000000 in
/-- **Restart accumulation on the retained window.**  Starting in
`polyWindow 99 C`, the restarted truncated window flow stays in the window, so the
single-step bound of `ym_window_flow_error_uniform_bound` accumulates over `n`
cycles.  The constant still grows with `C`; the decaying `YA8(b)` estimate is open. -/
theorem ym_window_restart_accumulation
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (C k : ℕ) (hC : 4 ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {v : L2d 99} (hv : v ∈ polyWindow 99 C) :
    ‖((ymInnerStoneFlow fabc t) ^ n) v -
        ((flow (truncGen (ymInnerFriedrichsUSA fabc) (polyWindow 99 C)
          (ym_polyWindow_le_domain fabc C)) t) ^ n) v‖ ≤
      n * (Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
          (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k * t) * ‖v‖ := by
  set T := ymInnerFriedrichsUSA fabc with hT
  set V := polyWindow 99 C with hVdef
  have hV : V ≤ T.domain := ym_polyWindow_le_domain fabc C
  set U := ymInnerStoneFlow fabc t with hUdef
  set S := flow (truncGen T V hV) t with hSdef
  set K : ℝ := Real.sqrt (ymLadderConst fabc (2 * k) * (C + 1 : ℝ) ^
      (2 * k + ymLadderOrder fabc)) / (C + 1 : ℝ) ^ k with hK
  set eps : ℝ := K * t with hepsdef
  have hKnonneg : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have heps : 0 ≤ eps := by rw [hepsdef]; exact mul_nonneg hKnonneg ht
  have hU : ∀ w : L2d 99, ‖U w‖ ≤ ‖w‖ := by
    intro w
    rw [show U w = T.stoneU t w from rfl]
    exact (T.norm_stoneU_apply t w).le
  have hSle : ∀ w : L2d 99, ‖S w‖ ≤ ‖w‖ := by
    intro w
    exact (norm_flow_apply (truncGen_isSelfAdjoint T V hV) t w).le
  have hstep : ∀ w ∈ V, ‖U w - S w‖ ≤ eps * ‖w‖ := by
    intro w hw
    have h := ym_window_flow_error_uniform_bound fabc C k hC ht hw
    rw [norm_sub_rev]
    calc ‖S w - U w‖ ≤ K * ‖w‖ * t := h
      _ = eps * ‖w‖ := by rw [hepsdef]; ring
  have hSV : ∀ w ∈ V, S w ∈ V := fun w hw => flow_truncGen_mem T V hV t hw
  have hpowV : ∀ m : ℕ, (S ^ m) v ∈ V := by
    intro m
    induction m with
    | zero => simpa using hv
    | succ m ih =>
        rw [show (S ^ (m + 1)) v = S ((S ^ m) v) by rw [pow_succ']; rfl]
        exact hSV _ ih
  have hmain : ∀ m : ℕ, ‖(U ^ m) v - (S ^ m) v‖ ≤ m * eps * ‖v‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hUstep : (U ^ (m + 1)) v = U ((U ^ m) v) := by rw [pow_succ']; rfl
        have hSstep : (S ^ (m + 1)) v = S ((S ^ m) v) := by rw [pow_succ']; rfl
        have hsplit : U ((U ^ m) v) - S ((S ^ m) v) =
            U ((U ^ m) v - (S ^ m) v) + (U ((S ^ m) v) - S ((S ^ m) v)) := by
          rw [map_sub]
          abel
        have h1 : ‖U ((U ^ m) v - (S ^ m) v)‖ ≤ m * eps * ‖v‖ :=
          le_trans (hU _) ih
        have h2 : ‖U ((S ^ m) v) - S ((S ^ m) v)‖ ≤ eps * ‖v‖ := by
          refine le_trans (hstep ((S ^ m) v) (hpowV m)) ?_
          exact mul_le_mul_of_nonneg_left
            (BookProof.ChapterSirkRestart.norm_pow_apply_le_of_contraction S hSle m v) heps
        rw [hUstep, hSstep, hsplit]
        refine le_trans (norm_add_le _ _) ?_
        have hsum : ((m : ℝ) + 1) * eps * ‖v‖ = m * eps * ‖v‖ + eps * ‖v‖ := by ring
        push_cast
        linarith
  simpa [U, S, K, eps, hUdef, hSdef, hK, hepsdef] using hmain n

/-- The damped-Euclidean flow symbol `e^{t/z - tγ}` (the historical `Y8` symbol,
which hardcoded `γ = 0`).  This is NOT the unitary evolution symbol; it is kept
for the Euclidean contraction estimates. -/
noncomputable def ym_euclideanFlowSymbol (t γ : ℝ) (z : ℂ) : ℂ :=
  phi4_euclideanFlowSymbol t γ z

theorem ym_euclideanFlowSymbol_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hRc : R < ‖c‖) (n : ℕ) :
    ‖iteratedDeriv n (ym_euclideanFlowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t / (‖c‖ - R) - t * γ) / R ^ n := by
  have h := phi4_euclideanFlowSymbol_taylor_bound (γ := γ) ht hR hRc n
  simpa [ym_euclideanFlowSymbol] using h

open scoped BookProof.ChapterSpectralMultiplication
open MeasureTheory Filter Topology BookProof.ChapterPvmMeasure

/-! ## `Y16a` — true unitary complex-shift flow symbol -/

/-- The true unitary complex-shift evolution symbol `exp(t γ + i t / z)`.
On the shift-invert spectral arc `z(E) = (i γ - E)⁻¹` it equals `exp(-i t E)`. -/
noncomputable def ym_flowSymbol (t γ : ℝ) (z : ℂ) : ℂ :=
  phi4_flowSymbol t γ z

/-- The shift-invert spectral point `z(E) = (i γ - E)⁻¹`. -/
noncomputable def ym_spectralPoint (γ E : ℝ) : ℂ := phi4_spectralPoint γ E

/-- On the shift-invert spectral arc, the unitary flow symbol is `exp(-i t E)`. -/
theorem ym_flowSymbol_spectralPoint (t γ E : ℝ) :
    ym_flowSymbol t γ (ym_spectralPoint γ E) =
      Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) := by
  simpa [ym_flowSymbol, ym_spectralPoint] using phi4_flowSymbol_spectralPoint t γ E

/-- The unitary flow symbol has unit norm on the shift-invert spectral arc. -/
theorem ym_flowSymbol_spectralPoint_norm (t γ E : ℝ) :
    ‖ym_flowSymbol t γ (ym_spectralPoint γ E)‖ = 1 := by
  simpa [ym_flowSymbol, ym_spectralPoint] using phi4_flowSymbol_spectralPoint_norm t γ E

/-- Lower-half-plane bound: for `Im z < 0` and `0 ≤ t`, the symbol is bounded by
`exp(t γ)`. -/
theorem ym_flowSymbol_lowerHalfPlane_bound {t γ : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z.im < 0) :
    ‖ym_flowSymbol t γ z‖ ≤ Real.exp (t * γ) := by
  simpa [ym_flowSymbol] using phi4_flowSymbol_lowerHalfPlane_bound (t := t) (γ := γ) ht hz

/-- Imaginary part of the shift-invert spectral point. -/
theorem ym_spectralPoint_im (γ E : ℝ) :
    (ym_spectralPoint γ E).im = -γ / (E ^ 2 + γ ^ 2) := by
  simpa [ym_spectralPoint] using phi4_spectralPoint_im γ E

/-- The shift-invert spectral point lies in the lower half-plane for `γ > 0`. -/
theorem ym_spectralPoint_im_neg {γ : ℝ} (hγ : 0 < γ) (E : ℝ) :
    (ym_spectralPoint γ E).im < 0 := by
  simpa [ym_spectralPoint] using phi4_spectralPoint_im_neg (γ := γ) hγ E

/-- On the physical spectral arc, `‖exp(-i t E)‖ ≤ exp(t γ)` for `0 ≤ t, 0 ≤ γ`. -/
theorem ym_flowSymbol_spectralPoint_le_exp {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (E : ℝ) :
    ‖ym_flowSymbol t γ (ym_spectralPoint γ E)‖ ≤ Real.exp (t * γ) := by
  simpa [ym_flowSymbol, ym_spectralPoint] using
    phi4_flowSymbol_spectralPoint_le_exp (t := t) (γ := γ) ht hγ E

/-- Measurability of `E ↦ ym_flowSymbol t γ (ym_spectralPoint γ E)`. -/
theorem ym_flowSymbol_spectralPoint_measurable (t γ : ℝ) :
    Measurable fun E : ℝ => ym_flowSymbol t γ (ym_spectralPoint γ E) := by
  simpa [ym_flowSymbol, ym_spectralPoint] using phi4_flowSymbol_spectralPoint_measurable t γ

/-- Uniform bound by `1` of the arc-restricted unitary flow symbol. -/
theorem ym_flowSymbol_spectralPoint_bound (t γ : ℝ) :
    ∀ E : ℝ, ‖ym_flowSymbol t γ (ym_spectralPoint γ E)‖ ≤ 1 := by
  intro E
  rw [ym_flowSymbol_spectralPoint_norm]

/-- Explicit Taylor majorant for the unitary flow symbol on a closed disc in `ℂ \\ {0}`. -/
theorem ym_flowSymbol_taylor_bound {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hRc : R < ‖c‖) (n : ℕ) :
    ‖iteratedDeriv n (ym_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t * γ + t / (‖c‖ - R)) / R ^ n := by
  have hdist : 0 < ‖c‖ - R := by linarith
  have hne : ∀ z ∈ Metric.closedBall c R, z ≠ 0 := by
    intro z hz h0
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [h0] at hz'
    have hc : ‖c‖ ≤ R := by simpa using hz'
    linarith
  have hdiff : DifferentiableOn ℂ (ym_flowSymbol t γ) (Metric.closedBall c R) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    unfold ym_flowSymbol phi4_flowSymbol
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (t : ℂ) / w) z :=
      (differentiableAt_const _).div differentiableAt_id hz0
    exact ((differentiableAt_const _).add h1).cexp.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.closedBall c R, ‖ym_flowSymbol t γ z‖ ≤
      Real.exp (t * γ + t / (‖c‖ - R)) := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    have hz' : ‖z - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzn : ‖c‖ - R ≤ ‖z‖ := by
      have hc : ‖c‖ ≤ ‖z - c‖ + ‖z‖ := by
        calc ‖c‖ = ‖(c - z) + z‖ := by ring_nf
          _ ≤ ‖c - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - c‖ + ‖z‖ := by rw [norm_sub_rev]
      linarith
    unfold ym_flowSymbol phi4_flowSymbol
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((t * γ : ℂ) + Complex.I * (t : ℂ) / z).re =
        t * γ + t * z.im / Complex.normSq z := by
      have hsplit : (t * γ : ℂ) + Complex.I * (t : ℂ) / z =
          (t * γ : ℂ) + Complex.I * ((t : ℂ) * z⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      rw [hsplit, Complex.add_re]
      have hcast : (t * γ : ℂ).re = t * γ := by simp
      have hstep1 : (Complex.I * ((t : ℂ) * z⁻¹)).re = -((t : ℂ) * z⁻¹).im := by
        rw [Complex.mul_re]
        simp
      have hstep2 : ((t : ℂ) * z⁻¹).im = t * (-z.im / Complex.normSq z) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im]
        ring
      rw [hcast, hstep1, hstep2]
      ring
    rw [hre]
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have hle : z.im / Complex.normSq z ≤ 1 / ‖z‖ := by
      have h1 : z.im ≤ ‖z‖ := by
        calc z.im ≤ |z.im| := le_abs_self _
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : z.im / Complex.normSq z ≤ ‖z‖ / Complex.normSq z :=
        div_le_div_of_nonneg_right h1 hns.le
      have h3 : ‖z‖ / Complex.normSq z = 1 / ‖z‖ := by
        rw [Complex.normSq_eq_norm_sq]
        have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        field_simp
      linarith
    have h1 : t * (z.im / Complex.normSq z) ≤ t * (1 / ‖z‖) :=
      mul_le_mul_of_nonneg_left hle ht
    have h2 : 1 / ‖z‖ ≤ 1 / (‖c‖ - R) :=
      one_div_le_one_div_of_le hdist hzn
    have h3 : t * (1 / ‖z‖) ≤ t * (1 / (‖c‖ - R)) :=
      mul_le_mul_of_nonneg_left h2 ht
    have h4 : t * (1 / (‖c‖ - R)) = t / (‖c‖ - R) := by ring
    have hexp : t * z.im / Complex.normSq z ≤ t / (‖c‖ - R) := by
      have e1 : t * z.im / Complex.normSq z = t * (z.im / Complex.normSq z) := by ring
      rw [e1]
      calc t * (z.im / Complex.normSq z) ≤ t * (1 / ‖z‖) := h1
        _ ≤ t * (1 / (‖c‖ - R)) := h3
        _ = t / (‖c‖ - R) := h4
    linarith
  exact cauchy_coeff_bound hR hdiff hbound n

/-- **Degree-`N` Taylor remainder bound with explicit `(r/R)^N` Krylov-rank decay.**
On a closed disc of radius `r < R` inside the analyticity disc `‖z - c‖ < R`, the
`N`-term Taylor polynomial of the unitary symbol has error at most
`exp(t γ + t/(‖c‖-R)) · (r/R)^N / (1 - r/R)`. -/
theorem ym_flowSymbol_taylor_remainder {t γ : ℝ} (ht : 0 ≤ t) {c : ℂ} {R r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hRc : R < ‖c‖) (N : ℕ) :
    ∀ z : ℂ, ‖z - c‖ ≤ r →
      ‖ym_flowSymbol t γ z -
        ∑ n ∈ Finset.range N,
          (iteratedDeriv n (ym_flowSymbol t γ) c / (n.factorial : ℂ)) * (z - c) ^ n‖ ≤
        Real.exp (t * γ + t / (‖c‖ - R)) * (r / R) ^ N / (1 - r / R) := by
  have hdiff : DifferentiableOn ℂ (ym_flowSymbol t γ) (Metric.ball c R) := by
    intro z hz
    have hz' : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hc : ‖c‖ ≤ ‖z - c‖ + ‖z‖ := by
      calc ‖c‖ = ‖(c - z) + z‖ := by ring_nf
        _ ≤ ‖c - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - c‖ + ‖z‖ := by rw [norm_sub_rev]
    have hzn : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzn
    unfold ym_flowSymbol phi4_flowSymbol
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (t : ℂ) / w) z :=
      (differentiableAt_const _).div differentiableAt_id hz0
    exact ((differentiableAt_const _).add h1).cexp.differentiableWithinAt
  intro z hz
  exact analytic_taylor_remainder_le hR hr0 hrR (Real.exp_nonneg _) hdiff
    (fun n => ym_flowSymbol_taylor_bound ht hR hRc n) z hz N

/-- The bounded spectral functional calculus of the Yang–Mills inner fibre Hamiltonian
on energy symbols. -/
noncomputable def ymInnerEnergyCLM (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {f : ℝ → ℂ}
    (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ E, ‖f E‖ ≤ C) :
    L2d 99 →L[ℂ] L2d 99 :=
  borelCalculus (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
    (hf.comp (measurable_ymInnerEnergy fabc)) C hC
    (fun z => hb (ymInnerEnergy (fabc := fabc) z))

set_option maxHeartbeats 800000 in
-- reason: the Borel functional calculus comparison needs extra elaboration beats.
/-- The bounded Borel functional calculus of the arc-restricted unitary flow symbol
is the inner Yang–Mills Stone flow `ymInnerStoneFlow fabc t`. -/
theorem ym_flowSymbol_innerStoneFlow (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t γ : ℝ) :
    ymInnerEnergyCLM fabc (ym_flowSymbol_spectralPoint_measurable t γ) 1 zero_le_one
        (ym_flowSymbol_spectralPoint_bound t γ) =
      ymInnerStoneFlow fabc t := by
  unfold ymInnerEnergyCLM
  let f : spectrum ℂ (ymInnerCayleyCLM fabc) → ℂ :=
    fun z => ym_flowSymbol t γ (ym_spectralPoint γ (ymInnerEnergy (fabc := fabc) z))
  let g : spectrum ℂ (ymInnerCayleyCLM fabc) → ℂ :=
    fun z => Complex.exp (-Complex.I * (t : ℂ) * (ymInnerEnergy (fabc := fabc) z : ℂ))
  have hf_meas : Measurable f :=
    (ym_flowSymbol_spectralPoint_measurable t γ).comp (measurable_ymInnerEnergy fabc)
  have hf_bd : ∀ z, ‖f z‖ ≤ 1 := fun z =>
    ym_flowSymbol_spectralPoint_bound t γ (ymInnerEnergy (fabc := fabc) z)
  have hg_meas : Measurable g := by
    have h1 : Measurable fun z : spectrum ℂ (ymInnerCayleyCLM fabc) =>
        (ymInnerEnergy (fabc := fabc) z : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_ymInnerEnergy fabc)
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul h1)
  have hg_bd : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    dsimp only [g]
    have h : -Complex.I * (t : ℂ) * (ymInnerEnergy (fabc := fabc) z : ℂ) =
        ((-(t * ymInnerEnergy (fabc := fabc) z) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hfun : f = g := by
    funext z
    exact ym_flowSymbol_spectralPoint t γ (ymInnerEnergy (fabc := fabc) z)
  change borelCalculus (ymInnerCayleyCLM fabc) (ymInnerCayley_isStarNormal fabc)
    hf_meas 1 zero_le_one hf_bd = ymInnerStoneFlow fabc t
  have heq := (borelCalculus_eq_iff_independent (T := ymInnerCayleyCLM fabc)
    (hT := ymInnerCayley_isStarNormal fabc) hf_meas 1 zero_le_one hf_bd hg_meas 1
    zero_le_one hg_bd).mpr (fun _ => Filter.Eventually.of_forall fun z =>
      congrFun hfun z)
  rw [heq]
  exact borelCalculus_exp_eq_stoneU (ymInnerFriedrichsUSA fabc) t

/-- **True vector spectral-measure tail** for the inner Yang–Mills PVM: for every
inner vector `x`, the spectral measure of `[M, ∞)` tends to `0` as `M → ∞`.
This replaces the spurious `exp(-t E)` Euclidean damping tail. -/
theorem ymInnerPvm_tail_tendsto_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (x : L2d 99) :
    Tendsto (fun M : ℝ => (pvmMeasure (ymInnerPvm fabc) x).real (Set.Ici M)) atTop (𝓝 0) := by
  let μ := pvmMeasure (ymInnerPvm fabc) x
  haveI : IsFiniteMeasure μ := by infer_instance
  have hs : ∀ M : ℝ, NullMeasurableSet (Set.Ici M) μ :=
    fun M => measurableSet_Ici.nullMeasurableSet
  have hm : Antitone (fun M : ℝ => Set.Ici M) :=
    fun a b hab => Set.Ici_subset_Ici.mpr hab
  have hf : ∃ M : ℝ, μ (Set.Ici M) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) hs hm hf
  have hinter : (⋂ M : ℝ, Set.Ici M) = ∅ := by
    ext E
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨E + 1, by linarith⟩
  rw [hinter, measure_empty] at hlim
  have hreal : Tendsto (fun M : ℝ => ENNReal.toReal (μ (Set.Ici M))) atTop (nhds 0) := by
    simpa using (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hlim
  change Tendsto (fun M : ℝ => μ.real (Set.Ici M)) atTop (𝓝 0)
  simpa only [Measure.real_def] using hreal

/-- Crouzeix numerical-ball SIRK error bound specialized to the Yang–Mills Fock space. -/
theorem ym_sirk_numericalBall_error_bound {m : ℕ}
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 99))
    (phiA psiX rX : hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {X : hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99)}
    {B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    {c : ℂ} {r D R : ℝ} {a : ℕ → ℂ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hR : r < R)
    (hX : NumBallLE X c r) (hB : NumBallLE B c r)
    (ha : ∀ n, ‖a n‖ ≤ D / R ^ n)
    (hdiffX : psiX - rX = analyticFC a (X - c • 1))
    (hdiffB : psiB - rB = analyticFC a (B - c • 1))
    (hphi : phiA = psiX) (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hrt : ∀ v, rX v = V (rB (V.adjoint v)))
    (v : hbosonicFock (L2dSpace 99)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤ 2 * (1 + 2 * r / (R - r)) * D * ‖v‖ :=
  sirk_error_bound_numericalBall V phiA psiX rX psiB rB hr hD hR hX hB ha hdiffX hdiffB
    hphi hViso hVadj hrt v

/-- **A-priori complex-shift decay for the Yang–Mills Fock space** using the true
unitary complex-shift flow symbol `ym_flowSymbol t γ`. -/
theorem ym_sirk_apriori_complexShift_decay {m : ℕ} {t γ : ℝ} (ht : 0 ≤ t)
    {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hRr : r < R) (hRc : R < ‖c‖)
    {X : hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99)}
    (hX : NumBallLE X c r)
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] hbosonicFock (L2dSpace 99))
    (phiA psiX rX : hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99))
    (psiB rB : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hphi : phiA = psiX) (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hrt : ∀ v, rX v = V (rB (V.adjoint v)))
    (hdiffX : psiX - rX = analyticFC
      (fun n => iteratedDeriv n (ym_flowSymbol t γ) c / (n.factorial : ℂ))
      (X - c • (1 : hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99))))
    (hdiffB : psiB - rB = analyticFC
      (fun n => iteratedDeriv n (ym_flowSymbol t γ) c / (n.factorial : ℂ))
      (compress V X - c • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ]
        EuclideanSpace ℂ (Fin m))))
    (v : hbosonicFock (L2dSpace 99)) :
    ‖phiA v - V (psiB (V.adjoint v))‖ ≤
      2 * (1 + 2 * r / (R - r)) * Real.exp (t * γ + t / (‖c‖ - R)) * ‖v‖ := by
  have hR0 : 0 < R := lt_of_le_of_lt hr hRr
  have hD : 0 ≤ Real.exp (t * γ + t / (‖c‖ - R)) := Real.exp_nonneg _
  have hB : NumBallLE (compress V X) c r := numBallLE_compress V hViso hVV hX
  have ha : ∀ n, ‖iteratedDeriv n (ym_flowSymbol t γ) c / (n.factorial : ℂ)‖ ≤
      Real.exp (t * γ + t / (‖c‖ - R)) / R ^ n :=
    fun n => ym_flowSymbol_taylor_bound ht hR0 hRc n
  exact ym_sirk_numericalBall_error_bound V phiA psiX rX psiB rB hr hD hRr hX hB ha
    hdiffX hdiffB hphi hViso hVadj hrt v

end

end BookProof.YangMillsDynamicOps
